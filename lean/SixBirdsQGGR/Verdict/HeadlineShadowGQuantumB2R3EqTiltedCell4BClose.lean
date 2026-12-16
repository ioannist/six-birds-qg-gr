import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Finish

/-!
# `V2.V.ROWS.Q.3.EQ_TILTED` — `C4B_REGIME3_ADV_EDGE2_16` Half-2 (`hAllZ`) Unconditional Closure & Partition Reduction

Strictly additive child module importing already-compiled, independently verified
`HeadlineShadowGQuantumB2R3EqTiltedCell4Finish` (ZERO edits to any frozen file).

## Main Results
1. **`SixBirdsQGGR.Verdict.eq_tilted_c4b_allZ_active_false`** (`Section 1`):
   Under `2 ≤ h.edgeCount`, `¬ ClockP00 ctx`, `¬ ClockP11 ctx`, `ClockP01 ctx`, `ZeroOffPhaseA`,
   and `hAllZ`, EVERY Alice gate in `ctx.G` has `HasDiagonalMediatorOrbit g`!
   Proof architecture (~350 LOC, zero `Y_M`-eigenbasis casework):
   - Pure `M₂(ℂ)` Borel-subalgebra classification (`c4b_m2_mul_ker_rank1`): any nonzero `ℂ`-linear
     `ψ : QMat → ℂ` with `ψ 1 = 0` and multiplicative `ker(ψ)` has rank-1 nilpotent Riesz
     representative `M = c • |ep⟩⟨em|` (`ep ⊥ em` unit vectors).
   - Edge action extraction (`c4b_hAllZ_edge_action`): on any active edge `{u, v}`, `g` maps
     `|0, u⟩ ↦ |em⟩ ⊗ p₀`, `|1, u⟩ ↦ |em⟩ ⊗ p₁`, `|0, v⟩ ↦ c |ep⟩ ⊗ p₀`, `|1, v⟩ ↦ -c |ep⟩ ⊗ p₁`
     with `|c| = 1` and orthonormal `p₀ ⊥ p₁`.
   - Adjoint `hAllZ` & `ZeroOffPhaseA` locking: `Sg gᴴ Z_A` diagonal forces disjoint supports
     `supp(p₀) ∩ supp(p₁) = ∅`; `pop_u(gᴴ) = ⟨em|ρ_A|em⟩ • (|p₀⟩⟨p₀| + |p₁⟩⟨p₁|) ∈ StrictB2L h.H`
     plus `ZeroOffPhaseA` on `gᴴ (X_A ⊗ 1) g` forces `p₀ = φ₀ |r⟩`, `p₁ = φ₁ |s⟩` (`r ≠ s`),
     `|em⟩⟨em| - |ep⟩⟨ep| ∈ ℂ • pauliZ`, and `h.H r s ≠ 0` with `r.1 ≠ s.1` (cross-order edge).
   - `LB`-independent, `ω`-independent `pop_u(GAᴴ * D * GA)` contradiction on `X_anti` and
     `X_diff` (using a second edge from `2 ≤ h.edgeCount`): yields `h.H v u * a₀ * star (c * b₀) = 0`,
     contradicting `¬ ClockP00 ctx` (`a₀ ≠ 0` and `b₀ ≠ 0`).
2. **`SixBirdsQGGR.Verdict.eq_tilted_c4b_allZ_kill` & `SixBirdsQGGR.Verdict.eq_tilted_c4b_of_zeroCrossOff`** (`Section 2`):
   Unconditionally discharges 100% of `EqTiltedCell_C4B_REGIME3_ADV_EDGE2_16 ctx h` given ONLY
   `ZeroCrossOff` (covering ALL `2 ≤ h.edgeCount ≤ 16`, both all-same-order and ≥1 cross-order,
   both `edgeCount = 2` and `3 ≤ edgeCount`, with ZERO `hBranch` / `hAllZ` / `Br2` side premises).
3. **`SixBirdsQGGR.Verdict.eq_tilted_c4b_no_opp_sameOrder`** (`Section 2`):
   Plugs compiled `c4_zeroCrossOff_of_no_two_sameOrder_edges` directly into
   `eq_tilted_c4b_of_zeroCrossOff`, unconditionally closing every graph in
   `C4B_REGIME3_ADV_EDGE2_16` without two same-order edges of opposite orders (exposing the
   single remaining atomic lemma for full `C4B` closure: two-same-order-edge `ZeroCrossOff`).
4. **`SixBirdsQGGR.Verdict.eq_tilted_v2_3cells_c4a_paid`** (`Section 2`):
   Direct wrapper wiring independently verified `eq_tilted_cell4a_close` into frozen
   `eq_tilted_edge_regime_4cell_partition` (`4 → 3` open cells:
   `{C2_REGIME2_V2, C3_REGIME4_V2, C4B_REGIME3_ADV_EDGE2_16}`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4BClose

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3Le2Close
open HeadlineShadowGQuantumB2R3Le2Master HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeClose
open HeadlineShadowGQuantumB2R3EqTiltedFinitePartition
open HeadlineShadowGQuantumB2R3EqTiltedCell1Close
open HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open HeadlineShadowGQuantumB2R3EqTiltedCell4Finish
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private siteBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private three_edges_have_two from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private false_of_eq_tilted_c1_edge2_all_sameOrder from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell1Close
open private c4_LA1_eq_w_Z_LA0_Z from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open private c4_zeroCrossOff_of_no_two_sameOrder_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Close

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Bus (B : Type) := Qubit × B
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Path × M) (Path × M)

private lemma qubit_eq_zero_or_one (a : Qubit) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma star_mul_self_re' (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]; exact Complex.ofReal_re _

private lemma pauliZ_sq' : pauliZ * pauliZ = 1 := by
  ext a b
  rcases qubit_eq_zero_or_one a with rfl | rfl <;> rcases qubit_eq_zero_or_one b with rfl | rfl <;>
    simp [Matrix.mul_apply, pauliZ, Fin.sum_univ_two]

section Section1AllZActiveKill

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private lemma c4b_psd_nonneg (ctx : QuantumContext B) (x : Path → ℂ) :
    0 ≤ star x ⬝ᵥ (ctx.ω.matrix *ᵥ x) := by
  have h1 := ctx.ω.positive.2 (Finsupp.equivFunOnFinite.symm x)
  have hEq :
      ((Finsupp.equivFunOnFinite.symm x).sum fun i xi =>
        (Finsupp.equivFunOnFinite.symm x).sum fun j xj =>
          (starRingEnd ℂ) xi * ctx.ω.matrix i j * xj) =
      star x ⬝ᵥ (ctx.ω.matrix *ᵥ x) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (starRingEnd ℂ) (x i) * ctx.ω.matrix i j * x j = star (x i) * (ctx.ω.matrix i j * x j)
    simp only [Complex.star_def]; ring
  simpa [hEq] using h1

private lemma c4b_psd_mulVec_eq_zero (ctx : QuantumContext B) (w : Path → ℂ)
    (h0 : star w ⬝ᵥ (ctx.ω.matrix *ᵥ w) = 0) : ctx.ω.matrix *ᵥ w = 0 := by
  have hHerm : ctx.ω.matrixᴴ = ctx.ω.matrix := ctx.ω.positive.1.eq
  ext p
  by_contra hp
  let u : Path → ℂ := fun q => if q = p then 1 else 0
  let z : ℂ := star u ⬝ᵥ (ctx.ω.matrix *ᵥ w)
  have hzEq : z = (ctx.ω.matrix *ᵥ w) p := by simp [z, u, dotProduct]
  have hzNe : z ≠ 0 := by rwa [hzEq]
  have hConj : star w ⬝ᵥ (ctx.ω.matrix *ᵥ u) = star z := by
    have h1 : star (star u ⬝ᵥ (ctx.ω.matrix *ᵥ w)) = star w ⬝ᵥ (ctx.ω.matrixᴴ *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hHerm] at h1; exact h1.symm
  let d : ℝ := (star u ⬝ᵥ (ctx.ω.matrix *ᵥ u)).re
  let r : ℝ := -(1 : ℝ) / (d + 1)
  have hdNN : 0 ≤ d := (Complex.le_def.mp (c4b_psd_nonneg ctx u)).1
  let t : ℂ := (r : ℂ) * z
  let x : Path → ℂ := fun q => w q + t * u q
  have hXpos : 0 ≤ (star x ⬝ᵥ (ctx.ω.matrix *ᵥ x)).re := (Complex.le_def.mp (c4b_psd_nonneg ctx x)).1
  have hExp : star x ⬝ᵥ (ctx.ω.matrix *ᵥ x) =
      star t * z + t * star z + (star t * t) * (star u ⬝ᵥ (ctx.ω.matrix *ᵥ u)) := by
    have h1 : ctx.ω.matrix *ᵥ x = ctx.ω.matrix *ᵥ w + t • (ctx.ω.matrix *ᵥ u) := by
      ext q; simp only [x, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    have h2 : star x ⬝ᵥ (ctx.ω.matrix *ᵥ w + t • (ctx.ω.matrix *ᵥ u)) =
        star w ⬝ᵥ (ctx.ω.matrix *ᵥ w) + t * (star w ⬝ᵥ (ctx.ω.matrix *ᵥ u)) +
        star t * (star u ⬝ᵥ (ctx.ω.matrix *ᵥ w)) +
        (star t * t) * (star u ⬝ᵥ (ctx.ω.matrix *ᵥ u)) := by
      simp only [x, dotProduct, Pi.add_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        star_add, star_mul', add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have hSwap : (∑ k : Path, star (w k) * (t * (ctx.ω.matrix *ᵥ u) k)) =
          ∑ k : Path, t * (star (w k) * (ctx.ω.matrix *ᵥ u) k) :=
        Finset.sum_congr rfl fun k _ => by ring
      have hSwap2 : (∑ k : Path, star t * star (u k) * (t * (ctx.ω.matrix *ᵥ u) k)) =
          ∑ k : Path, star t * t * (star (u k) * (ctx.ω.matrix *ᵥ u) k) :=
        Finset.sum_congr rfl fun k _ => by ring
      have hSwap3 : (∑ k : Path, star t * star (u k) * (ctx.ω.matrix *ᵥ w) k) =
          ∑ k : Path, star t * (star (u k) * (ctx.ω.matrix *ᵥ w) k) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hSwap, hSwap2, hSwap3]; ring
    rw [h2, h0, zero_add, hConj]; ring
  have hReVal : (star x ⬝ᵥ (ctx.ω.matrix *ᵥ x)).re =
      2 * r * Complex.normSq z + r ^ 2 * Complex.normSq z * d := by
    rw [hExp]
    have hUim : (star u ⬝ᵥ (ctx.ω.matrix *ᵥ u)).im = 0 := (Complex.le_def.mp (c4b_psd_nonneg ctx u)).2.symm
    have htz : star t * z = (r : ℂ) * (Complex.normSq z : ℂ) := by
      simp only [t, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self]
    have htz2 : t * star z = (r : ℂ) * (Complex.normSq z : ℂ) := by
      simp only [t, mul_assoc, Complex.star_def, Complex.mul_conj]
    have htt : star t * t = ((r ^ 2 * Complex.normSq z : ℝ) : ℂ) := by
      simp only [t, star_mul', Complex.star_def, Complex.conj_ofReal]
      have : (r : ℂ) * (starRingEnd ℂ) z * ((r : ℂ) * z) =
          ((r : ℂ) * (r : ℂ)) * ((starRingEnd ℂ) z * z) := by ring
      rw [this, ← Complex.normSq_eq_conj_mul_self]; push_cast; ring
    rw [htz, htz2, htt]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      hUim, mul_zero, sub_zero]
    change r * Complex.normSq z + r * Complex.normSq z + r ^ 2 * Complex.normSq z * d = _
    ring
  rw [hReVal] at hXpos
  have hNz : 0 < Complex.normSq z := Complex.normSq_pos.mpr hzNe
  have hD1 : 0 < d + 1 := by linarith
  have hNeg : 2 * r * Complex.normSq z + r ^ 2 * Complex.normSq z * d < 0 := by
    have hF : 2 * r * Complex.normSq z + r ^ 2 * Complex.normSq z * d =
        -(Complex.normSq z) * (d + 2) / (d + 1) ^ 2 := by
      simp only [r]; field_simp; ring
    rw [hF]
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  linarith

/-- Pure `M₂(ℂ)` Borel-subalgebra lemma: any nonzero `ℂ`-linear functional `ψ : QMat → ℂ` with
`ψ 1 = 0` and multiplicative kernel (`ψ O₁ = 0 → ψ O₂ = 0 → ψ (O₁ * O₂) = 0`) has the form
`ψ O = c * ∑ a b, star (em a) * O a b * ep b` for orthonormal `em ⊥ ep` and `c ≠ 0`. -/
private lemma c4b_m2_mul_ker_rank1 (ψ : QMat → ℂ)
    (hAdd : ∀ O₁ O₂, ψ (O₁ + O₂) = ψ O₁ + ψ O₂)
    (hSmul : ∀ c O, ψ (c • O) = c * ψ O)
    (hOne : ψ 1 = 0)
    (hKerMul : ∀ O₁ O₂, ψ O₁ = 0 → ψ O₂ = 0 → ψ (O₁ * O₂) = 0)
    (hNe : ∃ O₀, ψ O₀ ≠ 0) :
    ∃ (em ep : Qubit → ℂ) (c : ℂ),
      (∑ a : Qubit, star (em a) * em a = 1) ∧
      (∑ a : Qubit, star (ep a) * ep a = 1) ∧
      (∑ a : Qubit, star (em a) * ep a = 0) ∧
      c ≠ 0 ∧
      ∀ O : QMat, ψ O = c * ∑ a : Qubit, ∑ b : Qubit, star (em a) * O a b * ep b := by
  have hSub (O₁ O₂ : QMat) : ψ (O₁ - O₂) = ψ O₁ - ψ O₂ := by
    rw [sub_eq_add_neg, hAdd, ← neg_one_smul ℂ O₂, hSmul]; ring
  let M : QMat := fun i j => ψ (Matrix.single j i 1)
  have hRepr (O : QMat) : ψ O = ∑ i : Qubit, ∑ j : Qubit, M i j * O j i := by
    have hDecomp : O = ∑ j : Qubit, ∑ i : Qubit, O j i • Matrix.single j i (1 : ℂ) := by
      ext a b
      simp only [Matrix.sum_apply, Fin.sum_univ_two]
      rcases qubit_eq_zero_or_one a with rfl | rfl <;> rcases qubit_eq_zero_or_one b with rfl | rfl <;> simp
    conv_lhs => rw [hDecomp]
    simp only [Fin.sum_univ_two, hAdd, hSmul, M]
    ring
  have hTr0 : M 0 0 + M 1 1 = 0 := by
    have h1 := hRepr 1
    rw [hOne] at h1
    simp only [Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm,
      mul_one, mul_zero, add_zero, zero_add] at h1
    exact h1.symm
  have hMne : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 := by
    by_contra h0; push_neg at h0
    rcases h0 with ⟨h00, h01, h10⟩
    have h11 : M 1 1 = 0 := by linear_combination hTr0 - h00
    obtain ⟨O₀, hO₀⟩ := hNe
    apply hO₀; rw [hRepr O₀]
    simp only [Fin.sum_univ_two, h00, h01, h10, h11, zero_mul, add_zero]
  have hDet0 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
    by_cases h01 : M 0 1 ≠ 0
    · let O₁ : QMat := M 0 1 • Matrix.single 0 0 1 - M 0 0 • Matrix.single 1 0 1
      let O₂ : QMat := M 0 1 • Matrix.single 0 1 1 - M 1 0 • Matrix.single 1 0 1
      have h1 : ψ O₁ = 0 := by
        simp only [O₁, hSub, hSmul]; change M 0 1 * M 0 0 - M 0 0 * M 0 1 = 0; ring
      have h2 : ψ O₂ = 0 := by
        simp only [O₂, hSub, hSmul]; change M 0 1 * M 1 0 - M 1 0 * M 0 1 = 0; ring
      have h12 := hKerMul O₁ O₂ h1 h2
      rw [hRepr] at h12
      simp only [O₁, O₂, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul, Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm,
        and_self, and_false, false_and, mul_zero, mul_one, sub_zero, zero_sub, zero_mul,
        add_zero, zero_add, neg_mul] at h12
      have hFac : M 0 1 * (M 0 1 * M 1 0 - M 0 0 * M 1 1) = 0 := by linear_combination h12
      exact neg_eq_zero.mp (by linear_combination (mul_eq_zero.mp hFac).resolve_left h01)
    · push_neg at h01
      by_cases h10 : M 1 0 ≠ 0
      · let O₁ : QMat := M 1 0 • Matrix.single 0 0 1 - M 0 0 • Matrix.single 0 1 1
        let O₂ : QMat := M 1 0 • Matrix.single 1 0 1 - M 0 1 • Matrix.single 0 1 1
        have h1 : ψ O₁ = 0 := by
          simp only [O₁, hSub, hSmul]; change M 1 0 * M 0 0 - M 0 0 * M 1 0 = 0; ring
        have h2 : ψ O₂ = 0 := by
          simp only [O₂, hSub, hSmul]; change M 1 0 * M 0 1 - M 0 1 * M 1 0 = 0; ring
        have h12 := hKerMul O₁ O₂ h1 h2
        rw [hRepr] at h12
        simp only [O₁, O₂, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
          smul_eq_mul, Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm,
          and_self, and_false, false_and, mul_zero, mul_one, sub_zero, zero_sub, zero_mul,
          add_zero, zero_add, neg_mul, h01] at h12
        have hFac : M 1 0 * (-(M 0 0 * M 1 1)) = 0 := by
          linear_combination -h12 - M 1 0 * M 0 0 * hTr0
        have h0011 : M 0 0 * M 1 1 = 0 := by linear_combination -(mul_eq_zero.mp hFac).resolve_left h10
        rw [h0011, h01, zero_mul, sub_zero]
      · push_neg at h10
        have h1 : ψ (Matrix.single 0 1 1) = 0 := h10
        have h2 : ψ (Matrix.single 1 0 1) = 0 := h01
        have h12 := hKerMul _ _ h1 h2
        rw [hRepr] at h12
        simp only [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two, ↓reduceIte,
          Fin.zero_ne_one, Fin.zero_ne_one.symm, and_self, and_false, false_and,
          mul_zero, mul_one, add_zero, zero_add] at h12
        have h00 : M 0 0 = 0 := by linear_combination h12
        exfalso; rcases hMne with h | h | h
        · exact h h00
        · exact h h01
        · exact h h10
  -- Construct orthonormal `ep ⊥ em` and `c ≠ 0` with `M i j = c * ep i * star (em j)`:
  by_cases hCol0 : M 0 0 ≠ 0 ∨ M 1 0 ≠ 0
  · let rSq : ℝ := Complex.normSq (M 0 0) + Complex.normSq (M 1 0)
    have hrPos : 0 < rSq := by
      rcases hCol0 with h | h
      · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h)
    let r : ℝ := Real.sqrt rSq
    have hrNe : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hrPos)
    have hrSqC : (r : ℂ) * (r : ℂ) = (rSq : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt hrPos.le : r * r = rSq)
    have hNormC : star (M 0 0) * M 0 0 + star (M 1 0) * M 1 0 = (rSq : ℂ) := by
      have h1 (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
        rw [mul_comm]; exact Complex.mul_conj z
      simp only [h1, rSq, Complex.ofReal_add]
    let ep : Qubit → ℂ := fun a => M a 0 / (r : ℂ)
    let em : Qubit → ℂ := fun a => if a = 0 then -star (ep 1) else star (ep 0)
    have hepNorm : ∑ a : Qubit, star (ep a) * ep a = 1 := by
      simp only [Fin.sum_univ_two, ep, star_div₀, Complex.star_def, Complex.conj_ofReal]
      change (star (M 0 0) / (r : ℂ)) * (M 0 0 / (r : ℂ)) +
        (star (M 1 0) / (r : ℂ)) * (M 1 0 / (r : ℂ)) = 1
      field_simp [hrNe]
      linear_combination hNormC - hrSqC
    have hemNorm : ∑ a : Qubit, star (em a) * em a = 1 := by
      simp only [Fin.sum_univ_two, em, ↓reduceIte, Fin.zero_ne_one.symm, star_neg, star_star,
        neg_mul, mul_neg, neg_neg]
      rw [← hepNorm, Fin.sum_univ_two]; ring
    have hOrth : ∑ a : Qubit, star (em a) * ep a = 0 := by
      simp only [Fin.sum_univ_two, em, ↓reduceIte, Fin.zero_ne_one.symm, star_neg, star_star]
      ring
    -- Find `c` from `M a 0 = c * ep a * star (em 0)` and `M a 1 = c * ep a * star (em 1)`:
    -- Since `star (em 0) = -ep 1 = -M 1 0 / r`, wait: if `M 1 0 = 0`, then `M 0 0 ≠ 0`, `M 1 1 = -M 0 0 ≠ 0`,
    -- contradicting `hDet0`! So `M 1 0 ≠ 0` ALWAYS when `hCol0` holds!
    have h10ne : M 1 0 ≠ 0 := by
      intro h10
      have h00 : M 0 0 ≠ 0 := hCol0.resolve_right (not_not.mpr h10)
      rw [h10, mul_zero, sub_zero] at hDet0
      have h11 : M 1 1 = -M 0 0 := by linear_combination hTr0
      rw [h11, mul_neg, neg_eq_zero] at hDet0
      exact h00 (mul_self_eq_zero.mp hDet0)
    let c : ℂ := -((r : ℂ) * (r : ℂ)) / M 1 0
    have hcNe : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hrNe hrNe)) h10ne
    have hMeq (i j : Qubit) : M i j = c * ep i * star (em j) := by
      rcases qubit_eq_zero_or_one i with rfl | rfl <;> rcases qubit_eq_zero_or_one j with rfl | rfl
      · simp only [em, ep, c, ↓reduceIte, star_neg, star_star]
        field_simp [hrNe, h10ne]
      · simp only [em, ep, c, Fin.zero_ne_one.symm, ↓reduceIte, star_star]
        field_simp [hrNe, h10ne]
        linear_combination -hDet0 + M 0 0 * hTr0
      · simp only [em, ep, c, ↓reduceIte, star_neg, star_star]
        field_simp [hrNe, h10ne]
      · simp only [em, ep, c, Fin.zero_ne_one.symm, ↓reduceIte, star_star]
        field_simp [hrNe, h10ne]
        linear_combination hTr0
    refine ⟨em, ep, c, hemNorm, hepNorm, hOrth, hcNe, fun O => ?_⟩
    rw [hRepr O]
    simp_rw [hMeq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · push_neg at hCol0
    rcases hCol0 with ⟨h00, h10⟩
    have h11 : M 1 1 = 0 := by linear_combination hTr0 - h00
    have h01 : M 0 1 ≠ 0 := by
      rcases hMne with h | h | h
      · exact (h h00).elim
      · exact h
      · exact (h h10).elim
    let ep : Qubit → ℂ := fun a => if a = 0 then 1 else 0
    let em : Qubit → ℂ := fun a => if a = 0 then 0 else 1
    refine ⟨em, ep, M 0 1, ?_, ?_, ?_, h01, fun O => ?_⟩
    · simp [em, Fin.sum_univ_two]
    · simp [ep]
    · simp [em, ep]
    · rw [hRepr O]
      simp [em, ep, Fin.sum_univ_two, h00, h10, h11]

/-- Helper 1 (`Step 1–2`): Under `ZeroOffPhaseA` and `hAllZ`, any active edge `{u, v}` of an Alice
gate `g` forces `g (q, m) (a, u) = em q * p a m` and `g (q, m) (a, v) = ep q * (c * pauliZ a a * p a m)`
with orthonormal `em ⊥ ep`, unit `|c| = 1`, and orthonormal `p 0 ⊥ p 1`. -/
private lemma c4b_hAllZ_edge_action
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hAllZ : ∀ (g : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA g ∈ ctx.G → u ≠ v →
      ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v = z • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (O₀ : QMat) (a₀ b₀ : Qubit) (u v : Bus B) (huv : u ≠ v)
    (hEntryNe : (gᴴ * (O₀ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a₀, u) (b₀, v) ≠ 0) :
    ∃ (em ep : Qubit → ℂ) (c : ℂ) (p : Qubit → Bus B → ℂ),
      (∑ a : Qubit, star (em a) * em a = 1) ∧
      (∑ a : Qubit, star (ep a) * ep a = 1) ∧
      (∑ a : Qubit, star (em a) * ep a = 0) ∧
      (star c * c = 1) ∧
      (∀ a b : Qubit, ∑ m : Bus B, star (p a m) * p b m = if a = b then 1 else 0) ∧
      (∀ q m a, g (q, m) (a, u) = em q * p a m) ∧
      (∀ q m a, g (q, m) (a, v) = ep q * (c * pauliZ a a * p a m)) := by
  have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgL
  have hHuv : h.H u v ≠ 0 := by
    intro h0
    have hZ := hZeroAll g hg O₀ u v huv h0
    exact hEntryNe (congrFun (congrFun hZ a₀) b₀)
  have hHvu : h.H v u ≠ 0 := by
    have h1 := congrFun (congrFun h.hermitian.eq v) u
    simp only [Matrix.conjTranspose_apply] at h1
    rw [← h1]; exact star_ne_zero.mpr hHuv
  -- Matching degree ≤ 1 on `{u, v}`:
  have hNoThird (k : Bus B) (hku : k ≠ u) (hkv : k ≠ v) : h.H u k = 0 ∧ h.H v k = 0 := by
    have hAux (x y : Bus B) (hxy : x ≠ y) (hHxy : h.H x y ≠ 0) (hkx : k ≠ x) (hky : k ≠ y) :
        h.H x k = 0 := by
      by_contra hne
      let c := compOf h.H h.hermitian x
      have hxM : x ∈ compSet h.H h.hermitian c := by simp [c, compSet]
      have hyM : y ∈ compSet h.H h.hermitian c := by
        have hEq := (compOf_eq_iff h.H h.hermitian x y).mpr (Relation.ReflTransGen.single ⟨hxy, hHxy⟩)
        simp [c, compSet, hEq.symm]
      have hkM : k ∈ compSet h.H h.hermitian c := by
        have hEq := (compOf_eq_iff h.H h.hermitian x k).mpr (Relation.ReflTransGen.single ⟨hkx.symm, hne⟩)
        simp [c, compSet, hEq.symm]
      have hSub : ({x, y, k} : Finset (Bus B)) ⊆ compSet h.H h.hermitian c := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hCard : ({x, y, k} : Finset (Bus B)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hky.symm]; simp [hxy, hkx.symm]
      have hLe := Finset.card_le_card hSub
      have hSm := h.small c
      omega
    exact ⟨hAux u v huv hHuv hku hkv, hAux v u huv.symm hHvu hkv hku⟩
  -- Step 1: Apply `c4b_m2_mul_ker_rank1` to `ψ O := (gᴴ (O ⊗ 1) g) (0, u) (0, v)`:
  let P (O : QMat) : SiteGate B := gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g
  have hP_one : P 1 = 1 := by simp only [P, Matrix.one_kronecker_one, Matrix.mul_one, hgL]
  have hP_add (O₁ O₂ : QMat) : P (O₁ + O₂) = P O₁ + P O₂ := by
    have hk : (O₁ + O₂) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) =
        (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) + (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
      ext ⟨a, i⟩ ⟨b, j⟩; simp [Matrix.kroneckerMap_apply, add_mul]
    simp only [P, hk, Matrix.mul_add, Matrix.add_mul]
  have hP_smul (c : ℂ) (O : QMat) : P (c • O) = c • P O := by
    have hk : (c • O) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) =
        c • (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
      ext ⟨a, i⟩ ⟨b, j⟩; simp [Matrix.kroneckerMap_apply, mul_assoc]
    simp only [P, hk, Matrix.mul_smul, Matrix.smul_mul]
  have hP_mul (O₁ O₂ : QMat) : P (O₁ * O₂) = P O₁ * P O₂ := by
    calc P (O₁ * O₂)
        = gᴴ * ((O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * g := by
          simp only [P, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = gᴴ * ((O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            ((g * gᴴ) * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))) * g := by
          rw [hgR, Matrix.one_mul]
      _ = P O₁ * P O₂ := by simp only [P, Matrix.mul_assoc]
  have hP_conj (O : QMat) : (P O)ᴴ = P Oᴴ := by
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
  let ψ (O : QMat) : ℂ := P O (0, u) (0, v)
  have hSite_eq_ψ (O : QMat) : siteBlock (P O) u v = ψ O • pauliZ := by
    obtain ⟨z, hz⟩ := hAllZ g O u v hg huv
    have hz00 := congrFun (congrFun hz 0) 0
    simp only [siteBlock, Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, mul_one] at hz00
    have hzEq : z = ψ O := hz00.symm
    rw [hzEq] at hz; exact hz
  have hRowZero_u (O : QMat) (h0 : ψ O = 0) (a b : Qubit) (k : Bus B) (hk : k ≠ u) :
      P O (a, u) (b, k) = 0 := by
    by_cases hkv : k = v
    · subst k
      have := hSite_eq_ψ O; rw [h0, zero_smul] at this
      exact congrFun (congrFun this a) b
    · exact congrFun (congrFun (hZeroAll g hg O u k hk.symm (hNoThird k hk hkv).1) a) b
  have hKerMul (O₁ O₂ : QMat) (h1 : ψ O₁ = 0) (h2 : ψ O₂ = 0) : ψ (O₁ * O₂) = 0 := by
    change P (O₁ * O₂) (0, u) (0, v) = 0
    rw [hP_mul, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = u
    · subst k; rw [hRowZero_u O₂ h2 q 0 v huv.symm, mul_zero]
    · rw [hRowZero_u O₁ h1 0 q k hk, zero_mul]
  have hψNe : ψ O₀ ≠ 0 := by
    intro h0
    have h1 := hSite_eq_ψ O₀; rw [h0, zero_smul] at h1
    exact hEntryNe (congrFun (congrFun h1 a₀) b₀)
  obtain ⟨em, ep, c, hemNorm, hepNorm, hOrth, hcNe, hψForm⟩ :=
    c4b_m2_mul_ker_rank1 ψ
      (fun O₁ O₂ => by simp only [ψ, hP_add, Matrix.add_apply])
      (fun c O => by simp only [ψ, hP_smul, Matrix.smul_apply, smul_eq_mul])
      (by simp only [ψ, hP_one, Matrix.one_apply_ne (show ((0 : Qubit), u) ≠ ((0 : Qubit), v) from fun e => huv (congrArg Prod.snd e))])
      hKerMul ⟨O₀, hψNe⟩
  -- Step 2: Extract `g |a, u⟩ = |em⟩ ⊗ p a`, `g |a, v⟩ = c * (-1)^a |ep⟩ ⊗ p a` with `|c| = 1`!
  let Pem : QMat := fun a b => em a * star (em b)
  let Pep : QMat := fun a b => ep a * star (ep b)
  let Emp : QMat := fun a b => em a * star (ep b)
  let Epm : QMat := fun a b => ep a * star (em b)
  have hOrth' : ∑ a : Qubit, star (ep a) * em a = 0 := by
    have h1 := congrArg star hOrth
    simpa [star_sum, star_mul', star_star, mul_comm] using h1
  have hPem_add_Pep : Pem + Pep = 1 := by
    -- Any 2 orthonormal vectors in `ℂ²` form a resolution of the identity:
    have hDet : ∃ θ : ℂ, star θ * θ = 1 ∧ ep 0 = θ * (-star (em 1)) ∧ ep 1 = θ * star (em 0) := by
      let v0 : ℂ := -star (em 1)
      let v1 : ℂ := star (em 0)
      have hvNorm : star v0 * v0 + star v1 * v1 = 1 := by
        simp only [v0, v1, star_neg, star_star, neg_mul, mul_neg, neg_neg]
        rw [← hemNorm, Fin.sum_univ_two]; ring
      let θ : ℂ := star v0 * ep 0 + star v1 * ep 1
      have hOrthEq : star (em 0) * ep 0 + star (em 1) * ep 1 = 0 := by
        simpa [Fin.sum_univ_two] using hOrth
      have hemNorm' : star (em 0) * em 0 + star (em 1) * em 1 = 1 := by
        simpa [Fin.sum_univ_two] using hemNorm
      have hep0 : ep 0 = θ * v0 := by
        simp only [θ, v0, v1, star_neg, star_star]
        linear_combination -ep 0 * hemNorm' + em 0 * hOrthEq
      have hep1 : ep 1 = θ * v1 := by
        simp only [θ, v0, v1, star_neg, star_star]
        linear_combination -ep 1 * hemNorm' + em 1 * hOrthEq
      have hθUnit : star θ * θ = 1 := by
        have h1 : star (ep 0) * ep 0 + star (ep 1) * ep 1 = 1 := by
          simpa [Fin.sum_univ_two] using hepNorm
        rw [hep0, hep1] at h1
        simp only [star_mul'] at h1
        linear_combination h1 - star θ * θ * hvNorm
      exact ⟨θ, hθUnit, hep0, hep1⟩
    obtain ⟨θ, hθ, hep0, hep1⟩ := hDet
    ext a b
    simp only [Matrix.add_apply, Pem, Pep, Matrix.one_apply]
    rcases qubit_eq_zero_or_one a with rfl | rfl <;> rcases qubit_eq_zero_or_one b with rfl | rfl
    · simp only [↓reduceIte, hep0, star_mul', star_neg, star_star]
      have h1 : star (em 0) * em 0 + star (em 1) * em 1 = 1 := by simpa [Fin.sum_univ_two] using hemNorm
      linear_combination h1 + em 1 * star (em 1) * hθ
    · simp only [Fin.zero_ne_one, ↓reduceIte, hep0, hep1, star_mul', star_star]
      linear_combination -em 0 * star (em 1) * hθ
    · simp only [Fin.zero_ne_one.symm, ↓reduceIte, hep0, hep1, star_mul', star_neg, star_star]
      linear_combination -em 1 * star (em 0) * hθ
    · simp only [↓reduceIte, hep1, star_mul', star_star]
      have h1 : star (em 0) * em 0 + star (em 1) * em 1 = 1 := by simpa [Fin.sum_univ_two] using hemNorm
      linear_combination h1 + em 0 * star (em 0) * hθ
  have hPem_H : Pemᴴ = Pem := by ext a b; simp [Pem, Matrix.conjTranspose_apply, mul_comm]
  have hPep_H : Pepᴴ = Pep := by ext a b; simp [Pep, Matrix.conjTranspose_apply, mul_comm]
  have hEmp_H : Empᴴ = Epm := by ext a b; simp [Emp, Epm, Matrix.conjTranspose_apply, mul_comm]
  have hPem_Emp : Pem * Emp = Emp := by
    ext a b; simp only [Matrix.mul_apply, Pem, Emp]
    calc ∑ k, em a * star (em k) * (em k * star (ep b))
        = em a * (∑ k, star (em k) * em k) * star (ep b) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = em a * star (ep b) := by rw [hemNorm, mul_one]
  have hEmp_Pep : Emp * Pep = Emp := by
    ext a b; simp only [Matrix.mul_apply, Emp, Pep]
    calc ∑ k, em a * star (ep k) * (ep k * star (ep b))
        = em a * (∑ k, star (ep k) * ep k) * star (ep b) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = em a * star (ep b) := by rw [hepNorm, mul_one]
  have hEmp_Epm : Emp * Epm = Pem := by
    ext a b; simp only [Matrix.mul_apply, Emp, Epm, Pem]
    calc ∑ k, em a * star (ep k) * (ep k * star (em b))
        = em a * (∑ k, star (ep k) * ep k) * star (em b) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = em a * star (em b) := by rw [hepNorm, mul_one]
  have hψ_Pem : ψ Pem = 0 := by
    rw [hψForm Pem]
    have h0 : ∑ a : Qubit, ∑ b : Qubit, star (em a) * Pem a b * ep b = 0 := by
      calc ∑ a, ∑ b, star (em a) * (em a * star (em b)) * ep b
          = (∑ a, star (em a) * em a) * (∑ b, star (em b) * ep b) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = 0 := by rw [hemNorm, hOrth, mul_zero]
    rw [h0, mul_zero]
  have hψ_Pep : ψ Pep = 0 := by
    have := congrArg ψ hPem_add_Pep
    rw [show ψ (Pem + Pep) = ψ Pem + ψ Pep from by simp only [ψ, hP_add, Matrix.add_apply],
      show ψ 1 = 0 from by simp only [ψ, hP_one, Matrix.one_apply_ne (show ((0 : Qubit), u) ≠ ((0 : Qubit), v) from fun e => huv (congrArg Prod.snd e))],
      hψ_Pem, zero_add] at this
    exact this
  have hψ_Emp : ψ Emp = c := by
    rw [hψForm Emp]
    have h1 : ∑ a : Qubit, ∑ b : Qubit, star (em a) * Emp a b * ep b = 1 := by
      calc ∑ a, ∑ b, star (em a) * (em a * star (ep b)) * ep b
          = (∑ a, star (em a) * em a) * (∑ b, star (ep b) * ep b) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = 1 := by rw [hemNorm, hepNorm, mul_one]
    rw [h1, mul_one]
  have hColZero_v (O : QMat) (hOh : Oᴴ = O) (h0 : ψ O = 0) (a b : Qubit) (k : Bus B) (hk : k ≠ v) :
      P O (a, k) (b, v) = 0 := by
    by_cases hku : k = u
    · subst k
      have := hSite_eq_ψ O; rw [h0, zero_smul] at this
      exact congrFun (congrFun this a) b
    · have h1 := hZeroAll g hg O v k hk.symm (hNoThird k hku hk).2
      have hPh : (P O)ᴴ = P O := by rw [hP_conj, hOh]
      have hEntry : P O (a, k) (b, v) = star (P O (b, v) (a, k)) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hPh (a, k)) (b, v)).symm
      have h1' : P O (b, v) (a, k) = 0 := congrFun (congrFun h1 b) a
      rw [hEntry, h1', star_zero]
  have hPem_uu : siteBlock (P Pem) u u = 1 := by
    have hBlk : siteBlock (P Pem) u u * (c • pauliZ) = c • pauliZ := by
      ext a b
      have h1 : P (Pem * Emp) (a, u) (b, v) = (P Pem * P Emp) (a, u) (b, v) := by rw [hP_mul]
      rw [hPem_Emp] at h1
      have hL : P Emp (a, u) (b, v) = (c • pauliZ) a b := by
        have := hSite_eq_ψ Emp; rw [hψ_Emp] at this; exact congrFun (congrFun this a) b
      rw [hL, Matrix.mul_apply, Fintype.sum_prod_type] at h1
      have hR : ∑ q : Qubit, ∑ k : Bus B, P Pem (a, u) (q, k) * P Emp (q, k) (b, v) =
          (siteBlock (P Pem) u u * (c • pauliZ)) a b := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single u]
        · have h2 : P Emp (q, u) (b, v) = (c • pauliZ) q b := by
            have := hSite_eq_ψ Emp; rw [hψ_Emp] at this; exact congrFun (congrFun this q) b
          rw [h2]
        · intro k _ hk; rw [hRowZero_u Pem hψ_Pem a q k hk, zero_mul]
        · intro hu; exact (hu (Finset.mem_univ u)).elim
      rw [hR] at h1; exact h1.symm
    have hZ : (siteBlock (P Pem) u u * (c • pauliZ)) * (c⁻¹ • pauliZ) = (c • pauliZ) * (c⁻¹ • pauliZ) :=
      congrArg (· * (c⁻¹ • pauliZ)) hBlk
    simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliZ_sq',
      inv_mul_cancel₀ hcNe, one_smul, Matrix.mul_one] at hZ
    exact hZ
  have hPep_vv : siteBlock (P Pep) v v = 1 := by
    have hBlk : (c • pauliZ) * siteBlock (P Pep) v v = c • pauliZ := by
      ext a b
      have h1 : P (Emp * Pep) (a, u) (b, v) = (P Emp * P Pep) (a, u) (b, v) := by rw [hP_mul]
      rw [hEmp_Pep] at h1
      have hL : P Emp (a, u) (b, v) = (c • pauliZ) a b := by
        have := hSite_eq_ψ Emp; rw [hψ_Emp] at this; exact congrFun (congrFun this a) b
      rw [hL, Matrix.mul_apply, Fintype.sum_prod_type] at h1
      have hR : ∑ q : Qubit, ∑ k : Bus B, P Emp (a, u) (q, k) * P Pep (q, k) (b, v) =
          ((c • pauliZ) * siteBlock (P Pep) v v) a b := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single v]
        · have h2 : P Emp (a, u) (q, v) = (c • pauliZ) a q := by
            have := hSite_eq_ψ Emp; rw [hψ_Emp] at this; exact congrFun (congrFun this a) q
          rw [h2]
        · intro k _ hk; rw [hColZero_v Pep hPep_H hψ_Pep q b k hk, mul_zero]
        · intro hv; exact (hv (Finset.mem_univ v)).elim
      rw [hR] at h1; exact h1.symm
    have hZ : (c⁻¹ • pauliZ) * ((c • pauliZ) * siteBlock (P Pep) v v) = (c⁻¹ • pauliZ) * (c • pauliZ) :=
      congrArg ((c⁻¹ • pauliZ) * ·) hBlk
    simp only [← Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliZ_sq',
      mul_inv_cancel₀ hcNe, one_smul, Matrix.one_mul] at hZ
    exact hZ
  -- From `siteBlock (P Pem) u u = 1` and `P Pem + P Pep = 1`, derive `g (q, m) (a, u) = em q * p a m`!
  let p : Qubit → Bus B → ℂ := fun a m => ∑ q : Qubit, star (em q) * g (q, m) (a, u)
  let qv : Qubit → Bus B → ℂ := fun a m => ∑ q : Qubit, star (ep q) * g (q, m) (a, v)
  have hProjZero (x : Bus B) (vec : Qubit → ℂ) (O : QMat) (hOdef : ∀ a b, O a b = vec a * star (vec b))
      (hO0 : siteBlock (P O) x x = 0) (a : Qubit) (m : Bus B) :
      ∑ q : Qubit, star (vec q) * g (q, m) (a, x) = 0 := by
    have hDiag : P O (a, x) (a, x) = 0 := congrFun (congrFun hO0 a) a
    have hSum : P O (a, x) (a, x) =
        ∑ k : Bus B, star (∑ q : Qubit, star (vec q) * g (q, k) (a, x)) *
          (∑ q : Qubit, star (vec q) * g (q, k) (a, x)) := by
      change (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, x) (a, x) = _
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hStep (q2 : Qubit) (k : Bus B) :
          (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a, x) (q2, k) =
          ∑ q1 : Qubit, star (g (q1, k) (a, x)) * O q1 q2 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q1 _ => ?_
        rw [Finset.sum_eq_single k]
        · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
        · intro l _ hl; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hl]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      have hStep' : ∑ q2 : Qubit, ∑ k : Bus B,
            (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a, x) (q2, k) * g (q2, k) (a, x) =
          ∑ q2 : Qubit, ∑ k : Bus B,
            (∑ q1 : Qubit, star (g (q1, k) (a, x)) * O q1 q2) * g (q2, k) (a, x) :=
        Finset.sum_congr rfl fun q2 _ => Finset.sum_congr rfl fun k _ => by rw [hStep]
      rw [hStep', Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hOdef, Fin.sum_univ_two, star_add, star_mul', star_star]
      ring
    rw [hSum] at hDiag
    have hRe := congrArg Complex.re hDiag
    simp only [Complex.zero_re, Complex.re_sum, star_mul_self_re'] at hRe
    have hEvery := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp hRe m (Finset.mem_univ m)
    exact Complex.normSq_eq_zero.mp hEvery
  have hPep_uu : siteBlock (P Pep) u u = 0 := by
    have h1 : siteBlock (P Pem) u u + siteBlock (P Pep) u u = 1 := by
      ext a b
      have hAdd1 : P Pem + P Pep = 1 := by rw [← hP_add, hPem_add_Pep, hP_one]
      have := congrFun (congrFun hAdd1 (a, u)) (b, u)
      simpa [siteBlock, Matrix.add_apply, Matrix.one_apply] using this
    rw [hPem_uu] at h1
    have h2 : siteBlock (P Pep) u u = 1 - 1 := eq_sub_of_add_eq' h1
    simpa using h2
  have hPem_vv : siteBlock (P Pem) v v = 0 := by
    have h1 : siteBlock (P Pem) v v + siteBlock (P Pep) v v = 1 := by
      ext a b
      have hAdd1 : P Pem + P Pep = 1 := by rw [← hP_add, hPem_add_Pep, hP_one]
      have := congrFun (congrFun hAdd1 (a, v)) (b, v)
      simpa [siteBlock, Matrix.add_apply, Matrix.one_apply] using this
    rw [hPep_vv] at h1
    have h2 : siteBlock (P Pem) v v = 1 - 1 := eq_sub_of_add_eq h1
    simpa using h2
  have hg_u (q : Qubit) (m : Bus B) (a : Qubit) : g (q, m) (a, u) = em q * p a m := by
    have hZero := hProjZero u ep Pep (fun _ _ => rfl) hPep_uu a m
    have hId : g (q, m) (a, u) = ∑ r : Qubit, (Pem + Pep) q r * g (r, m) (a, u) := by
      rw [hPem_add_Pep, Finset.sum_eq_single q]
      · simp
      · intro r _ hr; simp [Matrix.one_apply_ne (Ne.symm hr)]
      · intro hq; exact (hq (Finset.mem_univ q)).elim
    rw [hId]
    simp only [Matrix.add_apply, Pem, Pep, add_mul, Finset.sum_add_distrib, p]
    have h1 : ∑ r : Qubit, em q * star (em r) * g (r, m) (a, u) =
        em q * ∑ r : Qubit, star (em r) * g (r, m) (a, u) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    have h2 : ∑ r : Qubit, ep q * star (ep r) * g (r, m) (a, u) = 0 := by
      calc ∑ r, ep q * star (ep r) * g (r, m) (a, u)
          = ep q * ∑ r, star (ep r) * g (r, m) (a, u) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := by rw [hZero, mul_zero]
    rw [h1, h2, add_zero]
  have hg_v (q : Qubit) (m : Bus B) (a : Qubit) : g (q, m) (a, v) = ep q * qv a m := by
    have hZero := hProjZero v em Pem (fun _ _ => rfl) hPem_vv a m
    have hId : g (q, m) (a, v) = ∑ r : Qubit, (Pem + Pep) q r * g (r, m) (a, v) := by
      rw [hPem_add_Pep, Finset.sum_eq_single q]
      · simp
      · intro r _ hr; simp [Matrix.one_apply_ne (Ne.symm hr)]
      · intro hq; exact (hq (Finset.mem_univ q)).elim
    rw [hId]
    simp only [Matrix.add_apply, Pem, Pep, add_mul, Finset.sum_add_distrib, qv]
    have h1 : ∑ r : Qubit, em q * star (em r) * g (r, m) (a, v) = 0 := by
      calc ∑ r, em q * star (em r) * g (r, m) (a, v)
          = em q * ∑ r, star (em r) * g (r, m) (a, v) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := by rw [hZero, mul_zero]
    have h2 : ∑ r : Qubit, ep q * star (ep r) * g (r, m) (a, v) =
        ep q * ∑ r, star (ep r) * g (r, m) (a, v) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [h1, h2, zero_add]
  have hp_orth (a b : Qubit) : ∑ m : Bus B, star (p a m) * p b m = if a = b then 1 else 0 := by
    have h1 := congrFun (congrFun hgL (a, u)) (b, u)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
    simp_rw [Matrix.conjTranspose_apply, hg_u, star_mul'] at h1
    have h2 : (∑ q : Qubit, ∑ m : Bus B, star (em q) * star (p a m) * (em q * p b m)) =
        (∑ q : Qubit, star (em q) * em q) * ∑ m : Bus B, star (p a m) * p b m := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [h2, hemNorm, one_mul] at h1
    simpa [Matrix.one_apply] using h1
  have hqv_orth (a b : Qubit) : ∑ m : Bus B, star (qv a m) * qv b m = if a = b then 1 else 0 := by
    have h1 := congrFun (congrFun hgL (a, v)) (b, v)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
    simp_rw [Matrix.conjTranspose_apply, hg_v, star_mul'] at h1
    have h2 : (∑ q : Qubit, ∑ m : Bus B, star (ep q) * star (qv a m) * (ep q * qv b m)) =
        (∑ q : Qubit, star (ep q) * ep q) * ∑ m : Bus B, star (qv a m) * qv b m := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [h2, hepNorm, one_mul] at h1
    simpa [Matrix.one_apply] using h1
  have hp_qv_inner (a b : Qubit) : ∑ m : Bus B, star (p a m) * qv b m = c * pauliZ a b := by
    have h1 : P Emp (a, u) (b, v) = c * pauliZ a b := by
      have := hSite_eq_ψ Emp; rw [hψ_Emp] at this
      simpa [siteBlock, Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun this a) b
    rw [← h1]
    change _ = (gᴴ * (Emp ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, u) (b, v)
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hStep (q2 : Qubit) (m : Bus B) :
        (gᴴ * (Emp ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a, u) (q2, m) =
        star (p a m) * star (ep q2) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hInner (q1 : Qubit) : ∑ l : Bus B, gᴴ (a, u) (q1, l) * (Emp ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (q1, l) (q2, m) =
          star (em q1) * star (p a m) * (em q1 * star (ep q2)) := by
        rw [Finset.sum_eq_single m]
        · simp only [Matrix.conjTranspose_apply, hg_u, star_mul', Matrix.kroneckerMap_apply,
            Matrix.one_apply_eq, mul_one, Emp]
        · intro l _ hl; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hl]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      simp_rw [hInner]
      calc ∑ q1, star (em q1) * star (p a m) * (em q1 * star (ep q2))
          = (∑ q1, star (em q1) * em q1) * (star (p a m) * star (ep q2)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q1 _ => by ring
        _ = star (p a m) * star (ep q2) := by rw [hemNorm, one_mul]
    have hStep' : ∑ q2 : Qubit, ∑ m : Bus B,
          (gᴴ * (Emp ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a, u) (q2, m) * g (q2, m) (b, v) =
        ∑ q2 : Qubit, ∑ m : Bus B, star (p a m) * star (ep q2) * (ep q2 * qv b m) :=
      Finset.sum_congr rfl fun q2 _ => Finset.sum_congr rfl fun m _ => by rw [hStep, hg_v]
    rw [hStep']
    symm
    calc ∑ q2, ∑ m, star (p a m) * star (ep q2) * (ep q2 * qv b m)
        = (∑ q2, star (ep q2) * ep q2) * ∑ m, star (p a m) * qv b m := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q2 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ m, star (p a m) * qv b m := by rw [hepNorm, one_mul]
  -- Deduce `star c * c = 1` from `P (Emp * Epm) (0, u) (0, u) = 1`:
  have hcUnit : star c * c = 1 := by
    have hEmp_uu : ∀ q1 q2, P Emp (q1, u) (q2, u) = 0 := by
      intro q1 q2
      change (gᴴ * (Emp ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (q1, u) (q2, u) = 0
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hStep (q' : Qubit) (m : Bus B) :
          (gᴴ * (Emp ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (q1, u) (q', m) =
          star (p q1 m) * star (ep q') := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hIn (r : Qubit) : ∑ l : Bus B, gᴴ (q1, u) (r, l) * (Emp ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (r, l) (q', m) =
            star (em r) * star (p q1 m) * (em r * star (ep q')) := by
          rw [Finset.sum_eq_single m]
          · simp only [Matrix.conjTranspose_apply, hg_u, star_mul', Matrix.kroneckerMap_apply,
              Matrix.one_apply_eq, mul_one, Emp]
          · intro l _ hl; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hl]
          · intro hm; exact (hm (Finset.mem_univ m)).elim
        simp_rw [hIn]
        calc ∑ r, star (em r) * star (p q1 m) * (em r * star (ep q'))
            = (∑ r, star (em r) * em r) * (star (p q1 m) * star (ep q')) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
          _ = star (p q1 m) * star (ep q') := by rw [hemNorm, one_mul]
      have hStep' : ∑ q' : Qubit, ∑ m : Bus B,
            (gᴴ * (Emp ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (q1, u) (q', m) * g (q', m) (q2, u) =
          ∑ q' : Qubit, ∑ m : Bus B, star (p q1 m) * star (ep q') * (em q' * p q2 m) :=
        Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun m _ => by rw [hStep, hg_u]
      rw [hStep']
      calc ∑ q', ∑ m, star (p q1 m) * star (ep q') * (em q' * p q2 m)
          = (∑ q', star (ep q') * em q') * ∑ m, star (p q1 m) * p q2 m := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q' _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        _ = 0 := by rw [hOrth', zero_mul]
    have h1 : P (Emp * Epm) (0, u) (0, u) = (P Emp * P Epm) (0, u) (0, u) := by rw [hP_mul]
    rw [hEmp_Epm] at h1
    have hL : P Pem (0, u) (0, u) = 1 := by simpa [siteBlock] using congrFun (congrFun hPem_uu 0) 0
    rw [hL, Matrix.mul_apply, Fintype.sum_prod_type] at h1
    have hR : ∑ q : Qubit, ∑ k : Bus B, P Emp (0, u) (q, k) * P Epm (q, k) (0, u) = star c * c := by
      have hK (q : Qubit) : ∑ k : Bus B, P Emp (0, u) (q, k) * P Epm (q, k) (0, u) =
          P Emp (0, u) (q, v) * P Epm (q, v) (0, u) := by
        rw [Finset.sum_eq_single v]
        · intro k _ hkv
          by_cases hku : k = u
          · subst k; rw [hEmp_uu, zero_mul]
          · have hZ0 : P Emp (0, u) (q, k) = 0 :=
              congrFun (congrFun (hZeroAll g hg Emp u k (Ne.symm hku) (hNoThird k hku hkv).1) 0) q
            rw [hZ0, zero_mul]
        · intro hv; exact (hv (Finset.mem_univ v)).elim
      simp_rw [hK]
      have hEpm_eq (q : Qubit) : P Epm (q, v) (0, u) = star (P Emp (0, u) (q, v)) := by
        have := congrFun (congrFun (hP_conj Emp) (q, v)) (0, u)
        rw [hEmp_H] at this; simpa [Matrix.conjTranspose_apply] using this.symm
      have hEmp_val (q : Qubit) : P Emp (0, u) (q, v) = c * pauliZ 0 q := by
        have := hSite_eq_ψ Emp; rw [hψ_Emp] at this
        simpa [siteBlock, Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun this 0) q
      simp only [hEpm_eq, hEmp_val, Fin.sum_univ_two, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, star_zero, add_zero, mul_comm]
    rw [hR] at h1; exact h1.symm
  have hqv_eq (a : Qubit) (m : Bus B) : qv a m = (c * pauliZ a a) * p a m := by
    have hSq : ∑ k : Bus B, star (qv a k - (c * pauliZ a a) * p a k) * (qv a k - (c * pauliZ a a) * p a k) = 0 := by
      have hZa2 : star (pauliZ a a) * pauliZ a a = 1 := by
        rcases qubit_eq_zero_or_one a with rfl | rfl <;> simp [pauliZ]
      have hExp : ∑ k : Bus B, star (qv a k - (c * pauliZ a a) * p a k) * (qv a k - (c * pauliZ a a) * p a k) =
          (∑ k, star (qv a k) * qv a k)
          - (c * pauliZ a a) * star (∑ k, star (p a k) * qv a k)
          - star (c * pauliZ a a) * (∑ k, star (p a k) * qv a k)
          + (star (c * pauliZ a a) * (c * pauliZ a a)) * (∑ k, star (p a k) * p a k) := by
        simp only [star_sub, star_mul', sub_mul, mul_sub, Finset.sum_sub_distrib,
          Finset.mul_sum, star_sum, star_star]
        have hS1 : ∑ k, star (qv a k) * (c * pauliZ a a * p a k) =
            ∑ k, c * pauliZ a a * (p a k * star (qv a k)) :=
          Finset.sum_congr rfl fun k _ => by ring
        have hS2 : ∑ k, star c * star (pauliZ a a) * star (p a k) * qv a k =
            ∑ k, star c * star (pauliZ a a) * (star (p a k) * qv a k) :=
          Finset.sum_congr rfl fun k _ => by ring
        have hS3 : ∑ k, star c * star (pauliZ a a) * star (p a k) * (c * pauliZ a a * p a k) =
            ∑ k, star c * star (pauliZ a a) * (c * pauliZ a a) * (star (p a k) * p a k) :=
          Finset.sum_congr rfl fun k _ => by ring
        rw [hS1, hS2, hS3]; ring
      rw [hExp, hqv_orth a a, hp_orth a a, hp_qv_inner a a, if_pos rfl]
      simp only [star_mul']
      linear_combination -(star c * c) * hZa2 - hcUnit
    have hRe := congrArg Complex.re hSq
    simp only [Complex.zero_re, Complex.re_sum, star_mul_self_re'] at hRe
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp hRe m (Finset.mem_univ m)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h0)
  exact ⟨em, ep, c, p, hemNorm, hepNorm, hOrth, hcUnit, hp_orth, hg_u,
    fun q m a => by rw [hg_v, hqv_eq]⟩

/-- Helper 2 (`Step 3–4`): Given the edge action from `c4b_hAllZ_edge_action`, adjoint `hAllZ`,
`pop_u(gᴴ) ∈ StrictB2L h.H`, and `ZeroOffPhaseA` lock `p 0` and `p 1` to single basis vertices
`r0 ≠ s0` with `h.H r0 s0 ≠ 0` and `r0.1 ≠ s0.1`, and lock `em, ep` to distinct computational basis
vectors `q0 ≠ q1`. -/
private lemma c4b_hAllZ_support_lock
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hNotP00 : ¬ ClockP00 ctx) (hNotP11 : ¬ ClockP11 ctx)
    (hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hAllZ : ∀ (g : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA g ∈ ctx.G → u ≠ v →
      ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v = z • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (u v : Bus B) (huv : u ≠ v)
    (em ep : Qubit → ℂ) (c : ℂ) (p : Qubit → Bus B → ℂ)
    (hemNorm : ∑ a : Qubit, star (em a) * em a = 1)
    (hepNorm : ∑ a : Qubit, star (ep a) * ep a = 1)
    (hOrth : ∑ a : Qubit, star (em a) * ep a = 0)
    (hcUnit : star c * c = 1)
    (hp_orth : ∀ a b : Qubit, ∑ m : Bus B, star (p a m) * p b m = if a = b then 1 else 0)
    (hg_u : ∀ q m a, g (q, m) (a, u) = em q * p a m)
    (hg_v : ∀ q m a, g (q, m) (a, v) = ep q * (c * pauliZ a a * p a m)) :
    ∃ (r0 s0 : Bus B) (q0 q1 : Qubit) (σ : ℂ),
      (σ = 1 ∨ σ = -1) ∧
      q0 = (if σ = 1 then 0 else 1) ∧ q1 = (if σ = 1 then 1 else 0) ∧ q0 ≠ q1 ∧
      h.H r0 s0 ≠ 0 ∧ r0.1 ≠ s0.1 ∧
      (∀ m, m ≠ r0 → p 0 m = 0) ∧ (∀ m, m ≠ s0 → p 1 m = 0) ∧
      star (p 0 r0) * p 0 r0 = 1 ∧ star (p 1 s0) * p 1 s0 = 1 ∧
      p 1 r0 = 0 ∧ p 0 s0 = 0 ∧
      (∀ a, a ≠ q0 → em a = 0) ∧ (∀ a, a ≠ q1 → ep a = 0) ∧
      star (em q0) * em q0 = 1 ∧ star (ep q1) * ep q1 = 1 := by
  have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  let Pem : QMat := fun a b => em a * star (em b)
  let Pep : QMat := fun a b => ep a * star (ep b)
  have hOrth' : ∑ a : Qubit, star (ep a) * em a = 0 := by
    have h1 := congrArg star hOrth
    simpa [star_sum, star_mul', star_star, mul_comm] using h1
  have hPem_add_Pep : Pem + Pep = 1 := by
    have hDet : ∃ θ : ℂ, star θ * θ = 1 ∧ ep 0 = θ * (-star (em 1)) ∧ ep 1 = θ * star (em 0) := by
      let v0 : ℂ := -star (em 1)
      let v1 : ℂ := star (em 0)
      have hvNorm : star v0 * v0 + star v1 * v1 = 1 := by
        simp only [v0, v1, star_neg, star_star, neg_mul, mul_neg, neg_neg]
        rw [← hemNorm, Fin.sum_univ_two]; ring
      let θ : ℂ := star v0 * ep 0 + star v1 * ep 1
      have hOrthEq : star (em 0) * ep 0 + star (em 1) * ep 1 = 0 := by
        simpa [Fin.sum_univ_two] using hOrth
      have hemNorm' : star (em 0) * em 0 + star (em 1) * em 1 = 1 := by
        simpa [Fin.sum_univ_two] using hemNorm
      have hep0 : ep 0 = θ * v0 := by
        simp only [θ, v0, v1, star_neg, star_star]
        linear_combination -ep 0 * hemNorm' + em 0 * hOrthEq
      have hep1 : ep 1 = θ * v1 := by
        simp only [θ, v0, v1, star_neg, star_star]
        linear_combination -ep 1 * hemNorm' + em 1 * hOrthEq
      have hθUnit : star θ * θ = 1 := by
        have h1 : star (ep 0) * ep 0 + star (ep 1) * ep 1 = 1 := by
          simpa [Fin.sum_univ_two] using hepNorm
        rw [hep0, hep1] at h1
        simp only [star_mul'] at h1
        linear_combination h1 - star θ * θ * hvNorm
      exact ⟨θ, hθUnit, hep0, hep1⟩
    obtain ⟨θ, hθ, hep0, hep1⟩ := hDet
    ext a b
    simp only [Matrix.add_apply, Pem, Pep, Matrix.one_apply]
    rcases qubit_eq_zero_or_one a with rfl | rfl <;> rcases qubit_eq_zero_or_one b with rfl | rfl
    · simp only [↓reduceIte, hep0, star_mul', star_neg, star_star]
      have h1 : star (em 0) * em 0 + star (em 1) * em 1 = 1 := by simpa [Fin.sum_univ_two] using hemNorm
      linear_combination h1 + em 1 * star (em 1) * hθ
    · simp only [Fin.zero_ne_one, ↓reduceIte, hep0, hep1, star_mul', star_star]
      linear_combination -em 0 * star (em 1) * hθ
    · simp only [Fin.zero_ne_one.symm, ↓reduceIte, hep0, hep1, star_mul', star_neg, star_star]
      linear_combination -em 1 * star (em 0) * hθ
    · simp only [↓reduceIte, hep1, star_mul', star_star]
      have h1 : star (em 0) * em 0 + star (em 1) * em 1 = 1 := by simpa [Fin.sum_univ_two] using hemNorm
      linear_combination h1 + em 0 * star (em 0) * hθ
  -- First, `pop_u(gᴴ) = ⟨em|ρ_A|em⟩ • (|p 0⟩⟨p 0| + |p 1⟩⟨p 1|) ∈ StrictB2L h.H`:
  have hPp_in_L : InStrictB2L h.H (fun i j => p 0 i * star (p 0 j) + p 1 i * star (p 1 j)) := by
    have hEmRho : (∑ a : Qubit, ∑ b : Qubit, star (em a) * (∑ y : Qubit, ctx.ω.matrix (a, y) (b, y)) * em b) ≠ 0 := by
      intro hZero
      have hQuadEq (q : Qubit) :
          let v : Path → ℂ := fun ab => if ab.2 = q then em ab.1 else 0
          star v ⬝ᵥ (ctx.ω.matrix *ᵥ v) =
            ∑ a : Qubit, ∑ b : Qubit, star (em a) * ctx.ω.matrix (a, q) (b, q) * em b := by
        intro v
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm]; rw [Finset.sum_eq_single q]
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]; rw [Finset.sum_eq_single q]
          · simp only [v, ↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          · intro q' _ hq'; exact Finset.sum_eq_zero fun b _ => by simp [v, hq']
          · intro hq; exact (hq (Finset.mem_univ q)).elim
        · intro q' _ hq'; exact Finset.sum_eq_zero fun a _ => by simp [v, hq']
        · intro hq; exact (hq (Finset.mem_univ q)).elim
      have hAllY (y : Qubit) :
          (∑ a : Qubit, ∑ b : Qubit, star (em a) * ctx.ω.matrix (a, y) (b, y) * em b) = 0 := by
        have hNN (q : Qubit) : 0 ≤ (∑ a : Qubit, ∑ b : Qubit, star (em a) * ctx.ω.matrix (a, q) (b, q) * em b).re := by
          let v : Path → ℂ := fun ab => if ab.2 = q then em ab.1 else 0
          have hPos := Complex.le_def.mp (c4b_psd_nonneg ctx v)
          rw [← hQuadEq q]; exact hPos.1
        have hSum0 : ∑ q : Qubit, (∑ a : Qubit, ∑ b : Qubit, star (em a) * ctx.ω.matrix (a, q) (b, q) * em b).re = 0 := by
          rw [← Complex.re_sum]
          have hEq : (∑ q : Qubit, ∑ a : Qubit, ∑ b : Qubit, star (em a) * ctx.ω.matrix (a, q) (b, q) * em b) =
              ∑ a : Qubit, ∑ b : Qubit, star (em a) * (∑ q : Qubit, ctx.ω.matrix (a, q) (b, q)) * em b := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
          rw [hEq, hZero, Complex.zero_re]
        have hRe0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hNN q)).mp hSum0 y (Finset.mem_univ y)
        let v : Path → ℂ := fun ab => if ab.2 = y then em ab.1 else 0
        have hIm0 : (∑ a : Qubit, ∑ b : Qubit, star (em a) * ctx.ω.matrix (a, y) (b, y) * em b).im = 0 := by
          have hPos := Complex.le_def.mp (c4b_psd_nonneg ctx v)
          rw [← hQuadEq y]; exact hPos.2.symm
        exact Complex.ext hRe0 hIm0
      have hKerW (y : Qubit) (p1 : Path) : (∑ b : Qubit, ctx.ω.matrix p1 (b, y) * em b) = 0 := by
        let v : Path → ℂ := fun ab => if ab.2 = y then em ab.1 else 0
        have hQuad : star v ⬝ᵥ (ctx.ω.matrix *ᵥ v) = 0 := by rw [hQuadEq y, hAllY y]
        have hMul0 := c4b_psd_mulVec_eq_zero ctx v hQuad
        have hp1 := congrFun hMul0 p1
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at hp1
        rw [Finset.sum_comm, Finset.sum_eq_single y] at hp1
        · simpa [v] using hp1
        · intro q' _ hq'; exact Finset.sum_eq_zero fun b _ => by simp [v, hq']
        · intro hy; exact (hy (Finset.mem_univ y)).elim
      -- Now `1 : QMat` lies in `range(sliceA_r3 ctx.ω.matrix)` by `h.sliceA`:
      obtain ⟨OB, hOB⟩ := (h.sliceA (1 : QMat)).mpr rfl
      have h1 : (∑ a : Qubit, ∑ b : Qubit, star (em a) * (1 : QMat) a b * em b) = 1 := by
        simpa [Fin.sum_univ_two, Matrix.one_apply] using hemNorm
      rw [← hOB] at h1
      have h0 : (∑ a : Qubit, ∑ b : Qubit, star (em a) * sliceA_r3 ctx.ω.matrix OB a b * em b) = 0 := by
        simp only [sliceA_r3]
        calc ∑ a, ∑ b, star (em a) * (∑ y1, ∑ y2, ctx.ω.matrix (a, y1) (b, y2) * OB y2 y1) * em b
            = ∑ a, ∑ y1, ∑ y2, star (em a) * OB y2 y1 * (∑ b, ctx.ω.matrix (a, y1) (b, y2) * em b) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              simp only [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y1 _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y2 _ => ?_
              refine Finset.sum_congr rfl fun b _ => by ring
          _ = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun y1 _ =>
              Finset.sum_eq_zero fun y2 _ => by rw [hKerW y2 (a, y1), mul_zero]
      exact zero_ne_one (h0.symm.trans h1)
    apply mem_L_complex_of_ann_kern h.H h.diagonal_zero h.nonzero
    intro X hXdiag hXtr
    have hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T X := (h.kernel X).mpr ⟨hXdiag, hXtr⟩
    have hPop0 : Matrix.trace (compressedEffect ctx.ω.matrix (localLiftA gᴴ) u * X) = 0 :=
      (ctx.hAnn (localLiftA gᴴ) hgH X hXker).2 u
    rw [compressedEffect_trace_eq_diag_sum] at hPop0
    have hLift (U : SiteGate B) (x y : Path) (m₁ m₂ : Bus B) :
        localLiftA U (x, m₁) (y, m₂) = if x.2 = y.2 then U (x.1, m₁) (y.1, m₂) else 0 := by
      simp [localLiftA, agLayout, Matrix.kroneckerMap_apply, Matrix.one_apply]
    let Pp : CMatrix (Bus B) (Bus B) := fun i j => p 0 i * star (p 0 j) + p 1 i * star (p 1 j)
    let αEm : ℂ := ∑ a : Qubit, ∑ b : Qubit, star (em a) * (∑ y : Qubit, ctx.ω.matrix (a, y) (b, y)) * em b
    have hExp : (∑ q : Path, (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (q, u) (q, u)) =
        αEm * (Pp * X).trace := by
      rw [Fintype.sum_prod_type]
      have hTerm (c' y : Qubit) :
          (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) ((c', y), u) ((c', y), u) =
          (∑ a : Qubit, ∑ b : Qubit, star (em a) * ctx.ω.matrix (a, y) (b, y) * em b) *
            ∑ i : Bus B, ∑ j : Bus B, p c' i * star (p c' j) * X j i := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        have hY2 : ∑ y2 : Qubit, ∑ b : Qubit, ∑ i : Bus B,
            (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)) ((c', y), u) ((b, y2), i) *
              (localLiftA gᴴ)ᴴ ((b, y2), i) ((c', y), u) =
            ∑ b : Qubit, ∑ i : Bus B,
              (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)) ((c', y), u) ((b, y), i) * (em b * p c' i) := by
          rw [Finset.sum_eq_single y]
          · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
            simp [Matrix.conjTranspose_apply, hLift, hg_u]
          · intro y2 _ hy2; exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun i _ => by
              simp [Matrix.conjTranspose_apply, hLift, Ne.symm hy2]
          · intro hy; exact (hy (Finset.mem_univ y)).elim
        have hSw : (∑ b : Qubit, ∑ y2 : Qubit, ∑ i : Bus B,
            (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)) ((c', y), u) ((b, y2), i) *
              (localLiftA gᴴ)ᴴ ((b, y2), i) ((c', y), u)) =
            ∑ y2 : Qubit, ∑ b : Qubit, ∑ i : Bus B,
            (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)) ((c', y), u) ((b, y2), i) *
              (localLiftA gᴴ)ᴴ ((b, y2), i) ((c', y), u) := Finset.sum_comm
        rw [← Finset.sum_comm, hSw, hY2]
        have hLeft (b : Qubit) (i : Bus B) :
            (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)) ((c', y), u) ((b, y), i) =
            ∑ a : Qubit, ∑ j : Bus B, star (em a) * star (p c' j) * (ctx.ω.matrix (a, y) (b, y) * X j i) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Finset.sum_comm, Finset.sum_eq_single y]
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [hLift, ↓reduceIte, Matrix.conjTranspose_apply, hg_u, star_mul',
              Matrix.kroneckerMap_apply]
          · intro y1 _ hy1; exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => by
              simp [hLift, Ne.symm hy1]
          · intro hy; exact (hy (Finset.mem_univ y)).elim
        simp_rw [hLeft]
        have hLHS_exp : ∑ b, ∑ i, (∑ a, ∑ j, star (em a) * star (p c' j) * (ctx.ω.matrix (a, y) (b, y) * X j i)) * (em b * p c' i) =
            ∑ b, ∑ i, ∑ a, ∑ j, star (em a) * star (p c' j) * (ctx.ω.matrix (a, y) (b, y) * X j i) * (em b * p c' i) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
        rw [hLHS_exp]
        calc ∑ b, ∑ i, ∑ a, ∑ j,
              star (em a) * star (p c' j) * (ctx.ω.matrix (a, y) (b, y) * X j i) * (em b * p c' i)
            = ∑ b, ∑ a, ∑ i, ∑ j,
              star (em a) * ctx.ω.matrix (a, y) (b, y) * em b * (p c' i * star (p c' j) * X j i) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ a, ∑ b, ∑ i, ∑ j,
              star (em a) * ctx.ω.matrix (a, y) (b, y) * em b * (p c' i * star (p c' j) * X j i) :=
              Finset.sum_comm
          _ = (∑ a : Qubit, ∑ b : Qubit, star (em a) * ctx.ω.matrix (a, y) (b, y) * em b) *
                ∑ i : Bus B, ∑ j : Bus B, p c' i * star (p c' j) * X j i := by
              symm
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
      -- Cleaner: directly sum `hTerm c' y` over `c' ∈ {0, 1}` and `y ∈ {0, 1}`:
      simp_rw [hTerm]
      have hTrPp : (Pp * X).trace =
          (∑ i : Bus B, ∑ j : Bus B, p 0 i * star (p 0 j) * X j i) +
          (∑ i : Bus B, ∑ j : Bus B, p 1 i * star (p 1 j) * X j i) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Pp, add_mul, Finset.sum_add_distrib]
      rw [hTrPp, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      have hFact : ∑ y : Qubit,
          ((∑ a : Qubit, ∑ b : Qubit, star (em a) * ctx.ω.matrix (a, y) (b, y) * em b) *
            ∑ i : Bus B, ∑ j : Bus B, p 0 i * star (p 0 j) * X j i +
          (∑ a : Qubit, ∑ b : Qubit, star (em a) * ctx.ω.matrix (a, y) (b, y) * em b) *
            ∑ i : Bus B, ∑ j : Bus B, p 1 i * star (p 1 j) * X j i) =
          (∑ y : Qubit, ∑ a : Qubit, ∑ b : Qubit, star (em a) * ctx.ω.matrix (a, y) (b, y) * em b) *
            ((∑ i : Bus B, ∑ j : Bus B, p 0 i * star (p 0 j) * X j i) +
             (∑ i : Bus B, ∑ j : Bus B, p 1 i * star (p 1 j) * X j i)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hFact]; congr 1
      simp only [αEm, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    rw [hExp] at hPop0
    exact (mul_eq_zero.mp hPop0).resolve_left hEmRho
  -- Second, `g * (pauliZ ⊗ 1) * gᴴ` has `siteBlock` in `ℂ • pauliZ` for `m ≠ m'` (`hAllZ gᴴ`),
  -- so its Alice trace `S_Z(m, m') = (1/2) * (M(0,m;0,m') + M(1,m;1,m'))` is DIAGONAL!
  -- And `S_Z *ᵥ p 0 = +p 0`, `S_Z *ᵥ p 1 = -p 1`, forcing `supp(p 0) ∩ supp(p 1) = ∅`!
  have hSZ_diag (m m' : Bus B) (hm : m ≠ m') :
      (g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (0, m) (0, m') +
      (g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (1, m) (1, m') = 0 := by
    obtain ⟨z, hz⟩ := hAllZ gᴴ pauliZ m m' hgH hm
    rw [Matrix.conjTranspose_conjTranspose] at hz
    have h00 : (g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (0, m) (0, m') = z := by
      have h1 := congrFun (congrFun hz 0) 0
      simpa [siteBlock, pauliZ] using h1
    have h11 : (g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (1, m) (1, m') = -z := by
      have h1 := congrFun (congrFun hz 1) 1
      simpa [siteBlock, pauliZ] using h1
    rw [h00, h11]; ring
  have hSZ_eig (s : Qubit) (m : Bus B) :
      (1 / 2 : ℂ) * ((g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (0, m) (0, m) +
        (g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (1, m) (1, m)) * p s m =
      pauliZ s s * p s m := by
    have hEigVec (q : Qubit) :
        ∑ m' : Bus B, (g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (q, m) (q, m') * p s m' =
        pauliZ s s * (em q * p s m) * star (em q) +
        pauliZ s s * (ep q * p s m) * star (ep q) := by
      -- For any `a ∈ Qubit`, `(g (Z ⊗ 1) gᴴ) *ᵥ (|a⟩ ⊗ p s) = pauliZ s s • (|a⟩ ⊗ p s)`:
      have hMulVec (a : Qubit) :
          ∑ r : Qubit, ∑ m' : Bus B,
            (g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (q, m) (r, m') * (if r = a then p s m' else 0) =
          if q = a then pauliZ s s * p s m else 0 := by
        -- Compute `gᴴ *ᵥ (|a⟩ ⊗ p s) = em a • |s, u⟩ + (star c * pauliZ s s * ep a) • |s, v⟩`:
        have hgHp (x : Qubit × Bus B) :
            ∑ m' : Bus B, gᴴ x (a, m') * p s m' =
            if x = (s, u) then star (em a)
            else if x = (s, v) then star c * pauliZ s s * star (ep a)
            else 0 := by
          -- Orthonormality of `g` columns against `g |s, u⟩` and `g |s, v⟩`!
          have hExpand : ∑ m' : Bus B, gᴴ x (a, m') * p s m' =
              ∑ r : Qubit, ∑ m' : Bus B, gᴴ x (r, m') *
                (star (em a) * (em r * p s m') + star (ep a) * (ep r * p s m')) := by
            have hSum (m' : Bus B) : ∑ r : Qubit, gᴴ x (r, m') *
                (star (em a) * (em r * p s m') + star (ep a) * (ep r * p s m')) =
                gᴴ x (a, m') * p s m' := by
              calc ∑ r, gᴴ x (r, m') * (star (em a) * (em r * p s m') + star (ep a) * (ep r * p s m'))
                  = ∑ r, gᴴ x (r, m') * ((Pem + Pep) r a * p s m') :=
                    Finset.sum_congr rfl fun r _ => by simp only [Matrix.add_apply, Pem, Pep]; ring
                _ = gᴴ x (a, m') * p s m' := by
                    rw [hPem_add_Pep, Finset.sum_eq_single a]
                    · simp
                    · intro r _ hr; simp [Matrix.one_apply_ne hr]
                    · intro ha; exact (ha (Finset.mem_univ a)).elim
            rw [Finset.sum_comm]; exact (Finset.sum_congr rfl fun m' _ => hSum m').symm
          rw [hExpand]
          have h1 : ∑ r : Qubit, ∑ m' : Bus B, gᴴ x (r, m') * (em r * p s m') = if x = (s, u) then 1 else 0 := by
            have hU := congrFun (congrFun hgL x) (s, u)
            rw [Matrix.mul_apply, Fintype.sum_prod_type] at hU
            simp_rw [hg_u] at hU
            simpa [Matrix.one_apply] using hU
          have h2 : ∑ r : Qubit, ∑ m' : Bus B, gᴴ x (r, m') * (ep r * p s m') =
              if x = (s, v) then star c * pauliZ s s else 0 := by
            have hU := congrFun (congrFun hgL x) (s, v)
            rw [Matrix.mul_apply, Fintype.sum_prod_type] at hU
            simp_rw [hg_v] at hU
            have hFac : (∑ r : Qubit, ∑ m' : Bus B, gᴴ x (r, m') * (ep r * (c * pauliZ s s * p s m'))) =
                (c * pauliZ s s) * ∑ r : Qubit, ∑ m' : Bus B, gᴴ x (r, m') * (ep r * p s m') := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => by ring
            rw [hFac] at hU
            have hZa2 : pauliZ s s * pauliZ s s = 1 := by
              rcases qubit_eq_zero_or_one s with rfl | rfl <;> simp [pauliZ]
            have hInv : (star c * pauliZ s s) * (c * pauliZ s s) = 1 := by
              linear_combination pauliZ s s * pauliZ s s * hcUnit + hZa2
            have hMul := congrArg ((star c * pauliZ s s) * ·) hU
            dsimp only at hMul
            rw [← mul_assoc, hInv, one_mul] at hMul
            simpa [Matrix.one_apply] using hMul
          calc ∑ r, ∑ m', gᴴ x (r, m') * (star (em a) * (em r * p s m') + star (ep a) * (ep r * p s m'))
              = star (em a) * (∑ r, ∑ m', gᴴ x (r, m') * (em r * p s m')) +
                star (ep a) * (∑ r, ∑ m', gᴴ x (r, m') * (ep r * p s m')) := by
                simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1 <;> refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m' _ => by ring
            _ = star (em a) * (if x = (s, u) then 1 else 0) +
                star (ep a) * (if x = (s, v) then star c * pauliZ s s else 0) := by rw [h1, h2]
            _ = _ := by
                have hNe : ((s, u) : Qubit × Bus B) ≠ (s, v) := fun e => huv (congrArg Prod.snd e)
                by_cases hx1 : x = (s, u)
                · subst hx1; simp [hNe]
                · by_cases hx2 : x = (s, v)
                  · subst hx2; simp [hNe.symm]; ring
                  · simp [hx1, hx2]
        -- Now compute `(g * (Z ⊗ 1)) *ᵥ (gᴴ *ᵥ (|a⟩ ⊗ p s))`:
        have hLHS : ∑ r : Qubit, ∑ m' : Bus B,
            (g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (q, m) (r, m') * (if r = a then p s m' else 0) =
            ∑ x : Qubit × Bus B, (g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (q, m) x *
              (∑ m' : Bus B, gᴴ x (a, m') * p s m') := by
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte]
            have hM (m' : Bus B) :
                (g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (q, m) (a, m') * p s m' =
                ∑ x : Qubit × Bus B, (g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (q, m) x *
                  gᴴ x (a, m') * p s m' := by
              rw [Matrix.mul_apply, Finset.sum_mul]
            simp_rw [hM]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => by ring
          · intro r _ hr; exact Finset.sum_eq_zero fun m' _ => by simp [hr]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        rw [hLHS]; simp_rw [hgHp]
        have hNeUV : ((s, u) : Qubit × Bus B) ≠ (s, v) := fun e => huv (congrArg Prod.snd e)
        rw [Finset.sum_eq_add (s, u) (s, v) hNeUV]
        · simp only [↓reduceIte, hNeUV.symm]
          have hGZ (x : Bus B) : (g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (q, m) (s, x) =
              g (q, m) (s, x) * pauliZ s s := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
            · rw [Finset.sum_eq_single x]
              · simp [Matrix.kroneckerMap_apply]
              · intro l _ hl; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hl]
              · intro hx; exact (hx (Finset.mem_univ x)).elim
            · intro r _ hr; exact Finset.sum_eq_zero fun l _ => by
                have hZ0 : pauliZ r s = 0 := by
                  rcases qubit_eq_zero_or_one r with rfl | rfl <;> rcases qubit_eq_zero_or_one s with rfl | rfl <;>
                    simp_all [pauliZ]
                simp [Matrix.kroneckerMap_apply, hZ0]
            · intro hs; exact (hs (Finset.mem_univ s)).elim
          rw [hGZ u, hGZ v, hg_u, hg_v]
          have hZa2 : pauliZ s s * pauliZ s s = 1 := by
            rcases qubit_eq_zero_or_one s with rfl | rfl <;> simp [pauliZ]
          have hSum2 : em q * p s m * pauliZ s s * star (em a) +
              ep q * (c * pauliZ s s * p s m) * pauliZ s s * (star c * pauliZ s s * star (ep a)) =
              (Pem + Pep) q a * (pauliZ s s * p s m) := by
            simp only [Matrix.add_apply, Pem, Pep]
            linear_combination ep q * star (ep a) * p s m * pauliZ s s * (pauliZ s s * pauliZ s s * hcUnit + hZa2)
          rw [hSum2, hPem_add_Pep]
          by_cases hqa : q = a
          · subst hqa; simp
          · simp [Matrix.one_apply_ne hqa, hqa]
        · intro x _ ⟨hx1, hx2⟩; simp [hx1, hx2]
        · intro h1; exact (h1 (Finset.mem_univ _)).elim
        · intro h2; exact (h2 (Finset.mem_univ _)).elim
      have hQ := hMulVec q
      rw [Finset.sum_eq_single q] at hQ
      · simp only [↓reduceIte] at hQ
        rw [hQ]
        have hId : (Pem + Pep) q q = 1 := by rw [hPem_add_Pep]; simp
        simp only [Matrix.add_apply, Pem, Pep] at hId
        linear_combination -pauliZ s s * p s m * hId
      · intro r _ hr; exact Finset.sum_eq_zero fun m' _ => by simp [hr]
      · intro hq; exact (hq (Finset.mem_univ q)).elim
    have hE0 := hEigVec 0
    have hE1 := hEigVec 1
    have hSum : ∑ m' : Bus B,
        ((g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (0, m) (0, m') +
         (g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (1, m) (1, m')) * p s m' =
        2 * pauliZ s s * p s m := by
      simp_rw [add_mul, Finset.sum_add_distrib, hE0, hE1]
      have hId0 : (Pem + Pep) 0 0 = 1 := by rw [hPem_add_Pep]; simp
      have hId1 : (Pem + Pep) 1 1 = 1 := by rw [hPem_add_Pep]; simp
      simp only [Matrix.add_apply, Pem, Pep] at hId0 hId1
      linear_combination pauliZ s s * p s m * hId0 + pauliZ s s * p s m * hId1
    rw [Finset.sum_eq_single m] at hSum
    · linear_combination (1 / 2 : ℂ) * hSum
    · intro m' _ hm'; rw [hSZ_diag m m' hm'.symm, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  have hDisjSupp (m : Bus B) : p 0 m = 0 ∨ p 1 m = 0 := by
    by_contra hBoth; push_neg at hBoth
    rcases hBoth with ⟨h0, h1⟩
    let d : ℂ := (1 / 2 : ℂ) * ((g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (0, m) (0, m) +
      (g * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (1, m) (1, m))
    have hd0 : d * p 0 m = 1 * p 0 m := by simpa [d, pauliZ] using hSZ_eig 0 m
    have hd1 : d * p 1 m = (-1) * p 1 m := by simpa [d, pauliZ] using hSZ_eig 1 m
    have hEq0 : d = 1 := mul_right_cancel₀ h0 hd0
    have hEq1 : d = -1 := mul_right_cancel₀ h1 hd1
    have : (1 : ℂ) = -1 := hEq0.symm.trans hEq1
    norm_num at this
  -- Use `hPp_in_L` (`Pp = diag + t • h.H`) and `hDisjSupp` to prove `p 0` and `p 1` are single basis vertices!
  obtain ⟨dP, tP, hPpForm⟩ := hPp_in_L
  -- First rule out `tP ≠ 0` via `ZeroOffPhaseA` on `gᴴ` at `O = pauliX`:
  have hp0_ne : ∃ r : Bus B, p 0 r ≠ 0 := by
    by_contra h0; push_neg at h0
    have := hp_orth 0 0; rw [if_pos rfl, Finset.sum_eq_zero fun m _ => by simp [h0 m]] at this
    exact zero_ne_one this
  have hp1_ne : ∃ s : Bus B, p 1 s ≠ 0 := by
    by_contra h0; push_neg at h0
    have := hp_orth 1 1; rw [if_pos rfl, Finset.sum_eq_zero fun m _ => by simp [h0 m]] at this
    exact zero_ne_one this
  obtain ⟨r, hrNe⟩ := hp0_ne
  obtain ⟨s, hsNe⟩ := hp1_ne
  have hrs : r ≠ s := by
    rintro rfl; rcases hDisjSupp r with h0 | h1
    · exact hrNe h0
    · exact hsNe h1
  -- Compute `⟨a, p 0 | g (X_A ⊗ 1) gᴴ | b, p 1⟩ = (Pem - Pep) a b ≠ 0`!
  have hX_inner (a b : Qubit) :
      ∑ i : Bus B, ∑ j : Bus B, star (p 0 i) *
        (g * (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (a, i) (b, j) * p 1 j =
      (Pem - Pep) a b := by
    -- Compute `gᴴ *ᵥ (|a⟩ ⊗ p 0) = star(em a) |0,u⟩ + star c * star(ep a) |0,v⟩`,
    -- `gᴴ *ᵥ (|b⟩ ⊗ p 1) = star(em b) |1,u⟩ - star c * star(ep b) |1,v⟩`!
    have hVec (s' : Qubit) (q : Qubit) (x : Qubit × Bus B) :
        ∑ m' : Bus B, gᴴ x (q, m') * p s' m' =
        if x = (s', u) then star (em q)
        else if x = (s', v) then star c * pauliZ s' s' * star (ep q)
        else 0 := by
      have hExpand : ∑ m' : Bus B, gᴴ x (q, m') * p s' m' =
          ∑ r' : Qubit, ∑ m' : Bus B, gᴴ x (r', m') *
            (star (em q) * (em r' * p s' m') + star (ep q) * (ep r' * p s' m')) := by
        have hSum (m' : Bus B) : ∑ r' : Qubit, gᴴ x (r', m') *
            (star (em q) * (em r' * p s' m') + star (ep q) * (ep r' * p s' m')) =
            gᴴ x (q, m') * p s' m' := by
          calc ∑ r', gᴴ x (r', m') * (star (em q) * (em r' * p s' m') + star (ep q) * (ep r' * p s' m'))
              = ∑ r', gᴴ x (r', m') * ((Pem + Pep) r' q * p s' m') :=
                Finset.sum_congr rfl fun r' _ => by simp only [Matrix.add_apply, Pem, Pep]; ring
            _ = gᴴ x (q, m') * p s' m' := by
                rw [hPem_add_Pep, Finset.sum_eq_single q]
                · simp
                · intro r' _ hr'; simp [Matrix.one_apply_ne hr']
                · intro hq; exact (hq (Finset.mem_univ q)).elim
        rw [Finset.sum_comm]; exact (Finset.sum_congr rfl fun m' _ => hSum m').symm
      rw [hExpand]
      have h1 : ∑ r' : Qubit, ∑ m' : Bus B, gᴴ x (r', m') * (em r' * p s' m') = if x = (s', u) then 1 else 0 := by
        have hU := congrFun (congrFun hgL x) (s', u)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at hU; simp_rw [hg_u] at hU
        simpa [Matrix.one_apply] using hU
      have h2 : ∑ r' : Qubit, ∑ m' : Bus B, gᴴ x (r', m') * (ep r' * p s' m') =
          if x = (s', v) then star c * pauliZ s' s' else 0 := by
        have hU := congrFun (congrFun hgL x) (s', v)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at hU; simp_rw [hg_v] at hU
        have hFac : (∑ r' : Qubit, ∑ m' : Bus B, gᴴ x (r', m') * (ep r' * (c * pauliZ s' s' * p s' m'))) =
            (c * pauliZ s' s') * ∑ r' : Qubit, ∑ m' : Bus B, gᴴ x (r', m') * (ep r' * p s' m') := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => by ring
        rw [hFac] at hU
        have hZa2 : pauliZ s' s' * pauliZ s' s' = 1 := by
          rcases qubit_eq_zero_or_one s' with rfl | rfl <;> simp [pauliZ]
        have hInv : (star c * pauliZ s' s') * (c * pauliZ s' s') = 1 := by
          linear_combination pauliZ s' s' * pauliZ s' s' * hcUnit + hZa2
        have hMul := congrArg ((star c * pauliZ s' s') * ·) hU
        dsimp only at hMul
        rw [← mul_assoc, hInv, one_mul] at hMul
        simpa [Matrix.one_apply] using hMul
      calc ∑ r', ∑ m', gᴴ x (r', m') * (star (em q) * (em r' * p s' m') + star (ep q) * (ep r' * p s' m'))
          = star (em q) * (∑ r', ∑ m', gᴴ x (r', m') * (em r' * p s' m')) +
            star (ep q) * (∑ r', ∑ m', gᴴ x (r', m') * (ep r' * p s' m')) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun m' _ => by ring
        _ = star (em q) * (if x = (s', u) then 1 else 0) +
            star (ep q) * (if x = (s', v) then star c * pauliZ s' s' else 0) := by rw [h1, h2]
        _ = _ := by
            have hNe : ((s', u) : Qubit × Bus B) ≠ (s', v) := fun e => huv (congrArg Prod.snd e)
            by_cases hx1 : x = (s', u)
            · subst hx1; simp [hNe]
            · by_cases hx2 : x = (s', v)
              · subst hx2; simp [hNe.symm]; ring
              · simp [hx1, hx2]
    have hRew : ∑ i : Bus B, ∑ j : Bus B, star (p 0 i) *
          (g * (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (a, i) (b, j) * p 1 j =
        ∑ x : Qubit × Bus B, ∑ y : Qubit × Bus B,
          star (∑ i : Bus B, gᴴ x (a, i) * p 0 i) *
            (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) x y *
            (∑ j : Bus B, gᴴ y (b, j) * p 1 j) := by
      have hExpand (i j : Bus B) :
          (g * (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (a, i) (b, j) =
          ∑ x : Qubit × Bus B, ∑ y : Qubit × Bus B,
            star (gᴴ x (a, i)) * (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) x y * gᴴ y (b, j) := by
        rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp [Matrix.conjTranspose_apply]
      have hLhs : (∑ i : Bus B, ∑ j : Bus B, star (p 0 i) *
            (g * (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (a, i) (b, j) * p 1 j) =
          ∑ i : Bus B, ∑ j : Bus B, ∑ x : Qubit × Bus B, ∑ y : Qubit × Bus B,
            star (p 0 i) * (star (gᴴ x (a, i)) * (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) x y * gᴴ y (b, j)) * p 1 j := by
        simp_rw [hExpand, Finset.mul_sum, Finset.sum_mul]
      rw [hLhs]
      calc ∑ i, ∑ j, ∑ x, ∑ y, star (p 0 i) * (star (gᴴ x (a, i)) * (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) x y * gᴴ y (b, j)) * p 1 j
          = ∑ x, ∑ y, ∑ i, ∑ j, star (gᴴ x (a, i)) * star (p 0 i) * (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) x y * (gᴴ y (b, j) * p 1 j) := by
            rw [Finset.sum_comm]; trans (∑ j, ∑ x, ∑ y, ∑ i, star (gᴴ x (a, i)) * star (p 0 i) * (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) x y * (gᴴ y (b, j) * p 1 j))
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]
        _ = _ := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [star_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, star_mul']
    rw [hRew]; simp_rw [hVec 0 a, hVec 1 b]
    have hNe0 : ((0, u) : Qubit × Bus B) ≠ (0, v) := fun e => huv (congrArg Prod.snd e)
    have hNe1 : ((1, u) : Qubit × Bus B) ≠ (1, v) := fun e => huv (congrArg Prod.snd e)
    rw [Finset.sum_eq_add (0, u) (0, v) hNe0]
    · simp only [↓reduceIte, hNe0.symm]
      rw [Finset.sum_eq_add (1, u) (1, v) hNe1, Finset.sum_eq_add (1, u) (1, v) hNe1]
      · simp only [↓reduceIte, hNe1.symm, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne huv, Matrix.one_apply_ne huv.symm, pauliX, pauliZ, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul, add_zero, zero_add,
          star_mul', star_star, Matrix.sub_apply, Pem, Pep]
        linear_combination -ep a * star (ep b) * hcUnit
      · intro y _ ⟨hy1, hy2⟩; simp [hy1, hy2]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ ⟨hy1, hy2⟩; simp [hy1, hy2]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ ⟨hx1, hx2⟩; exact Finset.sum_eq_zero fun y _ => by simp [hx1, hx2]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Therefore `∃ i j, p 0 i ≠ 0 ∧ p 1 j ≠ 0 ∧ h.H i j ≠ 0`!
  have hExEdge : ∃ r0 s0 : Bus B, p 0 r0 ≠ 0 ∧ p 1 s0 ≠ 0 ∧ h.H r0 s0 ≠ 0 := by
    by_contra hNo; push_neg at hNo
    have h0 : (Pem - Pep) = 0 := by
      ext a b
      rw [← hX_inner a b]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hi : p 0 i = 0
      · simp [hi]
      · by_cases hj : p 1 j = 0
        · simp [hj]
        · have hij : i ≠ j := by rintro rfl; rcases hDisjSupp i with h' | h' <;> contradiction
          have hHij := hNo i j hi hj
          have hZ := hZeroAll gᴴ hgH pauliX i j hij hHij
          rw [Matrix.conjTranspose_conjTranspose] at hZ
          have hZ' : (g * (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (a, i) (b, j) = 0 :=
            congrFun (congrFun hZ a) b
          rw [hZ', mul_zero, zero_mul]
    have hSq : (Pem - Pep) * (Pem - Pep) = 1 := by
      have hP1 : Pem * Pem = Pem := by
        ext a b; simp only [Matrix.mul_apply, Pem]
        calc ∑ k, em a * star (em k) * (em k * star (em b))
            = em a * (∑ k, star (em k) * em k) * star (em b) := by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = em a * star (em b) := by rw [hemNorm, mul_one]
      have hP2 : Pep * Pep = Pep := by
        ext a b; simp only [Matrix.mul_apply, Pep]
        calc ∑ k, ep a * star (ep k) * (ep k * star (ep b))
            = ep a * (∑ k, star (ep k) * ep k) * star (ep b) := by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = ep a * star (ep b) := by rw [hepNorm, mul_one]
      have hP12 : Pem * Pep = 0 := by
        ext a b; simp only [Matrix.mul_apply, Pem, Pep, Matrix.zero_apply]
        calc ∑ k, em a * star (em k) * (ep k * star (ep b))
            = em a * (∑ k, star (em k) * ep k) * star (ep b) := by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = 0 := by rw [hOrth, mul_zero, zero_mul]
      have hP21 : Pep * Pem = 0 := by
        ext a b; simp only [Matrix.mul_apply, Pem, Pep, Matrix.zero_apply]
        calc ∑ k, ep a * star (ep k) * (em k * star (em b))
            = ep a * (∑ k, star (ep k) * em k) * star (em b) := by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = 0 := by rw [hOrth', mul_zero, zero_mul]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP1, hP2, hP12, hP21]
      simpa using hPem_add_Pep
    rw [h0, Matrix.zero_mul] at hSq
    have := congrFun (congrFun hSq 0) 0
    simp at this
  obtain ⟨r0, s0, hr0Ne, hs0Ne, hHr0s0⟩ := hExEdge
  have hr0s0 : r0 ≠ s0 := fun e => hHr0s0 (e ▸ h.diagonal_zero r0)
  -- Since `p 0 r0 ≠ 0`, `p 1 s0 ≠ 0`, `hDisjSupp` gives `p 1 r0 = 0` and `p 0 s0 = 0`!
  -- Therefore `Pp r0 s0 = p 0 r0 * star (p 0 s0) + p 1 r0 * star (p 1 s0) = 0`!
  -- Since `Pp r0 s0 = tP * h.H r0 s0` and `h.H r0 s0 ≠ 0`, **`tP = 0`**!
  have hp1_r0 : p 1 r0 = 0 := (hDisjSupp r0).resolve_left hr0Ne
  have hp0_s0 : p 0 s0 = 0 := (hDisjSupp s0).resolve_right hs0Ne
  have htP0 : tP = 0 := by
    have h1 := congrFun (congrFun hPpForm r0) s0
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hr0s0, Matrix.smul_apply, smul_eq_mul,
      zero_add, hp0_s0, hp1_r0, star_zero, mul_zero, zero_mul, add_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hHr0s0
  -- Since `tP = 0`, `Pp` is DIAGONAL! Hence `p 0` is supported ONLY at `r0` and `p 1` ONLY at `s0`!
  have hp0_only (m : Bus B) (hm : m ≠ r0) : p 0 m = 0 := by
    have h1 := congrFun (congrFun hPpForm m) r0
    simp only [htP0, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hm, hp1_r0, star_zero,
      mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (star_ne_zero.mpr hr0Ne)
  have hp1_only (m : Bus B) (hm : m ≠ s0) : p 1 m = 0 := by
    have h1 := congrFun (congrFun hPpForm m) s0
    simp only [htP0, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hm, hp0_s0, star_zero,
      mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right (star_ne_zero.mpr hs0Ne)
  have hφ0Unit : star (p 0 r0) * p 0 r0 = 1 := by
    have h1 := hp_orth 0 0; rw [if_pos rfl, Finset.sum_eq_single r0] at h1
    · exact h1
    · intro m _ hm; simp [hp0_only m hm]
    · intro h; exact (h (Finset.mem_univ r0)).elim
  have hφ1Unit : star (p 1 s0) * p 1 s0 = 1 := by
    have h1 := hp_orth 1 1; rw [if_pos rfl, Finset.sum_eq_single s0] at h1
    · exact h1
    · intro m _ hm; simp [hp1_only m hm]
    · intro h; exact (h (Finset.mem_univ s0)).elim
  -- Step 4: Lock `Pem - Pep = ± pauliZ` and `r0.1 ≠ s0.1` via `hAllZ gᴴ` + `hZeroAll gᴴ`!
  have hX_r0s0 : siteBlock (g * (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) r0 s0 =
      (p 0 r0 * star (p 1 s0)) • (Pem - Pep) := by
    ext a b
    have h1 := hX_inner a b
    rw [Finset.sum_eq_single r0] at h1
    · rw [Finset.sum_eq_single s0] at h1
      · simp only [siteBlock, Matrix.smul_apply, smul_eq_mul]
        calc (g * (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (a, r0) (b, s0)
            = (p 0 r0 * star (p 0 r0)) * (g * (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (a, r0) (b, s0) *
                (p 1 s0 * star (p 1 s0)) := by
              rw [mul_comm (p 0 r0), hφ0Unit, one_mul, mul_comm (p 1 s0), hφ1Unit, mul_one]
          _ = p 0 r0 * star (p 1 s0) *
                (star (p 0 r0) * (g * (pauliX ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (a, r0) (b, s0) * p 1 s0) := by ring
          _ = p 0 r0 * star (p 1 s0) * (Pem - Pep) a b := by rw [h1]
      · intro j _ hj; simp [hp1_only j hj]
      · intro h; exact (h (Finset.mem_univ s0)).elim
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hp0_only i hi]
    · intro h; exact (h (Finset.mem_univ r0)).elim
  have hE3_is_Z : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ Pem - Pep = σ • pauliZ := by
    obtain ⟨z, hz⟩ := hAllZ gᴴ pauliX r0 s0 hgH hr0s0
    rw [Matrix.conjTranspose_conjTranspose, hX_r0s0] at hz
    have hCoefNe : p 0 r0 * star (p 1 s0) ≠ 0 := mul_ne_zero hr0Ne (star_ne_zero.mpr hs0Ne)
    let σ : ℂ := (p 0 r0 * star (p 1 s0))⁻¹ * z
    have hEq : Pem - Pep = σ • pauliZ := by
      have h1 := congrArg ((p 0 r0 * star (p 1 s0))⁻¹ • ·) hz
      dsimp only at h1
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hCoefNe, one_smul] at h1
      exact h1
    have hSq : (Pem - Pep) * (Pem - Pep) = 1 := by
      have hP1 : Pem * Pem = Pem := by
        ext a b; simp only [Matrix.mul_apply, Pem]
        calc ∑ k, em a * star (em k) * (em k * star (em b))
            = em a * (∑ k, star (em k) * em k) * star (em b) := by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = em a * star (em b) := by rw [hemNorm, mul_one]
      have hP2 : Pep * Pep = Pep := by
        ext a b; simp only [Matrix.mul_apply, Pep]
        calc ∑ k, ep a * star (ep k) * (ep k * star (ep b))
            = ep a * (∑ k, star (ep k) * ep k) * star (ep b) := by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = ep a * star (ep b) := by rw [hepNorm, mul_one]
      have hP12 : Pem * Pep = 0 := by
        ext a b; simp only [Matrix.mul_apply, Pem, Pep, Matrix.zero_apply]
        calc ∑ k, em a * star (em k) * (ep k * star (ep b))
            = em a * (∑ k, star (em k) * ep k) * star (ep b) := by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = 0 := by rw [hOrth, mul_zero, zero_mul]
      have hP21 : Pep * Pem = 0 := by
        ext a b; simp only [Matrix.mul_apply, Pem, Pep, Matrix.zero_apply]
        calc ∑ k, ep a * star (ep k) * (em k * star (em b))
            = ep a * (∑ k, star (ep k) * em k) * star (em b) := by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = 0 := by rw [hOrth', mul_zero, zero_mul]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP1, hP2, hP12, hP21]
      simpa using hPem_add_Pep
    rw [hEq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliZ_sq'] at hSq
    have hσ2 : σ * σ = 1 := by simpa using congrFun (congrFun hSq 0) 0
    have hσpm : σ = 1 ∨ σ = -1 := by
      have : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ2
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    exact ⟨σ, hσpm, hEq⟩
  obtain ⟨σ, hσpm, hE3Z⟩ := hE3_is_Z
  -- Also `r0.1 ≠ s0.1` (cross-order edge!) because if `r0.1 = s0.1`, `eq_tilted_all_Z_block_symmetric_edge_zero`
  -- forces `siteBlock (g (pauliX ⊗ 1) gᴴ) r0 s0 = 0`, contradicting `hX_r0s0 ≠ 0`!
  have hr0s0_cross : r0.1 ≠ s0.1 := by
    intro hSame
    have hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ := fun w hw => hNotP00 ⟨w, hw⟩
    have hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ := fun w hw => hNotP11 ⟨w, hw⟩
    have hClock : ∀ w : ℂ, (ctx.LA r0.1)ᴴ * pauliZ * ctx.LA r0.1 ≠ w • pauliZ := by
      rcases qubit_eq_zero_or_one r0.1 with h' | h'
      · simpa only [h'] using hR00
      · simpa only [h'] using hR11
    have hZeroX := eq_tilted_all_Z_block_symmetric_edge_zero ctx h gᴴ hgH (hZeroAll gᴴ hgH) r0 s0 hHr0s0
      (fun O => hAllZ gᴴ O r0 s0 hgH hr0s0)
      (fun O => eq_tilted_same_order_edge_symmetric_of_clock_not_Z ctx h gᴴ hgH O r0 s0 hHr0s0 hSame hClock)
      pauliX
    rw [Matrix.conjTranspose_conjTranspose, hX_r0s0, hE3Z, smul_smul] at hZeroX
    have h0 := congrFun (congrFun hZeroX 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
      mul_one, Matrix.zero_apply] at h0
    have hσne : σ ≠ 0 := by rcases hσpm with rfl | rfl <;> norm_num
    exact mul_ne_zero (mul_ne_zero hr0Ne (star_ne_zero.mpr hs0Ne)) hσne h0
  -- Identify `em` and `ep` as computational basis vectors `|q0⟩, |q1⟩` (`q0 ≠ q1`) up to phase!
  -- Since `Pem + Pep = 1` and `Pem - Pep = σ • pauliZ`:
  have hPem_diag : Pem = (1 / 2 : ℂ) • (1 + σ • pauliZ) := by
    ext a b
    have h1 := congrFun (congrFun hPem_add_Pep a) b
    have h2 := congrFun (congrFun hE3Z a) b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
  -- Define `q0, q1 : Qubit` with `q0 ≠ q1`, `em` supported only at `q0`, `ep` supported only at `q1`!
  let q0 : Qubit := if σ = 1 then 0 else 1
  let q1 : Qubit := if σ = 1 then 1 else 0
  have hNeg1Ne1 : (-1 : ℂ) ≠ 1 := by norm_num
  have hq01 : q0 ≠ q1 := by rcases hσpm with rfl | rfl <;> simp [q0, q1, hNeg1Ne1]
  have hem_only (a : Qubit) (ha : a ≠ q0) : em a = 0 := by
    have h1 := congrFun (congrFun hPem_diag a) a
    rcases hσpm with rfl | rfl
    · have ha1 : a = 1 := by
        rcases qubit_eq_zero_or_one a with rfl | rfl
        · exact (ha (by simp [q0])).elim
        · rfl
      subst ha1; simp [Pem, pauliZ] at h1; exact h1
    · have ha0 : a = 0 := by
        rcases qubit_eq_zero_or_one a with rfl | rfl
        · rfl
        · exact (ha (by simp [q0, hNeg1Ne1])).elim
      subst ha0; simp [Pem, pauliZ] at h1; exact h1
  have hep_only (a : Qubit) (ha : a ≠ q1) : ep a = 0 := by
    have hPep_diag : Pep = (1 / 2 : ℂ) • (1 - σ • pauliZ) := by
      ext x y
      have h1 := congrFun (congrFun hPem_add_Pep x) y
      have h2 := congrFun (congrFun hE3Z x) y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
      linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2
    have h1 := congrFun (congrFun hPep_diag a) a
    rcases hσpm with rfl | rfl
    · have ha0 : a = 0 := by
        rcases qubit_eq_zero_or_one a with rfl | rfl
        · rfl
        · exact (ha (by simp [q1])).elim
      subst ha0; simp [Pep, pauliZ] at h1; exact h1
    · have ha1 : a = 1 := by
        rcases qubit_eq_zero_or_one a with rfl | rfl
        · exact (ha (by simp [q1, hNeg1Ne1])).elim
        · rfl
      subst ha1; simp [Pep, pauliZ] at h1; exact h1
  have hem_unit : star (em q0) * em q0 = 1 := by
    have h1 := hemNorm; rw [Finset.sum_eq_single q0] at h1
    · exact h1
    · intro a _ ha; simp [hem_only a ha]
    · intro h; exact (h (Finset.mem_univ q0)).elim
  have hep_unit : star (ep q1) * ep q1 = 1 := by
    have h1 := hepNorm; rw [Finset.sum_eq_single q1] at h1
    · exact h1
    · intro a _ ha; simp [hep_only a ha]
    · intro h; exact (h (Finset.mem_univ q1)).elim
  exact ⟨r0, s0, q0, q1, σ, hσpm, rfl, rfl, hq01, hHr0s0, hr0s0_cross,
    hp0_only, hp1_only, hφ0Unit, hφ1Unit, hp1_r0, hp0_s0, hem_only, hep_only, hem_unit, hep_unit⟩

/-- **HALF-2 UNIVERSAL `hAllZ` ACTIVE-ALICE CONTRADICTION (`2 ≤ h.edgeCount`, ZERO `Y_M`-EIGENBASIS):**
Under `2 ≤ h.edgeCount`, `¬ ClockP00 ctx`, `¬ ClockP11 ctx`, `ClockP01 ctx`, `ZeroOffPhaseA`,
and `hAllZ`, NO Alice gate in `ctx.G` can be active (every Alice gate has `HasDiagonalMediatorOrbit`). -/
theorem eq_tilted_c4b_allZ_active_false
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount2 : 2 ≤ h.edgeCount)
    (hNotP00 : ¬ ClockP00 ctx) (hNotP11 : ¬ ClockP11 ctx) (hP01 : ClockP01 ctx)
    (hZeroAll : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hAllZ : ∀ (g : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA g ∈ ctx.G → u ≠ v →
      ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v = z • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    HasDiagonalMediatorOrbit g := by
  by_contra hNotDiag
  unfold HasDiagonalMediatorOrbit at hNotDiag
  push_neg at hNotDiag
  obtain ⟨O₀, a₀, b₀, u, v, huv, hEntryNe⟩ := hNotDiag
  have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgL
  have hHuv : h.H u v ≠ 0 := by
    intro h0
    have hZ := hZeroAll g hg O₀ u v huv h0
    exact hEntryNe (congrFun (congrFun hZ a₀) b₀)
  have hHvu : h.H v u ≠ 0 := by
    have h1 := congrFun (congrFun h.hermitian.eq v) u
    simp only [Matrix.conjTranspose_apply] at h1
    rw [← h1]; exact star_ne_zero.mpr hHuv
  obtain ⟨em, ep, c, p, hemNorm, hepNorm, hOrth, hcUnit, hp_orth, hg_u, hg_v⟩ :=
    c4b_hAllZ_edge_action ctx h hZeroAll hAllZ g hg O₀ a₀ b₀ u v huv hEntryNe
  have hcNe : c ≠ 0 := fun h0 => by rw [h0, mul_zero] at hcUnit; exact zero_ne_one hcUnit
  obtain ⟨r0, s0, q0, q1, σ, hσpm, hq0_def, hq1_def, hq01, _hHr0s0, hr0s0_cross,
      hp0_only, hp1_only, hφ0Unit, hφ1Unit, hp1_r0, hp0_s0, hem_only, hep_only, hem_unit, hep_unit⟩ :=
    c4b_hAllZ_support_lock ctx h hNotP00 hNotP11 hZeroAll hAllZ g hg u v huv
      em ep c p hemNorm hepNorm hOrth hcUnit hp_orth hg_u hg_v
  have hNeg1Ne1 : (-1 : ℂ) ≠ 1 := by norm_num
  -- Step 5: Compute `pop_u(GAᴴ * D * GA)` on `X_anti` and `X_diff` (using a second edge `{u2, v2}`)!
  -- First obtain clock sign `w ∈ {±1}` and nonvanishing entries `a0, b0` of `ctx.LA r0.1`!
  obtain ⟨w, hwpm, hLA1⟩ := c4_LA1_eq_w_Z_LA0_Z ctx hP01
  have hwSq : star w * w = 1 := by rcases hwpm with rfl | rfl <;> simp
  have hLA_rel (x y : Qubit) : ctx.LA s0.1 x y = w * pauliZ x x * pauliZ y y * ctx.LA r0.1 x y := by
    have h01_case : ctx.LA 1 x y = w * pauliZ x x * pauliZ y y * ctx.LA 0 x y := by
      have h1 := congrFun (congrFun hLA1 x) y
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two] at h1
      rcases qubit_eq_zero_or_one x with rfl | rfl <;> rcases qubit_eq_zero_or_one y with rfl | rfl <;>
        simp [pauliZ] at h1 ⊢ <;> linear_combination h1
    have hZa2 (z : Qubit) : pauliZ z z * pauliZ z z = 1 := by
      rcases qubit_eq_zero_or_one z with rfl | rfl <;> simp [pauliZ]
    have hw2 : w * w = 1 := by rcases hwpm with rfl | rfl <;> norm_num
    rcases qubit_eq_zero_or_one r0.1 with hr0 | hr0 <;> rcases qubit_eq_zero_or_one s0.1 with hs0 | hs0
    · exact (hr0s0_cross (hr0.trans hs0.symm)).elim
    · rw [hr0, hs0]; exact h01_case
    · rw [hr0, hs0]
      have h1 := congrArg (w * pauliZ x x * pauliZ y y * ·) h01_case
      calc ctx.LA 0 x y
          = (w * w) * (pauliZ x x * pauliZ x x) * (pauliZ y y * pauliZ y y) * ctx.LA 0 x y := by
            rw [hw2, hZa2 x, hZa2 y]; ring
        _ = w * pauliZ x x * pauliZ y y * (w * pauliZ x x * pauliZ y y * ctx.LA 0 x y) := by ring
        _ = w * pauliZ x x * pauliZ y y * ctx.LA 1 x y := by rw [← h01_case]
    · exact (hr0s0_cross (hr0.trans hs0.symm)).elim
  have hLAr_diag_ne : ctx.LA r0.1 q0 q0 ≠ 0 := by
    intro h0
    -- Unitary 2×2 with `(q0, q0) = 0` is purely off-diagonal, so `LAᴴ * Z * LA = -Z` (`ClockP00` / `ClockP11`)!
    have hU := (ctx.hLA_unit r0.1).1
    have hR := (ctx.hLA_unit r0.1).2
    have hCol : star (ctx.LA r0.1 q1 q0) * ctx.LA r0.1 q1 q0 = 1 := by
      have h1 := congrFun (congrFun hU q0) q0
      rw [Matrix.mul_apply, Finset.sum_eq_add q0 q1 hq01] at h1
      · simp only [Matrix.conjTranspose_apply, h0, star_zero, zero_mul, zero_add, Matrix.one_apply_eq] at h1
        exact h1
      · intro x _ ⟨hx0, hx1⟩; exfalso
        rcases qubit_eq_zero_or_one x with rfl | rfl <;> rcases qubit_eq_zero_or_one q0 with h' | h' <;>
          rcases qubit_eq_zero_or_one q1 with h'' | h'' <;> simp_all
      · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hRow : ctx.LA r0.1 q1 q1 = 0 := by
      have h1 := congrFun (congrFun hU q0) q1
      rw [Matrix.mul_apply, Finset.sum_eq_add q0 q1 hq01] at h1
      · simp only [Matrix.conjTranspose_apply, h0, star_zero, zero_mul, zero_add,
          Matrix.one_apply_ne hq01] at h1
        have hne : star (ctx.LA r0.1 q1 q0) ≠ 0 := fun hz => by rw [hz, zero_mul] at hCol; exact zero_ne_one hCol
        exact (mul_eq_zero.mp h1).resolve_left hne
      · intro x _ ⟨hx0, hx1⟩; exfalso
        rcases qubit_eq_zero_or_one x with rfl | rfl <;> rcases qubit_eq_zero_or_one q0 with h' | h' <;>
          rcases qubit_eq_zero_or_one q1 with h'' | h'' <;> simp_all
      · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hOff : star (ctx.LA r0.1 q0 q1) * ctx.LA r0.1 q0 q1 = 1 := by
      have h1 := congrFun (congrFun hU q1) q1
      rw [Matrix.mul_apply, Finset.sum_eq_add q0 q1 hq01] at h1
      · simp only [Matrix.conjTranspose_apply, hRow, star_zero, zero_mul, add_zero, Matrix.one_apply_eq] at h1
        exact h1
      · intro x _ ⟨hx0, hx1⟩; exfalso
        rcases qubit_eq_zero_or_one x with rfl | rfl <;> rcases qubit_eq_zero_or_one q0 with h' | h' <;>
          rcases qubit_eq_zero_or_one q1 with h'' | h'' <;> simp_all
      · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hZ00 : pauliZ 0 0 = 1 := by simp [pauliZ]
    have hZ01 : pauliZ 0 1 = 0 := by simp [pauliZ]
    have hZ10 : pauliZ 1 0 = 0 := by simp [pauliZ]
    have hZ11 : pauliZ 1 1 = -1 := by simp [pauliZ]
    have hZeq : (ctx.LA r0.1)ᴴ * pauliZ * ctx.LA r0.1 = (-1 : ℂ) • pauliZ := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two]
      rcases hσpm with rfl | rfl <;>
        (simp only [hq0_def, hq1_def, ↓reduceIte, hNeg1Ne1] at h0 hRow hCol hOff;
         rcases qubit_eq_zero_or_one a with rfl | rfl <;> rcases qubit_eq_zero_or_one b with rfl | rfl <;>
           (simp only [h0, hRow, hZ00, hZ01, hZ10, hZ11, star_zero, mul_zero, zero_mul, add_zero,
             zero_add, mul_one, mul_neg, neg_mul, neg_neg, hCol, hOff]; try ring))
    rcases qubit_eq_zero_or_one r0.1 with hr0 | hr0
    · rw [hr0] at hZeq; exact hNotP00 ⟨-1, hZeq⟩
    · rw [hr0] at hZeq; exact hNotP11 ⟨-1, hZeq⟩
  have hLAr_off_ne : ctx.LA r0.1 q0 q1 ≠ 0 := by
    intro h0
    have hU := (ctx.hLA_unit r0.1).1
    have hR := (ctx.hLA_unit r0.1).2
    have h00 : star (ctx.LA r0.1 q0 q0) * ctx.LA r0.1 q0 q0 = 1 := by
      have h1 := congrFun (congrFun hR q0) q0
      rw [Matrix.mul_apply, Finset.sum_eq_add q0 q1 hq01] at h1
      · simp only [Matrix.conjTranspose_apply, h0, star_zero, mul_zero, add_zero, Matrix.one_apply_eq] at h1
        rw [mul_comm]; exact h1
      · intro x _ ⟨hx0, hx1⟩; exfalso
        rcases qubit_eq_zero_or_one x with rfl | rfl <;> rcases qubit_eq_zero_or_one q0 with h' | h' <;>
          rcases qubit_eq_zero_or_one q1 with h'' | h'' <;> simp_all
      · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have h10 : ctx.LA r0.1 q1 q0 = 0 := by
      have h1 := congrFun (congrFun hU q0) q0
      rw [Matrix.mul_apply, Finset.sum_eq_add q0 q1 hq01] at h1
      · simp only [Matrix.conjTranspose_apply, h00, Matrix.one_apply_eq] at h1
        have hSq0 : star (ctx.LA r0.1 q1 q0) * ctx.LA r0.1 q1 q0 = 0 := by linear_combination h1
        exact Complex.normSq_eq_zero.mp (by rw [← Complex.ofReal_eq_zero, ← Complex.mul_conj, mul_comm]; exact hSq0)
      · intro x _ ⟨hx0, hx1⟩; exfalso
        rcases qubit_eq_zero_or_one x with rfl | rfl <;> rcases qubit_eq_zero_or_one q0 with h' | h' <;>
          rcases qubit_eq_zero_or_one q1 with h'' | h'' <;> simp_all
      · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have h11 : star (ctx.LA r0.1 q1 q1) * ctx.LA r0.1 q1 q1 = 1 := by
      have h1 := congrFun (congrFun hU q1) q1
      rw [Matrix.mul_apply, Finset.sum_eq_add q0 q1 hq01] at h1
      · simp only [Matrix.conjTranspose_apply, h0, star_zero, zero_mul, zero_add, Matrix.one_apply_eq] at h1
        exact h1
      · intro x _ ⟨hx0, hx1⟩; exfalso
        rcases qubit_eq_zero_or_one x with rfl | rfl <;> rcases qubit_eq_zero_or_one q0 with h' | h' <;>
          rcases qubit_eq_zero_or_one q1 with h'' | h'' <;> simp_all
      · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hZ00 : pauliZ 0 0 = 1 := by simp [pauliZ]
    have hZ01 : pauliZ 0 1 = 0 := by simp [pauliZ]
    have hZ10 : pauliZ 1 0 = 0 := by simp [pauliZ]
    have hZ11 : pauliZ 1 1 = -1 := by simp [pauliZ]
    have hZeq : (ctx.LA r0.1)ᴴ * pauliZ * ctx.LA r0.1 = (1 : ℂ) • pauliZ := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two]
      rcases hσpm with rfl | rfl <;>
        (simp only [hq0_def, hq1_def, ↓reduceIte, hNeg1Ne1] at h0 h10 h00 h11;
         rcases qubit_eq_zero_or_one a with rfl | rfl <;> rcases qubit_eq_zero_or_one b with rfl | rfl <;>
           (simp only [h0, h10, hZ00, hZ01, hZ10, hZ11, star_zero, mul_zero, zero_mul, add_zero,
             zero_add, mul_one, mul_neg, neg_mul, h00, h11]; try ring))
    rcases qubit_eq_zero_or_one r0.1 with hr0 | hr0
    · rw [hr0] at hZeq; exact hNotP00 ⟨1, hZeq⟩
    · rw [hr0] at hZeq; exact hNotP11 ⟨1, hZeq⟩
  -- Compute matrix elements of `W := (localLiftA g)ᴴ * sharedTemporalOp ctx.LA ctx.LB * localLiftA g` at output row `u`!
  let W : Gate (Bus B) := (localLiftA g)ᴴ * sharedTemporalOp ctx.LA ctx.LB * localLiftA g
  have hWmem : W ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hg) _ ctx.hD_mem) _ hg
  -- First, for any `m ∉ {r0, s0}`: `g (q, m) (a, u) = 0` and `g (q, m) (a, v) = 0`!
  -- And by unitarity (`gᴴ * g = 1`), for any `k ∉ {u, v}` and `m ∈ {r0, s0}`, `g (q, m) (a, k) = 0`!
  have hg_out_zero (q : Qubit) (m : Bus B) (hm : m = r0 ∨ m = s0) (a : Qubit) (k : Bus B)
      (hku : k ≠ u) (hkv : k ≠ v) : g (q, m) (a, k) = 0 := by
    -- Row `(q, m)` of `g` ALREADY has norm² = 1 on columns `{(0, u), (1, u), (0, v), (1, v)}`!
    have hRowSum : ∑ x : Qubit × Bus B, Complex.normSq (g (q, m) x) = 1 := by
      have h1 := congrFun (congrFun hgR (q, m)) (q, m)
      rw [Matrix.mul_apply] at h1
      have hRe := congrArg Complex.re h1
      simpa [Matrix.conjTranspose_apply, Complex.re_sum, mul_comm, star_mul_self_re'] using hRe
    have hOnUV :
        Complex.normSq (g (q, m) (0, u)) + Complex.normSq (g (q, m) (1, u)) +
        Complex.normSq (g (q, m) (0, v)) + Complex.normSq (g (q, m) (1, v)) = 1 := by
      have hNorm1 (z : ℂ) (hz : star z * z = 1) : Complex.normSq z = 1 := by
        have := congrArg Complex.re hz; simpa [star_mul_self_re'] using this
      simp only [hg_u, hg_v, map_mul, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_neg]
      have hcN : Complex.normSq c = 1 := hNorm1 c hcUnit
      have hr0N : Complex.normSq (p 0 r0) = 1 := hNorm1 (p 0 r0) hφ0Unit
      have hs0N : Complex.normSq (p 1 s0) = 1 := hNorm1 (p 1 s0) hφ1Unit
      have hemN : Complex.normSq (em q0) = 1 := hNorm1 (em q0) hem_unit
      have hepN : Complex.normSq (ep q1) = 1 := hNorm1 (ep q1) hep_unit
      rcases hm with rfl | rfl
      · simp only [hp1_r0, map_zero, mul_zero, add_zero, hr0N, hcN, mul_one]
        by_cases hq : q = q0
        · rw [hq, hep_only q0 hq01]; simp [hemN]
        · have hq' : q = q1 := by
            rcases qubit_eq_zero_or_one q with rfl | rfl <;> rcases hσpm with rfl | rfl
            · exact (hq (by simp [hq0_def])).elim
            · simp [hq1_def, hNeg1Ne1]
            · simp [hq1_def]
            · exact (hq (by simp [hq0_def, hNeg1Ne1])).elim
          rw [hq', hem_only q1 hq01.symm]; simp [hepN]
      · simp only [hp0_s0, map_zero, mul_zero, zero_add, hs0N, hcN, mul_one]
        by_cases hq : q = q0
        · rw [hq, hep_only q0 hq01]; simp [hemN]
        · have hq' : q = q1 := by
            rcases qubit_eq_zero_or_one q with rfl | rfl <;> rcases hσpm with rfl | rfl
            · exact (hq (by simp [hq0_def])).elim
            · simp [hq1_def, hNeg1Ne1]
            · simp [hq1_def]
            · exact (hq (by simp [hq0_def, hNeg1Ne1])).elim
          rw [hq', hem_only q1 hq01.symm]; simp [hepN, hcN]
    let S4 : Finset (Qubit × Bus B) := {(0, u), (1, u), (0, v), (1, v)}
    have hS4_sum : ∑ x ∈ S4, Complex.normSq (g (q, m) x) = 1 := by
      have h01 : ((0, u) : Qubit × Bus B) ≠ (1, u) := fun e => Fin.zero_ne_one (congrArg Prod.fst e)
      have h0v : ((0, u) : Qubit × Bus B) ≠ (0, v) := fun e => huv (congrArg Prod.snd e)
      have h01v : ((0, u) : Qubit × Bus B) ≠ (1, v) := fun e => huv (congrArg Prod.snd e)
      have h10v : ((1, u) : Qubit × Bus B) ≠ (0, v) := fun e => huv (congrArg Prod.snd e)
      have h11v : ((1, u) : Qubit × Bus B) ≠ (1, v) := fun e => huv (congrArg Prod.snd e)
      have h0v1v : ((0, v) : Qubit × Bus B) ≠ (1, v) := fun e => Fin.zero_ne_one (congrArg Prod.fst e)
      simp only [S4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h0v, h01v,
        h10v, h11v, h0v1v, or_self, not_false_eq_true, Finset.sum_singleton]
      linarith
    have hRest0 : ∑ x ∈ Finset.univ \ S4, Complex.normSq (g (q, m) x) = 0 := by
      have h1 := Finset.sum_sdiff (Finset.subset_univ S4) (f := fun x => Complex.normSq (g (q, m) x))
      linarith
    have hNotMem : (a, k) ∉ S4 := by
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h' => hku h'.2, fun h' => hku h'.2, fun h' => hkv h'.2, fun h' => hkv h'.2⟩
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hRest0 (a, k)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hNotMem⟩)
    exact Complex.normSq_eq_zero.mp h0
  -- Exact matrix elements of `W` at output row `((a, b1), u)`:
  have hLiftA (U : SiteGate B) (x y : Path) (m₁ m₂ : Bus B) :
      localLiftA U (x, m₁) (y, m₂) = if x.2 = y.2 then U (x.1, m₁) (y.1, m₂) else 0 := by
    simp [localLiftA, agLayout, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hD_entry (a1 b1 a2 b2 : Qubit) (m1 m2 : Bus B) :
      sharedTemporalOp (B := B) ctx.LA ctx.LB ((a1, b1), m1) ((a2, b2), m2) =
      if m1 = m2 then ctx.LA m1.1 a1 a2 * ctx.LB m1.1 b1 b2 else 0 := by
    by_cases hm : m1 = m2
    · subst hm
      rcases qubit_eq_zero_or_one m1.1 with h1 | h1 <;>
        simp [sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, h1]
    · simp [sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, hm]
  have hW_entry (a b1 a' b2 : Qubit) (k : Bus B) :
      W ((a, b1), u) ((a', b2), k) =
      if a' = a ∧ k = u then
        (if a = 0 then ctx.LA r0.1 q0 q0 * ctx.LB r0.1 b1 b2
         else w * ctx.LA r0.1 q0 q0 * ctx.LB s0.1 b1 b2)
      else if a' = a ∧ k = v then
        (if a = 0 then c * star (em q0) * ep q1 * ctx.LA r0.1 q0 q1 * ctx.LB r0.1 b1 b2
         else w * c * star (em q0) * ep q1 * ctx.LA r0.1 q0 q1 * ctx.LB s0.1 b1 b2)
      else 0 := by
    -- Expand `W ((a, b1), u) ((a', b2), k)` via `m ∈ {r0, s0}` and `q1', q2' ∈ {q0, q1}`!
    have hExp : W ((a, b1), u) ((a', b2), k) =
        ∑ q1' : Qubit, ∑ q2' : Qubit, ∑ m : Bus B,
          star (g (q1', m) (a, u)) * (ctx.LA m.1 q1' q2' * ctx.LB m.1 b1 b2) * g (q2', m) (a', k) := by
      change ((localLiftA g)ᴴ * sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g)
        ((a, b1), u) ((a', b2), k) = _
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hL (x2 : Qubit) (y2 : Qubit) (m : Bus B) :
          ((localLiftA g)ᴴ * sharedTemporalOp (B := B) ctx.LA ctx.LB) ((a, b1), u) ((x2, y2), m) =
          ∑ x1 : Qubit, star (g (x1, m) (a, u)) * (ctx.LA m.1 x1 x2 * ctx.LB m.1 b1 y2) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.sum_eq_single b1]
        · rw [Finset.sum_eq_single m]
          · simp [Matrix.conjTranspose_apply, hLiftA, hD_entry]
          · intro l _ hl; simp [hD_entry, hl]
          · intro hm; exact (hm (Finset.mem_univ m)).elim
        · intro y1 _ hy1; exact Finset.sum_eq_zero fun l _ => by
            simp [Matrix.conjTranspose_apply, hLiftA, hy1]
        · intro hb; exact (hb (Finset.mem_univ b1)).elim
      have hStep : ∑ x2 : Qubit, ∑ y2 : Qubit, ∑ m : Bus B,
            ((localLiftA g)ᴴ * sharedTemporalOp (B := B) ctx.LA ctx.LB) ((a, b1), u) ((x2, y2), m) *
              localLiftA g ((x2, y2), m) ((a', b2), k) =
          ∑ x2 : Qubit, ∑ y2 : Qubit, ∑ m : Bus B,
            (∑ x1 : Qubit, star (g (x1, m) (a, u)) * (ctx.LA m.1 x1 x2 * ctx.LB m.1 b1 y2)) *
              (if y2 = b2 then g (x2, m) (a', k) else 0) :=
        Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y2 _ =>
          Finset.sum_congr rfl fun m _ => by rw [hL, hLiftA]
      rw [hStep]
      calc ∑ x2, ∑ y2, ∑ m, (∑ x1, star (g (x1, m) (a, u)) * (ctx.LA m.1 x1 x2 * ctx.LB m.1 b1 y2)) *
              (if y2 = b2 then g (x2, m) (a', k) else 0)
          = ∑ x2, ∑ m, (∑ x1, star (g (x1, m) (a, u)) * (ctx.LA m.1 x1 x2 * ctx.LB m.1 b1 b2)) *
              g (x2, m) (a', k) := by
            refine Finset.sum_congr rfl fun x2 _ => ?_
            rw [Finset.sum_eq_single b2]
            · simp
            · intro y2 _ hy2; exact Finset.sum_eq_zero fun m _ => by simp [hy2]
            · intro hb; exact (hb (Finset.mem_univ b2)).elim
        _ = _ := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]; trans (∑ m, ∑ x1, ∑ x2, star (g (x1, m) (a, u)) * (ctx.LA m.1 x1 x2 * ctx.LB m.1 b1 b2) * g (x2, m) (a', k))
            · refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x1 _ => Finset.sum_comm
    rw [hExp]
    -- In `star (g (q1', m) (a, u))`, ONLY `q1' = q0` and `m = (if a = 0 then r0 else s0)` survives!
    let mA : Bus B := if a = 0 then r0 else s0
    have hSum1 : ∑ q1' : Qubit, ∑ q2' : Qubit, ∑ m : Bus B,
          star (g (q1', m) (a, u)) * (ctx.LA m.1 q1' q2' * ctx.LB m.1 b1 b2) * g (q2', m) (a', k) =
        ∑ q2' : Qubit, star (em q0 * p a mA) * (ctx.LA mA.1 q0 q2' * ctx.LB mA.1 b1 b2) * g (q2', mA) (a', k) := by
      rw [Finset.sum_eq_single q0]
      · refine Finset.sum_congr rfl fun q2' _ => ?_
        rw [Finset.sum_eq_single mA]
        · rw [hg_u]
        · intro m _ hm
          rw [hg_u]
          have hp0 : p a m = 0 := by
            rcases qubit_eq_zero_or_one a with rfl | rfl
            · exact hp0_only m (by simpa [mA] using hm)
            · exact hp1_only m (by simpa [mA] using hm)
          simp [hp0]
        · intro hm; exact (hm (Finset.mem_univ mA)).elim
      · intro q1' _ hq1'; exact Finset.sum_eq_zero fun q2' _ => Finset.sum_eq_zero fun m _ => by
          rw [hg_u, hem_only q1' hq1', zero_mul, star_zero, zero_mul, zero_mul]
      · intro hq; exact (hq (Finset.mem_univ q0)).elim
    rw [hSum1]
    have hmA_mem : mA = r0 ∨ mA = s0 := by rcases qubit_eq_zero_or_one a with rfl | rfl <;> simp [mA]
    by_cases hku : k = u
    · subst k
      rw [Finset.sum_eq_single q0]
      · simp only [hg_u, star_mul']
        by_cases ha' : a' = a
        · rw [ha']
          simp only [↓reduceIte, and_self]
          rcases qubit_eq_zero_or_one a with rfl | rfl
          · simp only [mA, ↓reduceIte]
            calc star (em q0) * star (p 0 r0) * (ctx.LA r0.1 q0 q0 * ctx.LB r0.1 b1 b2) * (em q0 * p 0 r0)
                = (star (em q0) * em q0) * (star (p 0 r0) * p 0 r0) * (ctx.LA r0.1 q0 q0 * ctx.LB r0.1 b1 b2) := by ring
              _ = ctx.LA r0.1 q0 q0 * ctx.LB r0.1 b1 b2 := by rw [hem_unit, hφ0Unit]; ring
          · simp only [mA, Fin.zero_ne_one.symm, ↓reduceIte]
            have hLA_s := hLA_rel q0 q0
            have hZ2 : pauliZ q0 q0 * pauliZ q0 q0 = 1 := by
              rcases qubit_eq_zero_or_one q0 with h' | h' <;> simp [h', pauliZ]
            have hLAs' : ctx.LA s0.1 q0 q0 = w * ctx.LA r0.1 q0 q0 := by
              calc ctx.LA s0.1 q0 q0 = w * (pauliZ q0 q0 * pauliZ q0 q0) * ctx.LA r0.1 q0 q0 := by linear_combination hLA_s
                _ = w * ctx.LA r0.1 q0 q0 := by rw [hZ2, mul_one]
            rw [hLAs']
            calc star (em q0) * star (p 1 s0) * (w * ctx.LA r0.1 q0 q0 * ctx.LB s0.1 b1 b2) * (em q0 * p 1 s0)
                = (star (em q0) * em q0) * (star (p 1 s0) * p 1 s0) * (w * ctx.LA r0.1 q0 q0 * ctx.LB s0.1 b1 b2) := by ring
              _ = w * ctx.LA r0.1 q0 q0 * ctx.LB s0.1 b1 b2 := by rw [hem_unit, hφ1Unit]; ring
        · simp only [ha', false_and, ↓reduceIte]
          have hp0 : p a' mA = 0 := by
            rcases qubit_eq_zero_or_one a with rfl | rfl <;> rcases qubit_eq_zero_or_one a' with rfl | rfl
            · exact (ha' rfl).elim
            · simpa [mA] using hp1_r0
            · simpa [mA] using hp0_s0
            · exact (ha' rfl).elim
          simp [hp0]
      · intro q2' _ hq2'; rw [hg_u, hem_only q2' hq2', zero_mul, mul_zero]
      · intro hq; exact (hq (Finset.mem_univ q0)).elim
    · by_cases hkv : k = v
      · subst k
        rw [Finset.sum_eq_single q1]
        · simp only [hg_v, star_mul']
          by_cases ha' : a' = a
          · rw [ha']
            simp only [hku, and_false, ↓reduceIte, and_self]
            rcases qubit_eq_zero_or_one a with rfl | rfl
            · simp only [mA, ↓reduceIte, pauliZ, Matrix.of_apply, Matrix.cons_val_zero, mul_one]
              calc star (em q0) * star (p 0 r0) * (ctx.LA r0.1 q0 q1 * ctx.LB r0.1 b1 b2) * (ep q1 * (c * p 0 r0))
                  = (star (p 0 r0) * p 0 r0) * (c * star (em q0) * ep q1 * ctx.LA r0.1 q0 q1 * ctx.LB r0.1 b1 b2) := by ring
                _ = c * star (em q0) * ep q1 * ctx.LA r0.1 q0 q1 * ctx.LB r0.1 b1 b2 := by rw [hφ0Unit, one_mul]
            · have hZ11 : pauliZ 1 1 = -1 := by simp [pauliZ]
              simp only [mA, Fin.zero_ne_one.symm, ↓reduceIte, hZ11]
              have hLA_s := hLA_rel q0 q1
              have hZ01 : pauliZ q0 q0 * pauliZ q1 q1 = -1 := by
                rcases hσpm with rfl | rfl <;> simp [hq0_def, hq1_def, hNeg1Ne1, pauliZ]
              have hLAs' : ctx.LA s0.1 q0 q1 = -w * ctx.LA r0.1 q0 q1 := by
                calc ctx.LA s0.1 q0 q1 = w * (pauliZ q0 q0 * pauliZ q1 q1) * ctx.LA r0.1 q0 q1 := by linear_combination hLA_s
                  _ = -w * ctx.LA r0.1 q0 q1 := by rw [hZ01]; ring
              rw [hLAs']
              calc star (em q0) * star (p 1 s0) * (-w * ctx.LA r0.1 q0 q1 * ctx.LB s0.1 b1 b2) * (ep q1 * (c * (-1) * p 1 s0))
                  = (star (p 1 s0) * p 1 s0) * (w * c * star (em q0) * ep q1 * ctx.LA r0.1 q0 q1 * ctx.LB s0.1 b1 b2) := by ring
                _ = w * c * star (em q0) * ep q1 * ctx.LA r0.1 q0 q1 * ctx.LB s0.1 b1 b2 := by rw [hφ1Unit, one_mul]
          · simp only [ha', false_and, ↓reduceIte]
            have hp0 : p a' mA = 0 := by
              rcases qubit_eq_zero_or_one a with rfl | rfl <;> rcases qubit_eq_zero_or_one a' with rfl | rfl
              · exact (ha' rfl).elim
              · simpa [mA] using hp1_r0
              · simpa [mA] using hp0_s0
              · exact (ha' rfl).elim
            simp [hp0]
        · intro q2' _ hq2'; rw [hg_v, hep_only q2' hq2', zero_mul, mul_zero]
        · intro hq; exact (hq (Finset.mem_univ q1)).elim
      · simp only [hku, hkv, and_false, ↓reduceIte]
        exact Finset.sum_eq_zero fun q2' _ => by rw [hg_out_zero q2' mA hmA_mem a' k hku hkv, mul_zero]
  -- Now evaluate `pop_u(W)(X)` for any `X : CMatrix (Bus B) (Bus B)` with `X u u = 0 ∧ X v v = 0`:
  -- `pop_u(W)(X) = X u v * γ + X v u * star γ`, where `γ := ctx.LA r0.1 q0 q0 * star (c * star (em q0) * ep q1 * ctx.LA r0.1 q0 q1) ≠ 0`!
  let γ : ℂ := ctx.LA r0.1 q0 q0 * star (c * star (em q0) * ep q1 * ctx.LA r0.1 q0 q1)
  have hγNe : γ ≠ 0 := by
    have hem0ne : em q0 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hem_unit; exact zero_ne_one hem_unit
    have hep1ne : ep q1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hep_unit; exact zero_ne_one hep_unit
    exact mul_ne_zero hLAr_diag_ne (star_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hcNe (star_ne_zero.mpr hem0ne)) hep1ne) hLAr_off_ne))
  have hRhoDiag (a : Qubit) : (∑ b : Qubit, ctx.ω.matrix (a, b) (a, b)) = (1 / 2 : ℂ) := by
    have hEq : sliceA_r3 ctx.ω.matrix (1 : QMat) 0 0 = sliceA_r3 ctx.ω.matrix (1 : QMat) 1 1 :=
      (h.sliceA (sliceA_r3 ctx.ω.matrix (1 : QMat))).mp ⟨1, rfl⟩
    have hTr : sliceA_r3 ctx.ω.matrix (1 : QMat) 0 0 + sliceA_r3 ctx.ω.matrix (1 : QMat) 1 1 = 1 := by
      have h1 := ctx.ω.trace_one
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h1
      simp only [sliceA_r3, Matrix.one_apply, Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one,
        Fin.zero_ne_one.symm, mul_one, mul_zero, add_zero, zero_add]
      linear_combination h1
    have hVal (a' : Qubit) : sliceA_r3 ctx.ω.matrix (1 : QMat) a' a' = ∑ b : Qubit, ctx.ω.matrix (a', b) (a', b) := by
      simp [sliceA_r3, Matrix.one_apply, Fin.sum_univ_two]
    rw [← hVal a]
    rcases qubit_eq_zero_or_one a with rfl | rfl
    · linear_combination (1 / 2 : ℂ) * hTr + (1 / 2 : ℂ) * hEq
    · linear_combination (1 / 2 : ℂ) * hTr - (1 / 2 : ℂ) * hEq
  have hPopW (X : CMatrix (Bus B) (Bus B)) (hXuu : X u u = 0) (hXvv : X v v = 0) :
      (compressedEffect ctx.ω.matrix W u * X).trace = X u v * γ + X v u * star γ := by
    rw [compressedEffect_trace_eq_diag_sum, Fintype.sum_prod_type]
    have hEach (a : Qubit) :
        (∑ b1 : Qubit, (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) ((a, b1), u) ((a, b1), u)) =
        (1 / 2 : ℂ) * (X u v * γ + X v u * star γ) := by
      -- For fixed `a`, `W ((a, b1), u) ((a', b2), k)` is nonzero ONLY for `a' = a` and `k ∈ {u, v}`!
      have hExpand (b1 : Qubit) :
          (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) ((a, b1), u) ((a, b1), u) =
          ∑ b2 : Qubit, ∑ b3 : Qubit,
            (W ((a, b1), u) ((a, b2), u) * ctx.ω.matrix (a, b2) (a, b3) * X u v *
              star (W ((a, b1), u) ((a, b3), v)) +
             W ((a, b1), u) ((a, b2), v) * ctx.ω.matrix (a, b2) (a, b3) * X v u *
              star (W ((a, b1), u) ((a, b3), u))) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_comm]
          have hK2 (b3 : Qubit) :
              ∑ k2 : Bus B, (W * (ctx.ω.matrix ⊗ₖ X)) ((a, b1), u) ((a, b3), k2) * Wᴴ ((a, b3), k2) ((a, b1), u) =
              (W * (ctx.ω.matrix ⊗ₖ X)) ((a, b1), u) ((a, b3), u) * star (W ((a, b1), u) ((a, b3), u)) +
              (W * (ctx.ω.matrix ⊗ₖ X)) ((a, b1), u) ((a, b3), v) * star (W ((a, b1), u) ((a, b3), v)) := by
            rw [Finset.sum_eq_add u v huv]
            · simp [Matrix.conjTranspose_apply]
            · intro k2 _ ⟨h1, h2⟩; simp [Matrix.conjTranspose_apply, hW_entry, h1, h2]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          have hLeft (b3 : Qubit) (k2 : Bus B) :
              (W * (ctx.ω.matrix ⊗ₖ X)) ((a, b1), u) ((a, b3), k2) =
              ∑ b2 : Qubit, (W ((a, b1), u) ((a, b2), u) * (ctx.ω.matrix (a, b2) (a, b3) * X u k2) +
                W ((a, b1), u) ((a, b2), v) * (ctx.ω.matrix (a, b2) (a, b3) * X v k2)) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a]
            · refine Finset.sum_congr rfl fun b2 _ => ?_
              rw [Finset.sum_eq_add u v huv]
              · simp [Matrix.kroneckerMap_apply]
              · intro k1 _ ⟨h1, h2⟩; simp [hW_entry, h1, h2]
              · intro h'; exact (h' (Finset.mem_univ _)).elim
              · intro h'; exact (h' (Finset.mem_univ _)).elim
            · intro a' _ ha'; exact Finset.sum_eq_zero fun b2 _ => Finset.sum_eq_zero fun k1 _ => by
                simp [hW_entry, ha']
            · intro ha; exact (ha (Finset.mem_univ a)).elim
          rw [Finset.sum_comm]; simp_rw [hK2, hLeft, hXuu, hXvv, mul_zero, zero_add, add_zero, Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b2 _ => ?_
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b3 _ => by ring
        · intro a' _ ha'; exact Finset.sum_eq_zero fun b3 _ => Finset.sum_eq_zero fun k2 _ => by
            simp [Matrix.conjTranspose_apply, hW_entry, ha']
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      simp_rw [hExpand]
      -- Swap `∑ b1` inside to cancel `LBᴴ * LB = 1`!
      have hLB_unit (o : Qubit) (b2 b3 : Qubit) :
          ∑ b1 : Qubit, ctx.LB o b1 b2 * star (ctx.LB o b1 b3) = if b3 = b2 then 1 else 0 := by
        have h1 := congrFun (congrFun (ctx.hLB_unit o).1 b3) b2
        rw [Matrix.mul_apply] at h1
        simpa [Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm] using h1
      -- Factor out `γ` and `star γ` for `a = 0` and `a = 1`:
      have hSumB1 (b2 b3 : Qubit) :
          ∑ b1 : Qubit,
            (W ((a, b1), u) ((a, b2), u) * ctx.ω.matrix (a, b2) (a, b3) * X u v *
              star (W ((a, b1), u) ((a, b3), v)) +
             W ((a, b1), u) ((a, b2), v) * ctx.ω.matrix (a, b2) (a, b3) * X v u *
              star (W ((a, b1), u) ((a, b3), u))) =
          (if b3 = b2 then ctx.ω.matrix (a, b2) (a, b2) * (X u v * γ + X v u * star γ) else 0) := by
        rcases qubit_eq_zero_or_one a with rfl | rfl
        · simp only [hW_entry, huv.symm, ↓reduceIte, and_self, and_false]
          trans (∑ b1 : Qubit, ctx.LB r0.1 b1 b2 * star (ctx.LB r0.1 b1 b3)) *
              (ctx.ω.matrix (0, b2) (0, b3) * (X u v * γ + X v u * star γ))
          · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b1 _ => ?_
            simp only [γ, star_mul', star_star]; ring
          · rw [hLB_unit r0.1 b2 b3]
            by_cases h23 : b3 = b2
            · subst h23; simp
            · simp [h23]
        · simp only [hW_entry, huv.symm, ↓reduceIte, and_self, and_false, Fin.zero_ne_one.symm]
          trans (star w * w) * (∑ b1 : Qubit, ctx.LB s0.1 b1 b2 * star (ctx.LB s0.1 b1 b3)) *
              (ctx.ω.matrix (1, b2) (1, b3) * (X u v * γ + X v u * star γ))
          · rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun b1 _ => ?_
            simp only [γ, star_mul', star_star]; ring
          · rw [hwSq, one_mul, hLB_unit s0.1 b2 b3]
            by_cases h23 : b3 = b2
            · subst h23; simp
            · simp [h23]
      calc ∑ b1, ∑ b2, ∑ b3,
            (W ((a, b1), u) ((a, b2), u) * ctx.ω.matrix (a, b2) (a, b3) * X u v *
              star (W ((a, b1), u) ((a, b3), v)) +
             W ((a, b1), u) ((a, b2), v) * ctx.ω.matrix (a, b2) (a, b3) * X v u *
              star (W ((a, b1), u) ((a, b3), u)))
          = ∑ b2, ∑ b3, ∑ b1,
            (W ((a, b1), u) ((a, b2), u) * ctx.ω.matrix (a, b2) (a, b3) * X u v *
              star (W ((a, b1), u) ((a, b3), v)) +
             W ((a, b1), u) ((a, b2), v) * ctx.ω.matrix (a, b2) (a, b3) * X v u *
              star (W ((a, b1), u) ((a, b3), u))) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b2 _ => Finset.sum_comm
        _ = ∑ b2, ∑ b3, (if b3 = b2 then ctx.ω.matrix (a, b2) (a, b2) * (X u v * γ + X v u * star γ) else 0) := by
            refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b3 _ => hSumB1 b2 b3
        _ = (∑ b2, ctx.ω.matrix (a, b2) (a, b2)) * (X u v * γ + X v u * star γ) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b2 _ => ?_
            rw [Finset.sum_eq_single b2]
            · simp
            · intro b3 _ hb3; simp [hb3]
            · intro hb; exact (hb (Finset.mem_univ b2)).elim
        _ = (1 / 2 : ℂ) * (X u v * γ + X v u * star γ) := by rw [hRhoDiag a]
    simp_rw [hEach, Fin.sum_univ_two]; ring
  -- Apply `hPopW` to `X_anti` (`h.H u v • |u⟩⟨v| - h.H v u • |v⟩⟨u|`) AND `X_diff` (with a second edge from `2 ≤ h.edgeCount`)!
  let Xanti : CMatrix (Bus B) (Bus B) :=
    h.H u v • Matrix.single u v 1 - h.H v u • Matrix.single v u 1
  have hXanti_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T Xanti := by
    refine (h.kernel Xanti).mpr ⟨fun k => ?_, ?_⟩
    · simp only [Xanti, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases h1 : u = k
      · subst h1; simp [huv.symm]
      · by_cases h2 : v = k
        · subst h2; simp [huv]
        · simp [h1, h2]
    · simp only [Xanti, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]; ring
  have hEqAnti : h.H u v * γ - h.H v u * star γ = 0 := by
    have h0 := (ctx.hAnn W hWmem Xanti hXanti_ker).2 u
    rw [hPopW Xanti] at h0
    · simpa [Xanti, Matrix.single_apply, huv, huv.symm] using h0
    · simp [Xanti, huv.symm]
    · simp [Xanti, huv]
  -- Extract a second edge `{u2, v2}` disjoint from `{u, v}` via `three_edges_have_two`:
  obtain ⟨i1, j1, i2, j2, hi1j1, hi2j2, hDiff12⟩ := three_edges_have_two h.H h.hermitian hCount2
  have hExOther : ∃ u2 v2 : Bus B, h.H u2 v2 ≠ 0 ∧ u2 ≠ u ∧ u2 ≠ v ∧ v2 ≠ u ∧ v2 ≠ v := by
    have hComp (x y : Bus B) (hxy : h.H x y ≠ 0) (hNe : compOf h.H h.hermitian x ≠ compOf h.H h.hermitian u) :
        x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v := by
      have hCuEq : compOf h.H h.hermitian v = compOf h.H h.hermitian u :=
        ((compOf_eq_iff h.H h.hermitian u v).mpr (Relation.ReflTransGen.single ⟨huv, hHuv⟩)).symm
      have hCxy : compOf h.H h.hermitian y = compOf h.H h.hermitian x :=
        ((compOf_eq_iff h.H h.hermitian x y).mpr
          (Relation.ReflTransGen.single ⟨fun e => hxy (e ▸ h.diagonal_zero x), hxy⟩)).symm
      refine ⟨fun e => hNe (e ▸ rfl), fun e => hNe (e ▸ hCuEq),
        fun e => hNe (hCxy.symm.trans (e ▸ rfl)), fun e => hNe (hCxy.symm.trans (e ▸ hCuEq))⟩
    by_cases h1 : compOf h.H h.hermitian i1 = compOf h.H h.hermitian u
    · have h2 : compOf h.H h.hermitian i2 ≠ compOf h.H h.hermitian u := by rw [← h1]; exact hDiff12.symm
      obtain ⟨a, b, c', d⟩ := hComp i2 j2 hi2j2 h2
      exact ⟨i2, j2, hi2j2, a, b, c', d⟩
    · obtain ⟨a, b, c', d⟩ := hComp i1 j1 hi1j1 h1
      exact ⟨i1, j1, hi1j1, a, b, c', d⟩
  obtain ⟨u2, v2, hH2, hu2u, hu2v, hv2u, hv2v⟩ := hExOther
  have hu2v2 : u2 ≠ v2 := fun e => hH2 (e ▸ h.diagonal_zero u2)
  have hH2' : h.H v2 u2 ≠ 0 := by
    have h1 := congrFun (congrFun h.hermitian.eq v2) u2
    simp only [Matrix.conjTranspose_apply] at h1; rw [← h1]; exact star_ne_zero.mpr hH2
  let c2 : ℂ := h.H u2 v2 * h.H v2 u2
  let c1 : ℂ := h.H u v * h.H v u
  have hc2Ne : c2 ≠ 0 := mul_ne_zero hH2 hH2'
  let Xdiff : CMatrix (Bus B) (Bus B) :=
    c2 • (h.H u v • Matrix.single u v 1 + h.H v u • Matrix.single v u 1) -
    c1 • (h.H u2 v2 • Matrix.single u2 v2 1 + h.H v2 u2 • Matrix.single v2 u2 1)
  have hXdiff_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T Xdiff := by
    refine (h.kernel Xdiff).mpr ⟨fun k => ?_, ?_⟩
    · simp only [Xdiff, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
      have h0 (x y : Bus B) (hxy : x ≠ y) : (if x = k ∧ y = k then (1 : ℂ) else 0) = 0 :=
        if_neg fun ⟨h1, h2⟩ => hxy (h1.trans h2.symm)
      rw [h0 u v huv, h0 v u huv.symm, h0 u2 v2 hu2v2, h0 v2 u2 hu2v2.symm]; ring
    · simp only [Xdiff, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_single, smul_eq_mul,
        MulOpposite.op_one, one_smul, c1, c2]; ring
  have hEqDiff : c2 * (h.H u v * γ + h.H v u * star γ) = 0 := by
    have h0 := (ctx.hAnn W hWmem Xdiff hXdiff_ker).2 u
    rw [hPopW Xdiff] at h0
    · have hUV : Xdiff u v = c2 * h.H u v := by
        simp [Xdiff, huv, huv.symm, hu2u, hu2v, hv2u, hv2v]
      have hVU : Xdiff v u = c2 * h.H v u := by
        simp [Xdiff, huv, huv.symm, hu2u, hu2v, hv2u, hv2v]
      rw [hUV, hVU] at h0; linear_combination h0
    · simp [Xdiff, huv.symm, hu2u, hv2u]
    · simp [Xdiff, huv, hu2v, hv2v]
  have hSumZero : h.H u v * γ + h.H v u * star γ = 0 := (mul_eq_zero.mp hEqDiff).resolve_left hc2Ne
  have hProdZero : h.H u v * γ = 0 := by linear_combination (1 / 2 : ℂ) * (hEqAnti + hSumZero)
  exact mul_ne_zero hHuv hγNe hProdZero

end Section1AllZActiveKill

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4BClose

/-! ## Section 2: `C4B_REGIME3_ADV_EDGE2_16` Closure Modulo `ZeroCrossOff` & `4 → 3` Partition Shrink -/

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Le2Close
open HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeClose
open HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open HeadlineShadowGQuantumB2R3EqTiltedFinitePartition
open HeadlineShadowGQuantumB2R3EqTiltedCell1Close
open HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open HeadlineShadowGQuantumB2R3EqTiltedCell4Finish
open HeadlineShadowGQuantumB2R3EqTiltedCell4BClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private siteBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private false_of_eq_tilted_c1_edge2_all_sameOrder from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell1Close
open private c4_zeroCrossOff_of_no_two_sameOrder_edges from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Close

/-- Short-name top-level export of Duty 1 (`hAllZ` multi-edge active-Alice elimination). -/
theorem eq_tilted_c4b_allZ_kill
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hCount2 : 2 ≤ h.edgeCount)
    (hNotP00 : ¬ ClockP00 ctx) (hNotP11 : ¬ ClockP11 ctx) (hP01 : ClockP01 ctx)
    (hZeroAll : ∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)
    (hAllZ : ∀ (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (O : CMatrix Qubit Qubit) (u v : Qubit × B),
      localLiftA g ∈ ctx.G → u ≠ v →
      ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) u v = z • pauliZ)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G) :
    HasDiagonalMediatorOrbit g :=
  eq_tilted_c4b_allZ_active_false ctx h hCount2 hNotP00 hNotP11 hP01 hZeroAll hAllZ g hg

/-- **100% OF `C4B_REGIME3_ADV_EDGE2_16` CLOSED GIVEN ONLY `ZeroCrossOff` (`False`):**
Eliminates ALL `hBranch`, `hAllZ`, and `Br2` obligations across every `2 ≤ h.edgeCount ≤ 16`
instance (both all-same-order and ≥1 cross-order, both `edgeCount = 2` and `3 ≤ edgeCount`). -/
theorem eq_tilted_c4b_of_zeroCrossOff
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (rest : ℕ) (hrest : 0 < rest) :
    letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
    ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest))
      (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
      (h : EquatorialTiltedMatchingContext ctx),
      m.core.order = .shared rest e → ctx.ω = m.point.matter →
      (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
      (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
      localCircuit wordLetters = ctx.T →
      localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
      ctx.T = reindexedCircuit m e m.core.word →
      partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
      EqTiltedCell_C4B_REGIME3_ADV_EDGE2_16 ctx h →
      (∀ (g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest))),
        localLiftA g ∈ ctx.G →
        ∀ (O : CMatrix Qubit Qubit) (i j : Qubit × Fin rest), i.1 ≠ j.1 → h.H i j = 0 →
        siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * g) i j = 0) →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  intro e ctx wordLetters _temporalLetters h hLayout hω hWmem _hTmem hWT _hTD hCirc _hOut hC4B hZeroCross
  rcases hC4B with ⟨hGe2, _hLe16, hNotP00, hNotP11, hP01⟩
  have hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ := fun w hw => hNotP00 ⟨w, hw⟩
  have hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ := fun w hw => hNotP11 ⟨w, hw⟩
  have hZeroAll : ∀ g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
      localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g :=
    fun g hg => eq_tilted_regime3_zeroOffPhase_of_zeroCrossOff ctx h hR00 hR11 g hg (hZeroCross g hg)
  obtain ⟨K, f, _, _, _, _, _, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  -- Derive `hBranch` unconditionally from `eq_tilted_c4b_allZ_active_false`!
  have hBranch :
      (∃ gB : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
        localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
      (∃ (gA₀ : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)))
        (O : CMatrix Qubit Qubit) (u v : Qubit × Fin rest),
        localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
        ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * gA₀) u v ≠ z • pauliZ) ∨
      (∀ gA : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)),
        localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA) := by
    by_cases hAllZ : ∀ (g : CMatrix (Qubit × (Qubit × Fin rest)) (Qubit × (Qubit × Fin rest)))
        (O : CMatrix Qubit Qubit) (u v : Qubit × Fin rest),
        localLiftA g ∈ ctx.G → u ≠ v →
        ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * g) u v = z • pauliZ
    · exact Or.inr (Or.inr fun g hg =>
        eq_tilted_c4b_allZ_active_false ctx h hGe2 hNotP00 hNotP11 hP01 hZeroAll hAllZ g hg)
    · push_neg at hAllZ
      obtain ⟨gA₀, O, u, v, hgA₀, huv, hNotZ⟩ := hAllZ
      exact Or.inr (Or.inl ⟨gA₀, O, u, v, hgA₀, huv, hNotZ⟩)
  by_cases hGe3 : 3 ≤ h.edgeCount
  · exact (false_of_eq_tilted_zeroOffPhase_ge3_of_nonZ_or_activeBob_or_inactive ctx h wordLetters
      hWmem hWT (K * ctx.ω.matrix) f hCompare hGe3 hZeroAll hBranch).elim
  · have hTwo : h.edgeCount = 2 := by omega
    by_cases hExCross : ∃ u v : Qubit × Fin rest, h.H u v ≠ 0 ∧ u.1 ≠ v.1
    · exact (false_of_eq_tilted_regime3_zeroCrossOff_edge2_exists_crossOrder ctx h wordLetters
        hWmem hWT (K * ctx.ω.matrix) f hCompare hTwo hExCross hR00 hR11 hZeroCross hBranch).elim
    · push_neg at hExCross
      exact (false_of_eq_tilted_c1_edge2_all_sameOrder ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hCompare hTwo hExCross hR00 hR11 hZeroAll).elim

/-- **UNCONDITIONAL `C4B_REGIME3_ADV_EDGE2_16` CLOSURE FOR ALL GRAPHS WITHOUT TWO SAME-ORDER EDGES
OF OPPOSITE ORDERS:**
Plugs compiled `c4_zeroCrossOff_of_no_two_sameOrder_edges` (`Cell4Close.lean`) directly into
`eq_tilted_c4b_close_of_zeroCrossOff`. -/
theorem eq_tilted_c4b_no_opp_sameOrder
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (rest : ℕ) (hrest : 0 < rest) :
    letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
    ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest))
      (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
      (h : EquatorialTiltedMatchingContext ctx),
      m.core.order = .shared rest e → ctx.ω = m.point.matter →
      (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
      (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
      localCircuit wordLetters = ctx.T →
      localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
      ctx.T = reindexedCircuit m e m.core.word →
      partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
      EqTiltedCell_C4B_REGIME3_ADV_EDGE2_16 ctx h →
      (¬ ∃ (u₁ v₁ u₂ v₂ : Qubit × Fin rest),
        u₁ ≠ v₁ ∧ h.H u₁ v₁ ≠ 0 ∧ u₁.1 = v₁.1 ∧
        u₂ ≠ v₂ ∧ h.H u₂ v₂ ≠ 0 ∧ u₂.1 = v₂.1 ∧ u₁.1 ≠ u₂.1) →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  intro e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hC4B hNoPair
  refine eq_tilted_c4b_of_zeroCrossOff kappa m hBase hShadow hBg rest hrest
    e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hC4B ?_
  intro g hg O i j hij hHij
  have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgL
  exact c4_zeroCrossOff_of_no_two_sameOrder_edges ctx h hC4B.2.2.1 hC4B.2.2.2.1 hC4B.2.2.2.2
    hNoPair g hg hgL hgR O i j (fun hEq => hij (congrArg Prod.fst hEq)) hHij

/-- **FROZEN 4-CELL PARTITION `EQ_TILTED_EDGE_REGIME_4CELL_V2` SHRUNK FROM 4 TO 3 OPEN CELLS
(`C4A_REGIME3_ADV_EDGE1` PAID VIA `eq_tilted_cell4a_close`, AND `C4B_REGIME3_ADV_EDGE2_16` REDUCED
TO ITS SINGLE ATOMIC TWO-SAME-ORDER-EDGE `ZeroCrossOff` CALLBACK):** -/
theorem eq_tilted_v2_3cells_c4a_paid
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hEqTilted : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        Nonempty (EquatorialTiltedMatchingContext ctx))
    (hC2 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (h : EquatorialTiltedMatchingContext ctx),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
        EqTiltedCell_C2_REGIME2_V2 ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (h : EquatorialTiltedMatchingContext ctx),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
        EqTiltedCell_C3_REGIME4_V2 ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC4B : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (h : EquatorialTiltedMatchingContext ctx),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
        EqTiltedCell_C4B_REGIME3_ADV_EDGE2_16 ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  eq_tilted_v2_3cells_remaining kappa m hBase hShadow hBg hEqTilted hC2 hC3 hC4B

end SixBirdsQGGR.Verdict
