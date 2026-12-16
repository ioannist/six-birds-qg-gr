import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BClockNonFlipClose

/-!
# Universal `1B ClockNonFlip` Structural Laws & Exact `ℚ(i)` `FS13` Abstract-`⟨T, D⟩`
Obstruction Inside Frozen Cell `R1_1B_C1_CLOCK_NONFLIP_V2`

Strictly additive Lean 4 module under
`WAVE-20261205B-1B-CELL1-CLOCK-NONFLIP-WHOLE-CELL-CLOSE-NEON`
(`V2.V.ROWS.Q.1B`, route `ROUTE-R1-1B-SIGNED-WITNESS`, Launch `2/3` on frozen 2-cell partition
`R1_1B_CLOCK_FLIP_2CELL_V2`), importing ONLY frozen verified `#241`
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BClockNonFlipClose` with ZERO edits to any
frozen upstream file and strictly standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.

## Six Core Uniform & Exact-`ℚ(i)` Theorems (All `< 55`-char Top-Level Exports)
1. **`r1_1b_nonflip_commutant_scalar`:**
   Universal Schur-irreducibility across 100% of `R1_1B_C1_CLOCK_NONFLIP_V2` (arbitrary finite
   nonempty bus `B`, BOTH one-pure orientations, BOTH `OneSiteNonFlip` and `BothNonFlip`):
   every `4 × 4` matrix commuting with `ω`, `LA 0 ⊗ₖ LB 0`, and `LA 1 ⊗ₖ LB 1` is scalar (`c • 1`).
2. **`r1_1b_compare_sector_decouple`:**
   Universal `hCompare` output-order localization across 100% of `1B` (arbitrary finite nonempty
   bus `B`, BOTH one-pure orientations, **BOTH Case K1 AND Case K2** simultaneously):
   `∀ i j, f i ≠ f j → H i j = 0`, AND `f` is non-constant on order `0`
   (`∃ b₁ b₂ : B, f (0, b₁) = 1 ∧ f (0, b₂) = -1`, forcing `|B| ≥ 2`).
3. **`r1_1b_pure_gauge_trace_inv`:**
   Pure-kernel gauge invariance: for any pure `σ` (`det = 0, σ ≠ 0`), full-rank non-scalar `τ`,
   and any unitary `U` on `Path` preserving `ω = σ ⊗ₖ τ` (`U * (σ ⊗ₖ τ) * Uᴴ = σ ⊗ₖ τ`),
   conjugation `U * (LA₁ ⊗ₖ LB₁) * Uᴴ = LA₁' ⊗ₖ LB₁'` preserves the pure-site clock-flip
   condition `(LA₁ * σ).trace = 0` (and `((LA₁)ᴴ * LA₀ * σ).trace = 0` whenever `Commute LA₀ σ`),
   proving `PureSiteNonFlip` is strictly unreachable from `ClockFlip` by `ω`-preserving
   order-conditioned conjugation `C = 1 ⊗ₖ P₀ + U ⊗ₖ P₁`.
4. **`r1_1b_nf_abstract_TD_counter` (`FS13` Information Obstruction Inside Cell 1!):**
   Constructs the exact `ℚ(i)` full-group strongly-NPT `QuantumContext (Fin 3)` (`c1bNFContext`)
   strictly inside frozen cell `R1_1B_C1_CLOCK_NONFLIP_V2` (`σ.det = 0 ∧ τ.det ≠ 0`,
   `(relClockB1B * τ).trace = 7/25 ≠ 0`), via pure-kernel order-conditioned conjugation
   `C := 1 ⊗ₖ P₀ + (|0⟩⟨0| ⊗ₖ 1 + |1⟩⟨1| ⊗ₖ (LB₁ * X)) ⊗ₖ P₁` of frozen `#224`'s
   `c1bCounterContext`, satisfying 100% of every abstract `⟨T, D⟩` hypothesis of
   `r1_1b_clock_flip_2cell_partition` Cell `hC1` while attaining exact rational negativity
   `4/57 > 11/1000` on valid bus density `ρ = |+₀₁⟩⟨+₀₁|`.
5. **`r1_1b_nf_abstract_TD_mirror`:**
   Symmetric mixed–pure orientation mirror (`σ.det ≠ 0 ∧ τ.det = 0`) of `r1_1b_nf_abstract_TD_counter`
   strictly inside `R1_1B_C1_CLOCK_NONFLIP_V2`.
6. **`r1_1b_nf_counter_killed_DA_DB`:**
   Proves on the SAME `c1bNFContext` witness that literal local clocks `D_A, D_B` (`D_A * D_B = D_nf`)
   immediately break `hAnn` on `matUnit (0, 0) (1, 2) ∈ InQuantumShadowKernel` at exact rational
   entries `256/475 ≠ 0` and `-256/475 ≠ 0`, forcing `D_A ∉ c1bNFContext.G` and
   `D_B ∉ c1bNFContext.G`.

Per strict `FS1`/`FS6`/`FS8`/`FS13` honesty, because `r1_1b_nf_abstract_TD_counter` proves that
NO abstract `⟨T, D⟩`-only route can discharge `R1_1B_C1_CLOCK_NONFLIP_V2`, this module deliberately
does NOT emit any fake or conditional `r1_1b_cell1_clock_nonflip_close`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BClockNonFlipFinish

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR1SepClockBoundary
open HeadlineShadowGQuantumB2NativeR1LiteralPolytope
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1BFinitePartition
open HeadlineShadowGQuantumB2NativeR1OnePureAdjointClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1BCell1Obstruction
open HeadlineShadowGQuantumB2NativeR1BCell1LiteralClose
open HeadlineShadowGQuantumB2NativeR1BClockNonFlipClose

open private factors_ne_zero_of_prod_omega from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BClockNonFlipClose

open private IsPhiPair IsPsiPair bellBlockGate bellProj bellVec in01 c1bR01 c1bCounterT
  c1bCounterH c1bCounterF c1bCounterOmega c1bCounterOmegaMat c1bSigma c1bTau c1bRho01 c1bRho01Vec
  c1bLA c1bLB c1bSwap25 c1bUbm c1bUpsi c1bZord c1bSigmaDensity c1bTauDensity pauliZ pauliX
  permMat swap25Equiv psiCycleEquiv
  c1bCounter_exact_ker_iff c1bCounter_reached_comparison c1bCounter_in_cell1
  c1bCounter_terminalPT_rho01_eq c1bPT01_negativity c1bPT01_not_shifted_psd c1bPT01_not_psd
  c1bCounter_terminalMatterH_ne_zero bellBlockGate_conjTranspose trace_eq_zero_of_symm01_ker
  inQuantumShadowKernel_swap_iff swapWholeMatrix_kronecker from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BCell1LiteralClose

private abbrev Label (B : Type) := Qubit × B
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev L3 := Label (Fin 3)
private abbrev B3 := BusMat (Fin 3)
private abbrev G3 := Gate (Fin 3)

/-! ## Section 1: Universal `1B ClockNonFlip` Schur-Irreducibility (`Comm(ω, L₀, L₁) = ℂ · I₄`) -/

section CommutantScalar

private lemma relClock_unitary (L : Qubit → QMat)
    (hLu : ∀ c, (L c)ᴴ * L c = 1 ∧ L c * (L c)ᴴ = 1) :
    ((L 1)ᴴ * L 0)ᴴ * ((L 1)ᴴ * L 0) = 1 ∧ ((L 1)ᴴ * L 0) * ((L 1)ᴴ * L 0)ᴴ = 1 := by
  constructor
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (L 1) (L 1)ᴴ, (hLu 1).2, Matrix.one_mul, (hLu 0).1]
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (L 0) (L 0)ᴴ, (hLu 0).2, Matrix.one_mul, (hLu 1).1]

private lemma unitary_conj_unitary (U A : QMat)
    (hUu : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hAu : Aᴴ * A = 1 ∧ A * Aᴴ = 1) :
    (Uᴴ * A * U)ᴴ * (Uᴴ * A * U) = 1 ∧ (Uᴴ * A * U) * (Uᴴ * A * U)ᴴ = 1 := by
  have hUU (X : QMat) : U * (Uᴴ * X) = X := by rw [← Matrix.mul_assoc, hUu.2, Matrix.one_mul]
  constructor
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hUU, ← Matrix.mul_assoc Aᴴ A, hAu.1, Matrix.one_mul, hUu.1]
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hUU, ← Matrix.mul_assoc A Aᴴ, hAu.2, Matrix.one_mul, hUu.1]

private lemma unitary_two_normSq_eq (R : QMat) (hRu : Rᴴ * R = 1 ∧ R * Rᴴ = 1) :
    Complex.normSq (R 0 1) = Complex.normSq (R 1 0) ∧
    Complex.normSq (R 0 0) = Complex.normSq (R 1 1) := by
  have hr0 := congrArg Complex.re (congrFun (congrFun hRu.2 0) 0)
  have hr1 := congrArg Complex.re (congrFun (congrFun hRu.2 1) 1)
  have hc0 := congrArg Complex.re (congrFun (congrFun hRu.1 0) 0)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Complex.add_re, Complex.one_re] at hr0 hr1 hc0
  have hre (z : ℂ) : (z * star z).re = Complex.normSq z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hre' (z : ℂ) : (star z * z).re = Complex.normSq z := by rw [mul_comm, hre]
  rw [hre, hre] at hr0 hr1
  rw [hre', hre'] at hc0
  exact ⟨by linarith, by linarith⟩

/-- Spectral diagonalization of a pure `2 × 2` PSD matrix (`det = 0, σ ≠ 0`) into `s • |0⟩⟨0|`. -/
private lemma pure_qubit_spectral_e00 (σ : QMat) (hσ : σ.PosSemidef)
    (hdet : σ.det = 0) (hne : σ ≠ 0) :
    ∃ (U : QMat) (s : ℝ),
      (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧ 0 < s ∧
      σ = U * Matrix.diagonal ![(s : ℂ), 0] * Uᴴ := by
  let V : QMat := hσ.isHermitian.eigenvectorUnitary
  let ev : Qubit → ℝ := hσ.isHermitian.eigenvalues
  have hVu : Vᴴ * V = 1 ∧ V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Unitary.mem_iff.mp hσ.isHermitian.eigenvectorUnitary.2
  have hD_eq : Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] = Matrix.diagonal (fun i => (ev i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hSpec : σ = V * Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] * Vᴴ := by
    rw [hD_eq]
    simpa only [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hσ.isHermitian.spectral_theorem
  have hDet0 : (ev 0 : ℂ) * (ev 1 : ℂ) = 0 := by
    have hDetSpec := congrArg Matrix.det hSpec
    rw [hdet, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two] at hDetSpec
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hDetSpec
    have hDetV : V.det * Vᴴ.det = 1 := by
      rw [← Matrix.det_mul, hVu.2, Matrix.det_one]
    have hMul : (V.det * Vᴴ.det) * ((ev 0 : ℂ) * (ev 1 : ℂ)) = 0 := by
      linear_combination -hDetSpec
    rw [hDetV, one_mul] at hMul
    exact hMul
  have hProd0 : ev 0 = 0 ∨ ev 1 = 0 := by
    rcases mul_eq_zero.mp hDet0 with h0 | h1
    · left; exact_mod_cast h0
    · right; exact_mod_cast h1
  have h0nn : 0 ≤ ev 0 := hσ.eigenvalues_nonneg 0
  have h1nn : 0 ≤ ev 1 := hσ.eigenvalues_nonneg 1
  rcases hProd0 with h0 | h1
  · have h1pos : 0 < ev 1 := by
      rcases lt_or_eq_of_le h1nn with hp | he
      · exact hp
      · exfalso; apply hne
        rw [hSpec, h0, ← he]; ext a b; fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hXu : pauliXᴴ * pauliX = 1 ∧ pauliX * pauliXᴴ = 1 := by
      refine ⟨?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    refine ⟨V * pauliX, ev 1, ?_, h1pos, ?_⟩
    · constructor
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hVu.1,
          Matrix.one_mul, hXu.1]
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc pauliX pauliXᴴ, hXu.2,
          Matrix.one_mul, hVu.2]
    · rw [hSpec, h0]
      have hSwap : pauliX * Matrix.diagonal ![(ev 1 : ℂ), 0] * pauliXᴴ =
          Matrix.diagonal ![(0 : ℂ), (ev 1 : ℂ)] := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct,
            Fin.sum_univ_two]
      rw [Matrix.conjTranspose_mul]
      calc
        V * Matrix.diagonal ![(0 : ℂ), (ev 1 : ℂ)] * Vᴴ
            = V * (pauliX * Matrix.diagonal ![(ev 1 : ℂ), 0] * pauliXᴴ) * Vᴴ := by rw [hSwap]
        _ = V * pauliX * Matrix.diagonal ![(ev 1 : ℂ), 0] * (pauliXᴴ * Vᴴ) := by simp only [Matrix.mul_assoc]
  · have h0pos : 0 < ev 0 := by
      rcases lt_or_eq_of_le h0nn with hp | he
      · exact hp
      · exfalso; apply hne
        rw [hSpec, ← he, h1]; ext a b; fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨V, ev 0, hVu, h0pos, by simpa [h1] using hSpec⟩

/-- Spectral diagonalization of a full-rank non-scalar `2 × 2` PSD matrix (`det ≠ 0`). -/
private lemma mixed_qubit_spectral_diag (τ : QMat) (hτ : τ.PosSemidef)
    (hdet : τ.det ≠ 0) (hNonSc : ∀ c : ℂ, τ ≠ c • (1 : QMat)) :
    ∃ (U : QMat) (p q : ℝ),
      (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧ 0 < p ∧ 0 < q ∧ p ≠ q ∧
      τ = U * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * Uᴴ := by
  let V : QMat := hτ.isHermitian.eigenvectorUnitary
  let ev : Qubit → ℝ := hτ.isHermitian.eigenvalues
  have hVu : Vᴴ * V = 1 ∧ V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Unitary.mem_iff.mp hτ.isHermitian.eigenvectorUnitary.2
  have hD_eq : Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] = Matrix.diagonal (fun i => (ev i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hSpec : τ = V * Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] * Vᴴ := by
    rw [hD_eq]
    simpa only [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hτ.isHermitian.spectral_theorem
  have hDetNe : (ev 0 : ℂ) * (ev 1 : ℂ) ≠ 0 := by
    intro h0
    apply hdet
    rw [hSpec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, mul_zero, zero_mul]
  have hp : 0 < ev 0 := lt_of_le_of_ne (hτ.eigenvalues_nonneg 0) (fun h => hDetNe (by simp [← h]))
  have hq : 0 < ev 1 := lt_of_le_of_ne (hτ.eigenvalues_nonneg 1) (fun h => hDetNe (by simp [← h]))
  have hpq : ev 0 ≠ ev 1 := by
    intro heq
    apply hNonSc (ev 0 : ℂ)
    have hD : Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] = (ev 0 : ℂ) • (1 : QMat) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [heq]
    rw [hSpec, hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVu.2]
  exact ⟨V, ev 0, ev 1, hVu, hp, hq, hpq, hSpec⟩

/-- Core diagonal-basis commutant theorem for pure-Alice / mixed-Bob `ClockNonFlip`. -/
private lemma diag_pure_mixed_commutant_scalar
    (s p q : ℝ) (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (LA LB : Qubit → QMat)
    (hLAu : ∀ c, (LA c)ᴴ * LA c = 1 ∧ LA c * (LA c)ᴴ = 1)
    (hLBu : ∀ c, (LB c)ᴴ * LB c = 1 ∧ LB c * (LB c)ᴴ = 1)
    (hLB_nonscalar : ∀ c : Qubit, ∀ μ : ℂ, LB c ≠ μ • (1 : QMat))
    (hRA01 : ((LA 1)ᴴ * LA 0) 0 1 ≠ 0)
    (hRB01 : ((LB 1)ᴴ * LB 0) 0 1 ≠ 0)
    (hNF : ((LA 1)ᴴ * LA 0) 0 0 ≠ 0 ∨ ((LB 1)ᴴ * LB 0) 0 0 ≠ 0)
    (C : Matter)
    (hCω : Commute C (Matrix.diagonal ![(s : ℂ), 0] ⊗ₖ Matrix.diagonal ![(p : ℂ), (q : ℂ)]))
    (hC0 : Commute C (LA 0 ⊗ₖ LB 0))
    (hC1 : Commute C (LA 1 ⊗ₖ LB 1)) :
    ∃ c : ℂ, C = c • (1 : Matter) := by
  set Ω : Matter := Matrix.diagonal ![(s : ℂ), 0] ⊗ₖ Matrix.diagonal ![(p : ℂ), (q : ℂ)]
  set RA : QMat := (LA 1)ᴴ * LA 0
  set RB : QMat := (LB 1)ᴴ * LB 0
  have hRBu : RBᴴ * RB = 1 ∧ RB * RBᴴ = 1 := relClock_unitary LB hLBu
  have hsp : (s : ℂ) * (p : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast ne_of_gt hs) (by exact_mod_cast ne_of_gt hp)
  have hsq : (s : ℂ) * (q : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast ne_of_gt hs) (by exact_mod_cast ne_of_gt hq)
  have hspq : (s : ℂ) * (p : ℂ) ≠ (s : ℂ) * (q : ℂ) := fun h => by
    have h' : (p : ℂ) = (q : ℂ) := mul_left_cancel₀ (by exact_mod_cast ne_of_gt hs) h
    exact hpq (by exact_mod_cast h')
  have hΩent (a b : Path) : Ω a b = if a = b then
      (match a with | (0, 0) => (s : ℂ) * (p : ℂ) | (0, 1) => (s : ℂ) * (q : ℂ) | _ => 0) else 0 := by
    rcases a with ⟨a1, b1⟩; rcases b with ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [Ω, Matrix.kroneckerMap_apply]
  have hCentry_zero (x y : Path) (hNe : Ω x x ≠ Ω y y) : C x y = 0 := by
    have h := congrFun (congrFun hCω.eq x) y
    have hL : (C * Ω) x y = C x y * Ω y y := by
      simp only [Matrix.mul_apply, hΩent]
      rw [Finset.sum_eq_single y]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hR : (Ω * C) x y = Ω x x * C x y := by
      simp only [Matrix.mul_apply, hΩent]
      rw [Finset.sum_eq_single x]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hL, hR] at h
    have hFac : (Ω x x - Ω y y) * C x y = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hFac).resolve_left (sub_ne_zero.mpr hNe)
  have hC00_01 : C (0, 0) (0, 1) = 0 := hCentry_zero (0, 0) (0, 1) (by simpa [hΩent] using hspq)
  have hC01_00 : C (0, 1) (0, 0) = 0 := hCentry_zero (0, 1) (0, 0) (by simpa [hΩent] using hspq.symm)
  have hC0_1 (b1 b2 : Qubit) : C (0, b1) (1, b2) = 0 := by
    apply hCentry_zero (0, b1) (1, b2)
    fin_cases b1 <;> fin_cases b2
    · simpa [hΩent] using hsp
    · simpa [hΩent] using hsp
    · simpa [hΩent] using hsq
    · simpa [hΩent] using hsq
  have hC1_0 (b1 b2 : Qubit) : C (1, b1) (0, b2) = 0 := by
    apply hCentry_zero (1, b1) (0, b2)
    fin_cases b1 <;> fin_cases b2
    · simpa [hΩent] using hsp.symm
    · simpa [hΩent] using hsq.symm
    · simpa [hΩent] using hsp.symm
    · simpa [hΩent] using hsq.symm
  have hL1h : Commute C ((LA 1)ᴴ ⊗ₖ (LB 1)ᴴ) := by
    have hL1u : (LA 1 ⊗ₖ LB 1)ᴴ * (LA 1 ⊗ₖ LB 1) = 1 ∧ (LA 1 ⊗ₖ LB 1) * (LA 1 ⊗ₖ LB 1)ᴴ = 1 := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        (hLAu 1).1, (hLAu 1).2, (hLBu 1).1, (hLBu 1).2, Matrix.one_kronecker_one]
      exact ⟨rfl, rfl⟩
    rw [← Matrix.conjTranspose_kronecker]
    show C * (LA 1 ⊗ₖ LB 1)ᴴ = (LA 1 ⊗ₖ LB 1)ᴴ * C
    calc
      C * (LA 1 ⊗ₖ LB 1)ᴴ = (LA 1 ⊗ₖ LB 1)ᴴ * ((LA 1 ⊗ₖ LB 1) * C) * (LA 1 ⊗ₖ LB 1)ᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc _ (LA 1 ⊗ₖ LB 1), hL1u.1, Matrix.one_mul]
      _ = (LA 1 ⊗ₖ LB 1)ᴴ * (C * (LA 1 ⊗ₖ LB 1)) * (LA 1 ⊗ₖ LB 1)ᴴ := by rw [hC1.eq]
      _ = (LA 1 ⊗ₖ LB 1)ᴴ * C := by simp only [Matrix.mul_assoc, hL1u.2, Matrix.mul_one]
  have hCR : Commute C (RA ⊗ₖ RB) := by
    have hEq : RA ⊗ₖ RB = ((LA 1)ᴴ ⊗ₖ (LB 1)ᴴ) * (LA 0 ⊗ₖ LB 0) := by
      rw [← Matrix.mul_kronecker_mul]
    rw [hEq]
    exact hL1h.mul_right hC0
  let c0 : ℂ := C (0, 0) (0, 0)
  let c1 : ℂ := C (0, 1) (0, 1)
  let D0 : QMat := Matrix.diagonal ![c0, c1]
  let D1 : QMat := Matrix.of fun b1 b2 => C (1, b1) (1, b2)
  have hC_block (a1 b1 a2 b2 : Qubit) :
      C (a1, b1) (a2, b2) =
        if a1 = 0 ∧ a2 = 0 then D0 b1 b2
        else if a1 = 1 ∧ a2 = 1 then D1 b1 b2
        else 0 := by
    fin_cases a1 <;> fin_cases a2
    · fin_cases b1 <;> fin_cases b2 <;> simp [D0, c0, c1, hC00_01, hC01_00]
    · simp [hC0_1]
    · simp [hC1_0]
    · simp [D1]
  have hCommBlock (A B : QMat) (hCAB : Commute C (A ⊗ₖ B)) :
      (∀ b1 b2, A 0 0 * (D0 * B) b1 b2 = A 0 0 * (B * D0) b1 b2) ∧
      (∀ b1 b2, A 1 1 * (D1 * B) b1 b2 = A 1 1 * (B * D1) b1 b2) ∧
      (∀ b1 b2, A 0 1 * (D0 * B) b1 b2 = A 0 1 * (B * D1) b1 b2) := by
    have hEnt (a1 a2 b1 b2 : Qubit) := congrFun (congrFun hCAB.eq (a1, b1)) (a2, b2)
    refine ⟨fun b1 b2 => ?_, fun b1 b2 => ?_, fun b1 b2 => ?_⟩
    · have h := hEnt 0 0 b1 b2
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hC_block,
        Matrix.kroneckerMap_apply, ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false,
        false_and, zero_mul, mul_zero, add_zero] at h
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination h
    · have h := hEnt 1 1 b1 b2
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hC_block,
        Matrix.kroneckerMap_apply, ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false,
        false_and, zero_mul, mul_zero, add_zero, zero_add] at h
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination h
    · have h := hEnt 0 1 b1 b2
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hC_block,
        Matrix.kroneckerMap_apply, ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false,
        false_and, zero_mul, mul_zero, add_zero, zero_add] at h
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination h
  have hD1_eq : D1 = RBᴴ * D0 * RB := by
    have h01 := (hCommBlock RA RB hCR).2.2
    have hD0R : D0 * RB = RB * D1 := by
      ext b1 b2
      exact mul_left_cancel₀ hRA01 (h01 b1 b2)
    calc
      D1 = (RBᴴ * RB) * D1 := by rw [hRBu.1, Matrix.one_mul]
      _ = RBᴴ * (RB * D1) := by rw [Matrix.mul_assoc]
      _ = RBᴴ * (D0 * RB) := by rw [← hD0R]
      _ = RBᴴ * D0 * RB := by rw [Matrix.mul_assoc]
  have hScalarOfEq (heq : c0 = c1) : ∃ c : ℂ, C = c • (1 : Matter) := by
    have hD0sc : D0 = c0 • (1 : QMat) := by
      ext b1 b2; fin_cases b1 <;> fin_cases b2 <;> simp [D0, heq]
    have hD1sc : D1 = c0 • (1 : QMat) := by
      rw [hD1_eq, hD0sc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hRBu.1]
    refine ⟨c0, ?_⟩
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    rw [hC_block]
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [hD0sc, hD1sc]
  rcases hNF with hRA00 | hRB00
  · have h00 := (hCommBlock RA RB hCR).1 0 1
    have hEq := mul_left_cancel₀ hRA00 h00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, D0, Matrix.diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one] at hEq
    have hc : c0 = c1 := by
      have hSub : (c0 - c1) * RB 0 1 = 0 := by linear_combination hEq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_right hRB01)
    exact hScalarOfEq hc
  · by_cases hc : c0 = c1
    · exact hScalarOfEq hc
    · exfalso
      have hOrth : star (RB 0 0) * RB 0 1 + star (RB 1 0) * RB 1 1 = 0 := by
        have h := congrFun (congrFun hRBu.1 0) 1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
      have hD1_01 : D1 0 1 ≠ 0 := by
        have hVal : D1 0 1 = (c0 - c1) * (star (RB 0 0) * RB 0 1) := by
          rw [hD1_eq]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, D0,
            Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add]
          linear_combination c1 * hOrth
        rw [hVal]
        exact mul_ne_zero (sub_ne_zero.mpr hc) (mul_ne_zero (star_ne_zero.mpr hRB00) hRB01)
      have hLA_diag0 (c : Qubit) : LA c 0 0 = 0 := by
        by_contra h00
        have hNormAD := (unitary_two_normSq_eq (LA c) (hLAu c)).2
        have h11 : LA c 1 1 ≠ 0 := fun h => h00 (Complex.normSq_eq_zero.mp (by rw [hNormAD, h, Complex.normSq_zero]))
        have hCc : Commute C (LA c ⊗ₖ LB c) := by fin_cases c <;> assumption
        have hBlk := hCommBlock (LA c) (LB c) hCc
        have hLB_D0 : D0 * LB c = LB c * D0 := by ext b1 b2; exact mul_left_cancel₀ h00 (hBlk.1 b1 b2)
        have hLB_D1 : D1 * LB c = LB c * D1 := by ext b1 b2; exact mul_left_cancel₀ h11 (hBlk.2.1 b1 b2)
        have hLB01 : LB c 0 1 = 0 := by
          have h := congrFun (congrFun hLB_D0 0) 1
          simp only [Matrix.mul_apply, Fin.sum_univ_two, D0, Matrix.diagonal_apply, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one] at h
          exact (mul_eq_zero.mp (by linear_combination h : (c0 - c1) * LB c 0 1 = 0)).resolve_left
            (sub_ne_zero.mpr hc)
        have hLB10 : LB c 1 0 = 0 := by
          have h := congrFun (congrFun hLB_D0 1) 0
          simp only [Matrix.mul_apply, Fin.sum_univ_two, D0, Matrix.diagonal_apply, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero,
            mul_zero, zero_mul, add_zero, zero_add] at h
          exact (mul_eq_zero.mp (by linear_combination -h : (c0 - c1) * LB c 1 0 = 0)).resolve_left
            (sub_ne_zero.mpr hc)
        have hLBeq : LB c 0 0 = LB c 1 1 := by
          have h := congrFun (congrFun hLB_D1 0) 1
          simp only [Matrix.mul_apply, Fin.sum_univ_two, hLB01, mul_zero, zero_mul,
            add_zero, zero_add] at h
          have hSub : D1 0 1 * (LB c 1 1 - LB c 0 0) = 0 := by linear_combination h
          exact (sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hD1_01)).symm
        apply hLB_nonscalar c (LB c 0 0)
        ext b1 b2; fin_cases b1 <;> fin_cases b2 <;> simp [hLB01, hLB10, hLBeq]
      have hLA_diag1 (c : Qubit) : LA c 1 1 = 0 := by
        have hNormAD := (unitary_two_normSq_eq (LA c) (hLAu c)).2
        exact Complex.normSq_eq_zero.mp (by rw [← hNormAD, hLA_diag0 c, Complex.normSq_zero])
      apply hRA01
      simp [RA, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        hLA_diag0 1, hLA_diag1 0]

/-- **Theorem 1 (`r1_1b_nonflip_commutant_scalar`):**
Across 100% of `R1_1B_C1_CLOCK_NONFLIP_V2` (arbitrary finite nonempty bus `B`, BOTH orientations,
BOTH `OneSiteNonFlip` and `BothNonFlip`), `Comm(ω, LA 0 ⊗ₖ LB 0, LA 1 ⊗ₖ LB 1) = ℂ · I₄`. -/
theorem nonflip_commutant_scalar {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (σ τ : QMat)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (hOri : (σ.det = 0 ∧ τ.det ≠ 0) ∨ (σ.det ≠ 0 ∧ τ.det = 0))
    (hNF : R1_1BCell_ClockNonFlip_V2 ctx σ τ)
    (C : Matter)
    (hCω : Commute C ctx.ω.matrix)
    (hC0 : Commute C (ctx.LA 0 ⊗ₖ ctx.LB 0))
    (hC1 : Commute C (ctx.LA 1 ⊗ₖ ctx.LB 1)) :
    ∃ c : ℂ, C = c • (1 : Matter) := by
  have hPureMixed (ctx' : QuantumContext B) (σ' τ' : QMat)
      (hσ' : σ'.PosSemidef) (hτ' : τ'.PosSemidef) (hω' : ctx'.ω.matrix = σ' ⊗ₖ τ')
      (hσ0 : σ'.det = 0) (hτNe : τ'.det ≠ 0)
      (hNF' : R1_1BCell_ClockNonFlip_V2 ctx' σ' τ')
      (C' : Matter) (hCω' : Commute C' ctx'.ω.matrix)
      (hC0' : Commute C' (ctx'.LA 0 ⊗ₖ ctx'.LB 0))
      (hC1' : Commute C' (ctx'.LA 1 ⊗ₖ ctx'.LB 1)) :
      ∃ c : ℂ, C' = c • (1 : Matter) := by
    obtain ⟨hσNe, hτNe0, _, _⟩ := factors_ne_zero_of_prod_omega ctx' σ' τ' hω'
    have hInd := r1_1b_relClock_factor_linIndep ctx' σ' τ' hσ' hτ' hσNe hτNe0 hω'
    have hNCA : ¬ Commute (relClockA1B ctx') σ' := fun hC => by
      have hEq : (ctx'.LA 1)ᴴ * ctx'.LA 0 * σ' = σ' * ((ctx'.LA 1)ᴴ * ctx'.LA 0) := hC.eq
      have h0 := (Fintype.linearIndependent_iff.mp hInd.1) ![1, -1] (by simp [Fin.sum_univ_two, hEq])
      exact one_ne_zero (h0 0)
    have hNCB : ¬ Commute (relClockB1B ctx') τ' := fun hC => by
      have hEq : (ctx'.LB 1)ᴴ * ctx'.LB 0 * τ' = τ' * ((ctx'.LB 1)ᴴ * ctx'.LB 0) := hC.eq
      have h0 := (Fintype.linearIndependent_iff.mp hInd.2.1) ![1, -1] (by simp [Fin.sum_univ_two, hEq])
      exact one_ne_zero (h0 0)
    have hτNonSc : ∀ c : ℂ, τ' ≠ c • (1 : QMat) := fun c hc => hNCB (by rw [hc]; exact Commute.smul_right (Commute.one_right _) c)
    obtain ⟨UA, s, hUAu, hs, hσSpec⟩ := pure_qubit_spectral_e00 σ' hσ' hσ0 hσNe
    obtain ⟨UB, p, q, hUBu, hp, hq, hpq, hτSpec⟩ := mixed_qubit_spectral_diag τ' hτ' hτNe hτNonSc
    let U : Matter := UA ⊗ₖ UB
    have hUu : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        hUAu.1, hUAu.2, hUBu.1, hUBu.2, Matrix.one_kronecker_one]
      exact ⟨rfl, rfl⟩
    let LA' : Qubit → QMat := fun c => UAᴴ * ctx'.LA c * UA
    let LB' : Qubit → QMat := fun c => UBᴴ * ctx'.LB c * UB
    let C'' : Matter := Uᴴ * C' * U
    have hLA'u : ∀ c, (LA' c)ᴴ * LA' c = 1 ∧ LA' c * (LA' c)ᴴ = 1 :=
      fun c => unitary_conj_unitary UA (ctx'.LA c) hUAu (ctx'.hLA_unit c)
    have hLB'u : ∀ c, (LB' c)ᴴ * LB' c = 1 ∧ LB' c * (LB' c)ᴴ = 1 :=
      fun c => unitary_conj_unitary UB (ctx'.LB c) hUBu (ctx'.hLB_unit c)
    have hLB'_nonscalar : ∀ c : Qubit, ∀ μ : ℂ, LB' c ≠ μ • (1 : QMat) := by
      intro c μ hEq
      have hLBc : ctx'.LB c = μ • (1 : QMat) := by
        have h1 := congrArg (fun M => UB * M * UBᴴ) hEq
        dsimp only [LB'] at h1
        have hL : UB * (UBᴴ * ctx'.LB c * UB) * UBᴴ = ctx'.LB c := by
          calc
            UB * (UBᴴ * ctx'.LB c * UB) * UBᴴ = (UB * UBᴴ) * ctx'.LB c * (UB * UBᴴ) := by simp only [Matrix.mul_assoc]
            _ = ctx'.LB c := by rw [hUBu.2, Matrix.one_mul, Matrix.mul_one]
        have hR : UB * (μ • (1 : QMat)) * UBᴴ = μ • (1 : QMat) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUBu.2]
        rw [hL, hR] at h1; exact h1
      obtain ⟨V, hV1, hV2, hSim⟩ := ctx'.hLB_sim
      have hOther : ctx'.LB 0 = (1 : ℂ) • ctx'.LB 1 := by
        fin_cases c
        · change ctx'.LB 0 = μ • (1 : QMat) at hLBc
          rw [hLBc] at hSim
          rw [hSim, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV2, one_smul, hLBc]
        · change ctx'.LB 1 = μ • (1 : QMat) at hLBc
          have h0 : ctx'.LB 0 = μ • (1 : QMat) := by
            have h1 := congrArg (fun M => Vᴴ * M * V) hSim
            dsimp only at h1
            have hR : Vᴴ * (V * ctx'.LB 0 * Vᴴ) * V = ctx'.LB 0 := by
              calc
                Vᴴ * (V * ctx'.LB 0 * Vᴴ) * V = (Vᴴ * V) * ctx'.LB 0 * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
                _ = ctx'.LB 0 := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
            rw [hLBc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV1, hR] at h1
            exact h1.symm
          rw [h0, hLBc, one_smul]
      exact ctx'.hTO_not_prop.2 1 hOther
    have hRA'_eq : (LA' 1)ᴴ * LA' 0 = UAᴴ * relClockA1B ctx' * UA := by
      simp only [LA', relClockA1B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc UA UAᴴ, hUAu.2, Matrix.one_mul]
    have hRB'_eq : (LB' 1)ᴴ * LB' 0 = UBᴴ * relClockB1B ctx' * UB := by
      simp only [LB', relClockB1B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc UB UBᴴ, hUBu.2, Matrix.one_mul]
    have hRA'u : ((LA' 1)ᴴ * LA' 0)ᴴ * ((LA' 1)ᴴ * LA' 0) = 1 ∧
        ((LA' 1)ᴴ * LA' 0) * ((LA' 1)ᴴ * LA' 0)ᴴ = 1 := relClock_unitary LA' hLA'u
    have hRB'u : ((LB' 1)ᴴ * LB' 0)ᴴ * ((LB' 1)ᴴ * LB' 0) = 1 ∧
        ((LB' 1)ᴴ * LB' 0) * ((LB' 1)ᴴ * LB' 0)ᴴ = 1 := relClock_unitary LB' hLB'u
    have hRA01 : ((LA' 1)ᴴ * LA' 0) 0 1 ≠ 0 := by
      intro h01
      have hNorm := (unitary_two_normSq_eq ((LA' 1)ᴴ * LA' 0) hRA'u).1
      have h10 : ((LA' 1)ᴴ * LA' 0) 1 0 = 0 :=
        Complex.normSq_eq_zero.mp (by rw [← hNorm, h01, Complex.normSq_zero])
      apply hNCA
      have hCdiag : ((LA' 1)ᴴ * LA' 0) * Matrix.diagonal ![(s : ℂ), 0] =
          Matrix.diagonal ![(s : ℂ), 0] * ((LA' 1)ᴴ * LA' 0) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [h01, h10, mul_comm]
      have hRback : relClockA1B ctx' = UA * ((LA' 1)ᴴ * LA' 0) * UAᴴ := by
        rw [hRA'_eq]
        calc
          relClockA1B ctx' = (UA * UAᴴ) * relClockA1B ctx' * (UA * UAᴴ) := by rw [hUAu.2, Matrix.one_mul, Matrix.mul_one]
          _ = UA * (UAᴴ * relClockA1B ctx' * UA) * UAᴴ := by simp only [Matrix.mul_assoc]
      show relClockA1B ctx' * σ' = σ' * relClockA1B ctx'
      rw [hRback, hσSpec]
      calc
        UA * ((LA' 1)ᴴ * LA' 0) * UAᴴ * (UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ)
            = UA * (((LA' 1)ᴴ * LA' 0) * (UAᴴ * UA) * Matrix.diagonal ![(s : ℂ), 0]) * UAᴴ := by
                simp only [Matrix.mul_assoc]
        _ = UA * (Matrix.diagonal ![(s : ℂ), 0] * ((LA' 1)ᴴ * LA' 0)) * UAᴴ := by
                rw [hUAu.1, Matrix.mul_one, hCdiag]
        _ = UA * Matrix.diagonal ![(s : ℂ), 0] * (UAᴴ * UA) * ((LA' 1)ᴴ * LA' 0) * UAᴴ := by
                rw [hUAu.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ * (UA * ((LA' 1)ᴴ * LA' 0) * UAᴴ) := by
                simp only [Matrix.mul_assoc]
    have hRB01 : ((LB' 1)ᴴ * LB' 0) 0 1 ≠ 0 := by
      intro h01
      have hNorm := (unitary_two_normSq_eq ((LB' 1)ᴴ * LB' 0) hRB'u).1
      have h10 : ((LB' 1)ᴴ * LB' 0) 1 0 = 0 :=
        Complex.normSq_eq_zero.mp (by rw [← hNorm, h01, Complex.normSq_zero])
      apply hNCB
      have hCdiag : ((LB' 1)ᴴ * LB' 0) * Matrix.diagonal ![(p : ℂ), (q : ℂ)] =
          Matrix.diagonal ![(p : ℂ), (q : ℂ)] * ((LB' 1)ᴴ * LB' 0) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [h01, h10, mul_comm]
      have hRback : relClockB1B ctx' = UB * ((LB' 1)ᴴ * LB' 0) * UBᴴ := by
        rw [hRB'_eq]
        calc
          relClockB1B ctx' = (UB * UBᴴ) * relClockB1B ctx' * (UB * UBᴴ) := by rw [hUBu.2, Matrix.one_mul, Matrix.mul_one]
          _ = UB * (UBᴴ * relClockB1B ctx' * UB) * UBᴴ := by simp only [Matrix.mul_assoc]
      show relClockB1B ctx' * τ' = τ' * relClockB1B ctx'
      rw [hRback, hτSpec]
      calc
        UB * ((LB' 1)ᴴ * LB' 0) * UBᴴ * (UB * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * UBᴴ)
            = UB * (((LB' 1)ᴴ * LB' 0) * (UBᴴ * UB) * Matrix.diagonal ![(p : ℂ), (q : ℂ)]) * UBᴴ := by
                simp only [Matrix.mul_assoc]
        _ = UB * (Matrix.diagonal ![(p : ℂ), (q : ℂ)] * ((LB' 1)ᴴ * LB' 0)) * UBᴴ := by
                rw [hUBu.1, Matrix.mul_one, hCdiag]
        _ = UB * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * (UBᴴ * UB) * ((LB' 1)ᴴ * LB' 0) * UBᴴ := by
                rw [hUBu.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = UB * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * UBᴴ * (UB * ((LB' 1)ᴴ * LB' 0) * UBᴴ) := by
                simp only [Matrix.mul_assoc]
    have hNFTr := (r1_1b_clock_nonflip_iff_trace ctx' σ' τ' hσ' hτ' hω').1.mp hNF'
    have hNFDiag : ((LA' 1)ᴴ * LA' 0) 0 0 ≠ 0 ∨ ((LB' 1)ᴴ * LB' 0) 0 0 ≠ 0 := by
      rcases hNFTr with hTrA | hTrB
      · left
        intro h00
        apply hTrA
        have hEq : (relClockA1B ctx' * σ').trace = (((LA' 1)ᴴ * LA' 0) * Matrix.diagonal ![(s : ℂ), 0]).trace := by
          rw [hRA'_eq, hσSpec]
          have hMul : UAᴴ * relClockA1B ctx' * UA * Matrix.diagonal ![(s : ℂ), 0] =
              UAᴴ * (relClockA1B ctx' * (UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ)) * UA := by
            calc
              UAᴴ * relClockA1B ctx' * UA * Matrix.diagonal ![(s : ℂ), 0]
                  = UAᴴ * relClockA1B ctx' * UA * Matrix.diagonal ![(s : ℂ), 0] * (UAᴴ * UA) := by rw [hUAu.1, Matrix.mul_one]
              _ = UAᴴ * (relClockA1B ctx' * (UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ)) * UA := by simp only [Matrix.mul_assoc]
          rw [hMul, Matrix.trace_mul_cycle, hUAu.2, Matrix.one_mul]
        rw [hEq]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, h00, zero_mul, mul_zero, add_zero]
      · right
        intro h00
        have hNormAD := (unitary_two_normSq_eq ((LB' 1)ᴴ * LB' 0) hRB'u).2
        have h11 : ((LB' 1)ᴴ * LB' 0) 1 1 = 0 :=
          Complex.normSq_eq_zero.mp (by rw [← hNormAD, h00, Complex.normSq_zero])
        apply hTrB
        have hEq : (relClockB1B ctx' * τ').trace = (((LB' 1)ᴴ * LB' 0) * Matrix.diagonal ![(p : ℂ), (q : ℂ)]).trace := by
          rw [hRB'_eq, hτSpec]
          have hMul : UBᴴ * relClockB1B ctx' * UB * Matrix.diagonal ![(p : ℂ), (q : ℂ)] =
              UBᴴ * (relClockB1B ctx' * (UB * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * UBᴴ)) * UB := by
            calc
              UBᴴ * relClockB1B ctx' * UB * Matrix.diagonal ![(p : ℂ), (q : ℂ)]
                  = UBᴴ * relClockB1B ctx' * UB * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * (UBᴴ * UB) := by rw [hUBu.1, Matrix.mul_one]
              _ = UBᴴ * (relClockB1B ctx' * (UB * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * UBᴴ)) * UB := by simp only [Matrix.mul_assoc]
          rw [hMul, Matrix.trace_mul_cycle, hUBu.2, Matrix.one_mul]
        rw [hEq]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, h00, h11, zero_mul, add_zero]
    have hConjComm (M : Matter) (hM : Commute C' M) : Commute C'' (Uᴴ * M * U) := by
      show (Uᴴ * C' * U) * (Uᴴ * M * U) = (Uᴴ * M * U) * (Uᴴ * C' * U)
      calc
        Uᴴ * C' * U * (Uᴴ * M * U) = Uᴴ * C' * (U * Uᴴ) * M * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (C' * M) * U := by rw [hUu.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * (M * C') * U := by rw [hM.eq]
        _ = Uᴴ * M * (U * Uᴴ) * C' * U := by rw [hUu.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * M * U * (Uᴴ * C' * U) := by simp only [Matrix.mul_assoc]
    have hUω : Uᴴ * ctx'.ω.matrix * U = Matrix.diagonal ![(s : ℂ), 0] ⊗ₖ Matrix.diagonal ![(p : ℂ), (q : ℂ)] := by
      rw [hω', hσSpec, hτSpec]
      dsimp only [U]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      have hA : UAᴴ * (UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ) * UA = Matrix.diagonal ![(s : ℂ), 0] := by
        calc
          UAᴴ * (UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ) * UA
              = (UAᴴ * UA) * Matrix.diagonal ![(s : ℂ), 0] * (UAᴴ * UA) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal ![(s : ℂ), 0] := by rw [hUAu.1, Matrix.one_mul, Matrix.mul_one]
      have hB : UBᴴ * (UB * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * UBᴴ) * UB = Matrix.diagonal ![(p : ℂ), (q : ℂ)] := by
        calc
          UBᴴ * (UB * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * UBᴴ) * UB
              = (UBᴴ * UB) * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * (UBᴴ * UB) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal ![(p : ℂ), (q : ℂ)] := by rw [hUBu.1, Matrix.one_mul, Matrix.mul_one]
      rw [hA, hB]
    have hUL (c : Qubit) : Uᴴ * (ctx'.LA c ⊗ₖ ctx'.LB c) * U = LA' c ⊗ₖ LB' c := by
      dsimp only [U, LA', LB']
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    obtain ⟨c, hc⟩ := diag_pure_mixed_commutant_scalar s p q hs hp hq hpq LA' LB' hLA'u hLB'u
      hLB'_nonscalar hRA01 hRB01 hNFDiag C''
      (hUω ▸ hConjComm _ hCω') (hUL 0 ▸ hConjComm _ hC0') (hUL 1 ▸ hConjComm _ hC1')
    refine ⟨c, ?_⟩
    have hBack := congrArg (fun M => U * M * Uᴴ) hc
    dsimp only [C''] at hBack
    have hL : U * (Uᴴ * C' * U) * Uᴴ = C' := by
      calc
        U * (Uᴴ * C' * U) * Uᴴ = (U * Uᴴ) * C' * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = C' := by rw [hUu.2, Matrix.one_mul, Matrix.mul_one]
    have hR : U * (c • (1 : Matter)) * Uᴴ = c • (1 : Matter) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUu.2]
    rw [hL, hR] at hBack; exact hBack
  rcases hOri with ⟨hσ0, hτNe⟩ | ⟨hσNe, hτ0⟩
  · exact hPureMixed ctx σ τ hσ hτ hω hσ0 hτNe hNF C hCω hC0 hC1
  · have hSwapMul (A B : Matter) : swapPathMatrix A * swapPathMatrix B = swapPathMatrix (A * B) := by
      unfold swapPathMatrix; exact Matrix.submatrix_mul_equiv A B _ (Equiv.prodComm Qubit Qubit) _
    have hωSwap : ctx.swap.ω.matrix = τ ⊗ₖ σ := by
      change swapPathMatrix ctx.ω.matrix = _; rw [hω, swapPathMatrix_kronecker]
    have hNFSwap : R1_1BCell_ClockNonFlip_V2 ctx.swap τ σ := by
      intro hF; exact hNF ((r1_1b_clock_flip_swap ctx σ τ).mp hF)
    have hCommSwap (M : Matter) (hM : Commute C M) : Commute (swapPathMatrix C) (swapPathMatrix M) := by
      show swapPathMatrix C * swapPathMatrix M = swapPathMatrix M * swapPathMatrix C
      rw [hSwapMul, hSwapMul, hM.eq]
    obtain ⟨c, hc⟩ := hPureMixed ctx.swap τ σ hτ hσ hωSwap hτ0 hσNe hNFSwap (swapPathMatrix C)
      (hCommSwap _ hCω)
      (by simpa [QuantumContext.swap, swapPathMatrix_kronecker] using hCommSwap _ hC0)
      (by simpa [QuantumContext.swap, swapPathMatrix_kronecker] using hCommSwap _ hC1)
    refine ⟨c, ?_⟩
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have h := congrFun (congrFun hc (b1, a1)) (b2, a2)
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
      simpa [swapPathMatrix, ha, hb] using h

end CommutantScalar

/-! ## Section 2: Universal `1B` `hCompare` Sector Decoupling (BOTH Case K1 AND Case K2!) -/

section CompareSectorDecouple

/-- **Theorem 2 (`r1_1b_compare_sector_decouple`):**
Across 100% of `V2.V.ROWS.Q.1B` (arbitrary finite nonempty bus `B`, BOTH orientations, **BOTH Case K1
AND Case K2** simultaneously), `hCompare` forces:
1. `∀ i j, f i ≠ f j → H i j = 0` (every edge of `H` lies inside a single `f`-sector), AND
2. `∃ b₁ b₂ : B, f (0, b₁) = 1 ∧ f (0, b₂) = -1` (`f` is non-constant on order `0`, forcing `|B| ≥ 2`). -/
theorem compare_sector_decouple {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (σ τ : QMat)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (hOri : (σ.det = 0 ∧ τ.det ≠ 0) ∨ (σ.det ≠ 0 ∧ τ.det = 0))
    (K : Matter) (f : Label B → ℂ) (H : BusMat B)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (_hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (_hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    (∀ i j : Label B, f i ≠ f j → H i j = 0) ∧
    (∃ b₁ b₂ : B, f (0, b₁) = 1 ∧ f (0, b₂) = -1) := by
  obtain ⟨hσNe, hτNe0, _, _⟩ := factors_ne_zero_of_prod_omega ctx σ τ hω
  have hInd := r1_1b_relClock_factor_linIndep ctx σ τ hσ hτ hσNe hτNe0 hω
  have hNCA : ¬ Commute (relClockA1B ctx) σ := fun hC => by
    have hEq : (ctx.LA 1)ᴴ * ctx.LA 0 * σ = σ * ((ctx.LA 1)ᴴ * ctx.LA 0) := hC.eq
    have h0 := (Fintype.linearIndependent_iff.mp hInd.1) ![1, -1] (by simp [Fin.sum_univ_two, hEq])
    exact one_ne_zero (h0 0)
  have hNCB : ¬ Commute (relClockB1B ctx) τ := fun hC => by
    have hEq : (ctx.LB 1)ᴴ * ctx.LB 0 * τ = τ * ((ctx.LB 1)ᴴ * ctx.LB 0) := hC.eq
    have h0 := (Fintype.linearIndependent_iff.mp hInd.2.1) ![1, -1] (by simp [Fin.sum_univ_two, hEq])
    exact one_ne_zero (h0 0)
  have hσNonSc : ∀ c : ℂ, σ ≠ c • (1 : QMat) := fun c hc => hNCA (by rw [hc]; exact Commute.smul_right (Commute.one_right _) c)
  have hτNonSc : ∀ c : ℂ, τ ≠ c • (1 : QMat) := fun c hc => hNCB (by rw [hc]; exact Commute.smul_right (Commute.one_right _) c)
  have hDiagData : ∃ (U : Matter) (ev : Path → ℝ),
      (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
      ctx.ω.matrix = U * Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ ∧
      (∀ p q, ev p ≠ 0 → ev q ≠ 0 → p ≠ q → ev p ≠ ev q) ∧
      (∃ p0 p1, p0 ≠ p1 ∧ 0 < ev p0 ∧ 0 < ev p1 ∧ ∀ p, p ≠ p0 → p ≠ p1 → ev p = 0) := by
    rcases hOri with ⟨hσ0, hτNe⟩ | ⟨hσNeD, hτ0⟩
    · obtain ⟨UA, s, hUAu, hs, hσSpec⟩ := pure_qubit_spectral_e00 σ hσ hσ0 hσNe
      obtain ⟨UB, p, q, hUBu, hp, hq, hpq, hτSpec⟩ := mixed_qubit_spectral_diag τ hτ hτNe hτNonSc
      let ev : Path → ℝ := fun a => match a with | (0, 0) => s * p | (0, 1) => s * q | _ => 0
      refine ⟨UA ⊗ₖ UB, ev, ?_, ?_, ?_, (0, 0), (0, 1), by decide, mul_pos hs hp, mul_pos hs hq, ?_⟩
      · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          hUAu.1, hUAu.2, hUBu.1, hUBu.2, Matrix.one_kronecker_one]; exact ⟨rfl, rfl⟩
      · rw [hω, hσSpec, hτSpec]
        have hDiagK : Matrix.diagonal ![(s : ℂ), 0] ⊗ₖ Matrix.diagonal ![(p : ℂ), (q : ℂ)] =
            Matrix.diagonal (fun a : Path => (ev a : ℂ)) := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
            simp [ev, Matrix.kroneckerMap_apply]
        rw [Matrix.conjTranspose_kronecker, ← hDiagK, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul]
      · intro ⟨a1, b1⟩ ⟨a2, b2⟩ h1 h2 hne
        fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
          simp [ev] at h1 h2 hne ⊢
        · exact ⟨hpq, ne_of_gt hs⟩
        · exact ⟨hpq.symm, ne_of_gt hs⟩
      · intro ⟨a, b⟩ h0 h1; fin_cases a <;> fin_cases b <;> simp [ev] at h0 h1 ⊢
    · obtain ⟨UA, p, q, hUAu, hp, hq, hpq, hσSpec⟩ := mixed_qubit_spectral_diag σ hσ hσNeD hσNonSc
      obtain ⟨UB, s, hUBu, hs, hτSpec⟩ := pure_qubit_spectral_e00 τ hτ hτ0 hτNe0
      let ev : Path → ℝ := fun a => match a with | (0, 0) => p * s | (1, 0) => q * s | _ => 0
      refine ⟨UA ⊗ₖ UB, ev, ?_, ?_, ?_, (0, 0), (1, 0), by decide, mul_pos hp hs, mul_pos hq hs, ?_⟩
      · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          hUAu.1, hUAu.2, hUBu.1, hUBu.2, Matrix.one_kronecker_one]; exact ⟨rfl, rfl⟩
      · rw [hω, hσSpec, hτSpec]
        have hDiagK : Matrix.diagonal ![(p : ℂ), (q : ℂ)] ⊗ₖ Matrix.diagonal ![(s : ℂ), 0] =
            Matrix.diagonal (fun a : Path => (ev a : ℂ)) := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
            simp [ev, Matrix.kroneckerMap_apply]
        rw [Matrix.conjTranspose_kronecker, ← hDiagK, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul]
      · intro ⟨a1, b1⟩ ⟨a2, b2⟩ h1 h2 hne
        fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
          simp [ev] at h1 h2 hne ⊢
        · exact ⟨hpq, ne_of_gt hs⟩
        · exact ⟨hpq.symm, ne_of_gt hs⟩
      · intro ⟨a, b⟩ h0 h1; fin_cases a <;> fin_cases b <;> simp [ev] at h0 h1 ⊢
  obtain ⟨U, ev, hUu, hωSpec, hev_dist, p0, p1, hp01, hp0_pos, hp1_pos, hev_other⟩ := hDiagData
  set D : Matter := Matrix.diagonal (fun p => (ev p : ℂ))
  set K' : Matter := Uᴴ * K * U
  set T' : Gate B := ctx.T * (U ⊗ₖ (1 : BusMat B))
  have hT'u : T'ᴴ * T' = 1 := by
    have hTu := (ctx.hG_unit ctx.T ctx.hT_mem).1
    dsimp only [T']
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.mul_assoc, ← Matrix.mul_assoc ctx.Tᴴ ctx.T, hTu, Matrix.one_mul,
      ← Matrix.mul_kronecker_mul, hUu.1, Matrix.mul_one, Matrix.one_kronecker_one]
  have hK'Comm : K' * D = D * K' := by
    have h1 := congrArg (fun M => Uᴴ * M * U) hComm.eq
    dsimp only at h1
    rw [hωSpec] at h1
    have hL : Uᴴ * (K * (U * D * Uᴴ)) * U = K' * D := by
      calc
        Uᴴ * (K * (U * D * Uᴴ)) * U = (Uᴴ * K * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = K' * D := by rw [hUu.1, Matrix.mul_one]
    have hR : Uᴴ * (U * D * Uᴴ * K) * U = D * K' := by
      calc
        Uᴴ * (U * D * Uᴴ * K) * U = (Uᴴ * U) * D * (Uᴴ * K * U) := by simp only [Matrix.mul_assoc]
        _ = D * K' := by rw [hUu.1, Matrix.one_mul]
    rw [hL, hR] at h1
    exact h1
  have hK'off (p q : Path) (hp : ev p ≠ 0) (hne : p ≠ q) : K' p q = 0 := by
    have h := congrFun (congrFun hK'Comm p) q
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    have hDiff : (ev p : ℂ) - (ev q : ℂ) ≠ 0 := by
      intro h0
      have hEq : ev p = ev q := by exact_mod_cast sub_eq_zero.mp h0
      have hq : ev q ≠ 0 := hEq ▸ hp
      exact hev_dist p q hp hq hne hEq
    exact (mul_eq_zero.mp (by linear_combination -h : ((ev p : ℂ) - (ev q : ℂ)) * K' p q = 0)).resolve_left hDiff
  have hK'sq_diag (p : Path) (hp : ev p ≠ 0) : K' p p = 1 ∨ K' p p = -1 := by
    have hSq' : K' * K' * D = D := by
      have h1 := congrArg (fun M => Uᴴ * M * U) hSq
      dsimp only at h1
      rw [hωSpec] at h1
      have hL : Uᴴ * (K * K * (U * D * Uᴴ)) * U = K' * K' * D := by
        dsimp only [K']
        calc
          Uᴴ * (K * K * (U * D * Uᴴ)) * U
              = Uᴴ * K * 1 * K * U * D * (Uᴴ * U) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = Uᴴ * K * (U * Uᴴ) * K * U * D * 1 := by rw [hUu.2, hUu.1]
          _ = Uᴴ * K * U * (Uᴴ * K * U) * D := by rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hR : Uᴴ * (U * D * Uᴴ) * U = D := by
        calc
          Uᴴ * (U * D * Uᴴ) * U = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = D := by rw [hUu.1, Matrix.one_mul, Matrix.mul_one]
      rw [hL, hR] at h1
      exact h1
    have hpp := congrFun (congrFun hSq' p) p
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_apply_eq] at hpp
    rw [Matrix.mul_apply, Finset.sum_eq_single p] at hpp
    · have hpC : (ev p : ℂ) ≠ 0 := by exact_mod_cast hp
      have h1 : K' p p * K' p p = 1 := by
        apply mul_right_cancel₀ hpC
        simpa [one_mul] using hpp
      have hFac : (K' p p - 1) * (K' p p + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hFac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    · intro q _ hqp; rw [hK'off p q hp (Ne.symm hqp), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hCmp' : T'ᴴ * outputOrderSign (M := Label B) Prod.fst * T' * (D ⊗ₖ (1 : BusMat B)) =
      (K' * D) ⊗ₖ Matrix.diagonal f := by
    have hL : T'ᴴ * outputOrderSign (M := Label B) Prod.fst * T' * (D ⊗ₖ (1 : BusMat B)) =
        (Uᴴ ⊗ₖ (1 : BusMat B)) * (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) *
          (U ⊗ₖ (1 : BusMat B)) := by
      dsimp only [T', reachedOrderReflection]
      rw [hωSpec, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      have h1 : (U ⊗ₖ (1 : BusMat B)) * (D ⊗ₖ (1 : BusMat B)) =
          ((U * D * Uᴴ) ⊗ₖ (1 : BusMat B)) * (U ⊗ₖ (1 : BusMat B)) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        congr 1
        calc
          U * D = U * D * (Uᴴ * U) := by rw [hUu.1, Matrix.mul_one]
          _ = U * D * Uᴴ * U := by simp only [Matrix.mul_assoc]
      calc
        (Uᴴ ⊗ₖ (1 : BusMat B)) * ctx.Tᴴ * outputOrderSign (M := Label B) Prod.fst *
            (ctx.T * (U ⊗ₖ (1 : BusMat B))) * (D ⊗ₖ (1 : BusMat B))
            = (Uᴴ ⊗ₖ (1 : BusMat B)) * (ctx.Tᴴ * outputOrderSign (M := Label B) Prod.fst * ctx.T) *
                ((U ⊗ₖ (1 : BusMat B)) * (D ⊗ₖ (1 : BusMat B))) := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ ⊗ₖ (1 : BusMat B)) * ((ctx.Tᴴ * outputOrderSign (M := Label B) Prod.fst * ctx.T) *
              ((U * D * Uᴴ) ⊗ₖ (1 : BusMat B))) * (U ⊗ₖ (1 : BusMat B)) := by
              rw [h1]; simp only [Matrix.mul_assoc]
    rw [hL, hCmp, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hωSpec]
    congr 1
    calc
      Uᴴ * (K * (U * D * Uᴴ)) * U = (Uᴴ * K * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = K' * D := by rw [hUu.1, Matrix.mul_one]
  have hLoc (p : Path) (hp : ev p ≠ 0) (i : Label B) (q : Path) (k : Label B)
      (hNe : (if k.1 = 0 then (1 : ℂ) else -1) ≠ K' p p * f i) :
      T' (q, k) (p, i) = 0 := by
    set sgn : ℂ := K' p p * f i
    have hsgn : sgn = 1 ∨ sgn = -1 := by
      rcases hK'sq_diag p hp with h1 | h1 <;> rcases hf i with h2 | h2 <;> simp [sgn, h1, h2]
    have hsgnStar : star sgn = sgn := by rcases hsgn with h | h <;> simp [h]
    have hsgnSq : sgn * sgn = 1 := by rcases hsgn with h | h <;> simp [h]
    have hDiag1 : (T'ᴴ * T') (p, i) (p, i) = 1 := by rw [hT'u, Matrix.one_apply_eq]
    have hDiagZ : (T'ᴴ * outputOrderSign (M := Label B) Prod.fst * T') (p, i) (p, i) = sgn := by
      have hEnt := congrFun (congrFun hCmp' (p, i)) (p, i)
      have hLHS : (T'ᴴ * outputOrderSign (M := Label B) Prod.fst * T' * (D ⊗ₖ (1 : BusMat B))) (p, i) (p, i) =
          (T'ᴴ * outputOrderSign (M := Label B) Prod.fst * T') (p, i) (p, i) * (ev p : ℂ) := by
        simp only [Matrix.mul_apply, D, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (p, i)]
        · simp
        · intro x _ hx
          by_cases h1 : x.1 = p <;> by_cases h2 : x.2 = i
          · exact (hx (Prod.ext h1 h2)).elim
          · simp [h2]
          · simp [h1]
          · simp [h1]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hRHS : ((K' * D) ⊗ₖ Matrix.diagonal f) (p, i) (p, i) = sgn * (ev p : ℂ) := by
        simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, D, Matrix.mul_diagonal, sgn]
        ring
      rw [hLHS, hRHS] at hEnt
      exact mul_right_cancel₀ (by exact_mod_cast hp) hEnt
    have hSum0 : (∑ x : Whole (Label B),
        (((if x.2.1 = 0 then (1 : ℂ) else -1) - sgn) * T' x (p, i)) *
          star (((if x.2.1 = 0 then (1 : ℂ) else -1) - sgn) * T' x (p, i))) = 0 := by
      have hExpand (x : Whole (Label B)) :
          (((if x.2.1 = 0 then (1 : ℂ) else -1) - sgn) * T' x (p, i)) *
            star (((if x.2.1 = 0 then (1 : ℂ) else -1) - sgn) * T' x (p, i)) =
          (2 : ℂ) * (star (T' x (p, i)) * T' x (p, i)) -
            (2 * sgn) * (star (T' x (p, i)) * ((if x.2.1 = 0 then (1 : ℂ) else -1) * T' x (p, i))) := by
        have hzk : (if x.2.1 = 0 then (1 : ℂ) else -1) = 1 ∨ (if x.2.1 = 0 then (1 : ℂ) else -1) = -1 := by
          by_cases h : x.2.1 = 0 <;> simp [h]
        rcases hzk with h | h <;> rw [h] <;>
          (simp only [star_mul', star_sub, star_one, star_neg, hsgnStar];
           linear_combination (star (T' x (p, i)) * T' x (p, i)) * hsgnSq)
      simp_rw [hExpand]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hS1 : (∑ x : Whole (Label B), star (T' x (p, i)) * T' x (p, i)) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hDiag1
      have hSZ : (∑ x : Whole (Label B), star (T' x (p, i)) * ((if x.2.1 = 0 then (1 : ℂ) else -1) * T' x (p, i))) = sgn := by
        have hM : (T'ᴴ * outputOrderSign (M := Label B) Prod.fst * T') (p, i) (p, i) =
            ∑ x : Whole (Label B), star (T' x (p, i)) * ((if x.2.1 = 0 then (1 : ℂ) else -1) * T' x (p, i)) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, outputOrderSign, Matrix.diagonal_apply]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · by_cases hx : x.2.1 = 0 <;> simp [hx]
          · intro y _ hy; simp [hy]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [← hM, hDiagZ]
      rw [hS1, hSZ]; linear_combination -2 * hsgnSq
    have hRe0 : (∑ x : Whole (Label B),
        Complex.normSq (((if x.2.1 = 0 then (1 : ℂ) else -1) - sgn) * T' x (p, i))) = 0 := by
      have h := congrArg Complex.re hSum0
      rw [Complex.zero_re, Complex.re_sum] at h
      have hTerm (x : Whole (Label B)) :
          ((((if x.2.1 = 0 then (1 : ℂ) else -1) - sgn) * T' x (p, i)) *
            star (((if x.2.1 = 0 then (1 : ℂ) else -1) - sgn) * T' x (p, i))).re =
          Complex.normSq (((if x.2.1 = 0 then (1 : ℂ) else -1) - sgn) * T' x (p, i)) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      simpa only [hTerm] using h
    have hTerm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg _)).mp hRe0
      (q, k) (Finset.mem_univ _)
    have hProd0 := Complex.normSq_eq_zero.mp hTerm0
    exact (mul_eq_zero.mp hProd0).resolve_left (sub_ne_zero.mpr hNe)
  have hTrMatUnit (A : BusMat B) (i j : Label B) : (A * matUnit j i).trace = A i j := by
    simp only [matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hs; simp [hs]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro r _ hr; exact Finset.sum_eq_zero fun s _ => by simp [hr]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hEffT' (k i j : Label B) :
      compressedEffect ctx.ω.matrix ctx.T k i j =
        ∑ p : Path, (ev p : ℂ) * ∑ q : Path, star (T' (q, k) (p, i)) * T' (q, k) (p, j) := by
    rw [← hTrMatUnit (compressedEffect ctx.ω.matrix ctx.T k) i j, compressedEffect_trace_eq_diag_sum]
    have hMat : ctx.T * (ctx.ω.matrix ⊗ₖ matUnit j i) * ctx.Tᴴ =
        T' * (D ⊗ₖ matUnit j i) * T'ᴴ := by
      dsimp only [T']
      rw [hωSpec, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      have h1 : (U ⊗ₖ (1 : BusMat B)) * (D ⊗ₖ matUnit j i) * (Uᴴ ⊗ₖ (1 : BusMat B)) =
          (U * D * Uᴴ) ⊗ₖ matUnit j i := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc] at h1 ⊢
      rw [← h1]
      simp only [Matrix.mul_assoc]
    rw [hMat]
    have hInner (q : Path) :
        (T' * (D ⊗ₖ matUnit j i) * T'ᴴ) (q, k) (q, k) =
          ∑ p : Path, (ev p : ℂ) * (star (T' (q, k) (p, i)) * T' (q, k) (p, j)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single j]
          · simp [D, matUnit, Matrix.kroneckerMap_apply]; ring
          · intro y2 _ hy2; simp [matUnit, Matrix.kroneckerMap_apply, hy2]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro y1 _ hy1
          exact Finset.sum_eq_zero fun y2 _ => by simp [D, Matrix.kroneckerMap_apply, hy1]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x2 _ hx2
        refine Finset.sum_eq_zero fun x1 _ => ?_
        have h0 : ∑ y : Whole (Label B),
            T' (q, k) y * (D ⊗ₖ matUnit j i) y (x1, x2) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [matUnit, Matrix.kroneckerMap_apply, hx2]
        rw [h0, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hInner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
  -- Part 1: `∀ i j, f i ≠ f j → H i j = 0`!
  have hPart1 : ∀ i j : Label B, f i ≠ f j → H i j = 0 := by
    intro i j hfNe
    have hij : i ≠ j := fun h => hfNe (h ▸ rfl)
    have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) := by
      refine ⟨fun k => ?_, fun c => ?_⟩
      · rw [hTrMatUnit, hEffT']
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hp : ev p = 0
        · simp [hp]
        · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ => ?_)
          by_cases h1 : (if k.1 = 0 then (1 : ℂ) else -1) = K' p p * f i
          · have h2 : (if k.1 = 0 then (1 : ℂ) else -1) ≠ K' p p * f j := by
              rw [h1]
              intro heq
              have hKNe : K' p p ≠ 0 := by rcases hK'sq_diag p hp with h | h <;> simp [h]
              exact hfNe (mul_left_cancel₀ hKNe heq)
            rw [hLoc p hp j q k h2, mul_zero]
          · rw [hLoc p hp i q k h1, star_zero, zero_mul]
      · simp only [orderProj, matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.diagonal_apply]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
        by_cases hrs : r = s
        · subst hrs
          by_cases hrj : r = j
          · subst hrj; simp [hij.symm]
          · simp [hrj]
        · simp [hrs]
    have hH0 := ((hk (matUnit j i)).mp hKer).2
    exact (hTrMatUnit H i j).symm.trans hH0
  -- Part 2: `∃ b₁ b₂ : B, f (0, b₁) = 1 ∧ f (0, b₂) = -1`!
  have hPart2 : ∃ b₁ b₂ : B, f (0, b₁) = 1 ∧ f (0, b₂) = -1 := by
    by_contra hNot
    -- Either `∀ b, f (0, b) = 1` or `∀ b, f (0, b) = -1`!
    have hConst : ∃ c0 : ℂ, (c0 = 1 ∨ c0 = -1) ∧ ∀ b : B, f (0, b) = c0 := by
      by_cases hEx1 : ∃ b : B, f (0, b) = 1
      · obtain ⟨b₁, hb₁⟩ := hEx1
        refine ⟨1, Or.inl rfl, fun b => ?_⟩
        rcases hf (0, b) with h1 | hm1
        · exact h1
        · exact (hNot ⟨b₁, b, hb₁, hm1⟩).elim
      · refine ⟨-1, Or.inr rfl, fun b => ?_⟩
        rcases hf (0, b) with h1 | hm1
        · exact (hEx1 ⟨b, h1⟩).elim
        · exact hm1
    obtain ⟨c0, hc0, hf0⟩ := hConst
    have hfEq (i : Label B) : f i = c0 * (if i.1 = 0 then (1 : ℂ) else -1) := by
      rcases i with ⟨q, b⟩
      fin_cases q
      · simp [hf0 b]
      · have h1 := hOpp b
        rw [hf0 b] at h1
        have h2 : f (1, b) = -c0 := by linear_combination h1
        simp [h2]
    have hDiagF : Matrix.diagonal f = c0 • (orderProj (B := B) 0 - orderProj (B := B) 1) := by
      ext i j
      by_cases hij : i = j
      · subst hij; rcases i with ⟨q, b⟩; fin_cases q <;> simp [orderProj, hfEq]
      · simp [orderProj, hij]
    -- `(K * ctx.ω.matrix).trace ≠ 0` (works for BOTH Case K1 and Case K2 since `ev p0 ≠ ev p1`!).
    have hTrKω : (K * ctx.ω.matrix).trace ≠ 0 := by
      have hEq : (K * ctx.ω.matrix).trace = (K' * D).trace := by
        rw [hωSpec]
        have h1 : K' * D = Uᴴ * (K * (U * D * Uᴴ)) * U := by
          calc
            K' * D = Uᴴ * K * U * D * (Uᴴ * U) := by rw [hUu.1, Matrix.mul_one]
            _ = Uᴴ * (K * (U * D * Uᴴ)) * U := by simp only [Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_cycle, hUu.2, Matrix.one_mul]
      rw [hEq]
      have hSum : (K' * D).trace = K' p0 p0 * (ev p0 : ℂ) + K' p1 p1 * (ev p1 : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.mul_diagonal]
        have hSplit : ∀ p : Path, K' p p * (ev p : ℂ) =
            if p = p0 then K' p0 p0 * (ev p0 : ℂ)
            else if p = p1 then K' p1 p1 * (ev p1 : ℂ)
            else 0 := by
          intro p
          by_cases h0 : p = p0
          · subst h0; simp
          · by_cases h1 : p = p1
            · subst h1; simp [h0]
            · simp only [h0, h1, ↓reduceIte, hev_other p h0 h1, Complex.ofReal_zero, mul_zero]
        have hStep : (∑ p : Path, K' p p * (ev p : ℂ)) =
            ∑ p : Path, if p = p0 then K' p0 p0 * (ev p0 : ℂ)
              else if p = p1 then K' p1 p1 * (ev p1 : ℂ) else 0 :=
          Finset.sum_congr rfl fun p _ => hSplit p
        rw [hStep]
        have hRest : (∑ x ∈ Finset.univ.erase p0, if x = p1 then K' p1 p1 * (ev p1 : ℂ) else 0) =
            K' p1 p1 * (ev p1 : ℂ) := by
          rw [Finset.sum_ite_eq' _ p1, if_pos (Finset.mem_erase.mpr ⟨hp01.symm, Finset.mem_univ _⟩)]
        have hTot : (∑ x : Path, if x = p0 then K' p0 p0 * (ev p0 : ℂ) else
              if x = p1 then K' p1 p1 * (ev p1 : ℂ) else 0) =
            K' p0 p0 * (ev p0 : ℂ) +
              ∑ x ∈ Finset.univ.erase p0, if x = p1 then K' p1 p1 * (ev p1 : ℂ) else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
        rw [hTot, hRest]
      rw [hSum]
      have hNe01 : ev p0 ≠ ev p1 := hev_dist p0 p1 (ne_of_gt hp0_pos) (ne_of_gt hp1_pos) hp01
      rcases hK'sq_diag p0 (ne_of_gt hp0_pos) with h0 | h0 <;>
        rcases hK'sq_diag p1 (ne_of_gt hp1_pos) with h1 | h1 <;>
        rw [h0, h1] <;>
        intro hZ
      · have hR : ((ev p0 + ev p1 : ℝ) : ℂ) = 0 := by push_cast; linear_combination hZ
        have hR' : ev p0 + ev p1 = 0 := by exact_mod_cast hR
        linarith
      · have hR : ((ev p0 - ev p1 : ℝ) : ℂ) = 0 := by push_cast; linear_combination hZ
        have hR' : ev p0 - ev p1 = 0 := by exact_mod_cast hR
        exact hNe01 (sub_eq_zero.mp hR')
      · have hR : ((-ev p0 + ev p1 : ℝ) : ℂ) = 0 := by push_cast; linear_combination hZ
        have hR' : -ev p0 + ev p1 = 0 := by exact_mod_cast hR
        exact hNe01 (by linarith)
      · have hR : ((-ev p0 - ev p1 : ℝ) : ℂ) = 0 := by push_cast; linear_combination hZ
        have hR' : -ev p0 - ev p1 = 0 := by exact_mod_cast hR
        linarith
    -- Every `X` annihilating all `compressedEffect` also annihilates `orderProj 0` and `orderProj 1`!
    have hKerOfEff (X : BusMat B)
        (hEff0 : ∀ k : Label B, (compressedEffect ctx.ω.matrix ctx.T k * X).trace = 0) :
        InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      refine ⟨hEff0, fun c => ?_⟩
      -- Sum of all `compressedEffect` traces = `X.trace = (orderProj 0 * X).trace + (orderProj 1 * X).trace`!
      have hSumAll : (orderProj (B := B) 0 * X).trace + (orderProj (B := B) 1 * X).trace = 0 := by
        have h1 : (orderProj (B := B) 0 * X).trace + (orderProj (B := B) 1 * X).trace = X.trace := by
          rw [← Matrix.trace_add, ← Matrix.add_mul]
          have hP : orderProj (B := B) 0 + orderProj (B := B) 1 = 1 := by
            ext i j; by_cases hij : i = j
            · subst hij; rcases i with ⟨q, b⟩; fin_cases q <;> simp [orderProj]
            · simp [orderProj, hij]
          rw [hP, Matrix.one_mul]
        rw [h1]
        have hTrX : X.trace = ∑ k : Label B, (compressedEffect ctx.ω.matrix ctx.T k * X).trace := by
          have hStep (k : Label B) : (compressedEffect ctx.ω.matrix ctx.T k * X).trace =
              ∑ p : Path, (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) (p, k) (p, k) :=
            compressedEffect_trace_eq_diag_sum ctx.ω.matrix ctx.T k X
          simp_rw [hStep]
          rw [Finset.sum_comm]
          have hFull : (∑ p : Path, ∑ k : Label B, (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) (p, k) (p, k)) =
              (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ).trace := by
            simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
          rw [hFull, Matrix.trace_mul_cycle, (ctx.hG_unit ctx.T ctx.hT_mem).1, Matrix.one_mul,
            Matrix.trace_kronecker, ctx.ω.trace_one, one_mul]
        rw [hTrX]
        exact Finset.sum_eq_zero fun k _ => hEff0 k
      -- Signed sum of `compressedEffect` traces = `(K * ω).trace * (Matrix.diagonal f * X).trace`!
      have hDiffAll : (orderProj (B := B) 0 * X).trace - (orderProj (B := B) 1 * X).trace = 0 := by
        have hSignTr : (K * ctx.ω.matrix).trace * (Matrix.diagonal f * X).trace =
            ∑ k : Label B, (if k.1 = 0 then (1 : ℂ) else -1) *
              (compressedEffect ctx.ω.matrix ctx.T k * X).trace := by
          have hL : (K * ctx.ω.matrix).trace * (Matrix.diagonal f * X).trace =
              (((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) * ((1 : Matter) ⊗ₖ X)).trace := by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker]
          rw [hL, ← hCmp]
          have hR : (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) *
              ((1 : Matter) ⊗ₖ X)).trace =
              (outputOrderSign (M := Label B) Prod.fst * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace := by
            dsimp only [reachedOrderReflection]
            calc
              (ctx.Tᴴ * outputOrderSign (M := Label B) Prod.fst * ctx.T *
                  (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) * ((1 : Matter) ⊗ₖ X)).trace
                  = (ctx.Tᴴ * (outputOrderSign (M := Label B) Prod.fst * ctx.T) *
                      (ctx.ω.matrix ⊗ₖ X)).trace := by
                      rw [Matrix.mul_assoc (ctx.Tᴴ * outputOrderSign (M := Label B) Prod.fst * ctx.T),
                        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
                        Matrix.mul_assoc ctx.Tᴴ]
              _ = (outputOrderSign (M := Label B) Prod.fst * ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ).trace := by
                      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
              _ = (outputOrderSign (M := Label B) Prod.fst * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace := by
                      simp only [Matrix.mul_assoc]
          rw [hR]
          simp_rw [compressedEffect_trace_eq_diag_sum]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outputOrderSign,
            Matrix.diagonal_apply]
          rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (p, k)]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hRHS0 : (∑ k : Label B, (if k.1 = 0 then (1 : ℂ) else -1) *
            (compressedEffect ctx.ω.matrix ctx.T k * X).trace) = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hEff0 k, mul_zero]
        rw [hRHS0] at hSignTr
        have hF0 : (Matrix.diagonal f * X).trace = 0 := (mul_eq_zero.mp hSignTr).resolve_left hTrKω
        rw [hDiagF, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sub_mul,
          Matrix.trace_sub] at hF0
        have hc0Ne : c0 ≠ 0 := by rcases hc0 with rfl | rfl <;> norm_num
        exact (mul_eq_zero.mp hF0).resolve_left hc0Ne
      fin_cases c
      · change (orderProj (B := B) 0 * X).trace = 0
        linear_combination (1 / 2 : ℂ) * hSumAll + (1 / 2 : ℂ) * hDiffAll
      · change (orderProj (B := B) 1 * X).trace = 0
        linear_combination (1 / 2 : ℂ) * hSumAll - (1 / 2 : ℂ) * hDiffAll
    let Φ : (Option (Label B) → ℂ) →ₗ[ℂ] (Label B → ℂ) :=
      { toFun := fun v k =>
          (compressedEffect ctx.ω.matrix ctx.T k *
            (v none • Hᴴ + ∑ i : Label B, v (some i) • matUnit i i)).trace
        map_add' := fun v w => by
          ext k
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Matrix.mul_add, Matrix.trace_add]
          ring
        map_smul' := fun a v => by
          ext k
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum,
            ← smul_add, Matrix.mul_smul, Matrix.trace_smul] }
    have hKerNeBot : LinearMap.ker Φ ≠ ⊥ := by
      intro hBot
      have hRank := LinearMap.finrank_range_add_finrank_ker Φ
      rw [hBot, finrank_bot, add_zero] at hRank
      have hLe : Module.finrank ℂ (LinearMap.range Φ) ≤ Module.finrank ℂ (Label B → ℂ) :=
        Submodule.finrank_le _
      have hDom : Module.finrank ℂ (Option (Label B) → ℂ) = Fintype.card (Label B) + 1 := by
        simp [Fintype.card_option]
      have hCod : Module.finrank ℂ (Label B → ℂ) = Fintype.card (Label B) := by simp
      omega
    obtain ⟨v, hvMem, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKerNeBot
    have hvKer : Φ v = 0 := LinearMap.mem_ker.mp hvMem
    let X : BusMat B := v none • Hᴴ + ∑ i : Label B, v (some i) • matUnit i i
    have hXKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := hKerOfEff X (fun k => congrFun hvKer k)
    obtain ⟨hXd, hXH⟩ := (hk X).mp hXKer
    have hVi0 (i : Label B) : v (some i) = 0 := by
      have h := hXd i
      simp only [X, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, hd i,
        star_zero, Matrix.sum_apply, smul_eq_mul, mul_zero, zero_add] at h
      rw [Finset.sum_eq_single i] at h
      · simpa [matUnit] using h
      · intro j _ hji; simp [matUnit, hji.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hX_eq : X = v none • Hᴴ := by
      simp only [X]
      have hS : (∑ i : Label B, v (some i) • matUnit i i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hVi0 i, zero_smul]
      rw [hS, add_zero]
    have hVnone0 : v none = 0 := by
      rw [hX_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hXH
      have hTrHH : (H * Hᴴ).trace ≠ 0 := by
        intro h0
        apply hn
        have hRe := congrArg Complex.re h0
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.zero_re, Complex.re_sum] at hRe
        have hTerm (i j : Label B) : (H i j * star (H i j)).re = Complex.normSq (H i j) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        simp_rw [hTerm] at hRe
        ext i j
        have hRow := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _)).mp hRe i (Finset.mem_univ _)
        exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Complex.normSq_nonneg _)).mp hRow j (Finset.mem_univ _))
      exact (mul_eq_zero.mp hXH).resolve_right hTrHH
    apply hvNe
    ext x
    cases x with
    | none => exact hVnone0
    | some i => exact hVi0 i
  exact ⟨hPart1, hPart2⟩

end CompareSectorDecouple

/-! ## Section 3: Pure-Kernel Gauge Invariance (`r1_1b_pure_gauge_trace_inv`) -/

section PureKernelGaugeInvariance

/-- **Theorem 3 (`r1_1b_pure_gauge_trace_inv`):**
For ANY pure `σ` (`det = 0, σ ≠ 0`), full-rank non-scalar `τ`, and ANY unitary `U` on `Path`
fixing `ω = σ ⊗ₖ τ` (`U * (σ ⊗ₖ τ) * Uᴴ = σ ⊗ₖ τ`), conjugation
`U * (LA₁ ⊗ₖ LB₁) * Uᴴ = LA₁' ⊗ₖ LB₁'` preserves the pure-site trace-zero flip condition
`(LA₁ * σ).trace = 0` (and `((LA₁)ᴴ * LA₀ * σ).trace = 0` whenever `Commute LA₀ σ`).
This proves `PureSiteNonFlip` is strictly unreachable from `ClockFlip` via `ω`-preserving
order-conditioned conjugation `C = 1 ⊗ₖ P₀ + U ⊗ₖ P₁`, in sharp contrast with `MixedSiteOnlyNonFlip`. -/
theorem pure_gauge_trace_inv
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hσ0 : σ.det = 0) (hσNe : σ ≠ 0) (hτNe : τ.det ≠ 0)
    (hτNonSc : ∀ c : ℂ, τ ≠ c • (1 : QMat))
    (U : Matter) (hUu : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hFix : U * (σ ⊗ₖ τ) * Uᴴ = σ ⊗ₖ τ)
    (LA0 LA1 LB1 LA1' LB1' : QMat)
    (_hLB1u : LB1ᴴ * LB1 = 1 ∧ LB1 * LB1ᴴ = 1)
    (hLB1'u : LB1'ᴴ * LB1' = 1 ∧ LB1' * LB1'ᴴ = 1)
    (hConj : U * (LA1 ⊗ₖ LB1) * Uᴴ = LA1' ⊗ₖ LB1') :
    ((LA1 * σ).trace = 0 → (LA1' * σ).trace = 0) ∧
    (Commute LA0 σ → ((LA1)ᴴ * LA0 * σ).trace = 0 → ((LA1')ᴴ * LA0 * σ).trace = 0) := by
  obtain ⟨UA, s, hUAu, hs, hσSpec⟩ := pure_qubit_spectral_e00 σ hσ hσ0 hσNe
  obtain ⟨UB, p, q, hUBu, hp, hq, hpq, hτSpec⟩ := mixed_qubit_spectral_diag τ hτ hτNe hτNonSc
  let W : Matter := UA ⊗ₖ UB
  have hWu : Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hUAu.1, hUAu.2, hUBu.1, hUBu.2, Matrix.one_kronecker_one]; exact ⟨rfl, rfl⟩
  let U' : Matter := Wᴴ * U * W
  have hU'u : U'ᴴ * U' = 1 ∧ U' * U'ᴴ = 1 := by
    have hWW (X : Matter) : W * (Wᴴ * X) = X := by rw [← Matrix.mul_assoc, hWu.2, Matrix.one_mul]
    constructor
    · simp only [U', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hWW, ← Matrix.mul_assoc Uᴴ U, hUu.1, Matrix.one_mul, hWu.1]
    · simp only [U', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hWW, ← Matrix.mul_assoc U Uᴴ, hUu.2, Matrix.one_mul, hWu.1]
  set Ω : Matter := Matrix.diagonal ![(s : ℂ), 0] ⊗ₖ Matrix.diagonal ![(p : ℂ), (q : ℂ)]
  have hWω : Wᴴ * (σ ⊗ₖ τ) * W = Ω := by
    rw [hσSpec, hτSpec]
    dsimp only [W, Ω]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hA : UAᴴ * (UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ) * UA = Matrix.diagonal ![(s : ℂ), 0] := by
      calc
        UAᴴ * (UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ) * UA
            = (UAᴴ * UA) * Matrix.diagonal ![(s : ℂ), 0] * (UAᴴ * UA) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal ![(s : ℂ), 0] := by rw [hUAu.1, Matrix.one_mul, Matrix.mul_one]
    have hB : UBᴴ * (UB * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * UBᴴ) * UB = Matrix.diagonal ![(p : ℂ), (q : ℂ)] := by
      calc
        UBᴴ * (UB * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * UBᴴ) * UB
            = (UBᴴ * UB) * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * (UBᴴ * UB) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal ![(p : ℂ), (q : ℂ)] := by rw [hUBu.1, Matrix.one_mul, Matrix.mul_one]
    rw [hA, hB]
  -- `U'` commutes with `Ω = diag(sp, sq, 0, 0)`!
  have hU'Comm : U' * Ω = Ω * U' := by
    have hC0 : U * (σ ⊗ₖ τ) = (σ ⊗ₖ τ) * U := by
      calc
        U * (σ ⊗ₖ τ) = (U * (σ ⊗ₖ τ) * Uᴴ) * U := by simp only [Matrix.mul_assoc, hUu.1, Matrix.mul_one]
        _ = (σ ⊗ₖ τ) * U := by rw [hFix]
    have h1 := congrArg (fun M => Wᴴ * M * W) hC0
    dsimp only at h1
    have hL : Wᴴ * (U * (σ ⊗ₖ τ)) * W = U' * Ω := by
      rw [← hWω]; simp only [U', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W Wᴴ, hWu.2, Matrix.one_mul]
    have hR : Wᴴ * ((σ ⊗ₖ τ) * U) * W = Ω * U' := by
      rw [← hWω]; simp only [U', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W Wᴴ, hWu.2, Matrix.one_mul]
    rw [hL, hR] at h1; exact h1
  have hsp : (s : ℂ) * (p : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast ne_of_gt hs) (by exact_mod_cast ne_of_gt hp)
  have hsq : (s : ℂ) * (q : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast ne_of_gt hs) (by exact_mod_cast ne_of_gt hq)
  have hspq : (s : ℂ) * (p : ℂ) ≠ (s : ℂ) * (q : ℂ) := fun h =>
    hpq (by exact_mod_cast mul_left_cancel₀ (by exact_mod_cast ne_of_gt hs) h)
  have hΩent (a b : Path) : Ω a b = if a = b then
      (match a with | (0, 0) => (s : ℂ) * (p : ℂ) | (0, 1) => (s : ℂ) * (q : ℂ) | _ => 0) else 0 := by
    rcases a with ⟨a1, b1⟩; rcases b with ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [Ω, Matrix.kroneckerMap_apply]
  have hU'zero (x y : Path) (hNe : Ω x x ≠ Ω y y) : U' x y = 0 := by
    have h := congrFun (congrFun hU'Comm x) y
    have hL : (U' * Ω) x y = U' x y * Ω y y := by
      simp only [Matrix.mul_apply, hΩent]
      rw [Finset.sum_eq_single y]; · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hR : (Ω * U') x y = Ω x x * U' x y := by
      simp only [Matrix.mul_apply, hΩent]
      rw [Finset.sum_eq_single x]; · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hL, hR] at h
    exact (mul_eq_zero.mp (by linear_combination -h : (Ω x x - Ω y y) * U' x y = 0)).resolve_left
      (sub_ne_zero.mpr hNe)
  have hU'0_off (b : Qubit) (y : Path) (hy : y ≠ (0, b)) : U' (0, b) y = 0 := by
    apply hU'zero (0, b) y
    rcases y with ⟨ya, yb⟩
    fin_cases b <;> fin_cases ya <;> fin_cases yb <;> simp only [hΩent] at hy ⊢
    · exact (hy rfl).elim
    · simpa using hspq
    · simpa using hsp
    · simpa using hsp
    · simpa using hspq.symm
    · exact (hy rfl).elim
    · simpa using hsq
    · simpa using hsq
  let A1 : QMat := UAᴴ * LA1 * UA
  let B1 : QMat := UBᴴ * LB1 * UB
  let A1' : QMat := UAᴴ * LA1' * UA
  let B1' : QMat := UBᴴ * LB1' * UB
  have hConj' : U' * (A1 ⊗ₖ B1) * U'ᴴ = A1' ⊗ₖ B1' := by
    have h1 := congrArg (fun M => Wᴴ * M * W) hConj
    dsimp only at h1
    have hR : Wᴴ * (LA1' ⊗ₖ LB1') * W = A1' ⊗ₖ B1' := by
      dsimp only [W, A1', B1']
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hL : Wᴴ * (U * (LA1 ⊗ₖ LB1) * Uᴴ) * W = U' * (A1 ⊗ₖ B1) * U'ᴴ := by
      have hM : A1 ⊗ₖ B1 = Wᴴ * (LA1 ⊗ₖ LB1) * W := by
        dsimp only [W, A1, B1]
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      rw [hM]
      simp only [U', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W Wᴴ, hWu.2, Matrix.one_mul,
        ← Matrix.mul_assoc W Wᴴ, hWu.2, Matrix.one_mul]
    rw [hL, hR] at h1; exact h1
  have hA1'_00_of_A1_00 : A1 0 0 = 0 → A1' 0 0 = 0 := by
    intro h0
    have hEnt (b1 b2 : Qubit) : A1' 0 0 * B1' b1 b2 = 0 := by
      have h := congrFun (congrFun hConj' (0, b1)) (0, b2)
      simp only [Matrix.kroneckerMap_apply] at h
      rw [← h]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single (0, b2)]
      · rw [Finset.sum_eq_single (0, b1)]
        · simp [Matrix.kroneckerMap_apply, h0]
        · intro y _ hy; rw [hU'0_off b1 y hy, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hx; rw [hU'0_off b2 x hx, star_zero, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hB1'u : B1'ᴴ * B1' = 1 ∧ B1' * B1'ᴴ = 1 := unitary_conj_unitary UB LB1' hUBu hLB1'u
    have hRow0 : B1' 0 0 ≠ 0 ∨ B1' 0 1 ≠ 0 := by
      by_contra hBoth; push_neg at hBoth
      have h1 := congrFun (congrFun hB1'u.2 0) 0
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hBoth.1, hBoth.2] at h1
    rcases hRow0 with h00 | h01
    · exact (mul_eq_zero.mp (hEnt 0 0)).resolve_right h00
    · exact (mul_eq_zero.mp (hEnt 0 1)).resolve_right h01
  have hTrEq (M : QMat) : (M * σ).trace = (UAᴴ * M * UA) 0 0 * (s : ℂ) := by
    rw [hσSpec]
    have h1 : (M * (UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ)).trace =
        ((UAᴴ * M * UA) * Matrix.diagonal ![(s : ℂ), 0]).trace := by
      have hM : UAᴴ * M * UA * Matrix.diagonal ![(s : ℂ), 0] =
          UAᴴ * (M * (UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ)) * UA := by
        calc
          UAᴴ * M * UA * Matrix.diagonal ![(s : ℂ), 0]
              = UAᴴ * M * UA * Matrix.diagonal ![(s : ℂ), 0] * (UAᴴ * UA) := by rw [hUAu.1, Matrix.mul_one]
          _ = UAᴴ * (M * (UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ)) * UA := by simp only [Matrix.mul_assoc]
      rw [hM, Matrix.trace_mul_cycle, hUAu.2, Matrix.one_mul]
    rw [h1]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs
  refine ⟨fun h => ?_, fun hC0 h => ?_⟩
  · rw [hTrEq LA1] at h
    change (A1 0 0) * (s : ℂ) = 0 at h
    rw [hTrEq LA1']
    change (A1' 0 0) * (s : ℂ) = 0
    rw [hA1'_00_of_A1_00 ((mul_eq_zero.mp h).resolve_right hsC), zero_mul]
  · let A0 : QMat := UAᴴ * LA0 * UA
    have hA0_comm : A0 * Matrix.diagonal ![(s : ℂ), 0] = Matrix.diagonal ![(s : ℂ), 0] * A0 := by
      have h1 := congrArg (fun M => UAᴴ * M * UA) hC0.eq
      dsimp only at h1; rw [hσSpec] at h1
      have hL : UAᴴ * (LA0 * (UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ)) * UA =
          A0 * Matrix.diagonal ![(s : ℂ), 0] := by
        calc
          UAᴴ * (LA0 * (UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ)) * UA
              = (UAᴴ * LA0 * UA) * Matrix.diagonal ![(s : ℂ), 0] * (UAᴴ * UA) := by simp only [Matrix.mul_assoc]
          _ = A0 * Matrix.diagonal ![(s : ℂ), 0] := by rw [hUAu.1, Matrix.mul_one]
      have hR : UAᴴ * (UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ * LA0) * UA =
          Matrix.diagonal ![(s : ℂ), 0] * A0 := by
        calc
          UAᴴ * (UA * Matrix.diagonal ![(s : ℂ), 0] * UAᴴ * LA0) * UA
              = (UAᴴ * UA) * Matrix.diagonal ![(s : ℂ), 0] * (UAᴴ * LA0 * UA) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal ![(s : ℂ), 0] * A0 := by rw [hUAu.1, Matrix.one_mul]
      rw [hL, hR] at h1; exact h1
    have hA0_10 : A0 1 0 = 0 := by
      have h1 := congrFun (congrFun hA0_comm 1) 0
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_right hsC
    have hRel (M : QMat) : (Mᴴ * LA0 * σ).trace = star ((UAᴴ * M * UA) 0 0) * A0 0 0 * (s : ℂ) := by
      rw [hTrEq (Mᴴ * LA0)]
      have hConj : UAᴴ * (Mᴴ * LA0) * UA = (UAᴴ * M * UA)ᴴ * A0 := by
        simp only [A0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc UA UAᴴ, hUAu.2, Matrix.one_mul]
      rw [hConj]
      have hEnt : ((UAᴴ * M * UA)ᴴ * A0) 0 0 = star ((UAᴴ * M * UA) 0 0) * A0 0 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hA0_10,
          mul_zero, add_zero]
      rw [hEnt]
    rw [hRel LA1] at h
    rw [hRel LA1']
    by_cases hA00 : A0 0 0 = 0
    · simp [hA00]
    · have hStar0 : star (A1 0 0) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hsC)).resolve_right hA00
      have hA10 : A1 0 0 = 0 := by simpa using congrArg star hStar0
      change star (A1' 0 0) * A0 0 0 * (s : ℂ) = 0
      rw [hA1'_00_of_A1_00 hA10]; simp

end PureKernelGaugeInvariance

/-! ## Section 4: Exact `ℚ(i)` `FS13` Abstract-`⟨T, D⟩` Countermodel Inside `R1_1B_C1_CLOCK_NONFLIP_V2` -/

section Cell1NonFlipCountermodel

/-- Non-flipping Hermitian unitary Bob clock `LB₁ = (7/25) Z + (24/25) X`. -/
def c1bNFLB1 : QMat :=
  (7 / 25 : ℂ) • pauliZ + (24 / 25 : ℂ) • pauliX

/-- Bob clock family for `c1bNFContext`: `LB 0 = Z`, `LB 1 = (7/25) Z + (24/25) X`. -/
def c1bNFLB : Qubit → QMat :=
  fun c => if c = 0 then pauliZ else c1bNFLB1

/-- Pure-kernel controlled unitary `U_ctrl = |0⟩⟨0| ⊗ I₂ + |1⟩⟨1| ⊗ (LB₁ * X)`. -/
def c1bNFUctrl : Matter :=
  (c1bSigma ⊗ₖ (1 : QMat)) + (((1 : QMat) - c1bSigma) ⊗ₖ (c1bNFLB1 * pauliX))

/-- Order-conditioned pure-kernel conjugation `C = I₄ ⊗ P₀ + U_ctrl ⊗ P₁`. -/
def c1bNFC : G3 :=
  ((1 : Matter) ⊗ₖ orderProj (B := Fin 3) 0) + (c1bNFUctrl ⊗ₖ orderProj (B := Fin 3) 1)

/-- Conjugated Bell-block terminal `T_nf = C * T_224 * Cᴴ`. -/
def c1bNFT : G3 :=
  c1bNFC * c1bCounterT * c1bNFCᴴ

/-- Conjugated closed unitary subgroup `C * Cell1B_BellGroup * Cᴴ`. -/
def Cell1B_NFGroup : Set G3 :=
  {W | ∃ W₀ ∈ Cell1B_BellGroup, W = c1bNFC * W₀ * c1bNFCᴴ}

private lemma orderProj3_herm (c : Qubit) :
    (orderProj (B := Fin 3) c)ᴴ = orderProj (B := Fin 3) c := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases h : i.1 = c <;> simp [orderProj, Matrix.conjTranspose_apply, h]
  · simp [orderProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]

private lemma orderProj3_mul (c₁ c₂ : Qubit) :
    orderProj (B := Fin 3) c₁ * orderProj (B := Fin 3) c₂ =
      if c₁ = c₂ then orderProj (B := Fin 3) c₁ else 0 := by
  ext i j; by_cases hij : i = j
  · subst hij; rcases i with ⟨q, b⟩; fin_cases c₁ <;> fin_cases c₂ <;> fin_cases q <;>
      simp [orderProj, Matrix.mul_diagonal]
  · by_cases hc : c₁ = c₂ <;> simp [orderProj, Matrix.mul_diagonal, hc, hij]

private lemma orderProj3_sum : orderProj (B := Fin 3) 0 + orderProj (B := Fin 3) 1 = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; rcases i with ⟨q, b⟩; fin_cases q <;> simp [orderProj]
  · simp [orderProj, hij]

private lemma orderProj3_comm_diag (d : L3 → ℂ) (c : Qubit) :
    orderProj (B := Fin 3) c * Matrix.diagonal d = Matrix.diagonal d * orderProj (B := Fin 3) c := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [orderProj, Matrix.mul_diagonal, mul_comm]
  · simp [orderProj, Matrix.mul_diagonal, hij]

private lemma c1bNFLB1_unit_herm :
    c1bNFLB1ᴴ * c1bNFLB1 = 1 ∧ c1bNFLB1 * c1bNFLB1ᴴ = 1 ∧ c1bNFLB1ᴴ = c1bNFLB1 := by
  have hH : c1bNFLB1ᴴ = c1bNFLB1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [c1bNFLB1, pauliZ, pauliX, Matrix.conjTranspose_apply]
  have hSq : c1bNFLB1 * c1bNFLB1 = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [c1bNFLB1, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact ⟨by rw [hH, hSq], by rw [hH, hSq], hH⟩

private lemma c1bNFLB_sim :
    ∃ V : QMat, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ c1bNFLB 1 = V * c1bNFLB 0 * Vᴴ := by
  let V : QMat := (4 / 5 : ℂ) • pauliZ + (3 / 5 : ℂ) • pauliX
  have hVH : Vᴴ = V := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [V, pauliZ, pauliX, Matrix.conjTranspose_apply]
  have hVSq : V * V = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [V, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨V, by rw [hVH, hVSq], by rw [hVH, hVSq], ?_⟩
  rw [hVH]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [V, c1bNFLB, c1bNFLB1, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma c1bNFUctrl_unit : c1bNFUctrlᴴ * c1bNFUctrl = 1 ∧ c1bNFUctrl * c1bNFUctrlᴴ = 1 := by
  refine ⟨?_, ?_⟩ <;> ext ⟨a1, b1⟩ ⟨a2, b2⟩ <;>
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [c1bNFUctrl, c1bSigma, c1bNFLB1, pauliZ, pauliX, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, map_div₀, map_ofNat] <;> norm_num

private lemma c1bNFC_unit : c1bNFCᴴ * c1bNFC = 1 ∧ c1bNFC * c1bNFCᴴ = 1 := by
  constructor
  · rw [c1bNFC, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, orderProj3_herm 0, orderProj3_herm 1]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, orderProj3_mul,
      Matrix.kronecker_zero, Matrix.one_mul, c1bNFUctrl_unit.1, add_zero, zero_add,
      ↓reduceIte, zero_ne_one, one_ne_zero]
    rw [← Matrix.kronecker_add, orderProj3_sum, Matrix.one_kronecker_one]
  · rw [c1bNFC, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, orderProj3_herm 0, orderProj3_herm 1]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, orderProj3_mul,
      Matrix.kronecker_zero, Matrix.one_mul, c1bNFUctrl_unit.2, add_zero, zero_add,
      ↓reduceIte, zero_ne_one, one_ne_zero]
    rw [← Matrix.kronecker_add, orderProj3_sum, Matrix.one_kronecker_one]

private lemma c1bNFUctrl_fix_omega :
    c1bNFUctrl * c1bCounterOmegaMat = c1bCounterOmegaMat ∧
    c1bCounterOmegaMat * c1bNFUctrlᴴ = c1bCounterOmegaMat := by
  refine ⟨?_, ?_⟩ <;> ext ⟨a1, b1⟩ ⟨a2, b2⟩ <;>
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [c1bNFUctrl, c1bCounterOmegaMat, c1bSigma, c1bTau, c1bNFLB1, pauliZ, pauliX,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma c1bNFC_fix_omega_kron (X : B3) :
    c1bNFC * (c1bCounterOmegaMat ⊗ₖ X) * c1bNFCᴴ = c1bCounterOmegaMat ⊗ₖ X := by
  have hL : c1bNFC * (c1bCounterOmegaMat ⊗ₖ X) = c1bCounterOmegaMat ⊗ₖ X := by
    rw [c1bNFC, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, c1bNFUctrl_fix_omega.1, ← Matrix.kronecker_add, ← Matrix.add_mul,
      orderProj3_sum, Matrix.one_mul]
  rw [hL, c1bNFC, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, orderProj3_herm 0, orderProj3_herm 1, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, c1bNFUctrl_fix_omega.2, ← Matrix.kronecker_add,
    ← Matrix.mul_add, orderProj3_sum, Matrix.mul_one]

private lemma c1bNFC_fix_omega_kron_inv (X : B3) :
    c1bNFCᴴ * (c1bCounterOmegaMat ⊗ₖ X) * c1bNFC = c1bCounterOmegaMat ⊗ₖ X := by
  calc
    c1bNFCᴴ * (c1bCounterOmegaMat ⊗ₖ X) * c1bNFC
        = c1bNFCᴴ * (c1bNFC * (c1bCounterOmegaMat ⊗ₖ X) * c1bNFCᴴ) * c1bNFC := by
            rw [c1bNFC_fix_omega_kron X]
    _ = (c1bNFCᴴ * c1bNFC) * (c1bCounterOmegaMat ⊗ₖ X) * (c1bNFCᴴ * c1bNFC) := by
            simp only [Matrix.mul_assoc]
    _ = c1bCounterOmegaMat ⊗ₖ X := by
            rw [c1bNFC_unit.1, Matrix.one_mul, Matrix.mul_one]

private lemma c1bNFC_conj_D :
    c1bNFC * sharedTemporalOp (B := Fin 3) c1bLA c1bLB * c1bNFCᴴ =
      sharedTemporalOp (B := Fin 3) c1bLA c1bNFLB := by
  have hU_XX : c1bNFUctrl * (pauliX ⊗ₖ pauliX) * c1bNFUctrlᴴ = pauliX ⊗ₖ c1bNFLB1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [c1bNFUctrl, c1bSigma, c1bNFLB1, pauliZ, pauliX, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, map_div₀, map_ofNat]
  simp only [sharedTemporalOp, Fin.sum_univ_two, c1bLA, c1bLB, c1bNFLB, ↓reduceIte, one_ne_zero]
  rw [c1bNFC, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, orderProj3_herm 0, orderProj3_herm 1]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, orderProj3_mul,
    Matrix.kronecker_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add,
    ↓reduceIte, zero_ne_one, one_ne_zero]
  rw [hU_XX]

/-- `C` commutes with every bus-diagonal operator `1 ⊗ₖ diag(d)`, hence preserves `compressedEffect`
and `outputOrderSign`! -/
private lemma c1bNFC_comm_bus_diag (d : L3 → ℂ) :
    c1bNFCᴴ * ((1 : Matter) ⊗ₖ Matrix.diagonal d) * c1bNFC =
      (1 : Matter) ⊗ₖ Matrix.diagonal d := by
  rw [c1bNFC, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, orderProj3_herm 0, orderProj3_herm 1]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, orderProj3_comm_diag, Matrix.mul_assoc, orderProj3_mul,
    ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.mul_zero, Matrix.kronecker_zero, add_zero, zero_add]
  rw [c1bNFUctrl_unit.1, ← Matrix.kronecker_add, ← Matrix.mul_add, orderProj3_sum, Matrix.mul_one]

private lemma c1bNFC_compressedEffect_eq (W₀ : G3) (k : L3) :
    compressedEffect c1bCounterOmegaMat (c1bNFC * W₀ * c1bNFCᴴ) k =
      compressedEffect c1bCounterOmegaMat W₀ k := by
  ext i j
  have hTr (W : G3) : compressedEffect c1bCounterOmegaMat W k i j =
      (compressedEffect c1bCounterOmegaMat W k * matUnit j i).trace := by
    simp only [matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hs; simp [hs]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro r _ hr; exact Finset.sum_eq_zero fun s _ => by simp [hr]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hTr, hTr, compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum]
  have hConj : (c1bNFC * W₀ * c1bNFCᴴ) * (c1bCounterOmegaMat ⊗ₖ matUnit j i) *
      (c1bNFC * W₀ * c1bNFCᴴ)ᴴ =
      c1bNFC * (W₀ * (c1bCounterOmegaMat ⊗ₖ matUnit j i) * W₀ᴴ) * c1bNFCᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hMid : c1bNFCᴴ * ((c1bCounterOmegaMat ⊗ₖ matUnit j i) * (c1bNFC * (W₀ᴴ * c1bNFCᴴ))) =
        (c1bNFCᴴ * (c1bCounterOmegaMat ⊗ₖ matUnit j i) * c1bNFC) * (W₀ᴴ * c1bNFCᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [hMid, c1bNFC_fix_omega_kron_inv]
  rw [hConj]
  set M : G3 := W₀ * (c1bCounterOmegaMat ⊗ₖ matUnit j i) * W₀ᴴ
  have hSingle : (1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ) =
      (1 : Matter) ⊗ₖ Matrix.diagonal (fun x : L3 => if x = k then (1 : ℂ) else 0) := by
    congr 1; ext x y; by_cases hxy : x = y
    · subst hxy; by_cases hxk : x = k <;> simp [Matrix.single_apply, hxk, eq_comm]
    · simp only [Matrix.single_apply, Matrix.diagonal_apply_ne _ hxy]
      split_ifs with h
      · exact (hxy (h.1.symm.trans h.2)).elim
      · rfl
  have hDiagSum (N : G3) : (∑ p : Path, N (p, k) (p, k)) =
      (((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * N).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.single_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := L3), Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := L3), Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'; simp [Ne.symm hk']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro p' _ hp'; exact Finset.sum_eq_zero fun k' _ => by simp [Ne.symm hp']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hk']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hDiagSum, hDiagSum, ← Matrix.mul_assoc _ (c1bNFC * M) c1bNFCᴴ, Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc (c1bNFCᴴ * _) c1bNFC M, hSingle, c1bNFC_comm_bus_diag, ← hSingle]

private def partialTraceOrder (M : G3) (c : Qubit) : Matter :=
  Matrix.of fun p q : Path => ∑ b : Fin 3, M (p, (c, b)) (q, (c, b))

private lemma partialTraceRight_c1bNFC_conj (M : G3) :
    partialTraceRight (c1bNFC * M * c1bNFCᴴ) =
      partialTraceOrder M 0 + c1bNFUctrl * partialTraceOrder M 1 * c1bNFUctrlᴴ := by
  ext p q
  have hEntry (r : L3) (x : Whole L3) :
      c1bNFC (p, r) x = if x.2 = r then (if r.1 = 0 then (1 : Matter) p x.1 else c1bNFUctrl p x.1) else 0 := by
    rcases x with ⟨px, rx⟩
    by_cases hxr : rx = r
    · subst hxr; rcases rx with ⟨c, b⟩; fin_cases c <;>
        simp [c1bNFC, orderProj, Matrix.kroneckerMap_apply]
    · simp [c1bNFC, orderProj, Matrix.kroneckerMap_apply, hxr, Ne.symm hxr]
  have hEntryH (r : L3) (y : Whole L3) :
      c1bNFCᴴ y (q, r) = if y.2 = r then (if r.1 = 0 then (1 : Matter) y.1 q else c1bNFUctrlᴴ y.1 q) else 0 := by
    rcases y with ⟨py, ry⟩
    by_cases hyr : ry = r
    · subst hyr; rcases ry with ⟨c, b⟩; fin_cases c <;>
        simp [c1bNFC, orderProj, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
    · simp [c1bNFC, orderProj, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hyr, Ne.symm hyr]
  have hTerm (r : L3) :
      (c1bNFC * M * c1bNFCᴴ) (p, r) (q, r) =
        if r.1 = 0 then M (p, r) (q, r)
        else ∑ x : Path, ∑ y : Path, c1bNFUctrl p x * M (x, r) (y, r) * c1bNFUctrlᴴ y q := by
    simp only [Matrix.mul_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := L3)]
    have hIn (x1 : Path) (x2 : L3) :
        (∑ y : Whole L3, c1bNFC (p, r) y * M y (x1, x2)) * c1bNFCᴴ (x1, x2) (q, r) =
        if x2 = r then
          (∑ y1 : Path, (if r.1 = 0 then (1 : Matter) p y1 else c1bNFUctrl p y1) * M (y1, r) (x1, r)) *
            (if r.1 = 0 then (1 : Matter) x1 q else c1bNFUctrlᴴ x1 q)
        else 0 := by
      rw [hEntryH r (x1, x2)]
      by_cases hx2 : x2 = r
      · rw [hx2]
        simp only [↓reduceIte]
        congr 1
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := L3)]
        refine Finset.sum_congr rfl fun y1 _ => ?_
        rw [Finset.sum_eq_single r]
        · rw [hEntry r (y1, r)]; simp
        · intro y2 _ hy2; rw [hEntry r (y1, y2)]; simp [hy2]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · simp [hx2]
    have hStep : (∑ x1 : Path, ∑ x2 : L3,
        (∑ y : Whole L3, c1bNFC (p, r) y * M y (x1, x2)) * c1bNFCᴴ (x1, x2) (q, r)) =
        ∑ x1 : Path, ∑ x2 : L3, if x2 = r then
          (∑ y1 : Path, (if r.1 = 0 then (1 : Matter) p y1 else c1bNFUctrl p y1) * M (y1, r) (x1, r)) *
            (if r.1 = 0 then (1 : Matter) x1 q else c1bNFUctrlᴴ x1 q)
        else 0 :=
      Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => hIn x1 x2
    rw [hStep, Finset.sum_comm, Finset.sum_eq_single r]
    · by_cases hr : r.1 = 0
      · simp only [hr, ↓reduceIte]
        rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single p]
          · simp
          · intro y1 _ hy1; simp [Matrix.one_apply_ne (Ne.symm hy1)]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro x1 _ hx1; simp [Matrix.one_apply_ne hx1]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · simp only [hr, ↓reduceIte]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
    · intro x2 _ hx2; exact Finset.sum_eq_zero fun x1 _ => by simp [hx2]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp only [partialTraceRight, Matrix.add_apply, partialTraceOrder, Matrix.of_apply,
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Fin 3), Fin.sum_univ_two]
  simp_rw [hTerm]
  simp only [↓reduceIte, one_ne_zero]
  congr 1
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hRHS : (∑ y : Path, (∑ x : Path, c1bNFUctrl p x * ∑ b : Fin 3, M (x, (1, b)) (y, (1, b))) *
      c1bNFUctrlᴴ y q) =
      ∑ b : Fin 3, ∑ x : Path, ∑ y : Path, c1bNFUctrl p x * M (x, (1, b)) (y, (1, b)) * c1bNFUctrlᴴ y q := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  exact hRHS.symm

/-- Order-split partial-trace annihilation on ALL of frozen `#224`'s `Cell1B_BellGroup`! -/
private lemma cell1B_bellGroup_orderProj_zero :
    ∀ W₀ ∈ Cell1B_BellGroup, ∀ X : B3, InQuantumShadowKernel c1bCounterOmegaMat c1bCounterT X →
      ∀ c : Qubit, partialTraceOrder (W₀ * (c1bCounterOmegaMat ⊗ₖ X) * W₀ᴴ) c = 0 := by
  rintro W₀ ⟨U1, U2, U3, U4, hPhi, hPsi, rfl⟩ X hKer c
  obtain ⟨hd, hH⟩ := (c1bCounter_exact_ker_iff X).mp hKer
  rcases hPhi with ⟨_, _, hUblk, ⟨s1, _, hU1_01⟩, hU2_01, ⟨π, d1, d2, _, _, _, hU1_off, hU2_off⟩⟩
  rcases hPsi with ⟨σ, d3, d4, _, _, hU3, hU4⟩
  let Pc : B3 := orderProj (B := Fin 3) c
  have hPc_apply (k : L3) : Pc k k = if k.1 = c then (1 : ℂ) else 0 := by
    simp [Pc, orderProj]
  have hMonOrderTr (A B : B3) (fA fB : L3 → ℂ)
      (hA : ∀ i j, A i j = if i = σ j then fA j else 0)
      (hB : ∀ i j, B i j = if i = σ j then fB j else 0) :
      (Pc * (A * X * Bᴴ)).trace = 0 := by
    have hCyc : (Pc * (A * X * Bᴴ)).trace = ((Bᴴ * Pc * A) * X).trace := by
      rw [← Matrix.mul_assoc Pc, Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
    rw [hCyc]
    apply trace_eq_zero_of_symm01_ker hd hH
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pc, orderProj, Matrix.diagonal_apply]
      refine (Finset.sum_eq_zero fun k _ => ?_).trans (Finset.sum_eq_zero fun k _ => ?_).symm
      · rw [Finset.sum_eq_single k]
        · rw [hB k (0, 0), hA k (0, 1)]
          by_cases h : k = σ (0, 0)
          · subst h; have hne : σ (0, 0) ≠ σ (0, 1) := fun e => by cases σ.injective e
            simp [hne]
          · simp [h]
        · intro k' _ hk'; simp [hk']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single k]
        · rw [hB k (0, 1), hA k (0, 0)]
          by_cases h : k = σ (0, 1)
          · subst h; have hne : σ (0, 1) ≠ σ (0, 0) := fun e => by cases σ.injective e
            simp [hne]
          · simp [h]
        · intro k' _ hk'; simp [hk']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro i j hij _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pc, orderProj, Matrix.diagonal_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [hB k i, hA k j]
        by_cases h : k = σ i
        · subst h; have hne : σ i ≠ σ j := fun e => hij (σ.injective e)
          simp [hne]
        · simp [h]
      · intro k' _ hk'; simp [hk']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hPhiOrderTr (A B : B3)
      (hAblk : ∀ i j, in01 i ≠ in01 j → A i j = 0)
      (hBblk : ∀ i j, in01 i ≠ in01 j → B i j = 0)
      (hA01 : (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → A i j = if i = j then s else 0) ∨
        (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → A i j = s * c1bR01 i j))
      (hB01 : (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → B i j = if i = j then s else 0) ∨
        (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → B i j = s * c1bR01 i j))
      (fA fB : L3 → ℂ)
      (hAoff : ∀ i j, in01 i = false → in01 j = false → A i j = if i = π j then fA j else 0)
      (hBoff : ∀ i j, in01 i = false → in01 j = false → B i j = if i = π j then fB j else 0) :
      (Pc * (A * X * Bᴴ)).trace = 0 := by
    have hCyc : (Pc * (A * X * Bᴴ)).trace = ((Bᴴ * Pc * A) * X).trace := by
      rw [← Matrix.mul_assoc Pc, Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
    rw [hCyc]
    apply trace_eq_zero_of_symm01_ker hd hH
    · have hEval (i j : L3) (hi : in01 i = true) (hj : in01 j = true) :
          (Bᴴ * Pc * A) i j =
            ∑ k : L3, if in01 k = true ∧ k.1 = c then star (B k i) * A k j else 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pc, orderProj, Matrix.diagonal_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · by_cases hk : in01 k = true
          · by_cases hkc : k.1 = c <;> simp [hk, hkc]
          · have hkf : in01 k = false := Bool.eq_false_iff.mpr hk
            simp [hk, hBblk k i (by simp [hkf, hi])]
        · intro k' _ hk'; simp [hk']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hEval (0, 0) (0, 1) rfl rfl, hEval (0, 1) (0, 0) rfl rfl]
      fin_cases c
      · rcases hA01 with ⟨sA, hAs⟩ | ⟨sA, hAr⟩ <;> rcases hB01 with ⟨sB, hBs⟩ | ⟨sB, hBr⟩
        · refine Finset.sum_congr rfl fun ⟨qk, bk⟩ _ => ?_
          fin_cases qk <;> fin_cases bk <;> simp [in01, hAs, hBs]
        · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
          simp [in01, hAs, hBr, c1bR01]
        · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
          simp [in01, hAr, hBs, c1bR01]
        · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
          simp [in01, hAr, hBr, c1bR01]; ring
      · refine (Finset.sum_eq_zero fun ⟨qk, bk⟩ _ => ?_).trans (Finset.sum_eq_zero fun ⟨qk, bk⟩ _ => ?_).symm
        · fin_cases qk <;> fin_cases bk <;> simp [in01]
        · fin_cases qk <;> fin_cases bk <;> simp [in01]
    · intro i j hij hnot
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Pc, orderProj, Matrix.diagonal_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · by_cases hi : in01 i = true
        · by_cases hj : in01 j = true
          · exfalso; apply hnot
            rcases i with ⟨qi, bi⟩; rcases j with ⟨qj, bj⟩
            fin_cases qi <;> fin_cases bi <;> fin_cases qj <;> fin_cases bj <;>
              simp [in01] at hi hj hij ⊢
          · have hjf : in01 j = false := Bool.eq_false_iff.mpr hj
            by_cases hk : in01 k = true
            · rw [hAblk k j (by simp [hk, hjf]), mul_zero]
            · rw [hBblk k i (by simp [Bool.eq_false_iff.mpr hk, hi]), star_zero, zero_mul, zero_mul]
        · have hif : in01 i = false := Bool.eq_false_iff.mpr hi
          by_cases hk : in01 k = false
          · by_cases hj : in01 j = false
            · rw [hBoff k i hk hif, hAoff k j hk hj]
              by_cases hki : k = π i
              · subst hki; have hne : π i ≠ π j := fun e => hij (π.injective e)
                simp [hne]
              · simp [hki]
            · rw [hAblk k j (by simp [hk, Bool.eq_true_of_not_eq_false hj]), mul_zero]
          · rw [hBblk k i (by simp [Bool.eq_true_of_not_eq_false hk, hif]), star_zero, zero_mul, zero_mul]
      · intro k' _ hk'; simp [hk']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hPTOKron (M : Matter) (Y : B3) : partialTraceOrder (M ⊗ₖ Y) c = (Pc * Y).trace • M := by
    ext p q
    have hTrPc : (Pc * Y).trace = ∑ b : Fin 3, Y (c, b) (c, b) := by
      simp only [Matrix.trace, Matrix.diag_apply, Pc, orderProj, Matrix.diagonal_mul,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Fin 3)]
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; exact Finset.sum_eq_zero fun b _ => by simp [hc']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hTrPc]
    simp only [partialTraceOrder, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hPTOAdd (A B : G3) : partialTraceOrder (A + B) c = partialTraceOrder A c + partialTraceOrder B c := by
    ext p q; simp [partialTraceOrder, Finset.sum_add_distrib]
  have hCross0 : ∀ j k : Fin 4,
      ((j = 0 ∨ j = 1) ∧ (k = 2 ∨ k = 3)) ∨ ((j = 2 ∨ j = 3) ∧ (k = 0 ∨ k = 1)) →
      bellProj j * c1bCounterOmegaMat * bellProj k = 0 := by
    intro j k hjk
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases j <;> fin_cases k <;> simp at hjk <;>
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [bellProj, bellVec, c1bCounterOmegaMat, c1bSigma, c1bTau, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]
  rw [bellBlockGate_conjTranspose]
  simp only [bellBlockGate, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hPTOAdd,
    hPTOKron, hCross0 0 2 (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩), hCross0 0 3 (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩),
    hCross0 1 2 (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩), hCross0 1 3 (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩),
    hCross0 2 0 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩), hCross0 2 1 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩),
    hCross0 3 0 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩), hCross0 3 1 (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩),
    smul_zero, add_zero, zero_add]
  have hU1_01' : (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → U1 i j = if i = j then s else 0) ∨
      (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → U1 i j = s * c1bR01 i j) :=
    Or.inl ⟨s1, hU1_01⟩
  have hU2_01' : (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → U2 i j = if i = j then s else 0) ∨
      (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → U2 i j = s * c1bR01 i j) := by
    rcases hU2_01 with ⟨s2, _, h⟩ | ⟨s2, _, h⟩
    · exact Or.inl ⟨s2, h⟩
    · exact Or.inr ⟨s2, h⟩
  rw [hPhiOrderTr U1 U1 (fun i j h => (hUblk i j h).1) (fun i j h => (hUblk i j h).1) hU1_01' hU1_01' d1 d1 hU1_off hU1_off,
      hPhiOrderTr U1 U2 (fun i j h => (hUblk i j h).1) (fun i j h => (hUblk i j h).2) hU1_01' hU2_01' d1 d2 hU1_off hU2_off,
      hPhiOrderTr U2 U1 (fun i j h => (hUblk i j h).2) (fun i j h => (hUblk i j h).1) hU2_01' hU1_01' d2 d1 hU2_off hU1_off,
      hPhiOrderTr U2 U2 (fun i j h => (hUblk i j h).2) (fun i j h => (hUblk i j h).2) hU2_01' hU2_01' d2 d2 hU2_off hU2_off,
      hMonOrderTr U3 U3 d3 d3 hU3 hU3, hMonOrderTr U3 U4 d3 d4 hU3 hU4,
      hMonOrderTr U4 U3 d4 d3 hU4 hU3, hMonOrderTr U4 U4 d4 d4 hU4 hU4]
  simp

/-- Concrete `QuantumContext (Fin 3)` for the `FS13` abstract-`⟨T, D⟩` countermodel STRICTLY INSIDE
frozen cell `R1_1B_C1_CLOCK_NONFLIP_V2`! -/
def c1bNFContext : QuantumContext (Fin 3) where
  ω := c1bCounterOmega
  hSep := c1bCounterContext.hSep
  LA := c1bLA
  LB := c1bNFLB
  hLA_unit := c1bCounterContext.hLA_unit
  hLB_unit := fun c => by
    fin_cases c
    · exact c1bCounterContext.hLB_unit 0
    · exact ⟨c1bNFLB1_unit_herm.1, c1bNFLB1_unit_herm.2.1⟩
  hLA_sim := c1bCounterContext.hLA_sim
  hLB_sim := c1bNFLB_sim
  hTO_not_prop := by
    refine ⟨c1bCounterContext.hTO_not_prop.1, fun μ h => ?_⟩
    have h01 := congrFun (congrFun h 0) 1
    simp [c1bNFLB, c1bNFLB1, pauliZ, pauliX] at h01
    have h00 := congrFun (congrFun h 0) 0
    simp [c1bNFLB, c1bNFLB1, pauliZ, pauliX, h01] at h00
  hTO_not_same_ray_A := c1bCounterContext.hTO_not_same_ray_A
  hTO_not_same_ray_B := by
    intro σ v hσ hDecomp hSame
    have hAbsEq (i : Qubit) : Complex.normSq (v i 0) = Complex.normSq (v i 1) := by
      obtain ⟨μ, hμ⟩ := hSame i
      have h0 := congrFun hμ 0
      have h1 := congrFun hμ 1
      simp only [c1bNFLB, c1bNFLB1, pauliZ, pauliX, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, ↓reduceIte,
        one_ne_zero, Fin.isValue] at h0 h1
      -- `v i 0 = μ * ((7/25)*v i 0 + (24/25)*v i 1)` and `-v i 1 = μ * ((24/25)*v i 0 - (7/25)*v i 1)`.
      -- Eliminate `μ`: `v i 0 * ((24/25) v i 0 - (7/25) v i 1) = -v i 1 * ((7/25) v i 0 + (24/25) v i 1)`
      -- ⇒ `(24/25) * (v i 0 ^ 2 + v i 1 ^ 2) = 0`!
      have hElim : (24 / 25 : ℂ) * (v i 0 * v i 0 + v i 1 * v i 1) = 0 := by
        by_cases hμ0 : μ = 0
        · rw [hμ0] at h0 h1
          have hv0 : v i 0 = 0 := by linear_combination h0
          have hv1 : v i 1 = 0 := by linear_combination -h1
          simp [hv0, hv1]
        · apply mul_left_cancel₀ hμ0
          linear_combination -(v i 0) * h1 - (v i 1) * h0
      have hSumSq : v i 0 * v i 0 = -(v i 1 * v i 1) := by
        have hS : v i 0 * v i 0 + v i 1 * v i 1 = 0 := (mul_eq_zero.mp hElim).resolve_left (by norm_num)
        exact eq_neg_of_add_eq_zero_left hS
      have hNS := congrArg Complex.normSq hSumSq
      rw [Complex.normSq_neg, map_mul, map_mul] at hNS
      nlinarith [Complex.normSq_nonneg (v i 0), Complex.normSq_nonneg (v i 1)]
    have h00 := congrFun (congrFun hDecomp (0, 0)) (0, 0)
    have h01 := congrFun (congrFun hDecomp (0, 1)) (0, 1)
    simp only [c1bCounterOmega, c1bCounterOmegaMat, c1bSigma, c1bTau, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply] at h00 h01
    have hEqSum :
        (∑ i : Qubit, σ i 0 0 * (v i 0 * star (v i 0))) =
          ∑ i : Qubit, σ i 0 0 * (v i 1 * star (v i 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hN : v i 0 * star (v i 0) = v i 1 * star (v i 1) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj, hAbsEq i]
      rw [hN]
    rw [← h00, ← h01] at hEqSum
    norm_num at hEqSum
  G := Cell1B_NFGroup
  hG_unit := by
    rintro W ⟨W₀, hW₀, rfl⟩
    have hU₀ := c1bCounterContext.hG_unit W₀ hW₀
    constructor
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc c1bNFCᴴ c1bNFC, c1bNFC_unit.1, Matrix.one_mul,
        ← Matrix.mul_assoc W₀ᴴ W₀, hU₀.1, Matrix.one_mul, c1bNFC_unit.2]
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc c1bNFCᴴ c1bNFC, c1bNFC_unit.1, Matrix.one_mul,
        ← Matrix.mul_assoc W₀ W₀ᴴ, hU₀.2, Matrix.one_mul, c1bNFC_unit.2]
  hG_one := ⟨1, c1bCounterContext.hG_one, by rw [Matrix.mul_one, c1bNFC_unit.2]⟩
  hG_mul := by
    rintro W₁ ⟨A, hA, rfl⟩ W₂ ⟨B, hB, rfl⟩
    refine ⟨A * B, c1bCounterContext.hG_mul A hA B hB, ?_⟩
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc c1bNFCᴴ c1bNFC, c1bNFC_unit.1, Matrix.one_mul]
  hG_adj := by
    rintro W ⟨A, hA, rfl⟩
    refine ⟨Aᴴ, c1bCounterContext.hG_adj A hA, ?_⟩
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  hD_mem := ⟨sharedTemporalOp (B := Fin 3) c1bLA c1bLB, c1bCounterContext.hD_mem, c1bNFC_conj_D.symm⟩
  T := c1bNFT
  hT_mem := ⟨c1bCounterT, c1bCounterContext.hT_mem, rfl⟩
  hAnn := by
    rintro W ⟨W₀, hW₀, rfl⟩ X hKer
    have hKer0 : InQuantumShadowKernel c1bCounterOmegaMat c1bCounterT X := by
      refine ⟨fun k => ?_, hKer.2⟩
      have h1 := hKer.1 k
      change (compressedEffect c1bCounterOmegaMat (c1bNFC * c1bCounterT * c1bNFCᴴ) k * X).trace = 0 at h1
      rwa [c1bNFC_compressedEffect_eq] at h1
    have hConj : (c1bNFC * W₀ * c1bNFCᴴ) * (c1bCounterOmegaMat ⊗ₖ X) * (c1bNFC * W₀ * c1bNFCᴴ)ᴴ =
        c1bNFC * (W₀ * (c1bCounterOmegaMat ⊗ₖ X) * W₀ᴴ) * c1bNFCᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have hMid : c1bNFCᴴ * ((c1bCounterOmegaMat ⊗ₖ X) * (c1bNFC * (W₀ᴴ * c1bNFCᴴ))) =
          (c1bNFCᴴ * (c1bCounterOmegaMat ⊗ₖ X) * c1bNFC) * (W₀ᴴ * c1bNFCᴴ) := by simp only [Matrix.mul_assoc]
      rw [hMid, c1bNFC_fix_omega_kron_inv]
    refine ⟨?_, fun k => ?_⟩
    · change partialTraceRight ((c1bNFC * W₀ * c1bNFCᴴ) * (c1bCounterOmegaMat ⊗ₖ X) *
        (c1bNFC * W₀ * c1bNFCᴴ)ᴴ) = 0
      rw [hConj, partialTraceRight_c1bNFC_conj,
        cell1B_bellGroup_orderProj_zero W₀ hW₀ X hKer0 0,
        cell1B_bellGroup_orderProj_zero W₀ hW₀ X hKer0 1]
      simp
    · change (compressedEffect c1bCounterOmegaMat (c1bNFC * W₀ * c1bNFCᴴ) k * X).trace = 0
      rw [c1bNFC_compressedEffect_eq]
      exact (c1bCounterContext.hAnn W₀ hW₀ X hKer0).2 k

/-- `c1bNFContext` lies STRICTLY INSIDE frozen cell `R1_1B_C1_CLOCK_NONFLIP_V2`! -/
private lemma c1bNFContext_in_clockNonFlip :
    R1_1BCell_ClockNonFlip_V2 c1bNFContext c1bSigma c1bTau := by
  have hSigPSD : c1bSigma.PosSemidef := c1bSigmaDensity.positive
  have hTauPSD : c1bTau.PosSemidef := c1bTauDensity.positive
  rw [(r1_1b_clock_nonflip_iff_trace c1bNFContext c1bSigma c1bTau hSigPSD hTauPSD rfl).1]
  right
  have hTr : (relClockB1B c1bNFContext * c1bTau).trace = (7 / 25 : ℂ) := by
    simp [relClockB1B, c1bNFContext, c1bNFLB, c1bNFLB1, pauliZ, pauliX, c1bTau,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, map_div₀, map_ofNat]
    norm_num
  rw [hTr]; norm_num

private lemma c1bNF_ker_iff (X : B3) :
    InQuantumShadowKernel c1bNFContext.ω.matrix c1bNFContext.T X ↔
      (∀ i, X i i = 0) ∧ (c1bCounterH * X).trace = 0 := by
  have hEq : InQuantumShadowKernel c1bNFContext.ω.matrix c1bNFContext.T X ↔
      InQuantumShadowKernel c1bCounterOmegaMat c1bCounterT X := by
    change (∀ k, (compressedEffect c1bCounterOmegaMat (c1bNFC * c1bCounterT * c1bNFCᴴ) k * X).trace = 0) ∧ _ ↔ _
    simp_rw [c1bNFC_compressedEffect_eq]
    exact Iff.rfl
  exact hEq.trans (c1bCounter_exact_ker_iff X)

private lemma c1bNF_reached_comparison :
    reachedOrderReflection c1bNFContext * (c1bNFContext.ω.matrix ⊗ₖ (1 : B3)) =
      ((1 : Matter) * c1bNFContext.ω.matrix) ⊗ₖ Matrix.diagonal c1bCounterF := by
  have hZeq : outputOrderSign (M := L3) Prod.fst =
      (1 : Matter) ⊗ₖ Matrix.diagonal (fun x : L3 => if x.1 = 0 then (1 : ℂ) else -1) := by
    ext ⟨p1, r1⟩ ⟨p2, r2⟩
    by_cases hp : p1 = p2 <;> by_cases hr : r1 = r2 <;>
      simp [outputOrderSign, Matrix.kroneckerMap_apply, hp, hr]
  have hRefl : reachedOrderReflection c1bNFContext =
      c1bNFC * reachedOrderReflection c1bCounterContext * c1bNFCᴴ := by
    change (c1bNFC * c1bCounterT * c1bNFCᴴ)ᴴ * outputOrderSign (M := L3) Prod.fst *
        (c1bNFC * c1bCounterT * c1bNFCᴴ) =
      c1bNFC * (c1bCounterTᴴ * outputOrderSign (M := L3) Prod.fst * c1bCounterT) * c1bNFCᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hMid : c1bNFCᴴ * (outputOrderSign (M := L3) Prod.fst * (c1bNFC * (c1bCounterT * c1bNFCᴴ))) =
        (c1bNFCᴴ * outputOrderSign (M := L3) Prod.fst * c1bNFC) * (c1bCounterT * c1bNFCᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [hMid, hZeq, c1bNFC_comm_bus_diag, ← hZeq]
  rw [hRefl]
  have hFixInv : c1bNFCᴴ * (c1bCounterOmegaMat ⊗ₖ (1 : B3)) =
      (c1bCounterOmegaMat ⊗ₖ (1 : B3)) * c1bNFCᴴ := by
    have h1 := congrArg (fun M => c1bNFCᴴ * M) (c1bNFC_fix_omega_kron (1 : B3))
    dsimp only at h1; simp only [Matrix.mul_assoc] at h1
    rw [← Matrix.mul_assoc c1bNFCᴴ c1bNFC, c1bNFC_unit.1, Matrix.one_mul] at h1
    exact h1.symm
  change c1bNFC * reachedOrderReflection c1bCounterContext * c1bNFCᴴ * (c1bCounterOmegaMat ⊗ₖ (1 : B3)) =
    ((1 : Matter) * c1bCounterOmegaMat) ⊗ₖ Matrix.diagonal c1bCounterF
  rw [Matrix.mul_assoc (c1bNFC * reachedOrderReflection c1bCounterContext), hFixInv,
    ← Matrix.mul_assoc (c1bNFC * reachedOrderReflection c1bCounterContext),
    Matrix.mul_assoc c1bNFC, c1bCounter_reached_comparison, Matrix.one_mul,
    c1bNFC_fix_omega_kron]

/-- For EVERY bus matrix `X` supported on the `f = +1` or `f = -1` sector (in fact, for EVERY
`X` equal to `Matrix.single i i 1`, `c1bRho01.matrix`, or `c1bCounterH`), `terminalMatter` of
`c1bNFContext` is IDENTICAL to `terminalMatter` of `#224`'s `c1bCounterContext`! -/
private lemma c1bNF_terminalMatter_eq_of_uCtrl_fix (X : B3)
    (hFix1 : c1bNFUctrl * partialTraceOrder (c1bCounterT * (c1bCounterOmegaMat ⊗ₖ X) * c1bCounterTᴴ) 1 *
        c1bNFUctrlᴴ =
      partialTraceOrder (c1bCounterT * (c1bCounterOmegaMat ⊗ₖ X) * c1bCounterTᴴ) 1) :
    terminalMatter c1bNFContext X = terminalMatter c1bCounterContext X := by
  change partialTraceRight ((c1bNFC * c1bCounterT * c1bNFCᴴ) * (c1bCounterOmegaMat ⊗ₖ X) *
      (c1bNFC * c1bCounterT * c1bNFCᴴ)ᴴ) =
    partialTraceRight (c1bCounterT * (c1bCounterOmegaMat ⊗ₖ X) * c1bCounterTᴴ)
  have hConj : (c1bNFC * c1bCounterT * c1bNFCᴴ) * (c1bCounterOmegaMat ⊗ₖ X) *
      (c1bNFC * c1bCounterT * c1bNFCᴴ)ᴴ =
      c1bNFC * (c1bCounterT * (c1bCounterOmegaMat ⊗ₖ X) * c1bCounterTᴴ) * c1bNFCᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hMid : c1bNFCᴴ * ((c1bCounterOmegaMat ⊗ₖ X) * (c1bNFC * (c1bCounterTᴴ * c1bNFCᴴ))) =
        (c1bNFCᴴ * (c1bCounterOmegaMat ⊗ₖ X) * c1bNFC) * (c1bCounterTᴴ * c1bNFCᴴ) := by simp only [Matrix.mul_assoc]
    rw [hMid, c1bNFC_fix_omega_kron_inv]
  rw [hConj, partialTraceRight_c1bNFC_conj, hFix1]
  ext p q
  simp [partialTraceRight, partialTraceOrder, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Fin 3), Fin.sum_univ_two]

private lemma c1bCounterT_order1_supported_in01_zero (X : B3)
    (hSupp : ∀ i j, X i j ≠ 0 → in01 i = true ∧ in01 j = true) :
    partialTraceOrder (c1bCounterT * (c1bCounterOmegaMat ⊗ₖ X) * c1bCounterTᴴ) 1 = 0 := by
  -- For `X` supported on `{(0,0), (0,1)}`, `c1bSwap25`, `c1bUbm`, and `c1bUpsi` map `{(0,0), (0,1)}`
  -- strictly into order `0` (`{(0,0), (0,1), (0,2)}`)!
  ext p q
  simp only [partialTraceOrder, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := L3)]
  refine Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun x2 _ => ?_
  by_cases hx2 : in01 x2 = true
  · have hT0 : c1bCounterT (q, (1, b)) (x1, x2) = 0 := by
      rcases q with ⟨qa, qb⟩; rcases x1 with ⟨xa, xb⟩; rcases x2 with ⟨xq, xb'⟩
      fin_cases b <;> fin_cases xq <;> fin_cases xb' <;>
        (try simp [in01] at hx2) <;>
        fin_cases qa <;> fin_cases qb <;> fin_cases xa <;> fin_cases xb <;>
        simp [c1bCounterT, bellBlockGate, bellProj, bellVec, c1bSwap25, c1bUbm, c1bUpsi,
          permMat, swap25Equiv, psiCycleEquiv, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]
    rw [hT0, star_zero, mul_zero]
  · have hIn0 : ∑ y : Whole L3,
        c1bCounterT (p, (1, b)) y * (c1bCounterOmegaMat ⊗ₖ X) y (x1, x2) = 0 := by
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := L3)]
      exact Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun y2 _ => by
        by_cases hX : X y2 x2 = 0
        · simp [Matrix.kroneckerMap_apply, hX]
        · exact (hx2 (hSupp y2 x2 hX).2).elim
    rw [hIn0, zero_mul]

private lemma c1bNF_terminalMatter_diag (i : L3) :
    terminalMatter c1bNFContext (Matrix.single i i (1 : ℂ)) =
      terminalMatter c1bCounterContext (Matrix.single i i (1 : ℂ)) := by
  apply c1bNF_terminalMatter_eq_of_uCtrl_fix
  rcases i with ⟨qi, bi⟩
  have hOrder1_eq :
      partialTraceOrder (c1bCounterT * (c1bCounterOmegaMat ⊗ₖ Matrix.single (qi, bi) (qi, bi) (1 : ℂ)) *
        c1bCounterTᴴ) 1 =
      if (qi, bi) = (0, 2) ∨ (qi, bi) = (1, 0) ∨ (qi, bi) = (1, 1) then c1bCounterOmegaMat else 0 := by
    have hPTOKron (M : Matter) (Y : B3) :
        partialTraceOrder (M ⊗ₖ Y) 1 = (∑ b : Fin 3, Y (1, b) (1, b)) • M := by
      ext p q
      simp only [partialTraceOrder, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hPTOAdd (A B : G3) : partialTraceOrder (A + B) 1 = partialTraceOrder A 1 + partialTraceOrder B 1 := by
      ext p q; simp [partialTraceOrder, Finset.sum_add_distrib]
    have hCross0 : ∀ j k : Fin 4,
        ((j = 0 ∨ j = 1) ∧ (k = 2 ∨ k = 3)) ∨ ((j = 2 ∨ j = 3) ∧ (k = 0 ∨ k = 1)) →
        bellProj j * c1bCounterOmegaMat * bellProj k = 0 := by
      intro j k hjk; ext ⟨a1, b1⟩ ⟨a2, b2⟩
      fin_cases j <;> fin_cases k <;> simp at hjk <;>
        fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [bellProj, bellVec, c1bCounterOmegaMat, c1bSigma, c1bTau, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]
    have hBellSum :
        bellProj 0 * c1bCounterOmegaMat * bellProj 0 + bellProj 0 * c1bCounterOmegaMat * bellProj 1 +
        bellProj 1 * c1bCounterOmegaMat * bellProj 0 + bellProj 1 * c1bCounterOmegaMat * bellProj 1 +
        bellProj 2 * c1bCounterOmegaMat * bellProj 2 + bellProj 2 * c1bCounterOmegaMat * bellProj 3 +
        bellProj 3 * c1bCounterOmegaMat * bellProj 2 + bellProj 3 * c1bCounterOmegaMat * bellProj 3 =
        c1bCounterOmegaMat := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [bellProj, bellVec, c1bCounterOmegaMat, c1bSigma, c1bTau, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply] <;>
        norm_num
    rw [c1bCounterT, bellBlockGate_conjTranspose]
    simp only [bellBlockGate, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hPTOAdd,
      hPTOKron, hCross0 0 2 (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩), hCross0 0 3 (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩),
      hCross0 1 2 (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩), hCross0 1 3 (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩),
      hCross0 2 0 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩), hCross0 2 1 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩),
      hCross0 3 0 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩), hCross0 3 1 (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩),
      smul_zero, add_zero, zero_add]
    have hScal (A B : B3) : (∑ b : Fin 3, (A * Matrix.single (qi, bi) (qi, bi) (1 : ℂ) * Bᴴ) (1, b) (1, b)) =
        ∑ b : Fin 3, A (1, b) (qi, bi) * star (B (1, b) (qi, bi)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single (qi, bi)]
      · rw [Finset.sum_eq_single (qi, bi)]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hx
        have h0 : (∑ y : L3, A (1, b) y * (if (qi, bi) = y ∧ (qi, bi) = x then (1 : ℂ) else 0)) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
        rw [h0, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hScal]
    fin_cases qi <;> fin_cases bi <;>
      simp [c1bSwap25, c1bUbm, c1bUpsi, permMat, swap25Equiv, psiCycleEquiv, one_smul] <;>
      (conv_rhs => rw [← hBellSum]) <;> abel
  rw [hOrder1_eq]
  split_ifs
  · rw [c1bNFUctrl_fix_omega.1, c1bNFUctrl_fix_omega.2]
  · simp

private lemma c1bNF_terminalMatter_rho01 :
    terminalMatter c1bNFContext c1bRho01.matrix = terminalMatter c1bCounterContext c1bRho01.matrix := by
  apply c1bNF_terminalMatter_eq_of_uCtrl_fix
  have h0 : partialTraceOrder (c1bCounterT * (c1bCounterOmegaMat ⊗ₖ c1bRho01.matrix) * c1bCounterTᴴ) 1 = 0 := by
    apply c1bCounterT_order1_supported_in01_zero
    intro ⟨q1, b1⟩ ⟨q2, b2⟩ hne
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1bRho01, c1bRho01Vec, Matrix.vecMulVec_apply, in01] at hne ⊢
  rw [h0]; simp

private lemma c1bNF_terminalMatter_H :
    terminalMatter c1bNFContext c1bCounterH = terminalMatter c1bCounterContext c1bCounterH := by
  apply c1bNF_terminalMatter_eq_of_uCtrl_fix
  have h0 : partialTraceOrder (c1bCounterT * (c1bCounterOmegaMat ⊗ₖ c1bCounterH) * c1bCounterTᴴ) 1 = 0 := by
    apply c1bCounterT_order1_supported_in01_zero
    intro ⟨q1, b1⟩ ⟨q2, b2⟩ hne
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1bCounterH, matUnit, in01] at hne ⊢
  rw [h0]; simp

private lemma c1bNF_in_cell1_quadrant : CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE c1bNFContext c1bCounterH := by
  refine ⟨fun i => ?_, fun hZero => ?_⟩
  · have hEq : terminalPT c1bNFContext (Matrix.single i i (1 : ℂ)) =
        terminalPT c1bCounterContext (Matrix.single i i (1 : ℂ)) := by
      simp [terminalPT, c1bNF_terminalMatter_diag]
    rw [hEq]
    exact c1bCounter_in_cell1.1 i
  · apply c1bCounter_terminalMatterH_ne_zero
    have hHOff : ∀ i j : L3, c1bCounterF i ≠ c1bCounterF j → c1bCounterH i j = 0 := by
      intro ⟨q1, b1⟩ ⟨q2, b2⟩ hne
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [c1bCounterF, c1bCounterH, matUnit] at hne ⊢
    have hEmbEq : embedSectorPhase c1bCounterH c1bCounterF (1 : ℂ) = c1bCounterH := by
      ext ⟨q1, b1⟩ ⟨q2, b2⟩
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [embedSectorPhase, c1bCounterF, c1bCounterH, matUnit]
    have hSecNe : sectorH c1bCounterH c1bCounterF (1 : ℂ) ≠ 0 := by
      intro h0
      have h01 := congrFun (congrFun h0 ⟨(0, 0), by simp [c1bCounterF]⟩) ⟨(0, 1), by simp [c1bCounterF]⟩
      simp [sectorH, c1bCounterH, matUnit] at h01
    have hPT0 := hZero c1bCounterF (1 : Matter)
      (fun x => by simp only [c1bCounterF]; split_ifs <;> simp)
      Matrix.isHermitian_one (by simp) (Commute.one_left _) c1bNF_reached_comparison hHOff
      1 (Or.inl rfl) hSecNe
    rw [hEmbEq] at hPT0
    have hPT_c : terminalPT c1bCounterContext c1bCounterH = 0 := by
      simpa [terminalPT, c1bNF_terminalMatter_H] using hPT0
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simpa [terminalPT, Classification.partialTranspose] using congrFun (congrFun hPT_c (a1, b2)) (a2, b1)

/-- **Theorem 4 (`r1_1b_nf_abstract_TD_counter` — `FS13` Information Obstruction Inside Cell 1):**
There exists an explicit pure-`ℚ(i)` `QuantumContext (Fin 3)` (`c1bNFContext`) STRICTLY INSIDE
frozen cell `R1_1B_C1_CLOCK_NONFLIP_V2` (`σ.det = 0 ∧ τ.det ≠ 0`, `R1_1BCell_ClockNonFlip_V2 ctx σ τ`),
satisfying 100% of every abstract `⟨T, D⟩` hypothesis of `r1_1b_clock_flip_2cell_partition` Cell `hC1`,
yet admitting a valid bus density `ρ` whose terminal output violates shifted-PPT at `11/1000` with
exact rational negativity `4/57 > 11/1000`! -/
theorem nf_abstract_TD_counter :
    ∃ (ctx : QuantumContext (Fin 3)) (σ τ : QMat) (f : L3 → ℂ) (H : B3) (ρ : Density L3),
      σ.PosSemidef ∧ τ.PosSemidef ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
      σ.det = 0 ∧ τ.det ≠ 0 ∧
      R1_1BCell_ClockNonFlip_V2 ctx σ τ ∧
      ¬ IsAliceEigenControlledT σ ctx.T ∧
      ¬ IsBobEigenControlledT τ ctx.T ∧
      ¬ IsUnitaryDressedT1B ctx ∧
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b : Fin 3, f (0, b) = -f (1, b)) ∧
      (1 : Matter).IsHermitian ∧ Commute (1 : Matter) ctx.ω.matrix ∧
      (1 : Matter) * 1 * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : B3)) =
        ((1 : Matter) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H ∧
      ¬ (terminalPT ctx ρ.matrix + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef ∧
      ¬ (terminalPT ctx ρ.matrix).PosSemidef ∧
      SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix) = 4 / 57 ∧
      ConcreteSemantics.thresholdCompatible .pos
        (SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix)) (1 / 100) (1 / 1000) := by
  have hSigPSD : c1bSigma.PosSemidef := c1bSigmaDensity.positive
  have hTauPSD : c1bTau.PosSemidef := c1bTauDensity.positive
  have hPTeq : terminalPT c1bNFContext c1bRho01.matrix = terminalPT c1bCounterContext c1bRho01.matrix := by
    simp [terminalPT, c1bNF_terminalMatter_rho01]
  have hNotPT : ¬ (terminalPT c1bNFContext c1bRho01.matrix).PosSemidef := by
    rw [hPTeq, c1bCounter_terminalPT_rho01_eq]; exact c1bPT01_not_psd
  have hNotShift : ¬ (terminalPT c1bNFContext c1bRho01.matrix + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
    rw [hPTeq, c1bCounter_terminalPT_rho01_eq]; exact c1bPT01_not_shifted_psd
  have hNeg : SixBirdsQGGR.negativity (terminalPT c1bNFContext c1bRho01.matrix) = 4 / 57 := by
    rw [hPTeq, c1bCounter_terminalPT_rho01_eq]; exact c1bPT01_negativity
  have hNotAlice : ¬ IsAliceEigenControlledT c1bSigma c1bNFContext.T := fun hA =>
    hNotPT (terminalPT_posSemidef_of_aliceEigenControlled c1bNFContext c1bSigma c1bTau
      hSigPSD hTauPSD rfl hA c1bRho01.matrix c1bRho01.positive)
  have hNotBob : ¬ IsBobEigenControlledT c1bTau c1bNFContext.T := fun hB =>
    hNotPT (terminalPT_posSemidef_of_bobEigenControlled c1bNFContext c1bSigma c1bTau
      hSigPSD hTauPSD rfl hB c1bRho01.matrix c1bRho01.positive)
  have hNotDressed : ¬ IsUnitaryDressedT1B c1bNFContext := by
    rintro ⟨V, U, _, ⟨hUu, _⟩, hT⟩
    apply c1bCounter_terminalMatterH_ne_zero
    rw [← c1bNF_terminalMatter_H]
    unfold terminalMatter
    rw [hT, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hPtr : partialTraceRight ((V * c1bNFContext.ω.matrix * Vᴴ) ⊗ₖ (U * c1bCounterH * Uᴴ)) =
        (U * c1bCounterH * Uᴴ).trace • (V * c1bNFContext.ω.matrix * Vᴴ) := by
      ext p q
      simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hPtr, Matrix.trace_mul_cycle, hUu, Matrix.one_mul]
    have hTrH : c1bCounterH.trace = 0 := by
      simp [c1bCounterH, matUnit, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
    rw [hTrH, zero_smul]
  refine ⟨c1bNFContext, c1bSigma, c1bTau, c1bCounterF, c1bCounterH, c1bRho01,
    hSigPSD, hTauPSD, rfl, ?_, ?_, c1bNFContext_in_clockNonFlip,
    hNotAlice, hNotBob, hNotDressed,
    fun x => by simp only [c1bCounterF]; split_ifs <;> simp,
    fun b => by fin_cases b <;> simp [c1bCounterF],
    Matrix.isHermitian_one, Commute.one_left _, by simp, c1bNF_reached_comparison,
    ?_, ?_, ?_, c1bNF_ker_iff, c1bNF_in_cell1_quadrant, hNotShift, hNotPT, hNeg, ?_⟩
  · simp [c1bSigma, Matrix.det_fin_two]
  · simp [c1bTau, Matrix.det_fin_two]
  · rw [Matrix.IsHermitian]; ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1bCounterH, matUnit, Matrix.conjTranspose_apply]
  · intro ⟨q, b⟩; fin_cases q <;> fin_cases b <;> simp [c1bCounterH, matUnit]
  · intro h0; have h01 := congrFun (congrFun h0 (0, 0)) (0, 1); simp [c1bCounterH, matUnit] at h01
  · rw [hNeg]; simp [ConcreteSemantics.thresholdCompatible]; norm_num

/-- **Theorem 5 (`r1_1b_nf_abstract_TD_mirror`):**
Symmetric mixed–pure orientation mirror (`σ.det ≠ 0 ∧ τ.det = 0`) of `nf_abstract_TD_counter`
strictly inside frozen cell `R1_1B_C1_CLOCK_NONFLIP_V2`. -/
theorem nf_abstract_TD_mirror :
    ∃ (ctx : QuantumContext (Fin 3)) (σ τ : QMat) (f : L3 → ℂ) (H : B3) (ρ : Density L3),
      σ.PosSemidef ∧ τ.PosSemidef ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
      σ.det ≠ 0 ∧ τ.det = 0 ∧
      R1_1BCell_ClockNonFlip_V2 ctx σ τ ∧
      ¬ IsAliceEigenControlledT σ ctx.T ∧
      ¬ IsBobEigenControlledT τ ctx.T ∧
      ¬ IsUnitaryDressedT1B ctx ∧
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b : Fin 3, f (0, b) = -f (1, b)) ∧
      (1 : Matter).IsHermitian ∧ Commute (1 : Matter) ctx.ω.matrix ∧
      (1 : Matter) * 1 * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : B3)) =
        ((1 : Matter) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H ∧
      ¬ (terminalPT ctx ρ.matrix + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef ∧
      ¬ (terminalPT ctx ρ.matrix).PosSemidef ∧
      SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix) = 4 / 57 ∧
      ConcreteSemantics.thresholdCompatible .pos
        (SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix)) (1 / 100) (1 / 1000) := by
  obtain ⟨ctx, σ, τ, f, H, ρ, hσ, hτ, hω, hσ0, hτNe, hNF, _, _, _, hf, hfOpp,
    _, _, _, hCmp, hH, hd, hn, hk, hC1, hNotShift, hNotPT, hNeg, hThresh⟩ :=
    nf_abstract_TD_counter
  have hSwapTM (X : B3) : terminalMatter ctx.swap X = swapPathMatrix (terminalMatter ctx X) := by
    change partialTraceRight (swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) *
      (swapWholeMatrix ctx.T)ᴴ) = swapPathMatrix (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ))
    have h1 : swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix ctx.T)ᴴ =
        swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) := by
      rw [swapWholeMatrix_kronecker, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul,
        ← swapWholeMatrix_mul]
    rw [h1]; rfl
  have hSwapPT (X : B3) :
      terminalPT ctx.swap X = (swapPathMatrix (terminalPT ctx X))ᵀ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [terminalPT, Classification.partialTranspose, hSwapTM, swapPathMatrix, Matrix.transpose_apply]
  have hSwapShiftPSD (X : B3) (η : ℝ) :
      (terminalPT ctx.swap X + ((η : ℝ) : ℂ) • (1 : Matter)).PosSemidef ↔
      (terminalPT ctx X + ((η : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
    have hEq : terminalPT ctx.swap X + ((η : ℝ) : ℂ) • (1 : Matter) =
        (swapPathMatrix (terminalPT ctx X + ((η : ℝ) : ℂ) • (1 : Matter)))ᵀ := by
      rw [hSwapPT]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
        simp [swapPathMatrix, Matrix.transpose_apply, ha, hb, Ne.symm]
    rw [hEq, Matrix.posSemidef_transpose_iff]
    constructor
    · intro h
      have hSub := h.submatrix (Equiv.prodComm Qubit Qubit)
      have hId : (swapPathMatrix (terminalPT ctx X + ((η : ℝ) : ℂ) • (1 : Matter))).submatrix
          (Equiv.prodComm Qubit Qubit) (Equiv.prodComm Qubit Qubit) =
          terminalPT ctx X + ((η : ℝ) : ℂ) • (1 : Matter) := by ext ⟨a1, b1⟩ ⟨a2, b2⟩; rfl
      rwa [hId] at hSub
    · intro h; exact h.submatrix (Equiv.prodComm Qubit Qubit)
  have hSwapNeg : SixBirdsQGGR.negativity (terminalPT ctx.swap ρ.matrix) =
      SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix) := by
    have hEq : terminalPT ctx.swap ρ.matrix = (swapPathMatrix (terminalPT ctx ρ.matrix))ᵀ := hSwapPT ρ.matrix
    have hCharEq : (terminalPT ctx.swap ρ.matrix).charpoly = (terminalPT ctx ρ.matrix).charpoly := by
      rw [hEq, Matrix.charpoly_transpose]
      let P : Matter := Equiv.Perm.permMatrix ℂ (Equiv.prodComm Qubit Qubit)
      have hP2 : P * P = 1 := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
          simp [P, Equiv.Perm.permMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hPinv : P⁻¹ = P := Matrix.inv_eq_right_inv hP2
      have hSwP : swapPathMatrix (terminalPT ctx ρ.matrix) = P * terminalPT ctx ρ.matrix * P⁻¹ := by
        rw [hPinv]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
          simp [P, swapPathMatrix, Equiv.Perm.permMatrix, Matrix.mul_apply,
            Fintype.sum_prod_type, Fin.sum_univ_two]
      rw [hSwP, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPinv, hP2, Matrix.one_mul]
    have hHerm1 : (terminalPT ctx ρ.matrix).IsHermitian := by
      rw [Matrix.IsHermitian]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
      have hM := (partialTraceRight_posSemidef ((ctx.ω.positive.kronecker ρ.positive).mul_mul_conjTranspose_same ctx.T)).isHermitian
      simpa [terminalPT, terminalMatter, Classification.partialTranspose, Matrix.conjTranspose_apply] using
        congrFun (congrFun hM.eq (a1, b2)) (a2, b1)
    have hHerm2 : (terminalPT ctx.swap ρ.matrix).IsHermitian := by
      rw [hEq, Matrix.IsHermitian]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simpa [swapPathMatrix, Matrix.transpose_apply, Matrix.conjTranspose_apply] using
        congrFun (congrFun hHerm1.eq (b2, a2)) (b1, a1)
    have hTr1 : (terminalPT ctx ρ.matrix).trace = 1 := by
      have h1 : (terminalPT ctx ρ.matrix).trace = (terminalMatter ctx ρ.matrix).trace := by
        simp [terminalPT, Classification.partialTranspose, Matrix.trace, Matrix.diag_apply]
      have h2 : (terminalMatter ctx ρ.matrix).trace = (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ).trace := by
        simp [terminalMatter, partialTraceRight, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
      rw [h1, h2, Matrix.trace_mul_cycle, (ctx.hG_unit ctx.T ctx.hT_mem).1, Matrix.one_mul,
        Matrix.trace_kronecker, ctx.ω.trace_one, ρ.trace_one, mul_one]
    have hTr2 : (terminalPT ctx.swap ρ.matrix).trace = 1 := by
      rw [hEq, Matrix.trace_transpose, ← hTr1]
      simp [swapPathMatrix, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    have hChar2 : (terminalPT ctx.swap ρ.matrix).charpoly =
        ∏ i : Path, (Polynomial.X - Polynomial.C (hHerm1.eigenvalues i : ℂ)) := by
      rw [hCharEq]
      let U1 : Matter := hHerm1.eigenvectorUnitary
      have hU1 : U1ᴴ * U1 = 1 := by
        simpa [U1, Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp hHerm1.eigenvectorUnitary.2).1
      have hEq1 : terminalPT ctx ρ.matrix =
          U1 * Matrix.diagonal (fun k => (hHerm1.eigenvalues k : ℂ)) * U1ᴴ := by
        simpa only [U1, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hHerm1.spectral_theorem
      conv_lhs => rw [hEq1]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, Matrix.charpoly_diagonal]
    rw [SixBirdsQGGR.negativity_of_charpoly _ hHerm2 hTr2 hHerm1.eigenvalues hChar2,
      SixBirdsQGGR.negativity_eq_sum_negative _ hHerm1 hTr1]
  have hSwapPathMul (A B : Matter) : swapPathMatrix A * swapPathMatrix B = swapPathMatrix (A * B) := by
    unfold swapPathMatrix; exact Matrix.submatrix_mul_equiv A B _ (Equiv.prodComm Qubit Qubit) _
  have hSwapOrderSign : outputOrderSign (M := L3) Prod.fst = swapWholeMatrix (outputOrderSign Prod.fst) := by
    ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
    by_cases h1 : a1 = a2 <;> by_cases h2 : b1 = b2 <;> by_cases hx : x1 = x2 <;>
      simp [outputOrderSign, swapWholeMatrix, swapWholeEquiv, h1, h2, hx]
  have hKerSwap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 :=
    fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have hCmpSwap : reachedOrderReflection ctx.swap * (ctx.swap.ω.matrix ⊗ₖ (1 : B3)) =
      ((1 : Matter) * ctx.swap.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    have h1 : reachedOrderReflection ctx.swap = swapWholeMatrix (reachedOrderReflection ctx) := by
      change (swapWholeMatrix ctx.T)ᴴ * outputOrderSign Prod.fst * swapWholeMatrix ctx.T =
        swapWholeMatrix (ctx.Tᴴ * outputOrderSign Prod.fst * ctx.T)
      conv_lhs => rw [hSwapOrderSign]
      rw [← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
    rw [h1]
    have h2 : swapWholeMatrix (reachedOrderReflection ctx) * (swapPathMatrix ctx.ω.matrix ⊗ₖ (1 : B3)) =
        swapWholeMatrix (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : B3))) := by
      rw [swapWholeMatrix_kronecker, ← swapWholeMatrix_mul]
    change swapWholeMatrix (reachedOrderReflection ctx) * (swapPathMatrix ctx.ω.matrix ⊗ₖ (1 : B3)) =
      ((1 : Matter) * swapPathMatrix ctx.ω.matrix) ⊗ₖ Matrix.diagonal f
    rw [h2, hCmp, Matrix.one_mul, Matrix.one_mul, swapWholeMatrix_kronecker]
  have hωSwap : ctx.swap.ω.matrix = τ ⊗ₖ σ := by
    change swapPathMatrix ctx.ω.matrix = _; rw [hω, swapPathMatrix_kronecker]
  have hNFSwap : R1_1BCell_ClockNonFlip_V2 ctx.swap τ σ := fun hFl =>
    hNF ((r1_1b_clock_flip_swap ctx σ τ).mp hFl)
  have hNotPTSwap : ¬ (terminalPT ctx.swap ρ.matrix).PosSemidef := by
    have h := hSwapShiftPSD ρ.matrix 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at h
    exact fun hp => hNotPT (h.mp hp)
  have hNotShiftSwap : ¬ (terminalPT ctx.swap ρ.matrix + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef :=
    fun hp => hNotShift ((hSwapShiftPSD ρ.matrix (11 / 1000)).mp hp)
  have hC1Swap : CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx.swap H := by
    refine ⟨fun i => (hSwapShiftPSD (Matrix.single i i 1) (11 / 1000)).mpr (hC1.1 i), fun hZero => ?_⟩
    apply hC1.2
    intro f' K' hf' hK' hK2 hKComm hKCmp hHOff s hs hSecNe
    have hZ := hZero f' (swapPathMatrix K') hf'
      (by
        rw [Matrix.IsHermitian]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simpa [swapPathMatrix, Matrix.conjTranspose_apply] using congrFun (congrFun hK'.eq (b1, a1)) (b2, a2))
      (by rw [hSwapPathMul, hK2]; exact Matrix.submatrix_one_equiv (Equiv.prodComm Qubit Qubit))
      (by
        change swapPathMatrix K' * swapPathMatrix ctx.ω.matrix = swapPathMatrix ctx.ω.matrix * swapPathMatrix K'
        rw [hSwapPathMul, hSwapPathMul, hKComm.eq])
      (by
        have h1 : reachedOrderReflection ctx.swap = swapWholeMatrix (reachedOrderReflection ctx) := by
          change (swapWholeMatrix ctx.T)ᴴ * outputOrderSign Prod.fst * swapWholeMatrix ctx.T =
            swapWholeMatrix (ctx.Tᴴ * outputOrderSign Prod.fst * ctx.T)
          conv_lhs => rw [hSwapOrderSign]
          rw [← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
        rw [h1]
        have h2 : swapWholeMatrix (reachedOrderReflection ctx) * (swapPathMatrix ctx.ω.matrix ⊗ₖ (1 : B3)) =
            swapWholeMatrix (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : B3))) := by
          rw [swapWholeMatrix_kronecker, ← swapWholeMatrix_mul]
        change swapWholeMatrix (reachedOrderReflection ctx) * (swapPathMatrix ctx.ω.matrix ⊗ₖ (1 : B3)) =
          (swapPathMatrix K' * swapPathMatrix ctx.ω.matrix) ⊗ₖ Matrix.diagonal f'
        rw [h2, hKCmp, hSwapPathMul, swapWholeMatrix_kronecker])
      hHOff s hs hSecNe
    rw [hSwapPT] at hZ
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simpa [swapPathMatrix, Matrix.transpose_apply] using congrFun (congrFun hZ (b2, a2)) (b1, a1)
  have hNotAlice : ¬ IsAliceEigenControlledT τ ctx.swap.T := fun hA =>
    hNotPTSwap (terminalPT_posSemidef_of_aliceEigenControlled ctx.swap τ σ hτ hσ hωSwap hA ρ.matrix ρ.positive)
  have hNotBob : ¬ IsBobEigenControlledT σ ctx.swap.T := fun hB =>
    hNotPTSwap (terminalPT_posSemidef_of_bobEigenControlled ctx.swap τ σ hτ hσ hωSwap hB ρ.matrix ρ.positive)
  have hNotDressed : ¬ IsUnitaryDressedT1B ctx.swap := by
    rintro ⟨V, U, _, ⟨hUu, _⟩, hT⟩
    have hNeH := (cell1_phase_ne_zero ctx.swap H hH hd hn hKerSwap hC1Swap).1
    apply hNeH
    unfold terminalMatter
    rw [hT, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hPtr : partialTraceRight ((V * ctx.swap.ω.matrix * Vᴴ) ⊗ₖ (U * H * Uᴴ)) =
        (U * H * Uᴴ).trace • (V * ctx.swap.ω.matrix * Vᴴ) := by
      ext p q
      simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hPtr, Matrix.trace_mul_cycle, hUu, Matrix.one_mul]
    have hTrH : H.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, hd]
    rw [hTrH, zero_smul]
  refine ⟨ctx.swap, τ, σ, f, H, ρ, hτ, hσ, hωSwap, hτNe, hσ0, hNFSwap,
    hNotAlice, hNotBob, hNotDressed, hf, hfOpp,
    Matrix.isHermitian_one, Commute.one_left _, by simp, hCmpSwap,
    hH, hd, hn, hKerSwap, hC1Swap, hNotShiftSwap, hNotPTSwap,
    hSwapNeg.trans hNeg, by rw [hSwapNeg]; exact hThresh⟩

/-- Literal local Alice and Bob clock gates `D_A` and `D_B` (`D_A * D_B = D_nf`) for `c1bNFContext`. -/
def c1bNFDA : G3 :=
  localLiftA (pauliZ ⊗ₖ orderProj (B := Fin 3) 0 + pauliX ⊗ₖ orderProj (B := Fin 3) 1)

def c1bNFDB : G3 :=
  localLiftB (pauliZ ⊗ₖ orderProj (B := Fin 3) 0 + c1bNFLB1 ⊗ₖ orderProj (B := Fin 3) 1)

/-- **Theorem 6 (`r1_1b_nf_counter_killed_DA_DB`):**
The literal local clocks `D_A` and `D_B` (`D_A * D_B = D_nf`) immediately break `hAnn` on
`c1bNFContext` at native kernel probe `matUnit (0, 0) (1, 2)` (`E_{0, 5}`):
- `partialTraceRight ((T_nf * D_A) (ω ⊗ E_{0, 5}) (T_nf * D_A)ᴴ) (0, 1) (1, 1) = 256 / 475 ≠ 0`,
- `partialTraceRight ((T_nf * D_B) (ω ⊗ E_{0, 5}) (T_nf * D_B)ᴴ) (0, 1) (0, 0) = -256 / 475 ≠ 0`,
forcing `c1bNFDA ∉ c1bNFContext.G` and `c1bNFDB ∉ c1bNFContext.G`. -/
theorem nf_counter_killed_DA_DB :
    c1bNFDA * c1bNFDB = sharedTemporalOp (B := Fin 3) c1bLA c1bNFLB ∧
    InQuantumShadowKernel c1bNFContext.ω.matrix c1bNFContext.T (matUnit (0, 0) (1, 2)) ∧
    partialTraceRight ((c1bNFContext.T * c1bNFDA) *
      (c1bNFContext.ω.matrix ⊗ₖ matUnit (0, 0) (1, 2)) * (c1bNFContext.T * c1bNFDA)ᴴ) (0, 1) (1, 1) =
      (256 / 475 : ℂ) ∧
    partialTraceRight ((c1bNFContext.T * c1bNFDB) *
      (c1bNFContext.ω.matrix ⊗ₖ matUnit (0, 0) (1, 2)) * (c1bNFContext.T * c1bNFDB)ᴴ) (0, 1) (0, 0) =
      (-256 / 475 : ℂ) ∧
    c1bNFDA ∉ c1bNFContext.G ∧
    c1bNFDB ∉ c1bNFContext.G := by
  have hDA_eq : c1bNFDA =
      (pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := Fin 3) 0 +
      (pauliX ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := Fin 3) 1 := by
    ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
    by_cases hb : b1 = b2 <;> simp [c1bNFDA, localLiftA_apply, Matrix.kroneckerMap_apply, hb]
  have hDB_eq : c1bNFDB =
      ((1 : QMat) ⊗ₖ pauliZ) ⊗ₖ orderProj (B := Fin 3) 0 +
      ((1 : QMat) ⊗ₖ c1bNFLB1) ⊗ₖ orderProj (B := Fin 3) 1 := by
    ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
    by_cases ha : a1 = a2 <;> simp [c1bNFDB, localLiftB_apply, Matrix.kroneckerMap_apply, ha]
  have hProdD : c1bNFDA * c1bNFDB = sharedTemporalOp (B := Fin 3) c1bLA c1bNFLB := by
    rw [hDA_eq, hDB_eq]
    simp only [sharedTemporalOp, Fin.sum_univ_two, c1bLA, c1bNFLB, ↓reduceIte, one_ne_zero,
      Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, orderProj3_mul, Matrix.kronecker_zero,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, zero_ne_one]
  have hKer : InQuantumShadowKernel c1bNFContext.ω.matrix c1bNFContext.T (matUnit (0, 0) (1, 2)) := by
    rw [c1bNF_ker_iff]
    refine ⟨fun ⟨q, b⟩ => by fin_cases q <;> fin_cases b <;> simp [matUnit], ?_⟩
    simp [c1bCounterH, matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  have hP0E : orderProj (B := Fin 3) 0 * matUnit (0, 0) (1, 2) = matUnit (0, 0) (1, 2) := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj, matUnit, Matrix.diagonal_mul]
  have hP1E : orderProj (B := Fin 3) 1 * matUnit (0, 0) (1, 2) = 0 := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj, matUnit, Matrix.diagonal_mul]
  have hEP0 : matUnit (0, 0) (1, 2) * orderProj (B := Fin 3) 0 = 0 := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj, matUnit, Matrix.mul_diagonal]
  have hEP1 : matUnit (0, 0) (1, 2) * orderProj (B := Fin 3) 1 = matUnit (0, 0) (1, 2) := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj, matUnit, Matrix.mul_diagonal]
  have hCconjE (M : Matter) :
      c1bNFCᴴ * (M ⊗ₖ matUnit (0, 0) (1, 2)) * c1bNFC =
        (M * c1bNFUctrl) ⊗ₖ matUnit (0, 0) (1, 2) := by
    rw [c1bNFC, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, orderProj3_herm 0, orderProj3_herm 1]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      hP0E, hP1E, hEP0, hEP1, Matrix.kronecker_zero, Matrix.one_mul, add_zero, zero_add]
  have hDA_conj : c1bNFDA * (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * c1bNFDAᴴ =
      ((pauliZ * c1bSigma * pauliXᴴ) ⊗ₖ c1bTau) ⊗ₖ matUnit (0, 0) (1, 2) := by
    rw [hDA_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, orderProj3_herm 0, orderProj3_herm 1,
      Matrix.conjTranspose_one]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, c1bCounterOmegaMat,
      hP0E, hP1E, hEP0, hEP1, Matrix.kronecker_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  have hDB_conj : c1bNFDB * (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * c1bNFDBᴴ =
      (c1bSigma ⊗ₖ (pauliZ * c1bTau * c1bNFLB1ᴴ)) ⊗ₖ matUnit (0, 0) (1, 2) := by
    rw [hDB_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, orderProj3_herm 0, orderProj3_herm 1,
      Matrix.conjTranspose_one]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, c1bCounterOmegaMat,
      hP0E, hP1E, hEP0, hEP1, Matrix.kronecker_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  -- On `M ⊗ matUnit (0, 0) (1, 2)`, `c1bCounterT * (M ⊗ E_{0,5}) * c1bCounterTᴴ` lives 100% in order `0`
  -- (since `c1bSwap25`, `c1bUbm`, `c1bUpsi` map BOTH `(0, 0)` and `(1, 2)` into `{(0, 0), (0, 1), (0, 2)}`)!
  have hOrder1_E05 (M : Matter) :
      partialTraceOrder (c1bCounterT * (M ⊗ₖ matUnit (0, 0) (1, 2)) * c1bCounterTᴴ) 1 = 0 := by
    ext p q
    simp only [partialTraceOrder, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := L3)]
    refine Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun x2 _ => ?_
    by_cases hx2 : x2 = (1, 2)
    · subst hx2
      have hT0 : c1bCounterT (q, (1, b)) (x1, (1, 2)) = 0 := by
        rcases q with ⟨qa, qb⟩; rcases x1 with ⟨xa, xb⟩
        fin_cases b <;> fin_cases qa <;> fin_cases qb <;> fin_cases xa <;> fin_cases xb <;>
          simp [c1bCounterT, bellBlockGate, bellProj, bellVec, c1bSwap25, c1bUbm, c1bUpsi,
            permMat, swap25Equiv, psiCycleEquiv, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]
      rw [hT0, star_zero, mul_zero]
    · have hIn0 : ∑ y : Whole L3,
          c1bCounterT (p, (1, b)) y * (M ⊗ₖ matUnit (0, 0) (1, 2)) y (x1, x2) = 0 := by
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := L3)]
        exact Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun y2 _ => by
          simp [matUnit, Matrix.kroneckerMap_apply, hx2]
      rw [hIn0, zero_mul]
  have hPtrNFT_E05 (M : Matter) (q : Path) (hq : q = (0, 0) ∨ q = (1, 1)) :
      partialTraceRight (c1bNFT * (M ⊗ₖ matUnit (0, 0) (1, 2)) * c1bNFTᴴ) (0, 1) q =
        ((bellProj 2 * (M * c1bNFUctrl) * bellProj 0) + (bellProj 2 * (M * c1bNFUctrl) * bellProj 1) +
         (bellProj 3 * (M * c1bNFUctrl) * bellProj 0) + (bellProj 3 * (M * c1bNFUctrl) * bellProj 1)) (0, 1) q := by
    have hAssoc : c1bNFT * (M ⊗ₖ matUnit (0, 0) (1, 2)) * c1bNFTᴴ =
        c1bNFC * (c1bCounterT * ((M * c1bNFUctrl) ⊗ₖ matUnit (0, 0) (1, 2)) * c1bCounterTᴴ) * c1bNFCᴴ := by
      dsimp only [c1bNFT]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have hMid : c1bNFCᴴ * ((M ⊗ₖ matUnit (0, 0) (1, 2)) * (c1bNFC * (c1bCounterTᴴ * c1bNFCᴴ))) =
          (c1bNFCᴴ * (M ⊗ₖ matUnit (0, 0) (1, 2)) * c1bNFC) * (c1bCounterTᴴ * c1bNFCᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [hMid, hCconjE]
    rw [hAssoc, partialTraceRight_c1bNFC_conj, hOrder1_E05, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    have hOrd0Eq : partialTraceOrder (c1bCounterT * ((M * c1bNFUctrl) ⊗ₖ matUnit (0, 0) (1, 2)) * c1bCounterTᴴ) 0 =
        partialTraceRight (c1bCounterT * ((M * c1bNFUctrl) ⊗ₖ matUnit (0, 0) (1, 2)) * c1bCounterTᴴ) := by
      have hSum : partialTraceRight (c1bCounterT * ((M * c1bNFUctrl) ⊗ₖ matUnit (0, 0) (1, 2)) * c1bCounterTᴴ) =
          partialTraceOrder (c1bCounterT * ((M * c1bNFUctrl) ⊗ₖ matUnit (0, 0) (1, 2)) * c1bCounterTᴴ) 0 +
          partialTraceOrder (c1bCounterT * ((M * c1bNFUctrl) ⊗ₖ matUnit (0, 0) (1, 2)) * c1bCounterTᴴ) 1 := by
        ext p r; simp [partialTraceRight, partialTraceOrder, Fintype.sum_prod_type, Fin.sum_univ_two]
      rw [hSum, hOrder1_E05, add_zero]
    rw [hOrd0Eq]
    have hTrE05 (A B : B3) : (A * matUnit (0, 0) (1, 2) * Bᴴ).trace = (Bᴴ * A) (1, 2) (0, 0) := by
      rw [Matrix.trace_mul_cycle]
      simp [matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    have hPtrKron (A : Matter) (Y : B3) : partialTraceRight (A ⊗ₖ Y) = Y.trace • A := by
      ext p r
      simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hPtrAdd (A B : G3) : partialTraceRight (A + B) = partialTraceRight A + partialTraceRight B := by
      ext p r; simp [partialTraceRight, Finset.sum_add_distrib]
    have hRow0 (j : Fin 4) (hj : j = 0 ∨ j = 1) (N : Matter) : (bellProj j * N) (0, 1) q = 0 := by
      rcases hj with rfl | rfl <;> simp [bellProj, bellVec, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hCol0 (k : Fin 4) (hk : k = 2 ∨ k = 3) (N : Matter) : (N * bellProj k) (0, 1) q = 0 := by
      rcases hk with rfl | rfl <;> rcases hq with rfl | rfl <;>
        simp [bellProj, bellVec, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have e20 : (c1bSwap25ᴴ * c1bUpsi) (1, 2) (0, 0) = 1 := by
      simp [c1bSwap25, c1bUpsi, permMat, swap25Equiv, psiCycleEquiv,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
    have e21 : (c1bUbmᴴ * c1bUpsi) (1, 2) (0, 0) = 1 := by
      simp [c1bUbm, c1bUpsi, permMat, swap25Equiv, psiCycleEquiv,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [c1bCounterT, bellBlockGate_conjTranspose]
    simp only [bellBlockGate, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      hPtrAdd, hPtrKron, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_assoc, hRow0 0 (Or.inl rfl), hRow0 1 (Or.inr rfl), mul_zero, add_zero, zero_add]
    simp only [← Matrix.mul_assoc, hCol0 2 (Or.inl rfl), hCol0 3 (Or.inr rfl),
      hTrE05, e20, e21, mul_zero, one_mul, add_zero]
    ring
  have hValDA :
      partialTraceRight ((c1bNFT * c1bNFDA) *
        (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1bNFT * c1bNFDA)ᴴ) (0, 1) (1, 1) =
        (256 / 475 : ℂ) := by
    have hAssoc : (c1bNFT * c1bNFDA) * (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) *
        (c1bNFT * c1bNFDA)ᴴ =
        c1bNFT * (c1bNFDA * (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * c1bNFDAᴴ) * c1bNFTᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, hDA_conj, hPtrNFT_E05 _ (1, 1) (Or.inr rfl)]
    simp [bellProj, bellVec, c1bNFUctrl, c1bNFLB1, pauliZ, pauliX, c1bSigma, c1bTau,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hValDB :
      partialTraceRight ((c1bNFT * c1bNFDB) *
        (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1bNFT * c1bNFDB)ᴴ) (0, 1) (0, 0) =
        (-256 / 475 : ℂ) := by
    have hAssoc : (c1bNFT * c1bNFDB) * (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) *
        (c1bNFT * c1bNFDB)ᴴ =
        c1bNFT * (c1bNFDB * (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * c1bNFDBᴴ) * c1bNFTᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, hDB_conj, hPtrNFT_E05 _ (0, 0) (Or.inl rfl)]
    simp [bellProj, bellVec, c1bNFUctrl, c1bNFLB1, pauliZ, pauliX, c1bSigma, c1bTau,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      map_div₀, map_ofNat]
    norm_num
  refine ⟨hProdD, hKer, hValDA, hValDB, ?_, ?_⟩
  · intro hMem
    have h0 := (c1bNFContext.hAnn (c1bNFContext.T * c1bNFDA)
      (c1bNFContext.hG_mul _ c1bNFContext.hT_mem _ hMem) _ hKer).1
    have hE := congrFun (congrFun h0 (0, 1)) (1, 1)
    change partialTraceRight ((c1bNFT * c1bNFDA) *
      (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1bNFT * c1bNFDA)ᴴ) (0, 1) (1, 1) = 0 at hE
    rw [hValDA] at hE; norm_num at hE
  · intro hMem
    have h0 := (c1bNFContext.hAnn (c1bNFContext.T * c1bNFDB)
      (c1bNFContext.hG_mul _ c1bNFContext.hT_mem _ hMem) _ hKer).1
    have hE := congrFun (congrFun h0 (0, 1)) (0, 0)
    change partialTraceRight ((c1bNFT * c1bNFDB) *
      (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1bNFT * c1bNFDB)ᴴ) (0, 1) (0, 0) = 0 at hE
    rw [hValDB] at hE; norm_num at hE

end Cell1NonFlipCountermodel

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BClockNonFlipFinish

/-! ## Short-Name Top-Level Exports (`SixBirdsQGGR.Verdict`, all `< 55` chars for single-line `#print axioms`) -/

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1BFinitePartition
open HeadlineShadowGQuantumB2NativeR1BCell1LiteralClose
open HeadlineShadowGQuantumB2NativeR1BClockNonFlipClose
open HeadlineShadowGQuantumB2NativeR1BClockNonFlipFinish

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Export 1: Universal `1B ClockNonFlip` Schur-irreducibility `Comm(ω, L₀, L₁) = ℂ · I₄`. -/
theorem r1_1b_nonflip_commutant_scalar
    (ctx : QuantumContext B) (σ τ : CMatrix Qubit Qubit)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (hOri : (σ.det = 0 ∧ τ.det ≠ 0) ∨ (σ.det ≠ 0 ∧ τ.det = 0))
    (hNF : R1_1BCell_ClockNonFlip_V2 ctx σ τ)
    (C : CMatrix Path Path)
    (hCω : Commute C ctx.ω.matrix)
    (hC0 : Commute C (ctx.LA 0 ⊗ₖ ctx.LB 0))
    (hC1 : Commute C (ctx.LA 1 ⊗ₖ ctx.LB 1)) :
    ∃ c : ℂ, C = c • (1 : CMatrix Path Path) :=
  nonflip_commutant_scalar ctx σ τ hσ hτ hω hOri hNF C hCω hC0 hC1

/-- Export 2: Universal `1B` `hCompare` sector decoupling (`∀ i j, f i ≠ f j → H i j = 0`) and
order-`0` non-constancy (`∃ b₁ b₂, f (0, b₁) = 1 ∧ f (0, b₂) = -1`) for BOTH Case K1 AND Case K2. -/
theorem r1_1b_compare_sector_decouple
    (ctx : QuantumContext B) (σ τ : CMatrix Qubit Qubit)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (hOri : (σ.det = 0 ∧ τ.det ≠ 0) ∨ (σ.det ≠ 0 ∧ τ.det = 0))
    (K : CMatrix Path Path) (f : Qubit × B → ℂ) (H : CMatrix (Qubit × B) (Qubit × B))
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    (∀ i j : Qubit × B, f i ≠ f j → H i j = 0) ∧
    (∃ b₁ b₂ : B, f (0, b₁) = 1 ∧ f (0, b₂) = -1) :=
  compare_sector_decouple ctx σ τ hσ hτ hω hOri K f H hf hOpp hK hComm hSq hCmp hH hd hn hk

/-- Export 3: Pure-kernel gauge invariance — `PureSiteNonFlip` is strictly unreachable from
`ClockFlip` via any `ω`-preserving order-conditioned unitary conjugation `C = 1 ⊗ₖ P₀ + U ⊗ₖ P₁`. -/
theorem r1_1b_pure_gauge_trace_inv
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hσ0 : σ.det = 0) (hσNe : σ ≠ 0) (hτNe : τ.det ≠ 0)
    (hτNonSc : ∀ c : ℂ, τ ≠ c • (1 : CMatrix Qubit Qubit))
    (U : CMatrix Path Path) (hUu : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hFix : U * (σ ⊗ₖ τ) * Uᴴ = σ ⊗ₖ τ)
    (LA0 LA1 LB1 LA1' LB1' : CMatrix Qubit Qubit)
    (hLB1u : LB1ᴴ * LB1 = 1 ∧ LB1 * LB1ᴴ = 1)
    (hLB1'u : LB1'ᴴ * LB1' = 1 ∧ LB1' * LB1'ᴴ = 1)
    (hConj : U * (LA1 ⊗ₖ LB1) * Uᴴ = LA1' ⊗ₖ LB1') :
    ((LA1 * σ).trace = 0 → (LA1' * σ).trace = 0) ∧
    (Commute LA0 σ → ((LA1)ᴴ * LA0 * σ).trace = 0 → ((LA1')ᴴ * LA0 * σ).trace = 0) :=
  pure_gauge_trace_inv σ τ hσ hτ hσ0 hσNe hτNe hτNonSc U hUu hFix LA0 LA1 LB1 LA1' LB1'
    hLB1u hLB1'u hConj

/-- Export 4 (`FS13` Obstruction Inside Cell 1): Exact `ℚ(i)` full-group strongly-NPT abstract
`⟨T, D⟩` countermodel strictly inside `R1_1B_C1_CLOCK_NONFLIP_V2` (`σ.det = 0 ∧ τ.det ≠ 0`). -/
theorem r1_1b_nf_abstract_TD_counter :
    ∃ (ctx : QuantumContext (Fin 3)) (σ τ : CMatrix Qubit Qubit)
      (f : Qubit × Fin 3 → ℂ) (H : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))
      (ρ : Density (Qubit × Fin 3)),
      σ.PosSemidef ∧ τ.PosSemidef ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
      σ.det = 0 ∧ τ.det ≠ 0 ∧
      R1_1BCell_ClockNonFlip_V2 ctx σ τ ∧
      ¬ IsAliceEigenControlledT σ ctx.T ∧
      ¬ IsBobEigenControlledT τ ctx.T ∧
      ¬ IsUnitaryDressedT1B ctx ∧
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b : Fin 3, f (0, b) = -f (1, b)) ∧
      (1 : CMatrix Path Path).IsHermitian ∧ Commute (1 : CMatrix Path Path) ctx.ω.matrix ∧
      (1 : CMatrix Path Path) * 1 * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))) =
        ((1 : CMatrix Path Path) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H ∧
      ¬ (terminalPT ctx ρ.matrix + ((11 / 1000 : ℝ) : ℂ) • (1 : CMatrix Path Path)).PosSemidef ∧
      ¬ (terminalPT ctx ρ.matrix).PosSemidef ∧
      SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix) = 4 / 57 ∧
      ConcreteSemantics.thresholdCompatible .pos
        (SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix)) (1 / 100) (1 / 1000) :=
  nf_abstract_TD_counter

/-- Export 5: Symmetric mixed–pure mirror (`σ.det ≠ 0 ∧ τ.det = 0`) of `r1_1b_nf_abstract_TD_counter`
strictly inside `R1_1B_C1_CLOCK_NONFLIP_V2`. -/
theorem r1_1b_nf_abstract_TD_mirror :
    ∃ (ctx : QuantumContext (Fin 3)) (σ τ : CMatrix Qubit Qubit)
      (f : Qubit × Fin 3 → ℂ) (H : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))
      (ρ : Density (Qubit × Fin 3)),
      σ.PosSemidef ∧ τ.PosSemidef ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
      σ.det ≠ 0 ∧ τ.det = 0 ∧
      R1_1BCell_ClockNonFlip_V2 ctx σ τ ∧
      ¬ IsAliceEigenControlledT σ ctx.T ∧
      ¬ IsBobEigenControlledT τ ctx.T ∧
      ¬ IsUnitaryDressedT1B ctx ∧
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b : Fin 3, f (0, b) = -f (1, b)) ∧
      (1 : CMatrix Path Path).IsHermitian ∧ Commute (1 : CMatrix Path Path) ctx.ω.matrix ∧
      (1 : CMatrix Path Path) * 1 * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))) =
        ((1 : CMatrix Path Path) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H ∧
      ¬ (terminalPT ctx ρ.matrix + ((11 / 1000 : ℝ) : ℂ) • (1 : CMatrix Path Path)).PosSemidef ∧
      ¬ (terminalPT ctx ρ.matrix).PosSemidef ∧
      SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix) = 4 / 57 ∧
      ConcreteSemantics.thresholdCompatible .pos
        (SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix)) (1 / 100) (1 / 1000) :=
  nf_abstract_TD_mirror

/-- Export 6: Literal local clocks `D_A` and `D_B` (`D_A * D_B = D_nf`) immediately kill
`c1bNFContext` at native kernel probe `matUnit (0, 0) (1, 2)` (`256/475 ≠ 0` and `-256/475 ≠ 0`). -/
theorem r1_1b_nf_counter_killed_DA_DB :
    c1bNFDA * c1bNFDB = sharedTemporalOp (B := Fin 3) c1bNFContext.LA c1bNFContext.LB ∧
    InQuantumShadowKernel c1bNFContext.ω.matrix c1bNFContext.T (matUnit (0, 0) (1, 2)) ∧
    partialTraceRight ((c1bNFContext.T * c1bNFDA) *
      (c1bNFContext.ω.matrix ⊗ₖ matUnit (0, 0) (1, 2)) *
      (c1bNFContext.T * c1bNFDA)ᴴ) (0, 1) (1, 1) = (256 / 475 : ℂ) ∧
    partialTraceRight ((c1bNFContext.T * c1bNFDB) *
      (c1bNFContext.ω.matrix ⊗ₖ matUnit (0, 0) (1, 2)) *
      (c1bNFContext.T * c1bNFDB)ᴴ) (0, 1) (0, 0) = (-256 / 475 : ℂ) ∧
    c1bNFDA ∉ c1bNFContext.G ∧
    c1bNFDB ∉ c1bNFContext.G :=
  nf_counter_killed_DA_DB

end SixBirdsQGGR.Verdict
