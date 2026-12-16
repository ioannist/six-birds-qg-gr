import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext

/-!
# Headline `.quantum` Branch — Strict B2 E2-Schur Core, Graph Population-Kernel Kills, & Sound Clocked `r = 2` Closure

Self-contained Lean 4 mechanization of `R12_E2_SCHUR_AND_CLOCKED_REPAIR.md` (`Theorems 14A.1–14A.3, 14B`)
and `R12_E2_SCHUR_AND_CLOCKED_COMPLETION.md` (`Theorems 15A.1–15A.3, 15B.1–15B.3, 15C.1–15C.3`).
Imports ONLY `SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext` (zero dependency on `QuantumB1*`
so this file builds in parallel in its own isolated overlay and is reusable by `r = 4`, `r = 3`,
and `r = 1, 2`).

## Structure
- **Section 1 (`UnitarySchurCore`):** Codex's 6-line Unitary-Schur `[U, M] = 0` theorem
  (`unitary_schur_diag_commute`, `unitary_schur_commute_of_normal`), scalar constancy on connected
  components (`strictB2_diagonal_normal_scalar_on_connected`), unified 2-eigenvalue shifted
  involution & zero-population kill of non-2-eigenvalue graphs (`strictB2_two_eigenvalue_involution`,
  `strictB2_non_two_eig_graph_kill`), and unified two-projector factorization (`pure_slice_two_projector_of_strictB2`).
- **Section 2 (`GraphPopulationKernelKills`):**
  - Shared `Theorem 14A.2` (`population_kernel_kill_ge3`, reusable by `r = 4`, `r = 1` pure, and `r = 1` mixed);
  - Mixed-input `Theorem 14A.3` (`mixed_population_kernel_kill_rank_ge3`, closing `K_4` and all `|J| ≥ 5`);
  - Two-site pure-slice decoupling `Theorem 15A.1` (`two_site_pure_slice_decoupling`) and arbitrary-depth
    scalar-kernel / `Control 15` PPT barrier `Theorem 15A.2` (`scalar_kernel_implies_product_or_Z_ppt`,
    `control15_two_site_ppt`);
  - Asymmetric-slice adjoint-closure kill `Theorem 15B.1` (`asym_slice_kill_rank_ge3`),
    `r = 2` Type-II kill `Theorem 15B.2` (`r2_typeII_kill_nonbalanced_or_ge6`), and
    `r = 1` mixed-`ω_A` pencil pure-slice upgrade `Theorem 15B.3` (`r1_mixed_sector_pure_slice_kill`).
- **Section 3 (`SoundClockedR2Closure`):**
  - Exact Lean `IsPairCol` normal form `pairColGate` and universal alternating `IsPairCol` impossibility
    `Theorem 15C.1` (`clocked_no_alternating_pairCol`);
  - Universal computational-basis entanglement-breaking channel for ALL `λ ∈ (0, 1)` `Theorem 15C.2`
    (`clocked_pairCol_eb_all_lam_sep`, `clocked_pairCol_eb_all_lam_ppt`);
  - Sound clocked classification locks (`Theorem 14B`) & adjoint Diagonal-B1 pullback (`Theorem 15C.3`):
    `isClassicalOnA_terminal_monomial_sep`, `clocked_typeZ_mix_lock`, `clocked_pairCol_prefix_lock`,
    `clocked_adjoint_pullback_identities`, and `clocked_diagB1_pop_upgrade`.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs

open SixBirdsQGGR.Verdict.FrozenCarrier
open SixBirdsQGGR.Verdict.Semantics
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ### Section 1: Shared Unitary-Schur Core (`Theorem 14A.1`) -/

section UnitarySchurCore

/-- **Helper:** For any unitary `U : CMatrix J J` and any subset `S : Finset J`, the cross-boundary
Frobenius norms `∑ a ∈ S, ∑ b ∉ S, ‖U a b‖^2` and `∑ a ∈ S, ∑ b ∉ S, ‖U b a‖^2` are equal. -/
lemma unitary_cross_boundary_normSq_eq {J : Type*} [Fintype J] [DecidableEq J]
    (U : CMatrix J J) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (S : Finset J) :
    ∑ a ∈ S, ∑ b ∈ Sᶜ, ‖U a b‖ ^ 2 = ∑ a ∈ S, ∑ b ∈ Sᶜ, ‖U b a‖ ^ 2 := by
  have hRow : ∀ a : J, ∑ b : J, ‖U a b‖ ^ 2 = 1 := by
    intro a
    have h1 := congrArg Complex.re (congrFun (congrFun hUr a) a)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hCol : ∀ a : J, ∑ b : J, ‖U b a‖ ^ 2 = 1 := by
    intro a
    have h1 := congrArg Complex.re (congrFun (congrFun hUl a) a)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hSumEq : ∑ a ∈ S, ∑ b : J, ‖U a b‖ ^ 2 = ∑ a ∈ S, ∑ b : J, ‖U b a‖ ^ 2 := by
    simp_rw [hRow, hCol]
  have hSplit1 : ∀ a ∈ S, ∑ b : J, ‖U a b‖ ^ 2 =
      (∑ b ∈ S, ‖U a b‖ ^ 2) + ∑ b ∈ Sᶜ, ‖U a b‖ ^ 2 := fun a _ =>
    (Finset.sum_add_sum_compl S (fun b => ‖U a b‖ ^ 2)).symm
  have hSplit2 : ∀ a ∈ S, ∑ b : J, ‖U b a‖ ^ 2 =
      (∑ b ∈ S, ‖U b a‖ ^ 2) + ∑ b ∈ Sᶜ, ‖U b a‖ ^ 2 := fun a _ =>
    (Finset.sum_add_sum_compl S (fun b => ‖U b a‖ ^ 2)).symm
  rw [Finset.sum_congr rfl hSplit1, Finset.sum_congr rfl hSplit2,
    Finset.sum_add_distrib, Finset.sum_add_distrib] at hSumEq
  have hDiag : ∑ a ∈ S, ∑ b ∈ S, ‖U a b‖ ^ 2 = ∑ a ∈ S, ∑ b ∈ S, ‖U b a‖ ^ 2 := by
    rw [Finset.sum_comm]
  linarith

/-- **Codex's 6-Line Unitary-Schur Commutation Theorem (Diagonal / Eigenbasis Form):**
Let `m : J → ℝ` satisfy `0 < m i < 1` for all `i`, and let `U : CMatrix J J` be unitary.
Define `C i j := √(m i) * U i j * √(1 - m j)`. If `C` is normal (`C * Cᴴ = Cᴴ * C`), then
`U` decouples all distinct eigenspaces of `m`: `∀ i j, m i ≠ m j → U i j = 0`.
Equivalently, `U` commutes with `diagonal m`, `C` commutes with `diagonal m`, and
`Cᴴ * C = diagonal (fun i => m i * (1 - m i))`. -/
theorem unitary_schur_diag_commute {J : Type*} [Fintype J] [DecidableEq J]
    (m : J → ℝ) (hm : ∀ i, 0 < m i ∧ m i < 1)
    (U : CMatrix J J) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hNorm :
      let C : CMatrix J J := fun i j =>
        ((Real.sqrt (m i) : ℝ) : ℂ) * U i j * ((Real.sqrt (1 - m j) : ℝ) : ℂ)
      C * Cᴴ = Cᴴ * C) :
    ∀ i j : J, m i ≠ m j → U i j = 0 := by
  -- Helper: prove `U a b = 0 ∧ U b a = 0` whenever `m a < m b` via the lower level set `S = {x | m x ≤ m a}`.
  have hLt : ∀ a0 b0 : J, m a0 < m b0 → U a0 b0 = 0 ∧ U b0 a0 = 0 := by
    intro a0 b0 hlt
    let c : ℝ := m a0
    let S : Finset J := Finset.univ.filter (fun x => m x ≤ c)
    have ha0S : a0 ∈ S := by simp [S, c]
    have hb0Sc : b0 ∈ Sᶜ := by simp [S, c]; linarith
    have hc0 : 0 < c := (hm a0).1
    have hc1 : c < 1 := (hm a0).2
    -- Diagonal normality identity `(C * Cᴴ) a a = (Cᴴ * C) a a` in real form:
    have hDiagEq : ∀ a : J,
        ∑ b : J, m a * (1 - m b) * ‖U a b‖ ^ 2 =
        ∑ b : J, (1 - m a) * m b * ‖U b a‖ ^ 2 := by
      intro a
      have h1 := congrArg Complex.re (congrFun (congrFun hNorm a) a)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] at h1
      have hL : ∀ b : J,
          (((Real.sqrt (m a) : ℝ) : ℂ) * U a b * ((Real.sqrt (1 - m b) : ℝ) : ℂ) *
            star (((Real.sqrt (m a) : ℝ) : ℂ) * U a b * ((Real.sqrt (1 - m b) : ℝ) : ℂ))).re =
          m a * (1 - m b) * ‖U a b‖ ^ 2 := by
        intro b
        have hma : 0 ≤ m a := (hm a).1.le
        have hmb : 0 ≤ 1 - m b := by linarith [(hm b).2]
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
        have hEq : ((Real.sqrt (m a) : ℂ) * U a b * (Real.sqrt (1 - m b) : ℂ)) *
            ((Real.sqrt (1 - m b) : ℂ) * ((starRingEnd ℂ) (U a b) * (Real.sqrt (m a) : ℂ))) =
            ((Real.sqrt (m a) * Real.sqrt (m a) : ℝ) : ℂ) *
            ((Real.sqrt (1 - m b) * Real.sqrt (1 - m b) : ℝ) : ℂ) *
            (U a b * (starRingEnd ℂ) (U a b)) := by push_cast; ring
        rw [hEq, Real.mul_self_sqrt hma, Real.mul_self_sqrt hmb, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        norm_cast
      have hR : ∀ b : J,
          (star (((Real.sqrt (m b) : ℝ) : ℂ) * U b a * ((Real.sqrt (1 - m a) : ℝ) : ℂ)) *
            (((Real.sqrt (m b) : ℝ) : ℂ) * U b a * ((Real.sqrt (1 - m a) : ℝ) : ℂ))).re =
          (1 - m a) * m b * ‖U b a‖ ^ 2 := by
        intro b
        have hmb : 0 ≤ m b := (hm b).1.le
        have hma : 0 ≤ 1 - m a := by linarith [(hm a).2]
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
        have hEq : ((Real.sqrt (1 - m a) : ℂ) * ((starRingEnd ℂ) (U b a) * (Real.sqrt (m b) : ℂ))) *
            ((Real.sqrt (m b) : ℂ) * U b a * (Real.sqrt (1 - m a) : ℂ)) =
            ((Real.sqrt (1 - m a) * Real.sqrt (1 - m a) : ℝ) : ℂ) *
            ((Real.sqrt (m b) * Real.sqrt (m b) : ℝ) : ℂ) *
            (U b a * (starRingEnd ℂ) (U b a)) := by push_cast; ring
        rw [hEq, Real.mul_self_sqrt hma, Real.mul_self_sqrt hmb, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        norm_cast
      rw [Finset.sum_congr rfl fun b _ => hL b, Finset.sum_congr rfl fun b _ => hR b] at h1
      exact h1
    -- Sum `hDiagEq` over `a ∈ S` and split `b ∈ S` vs `b ∈ Sᶜ`:
    have hSumS : ∑ a ∈ S, ∑ b : J, m a * (1 - m b) * ‖U a b‖ ^ 2 =
        ∑ a ∈ S, ∑ b : J, (1 - m a) * m b * ‖U b a‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ => hDiagEq a
    have hSpL : ∑ a ∈ S, ∑ b : J, m a * (1 - m b) * ‖U a b‖ ^ 2 =
        (∑ a ∈ S, ∑ b ∈ S, m a * (1 - m b) * ‖U a b‖ ^ 2) +
        ∑ a ∈ S, ∑ b ∈ Sᶜ, m a * (1 - m b) * ‖U a b‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => (Finset.sum_add_sum_compl S _).symm
    have hSpR : ∑ a ∈ S, ∑ b : J, (1 - m a) * m b * ‖U b a‖ ^ 2 =
        (∑ a ∈ S, ∑ b ∈ S, (1 - m a) * m b * ‖U b a‖ ^ 2) +
        ∑ a ∈ S, ∑ b ∈ Sᶜ, (1 - m a) * m b * ‖U b a‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => (Finset.sum_add_sum_compl S _).symm
    have hDiagCancel : ∑ a ∈ S, ∑ b ∈ S, m a * (1 - m b) * ‖U a b‖ ^ 2 =
        ∑ a ∈ S, ∑ b ∈ S, (1 - m a) * m b * ‖U b a‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hBdyEq : ∑ a ∈ S, ∑ b ∈ Sᶜ, m a * (1 - m b) * ‖U a b‖ ^ 2 =
        ∑ a ∈ S, ∑ b ∈ Sᶜ, (1 - m a) * m b * ‖U b a‖ ^ 2 := by
      linarith [hSumS, hSpL, hSpR, hDiagCancel]
    have hCross := unitary_cross_boundary_normSq_eq U hUl hUr S
    -- Form the exact nonnegative sum `0 = ∑_{a∈S, b∈Sᶜ} [((1-m a)m b - c(1-c)) ‖U b a‖^2 + (c(1-c) - m a(1-m b)) ‖U a b‖^2]`:
    have hZeroSum : ∑ a ∈ S, ∑ b ∈ Sᶜ,
        (((1 - m a) * m b - c * (1 - c)) * ‖U b a‖ ^ 2 +
         (c * (1 - c) - m a * (1 - m b)) * ‖U a b‖ ^ 2) = 0 := by
      have hExpand :
          ∑ a ∈ S, ∑ b ∈ Sᶜ,
            (((1 - m a) * m b - c * (1 - c)) * ‖U b a‖ ^ 2 +
             (c * (1 - c) - m a * (1 - m b)) * ‖U a b‖ ^ 2) =
          (∑ a ∈ S, ∑ b ∈ Sᶜ, (1 - m a) * m b * ‖U b a‖ ^ 2) -
          c * (1 - c) * (∑ a ∈ S, ∑ b ∈ Sᶜ, ‖U b a‖ ^ 2) +
          c * (1 - c) * (∑ a ∈ S, ∑ b ∈ Sᶜ, ‖U a b‖ ^ 2) -
          (∑ a ∈ S, ∑ b ∈ Sᶜ, m a * (1 - m b) * ‖U a b‖ ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hExpand, hBdyEq, hCross]; ring
    have hNonneg : ∀ a ∈ S, ∀ b ∈ Sᶜ,
        0 ≤ ((1 - m a) * m b - c * (1 - c)) * ‖U b a‖ ^ 2 +
            (c * (1 - c) - m a * (1 - m b)) * ‖U a b‖ ^ 2 := by
      intro a ha b hb
      have hma : m a ≤ c := (Finset.mem_filter.mp ha).2
      have hmb : c < m b := by
        have hnot : ¬ (m b ≤ c) := by
          simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact hb
        linarith
      have hc1_pos : 0 < ((1 - m a) * m b - c * (1 - c)) := by
        have hId : (1 - m a) * m b - c * (1 - c) =
            (1 - m a) * (m b - c) + c * (c - m a) := by ring
        rw [hId]
        have h1 : 0 < (1 - m a) * (m b - c) := mul_pos (by linarith [(hm a).2]) (by linarith)
        have h2 : 0 ≤ c * (c - m a) := mul_nonneg hc0.le (by linarith)
        linarith
      have hc2_pos : 0 < (c * (1 - c) - m a * (1 - m b)) := by
        have hId : c * (1 - c) - m a * (1 - m b) =
            (c - m a) * (1 - c) + m a * (m b - c) := by ring
        rw [hId]
        have h1 : 0 ≤ (c - m a) * (1 - c) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 < m a * (m b - c) := mul_pos (hm a).1 (by linarith)
        linarith
      positivity
    have hTerm0 : ((1 - m a0) * m b0 - c * (1 - c)) * ‖U b0 a0‖ ^ 2 +
        (c * (1 - c) - m a0 * (1 - m b0)) * ‖U a0 b0‖ ^ 2 = 0 := by
      have hOut := (Finset.sum_eq_zero_iff_of_nonneg (fun a ha =>
        Finset.sum_nonneg fun b hb => hNonneg a ha b hb)).mp hZeroSum a0 ha0S
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b hb => hNonneg a0 ha0S b hb)).mp hOut b0 hb0Sc
    have hCoeff1 : 0 < (1 - m a0) * m b0 - c * (1 - c) := by
      have hId : (1 - m a0) * m b0 - c * (1 - c) = (1 - c) * (m b0 - c) := by simp [c]; ring
      rw [hId]; exact mul_pos (by linarith) (by linarith)
    have hCoeff2 : 0 < c * (1 - c) - m a0 * (1 - m b0) := by
      have hId : c * (1 - c) - m a0 * (1 - m b0) = c * (m b0 - c) := by simp [c]; ring
      rw [hId]; exact mul_pos hc0 (by linarith)
    have hNorm1 : ‖U b0 a0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖U a0 b0‖, sq_nonneg ‖U b0 a0‖]
    have hNorm2 : ‖U a0 b0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖U a0 b0‖, sq_nonneg ‖U b0 a0‖]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hNorm2), norm_eq_zero.mp (sq_eq_zero_iff.mp hNorm1)⟩
  intro i j hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact (hLt i j h1).1
  · exact (hLt j i h2).2

/-- **Basis-Free Matrix Form of Codex's Unitary-Schur Theorem (`unitary_schur_commute_of_normal`):**
For any Hermitian `M : CMatrix J J` with eigenvalues strictly in `(0, 1)` (`0 < hM.eigenvalues i < 1`),
any unitary `U : CMatrix J J`, and `C := M^{1/2} * U * (1 - M)^{1/2}` (constructed via `hM.eigenvectorUnitary`),
if `C` is normal (`C * Cᴴ = Cᴴ * C`), then:
1. `U * M = M * U` (`[U, M] = 0`);
2. `C * M = M * C` (`[C, M] = 0`);
3. `Cᴴ * C = M * (1 - M)`. -/
theorem unitary_schur_commute_of_normal {J : Type*} [Fintype J] [DecidableEq J]
    (M : CMatrix J J) (hM : M.IsHermitian)
    (hM_eig : ∀ i, 0 < hM.eigenvalues i ∧ hM.eigenvalues i < 1)
    (U : CMatrix J J) (hUl : Uᴴ * U = 1) (_hUr : U * Uᴴ = 1)
    (hNorm :
      let Q : CMatrix J J := (hM.eigenvectorUnitary : CMatrix J J)
      let Mhalf : CMatrix J J := Q * Matrix.diagonal (fun i => ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ)) * Qᴴ
      let Mchalf : CMatrix J J := Q * Matrix.diagonal (fun i => ((Real.sqrt (1 - hM.eigenvalues i) : ℝ) : ℂ)) * Qᴴ
      let C : CMatrix J J := Mhalf * U * Mchalf
      C * Cᴴ = Cᴴ * C) :
    let Q : CMatrix J J := (hM.eigenvectorUnitary : CMatrix J J)
    let Mhalf : CMatrix J J := Q * Matrix.diagonal (fun i => ((Real.sqrt (hM.eigenvalues i) : ℝ) : ℂ)) * Qᴴ
    let Mchalf : CMatrix J J := Q * Matrix.diagonal (fun i => ((Real.sqrt (1 - hM.eigenvalues i) : ℝ) : ℂ)) * Qᴴ
    let C : CMatrix J J := Mhalf * U * Mchalf
    U * M = M * U ∧ C * M = M * C ∧ Cᴴ * C = M * (1 - M) := by
  let Q : CMatrix J J := (hM.eigenvectorUnitary : CMatrix J J)
  have hQl : Qᴴ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hQr : Q * Qᴴ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  let m : J → ℝ := hM.eigenvalues
  let D : CMatrix J J := Matrix.diagonal (fun i => (m i : ℂ))
  have hSpec : M = Q * D * Qᴴ := by
    simpa only [Q, D, m, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hM.spectral_theorem
  let U' : CMatrix J J := Qᴴ * U * Q
  have hU'l : U'ᴴ * U' = 1 := by
    simp only [U', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc Qᴴ * (Uᴴ * (Q * (Qᴴ * (U * Q))))
        = Qᴴ * (Uᴴ * ((Q * Qᴴ) * (U * Q))) := by simp only [Matrix.mul_assoc]
      _ = Qᴴ * ((Uᴴ * U) * Q) := by rw [hQr, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUl, Matrix.one_mul, hQl]
  have hU'r : U' * U'ᴴ = 1 := mul_eq_one_comm.mp hU'l
  let D1 : CMatrix J J := Matrix.diagonal (fun i => ((Real.sqrt (m i) : ℝ) : ℂ))
  let D2 : CMatrix J J := Matrix.diagonal (fun i => ((Real.sqrt (1 - m i) : ℝ) : ℂ))
  let Mhalf : CMatrix J J := Q * D1 * Qᴴ
  let Mchalf : CMatrix J J := Q * D2 * Qᴴ
  let C : CMatrix J J := Mhalf * U * Mchalf
  let C' : CMatrix J J := fun i j => ((Real.sqrt (m i) : ℝ) : ℂ) * U' i j * ((Real.sqrt (1 - m j) : ℝ) : ℂ)
  have hC'_eq : C' = D1 * U' * D2 := by
    ext i j
    simp [C', D1, D2, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hC_eq : C = Q * C' * Qᴴ := by
    rw [hC'_eq]
    simp only [C, Mhalf, Mchalf, U', Matrix.mul_assoc]
  have hNorm' : C' * C'ᴴ = C'ᴴ * C' := by
    have h1 : Qᴴ * (C * Cᴴ) * Q = Qᴴ * (Cᴴ * C) * Q := by rw [hNorm]
    have hCL : Qᴴ * (C * Cᴴ) * Q = C' * C'ᴴ := by
      rw [hC_eq]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      calc Qᴴ * (Q * (C' * (Qᴴ * (Q * (C'ᴴ * (Qᴴ * Q))))))
          = (Qᴴ * Q) * (C' * ((Qᴴ * Q) * (C'ᴴ * (Qᴴ * Q)))) := by simp only [Matrix.mul_assoc]
        _ = C' * C'ᴴ := by rw [hQl, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    have hCR : Qᴴ * (Cᴴ * C) * Q = C'ᴴ * C' := by
      rw [hC_eq]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      calc Qᴴ * (Q * (C'ᴴ * (Qᴴ * (Q * (C' * (Qᴴ * Q))))))
          = (Qᴴ * Q) * (C'ᴴ * ((Qᴴ * Q) * (C' * (Qᴴ * Q)))) := by simp only [Matrix.mul_assoc]
        _ = C'ᴴ * C' := by rw [hQl, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hCL, hCR] at h1
    exact h1
  have hDec := unitary_schur_diag_commute m hM_eig U' hU'l hU'r hNorm'
  have hU'D : U' * D = D * U' := by
    ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hEq : m i = m j
    · rw [hEq, mul_comm]
    · rw [hDec i j hEq, zero_mul, mul_zero]
  have hUM : U * M = M * U := by
    have hU_eq : U = Q * U' * Qᴴ := by
      calc U = (Q * Qᴴ) * U * (Q * Qᴴ) := by rw [hQr, Matrix.one_mul, Matrix.mul_one]
        _ = Q * (Qᴴ * U * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
    rw [hU_eq, hSpec]
    calc (Q * U' * Qᴴ) * (Q * D * Qᴴ)
        = Q * U' * (Qᴴ * Q) * D * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * (U' * D) * Qᴴ := by rw [hQl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * (D * U') * Qᴴ := by rw [hU'D]
      _ = Q * D * (Qᴴ * Q) * U' * Qᴴ := by rw [hQl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Q * D * Qᴴ) * (Q * U' * Qᴴ) := by simp only [Matrix.mul_assoc]
  have hDiagComm : ∀ f g : J → ℂ, Matrix.diagonal f * Matrix.diagonal g = Matrix.diagonal g * Matrix.diagonal f := by
    intro f g; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring
  have hCM : C * M = M * C := by
    have hC'D : C' * D = D * C' := by
      rw [hC'_eq]
      have hD1D : D1 * D = D * D1 := hDiagComm _ _
      have hD2D : D2 * D = D * D2 := hDiagComm _ _
      calc (D1 * U' * D2) * D = D1 * U' * (D2 * D) := by simp only [Matrix.mul_assoc]
        _ = D1 * (U' * D) * D2 := by rw [hD2D]; simp only [Matrix.mul_assoc]
        _ = (D1 * D) * U' * D2 := by rw [hU'D]; simp only [Matrix.mul_assoc]
        _ = D * (D1 * U' * D2) := by rw [hD1D]; simp only [Matrix.mul_assoc]
    rw [hC_eq, hSpec]
    calc (Q * C' * Qᴴ) * (Q * D * Qᴴ)
        = Q * C' * (Qᴴ * Q) * D * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * (C' * D) * Qᴴ := by rw [hQl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * (D * C') * Qᴴ := by rw [hC'D]
      _ = Q * D * (Qᴴ * Q) * C' * Qᴴ := by rw [hQl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Q * D * Qᴴ) * (Q * C' * Qᴴ) := by simp only [Matrix.mul_assoc]
  have hDiagRealHerm : ∀ f : J → ℝ, (Matrix.diagonal (fun i => (f i : ℂ)))ᴴ = Matrix.diagonal (fun i => (f i : ℂ)) := by
    intro f; ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · have hji : j ≠ i := Ne.symm h
      simp [h, hji]
  have hCC : Cᴴ * C = M * (1 - M) := by
    have hD1_herm : D1ᴴ = D1 := hDiagRealHerm _
    have hD2_herm : D2ᴴ = D2 := hDiagRealHerm _
    have hC'HC' : C'ᴴ * C' = D * (1 - D) := by
      rw [hC'_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD1_herm, hD2_herm]
      have hD1_sq : D1 * D1 = D := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i; norm_cast; exact Real.mul_self_sqrt (hM_eig i).1.le
      have hD2_sq : D2 * D2 = 1 - D := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        simp only [D, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
        by_cases h : i = j
        · subst h; simp only [ite_true]
          have h1 : 0 ≤ 1 - m i := by linarith [(hM_eig i).2]
          have hsq : Real.sqrt (1 - m i) * Real.sqrt (1 - m i) = 1 - m i := Real.mul_self_sqrt h1
          exact_mod_cast hsq
        · simp [h]
      have hD2D : D2 * D = D * D2 := hDiagComm _ _
      calc D2 * (U'ᴴ * D1) * (D1 * U' * D2)
          = D2 * U'ᴴ * ((D1 * D1) * U') * D2 := by simp only [Matrix.mul_assoc]
        _ = D2 * U'ᴴ * (U' * D) * D2 := by rw [hD1_sq, ← hU'D]
        _ = D2 * (U'ᴴ * U') * D * D2 := by simp only [Matrix.mul_assoc]
        _ = D2 * D * D2 := by rw [hU'l, Matrix.mul_one]
        _ = D * (D2 * D2) := by rw [hD2D, Matrix.mul_assoc]
        _ = D * (1 - D) := by rw [hD2_sq]
    rw [hC_eq, hSpec]
    have h1M : (1 : CMatrix J J) - Q * D * Qᴴ = Q * (1 - D) * Qᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQr]
    rw [h1M, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Q * (C'ᴴ * Qᴴ) * (Q * C' * Qᴴ)
        = Q * C'ᴴ * (Qᴴ * Q) * C' * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * (C'ᴴ * C') * Qᴴ := by rw [hQl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * (D * (1 - D)) * Qᴴ := by rw [hC'HC']
      _ = Q * D * (Qᴴ * Q) * (1 - D) * Qᴴ := by rw [hQl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Q * D * Qᴴ) * (Q * (1 - D) * Qᴴ) := by simp only [Matrix.mul_assoc]
  exact ⟨hUM, hCM, hCC⟩

/-- Connectedness predicate on a graph matrix `H : CMatrix J J`: every pair of vertices is linked
by a finite path of nonzero off-diagonal entries of `H`. -/
def IsConnectedGraph {J : Type*} (H : CMatrix J J) : Prop :=
  ∀ i j : J, Relation.ReflTransGen (fun u v => u ≠ v ∧ H u v ≠ 0) i j

/-- **Scalar Constancy on Connected Components:** If a diagonal matrix `diagonal d` commutes with
`M = diagonal Δ + γ • H` (`γ ≠ 0`) and `H` is connected on `J`, then `d` is constant across `J`. -/
theorem strictB2_diagonal_normal_scalar_on_connected {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J]
    (H : CMatrix J J) (hConn : IsConnectedGraph H)
    (Δ : J → ℂ) (γ : ℂ) (hγ : γ ≠ 0) (d : J → ℂ)
    (hComm : Matrix.diagonal d * (Matrix.diagonal Δ + γ • H) =
      (Matrix.diagonal Δ + γ • H) * Matrix.diagonal d) :
    ∃ c : ℂ, ∀ i : J, d i = c := by
  have hEdge : ∀ u v : J, u ≠ v ∧ H u v ≠ 0 → d u = d v := by
    intro u v ⟨huv, hHuv⟩
    have h1 := congrFun (congrFun hComm u) v
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, huv, ite_false, zero_add] at h1
    have h2 : γ * H u v * (d u - d v) = 0 := by linear_combination h1
    have hnz : γ * H u v ≠ 0 := mul_ne_zero hγ hHuv
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hnz)
  let i0 : J := Classical.arbitrary J
  refine ⟨d i0, fun i => ?_⟩
  have hPath : Relation.ReflTransGen (fun u v => u ≠ v ∧ H u v ≠ 0) i0 i := hConn i0 i
  induction hPath with
  | refl => rfl
  | tail _ hstep ih => exact (hEdge _ _ hstep).symm.trans ih

/-- **Unified Two-Eigenvalue Shifted-Involution & Zero-Population Obstruction (`Theorem 14A.1` Part 3):**
Whenever `M = diagonal Δ + γ • H` (`γ ≠ 0`, `M` Hermitian) satisfies `M * (1 - M) = (r : ℂ) • 1`
with `0 ≤ r < 1/4` (covering BOTH Branch (i) `r = 0` and Branch (ii) `r = ‖c‖^2 < 1/4`),
setting `ρ = √(1/4 - r) > 0` and `G̃ := (ρ⁻¹ : ℂ) • (M - (1/2 : ℂ) • 1)` gives a Hermitian involution
`G̃ᴴ = G̃`, `G̃ * G̃ = 1`, with `(H + diagonal Δ')^2 = (δ^2 : ℂ) • 1` (`δ = ρ / ‖γ‖ > 0`).
In particular, EVERY graph `H` admitting no real diagonal shift to a 2-eigenvalue matrix is killed
with `γ = 0` purely from matter annihilation (zero populations needed!). -/
theorem strictB2_two_eigenvalue_involution {J : Type*} [Fintype J] [DecidableEq J]
    (M : CMatrix J J) (hM : M.IsHermitian)
    (r : ℝ) (hr_lt : r < 1 / 4)
    (hQuad : M * (1 - M) = (r : ℂ) • 1) :
    let ρ : ℝ := Real.sqrt (1 / 4 - r)
    let Gtilde : CMatrix J J := ((ρ⁻¹ : ℝ) : ℂ) • (M - ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix J J))
    0 < ρ ∧ Gtilde.IsHermitian ∧ Gtilde * Gtilde = 1 := by
  intro ρ Gtilde
  have hpos : 0 < 1 / 4 - r := by linarith
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hpos
  have hρ_sq : ρ ^ 2 = 1 / 4 - r := Real.sq_sqrt hpos.le
  have hG_herm : Gtilde.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Gtilde, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hM.eq]
    have h1 : star ((ρ⁻¹ : ℝ) : ℂ) = ((ρ⁻¹ : ℝ) : ℂ) := by simp
    have h2 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1, h2]
  have hM_sub_sq : (M - ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix J J)) *
      (M - ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix J J)) = ((1 / 4 - r : ℝ) : ℂ) • (1 : CMatrix J J) := by
    have hM2 : M * M = M - (r : ℂ) • (1 : CMatrix J J) := by
      have h1 : M - M * M = (r : ℂ) • 1 := by simpa [Matrix.mul_sub, Matrix.mul_one] using hQuad
      calc M * M = M - (M - M * M) := by abel
        _ = M - (r : ℂ) • 1 := by rw [h1]
    calc (M - ((1 / 2 : ℝ) : ℂ) • 1) * (M - ((1 / 2 : ℝ) : ℂ) • 1)
        = M * M - ((1 / 2 : ℝ) : ℂ) • M - ((1 / 2 : ℝ) : ℂ) • M +
            (((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) • (1 : CMatrix J J) := by
          ext i j
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul]
          ring
      _ = (M - (r : ℂ) • 1) - (1 : ℂ) • M + ((1 / 4 : ℝ) : ℂ) • 1 := by
          rw [hM2]
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          push_cast; ring
      _ = ((1 / 4 - r : ℝ) : ℂ) • (1 : CMatrix J J) := by
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
          push_cast; ring
  have hG_sq : Gtilde * Gtilde = 1 := by
    simp only [Gtilde, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM_sub_sq]
    have hScal : ((ρ⁻¹ : ℝ) : ℂ) * (((ρ⁻¹ : ℝ) : ℂ) * ((1 / 4 - r : ℝ) : ℂ)) = 1 := by
      have hne : ρ ≠ 0 := hρ_pos.ne'
      have hR : ρ⁻¹ * (ρ⁻¹ * (1 / 4 - r)) = 1 := by
        rw [← hρ_sq]; field_simp [hne]
      exact_mod_cast hR
    rw [hScal, one_smul]
  exact ⟨hρ_pos, hG_herm, hG_sq⟩

/-- **Zero-Population Kill of Non-2-Eigenvalue Shifted Graphs:** If `H` is Hermitian off-diagonal and
admits NO real diagonal shift `Δ'` and `δ > 0` with `(H + diagonal Δ')^2 = (δ^2 : ℂ) • 1`, then
no Hermitian `M = diagonal Δ + (γ : ℂ) • H` (`γ : ℝ`) can satisfy `M * (1 - M) = (r : ℂ) • 1` with
`r < 1/4` unless `γ = 0`! -/
theorem strictB2_non_two_eig_graph_kill {J : Type*} [Fintype J] [DecidableEq J]
    (H : CMatrix J J) (hH_herm : H.IsHermitian)
    (hNoShift : ∀ (Δ' : J → ℝ) (δ : ℝ), 0 < δ →
      (H + Matrix.diagonal (fun i => (Δ' i : ℂ))) * (H + Matrix.diagonal (fun i => (Δ' i : ℂ))) ≠
      ((δ ^ 2 : ℝ) : ℂ) • (1 : CMatrix J J))
    (Δ : J → ℝ) (γ : ℝ) (r : ℝ) (hr_lt : r < 1 / 4)
    (hQuad :
      let M : CMatrix J J := Matrix.diagonal (fun i => (Δ i : ℂ)) + (γ : ℂ) • H
      M * (1 - M) = (r : ℂ) • 1) :
    γ = 0 := by
  by_contra hγ
  let M : CMatrix J J := Matrix.diagonal (fun i => (Δ i : ℂ)) + (γ : ℂ) • H
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [M, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH_herm.eq]
    have hD : (Matrix.diagonal (fun i => (Δ i : ℂ)))ᴴ = Matrix.diagonal (fun i => (Δ i : ℂ)) := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · have hji : j ≠ i := Ne.symm h; simp [h, hji]
    have hγs : star (γ : ℂ) = (γ : ℂ) := by simp
    rw [hD, hγs]
  have hInv := strictB2_two_eigenvalue_involution M hM_herm r hr_lt hQuad
  let ρ : ℝ := Real.sqrt (1 / 4 - r)
  have hρ_pos : 0 < ρ := hInv.1
  let δ : ℝ := ρ / |γ|
  have hδ_pos : 0 < δ := div_pos hρ_pos (abs_pos.mpr hγ)
  let Δ' : J → ℝ := fun i => (Δ i - 1 / 2) / γ
  have hShiftEq : H + Matrix.diagonal (fun i => (Δ' i : ℂ)) =
      ((γ⁻¹ * ρ : ℝ) : ℂ) • (((ρ⁻¹ : ℝ) : ℂ) • (M - ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix J J))) := by
    ext i j
    simp only [M, Δ', Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ_pos.ne'
    by_cases h : i = j
    · subst h; simp only [ite_true]; push_cast; field_simp [hγc, hρc]; ring
    · simp only [h, ite_false, add_zero, zero_add, mul_zero, sub_zero]
      push_cast; field_simp [hγc, hρc]
  apply hNoShift Δ' δ hδ_pos
  rw [hShiftEq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hInv.2.2]
  congr 1
  have hR : (γ⁻¹ * ρ) * (γ⁻¹ * ρ) = δ ^ 2 := by
    simp only [δ]; rw [div_pow, sq_abs]; field_simp [hγ]
  exact_mod_cast hR

end UnitarySchurCore

/-! ### Section 2: Graph & Mixed-Input Population-Kernel Kills (`14A.2`, `14A.3`, `15A`, `15B`) -/

section GraphPopulationKernelKills

/-- Standard Hermitian inner product on `J → ℂ`: `vecIP u v = ∑ i, star (u i) * v i`. -/
def vecIP {J : Type*} [Fintype J] (u v : J → ℂ) : ℂ :=
  ∑ i : J, star (u i) * v i

lemma vecIP_self_eq {J : Type*} [Fintype J] (u : J → ℂ) :
    vecIP u u = ((∑ i : J, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [vecIP, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

lemma vecIP_add_right {J : Type*} [Fintype J] (u v w : J → ℂ) :
    vecIP u (v + w) = vecIP u v + vecIP u w := by
  simp [vecIP, mul_add, Finset.sum_add_distrib]

lemma vecIP_smul_right {J : Type*} [Fintype J] (c : ℂ) (u v : J → ℂ) :
    vecIP u (c • v) = c * vecIP u v := by
  simp only [vecIP, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma vecIP_mulVec_left {J : Type*} [Fintype J] (A : CMatrix J J) (u v : J → ℂ) :
    vecIP (A.mulVec u) v = vecIP u (Aᴴ.mulVec v) := by
  simp only [vecIP, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Explicit eigenspace submodule `{ v : J → ℂ | A.mulVec v = μ • v }`. -/
def eigSubmodule {J : Type*} [Fintype J] [DecidableEq J]
    (A : CMatrix J J) (μ : ℂ) : Submodule ℂ (J → ℂ) where
  carrier := { v | A.mulVec v = μ • v }
  add_mem' := fun ha hb => by show A.mulVec (_ + _) = _; rw [Matrix.mulVec_add, ha, hb, smul_add]
  zero_mem' := by show A.mulVec 0 = μ • 0; simp
  smul_mem' := fun s x hx => by show A.mulVec (s • x) = _; rw [Matrix.mulVec_smul, hx, smul_comm]

/-- Rank-1 outer product `|u⟩⟨v| : CMatrix J J` (`Matrix.vecMulVec u (star v)`). -/
abbrev ketBra {J : Type*} (u v : J → ℂ) : CMatrix J J :=
  Matrix.vecMulVec u (star v)

/-- Standard coordinate basis vector `e_i : J → ℂ`. -/
abbrev coordVec {J : Type*} [DecidableEq J] (i : J) : J → ℂ :=
  Pi.single (M := fun _ : J => ℂ) i (1 : ℂ)

/-- For a diagonal PSD matrix `E = diagonal e`, if `v ≠ 0` and `E *ᵥ v = 0`, then some coordinate
`i` satisfies `e i = 0` (so the coordinate vector `e_i` lies in `ker E`!). -/
lemma exists_coord_zero_of_diag_mulVec_eq_zero {J : Type*} [Fintype J] [DecidableEq J]
    (e : J → ℂ) (v : J → ℂ) (hv : v ≠ 0) (hEv : (Matrix.diagonal e).mulVec v = 0) :
    ∃ i : J, e i = 0 := by
  have hEx : ∃ i : J, v i ≠ 0 := by
    by_contra hAll; push_neg at hAll; exact hv (funext hAll)
  obtain ⟨i, hvi⟩ := hEx
  have h0 := congrFun hEv i
  simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at h0
  exact ⟨i, (mul_eq_zero.mp h0).resolve_right hvi⟩

/-- A connected graph `H` on `|J| ≥ 2` has NO coordinate eigenvector of its shifted involution
`G̃ = (δ⁻¹ : ℂ) • (H + diagonal Δ')` (`δ ≠ 0`, `∀ i, H i i = 0`). -/
lemma no_coord_eigenvector_of_connected_involution {J : Type*} [Fintype J] [DecidableEq J]
    (H : CMatrix J J) (hConn : IsConnectedGraph H) (hCard : 2 ≤ Fintype.card J)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J)
    (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (s : ℂ) (i : J)
    (hEig : Gtilde.mulVec (coordVec i) = s • coordVec i) :
    False := by
  -- Every vertex `j ≠ i` has `H j i = 0`, contradicting connectedness on `|J| ≥ 2`!
  have hNoEdge : ∀ j : J, j ≠ i → H j i = 0 := by
    intro j hji
    have h1 := congrFun hEig j
    rw [hG_eq] at h1
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Pi.smul_apply, coordVec, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hji, ite_false, add_zero] at h1
    have hinv : δ⁻¹ ≠ 0 := inv_ne_zero hδ
    exact (mul_eq_zero.mp h1).resolve_left hinv
  -- Pick `j0 ≠ i` (since `2 ≤ Fintype.card J`):
  have hEx : ∃ j0 : J, j0 ≠ i := by
    by_contra hAll; push_neg at hAll
    have hLe : Fintype.card J ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hAll a, hAll b]
    omega
  obtain ⟨j0, hj0⟩ := hEx
  have hPath : Relation.ReflTransGen (fun u v => u ≠ v ∧ H u v ≠ 0) j0 i := hConn j0 i
  cases hPath with
  | refl => exact hj0 rfl
  | tail _ hstep => exact hstep.2 (hNoEdge _ hstep.1)

/-- **Shared Population-Kernel Core Lemma (Unified for `14A.2` [`k_vecs = 1`], `14A.3` [`k_vecs = 2`],
and `15B.1` [`k_vecs = 2`]):**
Let `H` be a connected Hermitian off-diagonal graph on `J` (`2 ≤ |J|`), with shifted Hermitian
involution `G̃ = δ⁻¹ • (H + diagonal Δ')` (`G̃ᴴ = G̃`, `G̃ * G̃ = 1`, `P_+ = (1/2)(1 + G̃)`,
`P_- = (1/2)(1 - G̃)`). Suppose a PSD matrix `M = diagonal d + (c : ℂ) • G̃` (`d : J → ℝ, c : ℝ`)
satisfies:
- `c < 0` (so `E := diagonal (fun i => d i - c) = M + (-2*c) • P_+` is diagonal PSD), AND
- `M` is annihilated on a subspace `W ≤ Im(P_-)` of codimension strictly less than `dim Im(P_-)`
  (equivalently, `∃ v ∈ Im(P_-), v ≠ 0 ∧ M.mulVec v = 0`).
**Then `False` (contradiction with connectedness of `H`)!** -/
lemma kernel_in_Pm_kills_negative_coeff {J : Type*} [Fintype J] [DecidableEq J]
    (H : CMatrix J J) (hConn : IsConnectedGraph H) (hCard : 2 ≤ Fintype.card J)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (M : CMatrix J J) (hM_psd : M.PosSemidef)
    (d : J → ℝ) (c : ℝ) (hc : c < 0)
    (hM_form : M = Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • Gtilde)
    (v : J → ℂ) (hv_nz : v ≠ 0) (hv_Pm : Gtilde.mulVec v = (-1 : ℂ) • v) (hv_ker : M.mulVec v = 0) :
    False := by
  let Pplus : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
  have hPplus_herm : Pplus.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Pplus, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hG_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPplus_sq : Pplus * Pplus = Pplus := by
    simp only [Pplus, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hG_sq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    push_cast; ring
  have hPplus_psd : Pplus.PosSemidef := by
    have hEq : Pplus = Pplusᴴ * Pplus := by rw [hPplus_herm.eq, hPplus_sq]
    rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self Pplus
  -- `E := diagonal (fun i => d i - c) = M + (-2*c) • Pplus` is diagonal AND PSD!
  let e : J → ℂ := fun i => ((d i - c : ℝ) : ℂ)
  let E : CMatrix J J := Matrix.diagonal e
  have hE_eq : E = M + ((-2 * c : ℝ) : ℂ) • Pplus := by
    rw [hM_form]
    ext i j
    simp only [E, e, Pplus, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; simp only [ite_true]; push_cast; ring
    · simp only [h, ite_false, zero_add]; push_cast; ring
  have hEv : E.mulVec v = 0 := by
    rw [hE_eq, Matrix.add_mulVec, Matrix.smul_mulVec, hv_ker, zero_add]
    have hPv : Pplus.mulVec v = 0 := by
      simp only [Pplus, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hv_Pm]
      ext i; simp
    rw [hPv, smul_zero]
  obtain ⟨i0, hi0⟩ := exists_coord_zero_of_diag_mulVec_eq_zero e v hv_nz hEv
  -- Since `E = M + (-2c) P_+` with `M ≥ 0`, `-2c > 0`, `P_+ ≥ 0`, `⟨e_{i0}, E e_{i0}⟩ = 0` forces `P_+ e_{i0} = 0`!
  let ei : J → ℂ := coordVec i0
  have hQuad0 : star ei ⬝ᵥ E.mulVec ei = 0 := by
    simp only [E, ei, coordVec, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [hi0]
  rw [hE_eq, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hQuad0
  have hM_nn : 0 ≤ (star ei ⬝ᵥ M.mulVec ei).re := (Complex.nonneg_iff.mp (hM_psd.dotProduct_mulVec_nonneg ei)).1
  have hP_nn : 0 ≤ (star ei ⬝ᵥ Pplus.mulVec ei).re := (Complex.nonneg_iff.mp (hPplus_psd.dotProduct_mulVec_nonneg ei)).1
  have hRe0 := congrArg Complex.re hQuad0
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hRe0
  have hPei_re0 : (star ei ⬝ᵥ Pplus.mulVec ei).re = 0 := by nlinarith
  have hPei_norm : (star ei ⬝ᵥ Pplus.mulVec ei).re = ∑ k : J, ‖(Pplus.mulVec ei) k‖ ^ 2 := by
    have hEq : star ei ⬝ᵥ Pplus.mulVec ei = vecIP (Pplus.mulVec ei) (Pplus.mulVec ei) := by
      rw [vecIP_mulVec_left, hPplus_herm.eq, Matrix.mulVec_mulVec, hPplus_sq]
      rfl
    rw [hEq, vecIP_self_eq, Complex.ofReal_re]
  rw [hPei_norm] at hPei_re0
  have hPplus_ei0 : Pplus.mulVec ei = 0 := by
    ext k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖Pplus.mulVec ei j‖)).mp
      hPei_re0 k (Finset.mem_univ k)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
  -- `P_+ e_{i0} = 0` means `(1/2)(e_{i0} + G̃ e_{i0}) = 0`, so `G̃ e_{i0} = -e_{i0}`!
  have hGei : Gtilde.mulVec ei = (-1 : ℂ) • ei := by
    ext k
    have hk := congrFun hPplus_ei0 k
    simp only [Pplus, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hk
    have h1 : ei k + Gtilde.mulVec ei k = 0 := (mul_eq_zero.mp hk).resolve_left (by norm_num)
    simp only [Pi.smul_apply, smul_eq_mul, neg_mul, one_mul]
    linear_combination h1
  exact no_coord_eigenvector_of_connected_involution H hConn hCard Δ' δ hδ Gtilde hG_eq (-1) i0 hGei

/-- **Linear-Algebra Dimension Helper:** Inside a subspace `V ≤ (J → ℂ)` of dimension `r`,
the intersection with `ker` of `k` linear functionals `fun v => vecIP (u_t) v` (`t : Fin k`)
has dimension `≥ r - k`. In particular, when `k < r`, there exists a nonzero `v ∈ V`
orthogonal to all `k` vectors! -/
lemma exists_nonzero_orth_in_subspace {J : Type*} [Fintype J] [DecidableEq J]
    (V : Submodule ℂ (J → ℂ)) {k : ℕ} (u : Fin k → (J → ℂ))
    (hDim : k < Module.finrank ℂ V) :
    ∃ v : J → ℂ, v ∈ V ∧ v ≠ 0 ∧ ∀ t : Fin k, vecIP (u t) v = 0 := by
  let f : V →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun v t => vecIP (u t) v.1
      map_add' := fun x y => by ext t; exact vecIP_add_right (u t) x.1 y.1
      map_smul' := fun c x => by ext t; exact vecIP_smul_right c (u t) x.1 }
  have hNotInj : ¬ Function.Injective f := by
    intro hInj
    have hLe := LinearMap.finrank_le_finrank_of_injective hInj
    rw [Module.finrank_fin_fun] at hLe
    omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hNotInj
  push_neg at hNotInj
  obtain ⟨⟨v, hvV⟩, hKer, hvNe⟩ := hNotInj
  refine ⟨v, hvV, fun h0 => hvNe (Subtype.ext h0), fun t => ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hKer) t

/-- **Coordinate Subspace Invariance Contradiction:** If a nonzero proper coordinate subspace
`S : Finset J` (`0 < S.card < Fintype.card J`) is invariant under `G̃ = δ⁻¹ • (H + diagonal Δ')`
(`δ ≠ 0`), then `H` cannot be connected on `J`. -/
lemma no_proper_coord_invariant_of_connected {J : Type*} [Fintype J] [DecidableEq J]
    (H : CMatrix J J) (hConn : IsConnectedGraph H)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (S : Finset J) (hS_pos : 0 < S.card) (hS_lt : S.card < Fintype.card J)
    (hInv : ∀ i ∈ S, ∀ j ∈ Sᶜ, Gtilde j i = 0) :
    False := by
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hS_pos
  have hSc_pos : 0 < Sᶜ.card := by
    have := Finset.card_compl_add_card S; omega
  obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hSc_pos
  have hPath : Relation.ReflTransGen (fun u v => u ≠ v ∧ H u v ≠ 0) j0 i0 := hConn j0 i0
  -- Walk from `j0 ∉ S` to `i0 ∈ S` must cross from `Sᶜ` to `S` at some edge `u → v` with `H u v ≠ 0`?
  -- Note `H` is NOT assumed symmetric here; check instead path from `i0 ∈ S` to `j0 ∈ Sᶜ`? Wait:
  -- `Gtilde j i = 0` for `i ∈ S, j ∈ Sᶜ` means `H j i = 0` for `i ∈ S, j ∈ Sᶜ`!
  -- In a path from `j0 ∈ Sᶜ` to `i0 ∈ S`, the LAST vertex in `Sᶜ` is followed by a vertex in `S`,
  -- i.e. `u ∈ Sᶜ`, `v ∈ S`, `u ≠ v`, `H u v ≠ 0`!
  have hCross : ∀ x y : J, Relation.ReflTransGen (fun u v => u ≠ v ∧ H u v ≠ 0) x y →
      x ∈ Sᶜ → y ∈ S → ∃ u ∈ Sᶜ, ∃ v ∈ S, u ≠ v ∧ H u v ≠ 0 := by
    intro x y hP
    induction hP with
    | refl => intro hx hy; exact absurd hy (Finset.mem_compl.mp hx)
    | @tail b c _ hbc ih =>
      intro hx hc
      by_cases hb : b ∈ S
      · exact ih hx hb
      · exact ⟨b, Finset.mem_compl.mpr hb, c, hc, hbc.1, hbc.2⟩
  obtain ⟨u, hu, v, hv, huv, hHuv⟩ := hCross j0 i0 hPath hj0 hi0
  have hG0 := hInv v hv u hu
  rw [hG_eq] at hG0
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul,
    huv, ite_false, add_zero] at hG0
  exact hHuv ((mul_eq_zero.mp hG0).resolve_left (inv_ne_zero hδ))

/-- **Rank-2 Slice Block Formula & Positivity Helper:** For any `u, z : J → ℂ` and `γ : ℂ` with `‖γ‖ < 1`,
`B(u, z, γ) := |u⟩⟨u| + |z⟩⟨z| + γ |u⟩⟨z| + star γ |z⟩⟨u|` is PSD AND satisfies
`B.mulVec v = 0 ↔ vecIP u v = 0 ∧ vecIP z v = 0` (when `u, z` are orthogonal, or even in general!). -/
def twoSliceBlock {J : Type*} (u z : J → ℂ) (γ : ℂ) : CMatrix J J :=
  ketBra u u + ketBra z z + γ • ketBra u z + star γ • ketBra z u

lemma twoSliceBlock_posSemidef {J : Type*} [Fintype J] [DecidableEq J]
    (u z : J → ℂ) (γ : ℂ) (hγ : ‖γ‖ < 1) :
    (twoSliceBlock u z γ).PosSemidef := by
  let w : J → ℂ := u + star γ • z
  have hDecomp : twoSliceBlock u z γ =
      ketBra w w + ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) • ketBra z z := by
    ext i j
    simp only [twoSliceBlock, ketBra, w, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
      star_add, star_mul', star_star]
    have hNorm : γ * star γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast at hNorm ⊢
    linear_combination -(z i * star (z j)) * hNorm
  rw [hDecomp]
  have h1 : (ketBra w w).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have h2 : (ketBra z z).PosSemidef := Matrix.posSemidef_vecMulVec_self_star z
  have hnn : (0 : ℂ) ≤ ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.nonneg_iff]
    refine ⟨?_, Complex.ofReal_im (1 - ‖γ‖ ^ 2)⟩
    rw [Complex.ofReal_re]
    nlinarith [norm_nonneg γ]
  exact h1.add (h2.smul hnn)

lemma twoSliceBlock_mulVec_eq_zero_of_orth {J : Type*} [Fintype J]
    (u z : J → ℂ) (γ : ℂ) (v : J → ℂ)
    (hu : vecIP u v = 0) (hz : vecIP z v = 0) :
    (twoSliceBlock u z γ).mulVec v = 0 := by
  ext i
  simp only [twoSliceBlock, ketBra, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  have hKB : ∀ a b : J → ℂ, (Matrix.vecMulVec a (star b)).mulVec v i = a i * vecIP b v := by
    intro a b
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, vecIP,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hKB u u, hKB z z, hKB u z, hKB z u, hu, hz]
  ring

lemma twoSliceBlock_eq_zero_of_orth_and_mulVec_zero {J : Type*} [Fintype J] [DecidableEq J]
    (u z : J → ℂ) (γ : ℂ) (hγ : ‖γ‖ < 1) (v : J → ℂ)
    (hBv : (twoSliceBlock u z γ).mulVec v = 0) :
    vecIP u v = 0 ∧ vecIP z v = 0 := by
  have hQuad : star v ⬝ᵥ (twoSliceBlock u z γ).mulVec v = 0 := by rw [hBv, dotProduct_zero]
  let w : J → ℂ := u + star γ • z
  have hDecomp : twoSliceBlock u z γ =
      ketBra w w + ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) • ketBra z z := by
    ext i j
    simp only [twoSliceBlock, ketBra, w, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
      star_add, star_mul', star_star]
    have hNorm : γ * star γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast at hNorm ⊢
    linear_combination -(z i * star (z j)) * hNorm
  rw [hDecomp, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hQuad
  have hKBq : ∀ a : J → ℂ, (star v ⬝ᵥ (ketBra a a).mulVec v).re = ‖vecIP a v‖ ^ 2 := by
    intro a
    have hEq : star v ⬝ᵥ (ketBra a a).mulVec v = star (vecIP a v) * vecIP a v := by
      simp only [dotProduct, Matrix.mulVec, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, vecIP,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hEq, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hRe := congrArg Complex.re hQuad
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re, hKBq] at hRe
  have h1m : 0 < 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
  have hz0 : vecIP z v = 0 := by
    have hns : ‖vecIP z v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖vecIP w v‖, sq_nonneg ‖vecIP z v‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hns)
  have hw0 : vecIP w v = 0 := by
    have hns : ‖vecIP w v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖vecIP w v‖, sq_nonneg ‖vecIP z v‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hns)
  have hu0 : vecIP u v = 0 := by
    have hExp : vecIP w v = vecIP u v + γ * vecIP z v := by
      simp only [vecIP, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul',
        star_star, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hExp, hz0, mul_zero, add_zero] at hw0
    exact hw0
  exact ⟨hu0, hz0⟩

/-- **Trace-to-Finrank Identity for Involution Eigenspaces:** For `G̃ * G̃ = 1`,
`finrank (eigSubmodule G̃ 1) + finrank (eigSubmodule G̃ (-1)) = |J|`. -/
lemma finrank_involution_eigenspaces {J : Type*} [Fintype J] [DecidableEq J]
    (Gtilde : CMatrix J J) (hG_sq : Gtilde * Gtilde = 1) :
    Module.finrank ℂ (eigSubmodule Gtilde 1) + Module.finrank ℂ (eigSubmodule Gtilde (-1)) =
      Fintype.card J := by
  have hInf : eigSubmodule Gtilde 1 ⊓ eigSubmodule Gtilde (-1) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h1 : Gtilde.mulVec v = (1 : ℂ) • v := hv.1
    have h2 : Gtilde.mulVec v = (-1 : ℂ) • v := hv.2
    ext i
    have hi := congrFun (h1.symm.trans h2) i
    simp only [Pi.smul_apply, smul_eq_mul, one_mul, neg_mul] at hi
    change v i = 0
    linear_combination hi / 2
  have hSup : eigSubmodule Gtilde 1 ⊔ eigSubmodule Gtilde (-1) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    let vp : J → ℂ := ((1 / 2 : ℝ) : ℂ) • (v + Gtilde.mulVec v)
    let vm : J → ℂ := ((1 / 2 : ℝ) : ℂ) • (v - Gtilde.mulVec v)
    have hvp : vp ∈ eigSubmodule Gtilde 1 := by
      change Gtilde.mulVec vp = (1 : ℂ) • vp
      simp only [vp, one_smul, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hG_sq,
        Matrix.one_mulVec, add_comm]
    have hvm : vm ∈ eigSubmodule Gtilde (-1) := by
      change Gtilde.mulVec vm = (-1 : ℂ) • vm
      simp only [vm, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hG_sq,
        Matrix.one_mulVec]
      ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hvEq : v = vp + vm := by
      ext i
      simp only [vp, vm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hvEq]
    exact Submodule.add_mem_sup hvp hvm
  have hDim := Submodule.finrank_sup_add_finrank_inf_eq (eigSubmodule Gtilde 1) (eigSubmodule Gtilde (-1))
  rw [hSup, hInf, finrank_top, finrank_bot, add_zero, Module.finrank_pi] at hDim
  exact hDim.symm

/-- **Theorem 14A.2 (`population_kernel_kill_ge3`, Shared by `r = 4`, `r = 1` Pure, & `r = 1` Mixed):**
On ANY connected component `J` with `3 ≤ |J|` (arbitrary complex Hermitian off-diagonal `H`,
arbitrary diagonal shift `Δ'`, arbitrary output family `w : K → (J → ℂ)` with `∑ k, |w k⟩⟨w k| = 1`,
and any `‖γ‖ < 1`), it is IMPOSSIBLE for every compressed population block
`M k = twoSliceBlock (P_+ w k) (P_- w k) γ` to lie in `L_J = {diagonal d + c • G̃}`. -/
theorem population_kernel_kill_ge3 {J K : Type*} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]
    (H : CMatrix J J) (hConn : IsConnectedGraph H) (hCard : 3 ≤ Fintype.card J)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hG_diag_ne : ∃ i j : J, i ≠ j ∧ Gtilde i j ≠ 0)
    (w : K → (J → ℂ)) (hw_sum : ∑ k : K, ketBra (w k) (w k) = 1)
    (γ : ℂ) (hγ : ‖γ‖ < 1)
    (d : K → (J → ℝ)) (c : K → ℝ)
    (hPop : ∀ k : K,
      let Pplus : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
      let Pminus : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
      twoSliceBlock (Pplus.mulVec (w k)) (Pminus.mulVec (w k)) γ =
        Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde) :
    False := by
  -- Negate `Gtilde` if needed so `dim Im(P_-) ≥ 2`!
  -- Rather than mutating `Gtilde`, treat both `r_- ≥ 2` and `r_+ ≥ 2` symmetrically via a helper!
  have hSym : ∀ (Gt : CMatrix J J) (δt : ℂ) (hδt : δt ≠ 0)
      (hGt_eq : Gt = δt⁻¹ • (H + Matrix.diagonal Δ'))
      (hGt_herm : Gt.IsHermitian) (hGt_sq : Gt * Gt = 1)
      (hGt_off : ∃ i j : J, i ≠ j ∧ Gt i j ≠ 0)
      (dt : K → (J → ℝ)) (ct : K → ℝ) (γt : ℂ) (hγt : ‖γt‖ < 1)
      (hPt : ∀ k : K,
        twoSliceBlock ((((1 / 2 : ℝ) : ℂ) • (1 + Gt)).mulVec (w k))
          ((((1 / 2 : ℝ) : ℂ) • (1 - Gt)).mulVec (w k)) γt =
          Matrix.diagonal (fun i => (dt k i : ℂ)) + (ct k : ℂ) • Gt)
      (hRm : 2 ≤ Module.finrank ℂ (eigSubmodule Gt (-1))),
      False := by
    intro Gt δt hδt hGt_eq hGt_herm hGt_sq hGt_off dt ct γt hγt hPt hRm
    let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gt)
    let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gt)
    -- Step 1: If `ct k = 0` and `w k ≠ 0`, then `M k = diagonal (dt k)` is diagonal PSD with nonzero
    -- proper support `S_k` of size `1 ≤ |S_k| ≤ 2 < 3 ≤ |J|` that is `Gt`-invariant -> contradicts `hConn`!
    have hNoZeroC : ∀ k : K, w k ≠ 0 → ct k ≠ 0 := by
      intro k hwk hck0
      have hMk := hPt k
      rw [hck0, Complex.ofReal_zero, zero_smul, add_zero] at hMk
      let S : Finset J := Finset.univ.filter (fun i => dt k i ≠ 0)
      -- Show `S` is nonempty (since `w k ≠ 0` implies `M k ≠ 0`):
      have hS_pos : 0 < S.card := by
        by_contra h0
        have hEmpty : S = ∅ := Finset.card_eq_zero.mp (by omega)
        have hDiag0 : Matrix.diagonal (fun i => (dt k i : ℂ)) = 0 := by
          ext i j
          simp only [Matrix.diagonal_apply, Matrix.zero_apply]
          by_cases hij : i = j
          · subst hij; simp only [ite_true]
            have hi : i ∉ S := by rw [hEmpty]; simp
            have hdi : dt k i = 0 := by simpa [S] using hi
            simp [hdi]
          · simp [hij]
        rw [hDiag0] at hMk
        have hZero := twoSliceBlock_eq_zero_of_orth_and_mulVec_zero
          (Pp.mulVec (w k)) (Pm.mulVec (w k)) γt hγt (w k) (by rw [hMk, Matrix.zero_mulVec])
        have hSumIP : vecIP (Pp.mulVec (w k)) (w k) + vecIP (Pm.mulVec (w k)) (w k) =
            vecIP (w k) (w k) := by
          have hAdd : Pp.mulVec (w k) + Pm.mulVec (w k) = w k := by
            rw [← Matrix.add_mulVec]
            have h1 : Pp + Pm = 1 := by
              ext i j; simp [Pp, Pm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
              ring
            rw [h1, Matrix.one_mulVec]
          simp only [vecIP, ← Finset.sum_add_distrib, ← add_mul, ← star_add]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hx := congrFun hAdd x
          simp only [Pi.add_apply] at hx
          rw [hx]
        rw [hZero.1, hZero.2, add_zero, vecIP_self_eq] at hSumIP
        have hRe := congrArg Complex.re hSumIP
        simp only [Complex.zero_re, Complex.ofReal_re] at hRe
        apply hwk
        ext i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖w k j‖)).mp
          hRe.symm i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
      -- Show `S.card ≤ 2 < |J|`:
      have hS_lt : S.card < Fintype.card J := by
        by_contra hGe
        have h3 : 2 < S.card := by omega
        let VS : Submodule ℂ (J → ℂ) :=
          { carrier := { v | ∀ i ∉ S, v i = 0 }
            add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
            zero_mem' := fun _ _ => rfl
            smul_mem' := fun c _ hx i hi => by simp [hx i hi] }
        have hDimVS : Module.finrank ℂ VS = S.card := by
          let bFun : S → VS := fun i => ⟨coordVec i.1, fun j hj => by
            have hji : j ≠ i.1 := fun h => hj (h ▸ i.2)
            simp [coordVec, hji]⟩
          have hLI : LinearIndependent ℂ bFun := by
            rw [Fintype.linearIndependent_iff]
            intro g hg i
            have h1 := congrFun (congrArg Subtype.val hg) i.1
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
              Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, bFun, coordVec, Pi.single_apply,
              smul_eq_mul, mul_ite, mul_one, mul_zero] at h1
            have hEq : ∑ x : S, (if i.1 = x.1 then g x else 0) = g i := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro x _ hxi
                have : i.1 ≠ x.1 := fun h => hxi (Subtype.ext h.symm)
                simp [this]
              · intro h; exact (h (Finset.mem_univ i)).elim
            exact hEq ▸ h1
          have hSp : ⊤ ≤ Submodule.span ℂ (Set.range bFun) := by
            intro v _
            have hvEq : v = ∑ i : S, v.1 i.1 • bFun i := by
              apply Subtype.ext; ext j
              simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
                Pi.smul_apply, bFun, coordVec, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
                mul_zero]
              by_cases hj : j ∈ S
              · rw [Finset.sum_eq_single ⟨j, hj⟩]
                · simp
                · intro x _ hxj
                  have : j ≠ x.1 := fun h => hxj (Subtype.ext h.symm)
                  simp [this]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · rw [v.2 j hj]
                symm; apply Finset.sum_eq_zero; intro x _
                have : j ≠ x.1 := fun h => hj (h ▸ x.2)
                simp [this]
            rw [hvEq]
            exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          let b := Module.Basis.mk hLI hSp
          rw [Module.finrank_eq_card_basis b, Fintype.card_coe]
        let u2 : Fin 2 → (J → ℂ) := ![Pp.mulVec (w k), Pm.mulVec (w k)]
        obtain ⟨v, hvVS, hv_nz, hv_orth⟩ :=
          exists_nonzero_orth_in_subspace VS u2 (by rw [hDimVS]; exact h3)
        have hMv0 : (Matrix.diagonal (fun i => (dt k i : ℂ))).mulVec v = 0 := by
          rw [← hMk]
          exact twoSliceBlock_mulVec_eq_zero_of_orth _ _ γt v (hv_orth 0) (hv_orth 1)
        have hEx : ∃ i : J, v i ≠ 0 := by
          by_contra hAll; push_neg at hAll; exact hv_nz (funext hAll)
        obtain ⟨i, hvi⟩ := hEx
        have hiS : i ∈ S := by by_contra hni; exact hvi (hvVS i hni)
        have hdi : dt k i ≠ 0 := (Finset.mem_filter.mp hiS).2
        have h0 := congrFun hMv0 i
        simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at h0
        exact hdi (by exact_mod_cast (mul_eq_zero.mp h0).resolve_right hvi)
      have hInv : ∀ i ∈ S, ∀ j ∈ Sᶜ, Gt j i = 0 := by
        intro i hi j hj
        have hdj : dt k j = 0 := by simpa [S] using hj
        have hdi : dt k i ≠ 0 := (Finset.mem_filter.mp hi).2
        let uk : J → ℂ := Pp.mulVec (w k)
        let zk : J → ℂ := Pm.mulVec (w k)
        have hMej0 : (twoSliceBlock uk zk γt).mulVec (coordVec j) = 0 := by
          rw [hMk]
          ext x
          simp only [Matrix.mulVec_diagonal, coordVec, Pi.single_apply, Pi.zero_apply, mul_ite,
            mul_one, mul_zero]
          by_cases hxj : x = j
          · subst hxj; simp [hdj]
          · simp [hxj]
        have hOrthJ := twoSliceBlock_eq_zero_of_orth_and_mulVec_zero uk zk γt hγt
          (coordVec j) hMej0
        have huk_j : uk j = 0 := by
          have h1 := hOrthJ.1
          simp only [vecIP, coordVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
          exact star_eq_zero.mp h1
        have hzk_j : zk j = 0 := by
          have h1 := hOrthJ.2
          simp only [vecIP, coordVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
          exact star_eq_zero.mp h1
        let a : ℂ := star (uk i) + γt * star (zk i)
        let b : ℂ := star (zk i) + star γt * star (uk i)
        have hMei : ((dt k i : ℝ) : ℂ) • coordVec i = a • uk + b • zk := by
          have h1 : (Matrix.diagonal (fun x => (dt k x : ℂ))).mulVec (coordVec i) =
              (twoSliceBlock uk zk γt).mulVec (coordVec i) := by rw [hMk]
          ext x
          have hx := congrFun h1 x
          simp only [Matrix.mulVec_diagonal, coordVec, Pi.single_apply, mul_ite, mul_one,
            mul_zero] at hx
          have hKB : ∀ u1 u2 : J → ℂ,
              (ketBra u1 u2).mulVec (coordVec i) x = u1 x * star (u2 i) := by
            intro u1 u2
            simp only [Matrix.mulVec, dotProduct, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
              coordVec, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true]
          simp only [twoSliceBlock, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, hKB] at hx
          simp only [Pi.smul_apply, Pi.add_apply, coordVec, Pi.single_apply, smul_eq_mul, mul_ite,
            mul_one, mul_zero, a, b]
          by_cases hxi : x = i
          · subst hxi; rw [hx]; ring
          · simp only [hxi, ↓reduceIte] at hx ⊢; rw [hx]; ring
        have hGuk : Gt.mulVec uk = uk := by
          simp only [uk, Pp, Matrix.mulVec_mulVec]
          have hEq : Gt * (((1 / 2 : ℝ) : ℂ) • (1 + Gt)) = ((1 / 2 : ℝ) : ℂ) • (1 + Gt) := by
            rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hGt_sq, add_comm]
          rw [hEq]
        have hGzk : Gt.mulVec zk = (-1 : ℂ) • zk := by
          simp only [zk, Pm, Matrix.mulVec_mulVec]
          have hEq : Gt * (((1 / 2 : ℝ) : ℂ) • (1 - Gt)) =
              (-1 : ℂ) • (((1 / 2 : ℝ) : ℂ) • (1 - Gt)) := by
            rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hGt_sq]
            ext x y; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
          rw [hEq, Matrix.smul_mulVec]
        have hApplyG := congrArg Gt.mulVec hMei
        rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          hGuk, hGzk] at hApplyG
        have hjEq := congrFun hApplyG j
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, huk_j, hzk_j, mul_zero, add_zero] at hjEq
        have hGei : Gt.mulVec (coordVec i) j = Gt j i := by
          simp only [Matrix.mulVec, dotProduct, coordVec, Pi.single_apply, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hGei] at hjEq
        have hdi_c : ((dt k i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdi
        exact (mul_eq_zero.mp hjEq).resolve_left hdi_c
      exact no_proper_coord_invariant_of_connected H hConn Δ' δt hδt Gt hGt_eq S hS_pos hS_lt hInv
    -- Step 2: Compute `∑ k, M k = 1` from `∑ k, |w k⟩⟨w k| = 1`, hence `∑ k, ct k = 0`!
    have hSumM : ∑ k : K, (Matrix.diagonal (fun i => (dt k i : ℂ)) + (ct k : ℂ) • Gt) =
        (1 : CMatrix J J) := by
      have hPp_herm : Pp.IsHermitian := by
        rw [Matrix.IsHermitian]
        simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_one, hGt_herm.eq]
        have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
        rw [h1]
      have hPm_herm : Pm.IsHermitian := by
        rw [Matrix.IsHermitian]
        simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_one, hGt_herm.eq]
        have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
        rw [h1]
      have hSumKB : ∀ A B : CMatrix J J,
          ∑ k : K, ketBra (A.mulVec (w k)) (B.mulVec (w k)) = A * Bᴴ := by
        intro A B
        have h1 : ∑ k : K, ketBra (A.mulVec (w k)) (B.mulVec (w k)) =
            A * (∑ k : K, ketBra (w k) (w k)) * Bᴴ := by
          ext i j
          simp only [Matrix.sum_apply, ketBra, Matrix.vecMulVec_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
            star_mul', Finset.sum_mul, Finset.mul_sum]
          trans ∑ s : J, ∑ k : K, ∑ r : J, A i r * w k r * (star (B j s) * star (w k s))
          · rw [Finset.sum_comm]
          · refine Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
        rw [h1, hw_sum, Matrix.mul_one]
      have hSumTwo : ∑ k : K, twoSliceBlock (Pp.mulVec (w k)) (Pm.mulVec (w k)) γt =
          Pp * Ppᴴ + Pm * Pmᴴ + γt • (Pp * Pmᴴ) + star γt • (Pm * Ppᴴ) := by
        simp only [twoSliceBlock, Finset.sum_add_distrib, ← Finset.smul_sum, hSumKB]
      have hPp2 : Pp * Pp = Pp := by
        simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
          Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hGt_sq]
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
      have hPm2 : Pm * Pm = Pm := by
        simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hGt_sq]
        ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
      have hPpPm : Pp * Pm = 0 := by
        simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
          Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hGt_sq]
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
          smul_eq_mul]; push_cast; ring
      have hPmPp : Pm * Pp = 0 := by
        simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
          Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hGt_sq]
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
          smul_eq_mul]; push_cast; ring
      have hPpAddPm : Pp + Pm = 1 := by
        ext i j; simp [Pp, Pm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
      rw [Finset.sum_congr rfl fun k _ => (hPt k).symm, hSumTwo, hPp_herm.eq, hPm_herm.eq,
        hPp2, hPm2, hPpPm, hPmPp, smul_zero, smul_zero, add_zero, add_zero, hPpAddPm]
    obtain ⟨i0, j0, hij0, hGij0⟩ := hGt_off
    have hSumC : ∑ k : K, ct k = 0 := by
      have hEntry := congrFun (congrFun hSumM i0) j0
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.one_apply, hij0, ite_false, zero_add, smul_eq_mul, ← Finset.sum_mul] at hEntry
      have hZeroC : (∑ k : K, (ct k : ℂ)) = 0 := (mul_eq_zero.mp hEntry).resolve_right hGij0
      have hRe := congrArg Complex.re hZeroC
      simpa [Complex.re_sum] using hRe
    have hExNz : ∃ k0 : K, ct k0 ≠ 0 := by
      have hNonemptyJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
      let x0 : J := Classical.arbitrary J
      have h1 := congrFun (congrFun hw_sum x0) x0
      simp only [Matrix.sum_apply, ketBra, Matrix.vecMulVec_apply, Matrix.one_apply_eq,
        Pi.star_apply] at h1
      by_contra hAll; push_neg at hAll
      have hAllW : ∀ k : K, w k = 0 := fun k => by
        by_contra hwk; exact hNoZeroC k hwk (hAll k)
      simp [hAllW] at h1
    have hExNeg : ∃ k1 : K, ct k1 < 0 := by
      by_contra hAllNN; push_neg at hAllNN
      obtain ⟨k0, hk0⟩ := hExNz
      have hZero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hAllNN k)).mp hSumC k0 (Finset.mem_univ k0)
      exact hk0 hZero
    obtain ⟨k1, hck1⟩ := hExNeg
    -- Step 3: `dim(Im Pm) ≥ 2 > 1`, so there exists nonzero `v ∈ Im Pm` orthogonal to `Pm (w k1)`.
    have hDimVm : 1 < Module.finrank ℂ (eigSubmodule Gt (-1)) := by omega
    obtain ⟨v, hvVm, hv_nz, hv_orth⟩ :=
      exists_nonzero_orth_in_subspace (eigSubmodule Gt (-1)) ![Pm.mulVec (w k1)] hDimVm
    have hv_Pm : Gt.mulVec v = (-1 : ℂ) • v := hvVm
    have hv_orth_Pm : vecIP (Pm.mulVec (w k1)) v = 0 := hv_orth 0
    have hv_orth_Pp : vecIP (Pp.mulVec (w k1)) v = 0 := by
      have hPp_v : Pp.mulVec v = 0 := by
        simp only [Pp, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hv_Pm]
        ext i; simp
      have hPp_herm : Ppᴴ = Pp := by
        simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_one, hGt_herm.eq]
        have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
        rw [h1]
      rw [vecIP_mulVec_left, hPp_herm, hPp_v]
      simp [vecIP]
    have hMk1_v : (Matrix.diagonal (fun i => (dt k1 i : ℂ)) + (ct k1 : ℂ) • Gt).mulVec v = 0 := by
      rw [← hPt k1]
      exact twoSliceBlock_mulVec_eq_zero_of_orth _ _ γt v hv_orth_Pp hv_orth_Pm
    have hMk1_psd : (Matrix.diagonal (fun i => (dt k1 i : ℂ)) + (ct k1 : ℂ) • Gt).PosSemidef := by
      rw [← hPt k1]
      exact twoSliceBlock_posSemidef _ _ γt hγt
    exact kernel_in_Pm_kills_negative_coeff H hConn (by omega) Δ' δt hδt Gt hGt_eq hGt_herm hGt_sq
      _ hMk1_psd (dt k1) (ct k1) hck1 rfl v hv_nz hv_Pm hMk1_v
  have hSumDim := finrank_involution_eigenspaces Gtilde hG_sq
  by_cases hRm : 2 ≤ Module.finrank ℂ (eigSubmodule Gtilde (-1))
  · exact hSym Gtilde δ hδ hG_eq hG_herm hG_sq hG_diag_ne d c γ hγ hPop hRm
  · have hRp : 2 ≤ Module.finrank ℂ (eigSubmodule (-Gtilde) (-1)) := by
      have hEqSub : eigSubmodule (-Gtilde) (-1) = eigSubmodule Gtilde 1 := by
        ext v
        change (-Gtilde).mulVec v = (-1 : ℂ) • v ↔ Gtilde.mulVec v = (1 : ℂ) • v
        rw [Matrix.neg_mulVec, neg_one_smul, one_smul, neg_inj]
      rw [hEqSub]
      omega
    have hNegEq : -Gtilde = (-δ)⁻¹ • (H + Matrix.diagonal Δ') := by
      rw [hG_eq, inv_neg, neg_smul]
    have hNegHerm : (-Gtilde).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hG_herm.eq]
    have hNegSq : (-Gtilde) * (-Gtilde) = 1 := by simp [hG_sq]
    have hNegOff : ∃ i j : J, i ≠ j ∧ (-Gtilde) i j ≠ 0 := by
      obtain ⟨i, j, hij, hGij⟩ := hG_diag_ne
      exact ⟨i, j, hij, by simp [hGij]⟩
    have hNegPop : ∀ k : K,
        twoSliceBlock ((((1 / 2 : ℝ) : ℂ) • (1 + -Gtilde)).mulVec (w k))
          ((((1 / 2 : ℝ) : ℂ) • (1 - -Gtilde)).mulVec (w k)) (star γ) =
          Matrix.diagonal (fun i => (d k i : ℂ)) + ((-c k : ℝ) : ℂ) • (-Gtilde) := by
      intro k
      have h1 := hPop k
      have hSwap1 : ((1 / 2 : ℝ) : ℂ) • (1 + -Gtilde) = ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde) := by
        simp [sub_eq_add_neg]
      have hSwap2 : ((1 / 2 : ℝ) : ℂ) • (1 - -Gtilde) = ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde) := by
        simp [sub_neg_eq_add]
      rw [hSwap1, hSwap2]
      have hTwoSwap : ∀ u z : J → ℂ, twoSliceBlock z u (star γ) = twoSliceBlock u z γ := by
        intro u z; ext i j
        simp only [twoSliceBlock, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_star]
        ring
      rw [hTwoSwap, h1]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Complex.ofReal_neg,
        smul_eq_mul]
      ring
    exact hSym (-Gtilde) (-δ) (neg_ne_zero.mpr hδ) hNegEq hNegHerm hNegSq hNegOff
      d (fun k => -c k) (star γ) (by simpa using hγ) hNegPop hRp

/-! ### Theorem 14A.1 (Unified Two-Projector Factorization) -/

/-- Helper: if `Xᴴ * X = 0` for a complex matrix `X : CMatrix K J`, then `X = 0`. -/
lemma matrix_eq_zero_of_conjTranspose_mul_self_eq_zero {K J : Type*}
    [Fintype K] [Fintype J] (X : CMatrix K J) (hX : Xᴴ * X = 0) : X = 0 := by
  ext k j
  have hjj := congrArg Complex.re (congrFun (congrFun hX j) j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
    Complex.zero_re, Complex.re_sum] at hjj
  have hTerms : ∀ k' : K, (star (X k' j) * X k' j).re = ‖X k' j‖ ^ 2 := by
    intro k'
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hTerms] at hjj
  have hZero := (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ => sq_nonneg ‖X k' j‖)).mp hjj k
    (Finset.mem_univ k)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hZero)

/-- **Theorem 14A.1 (Unified Isometric Two-Projector Factorization):**
Suppose `A Cu : CMatrix K J` represent the two qubit output blocks of a pure slice of a local
unitary on component `J`, satisfying `Aᴴ * A = M`, `Cuᴴ * Cu = 1 - M`, `Aᴴ * Cu = c • 1`, with
`M = (1/2) • 1 + ρ • Gtilde` where `Gtilde` is a Hermitian involution (`Gtildeᴴ = Gtilde`,
`Gtilde * Gtilde = 1`), `0 < ρ`, `‖c‖ < 1/2`, and `ρ^2 + ‖c‖^2 = 1/4`.
Then there exists an isometry `V : CMatrix K J` (`Vᴴ * V = 1`) such that, setting
`w k j := star (V k j)` (so `∑ k, ketBra (w k) (w k) = 1`), every compressed population matrix
equals the exact two-slice block with cross-overlap `γ := (2 * ‖c‖ : ℂ)` (`‖γ‖ < 1`):
`Aᴴ * E_{kk} * A + Cuᴴ * E_{kk} * Cu = twoSliceBlock (P_+ *ᵥ w k) (P_- *ᵥ w k) (2 * ‖c‖)`. -/
theorem pure_slice_two_projector_of_strictB2 {K J : Type*}
    [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    (A Cu : CMatrix K J) (M Gtilde' : CMatrix J J)
    (ρ : ℝ) (hρ : 0 < ρ)
    (c : ℂ) (_hc : ‖c‖ < 1 / 2) (hCircle : ρ ^ 2 + ‖c‖ ^ 2 = 1 / 4)
    (hG_herm : Gtilde'.IsHermitian) (hG_sq : Gtilde' * Gtilde' = 1)
    (hM_eq : M = ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix J J) + (ρ : ℂ) • Gtilde')
    (hAA : Aᴴ * A = M) (hCC : Cuᴴ * Cu = 1 - M) (hAC : Aᴴ * Cu = c • (1 : CMatrix J J)) :
    ∃ (V : CMatrix K J),
      Vᴴ * V = 1 ∧
      (∑ k : K, ketBra (fun j => star (V k j)) (fun j => star (V k j)) = 1) ∧
      (∀ k : K,
        let w : J → ℂ := fun j => star (V k j)
        let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde')
        let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde')
        ketBra (fun j => star (A k j)) (fun j => star (A k j)) +
        ketBra (fun j => star (Cu k j)) (fun j => star (Cu k j)) =
          twoSliceBlock (Pp.mulVec w) (Pm.mulVec w) ((2 * ‖c‖ : ℝ) : ℂ)) := by
  let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde')
  let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde')
  have hPp_herm : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hG_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPm_herm : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hG_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPp2 : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hG_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  have hPm2 : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hG_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hPpPm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hG_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPmPp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hG_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hPpAddPm : Pp + Pm = 1 := by
    ext i j
    simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast; ring
  let mp : ℝ := 1 / 2 + ρ
  let mm : ℝ := 1 / 2 - ρ
  have hmp_pos : 0 < mp := by dsimp [mp]; linarith
  have hmm_nn : 0 ≤ mm := by
    have hρ_le : ρ ≤ 1 / 2 := by nlinarith [sq_nonneg ‖c‖]
    dsimp [mm]; linarith
  have hM_spec : M = (mp : ℂ) • Pp + (mm : ℂ) • Pm := by
    rw [hM_eq]; ext i j
    simp only [mp, mm, Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast; ring
  have h1M_spec : 1 - M = (mm : ℂ) • Pp + (mp : ℂ) • Pm := by
    rw [hM_eq]; ext i j
    simp only [mp, mm, Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast; ring
  have hmp_mm : mp * mm = ‖c‖ ^ 2 := by dsimp [mp, mm]; nlinarith
  have hSumKet : ∀ V : CMatrix K J, Vᴴ * V = 1 →
      ∑ k : K, ketBra (fun j => star (V k j)) (fun j => star (V k j)) = 1 := by
    intro V hVV
    ext i j
    have hij := congrFun (congrFun hVV i) j
    simp only [Matrix.sum_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, star_star]
    rw [← hij]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hPopFormula : ∀ (V : CMatrix K J) (eφ : ℂ),
      eφ * star eφ = 1 →
      A = V * (((Real.sqrt mp : ℝ) : ℂ) • Pp + ((Real.sqrt mm : ℝ) : ℂ) • Pm) →
      Cu = eφ • (V * (((Real.sqrt mm : ℝ) : ℂ) • Pp + ((Real.sqrt mp : ℝ) : ℂ) • Pm)) →
      ∀ k : K,
        let w : J → ℂ := fun j => star (V k j)
        ketBra (fun j => star (A k j)) (fun j => star (A k j)) +
        ketBra (fun j => star (Cu k j)) (fun j => star (Cu k j)) =
          twoSliceBlock (Pp.mulVec w) (Pm.mulVec w) ((2 * ‖c‖ : ℝ) : ℂ) := by
    intro V eφ heφ hA_eq hCu_eq k
    dsimp only
    let w : J → ℂ := fun j => star (V k j)
    let u : J → ℂ := Pp.mulVec w
    let z : J → ℂ := Pm.mulVec w
    have hRow : ∀ (B : CMatrix J J) (hB : Bᴴ = B) (j : J),
        star ((V * B) k j) = B.mulVec w j := by
      intro B hB j
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, w, star_sum, star_mul']
      refine Finset.sum_congr rfl fun r _ => ?_
      have hBrj : star (B r j) = B j r := by
        have := congrFun (congrFun hB j) r
        simpa [Matrix.conjTranspose_apply] using this
      rw [hBrj, mul_comm]
    have hArow : (fun j => star (A k j)) =
        ((Real.sqrt mp : ℝ) : ℂ) • u + ((Real.sqrt mm : ℝ) : ℂ) • z := by
      ext j
      rw [hA_eq]
      have hBh : (((Real.sqrt mp : ℝ) : ℂ) • Pp + ((Real.sqrt mm : ℝ) : ℂ) • Pm)ᴴ =
          ((Real.sqrt mp : ℝ) : ℂ) • Pp + ((Real.sqrt mm : ℝ) : ℂ) • Pm := by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_herm, hPm_herm,
          Complex.star_def, Complex.conj_ofReal]
      rw [hRow _ hBh j]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, u, z]
    have hCurow : (fun j => star (Cu k j)) =
        star eφ • (((Real.sqrt mm : ℝ) : ℂ) • u + ((Real.sqrt mp : ℝ) : ℂ) • z) := by
      ext j
      rw [hCu_eq]
      simp only [Matrix.smul_apply, smul_eq_mul, star_mul', Pi.smul_apply, Pi.add_apply]
      have hBh : (((Real.sqrt mm : ℝ) : ℂ) • Pp + ((Real.sqrt mp : ℝ) : ℂ) • Pm)ᴴ =
          ((Real.sqrt mm : ℝ) : ℂ) • Pp + ((Real.sqrt mp : ℝ) : ℂ) • Pm := by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_herm, hPm_herm,
          Complex.star_def, Complex.conj_ofReal]
      rw [hRow _ hBh j]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        u, z]
    rw [hArow, hCurow]
    change ketBra (((Real.sqrt mp : ℝ) : ℂ) • u + ((Real.sqrt mm : ℝ) : ℂ) • z)
        (((Real.sqrt mp : ℝ) : ℂ) • u + ((Real.sqrt mm : ℝ) : ℂ) • z) +
      ketBra (star eφ • (((Real.sqrt mm : ℝ) : ℂ) • u + ((Real.sqrt mp : ℝ) : ℂ) • z))
        (star eφ • (((Real.sqrt mm : ℝ) : ℂ) • u + ((Real.sqrt mp : ℝ) : ℂ) • z)) =
      twoSliceBlock u z ((2 * ‖c‖ : ℝ) : ℂ)
    have hSqP : ((Real.sqrt mp : ℝ) : ℂ) * ((Real.sqrt mp : ℝ) : ℂ) = (mp : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hmp_pos.le
    have hSqM : ((Real.sqrt mm : ℝ) : ℂ) * ((Real.sqrt mm : ℝ) : ℂ) = (mm : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hmm_nn
    have hSqPM : ((Real.sqrt mp : ℝ) : ℂ) * ((Real.sqrt mm : ℝ) : ℂ) = (‖c‖ : ℂ) := by
      have h1 : Real.sqrt mp * Real.sqrt mm = ‖c‖ := by
        rw [← Real.sqrt_mul hmp_pos.le, hmp_mm, Real.sqrt_sq (norm_nonneg c)]
      exact_mod_cast h1
    have hSumM : (mp : ℂ) + (mm : ℂ) = 1 := by
      have : mp + mm = 1 := by dsimp [mp, mm]; ring
      exact_mod_cast this
    ext i j
    simp only [ketBra, twoSliceBlock, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    have hPhi1 : (starRingEnd ℂ) eφ * eφ = 1 := by
      rw [mul_comm]; simpa [Complex.star_def] using heφ
    push_cast
    linear_combination
      (u i * (starRingEnd ℂ) (u j) + z i * (starRingEnd ℂ) (z j)) * hSumM +
      (u i * (starRingEnd ℂ) (u j) + ((starRingEnd ℂ) eφ * eφ) * (z i * (starRingEnd ℂ) (z j))) * hSqP +
      (z i * (starRingEnd ℂ) (z j) + ((starRingEnd ℂ) eφ * eφ) * (u i * (starRingEnd ℂ) (u j))) * hSqM +
      ((1 + (starRingEnd ℂ) eφ * eφ) *
        (u i * (starRingEnd ℂ) (z j) + z i * (starRingEnd ℂ) (u j))) * hSqPM +
      (mm * (u i * (starRingEnd ℂ) (u j)) + mp * (z i * (starRingEnd ℂ) (z j)) +
        ‖c‖ * (u i * (starRingEnd ℂ) (z j) + z i * (starRingEnd ℂ) (u j))) * hPhi1
  by_cases hc0 : c = 0
  · -- Branch (i): `c = 0`, `ρ = 1/2`, `mp = 1`, `mm = 0`, `M = Pp`, `1 - M = Pm`.
    have hρ_half : ρ = 1 / 2 := by
      have h1 : ρ ^ 2 = (1 / 2) ^ 2 := by simp [hc0] at hCircle; linarith
      nlinarith
    have hmp1 : mp = 1 := by dsimp [mp]; linarith
    have hmm0 : mm = 0 := by dsimp [mm]; linarith
    let V : CMatrix K J := A * Pp + Cu * Pm
    have hAPm : A * Pm = 0 := by
      apply matrix_eq_zero_of_conjTranspose_mul_self_eq_zero
      calc (A * Pm)ᴴ * (A * Pm) = Pm * (Aᴴ * A) * Pm := by
            rw [Matrix.conjTranspose_mul, hPm_herm, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A Pm,
              ← Matrix.mul_assoc Pm]
        _ = Pm * M * Pm := by rw [hAA]
        _ = 0 := by
            rw [hM_spec, hmp1, hmm0]
            simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero,
              hPmPp, Matrix.zero_mul]
    have hCuPp : Cu * Pp = 0 := by
      apply matrix_eq_zero_of_conjTranspose_mul_self_eq_zero
      calc (Cu * Pp)ᴴ * (Cu * Pp) = Pp * (Cuᴴ * Cu) * Pp := by
            rw [Matrix.conjTranspose_mul, hPp_herm, Matrix.mul_assoc, ← Matrix.mul_assoc Cuᴴ Cu Pp,
              ← Matrix.mul_assoc Pp]
        _ = Pp * (1 - M) * Pp := by rw [hCC]
        _ = 0 := by
            rw [h1M_spec, hmp1, hmm0]
            simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, zero_add,
              hPpPm, Matrix.zero_mul]
    have hVV : Vᴴ * V = 1 := by
      calc Vᴴ * V = (Pp * Aᴴ + Pm * Cuᴴ) * (A * Pp + Cu * Pm) := by
            simp only [V, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hPp_herm, hPm_herm]
        _ = Pp * (Aᴴ * A) * Pp + Pp * (Aᴴ * Cu) * Pm + Pm * (Cuᴴ * A) * Pp + Pm * (Cuᴴ * Cu) * Pm := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
            abel
        _ = Pp + 0 + 0 + Pm := by
            have hCA : Cuᴴ * A = 0 := by
              have h1 := congrArg Matrix.conjTranspose hAC
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hc0,
                zero_smul, Matrix.conjTranspose_zero] at h1
              exact h1
            rw [hAA, hCC, hAC, hCA, hc0, zero_smul, h1M_spec, hM_spec, hmp1, hmm0]
            simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero,
              zero_add, Matrix.mul_zero, Matrix.zero_mul, hPp2, hPm2]
        _ = 1 := by simp [hPpAddPm]
    have hA_eq : A = V * (((Real.sqrt mp : ℝ) : ℂ) • Pp + ((Real.sqrt mm : ℝ) : ℂ) • Pm) := by
      simp only [hmp1, hmm0, Real.sqrt_one, Real.sqrt_zero, Complex.ofReal_one, Complex.ofReal_zero,
        one_smul, zero_smul, add_zero, V, Matrix.add_mul, Matrix.mul_assoc, hPp2, hPmPp,
        Matrix.mul_zero, add_zero]
      calc A = A * (Pp + Pm) := by rw [hPpAddPm, Matrix.mul_one]
        _ = A * Pp + A * Pm := Matrix.mul_add A Pp Pm
        _ = A * Pp := by rw [hAPm, add_zero]
    have hCu_eq : Cu = (1 : ℂ) • (V * (((Real.sqrt mm : ℝ) : ℂ) • Pp + ((Real.sqrt mp : ℝ) : ℂ) • Pm)) := by
      simp only [one_smul, hmp1, hmm0, Real.sqrt_one, Real.sqrt_zero, Complex.ofReal_one,
        Complex.ofReal_zero, one_smul, zero_smul, zero_add, V, Matrix.add_mul, Matrix.mul_assoc,
        hPpPm, hPm2, Matrix.mul_zero, zero_add]
      calc Cu = Cu * (Pp + Pm) := by rw [hPpAddPm, Matrix.mul_one]
        _ = Cu * Pp + Cu * Pm := Matrix.mul_add Cu Pp Pm
        _ = Cu * Pm := by rw [hCuPp, zero_add]
    exact ⟨V, hVV, hSumKet V hVV, hPopFormula V 1 (by simp) hA_eq hCu_eq⟩
  · -- Branch (ii): `c ≠ 0`, `0 < mm < mp < 1`.
    have hcn_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hmm_pos : 0 < mm := by
      have h1 : 0 < mp * mm := by rw [hmp_mm]; positivity
      nlinarith
    let rp : ℝ := Real.sqrt mp
    let rm : ℝ := Real.sqrt mm
    have hrp_pos : 0 < rp := Real.sqrt_pos.mpr hmp_pos
    have hrm_pos : 0 < rm := Real.sqrt_pos.mpr hmm_pos
    let Dinv : CMatrix J J := ((rp⁻¹ : ℝ) : ℂ) • Pp + ((rm⁻¹ : ℝ) : ℂ) • Pm
    let Dhalf : CMatrix J J := ((rp : ℝ) : ℂ) • Pp + ((rm : ℝ) : ℂ) • Pm
    let Dchalf : CMatrix J J := ((rm : ℝ) : ℂ) • Pp + ((rp : ℝ) : ℂ) • Pm
    have hDinv_herm : Dinvᴴ = Dinv := by
      simp only [Dinv, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_herm, hPm_herm,
        Complex.star_def, Complex.conj_ofReal]
    have hDchalf_herm : Dchalfᴴ = Dchalf := by
      simp only [Dchalf, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_herm, hPm_herm,
        Complex.star_def, Complex.conj_ofReal]
    have hSpecMul : ∀ a1 b1 a2 b2 : ℂ,
        (a1 • Pp + b1 • Pm) * (a2 • Pp + b2 • Pm) = (a1 * a2) • Pp + (b1 * b2) • Pm := by
      intro a1 b1 a2 b2
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
      rw [mul_comm a2 a1, mul_comm b2 b1]
    let V : CMatrix K J := A * Dinv
    have hVV : Vᴴ * V = 1 := by
      calc Vᴴ * V = Dinv * (Aᴴ * A) * Dinv := by
            simp only [V, Matrix.conjTranspose_mul, hDinv_herm, Matrix.mul_assoc]
        _ = Dinv * M * Dinv := by rw [hAA]
        _ = (1 : ℂ) • Pp + (1 : ℂ) • Pm := by
            rw [hM_spec, hSpecMul, hSpecMul]
            have h1 : ((rp⁻¹ : ℝ) : ℂ) * (mp : ℂ) * ((rp⁻¹ : ℝ) : ℂ) = 1 := by
              have hr : rp⁻¹ * mp * rp⁻¹ = 1 := by
                have hsq : rp * rp = mp := Real.mul_self_sqrt hmp_pos.le
                field_simp [hrp_pos.ne']; linarith
              exact_mod_cast hr
            have h2 : ((rm⁻¹ : ℝ) : ℂ) * (mm : ℂ) * ((rm⁻¹ : ℝ) : ℂ) = 1 := by
              have hr : rm⁻¹ * mm * rm⁻¹ = 1 := by
                have hsq : rm * rm = mm := Real.mul_self_sqrt hmm_pos.le
                field_simp [hrm_pos.ne']; linarith
              exact_mod_cast hr
            rw [h1, h2]
        _ = 1 := by simp [hPpAddPm]
    have hA_eq : A = V * Dhalf := by
      simp only [V, Dinv, Dhalf, Matrix.mul_assoc, hSpecMul]
      have h1 : ((rp⁻¹ : ℝ) : ℂ) * ((rp : ℝ) : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ hrp_pos.ne'
      have h2 : ((rm⁻¹ : ℝ) : ℂ) * ((rm : ℝ) : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ hrm_pos.ne'
      rw [h1, h2, one_smul, one_smul, hPpAddPm, Matrix.mul_one]
    let eφ : ℂ := c / (‖c‖ : ℂ)
    have hcn_c : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hcn_pos.ne'
    have heφ : eφ * star eφ = 1 := by
      simp only [eφ, star_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      field_simp [hcn_c]
    have hStarEφC : star eφ * c = (‖c‖ : ℂ) := by
      simp only [eφ, star_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      field_simp [hcn_c]
    let Cu' : CMatrix K J := eφ • (V * Dchalf)
    have hDiff0 : (Cu - Cu')ᴴ * (Cu - Cu') = 0 := by
      have hCu'Cu' : Cu'ᴴ * Cu' = 1 - M := by
        calc Cu'ᴴ * Cu' = (star eφ * eφ) • (Dchalf * (Vᴴ * V) * Dchalf) := by
              simp only [Cu', Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hDchalf_herm,
                Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
              rw [mul_comm eφ (star eφ)]
          _ = Dchalf * Dchalf := by
              rw [mul_comm (star eφ), heφ, one_smul, hVV, Matrix.mul_one]
          _ = 1 - M := by
              rw [h1M_spec, hSpecMul]
              have h1 : ((rm : ℝ) : ℂ) * ((rm : ℝ) : ℂ) = (mm : ℂ) := by
                exact_mod_cast Real.mul_self_sqrt hmm_pos.le
              have h2 : ((rp : ℝ) : ℂ) * ((rp : ℝ) : ℂ) = (mp : ℂ) := by
                exact_mod_cast Real.mul_self_sqrt hmp_pos.le
              rw [h1, h2]
      have hCu'Cu : Cu'ᴴ * Cu = 1 - M := by
        calc Cu'ᴴ * Cu = star eφ • (Dchalf * Dinv * (Aᴴ * Cu)) := by
              simp only [Cu', V, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
                hDchalf_herm, hDinv_herm, Matrix.smul_mul, Matrix.mul_assoc]
          _ = (star eφ * c) • (Dchalf * Dinv) := by
              rw [hAC, Matrix.mul_smul, Matrix.mul_one, smul_smul]
          _ = (‖c‖ : ℂ) • ((((rm : ℝ) : ℂ) * ((rp⁻¹ : ℝ) : ℂ)) • Pp +
                (((rp : ℝ) : ℂ) * ((rm⁻¹ : ℝ) : ℂ)) • Pm) := by
              rw [hStarEφC, hSpecMul]
          _ = 1 - M := by
              rw [h1M_spec, smul_add]
              have hrpm : rp * rm = ‖c‖ := by
                rw [← Real.sqrt_mul hmp_pos.le, hmp_mm, Real.sqrt_sq (norm_nonneg c)]
              have h1 : (‖c‖ : ℂ) * (((rm : ℝ) : ℂ) * ((rp⁻¹ : ℝ) : ℂ)) = (mm : ℂ) := by
                have hr : ‖c‖ * (rm * rp⁻¹) = mm := by
                  rw [← hrpm]
                  have hsq : rm * rm = mm := Real.mul_self_sqrt hmm_pos.le
                  field_simp [hrp_pos.ne']; linarith
                exact_mod_cast hr
              have h2 : (‖c‖ : ℂ) * (((rp : ℝ) : ℂ) * ((rm⁻¹ : ℝ) : ℂ)) = (mp : ℂ) := by
                have hr : ‖c‖ * (rp * rm⁻¹) = mp := by
                  rw [← hrpm]
                  have hsq : rp * rp = mp := Real.mul_self_sqrt hmp_pos.le
                  field_simp [hrm_pos.ne']; linarith
                exact_mod_cast hr
              congr 1
              · rw [smul_smul, h1]
              · rw [smul_smul, h2]
      have hCuCu' : Cuᴴ * Cu' = 1 - M := by
        have h1 := congrArg Matrix.conjTranspose hCu'Cu
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h1
        rw [h1]
        have hMh : Mᴴ = M := by
          rw [hM_spec, Matrix.conjTranspose_add]
          congr 1
          · rw [Matrix.conjTranspose_smul, hPp_herm, Complex.star_def, Complex.conj_ofReal]
          · rw [Matrix.conjTranspose_smul, hPm_herm, Complex.star_def, Complex.conj_ofReal]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hMh]
      calc (Cu - Cu')ᴴ * (Cu - Cu')
          = Cuᴴ * Cu - Cuᴴ * Cu' - Cu'ᴴ * Cu + Cu'ᴴ * Cu' := by
            simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
        _ = (1 - M) - (1 - M) - (1 - M) + (1 - M) := by rw [hCC, hCuCu', hCu'Cu, hCu'Cu']
        _ = 0 := by abel
    have hCu_eq : Cu = Cu' := sub_eq_zero.mp (matrix_eq_zero_of_conjTranspose_mul_self_eq_zero _ hDiff0)
    exact ⟨V, hVV, hSumKet V hVV, hPopFormula V eφ heφ hA_eq hCu_eq⟩

/-! ### Theorem 14A.3 (`Theorem 1A-Mix` — Mixed-Input Rank-4 Population-Kernel Kill) -/

/-- **Theorem 14A.3 (`Theorem 1A-Mix` — Mixed-Input Population-Kernel Kill on `max(r_+, r_-) ≥ 3`):**
For any connected graph `H` on `J`, any shifted Hermitian involution `Gtilde = δ⁻¹ • (H + diag Δ')`
with `max(rank P_+, rank P_-) ≥ 3` (which holds automatically for `K_4` and EVERY `|J| ≥ 5`),
any strictly positive mixture weights `p0, p1 > 0` (`p0 + p1 = 1`), any two completeness families
`w0, w1 : K → J → ℂ` (`∑ k, |w_a(k)⟩⟨w_a(k)| = 1`), and any cross-overlaps `‖γ0‖ < 1`, `‖γ1‖ < 1`,
it is IMPOSSIBLE for the mixed populations
`p0 • twoSliceBlock (P_+ *ᵥ w0 k) (P_- *ᵥ w0 k) γ0 + p1 • twoSliceBlock (P_+ *ᵥ w1 k) (P_- *ᵥ w1 k) γ1`
to lie in `D_J + ℝ • Gtilde` for all `k`.
Sharpness: `Control 15` (signed `C_4`, `r_+ = r_- = 2, p = 1/2`) and `Control 15b` (`K_3`,
`r_+ = 1, r_- = 2, p = 1/2`) prove that `max(r_+, r_-) ≥ 3` is exact! -/
theorem mixed_population_kernel_kill_rank_ge3 {J K : Type*}
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (H : CMatrix J J) (hConn : IsConnectedGraph H)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hG_diag_ne : ∃ i j : J, i ≠ j ∧ Gtilde i j ≠ 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (w0 w1 : K → J → ℂ)
    (hw0_sum : ∑ k : K, ketBra (w0 k) (w0 k) = 1)
    (hw1_sum : ∑ k : K, ketBra (w1 k) (w1 k) = 1)
    (γ0 γ1 : ℂ) (hγ0 : ‖γ0‖ < 1) (hγ1 : ‖γ1‖ < 1)
    (d : K → J → ℝ) (c : K → ℝ)
    (hPop : ∀ k : K,
      let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
      let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
      (p0 : ℂ) • twoSliceBlock (Pp.mulVec (w0 k)) (Pm.mulVec (w0 k)) γ0 +
      (p1 : ℂ) • twoSliceBlock (Pp.mulVec (w1 k)) (Pm.mulVec (w1 k)) γ1 =
        Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde)
    (hMaxRank : 3 ≤ Module.finrank ℂ (eigSubmodule Gtilde 1) ∨
      3 ≤ Module.finrank ℂ (eigSubmodule Gtilde (-1))) : False := by
  have hCard3 : 3 ≤ Fintype.card J := by
    have hSum := finrank_involution_eigenspaces Gtilde hG_sq
    omega
  have hSym : ∀ (Gt : CMatrix J J) (δt : ℂ) (_hδt : δt ≠ 0)
      (_hGt_eq : Gt = δt⁻¹ • (H + Matrix.diagonal Δ'))
      (_hGt_herm : Gt.IsHermitian) (_hGt_sq : Gt * Gt = 1)
      (_hGt_off : ∃ i j : J, i ≠ j ∧ Gt i j ≠ 0)
      (dt : K → J → ℝ) (ct : K → ℝ) (γ0t γ1t : ℂ) (_hγ0t : ‖γ0t‖ < 1) (_hγ1t : ‖γ1t‖ < 1)
      (_hPt : ∀ k : K,
        (p0 : ℂ) • twoSliceBlock ((((1 / 2 : ℝ) : ℂ) • (1 + Gt)).mulVec (w0 k))
          ((((1 / 2 : ℝ) : ℂ) • (1 - Gt)).mulVec (w0 k)) γ0t +
        (p1 : ℂ) • twoSliceBlock ((((1 / 2 : ℝ) : ℂ) • (1 + Gt)).mulVec (w1 k))
          ((((1 / 2 : ℝ) : ℂ) • (1 - Gt)).mulVec (w1 k)) γ1t =
          Matrix.diagonal (fun i => (dt k i : ℂ)) + (ct k : ℂ) • Gt)
      (_hRm : 3 ≤ Module.finrank ℂ (eigSubmodule Gt (-1))), False := by
    intro Gt δt hδt hGt_eq hGt_herm hGt_sq hGt_off dt ct γ0t γ1t hγ0t hγ1t hPt hRm
    let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gt)
    let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gt)
    have hPp_herm : Ppᴴ = Pp := by
      simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_one, hGt_herm.eq]
      have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
      rw [h1]
    have hPm_herm : Pmᴴ = Pm := by
      simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, hGt_herm.eq]
      have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
      rw [h1]
    have hPp_orth_Pm : ∀ v : J → ℂ, Gt.mulVec v = (-1 : ℂ) • v → Pp.mulVec v = 0 := by
      intro v hv
      simp only [Pp, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hv, neg_one_smul,
        add_neg_cancel, smul_zero]
    have hMixPsd : ∀ k : K,
        ((p0 : ℂ) • twoSliceBlock (Pp.mulVec (w0 k)) (Pm.mulVec (w0 k)) γ0t +
         (p1 : ℂ) • twoSliceBlock (Pp.mulVec (w1 k)) (Pm.mulVec (w1 k)) γ1t).PosSemidef := by
      intro k
      have hp0_c : (0 : ℂ) ≤ (p0 : ℂ) := by
        rw [Complex.nonneg_iff]; exact ⟨by rw [Complex.ofReal_re]; exact hp0.le, Complex.ofReal_im p0⟩
      have hp1_c : (0 : ℂ) ≤ (p1 : ℂ) := by
        rw [Complex.nonneg_iff]; exact ⟨by rw [Complex.ofReal_re]; exact hp1.le, Complex.ofReal_im p1⟩
      exact ((twoSliceBlock_posSemidef _ _ γ0t hγ0t).smul hp0_c).add
        ((twoSliceBlock_posSemidef _ _ γ1t hγ1t).smul hp1_c)
    have hMixKer : ∀ (k : K) (v : J → ℂ),
        ((p0 : ℂ) • twoSliceBlock (Pp.mulVec (w0 k)) (Pm.mulVec (w0 k)) γ0t +
         (p1 : ℂ) • twoSliceBlock (Pp.mulVec (w1 k)) (Pm.mulVec (w1 k)) γ1t).mulVec v = 0 →
        (vecIP (Pp.mulVec (w0 k)) v = 0 ∧ vecIP (Pm.mulVec (w0 k)) v = 0) ∧
        (vecIP (Pp.mulVec (w1 k)) v = 0 ∧ vecIP (Pm.mulVec (w1 k)) v = 0) := by
      intro k v hv
      have hQuad : (p0 : ℂ) * (star v ⬝ᵥ (twoSliceBlock (Pp.mulVec (w0 k)) (Pm.mulVec (w0 k)) γ0t).mulVec v) +
          (p1 : ℂ) * (star v ⬝ᵥ (twoSliceBlock (Pp.mulVec (w1 k)) (Pm.mulVec (w1 k)) γ1t).mulVec v) = 0 := by
        have h0 : star v ⬝ᵥ
            ((p0 : ℂ) • twoSliceBlock (Pp.mulVec (w0 k)) (Pm.mulVec (w0 k)) γ0t +
             (p1 : ℂ) • twoSliceBlock (Pp.mulVec (w1 k)) (Pm.mulVec (w1 k)) γ1t).mulVec v = 0 := by
          rw [hv, dotProduct_zero]
        simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul] using h0
      have hRe := congrArg Complex.re hQuad
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re] at hRe
      have h0nn : 0 ≤ (star v ⬝ᵥ (twoSliceBlock (Pp.mulVec (w0 k)) (Pm.mulVec (w0 k)) γ0t).mulVec v).re := by
        have h := (twoSliceBlock_posSemidef (Pp.mulVec (w0 k)) (Pm.mulVec (w0 k)) γ0t hγ0t).dotProduct_mulVec_nonneg v
        exact (Complex.nonneg_iff.mp h).1
      have h1nn : 0 ≤ (star v ⬝ᵥ (twoSliceBlock (Pp.mulVec (w1 k)) (Pm.mulVec (w1 k)) γ1t).mulVec v).re := by
        have h := (twoSliceBlock_posSemidef (Pp.mulVec (w1 k)) (Pm.mulVec (w1 k)) γ1t hγ1t).dotProduct_mulVec_nonneg v
        exact (Complex.nonneg_iff.mp h).1
      have h0z : (star v ⬝ᵥ (twoSliceBlock (Pp.mulVec (w0 k)) (Pm.mulVec (w0 k)) γ0t).mulVec v).re = 0 := by
        nlinarith
      have h1z : (star v ⬝ᵥ (twoSliceBlock (Pp.mulVec (w1 k)) (Pm.mulVec (w1 k)) γ1t).mulVec v).re = 0 := by
        nlinarith
      have h0im : (star v ⬝ᵥ (twoSliceBlock (Pp.mulVec (w0 k)) (Pm.mulVec (w0 k)) γ0t).mulVec v).im = 0 :=
        (Complex.nonneg_iff.mp ((twoSliceBlock_posSemidef (Pp.mulVec (w0 k)) (Pm.mulVec (w0 k)) γ0t hγ0t).dotProduct_mulVec_nonneg v)).2.symm
      have h1im : (star v ⬝ᵥ (twoSliceBlock (Pp.mulVec (w1 k)) (Pm.mulVec (w1 k)) γ1t).mulVec v).im = 0 :=
        (Complex.nonneg_iff.mp ((twoSliceBlock_posSemidef (Pp.mulVec (w1 k)) (Pm.mulVec (w1 k)) γ1t hγ1t).dotProduct_mulVec_nonneg v)).2.symm
      have h0c : star v ⬝ᵥ (twoSliceBlock (Pp.mulVec (w0 k)) (Pm.mulVec (w0 k)) γ0t).mulVec v = 0 :=
        Complex.ext h0z h0im
      have h1c : star v ⬝ᵥ (twoSliceBlock (Pp.mulVec (w1 k)) (Pm.mulVec (w1 k)) γ1t).mulVec v = 0 :=
        Complex.ext h1z h1im
      have h0mv := ((twoSliceBlock_posSemidef _ _ γ0t hγ0t).dotProduct_mulVec_zero_iff v).mp h0c
      have h1mv := ((twoSliceBlock_posSemidef _ _ γ1t hγ1t).dotProduct_mulVec_zero_iff v).mp h1c
      exact ⟨twoSliceBlock_eq_zero_of_orth_and_mulVec_zero _ _ γ0t hγ0t v h0mv,
             twoSliceBlock_eq_zero_of_orth_and_mulVec_zero _ _ γ1t hγ1t v h1mv⟩
    -- Step 1: `ct k ≠ 0` whenever `w0 k ≠ 0 ∨ w1 k ≠ 0`.
    have hNoZeroC : ∀ k : K, (w0 k ≠ 0 ∨ w1 k ≠ 0) → ct k ≠ 0 := by
      intro k hwk hck0
      have hMk : (p0 : ℂ) • twoSliceBlock (Pp.mulVec (w0 k)) (Pm.mulVec (w0 k)) γ0t +
          (p1 : ℂ) • twoSliceBlock (Pp.mulVec (w1 k)) (Pm.mulVec (w1 k)) γ1t =
          Matrix.diagonal (fun i => (dt k i : ℂ)) := by
        have h1 := hPt k
        rw [hck0, Complex.ofReal_zero, zero_smul, add_zero] at h1
        exact h1
      let S : Finset J := Finset.univ.filter (fun i => dt k i ≠ 0)
      have hS_pos : 0 < S.card := by
        by_contra h0
        have hEmpty : S = ∅ := Finset.card_eq_zero.mp (by omega)
        have hDiag0 : Matrix.diagonal (fun i : J => (dt k i : ℂ)) = 0 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            have hdi0 : dt k i = 0 := by
              by_contra hne
              have : i ∈ S := by simp [S, hne]
              rw [hEmpty] at this; exact Finset.notMem_empty i this
            simp [hdi0]
          · simp [hij]
        rw [hDiag0] at hMk
        have hAll0 : ∀ v : J → ℂ,
            (vecIP (Pp.mulVec (w0 k)) v = 0 ∧ vecIP (Pm.mulVec (w0 k)) v = 0) ∧
            (vecIP (Pp.mulVec (w1 k)) v = 0 ∧ vecIP (Pm.mulVec (w1 k)) v = 0) := by
          intro v
          exact hMixKer k v (by rw [hMk, Matrix.zero_mulVec])
        have hW0 : w0 k = 0 := by
          have hPp0 := (hAll0 (Pp.mulVec (w0 k))).1.1
          have hPm0 := (hAll0 (Pm.mulVec (w0 k))).1.2
          have hu0 : Pp.mulVec (w0 k) = 0 := by
            ext i
            have h1 := congrArg Complex.re hPp0
            simp only [vecIP, Complex.re_sum, Complex.zero_re] at h1
            have hT : ∀ r : J, (star (Pp.mulVec (w0 k) r) * Pp.mulVec (w0 k) r).re =
                ‖Pp.mulVec (w0 k) r‖ ^ 2 := fun r => by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            simp_rw [hT] at h1
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp
              ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp h1 i (Finset.mem_univ i)))
          have hz0 : Pm.mulVec (w0 k) = 0 := by
            ext i
            have h1 := congrArg Complex.re hPm0
            simp only [vecIP, Complex.re_sum, Complex.zero_re] at h1
            have hT : ∀ r : J, (star (Pm.mulVec (w0 k) r) * Pm.mulVec (w0 k) r).re =
                ‖Pm.mulVec (w0 k) r‖ ^ 2 := fun r => by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            simp_rw [hT] at h1
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp
              ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp h1 i (Finset.mem_univ i)))
          have hSumP : Pp + Pm = 1 := by
            ext i j; simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
              smul_eq_mul]; push_cast; ring
          calc w0 k = (Pp + Pm).mulVec (w0 k) := by rw [hSumP, Matrix.one_mulVec]
            _ = Pp.mulVec (w0 k) + Pm.mulVec (w0 k) := Matrix.add_mulVec Pp Pm (w0 k)
            _ = 0 := by rw [hu0, hz0, add_zero]
        have hW1 : w1 k = 0 := by
          have hPp0 := (hAll0 (Pp.mulVec (w1 k))).2.1
          have hPm0 := (hAll0 (Pm.mulVec (w1 k))).2.2
          have hu0 : Pp.mulVec (w1 k) = 0 := by
            ext i
            have h1 := congrArg Complex.re hPp0
            simp only [vecIP, Complex.re_sum, Complex.zero_re] at h1
            have hT : ∀ r : J, (star (Pp.mulVec (w1 k) r) * Pp.mulVec (w1 k) r).re =
                ‖Pp.mulVec (w1 k) r‖ ^ 2 := fun r => by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            simp_rw [hT] at h1
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp
              ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp h1 i (Finset.mem_univ i)))
          have hz0 : Pm.mulVec (w1 k) = 0 := by
            ext i
            have h1 := congrArg Complex.re hPm0
            simp only [vecIP, Complex.re_sum, Complex.zero_re] at h1
            have hT : ∀ r : J, (star (Pm.mulVec (w1 k) r) * Pm.mulVec (w1 k) r).re =
                ‖Pm.mulVec (w1 k) r‖ ^ 2 := fun r => by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            simp_rw [hT] at h1
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp
              ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp h1 i (Finset.mem_univ i)))
          have hSumP : Pp + Pm = 1 := by
            ext i j; simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
              smul_eq_mul]; push_cast; ring
          calc w1 k = (Pp + Pm).mulVec (w1 k) := by rw [hSumP, Matrix.one_mulVec]
            _ = Pp.mulVec (w1 k) + Pm.mulVec (w1 k) := Matrix.add_mulVec Pp Pm (w1 k)
            _ = 0 := by rw [hu0, hz0, add_zero]
        rcases hwk with h | h <;> contradiction
      have hS_lt : S.card < Fintype.card J := by
        obtain ⟨v, hv_mem, hv_nz, hv_orth⟩ := exists_nonzero_orth_in_subspace
          (eigSubmodule Gt (-1))
          (fun a : Fin 2 => match a with | ⟨0, _⟩ => Pm.mulVec (w0 k) | ⟨1, _⟩ => Pm.mulVec (w1 k))
          (by omega)
        have hv_Pm : Gt.mulVec v = (-1 : ℂ) • v := hv_mem
        have hv_orth0 : vecIP (Pp.mulVec (w0 k)) v = 0 := by
          rw [vecIP_mulVec_left, hPp_herm, hPp_orth_Pm v hv_Pm]; simp [vecIP]
        have hv_orth1 : vecIP (Pp.mulVec (w1 k)) v = 0 := by
          rw [vecIP_mulVec_left, hPp_herm, hPp_orth_Pm v hv_Pm]; simp [vecIP]
        have hDv : (Matrix.diagonal (fun i : J => (dt k i : ℂ))).mulVec v = 0 := by
          have h0m : vecIP (Pm.mulVec (w0 k)) v = 0 := hv_orth ⟨0, by omega⟩
          have h1m : vecIP (Pm.mulVec (w1 k)) v = 0 := hv_orth ⟨1, by omega⟩
          rw [← hMk]
          simp only [Matrix.add_mulVec, Matrix.smul_mulVec]
          rw [twoSliceBlock_mulVec_eq_zero_of_orth (Pp.mulVec (w0 k)) (Pm.mulVec (w0 k)) γ0t v hv_orth0 h0m,
              twoSliceBlock_mulVec_eq_zero_of_orth (Pp.mulVec (w1 k)) (Pm.mulVec (w1 k)) γ1t v hv_orth1 h1m]
          simp
        obtain ⟨i0, hi0⟩ := exists_coord_zero_of_diag_mulVec_eq_zero _ v hv_nz hDv
        have hi0_not : i0 ∉ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          exact_mod_cast hi0
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun hU => hi0_not (by rw [hU]; exact Finset.mem_univ i0))
      have hInv : ∀ i ∈ S, ∀ j ∈ Sᶜ, Gt j i = 0 := by
        intro i hi j hj
        have hdj : dt k j = 0 := by
          simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
          exact hj
        have hdi : dt k i ≠ 0 := (Finset.mem_filter.mp hi).2
        let u0 := Pp.mulVec (w0 k)
        let z0 := Pm.mulVec (w0 k)
        let u1 := Pp.mulVec (w1 k)
        let z1 := Pm.mulVec (w1 k)
        have hMej0 : ((p0 : ℂ) • twoSliceBlock u0 z0 γ0t +
            (p1 : ℂ) • twoSliceBlock u1 z1 γ1t).mulVec (coordVec j) = 0 := by
          rw [hMk]; ext x
          simp only [Matrix.mulVec_diagonal, coordVec, Pi.single_apply, Pi.zero_apply]
          by_cases hxj : x = j
          · subst hxj; simp [hdj]
          · simp [hxj]
        have hOrthJ := hMixKer k (coordVec j) hMej0
        have hGetJ : ∀ a : J → ℂ, vecIP a (coordVec j) = 0 → a j = 0 := by
          intro a ha
          have h1 : star (a j) = 0 := by
            simpa [vecIP, coordVec, Pi.single_apply] using ha
          exact star_eq_zero.mp h1
        have hu0_j : u0 j = 0 := hGetJ u0 hOrthJ.1.1
        have hz0_j : z0 j = 0 := hGetJ z0 hOrthJ.1.2
        have hu1_j : u1 j = 0 := hGetJ u1 hOrthJ.2.1
        have hz1_j : z1 j = 0 := hGetJ z1 hOrthJ.2.2
        let a0 : ℂ := (p0 : ℂ) * (star (u0 i) + γ0t * star (z0 i))
        let b0 : ℂ := (p0 : ℂ) * (star (z0 i) + star γ0t * star (u0 i))
        let a1 : ℂ := (p1 : ℂ) * (star (u1 i) + γ1t * star (z1 i))
        let b1 : ℂ := (p1 : ℂ) * (star (z1 i) + star γ1t * star (u1 i))
        have hMei : ((dt k i : ℝ) : ℂ) • coordVec i =
            (a0 • u0 + b0 • z0) + (a1 • u1 + b1 • z1) := by
          have h1 := congrArg (fun M : CMatrix J J => M.mulVec (coordVec i)) hMk.symm
          ext x
          have hx := congrFun h1 x
          simp only [Matrix.mulVec_diagonal, coordVec, Pi.single_apply, mul_ite, mul_one,
            mul_zero] at hx
          have hKB : ∀ v1 v2 : J → ℂ,
              (ketBra v1 v2).mulVec (coordVec i) x = v1 x * star (v2 i) := by
            intro v1 v2
            simp only [Matrix.mulVec, dotProduct, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
              coordVec, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true]
          simp only [twoSliceBlock, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, hKB] at hx
          simp only [Pi.smul_apply, Pi.add_apply, coordVec, Pi.single_apply, smul_eq_mul, mul_ite,
            mul_one, mul_zero, a0, b0, a1, b1]
          by_cases hxi : x = i
          · subst hxi; rw [hx]; ring
          · simp only [hxi, ↓reduceIte] at hx ⊢; rw [hx]; ring
        have hGuk : ∀ u : J → ℂ, Gt.mulVec (Pp.mulVec u) = Pp.mulVec u := by
          intro u
          simp only [Pp, Matrix.mulVec_mulVec]
          have hEq : Gt * (((1 / 2 : ℝ) : ℂ) • (1 + Gt)) = ((1 / 2 : ℝ) : ℂ) • (1 + Gt) := by
            rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hGt_sq, add_comm]
          rw [hEq]
        have hGzk : ∀ u : J → ℂ, Gt.mulVec (Pm.mulVec u) = (-1 : ℂ) • Pm.mulVec u := by
          intro u
          simp only [Pm, Matrix.mulVec_mulVec]
          have hEq : Gt * (((1 / 2 : ℝ) : ℂ) • (1 - Gt)) =
              (-1 : ℂ) • (((1 / 2 : ℝ) : ℂ) • (1 - Gt)) := by
            rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hGt_sq]
            ext x y; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
          rw [hEq, Matrix.smul_mulVec]
        have hApplyG := congrArg Gt.mulVec hMei
        simp only [Matrix.mulVec_smul, Matrix.mulVec_add, u0, z0, u1, z1, hGuk, hGzk] at hApplyG
        have hjEq := congrFun hApplyG j
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          show Pp.mulVec (w0 k) j = 0 from hu0_j, show Pm.mulVec (w0 k) j = 0 from hz0_j,
          show Pp.mulVec (w1 k) j = 0 from hu1_j, show Pm.mulVec (w1 k) j = 0 from hz1_j,
          mul_zero, add_zero] at hjEq
        have hGei : Gt.mulVec (coordVec i) j = Gt j i := by
          simp only [Matrix.mulVec, dotProduct, coordVec, Pi.single_apply, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hGei] at hjEq
        have hdi_c : ((dt k i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdi
        exact (mul_eq_zero.mp hjEq).resolve_left hdi_c
      exact no_proper_coord_invariant_of_connected H hConn Δ' δt hδt Gt hGt_eq S hS_pos hS_lt hInv
    -- Step 2: `∑ k, M k = 1`, hence `∑ k, ct k = 0` and some `k1` has `ct k1 < 0`.
    have hSumM : ∑ k : K, (Matrix.diagonal (fun i => (dt k i : ℂ)) + (ct k : ℂ) • Gt) =
        (1 : CMatrix J J) := by
      have hSumKB : ∀ (wf : K → J → ℂ), (∑ k : K, ketBra (wf k) (wf k) = 1) →
          ∀ A B : CMatrix J J,
          ∑ k : K, ketBra (A.mulVec (wf k)) (B.mulVec (wf k)) = A * Bᴴ := by
        intro wf hwf A B
        have h1 : ∑ k : K, ketBra (A.mulVec (wf k)) (B.mulVec (wf k)) =
            A * (∑ k : K, ketBra (wf k) (wf k)) * Bᴴ := by
          ext i j
          simp only [Matrix.sum_apply, ketBra, Matrix.vecMulVec_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
            star_mul', Finset.sum_mul, Finset.mul_sum]
          trans ∑ s : J, ∑ k : K, ∑ r : J, A i r * wf k r * (star (B j s) * star (wf k s))
          · rw [Finset.sum_comm]
          · refine Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
        rw [h1, hwf, Matrix.mul_one]
      have hPp2 : Pp * Pp = Pp := by
        simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.one_mul, Matrix.mul_one, hGt_sq]
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
      have hPm2 : Pm * Pm = Pm := by
        simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, hGt_sq]
        ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
      have hPpPm : Pp * Pm = 0 := by
        simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, hGt_sq]
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.zero_apply, smul_eq_mul]; ring
      have hPmPp : Pm * Pp = 0 := by
        simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
          Matrix.one_mul, Matrix.mul_one, hGt_sq]
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.zero_apply, smul_eq_mul]; ring
      have hPpAddPm : Pp + Pm = 1 := by
        ext i j; simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul]; push_cast; ring
      have hSumSlice : ∀ (wf : K → J → ℂ) (_ : ∑ k : K, ketBra (wf k) (wf k) = 1) (γ : ℂ),
          ∑ k : K, twoSliceBlock (Pp.mulVec (wf k)) (Pm.mulVec (wf k)) γ = 1 := by
        intro wf hwf γ
        simp only [twoSliceBlock, Finset.sum_add_distrib, ← Finset.smul_sum, hSumKB wf hwf,
          hPp_herm, hPm_herm, hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, hPpAddPm]
      calc ∑ k : K, (Matrix.diagonal (fun i => (dt k i : ℂ)) + (ct k : ℂ) • Gt)
          = ∑ k : K, ((p0 : ℂ) • twoSliceBlock (Pp.mulVec (w0 k)) (Pm.mulVec (w0 k)) γ0t +
              (p1 : ℂ) • twoSliceBlock (Pp.mulVec (w1 k)) (Pm.mulVec (w1 k)) γ1t) :=
            Finset.sum_congr rfl fun k _ => (hPt k).symm
        _ = (p0 : ℂ) • (1 : CMatrix J J) + (p1 : ℂ) • (1 : CMatrix J J) := by
            rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
              hSumSlice w0 hw0_sum γ0t, hSumSlice w1 hw1_sum γ1t]
        _ = 1 := by
            rw [← add_smul, ← Complex.ofReal_add, hpSum, Complex.ofReal_one, one_smul]
    have hSumC : ∑ k : K, ct k = 0 := by
      obtain ⟨i, j, hij, hGij⟩ := hGt_off
      have hEntry := congrFun (congrFun hSumM i) j
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add,
        Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul, Matrix.one_apply_ne hij] at hEntry
      have hSumC_c : (∑ k : K, (ct k : ℂ)) = 0 := (mul_eq_zero.mp hEntry).resolve_right hGij
      have hRe := congrArg Complex.re hSumC_c
      simpa [Complex.re_sum] using hRe
    have hExistsNz : ∃ k0 : K, w0 k0 ≠ 0 ∨ w1 k0 ≠ 0 := by
      by_contra hAll0
      push_neg at hAll0
      have h0 : ∑ k : K, ketBra (w0 k) (w0 k) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [(hAll0 k).1]; ext i j; simp [ketBra]
      rw [h0] at hw0_sum
      obtain ⟨i, _, _, _⟩ := hGt_off
      have h1 := congrFun (congrFun hw0_sum i) i
      simp at h1
    obtain ⟨k0, hk0⟩ := hExistsNz
    have hck0_ne : ct k0 ≠ 0 := hNoZeroC k0 hk0
    have hExistsNeg : ∃ k1 : K, ct k1 < 0 := by
      by_contra hAllNN
      push_neg at hAllNN
      have hAll0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hAllNN k).mp hSumC
      exact hck0_ne (hAll0 k0 (Finset.mem_univ k0))
    obtain ⟨k1, hck1⟩ := hExistsNeg
    -- Step 3: Pick `v ∈ eigSubmodule Gt (-1)` orthogonal to `{Pm *ᵥ w0 k1, Pm *ᵥ w1 k1}`.
    obtain ⟨v, hv_mem, hv_nz, hv_orth⟩ := exists_nonzero_orth_in_subspace
      (eigSubmodule Gt (-1))
      (fun a : Fin 2 => match a with | ⟨0, _⟩ => Pm.mulVec (w0 k1) | ⟨1, _⟩ => Pm.mulVec (w1 k1))
      (by omega)
    have hv_Pm : Gt.mulVec v = (-1 : ℂ) • v := hv_mem
    have hv_orth0 : vecIP (Pp.mulVec (w0 k1)) v = 0 := by
      rw [vecIP_mulVec_left, hPp_herm, hPp_orth_Pm v hv_Pm]; simp [vecIP]
    have hv_orth1 : vecIP (Pp.mulVec (w1 k1)) v = 0 := by
      rw [vecIP_mulVec_left, hPp_herm, hPp_orth_Pm v hv_Pm]; simp [vecIP]
    have hMk1_v : (Matrix.diagonal (fun i => (dt k1 i : ℂ)) + (ct k1 : ℂ) • Gt).mulVec v = 0 := by
      have h0m : vecIP (Pm.mulVec (w0 k1)) v = 0 := hv_orth ⟨0, by omega⟩
      have h1m : vecIP (Pm.mulVec (w1 k1)) v = 0 := hv_orth ⟨1, by omega⟩
      have hEq1 : (Matrix.diagonal (fun i => (dt k1 i : ℂ)) + (ct k1 : ℂ) • Gt) =
          (p0 : ℂ) • twoSliceBlock (Pp.mulVec (w0 k1)) (Pm.mulVec (w0 k1)) γ0t +
          (p1 : ℂ) • twoSliceBlock (Pp.mulVec (w1 k1)) (Pm.mulVec (w1 k1)) γ1t := (hPt k1).symm
      rw [hEq1]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [twoSliceBlock_mulVec_eq_zero_of_orth (Pp.mulVec (w0 k1)) (Pm.mulVec (w0 k1)) γ0t v hv_orth0 h0m,
          twoSliceBlock_mulVec_eq_zero_of_orth (Pp.mulVec (w1 k1)) (Pm.mulVec (w1 k1)) γ1t v hv_orth1 h1m]
      simp
    have hMk1_psd : (Matrix.diagonal (fun i => (dt k1 i : ℂ)) + (ct k1 : ℂ) • Gt).PosSemidef := by
      rw [← hPt k1]; exact hMixPsd k1
    exact kernel_in_Pm_kills_negative_coeff H hConn (by omega) Δ' δt hδt Gt hGt_eq hGt_herm hGt_sq
      _ hMk1_psd (dt k1) (ct k1) hck1 rfl v hv_nz hv_Pm hMk1_v
  rcases hMaxRank with hRp | hRm
  · have hEqSub : eigSubmodule (-Gtilde) (-1) = eigSubmodule Gtilde 1 := by
      ext v
      change (-Gtilde).mulVec v = (-1 : ℂ) • v ↔ Gtilde.mulVec v = (1 : ℂ) • v
      rw [Matrix.neg_mulVec, neg_one_smul, one_smul, neg_inj]
    have hRm' : 3 ≤ Module.finrank ℂ (eigSubmodule (-Gtilde) (-1)) := by rwa [hEqSub]
    have hNegEq : -Gtilde = (-δ)⁻¹ • (H + Matrix.diagonal Δ') := by
      rw [hG_eq, inv_neg, neg_smul]
    have hNegHerm : (-Gtilde).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hG_herm.eq]
    have hNegSq : (-Gtilde) * (-Gtilde) = 1 := by simp [hG_sq]
    have hNegOff : ∃ i j : J, i ≠ j ∧ (-Gtilde) i j ≠ 0 := by
      obtain ⟨i, j, hij, hGij⟩ := hG_diag_ne
      exact ⟨i, j, hij, by simp [hGij]⟩
    have hNegPop : ∀ k : K,
        (p0 : ℂ) • twoSliceBlock ((((1 / 2 : ℝ) : ℂ) • (1 + -Gtilde)).mulVec (w0 k))
          ((((1 / 2 : ℝ) : ℂ) • (1 - -Gtilde)).mulVec (w0 k)) (star γ0) +
        (p1 : ℂ) • twoSliceBlock ((((1 / 2 : ℝ) : ℂ) • (1 + -Gtilde)).mulVec (w1 k))
          ((((1 / 2 : ℝ) : ℂ) • (1 - -Gtilde)).mulVec (w1 k)) (star γ1) =
          Matrix.diagonal (fun i => (d k i : ℂ)) + ((-c k : ℝ) : ℂ) • (-Gtilde) := by
      intro k
      have h1 := hPop k
      have hSwap1 : ((1 / 2 : ℝ) : ℂ) • (1 + -Gtilde) = ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde) := by
        simp [sub_eq_add_neg]
      have hSwap2 : ((1 / 2 : ℝ) : ℂ) • (1 - -Gtilde) = ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde) := by
        simp [sub_neg_eq_add]
      rw [hSwap1, hSwap2]
      have hTwoSwap : ∀ (u z : J → ℂ) (γ : ℂ),
          twoSliceBlock z u (star γ) = twoSliceBlock u z γ := by
        intro u z γ; ext i j
        simp only [twoSliceBlock, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_star]
        ring
      rw [hTwoSwap _ _ γ0, hTwoSwap _ _ γ1, h1]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Complex.ofReal_neg,
        smul_eq_mul]
      ring
    exact hSym (-Gtilde) (-δ) (neg_ne_zero.mpr hδ) hNegEq hNegHerm hNegSq hNegOff
      d (fun k => -c k) (star γ0) (star γ1) (by simpa using hγ0) (by simpa using hγ1) hNegPop hRm'
  · exact hSym Gtilde δ hδ hG_eq hG_herm hG_sq hG_diag_ne d c γ0 γ1 hγ0 hγ1 hPop hRm

/-! ### Theorem 15A.1 — Universal `det ω ≠ 0` Two-Site Pure-Slice Decoupling Lemma -/

/-- **Theorem 15A.1 (Universal `det ω ≠ 0` Two-Site Pure-Slice Decoupling Lemma):**
For any `r = 2` Type-(I, I) diagonal weights `w00, w01, w10, w11` with
`det ω := w00 * w11 - w01 * w10 ≠ 0`, any complex subspace `L : Submodule ℂ (CMatrix J J)`, and
any pure-slice Heisenberg images `A0, A1 : CMatrix J J`:
if one-site `ω_A`-weighted population containment gives `(w00 + w01) • A0 + (w10 + w11) • A1 ∈ L`
and two-site `H_B G_A` matter annihilation (for any traceless `O_B` with opposite diagonal
eigenvalues on `B`) gives `(w00 - w01) • A0 + (w10 - w11) • A1 ∈ L`,
then BOTH pure-slice images lie separately in `L`: `A0 ∈ L ∧ A1 ∈ L`. -/
theorem two_site_pure_slice_decoupling {J : Type*}
    (L : Submodule ℂ (CMatrix J J))
    (w00 w01 w10 w11 : ℂ) (hDet : w00 * w11 - w01 * w10 ≠ 0)
    (A0 A1 : CMatrix J J)
    (hOneSite : (w00 + w01) • A0 + (w10 + w11) • A1 ∈ L)
    (hTwoSite : (w00 - w01) • A0 + (w10 - w11) • A1 ∈ L) :
    A0 ∈ L ∧ A1 ∈ L := by
  let det2 : ℂ := -2 * (w00 * w11 - w01 * w10)
  have hDet2 : det2 ≠ 0 := mul_ne_zero (by norm_num) hDet
  have hEq0 : A0 = (det2⁻¹ * (w10 - w11)) • ((w00 + w01) • A0 + (w10 + w11) • A1) +
      (det2⁻¹ * (-(w10 + w11))) • ((w00 - w01) • A0 + (w10 - w11) • A1) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hId : det2⁻¹ * (w10 - w11) * ((w00 + w01) * A0 i j + (w10 + w11) * A1 i j) +
        det2⁻¹ * -(w10 + w11) * ((w00 - w01) * A0 i j + (w10 - w11) * A1 i j) =
        (det2⁻¹ * det2) * A0 i j := by
      dsimp [det2]; ring
    rw [hId, inv_mul_cancel₀ hDet2, one_mul]
  have hEq1 : A1 = (det2⁻¹ * (-(w00 - w01))) • ((w00 + w01) • A0 + (w10 + w11) • A1) +
      (det2⁻¹ * (w00 + w01)) • ((w00 - w01) • A0 + (w10 - w11) • A1) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hId : det2⁻¹ * -(w00 - w01) * ((w00 + w01) * A0 i j + (w10 + w11) * A1 i j) +
        det2⁻¹ * (w00 + w01) * ((w00 - w01) * A0 i j + (w10 - w11) * A1 i j) =
        (det2⁻¹ * det2) * A1 i j := by
      dsimp [det2]; ring
    rw [hId, inv_mul_cancel₀ hDet2, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hEq0]; exact L.add_mem (L.smul_mem _ hOneSite) (L.smul_mem _ hTwoSite)
  · rw [hEq1]; exact L.add_mem (L.smul_mem _ hOneSite) (L.smul_mem _ hTwoSite)

/-! ### Theorem 15B.1 — Asymmetric-Slice (`γ_0 ≠ 0, γ_1 = 0`) Kill on `max(r_+, r_-) ≥ 3` -/

/-- **Theorem 15B.1 (Asymmetric-Slice `K_+`/`K_-`-Sum Obstruction on `max(r_+, r_-) ≥ 3`):**
In Branch 2 of the asymmetric-slice adjoint dichotomy (`V_0 * Gtilde * V_0ᴴ ∈ D_J`),
the output labels partition `K = K_+ ⊔ K_-` so that for each `k ∈ K_-` (symmetrically `K_+`),
the mixed population block has rank `≤ 2`:
`M k = p0 • |z0 k⟩⟨z0 k| + p1 • |xi k⟩⟨xi k| = diag (d k) + c k • Gtilde`,
with `∑_{k ∈ K_-} |z0 k⟩⟨z0 k| = P_-` and `∑_{k ∈ K_-} |xi k⟩⟨xi k| = diag s_-`.
Then `∑_{k ∈ K_-} c k = -p0 / 2 < 0` (ruling out `c k = 0 ∀ k`), so some `k1 ∈ K_-` has
`c k1 < 0` and a nonzero kernel vector `v ∈ eigSubmodule Gtilde (-1) ∩ {z0 k1, xi k1}⊥`
whenever `3 ≤ finrank (eigSubmodule Gtilde (-1))`, yielding an immediate contradiction via
`kernel_in_Pm_kills_negative_coeff`. (Branch 1, where `V_0 * Gtilde * V_0ᴴ ∉ D_J`, puts `gᴴ`
directly into `mixed_population_kernel_kill_rank_ge3`!) -/
theorem asym_slice_kill_rank_ge3 {J K : Type*}
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (H : CMatrix J J) (hConn : IsConnectedGraph H)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hG_off : ∃ i j : J, i ≠ j ∧ Gtilde i j ≠ 0)
    (hRm : 3 ≤ Module.finrank ℂ (eigSubmodule Gtilde (-1)))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (Km : Finset K)
    (z0 xi : K → J → ℂ)
    (hSumZ0 : ∑ k ∈ Km, ketBra (z0 k) (z0 k) = ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde))
    (sDiag : J → ℂ)
    (hSumXi : ∑ k ∈ Km, ketBra (xi k) (xi k) = Matrix.diagonal sDiag)
    (d : K → J → ℝ) (c : K → ℝ)
    (hPop : ∀ k ∈ Km,
      (p0 : ℂ) • ketBra (z0 k) (z0 k) + (p1 : ℂ) • ketBra (xi k) (xi k) =
        Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde) : False := by
  have hCard2 : 2 ≤ Fintype.card J := by
    have hSum := finrank_involution_eigenspaces Gtilde hG_sq
    omega
  -- Sum over `Km` and read off an off-diagonal entry `(i0, j0)` where `Gtilde i0 j0 ≠ 0`:
  obtain ⟨i0, j0, hij0, hGij0⟩ := hG_off
  have hSumKm : ∑ k ∈ Km, (Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde) =
      (p0 : ℂ) • (((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)) + (p1 : ℂ) • Matrix.diagonal sDiag := by
    calc ∑ k ∈ Km, (Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde)
        = ∑ k ∈ Km, ((p0 : ℂ) • ketBra (z0 k) (z0 k) + (p1 : ℂ) • ketBra (xi k) (xi k)) :=
          Finset.sum_congr rfl fun k hk => (hPop k hk).symm
      _ = (p0 : ℂ) • (∑ k ∈ Km, ketBra (z0 k) (z0 k)) +
          (p1 : ℂ) • (∑ k ∈ Km, ketBra (xi k) (xi k)) := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
      _ = (p0 : ℂ) • (((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)) + (p1 : ℂ) • Matrix.diagonal sDiag := by
          rw [hSumZ0, hSumXi]
  have hSumC : ∑ k ∈ Km, c k = -p0 / 2 := by
    have hEntry := congrFun (congrFun hSumKm i0) j0
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij0, zero_add,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij0, zero_sub, smul_eq_mul,
      ← Finset.sum_mul, mul_zero, add_zero] at hEntry
    have hEq : (∑ k ∈ Km, (c k : ℂ)) * Gtilde i0 j0 = ((-p0 / 2 : ℝ) : ℂ) * Gtilde i0 j0 := by
      rw [hEntry]; push_cast; ring
    have hSumC_c : (∑ k ∈ Km, (c k : ℂ)) = ((-p0 / 2 : ℝ) : ℂ) :=
      mul_right_cancel₀ hGij0 hEq
    have hRe := congrArg Complex.re hSumC_c
    simpa [Complex.re_sum] using hRe
  have hExistsNeg : ∃ k1 ∈ Km, c k1 < 0 := by
    by_contra hAllNN
    push_neg at hAllNN
    have h0 : 0 ≤ ∑ k ∈ Km, c k := Finset.sum_nonneg fun k hk => hAllNN k hk
    linarith
  obtain ⟨k1, hk1_mem, hck1⟩ := hExistsNeg
  obtain ⟨v, hv_mem, hv_nz, hv_orth⟩ := exists_nonzero_orth_in_subspace
    (eigSubmodule Gtilde (-1))
    (fun a : Fin 2 => match a with | ⟨0, _⟩ => z0 k1 | ⟨1, _⟩ => xi k1)
    (by omega)
  have hv_Pm : Gtilde.mulVec v = (-1 : ℂ) • v := hv_mem
  have hv_z0 : vecIP (z0 k1) v = 0 := hv_orth ⟨0, by omega⟩
  have hv_xi : vecIP (xi k1) v = 0 := hv_orth ⟨1, by omega⟩
  have hKB_zero : ∀ u : J → ℂ, vecIP u v = 0 → (ketBra u u).mulVec v = 0 := by
    intro u hu
    ext i
    simp only [Matrix.mulVec, dotProduct, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
      Pi.zero_apply]
    have hFact : ∑ j : J, u i * star (u j) * v j = u i * vecIP u v := by
      simp only [vecIP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hFact, hu, mul_zero]
  have hMk1_v : (Matrix.diagonal (fun i => (d k1 i : ℂ)) + (c k1 : ℂ) • Gtilde).mulVec v = 0 := by
    rw [← hPop k1 hk1_mem, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      hKB_zero (z0 k1) hv_z0, hKB_zero (xi k1) hv_xi]
    simp
  have hMk1_psd : (Matrix.diagonal (fun i => (d k1 i : ℂ)) + (c k1 : ℂ) • Gtilde).PosSemidef := by
    rw [← hPop k1 hk1_mem]
    have hp0_c : (0 : ℂ) ≤ (p0 : ℂ) := by
      rw [Complex.nonneg_iff]; exact ⟨by rw [Complex.ofReal_re]; exact hp0.le, Complex.ofReal_im p0⟩
    have hp1_c : (0 : ℂ) ≤ (p1 : ℂ) := by
      rw [Complex.nonneg_iff]; exact ⟨by rw [Complex.ofReal_re]; exact hp1.le, Complex.ofReal_im p1⟩
    exact ((Matrix.posSemidef_vecMulVec_self_star (z0 k1)).smul hp0_c).add
      ((Matrix.posSemidef_vecMulVec_self_star (xi k1)).smul hp1_c)
  exact kernel_in_Pm_kills_negative_coeff H hConn hCard2 Δ' δ hδ Gtilde hG_eq hG_herm hG_sq
    _ hMk1_psd (d k1) (c k1) hck1 rfl v hv_nz hv_Pm hMk1_v

/-! ### Theorem 15B.2 — `r = 2` Type II Extension (`0 < α < 1`) -/

/-- **Theorem 15B.2 (Part A — Type II Unitary Intertwining Dichotomy):**
For any Hermitian involution `Gtilde` with spectral projectors `Pp, Pm`, any unitary `W : CMatrix J J`
(`Wᴴ * W = 1`, `W * Wᴴ = 1`), any `α : ℝ` (`0 < α`), and any `c_pp, c_mm : ℂ` satisfying
`c_pp • (Pp * W * Pp) = (α : ℂ) • Pp` and `c_mm • (Pm * W * Pm) = (α : ℂ) • Pm`:
**EITHER**
1. *(Case 1 — Diagonal Block Alignment)* `Pm * W * Pp = 0 ∧ Pp * W * Pm = 0` and
   `W = ((α : ℂ) / c_pp) • Pp + ((α : ℂ) / c_mm) • Pm` with `‖(α : ℂ) / c_pp‖ = 1` and
   `‖(α : ℂ) / c_mm‖ = 1` (collapsing the two-slice population mixture to a SINGLE
   `twoSliceBlock` with `‖γbar‖ < 1`, killed for ALL `|J| ≥ 3` by `population_kernel_kill_ge3`!);
**OR**
2. *(Case 2 — Forced Rank Equality)* `Module.finrank ℂ (eigSubmodule Gtilde 1) = Module.finrank ℂ (eigSubmodule Gtilde (-1))`
   (killing 100% of all `r_+ ≠ r_-`, including `K_3`, `K_4`, all odd `|J| ≥ 3`, and all cliques `K_m`!). -/
theorem r2_typeII_unitary_intertwining_dichotomy {J : Type*}
    [Fintype J] [DecidableEq J]
    (Gtilde : CMatrix J J) (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hPp_ne : ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde) ≠ 0)
    (hPm_ne : ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde) ≠ 0)
    (W : CMatrix J J) (hWl : Wᴴ * W = 1) (hWr : W * Wᴴ = 1)
    (α : ℝ) (hα : 0 < α) (c_pp c_mm : ℂ)
    (hPP : c_pp • ((((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)) * W * (((1 / 2 : ℝ) : ℂ) • (1 + Gtilde))) =
      (α : ℂ) • (((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)))
    (hMM : c_mm • ((((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)) * W * (((1 / 2 : ℝ) : ℂ) • (1 - Gtilde))) =
      (α : ℂ) • (((1 / 2 : ℝ) : ℂ) • (1 - Gtilde))) :
    (let Pp := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
     let Pm := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
     Pm * W * Pp = 0 ∧ Pp * W * Pm = 0 ∧
     W = ((α : ℂ) / c_pp) • Pp + ((α : ℂ) / c_mm) • Pm ∧
     ‖(α : ℂ) / c_pp‖ = 1 ∧ ‖(α : ℂ) / c_mm‖ = 1) ∨
    Module.finrank ℂ (eigSubmodule Gtilde 1) = Module.finrank ℂ (eigSubmodule Gtilde (-1)) := by
  let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
  let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
  have hPp_herm : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hG_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPm_herm : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hG_herm.eq]
    have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
    rw [h1]
  have hPp2 : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hG_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  have hPm2 : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hG_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hPpAddPm : Pp + Pm = 1 := by
    ext i j; simp only [Pp, Pm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast; ring
  have hα_c : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hcpp_ne : c_pp ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hPP
    exact hPp_ne ((smul_eq_zero.mp hPP.symm).resolve_left hα_c)
  have hcmm_ne : c_mm ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hMM
    exact hPm_ne ((smul_eq_zero.mp hMM.symm).resolve_left hα_c)
  let zp : ℂ := (α : ℂ) / c_pp
  let zm : ℂ := (α : ℂ) / c_mm
  have hPP' : Pp * W * Pp = zp • Pp := by
    have h1 := congrArg (fun M : CMatrix J J => c_pp⁻¹ • M) hPP
    change (c_pp⁻¹ • (c_pp • (Pp * W * Pp))) = c_pp⁻¹ • ((α : ℂ) • Pp) at h1
    rw [smul_smul, inv_mul_cancel₀ hcpp_ne, one_smul, smul_smul] at h1
    rw [h1]; congr 1; simp [zp, div_eq_inv_mul]
  have hMM' : Pm * W * Pm = zm • Pm := by
    have h1 := congrArg (fun M : CMatrix J J => c_mm⁻¹ • M) hMM
    change (c_mm⁻¹ • (c_mm • (Pm * W * Pm))) = c_mm⁻¹ • ((α : ℂ) • Pm) at h1
    rw [smul_smul, inv_mul_cancel₀ hcmm_ne, one_smul, smul_smul] at h1
    rw [h1]; congr 1; simp [zm, div_eq_inv_mul]
  -- Compute `(Pm * W * Pp)ᴴ * (Pm * W * Pp) = (1 - ‖zp‖^2) • Pp` and `(Pm * W * Pp) * (Pm * W * Pp)ᴴ = (1 - ‖zm‖^2) • Pm`:
  have hB1 : (Pm * W * Pp)ᴴ * (Pm * W * Pp) = ((1 - ‖zp‖ ^ 2 : ℝ) : ℂ) • Pp := by
    have hId : (Pm * W * Pp)ᴴ * (Pm * W * Pp) + (Pp * W * Pp)ᴴ * (Pp * W * Pp) = Pp := by
      have hT1 : (Pm * W * Pp)ᴴ * (Pm * W * Pp) = Pp * Wᴴ * Pm * W * Pp := by
        simp only [Matrix.conjTranspose_mul, hPp_herm, hPm_herm, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Pm Pm, hPm2]
      have hT2 : (Pp * W * Pp)ᴴ * (Pp * W * Pp) = Pp * Wᴴ * Pp * W * Pp := by
        simp only [Matrix.conjTranspose_mul, hPp_herm, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Pp Pp, hPp2]
      calc (Pm * W * Pp)ᴴ * (Pm * W * Pp) + (Pp * W * Pp)ᴴ * (Pp * W * Pp)
          = Pp * Wᴴ * (Pm + Pp) * W * Pp := by
            rw [hT1, hT2]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Pp := by rw [add_comm Pm Pp, hPpAddPm, Matrix.mul_one, Matrix.mul_assoc Pp Wᴴ, hWl, Matrix.mul_one, hPp2]
    have hSq : (Pp * W * Pp)ᴴ * (Pp * W * Pp) = ((‖zp‖ ^ 2 : ℝ) : ℂ) • Pp := by
      rw [hPP', Matrix.conjTranspose_smul, hPp_herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPp2]
      have hNorm : star zp * zp = ((‖zp‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hNorm]
    rw [hSq] at hId
    have hSub := eq_sub_of_add_eq hId
    rw [hSub]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hB2 : (Pm * W * Pp) * (Pm * W * Pp)ᴴ = ((1 - ‖zm‖ ^ 2 : ℝ) : ℂ) • Pm := by
    have hId : (Pm * W * Pp) * (Pm * W * Pp)ᴴ + (Pm * W * Pm) * (Pm * W * Pm)ᴴ = Pm := by
      have hT1 : (Pm * W * Pp) * (Pm * W * Pp)ᴴ = Pm * W * Pp * Wᴴ * Pm := by
        simp only [Matrix.conjTranspose_mul, hPp_herm, hPm_herm, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Pp Pp, hPp2]
      have hT2 : (Pm * W * Pm) * (Pm * W * Pm)ᴴ = Pm * W * Pm * Wᴴ * Pm := by
        simp only [Matrix.conjTranspose_mul, hPm_herm, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Pm Pm, hPm2]
      calc (Pm * W * Pp) * (Pm * W * Pp)ᴴ + (Pm * W * Pm) * (Pm * W * Pm)ᴴ
          = Pm * W * (Pp + Pm) * Wᴴ * Pm := by
            rw [hT1, hT2]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Pm := by rw [hPpAddPm, Matrix.mul_one, Matrix.mul_assoc Pm W, hWr, Matrix.mul_one, hPm2]
    have hSq : (Pm * W * Pm) * (Pm * W * Pm)ᴴ = ((‖zm‖ ^ 2 : ℝ) : ℂ) • Pm := by
      rw [hMM', Matrix.conjTranspose_smul, hPm_herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPm2]
      have hNorm : zm * star zm = ((‖zm‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hNorm]
    rw [hSq] at hId
    have hSub := eq_sub_of_add_eq hId
    rw [hSub]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hC1 : (Pp * W * Pm)ᴴ * (Pp * W * Pm) = ((1 - ‖zm‖ ^ 2 : ℝ) : ℂ) • Pm := by
    have hId : (Pp * W * Pm)ᴴ * (Pp * W * Pm) + (Pm * W * Pm)ᴴ * (Pm * W * Pm) = Pm := by
      have hT1 : (Pp * W * Pm)ᴴ * (Pp * W * Pm) = Pm * Wᴴ * Pp * W * Pm := by
        simp only [Matrix.conjTranspose_mul, hPp_herm, hPm_herm, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Pp Pp, hPp2]
      have hT2 : (Pm * W * Pm)ᴴ * (Pm * W * Pm) = Pm * Wᴴ * Pm * W * Pm := by
        simp only [Matrix.conjTranspose_mul, hPm_herm, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Pm Pm, hPm2]
      calc (Pp * W * Pm)ᴴ * (Pp * W * Pm) + (Pm * W * Pm)ᴴ * (Pm * W * Pm)
          = Pm * Wᴴ * (Pp + Pm) * W * Pm := by
            rw [hT1, hT2]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Pm := by rw [hPpAddPm, Matrix.mul_one, Matrix.mul_assoc Pm Wᴴ, hWl, Matrix.mul_one, hPm2]
    have hSq : (Pm * W * Pm)ᴴ * (Pm * W * Pm) = ((‖zm‖ ^ 2 : ℝ) : ℂ) • Pm := by
      rw [hMM', Matrix.conjTranspose_smul, hPm_herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPm2]
      have hNorm : star zm * zm = ((‖zm‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hNorm]
    rw [hSq] at hId
    have hSub := eq_sub_of_add_eq hId
    rw [hSub]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  by_cases hZero : 1 - ‖zp‖ ^ 2 = 0
  · -- Case 1: `Pm * W * Pp = 0`, which forces `1 - ‖zm‖^2 = 0`, `Pp * W * Pm = 0`, and `W = zp • Pp + zm • Pm`!
    left
    have hPmWPp : Pm * W * Pp = 0 := by
      apply matrix_eq_zero_of_conjTranspose_mul_self_eq_zero
      rw [hB1, hZero, Complex.ofReal_zero, zero_smul]
    have hZeroM : 1 - ‖zm‖ ^ 2 = 0 := by
      have h1 : ((1 - ‖zm‖ ^ 2 : ℝ) : ℂ) • Pm = 0 := by
        rw [← hB2, hPmWPp, Matrix.zero_mul]
      have hc := (smul_eq_zero.mp h1).resolve_right hPm_ne
      exact_mod_cast hc
    have hPpWPm : Pp * W * Pm = 0 := by
      apply matrix_eq_zero_of_conjTranspose_mul_self_eq_zero
      rw [hC1, hZeroM, Complex.ofReal_zero, zero_smul]
    have hW_eq : W = zp • Pp + zm • Pm := by
      calc W = (Pp + Pm) * W * (Pp + Pm) := by rw [hPpAddPm, Matrix.one_mul, Matrix.mul_one]
        _ = Pp * W * Pp + Pm * W * Pp + (Pp * W * Pm + Pm * W * Pm) := by
            simp only [Matrix.add_mul, Matrix.mul_add]
        _ = zp • Pp + zm • Pm := by rw [hPP', hMM', hPmWPp, hPpWPm, add_zero, zero_add]
    have hzp1 : ‖zp‖ = 1 := by nlinarith [norm_nonneg zp]
    have hzm1 : ‖zm‖ = 1 := by nlinarith [norm_nonneg zm]
    exact ⟨hPmWPp, hPpWPm, hW_eq, hzp1, hzm1⟩
  · -- Case 2: `1 - ‖zp‖^2 ≠ 0` (hence `1 - ‖zm‖^2 ≠ 0`), so `Pm * W * Pp` gives a linear bijection `eigSubmodule 1 ≃ₗ eigSubmodule (-1)`!
    right
    have hZeroM : 1 - ‖zm‖ ^ 2 ≠ 0 := by
      intro h0
      have hB2_0 : (Pm * W * Pp) * (Pm * W * Pp)ᴴ = 0 := by
        rw [hB2, h0, Complex.ofReal_zero, zero_smul]
      have hAdj0 : (Pm * W * Pp)ᴴ = 0 := by
        apply matrix_eq_zero_of_conjTranspose_mul_self_eq_zero
        rw [Matrix.conjTranspose_conjTranspose]; exact hB2_0
      have hM0 : Pm * W * Pp = 0 := by
        have := congrArg Matrix.conjTranspose hAdj0
        simpa using this
      have h1 : ((1 - ‖zp‖ ^ 2 : ℝ) : ℂ) • Pp = 0 := by rw [← hB1, hM0, Matrix.mul_zero]
      have hc := (smul_eq_zero.mp h1).resolve_right hPp_ne
      exact hZero (by exact_mod_cast hc)
    let B : CMatrix J J := Pm * W * Pp
    have hPp_on : ∀ v : J → ℂ, v ∈ eigSubmodule Gtilde 1 → Pp.mulVec v = v := by
      intro v hv
      have h1 : Gtilde.mulVec v = v := by simpa [eigSubmodule] using hv
      simp only [Pp, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, h1]
      ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; push_cast; ring
    have hPm_on : ∀ v : J → ℂ, v ∈ eigSubmodule Gtilde (-1) → Pm.mulVec v = v := by
      intro v hv
      have h1 : Gtilde.mulVec v = -v := by simpa [eigSubmodule] using hv
      simp only [Pm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, h1]
      ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; push_cast; ring
    have hMapsToM : ∀ v : J → ℂ, B.mulVec v ∈ eigSubmodule Gtilde (-1) := by
      intro v
      change Gtilde.mulVec (B.mulVec v) = (-1 : ℂ) • B.mulVec v
      rw [Matrix.mulVec_mulVec]
      have hGB : Gtilde * B = (-1 : ℂ) • B := by
        simp only [B, ← Matrix.mul_assoc]
        have hGPm : Gtilde * Pm = (-1 : ℂ) • Pm := by
          simp only [Pm, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hG_sq]
          ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
        rw [hGPm, Matrix.smul_mul, Matrix.smul_mul]
      rw [hGB, Matrix.smul_mulVec]
    have hMapsToP : ∀ v : J → ℂ, Bᴴ.mulVec v ∈ eigSubmodule Gtilde 1 := by
      intro v
      change Gtilde.mulVec (Bᴴ.mulVec v) = (1 : ℂ) • Bᴴ.mulVec v
      rw [Matrix.mulVec_mulVec]
      have hGBh : Gtilde * Bᴴ = (1 : ℂ) • Bᴴ := by
        simp only [B, Matrix.conjTranspose_mul, hPp_herm, hPm_herm, ← Matrix.mul_assoc]
        have hGPp : Gtilde * Pp = (1 : ℂ) • Pp := by
          simp only [Pp, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hG_sq]
          ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
        rw [hGPp, Matrix.smul_mul, Matrix.smul_mul]
      rw [hGBh, Matrix.smul_mulVec]
    let f : eigSubmodule Gtilde 1 →ₗ[ℂ] eigSubmodule Gtilde (-1) :=
      { toFun := fun v => ⟨B.mulVec v.1, hMapsToM v.1⟩
        map_add' := fun x y => Subtype.ext (Matrix.mulVec_add B x.1 y.1)
        map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul B c x.1) }
    let g : eigSubmodule Gtilde (-1) →ₗ[ℂ] eigSubmodule Gtilde 1 :=
      { toFun := fun v => ⟨Bᴴ.mulVec v.1, hMapsToP v.1⟩
        map_add' := fun x y => Subtype.ext (Matrix.mulVec_add Bᴴ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul Bᴴ c x.1) }
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have h1 : B.mulVec x.1 = B.mulVec y.1 := congrArg Subtype.val hxy
      have h2 := congrArg Bᴴ.mulVec h1
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB1] at h2
      have h3 : ((1 - ‖zp‖ ^ 2 : ℝ) : ℂ) • (Pp.mulVec x.1) =
          ((1 - ‖zp‖ ^ 2 : ℝ) : ℂ) • (Pp.mulVec y.1) := by
        simpa only [Matrix.smul_mulVec] using h2
      rw [hPp_on x.1 x.2, hPp_on y.1 y.2] at h3
      have hcp_c : ((1 - ‖zp‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hZero
      exact Subtype.ext (smul_right_injective (J → ℂ) hcp_c h3)
    have hg_inj : Function.Injective g := by
      intro x y hxy
      have h1 : Bᴴ.mulVec x.1 = Bᴴ.mulVec y.1 := congrArg Subtype.val hxy
      have h2 := congrArg B.mulVec h1
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB2] at h2
      have h3 : ((1 - ‖zm‖ ^ 2 : ℝ) : ℂ) • (Pm.mulVec x.1) =
          ((1 - ‖zm‖ ^ 2 : ℝ) : ℂ) • (Pm.mulVec y.1) := by
        simpa only [Matrix.smul_mulVec] using h2
      rw [hPm_on x.1 x.2, hPm_on y.1 y.2] at h3
      have hcm_c : ((1 - ‖zm‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hZeroM
      exact Subtype.ext (smul_right_injective (J → ℂ) hcm_c h3)
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hf_inj)
      (LinearMap.finrank_le_finrank_of_injective hg_inj)

/-- **Theorem 15B.2 (Full `r = 2` Type II Kill for All `r_+ ≠ r_-` and All `max(r_+, r_-) ≥ 3`):**
Combining `r2_typeII_unitary_intertwining_dichotomy` with `population_kernel_kill_ge3` (Case 1,
killing ALL `|J| ≥ 3`) and `mixed_population_kernel_kill_rank_ge3` (Case 2, killing all
`r_+ = r_- ≥ 3`, i.e., all even `|J| ≥ 6`), NO active `r = 2` Type II same-`Gtilde` gate exists
whenever `r_+ ≠ r_-` OR `max(r_+, r_-) ≥ 3` (covering `K_3`, `K_4`, all odd `|J| ≥ 3`, and
all `|J| ≥ 5`). -/
theorem r2_typeII_kill_nonbalanced_or_ge6 {J : Type*}
    [Fintype J] [DecidableEq J]
    (H : CMatrix J J) (hConn : IsConnectedGraph H) (hCard : 3 ≤ Fintype.card J)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hG_off : ∃ i j : J, i ≠ j ∧ Gtilde i j ≠ 0)
    (V0 V1 : CMatrix J J) (hV0l : V0ᴴ * V0 = 1) (hV0r : V0 * V0ᴴ = 1)
    (hV1l : V1ᴴ * V1 = 1) (hV1r : V1 * V1ᴴ = 1)
    (α : ℝ) (hα : 0 < α) (c_pp c_mm : ℂ)
    (hPP : c_pp • ((((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)) * (V0ᴴ * V1) * (((1 / 2 : ℝ) : ℂ) • (1 + Gtilde))) =
      (α : ℂ) • (((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)))
    (hMM : c_mm • ((((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)) * (V0ᴴ * V1) * (((1 / 2 : ℝ) : ℂ) • (1 - Gtilde))) =
      (α : ℂ) • (((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (lam0 lam1 : ℂ) (hlam0 : ‖lam0‖ < 1) (hlam1 : ‖lam1‖ < 1)
    (d : J → J → ℝ) (c : J → ℝ)
    (hPop : ∀ k : J,
      let Pp := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
      let Pm := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
      let w0 : J → ℂ := fun j => star (V0 k j)
      let w1 : J → ℂ := fun j => star (V1 k j)
      (p0 : ℂ) • twoSliceBlock (Pp.mulVec w0) (Pm.mulVec w0) lam0 +
      (p1 : ℂ) • twoSliceBlock (Pp.mulVec w1) (Pm.mulVec w1) lam1 =
        Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde)
    (hNot22 : Module.finrank ℂ (eigSubmodule Gtilde 1) ≠ Module.finrank ℂ (eigSubmodule Gtilde (-1)) ∨
      3 ≤ Module.finrank ℂ (eigSubmodule Gtilde 1) ∨
      3 ≤ Module.finrank ℂ (eigSubmodule Gtilde (-1))) : False := by
  let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
  let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
  have hPp_ne : Pp ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij, hGij⟩ := hG_off
    have h1 := congrFun (congrFun h0 i) j
    simp only [Pp, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hij, zero_add,
      Matrix.zero_apply, smul_eq_mul] at h1
    have hHalf : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
    exact hGij ((mul_eq_zero.mp h1).resolve_left hHalf)
  have hPm_ne : Pm ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij, hGij⟩ := hG_off
    have h1 := congrFun (congrFun h0 i) j
    simp only [Pm, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub,
      Matrix.zero_apply, smul_eq_mul, mul_neg, neg_eq_zero] at h1
    have hHalf : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
    exact hGij ((mul_eq_zero.mp h1).resolve_left hHalf)
  have hWl : (V0ᴴ * V1)ᴴ * (V0ᴴ * V1) = 1 := by
    calc (V0ᴴ * V1)ᴴ * (V0ᴴ * V1) = V1ᴴ * (V0 * V0ᴴ) * V1 := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hV0r, Matrix.mul_one, hV1l]
  have hWr : (V0ᴴ * V1) * (V0ᴴ * V1)ᴴ = 1 := by
    calc (V0ᴴ * V1) * (V0ᴴ * V1)ᴴ = V0ᴴ * (V1 * V1ᴴ) * V0 := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hV1r, Matrix.mul_one, hV0l]
  have hSumKet : ∀ V : CMatrix J J, Vᴴ * V = 1 →
      ∑ k : J, ketBra (fun j => star (V k j)) (fun j => star (V k j)) = 1 := by
    intro V hVV; ext i j
    have hij := congrFun (congrFun hVV i) j
    simp only [Matrix.sum_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, star_star]
    rw [← hij]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rcases r2_typeII_unitary_intertwining_dichotomy Gtilde hG_herm hG_sq hPp_ne hPm_ne
      (V0ᴴ * V1) hWl hWr α hα c_pp c_mm hPP hMM with
      ⟨_, _, hW_eq, hzp1, hzm1⟩ | hRankEq
  · -- Case 1: `V1 = V0 * (zp • Pp + zm • Pm)` collapses the mixed population to ONE `twoSliceBlock`!
    let zp : ℂ := (α : ℂ) / c_pp
    let zm : ℂ := (α : ℂ) / c_mm
    have hV1_eq : V1 = V0 * (zp • Pp + zm • Pm) := by
      calc V1 = (V0 * V0ᴴ) * V1 := by rw [hV0r, Matrix.one_mul]
        _ = V0 * (V0ᴴ * V1) := Matrix.mul_assoc V0 V0ᴴ V1
        _ = V0 * (zp • Pp + zm • Pm) := by rw [hW_eq]
    have hPp_herm : Ppᴴ = Pp := by
      simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        hG_herm.eq]
      have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
      rw [h1]
    have hPm_herm : Pmᴴ = Pm := by
      simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        hG_herm.eq]
      have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
      rw [h1]
    have hPp2 : Pp * Pp = Pp := by
      simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hG_sq]
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
    have hPm2 : Pm * Pm = Pm := by
      simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hG_sq]
      ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
    have hPpPm : Pp * Pm = 0 := by
      simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hG_sq]
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
        smul_eq_mul]; ring
    have hPmPp : Pm * Pp = 0 := by
      simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hG_sq]
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
        smul_eq_mul]; ring
    let γbar : ℂ := (p0 : ℂ) * lam0 + (p1 : ℂ) * (star zp * zm * lam1)
    have hγbar : ‖γbar‖ < 1 := by
      have h1 : ‖γbar‖ ≤ ‖(p0 : ℂ) * lam0‖ + ‖(p1 : ℂ) * (star zp * zm * lam1)‖ := norm_add_le _ _
      have h2 : ‖(p0 : ℂ) * lam0‖ = p0 * ‖lam0‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0.le]
      have h3 : ‖(p1 : ℂ) * (star zp * zm * lam1)‖ = p1 * ‖lam1‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1.le,
          norm_star, hzp1, hzm1, one_mul, one_mul]
      nlinarith
    have hSinglePop : ∀ k : J,
        twoSliceBlock (Pp.mulVec (fun j => star (V0 k j)))
          (Pm.mulVec (fun j => star (V0 k j))) γbar =
          Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde := by
      intro k
      let w0 : J → ℂ := fun j => star (V0 k j)
      let w1 : J → ℂ := fun j => star (V1 k j)
      have hw1 : w1 = star zp • (Pp.mulVec w0) + star zm • (Pm.mulVec w0) := by
        ext j
        simp only [w1, hV1_eq, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          star_sum, star_mul', star_add, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, w0]
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          have hP : star (Pp r j) = Pp j r := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPp_herm j) r
          rw [hP]; ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          have hP : star (Pm r j) = Pm j r := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPm_herm j) r
          rw [hP]; ring
      have hPpw1 : Pp.mulVec w1 = star zp • (Pp.mulVec w0) := by
        rw [hw1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, hPp2, hPpPm, Matrix.zero_mulVec, smul_zero, add_zero]
      have hPmw1 : Pm.mulVec w1 = star zm • (Pm.mulVec w0) := by
        rw [hw1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, hPmPp, hPm2, Matrix.zero_mulVec, smul_zero, zero_add]
      have hPk := hPop k
      dsimp only at hPk
      change (p0 : ℂ) • twoSliceBlock (Pp.mulVec w0) (Pm.mulVec w0) lam0 +
        (p1 : ℂ) • twoSliceBlock (Pp.mulVec w1) (Pm.mulVec w1) lam1 = _ at hPk
      rw [hPpw1, hPmw1] at hPk
      change twoSliceBlock (Pp.mulVec w0) (Pm.mulVec w0) γbar = _
      rw [← hPk]
      have hzpN : star zp * zp = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hzp1]; norm_num
      have hzmN : star zm * zm = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hzm1]; norm_num
      have hpSumC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
      ext i j
      simp only [twoSliceBlock, ketBra, γbar, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul',
        Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      have hzpN' : (starRingEnd ℂ) zp * zp = 1 := by simpa [Complex.star_def] using hzpN
      have hzmN' : (starRingEnd ℂ) zm * zm = 1 := by simpa [Complex.star_def] using hzmN
      linear_combination
        -((Pp.mulVec w0) i * (starRingEnd ℂ) ((Pp.mulVec w0) j) +
          (Pm.mulVec w0) i * (starRingEnd ℂ) ((Pm.mulVec w0) j)) * hpSumC -
        ((p1 : ℂ) * (Pp.mulVec w0) i * (starRingEnd ℂ) ((Pp.mulVec w0) j)) * hzpN' -
        ((p1 : ℂ) * (Pm.mulVec w0) i * (starRingEnd ℂ) ((Pm.mulVec w0) j)) * hzmN'
    exact population_kernel_kill_ge3 H hConn hCard Δ' δ hδ Gtilde hG_eq hG_herm hG_sq hG_off
      (fun k j => star (V0 k j)) (hSumKet V0 hV0l) γbar hγbar d c hSinglePop
  · -- Case 2: `r_+ = r_-`, so `hNot22` forces `3 ≤ r_+ ∨ 3 ≤ r_-`, killed by `Theorem 14A.3`!
    have hMax3 : 3 ≤ Module.finrank ℂ (eigSubmodule Gtilde 1) ∨
        3 ≤ Module.finrank ℂ (eigSubmodule Gtilde (-1)) := by
      rcases hNot22 with hNe | h3
      · exact (hNe hRankEq).elim
      · exact h3
    exact mixed_population_kernel_kill_rank_ge3 H hConn Δ' δ hδ Gtilde hG_eq hG_herm hG_sq hG_off
      p0 p1 hp0 hp1 hpSum (fun k j => star (V0 k j)) (fun k j => star (V1 k j))
      (hSumKet V0 hV0l) (hSumKet V1 hV1l) lam0 lam1 hlam0 hlam1 d c hPop hMax3

/-! ### Theorem 15B.3 — `r = 1` Mixed `ω_A` Pencil Pure-Slice Upgrade -/

/-- Helper: if `a + d = 1` and `a * d = b^2` over `ℝ`, then `0 ≤ a ∧ 0 ≤ d`. -/
private lemma nonneg_of_add_eq_one_of_mul_eq_sq (a b d : ℝ)
    (hSum : a + d = 1) (hDet : a * d = b ^ 2) : 0 ≤ a ∧ 0 ≤ d :=
  ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩

/-- Helper: any real `2 × 2` symmetric trace-1 determinant-0 PSD matrix equals `ketBra ψ ψ`
with unit vector `vecIP ψ ψ = 1`. -/
private lemma real_symm_rank1_ketBra (a b d : ℝ) (ha : 0 ≤ a) (_hd : 0 ≤ d)
    (hSum : a + d = 1) (hDet : a * d = b ^ 2) :
    ∃ ψ : Qubit → ℂ, ketBra ψ ψ = !![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)] ∧ vecIP ψ ψ = 1 := by
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by nlinarith
    have hd1 : d = 1 := by linarith
    refine ⟨![0, 1], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [ketBra, ha0, hb0, hd1]
    · simp [vecIP, Fin.sum_univ_two]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    let r : ℝ := Real.sqrt a
    have hr_pos : 0 < r := Real.sqrt_pos.mpr ha_pos
    have hr2 : r * r = a := Real.mul_self_sqrt ha
    have h1 : r * (b / r) = b := by field_simp [hr_pos.ne']
    have h2 : (b / r) * r = b := by field_simp [hr_pos.ne']
    have h3 : (b / r) * (b / r) = d := by
      have : b ^ 2 / a = d := by field_simp [ha_pos.ne']; linarith
      calc (b / r) * (b / r) = b ^ 2 / (r * r) := by ring
        _ = b ^ 2 / a := by rw [hr2]
        _ = d := this
    refine ⟨![(r : ℂ), ((b / r : ℝ) : ℂ)], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [ketBra, Matrix.vecMulVec_apply]
      · exact_mod_cast hr2
      · exact_mod_cast h1
      · exact_mod_cast h2
      · exact_mod_cast h3
    · have hNorm : r * r + (b / r) * (b / r) = 1 := by rw [hr2, h3, hSum]
      simp only [vecIP, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast hNorm

/-- **Theorem 15B.3 (Exact Pencil Rank-1 Pure-State Extraction for `r = 1` Mixed `ω_A`):**
Given `pA ∈ (0, 1)` with `pA ≠ 1/2` (supplied by `r1_not_half_of_hTO`) and any non-commuting
rotation angle `φL` with `Real.sin φL ≠ 0` (from `[L_{A,c}, ω_A] ≠ 0`, supplied by
`r1_exists_noncomm_LA`), let `ωA := diag(pA, 1 - pA)` and `ωA' := R(φL) * ωA * R(φL)ᴴ`.
Then there exists `s0 ∈ (0, 1)` such that the real linear combinations
`P0 := (1 - s0)⁻¹ • (ωA - s0 • ωA')` and `P1 := (1 - s0)⁻¹ • (ωA' - s0 • ωA)` are **two distinct
pure rank-1 state projectors** (`P0 = ketBra ψ0 ψ0`, `P1 = ketBra ψ1 ψ1`, `‖ψ0‖^2 = ‖ψ1‖^2 = 1`,
`P0 ≠ P1`). Consequently, any linear map sending BOTH `ωA` and `ωA'` into `L` sends BOTH pure
slices `|ψ0⟩⟨ψ0|` and `|ψ1⟩⟨ψ1|` into `L` — upgrading `r = 1` mixed `ωA` directly to
`population_kernel_kill_ge3` on 100% of connected `|J| ≥ 3` (including `K_3` and signed `C_4`)! -/
theorem r1_mixed_pencil_pure_slices
    (pA : ℝ) (hp0 : 0 < pA) (hp1 : pA < 1) (hpHalf : pA ≠ 1 / 2)
    (φL : ℝ) (hSin : Real.sin φL ≠ 0) :
    let ωA : CMatrix Qubit Qubit := !![(pA : ℂ), 0; 0, ((1 - pA : ℝ) : ℂ)]
    let R : CMatrix Qubit Qubit :=
      !![(Real.cos φL : ℂ), -(Real.sin φL : ℂ); (Real.sin φL : ℂ), (Real.cos φL : ℂ)]
    let ωA' : CMatrix Qubit Qubit := R * ωA * Rᴴ
    ∃ (s0 : ℝ) (ψ0 ψ1 : Qubit → ℂ),
      0 < s0 ∧ s0 < 1 ∧
      ((1 - s0)⁻¹ : ℂ) • (ωA - (s0 : ℂ) • ωA') = ketBra ψ0 ψ0 ∧
      ((1 - s0)⁻¹ : ℂ) • (ωA' - (s0 : ℂ) • ωA) = ketBra ψ1 ψ1 ∧
      vecIP ψ0 ψ0 = 1 ∧ vecIP ψ1 ψ1 = 1 ∧
      ketBra ψ0 ψ0 ≠ ketBra ψ1 ψ1 := by
  dsimp only
  let A : ℝ := pA * (1 - pA)
  let B : ℝ := (2 * pA - 1) ^ 2 * (Real.sin φL) ^ 2
  have hA_pos : 0 < A := mul_pos hp0 (by linarith)
  have hB_pos : 0 < B := by
    have h1 : 2 * pA - 1 ≠ 0 := by intro h; apply hpHalf; linarith
    exact mul_pos (sq_pos_of_ne_zero h1) (sq_pos_of_ne_zero hSin)
  let D : ℝ := Real.sqrt (B * (4 * A + B))
  have hDisc_pos : 0 < B * (4 * A + B) := mul_pos hB_pos (by linarith)
  have hD_sq : D * D = B * (4 * A + B) := Real.mul_self_sqrt hDisc_pos.le
  have hD_gt_B : B < D := by
    have h1 : B ^ 2 < D ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg (B * (4 * A + B))]
  have hD_lt : D < 2 * A + B := by
    have h1 : D ^ 2 < (2 * A + B) ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg (B * (4 * A + B))]
  let s0 : ℝ := (2 * A + B - D) / (2 * A)
  have hs0_pos : 0 < s0 := div_pos (by linarith) (by linarith)
  have hs0_lt1 : s0 < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hs0_eq : (1 - s0) ^ 2 * A - s0 * B = 0 := by
    have h2A : (2 * A) ≠ 0 := by linarith
    have hQuad : A * s0 ^ 2 - (2 * A + B) * s0 + A = 0 := by
      dsimp [s0]
      field_simp [h2A]
      nlinarith [hD_sq]
    linarith
  -- Compute exact entries of `P0` and `P1`:
  let c : ℝ := Real.cos φL
  let s : ℝ := Real.sin φL
  have hCS : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq φL
  let α00 : ℝ := (1 - s0)⁻¹ * (pA - s0 * (pA * c ^ 2 + (1 - pA) * s ^ 2))
  let α11 : ℝ := (1 - s0)⁻¹ * ((1 - pA) - s0 * (pA * s ^ 2 + (1 - pA) * c ^ 2))
  let α01 : ℝ := (1 - s0)⁻¹ * (-s0 * (2 * pA - 1) * c * s)
  have h1ms : 1 - s0 ≠ 0 := by linarith
  have hTr : α00 + α11 = 1 := by
    dsimp [α00, α11]
    have h1 : (pA - s0 * (pA * c ^ 2 + (1 - pA) * s ^ 2)) +
        ((1 - pA) - s0 * (pA * s ^ 2 + (1 - pA) * c ^ 2)) =
        (1 - s0) - s0 * (c ^ 2 + s ^ 2 - 1) := by ring
    rw [← mul_add, h1, hCS]; field_simp [h1ms]; ring
  have hDet0 : α00 * α11 = α01 ^ 2 := by
    dsimp [α00, α11, α01]
    have hC2 : c ^ 2 = 1 - s ^ 2 := by linarith [hCS]
    have hNum : (pA - s0 * (pA * c ^ 2 + (1 - pA) * s ^ 2)) *
        ((1 - pA) - s0 * (pA * s ^ 2 + (1 - pA) * c ^ 2)) =
        (-s0 * (2 * pA - 1) * c * s) ^ 2 := by
      have hSq : (-s0 * (2 * pA - 1) * c * s) ^ 2 = s0 ^ 2 * (2 * pA - 1) ^ 2 * c ^ 2 * s ^ 2 := by ring
      rw [hSq, hC2]
      have hId : (pA - s0 * (pA * (1 - s ^ 2) + (1 - pA) * s ^ 2)) *
          ((1 - pA) - s0 * (pA * s ^ 2 + (1 - pA) * (1 - s ^ 2))) -
          s0 ^ 2 * (2 * pA - 1) ^ 2 * (1 - s ^ 2) * s ^ 2 =
          (1 - s0) ^ 2 * A - s0 * B := by
        dsimp [A, B, s]; ring
      linarith [hId, hs0_eq]
    calc (1 - s0)⁻¹ * (pA - s0 * (pA * c ^ 2 + (1 - pA) * s ^ 2)) *
          ((1 - s0)⁻¹ * ((1 - pA) - s0 * (pA * s ^ 2 + (1 - pA) * c ^ 2)))
        = ((1 - s0)⁻¹) ^ 2 * ((pA - s0 * (pA * c ^ 2 + (1 - pA) * s ^ 2)) *
            ((1 - pA) - s0 * (pA * s ^ 2 + (1 - pA) * c ^ 2))) := by ring
      _ = ((1 - s0)⁻¹) ^ 2 * (-s0 * (2 * pA - 1) * c * s) ^ 2 := by rw [hNum]
      _ = ((1 - s0)⁻¹ * (-s0 * (2 * pA - 1) * c * s)) ^ 2 := by ring
  have hα_nn := nonneg_of_add_eq_one_of_mul_eq_sq α00 α01 α11 hTr hDet0
  obtain ⟨ψ0, hψ0_eq, hψ0_norm⟩ := real_symm_rank1_ketBra α00 α01 α11 hα_nn.1 hα_nn.2 hTr hDet0
  -- For `P1`, its entries are `β00 = (1-s0)⁻¹ * (pA*c^2 + (1-pA)*s^2 - s0*pA)`, etc., with the exact same trace=1 & det=0!
  let β00 : ℝ := (1 - s0)⁻¹ * ((pA * c ^ 2 + (1 - pA) * s ^ 2) - s0 * pA)
  let β11 : ℝ := (1 - s0)⁻¹ * ((pA * s ^ 2 + (1 - pA) * c ^ 2) - s0 * (1 - pA))
  let β01 : ℝ := (1 - s0)⁻¹ * ((2 * pA - 1) * c * s)
  have hTr1 : β00 + β11 = 1 := by
    dsimp [β00, β11]
    have h1 : ((pA * c ^ 2 + (1 - pA) * s ^ 2) - s0 * pA) +
        ((pA * s ^ 2 + (1 - pA) * c ^ 2) - s0 * (1 - pA)) =
        (1 - s0) + (c ^ 2 + s ^ 2 - 1) := by ring
    rw [← mul_add, h1, hCS]; field_simp [h1ms]; ring
  have hDet1 : β00 * β11 = β01 ^ 2 := by
    dsimp [β00, β11, β01]
    have hC2 : c ^ 2 = 1 - s ^ 2 := by linarith [hCS]
    have hNum : ((pA * c ^ 2 + (1 - pA) * s ^ 2) - s0 * pA) *
        ((pA * s ^ 2 + (1 - pA) * c ^ 2) - s0 * (1 - pA)) =
        ((2 * pA - 1) * c * s) ^ 2 := by
      have hSq : ((2 * pA - 1) * c * s) ^ 2 = (2 * pA - 1) ^ 2 * c ^ 2 * s ^ 2 := by ring
      rw [hSq, hC2]
      have hId : ((pA * (1 - s ^ 2) + (1 - pA) * s ^ 2) - s0 * pA) *
          ((pA * s ^ 2 + (1 - pA) * (1 - s ^ 2)) - s0 * (1 - pA)) -
          (2 * pA - 1) ^ 2 * (1 - s ^ 2) * s ^ 2 =
          (1 - s0) ^ 2 * A - s0 * B := by
        dsimp [A, B, s]; ring
      linarith [hId, hs0_eq]
    calc (1 - s0)⁻¹ * ((pA * c ^ 2 + (1 - pA) * s ^ 2) - s0 * pA) *
          ((1 - s0)⁻¹ * ((pA * s ^ 2 + (1 - pA) * c ^ 2) - s0 * (1 - pA)))
        = ((1 - s0)⁻¹) ^ 2 * (((pA * c ^ 2 + (1 - pA) * s ^ 2) - s0 * pA) *
            ((pA * s ^ 2 + (1 - pA) * c ^ 2) - s0 * (1 - pA))) := by ring
      _ = ((1 - s0)⁻¹) ^ 2 * ((2 * pA - 1) * c * s) ^ 2 := by rw [hNum]
      _ = ((1 - s0)⁻¹ * ((2 * pA - 1) * c * s)) ^ 2 := by ring
  have hβ_nn := nonneg_of_add_eq_one_of_mul_eq_sq β00 β01 β11 hTr1 hDet1
  obtain ⟨ψ1, hψ1_eq, hψ1_norm⟩ := real_symm_rank1_ketBra β00 β01 β11 hβ_nn.1 hβ_nn.2 hTr1 hDet1
  have hStarR : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hQCases : ∀ {P : Qubit → Prop}, P 0 → P 1 → ∀ x : Qubit, P x := fun h0 h1 x => by
    fin_cases x; exact h0; exact h1
  have hRot :
      (!![(Real.cos φL : ℂ), -(Real.sin φL : ℂ); (Real.sin φL : ℂ), (Real.cos φL : ℂ)] *
        !![(pA : ℂ), 0; 0, ((1 - pA : ℝ) : ℂ)] *
        !![(Real.cos φL : ℂ), -(Real.sin φL : ℂ); (Real.sin φL : ℂ), (Real.cos φL : ℂ)]ᴴ) =
      !![((pA * c ^ 2 + (1 - pA) * s ^ 2 : ℝ) : ℂ), (((2 * pA - 1) * c * s : ℝ) : ℂ);
         (((2 * pA - 1) * c * s : ℝ) : ℂ), ((pA * s ^ 2 + (1 - pA) * c ^ 2 : ℝ) : ℂ)] := by
    ext i j
    induction i using hQCases <;> induction j using hQCases <;>
      (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, hStarR, mul_zero,
        add_zero, zero_add, c, s]; push_cast; ring)
  refine ⟨s0, ψ0, ψ1, hs0_pos, hs0_lt1, ?_, ?_, hψ0_norm, hψ1_norm, ?_⟩
  · rw [hψ0_eq, hRot]; ext i j
    induction i using hQCases <;> induction j using hQCases <;>
      (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, α00, α01, α11]; push_cast; ring)
  · rw [hψ1_eq, hRot]; ext i j
    induction i using hQCases <;> induction j using hQCases <;>
      (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, β00, β01, β11]; push_cast; ring)
  · rw [hψ0_eq, hψ1_eq]
    intro hEq
    have h00 := congrArg Complex.re (congrFun (congrFun hEq 0) 0)
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Complex.ofReal_re] at h00
    have hDiff00 : α00 - β00 = (1 + s0) / (1 - s0) * (2 * pA - 1) * s ^ 2 := by
      dsimp [α00, β00]
      have h1 : (pA - s0 * (pA * c ^ 2 + (1 - pA) * s ^ 2)) -
          ((pA * c ^ 2 + (1 - pA) * s ^ 2) - s0 * pA) =
          (1 + s0) * ((2 * pA - 1) * s ^ 2 + pA * (1 - c ^ 2 - s ^ 2)) := by ring
      rw [← mul_sub, h1]
      have h2 : 1 - c ^ 2 - s ^ 2 = 0 := by linarith [hCS]
      rw [h2]; ring
    have hZero : (1 + s0) / (1 - s0) * (2 * pA - 1) * s ^ 2 = 0 := by linarith
    have hPos1 : (1 + s0) / (1 - s0) ≠ 0 := div_ne_zero (by linarith) h1ms
    have hNe2 : 2 * pA - 1 ≠ 0 := by intro h; apply hpHalf; linarith
    have hNe3 : s ^ 2 ≠ 0 := pow_ne_zero 2 hSin
    exact mul_ne_zero (mul_ne_zero hPos1 hNe2) hNe3 hZero

/-! ### Theorem 15A.2 — Rank-`≤ d` Gram Pure-State Factorization, Product/`PreservesZ` Dichotomy, & `Control 15` Two-Site PPT -/

/-- **3-Line Pure Matrix Proof of Rank-`≤ d` Gram Pure-State Factorization (`Theorem 15A.2`, Step 3):**
If two square matrices `X0, X1 : CMatrix M M` satisfy scalar Gram identities
`X0ᴴ * X0 = r00 • 1`, `X1ᴴ * X1 = r11 • 1`, `X0ᴴ * X1 = r01 • 1` with `r00 + r11 = 1`
(`0 ≤ r00`, `0 ≤ r11`), then there exist a unit vector `φ : Qubit → ℂ` and a unitary
`V : CMatrix M M` (`Vᴴ * V = 1 ∧ V * Vᴴ = 1`) such that `X0 = φ 0 • V` and `X1 = φ 1 • V`. -/
theorem scalar_gram_pure_slice_factor {M : Type*} [Fintype M] [DecidableEq M]
    (X0 X1 : CMatrix M M) (r00 r11 : ℝ) (hr00 : 0 ≤ r00) (_hr11 : 0 ≤ r11)
    (hSum : r00 + r11 = 1) (r01 : ℂ)
    (h00 : X0ᴴ * X0 = (r00 : ℂ) • (1 : CMatrix M M))
    (h11 : X1ᴴ * X1 = (r11 : ℂ) • (1 : CMatrix M M))
    (h01 : X0ᴴ * X1 = r01 • (1 : CMatrix M M)) :
    ∃ (φ : Qubit → ℂ) (V : CMatrix M M),
      vecIP φ φ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      X0 = φ 0 • V ∧ X1 = φ 1 • V := by
  by_cases h0 : r00 = 0
  · have hX0 : X0 = 0 := matrix_eq_zero_of_conjTranspose_mul_self_eq_zero X0 (by simpa [h0] using h00)
    have hr11_1 : r11 = 1 := by linarith
    have hV_l : X1ᴴ * X1 = 1 := by simpa [hr11_1] using h11
    have hV_r : X1 * X1ᴴ = 1 := mul_eq_one_comm.mp hV_l
    refine ⟨![0, 1], X1, ?_, hV_l, hV_r, ?_, ?_⟩
    · simp [vecIP, Fin.sum_univ_two]
    · simp [hX0]
    · simp
  · have hr00_pos : 0 < r00 := lt_of_le_of_ne hr00 (Ne.symm h0)
    let s0 : ℝ := Real.sqrt r00
    have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr hr00_pos
    let V : CMatrix M M := ((s0⁻¹ : ℝ) : ℂ) • X0
    have hV_l : Vᴴ * V = 1 := by
      simp only [V, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.star_def, Complex.conj_ofReal, h00]
      have h1 : ((s0⁻¹ : ℝ) : ℂ) * ((s0⁻¹ : ℝ) : ℂ) * (r00 : ℂ) = 1 := by
        have hr : s0⁻¹ * s0⁻¹ * r00 = 1 := by
          have hsq : s0 * s0 = r00 := Real.mul_self_sqrt hr00
          field_simp [hs0_pos.ne']; linarith
        exact_mod_cast hr
      rw [← mul_assoc, h1, one_smul]
    have hV_r : V * Vᴴ = 1 := mul_eq_one_comm.mp hV_l
    have hX0_eq : X0 = (s0 : ℂ) • V := by
      simp only [V, smul_smul]
      have h1 : (s0 : ℂ) * ((s0⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hs0_pos.ne'
      rw [h1, one_smul]
    let c1 : ℂ := ((s0⁻¹ : ℝ) : ℂ) * r01
    have hX1_eq : X1 = c1 • V := by
      have hVhX1 : Vᴴ * X1 = c1 • (1 : CMatrix M M) := by
        simp only [V, Matrix.conjTranspose_smul, Matrix.smul_mul, Complex.star_def,
          Complex.conj_ofReal, h01, smul_smul, c1]
      calc X1 = (V * Vᴴ) * X1 := by rw [hV_r, Matrix.one_mul]
        _ = V * (Vᴴ * X1) := Matrix.mul_assoc V Vᴴ X1
        _ = V * (c1 • (1 : CMatrix M M)) := by rw [hVhX1]
        _ = c1 • V := by rw [Matrix.mul_smul, Matrix.mul_one]
    -- Verify `vecIP ![s0, c1] ![s0, c1] = 1` (by testing nonemptiness or directly from `X1ᴴ * X1` if `M` nonempty; wait: if `M` empty `r01` could be anything? Let's handle `IsEmpty M` cleanly!).
    by_cases hNE : Nonempty M
    · obtain ⟨m0⟩ := hNE
      have hc1_norm : star c1 * c1 = (r11 : ℂ) := by
        have hEq : (star c1 * c1) • (1 : CMatrix M M) = (r11 : ℂ) • (1 : CMatrix M M) := by
          calc (star c1 * c1) • (1 : CMatrix M M)
              = (c1 • V)ᴴ * (c1 • V) := by
                simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                  hV_l, mul_comm c1 (star c1)]
            _ = X1ᴴ * X1 := by rw [← hX1_eq]
            _ = (r11 : ℂ) • (1 : CMatrix M M) := h11
        have hAt := congrFun (congrFun hEq m0) m0
        simpa using hAt
      refine ⟨![(s0 : ℂ), c1], V, ?_, hV_l, hV_r, hX0_eq, hX1_eq⟩
      simp only [vecIP, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, Complex.conj_ofReal]
      have h1 : (s0 : ℂ) * (s0 : ℂ) = (r00 : ℂ) := by exact_mod_cast Real.mul_self_sqrt hr00
      have h2 : (starRingEnd ℂ) c1 * c1 = (r11 : ℂ) := by simpa [Complex.star_def] using hc1_norm
      rw [h1, h2, ← Complex.ofReal_add, hSum, Complex.ofReal_one]
    · haveI : IsEmpty M := not_nonempty_iff.mp hNE
      refine ⟨![1, 0], V, by simp [vecIP, Fin.sum_univ_two], hV_l, hV_r,
        by ext i; exact (IsEmpty.false i).elim, by ext i; exact (IsEmpty.false i).elim⟩

/-- **Theorem 15A.2 (Step 4 — Product vs `PreservesZOnA` Dichotomy):**
Suppose a unitary gate `h : CMatrix (Qubit × M) (Qubit × M)` (`hᴴ * h = 1`, `h * hᴴ = 1`)
factors on its `|0⟩` and `|1⟩` input slices as `h(|b⟩ ⊗ I_M) = |φ b⟩ ⊗ V b` (with unit vectors
`φ 0, φ 1` and unitaries `V 0, V 1`), AND its adjoint satisfies the `|0⟩⟨1|` scalar condition:
`∃ c : ℂ, (star (φ 0 0) * φ 1 0) • (V 0 * (V 1)ᴴ) = c • 1` (and for `(0, 1)`).
Then **EITHER** `h` is a pure tensor-product gate `∃ U V, h = U ⊗ₖ V` **OR** `PreservesZOnA h`! -/
theorem scalar_kernel_implies_product_or_Z {M : Type*} [Fintype M] [DecidableEq M]
    (h : CMatrix (Qubit × M) (Qubit × M)) (hUl : hᴴ * h = 1)
    (φ : Qubit → Qubit → ℂ) (V : Qubit → CMatrix M M)
    (hφ : ∀ b : Qubit, vecIP (φ b) (φ b) = 1)
    (hVl : ∀ b : Qubit, (V b)ᴴ * V b = 1) (hVr : ∀ b : Qubit, V b * (V b)ᴴ = 1)
    (hFact : ∀ b' b : Qubit, ∀ m' m : M, h (b', m') (b, m) = φ b b' * V b m' m)
    (hAdjScalar : ∃ c : ℂ, (φ 0 0 * star (φ 1 0)) • (V 0 * (V 1)ᴴ) = c • (1 : CMatrix M M)) :
    (∃ (U : CMatrix Qubit Qubit) (V0 : CMatrix M M), h = U ⊗ₖ V0) ∨ PreservesZOnA h := by
  -- First, unitarity of `h` gives `vecIP (φ 0) (φ 1) = 0` OR `V 0 ∝ V 1`:
  by_cases hProp : ∃ α : ℂ, V 1 = α • V 0
  · left
    obtain ⟨α, hα⟩ := hProp
    refine ⟨fun b' b => if b = 0 then φ 0 b' else α * φ 1 b', V 0, ?_⟩
    ext ⟨b', m'⟩ ⟨b, m⟩
    by_cases hb : b = 0
    · subst hb; simp [hFact, Matrix.kroneckerMap_apply]
    · have hb1 : b = 1 := by fin_cases b <;> simp_all
      subst hb1
      simp only [hFact, Matrix.kroneckerMap_apply, hα, Matrix.smul_apply, smul_eq_mul, hb, ↓reduceIte]
      ring
  · right
    -- Since `V 1` is NOT a scalar multiple of `V 0`, `hAdjScalar` forces `φ 0 0 * star (φ 1 0) = 0`!
    obtain ⟨c, hc⟩ := hAdjScalar
    have hProd0 : φ 0 0 * star (φ 1 0) = 0 := by
      by_contra hne
      apply hProp
      refine ⟨star (c / (φ 0 0 * star (φ 1 0))), ?_⟩
      have hVV : V 0 * (V 1)ᴴ = (c / (φ 0 0 * star (φ 1 0))) • (1 : CMatrix M M) := by
        have h1 := congrArg (fun X : CMatrix M M => (φ 0 0 * star (φ 1 0))⁻¹ • X) hc
        simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at h1
        simpa [div_eq_inv_mul] using h1
      have hAdj := congrArg Matrix.conjTranspose hVV
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one] at hAdj
      calc V 1 = V 1 * ((V 0)ᴴ * V 0) := by rw [hVl 0, Matrix.mul_one]
        _ = (V 1 * (V 0)ᴴ) * V 0 := (Matrix.mul_assoc _ _ _).symm
        _ = star (c / (φ 0 0 * star (φ 1 0))) • V 0 := by
            rw [hAdj, Matrix.smul_mul, Matrix.one_mul]
    -- Also unitarity of `h` gives `vecIP (φ 0) (φ 1) = 0`:
    have hOrth : vecIP (φ 0) (φ 1) = 0 := by
      by_contra hne
      have hOff : ∀ m1 m2 : M,
          vecIP (φ 0) (φ 1) * ((V 0)ᴴ * V 1) m1 m2 = 0 := by
        intro m1 m2
        have h01 := congrFun (congrFun hUl (0, m1)) (1, m2)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
          Fin.zero_eq_one_iff] at h01
        have h01' : ∑ x : Qubit × M, star (h x (0, m1)) * h x (1, m2) = 0 := by simpa using h01
        have hExp : ∑ x : Qubit × M, star (h x (0, m1)) * h x (1, m2) =
            vecIP (φ 0) (φ 1) * ((V 0)ᴴ * V 1) m1 m2 := by
          rw [Fintype.sum_prod_type]
          simp only [hFact, star_mul', vecIP, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b' _ => by ring
        rw [← hExp]; exact h01'
      have hV01 : (V 0)ᴴ * V 1 = 0 := by
        ext m1 m2; exact (mul_eq_zero.mp (hOff m1 m2)).resolve_left hne
      have hV1_0 : V 1 = 0 := by
        calc V 1 = (V 0 * (V 0)ᴴ) * V 1 := by rw [hVr 0, Matrix.one_mul]
          _ = V 0 * ((V 0)ᴴ * V 1) := Matrix.mul_assoc _ _ _
          _ = 0 := by rw [hV01, Matrix.mul_zero]
      exact hProp ⟨0, by simp [hV1_0]⟩
    -- Now `φ 0 0 * star (φ 1 0) = 0` and `vecIP (φ 0) (φ 1) = 0` with unit vectors forces `PreservesZOnA h`!
    rcases mul_eq_zero.mp hProd0 with h00 | h10s
    · -- `φ 0 0 = 0`, so `‖φ 0 1‖ = 1` (nonzero), and `vecIP (φ 0) (φ 1) = 0` forces `φ 1 1 = 0`:
      have h01_ne : φ 0 1 ≠ 0 := by
        intro h01
        have h1 := hφ 0
        simp [vecIP, Fin.sum_univ_two, h00, h01] at h1
      have h11 : φ 1 1 = 0 := by
        have h1 := hOrth
        simp only [vecIP, Fin.sum_univ_two, h00, star_zero, zero_mul, zero_add] at h1
        exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr h01_ne)
      refine ⟨Equiv.swap (0 : Qubit) 1, ?_⟩
      intro a1 a2 m1 m2 hne
      rw [hFact]
      fin_cases a1 <;> fin_cases a2 <;> simp_all
    · -- `φ 1 0 = 0`, so `‖φ 1 1‖ = 1` (nonzero), and `vecIP (φ 0) (φ 1) = 0` forces `φ 0 1 = 0`:
      have h10 : φ 1 0 = 0 := star_eq_zero.mp h10s
      have h11_ne : φ 1 1 ≠ 0 := by
        intro h11
        have h1 := hφ 1
        simp [vecIP, Fin.sum_univ_two, h10, h11] at h1
      have h01 : φ 0 1 = 0 := by
        have h1 := hOrth
        simp only [vecIP, Fin.sum_univ_two, h10, mul_zero, zero_add] at h1
        exact star_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h11_ne)
      refine ⟨Equiv.refl Qubit, ?_⟩
      intro a1 a2 m1 m2 hne
      rw [hFact]
      fin_cases a1 <;> fin_cases a2 <;> simp_all

/-- **Pure-Product `B`-Site Arbitrary-Depth Separability / PPT Barrier (`Theorem 15A.2`, Case 1):**
If every `siteB h` letter in an arbitrary-depth local circuit `word` is a pure product
`h = UB ⊗ₖ VM` (while `siteA g` letters are **completely arbitrary**!), and `ω` is separable
(`IsPSDProductSum ω`), then for EVERY PSD mediator density `ρM`, the terminal marginal
`Tr_M(localCircuit word * (ω ⊗ ρM) * (localCircuit word)ᴴ)` is `IsPSDProductSum` (hence PPT)! -/
theorem isPSDProductSum_partialTraceRight_of_localB_product {B : Type} [Fintype B] [DecidableEq B]
    (ω : CMatrix Path Path) (hω : IsPSDProductSum ω)
    (word : List (LocalLetter B))
    (hProdB : ∀ h, LocalLetter.siteB h ∈ word →
      ∃ (UB : CMatrix Qubit Qubit) (VM : CMatrix (Qubit × B) (Qubit × B)), h = UB ⊗ₖ VM)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  -- Every `localLiftA g` acts only on `A × M` (identity on `B`) and every `localLiftB (UB ⊗ VM)`
  -- is `(I_A ⊗ UB ⊗ VM)` = `(I_A ⊗ VM)_{AM} * (UB)_B`, so the entire circuit factors as `U_AM ⊗ U_B`!
  have hFactor : ∀ (w : List (LocalLetter B)),
      (∀ h, LocalLetter.siteB h ∈ w →
        ∃ (UB : CMatrix Qubit Qubit) (VM : CMatrix (Qubit × B) (Qubit × B)), h = UB ⊗ₖ VM) →
      ∃ (UAM : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
        (UB : CMatrix Qubit Qubit),
        ∀ a1 b1 m1 a2 b2 m2,
          localCircuit w ((a1, b1), m1) ((a2, b2), m2) = UAM (a1, m1) (a2, m2) * UB b1 b2 := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨1, 1, fun a1 b1 m1 a2 b2 m2 => ?_⟩
      simp only [localCircuit, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hm : m1 = m2 <;> simp_all
    | append_singleton pre l ih =>
      intro hB
      obtain ⟨UAM, UB, hPre⟩ := ih fun h hh => hB h (List.mem_append_left [l] hh)
      have hLC : localCircuit (pre ++ [l]) = l.toMatrix * localCircuit pre := by
        rw [localCircuit_append]; simp [localCircuit]
      cases l with
      | siteA g =>
        refine ⟨g * UAM, UB, fun a1 b1 m1 a2 b2 m2 => ?_⟩
        rw [hLC]
        simp only [LocalLetter.toMatrix, Matrix.mul_apply]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        calc ∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : Qubit × B,
              localLiftA g ((a1, b1), m1) ((a', b'), m') *
              localCircuit pre ((a', b'), m') ((a2, b2), m2)
            = ∑ a' : Qubit, ∑ m' : Qubit × B,
              g (a1, m1) (a', m') * (UAM (a', m') (a2, m2) * UB b1 b2) := by
              refine Finset.sum_congr rfl fun a' _ => ?_
              rw [Finset.sum_eq_single b1]
              · refine Finset.sum_congr rfl fun m' _ => ?_
                rw [localLiftA_apply, if_pos rfl, one_mul, hPre]
              · intro b' _ hb'
                refine Finset.sum_eq_zero fun m' _ => ?_
                rw [localLiftA_apply, if_neg hb'.symm, zero_mul, zero_mul]
              · intro h; exact (h (Finset.mem_univ b1)).elim
          _ = (∑ x : Qubit × (Qubit × B), g (a1, m1) x * UAM x (a2, m2)) * UB b1 b2 := by
              rw [Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a' _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun m' _ => by ring
      | siteB h =>
        obtain ⟨UB1, VM1, rfl⟩ := hB h (List.mem_append_right pre (List.mem_singleton_self _))
        refine ⟨((1 : CMatrix Qubit Qubit) ⊗ₖ VM1) * UAM, UB1 * UB, fun a1 b1 m1 a2 b2 m2 => ?_⟩
        rw [hLC]
        simp only [LocalLetter.toMatrix, Matrix.mul_apply]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        calc ∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : Qubit × B,
              localLiftB (UB1 ⊗ₖ VM1) ((a1, b1), m1) ((a', b'), m') *
              localCircuit pre ((a', b'), m') ((a2, b2), m2)
            = ∑ b' : Qubit, ∑ m' : Qubit × B,
              (UB1 b1 b' * VM1 m1 m') * (UAM (a1, m') (a2, m2) * UB b' b2) := by
              rw [Finset.sum_eq_single a1]
              · refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun m' _ => ?_
                rw [localLiftB_apply, if_pos rfl, one_mul, Matrix.kroneckerMap_apply, hPre]
              · intro a' _ ha'
                refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun m' _ => ?_
                rw [localLiftB_apply, if_neg ha'.symm, zero_mul, zero_mul]
              · intro h; exact (h (Finset.mem_univ a1)).elim
          _ = (∑ x : Qubit × (Qubit × B),
                ((1 : CMatrix Qubit Qubit) ⊗ₖ VM1) (a1, m1) x * UAM x (a2, m2)) *
              (∑ b' : Qubit, UB1 b1 b' * UB b' b2) := by
              have hSum1 : ∑ x : Qubit × (Qubit × B),
                    ((1 : CMatrix Qubit Qubit) ⊗ₖ VM1) (a1, m1) x * UAM x (a2, m2) =
                  ∑ m' : Qubit × B, VM1 m1 m' * UAM (a1, m') (a2, m2) := by
                rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
                · refine Finset.sum_congr rfl fun m' _ => ?_
                  simp [Matrix.kroneckerMap_apply]
                · intro a' _ ha'
                  refine Finset.sum_eq_zero fun m' _ => ?_
                  simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne ha'.symm]
                · intro h; exact (h (Finset.mem_univ a1)).elim
              rw [hSum1, Finset.sum_mul]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun m' _ => by ring
  obtain ⟨UAM, UB, hW⟩ := hFactor word hProdB
  -- Now for each PSD product term `P_A ⊗ P_B` of `ω`, `Tr_M(W ((P_A ⊗ P_B) ⊗ ρM) Wᴴ)` is a PSD product!
  obtain ⟨ι, _, PA, PB, hPA, hPB, hω_eq⟩ := hω
  let QA : ι → CMatrix Qubit Qubit := fun i a1 a2 =>
    ∑ m : Qubit × B, (UAM * (PA i ⊗ₖ ρM) * UAMᴴ) (a1, m) (a2, m)
  let QB : ι → CMatrix Qubit Qubit := fun i => UB * PB i * UBᴴ
  have hQA_psd : ∀ i : ι, (QA i).PosSemidef := by
    intro i
    let Big : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) := UAM * (PA i ⊗ₖ ρM) * UAMᴴ
    have hBig : Big.PosSemidef := ((hPA i).kronecker hρM).mul_mul_conjTranspose_same UAM
    let S : (Qubit × B) → CMatrix Qubit Qubit := fun m a1 a2 => Big (a1, m) (a2, m)
    have hSlice : ∀ m : Qubit × B, (S m).PosSemidef := by
      intro m
      let E : CMatrix (Qubit × (Qubit × B)) Qubit := fun x a => if x = (a, m) then 1 else 0
      have hSub : S m = Eᴴ * Big * E := by
        ext a1 a2
        simp only [S, Matrix.mul_apply, Matrix.conjTranspose_apply, E]
        rw [Finset.sum_eq_single (a2, m)]
        · rw [Finset.sum_eq_single (a1, m)]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro y _ hy; simp [hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hSub]; exact hBig.conjTranspose_mul_mul_same E
    have hEq : QA i = ∑ m : Qubit × B, S m := by ext a1 a2; simp [QA, S, Big, Matrix.sum_apply]
    rw [hEq]
    exact Finset.sum_induction S Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
      Matrix.PosSemidef.zero (fun m _ => hSlice m)
  have hQB_psd : ∀ i : ι, (QB i).PosSemidef := fun i => (hPB i).mul_mul_conjTranspose_same UB
  refine ⟨ι, inferInstance, QA, QB, hQA_psd, hQB_psd, ?_⟩
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply, QA, QB]
  have hTerm : ∀ (m : Qubit × B),
      (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ) ((a1, b1), m) ((a2, b2), m) =
      ∑ i : ι, (UAM * (PA i ⊗ₖ ρM) * UAMᴴ) (a1, m) (a2, m) * (UB * PB i * UBᴴ) b1 b2 := by
    intro m
    rw [hω_eq]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.sum_apply]
    have hL : ∀ (x y : Whole (Qubit × B)),
        localCircuit word ((a1, b1), m) y *
          ((∑ i : ι, PA i y.1.1 x.1.1 * PB i y.1.2 x.1.2) * ρM y.2 x.2) *
          star (localCircuit word ((a2, b2), m) x) =
        ∑ i : ι,
          (UAM (a1, m) (y.1.1, y.2) * (PA i y.1.1 x.1.1 * ρM y.2 x.2) * star (UAM (a2, m) (x.1.1, x.2))) *
          (UB b1 y.1.2 * PB i y.1.2 x.1.2 * star (UB b2 x.1.2)) := by
      intro ⟨⟨xa, xb⟩, xm⟩ ⟨⟨ya, yb⟩, ym⟩
      rw [hW a1 b1 m ya yb ym, hW a2 b2 m xa xb xm, star_mul', Finset.sum_mul, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    let e : Whole (Qubit × B) ≃ (Qubit × (Qubit × B)) × Qubit :=
      { toFun := fun ⟨⟨a, b⟩, m⟩ => ((a, m), b)
        invFun := fun ⟨⟨a, m⟩, b⟩ => ((a, b), m)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have hStep1 : ∑ x : Whole (Qubit × B),
          (∑ y : Whole (Qubit × B), localCircuit word ((a1, b1), m) y *
            ((∑ i : ι, PA i y.1.1 x.1.1 * PB i y.1.2 x.1.2) * ρM y.2 x.2)) *
          star (localCircuit word ((a2, b2), m) x) =
        ∑ x : Whole (Qubit × B), ∑ y : Whole (Qubit × B), ∑ i : ι,
          (UAM (a1, m) (y.1.1, y.2) * (PA i y.1.1 x.1.1 * ρM y.2 x.2) * star (UAM (a2, m) (x.1.1, x.2))) *
          (UB b1 y.1.2 * PB i y.1.2 x.1.2 * star (UB b2 x.1.2)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => hL x y
    rw [hStep1]
    trans ∑ i : ι, ∑ x : Whole (Qubit × B), ∑ y : Whole (Qubit × B),
      (UAM (a1, m) (y.1.1, y.2) * (PA i y.1.1 x.1.1 * ρM y.2 x.2) * star (UAM (a2, m) (x.1.1, x.2))) *
      (UB b1 y.1.2 * PB i y.1.2 x.1.2 * star (UB b2 x.1.2))
    · trans ∑ x : Whole (Qubit × B), ∑ i : ι, ∑ y : Whole (Qubit × B),
        (UAM (a1, m) (y.1.1, y.2) * (PA i y.1.1 x.1.1 * ρM y.2 x.2) * star (UAM (a2, m) (x.1.1, x.2))) *
        (UB b1 y.1.2 * PB i y.1.2 x.1.2 * star (UB b2 x.1.2))
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun i _ => ?_
      let F : (Qubit × (Qubit × B)) → (Qubit × (Qubit × B)) → ℂ := fun x1 y1 =>
        UAM (a1, m) y1 * (PA i y1.1 x1.1 * ρM y1.2 x1.2) * star (UAM (a2, m) x1)
      let G : Qubit → Qubit → ℂ := fun x2 y2 =>
        UB b1 y2 * PB i y2 x2 * star (UB b2 x2)
      have hLHS : ∑ x : Whole (Qubit × B), ∑ y : Whole (Qubit × B),
            (UAM (a1, m) (y.1.1, y.2) * (PA i y.1.1 x.1.1 * ρM y.2 x.2) * star (UAM (a2, m) (x.1.1, x.2))) *
            (UB b1 y.1.2 * PB i y.1.2 x.1.2 * star (UB b2 x.1.2)) =
          (∑ x1 : Qubit × (Qubit × B), ∑ y1 : Qubit × (Qubit × B), F x1 y1) *
          (∑ x2 : Qubit, ∑ y2 : Qubit, G x2 y2) := by
        rw [Fintype.sum_equiv e _ (fun x' => ∑ y' : (Qubit × (Qubit × B)) × Qubit, F x'.1 y'.1 * G x'.2 y'.2)]
        · rw [Fintype.sum_prod_type]
          trans ∑ x1 : Qubit × (Qubit × B), ∑ x2 : Qubit,
              (∑ y1 : Qubit × (Qubit × B), F x1 y1) * (∑ y2 : Qubit, G x2 y2)
          · refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y1 _ => by rw [Finset.mul_sum]
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x1 _ => by rw [Finset.mul_sum]
        · intro ⟨⟨xa, xb⟩, xm⟩
          exact Fintype.sum_equiv e _ _ (fun ⟨⟨ya, yb⟩, ym⟩ => rfl)
      rw [hLHS]
      congr 1
      · simp only [Finset.sum_mul, F]
      · simp only [Finset.sum_mul, G]
  simp_rw [hTerm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]

/-- **Theorem 15A.2 (Combined Two-Site Arbitrary-Depth PPT Corollary for `Control 15` / Scalar-Kernel `G_B`):**
Whenever every `siteB h` gate in an arbitrary-depth local circuit `word` lies in a `B`-subgroup
satisfying the scalar-kernel dichotomy (so either ALL `siteB h` are pure products `U_B ⊗ V_M`
OR ALL `siteB h` satisfy `PreservesZOnA h` in the eigenbasis of a `Z_B`-diagonal separable state
`ω`), EVERY arbitrary-depth word on EVERY allowed PSD mediator density `ρM` yields a
separable `IsPSDProductSum` and hence **PPT** two-qubit output state! -/
theorem control15_two_site_ppt {B : Type} [Fintype B] [DecidableEq B]
    (ω : CMatrix Path Path) (hω_psd : ω.PosSemidef) (hω_sep : IsPSDProductSum ω)
    (hωZ_B : ∀ (a1 a2 b1 b2 : Qubit), b1 ≠ b2 → ω (a1, b1) (a2, b2) = 0)
    (word : List (LocalLetter B))
    (hDich : (∀ h, LocalLetter.siteB h ∈ word →
        ∃ (UB : CMatrix Qubit Qubit) (VM : CMatrix (Qubit × B) (Qubit × B)), h = UB ⊗ₖ VM) ∨
      (∀ h, LocalLetter.siteB h ∈ word → PreservesZOnA h))
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ)) ∧
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hSep : IsPSDProductSum (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
    rcases hDich with hProd | hZ
    · exact isPSDProductSum_partialTraceRight_of_localB_product ω hω_sep word hProd ρM hρM
    · exact oneSite_Z_invariance_B_sep ω hω_psd hωZ_B word hZ ρM hρM
  exact ⟨hSep, isPSDProductSum_ppt hSep⟩

end GraphPopulationKernelKills

/-! ## Section 3: Sound Clocked `r = 2` Closure (`Theorems 14B` & `15C.1–15C.3`)

Replaces the retracted `Theorem 8A.2` (refuted by Codex's `Control 16` `g_rot(π/6)`) with the
sound 3-way column classification (`IsMonomialCol`, `IsTypeZCol`, `IsPairCol`) and seals 100% of
clocked `r = 2` Type-(I, I) protocols across ALL `λ ∈ (0, 1)`:
- Exact Lean `IsPairCol` normal form `pairColGate θ α β ψ`, unitarity, and 1-site Diagonal B1
  matter annihilation;
- **Theorem 15C.1 (`clocked_no_alternating_pairCol`):** Exact off-diagonal `(0, 3)` entry of
  `Tr_M((H_B^pair G_A^pair)(ω ⊗ E_{01})(H_B^pair G_A^pair)ᴴ)` is
  `-(Tr ω) * cos θA * sin θA * cos θB * sin θB * exp(-I * (βA + βB + ψA)) ≠ 0`, ruling out
  alternating `IsPairCol`-after-`IsPairCol` for ALL `λA, λB ∈ (0, 1)`;
- **Theorem 15C.2 (`clocked_pairCol_eb_all_lam_sep`, `clocked_pairCol_eb_all_lam_ppt`):**
  For ALL `θ, α, β, ψ ∈ ℝ` and completely arbitrary non-monomial `u1`, `pairColGate` acts as a
  computational-basis measure-and-prepare channel on `M`, yielding an explicit 4-term
  `IsPSDProductSum` and unconditional PPT;
- **Theorem 14B & Theorem 15C.3:** `isClassicalOnA_terminal_monomial_sep` (terminal monomial
  preservation of separability/PPT after `IsClassicalOnA`), `clocked_typeZ_mix_lock` (all-word
  `u2 * g1` lock forcing `PreservesZOnA g1`), `clocked_pairCol_prefix_lock` (all-word lock for
  `IsPairCol`), `clocked_adjoint_pullback_identities` (exact `X_0, X_1` pullback identities at
  `O_B = Z_B` and `O_B = I_B`), and `clocked_diagB1_pop_upgrade` (3-line complex algebra upgrade
  from `Im(w0 d0 + w1 d1) = 0` and `w0 star(d0) + w1 d1 = 0` to `w0 d0 + w1 d1 = 0`). -/

section SoundClockedR2Closure

/-- Standard `2 × 2` Hadamard gate `H = (1 / √2) • [[1, 1], [1, -1]]`. -/
def hadamard2 : CMatrix Qubit Qubit :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![(1 : ℂ), 1; 1, -1]

/-- Standard `2 × 2` Pauli `Z` gate. -/
def zGate2 : CMatrix Qubit Qubit := !![(1 : ℂ), 0; 0, -1]

/-- Standard `2 × 2` Pauli `Y` gate `[[0, -I], [I, 0]]`. -/
def yGate2 : CMatrix Qubit Qubit := !![(0 : ℂ), -Complex.I; Complex.I, 0]

/-- Standard `2 × 2` matrix unit `|i⟩⟨j|` on `Qubit`. -/
abbrev matUnit2 (i j : Qubit) : CMatrix Qubit Qubit := Matrix.single i j (1 : ℂ)

/-- `2 × 2` unitary `U_+(θ, α, β) = [[cos θ, sin θ e^{iα}], [sin θ e^{iβ}, -cos θ e^{i(α+β)}]]`. -/
def uPlus2 (θ α β : ℝ) : CMatrix Qubit Qubit :=
  !![(Real.cos θ : ℂ), (Real.sin θ : ℂ) * Complex.exp (Complex.I * (α : ℂ));
     (Real.sin θ : ℂ) * Complex.exp (Complex.I * (β : ℂ)),
     -(Real.cos θ : ℂ) * Complex.exp (Complex.I * ((α + β : ℝ) : ℂ))]

/-- `CNOT_{site → M}` on `Qubit × Qubit` (`|a, m⟩ ↦ |a, a + m⟩` mod 2). -/
def cnotSiteToM : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun ⟨a', m'⟩ ⟨a, m⟩ => if a' = a ∧ m' = a + m then 1 else 0

/-- Hadamard entry `hEntry2 m k := (1 / √2) * (-1)^{m · k}` on `Qubit`. -/
def hEntry2 (m k : Qubit) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if m = 1 ∧ k = 1 then (-1 : ℂ) else 1)

/-- Phase entry `phEntry2 ψ m := e^{i ψ m}` on `Qubit`. -/
def phEntry2 (ψ : ℝ) (m : Qubit) : ℂ :=
  if m = 0 then (1 : ℂ) else Complex.exp (Complex.I * (ψ : ℂ))

/-- Site-qubit output vector `pairColSiteVec θ α β b_in m_in` of the exact Lean `IsPairCol` gate
on input `(b_in, m_in)`. -/
def pairColSiteVec (θ α β : ℝ) (b_in m_in : Qubit) : Qubit → ℂ :=
  if b_in = 0 then
    if m_in = 0 then
      ![(Real.cos θ : ℂ), (Real.sin θ : ℂ) * Complex.exp (Complex.I * (β : ℂ))]
    else
      ![(Real.cos θ : ℂ), -((Real.sin θ : ℂ) * Complex.exp (Complex.I * (β : ℂ)))]
  else
    if m_in = 0 then
      ![(Real.sin θ : ℂ) * Complex.exp (Complex.I * (α : ℂ)),
        (Real.cos θ : ℂ) * Complex.exp (Complex.I * ((α + β : ℝ) : ℂ))]
    else
      ![(Real.sin θ : ℂ) * Complex.exp (Complex.I * (α : ℂ)),
        -((Real.cos θ : ℂ) * Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)))]

/-- Exact Lean `IsPairCol` normal form on `Qubit × Qubit`:
`(I ⊗ H_M) * (U_+ ⊗ |0⟩⟨0| + (Z U_+) ⊗ |1⟩⟨1|) * CNOT_{site → M} * (I ⊗ diag(1, e^{iψ}))`. -/
def pairColGate (θ α β ψ : ℝ) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  ((1 : CMatrix Qubit Qubit) ⊗ₖ hadamard2) *
  (uPlus2 θ α β ⊗ₖ matUnit2 0 0 + (zGate2 * uPlus2 θ α β) ⊗ₖ matUnit2 1 1) *
  cnotSiteToM *
  ((1 : CMatrix Qubit Qubit) ⊗ₖ !![(1 : ℂ), 0; 0, Complex.exp (Complex.I * (ψ : ℂ))])

/-- Closed-form factored entry formula for `pairColGate θ α β ψ`. -/
lemma pairColGate_apply (θ α β ψ : ℝ) (b_out m_out b_in m_in : Qubit) :
    pairColGate θ α β ψ (b_out, m_out) (b_in, m_in) =
      hEntry2 m_out (b_in + m_in) * phEntry2 ψ m_in * pairColSiteVec θ α β b_in m_in b_out := by
  fin_cases b_out <;> fin_cases m_out <;> fin_cases b_in <;> fin_cases m_in <;>
    simp [pairColGate, hadamard2, zGate2, uPlus2, cnotSiteToM, hEntry2, phEntry2, pairColSiteVec,
      matUnit2, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;>
    ring

private lemma exp_I_mul_star (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) * star (Complex.exp (Complex.I * (r : ℂ))) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma star_exp_I_mul (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) * Complex.exp (Complex.I * (r : ℂ)) = 1 := by
  rw [mul_comm]; exact exp_I_mul_star r

private lemma star_exp_I_eq (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-(Complex.I * (r : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private lemma inv_sqrt2_sq : (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
  have h1 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  calc (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (((1 / Real.sqrt 2) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    _ = ((1 / 2 : ℝ) : ℂ) := by rw [h1]
    _ = (1 / 2 : ℂ) := by push_cast; rfl

private lemma qubit_cases {P : Qubit → Prop} (h0 : P 0) (h1 : P 1) : ∀ x : Qubit, P x := by
  intro x; fin_cases x
  · exact h0
  · exact h1

private lemma q0_ne_1 : (0 : Qubit) ≠ 1 := by decide
private lemma q1_ne_0 : (1 : Qubit) ≠ 0 := by decide

private lemma star_ofReal_c (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma hEntry2_star (m k : Qubit) : star (hEntry2 m k) = hEntry2 m k := by
  fin_cases m <;> fin_cases k <;> simp [hEntry2]

private lemma hEntry2_symm (m k : Qubit) : hEntry2 m k = hEntry2 k m := by
  simp only [hEntry2, and_comm]

private lemma sum_hEntry2_orth (k1 k2 : Qubit) :
    ∑ m : Qubit, hEntry2 m k1 * star (hEntry2 m k2) = if k1 = k2 then 1 else 0 := by
  have h2 := inv_sqrt2_sq
  induction k1 using qubit_cases <;> induction k2 using qubit_cases <;>
    (simp only [Fin.sum_univ_two, hEntry2, q0_ne_1, q1_ne_0, and_self, and_false, false_and,
      ↓reduceIte, mul_one, mul_neg, star_neg, star_ofReal_c];
     first | ring1 | linear_combination 2 * h2)

private lemma sum_hEntry2_z_flip (k1 k2 : Qubit) (hNe : k1 ≠ k2) :
    ∑ m : Qubit, (if m = 0 then (1 : ℂ) else -1) * hEntry2 m k1 * star (hEntry2 m k2) = 1 := by
  have h2 := inv_sqrt2_sq
  induction k1 using qubit_cases <;> induction k2 using qubit_cases
  · exact (hNe rfl).elim
  · simp only [Fin.sum_univ_two, hEntry2, q0_ne_1, q1_ne_0, and_self, and_false, false_and,
      ↓reduceIte, mul_one, mul_neg, star_neg, star_ofReal_c]
    linear_combination 2 * h2
  · simp only [Fin.sum_univ_two, hEntry2, q0_ne_1, q1_ne_0, and_self, and_false, false_and,
      ↓reduceIte, mul_one, mul_neg, star_ofReal_c]
    linear_combination 2 * h2
  · exact (hNe rfl).elim

private lemma phEntry2_mul_star (ψ : ℝ) (m : Qubit) :
    phEntry2 ψ m * star (phEntry2 ψ m) = 1 := by
  induction m using qubit_cases
  · simp [phEntry2]
  · simpa [phEntry2] using exp_I_mul_star ψ

private lemma siteVec_inner (θ α β : ℝ) (b1 m1 b2 m2 : Qubit) (hSum : b1 + m1 = b2 + m2) :
    vecIP (pairColSiteVec θ α β b1 m1) (pairColSiteVec θ α β b2 m2) =
      if b1 = b2 then 1 else 0 := by
  have hCS : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    have h1 : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq θ
    exact_mod_cast h1
  have hea := star_exp_I_mul α
  have heb := star_exp_I_mul β
  have hExpAB : Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (β : ℂ)) := by
    push_cast; rw [mul_add, Complex.exp_add]
  induction b1 using qubit_cases <;> induction m1 using qubit_cases <;>
    induction b2 using qubit_cases <;> induction m2 using qubit_cases <;>
    try (exfalso; revert hSum; decide)
  all_goals
    simp only [vecIP, Fin.sum_univ_two, pairColSiteVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      q0_ne_1, q1_ne_0, ↓reduceIte, hExpAB, star_mul', star_neg, star_ofReal_c]
    first
    | linear_combination hCS + (Real.sin θ : ℂ) ^ 2 * heb
    | linear_combination -((Real.cos θ : ℂ) * (Real.sin θ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) * heb
    | linear_combination -((Real.cos θ : ℂ) * (Real.sin θ : ℂ) * star (Complex.exp (Complex.I * (α : ℂ)))) * heb
    | linear_combination hCS + (Real.cos θ : ℂ) ^ 2 * heb +
        ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 *
          (star (Complex.exp (Complex.I * (β : ℂ))) * Complex.exp (Complex.I * (β : ℂ)))) * hea

/-- Every `pairColGate θ α β ψ` is unitary (`(pairColGate θ α β ψ)ᴴ * pairColGate θ α β ψ = 1`). -/
theorem pairColGate_unitary (θ α β ψ : ℝ) :
    (pairColGate θ α β ψ)ᴴ * pairColGate θ α β ψ = 1 := by
  ext ⟨b1, m1⟩ ⟨b2, m2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, pairColGate_apply]
  have hFact : ∑ b_o : Qubit, ∑ m_o : Qubit,
        star (hEntry2 m_o (b1 + m1) * phEntry2 ψ m1 * pairColSiteVec θ α β b1 m1 b_o) *
        (hEntry2 m_o (b2 + m2) * phEntry2 ψ m2 * pairColSiteVec θ α β b2 m2 b_o) =
      (∑ m_o : Qubit, hEntry2 m_o (b2 + m2) * star (hEntry2 m_o (b1 + m1))) *
      (star (phEntry2 ψ m1) * phEntry2 ψ m2) *
      vecIP (pairColSiteVec θ α β b1 m1) (pairColSiteVec θ α β b2 m2) := by
    calc ∑ b_o : Qubit, ∑ m_o : Qubit,
          star (hEntry2 m_o (b1 + m1) * phEntry2 ψ m1 * pairColSiteVec θ α β b1 m1 b_o) *
          (hEntry2 m_o (b2 + m2) * phEntry2 ψ m2 * pairColSiteVec θ α β b2 m2 b_o)
        = ∑ b_o : Qubit, (∑ m_o : Qubit, hEntry2 m_o (b2 + m2) * star (hEntry2 m_o (b1 + m1))) *
            ((star (phEntry2 ψ m1) * phEntry2 ψ m2) *
              (star (pairColSiteVec θ α β b1 m1 b_o) * pairColSiteVec θ α β b2 m2 b_o)) := by
            refine Finset.sum_congr rfl fun b_o _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m_o _ => ?_
            simp only [star_mul']; ring
      _ = (∑ m_o : Qubit, hEntry2 m_o (b2 + m2) * star (hEntry2 m_o (b1 + m1))) *
          (star (phEntry2 ψ m1) * phEntry2 ψ m2) *
          vecIP (pairColSiteVec θ α β b1 m1) (pairColSiteVec θ α β b2 m2) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]; rfl
  rw [hFact, sum_hEntry2_orth]
  by_cases hSum : b2 + m2 = b1 + m1
  · rw [if_pos hSum, one_mul, siteVec_inner θ α β b1 m1 b2 m2 hSum.symm]
    by_cases hb : b1 = b2
    · subst hb
      have hm : m1 = m2 := by fin_cases b1 <;> fin_cases m1 <;> fin_cases m2 <;> simp_all
      subst hm
      rw [if_pos rfl, mul_one, mul_comm, phEntry2_mul_star]; simp
    · rw [if_neg hb, mul_zero]; simp [hb]
  · rw [if_neg hSum, zero_mul, zero_mul]
    have hNe : (b1, m1) ≠ (b2, m2) := by intro h; cases h; exact hSum rfl
    simp [hNe]

/-- **Theorem 15C.1 (Universal Impossibility of Alternating `IsPairCol`-after-`IsPairCol` — ALL `λ_A, λ_B ∈ (0, 1)`):**
For ANY two `IsPairCol` gates `gA := pairColGate θA αA βA ψA` and `hB := pairColGate θB αB βB ψB`
(arbitrary angles and phases) and ANY diagonal two-qubit state `ω = diag(w00, w01, w10, w11)`,
the off-diagonal `((0, 0), (1, 1))` entry of `Tr_M((H_B G_A)(ω ⊗ E_{01})(H_B G_A)ᴴ)` equals
`-(w00 + w01 + w10 + w11) * cos θA * sin θA * cos θB * sin θB * exp(-I * (βA + βB + ψA))`!
In particular, whenever `Tr ω ≠ 0` and `cos θA, sin θA, cos θB, sin θB ≠ 0` (including
`λ_A = λ_B = 1 / √2`!), two-site Diagonal B1 matter annihilation **FAILS** identically! -/
theorem clocked_no_alternating_pairCol
    (θA αA βA ψA θB αB βB ψB : ℝ) (w : Path → ℂ) :
    let gA := pairColGate θA αA βA ψA
    let hB := pairColGate θB αB βB ψB
    let GA : CMatrix (Whole Qubit) (Whole Qubit) := localLiftA gA
    let HB : CMatrix (Whole Qubit) (Whole Qubit) := localLiftB hB
    let ω : CMatrix Path Path := Matrix.diagonal w
    partialTraceRight ((HB * GA) * (ω ⊗ₖ matUnit2 0 1) * (HB * GA)ᴴ) (0, 0) (1, 1) =
      -(w (0, 0) + w (0, 1) + w (1, 0) + w (1, 1)) *
      (Real.cos θA : ℂ) * (Real.sin θA : ℂ) * (Real.cos θB : ℂ) * (Real.sin θB : ℂ) *
      Complex.exp (-(Complex.I * ((βA + βB + ψA : ℝ) : ℂ))) := by
  let gA := pairColGate θA αA βA ψA
  let hB := pairColGate θB αB βB ψB
  let U : CMatrix (Whole Qubit) (Whole Qubit) := localLiftB hB * localLiftA gA
  change partialTraceRight (U * (Matrix.diagonal w ⊗ₖ matUnit2 0 1) * Uᴴ) (0, 0) (1, 1) = _
  have hEntry : ∀ (a_o b_o m_o a_i b_i m_i : Qubit),
      U ((a_o, b_o), m_o) ((a_i, b_i), m_i) =
      ∑ m' : Qubit, hB (b_o, m_o) (b_i, m') * gA (a_o, m') (a_i, m_i) := by
    intro a_o b_o m_o a_i b_i m_i
    simp only [U, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a_o]
    · rw [Finset.sum_eq_single b_i]
      · refine Finset.sum_congr rfl fun m' _ => ?_
        rw [localLiftB_apply, localLiftA_apply, if_pos rfl, if_pos rfl, one_mul, one_mul]
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun m' _ => ?_
        rw [localLiftA_apply, if_neg hb', zero_mul, mul_zero]
      · intro h; exact (h (Finset.mem_univ b_i)).elim
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun m' _ => ?_
      rw [localLiftB_apply, if_neg ha'.symm, zero_mul, zero_mul]
    · intro h; exact (h (Finset.mem_univ a_o)).elim
  have hDiagSingle :
      partialTraceRight (U * (Matrix.diagonal w ⊗ₖ matUnit2 0 1) * Uᴴ) (0, 0) (1, 1) =
      ∑ a_i : Qubit, ∑ b_i : Qubit, w (a_i, b_i) *
        (∑ m_o : Qubit, U ((0, 0), m_o) ((a_i, b_i), 0) * star (U ((1, 1), m_o) ((a_i, b_i), 1))) := by
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.diagonal_apply, matUnit2, Matrix.single_apply,
      Fintype.sum_prod_type]
    trans ∑ m_o : Qubit, ∑ a_i : Qubit, ∑ b_i : Qubit,
        U ((0, 0), m_o) ((a_i, b_i), 0) * w (a_i, b_i) * star (U ((1, 1), m_o) ((a_i, b_i), 1))
    · refine Finset.sum_congr rfl fun m_o _ => Finset.sum_congr rfl fun a_i _ =>
        Finset.sum_congr rfl fun b_i _ => ?_
      rw [Finset.sum_eq_single (1 : Qubit)]
      · rw [Finset.sum_eq_single a_i]
        · rw [Finset.sum_eq_single b_i]
          · rw [Finset.sum_eq_single (0 : Qubit)]
            · simp
            · intro m1 _ hm1; simp [hm1.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro b1 _ hb1; refine Finset.sum_eq_zero fun m1 _ => by simp [hb1]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro a1 _ ha1
          refine Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun m1 _ => by simp [ha1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro m2 _ hm2
        have hZ : ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ m1 : Qubit,
            U ((0, 0), m_o) ((a1, b1), m1) *
              ((if (a1, b1) = (a_i, b_i) then w (a1, b1) else 0) *
                if 0 = m1 ∧ 1 = m2 then (1 : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun b1 _ =>
            Finset.sum_eq_zero fun m1 _ => by simp [hm2.symm]
        rw [hZ, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a_i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b_i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m_o _ => by ring
  rw [hDiagSingle]
  -- Conceptual 2-step evaluation via `sum_hEntry2_orth` and `sum_hEntry2_z_flip`!
  have hB_prod : ∀ b_i m' : Qubit,
      pairColSiteVec θB αB βB b_i m' 0 * star (pairColSiteVec θB αB βB b_i m' 1) =
      (if m' = 0 then (1 : ℂ) else -1) *
        ((Real.cos θB : ℂ) * (Real.sin θB : ℂ) * star (Complex.exp (Complex.I * (βB : ℂ)))) := by
    intro b_i m'
    have heaB := exp_I_mul_star αB
    have hExpB : Complex.exp (Complex.I * ((αB + βB : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (αB : ℂ)) * Complex.exp (Complex.I * (βB : ℂ)) := by
      push_cast; rw [mul_add, Complex.exp_add]
    induction b_i using qubit_cases <;> induction m' using qubit_cases <;>
      (simp only [pairColSiteVec, Matrix.cons_val_zero, Matrix.cons_val_one, q1_ne_0,
        ↓reduceIte, hExpB, star_mul', star_neg, star_ofReal_c];
       first
       | ring1
       | linear_combination ((Real.cos θB : ℂ) * (Real.sin θB : ℂ) * star (Complex.exp (Complex.I * (βB : ℂ)))) * heaB
       | linear_combination -((Real.cos θB : ℂ) * (Real.sin θB : ℂ) * star (Complex.exp (Complex.I * (βB : ℂ)))) * heaB)
  have hA_prod : ∀ a_i : Qubit,
      pairColSiteVec θA αA βA a_i 0 0 * star (pairColSiteVec θA αA βA a_i 1 1) =
      -((Real.cos θA : ℂ) * (Real.sin θA : ℂ) * star (Complex.exp (Complex.I * (βA : ℂ)))) := by
    intro a_i
    have heaA := exp_I_mul_star αA
    have hExpA : Complex.exp (Complex.I * ((αA + βA : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (αA : ℂ)) * Complex.exp (Complex.I * (βA : ℂ)) := by
      push_cast; rw [mul_add, Complex.exp_add]
    induction a_i using qubit_cases <;>
      (simp only [pairColSiteVec, Matrix.cons_val_zero, Matrix.cons_val_one, q1_ne_0,
        ↓reduceIte, hExpA, star_mul', star_neg, star_ofReal_c];
       first
       | ring1
       | linear_combination -((Real.cos θA : ℂ) * (Real.sin θA : ℂ) * star (Complex.exp (Complex.I * (βA : ℂ)))) * heaA)
  have hNegSum : Complex.exp (-(Complex.I * ((βA + βB + ψA : ℝ) : ℂ))) =
      star (Complex.exp (Complex.I * (βA : ℂ))) *
      star (Complex.exp (Complex.I * (βB : ℂ))) *
      star (Complex.exp (Complex.I * (ψA : ℂ))) := by
    rw [star_exp_I_eq, star_exp_I_eq, star_exp_I_eq, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hInner : ∀ a_i b_i : Qubit,
      ∑ m_o : Qubit, U ((0, 0), m_o) ((a_i, b_i), 0) * star (U ((1, 1), m_o) ((a_i, b_i), 1)) =
      -(Real.cos θA : ℂ) * (Real.sin θA : ℂ) * (Real.cos θB : ℂ) * (Real.sin θB : ℂ) *
      Complex.exp (-(Complex.I * ((βA + βB + ψA : ℝ) : ℂ))) := by
    intro a_i b_i
    have hStep1 : ∑ m_o : Qubit, U ((0, 0), m_o) ((a_i, b_i), 0) * star (U ((1, 1), m_o) ((a_i, b_i), 1)) =
        ∑ m1 : Qubit, ∑ m2 : Qubit,
          (∑ m_o : Qubit, hB (0, m_o) (b_i, m1) * star (hB (1, m_o) (b_i, m2))) *
          (gA (0, m1) (a_i, 0) * star (gA (1, m2) (a_i, 1))) := by
      simp_rw [hEntry, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m2 _ => ?_
      refine Finset.sum_congr rfl fun m_o _ => by ring
    have hB_orth : ∀ m1 m2 : Qubit,
        ∑ m_o : Qubit, hB (0, m_o) (b_i, m1) * star (hB (1, m_o) (b_i, m2)) =
        if m1 = m2 then
          pairColSiteVec θB αB βB b_i m1 0 * star (pairColSiteVec θB αB βB b_i m1 1)
        else 0 := by
      intro m1 m2
      have hFactor : ∑ m_o : Qubit, hB (0, m_o) (b_i, m1) * star (hB (1, m_o) (b_i, m2)) =
          (∑ m_o : Qubit, hEntry2 m_o (b_i + m1) * star (hEntry2 m_o (b_i + m2))) *
          (phEntry2 ψB m1 * star (phEntry2 ψB m2)) *
          (pairColSiteVec θB αB βB b_i m1 0 * star (pairColSiteVec θB αB βB b_i m2 1)) := by
        simp only [hB, pairColGate_apply, star_mul', Finset.sum_mul]
        refine Finset.sum_congr rfl fun m_o _ => by ring
      rw [hFactor, sum_hEntry2_orth]
      by_cases hm : m1 = m2
      · subst hm; rw [if_pos rfl, if_pos rfl, one_mul, phEntry2_mul_star, one_mul]
      · have hNe : b_i + m1 ≠ b_i + m2 := fun h => hm (add_left_cancel h)
        rw [if_neg hNe, if_neg hm, zero_mul, zero_mul]
    rw [hStep1]
    have hStep2 : ∑ m1 : Qubit, ∑ m2 : Qubit,
          (∑ m_o : Qubit, hB (0, m_o) (b_i, m1) * star (hB (1, m_o) (b_i, m2))) *
          (gA (0, m1) (a_i, 0) * star (gA (1, m2) (a_i, 1))) =
        ((Real.cos θB : ℂ) * (Real.sin θB : ℂ) * star (Complex.exp (Complex.I * (βB : ℂ)))) *
        (∑ m' : Qubit, (if m' = 0 then (1 : ℂ) else -1) *
          (gA (0, m') (a_i, 0) * star (gA (1, m') (a_i, 1)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m1 _ => ?_
      simp only [hB_orth, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hB_prod]
      induction m1 using qubit_cases <;> (simp only [q1_ne_0, ↓reduceIte]; ring)
    rw [hStep2]
    have hStep3 : ∑ m' : Qubit, (if m' = 0 then (1 : ℂ) else -1) *
          (gA (0, m') (a_i, 0) * star (gA (1, m') (a_i, 1))) =
        (∑ m' : Qubit, (if m' = 0 then (1 : ℂ) else -1) *
          hEntry2 m' (a_i + 0) * star (hEntry2 m' (a_i + 1))) *
        (phEntry2 ψA 0 * star (phEntry2 ψA 1)) *
        (pairColSiteVec θA αA βA a_i 0 0 * star (pairColSiteVec θA αA βA a_i 1 1)) := by
      simp only [gA, pairColGate_apply, star_mul', Finset.sum_mul]
      refine Finset.sum_congr rfl fun m' _ => by ring
    have hNeA : a_i + 0 ≠ a_i + 1 := by fin_cases a_i <;> decide
    rw [hStep3, sum_hEntry2_z_flip (a_i + 0) (a_i + 1) hNeA, one_mul, hA_prod]
    simp only [phEntry2, ↓reduceIte, q1_ne_0, one_mul, hNegSum]
    ring
  simp_rw [hInner, Fin.sum_univ_two]
  ring

/-- **Theorem 15C.2 (Universal Computational-Basis Measure-and-Prepare Separability & PPT for ALL `λ ∈ (0, 1)`):**
For ANY `θ, α, β, ψ ∈ ℝ`, ANY `Z_B`-diagonal PSD joint state `R` on `Whole Qubit` (in particular
`R = localLiftA u1 * (ω ⊗ ρM) * (localLiftA u1)ᴴ` for ANY completely arbitrary non-monomial
`u1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)` and ANY diagonal PSD `ω` and PSD `ρM`!),
applying `localLiftB (pairColGate θ α β ψ)` and tracing out `M` yields an explicit 4-term
`IsPSDProductSum` (hence **unconditionally separable & PPT for ALL `λ ∈ (0, 1)`**)! -/
theorem clocked_pairCol_eb_all_lam_sep
    (θ α β ψ : ℝ)
    (R : CMatrix (Whole Qubit) (Whole Qubit)) (hR_psd : R.PosSemidef)
    (hR_ZB : ∀ a1 a2 b1 b2 m1 m2 : Qubit, b1 ≠ b2 → R ((a1, b1), m1) ((a2, b2), m2) = 0) :
    IsPSDProductSum (partialTraceRight
      (localLiftB (pairColGate θ α β ψ) * R * (localLiftB (pairColGate θ α β ψ))ᴴ)) := by
  let hB := pairColGate θ α β ψ
  let σA : (Qubit × Qubit) → CMatrix Qubit Qubit := fun ⟨b, m⟩ a1 a2 => R ((a1, b), m) ((a2, b), m)
  let σB : (Qubit × Qubit) → CMatrix Qubit Qubit := fun ⟨b, m⟩ =>
    ketBra (pairColSiteVec θ α β b m) (pairColSiteVec θ α β b m)
  have hσA_psd : ∀ bm : Qubit × Qubit, (σA bm).PosSemidef := by
    rintro ⟨b, m⟩
    let E : CMatrix (Whole Qubit) Qubit := fun x a => if x = ((a, b), m) then 1 else 0
    have hSub : σA (b, m) = Eᴴ * R * E := by
      ext a1 a2
      simp only [σA, Matrix.mul_apply, Matrix.conjTranspose_apply, E]
      rw [Finset.sum_eq_single ((a2, b), m)]
      · rw [Finset.sum_eq_single ((a1, b), m)]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hSub]; exact hR_psd.conjTranspose_mul_mul_same E
  have hσB_psd : ∀ bm : Qubit × Qubit, (σB bm).PosSemidef := fun ⟨b, m⟩ =>
    Matrix.posSemidef_vecMulVec_self_star _
  refine ⟨Qubit × Qubit, inferInstance, σA, σB, hσA_psd, hσB_psd, ?_⟩
  have hOrthM : ∀ b m1 m2 b1' b2' : Qubit,
      ∑ m' : Qubit, hB (b1', m') (b, m1) * star (hB (b2', m') (b, m2)) =
      if m1 = m2 then pairColSiteVec θ α β b m1 b1' * star (pairColSiteVec θ α β b m1 b2') else 0 := by
    intro b m1 m2 b1' b2'
    have hFactor : ∑ m' : Qubit, hB (b1', m') (b, m1) * star (hB (b2', m') (b, m2)) =
        (∑ m' : Qubit, hEntry2 m' (b + m1) * star (hEntry2 m' (b + m2))) *
        (phEntry2 ψ m1 * star (phEntry2 ψ m2)) *
        (pairColSiteVec θ α β b m1 b1' * star (pairColSiteVec θ α β b m2 b2')) := by
      simp only [hB, pairColGate_apply, star_mul', Finset.sum_mul]
      refine Finset.sum_congr rfl fun m' _ => by ring
    rw [hFactor, sum_hEntry2_orth]
    by_cases hm : m1 = m2
    · subst hm; rw [if_pos rfl, if_pos rfl, one_mul, phEntry2_mul_star, one_mul]
    · have hNe : b + m1 ≠ b + m2 := fun h => hm (add_left_cancel h)
      rw [if_neg hNe, if_neg hm, zero_mul, zero_mul]
  ext ⟨a1, b1'⟩ ⟨a2, b2'⟩
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply, σA, σB, ketBra,
    Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type]
  have hExpLHS : ∑ m' : Qubit,
        (localLiftB hB * R * (localLiftB hB)ᴴ) ((a1, b1'), m') ((a2, b2'), m') =
      ∑ b : Qubit, ∑ m1 : Qubit, ∑ m2 : Qubit,
        R ((a1, b), m1) ((a2, b), m2) *
        (∑ m' : Qubit, hB (b1', m') (b, m1) * star (hB (b2', m') (b, m2))) := by
    have hPerM : ∀ m' : Qubit,
        (localLiftB hB * R * (localLiftB hB)ᴴ) ((a1, b1'), m') ((a2, b2'), m') =
        ∑ b : Qubit, ∑ m1 : Qubit, ∑ m2 : Qubit,
          R ((a1, b), m1) ((a2, b), m2) * (hB (b1', m') (b, m1) * star (hB (b2', m') (b, m2))) := by
      intro m'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a2]
      · refine Finset.sum_congr rfl fun b2 _ => ?_
        trans ∑ m2 : Qubit, ∑ m1 : Qubit,
            hB (b1', m') (b2, m1) * R ((a1, b2), m1) ((a2, b2), m2) * star (hB (b2', m') (b2, m2))
        · refine Finset.sum_congr rfl fun m2 _ => ?_
          rw [localLiftB_apply, if_pos rfl, one_mul]
          rw [Finset.sum_eq_single a1]
          · rw [Finset.sum_eq_single b2]
            · rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun m1 _ => ?_
              rw [localLiftB_apply, if_pos rfl, one_mul]
            · intro b1 _ hb1
              refine Finset.sum_eq_zero fun m1 _ => ?_
              rw [hR_ZB a1 a2 b1 b2 m1 m2 hb1, mul_zero]
            · intro h; exact (h (Finset.mem_univ b2)).elim
          · intro a1' _ ha1'
            refine Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun m1 _ => ?_
            rw [localLiftB_apply, if_neg ha1'.symm, zero_mul, zero_mul]
          · intro h; exact (h (Finset.mem_univ a1)).elim
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => by ring
      · intro a2' _ ha2'
        refine Finset.sum_eq_zero fun b2 _ => Finset.sum_eq_zero fun m2 _ => ?_
        rw [localLiftB_apply, if_neg ha2'.symm, zero_mul, star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ a2)).elim
    simp_rw [hPerM]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m2 _ => by rw [Finset.mul_sum]
  rw [hExpLHS]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m1 _ => ?_
  simp only [hOrthM, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Direct PPT corollary of `clocked_pairCol_eb_all_lam_sep` (`Theorem 15C.2`, all `λ ∈ (0, 1)`). -/
theorem clocked_pairCol_eb_all_lam_ppt
    (θ α β ψ : ℝ)
    (R : CMatrix (Whole Qubit) (Whole Qubit)) (hR_psd : R.PosSemidef)
    (hR_ZB : ∀ a1 a2 b1 b2 m1 m2 : Qubit, b1 ≠ b2 → R ((a1, b1), m1) ((a2, b2), m2) = 0) :
    (Classification.partialTranspose (partialTraceRight
      (localLiftB (pairColGate θ α β ψ) * R * (localLiftB (pairColGate θ α β ψ))ᴴ))).PosSemidef :=
  isPSDProductSum_ppt (clocked_pairCol_eb_all_lam_sep θ α β ψ R hR_psd hR_ZB)

/-- **Theorem 14B / Theorem 15C.3(i) (Terminal Monomial Gate After `IsClassicalOnA` Is Separable / PPT):**
If `R : CMatrix (Whole M) (Whole M)` satisfies `IsClassicalOnA R` and `u3 : CMatrix (Qubit × M) (Qubit × M)`
is ANY monomial `A`-gate (`u3 (a', m') (a, m) = if m' = π m then W m a' a else 0`, for ANY
permutation `π : M ≃ M` and ANY family of local `2 × 2` matrices `W : M → CMatrix Qubit Qubit`),
then `partialTraceRight (localLiftA u3 * R * (localLiftA u3)ᴴ)` is `IsPSDProductSum` (hence PPT)! -/
theorem isClassicalOnA_terminal_monomial_sep {M : Type} [Fintype M] [DecidableEq M]
    (R : CMatrix (Whole M) (Whole M)) (hR : IsClassicalOnA R)
    (π : M ≃ M) (W : M → CMatrix Qubit Qubit)
    (u3 : CMatrix (Qubit × M) (Qubit × M))
    (hu3 : ∀ a' a : Qubit, ∀ m' m : M, u3 (a', m') (a, m) = if m' = π m then W m a' a else 0) :
    IsPSDProductSum (partialTraceRight (localLiftA u3 * R * (localLiftA u3)ᴴ)) := by
  let PA : (Qubit × M) → CMatrix Qubit Qubit := fun ⟨a, m⟩ =>
    W m * matUnit2 a a * (W m)ᴴ
  let PB : (Qubit × M) → CMatrix Qubit Qubit := fun ⟨a, m⟩ b1 b2 =>
    R ((a, b1), m) ((a, b2), m)
  have hPA_psd : ∀ am : Qubit × M, (PA am).PosSemidef := by
    rintro ⟨a, m⟩
    have hSingle : (matUnit2 a a).PosSemidef := by
      have hEq : matUnit2 a a =
          ketBra (fun x => if x = a then 1 else 0) (fun x => if x = a then 1 else 0) := by
        ext x y; simp only [matUnit2, Matrix.single_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply]
        by_cases hx : x = a <;> by_cases hy : y = a <;> simp_all [eq_comm]
      rw [hEq]; exact Matrix.posSemidef_vecMulVec_self_star _
    exact hSingle.mul_mul_conjTranspose_same (W m)
  have hPB_psd : ∀ am : Qubit × M, (PB am).PosSemidef := by
    rintro ⟨a, m⟩
    let E : CMatrix (Whole M) Qubit := fun x b => if x = ((a, b), m) then 1 else 0
    have hSub : PB (a, m) = Eᴴ * R * E := by
      ext b1 b2
      simp only [PB, Matrix.mul_apply, Matrix.conjTranspose_apply, E]
      rw [Finset.sum_eq_single ((a, b2), m)]
      · rw [Finset.sum_eq_single ((a, b1), m)]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hSub]; exact hR.1.conjTranspose_mul_mul_same E
  refine ⟨Qubit × M, inferInstance, PA, PB, hPA_psd, hPB_psd, ?_⟩
  ext ⟨a1', b1⟩ ⟨a2', b2⟩
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply, PA, PB,
    Fintype.sum_prod_type]
  rw [Fintype.sum_equiv π.symm _ (fun m =>
    (localLiftA u3 * R * (localLiftA u3)ᴴ) ((a1', b1), π m) ((a2', b2), π m))
    (fun m' => by simp)]
  have hP : ∀ (m : M) (a2 : Qubit),
      (W m * matUnit2 a2 a2 * (W m)ᴴ) a1' a2' = W m a1' a2 * star (W m a2' a2) := by
    intro m a2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matUnit2, Matrix.single_apply]
    rw [Finset.sum_eq_single a2]
    · rw [Finset.sum_eq_single a2]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y _ hy; simp [hy.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hPerM : ∀ m : M,
      (localLiftA u3 * R * (localLiftA u3)ᴴ) ((a1', b1), π m) ((a2', b2), π m) =
      ∑ a : Qubit, (W m * matUnit2 a a * (W m)ᴴ) a1' a2' *
        R ((a, b1), m) ((a, b2), m) := by
    intro m
    simp_rw [hP]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_eq_single b2]
    · rw [Finset.sum_eq_single m]
      · rw [localLiftA_apply, if_pos rfl, one_mul, hu3, if_pos rfl]
        rw [Finset.sum_eq_single a2]
        · rw [Finset.sum_eq_single b1]
          · rw [Finset.sum_eq_single m]
            · rw [localLiftA_apply, if_pos rfl, one_mul, hu3, if_pos rfl]; ring
            · intro m1 _ hm1
              rw [localLiftA_apply, if_pos rfl, one_mul, hu3,
                if_neg (fun h => hm1 (π.injective h.symm)), zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro b1' _ hb1'
            refine Finset.sum_eq_zero fun m1 _ => ?_
            rw [localLiftA_apply, if_neg hb1'.symm, zero_mul, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro a1 _ ha1
          refine Finset.sum_eq_zero fun b1' _ => Finset.sum_eq_zero fun m1 _ => ?_
          rw [hR.2 a1 a2 b1' b2 m1 m ha1, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro m2 _ hm2
        rw [localLiftA_apply, if_pos rfl, one_mul, hu3,
          if_neg (fun h => hm2 (π.injective h.symm)), star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b2' _ hb2'
      refine Finset.sum_eq_zero fun m2 _ => ?_
      rw [localLiftA_apply, if_neg hb2'.symm, zero_mul, star_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hPerM]
  exact Finset.sum_comm

/-- Monomial `M_0`-prefix `I_A ⊗ |0⟩⟨0| + UA ⊗ |1⟩⟨1|` on `Qubit × Qubit`. -/
abbrev monoPrefix (UA : CMatrix Qubit Qubit) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun ⟨a', m'⟩ ⟨a, m⟩ =>
    if m' = m then (if m = 0 then (1 : CMatrix Qubit Qubit) a' a else UA a' a) else 0

/-- **Theorem 14B (Subcase Z-mix All-Word Lock — Closing Codex's `Control 16` `g_rot(π/6)`):**
For ANY strict 2-mediator `TypeZ` gate `u2 = |c0⟩⟨0| ⊗ U0 + |c1⟩⟨1| ⊗ U1` (`c0 ≠ c1` in `Qubit`,
`U0, U1 : CMatrix Qubit Qubit`) and ANY monomial `M_0`-prefix `g1 = I_A ⊗ |0⟩⟨0| + UA ⊗ |1⟩⟨1|`,
the `(c1, c0)` off-diagonal entry of `Tr_M((u2 * g1)(|0⟩⟨0|_A ⊗ Y_M)(u2 * g1)ᴴ)` equals
`Complex.I * UA 1 0 * (U0ᴴ * U1) 0 1`!
Hence whenever `u2` is Z-mix (`(U0ᴴ * U1) 0 1 ≠ 0`), exact `Y`-annihilation of `u2 * g1` forces
`UA 1 0 = 0` (`PreservesZOnA g1` for unitary `UA`)! -/
theorem clocked_typeZ_mix_lock
    (c0 c1 : Qubit) (hc : c0 ≠ c1)
    (U0 U1 UA : CMatrix Qubit Qubit) :
    let u2 : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
      fun ⟨a', m'⟩ ⟨a, m⟩ =>
        (if a' = c0 ∧ a = 0 then U0 m' m else 0) + (if a' = c1 ∧ a = 1 then U1 m' m else 0)
    (∑ m' : Qubit,
      ((u2 * monoPrefix UA) * (matUnit2 0 0 ⊗ₖ yGate2) * (u2 * monoPrefix UA)ᴴ) (c1, m') (c0, m')) =
    Complex.I * UA 1 0 * ((U0ᴴ * U1) 0 1) := by
  dsimp only
  have hc' : c1 ≠ c0 := hc.symm
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    monoPrefix, matUnit2, Matrix.single_apply, yGate2, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hc, hc',
    q0_ne_1, q1_ne_0, false_and, true_and, ↓reduceIte,
    zero_add, add_zero, mul_zero, zero_mul, star_zero]
  ring

/-- **Theorem 14B (IsPairCol All-Word Prefix Lock — ALL `λ ∈ (0, 1)`):**
For ANY `IsPairCol` gate `u2 := pairColGate θ α β ψ` (`cos θ ≠ 0`, `sin θ ≠ 0`) and ANY monomial
`M_0`-prefix `g1 = I_A ⊗ |0⟩⟨0| + UA ⊗ |1⟩⟨1|`, exact `Y`-annihilation of `u2 * g1` on `|0⟩⟨0|_A`
at entries `(0, 0)` and `(0, 1)` forces `UA 1 0 = 0`! -/
theorem clocked_pairCol_prefix_lock
    (θ α β ψ : ℝ) (hCos : Real.cos θ ≠ 0) (hSin : Real.sin θ ≠ 0)
    (UA : CMatrix Qubit Qubit)
    (hY00 : ∑ m' : Qubit,
      ((pairColGate θ α β ψ * monoPrefix UA) *
        (matUnit2 0 0 ⊗ₖ yGate2) *
        (pairColGate θ α β ψ * monoPrefix UA)ᴴ)
        (0, m') (0, m') = 0)
    (hY01 : ∑ m' : Qubit,
      ((pairColGate θ α β ψ * monoPrefix UA) *
        (matUnit2 0 0 ⊗ₖ yGate2) *
        (pairColGate θ α β ψ * monoPrefix UA)ᴴ)
        (0, m') (1, m') = 0) :
    UA 1 0 = 0 := by
  let W : CMatrix (Qubit × Qubit) (Qubit × Qubit) := pairColGate θ α β ψ * monoPrefix UA
  have hY : ∀ r c : Qubit,
      ∑ m' : Qubit, (W * (matUnit2 0 0 ⊗ₖ yGate2) * Wᴴ) (r, m') (c, m') =
      Complex.I * (∑ m' : Qubit, W (r, m') (0, 1) * star (W (c, m') (0, 0))) -
      Complex.I * (∑ m' : Qubit, W (r, m') (0, 0) * star (W (c, m') (0, 1))) := by
    intro r c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      matUnit2, Matrix.single_apply, yGate2, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, q0_ne_1,
      and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    ring
  have hW0 : ∀ a' m' : Qubit, W (a', m') (0, 0) = pairColGate θ α β ψ (a', m') (0, 0) := by
    intro a' m'
    simp only [W, monoPrefix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply, q1_ne_0, ↓reduceIte, mul_one, mul_zero, add_zero]
  have hW1 : ∀ a' m' : Qubit,
      W (a', m') (0, 1) =
        pairColGate θ α β ψ (a', m') (0, 1) * UA 0 0 +
        pairColGate θ α β ψ (a', m') (1, 1) * UA 1 0 := by
    intro a' m'
    simp only [W, monoPrefix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      q0_ne_1, q1_ne_0, ↓reduceIte, mul_zero, zero_add]
  -- Compute `∑ m', W (r, m') (0, 1) * star (W (c, m') (0, 0))` in 2 lines via `sum_hEntry2_orth`!
  -- Input `(0, 0)` has `k = 0 + 0 = 0`; `(0, 1)` has `k = 0 + 1 = 1` (ORTHOGONAL!); `(1, 1)` has `k = 1 + 1 = 0` (SURVIVES!)!
  have hCross : ∀ r c : Qubit,
      ∑ m' : Qubit, W (r, m') (0, 1) * star (W (c, m') (0, 0)) =
      UA 1 0 * Complex.exp (Complex.I * (ψ : ℂ)) *
        pairColSiteVec θ α β 1 1 r * star (pairColSiteVec θ α β 0 0 c) := by
    intro r c
    have hExp : ∑ m' : Qubit, W (r, m') (0, 1) * star (W (c, m') (0, 0)) =
        (∑ m' : Qubit, hEntry2 m' (0 + 1) * star (hEntry2 m' (0 + 0))) *
          (phEntry2 ψ 1 * star (phEntry2 ψ 0) * UA 0 0 *
            pairColSiteVec θ α β 0 1 r * star (pairColSiteVec θ α β 0 0 c)) +
        (∑ m' : Qubit, hEntry2 m' (1 + 1) * star (hEntry2 m' (0 + 0))) *
          (phEntry2 ψ 1 * star (phEntry2 ψ 0) * UA 1 0 *
            pairColSiteVec θ α β 1 1 r * star (pairColSiteVec θ α β 0 0 c)) := by
      simp only [hW1, hW0, pairColGate_apply, star_mul', Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m' _ => by ring
    rw [hExp, sum_hEntry2_orth, sum_hEntry2_orth]
    simp only [Fin.reduceAdd, q1_ne_0, ↓reduceIte, zero_mul, zero_add, one_mul, phEntry2, star_one]
    ring
  have hCrossConj : ∀ r c : Qubit,
      ∑ m' : Qubit, W (r, m') (0, 0) * star (W (c, m') (0, 1)) =
      star (UA 1 0 * Complex.exp (Complex.I * (ψ : ℂ))) *
        pairColSiteVec θ α β 0 0 r * star (pairColSiteVec θ α β 1 1 c) := by
    intro r c
    have h1 : ∑ m' : Qubit, W (r, m') (0, 0) * star (W (c, m') (0, 1)) =
        star (∑ m' : Qubit, W (c, m') (0, 1) * star (W (r, m') (0, 0))) := by
      simp only [star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun m' _ => by ring
    rw [h1, hCross c r, star_mul', star_mul', star_star]
    ring
  have h00' : Complex.I * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) *
      (UA 1 0 * Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (ψ : ℂ)) -
       star (UA 1 0) * star (Complex.exp (Complex.I * (α : ℂ))) *
         star (Complex.exp (Complex.I * (ψ : ℂ)))) = 0 := by
    have hEq := hY 0 0
    change _ = _ at hEq
    rw [hY00] at hEq
    rw [hCross, hCrossConj] at hEq
    simp only [pairColSiteVec, Matrix.cons_val_zero, q1_ne_0, ↓reduceIte, star_mul',
      star_ofReal_c] at hEq
    linear_combination -hEq
  have h01' : Complex.I * star (Complex.exp (Complex.I * (β : ℂ))) *
      ((Real.sin θ : ℂ) ^ 2 *
        (UA 1 0 * Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (ψ : ℂ))) +
       (Real.cos θ : ℂ) ^ 2 *
        (star (UA 1 0) * star (Complex.exp (Complex.I * (α : ℂ))) *
          star (Complex.exp (Complex.I * (ψ : ℂ))))) = 0 := by
    have hExpAB : Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (β : ℂ)) := by
      push_cast; rw [mul_add, Complex.exp_add]
    have hEq := hY 0 1
    change _ = _ at hEq
    rw [hY01] at hEq
    rw [hCross, hCrossConj] at hEq
    simp only [pairColSiteVec, Matrix.cons_val_zero, Matrix.cons_val_one, q1_ne_0, ↓reduceIte,
      hExpAB, star_mul', star_neg, star_ofReal_c] at hEq
    linear_combination -hEq
  let z : ℂ := UA 1 0 * Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (ψ : ℂ))
  have hDiff : z - star z = 0 := by
    have hFac : Complex.I * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hCos)) (by exact_mod_cast hSin)
    have h1 : Complex.I * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * (z - star z) = 0 := by
      simpa [z, star_mul', mul_assoc] using h00'
    exact (mul_eq_zero.mp h1).resolve_left hFac
  have hz_eq : star z = z := (sub_eq_zero.mp hDiff).symm
  have hSum : ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) * z = 0 := by
    have hFac : Complex.I * star (Complex.exp (Complex.I * (β : ℂ))) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (star_ne_zero.mpr (Complex.exp_ne_zero _))
    have h1 : (Real.sin θ : ℂ) ^ 2 * z + (Real.cos θ : ℂ) ^ 2 * star z = 0 := by
      have hY' : Complex.I * star (Complex.exp (Complex.I * (β : ℂ))) *
          ((Real.sin θ : ℂ) ^ 2 * z + (Real.cos θ : ℂ) ^ 2 * star z) = 0 := by
        simpa [z, star_mul', mul_assoc] using h01'
      exact (mul_eq_zero.mp hY').resolve_left hFac
    rw [hz_eq] at h1
    linear_combination h1
  have hCS : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  rw [hCS, one_mul] at hSum
  have hExpNe : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (ψ : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hZ' : UA 1 0 * (Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (ψ : ℂ))) = 0 := by
    simpa [z, mul_assoc] using hSum
  exact (mul_eq_zero.mp hZ').resolve_right hExpNe

/-- **Theorem 15C.3(ii) (Exact Adjoint Diagonal-B1 Pullback Identities on `pairColGate`):**
For `u2 := pairColGate θ α β ψ` (mapping `M_1 → M_0`), define the `B`-traced pullback
`X_b(O_B) := Tr_B((O_B ⊗ I_{M_0}) * u2 * (|b⟩⟨b|_B ⊗ E_{01}^{M_1}) * u2ᴴ)`.
Then for ALL `θ, α, β, ψ ∈ ℝ`:
1. `X_0(Z_B) = e^{-iψ} * (H * E01 * H)` and `X_1(Z_B) = e^{-iψ} * (H * E10 * H)`;
2. `X_0(I_B) = e^{-iψ} * cos(2θ) * (H * E01 * H)` and `X_1(I_B) = -e^{-iψ} * cos(2θ) * (H * E10 * H)`;
3. `(H * E01 * H) + (H * E10 * H) = Z_M` and `(H * E01 * H) - (H * E10 * H) = -I • Y_M`.
Consequently, whenever `cos(2θ) ≠ 0` (`λ ≠ 1/√2`), eliminating between `O_B = Z_B` and `O_B = I_B`
forces pure-slice annihilation of BOTH `Z_M` and `Y_M` on BOTH slices of any intra-slot prefix `u1`! -/
theorem clocked_adjoint_pullback_identities (θ α β ψ : ℝ) :
    let u2 := pairColGate θ α β ψ
    let trB : CMatrix (Qubit × Qubit) (Qubit × Qubit) → CMatrix Qubit Qubit → CMatrix Qubit Qubit :=
      fun M4 OB m1 m2 => ∑ b1 : Qubit, ∑ b2 : Qubit, OB b2 b1 * M4 (b1, m1) (b2, m2)
    let M0 := u2 * (matUnit2 0 0 ⊗ₖ matUnit2 0 1) * u2ᴴ
    let M1 := u2 * (matUnit2 1 1 ⊗ₖ matUnit2 0 1) * u2ᴴ
    let HE01H := hadamard2 * matUnit2 0 1 * hadamard2
    let HE10H := hadamard2 * matUnit2 1 0 * hadamard2
    let epm := Complex.exp (-(Complex.I * (ψ : ℂ)))
    trB M0 zGate2 = epm • HE01H ∧
    trB M1 zGate2 = epm • HE10H ∧
    trB M0 1 = (epm * (Real.cos (2 * θ) : ℂ)) • HE01H ∧
    trB M1 1 = (-(epm * (Real.cos (2 * θ) : ℂ))) • HE10H ∧
    HE01H + HE10H = zGate2 ∧
    HE01H - HE10H = (-Complex.I) • yGate2 := by
  dsimp only
  have h2 := inv_sqrt2_sq
  have hCS : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hCos2 : (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
    exact_mod_cast Real.cos_two_mul' θ
  have hea := exp_I_mul_star α
  have heb := exp_I_mul_star β
  have hExpAB : Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (β : ℂ)) := by
    push_cast; rw [mul_add, Complex.exp_add]
  have hStarPsi := star_exp_I_eq ψ
  -- Clean entry formula for `hadamard2 * matUnit2 k1 k2 * hadamard2`:
  have hHUnit : ∀ k1 k2 m1 m2 : Qubit,
      (hadamard2 * matUnit2 k1 k2 * hadamard2) m1 m2 = hEntry2 m1 k1 * hEntry2 m2 k2 := by
    intro k1 k2 m1 m2
    have hHad : ∀ i j : Qubit, hadamard2 i j = hEntry2 i j := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [hadamard2, hEntry2]
    simp only [Matrix.mul_apply, matUnit2, Matrix.single_apply, hHad]
    rw [Finset.sum_eq_single k2]
    · rw [Finset.sum_eq_single k1]
      · simp only [and_self, ↓reduceIte, mul_one, hEntry2_symm k2 m2]
      · intro x _ hx; simp [hx.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y _ hy
      have hZ : ∑ x : Qubit, hEntry2 m1 x * (if k1 = x ∧ k2 = y then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [hy.symm]
      rw [hZ, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hM_red : ∀ (b b1 b2 m1 m2 : Qubit),
      (pairColGate θ α β ψ * (matUnit2 b b ⊗ₖ matUnit2 0 1) * (pairColGate θ α β ψ)ᴴ) (b1, m1) (b2, m2) =
      pairColGate θ α β ψ (b1, m1) (b, 0) * star (pairColGate θ α β ψ (b2, m2) (b, 1)) := by
    intro b b1 b2 m1 m2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      matUnit2, Matrix.single_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single (1 : Qubit)]
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single (0 : Qubit)]
          · simp
          · intro x _ hx; simp [hx.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy
        have hZ : ∑ x : Qubit, ∑ z : Qubit,
            pairColGate θ α β ψ (b1, m1) (x, z) *
              ((if b = x ∧ b = b then (1 : ℂ) else 0) * if 0 = z ∧ 1 = y then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun z _ => by simp [hy.symm]
        rw [hZ, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      have hZ : ∑ a : Qubit, ∑ z : Qubit,
          pairColGate θ α β ψ (b1, m1) (a, z) *
            ((if b = a ∧ b = x then (1 : ℂ) else 0) * if 0 = z ∧ 1 = y then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => by simp [hx.symm]
      rw [hZ, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Factor `trB (M_b) (diag d0 d1)` cleanly via `pairColGate_apply`!
  have hTrDiag : ∀ (b : Qubit) (d0 d1 : ℂ) (m1 m2 : Qubit),
      (∑ b1 : Qubit, ∑ b2 : Qubit,
        (!![d0, 0; 0, d1] : CMatrix Qubit Qubit) b2 b1 *
          (pairColGate θ α β ψ * (matUnit2 b b ⊗ₖ matUnit2 0 1) * (pairColGate θ α β ψ)ᴴ)
            (b1, m1) (b2, m2)) =
      Complex.exp (-(Complex.I * (ψ : ℂ))) *
      (d0 * pairColSiteVec θ α β b 0 0 * star (pairColSiteVec θ α β b 1 0) +
       d1 * pairColSiteVec θ α β b 0 1 * star (pairColSiteVec θ α β b 1 1)) *
      (hEntry2 m1 (b + 0) * hEntry2 m2 (b + 1)) := by
    intro b d0 d1 m1 m2
    simp only [Fin.sum_univ_two, hM_red, pairColGate_apply, hEntry2_star, phEntry2, ↓reduceIte,
      q1_ne_0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', hStarPsi]
    ring
  have hZ_eq : zGate2 = !![(1 : ℂ), 0; 0, -1] := rfl
  have h1_eq : (1 : CMatrix Qubit Qubit) = !![(1 : ℂ), 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext m1 m2; rw [hZ_eq, hTrDiag]; simp only [Matrix.smul_apply, smul_eq_mul, hHUnit]
    have hCoeff : (1 : ℂ) * pairColSiteVec θ α β 0 0 0 * star (pairColSiteVec θ α β 0 1 0) +
        (-1 : ℂ) * pairColSiteVec θ α β 0 0 1 * star (pairColSiteVec θ α β 0 1 1) = 1 := by
      simp only [pairColSiteVec, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        q1_ne_0, star_mul', star_neg, star_ofReal_c]
      linear_combination hCS + (Real.sin θ : ℂ) ^ 2 * heb
    rw [hCoeff, mul_one]; simp only [add_zero, zero_add]
  · ext m1 m2; rw [hZ_eq, hTrDiag]; simp only [Matrix.smul_apply, smul_eq_mul, hHUnit]
    have hCoeff : (1 : ℂ) * pairColSiteVec θ α β 1 0 0 * star (pairColSiteVec θ α β 1 1 0) +
        (-1 : ℂ) * pairColSiteVec θ α β 1 0 1 * star (pairColSiteVec θ α β 1 1 1) = 1 := by
      simp only [pairColSiteVec, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        q1_ne_0, hExpAB, star_mul', star_neg, star_ofReal_c]
      linear_combination hCS + (Real.cos θ : ℂ) ^ 2 * heb +
        ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 *
          (Complex.exp (Complex.I * (β : ℂ)) * star (Complex.exp (Complex.I * (β : ℂ))))) * hea
    rw [hCoeff, mul_one]; simp only [add_zero, Fin.reduceAdd]
  · ext m1 m2; rw [h1_eq, hTrDiag, hCos2]; simp only [Matrix.smul_apply, smul_eq_mul, hHUnit]
    have hCoeff : (1 : ℂ) * pairColSiteVec θ α β 0 0 0 * star (pairColSiteVec θ α β 0 1 0) +
        (1 : ℂ) * pairColSiteVec θ α β 0 0 1 * star (pairColSiteVec θ α β 0 1 1) =
        (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
      simp only [pairColSiteVec, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        q1_ne_0, star_mul', star_neg, star_ofReal_c]
      linear_combination -((Real.sin θ : ℂ) ^ 2) * heb
    rw [hCoeff]; simp only [add_zero, zero_add]
  · ext m1 m2; rw [h1_eq, hTrDiag, hCos2]; simp only [Matrix.smul_apply, smul_eq_mul, hHUnit]
    have hCoeff : (1 : ℂ) * pairColSiteVec θ α β 1 0 0 * star (pairColSiteVec θ α β 1 1 0) +
        (1 : ℂ) * pairColSiteVec θ α β 1 0 1 * star (pairColSiteVec θ α β 1 1 1) =
        -((Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2) := by
      simp only [pairColSiteVec, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        q1_ne_0, hExpAB, star_mul', star_neg, star_ofReal_c]
      linear_combination -((Real.cos θ : ℂ) ^ 2) * heb +
        ((Real.sin θ : ℂ) ^ 2 - (Real.cos θ : ℂ) ^ 2 *
          (Complex.exp (Complex.I * (β : ℂ)) * star (Complex.exp (Complex.I * (β : ℂ))))) * hea
    rw [hCoeff]; simp only [add_zero, Fin.reduceAdd]; ring
  · ext m1 m2
    simp only [Matrix.add_apply, hHUnit]
    induction m1 using qubit_cases <;> induction m2 using qubit_cases <;>
      (simp only [hEntry2, zGate2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        q0_ne_1, and_self, and_false, false_and, ↓reduceIte];
       first | ring1 | linear_combination 2 * h2 | linear_combination -2 * h2)
  · ext m1 m2
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hHUnit]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    induction m1 using qubit_cases <;> induction m2 using qubit_cases <;>
      (simp only [hEntry2, yGate2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        q0_ne_1, and_self, and_false, false_and, ↓reduceIte];
       first | ring1 | linear_combination 2 * h2 + hI2 | linear_combination -2 * h2 - hI2)

/-- **Theorem 15C.3(ii) (3-Line Diagonal-B1 Population Upgrade):**
If `w0, w1 : ℝ` are nonzero real weights and `d0, d1 : ℂ` satisfy Strict B2 real-off-diagonal
population containment `(w0 * d0 + w1 * d1).im = 0` AND adjoint-pullback annihilation
`w0 * star d0 + w1 * d1 = 0`, then `w0 * d0 + w1 * d1 = 0` (upgrading to full Diagonal B1
population containment)! -/
theorem clocked_diagB1_pop_upgrade (w0 w1 : ℝ) (d0 d1 : ℂ)
    (hIm : ((w0 : ℂ) * d0 + (w1 : ℂ) * d1).im = 0)
    (hConj : (w0 : ℂ) * star d0 + (w1 : ℂ) * d1 = 0) :
    (w0 : ℂ) * d0 + (w1 : ℂ) * d1 = 0 := by
  have hRe := congrArg Complex.re hConj
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.star_def, Complex.conj_re, Complex.zero_re] at hRe
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re]
    exact hRe
  · simpa using hIm

end SoundClockedR2Closure

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs
