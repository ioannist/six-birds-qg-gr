import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Repair

/-! # Rank-3 Strict B2 Complete One-Site Gate Classification (`lamA = -1` Equatorial + Unified Joint-Eigenspace Algebra)

Imports frozen `HeadlineShadowGQuantumB2R3Repair` (which already provides `r3_tilted_isPureChoiA`,
`r3_classD_Z_axis_lock`, `pureChoi_connected_involution`, `theorem_R3_3_pauli_kernel_pure_choi`,
and `r3_exists_indefinite_kernel_frame`) and establishes the complete, zero-gap classification of
EVERY equatorial (`lamA = -1`) one-site gate `g` (`localLiftA g ∈ ctx.G`):

1. **Section 1 (`R3ClassifyHelpers`):**
   - `R3BlockFamily.phaseRotateB`: equatorial `B`-phase rotation (`B ↦ u • B`, `|u| = 1`),
   - `diag_const_on_connected_of_comm`: any diagonal commuting with `diag(X) + c • H` (`c ≠ 0`)
     on a connected component `c` is constant on `c`,
   - `R3BlockFamily.exists_ker_cK_adapted_onb`: exact trichotomy for `rank_ℝ(b|_{ker cK}) ∈ {0, 1, 2}`,
   - `normal_sq_mulVec_zero`: 3-line normal-nilpotent lemma (`N` normal, `N (N y) = 0 → N y = 0`).
2. **Section 2 (`Case3Rank2SplusKill`):**
   - `r3_rank2_kill_Splus`: Theorem R3.2 (4-line linear-dependence kill `b₂ = r₁`) combined with
     `theorem_R3_1_rank2_bipartite_edges`, proving `DK v₁|_C = 0 ∧ DK v₂|_C = 0` on every
     non-isolated connected component `C` when `rank_ℝ(b|_P) = 2`.
3. **Section 3 (`Case2Rank1CompReduction`):**
   - `r3_rank1_comp_reduction`: wires `lemma_R2_2_crossing_edge_kill`, `theorem_R2_3a_kill_Splus_rank1`,
     `lemma_R2_3b_im_D1_const_on_edge`, `theorem_13B_complex_frobenius_kill`, and
     `theorem_R2_3b_subcaseA_c3_zero` on connected components `C`, proving `DK v₁|_C = 0`,
     constant `DB v₁|_C = β₁(C)`, and either `∀ C, DK v₂|_C = 0` OR `∀ v, F.cK v = 0`.
4. **Section 4 (`UnifiedJointEigenspaceMaster`):**
   - `r3_joint_eigenspace_identities`: 5-line basis-free joint-eigenvector algebra on `S_-^P`,
   - `r3_commuting_B_comp_involution`: proves EVERY non-isolated component `C` in Case 3 or
     Case 2a has a 2-eigenvalue Hermitian `M₀(C) = X_C + H|_C` (exact involution `Gtilde_C`),
     cleanly separating **Pure-Choi on non-isolated components** (`cK v₃ = 0`) vs
     **Control D** (`cK v₃ ≠ 0`, `Q = (1/2) K(v₃)`, `Q^3 = Q`, `c_Q ≠ 0`),
   - `r3_boundaryB1_comp_structure`: exact component dichotomy `C ⊆ S_+^P` (all `B = 0`) vs
     `C ⊆ S_-^P` (constant `DB v₁|_C, DB v₂|_C`, exact involution `Gtilde_C = μ⁻¹ K₃|_C`
     anticommuting with `B₃|_C`).
5. **Section 5 (`MasterOneSiteClassification`):**
   - `R3OneSiteClass` and `r3_oneSite_gate_classification`: complete 5-way exhaustive
     classification of ANY local `A`-gate `g` directly from `QuantumContext B`!
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Classify
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Repair
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ### Section 1: Phase Rotation, Connected Commutant Scalar Lemma, ONB Trichotomy, Normal-Nilpotent Lemma -/

section R3ClassifyHelpers

/-- Phase-rotate the off-diagonal block `B` of an `R3BlockFamily` by a unit complex scalar `u`
(`u * star u = 1`), leaving `A, E, DK, cK` completely unchanged and multiplying `B, DB, b` by `u`. -/
def phaseRotateB {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} {lam : ℝ} (F : R3BlockFamily M H lam)
    (u : ℂ) (hu : u * star u = 1) : R3BlockFamily M H lam where
  hH_herm := F.hH_herm
  hH_diag := F.hH_diag
  A := F.A
  B := u • F.B
  E := F.E
  DK := F.DK
  cK := F.cK
  DB := {
    toFun := fun v i => u * F.DB v i
    map_add' := fun x y => by ext i; simp [mul_add]
    map_smul' := fun r x => by ext i; simp [Complex.real_smul]; ring
  }
  b := u • F.b
  A_herm := F.A_herm
  E_herm := F.E_herm
  hK := F.hK
  hB := fun v => by
    change u • F.B v = Matrix.diagonal (fun i => u * F.DB v i) + (u * F.b v) • H
    rw [F.hB v, smul_add, smul_smul]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h]
  hSq00 := fun v => by
    change F.A v * F.A v + (u • F.B v) * (u • F.B v)ᴴ = ((vec3Dot v v : ℝ) : ℂ) • 1
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hu, one_smul]
    exact F.hSq00 v
  hSq11 := fun v => by
    change (u • F.B v)ᴴ * (u • F.B v) + F.E v * F.E v = ((vec3Dot v v : ℝ) : ℂ) • 1
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm, hu, one_smul]
    exact F.hSq11 v
  hSq01 := fun v => by
    change F.A v * (u • F.B v) + (u • F.B v) * F.E v = 0
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, F.hSq01 v, smul_zero]
  hAnti00 := fun v₁ v₂ v₃ hONB => by
    change F.A v₁ * F.A v₂ + F.A v₂ * F.A v₁ +
        (u • F.B v₁) * (u • F.B v₂)ᴴ + (u • F.B v₂) * (u • F.B v₁)ᴴ = 0
    have hu' : star u * u = 1 := by rw [mul_comm, hu]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu', one_smul]
    exact F.hAnti00 v₁ v₂ v₃ hONB
  hAnti01 := fun v₁ v₂ v₃ hONB => by
    change F.A v₁ * (u • F.B v₂) + (u • F.B v₁) * F.E v₂ +
        F.A v₂ * (u • F.B v₁) + (u • F.B v₂) * F.E v₁ = 0
    have hEq : F.A v₁ * (u • F.B v₂) + (u • F.B v₁) * F.E v₂ +
        F.A v₂ * (u • F.B v₁) + (u • F.B v₂) * F.E v₁ =
        u • (F.A v₁ * F.B v₂ + F.B v₁ * F.E v₂ + F.A v₂ * F.B v₁ + F.B v₂ * F.E v₁) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add]
    rw [hEq, F.hAnti01 v₁ v₂ v₃ hONB, smul_zero]
  hProd00 := fun v₁ v₂ v₃ hONB => by
    change F.A v₁ * F.A v₂ + (u • F.B v₁) * (u • F.B v₂)ᴴ = Complex.I • F.A v₃
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu, one_smul]
    exact F.hProd00 v₁ v₂ v₃ hONB
  hProd01 := fun v₁ v₂ v₃ hONB => by
    change F.A v₁ * (u • F.B v₂) + (u • F.B v₁) * F.E v₂ = Complex.I • (u • F.B v₃)
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, F.hProd01 v₁ v₂ v₃ hONB, smul_comm]
  hProd11 := fun v₁ v₂ v₃ hONB => by
    change (u • F.B v₁)ᴴ * (u • F.B v₂) + F.E v₁ * F.E v₂ = Complex.I • F.E v₃
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm, hu, one_smul]
    exact F.hProd11 v₁ v₂ v₃ hONB

/-- If a function `f : M → α` agrees across every `H`-edge (`H i j ≠ 0 → f i = f j`), then `f` is
constant on every connected component `c : GraphComp H hH`. -/
lemma const_on_comp_of_edge_eq {M α : Type*} {H : CMatrix M M} (hH : H.IsHermitian)
    (f : M → α) (hEdge : ∀ i j : M, i ≠ j → H i j ≠ 0 → f i = f j)
    {i j : M} (hComp : compOf H hH i = compOf H hH j) :
    f i = f j := by
  have hReach : graphReach H i j := (compOf_eq_iff H hH i j).mp hComp
  clear hComp
  induction hReach with
  | refl => rfl
  | tail _ hab ih => exact ih.trans (hEdge _ _ hab.1 hab.2)

/-- If a function `s : M → ℝ` flips sign across every `H`-edge (`H i j ≠ 0 → s i + s j = 0`),
then `s` has constant absolute value on every connected component `c : GraphComp H hH`,
and if `s i₀ ≠ 0` at some `i₀` in `c`, then `s i = ± |s i₀|` on all of `c` giving a bipartition
`sig : M → ℝ` with `sig i ^ 2 = 1` and `s i = |s i₀| * sig i` on `c`. -/
lemma bipartite_sign_on_comp_of_edge_neg {M : Type*} {H : CMatrix M M} (hH : H.IsHermitian)
    (s : M → ℝ) (hEdge : ∀ i j : M, i ≠ j → H i j ≠ 0 → s i + s j = 0)
    (c : GraphComp H hH) (i₀ : M) (hi₀ : compOf H hH i₀ = c) (hs₀ : s i₀ ≠ 0) :
    ∃ (d : ℝ) (sig : M → ℝ), 0 < d ∧
      (∀ i, sig i ^ 2 = 1) ∧
      (∀ i, compOf H hH i = c → s i = d * sig i) ∧
      (∀ i j, compOf H hH i = c → compOf H hH j = c → i ≠ j → H i j ≠ 0 → sig i + sig j = 0) := by
  have hSq_const : ∀ i, compOf H hH i = c → s i ^ 2 = s i₀ ^ 2 := by
    intro i hi
    have hComp : compOf H hH i₀ = compOf H hH i := hi₀.trans hi.symm
    exact (const_on_comp_of_edge_eq hH (fun k => s k ^ 2)
      (fun a b hab hHab => by
        dsimp only
        have hsb : s b = -s a := by linarith [hEdge a b hab hHab]
        rw [hsb]; ring) hComp).symm
  let d : ℝ := |s i₀|
  have hd_pos : 0 < d := abs_pos.mpr hs₀
  let sig : M → ℝ := fun i => if compOf H hH i = c then s i / d else 1
  refine ⟨d, sig, hd_pos, ?_, ?_, ?_⟩
  · intro i
    dsimp only [sig]
    split_ifs with hi
    · have h1 := hSq_const i hi
      have hd2 : d ^ 2 = s i₀ ^ 2 := sq_abs (s i₀)
      field_simp [hd_pos.ne']; linarith
    · norm_num
  · intro i hi
    dsimp only [sig]; rw [if_pos hi]; field_simp [hd_pos.ne']
  · intro i j hi hj hij hHij
    dsimp only [sig]; rw [if_pos hi, if_pos hj]
    have hSum := hEdge i j hij hHij
    field_simp [hd_pos.ne']; linarith

/-- Any diagonal matrix `D = diag f` commuting with `diag x + c • H` (`c ≠ 0`) is constant on
every connected component of `H`. -/
lemma diag_const_on_comp_of_comm_inLC {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (hH : H.IsHermitian)
    (f x : M → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hComm : Matrix.diagonal f * (Matrix.diagonal x + c • H) =
      (Matrix.diagonal x + c • H) * Matrix.diagonal f)
    {i j : M} (hComp : compOf H hH i = compOf H hH j) :
    f i = f j := by
  apply const_on_comp_of_edge_eq hH f _ hComp
  intro a b hab hHab
  have h := congrFun (congrFun hComm a) b
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply,
    hab, ite_false, zero_add, Matrix.smul_apply, smul_eq_mul] at h
  have hFac : (f a - f b) * (c * H a b) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_right (mul_ne_zero hc hHab))

/-- Adjoint inner-product identity `⟨u, A v⟩ = ⟨Aᴴ u, v⟩`. -/
lemma inner_mulVec_eq_conjTranspose {M : Type*} [Fintype M]
    (A : CMatrix M M) (u v : M → ℂ) :
    ∑ i : M, star (u i) * (A.mulVec v) i = ∑ j : M, star ((Aᴴ.mulVec u) j) * v j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- **3-Line Normal-Nilpotent Lemma (Basis-Free):**
For ANY normal matrix `N : CMatrix M M` (`N * Nᴴ = Nᴴ * N`) and ANY vector `y : M → ℂ`,
if `N.mulVec (N.mulVec y) = 0`, then `N.mulVec y = 0`! -/
lemma normal_sq_mulVec_zero {M : Type*} [Fintype M] [DecidableEq M]
    (N : CMatrix M M) (hNorm : N * Nᴴ = Nᴴ * N)
    (y : M → ℂ) (hSq : N.mulVec (N.mulVec y) = 0) :
    N.mulVec y = 0 := by
  have hNormEq : ∀ z : M → ℂ,
      ∑ i : M, star ((Nᴴ.mulVec z) i) * (Nᴴ.mulVec z) i =
      ∑ i : M, star ((N.mulVec z) i) * (N.mulVec z) i := fun z => by
    calc ∑ i : M, star ((Nᴴ.mulVec z) i) * (Nᴴ.mulVec z) i
        = ∑ j : M, star (z j) * (N.mulVec (Nᴴ.mulVec z)) j := by
          simpa [Matrix.conjTranspose_conjTranspose] using
            (inner_mulVec_eq_conjTranspose N z (Nᴴ.mulVec z)).symm
      _ = ∑ j : M, star (z j) * ((N * Nᴴ).mulVec z) j := by rw [Matrix.mulVec_mulVec]
      _ = ∑ j : M, star (z j) * ((Nᴴ * N).mulVec z) j := by rw [hNorm]
      _ = ∑ j : M, star (z j) * (Nᴴ.mulVec (N.mulVec z)) j := by rw [Matrix.mulVec_mulVec]
      _ = ∑ i : M, star ((N.mulVec z) i) * (N.mulVec z) i := by
          simpa [Matrix.conjTranspose_conjTranspose] using
            inner_mulVec_eq_conjTranspose Nᴴ z (N.mulVec z)
  have hAdjNy : Nᴴ.mulVec (N.mulVec y) = 0 := by
    have h0 := hNormEq (N.mulVec y)
    rw [hSq] at h0
    simp only [Pi.zero_apply, star_zero, mul_zero, Finset.sum_const_zero] at h0
    have hRe := congrArg Complex.re h0
    simp only [Complex.re_sum, Complex.zero_re] at hRe
    have hTerm : ∀ i : M, (star ((Nᴴ.mulVec (N.mulVec y)) i) * (Nᴴ.mulVec (N.mulVec y)) i).re =
        Complex.normSq ((Nᴴ.mulVec (N.mulVec y)) i) := fun i => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hTerm] at hRe
    ext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hRe i (Finset.mem_univ i))
  have hNy0 : ∑ i : M, star ((N.mulVec y) i) * (N.mulVec y) i = 0 := by
    have h1 := (inner_mulVec_eq_conjTranspose Nᴴ y (N.mulVec y)).symm
    simp only [Matrix.conjTranspose_conjTranspose] at h1
    rw [h1, hAdjNy]; simp
  have hRe := congrArg Complex.re hNy0
  simp only [Complex.re_sum, Complex.zero_re] at hRe
  have hTerm : ∀ i : M, (star ((N.mulVec y) i) * (N.mulVec y) i).re =
      Complex.normSq ((N.mulVec y) i) := fun i => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  simp_rw [hTerm] at hRe
  ext i
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hRe i (Finset.mem_univ i))

/-- Corollary: for any normal matrix `B` and scalar `z`, if `B.mulVec ψ = z • ψ`,
then `Bᴴ.mulVec ψ = star z • ψ`! -/
lemma normal_conjTranspose_eigenvector {M : Type*} [Fintype M] [DecidableEq M]
    (B : CMatrix M M) (hNorm : B * Bᴴ = Bᴴ * B) (z : ℂ) (ψ : M → ℂ)
    (hEig : B.mulVec ψ = z • ψ) :
    Bᴴ.mulVec ψ = star z • ψ := by
  let N : CMatrix M M := B - z • 1
  have hN_adj : Nᴴ = Bᴴ - star z • 1 := by
    simp [N, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  have hN_norm : N * Nᴴ = Nᴴ * N := by
    rw [hN_adj]; dsimp only [N]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hNorm]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hNψ : N.mulVec ψ = 0 := by
    ext i; simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.zero_apply, hEig, sub_self]
  have hNormEq : ∑ i : M, star ((Nᴴ.mulVec ψ) i) * (Nᴴ.mulVec ψ) i =
      ∑ i : M, star ((N.mulVec ψ) i) * (N.mulVec ψ) i := by
    calc ∑ i : M, star ((Nᴴ.mulVec ψ) i) * (Nᴴ.mulVec ψ) i
        = ∑ j : M, star (ψ j) * (N.mulVec (Nᴴ.mulVec ψ)) j := by
          simpa [Matrix.conjTranspose_conjTranspose] using
            (inner_mulVec_eq_conjTranspose N ψ (Nᴴ.mulVec ψ)).symm
      _ = ∑ j : M, star (ψ j) * ((N * Nᴴ).mulVec ψ) j := by rw [Matrix.mulVec_mulVec]
      _ = ∑ j : M, star (ψ j) * ((Nᴴ * N).mulVec ψ) j := by rw [hN_norm]
      _ = ∑ j : M, star (ψ j) * (Nᴴ.mulVec (N.mulVec ψ)) j := by rw [Matrix.mulVec_mulVec]
      _ = ∑ i : M, star ((N.mulVec ψ) i) * (N.mulVec ψ) i := by
          simpa [Matrix.conjTranspose_conjTranspose] using
            inner_mulVec_eq_conjTranspose Nᴴ ψ (N.mulVec ψ)
  rw [hNψ] at hNormEq
  simp only [Pi.zero_apply, star_zero, mul_zero, Finset.sum_const_zero] at hNormEq
  have hRe := congrArg Complex.re hNormEq
  simp only [Complex.re_sum, Complex.zero_re] at hRe
  have hTerm : ∀ i : M, (star ((Nᴴ.mulVec ψ) i) * (Nᴴ.mulVec ψ) i).re =
      Complex.normSq ((Nᴴ.mulVec ψ) i) := fun i => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  simp_rw [hTerm] at hRe
  have hNadj0 : Nᴴ.mulVec ψ = 0 := by
    ext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hRe i (Finset.mem_univ i))
  ext i
  have h := congrFun hNadj0 i
  simp only [hN_adj, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at h
  exact sub_eq_zero.mp h

/-- Rotate `(v₁, v₂)` inside their oriented plane by `(c, s)` with `c^2 + s^2 = 1`:
`(c • v₁ + s • v₂, (-s) • v₁ + c • v₂, v₃)` is still an oriented ONB! -/
lemma isOrientedONB_rotate_plane {v₁ v₂ v₃ : Fin 3 → ℝ} (h : IsOrientedONB v₁ v₂ v₃)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    IsOrientedONB (c • v₁ + s • v₂) ((-s) • v₁ + c • v₂) v₃ := by
  rcases h with ⟨h11, h22, h33, h12, h13, h23, hCross⟩
  have h21 : vec3Dot v₂ v₁ = 0 := by rw [vec3Dot_comm]; exact h12
  refine ⟨?_, ?_, h33, ?_, ?_, ?_, ?_⟩
  · simp only [vec3Dot_add_left, vec3Dot_add_right, vec3Dot_smul_left, vec3Dot_smul_right,
      h11, h22, h12, h21]; nlinarith
  · simp only [vec3Dot_add_left, vec3Dot_add_right, vec3Dot_smul_left, vec3Dot_smul_right,
      h11, h22, h12, h21]; nlinarith
  · simp only [vec3Dot_add_left, vec3Dot_add_right, vec3Dot_smul_left, vec3Dot_smul_right,
      h11, h22, h12, h21]; ring
  · simp only [vec3Dot_add_left, vec3Dot_smul_left, h13, h23]; ring
  · simp only [vec3Dot_add_left, vec3Dot_smul_left, h13, h23]; ring
  · ext k
    have hC := congrFun hCross k
    fin_cases k
    · simp only [vec3Cross, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta,
        Matrix.cons_val_zero] at hC ⊢
      rw [hC]; linear_combination -(v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1) * hcs
    · simp only [vec3Cross, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_zero] at hC ⊢
      rw [hC]; linear_combination -(v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2) * hcs
    · simp only [vec3Cross, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceFinMk,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hC ⊢
      rw [hC]; linear_combination -(v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * hcs

/-- Swapping `(v₁, v₂)` and negating `v₃` preserves `IsOrientedONB`. -/
lemma isOrientedONB_swap_neg {v₁ v₂ v₃ : Fin 3 → ℝ} (h : IsOrientedONB v₁ v₂ v₃) :
    IsOrientedONB v₂ v₁ (-v₃) := by
  rcases h with ⟨h11, h22, h33, h12, h13, h23, hCross⟩
  have hNegDot : ∀ u v : Fin 3 → ℝ, vec3Dot u (-v) = -vec3Dot u v := fun u v => by
    simp only [vec3Dot, Pi.neg_apply]; ring
  have hNegBoth : vec3Dot (-v₃) (-v₃) = vec3Dot v₃ v₃ := by simp only [vec3Dot, Pi.neg_apply]; ring
  refine ⟨h22, h11, by rw [hNegBoth, h33], by rw [vec3Dot_comm, h12],
    by rw [hNegDot, h23, neg_zero], by rw [hNegDot, h13, neg_zero], ?_⟩
  ext k
  have hC := congrFun hCross k
  fin_cases k
  · simp only [vec3Cross, Pi.neg_apply, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero] at hC ⊢; linarith
  · simp only [vec3Cross, Pi.neg_apply, Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hC ⊢; linarith
  · simp only [vec3Cross, Pi.neg_apply, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hC ⊢; linarith

/-- Cyclic shift `(v₁, v₂, v₃) ↦ (v₂, v₃, v₁)` preserves `IsOrientedONB`. -/
lemma isOrientedONB_cycle1 {v₁ v₂ v₃ : Fin 3 → ℝ} (h : IsOrientedONB v₁ v₂ v₃) :
    IsOrientedONB v₂ v₃ v₁ := by
  rcases h with ⟨h11, h22, h33, h12, h13, h23, hCross⟩
  refine ⟨h22, h33, h11, h23, by rw [vec3Dot_comm]; exact h12, by rw [vec3Dot_comm]; exact h13, ?_⟩
  have hc0 := congrFun hCross 0; have hc1 := congrFun hCross 1; have hc2 := congrFun hCross 2
  simp only [vec3Cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at hc0 hc1 hc2
  simp only [vec3Dot] at h22 h12
  ext k; fin_cases k
  · simp only [vec3Cross, Matrix.cons_val_zero, Fin.isValue, Fin.zero_eta]
    rw [hc1, hc2]; linear_combination -v₁ 0 * h22 + v₂ 0 * h12
  · simp only [vec3Cross, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue, Fin.mk_one]
    rw [hc0, hc2]; linear_combination -v₁ 1 * h22 + v₂ 1 * h12
  · simp only [vec3Cross, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceFinMk]
    rw [hc0, hc1]; linear_combination -v₁ 2 * h22 + v₂ 2 * h12

/-- Double cyclic shift `(v₁, v₂, v₃) ↦ (v₃, v₁, v₂)` preserves `IsOrientedONB`. -/
lemma isOrientedONB_cycle2 {v₁ v₂ v₃ : Fin 3 → ℝ} (h : IsOrientedONB v₁ v₂ v₃) :
    IsOrientedONB v₃ v₁ v₂ :=
  isOrientedONB_cycle1 (isOrientedONB_cycle1 h)

/-- `(v₁, v₂, v₃) ↦ (v₁, v₃, -v₂)` preserves `IsOrientedONB`. -/
lemma isOrientedONB_13m2 {v₁ v₂ v₃ : Fin 3 → ℝ} (h : IsOrientedONB v₁ v₂ v₃) :
    IsOrientedONB v₁ v₃ (-v₂) :=
  isOrientedONB_swap_neg (isOrientedONB_cycle2 h)

/-- Expansion of any vector in an oriented orthonormal basis of `ℝ³`. -/
lemma vec3_onb_expand {v₁ v₂ v₃ : Fin 3 → ℝ} (hONB : IsOrientedONB v₁ v₂ v₃) (v : Fin 3 → ℝ) :
    v = vec3Dot v v₁ • v₁ + vec3Dot v v₂ • v₂ + vec3Dot v v₃ • v₃ := by
  let M3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c => ![v₁, v₂, v₃] c r)
  have hMTM : M3ᵀ * M3 = 1 := by
    rcases hONB with ⟨h11, h22, h33, h12, h13, h23, _⟩
    simp only [vec3Dot] at h11 h22 h33 h12 h13 h23
    ext r c; fin_cases r <;> fin_cases c <;>
    · simp only [M3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.one_apply, Fin.isValue, ite_true, ite_false,
        Fin.reduceEq]
      linarith
  have hMMT : M3 * M3ᵀ = 1 := mul_eq_one_comm.mp hMTM
  ext i
  have h := congrFun (congrArg (fun X => X *ᵥ v) hMMT) i
  simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h
  have hRHS : (M3 *ᵥ (M3ᵀ *ᵥ v)) i =
      (vec3Dot v v₁ • v₁ + vec3Dot v v₂ • v₂ + vec3Dot v v₃ • v₃) i := by
    simp only [M3, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, vec3Dot]
    ring
  rw [← hRHS, h]

/-- **Exact ONB Trichotomy for `ker(cK)` (`rank_ℝ(b|_{ker cK}) ∈ {0, 1, 2}`):**
For ANY `cK : (Fin 3 → ℝ) →ₗ[ℝ] ℝ` and `b : (Fin 3 → ℝ) →ₗ[ℝ] ℂ`, there exists an oriented ONB
`(v₁, v₂, v₃)` with `cK v₁ = 0 ∧ cK v₂ = 0` such that:
- `b v₁ = 0 ∧ b v₂ = 0` (rank 0 on `P`), OR
- `b v₁ = 0 ∧ b v₂ ≠ 0` (rank 1 on `P`), OR
- `(b v₁ * star (b v₂)).im ≠ 0` (rank 2 on `P`)! -/
theorem exists_ker_cK_onb_rank_trichotomy
    (cK : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (b : (Fin 3 → ℝ) →ₗ[ℝ] ℂ) :
    ∃ v₁ v₂ v₃ : Fin 3 → ℝ, IsOrientedONB v₁ v₂ v₃ ∧ cK v₁ = 0 ∧ cK v₂ = 0 ∧
      ((b v₁ = 0 ∧ b v₂ = 0) ∨
       (b v₁ = 0 ∧ b v₂ ≠ 0) ∨
       (b v₁ * star (b v₂)).im ≠ 0) := by
  let cvec : Fin 3 → ℝ := ![cK ![1, 0, 0], cK ![0, 1, 0], cK ![0, 0, 1]]
  have hc_dot : ∀ v, cK v = vec3Dot cvec v := fun v => lin_eq_vec3Dot cK v
  have hBase : ∃ w₁ w₂ w₃ : Fin 3 → ℝ, IsOrientedONB w₁ w₂ w₃ ∧ cK w₁ = 0 ∧ cK w₂ = 0 := by
    by_cases hc0 : cvec = 0
    · refine ⟨![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ?_, ?_, ?_⟩
      · refine ⟨by simp [vec3Dot], by simp [vec3Dot], by simp [vec3Dot],
          by simp [vec3Dot], by simp [vec3Dot], by simp [vec3Dot], ?_⟩
        ext k; fin_cases k <;> simp [vec3Cross]
      · rw [hc_dot, hc0]; simp [vec3Dot]
      · rw [hc_dot, hc0]; simp [vec3Dot]
    · have hPos : 0 < vec3Dot cvec cvec := by
        have hGe := vec3Dot_self_nonneg cvec
        have hNe : vec3Dot cvec cvec ≠ 0 := fun h => hc0 ((vec3Dot_self_eq_zero cvec).mp h)
        exact lt_of_le_of_ne hGe hNe.symm
      let s := Real.sqrt (vec3Dot cvec cvec)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hPos
      let w₃ := s⁻¹ • cvec
      have hw3_u : vec3Dot w₃ w₃ = 1 := by
        rw [vec3Dot_smul_left, vec3Dot_smul_right]
        have hs2 : s ^ 2 = vec3Dot cvec cvec := Real.sq_sqrt hPos.le
        field_simp [hs_pos.ne']; linarith
      obtain ⟨u₂, u₃, hONB_u⟩ := exists_oriented_onb_of_unit w₃ hw3_u
      have hONB_w := isOrientedONB_cycle hONB_u
      refine ⟨u₂, u₃, w₃, hONB_w, ?_, ?_⟩
      · have h1 : vec3Dot w₃ u₂ = 0 := hONB_u.2.2.2.1
        rw [vec3Dot_smul_left] at h1
        have h2 : vec3Dot cvec u₂ = 0 := (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hs_pos.ne')
        rw [hc_dot]; exact h2
      · have h1 : vec3Dot w₃ u₃ = 0 := hONB_u.2.2.2.2.1
        rw [vec3Dot_smul_left] at h1
        have h2 : vec3Dot cvec u₃ = 0 := (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hs_pos.ne')
        rw [hc_dot]; exact h2
  obtain ⟨w₁, w₂, w₃, hONB, hc1, hc2⟩ := hBase
  by_cases hRank2 : (b w₁ * star (b w₂)).im ≠ 0
  · exact ⟨w₁, w₂, w₃, hONB, hc1, hc2, Or.inr (Or.inr hRank2)⟩
  · push_neg at hRank2
    by_cases hb1 : b w₁ = 0
    · by_cases hb2 : b w₂ = 0
      · exact ⟨w₁, w₂, w₃, hONB, hc1, hc2, Or.inl ⟨hb1, hb2⟩⟩
      · exact ⟨w₁, w₂, w₃, hONB, hc1, hc2, Or.inr (Or.inl ⟨hb1, hb2⟩)⟩
    · have hNS1 : 0 < Complex.normSq (b w₁) := Complex.normSq_pos.mpr hb1
      let t : ℝ := (b w₂ * star (b w₁)).re / Complex.normSq (b w₁)
      have hbw2 : b w₂ = (t : ℂ) * b w₁ := by
        have hIm0 : (b w₂ * star (b w₁)).im = 0 := by
          have hS : (starRingEnd ℂ) (b w₁ * star (b w₂)) = b w₂ * star (b w₁) := by simp [mul_comm]
          rw [← hS, Complex.conj_im, hRank2, neg_zero]
        have hReal : b w₂ * star (b w₁) = ((b w₂ * star (b w₁)).re : ℂ) :=
          Complex.ext rfl (by simpa using hIm0)
        have hMul : (b w₂ - (t : ℂ) * b w₁) * star (b w₁) = 0 := by
          rw [sub_mul, mul_assoc, hReal]
          have hN : b w₁ * star (b w₁) = (Complex.normSq (b w₁) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          rw [hN]; dsimp only [t]
          have hNS_c : ((Complex.normSq (b w₁) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNS1.ne'
          push_cast; field_simp [hNS_c]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_right (star_ne_zero.mpr hb1))
      let r := Real.sqrt (1 + t ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr2 : r ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
      have hcs : (t / r) ^ 2 + (-1 / r) ^ 2 = 1 := by field_simp [hr_pos.ne']; linarith [hr2]
      have huONB : IsOrientedONB ((t / r) • w₁ + (-1 / r) • w₂) ((-(-1 / r)) • w₁ + (t / r) • w₂) w₃ :=
        isOrientedONB_rotate_plane hONB (t / r) (-1 / r) hcs
      have hbu1 : b ((t / r) • w₁ + (-1 / r) • w₂) = 0 := by
        simp only [map_add, map_smul, Complex.real_smul, hbw2]; push_cast; ring
      have hbu2 : b ((-(-1 / r)) • w₁ + (t / r) • w₂) ≠ 0 := by
        have hEq : b ((-(-1 / r)) • w₁ + (t / r) • w₂) = ((r : ℝ) : ℂ) * b w₁ := by
          simp only [map_add, map_smul, Complex.real_smul, hbw2]
          have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          have hr2c : (r : ℂ) ^ 2 = 1 + (t : ℂ) ^ 2 := by exact_mod_cast hr2
          push_cast; field_simp [hrc]; rw [hr2c]
        rw [hEq]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') hb1
      exact ⟨_, _, w₃, huONB, by simp [hc1, hc2], by simp [hc1, hc2], Or.inr (Or.inl ⟨hbu1, hbu2⟩)⟩

end R3ClassifyHelpers

/-! ### Section 2: Case 3 (`rank_ℝ(b|_P) = 2`) Complete `S_+` Kill (Theorem R3.2) -/

section Case3Rank2SplusKill

private lemma r3_rank2_Splus_trace_kill
    {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M}
    (G : R3BlockFamily M H (-1))
    (u₁ u₂ v₃ : Fin 3 → ℝ)
    (huONB : IsOrientedONB u₁ u₂ v₃)
    (hcu1 : G.cK u₁ = 0)
    (hcu2 : G.cK u₂ = 0)
    (r₁ : ℝ) (hr₁_pos : 0 < r₁)
    (hGb2_im : (G.b u₂).im ≠ 0)
    (c : GraphComp H G.hH_herm) (i₀ j₀ : M)
    (hi₀_c : compOf H G.hH_herm i₀ = c)
    (hj₀_c : compOf H G.hH_herm j₀ = c)
    (hHij₀ : H i₀ j₀ ≠ 0)
    (d_b : ℝ) (hd_b_pos : 0 < d_b)
    (sig : M → ℝ) (hsig2 : ∀ k, sig k ^ 2 = 1)
    (hsig_flip : ∀ a b, compOf H G.hH_herm a = c → compOf H G.hH_herm b = c → a ≠ b → H a b ≠ 0 → sig a + sig b = 0)
    (c0 : ℝ)
    (hDK1_c : ∀ k, compOf H G.hH_herm k = c → G.DK u₁ k = 0)
    (hDK2_sig : ∀ k, compOf H G.hH_herm k = c → G.DK u₂ k = d_b * sig k)
    (hB1_entry : ∀ i j, compOf H G.hH_herm i = c → compOf H G.hH_herm j = c →
      G.B u₁ i j = (r₁ : ℂ) * ((if i = j then Complex.I * (c0 : ℂ) else 0) + H i j))
    (hB2_entry : ∀ i j, compOf H G.hH_herm i = c → compOf H G.hH_herm j = c →
      G.B u₂ i j = G.b u₂ * ((if i = j then Complex.I * (c0 : ℂ) else 0) + H i j))
    (hAH1_comm : ∀ i j, compOf H G.hH_herm i = c → compOf H G.hH_herm j = c →
      (G.A u₁ * H) i j = (H * G.A u₁) i j)
    (hA2_even : ∀ i k, compOf H G.hH_herm i = c → compOf H G.hH_herm k = c →
      sig i = sig k → G.A u₂ i k = if i = k then ((d_b / 2 : ℝ) : ℂ) * (sig i : ℂ) else 0)
    (hA1_odd : ∀ i j, compOf H G.hH_herm i = c → compOf H G.hH_herm j = c →
      sig i = sig j → G.A u₁ i j = 0) :
    False := by
  let J := {k : M // compOf H G.hH_herm k = c}
  let HJ : CMatrix J J := fun a b => H a.1 b.1
  let SJ : CMatrix J J := Matrix.diagonal (fun a => (sig a.1 : ℂ))
  let A1J : CMatrix J J := fun a b => G.A u₁ a.1 b.1
  let A2J : CMatrix J J := fun a b => G.A u₂ a.1 b.1
  let A2oddJ : CMatrix J J := A2J - ((d_b / 2 : ℝ) : ℂ) • SJ
  let B3oddJ : CMatrix J J := fun a b => if sig a.1 = sig b.1 then 0 else G.B v₃ a.1 b.1
  have hSJ2 : SJ * SJ = 1 := by
    ext a b; simp only [SJ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp only [ite_true]; exact_mod_cast (by nlinarith [hsig2 a.1] : sig a.1 * sig a.1 = 1)
    · simp [h]
  have hBipJ : SJ * HJ = -(HJ * SJ) := by
    ext a b
    simp only [SJ, HJ, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
    by_cases hab : a = b
    · subst hab; simp [G.hH_diag a.1]
    · by_cases hH0 : H a.1 b.1 = 0
      · simp [hH0]
      · have hFlip := hsig_flip a.1 b.1 a.2 b.2 (fun h => hab (Subtype.ext h)) hH0
        have hFlipC : (sig a.1 : ℂ) + (sig b.1 : ℂ) = 0 := by exact_mod_cast hFlip
        linear_combination H a.1 b.1 * hFlipC
  have hA1H_J : A1J * HJ = HJ * A1J := by
    ext a b
    have h := hAH1_comm a.1 b.1 a.2 b.2
    have hL : (G.A u₁ * H) a.1 b.1 = (A1J * HJ) a b := by
      simp only [Matrix.mul_apply, A1J, HJ]
      have hSub : ∑ x : M, G.A u₁ a.1 x * H x b.1 =
          ∑ x ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), G.A u₁ a.1 x * H x b.1 := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx; rw [H_eq_zero_across_comp H G.hH_herm (b.2.symm ▸ (by simpa using hx)), mul_zero]
      rw [hSub]
      exact (Finset.sum_subtype (p := fun y => compOf H G.hH_herm y = c)
        (Finset.univ.filter (fun y => compOf H G.hH_herm y = c))
        (fun _ => by simp) (fun x => G.A u₁ a.1 x * H x b.1))
    have hR : (H * G.A u₁) a.1 b.1 = (HJ * A1J) a b := by
      simp only [Matrix.mul_apply, A1J, HJ]
      have hSub : ∑ x : M, H a.1 x * G.A u₁ x b.1 =
          ∑ x ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), H a.1 x * G.A u₁ x b.1 := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx; rw [H_eq_zero_across_comp H G.hH_herm (a.2.symm ▸ (Ne.symm (by simpa using hx))), zero_mul]
      rw [hSub]
      exact (Finset.sum_subtype (p := fun y => compOf H G.hH_herm y = c)
        (Finset.univ.filter (fun y => compOf H G.hH_herm y = c))
        (fun _ => by simp) (fun x => H a.1 x * G.A u₁ x b.1))
    rw [← hL, ← hR]; exact h
  have hA2odd_commH : A2oddJ * HJ - HJ * A2oddJ = (-Complex.I * ((c0 * d_b : ℝ) : ℂ)) • SJ := by
    ext a b
    have h01 := congrFun (congrFun (G.hSq01 u₂) a.1) b.1
    have hE2 : G.E u₂ = Matrix.diagonal (fun k => (G.DK u₂ k : ℂ)) - G.A u₂ := by
      rw [G.eq_E_of_equatorial u₂, hcu2, Complex.ofReal_zero, zero_smul, add_zero]
    rw [hE2, Matrix.mul_sub] at h01
    have hSub_AB : (G.A u₂ * G.B u₂) a.1 b.1 =
        G.b u₂ * (Complex.I * (c0 : ℂ) * A2J a b + (A2J * HJ) a b) := by
      simp only [Matrix.mul_apply, A2J, HJ]
      have hS : ∑ x : M, G.A u₂ a.1 x * G.B u₂ x b.1 =
          ∑ x ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), G.A u₂ a.1 x * G.B u₂ x b.1 := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx
        have hxc : compOf H G.hH_herm x ≠ c := by simpa using hx
        have hxb : x ≠ b.1 := fun h => hxc (h ▸ b.2)
        have hB0 : G.B u₂ x b.1 = 0 := by
          rw [G.hB u₂]; simp [hxb, H_eq_zero_across_comp H G.hH_herm (b.2.symm ▸ hxc)]
        rw [hB0, mul_zero]
      rw [hS, Finset.sum_subtype (p := fun y => compOf H G.hH_herm y = c)
        (Finset.univ.filter (fun y => compOf H G.hH_herm y = c)) (fun _ => by simp)]
      have hT : ∀ x : J, G.A u₂ a.1 x.1 * G.B u₂ x.1 b.1 =
          G.b u₂ * ((if x = b then Complex.I * (c0 : ℂ) * G.A u₂ a.1 b.1 else 0) + G.A u₂ a.1 x.1 * H x.1 b.1) := by
        intro x; rw [hB2_entry x.1 b.1 x.2 b.2]
        by_cases hxb : x = b
        · subst hxb; simp; ring
        · have hxb' : x.1 ≠ b.1 := fun h => hxb (Subtype.ext h)
          simp [hxb, hxb']; ring
      rw [Finset.sum_congr rfl (fun x _ => hT x), ← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      have hSingle : ∑ x : J, (if x = b then Complex.I * (c0 : ℂ) * G.A u₂ a.1 b.1 else 0) =
          Complex.I * (c0 : ℂ) * G.A u₂ a.1 b.1 := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro x _ hx; simp [hx]
        · intro h0; exact (h0 (Finset.mem_univ b)).elim
      rw [hSingle]
    have hSub_BA : (G.B u₂ * G.A u₂) a.1 b.1 =
        G.b u₂ * (Complex.I * (c0 : ℂ) * A2J a b + (HJ * A2J) a b) := by
      simp only [Matrix.mul_apply, A2J, HJ]
      have hS : ∑ x : M, G.B u₂ a.1 x * G.A u₂ x b.1 =
          ∑ x ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), G.B u₂ a.1 x * G.A u₂ x b.1 := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx
        have hxc : compOf H G.hH_herm x ≠ c := by simpa using hx
        have hax : a.1 ≠ x := fun h => hxc (h ▸ a.2)
        have hB0 : G.B u₂ a.1 x = 0 := by
          rw [G.hB u₂]; simp [hax, H_eq_zero_across_comp H G.hH_herm (a.2.symm ▸ hxc.symm)]
        rw [hB0, zero_mul]
      rw [hS, Finset.sum_subtype (p := fun y => compOf H G.hH_herm y = c)
        (Finset.univ.filter (fun y => compOf H G.hH_herm y = c)) (fun _ => by simp)]
      have hT : ∀ x : J, G.B u₂ a.1 x.1 * G.A u₂ x.1 b.1 =
          G.b u₂ * ((if a = x then Complex.I * (c0 : ℂ) * G.A u₂ a.1 b.1 else 0) + H a.1 x.1 * G.A u₂ x.1 b.1) := by
        intro x; rw [hB2_entry a.1 x.1 a.2 x.2]
        by_cases hax : a = x
        · subst hax; simp; ring
        · have hax' : a.1 ≠ x.1 := fun h => hax (Subtype.ext h)
          simp [hax, hax']; ring
      rw [Finset.sum_congr rfl (fun x _ => hT x), ← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      have hSingle : ∑ x : J, (if a = x then Complex.I * (c0 : ℂ) * G.A u₂ a.1 b.1 else 0) =
          Complex.I * (c0 : ℂ) * G.A u₂ a.1 b.1 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro h0; exact (h0 (Finset.mem_univ a)).elim
      rw [hSingle]
    have hBDK : (G.B u₂ * Matrix.diagonal (fun k => (G.DK u₂ k : ℂ))) a.1 b.1 =
        G.b u₂ * (((if a = b then Complex.I * (c0 : ℂ) else 0) + H a.1 b.1) * ((d_b : ℂ) * (sig b.1 : ℂ))) := by
      rw [Matrix.mul_diagonal, hB2_entry a.1 b.1 a.2 b.2, hDK2_sig b.1 b.2]
      by_cases hab : a = b
      · subst hab; simp; ring
      · have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        simp [hab, hab']; ring
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h01
    rw [hSub_AB, hSub_BA, hBDK] at h01
    have hGb2_ne : G.b u₂ ≠ 0 := fun h => hGb2_im (by simp [h])
    have hCommA2 : (A2J * HJ - HJ * A2J) a b +
        ((if a = b then Complex.I * (c0 : ℂ) else 0) + H a.1 b.1) * ((d_b : ℂ) * (sig b.1 : ℂ)) = 0 := by
      have hFac : G.b u₂ * ((A2J * HJ - HJ * A2J) a b +
          ((if a = b then Complex.I * (c0 : ℂ) else 0) + H a.1 b.1) * ((d_b : ℂ) * (sig b.1 : ℂ))) = 0 := by
        simp only [Matrix.sub_apply]; linear_combination h01
      exact (mul_eq_zero.mp hFac).resolve_left hGb2_ne
    have hSJH : (SJ * HJ - HJ * SJ) a b = -(2 : ℂ) * H a.1 b.1 * (sig b.1 : ℂ) := by
      have h1 := congrFun (congrFun hBipJ a) b
      simp only [Matrix.sub_apply, Matrix.neg_apply] at h1 ⊢
      rw [h1]; simp only [SJ, HJ, Matrix.mul_diagonal]; ring
    have hSub_odd : (A2oddJ * HJ - HJ * A2oddJ) a b =
        (A2J * HJ - HJ * A2J) a b - ((d_b / 2 : ℝ) : ℂ) * (SJ * HJ - HJ * SJ) a b := by
      dsimp only [A2oddJ]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
    rw [hSub_odd, hSJH]
    simp only [Matrix.smul_apply, SJ, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp only [ite_true] at hCommA2 ⊢; push_cast at hCommA2 ⊢; linear_combination hCommA2
    · simp only [hab, ite_false, zero_add, mul_zero] at hCommA2 ⊢; push_cast at hCommA2 ⊢; linear_combination hCommA2
  have hB3odd_eq : B3oddJ =
      ((c0 : ℂ) * G.b u₂) • A1J +
      (Complex.I * ((d_b * r₁ / 2 : ℝ) : ℂ)) • (SJ * HJ) -
      ((c0 * r₁ : ℝ) : ℂ) • A2oddJ := by
    ext a b
    by_cases hsig_eq : sig a.1 = sig b.1
    · have hL : B3oddJ a b = 0 := by simp [B3oddJ, hsig_eq]
      have hA1_0 : A1J a b = 0 := hA1_odd a.1 b.1 a.2 b.2 hsig_eq
      have hH_0 : HJ a b = 0 := by
        by_cases hab : a = b
        · subst hab; exact G.hH_diag a.1
        · by_contra hne
          have hFlip := hsig_flip a.1 b.1 a.2 b.2 (fun h => hab (Subtype.ext h)) hne
          have h1 := hsig2 a.1; nlinarith
      have hA2odd_0 : A2oddJ a b = 0 := by
        dsimp only [A2oddJ, A2J, SJ]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        rw [hA2_even a.1 b.1 a.2 b.2 hsig_eq]
        by_cases hab : a = b
        · subst hab; simp
        · have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          simp [hab, hab']
      rw [hL]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA1_0, hA2odd_0,
        SJ, Matrix.diagonal_mul, hH_0, mul_zero, add_zero, sub_zero]
    · have hsig_neg : sig a.1 + sig b.1 = 0 := by
        have h1 := hsig2 a.1; have h2 := hsig2 b.1
        have hF : (sig a.1 - sig b.1) * (sig a.1 + sig b.1) = 0 := by linarith
        exact (mul_eq_zero.mp hF).resolve_left (sub_ne_zero.mpr hsig_eq)
      have hab : a ≠ b := fun h => hsig_eq (by rw [h])
      have hL : B3oddJ a b = G.B v₃ a.1 b.1 := by simp [B3oddJ, hsig_eq]
      have hP := congrFun (congrFun (G.hProd01 u₁ u₂ v₃ huONB) a.1) b.1
      have hAnti := congrFun (congrFun (G.hAnti01 u₁ u₂ v₃ huONB) a.1) b.1
      have hE1 : G.E u₁ = Matrix.diagonal (fun k => (G.DK u₁ k : ℂ)) - G.A u₁ := by
        rw [G.eq_E_of_equatorial u₁, hcu1, Complex.ofReal_zero, zero_smul, add_zero]
      have hIB3 : Complex.I * G.B v₃ a.1 b.1 = (G.B u₂ * G.A u₁ - G.A u₂ * G.B u₁) a.1 b.1 := by
        rw [hE1, Matrix.mul_sub] at hAnti
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, hDK1_c b.1 b.2,
          Complex.ofReal_zero, mul_zero, zero_sub, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply] at hP hAnti ⊢
        linear_combination -hP + hAnti
      have hB2A1 : (G.B u₂ * G.A u₁) a.1 b.1 = Complex.I * (c0 : ℂ) * G.b u₂ * A1J a b := by
        rw [Matrix.mul_apply]
        have hSub : ∑ x : M, G.B u₂ a.1 x * G.A u₁ x b.1 =
            ∑ x ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), G.B u₂ a.1 x * G.A u₁ x b.1 := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro x _ hx
          have hxc : compOf H G.hH_herm x ≠ c := by simpa using hx
          have hax : a.1 ≠ x := fun h => hxc (h ▸ a.2)
          have hB0 : G.B u₂ a.1 x = 0 := by
            rw [G.hB u₂]; simp [hax, H_eq_zero_across_comp H G.hH_herm (a.2.symm ▸ hxc.symm)]
          rw [hB0, zero_mul]
        rw [hSub, Finset.sum_eq_single a.1]
        · rw [hB2_entry a.1 a.1 a.2 a.2]; simp only [ite_true, G.hH_diag a.1, add_zero]; dsimp only [A1J]; ring
        · intro x hx hxa
          have hxc : compOf H G.hH_herm x = c := (Finset.mem_filter.mp hx).2
          rw [hB2_entry a.1 x a.2 hxc, if_neg (Ne.symm hxa), zero_add]
          by_cases hH0 : H a.1 x = 0
          · simp [hH0]
          · have hFlip := hsig_flip a.1 x a.2 hxc (Ne.symm hxa) hH0
            have hSigxb : sig x = sig b.1 := by linarith
            rw [hA1_odd x b.1 hxc b.2 hSigxb, mul_zero]
        · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ a.1, a.2⟩)).elim
      have hA2B1 : (G.A u₂ * G.B u₁) a.1 b.1 =
          Complex.I * (c0 : ℂ) * (r₁ : ℂ) * A2oddJ a b +
          ((d_b * r₁ / 2 : ℝ) : ℂ) * (SJ * HJ) a b := by
        rw [Matrix.mul_apply]
        have hSub : ∑ x : M, G.A u₂ a.1 x * G.B u₁ x b.1 =
            ∑ x ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), G.A u₂ a.1 x * G.B u₁ x b.1 := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro x _ hx
          have hxc : compOf H G.hH_herm x ≠ c := by simpa using hx
          have hxb : x ≠ b.1 := fun h => hxc (h ▸ b.2)
          have hB0 : G.B u₁ x b.1 = 0 := by
            rw [G.hB u₁]; simp [hxb, H_eq_zero_across_comp H G.hH_herm (b.2.symm ▸ hxc)]
          rw [hB0, mul_zero]
        rw [hSub, Finset.sum_subtype (p := fun y => compOf H G.hH_herm y = c)
          (Finset.univ.filter (fun y => compOf H G.hH_herm y = c)) (fun _ => by simp)]
        have hT : ∀ x : J, G.A u₂ a.1 x.1 * G.B u₁ x.1 b.1 =
            (if x = b then Complex.I * (c0 : ℂ) * (r₁ : ℂ) * A2oddJ a b else 0) +
            (if x = a then ((d_b * r₁ / 2 : ℝ) : ℂ) * (SJ * HJ) a b else 0) := by
          intro x
          rw [hB1_entry x.1 b.1 x.2 b.2]
          by_cases hxb : x = b
          · subst hxb
            have hxa : x ≠ a := hab.symm
            simp only [ite_true, hxa, ite_false, add_zero, G.hH_diag x.1]
            have hA2eq : A2oddJ a x = G.A u₂ a.1 x.1 := by
              simp [A2oddJ, A2J, SJ, hab]
            rw [hA2eq]; ring
          · have hxb' : x.1 ≠ b.1 := fun h => hxb (Subtype.ext h)
            simp only [hxb, hxb', ite_false, zero_add]
            by_cases hH0 : H x.1 b.1 = 0
            · by_cases hxa : x = a
              · subst hxa; simp [SJ, HJ, Matrix.diagonal_mul, hH0]
              · simp [hxa, hH0]
            · have hFlip := hsig_flip x.1 b.1 x.2 b.2 hxb' hH0
              have hSigax : sig a.1 = sig x.1 := by linarith
              rw [hA2_even a.1 x.1 a.2 x.2 hSigax]
              by_cases hxa : x = a
              · subst hxa; simp only [ite_true, SJ, HJ, Matrix.diagonal_mul]; push_cast; ring
              · have hax' : a.1 ≠ x.1 := fun h => hxa (Subtype.ext h.symm)
                simp [hxa, hax']
        rw [Finset.sum_congr rfl (fun x _ => hT x), Finset.sum_add_distrib]
        have hSb : ∑ x : J, (if x = b then Complex.I * (c0 : ℂ) * (r₁ : ℂ) * A2oddJ a b else 0) =
            Complex.I * (c0 : ℂ) * (r₁ : ℂ) * A2oddJ a b := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro x _ hx; simp [hx]
          · intro h0; exact (h0 (Finset.mem_univ b)).elim
        have hSa : ∑ x : J, (if x = a then ((d_b * r₁ / 2 : ℝ) : ℂ) * (SJ * HJ) a b else 0) =
            ((d_b * r₁ / 2 : ℝ) : ℂ) * (SJ * HJ) a b := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hx; simp [hx]
          · intro h0; exact (h0 (Finset.mem_univ a)).elim
        rw [hSb, hSa]
      rw [Matrix.sub_apply, hB2A1, hA2B1] at hIB3
      rw [hL]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hMulI := congrArg (fun z => -Complex.I * z) hIB3
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast at hMulI ⊢
      linear_combination hMulI + (G.B v₃ a.1 b.1 - (c0 : ℂ) * G.b u₂ * A1J a b + (c0 : ℂ) * (r₁ : ℂ) * A2oddJ a b) * hI2
  have hB3odd_H : B3oddJ = G.b v₃ • HJ := by
    ext a b
    simp only [B3oddJ, HJ, Matrix.smul_apply, smul_eq_mul]
    by_cases hsig_eq : sig a.1 = sig b.1
    · rw [if_pos hsig_eq]
      by_cases hab : a = b
      · subst hab; simp [G.hH_diag a.1]
      · by_contra hne
        have hH0 : H a.1 b.1 ≠ 0 := fun h => hne (by simp [h])
        have hFlip := hsig_flip a.1 b.1 a.2 b.2 (fun h => hab (Subtype.ext h)) hH0
        have h1 := hsig2 a.1; nlinarith
    · rw [if_neg hsig_eq]
      have hab : a.1 ≠ b.1 := fun h => hsig_eq (by rw [h])
      rw [G.hB v₃]; simp [hab]
  have hComm0 : B3oddJ * HJ - HJ * B3oddJ = 0 := by
    rw [hB3odd_H, Matrix.smul_mul, Matrix.mul_smul, sub_self]
  have hTr0 : Matrix.trace (SJ * (B3oddJ * HJ - HJ * B3oddJ)) = 0 := by
    rw [hComm0, Matrix.mul_zero, Matrix.trace_zero]
  have hSplit : SJ * (B3oddJ * HJ - HJ * B3oddJ) =
      ((c0 : ℂ) * G.b u₂) • (SJ * (A1J * HJ - HJ * A1J)) +
      (Complex.I * ((d_b * r₁ / 2 : ℝ) : ℂ)) • (SJ * (SJ * HJ * HJ - HJ * (SJ * HJ))) -
      ((c0 * r₁ : ℝ) : ℂ) • (SJ * (A2oddJ * HJ - HJ * A2oddJ)) := by
    rw [hB3odd_eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hT1 : Matrix.trace (SJ * (SJ * HJ * HJ - HJ * (SJ * HJ))) = 2 * Matrix.trace (HJ * HJ) := by
    have h1 : SJ * (SJ * HJ * HJ - HJ * (SJ * HJ)) = HJ * HJ - SJ * HJ * SJ * HJ := by
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hSJ2, Matrix.one_mul]
    have h2 : SJ * HJ * SJ * HJ = -(HJ * HJ) := by
      calc SJ * HJ * SJ * HJ = (-(HJ * SJ)) * SJ * HJ := by rw [hBipJ]
        _ = -HJ * (SJ * SJ) * HJ := by simp only [Matrix.mul_assoc, Matrix.neg_mul]
        _ = -(HJ * HJ) := by rw [hSJ2, Matrix.mul_one, Matrix.neg_mul]
    rw [h1, h2, sub_neg_eq_add, Matrix.trace_add]; ring
  rw [hSplit, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    hA1H_J, sub_self, Matrix.mul_zero, Matrix.trace_zero, smul_zero, zero_add, hT1,
    hA2odd_commH, Matrix.mul_smul, Matrix.trace_smul, hSJ2] at hTr0
  have hTrH2 : Matrix.trace (HJ * HJ) = ((∑ a : J, ∑ b : J, Complex.normSq (H b.1 a.1) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, HJ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hSym : H a.1 b.1 = star (H b.1 a.1) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun G.hH_herm.eq a.1) b.1).symm
    rw [hSym, mul_comm, Complex.star_def, Complex.mul_conj]
  have hTr1 : Matrix.trace (1 : CMatrix J J) = ((Fintype.card J : ℝ) : ℂ) := by
    simp [Matrix.trace]
  rw [hTrH2, hTr1] at hTr0
  have hIm := congrArg Complex.im hTr0
  simp only [smul_eq_mul, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.zero_im, zero_mul, mul_zero, neg_zero,
    add_zero, zero_add, sub_zero] at hIm
  have hH2_pos : 0 < ∑ a : J, ∑ b : J, Complex.normSq (H b.1 a.1) := by
    have hPos1 : 0 < Complex.normSq (H i₀ j₀) := Complex.normSq_pos.mpr hHij₀
    have hLe1 : Complex.normSq (H i₀ j₀) ≤ ∑ b : J, Complex.normSq (H b.1 j₀) :=
      Finset.single_le_sum (f := fun b : J => Complex.normSq (H b.1 j₀))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ ⟨i₀, hi₀_c⟩)
    have hLe2 : ∑ b : J, Complex.normSq (H b.1 j₀) ≤
        ∑ a : J, ∑ b : J, Complex.normSq (H b.1 a.1) :=
      Finset.single_le_sum (f := fun a : J => ∑ b : J, Complex.normSq (H b.1 a.1))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ ⟨j₀, hj₀_c⟩)
    linarith
  have hCard_nn : (0 : ℝ) ≤ (Fintype.card J : ℝ) := Nat.cast_nonneg _
  have hPos : 0 < d_b * r₁ * ((∑ a : J, ∑ b : J, Complex.normSq (H b.1 a.1)) + c0 ^ 2 * (Fintype.card J : ℝ)) :=
    mul_pos (mul_pos hd_b_pos hr₁_pos) (by nlinarith [sq_nonneg c0])
  linarith

/-- **Theorem R3.2 (4-Line Kill of Every Non-Isolated Component `J ⊆ S_+` in Case 3):**
When `F.cK v₁ = 0`, `F.cK v₂ = 0`, and `(F.b v₁ * star (F.b v₂)).im ≠ 0`, EVERY non-isolated vertex
`i` (`∃ j ≠ i, H i j ≠ 0`) satisfies **`F.DK v₁ i = 0 ∧ F.DK v₂ i = 0`**! -/
theorem r3_rank2_kill_Splus {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0)
    (hRank2 : (F.b v₁ * star (F.b v₂)).im ≠ 0)
    (i₀ j₀ : M) (hij₀ : i₀ ≠ j₀) (hHij₀ : H i₀ j₀ ≠ 0) :
    F.DK v₁ i₀ = 0 ∧ F.DK v₂ i₀ = 0 := by
  by_contra hNot
  have hNe0 : F.DK v₁ i₀ ≠ 0 ∨ F.DK v₂ i₀ ≠ 0 := by tauto
  let c := compOf H F.hH_herm i₀
  have hi₀_c : compOf H F.hH_herm i₀ = c := rfl
  have hj₀_c : compOf H F.hH_herm j₀ = c :=
    (compOf_eq_iff H F.hH_herm i₀ j₀).mpr (Relation.ReflTransGen.single ⟨hij₀, hHij₀⟩) |>.symm
  -- By `theorem_R3_1_rank2_bipartite_edges`, BOTH `DK v₁` and `DK v₂` flip sign on every `H`-edge!
  have hEdgeFlip : ∀ w : Fin 3 → ℝ, ∀ x y : ℝ, w = x • v₁ + y • v₂ →
      ∀ i j : M, i ≠ j → H i j ≠ 0 → F.DK w i + F.DK w j = 0 := by
    intro w x y hw i j hij hHij
    have h12 := F.theorem_R3_1_rank2_bipartite_edges v₁ v₂ hc1 hc2 hRank2 i j hij hHij
    rw [hw]; simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination x * h12.1 + y * h12.2
  -- Rotate `(v₁, v₂)` in `P` to `(u₁, u₂)` so `DK u₁ i₀ = 0` and `DK u₂ i₀ = d₂ > 0`!
  let a1 : ℝ := F.DK v₁ i₀
  let a2 : ℝ := F.DK v₂ i₀
  have ha_pos : 0 < a1 ^ 2 + a2 ^ 2 := by
    rcases hNe0 with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg a1, sq_nonneg a2]
  let d₂ : ℝ := Real.sqrt (a1 ^ 2 + a2 ^ 2)
  have hd₂_pos : 0 < d₂ := Real.sqrt_pos.mpr ha_pos
  have hd₂_sq : d₂ ^ 2 = a1 ^ 2 + a2 ^ 2 := Real.sq_sqrt ha_pos.le
  let u₁ : Fin 3 → ℝ := (a2 / d₂) • v₁ + (-a1 / d₂) • v₂
  let u₂ : Fin 3 → ℝ := (a1 / d₂) • v₁ + (a2 / d₂) • v₂
  have huONB : IsOrientedONB u₁ u₂ v₃ := by
    have hcs : (a2 / d₂) ^ 2 + (-a1 / d₂) ^ 2 = 1 := by field_simp [hd₂_pos.ne']; linarith [hd₂_sq]
    have hRot := isOrientedONB_rotate_plane hONB (a2 / d₂) (-a1 / d₂) hcs
    have hu2_eq : (-(-a1 / d₂)) • v₁ + (a2 / d₂) • v₂ = u₂ := by
      ext k; simp [u₂]; ring
    rw [← hu2_eq]; exact hRot
  have hcu1 : F.cK u₁ = 0 := by simp [u₁, hc1, hc2]
  have hcu2 : F.cK u₂ = 0 := by simp [u₂, hc1, hc2]
  have hu_rank2 : (F.b u₁ * star (F.b u₂)).im ≠ 0 := by
    have hEq : (F.b u₁ * star (F.b u₂)).im = (F.b v₁ * star (F.b v₂)).im := by
      have hS : (F.b v₂ * star (F.b v₁)).im = -(F.b v₁ * star (F.b v₂)).im := by
        have h1 : (starRingEnd ℂ) (F.b v₁ * star (F.b v₂)) = F.b v₂ * star (F.b v₁) := by simp [mul_comm]
        rw [← h1, Complex.conj_im]
      have hAlg : F.b u₁ * star (F.b u₂) =
          (((a1 * a2 / d₂ ^ 2) * Complex.normSq (F.b v₁) - (a1 * a2 / d₂ ^ 2) * Complex.normSq (F.b v₂) : ℝ) : ℂ) +
          ((a2 ^ 2 / d₂ ^ 2 : ℝ) : ℂ) * (F.b v₁ * star (F.b v₂)) +
          ((-(a1 ^ 2 / d₂ ^ 2) : ℝ) : ℂ) * (F.b v₂ * star (F.b v₁)) := by
        simp only [u₁, u₂, map_add, map_smul, Complex.real_smul, star_add, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        have hN1 : F.b v₁ * (starRingEnd ℂ) (F.b v₁) = (Complex.normSq (F.b v₁) : ℂ) := Complex.mul_conj _
        have hN2 : F.b v₂ * (starRingEnd ℂ) (F.b v₂) = (Complex.normSq (F.b v₂) : ℂ) := Complex.mul_conj _
        push_cast
        have hd2c : (d₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₂_pos.ne'
        field_simp [hd2c]
        linear_combination (a1 : ℂ) * (a2 : ℂ) * hN1 - (a1 : ℂ) * (a2 : ℂ) * hN2
      have hRealIm : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).im = r * z.im := fun r z => by simp
      rw [hAlg, Complex.add_im, Complex.add_im, Complex.ofReal_im, zero_add, hRealIm, hRealIm, hS]
      field_simp [hd₂_pos.ne']; rw [hd₂_sq]; ring
    rw [hEq]; exact hRank2
  have hbu1_ne : F.b u₁ ≠ 0 := fun h => hu_rank2 (by simp [h])
  let r₁ : ℝ := ‖F.b u₁‖
  have hr₁_pos : 0 < r₁ := norm_pos_iff.mpr hbu1_ne
  let uPhase : ℂ := star (F.b u₁) / (r₁ : ℂ)
  have huPhase : uPhase * star uPhase = 1 := by
    dsimp only [uPhase]
    have hr1c : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁_pos.ne'
    have hN : star (F.b u₁) * F.b u₁ = ((r₁ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [star_div₀, star_star]
    have hr1s : star (r₁ : ℂ) = (r₁ : ℂ) := by simp
    rw [hr1s, div_mul_div_comm, hN]; push_cast; field_simp [hr1c]
  let G := phaseRotateB F uPhase huPhase
  have hGb1 : G.b u₁ = (r₁ : ℂ) := by
    change uPhase * F.b u₁ = (r₁ : ℂ)
    dsimp only [uPhase]
    have hr1c : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁_pos.ne'
    have hN : star (F.b u₁) * F.b u₁ = ((r₁ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [div_mul_eq_mul_div, hN]; push_cast; field_simp [hr1c]
  have hGb2_im : (G.b u₂).im ≠ 0 := by
    have h1 : (G.b u₁ * star (G.b u₂)).im = (F.b u₁ * star (F.b u₂)).im := by
      change (uPhase * F.b u₁ * star (uPhase * F.b u₂)).im = _
      have hMul : uPhase * F.b u₁ * star (uPhase * F.b u₂) =
          (uPhase * star uPhase) * (F.b u₁ * star (F.b u₂)) := by
        rw [star_mul']; ring
      rw [hMul, huPhase, one_mul]
    rw [hGb1] at h1
    have h2 : ((r₁ : ℂ) * star (G.b u₂)).im = -r₁ * (G.b u₂).im := by simp
    rw [h2] at h1
    intro hIm0; apply hu_rank2; rw [← h1, hIm0]; ring
  have hDK1_c : ∀ i, compOf H F.hH_herm i = c → G.DK u₁ i = 0 := by
    have h0 : G.DK u₁ i₀ = 0 := by
      change F.DK u₁ i₀ = 0
      simp only [u₁, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change (a2 / d₂) * a1 + (-a1 / d₂) * a2 = 0; ring
    intro i hi
    have hSq : G.DK u₁ i ^ 2 = G.DK u₁ i₀ ^ 2 :=
      (const_on_comp_of_edge_eq F.hH_herm (fun k => G.DK u₁ k ^ 2)
        (fun a b hab hHab => by
          dsimp only
          have h := hEdgeFlip u₁ (a2 / d₂) (-a1 / d₂) rfl a b hab hHab
          have hEq : F.DK u₁ b = -F.DK u₁ a := by linarith
          change F.DK u₁ a ^ 2 = F.DK u₁ b ^ 2; rw [hEq]; ring)
        (hi₀_c.trans hi.symm)).symm
    rw [h0] at hSq; nlinarith
  have hDK2_i0 : G.DK u₂ i₀ = d₂ := by
    change F.DK u₂ i₀ = d₂
    simp only [u₂, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (a1 / d₂) * a1 + (a2 / d₂) * a2 = d₂
    field_simp [hd₂_pos.ne']; linarith [hd₂_sq]
  obtain ⟨d_b, sig, hd_b_pos, hsig2, hDK2_sig, hsig_flip⟩ :=
    bipartite_sign_on_comp_of_edge_neg F.hH_herm (G.DK u₂)
      (fun a b hab hHab => hEdgeFlip u₂ (a1 / d₂) (a2 / d₂) rfl a b hab hHab)
      c i₀ hi₀_c (by rw [hDK2_i0]; exact hd₂_pos.ne')
  -- Step 1: On every `i` in `c`, `Re(G.DB w i * star (G.b w)) = 0` for all `w ∈ P`,
  -- hence `G.DB w i = i * ci * G.b w` with `ci ∈ ℝ`!
  have hDB_imag_ratio : ∀ i, compOf H F.hH_herm i = c →
      ∃ ci : ℝ, G.DB u₁ i = Complex.I * (ci : ℂ) * G.b u₁ ∧
                G.DB u₂ i = Complex.I * (ci : ℂ) * G.b u₂ := by
    intro i hi
    have hDK2_ne : G.DK u₂ i ≠ 0 := by
      rw [hDK2_sig i hi]
      exact mul_ne_zero hd_b_pos.ne' (fun h0 => by have := hsig2 i; rw [h0] at this; norm_num at this)
    -- For ANY `x, y ∈ ℝ` with `y ≠ 0`, `Re(G.DB (x u₁ + y u₂) i * star (G.b (x u₁ + y u₂))) = 0`!
    have hRe0 : ∀ x y : ℝ, y ≠ 0 →
        (G.DB (x • u₁ + y • u₂) i * star (G.b (x • u₁ + y • u₂))).re = 0 := by
      intro x y hy
      let w := x • u₁ + y • u₂
      have hcw : G.cK w = 0 := by simp [w, G, phaseRotateB, hcu1, hcu2]
      have hSq := congrFun (congrFun (G.hSq01 w) i) i
      have hEw : G.E w = Matrix.diagonal (fun k => (G.DK w k : ℂ)) - G.A w := by
        rw [G.eq_E_of_equatorial w, hcw, Complex.ofReal_zero, zero_smul, add_zero]
      rw [G.hB w, hEw, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub] at hSq
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.diagonal_apply, ite_true, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply] at hSq
      -- `[A w, H] i i` is purely imaginary since `A w` and `H` are Hermitian!
      have hComm_re : ((G.A w * H) i i - (H * G.A w) i i).re = 0 := by
        have hSym : star ((G.A w * H) i i) = (H * G.A w) i i := by
          have h1 : (G.A w * H)ᴴ = H * G.A w := by
            rw [Matrix.conjTranspose_mul, G.hH_herm.eq, (G.A_herm w).eq]
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h1 i) i
        have hReEq : ((H * G.A w) i i).re = ((G.A w * H) i i).re := by
          rw [← hSym, Complex.star_def, Complex.conj_re]
        simp [Complex.sub_re, hReEq]
      have hEq : (G.DK w i : ℂ) * G.DB w i + G.b w * ((G.A w * H) i i - (H * G.A w) i i) = 0 := by
        rw [G.hH_diag i] at hSq; linear_combination hSq
      have hMul := congrArg (fun z => (z * star (G.b w)).re) hEq
      dsimp only at hMul
      have hDKw : G.DK w i = y * G.DK u₂ i := by
        simp [w, hDK1_c i hi]
      have hNS_comm : ((G.b w * ((G.A w * H) i i - (H * G.A w) i i)) * star (G.b w)).re = 0 := by
        have h1 : G.b w * ((G.A w * H) i i - (H * G.A w) i i) * star (G.b w) =
            ((Complex.normSq (G.b w) : ℝ) : ℂ) * ((G.A w * H) i i - (H * G.A w) i i) := by
          have hN : G.b w * star (G.b w) = (Complex.normSq (G.b w) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          linear_combination ((G.A w * H) i i - (H * G.A w) i i) * hN
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hComm_re]; ring
      rw [add_mul, Complex.add_re, hNS_comm, add_zero, mul_assoc, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_mul, Complex.zero_re, hDKw] at hMul
      exact (mul_eq_zero.mp hMul).resolve_left (mul_ne_zero hy hDK2_ne)
    -- Extract the 3 polynomial coefficients of `Re((x D1 + y D2) * star(x b1 + y b2)) = 0`!
    let p0 : ℝ := (G.DB u₁ i * star (G.b u₁)).re
    let p1 : ℝ := (G.DB u₁ i * star (G.b u₂) + G.DB u₂ i * star (G.b u₁)).re
    let p2 : ℝ := (G.DB u₂ i * star (G.b u₂)).re
    have hPoly : ∀ x y : ℝ, y ≠ 0 → p0 * x ^ 2 + p1 * x * y + p2 * y ^ 2 = 0 := by
      intro x y hy
      have h := hRe0 x y hy
      have hExp : G.DB (x • u₁ + y • u₂) i * star (G.b (x • u₁ + y • u₂)) =
          ((x ^ 2 : ℝ) : ℂ) * (G.DB u₁ i * star (G.b u₁)) +
          ((x * y : ℝ) : ℂ) * (G.DB u₁ i * star (G.b u₂) + G.DB u₂ i * star (G.b u₁)) +
          ((y ^ 2 : ℝ) : ℂ) * (G.DB u₂ i * star (G.b u₂)) := by
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
          star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      rw [hExp] at h
      have hRealRe : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp
      rw [Complex.add_re, Complex.add_re, hRealRe, hRealRe, hRealRe] at h
      dsimp only [p0, p1, p2]; linarith
    have hp2 : p2 = 0 := by have := hPoly 0 1 one_ne_zero; linarith
    have h11 := hPoly 1 1 one_ne_zero
    have hm11 := hPoly (-1) 1 one_ne_zero
    have hp0 : p0 = 0 := by linarith
    have hp1 : p1 = 0 := by linarith
    let ci : ℝ := (G.DB u₁ i).im / r₁
    have hD1_re : (G.DB u₁ i).re = 0 := by
      have h : p0 = (G.DB u₁ i).re * r₁ := by
        dsimp only [p0]; rw [hGb1]; simp
      rw [hp0] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hr₁_pos.ne'
    have hD1_eq : G.DB u₁ i = Complex.I * (ci : ℂ) * G.b u₁ := by
      rw [hGb1]; apply Complex.ext
      · simp [hD1_re]
      · dsimp only [ci]; simp; field_simp [hr₁_pos.ne']
    have hD2_re : (G.DB u₂ i).re = -ci * (G.b u₂).im := by
      have h : p1 = ci * r₁ * (G.b u₂).im + (G.DB u₂ i).re * r₁ := by
        dsimp only [p1]; rw [hD1_eq, hGb1]; simp
      rw [hp1] at h
      have hF : r₁ * ((G.DB u₂ i).re + ci * (G.b u₂).im) = 0 := by linarith
      linarith [(mul_eq_zero.mp hF).resolve_left hr₁_pos.ne']
    have hD2_im : (G.DB u₂ i).im = ci * (G.b u₂).re := by
      have h : p2 = (G.DB u₂ i).re * (G.b u₂).re + (G.DB u₂ i).im * (G.b u₂).im := by
        dsimp only [p2]; simp
      rw [hp2, hD2_re] at h
      have hF : (G.b u₂).im * ((G.DB u₂ i).im - ci * (G.b u₂).re) = 0 := by linarith
      linarith [(mul_eq_zero.mp hF).resolve_left hGb2_im]
    refine ⟨ci, hD1_eq, ?_⟩
    apply Complex.ext
    · simp [hD2_re]
    · simp [hD2_im]
  -- Step 2: `ci` is constant on `c`!
  choose ci hci using hDB_imag_ratio
  have hci_const : ∀ i, compOf H F.hH_herm i = c →
      G.DB u₁ i = Complex.I * (ci i₀ hi₀_c : ℂ) * G.b u₁ ∧
      G.DB u₂ i = Complex.I * (ci i₀ hi₀_c : ℂ) * G.b u₂ := by
    let cfn : M → ℝ := fun k => if hk : compOf H F.hH_herm k = c then ci k hk else 0
    have hEdge_c : ∀ a b : M, a ≠ b → H a b ≠ 0 → cfn a = cfn b := by
      intro a b hab hHab
      by_cases ha : compOf H F.hH_herm a = c
      · have hb : compOf H F.hH_herm b = c :=
          ha.symm.trans ((compOf_eq_iff H F.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)) |>.symm
        dsimp only [cfn]; rw [dif_pos ha, dif_pos hb]
        -- Apply Lemma R2.1 at `u₁` (`DK u₁ a = DK u₁ b = 0`, `G.cK u₁ = 0`): `β(u₁) = 0`!
        have hRes := (G.lemma_R2_1_edge_phase_identity u₁
          (by change F.cK u₁ = 0; exact hcu1) a b hab).2.2 hHab
        rw [hDK1_c a ha, hDK1_c b hb, add_zero, zero_pow (by norm_num), mul_zero] at hRes
        have hβ0 : ((G.DB u₁ a - G.DB u₁ b) * star (G.b u₁)).im = 0 := by nlinarith
        rw [(hci a ha).1, (hci b hb).1, hGb1] at hβ0
        simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_im, Complex.sub_im,
          Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, zero_add, sub_zero, Complex.mul_re] at hβ0
        have hF : r₁ ^ 2 * (ci a ha - ci b hb) = 0 := by linarith
        linarith [(mul_eq_zero.mp hF).resolve_left (pow_ne_zero 2 hr₁_pos.ne')]
      · have hb : compOf H F.hH_herm b ≠ c := fun hb => ha <|
          ((compOf_eq_iff H F.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)).trans hb
        dsimp only [cfn]; rw [dif_neg ha, dif_neg hb]
    intro i hi
    have hEq := const_on_comp_of_edge_eq F.hH_herm cfn hEdge_c (hi₀_c.trans hi.symm)
    dsimp only [cfn] at hEq; rw [dif_pos hi₀_c, dif_pos hi] at hEq
    rw [hEq]; exact hci i hi
  let c0 : ℝ := ci i₀ hi₀_c
  -- Step 3: On `c`, `[A u₁, H] = 0` (from `hSq01 u₁`) and `A u₂ i j = 0` for `sig i = sig j, i ≠ j`,
  -- `A u₂ i i = (d_b / 2) * sig i` (from `eq_diff_of_equatorial u₂`)!
  -- Wait: since `H` is block-diagonal across components, restrict to `c` directly on entries `(i, j)` in `c`!
  have hB1_entry : ∀ i j, compOf H F.hH_herm i = c → compOf H F.hH_herm j = c →
      G.B u₁ i j = (r₁ : ℂ) * ((if i = j then Complex.I * (c0 : ℂ) else 0) + H i j) := by
    intro i j hi hj
    rw [G.hB u₁, hGb1]
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, F.hH_diag i, add_zero, (hci_const i hi).1, hGb1]; ring
    · simp [hij]
  have hB2_entry : ∀ i j, compOf H F.hH_herm i = c → compOf H F.hH_herm j = c →
      G.B u₂ i j = G.b u₂ * ((if i = j then Complex.I * (c0 : ℂ) else 0) + H i j) := by
    intro i j hi hj
    rw [G.hB u₂]
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, F.hH_diag i, add_zero, (hci_const i hi).2]; ring
    · simp [hij]
  -- Check `A u₁` and `A u₂` do not leak across `c`? Wait: we don't even know `A u₁` doesn't leak!
  -- CHECK CAREFULLY: `(A u₁ * B u₁ - B u₁ * A u₁) i j = 0` for `i, j ∈ c` involves sum over ALL `k : M`!
  -- Wait: `B u₁` IS block-diagonal across components of `H` (`H k j = 0` if `comp k ≠ comp j`)!
  -- SO `(A u₁ * B u₁) i j = ∑_{k ∈ c} A u₁ i k * B u₁ k j` AUTOMATICALLY — ZERO LEAKAGE!!
  have hAB1_comm : ∀ i j, compOf H F.hH_herm i = c → compOf H F.hH_herm j = c →
      (G.A u₁ * G.B u₁) i j = (G.B u₁ * G.A u₁) i j := by
    intro i j hi hj
    have h01 := congrFun (congrFun (G.hSq01 u₁) i) j
    have hE1 : G.E u₁ = Matrix.diagonal (fun k => (G.DK u₁ k : ℂ)) - G.A u₁ := by
      rw [G.eq_E_of_equatorial u₁, (by change F.cK u₁ = 0; exact hcu1 : G.cK u₁ = 0),
        Complex.ofReal_zero, zero_smul, add_zero]
    rw [hE1, Matrix.mul_sub] at h01
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, hDK1_c j hj,
      Complex.ofReal_zero, mul_zero, zero_sub, Matrix.zero_apply] at h01
    linear_combination h01
  have hAH1_comm : ∀ i j, compOf H F.hH_herm i = c → compOf H F.hH_herm j = c →
      (G.A u₁ * H) i j = (H * G.A u₁) i j := by
    intro i j hi hj
    have h := hAB1_comm i j hi hj
    have hL : (G.A u₁ * G.B u₁) i j = (r₁ : ℂ) * (Complex.I * (c0 : ℂ) * G.A u₁ i j + (G.A u₁ * H) i j) := by
      simp only [Matrix.mul_apply, G.hB u₁, hGb1, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single j]
      · simp only [ite_true, (hci_const j hj).1, hGb1]
        have hS : ∑ x : M, G.A u₁ i x * ((r₁ : ℂ) * H x j) = (r₁ : ℂ) * ∑ x : M, G.A u₁ i x * H x j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [hS]; ring
      · intro k _ hkj; simp [hkj]
      · intro h0; exact (h0 (Finset.mem_univ j)).elim
    have hR : (G.B u₁ * G.A u₁) i j = (r₁ : ℂ) * (Complex.I * (c0 : ℂ) * G.A u₁ i j + (H * G.A u₁) i j) := by
      simp only [Matrix.mul_apply, G.hB u₁, hGb1, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, (hci_const i hi).1, hGb1]
        have hS : ∑ x : M, ((r₁ : ℂ) * H i x) * G.A u₁ x j = (r₁ : ℂ) * ∑ x : M, H i x * G.A u₁ x j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [hS]; ring
      · intro k _ hki; simp [Ne.symm hki]
      · intro h0; exact (h0 (Finset.mem_univ i)).elim
    rw [hL, hR] at h
    have hFac : (r₁ : ℂ) * ((G.A u₁ * H) i j - (H * G.A u₁) i j) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left (Complex.ofReal_ne_zero.mpr hr₁_pos.ne'))
  -- Next: from `eq_diff_of_equatorial u₂`, on `c`: `A u₂ i k = (d_b / 2) * sig i` if `i = k`, and `0` if `i ≠ k, sig i = sig k`!
  have hA2_even : ∀ i k, compOf H F.hH_herm i = c → compOf H F.hH_herm k = c →
      sig i = sig k → G.A u₂ i k = if i = k then ((d_b / 2 : ℝ) : ℂ) * (sig i : ℂ) else 0 := by
    intro i k hi hk hsig_eq
    have hDiff := congrFun (congrFun (G.eq_diff_of_equatorial u₂) i) k
    have hcu2' : G.cK u₂ = 0 := hcu2
    have hE2_eq : G.E u₂ = Matrix.diagonal (fun x => (G.DK u₂ x : ℂ)) - G.A u₂ := by
      rw [G.eq_E_of_equatorial u₂, hcu2', Complex.ofReal_zero, zero_smul, add_zero]
    rw [hE2_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub] at hDiff
    -- `[B u₂ᴴ, B u₂] i k = 0` on `c` because `B u₂|_c = b₂ (i c0 I + H|_c)` is normal on `c`!
    have hB2_comm : ((G.B u₂)ᴴ * G.B u₂ - G.B u₂ * (G.B u₂)ᴴ) i k = 0 := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hSub1 : ∑ x : M, star (G.B u₂ x i) * G.B u₂ x k =
          ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c), star (G.B u₂ x i) * G.B u₂ x k := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx
        have hxc : compOf H F.hH_herm x ≠ c := by simpa using hx
        have hxi : x ≠ i := fun h => hxc (h ▸ hi)
        have hB0 : G.B u₂ x i = 0 := by
          rw [G.hB u₂]; simp [hxi, H_eq_zero_across_comp H F.hH_herm (hi.symm ▸ hxc)]
        rw [hB0, star_zero, zero_mul]
      have hSub2 : ∑ x : M, G.B u₂ i x * star (G.B u₂ k x) =
          ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c), G.B u₂ i x * star (G.B u₂ k x) := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx
        have hxc : compOf H F.hH_herm x ≠ c := by simpa using hx
        have hix : i ≠ x := fun h => hxc (h ▸ hi)
        have hB0 : G.B u₂ i x = 0 := by
          rw [G.hB u₂]; simp [hix, H_eq_zero_across_comp H F.hH_herm (hi.symm ▸ hxc.symm)]
        rw [hB0, zero_mul]
      rw [hSub1, hSub2, ← Finset.sum_sub_distrib]
      have hHsym : ∀ a b, star (H b a) = H a b := fun a b => by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun F.hH_herm.eq a) b
      have hL2 : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
          star (G.B u₂ x i) * G.B u₂ x k =
          G.b u₂ * star (G.b u₂) * (
            (if i = k then ((c0 ^ 2 : ℝ) : ℂ) else 0) +
            ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c), H i x * H x k) := by
        have hT : ∀ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            star (G.B u₂ x i) * G.B u₂ x k =
            G.b u₂ * star (G.b u₂) * (
              (if x = i ∧ x = k then ((c0 ^ 2 : ℝ) : ℂ) else 0) +
              (if x = i then -Complex.I * (c0 : ℂ) * H x k else 0) +
              (if x = k then Complex.I * (c0 : ℂ) * H i x else 0) +
              H i x * H x k) := by
          intro x hx
          have hxc : compOf H F.hH_herm x = c := (Finset.mem_filter.mp hx).2
          rw [hB2_entry x i hxc hi, hB2_entry x k hxc hk]
          simp only [star_mul', star_add, hHsym]
          by_cases hxi : x = i <;> by_cases hxk : x = k
          · subst hxi; subst hxk; simp only [ite_true, and_self, F.hH_diag x, add_zero, mul_zero,
              star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
            push_cast; linear_combination -(c0 : ℂ) ^ 2 * G.b u₂ * (starRingEnd ℂ) (G.b u₂) * Complex.I_sq
          · subst hxi; simp [hxk]; ring
          · subst hxk; simp [hxi]; ring
          · simp [hxi, hxk]; ring
        rw [Finset.sum_congr rfl hT, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
        have hS1 : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            (if x = i ∧ x = k then ((c0 ^ 2 : ℝ) : ℂ) else 0) =
            if i = k then ((c0 ^ 2 : ℝ) : ℂ) else 0 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [hxi]
          · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
        have hS2 : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            (if x = i then -Complex.I * (c0 : ℂ) * H x k else 0) = -Complex.I * (c0 : ℂ) * H i k := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [hxi]
          · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
        have hS3 : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            (if x = k then Complex.I * (c0 : ℂ) * H i x else 0) = Complex.I * (c0 : ℂ) * H i k := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro x _ hxk; simp [hxk]
          · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)).elim
        rw [hS1, hS2, hS3]; ring
      have hR2 : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
          G.B u₂ i x * star (G.B u₂ k x) =
          G.b u₂ * star (G.b u₂) * (
            (if i = k then ((c0 ^ 2 : ℝ) : ℂ) else 0) +
            ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c), H i x * H x k) := by
        have hT : ∀ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            G.B u₂ i x * star (G.B u₂ k x) =
            G.b u₂ * star (G.b u₂) * (
              (if i = x ∧ k = x then ((c0 ^ 2 : ℝ) : ℂ) else 0) +
              (if i = x then Complex.I * (c0 : ℂ) * H x k else 0) +
              (if k = x then -Complex.I * (c0 : ℂ) * H i x else 0) +
              H i x * H x k) := by
          intro x hx
          have hxc : compOf H F.hH_herm x = c := (Finset.mem_filter.mp hx).2
          rw [hB2_entry i x hi hxc, hB2_entry k x hk hxc]
          simp only [star_mul', star_add, hHsym]
          by_cases hix : i = x <;> by_cases hkx : k = x
          · subst hix; subst hkx; simp only [ite_true, and_self, F.hH_diag k, add_zero, mul_zero,
              star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
            push_cast; linear_combination -(c0 : ℂ) ^ 2 * G.b u₂ * (starRingEnd ℂ) (G.b u₂) * Complex.I_sq
          · subst hix; simp [hkx]; ring
          · subst hkx; simp [hix]; ring
          · simp [hix, hkx]; ring
        rw [Finset.sum_congr rfl hT, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
        have hS1 : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            (if i = x ∧ k = x then ((c0 ^ 2 : ℝ) : ℂ) else 0) =
            if i = k then ((c0 ^ 2 : ℝ) : ℂ) else 0 := by
          rw [Finset.sum_eq_single i]
          · by_cases hik : i = k <;> simp [hik, eq_comm]
          · intro x _ hxi; simp [Ne.symm hxi]
          · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
        have hS2 : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            (if i = x then Complex.I * (c0 : ℂ) * H x k else 0) = Complex.I * (c0 : ℂ) * H i k := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [Ne.symm hxi]
          · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
        have hS3 : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            (if k = x then -Complex.I * (c0 : ℂ) * H i x else 0) = -Complex.I * (c0 : ℂ) * H i k := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro x _ hxk; simp [Ne.symm hxk]
          · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)).elim
        rw [hS1, hS2, hS3]; ring
      rw [Finset.sum_sub_distrib, hL2, hR2, sub_self]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply] at hDiff
    have hB2_0 : ((G.B u₂)ᴴ * G.B u₂) i k - (G.B u₂ * (G.B u₂)ᴴ) i k = 0 := hB2_comm
    have hD2_i := hDK2_sig i hi
    have hD2_k := hDK2_sig k hk
    have hSig_ne : (sig i : ℂ) ≠ 0 := by
      have h1 := hsig2 i
      intro h0; have h0r : sig i = 0 := Complex.ofReal_eq_zero.mp h0; rw [h0r] at h1; norm_num at h1
    have hFac : (2 : ℂ) * (d_b : ℂ) * (sig i : ℂ) *
        (G.A u₂ i k - if i = k then ((d_b / 2 : ℝ) : ℂ) * (sig i : ℂ) else 0) = 0 := by
      by_cases hik : i = k
      · subst hik
        simp only [ite_true] at hDiff ⊢
        rw [hD2_i] at hDiff
        push_cast at hDiff ⊢
        linear_combination -hDiff + hB2_0
      · simp only [hik, ite_false, sub_zero] at hDiff ⊢
        rw [hD2_i, hD2_k, ← hsig_eq] at hDiff
        push_cast at hDiff ⊢
        linear_combination -hDiff + hB2_0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hd_b_pos.ne')) hSig_ne))
  -- Step 4: `{E₁, E₂} - {A₁, A₂} = -(DK₂ i + DK₂ j) * A₁ i j` on `c × c` (zero cross-component leakage!),
  -- forcing `A₁` to be purely `sig`-odd on `c` (`sig i = sig j → A₁ i j = 0`)!
  have hA1_odd : ∀ i j, compOf H F.hH_herm i = c → compOf H F.hH_herm j = c →
      sig i = sig j → G.A u₁ i j = 0 := by
    intro i j hi hj hsig_eq
    have hAnti00 := congrFun (congrFun (G.hAnti00 u₁ u₂ v₃ huONB) i) j
    have hAnti11 : ((G.B u₁)ᴴ * G.B u₂ + G.E u₁ * G.E u₂ + (G.B u₂)ᴴ * G.B u₁ + G.E u₂ * G.E u₁) i j = 0 := by
      have hONB' : IsOrientedONB u₂ u₁ (-v₃) := isOrientedONB_swap_neg huONB
      have hP1 := congrFun (congrFun (G.hProd11 u₁ u₂ v₃ huONB) i) j
      have hP2 := congrFun (congrFun (G.hProd11 u₂ u₁ (-v₃) hONB') i) j
      simp only [map_neg, smul_neg, Matrix.neg_apply] at hP2
      simp only [Matrix.add_apply] at hP1 hP2 ⊢
      linear_combination hP1 + hP2
    -- Show `(B₁ B₂ᴴ + B₂ B₁ᴴ) i j = (B₁ᴴ B₂ + B₂ᴴ B₁) i j` on `c × c`!
    have hBB_eq : (G.B u₁ * (G.B u₂)ᴴ + G.B u₂ * (G.B u₁)ᴴ) i j =
        ((G.B u₁)ᴴ * G.B u₂ + (G.B u₂)ᴴ * G.B u₁) i j := by
      have hHsym : ∀ a b, star (H b a) = H a b := fun a b => by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun F.hH_herm.eq a) b
      have hSub : ∀ (X Y : CMatrix M M),
          (∀ x, compOf H F.hH_herm x ≠ c → X i x = 0 ∧ Y x j = 0) →
          (X * Y) i j = ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c), X i x * Y x j := by
        intro X Y hXY
        rw [Matrix.mul_apply]; symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx; rw [(hXY x (by simpa using hx)).1, zero_mul]
      have hB_blk : ∀ w : Fin 3 → ℝ, ∀ x, compOf H F.hH_herm x ≠ c →
          G.B w i x = 0 ∧ G.B w x j = 0 ∧ (G.B w)ᴴ i x = 0 ∧ (G.B w)ᴴ x j = 0 := by
        intro w x hxc
        have hix : i ≠ x := fun h => hxc (h ▸ hi)
        have hxj : x ≠ j := fun h => hxc (h ▸ hj)
        refine ⟨by rw [G.hB w]; simp [hix, H_eq_zero_across_comp H F.hH_herm (hi.symm ▸ hxc.symm)],
                by rw [G.hB w]; simp [hxj, H_eq_zero_across_comp H F.hH_herm (hj.symm ▸ hxc)],
                by rw [Matrix.conjTranspose_apply, G.hB w]; simp [Ne.symm hix, H_eq_zero_across_comp H F.hH_herm (hi.symm ▸ hxc)],
                by rw [Matrix.conjTranspose_apply, G.hB w]; simp [Ne.symm hxj, H_eq_zero_across_comp H F.hH_herm (hj.symm ▸ hxc.symm)]⟩
      simp only [Matrix.add_apply]
      rw [hSub _ _ (fun x hx => ⟨(hB_blk u₁ x hx).1, (hB_blk u₂ x hx).2.2.2⟩),
          hSub _ _ (fun x hx => ⟨(hB_blk u₂ x hx).1, (hB_blk u₁ x hx).2.2.2⟩),
          hSub _ _ (fun x hx => ⟨(hB_blk u₁ x hx).2.2.1, (hB_blk u₂ x hx).2.1⟩),
          hSub _ _ (fun x hx => ⟨(hB_blk u₂ x hx).2.2.1, (hB_blk u₁ x hx).2.1⟩),
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hPair : ∀ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
          G.B u₁ i x * (G.B u₂)ᴴ x j + G.B u₂ i x * (G.B u₁)ᴴ x j =
          ((r₁ : ℂ) * star (G.b u₂) + G.b u₂ * (r₁ : ℂ)) *
            (((if i = x then Complex.I * (c0 : ℂ) else 0) + H i x) *
             ((if j = x then -Complex.I * (c0 : ℂ) else 0) + H x j)) := by
        intro x hx
        have hxc : compOf H F.hH_herm x = c := (Finset.mem_filter.mp hx).2
        simp only [Matrix.conjTranspose_apply]
        rw [hB1_entry i x hi hxc, hB2_entry j x hj hxc, hB2_entry i x hi hxc, hB1_entry j x hj hxc]
        simp only [star_mul', star_add, hHsym, Complex.star_def, Complex.conj_ofReal]
        have hStI : star (if j = x then Complex.I * (c0 : ℂ) else 0) =
            if j = x then -Complex.I * (c0 : ℂ) else 0 := by split_ifs <;> simp
        rw [← Complex.star_def, hStI]; ring
      have hPair2 : ∀ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
          (G.B u₁)ᴴ i x * G.B u₂ x j + (G.B u₂)ᴴ i x * G.B u₁ x j =
          ((r₁ : ℂ) * G.b u₂ + star (G.b u₂) * (r₁ : ℂ)) *
            (((if x = i then -Complex.I * (c0 : ℂ) else 0) + H i x) *
             ((if x = j then Complex.I * (c0 : ℂ) else 0) + H x j)) := by
        intro x hx
        have hxc : compOf H F.hH_herm x = c := (Finset.mem_filter.mp hx).2
        simp only [Matrix.conjTranspose_apply]
        rw [hB1_entry x i hxc hi, hB2_entry x j hxc hj, hB2_entry x i hxc hi, hB1_entry x j hxc hj]
        simp only [star_mul', star_add, hHsym, Complex.star_def, Complex.conj_ofReal]
        have hStI : star (if x = i then Complex.I * (c0 : ℂ) else 0) =
            if x = i then -Complex.I * (c0 : ℂ) else 0 := by split_ifs <;> simp
        rw [← Complex.star_def, hStI]; ring
      rw [Finset.sum_congr rfl hPair, Finset.sum_congr rfl hPair2, ← Finset.mul_sum, ← Finset.mul_sum]
      have hScal : (r₁ : ℂ) * star (G.b u₂) + G.b u₂ * (r₁ : ℂ) = (r₁ : ℂ) * G.b u₂ + star (G.b u₂) * (r₁ : ℂ) := by ring
      rw [hScal]; congr 1
      have hS1 : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
          ((if i = x then Complex.I * (c0 : ℂ) else 0) + H i x) *
          ((if j = x then -Complex.I * (c0 : ℂ) else 0) + H x j) =
          (if i = j then ((c0 ^ 2 : ℝ) : ℂ) else 0) +
          ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c), H i x * H x j := by
        have hT : ∀ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            ((if i = x then Complex.I * (c0 : ℂ) else 0) + H i x) *
            ((if j = x then -Complex.I * (c0 : ℂ) else 0) + H x j) =
            (if i = x ∧ j = x then ((c0 ^ 2 : ℝ) : ℂ) else 0) +
            (if i = x then Complex.I * (c0 : ℂ) * H x j else 0) +
            (if j = x then -Complex.I * (c0 : ℂ) * H i x else 0) +
            H i x * H x j := fun x _ => by
          by_cases hix : i = x <;> by_cases hjx : j = x
          · subst hix; subst hjx; simp [F.hH_diag j]; linear_combination -(c0 : ℂ) ^ 2 * Complex.I_sq
          · subst hix; simp [hjx]; ring
          · subst hjx; simp [hix]; ring
          · simp [hix, hjx]
        rw [Finset.sum_congr rfl hT, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have ha : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            (if i = x ∧ j = x then ((c0 ^ 2 : ℝ) : ℂ) else 0) = if i = j then ((c0 ^ 2 : ℝ) : ℂ) else 0 := by
          rw [Finset.sum_eq_single i]
          · by_cases hij : i = j <;> simp [hij, eq_comm]
          · intro x _ hxi; simp [Ne.symm hxi]
          · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
        have hb : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            (if i = x then Complex.I * (c0 : ℂ) * H x j else 0) = Complex.I * (c0 : ℂ) * H i j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [Ne.symm hxi]
          · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
        have hc' : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            (if j = x then -Complex.I * (c0 : ℂ) * H i x else 0) = -Complex.I * (c0 : ℂ) * H i j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro x _ hxj; simp [Ne.symm hxj]
          · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).elim
        rw [ha, hb, hc']; ring
      have hS2 : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
          ((if x = i then -Complex.I * (c0 : ℂ) else 0) + H i x) *
          ((if x = j then Complex.I * (c0 : ℂ) else 0) + H x j) =
          (if i = j then ((c0 ^ 2 : ℝ) : ℂ) else 0) +
          ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c), H i x * H x j := by
        have hT : ∀ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            ((if x = i then -Complex.I * (c0 : ℂ) else 0) + H i x) *
            ((if x = j then Complex.I * (c0 : ℂ) else 0) + H x j) =
            (if x = i ∧ x = j then ((c0 ^ 2 : ℝ) : ℂ) else 0) +
            (if x = i then -Complex.I * (c0 : ℂ) * H x j else 0) +
            (if x = j then Complex.I * (c0 : ℂ) * H i x else 0) +
            H i x * H x j := fun x _ => by
          by_cases hxi : x = i <;> by_cases hxj : x = j
          · subst hxi; subst hxj; simp [F.hH_diag x]; linear_combination -(c0 : ℂ) ^ 2 * Complex.I_sq
          · subst hxi; simp [hxj]; ring
          · subst hxj; simp [hxi]; ring
          · simp [hxi, hxj]
        rw [Finset.sum_congr rfl hT, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have ha : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            (if x = i ∧ x = j then ((c0 ^ 2 : ℝ) : ℂ) else 0) = if i = j then ((c0 ^ 2 : ℝ) : ℂ) else 0 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [hxi]
          · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
        have hb : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            (if x = i then -Complex.I * (c0 : ℂ) * H x j else 0) = -Complex.I * (c0 : ℂ) * H i j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [hxi]
          · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
        have hc' : ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c),
            (if x = j then Complex.I * (c0 : ℂ) * H i x else 0) = Complex.I * (c0 : ℂ) * H i j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro x _ hxj; simp [hxj]
          · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).elim
        rw [ha, hb, hc']; ring
      rw [hS1, hS2]
    -- Show `(E₁ E₂ + E₂ E₁) i j - (A₁ A₂ + A₂ A₁) i j = -(DK₂ i + DK₂ j) * A₁ i j`!
    have hE1_eq : G.E u₁ = Matrix.diagonal (fun k => (G.DK u₁ k : ℂ)) - G.A u₁ := by
      rw [G.eq_E_of_equatorial u₁, (by change F.cK u₁ = 0; exact hcu1 : G.cK u₁ = 0),
        Complex.ofReal_zero, zero_smul, add_zero]
    have hE2_eq : G.E u₂ = Matrix.diagonal (fun k => (G.DK u₂ k : ℂ)) - G.A u₂ := by
      rw [G.eq_E_of_equatorial u₂, (by change F.cK u₂ = 0; exact hcu2 : G.cK u₂ = 0),
        Complex.ofReal_zero, zero_smul, add_zero]
    have hEE_sub : (G.E u₁ * G.E u₂ + G.E u₂ * G.E u₁) i j - (G.A u₁ * G.A u₂ + G.A u₂ * G.A u₁) i j =
        -((G.DK u₂ i : ℂ) + (G.DK u₂ j : ℂ)) * G.A u₁ i j := by
      rw [hE1_eq, hE2_eq]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      have hTerm : ∀ x : M,
          ((if i = x then (G.DK u₁ i : ℂ) else 0) - G.A u₁ i x) *
            ((if x = j then (G.DK u₂ x : ℂ) else 0) - G.A u₂ x j) +
          ((if i = x then (G.DK u₂ i : ℂ) else 0) - G.A u₂ i x) *
            ((if x = j then (G.DK u₁ x : ℂ) else 0) - G.A u₁ x j) -
          (G.A u₁ i x * G.A u₂ x j + G.A u₂ i x * G.A u₁ x j) =
          (if x = j then -(G.DK u₂ j : ℂ) * G.A u₁ i j else 0) +
          (if i = x then -(G.DK u₂ i : ℂ) * G.A u₁ i j else 0) := by
        intro x
        by_cases hix : i = x <;> by_cases hxj : x = j
        · subst hix; subst hxj
          simp only [ite_true, hDK1_c i hi, Complex.ofReal_zero, zero_sub]; ring
        · subst hix
          simp only [ite_true, hxj, ite_false, hDK1_c i hi, Complex.ofReal_zero, zero_sub]; ring
        · subst hxj
          simp only [hix, ite_false, ite_true, hDK1_c x hj, Complex.ofReal_zero, zero_sub]; ring
        · simp only [hix, hxj, ite_false, zero_sub]; ring
      rw [Finset.sum_congr rfl (fun x _ => hTerm x), Finset.sum_add_distrib]
      have hS1 : ∑ x : M, (if x = j then -(G.DK u₂ j : ℂ) * G.A u₁ i j else 0) = -(G.DK u₂ j : ℂ) * G.A u₁ i j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hxj; simp [hxj]
        · intro h0; exact (h0 (Finset.mem_univ j)).elim
      have hS2 : ∑ x : M, (if i = x then -(G.DK u₂ i : ℂ) * G.A u₁ i j else 0) = -(G.DK u₂ i : ℂ) * G.A u₁ i j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [Ne.symm hxi]
        · intro h0; exact (h0 (Finset.mem_univ i)).elim
      rw [hS1, hS2]; ring
    have hDiff0 : -((G.DK u₂ i : ℂ) + (G.DK u₂ j : ℂ)) * G.A u₁ i j = 0 := by
      simp only [Matrix.add_apply, Matrix.zero_apply] at hAnti00 hAnti11 hBB_eq hEE_sub
      linear_combination hAnti11 - hAnti00 + hBB_eq - hEE_sub
    rw [hDK2_sig i hi, hDK2_sig j hj, ← hsig_eq] at hDiff0
    have hSig_ne : (sig i : ℂ) ≠ 0 := by
      intro h0; have h0r : sig i = 0 := Complex.ofReal_eq_zero.mp h0
      have := hsig2 i; rw [h0r] at this; norm_num at this
    have hFac : (-(2 : ℂ) * (d_b : ℂ) * (sig i : ℂ)) * G.A u₁ i j = 0 := by
      push_cast at hDiff0 ⊢; linear_combination hDiff0
    exact (mul_eq_zero.mp hFac).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hd_b_pos.ne')) hSig_ne)
  -- Step 5: Restrict to `J := {k : M // compOf H F.hH_herm k = c}` and run the 4-line Frobenius trace kill!
  exact r3_rank2_Splus_trace_kill G u₁ u₂ v₃ huONB hcu1 hcu2 r₁ hr₁_pos hGb2_im c i₀ j₀
    hi₀_c hj₀_c hHij₀ d_b hd_b_pos sig hsig2 hsig_flip c0 hDK1_c hDK2_sig
    hB1_entry hB2_entry hAH1_comm hA2_even hA1_odd

end Case3Rank2SplusKill

/-! ### Section 3: Case 2 (`rank_ℝ(b|_P) = 1`) Component Reduction & Global Commuting Normal `B₁, B₂` -/

section Case2Rank1CompReduction

/-- Helper: On any non-isolated component `c` in Case 2 (`cK v₁ = cK v₂ = 0`, `b v₁ = 0`,
`b v₂ = r > 0`), `c ⊆ S_+^{(1)}` (`∀ i ∈ c, DK v₁ i ≠ 0`) is impossible via `theorem_R2_3a_kill_Splus_rank1`. -/
private lemma r3_rank1_Splus_trace_kill
    {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (G : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : G.cK v₁ = 0) (hc2 : G.cK v₂ = 0)
    (r : ℝ) (hr : 0 < r) (hb1 : G.b v₁ = 0) (hb2 : G.b v₂ = (r : ℂ))
    (c : GraphComp H G.hH_herm) (i₀ j₀ : M)
    (hi₀_c : compOf H G.hH_herm i₀ = c) (hj₀_c : compOf H G.hH_herm j₀ = c)
    (hHij₀ : H i₀ j₀ ≠ 0)
    (hSplus : ∀ i, compOf H G.hH_herm i = c → G.DK v₁ i ≠ 0) :
    False := by
  have hB1_diag : G.B v₁ = Matrix.diagonal (G.DB v₁) := by
    rw [G.hB v₁, hb1, zero_smul, add_zero]
  have hE1_eq : G.E v₁ = Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) - G.A v₁ := by
    rw [G.eq_E_of_equatorial v₁, hc1, Complex.ofReal_zero, zero_smul, add_zero]
  -- Step 1: On `c`, `DB v₁ i = 0` for all `i ∈ c` (from `hSq01 v₁` at `(i, i)`).
  have hDB1_zero : ∀ i, compOf H G.hH_herm i = c → G.DB v₁ i = 0 := by
    intro i hi
    have h01 := congrFun (congrFun (G.hSq01 v₁) i) i
    rw [hB1_diag, hE1_eq, Matrix.mul_sub] at h01
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.diagonal_apply, ite_true, Matrix.zero_apply] at h01
    have hEq : (G.DK v₁ i : ℂ) * G.DB v₁ i = 0 := by linear_combination h01
    exact (mul_eq_zero.mp hEq).resolve_left (Complex.ofReal_ne_zero.mpr (hSplus i hi))
  -- Step 2: On every edge `(a, b)` in `c`, `DK v₁ a + DK v₁ b = 0` (by `lemma_R2_1_plane_cor`).
  have hDK1_flip : ∀ a b, a ≠ b → H a b ≠ 0 →
      (if compOf H G.hH_herm a = c then G.DK v₁ a else 0) +
      (if compOf H G.hH_herm b = c then G.DK v₁ b else 0) = 0 := by
    intro a b hab hHab
    by_cases ha : compOf H G.hH_herm a = c
    · have hb : compOf H G.hH_herm b = c :=
        ha.symm.trans ((compOf_eq_iff H G.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)) |>.symm
      rw [if_pos ha, if_pos hb]
      by_contra hne
      obtain ⟨η, hη2, hd1, _, _, _⟩ :=
        G.lemma_R2_1_plane_cor v₁ v₂ hc1 hc2 r hr hb1 hb2 a b hab hHab (Or.inl hne)
      rw [hDB1_zero a ha, hDB1_zero b hb, Complex.zero_im, sub_self] at hd1
      have hη_ne : η ≠ 0 := fun h0 => by rw [h0] at hη2; norm_num at hη2
      have hProd : η * (G.DK v₁ a + G.DK v₁ b) = 0 := by linarith
      exact hne ((mul_eq_zero.mp hProd).resolve_left hη_ne)
    · have hb : compOf H G.hH_herm b ≠ c := fun hb => ha <|
        ((compOf_eq_iff H G.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)).trans hb
      rw [if_neg ha, if_neg hb, add_zero]
  obtain ⟨d₁, sig, hd₁_pos, hsig2, hDK1_sig_if, hsig_flip⟩ :=
    bipartite_sign_on_comp_of_edge_neg G.hH_herm
      (fun k => if compOf H G.hH_herm k = c then G.DK v₁ k else 0)
      hDK1_flip c i₀ hi₀_c (by dsimp only; rw [if_pos hi₀_c]; exact hSplus i₀ hi₀_c)
  have hDK1_sig : ∀ k, compOf H G.hH_herm k = c → G.DK v₁ k = d₁ * sig k := fun k hk => by
    have h := hDK1_sig_if k hk; rwa [if_pos hk] at h
  -- Step 3: `A₁` even part on `c` is `(d₁ / 2) • diag(sig)` (from `eq_diff_of_equatorial v₁`).
  have hA1_even : ∀ i k, compOf H G.hH_herm i = c → compOf H G.hH_herm k = c →
      sig i = sig k → G.A v₁ i k = if i = k then ((d₁ / 2 : ℝ) : ℂ) * (sig i : ℂ) else 0 := by
    intro i k hi hk hsig_eq
    have hDiff := congrFun (congrFun (G.eq_diff_of_equatorial v₁) i) k
    rw [hE1_eq, hB1_diag, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub] at hDiff
    have hB1_comm : ((Matrix.diagonal (G.DB v₁))ᴴ * Matrix.diagonal (G.DB v₁) -
        Matrix.diagonal (G.DB v₁) * (Matrix.diagonal (G.DB v₁))ᴴ) i k = 0 := by
      have hH : (Matrix.diagonal (G.DB v₁))ᴴ = Matrix.diagonal (fun x => star (G.DB v₁ x)) := by
        ext a b; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : b = a
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      simp only [Matrix.sub_apply, Matrix.diagonal_apply]
      by_cases h : i = k <;> simp [h, mul_comm]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply] at hDiff hB1_comm
    have hSig_ne : (sig i : ℂ) ≠ 0 := fun h0 => by
      have h0r : sig i = 0 := Complex.ofReal_eq_zero.mp h0
      have := hsig2 i; rw [h0r] at this; norm_num at this
    have hFac : (2 : ℂ) * (d₁ : ℂ) * (sig i : ℂ) *
        (G.A v₁ i k - if i = k then ((d₁ / 2 : ℝ) : ℂ) * (sig i : ℂ) else 0) = 0 := by
      by_cases hik : i = k
      · subst hik
        simp only [ite_true] at hDiff ⊢
        rw [hDK1_sig i hi] at hDiff
        push_cast at hDiff ⊢
        linear_combination -hDiff + hB1_comm
      · simp only [hik, ite_false, sub_zero] at hDiff ⊢
        rw [hDK1_sig i hi, hDK1_sig k hk, ← hsig_eq] at hDiff
        push_cast at hDiff ⊢
        linear_combination -hDiff + hB1_comm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hd₁_pos.ne')) hSig_ne))
  -- Step 4: Restrict to `J := {k : M // compOf H G.hH_herm k = c}` and verify `theorem_R2_3a_kill_Splus_rank1`!
  let J := {k : M // compOf H G.hH_herm k = c}
  let HJ : CMatrix J J := fun a b => H a.1 b.1
  let SJ : CMatrix J J := Matrix.diagonal (fun a => (sig a.1 : ℂ))
  let A1J : CMatrix J J := fun a b => G.A v₁ a.1 b.1
  let A1odd : CMatrix J J := A1J - ((d₁ / 2 : ℝ) : ℂ) • SJ
  let DB2J : CMatrix J J := Matrix.diagonal (fun a => G.DB v₂ a.1)
  have hHJ_herm : HJ.IsHermitian := by
    ext a b
    simpa [HJ, Matrix.conjTranspose_apply] using congrFun (congrFun G.hH_herm.eq a.1) b.1
  have hA1odd_herm : A1odd.IsHermitian := by
    ext a b
    simp only [A1odd, A1J, SJ, Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, smul_eq_mul, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hA := congrFun (congrFun (G.A_herm v₁).eq a.1) b.1
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hA
    rw [hA]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  have hA1odd_odd : ∀ a b : J, sig a.1 = sig b.1 → A1odd a b = 0 := by
    intro a b hsig_eq
    dsimp only [A1odd, A1J, SJ]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    rw [hA1_even a.1 b.1 a.2 b.2 hsig_eq]
    by_cases hab : a = b
    · subst hab; simp
    · have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      simp [hab, hab']
  have hBipJ : SJ * HJ = -HJ * SJ := by
    ext a b
    simp only [SJ, HJ, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
    by_cases hab : a = b
    · subst hab; simp [G.hH_diag a.1]
    · by_cases hH0 : H a.1 b.1 = 0
      · simp [hH0]
      · have hFlip := hsig_flip a.1 b.1 a.2 b.2 (fun h => hab (Subtype.ext h)) hH0
        have hFlipC : (sig a.1 : ℂ) + (sig b.1 : ℂ) = 0 := by exact_mod_cast hFlip
        linear_combination H a.1 b.1 * hFlipC
  have hHJ_odd : ∀ a b : J, sig a.1 = sig b.1 → HJ a b = 0 := by
    intro a b hsig_eq
    by_cases hab : a = b
    · subst hab; exact G.hH_diag a.1
    · by_contra hH0
      have hFlip := hsig_flip a.1 b.1 a.2 b.2 (fun h => hab (Subtype.ext h)) hH0
      have h1 := hsig2 a.1; nlinarith
  -- From `hAnti01 v₁ v₂ v₃` on `c × c`: `[A1odd, DB2J] + r • [A1odd, HJ] + d₁ • (DB2J * SJ) = 0`!
  have hAntiJ : (A1odd * DB2J - DB2J * A1odd) + (r : ℂ) • (A1odd * HJ - HJ * A1odd) +
      (d₁ : ℂ) • (DB2J * SJ) = 0 := by
    ext a b
    have hAnti := congrFun (congrFun (G.hAnti01 v₁ v₂ v₃ hONB) a.1) b.1
    rw [hB1_diag, hE1_eq, Matrix.mul_sub] at hAnti
    -- Since `DB v₁|_c = 0`, `B₁ E₂` and `A₂ B₁` vanish on `c × c`!
    have hBE0 : (Matrix.diagonal (G.DB v₁) * G.E v₂) a.1 b.1 = 0 := by
      rw [Matrix.diagonal_mul, hDB1_zero a.1 a.2, zero_mul]
    have hAB0 : (G.A v₂ * Matrix.diagonal (G.DB v₁)) a.1 b.1 = 0 := by
      rw [Matrix.mul_diagonal, hDB1_zero b.1 b.2, mul_zero]
    have hB2_blk : ∀ (X : CMatrix M M), (X * G.B v₂) a.1 b.1 =
        ∑ x : J, X a.1 x.1 * G.B v₂ x.1 b.1 := by
      intro X; rw [Matrix.mul_apply]
      have hS : ∑ x : M, X a.1 x * G.B v₂ x b.1 =
          ∑ x ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), X a.1 x * G.B v₂ x b.1 := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx
        have hxc : compOf H G.hH_herm x ≠ c := by simpa using hx
        have hxb : x ≠ b.1 := fun h => hxc (h ▸ b.2)
        have hB0 : G.B v₂ x b.1 = 0 := by
          rw [G.hB v₂]; simp [hxb, H_eq_zero_across_comp H G.hH_herm (b.2.symm ▸ hxc)]
        rw [hB0, mul_zero]
      rw [hS, Finset.sum_subtype (p := fun y => compOf H G.hH_herm y = c)
        (Finset.univ.filter (fun y => compOf H G.hH_herm y = c)) (fun _ => by simp)]
    have hB2_blkL : ∀ (X : CMatrix M M), (G.B v₂ * X) a.1 b.1 =
        ∑ x : J, G.B v₂ a.1 x.1 * X x.1 b.1 := by
      intro X; rw [Matrix.mul_apply]
      have hS : ∑ x : M, G.B v₂ a.1 x * X x b.1 =
          ∑ x ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), G.B v₂ a.1 x * X x b.1 := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx
        have hxc : compOf H G.hH_herm x ≠ c := by simpa using hx
        have hax : a.1 ≠ x := fun h => hxc (h ▸ a.2)
        have hB0 : G.B v₂ a.1 x = 0 := by
          rw [G.hB v₂]; simp [hax, H_eq_zero_across_comp H G.hH_herm (a.2.symm ▸ hxc.symm)]
        rw [hB0, zero_mul]
      rw [hS, Finset.sum_subtype (p := fun y => compOf H G.hH_herm y = c)
        (Finset.univ.filter (fun y => compOf H G.hH_herm y = c)) (fun _ => by simp)]
    let B2J : CMatrix J J := DB2J + (r : ℂ) • HJ
    have hB2J_eq : ∀ x y : J, G.B v₂ x.1 y.1 = B2J x y := fun x y => by
      rw [G.hB v₂, hb2]
      simp only [B2J, DB2J, HJ, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
        simp [hxy, hxy']
    have hA1B2 : (G.A v₁ * G.B v₂) a.1 b.1 = (A1J * B2J) a b := by
      rw [hB2_blk]; simp only [Matrix.mul_apply, A1J]
      refine Finset.sum_congr rfl fun x _ => by rw [hB2J_eq]
    have hB2A1 : (G.B v₂ * G.A v₁) a.1 b.1 = (B2J * A1J) a b := by
      rw [hB2_blkL]; simp only [Matrix.mul_apply, A1J]
      refine Finset.sum_congr rfl fun x _ => by rw [hB2J_eq]
    have hB2DK1 : (G.B v₂ * Matrix.diagonal (fun k => (G.DK v₁ k : ℂ))) a.1 b.1 =
        (d₁ : ℂ) * (B2J * SJ) a b := by
      rw [Matrix.mul_diagonal, hB2J_eq a b, hDK1_sig b.1 b.2]
      simp only [SJ, Matrix.mul_diagonal]; push_cast; ring
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at hAnti
    rw [hBE0, hAB0, hA1B2, hB2A1, hB2DK1] at hAnti
    have hFull : (A1J * B2J - B2J * A1J + (d₁ : ℂ) • (B2J * SJ)) a b = 0 := by
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination hAnti
    -- Substitute `A1J = A1odd + (d₁ / 2) • SJ` and `B2J = DB2J + r • HJ` and cancel `SJ * HJ + HJ * SJ = 0`!
    have hCancel : ((A1odd * DB2J - DB2J * A1odd) + (r : ℂ) • (A1odd * HJ - HJ * A1odd) +
        (d₁ : ℂ) • (DB2J * SJ)) a b =
        (A1J * B2J - B2J * A1J + (d₁ : ℂ) • (B2J * SJ)) a b := by
      have hA1J_eq : A1J = A1odd + ((d₁ / 2 : ℝ) : ℂ) • SJ := by simp [A1odd]
      have hSDB : SJ * DB2J = DB2J * SJ := by
        ext x y; simp only [SJ, DB2J, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]; ring
      have hSH : ((d₁ / 2 : ℝ) : ℂ) • (SJ * ((r : ℂ) • HJ)) - ((r : ℂ) • HJ) * (((d₁ / 2 : ℝ) : ℂ) • SJ) +
          (d₁ : ℂ) • (((r : ℂ) • HJ) * SJ) = 0 := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          hBipJ, Matrix.neg_mul]
        ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
          Matrix.zero_apply, smul_eq_mul]; push_cast; ring
      have hMat : A1J * B2J - B2J * A1J + (d₁ : ℂ) • (B2J * SJ) =
          (A1odd * DB2J - DB2J * A1odd) + (r : ℂ) • (A1odd * HJ - HJ * A1odd) +
          (d₁ : ℂ) • (DB2J * SJ) := by
        rw [hA1J_eq]; dsimp only [B2J]
        have hE : (A1odd + ((d₁ / 2 : ℝ) : ℂ) • SJ) * (DB2J + (r : ℂ) • HJ) -
            (DB2J + (r : ℂ) • HJ) * (A1odd + ((d₁ / 2 : ℝ) : ℂ) • SJ) +
            (d₁ : ℂ) • ((DB2J + (r : ℂ) • HJ) * SJ) =
            (A1odd * DB2J - DB2J * A1odd) + (r : ℂ) • (A1odd * HJ - HJ * A1odd) +
            (d₁ : ℂ) • (DB2J * SJ) +
            (((d₁ / 2 : ℝ) : ℂ) • (SJ * DB2J - DB2J * SJ)) +
            (((d₁ / 2 : ℝ) : ℂ) • (SJ * ((r : ℂ) • HJ)) - ((r : ℂ) • HJ) * (((d₁ / 2 : ℝ) : ℂ) • SJ) +
              (d₁ : ℂ) • (((r : ℂ) • HJ) * SJ)) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
            smul_sub]
          ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hE, hSDB, sub_self, smul_zero, add_zero, hSH, add_zero]
      rw [hMat]
    rw [hCancel, hFull]; rfl
  -- Split `hAntiJ` into `sig`-odd (`[A1odd, DB2J] = 0`) and `sig`-even (`r [A1odd, HJ] + d₁ DB2J SJ = 0`)!
  have hCommDB2 : A1odd * DB2J = DB2J * A1odd := by
    apply sub_eq_zero.mp; ext a b
    by_cases hsig_eq : sig a.1 = sig b.1
    · simp only [Matrix.sub_apply, DB2J, Matrix.mul_diagonal, Matrix.diagonal_mul,
        hA1odd_odd a b hsig_eq, zero_mul, mul_zero, sub_self, Matrix.zero_apply]
    · have h0 := congrFun (congrFun hAntiJ a) b
      have hsig_neg : sig a.1 + sig b.1 = 0 := by
        have h1 := hsig2 a.1; have h2 := hsig2 b.1
        have hF : (sig a.1 - sig b.1) * (sig a.1 + sig b.1) = 0 := by linarith
        exact (mul_eq_zero.mp hF).resolve_left (sub_ne_zero.mpr hsig_eq)
      have hab : a ≠ b := fun h => hsig_eq (by rw [h])
      have hA1H_0 : (A1odd * HJ) a b = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hax : sig a.1 = sig x.1
        · rw [hA1odd_odd a x hax, zero_mul]
        · have hxb : sig x.1 = sig b.1 := by
            have h1 := hsig2 a.1; have h2 := hsig2 x.1
            have hF : (sig a.1 - sig x.1) * (sig a.1 + sig x.1) = 0 := by linarith
            have hNeg := (mul_eq_zero.mp hF).resolve_left (sub_ne_zero.mpr hax)
            linarith
          rw [hHJ_odd x b hxb, mul_zero]
      have hHA1_0 : (HJ * A1odd) a b = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hax : sig a.1 = sig x.1
        · rw [hHJ_odd a x hax, zero_mul]
        · have hxb : sig x.1 = sig b.1 := by
            have h1 := hsig2 a.1; have h2 := hsig2 x.1
            have hF : (sig a.1 - sig x.1) * (sig a.1 + sig x.1) = 0 := by linarith
            have hNeg := (mul_eq_zero.mp hF).resolve_left (sub_ne_zero.mpr hax)
            linarith
          rw [hA1odd_odd x b hxb, mul_zero]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hA1H_0, hHA1_0,
        sub_self, mul_zero, add_zero, DB2J, SJ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        hab, ite_false, Matrix.zero_apply] at h0 ⊢
      exact h0
  have hCommHJ_raw : A1odd * HJ - HJ * A1odd = (-((d₁ / r : ℝ) : ℂ)) • (DB2J * SJ) := by
    have h1 : (r : ℂ) • (A1odd * HJ - HJ * A1odd) = -(d₁ : ℂ) • (DB2J * SJ) := by
      rw [hCommDB2, sub_self, zero_add] at hAntiJ
      have := eq_neg_of_add_eq_zero_left hAntiJ
      simpa [neg_smul] using this
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    ext a b
    have h2 := congrFun (congrFun h1 a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at h2 ⊢
    push_cast; field_simp [hrc]; linear_combination h2
  -- Take `(a, a)` of `hCommHJ_raw`: LHS is purely imaginary (`Re = 0`), so `Re(DB v₂ a) = 0`!
  let y₂ : J → ℝ := fun a => (G.DB v₂ a.1).im
  have hDB2_imag : ∀ a : J, G.DB v₂ a.1 = Complex.I * (y₂ a : ℂ) := by
    intro a
    have h2 := congrFun (congrFun hCommHJ_raw a) a
    have hRe0 : ((A1odd * HJ) a a - (HJ * A1odd) a a).re = 0 := by
      have hSym : star ((A1odd * HJ) a a) = (HJ * A1odd) a a := by
        have hM : (A1odd * HJ)ᴴ = HJ * A1odd := by
          rw [Matrix.conjTranspose_mul, hHJ_herm.eq, hA1odd_herm.eq]
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM a) a
      have hReEq : ((HJ * A1odd) a a).re = ((A1odd * HJ) a a).re := by
        rw [← hSym, Complex.star_def, Complex.conj_re]
      simp [Complex.sub_re, hReEq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, DB2J, SJ, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, ite_true, smul_eq_mul] at h2
    have hRe := congrArg Complex.re h2
    rw [hRe0] at hRe
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, zero_mul, mul_zero, sub_zero] at hRe
    have hSig_ne : sig a.1 ≠ 0 := fun h0 => by have := hsig2 a.1; rw [h0] at this; norm_num at this
    have hProd : (-(d₁ / r) * sig a.1) * (G.DB v₂ a.1).re = 0 := by linarith
    have hReDB : (G.DB v₂ a.1).re = 0 :=
      (mul_eq_zero.mp hProd).resolve_left (mul_ne_zero (neg_ne_zero.mpr (div_pos hd₁_pos hr).ne') hSig_ne)
    apply Complex.ext
    · simp [hReDB]
    · simp [y₂]
  have hDB2J_eq : DB2J = Complex.I • Matrix.diagonal (fun a => (y₂ a : ℂ)) := by
    ext a b; simp only [DB2J, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : a = b
    · subst h; simp [hDB2_imag a]
    · simp [h]
  have hCommY : A1odd * Matrix.diagonal (fun a => (y₂ a : ℂ)) =
      Matrix.diagonal (fun a => (y₂ a : ℂ)) * A1odd := by
    rw [hDB2J_eq, Matrix.mul_smul, Matrix.smul_mul] at hCommDB2
    ext a b
    have h := congrFun (congrFun hCommDB2 a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    exact mul_left_cancel₀ Complex.I_ne_zero h
  have hCommH : A1odd * HJ - HJ * A1odd =
      (-Complex.I * ((d₁ / r : ℝ) : ℂ)) •
        (Matrix.diagonal (fun a => (y₂ a : ℂ)) * Matrix.diagonal (fun a => (sig a.1 : ℂ))) := by
    rw [hCommHJ_raw, hDB2J_eq, Matrix.smul_mul, smul_smul]; congr 1; ring
  -- Finally verify `B3_odd = (-i d₁ r / 2) • (SJ * HJ) + A1odd * Y` equals `G.b v₃ • HJ`, hence commutes with `HJ`!
  have hB3_eq : (-Complex.I * ((d₁ * r / 2 : ℝ) : ℂ)) • (SJ * HJ) +
      A1odd * Matrix.diagonal (fun a => (y₂ a : ℂ)) = G.b v₃ • HJ := by
    ext a b
    by_cases hsig_eq : sig a.1 = sig b.1
    · simp only [Matrix.add_apply, Matrix.smul_apply, SJ, Matrix.diagonal_mul, Matrix.mul_diagonal,
        smul_eq_mul, hHJ_odd a b hsig_eq, hA1odd_odd a b hsig_eq, mul_zero, zero_mul, add_zero]
    · have hab : a ≠ b := fun h => hsig_eq (by rw [h])
      have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      have hP := congrFun (congrFun (G.hProd01 v₁ v₂ v₃ hONB) a.1) b.1
      rw [hB1_diag] at hP
      have hBE0 : (Matrix.diagonal (G.DB v₁) * G.E v₂) a.1 b.1 = 0 := by
        rw [Matrix.diagonal_mul, hDB1_zero a.1 a.2, zero_mul]
      have hA1B2 : (G.A v₁ * G.B v₂) a.1 b.1 =
          ((d₁ * r / 2 : ℝ) : ℂ) * (SJ * HJ) a b + Complex.I * (A1odd * Matrix.diagonal (fun x => (y₂ x : ℂ))) a b := by
        rw [Matrix.mul_apply]
        have hS : ∑ x : M, G.A v₁ a.1 x * G.B v₂ x b.1 =
            ∑ x ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), G.A v₁ a.1 x * G.B v₂ x b.1 := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro x _ hx
          have hxc : compOf H G.hH_herm x ≠ c := by simpa using hx
          have hxb : x ≠ b.1 := fun h => hxc (h ▸ b.2)
          have hB0 : G.B v₂ x b.1 = 0 := by
            rw [G.hB v₂]; simp [hxb, H_eq_zero_across_comp H G.hH_herm (b.2.symm ▸ hxc)]
          rw [hB0, mul_zero]
        rw [hS, Finset.sum_subtype (p := fun y => compOf H G.hH_herm y = c)
          (Finset.univ.filter (fun y => compOf H G.hH_herm y = c)) (fun _ => by simp)]
        have hT : ∀ x : J, G.A v₁ a.1 x.1 * G.B v₂ x.1 b.1 =
            (if x = a then ((d₁ * r / 2 : ℝ) : ℂ) * (SJ * HJ) a b else 0) +
            (if x = b then Complex.I * (A1odd * Matrix.diagonal (fun y => (y₂ y : ℂ))) a b else 0) := by
          intro x
          rw [G.hB v₂, hb2]
          simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
          by_cases hxb : x = b
          · subst hxb
            have hxa : x ≠ a := hab.symm
            simp only [ite_true, hxa, ite_false, zero_add, G.hH_diag x.1, mul_zero, add_zero,
              hDB2_imag x, Matrix.mul_diagonal]
            have hAeq : A1odd a x = G.A v₁ a.1 x.1 := by simp [A1odd, A1J, SJ, hab]
            rw [hAeq]; ring
          · have hxb' : x.1 ≠ b.1 := fun h => hxb (Subtype.ext h)
            simp only [hxb, hxb', ite_false, zero_add, add_zero]
            by_cases hH0 : H x.1 b.1 = 0
            · by_cases hxa : x = a
              · subst hxa; simp [SJ, HJ, Matrix.diagonal_mul, hH0]
              · simp [hxa, hH0]
            · have hFlip := hsig_flip x.1 b.1 x.2 b.2 hxb' hH0
              have hsig_neg : sig a.1 + sig b.1 = 0 := by
                have h1 := hsig2 a.1; have h2 := hsig2 b.1
                have hF : (sig a.1 - sig b.1) * (sig a.1 + sig b.1) = 0 := by linarith
                exact (mul_eq_zero.mp hF).resolve_left (sub_ne_zero.mpr hsig_eq)
              have hSigax : sig a.1 = sig x.1 := by linarith
              rw [hA1_even a.1 x.1 a.2 x.2 hSigax]
              by_cases hxa : x = a
              · subst hxa; simp only [ite_true, SJ, HJ, Matrix.diagonal_mul]; push_cast; ring
              · have hax' : a.1 ≠ x.1 := fun h => hxa (Subtype.ext h.symm)
                simp [hxa, hax']
        rw [Finset.sum_congr rfl (fun x _ => hT x), Finset.sum_add_distrib]
        have hSa : ∑ x : J, (if x = a then ((d₁ * r / 2 : ℝ) : ℂ) * (SJ * HJ) a b else 0) =
            ((d₁ * r / 2 : ℝ) : ℂ) * (SJ * HJ) a b := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hx; simp [hx]
          · intro h0; exact (h0 (Finset.mem_univ a)).elim
        have hSb : ∑ x : J, (if x = b then Complex.I * (A1odd * Matrix.diagonal (fun y => (y₂ y : ℂ))) a b else 0) =
            Complex.I * (A1odd * Matrix.diagonal (fun y => (y₂ y : ℂ))) a b := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro x _ hx; simp [hx]
          · intro h0; exact (h0 (Finset.mem_univ b)).elim
        rw [hSa, hSb]
      have hB3ab : G.B v₃ a.1 b.1 = G.b v₃ * HJ a b := by
        rw [G.hB v₃]; simp [hab', HJ]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hP ⊢
      rw [hBE0, add_zero, hA1B2, hB3ab] at hP
      have hMulI := congrArg (fun z => -Complex.I * z) hP
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast at hMulI ⊢
      linear_combination hMulI + ((A1odd * Matrix.diagonal (fun x : J => (y₂ x : ℂ))) a b - G.b v₃ * HJ a b) * hI2
  have hB3_comm :
      let Smat := Matrix.diagonal (fun a : J => (sig a.1 : ℂ))
      let Y := Matrix.diagonal (fun a : J => (y₂ a : ℂ))
      let B3_odd := (-Complex.I * ((d₁ * r / 2 : ℝ) : ℂ)) • (Smat * HJ) + A1odd * Y
      B3_odd * HJ - HJ * B3_odd = 0 := by
    dsimp only; change ((-Complex.I * ((d₁ * r / 2 : ℝ) : ℂ)) • (SJ * HJ) +
      A1odd * Matrix.diagonal (fun a : J => (y₂ a : ℂ))) * HJ -
      HJ * ((-Complex.I * ((d₁ * r / 2 : ℝ) : ℂ)) • (SJ * HJ) +
      A1odd * Matrix.diagonal (fun a : J => (y₂ a : ℂ))) = 0
    rw [hB3_eq, Matrix.smul_mul, Matrix.mul_smul, sub_self]
  have hHJ0 : HJ = 0 :=
    theorem_R2_3a_kill_Splus_rank1 HJ A1odd hHJ_herm (fun a => sig a.1) y₂
      (fun a => hsig2 a.1) d₁ r hd₁_pos hr hBipJ hCommY hCommH hB3_comm
  exact hHij₀ (congrFun (congrFun hHJ0 ⟨i₀, hi₀_c⟩) ⟨j₀, hj₀_c⟩)

/-- **Case 2 (`rank_ℝ(b|_P) = 1`) Universal `S_+^{(1)}` Kill + `DB v₁` Constantness on Every Non-Isolated Component:**
For ANY `F : R3BlockFamily M H (-1)`, `IsOrientedONB v₁ v₂ v₃`, `F.cK v₁ = F.cK v₂ = 0`, `F.b v₁ = 0`,
`F.b v₂ ≠ 0`, on EVERY non-isolated component `c` of `H`:
`∀ i ∈ c, F.DK v₁ i = 0` AND `∃ z₁ : ℂ, ∀ i ∈ c, F.DB v₁ i = z₁`! -/
theorem r3_rank1_comp_DK1_zero_DB1_const
    {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0)
    (hb1 : F.b v₁ = 0) (hb2 : F.b v₂ ≠ 0)
    (c : GraphComp H F.hH_herm) (i₀ j₀ : M)
    (hi₀_c : compOf H F.hH_herm i₀ = c) (hj₀_c : compOf H F.hH_herm j₀ = c)
    (hHij₀ : H i₀ j₀ ≠ 0) :
    (∀ i, compOf H F.hH_herm i = c → F.DK v₁ i = 0) ∧
    (∃ z₁ : ℂ, ∀ i, compOf H F.hH_herm i = c → F.DB v₁ i = z₁) := by
  -- Phase-rotate `B` so `G.b v₂ = r > 0`!
  let r : ℝ := ‖F.b v₂‖
  have hr : 0 < r := norm_pos_iff.mpr hb2
  let uPhase : ℂ := star (F.b v₂) / (r : ℂ)
  have huPhase : uPhase * star uPhase = 1 := by
    dsimp only [uPhase]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hN : star (F.b v₂) * F.b v₂ = ((r ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [star_div₀, star_star, (by simp : star (r : ℂ) = (r : ℂ)), div_mul_div_comm, hN]
    push_cast; field_simp [hrc]
  have huPhase_ne : uPhase ≠ 0 := fun h0 => by rw [h0, zero_mul] at huPhase; exact zero_ne_one huPhase
  let G := phaseRotateB F uPhase huPhase
  have hGc1 : G.cK v₁ = 0 := hc1
  have hGc2 : G.cK v₂ = 0 := hc2
  have hGb1 : G.b v₁ = 0 := by change uPhase * F.b v₁ = 0; rw [hb1, mul_zero]
  have hGb2 : G.b v₂ = (r : ℂ) := by
    change uPhase * F.b v₂ = (r : ℂ); dsimp only [uPhase]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hN : star (F.b v₂) * F.b v₂ = ((r ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [div_mul_eq_mul_div, hN]; push_cast; field_simp [hrc]
  -- Step 1: By `lemma_R2_2_crossing_edge_kill`, `G.DK v₁ i = 0` is constant-truth on `c`!
  have hZeroBool : ∀ a b, a ≠ b → H a b ≠ 0 → (G.DK v₁ a = 0 ↔ G.DK v₁ b = 0) := by
    intro a b _ hHab
    constructor
    · intro ha; by_contra hb
      have hHba : H b a ≠ 0 := by
        intro h0; apply hHab
        have hSym : H a b = star (H b a) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun F.hH_herm.eq a) b).symm
        rw [hSym, h0, star_zero]
      exact hHba (G.lemma_R2_2_crossing_edge_kill v₁ v₂ v₃ hONB hGc1 hGc2 r hr hGb1 hGb2 b a hb ha)
    · intro hb; by_contra ha
      exact hHab (G.lemma_R2_2_crossing_edge_kill v₁ v₂ v₃ hONB hGc1 hGc2 r hr hGb1 hGb2 a b ha hb)
  have hConstInd : ∀ i, compOf H F.hH_herm i = c → (G.DK v₁ i = 0 ↔ G.DK v₁ i₀ = 0) := by
    intro i hi
    have hEq := const_on_comp_of_edge_eq F.hH_herm (fun k => decide (G.DK v₁ k = 0))
      (fun a b hab hHab => by
        simp only [decide_eq_decide]; exact hZeroBool a b hab hHab)
      (hi.trans hi₀_c.symm)
    simpa [decide_eq_decide] using hEq
  have hDK1_c : ∀ i, compOf H F.hH_herm i = c → G.DK v₁ i = 0 := by
    by_cases h0 : G.DK v₁ i₀ = 0
    · intro i hi; exact (hConstInd i hi).mpr h0
    · exfalso
      exact r3_rank1_Splus_trace_kill G v₁ v₂ v₃ hONB hGc1 hGc2 r hr hGb1 hGb2 c i₀ j₀
        hi₀_c hj₀_c hHij₀ (fun i hi hzi => h0 ((hConstInd i hi).mp hzi))
  -- Step 2: `Im(G.DB v₁)` is constant (`= c₁`) on `c` by `lemma_R2_3b_im_D1_const_on_edge`!
  let imfn : M → ℝ := fun k => if compOf H F.hH_herm k = c then (G.DB v₁ k).im else 0
  have hIm_edge : ∀ a b, a ≠ b → H a b ≠ 0 → imfn a = imfn b := by
    intro a b hab hHab
    by_cases ha : compOf H F.hH_herm a = c
    · have hb : compOf H F.hH_herm b = c :=
        ha.symm.trans ((compOf_eq_iff H F.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)) |>.symm
      dsimp only [imfn]; rw [if_pos ha, if_pos hb]
      exact G.lemma_R2_3b_im_D1_const_on_edge v₁ v₂ hGc1 hGc2 r hr hGb1 hGb2 a b hab hHab
        (hDK1_c a ha) (hDK1_c b hb)
    · have hb : compOf H F.hH_herm b ≠ c := fun hb => ha <|
        ((compOf_eq_iff H F.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)).trans hb
      dsimp only [imfn]; rw [if_neg ha, if_neg hb]
  let c₁ : ℝ := (G.DB v₁ i₀).im
  have hIm_const : ∀ i, compOf H F.hH_herm i = c → (G.DB v₁ i).im = c₁ := by
    intro i hi
    have hEq := const_on_comp_of_edge_eq F.hH_herm imfn hIm_edge (hi.trans hi₀_c.symm)
    dsimp only [imfn] at hEq; rw [if_pos hi, if_pos hi₀_c] at hEq; exact hEq
  -- Step 3: `Re(G.DB v₁)` is constant on `c` by `theorem_13B_complex_frobenius_kill`!
  have hA1_eig : ∀ i k, G.DK v₁ i = 0 → (G.DK v₁ k ≠ 0 ∨ G.DB v₁ k ≠ G.DB v₁ i) → G.A v₁ i k = 0 := by
    intro i k hi hk
    have hB1_diag : G.B v₁ = Matrix.diagonal (G.DB v₁) := by rw [G.hB v₁, hGb1, zero_smul, add_zero]
    have hE1_eq : G.E v₁ = Matrix.diagonal (fun x => (G.DK v₁ x : ℂ)) - G.A v₁ := by
      rw [G.eq_E_of_equatorial v₁, hGc1, Complex.ofReal_zero, zero_smul, add_zero]
    rcases hk with hkD | hkB
    · have hik : i ≠ k := fun h => hkD (h ▸ hi)
      have hDiff := congrFun (congrFun (G.eq_diff_of_equatorial v₁) i) k
      rw [hE1_eq, hB1_diag, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub] at hDiff
      have hB1_comm : ((Matrix.diagonal (G.DB v₁))ᴴ * Matrix.diagonal (G.DB v₁) -
          Matrix.diagonal (G.DB v₁) * (Matrix.diagonal (G.DB v₁))ᴴ) i k = 0 := by
        have hH : (Matrix.diagonal (G.DB v₁))ᴴ = Matrix.diagonal (fun x => star (G.DB v₁ x)) := by
          ext a b; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases h : b = a
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [hH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        simp [hik]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, hik, ite_false,
        hi, Complex.ofReal_zero, zero_mul, Matrix.zero_apply] at hDiff hB1_comm
      have hEq : (G.DK v₁ k : ℂ) * G.A v₁ i k = 0 := by linear_combination -hDiff + hB1_comm
      exact (mul_eq_zero.mp hEq).resolve_left (Complex.ofReal_ne_zero.mpr hkD)
    · by_cases hkD : G.DK v₁ k = 0
      · have h01 := congrFun (congrFun (G.hSq01 v₁) i) k
        rw [hB1_diag, hE1_eq, Matrix.mul_sub] at h01
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
          Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply] at h01
        have hEq : (G.DB v₁ k - G.DB v₁ i) * G.A v₁ i k = 0 := by
          by_cases hik : i = k
          · subst hik; exact (hkB rfl).elim
          · simp only [hik, ite_false] at h01; linear_combination h01
        exact (mul_eq_zero.mp hEq).resolve_left (sub_ne_zero.mpr hkB)
      · have hik : i ≠ k := fun h => hkD (h ▸ hi)
        have hDiff := congrFun (congrFun (G.eq_diff_of_equatorial v₁) i) k
        rw [hE1_eq, hB1_diag, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub] at hDiff
        have hB1_comm : ((Matrix.diagonal (G.DB v₁))ᴴ * Matrix.diagonal (G.DB v₁) -
            Matrix.diagonal (G.DB v₁) * (Matrix.diagonal (G.DB v₁))ᴴ) i k = 0 := by
          have hH : (Matrix.diagonal (G.DB v₁))ᴴ = Matrix.diagonal (fun x => star (G.DB v₁ x)) := by
            ext a b; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
            by_cases h : b = a
            · subst h; simp
            · simp [h, Ne.symm h]
          rw [hH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; simp [hik]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, hik, ite_false,
          hi, Complex.ofReal_zero, zero_mul, Matrix.zero_apply] at hDiff hB1_comm
        have hEq : (G.DK v₁ k : ℂ) * G.A v₁ i k = 0 := by linear_combination -hDiff + hB1_comm
        exact (mul_eq_zero.mp hEq).resolve_left (Complex.ofReal_ne_zero.mpr hkD)
  let refn : M → ℝ := fun k => if compOf H F.hH_herm k = c then (G.DB v₁ k).re else 0
  have hRe_edge : ∀ a b, a ≠ b → H a b ≠ 0 → refn a = refn b := by
    intro a b hab hHab
    by_cases ha : compOf H F.hH_herm a = c
    · have hb : compOf H F.hH_herm b = c :=
        ha.symm.trans ((compOf_eq_iff H F.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)) |>.symm
      dsimp only [refn]; rw [if_pos ha, if_pos hb]
      by_contra hne
      let lamα := (G.DB v₁ a).re
      let lamβ := (G.DB v₁ b).re
      let Jα := Finset.univ.filter (fun x : M => G.DK v₁ x = 0 ∧ G.DB v₁ x = (lamα : ℂ) + Complex.I * (c₁ : ℂ))
      let Jβ := Finset.univ.filter (fun x : M => G.DK v₁ x = 0 ∧ G.DB v₁ x = (lamβ : ℂ) + Complex.I * (c₁ : ℂ))
      have haJ : a ∈ Jα := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hDK1_c a ha, by
        apply Complex.ext <;> simp [lamα, hIm_const a ha]⟩
      have hbJ : b ∈ Jβ := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hDK1_c b hb, by
        apply Complex.ext <;> simp [lamβ, hIm_const b hb]⟩
      have hKill := G.theorem_13B_complex_frobenius_kill v₁ v₂ v₃ hONB hGc1 hGc2 r hr hGb1 hGb2
        Jα Jβ lamα lamβ c₁ hne
        (fun i hi => (Finset.mem_filter.mp hi).2.1)
        (fun j hj => (Finset.mem_filter.mp hj).2.1)
        (fun i hi => (Finset.mem_filter.mp hi).2.2)
        (fun j hj => (Finset.mem_filter.mp hj).2.2)
        (fun i hi k hk => by
          have hi' := (Finset.mem_filter.mp hi).2
          have hk' : ¬ (G.DK v₁ k = 0 ∧ G.DB v₁ k = G.DB v₁ i) := fun h =>
            hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h.1, h.2.trans hi'.2⟩)
          exact hA1_eig i k hi'.1 (by tauto))
        (fun j hj k hk => by
          have hj' := (Finset.mem_filter.mp hj).2
          have hk' : ¬ (G.DK v₁ k = 0 ∧ G.DB v₁ k = G.DB v₁ j) := fun h =>
            hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h.1, h.2.trans hj'.2⟩)
          have hjk := hA1_eig j k hj'.1 (by tauto)
          have hSym : G.A v₁ k j = star (G.A v₁ j k) := by
            simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (G.A_herm v₁).eq k) j).symm
          rw [hSym, hjk, star_zero])
      exact hHab (hKill a haJ b hbJ)
    · have hb : compOf H F.hH_herm b ≠ c := fun hb => ha <|
        ((compOf_eq_iff H F.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)).trans hb
      dsimp only [refn]; rw [if_neg ha, if_neg hb]
  refine ⟨hDK1_c, uPhase⁻¹ * G.DB v₁ i₀, fun i hi => ?_⟩
  have hReEq := const_on_comp_of_edge_eq F.hH_herm refn hRe_edge (hi.trans hi₀_c.symm)
  dsimp only [refn] at hReEq; rw [if_pos hi, if_pos hi₀_c] at hReEq
  have hGEq : G.DB v₁ i = G.DB v₁ i₀ := Complex.ext hReEq (hIm_const i hi)
  have hMul : uPhase * F.DB v₁ i = G.DB v₁ i₀ := hGEq
  calc F.DB v₁ i = uPhase⁻¹ * (uPhase * F.DB v₁ i) := by rw [← mul_assoc, inv_mul_cancel₀ huPhase_ne, one_mul]
    _ = uPhase⁻¹ * G.DB v₁ i₀ := by rw [hMul]

/-- Helper: **Exact 8-Line `K₃ + B₃` Edge-Flip Kill in Case 2 (`b v₁ = 0, b v₂ = r > 0`):**
On ANY non-isolated component `c` (where `G.DK v₁|_c = 0` and `G.DB v₁|_c = z₁`),
on EVERY edge `(a, b)` in `c` (`a ≠ b, H a b ≠ 0`): **`G.DK v₂ a + G.DK v₂ b = 0`**! -/
private lemma r3_rank1_DK2_edge_flip
    {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (G : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : G.cK v₁ = 0) (hc2 : G.cK v₂ = 0)
    (r : ℝ) (hr : 0 < r) (hb1 : G.b v₁ = 0) (hb2 : G.b v₂ = (r : ℂ))
    (c : GraphComp H G.hH_herm) (z₁ : ℂ)
    (hDK1_c : ∀ i, compOf H G.hH_herm i = c → G.DK v₁ i = 0)
    (hDB1_c : ∀ i, compOf H G.hH_herm i = c → G.DB v₁ i = z₁)
    (hSq01_herm : ∀ a b,
      (2 * Complex.I * (((G.DB v₂ b).im - (G.DB v₂ a).im : ℝ) : ℂ)) * G.A v₂ a b +
      (((G.DK v₂ a + G.DK v₂ b : ℝ) : ℂ)) *
        ((if a = b then ((G.DB v₂ a).re : ℂ) else 0) + (r : ℂ) * H a b) = 0)
    (a b : M) (ha : compOf H G.hH_herm a = c) (hb : compOf H G.hH_herm b = c)
    (hab : a ≠ b) (hHab : H a b ≠ 0) :
    G.DK v₂ a + G.DK v₂ b = 0 := by
  by_contra hne
  have hB1_diag : G.B v₁ = Matrix.diagonal (G.DB v₁) := by rw [G.hB v₁, hb1, zero_smul, add_zero]
  have hE1_eq : G.E v₁ = Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) - G.A v₁ := by
    rw [G.eq_E_of_equatorial v₁, hc1, Complex.ofReal_zero, zero_smul, add_zero]
  have hE2_eq : G.E v₂ = Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) - G.A v₂ := by
    rw [G.eq_E_of_equatorial v₂, hc2, Complex.ofReal_zero, zero_smul, add_zero]
  obtain ⟨η, hη2, _, hd2, hA1ab, hA2ab⟩ :=
    G.lemma_R2_1_plane_cor v₁ v₂ hc1 hc2 r hr hb1 hb2 a b hab hHab (Or.inr hne)
  -- Step 1: `z₁.re = 0` from `[A₁, B₂] + z₁ DK₂ = 0` at diagonal, and `z₁.im = 0` from `B₃ a b + star (B₃ b a)`!
  have hz1_re : z₁.re = 0 := by
    have hDne : G.DK v₂ a ≠ 0 ∨ G.DK v₂ b ≠ 0 := by
      by_contra h; push_neg at h; exact hne (by linarith)
    have hAt : ∀ i, compOf H G.hH_herm i = c → G.DK v₂ i ≠ 0 → z₁.re = 0 := by
      intro i hi hDi
      have hAnti := congrFun (congrFun (G.hAnti01 v₁ v₂ v₃ hONB) i) i
      rw [hB1_diag, hE1_eq, hE2_eq, Matrix.mul_sub, Matrix.mul_sub] at hAnti
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ite_true, hDK1_c i hi,
        hDB1_c i hi, Complex.ofReal_zero, mul_zero, zero_sub, Matrix.zero_apply] at hAnti
      have hAB_comm : (G.A v₁ * G.B v₂) i i - (G.B v₂ * G.A v₁) i i =
          (r : ℂ) * ((G.A v₁ * H) i i - (H * G.A v₁) i i) := by
        have hL : (G.A v₁ * G.B v₂) i i = G.A v₁ i i * G.DB v₂ i + (r : ℂ) * (G.A v₁ * H) i i := by
          simp only [Matrix.mul_apply, G.hB v₂, hb2, Matrix.add_apply, Matrix.diagonal_apply,
            Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          rw [Finset.sum_eq_single i]
          · simp only [ite_true]
            have hS : ∑ x : M, G.A v₁ i x * ((r : ℂ) * H x i) = (r : ℂ) * ∑ x : M, G.A v₁ i x * H x i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hS]
          · intro x _ hxi; simp [hxi]
          · intro h0; exact (h0 (Finset.mem_univ i)).elim
        have hR : (G.B v₂ * G.A v₁) i i = G.DB v₂ i * G.A v₁ i i + (r : ℂ) * (H * G.A v₁) i i := by
          simp only [Matrix.mul_apply, G.hB v₂, hb2, Matrix.add_apply, Matrix.diagonal_apply,
            Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
          rw [Finset.sum_eq_single i]
          · simp only [ite_true]
            have hS : ∑ x : M, ((r : ℂ) * H i x) * G.A v₁ x i = (r : ℂ) * ∑ x : M, H i x * G.A v₁ x i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hS]
          · intro x _ hxi; simp [Ne.symm hxi]
          · intro h0; exact (h0 (Finset.mem_univ i)).elim
        rw [hL, hR]; ring
      have hEq : (r : ℂ) * ((G.A v₁ * H) i i - (H * G.A v₁) i i) + z₁ * (G.DK v₂ i : ℂ) = 0 := by
        linear_combination hAnti - hAB_comm
      have hReComm : ((G.A v₁ * H) i i - (H * G.A v₁) i i).re = 0 := by
        have hSym : star ((G.A v₁ * H) i i) = (H * G.A v₁) i i := by
          have hM : (G.A v₁ * H)ᴴ = H * G.A v₁ := by
            rw [Matrix.conjTranspose_mul, G.hH_herm.eq, (G.A_herm v₁).eq]
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM i) i
        have hReEq : ((H * G.A v₁) i i).re = ((G.A v₁ * H) i i).re := by
          rw [← hSym, Complex.star_def, Complex.conj_re]
        simp [Complex.sub_re, hReEq]
      have hRe := congrArg Complex.re hEq
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hReComm, mul_zero, zero_mul, sub_zero, zero_add, Complex.zero_re] at hRe
      exact (mul_eq_zero.mp hRe).resolve_right hDi
    rcases hDne with hDa | hDb
    · exact hAt a ha hDa
    · exact hAt b hb hDb
  -- Step 2: `z₁.im = 0` (so `z₁ = 0`!) from `i (B₃ a b + star (B₃ b a))`!
  have hz1_zero : z₁ = 0 := by
    have hP1 := congrFun (congrFun (G.hProd01 v₁ v₂ v₃ hONB) a) b
    have hP2 := congrFun (congrFun (G.hProd01 v₁ v₂ v₃ hONB) b) a
    have hAnti := congrFun (congrFun (G.hAnti01 v₁ v₂ v₃ hONB) a) b
    rw [hB1_diag, hE1_eq, hE2_eq, Matrix.mul_sub, Matrix.mul_sub] at hAnti
    rw [hB1_diag, hE2_eq, Matrix.mul_sub] at hP1 hP2
    have hCommAB : (G.A v₁ * G.B v₂) a b = (G.B v₂ * G.A v₁) a b := by
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, hab, ite_false, hDB1_c a ha,
        hDB1_c b hb, hDK1_c b hb, Complex.ofReal_zero, mul_zero, zero_sub, Matrix.zero_apply] at hAnti
      linear_combination hAnti
    have hB3_1 : Complex.I * G.B v₃ a b = (G.B v₂ * G.A v₁) a b - z₁ * G.A v₂ a b := by
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul,
        Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, hab, ite_false, zero_sub,
        hDB1_c a ha] at hP1
      linear_combination -hP1 + hCommAB
    have hB3_2 : -Complex.I * star (G.B v₃ b a) = ((G.B v₂)ᴴ * G.A v₁) a b - star z₁ * G.A v₂ a b := by
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul,
        Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Ne.symm hab, ite_false, zero_sub,
        hDB1_c b hb] at hP2
      have hS := congrArg star hP2
      have hAB_H : star ((G.A v₁ * G.B v₂) b a) = ((G.B v₂)ᴴ * G.A v₁) a b := by
        have hM : (G.A v₁ * G.B v₂)ᴴ = (G.B v₂)ᴴ * G.A v₁ := by
          rw [Matrix.conjTranspose_mul, (G.A_herm v₁).eq]
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM a) b
      have hA2_H : star (G.A v₂ b a) = G.A v₂ a b := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (G.A_herm v₂).eq a) b
      simp only [star_add, star_neg, star_mul', Complex.star_def, Complex.conj_I, hAB_H, hA2_H] at hS ⊢
      linear_combination -hS
    have hSkew0 : (G.B v₂ * G.A v₁) a b - ((G.B v₂)ᴴ * G.A v₁) a b = 0 := by
      have hSkew : G.B v₂ - (G.B v₂)ᴴ = Matrix.diagonal (fun k => G.DB v₂ k - star (G.DB v₂ k)) := by
        rw [G.hB v₂, hb2, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, G.hH_herm.eq,
          Complex.star_def, Complex.conj_ofReal]
        ext x y; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases h : x = y
        · subst h; simp
        · simp [h, Ne.symm h]
      have hM : ((G.B v₂ - (G.B v₂)ᴴ) * G.A v₁) a b = 0 := by
        rw [hSkew, Matrix.diagonal_mul, hA1ab, mul_zero]
      simpa only [Matrix.sub_mul, Matrix.sub_apply] using hM
    have hB3_sum : G.B v₃ a b + star (G.B v₃ b a) = ((2 * (G.b v₃).re : ℝ) : ℂ) * H a b := by
      have h1 := congrFun (congrFun (G.hB v₃) a) b
      have h2 := congrFun (congrFun (G.hB v₃) b) a
      have hHs : star (H b a) = H a b := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun G.hH_herm.eq a) b
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, hab, Ne.symm hab,
        ite_false, zero_add, smul_eq_mul] at h1 h2
      rw [h1, h2, star_mul', hHs]
      have hRe : G.b v₃ + star (G.b v₃) = ((2 * (G.b v₃).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp; ring
      calc G.b v₃ * H a b + star (G.b v₃) * H a b = (G.b v₃ + star (G.b v₃)) * H a b := by ring
        _ = ((2 * (G.b v₃).re : ℝ) : ℂ) * H a b := by rw [hRe]
    have hComb : Complex.I * (G.B v₃ a b + star (G.B v₃ b a)) = -(z₁ - star z₁) * G.A v₂ a b := by
      linear_combination hB3_1 - hB3_2 + hSkew0
    have hz_diff : z₁ - star z₁ = 2 * Complex.I * (z₁.im : ℂ) := by
      apply Complex.ext <;> simp [hz1_re]; ring
    rw [hB3_sum, hz_diff, hA2ab] at hComb
    have hFac : (Complex.I * ((2 * (G.b v₃).re : ℝ) : ℂ) - ((2 * z₁.im * η * r : ℝ) : ℂ)) * H a b = 0 := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast at hComb ⊢
      linear_combination hComb - 2 * (z₁.im : ℂ) * (η : ℂ) * (r : ℂ) * H a b * hI2
    have hSc := (mul_eq_zero.mp hFac).resolve_right hHab
    have hRe := congrArg Complex.re hSc
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_sub, Complex.zero_re] at hRe
    have hη_ne : η ≠ 0 := fun h0 => by rw [h0] at hη2; norm_num at hη2
    have hz1_im : z₁.im = 0 := by
      have hP : (2 * η * r) * z₁.im = 0 := by linarith
      exact (mul_eq_zero.mp hP).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hη_ne) hr.ne')
    exact Complex.ext hz1_re hz1_im
  -- Step 3: On `S₀ := {k | DK v₁ k = 0 ∧ DB v₁ k = 0}`: `A₁` stays in `S₀`, `A₁² = I`, `[A₁, Y₂] = 0`,
  -- `[A₁, B₂] = 0`, `{A₁, DK₂} = 0`!
  have hA1_in_S0 : ∀ i k, G.DK v₁ i = 0 → G.DB v₁ i = 0 →
      (G.DK v₁ k ≠ 0 ∨ G.DB v₁ k ≠ 0) → G.A v₁ i k = 0 := by
    intro i k hiD hiB hk
    rcases hk with hkD | hkB
    · have hik : i ≠ k := fun h => hkD (h ▸ hiD)
      have hDiff := congrFun (congrFun (G.eq_diff_of_equatorial v₁) i) k
      rw [hE1_eq, hB1_diag, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub] at hDiff
      have hB1c : ((Matrix.diagonal (G.DB v₁))ᴴ * Matrix.diagonal (G.DB v₁) -
          Matrix.diagonal (G.DB v₁) * (Matrix.diagonal (G.DB v₁))ᴴ) i k = 0 := by
        have hH : (Matrix.diagonal (G.DB v₁))ᴴ = Matrix.diagonal (fun x => star (G.DB v₁ x)) := by
          ext u v; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases h : v = u
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [hH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; simp [hik]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, hik, ite_false,
        hiD, Complex.ofReal_zero, zero_mul, Matrix.zero_apply] at hDiff hB1c
      have hEq : (G.DK v₁ k : ℂ) * G.A v₁ i k = 0 := by linear_combination -hDiff + hB1c
      exact (mul_eq_zero.mp hEq).resolve_left (Complex.ofReal_ne_zero.mpr hkD)
    · by_cases hkD : G.DK v₁ k = 0
      · have h01 := congrFun (congrFun (G.hSq01 v₁) i) k
        rw [hB1_diag, hE1_eq, Matrix.mul_sub] at h01
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
          Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply] at h01
        have hik : i ≠ k := fun h => hkB (h ▸ hiB)
        simp only [hik, ite_false, hiB] at h01
        have hEq : G.DB v₁ k * G.A v₁ i k = 0 := by linear_combination h01
        exact (mul_eq_zero.mp hEq).resolve_left hkB
      · have hik : i ≠ k := fun h => hkD (h ▸ hiD)
        have hDiff := congrFun (congrFun (G.eq_diff_of_equatorial v₁) i) k
        rw [hE1_eq, hB1_diag, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub] at hDiff
        have hB1c : ((Matrix.diagonal (G.DB v₁))ᴴ * Matrix.diagonal (G.DB v₁) -
            Matrix.diagonal (G.DB v₁) * (Matrix.diagonal (G.DB v₁))ᴴ) i k = 0 := by
          have hH : (Matrix.diagonal (G.DB v₁))ᴴ = Matrix.diagonal (fun x => star (G.DB v₁ x)) := by
            ext u v; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
            by_cases h : v = u
            · subst h; simp
            · simp [h, Ne.symm h]
          rw [hH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; simp [hik]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, hik, ite_false,
          hiD, Complex.ofReal_zero, zero_mul, Matrix.zero_apply] at hDiff hB1c
        have hEq : (G.DK v₁ k : ℂ) * G.A v₁ i k = 0 := by linear_combination -hDiff + hB1c
        exact (mul_eq_zero.mp hEq).resolve_left (Complex.ofReal_ne_zero.mpr hkD)
  have hS0_commB2 : ∀ i j, G.DK v₁ i = 0 → G.DB v₁ i = 0 → G.DK v₁ j = 0 → G.DB v₁ j = 0 →
      (G.A v₁ * G.B v₂) i j = (G.B v₂ * G.A v₁) i j := by
    intro i j hiD hiB hjD hjB
    have hAnti := congrFun (congrFun (G.hAnti01 v₁ v₂ v₃ hONB) i) j
    rw [hB1_diag, hE1_eq, Matrix.mul_sub] at hAnti
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      hiB, hjB, hjD, Complex.ofReal_zero, zero_mul, mul_zero, zero_sub, add_zero,
      Matrix.zero_apply] at hAnti
    linear_combination hAnti
  have hA1_commY2 : ∀ i j, G.DK v₁ i = 0 → G.DB v₁ i = 0 → G.DK v₁ j = 0 → G.DB v₁ j = 0 →
      (G.DB v₂ i).im ≠ (G.DB v₂ j).im → G.A v₁ i j = 0 := by
    intro i j hiD hiB hjD hjB hYne
    have h1 := hS0_commB2 i j hiD hiB hjD hjB
    have h2 := congrArg star (hS0_commB2 j i hjD hjB hiD hiB)
    have hAB_H : star ((G.A v₁ * G.B v₂) j i) = ((G.B v₂)ᴴ * G.A v₁) i j := by
      have hM : (G.A v₁ * G.B v₂)ᴴ = (G.B v₂)ᴴ * G.A v₁ := by
        rw [Matrix.conjTranspose_mul, (G.A_herm v₁).eq]
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM i) j
    have hBA_H : star ((G.B v₂ * G.A v₁) j i) = (G.A v₁ * (G.B v₂)ᴴ) i j := by
      have hM : (G.B v₂ * G.A v₁)ᴴ = G.A v₁ * (G.B v₂)ᴴ := by
        rw [Matrix.conjTranspose_mul, (G.A_herm v₁).eq]
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM i) j
    rw [hAB_H, hBA_H] at h2
    have hSkew : G.B v₂ - (G.B v₂)ᴴ = Matrix.diagonal (fun k => (2 * Complex.I) * ((G.DB v₂ k).im : ℂ)) := by
      rw [G.hB v₂, hb2, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, G.hH_herm.eq,
        Complex.star_def, Complex.conj_ofReal]
      ext x y; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases h : x = y
      · subst h; simp only [ite_true]; apply Complex.ext <;> simp; ring
      · simp [h, Ne.symm h]
    have hComm : (G.A v₁ * (G.B v₂ - (G.B v₂)ᴴ) - (G.B v₂ - (G.B v₂)ᴴ) * G.A v₁) i j = 0 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
      linear_combination h1 + h2
    rw [hSkew] at hComm
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hComm
    have hFac : (2 * Complex.I) * (((G.DB v₂ j).im - (G.DB v₂ i).im : ℝ) : ℂ) * G.A v₁ i j = 0 := by
      push_cast; linear_combination hComm
    exact (mul_eq_zero.mp hFac).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hYne))))
  have hA1_antiDK2 : ∀ i j, G.DK v₁ i = 0 → G.DB v₁ i = 0 → G.DK v₁ j = 0 → G.DB v₁ j = 0 →
      (G.DK v₂ i + G.DK v₂ j) * G.A v₁ i j = 0 := by
    intro i j hiD hiB hjD hjB
    have hK_eq : ∀ u v, G.DK v₁ u = 0 → G.DB v₁ u = 0 → G.DK v₁ v = 0 → G.DB v₁ v = 0 →
        Complex.I * (G.A v₃ u v + G.E v₃ u v) =
          (G.A v₁ * G.A v₂ - G.A v₂ * G.A v₁) u v - G.A v₁ u v * (G.DK v₂ v : ℂ) := by
      intro u v huD huB hvD hvB
      have hP00 := congrFun (congrFun (G.hProd00 v₁ v₂ v₃ hONB) u) v
      have hP11 := congrFun (congrFun (G.hProd11 v₁ v₂ v₃ hONB) u) v
      have hA00 := congrFun (congrFun (G.hAnti00 v₁ v₂ v₃ hONB) u) v
      have hE1E2 : (G.E v₁ * G.E v₂) u v = (G.A v₁ * G.A v₂) u v - G.A v₁ u v * (G.DK v₂ v : ℂ) := by
        rw [hE1_eq, hE2_eq]
        have hExp : (Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) - G.A v₁) *
            (Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) - G.A v₂) =
            Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) * Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) -
            Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) * G.A v₂ -
            G.A v₁ * Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) + G.A v₁ * G.A v₂ := by noncomm_ring
        rw [hExp]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, huD,
          Complex.ofReal_zero, zero_mul, sub_zero]
        by_cases huv : u = v <;> simp [huv] <;> ring
      have hB0 : ((G.B v₁)ᴴ * G.B v₂) u v = 0 ∧ (G.B v₂ * (G.B v₁)ᴴ) u v = 0 := by
        rw [hB1_diag]
        have hH : (Matrix.diagonal (G.DB v₁))ᴴ = Matrix.diagonal (fun k => star (G.DB v₁ k)) := by
          ext x y; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases h : y = x
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [hH]
        exact ⟨by simp [Matrix.diagonal_mul, huB], by simp [Matrix.mul_diagonal, hvB]⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at hP00 hP11 hA00 ⊢
      linear_combination -hP00 - hP11 + hA00 + hE1E2 + hB0.1 - hB0.2
    have h1 := hK_eq i j hiD hiB hjD hjB
    have h2 := congrArg star (hK_eq j i hjD hjB hiD hiB)
    have hK_sym : star (G.A v₃ j i + G.E v₃ j i) = G.A v₃ i j + G.E v₃ i j := by
      rw [star_add]
      simpa [Matrix.conjTranspose_apply] using congrArg₂ (· + ·)
        (congrFun (congrFun (G.A_herm v₃).eq i) j) (congrFun (congrFun (G.E_herm v₃).eq i) j)
    have hC_sym : star ((G.A v₁ * G.A v₂ - G.A v₂ * G.A v₁) j i) = -(G.A v₁ * G.A v₂ - G.A v₂ * G.A v₁) i j := by
      have hM : (G.A v₁ * G.A v₂ - G.A v₂ * G.A v₁)ᴴ = -(G.A v₁ * G.A v₂ - G.A v₂ * G.A v₁) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          (G.A_herm v₁).eq, (G.A_herm v₂).eq]; abel
      simpa [Matrix.conjTranspose_apply, Matrix.neg_apply] using congrFun (congrFun hM i) j
    have hA_sym : star (G.A v₁ j i) = G.A v₁ i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (G.A_herm v₁).eq i) j
    simp only [star_mul', star_sub, hK_sym, hC_sym, hA_sym, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal] at h2
    linear_combination h1 + h2
  -- Step 4: Let `y := (G.DB v₂ a).im`, `y' := (G.DB v₂ b).im` (`y ≠ y'`!).
  -- Show `(A₁ H) u v = (H A₁) u v = s * H u v` (`s := i * b₃ / r`, `s^2 = 1`) for ALL `u, v ∈ S₀` with `Y₂ u = y, Y₂ v = y'`!
  let y : ℝ := (G.DB v₂ a).im
  let y' : ℝ := (G.DB v₂ b).im
  have hy_ne : y ≠ y' := by
    intro hEq
    have hη_ne : η ≠ 0 := fun h0 => by rw [h0] at hη2; norm_num at hη2
    have h0 : y - y' = 0 := sub_eq_zero.mpr hEq
    rw [show (G.DB v₂ a).im - (G.DB v₂ b).im = y - y' from rfl, h0] at hd2
    have hP : η * (G.DK v₂ a + G.DK v₂ b) = 0 := by linarith
    exact hne ((mul_eq_zero.mp hP).resolve_left hη_ne)
  let s : ℂ := Complex.I * G.b v₃ / (r : ℂ)
  have hA1H_eq : ∀ u v, G.DK v₁ u = 0 → G.DB v₁ u = 0 → G.DK v₁ v = 0 → G.DB v₁ v = 0 →
      (G.DB v₂ u).im = y → (G.DB v₂ v).im = y' →
      (G.A v₁ * H) u v = s * H u v ∧ (H * G.A v₁) u v = s * H u v := by
    intro u v huD huB hvD hvB huy hvy'
    have huv : u ≠ v := fun h => hy_ne (huy.symm.trans (h ▸ hvy'))
    have hA1uv : G.A v₁ u v = 0 := hA1_commY2 u v huD huB hvD hvB (by rw [huy, hvy']; exact hy_ne)
    have hP := congrFun (congrFun (G.hProd01 v₁ v₂ v₃ hONB) u) v
    rw [hB1_diag] at hP
    have hBE0 : (Matrix.diagonal (G.DB v₁) * G.E v₂) u v = 0 := by rw [Matrix.diagonal_mul, huB, zero_mul]
    have hA1B2 : (G.A v₁ * G.B v₂) u v = (r : ℂ) * (G.A v₁ * H) u v := by
      rw [G.hB v₂, hb2, Matrix.mul_add, Matrix.mul_smul]
      simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, hA1uv, zero_mul, zero_add]
    have hB2A1 : (G.B v₂ * G.A v₁) u v = (r : ℂ) * (H * G.A v₁) u v := by
      rw [G.hB v₂, hb2, Matrix.add_mul, Matrix.smul_mul]
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, hA1uv, mul_zero, zero_add]
    have hB3uv : G.B v₃ u v = G.b v₃ * H u v := by rw [G.hB v₃]; simp [huv]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hP
    rw [hBE0, add_zero, hA1B2, hB3uv] at hP
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have h1 : (G.A v₁ * H) u v = s * H u v := by
      dsimp only [s]; rw [div_mul_eq_mul_div, eq_div_iff hrc]; linear_combination hP
    have hComm := hS0_commB2 u v huD huB hvD hvB
    rw [hA1B2, hB2A1] at hComm
    have h2 : (H * G.A v₁) u v = (G.A v₁ * H) u v :=
      (mul_left_cancel₀ hrc hComm).symm
    exact ⟨h1, h2.trans h1⟩
  have hs_sq : s ^ 2 = 1 := by
    -- Compute `(A₁ * (A₁ * H)) a b = ((A₁ * A₁) * H) a b = H a b` on the one hand, and `s^2 * H a b` on the other!
    have haD := hDK1_c a ha; have haB := (hDB1_c a ha).trans hz1_zero
    have hbD := hDK1_c b hb; have hbB := (hDB1_c b hb).trans hz1_zero
    have hL : (G.A v₁ * (G.A v₁ * H)) a b = H a b := by
      rw [← Matrix.mul_assoc]
      have hSq := G.hSq00 v₁
      have hA1sq : ∀ x, (G.A v₁ * G.A v₁) a x = if a = x then 1 else 0 := by
        intro x
        have h := congrFun (congrFun hSq a) x
        rw [hB1_diag] at h
        have hBB : (Matrix.diagonal (G.DB v₁) * (Matrix.diagonal (G.DB v₁))ᴴ) a x = 0 := by
          rw [Matrix.diagonal_mul, haB, zero_mul]
        simp only [Matrix.add_apply, Matrix.smul_apply, hONB.1, Complex.ofReal_one, smul_eq_mul,
          one_mul, Matrix.one_apply, hBB, add_zero] at h
        exact h
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · rw [hA1sq a, if_pos rfl, one_mul]
      · intro x _ hxa; rw [hA1sq x, if_neg (Ne.symm hxa), zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ a)).elim
    have hR : (G.A v₁ * (G.A v₁ * H)) a b = s ^ 2 * H a b := by
      rw [Matrix.mul_apply]
      have hTerm : ∀ x : M, G.A v₁ a x * (G.A v₁ * H) x b = s * (G.A v₁ a x * H x b) := by
        intro x
        by_cases hxS : G.DK v₁ x = 0 ∧ G.DB v₁ x = 0
        · by_cases hxY : (G.DB v₂ x).im = y
          · rw [(hA1H_eq x b hxS.1 hxS.2 hbD hbB hxY rfl).1]; ring
          · rw [hA1_commY2 a x haD haB hxS.1 hxS.2 (Ne.symm hxY), zero_mul, zero_mul, mul_zero]
        · rw [hA1_in_S0 a x haD haB (by tauto), zero_mul, zero_mul, mul_zero]
      rw [Finset.sum_congr rfl (fun x _ => hTerm x), ← Finset.mul_sum, ← Matrix.mul_apply,
        (hA1H_eq a b haD haB hbD hbB rfl rfl).1]; ring
    have hEq : (s ^ 2 - 1) * H a b = 0 := by linear_combination hL - hR
    exact sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right hHab)
  have hs_ne : s ≠ 0 := fun h0 => by rw [h0] at hs_sq; norm_num at hs_sq
  -- Step 5: Exact `cK₃` formula on EVERY edge `(u, v)` between `V_y ∩ S₀` and `V_{y'} ∩ S₀`!
  have hcK3_formula : ∀ u v, G.DK v₁ u = 0 → G.DB v₁ u = 0 → G.DK v₁ v = 0 → G.DB v₁ v = 0 →
      (G.DB v₂ u).im = y → (G.DB v₂ v).im = y' → H u v ≠ 0 →
      (G.cK v₃ : ℂ) = ((r : ℂ) * s / ((y' - y : ℝ) : ℂ)) * (((G.DK v₂ v - G.DK v₂ u : ℝ) : ℂ)) := by
    intro u v huD huB hvD hvB huy hvy' hHuv
    have huv : u ≠ v := fun h => hy_ne (huy.symm.trans (h ▸ hvy'))
    have hA1uv : G.A v₁ u v = 0 := hA1_commY2 u v huD huB hvD hvB (by rw [huy, hvy']; exact hy_ne)
    -- `A₂ x w = -(r / (2 i (y' - y))) * (DK₂ x + DK₂ w) * H x w` for all `x ∈ V_y, w ∈ V_{y'}`!
    let c₀ : ℂ := -((r : ℂ) / (2 * Complex.I * ((y' - y : ℝ) : ℂ)))
    have h2iy_ne : 2 * Complex.I * ((y' - y : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hy_ne)))
    have hA2_blk : ∀ x w, (G.DB v₂ x).im = y → (G.DB v₂ w).im = y' →
        G.A v₂ x w = c₀ * (((G.DK v₂ x + G.DK v₂ w : ℝ) : ℂ)) * H x w := by
      intro x w hxy hwy'
      have hxw : x ≠ w := fun h => hy_ne (hxy.symm.trans (h ▸ hwy'))
      have hH := hSq01_herm x w
      rw [hxy, hwy', if_neg hxw, zero_add] at hH
      have hMul : (2 * Complex.I * ((y' - y : ℝ) : ℂ)) * G.A v₂ x w =
          -((r : ℂ) * (((G.DK v₂ x + G.DK v₂ w : ℝ) : ℂ)) * H x w) := by linear_combination hH
      dsimp only [c₀]
      rw [show -(↑r / (2 * Complex.I * ↑(y' - y))) * ↑(G.DK v₂ x + G.DK v₂ w) * H x w =
          -(↑r * ↑(G.DK v₂ x + G.DK v₂ w) * H x w) / (2 * Complex.I * ↑(y' - y)) by ring]
      exact (eq_div_iff h2iy_ne).mpr (by linear_combination hMul)
    have hA1A2 : (G.A v₁ * G.A v₂) u v = c₀ * s * (((-G.DK v₂ u + G.DK v₂ v : ℝ) : ℂ)) * H u v := by
      rw [Matrix.mul_apply]
      have hTerm : ∀ x : M, G.A v₁ u x * G.A v₂ x v =
          c₀ * (((-G.DK v₂ u + G.DK v₂ v : ℝ) : ℂ)) * (G.A v₁ u x * H x v) := by
        intro x
        by_cases hxS : G.DK v₁ x = 0 ∧ G.DB v₁ x = 0
        · by_cases hxY : (G.DB v₂ x).im = y
          · by_cases hA : G.A v₁ u x = 0
            · simp [hA]
            · have hDx : G.DK v₂ u + G.DK v₂ x = 0 :=
                Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (by exact_mod_cast hA1_antiDK2 u x huD huB hxS.1 hxS.2)).resolve_right hA)
              have hEqD : G.DK v₂ x = -G.DK v₂ u := by linarith
              rw [hA2_blk x v hxY hvy', hEqD]; ring
          · rw [hA1_commY2 u x huD huB hxS.1 hxS.2 (by rw [huy]; exact Ne.symm hxY), zero_mul, zero_mul, mul_zero]
        · rw [hA1_in_S0 u x huD huB (by tauto), zero_mul, zero_mul, mul_zero]
      rw [Finset.sum_congr rfl (fun x _ => hTerm x), ← Finset.mul_sum, ← Matrix.mul_apply,
        (hA1H_eq u v huD huB hvD hvB huy hvy').1]; ring
    have hA2A1 : (G.A v₂ * G.A v₁) u v = c₀ * s * (((G.DK v₂ u - G.DK v₂ v : ℝ) : ℂ)) * H u v := by
      rw [Matrix.mul_apply]
      have hTerm : ∀ w : M, G.A v₂ u w * G.A v₁ w v =
          c₀ * (((G.DK v₂ u - G.DK v₂ v : ℝ) : ℂ)) * (H u w * G.A v₁ w v) := by
        intro w
        by_cases hwS : G.DK v₁ w = 0 ∧ G.DB v₁ w = 0
        · by_cases hwY : (G.DB v₂ w).im = y'
          · by_cases hA : G.A v₁ w v = 0
            · simp [hA]
            · have hDw : G.DK v₂ w + G.DK v₂ v = 0 :=
                Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (by exact_mod_cast hA1_antiDK2 w v hwS.1 hwS.2 hvD hvB)).resolve_right hA)
              have hEqD : G.DK v₂ w = -G.DK v₂ v := by linarith
              rw [hA2_blk u w huy hwY, hEqD]; push_cast; ring
          · have hA0 : G.A v₁ w v = 0 :=
              hA1_commY2 w v hwS.1 hwS.2 hvD hvB (by rw [hvy']; exact hwY)
            rw [hA0, mul_zero, mul_zero, mul_zero]
        · have hA0 : G.A v₁ w v = 0 := by
            have h1 := hA1_in_S0 v w hvD hvB (by tauto)
            have hSym : G.A v₁ w v = star (G.A v₁ v w) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (G.A_herm v₁).eq w) v).symm
            rw [hSym, h1, star_zero]
          rw [hA0, mul_zero, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl (fun w _ => hTerm w), ← Finset.mul_sum, ← Matrix.mul_apply,
        (hA1H_eq u v huD huB hvD hvB huy hvy').2]; ring
    -- Compare with `i K₃ u v = i cK₃ H u v = (A₁ A₂ - A₂ A₁) u v`!
    have hP00 := congrFun (congrFun (G.hProd00 v₁ v₂ v₃ hONB) u) v
    have hP11 := congrFun (congrFun (G.hProd11 v₁ v₂ v₃ hONB) u) v
    have hA00 := congrFun (congrFun (G.hAnti00 v₁ v₂ v₃ hONB) u) v
    have hE1E2 : (G.E v₁ * G.E v₂) u v = (G.A v₁ * G.A v₂) u v := by
      rw [hE1_eq, hE2_eq]
      have hExp : (Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) - G.A v₁) *
          (Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) - G.A v₂) =
          Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) * Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) -
          Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) * G.A v₂ -
          G.A v₁ * Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) + G.A v₁ * G.A v₂ := by noncomm_ring
      rw [hExp]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, huv, ite_false,
        huD, hA1uv, Complex.ofReal_zero, zero_mul, sub_zero, zero_add]
    have hB0 : ((G.B v₁)ᴴ * G.B v₂) u v = 0 ∧ (G.B v₂ * (G.B v₁)ᴴ) u v = 0 := by
      rw [hB1_diag]
      have hH : (Matrix.diagonal (G.DB v₁))ᴴ = Matrix.diagonal (fun k => star (G.DB v₁ k)) := by
        ext x w; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : w = x
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hH]; exact ⟨by simp [Matrix.diagonal_mul, huB], by simp [Matrix.mul_diagonal, hvB]⟩
    have hK3_lhs : G.A v₃ u v + G.E v₃ u v = (G.cK v₃ : ℂ) * H u v := by
      have hK := congrFun (congrFun (G.hK v₃) u) v
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
        Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, Matrix.neg_apply,
        sub_neg_eq_add, huv, ite_false, zero_add, smul_eq_mul] at hK
      linear_combination hK
    have hIC : Complex.I * ((G.cK v₃ : ℂ) * H u v) = (G.A v₁ * G.A v₂) u v - (G.A v₂ * G.A v₁) u v := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at hP00 hP11 hA00
      linear_combination -hP00 - hP11 + hA00 + hE1E2 + hB0.1 - hB0.2 - Complex.I * hK3_lhs
    rw [hA1A2, hA2A1] at hIC
    have hEq1 : (Complex.I * (G.cK v₃ : ℂ) - 2 * c₀ * s * (((G.DK v₂ v - G.DK v₂ u : ℝ) : ℂ))) * H u v = 0 := by
      push_cast at hIC ⊢; linear_combination hIC
    have hSc := sub_eq_zero.mp ((mul_eq_zero.mp hEq1).resolve_right hHuv)
    have hyc_ne : ((y' - y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hy_ne))
    dsimp only [c₀] at hSc
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hyc_ne, Complex.I_ne_zero] at hSc ⊢
    linear_combination -hSc + (G.cK v₃ : ℂ) * (((y' - y : ℝ) : ℂ)) * hI2
  -- Step 6: Contradiction via `DK₂ a ≠ 0` or `DK₂ b ≠ 0`!
  have haD := hDK1_c a ha; have haB := (hDB1_c a ha).trans hz1_zero
  have hbD := hDK1_c b hb; have hbB := (hDB1_c b hb).trans hz1_zero
  have hFac_ne : (r : ℂ) * s / ((y' - y : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hs_ne)
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hy_ne)))
  by_cases hDa : G.DK v₂ a ≠ 0
  · have hSum_ne : ∑ x : M, G.A v₁ a x * H x b ≠ 0 := by
      rw [← Matrix.mul_apply, (hA1H_eq a b haD haB hbD hbB rfl rfl).1]
      exact mul_ne_zero hs_ne hHab
    obtain ⟨x, _, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSum_ne
    have hA1ax : G.A v₁ a x ≠ 0 := left_ne_zero_of_mul hx_ne
    have hHxb : H x b ≠ 0 := right_ne_zero_of_mul hx_ne
    have hxS : G.DK v₁ x = 0 ∧ G.DB v₁ x = 0 := by
      by_contra h0; exact hA1ax (hA1_in_S0 a x haD haB (by tauto))
    have hxY : (G.DB v₂ x).im = y := by
      by_contra h0; exact hA1ax (hA1_commY2 a x haD haB hxS.1 hxS.2 (Ne.symm h0))
    have hDx : G.DK v₂ a + G.DK v₂ x = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (by exact_mod_cast hA1_antiDK2 a x haD haB hxS.1 hxS.2)).resolve_right hA1ax)
    have h1 := hcK3_formula a b haD haB hbD hbB rfl rfl hHab
    have h2 := hcK3_formula x b hxS.1 hxS.2 hbD hbB hxY rfl hHxb
    have hDiff : ((r : ℂ) * s / ((y' - y : ℝ) : ℂ)) * (((G.DK v₂ x - G.DK v₂ a : ℝ) : ℂ)) = 0 := by
      have hSub : ((G.DK v₂ x - G.DK v₂ a : ℝ) : ℂ) =
          (((G.DK v₂ b - G.DK v₂ a : ℝ) : ℂ)) - (((G.DK v₂ b - G.DK v₂ x : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hSub, mul_sub]; linear_combination h2 - h1
    have hEqD : G.DK v₂ x = G.DK v₂ a :=
      sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left hFac_ne))
    exact hDa (by linarith)
  · push_neg at hDa
    have hDb : G.DK v₂ b ≠ 0 := fun h0 => hne (by linarith)
    have hSum_ne : ∑ w : M, H a w * G.A v₁ w b ≠ 0 := by
      rw [← Matrix.mul_apply, (hA1H_eq a b haD haB hbD hbB rfl rfl).2]
      exact mul_ne_zero hs_ne hHab
    obtain ⟨w, _, hw_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSum_ne
    have hHaw : H a w ≠ 0 := left_ne_zero_of_mul hw_ne
    have hA1wb : G.A v₁ w b ≠ 0 := right_ne_zero_of_mul hw_ne
    have hwS : G.DK v₁ w = 0 ∧ G.DB v₁ w = 0 := by
      by_contra h0
      have hbw : G.A v₁ b w = 0 := hA1_in_S0 b w hbD hbB (by tauto)
      have hSym : G.A v₁ w b = star (G.A v₁ b w) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (G.A_herm v₁).eq w) b).symm
      exact hA1wb (by rw [hSym, hbw, star_zero])
    have hwY : (G.DB v₂ w).im = y' := by
      by_contra h0; exact hA1wb (hA1_commY2 w b hwS.1 hwS.2 hbD hbB h0)
    have hDw : G.DK v₂ w + G.DK v₂ b = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (by exact_mod_cast hA1_antiDK2 w b hwS.1 hwS.2 hbD hbB)).resolve_right hA1wb)
    have h1 := hcK3_formula a b haD haB hbD hbB rfl rfl hHab
    have h2 := hcK3_formula a w haD haB hwS.1 hwS.2 rfl hwY hHaw
    have hDiff : ((r : ℂ) * s / ((y' - y : ℝ) : ℂ)) * (((G.DK v₂ b - G.DK v₂ w : ℝ) : ℂ)) = 0 := by
      have hSub : ((G.DK v₂ b - G.DK v₂ w : ℝ) : ℂ) =
          (((G.DK v₂ b - G.DK v₂ a : ℝ) : ℂ)) - (((G.DK v₂ w - G.DK v₂ a : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hSub, mul_sub]; linear_combination h2 - h1
    have hEqD : G.DK v₂ b = G.DK v₂ w :=
      sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left hFac_ne))
    exact hDb (by linarith)

/-- **Case 2 (`rank_ℝ(b|_P) = 1`) Dichotomy on Every Non-Isolated Component `c`:**
Given `G : R3BlockFamily M H (-1)` with `G.cK v₁ = G.cK v₂ = 0`, `G.b v₁ = 0`, `G.b v₂ = r > 0`,
and a non-isolated component `c` (so `G.DK v₁|_c = 0` and `G.DB v₁|_c = z₁` by `r3_rank1_comp_DK1_zero_DB1_const`):
EITHER
- **(Subcase B1: `c ⊆ S_-^P`)**: `∀ i ∈ c, G.DK v₂ i = 0` AND `∃ y₂ : ℝ, ∀ i ∈ c, (G.DB v₂ i).im = y₂`, OR
- **(Subcase B2: Control B on `c`)**: `G.cK v₃ = 0 ∧ (G.b v₃).im = 0` AND `c` is bipartite with
  `G.DK v₂|_c = d₂ • sig` (`d₂ > 0`) and `G.DB v₂|_c = i * y₂` (constant purely imaginary)! -/
theorem r3_rank1_subcaseB2_structure
    {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (G : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : G.cK v₁ = 0) (hc2 : G.cK v₂ = 0)
    (r : ℝ) (hr : 0 < r) (hb1 : G.b v₁ = 0) (hb2 : G.b v₂ = (r : ℂ))
    (c : GraphComp H G.hH_herm) (i₀ j₀ : M)
    (hi₀_c : compOf H G.hH_herm i₀ = c) (hj₀_c : compOf H G.hH_herm j₀ = c)
    (hHij₀ : H i₀ j₀ ≠ 0) :
    ((∀ i, compOf H G.hH_herm i = c → G.DK v₂ i = 0) ∧
     (∃ y₂ : ℝ, ∀ i, compOf H G.hH_herm i = c → (G.DB v₂ i).im = y₂)) ∨
    (G.cK v₃ = 0 ∧ (G.b v₃).im = 0 ∧
     ∃ (d₂ : ℝ) (sig : M → ℝ) (y₂ : ℝ),
       0 < d₂ ∧ (∀ k, sig k ^ 2 = 1) ∧
       (∀ a b, compOf H G.hH_herm a = c → compOf H G.hH_herm b = c → a ≠ b → H a b ≠ 0 → sig a + sig b = 0) ∧
       (∀ i, compOf H G.hH_herm i = c → G.DK v₂ i = d₂ * sig i ∧ G.DB v₂ i = Complex.I * (y₂ : ℂ))) := by
  have hb2_ne : G.b v₂ ≠ 0 := by rw [hb2]; exact Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨hDK1_c, z₁, hDB1_c⟩ :=
    r3_rank1_comp_DK1_zero_DB1_const G v₁ v₂ v₃ hONB hc1 hc2 hb1 hb2_ne c i₀ j₀ hi₀_c hj₀_c hHij₀
  -- Step 1: On EVERY edge `(a, b)` in `c`, `DK v₂ a + DK v₂ b = 0` (3-line Hermitian part of `hSq01 v₂` + `lemma_R2_1_plane_cor`)!
  have hE2_eq : G.E v₂ = Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) - G.A v₂ := by
    rw [G.eq_E_of_equatorial v₂, hc2, Complex.ofReal_zero, zero_smul, add_zero]
  have hSq01_herm : ∀ a b,
      (2 * Complex.I * (((G.DB v₂ b).im - (G.DB v₂ a).im : ℝ) : ℂ)) * G.A v₂ a b +
      (((G.DK v₂ a + G.DK v₂ b : ℝ) : ℂ)) *
        ((if a = b then ((G.DB v₂ a).re : ℂ) else 0) + (r : ℂ) * H a b) = 0 := by
    intro a b
    have h1 := congrFun (congrFun (G.hSq01 v₂) a) b
    have h2 := congrFun (congrFun (G.hSq01 v₂) b) a
    rw [hE2_eq, Matrix.mul_sub] at h1 h2
    -- Note `(A₂ B₂ - B₂ A₂ + B₂ DK₂) a b + star((A₂ B₂ - B₂ A₂ + B₂ DK₂) b a) = 0`!
    -- Expand `B₂ = diag(Re DB₂) + r • H + i • diag(Im DB₂)`!
    let Heff : CMatrix M M := Matrix.diagonal (fun k => ((G.DB v₂ k).re : ℂ)) + (r : ℂ) • H
    let Y₂ : CMatrix M M := Matrix.diagonal (fun k => ((G.DB v₂ k).im : ℂ))
    have hB2_split : G.B v₂ = Heff + Complex.I • Y₂ := by
      rw [G.hB v₂, hb2]; ext x y
      simp only [Heff, Y₂, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy; simp only [ite_true, G.hH_diag x, mul_zero, add_zero]; apply Complex.ext <;> simp
      · simp [hxy]
    have hHeff_h : Heff.IsHermitian := by
      ext x y; simp only [Heff, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hH := congrFun (congrFun G.hH_herm.eq x) y
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hH
      rw [hH]; by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h]
    have hY2_h : Y₂.IsHermitian := by
      ext x y; simp only [Y₂, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : y = x
      · subst h; simp
      · simp [h, Ne.symm h]
    have hM_eq : (G.A v₂ * G.B v₂ + (G.B v₂ * Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) - G.B v₂ * G.A v₂)) +
        (G.A v₂ * G.B v₂ + (G.B v₂ * Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) - G.B v₂ * G.A v₂))ᴴ =
        (2 * Complex.I) • (G.A v₂ * Y₂ - Y₂ * G.A v₂) +
        (Heff * Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) + Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) * Heff) := by
      rw [hB2_split]
      have hB2H : (Heff + Complex.I • Y₂)ᴴ = Heff - Complex.I • Y₂ := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hHeff_h.eq, hY2_h.eq,
          Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
      have hDKH : (Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)))ᴴ = Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) := by
        ext x y; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : y = x
        · subst h; simp
        · simp [h, Ne.symm h]
      have hYDK : Y₂ * Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) =
          Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) * Y₂ := by
        ext x y; simp only [Y₂, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]; ring
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB2H, (G.A_herm v₂).eq, hDKH]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_sub, hYDK]
      ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have h0 : ((G.A v₂ * G.B v₂ + (G.B v₂ * Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) - G.B v₂ * G.A v₂)) +
        (G.A v₂ * G.B v₂ + (G.B v₂ * Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) - G.B v₂ * G.A v₂))ᴴ) a b = 0 := by
      simp only [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at h1 h2 ⊢
      rw [h1, h2, star_zero, add_zero]
    rw [hM_eq] at h0
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Y₂, Heff,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply] at h0
    by_cases hab : a = b
    · subst hab; simp only [ite_true] at h0 ⊢; push_cast; linear_combination h0
    · simp only [hab, ite_false, zero_add] at h0 ⊢; push_cast; linear_combination h0
  have hDK2_edge_flip : ∀ a b, a ≠ b → H a b ≠ 0 →
      (if compOf H G.hH_herm a = c then G.DK v₂ a else 0) +
      (if compOf H G.hH_herm b = c then G.DK v₂ b else 0) = 0 := by
    intro a b hab hHab
    by_cases ha : compOf H G.hH_herm a = c
    · have hb : compOf H G.hH_herm b = c :=
        ha.symm.trans ((compOf_eq_iff H G.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)) |>.symm
      rw [if_pos ha, if_pos hb]
      exact r3_rank1_DK2_edge_flip G v₁ v₂ v₃ hONB hc1 hc2 r hr hb1 hb2 c z₁ hDK1_c hDB1_c
        hSq01_herm a b ha hb hab hHab
    · have hb : compOf H G.hH_herm b ≠ c := fun hb => ha <|
        ((compOf_eq_iff H G.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)).trans hb
      rw [if_neg ha, if_neg hb, add_zero]
  -- Now split on `G.DK v₂ i₀ = 0` vs `G.DK v₂ i₀ ≠ 0`!
  by_cases hDK2_0 : G.DK v₂ i₀ = 0
  · -- Subcase B1: `G.DK v₂|_c = 0` and `Im(G.DB v₂)` is constant on `c`!
    left
    have hDK2_c : ∀ i, compOf H G.hH_herm i = c → G.DK v₂ i = 0 := by
      intro i hi
      have hSq := const_on_comp_of_edge_eq G.hH_herm
        (fun k => (if compOf H G.hH_herm k = c then G.DK v₂ k else 0) ^ 2)
        (fun a b hab hHab => by
          dsimp only; have h := hDK2_edge_flip a b hab hHab
          have hEq : (if compOf H G.hH_herm b = c then G.DK v₂ b else 0) =
              -(if compOf H G.hH_herm a = c then G.DK v₂ a else 0) := by linarith
          rw [hEq]; ring)
        (hi.trans hi₀_c.symm)
      dsimp only at hSq; rw [if_pos hi, if_pos hi₀_c, hDK2_0] at hSq; nlinarith
    have hIm2_edge : ∀ a b, a ≠ b → H a b ≠ 0 →
        (if compOf H G.hH_herm a = c then (G.DB v₂ a).im else 0) =
        (if compOf H G.hH_herm b = c then (G.DB v₂ b).im else 0) := by
      intro a b hab hHab
      by_cases ha : compOf H G.hH_herm a = c
      · have hb : compOf H G.hH_herm b = c :=
          ha.symm.trans ((compOf_eq_iff H G.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)) |>.symm
        rw [if_pos ha, if_pos hb]
        have hRes := (G.lemma_R2_1_edge_phase_identity v₂ hc2 a b hab).2.2 hHab
        rw [hDK2_c a ha, hDK2_c b hb, add_zero, zero_pow (by norm_num), mul_zero, hb2] at hRes
        have hβ0 : ((G.DB v₂ a - G.DB v₂ b) * star (r : ℂ)).im = 0 := by nlinarith
        simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_im, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hβ0
        have hSub : ((G.DB v₂ a).im - (G.DB v₂ b).im) * r = 0 := hβ0
        linarith [(mul_eq_zero.mp hSub).resolve_right hr.ne']
      · have hb : compOf H G.hH_herm b ≠ c := fun hb => ha <|
          ((compOf_eq_iff H G.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)).trans hb
        rw [if_neg ha, if_neg hb]
    refine ⟨hDK2_c, (G.DB v₂ i₀).im, fun i hi => ?_⟩
    have hEq := const_on_comp_of_edge_eq G.hH_herm
      (fun k => if compOf H G.hH_herm k = c then (G.DB v₂ k).im else 0)
      hIm2_edge (hi.trans hi₀_c.symm)
    dsimp only at hEq; rwa [if_pos hi, if_pos hi₀_c] at hEq
  · -- Subcase B2: `G.DK v₂ i₀ ≠ 0` → Control B on `c`!
    right
    obtain ⟨d₂, sig, hd₂_pos, hsig2, hDK2_sig_if, hsig_flip⟩ :=
      bipartite_sign_on_comp_of_edge_neg G.hH_herm
        (fun k => if compOf H G.hH_herm k = c then G.DK v₂ k else 0)
        hDK2_edge_flip c i₀ hi₀_c (by dsimp only; rw [if_pos hi₀_c]; exact hDK2_0)
    have hDK2_sig : ∀ k, compOf H G.hH_herm k = c → G.DK v₂ k = d₂ * sig k := fun k hk => by
      have h := hDK2_sig_if k hk; rwa [if_pos hk] at h
    have hDK2_ne : ∀ k, compOf H G.hH_herm k = c → G.DK v₂ k ≠ 0 := fun k hk => by
      rw [hDK2_sig k hk]
      exact mul_ne_zero hd₂_pos.ne' (fun h0 => by have := hsig2 k; rw [h0] at this; norm_num at this)
    -- `Re(DB v₂ i) = 0` on `c` (from `hSq01_herm i i`) and `Im(DB v₂)` constant (`= y₂`) on `c`!
    have hReDB2_0 : ∀ i, compOf H G.hH_herm i = c → (G.DB v₂ i).re = 0 := by
      intro i hi
      have h := hSq01_herm i i
      simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, zero_add, ite_true,
        G.hH_diag i, add_zero] at h
      have hRe := congrArg Complex.re h
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.zero_re] at hRe
      have hProd : (2 * G.DK v₂ i) * (G.DB v₂ i).re = 0 := by linarith
      exact (mul_eq_zero.mp hProd).resolve_left (mul_ne_zero (by norm_num) (hDK2_ne i hi))
    have hIm2_edge : ∀ a b, a ≠ b → H a b ≠ 0 →
        (if compOf H G.hH_herm a = c then (G.DB v₂ a).im else 0) =
        (if compOf H G.hH_herm b = c then (G.DB v₂ b).im else 0) := by
      intro a b hab hHab
      by_cases ha : compOf H G.hH_herm a = c
      · have hb : compOf H G.hH_herm b = c :=
          ha.symm.trans ((compOf_eq_iff H G.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)) |>.symm
        rw [if_pos ha, if_pos hb]
        have hRes := (G.lemma_R2_1_edge_phase_identity v₂ hc2 a b hab).2.2 hHab
        have hSum0 : G.DK v₂ a + G.DK v₂ b = 0 := by
          have := hDK2_edge_flip a b hab hHab; rwa [if_pos ha, if_pos hb] at this
        rw [hSum0, zero_pow (by norm_num), mul_zero, hb2] at hRes
        have hβ0 : ((G.DB v₂ a - G.DB v₂ b) * star (r : ℂ)).im = 0 := by nlinarith
        simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_im, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hβ0
        linarith [(mul_eq_zero.mp hβ0).resolve_right hr.ne']
      · have hb : compOf H G.hH_herm b ≠ c := fun hb => ha <|
          ((compOf_eq_iff H G.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)).trans hb
        rw [if_neg ha, if_neg hb]
    let y₂ : ℝ := (G.DB v₂ i₀).im
    have hDB2_c : ∀ i, compOf H G.hH_herm i = c → G.DB v₂ i = Complex.I * (y₂ : ℂ) := by
      intro i hi
      have hImEq := const_on_comp_of_edge_eq G.hH_herm
        (fun k => if compOf H G.hH_herm k = c then (G.DB v₂ k).im else 0)
        hIm2_edge (hi.trans hi₀_c.symm)
      dsimp only at hImEq; rw [if_pos hi, if_pos hi₀_c] at hImEq
      apply Complex.ext
      · simp [hReDB2_0 i hi]
      · simp [y₂, hImEq]
    -- Show `Re(z₁) = 0` (`z₁ = i * y₁`), `(DK₂ i + DK₂ x) * A₁ i x = 0` for all `i ∈ c, x : M`,
    -- `A₂` even part on `c` is `(d₂/2) * sig`, `G.cK v₃ = 0`, and `(G.b v₃).im = 0`!
    have hB1_diag : G.B v₁ = Matrix.diagonal (G.DB v₁) := by rw [G.hB v₁, hb1, zero_smul, add_zero]
    have hE1_eq : G.E v₁ = Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) - G.A v₁ := by
      rw [G.eq_E_of_equatorial v₁, hc1, Complex.ofReal_zero, zero_smul, add_zero]
    -- `Re(z₁) = 0` from `[A₁, B₂] + z₁ DK₂ = 0` at `(i₀, i₀)`!
    have hz1_re : z₁.re = 0 := by
      have hAnti := congrFun (congrFun (G.hAnti01 v₁ v₂ v₃ hONB) i₀) i₀
      rw [hB1_diag, hE1_eq, hE2_eq, Matrix.mul_sub, Matrix.mul_sub] at hAnti
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ite_true, hDK1_c i₀ hi₀_c,
        hDB1_c i₀ hi₀_c, Complex.ofReal_zero, mul_zero, zero_sub, Matrix.zero_apply] at hAnti
      have hAB_comm : (G.A v₁ * G.B v₂) i₀ i₀ - (G.B v₂ * G.A v₁) i₀ i₀ =
          (r : ℂ) * ((G.A v₁ * H) i₀ i₀ - (H * G.A v₁) i₀ i₀) := by
        have hL : (G.A v₁ * G.B v₂) i₀ i₀ =
            Complex.I * (y₂ : ℂ) * G.A v₁ i₀ i₀ + (r : ℂ) * (G.A v₁ * H) i₀ i₀ := by
          simp only [Matrix.mul_apply, G.hB v₂, hb2, Matrix.add_apply, Matrix.diagonal_apply,
            Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          rw [Finset.sum_eq_single i₀]
          · simp only [ite_true, hDB2_c i₀ hi₀_c]
            have hS : ∑ x : M, G.A v₁ i₀ x * ((r : ℂ) * H x i₀) = (r : ℂ) * ∑ x : M, G.A v₁ i₀ x * H x i₀ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hS]; ring
          · intro x _ hxi; simp [hxi]
          · intro h0; exact (h0 (Finset.mem_univ i₀)).elim
        have hR : (G.B v₂ * G.A v₁) i₀ i₀ =
            Complex.I * (y₂ : ℂ) * G.A v₁ i₀ i₀ + (r : ℂ) * (H * G.A v₁) i₀ i₀ := by
          simp only [Matrix.mul_apply, G.hB v₂, hb2, Matrix.add_apply, Matrix.diagonal_apply,
            Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
          rw [Finset.sum_eq_single i₀]
          · simp only [ite_true, hDB2_c i₀ hi₀_c]
            have hS : ∑ x : M, ((r : ℂ) * H i₀ x) * G.A v₁ x i₀ = (r : ℂ) * ∑ x : M, H i₀ x * G.A v₁ x i₀ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hS]
          · intro x _ hxi; simp [Ne.symm hxi]
          · intro h0; exact (h0 (Finset.mem_univ i₀)).elim
        rw [hL, hR]; ring
      have hEq : (r : ℂ) * ((G.A v₁ * H) i₀ i₀ - (H * G.A v₁) i₀ i₀) + z₁ * (G.DK v₂ i₀ : ℂ) = 0 := by
        linear_combination hAnti - hAB_comm
      have hReComm : ((G.A v₁ * H) i₀ i₀ - (H * G.A v₁) i₀ i₀).re = 0 := by
        have hSym : star ((G.A v₁ * H) i₀ i₀) = (H * G.A v₁) i₀ i₀ := by
          have hM : (G.A v₁ * H)ᴴ = H * G.A v₁ := by
            rw [Matrix.conjTranspose_mul, G.hH_herm.eq, (G.A_herm v₁).eq]
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM i₀) i₀
        have hReEq : ((H * G.A v₁) i₀ i₀).re = ((G.A v₁ * H) i₀ i₀).re := by
          rw [← hSym, Complex.star_def, Complex.conj_re]
        simp [Complex.sub_re, hReEq]
      have hRe := congrArg Complex.re hEq
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hReComm, mul_zero, zero_mul, sub_zero, zero_add, Complex.zero_re] at hRe
      exact (mul_eq_zero.mp hRe).resolve_right (hDK2_ne i₀ hi₀_c)
    let y₁ : ℝ := z₁.im
    have hz1_eq : z₁ = Complex.I * (y₁ : ℂ) := by apply Complex.ext <;> simp [hz1_re, y₁]
    -- Global `(DK₂ i + DK₂ x) * A₁ i x = 0` for all `i ∈ c, x : M`!
    have hA1_antiDK2 : ∀ i x, compOf H G.hH_herm i = c → (G.DK v₂ i + G.DK v₂ x) * G.A v₁ i x = 0 := by
      intro i x hi
      -- First check: if `DK₁ x ≠ 0 ∨ DB₁ x ≠ z₁`, then `A₁ i x = 0`!
      by_cases hx : G.DK v₁ x = 0 ∧ G.DB v₁ x = z₁
      · -- Both `i` and `x` have `DK₁ = 0` and `DB₁ = z₁`, so `i K₃ i x = (A₁ A₂ - A₂ A₁) i x - A₁ i x * DK₂ x`!
        have hK_eq : ∀ a b, G.DK v₁ a = 0 → G.DK v₁ b = 0 → G.DB v₁ a = z₁ → G.DB v₁ b = z₁ →
            Complex.I * (G.A v₃ a b + G.E v₃ a b) =
              (G.A v₁ * G.A v₂ - G.A v₂ * G.A v₁) a b - G.A v₁ a b * (G.DK v₂ b : ℂ) := by
          intro a b haD hbD haB hbB
          have hP00 := congrFun (congrFun (G.hProd00 v₁ v₂ v₃ hONB) a) b
          have hP11 := congrFun (congrFun (G.hProd11 v₁ v₂ v₃ hONB) a) b
          have hA00 := congrFun (congrFun (G.hAnti00 v₁ v₂ v₃ hONB) a) b
          have hE1E2 : (G.E v₁ * G.E v₂) a b = (G.A v₁ * G.A v₂) a b - G.A v₁ a b * (G.DK v₂ b : ℂ) := by
            rw [hE1_eq, hE2_eq]
            have hExp : (Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) - G.A v₁) *
                (Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) - G.A v₂) =
                Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) * Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) -
                Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) * G.A v₂ -
                G.A v₁ * Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) + G.A v₁ * G.A v₂ := by noncomm_ring
            rw [hExp]
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, haD,
              Complex.ofReal_zero, zero_mul, sub_zero]
            by_cases hab : a = b <;> simp [hab] <;> ring
          have hBcomm0 : ((G.B v₁)ᴴ * G.B v₂ - G.B v₂ * (G.B v₁)ᴴ) a b = 0 := by
            rw [hB1_diag]
            have hH : (Matrix.diagonal (G.DB v₁))ᴴ = Matrix.diagonal (fun k => star (G.DB v₁ k)) := by
              ext u v; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
              by_cases h : v = u
              · subst h; simp
              · simp [h, Ne.symm h]
            rw [hH]
            simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, haB, hbB]
            ring
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.zero_apply] at hP00 hP11 hA00 hBcomm0 ⊢
          linear_combination -hP00 - hP11 + hA00 + hE1E2 + hBcomm0
        have h1 := hK_eq i x (hDK1_c i hi) hx.1 (hDB1_c i hi) hx.2
        have h2 := congrArg star (hK_eq x i hx.1 (hDK1_c i hi) hx.2 (hDB1_c i hi))
        have hK_sym : star (G.A v₃ x i + G.E v₃ x i) = G.A v₃ i x + G.E v₃ i x := by
          rw [star_add]
          have ha := (congrFun (congrFun (G.A_herm v₃).eq i) x)
          have he := (congrFun (congrFun (G.E_herm v₃).eq i) x)
          simpa [Matrix.conjTranspose_apply] using congrArg₂ (· + ·) ha he
        have hC_sym : star ((G.A v₁ * G.A v₂ - G.A v₂ * G.A v₁) x i) = -(G.A v₁ * G.A v₂ - G.A v₂ * G.A v₁) i x := by
          have hM : (G.A v₁ * G.A v₂ - G.A v₂ * G.A v₁)ᴴ = -(G.A v₁ * G.A v₂ - G.A v₂ * G.A v₁) := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              (G.A_herm v₁).eq, (G.A_herm v₂).eq]; abel
          simpa [Matrix.conjTranspose_apply, Matrix.neg_apply] using congrFun (congrFun hM i) x
        have hA_sym : star (G.A v₁ x i) = G.A v₁ i x := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (G.A_herm v₁).eq i) x
        simp only [star_mul', star_sub, hK_sym, hC_sym, hA_sym, Complex.star_def, Complex.conj_I,
          Complex.conj_ofReal] at h2
        linear_combination h1 + h2
      · have hA0 : G.A v₁ i x = 0 := by
          have hNe : G.DK v₁ x ≠ 0 ∨ G.DB v₁ x ≠ G.DB v₁ i := by
            rw [hDB1_c i hi]; tauto
          rcases hNe with hxD | hxB
          · have hix : i ≠ x := fun h => hxD (h ▸ hDK1_c i hi)
            have hDiff := congrFun (congrFun (G.eq_diff_of_equatorial v₁) i) x
            rw [hE1_eq, hB1_diag, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub] at hDiff
            have hB1c : ((Matrix.diagonal (G.DB v₁))ᴴ * Matrix.diagonal (G.DB v₁) -
                Matrix.diagonal (G.DB v₁) * (Matrix.diagonal (G.DB v₁))ᴴ) i x = 0 := by
              have hH : (Matrix.diagonal (G.DB v₁))ᴴ = Matrix.diagonal (fun k => star (G.DB v₁ k)) := by
                ext u v; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
                by_cases h : v = u
                · subst h; simp
                · simp [h, Ne.symm h]
              rw [hH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; simp [hix]
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, hix, ite_false,
              hDK1_c i hi, Complex.ofReal_zero, zero_mul, Matrix.zero_apply] at hDiff hB1c
            have hEq : (G.DK v₁ x : ℂ) * G.A v₁ i x = 0 := by linear_combination -hDiff + hB1c
            exact (mul_eq_zero.mp hEq).resolve_left (Complex.ofReal_ne_zero.mpr hxD)
          · by_cases hxD : G.DK v₁ x = 0
            · have h01 := congrFun (congrFun (G.hSq01 v₁) i) x
              rw [hB1_diag, hE1_eq, Matrix.mul_sub] at h01
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
                Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply] at h01
              have hix : i ≠ x := fun h => hxB (by rw [h])
              simp only [hix, ite_false] at h01
              have hEq : (G.DB v₁ x - G.DB v₁ i) * G.A v₁ i x = 0 := by linear_combination h01
              exact (mul_eq_zero.mp hEq).resolve_left (sub_ne_zero.mpr hxB)
            · have hix : i ≠ x := fun h => hxD (h ▸ hDK1_c i hi)
              have hDiff := congrFun (congrFun (G.eq_diff_of_equatorial v₁) i) x
              rw [hE1_eq, hB1_diag, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub] at hDiff
              have hB1c : ((Matrix.diagonal (G.DB v₁))ᴴ * Matrix.diagonal (G.DB v₁) -
                  Matrix.diagonal (G.DB v₁) * (Matrix.diagonal (G.DB v₁))ᴴ) i x = 0 := by
                have hH : (Matrix.diagonal (G.DB v₁))ᴴ = Matrix.diagonal (fun k => star (G.DB v₁ k)) := by
                  ext u v; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
                  by_cases h : v = u
                  · subst h; simp
                  · simp [h, Ne.symm h]
                rw [hH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; simp [hix]
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
                Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, hix, ite_false,
                hDK1_c i hi, Complex.ofReal_zero, zero_mul, Matrix.zero_apply] at hDiff hB1c
              have hEq : (G.DK v₁ x : ℂ) * G.A v₁ i x = 0 := by linear_combination -hDiff + hB1c
              exact (mul_eq_zero.mp hEq).resolve_left (Complex.ofReal_ne_zero.mpr hxD)
        rw [hA0, mul_zero]
    -- Show `A₂ i x = (if i = x then (d₂/2) * sig i else 0)` whenever `i ∈ c` and `DK₂ i + DK₂ x ≠ 0`!
    have hA2_even_all : ∀ i x, compOf H G.hH_herm i = c → G.DK v₂ i + G.DK v₂ x ≠ 0 →
        G.A v₂ i x = if i = x then ((d₂ / 2 : ℝ) : ℂ) * (sig i : ℂ) else 0 := by
      intro i x hi hSumNe
      have hDiff := congrFun (congrFun (G.eq_diff_of_equatorial v₂) i) x
      rw [hE2_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub] at hDiff
      -- `(B₂ᴴ B₂ - B₂ B₂ᴴ) i x = 0` because `B₂` is block-diagonal across components AND normal on `c`!
      have hB2_norm : ((G.B v₂)ᴴ * G.B v₂ - G.B v₂ * (G.B v₂)ᴴ) i x = 0 := by
        by_cases hx : compOf H G.hH_herm x = c
        · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          have hSub1 : ∑ k : M, star (G.B v₂ k i) * G.B v₂ k x =
              ∑ k ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), star (G.B v₂ k i) * G.B v₂ k x := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro k _ hk
            have hkc : compOf H G.hH_herm k ≠ c := by simpa using hk
            have hki : k ≠ i := fun h => hkc (h ▸ hi)
            have hB0 : G.B v₂ k i = 0 := by
              rw [G.hB v₂]; simp [hki, H_eq_zero_across_comp H G.hH_herm (hi.symm ▸ hkc)]
            rw [hB0, star_zero, zero_mul]
          have hSub2 : ∑ k : M, G.B v₂ i k * star (G.B v₂ x k) =
              ∑ k ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), G.B v₂ i k * star (G.B v₂ x k) := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro k _ hk
            have hkc : compOf H G.hH_herm k ≠ c := by simpa using hk
            have hik : i ≠ k := fun h => hkc (h ▸ hi)
            have hB0 : G.B v₂ i k = 0 := by
              rw [G.hB v₂]; simp [hik, H_eq_zero_across_comp H G.hH_herm (hi.symm ▸ hkc.symm)]
            rw [hB0, zero_mul]
          rw [hSub1, hSub2]
          have hHsym : ∀ u v, star (H v u) = H u v := fun u v => by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun G.hH_herm.eq u) v
          have hB2e : ∀ u v, compOf H G.hH_herm u = c → compOf H G.hH_herm v = c →
              G.B v₂ u v = (if u = v then Complex.I * (y₂ : ℂ) else 0) + (r : ℂ) * H u v := fun u v hu _ => by
            rw [G.hB v₂, hb2]; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
            by_cases huv : u = v
            · subst huv; simp [hDB2_c u hu]
            · simp [huv]
          have hL : ∑ k ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), star (G.B v₂ k i) * G.B v₂ k x =
              (if i = x then ((y₂ ^ 2 : ℝ) : ℂ) else 0) +
              ((r ^ 2 : ℝ) : ℂ) * ∑ k ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), H i k * H k x := by
            have hT : ∀ k ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c),
                star (G.B v₂ k i) * G.B v₂ k x =
                (if k = i ∧ k = x then ((y₂ ^ 2 : ℝ) : ℂ) else 0) +
                (if k = i then -Complex.I * (y₂ : ℂ) * (r : ℂ) * H k x else 0) +
                (if k = x then Complex.I * (y₂ : ℂ) * (r : ℂ) * H i k else 0) +
                ((r ^ 2 : ℝ) : ℂ) * (H i k * H k x) := by
              intro k hk
              have hkc := (Finset.mem_filter.mp hk).2
              rw [hB2e k i hkc hi, hB2e k x hkc hx]
              simp only [star_add, star_mul', hHsym, Complex.star_def, Complex.conj_ofReal]
              by_cases hki : k = i <;> by_cases hkx : k = x
              · subst hki; subst hkx; simp [G.hH_diag k]; linear_combination -(y₂ : ℂ) ^ 2 * Complex.I_sq
              · subst hki; simp [hkx]; ring
              · subst hkx; simp [hki]; ring
              · simp [hki, hkx]; ring
            rw [Finset.sum_congr rfl hT, Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_add_distrib, ← Finset.mul_sum]
            have hS1 : ∑ k ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c),
                (if k = i ∧ k = x then ((y₂ ^ 2 : ℝ) : ℂ) else 0) = if i = x then ((y₂ ^ 2 : ℝ) : ℂ) else 0 := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hki; simp [hki]
              · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
            have hS2 : ∑ k ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c),
                (if k = i then -Complex.I * (y₂ : ℂ) * (r : ℂ) * H k x else 0) = -Complex.I * (y₂ : ℂ) * (r : ℂ) * H i x := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hki; simp [hki]
              · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
            have hS3 : ∑ k ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c),
                (if k = x then Complex.I * (y₂ : ℂ) * (r : ℂ) * H i k else 0) = Complex.I * (y₂ : ℂ) * (r : ℂ) * H i x := by
              rw [Finset.sum_eq_single x]
              · simp
              · intro k _ hkx; simp [hkx]
              · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)).elim
            rw [hS1, hS2, hS3]; ring
          have hR : ∑ k ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), G.B v₂ i k * star (G.B v₂ x k) =
              (if i = x then ((y₂ ^ 2 : ℝ) : ℂ) else 0) +
              ((r ^ 2 : ℝ) : ℂ) * ∑ k ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c), H i k * H k x := by
            have hT : ∀ k ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c),
                G.B v₂ i k * star (G.B v₂ x k) =
                (if i = k ∧ x = k then ((y₂ ^ 2 : ℝ) : ℂ) else 0) +
                (if i = k then Complex.I * (y₂ : ℂ) * (r : ℂ) * H k x else 0) +
                (if x = k then -Complex.I * (y₂ : ℂ) * (r : ℂ) * H i k else 0) +
                ((r ^ 2 : ℝ) : ℂ) * (H i k * H k x) := by
              intro k hk
              have hkc := (Finset.mem_filter.mp hk).2
              rw [hB2e i k hi hkc, hB2e x k hx hkc]
              simp only [star_add, star_mul', hHsym, Complex.star_def, Complex.conj_ofReal]
              by_cases hik : i = k <;> by_cases hxk : x = k
              · subst hik; subst hxk; simp [G.hH_diag x]; linear_combination -(y₂ : ℂ) ^ 2 * Complex.I_sq
              · subst hik; simp [hxk]; ring
              · subst hxk; simp [hik]; ring
              · simp [hik, hxk]; ring
            rw [Finset.sum_congr rfl hT, Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_add_distrib, ← Finset.mul_sum]
            have hS1 : ∑ k ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c),
                (if i = k ∧ x = k then ((y₂ ^ 2 : ℝ) : ℂ) else 0) = if i = x then ((y₂ ^ 2 : ℝ) : ℂ) else 0 := by
              rw [Finset.sum_eq_single i]
              · by_cases hix : i = x <;> simp [hix, eq_comm]
              · intro k _ hki; simp [Ne.symm hki]
              · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
            have hS2 : ∑ k ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c),
                (if i = k then Complex.I * (y₂ : ℂ) * (r : ℂ) * H k x else 0) = Complex.I * (y₂ : ℂ) * (r : ℂ) * H i x := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hki; simp [Ne.symm hki]
              · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).elim
            have hS3 : ∑ k ∈ Finset.univ.filter (fun y => compOf H G.hH_herm y = c),
                (if x = k then -Complex.I * (y₂ : ℂ) * (r : ℂ) * H i k else 0) = -Complex.I * (y₂ : ℂ) * (r : ℂ) * H i x := by
              rw [Finset.sum_eq_single x]
              · simp
              · intro k _ hkx; simp [Ne.symm hkx]
              · intro h0; exact (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)).elim
            rw [hS1, hS2, hS3]; ring
          rw [hL, hR, sub_self]
        · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          have h1 : ∑ k : M, star (G.B v₂ k i) * G.B v₂ k x = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hkc : compOf H G.hH_herm k = c
            · have hkx : k ≠ x := fun h => hx (h ▸ hkc)
              have hB0 : G.B v₂ k x = 0 := by
                rw [G.hB v₂]; simp [hkx, H_eq_zero_across_comp H G.hH_herm (hkc.symm ▸ (Ne.symm hx))]
              rw [hB0, mul_zero]
            · have hki : k ≠ i := fun h => hkc (h ▸ hi)
              have hB0 : G.B v₂ k i = 0 := by
                rw [G.hB v₂]; simp [hki, H_eq_zero_across_comp H G.hH_herm (hi.symm ▸ hkc)]
              rw [hB0, star_zero, zero_mul]
          have h2 : ∑ k : M, G.B v₂ i k * star (G.B v₂ x k) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hkc : compOf H G.hH_herm k = c
            · have hxk : x ≠ k := fun h => hx (h ▸ hkc)
              have hB0 : G.B v₂ x k = 0 := by
                rw [G.hB v₂]; simp [hxk, H_eq_zero_across_comp H G.hH_herm (hkc.symm ▸ hx)]
              rw [hB0, star_zero, mul_zero]
            · have hik : i ≠ k := fun h => hkc (h ▸ hi)
              have hB0 : G.B v₂ i k = 0 := by
                rw [G.hB v₂]; simp [hik, H_eq_zero_across_comp H G.hH_herm (hi.symm ▸ (Ne.symm hkc))]
              rw [hB0, zero_mul]
          rw [h1, h2, sub_self]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply] at hDiff hB2_norm
      have hFac : ((G.DK v₂ i + G.DK v₂ x : ℝ) : ℂ) *
          (G.A v₂ i x - if i = x then ((d₂ / 2 : ℝ) : ℂ) * (sig i : ℂ) else 0) = 0 := by
        by_cases hix : i = x
        · subst hix; simp only [ite_true] at hDiff ⊢; rw [hDK2_sig i hi] at hDiff ⊢
          push_cast at hDiff ⊢; linear_combination -hDiff + hB2_norm
        · simp only [hix, ite_false, sub_zero] at hDiff ⊢
          push_cast at hDiff ⊢; linear_combination -hDiff + hB2_norm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left (Complex.ofReal_ne_zero.mpr hSumNe))
    -- Now prove `G.cK v₃ = 0` at `(i₀, j₀)` with ZERO leakage!
    have hij₀ : i₀ ≠ j₀ := fun h => hHij₀ (by rw [h, G.hH_diag j₀])
    have hsig_ij0 : sig i₀ + sig j₀ = 0 := hsig_flip i₀ j₀ hi₀_c hj₀_c hij₀ hHij₀
    have hDK2_ij0 : G.DK v₂ i₀ + G.DK v₂ j₀ = 0 := by
      rw [hDK2_sig i₀ hi₀_c, hDK2_sig j₀ hj₀_c]; linear_combination d₂ * hsig_ij0
    have hcK3_0 : G.cK v₃ = 0 := by
      have hP00 := congrFun (congrFun (G.hProd00 v₁ v₂ v₃ hONB) i₀) j₀
      have hP11 := congrFun (congrFun (G.hProd11 v₁ v₂ v₃ hONB) i₀) j₀
      have hA00 := congrFun (congrFun (G.hAnti00 v₁ v₂ v₃ hONB) i₀) j₀
      have hE1E2 : (G.E v₁ * G.E v₂) i₀ j₀ = (G.A v₁ * G.A v₂) i₀ j₀ - G.A v₁ i₀ j₀ * (G.DK v₂ j₀ : ℂ) := by
        rw [hE1_eq, hE2_eq]
        have hExp : (Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) - G.A v₁) *
            (Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) - G.A v₂) =
            Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) * Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) -
            Matrix.diagonal (fun k => (G.DK v₁ k : ℂ)) * G.A v₂ -
            G.A v₁ * Matrix.diagonal (fun k => (G.DK v₂ k : ℂ)) + G.A v₁ * G.A v₂ := by noncomm_ring
        rw [hExp]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, hij₀, ite_false,
          hDK1_c i₀ hi₀_c, Complex.ofReal_zero, zero_mul, sub_zero, zero_sub]
        ring
      have hBcomm0 : ((G.B v₁)ᴴ * G.B v₂ - G.B v₂ * (G.B v₁)ᴴ) i₀ j₀ = 0 := by
        rw [hB1_diag]
        have hH : (Matrix.diagonal (G.DB v₁))ᴴ = Matrix.diagonal (fun k => star (G.DB v₁ k)) := by
          ext u v; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases h : v = u
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [hH]
        simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
          hDB1_c i₀ hi₀_c, hDB1_c j₀ hj₀_c]
        ring
      have hK3_lhs : G.A v₃ i₀ j₀ + G.E v₃ i₀ j₀ = (G.cK v₃ : ℂ) * H i₀ j₀ := by
        have hK := congrFun (congrFun (G.hK v₃) i₀) j₀
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
          Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, Matrix.neg_apply,
          sub_neg_eq_add, hij₀, ite_false, zero_add, smul_eq_mul] at hK
        linear_combination hK
      have hSum1 : (G.A v₁ * G.A v₂) i₀ j₀ = G.A v₁ i₀ j₀ * (((d₂ / 2 : ℝ) : ℂ) * (sig j₀ : ℂ)) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j₀]
        · rw [hA2_even_all j₀ j₀ hj₀_c (by intro h0; exact hDK2_ne j₀ hj₀_c (by linarith))]; simp
        · intro x _ hxj
          by_cases hA1 : G.A v₁ i₀ x = 0
          · rw [hA1, zero_mul]
          · have hDx := hA1_antiDK2 i₀ x hi₀_c
            have hDx0 : G.DK v₂ i₀ + G.DK v₂ x = 0 :=
              Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (by exact_mod_cast hDx)).resolve_right hA1)
            have hSumNe : G.DK v₂ j₀ + G.DK v₂ x ≠ 0 := by
              have hEq : G.DK v₂ x = G.DK v₂ j₀ := by linarith
              rw [hEq]; exact fun h0 => hDK2_ne j₀ hj₀_c (by linarith)
            have hA2jx : G.A v₂ j₀ x = 0 := by
              rw [hA2_even_all j₀ x hj₀_c hSumNe, if_neg (Ne.symm hxj)]
            have hA2xj : G.A v₂ x j₀ = 0 := by
              have hSym : G.A v₂ x j₀ = star (G.A v₂ j₀ x) := by
                simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (G.A_herm v₂).eq x) j₀).symm
              rw [hSym, hA2jx, star_zero]
            rw [hA2xj, mul_zero]
        · intro h0; exact (h0 (Finset.mem_univ j₀)).elim
      have hSum2 : (G.A v₂ * G.A v₁) i₀ j₀ = (((d₂ / 2 : ℝ) : ℂ) * (sig i₀ : ℂ)) * G.A v₁ i₀ j₀ := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
        · rw [hA2_even_all i₀ i₀ hi₀_c (by intro h0; exact hDK2_ne i₀ hi₀_c (by linarith))]; simp
        · intro x _ hxi
          by_cases hA1 : G.A v₁ x j₀ = 0
          · rw [hA1, mul_zero]
          · have hA1' : G.A v₁ j₀ x ≠ 0 := fun h0 => hA1 (by
              have hSym : G.A v₁ x j₀ = star (G.A v₁ j₀ x) := by
                simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (G.A_herm v₁).eq x) j₀).symm
              rw [hSym, h0, star_zero])
            have hDx := hA1_antiDK2 j₀ x hj₀_c
            have hDx0 : G.DK v₂ j₀ + G.DK v₂ x = 0 :=
              Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (by exact_mod_cast hDx)).resolve_right hA1')
            have hSumNe : G.DK v₂ i₀ + G.DK v₂ x ≠ 0 := by
              have hEq : G.DK v₂ x = G.DK v₂ i₀ := by linarith
              rw [hEq]; exact fun h0 => hDK2_ne i₀ hi₀_c (by linarith)
            have hA2ix : G.A v₂ i₀ x = 0 := by
              rw [hA2_even_all i₀ x hi₀_c hSumNe, if_neg (Ne.symm hxi)]
            rw [hA2ix, zero_mul]
        · intro h0; exact (h0 (Finset.mem_univ i₀)).elim
      have hRHS0 : (G.A v₁ * G.A v₂) i₀ j₀ - (G.A v₂ * G.A v₁) i₀ j₀ - G.A v₁ i₀ j₀ * (G.DK v₂ j₀ : ℂ) = 0 := by
        rw [hSum1, hSum2, hDK2_sig j₀ hj₀_c]
        have hSigC : (sig i₀ : ℂ) + (sig j₀ : ℂ) = 0 := by exact_mod_cast hsig_ij0
        push_cast; linear_combination -(d₂ : ℂ) / 2 * G.A v₁ i₀ j₀ * hSigC
      have hIC : Complex.I * ((G.cK v₃ : ℂ) * H i₀ j₀) = 0 := by
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply] at hP00 hP11 hA00 hBcomm0
        linear_combination -hP00 - hP11 + hA00 + hE1E2 + hBcomm0 - Complex.I * hK3_lhs + hRHS0
      have hSc := (mul_eq_zero.mp hIC).resolve_left Complex.I_ne_zero
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hSc).resolve_right hHij₀)
    -- Show `(G.b v₃).im = 0` from `G.hProd01 v₁ v₂ v₃` at `(i₀, j₀)` and `(j₀, i₀)`!
    have hb3_im : (G.b v₃).im = 0 := by
      have hB3_eq : ∀ a b, compOf H G.hH_herm a = c → compOf H G.hH_herm b = c →
          sig a + sig b = 0 →
          G.b v₃ * H a b = (y₂ : ℂ) * G.A v₁ a b - (y₁ : ℂ) * G.A v₂ a b := by
        intro a b ha hb hsig_ab
        have hab : a ≠ b := fun h => by subst h; have := hsig2 a; nlinarith
        have hP := congrFun (congrFun (G.hProd01 v₁ v₂ v₃ hONB) a) b
        rw [hB1_diag, hE2_eq, Matrix.mul_sub] at hP
        have hA1B2 : (G.A v₁ * G.B v₂) a b = Complex.I * (y₂ : ℂ) * G.A v₁ a b := by
          rw [Matrix.mul_apply, Finset.sum_eq_single b]
          · rw [G.hB v₂, hb2]; simp [G.hH_diag b, hDB2_c b hb]; ring
          · intro x _ hxb
            by_cases hxc : compOf H G.hH_herm x = c
            · rw [G.hB v₂, hb2]; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
                hxb, ite_false, zero_add, smul_eq_mul]
              by_cases hH0 : H x b = 0
              · simp [hH0]
              · have hFlip := hsig_flip x b hxc hb hxb hH0
                have hSigax : sig a = sig x := by linarith
                have hSumNe : G.DK v₂ a + G.DK v₂ x ≠ 0 := by
                  rw [hDK2_sig a ha, hDK2_sig x hxc, ← hSigax]
                  have := hsig2 a
                  intro h0
                  have hSig_ne : sig a ≠ 0 := fun hs => by rw [hs] at this; norm_num at this
                  have hP : 2 * d₂ * sig a = 0 := by linarith
                  exact mul_ne_zero (mul_ne_zero (by norm_num) hd₂_pos.ne') hSig_ne hP
                have hA0 : G.A v₁ a x = 0 :=
                  (mul_eq_zero.mp (by exact_mod_cast hA1_antiDK2 a x ha)).resolve_left
                    (Complex.ofReal_ne_zero.mpr hSumNe)
                rw [hA0, zero_mul]
            · have hB0 : G.B v₂ x b = 0 := by
                rw [G.hB v₂]; simp [hxb, H_eq_zero_across_comp H G.hH_herm (hb.symm ▸ hxc)]
              rw [hB0, mul_zero]
          · intro h0; exact (h0 (Finset.mem_univ b)).elim
        have hB3ab : G.B v₃ a b = G.b v₃ * H a b := by rw [G.hB v₃]; simp [hab]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
          hab, ite_false, zero_sub, hDB1_c a ha, hz1_eq, hA1B2, hB3ab] at hP
        have hEqI : Complex.I * (G.b v₃ * H a b - ((y₂ : ℂ) * G.A v₁ a b - (y₁ : ℂ) * G.A v₂ a b)) = 0 := by
          linear_combination -hP
        exact sub_eq_zero.mp ((mul_eq_zero.mp hEqI).resolve_left Complex.I_ne_zero)
      have h1 := hB3_eq i₀ j₀ hi₀_c hj₀_c hsig_ij0
      have h2 := congrArg star (hB3_eq j₀ i₀ hj₀_c hi₀_c (by linarith))
      have hHsym : star (H j₀ i₀) = H i₀ j₀ := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun G.hH_herm.eq i₀) j₀
      have hA1s : star (G.A v₁ j₀ i₀) = G.A v₁ i₀ j₀ := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (G.A_herm v₁).eq i₀) j₀
      have hA2s : star (G.A v₂ j₀ i₀) = G.A v₂ i₀ j₀ := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (G.A_herm v₂).eq i₀) j₀
      simp only [star_sub, star_mul', hHsym, hA1s, hA2s, Complex.star_def, Complex.conj_ofReal] at h2
      have hDiff : (G.b v₃ - (starRingEnd ℂ) (G.b v₃)) * H i₀ j₀ = 0 := by linear_combination h1 - h2
      have hSc := (mul_eq_zero.mp hDiff).resolve_right hHij₀
      have hIm := congrArg Complex.im hSc
      simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at hIm
      linarith
    exact ⟨hcK3_0, hb3_im, d₂, sig, y₂, hd₂_pos, hsig2, hsig_flip,
      fun i hi => ⟨hDK2_sig i hi, hDB2_c i hi⟩⟩

/-- **Global Commuting Normal `B₁, B₂` in Case 2 (`b v₁ = 0, b v₂ = r > 0`):**
Across the ENTIRE mediator space `M` (all non-isolated AND isolated components!),
`G.B v₁` and `G.B v₂` are commuting normal matrices! -/
theorem r3_rank1_B1_B2_commuting_normal
    {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (G : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : G.cK v₁ = 0) (hc2 : G.cK v₂ = 0)
    (r : ℝ) (hr : 0 < r) (hb1 : G.b v₁ = 0) (hb2 : G.b v₂ = (r : ℂ)) :
    G.B v₁ * (G.B v₁)ᴴ = (G.B v₁)ᴴ * G.B v₁ ∧
    G.B v₂ * (G.B v₂)ᴴ = (G.B v₂)ᴴ * G.B v₂ ∧
    G.B v₁ * G.B v₂ = G.B v₂ * G.B v₁ := by
  have hb2_ne : G.b v₂ ≠ 0 := by rw [hb2]; exact Complex.ofReal_ne_zero.mpr hr.ne'
  have hB1_diag : G.B v₁ = Matrix.diagonal (G.DB v₁) := by rw [G.hB v₁, hb1, zero_smul, add_zero]
  have hB1_norm : G.B v₁ * (G.B v₁)ᴴ = (G.B v₁)ᴴ * G.B v₁ := by
    rw [hB1_diag]
    have hH : (Matrix.diagonal (G.DB v₁))ᴴ = Matrix.diagonal (fun k => star (G.DB v₁ k)) := by
      ext u v; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : v = u
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext u v; simp only [Matrix.diagonal_apply]; by_cases h : u = v <;> simp [h, mul_comm]
  -- On every edge `H a b ≠ 0`: `DB v₁ a = DB v₁ b` AND `(DB v₂ a).im = (DB v₂ b).im`!
  have hEdge : ∀ a b, a ≠ b → H a b ≠ 0 →
      G.DB v₁ a = G.DB v₁ b ∧ (G.DB v₂ a).im = (G.DB v₂ b).im := by
    intro a b hab hHab
    let c := compOf H G.hH_herm a
    have ha : compOf H G.hH_herm a = c := rfl
    have hb : compOf H G.hH_herm b = c :=
      ((compOf_eq_iff H G.hH_herm a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)).symm
    obtain ⟨_, z₁, hz₁⟩ := r3_rank1_comp_DK1_zero_DB1_const G v₁ v₂ v₃ hONB hc1 hc2 hb1 hb2_ne c a b ha hb hHab
    refine ⟨(hz₁ a ha).trans (hz₁ b hb).symm, ?_⟩
    rcases r3_rank1_subcaseB2_structure G v₁ v₂ v₃ hONB hc1 hc2 r hr hb1 hb2 c a b ha hb hHab with
      ⟨_, y₂, hy₂⟩ | ⟨_, _, _, _, y₂, _, _, _, hy₂⟩
    · exact (hy₂ a ha).trans (hy₂ b hb).symm
    · rw [(hy₂ a ha).2, (hy₂ b hb).2]
  have hB1B2_comm : G.B v₁ * G.B v₂ = G.B v₂ * G.B v₁ := by
    rw [hB1_diag, G.hB v₂, hb2]
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp; ring
    · simp only [hab, ite_false, zero_add]
      by_cases hHab : H a b = 0
      · simp [hHab]
      · rw [(hEdge a b hab hHab).1]; ring
  have hB2_norm : G.B v₂ * (G.B v₂)ᴴ = (G.B v₂)ᴴ * G.B v₂ := by
    -- Write `B₂ = Heff + i Y₂` where `Heff = diag(Re DB₂) + r H` (Hermitian) and `Y₂ = diag(Im DB₂)` (Hermitian);
    -- `[Heff, Y₂] = 0` by `(hEdge a b).2`, hence `B₂` is normal!
    let Heff : CMatrix M M := Matrix.diagonal (fun k => ((G.DB v₂ k).re : ℂ)) + (r : ℂ) • H
    let Y₂ : CMatrix M M := Matrix.diagonal (fun k => ((G.DB v₂ k).im : ℂ))
    have hB2_split : G.B v₂ = Heff + Complex.I • Y₂ := by
      rw [G.hB v₂, hb2]; ext x y
      simp only [Heff, Y₂, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy; simp only [ite_true, G.hH_diag x, mul_zero, add_zero]; apply Complex.ext <;> simp
      · simp [hxy]
    have hHeff_h : Heff.IsHermitian := by
      ext x y; simp only [Heff, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hH := congrFun (congrFun G.hH_herm.eq x) y
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hH
      rw [hH]; by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h]
    have hY2_h : Y₂.IsHermitian := by
      ext x y; simp only [Y₂, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : y = x
      · subst h; simp
      · simp [h, Ne.symm h]
    have hCommHY : Heff * Y₂ = Y₂ * Heff := by
      ext a b
      simp only [Heff, Y₂, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp; ring
      · simp only [hab, ite_false, zero_add]
        by_cases hHab : H a b = 0
        · simp [hHab]
        · rw [(hEdge a b hab hHab).2]; ring
    have hB2H : (G.B v₂)ᴴ = Heff - Complex.I • Y₂ := by
      rw [hB2_split, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hHeff_h.eq, hY2_h.eq,
        Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
    rw [hB2H, hB2_split]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, hCommHY]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  exact ⟨hB1_norm, hB2_norm, hB1B2_comm⟩

/-- **Case 3 (`rank_ℝ(b|_P) = 2`) Affine Representation & Global Commuting Normal `B₁, B₂`:**
When `F.cK v₁ = F.cK v₂ = 0` and `(F.b v₁ * star (F.b v₂)).im ≠ 0`:
1. On EVERY non-isolated component `c`, `F.B v₁|_c = z₁ I + b₁ (diag α + H|_c)` and
   `F.B v₂|_c = z₂ I + b₂ (diag α + H|_c)` for a SINGLE real diagonal `α : M → ℝ`, AND
2. `F.B v₁` and `F.B v₂` are GLOBALLY commuting normal matrices on ALL of `M`! -/
theorem r3_rank2_B1_B2_affine_and_commuting_normal
    {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0)
    (hRank2 : (F.b v₁ * star (F.b v₂)).im ≠ 0) :
    (∀ (c : GraphComp H F.hH_herm) (i₀ j₀ : M),
      compOf H F.hH_herm i₀ = c → compOf H F.hH_herm j₀ = c → H i₀ j₀ ≠ 0 →
      ∃ (z₁ z₂ : ℂ) (α : M → ℝ),
        ∀ i, compOf H F.hH_herm i = c →
          F.DB v₁ i = z₁ + F.b v₁ * (α i : ℂ) ∧ F.DB v₂ i = z₂ + F.b v₂ * (α i : ℂ)) ∧
    (F.B v₁ * (F.B v₁)ᴴ = (F.B v₁)ᴴ * F.B v₁ ∧
     F.B v₂ * (F.B v₂)ᴴ = (F.B v₂)ᴴ * F.B v₂ ∧
     F.B v₁ * F.B v₂ = F.B v₂ * F.B v₁) := by
  have hb1_ne : F.b v₁ ≠ 0 := fun h => hRank2 (by simp [h])
  have hb2_ne : F.b v₂ ≠ 0 := fun h => hRank2 (by simp [h])
  -- On every edge `H a b ≠ 0`, `DB v₁ a - DB v₁ b = α_ab * b₁` and `DB v₂ a - DB v₂ b = α_ab * b₂` with SAME real `α_ab`!
  have hEdge_collin : ∀ a b, a ≠ b → H a b ≠ 0 →
      ∃ t : ℝ, F.DB v₁ a - F.DB v₁ b = (t : ℂ) * F.b v₁ ∧ F.DB v₂ a - F.DB v₂ b = (t : ℂ) * F.b v₂ := by
    intro a b hab hHab
    have hDKa := r3_rank2_kill_Splus F v₁ v₂ v₃ hONB hc1 hc2 hRank2 a b hab hHab
    have hHba : H b a ≠ 0 := fun h0 => hHab (by
      have hSym : H a b = star (H b a) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun F.hH_herm.eq a) b).symm
      rw [hSym, h0, star_zero])
    have hDKb := r3_rank2_kill_Splus F v₁ v₂ v₃ hONB hc1 hc2 hRank2 b a hab.symm hHba
    have hIm0 : ∀ x y : ℝ,
        (((x : ℂ) * (F.DB v₁ a - F.DB v₁ b) + (y : ℂ) * (F.DB v₂ a - F.DB v₂ b)) *
         star ((x : ℂ) * F.b v₁ + (y : ℂ) * F.b v₂)).im = 0 := by
      intro x y
      let w := x • v₁ + y • v₂
      have hcw : F.cK w = 0 := by simp [w, hc1, hc2]
      have hRes := (F.lemma_R2_1_edge_phase_identity w hcw a b hab).2.2 hHab
      have hDKw : F.DK w a + F.DK w b = 0 := by
        simp [w, hDKa.1, hDKa.2, hDKb.1, hDKb.2]
      rw [hDKw, zero_pow (by norm_num), mul_zero] at hRes
      have hβ0 : ((F.DB w a - F.DB w b) * star (F.b w)).im = 0 := by nlinarith
      have hEq : F.DB w a - F.DB w b = (x : ℂ) * (F.DB v₁ a - F.DB v₁ b) + (y : ℂ) * (F.DB v₂ a - F.DB v₂ b) := by
        simp only [w, map_add, map_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul]; ring
      have hbEq : F.b w = (x : ℂ) * F.b v₁ + (y : ℂ) * F.b v₂ := by
        simp only [w, map_add, map_smul, Complex.real_smul]
      rwa [hEq, hbEq] at hβ0
    have h10 := hIm0 1 0; simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero] at h10
    have h01 := hIm0 0 1; simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, zero_add] at h01
    have h11 := hIm0 1 1; simp only [Complex.ofReal_one, one_mul] at h11
    have hm11 := hIm0 (-1) 1; simp only [Complex.ofReal_neg, Complex.ofReal_one, one_mul] at hm11
    -- Express `Δ₁ = t₁ b₁` and `Δ₂ = t₂ b₂` with `t₁, t₂ ∈ ℝ`!
    let t₁ : ℝ := ((F.DB v₁ a - F.DB v₁ b) * star (F.b v₁)).re / Complex.normSq (F.b v₁)
    let t₂ : ℝ := ((F.DB v₂ a - F.DB v₂ b) * star (F.b v₂)).re / Complex.normSq (F.b v₂)
    have hNS1 : 0 < Complex.normSq (F.b v₁) := Complex.normSq_pos.mpr hb1_ne
    have hNS2 : 0 < Complex.normSq (F.b v₂) := Complex.normSq_pos.mpr hb2_ne
    have hΔ1 : F.DB v₁ a - F.DB v₁ b = (t₁ : ℂ) * F.b v₁ := by
      have hReal : (F.DB v₁ a - F.DB v₁ b) * star (F.b v₁) =
          (((F.DB v₁ a - F.DB v₁ b) * star (F.b v₁)).re : ℂ) := Complex.ext rfl (by simpa [Complex.star_def] using h10)
      have hMul : ((F.DB v₁ a - F.DB v₁ b) - (t₁ : ℂ) * F.b v₁) * star (F.b v₁) = 0 := by
        rw [sub_mul, mul_assoc, hReal]
        have hN : F.b v₁ * star (F.b v₁) = (Complex.normSq (F.b v₁) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
        rw [hN]; dsimp only [t₁]
        have hNSc : ((Complex.normSq (F.b v₁) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNS1.ne'
        push_cast; field_simp [hNSc]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_right (star_ne_zero.mpr hb1_ne))
    have hΔ2 : F.DB v₂ a - F.DB v₂ b = (t₂ : ℂ) * F.b v₂ := by
      have hReal : (F.DB v₂ a - F.DB v₂ b) * star (F.b v₂) =
          (((F.DB v₂ a - F.DB v₂ b) * star (F.b v₂)).re : ℂ) := Complex.ext rfl (by simpa [Complex.star_def] using h01)
      have hMul : ((F.DB v₂ a - F.DB v₂ b) - (t₂ : ℂ) * F.b v₂) * star (F.b v₂) = 0 := by
        rw [sub_mul, mul_assoc, hReal]
        have hN : F.b v₂ * star (F.b v₂) = (Complex.normSq (F.b v₂) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
        rw [hN]; dsimp only [t₂]
        have hNSc : ((Complex.normSq (F.b v₂) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNS2.ne'
        push_cast; field_simp [hNSc]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_right (star_ne_zero.mpr hb2_ne))
    -- From `h11 - hm11`, `(t₁ - t₂) * (b₁ * star b₂).im = 0`, hence `t₁ = t₂`!
    have hCross : ((F.DB v₁ a - F.DB v₁ b) * star (F.b v₂) + (F.DB v₂ a - F.DB v₂ b) * star (F.b v₁)).im = 0 := by
      have hE1 : (((F.DB v₁ a - F.DB v₁ b) + (F.DB v₂ a - F.DB v₂ b)) * (star (F.b v₁) + star (F.b v₂))).im =
          ((F.DB v₁ a - F.DB v₁ b) * star (F.b v₁)).im + ((F.DB v₂ a - F.DB v₂ b) * star (F.b v₂)).im +
          ((F.DB v₁ a - F.DB v₁ b) * star (F.b v₂) + (F.DB v₂ a - F.DB v₂ b) * star (F.b v₁)).im := by
        have hEq : ((F.DB v₁ a - F.DB v₁ b) + (F.DB v₂ a - F.DB v₂ b)) * (star (F.b v₁) + star (F.b v₂)) =
            (F.DB v₁ a - F.DB v₁ b) * star (F.b v₁) + (F.DB v₂ a - F.DB v₂ b) * star (F.b v₂) +
            ((F.DB v₁ a - F.DB v₁ b) * star (F.b v₂) + (F.DB v₂ a - F.DB v₂ b) * star (F.b v₁)) := by ring
        rw [hEq, Complex.add_im, Complex.add_im]
      rw [Complex.star_def] at hE1 ⊢
      have h10' : ((F.DB v₁ a - F.DB v₁ b) * (starRingEnd ℂ) (F.b v₁)).im = 0 := h10
      have h01' : ((F.DB v₂ a - F.DB v₂ b) * (starRingEnd ℂ) (F.b v₂)).im = 0 := h01
      have h11' : (((F.DB v₁ a - F.DB v₁ b) + (F.DB v₂ a - F.DB v₂ b)) *
          ((starRingEnd ℂ) (F.b v₁) + (starRingEnd ℂ) (F.b v₂))).im = 0 := by
        simpa [map_add] using h11
      linarith
    rw [hΔ1, hΔ2] at hCross
    have hS : (F.b v₂ * star (F.b v₁)).im = -(F.b v₁ * star (F.b v₂)).im := by
      have h1 : (starRingEnd ℂ) (F.b v₁ * star (F.b v₂)) = F.b v₂ * star (F.b v₁) := by simp [mul_comm]
      rw [← h1, Complex.conj_im]
    have hRealIm : ∀ (s : ℝ) (z : ℂ), ((s : ℂ) * z).im = s * z.im := fun s z => by simp
    rw [mul_assoc, mul_assoc, Complex.add_im, hRealIm, hRealIm, hS] at hCross
    have hDiff0 : (t₁ - t₂) * (F.b v₁ * star (F.b v₂)).im = 0 := by linarith
    have htEq : t₁ = t₂ := sub_eq_zero.mp ((mul_eq_zero.mp hDiff0).resolve_right hRank2)
    exact ⟨t₁, hΔ1, htEq ▸ hΔ2⟩
  -- Part 1: On every non-isolated component `c`, `DB v₁ i = z₁ + b₁ * α i` and `DB v₂ i = z₂ + b₂ * α i`!
  have hAff : ∀ (c : GraphComp H F.hH_herm) (i₀ j₀ : M),
      compOf H F.hH_herm i₀ = c → compOf H F.hH_herm j₀ = c → H i₀ j₀ ≠ 0 →
      ∃ (z₁ z₂ : ℂ) (α : M → ℝ),
        ∀ i, compOf H F.hH_herm i = c →
          F.DB v₁ i = z₁ + F.b v₁ * (α i : ℂ) ∧ F.DB v₂ i = z₂ + F.b v₂ * (α i : ℂ) := by
    intro c i₀ _ hi₀_c _ _
    let α : M → ℝ := fun i => ((F.DB v₁ i - F.DB v₁ i₀) * star (F.b v₁)).re / Complex.normSq (F.b v₁)
    have hNS1 : 0 < Complex.normSq (F.b v₁) := Complex.normSq_pos.mpr hb1_ne
    have hEdge1 : ∀ a b, a ≠ b → H a b ≠ 0 →
        F.DB v₁ a - F.b v₁ * (α a : ℂ) = F.DB v₁ b - F.b v₁ * (α b : ℂ) := by
      intro a b hab hHab
      obtain ⟨t, ht1, _⟩ := hEdge_collin a b hab hHab
      have hα_diff : α a - α b = t := by
        dsimp only [α]
        have hSub : (F.DB v₁ a - F.DB v₁ i₀) - (F.DB v₁ b - F.DB v₁ i₀) = (t : ℂ) * F.b v₁ := by
          linear_combination ht1
        have hRe : ((F.DB v₁ a - F.DB v₁ i₀) * star (F.b v₁)).re -
            ((F.DB v₁ b - F.DB v₁ i₀) * star (F.b v₁)).re = t * Complex.normSq (F.b v₁) := by
          have h1 : (F.DB v₁ a - F.DB v₁ i₀) * star (F.b v₁) - (F.DB v₁ b - F.DB v₁ i₀) * star (F.b v₁) =
              ((t * Complex.normSq (F.b v₁) : ℝ) : ℂ) := by
            have hN : F.b v₁ * star (F.b v₁) = (Complex.normSq (F.b v₁) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
            push_cast; linear_combination star (F.b v₁) * hSub + (t : ℂ) * hN
          have := congrArg Complex.re h1
          simpa [Complex.sub_re] using this
        rw [div_sub_div_same, div_eq_iff hNS1.ne']; linarith
      have hα_c : (α a : ℂ) - (α b : ℂ) = (t : ℂ) := by exact_mod_cast hα_diff
      linear_combination ht1 - F.b v₁ * hα_c
    have hEdge2 : ∀ a b, a ≠ b → H a b ≠ 0 →
        F.DB v₂ a - F.b v₂ * (α a : ℂ) = F.DB v₂ b - F.b v₂ * (α b : ℂ) := by
      intro a b hab hHab
      obtain ⟨t, ht1, ht2⟩ := hEdge_collin a b hab hHab
      have hα_diff : α a - α b = t := by
        dsimp only [α]
        have hSub : (F.DB v₁ a - F.DB v₁ i₀) - (F.DB v₁ b - F.DB v₁ i₀) = (t : ℂ) * F.b v₁ := by
          linear_combination ht1
        have hRe : ((F.DB v₁ a - F.DB v₁ i₀) * star (F.b v₁)).re -
            ((F.DB v₁ b - F.DB v₁ i₀) * star (F.b v₁)).re = t * Complex.normSq (F.b v₁) := by
          have h1 : (F.DB v₁ a - F.DB v₁ i₀) * star (F.b v₁) - (F.DB v₁ b - F.DB v₁ i₀) * star (F.b v₁) =
              ((t * Complex.normSq (F.b v₁) : ℝ) : ℂ) := by
            have hN : F.b v₁ * star (F.b v₁) = (Complex.normSq (F.b v₁) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
            push_cast; linear_combination star (F.b v₁) * hSub + (t : ℂ) * hN
          have := congrArg Complex.re h1
          simpa [Complex.sub_re] using this
        rw [div_sub_div_same, div_eq_iff hNS1.ne']; linarith
      have hα_c : (α a : ℂ) - (α b : ℂ) = (t : ℂ) := by exact_mod_cast hα_diff
      linear_combination ht2 - F.b v₂ * hα_c
    refine ⟨F.DB v₁ i₀, F.DB v₂ i₀, α, fun i hi => ?_⟩
    have hα0 : α i₀ = 0 := by simp [α]
    have h1 := const_on_comp_of_edge_eq F.hH_herm (fun k => F.DB v₁ k - F.b v₁ * (α k : ℂ)) hEdge1 (hi.trans hi₀_c.symm)
    have h2 := const_on_comp_of_edge_eq F.hH_herm (fun k => F.DB v₂ k - F.b v₂ * (α k : ℂ)) hEdge2 (hi.trans hi₀_c.symm)
    simp only [hα0, Complex.ofReal_zero, mul_zero, sub_zero] at h1 h2
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  -- Part 2: Global commuting normal `B₁, B₂`!
  have hNormal_of : ∀ (w : Fin 3 → ℝ),
      (∀ a b, a ≠ b → H a b ≠ 0 → ∃ t : ℝ, F.DB w a - F.DB w b = (t : ℂ) * F.b w) →
      F.B w * (F.B w)ᴴ = (F.B w)ᴴ * F.B w := by
    intro w hCol
    -- Check entry `(a, b)` directly! Notice `B w` is block-diagonal across components,
    -- and on each component `c` containing `a`, `B w|_c = z_c I + b w * (diag α_c + H|_c)` is affine in Hermitian!
    -- Even faster: `B w * (B w)ᴴ - (B w)ᴴ * B w` entrywise!
    ext a b
    have h1 : ∀ u v, compOf H F.hH_herm u ≠ compOf H F.hH_herm v → F.B w u v = 0 := fun u v hne => by
      have huv : u ≠ v := fun h => hne (by rw [h])
      rw [F.hB w]; simp [huv, H_eq_zero_across_comp H F.hH_herm hne]
    by_cases hab_c : compOf H F.hH_herm a = compOf H F.hH_herm b
    · -- Both in the SAME component `c := compOf a`!
      by_cases hIso : ∀ x, x ≠ a → H a x = 0
      · -- `a` is isolated, so `b = a`!
        have hba : b = a := by
          have hR := (compOf_eq_iff H F.hH_herm a b).mp hab_c
          exact (Relation.ReflTransGen.cases_head hR).elim Eq.symm fun ⟨_, hStep, _⟩ =>
            (hStep.2 (hIso _ hStep.1.symm)).elim
        subst b
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hka : k = a
        · subst hka; ring
        · have hB1 : F.B w a k = 0 := by rw [F.hB w]; simp [Ne.symm hka, hIso k hka]
          have hHka : H k a = 0 := by
            have hSym : H k a = star (H a k) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun F.hH_herm.eq k) a).symm
            rw [hSym, hIso k hka, star_zero]
          have hB2 : F.B w k a = 0 := by rw [F.hB w]; simp [hka, hHka]
          rw [hB1, hB2]; simp
      · push_neg at hIso
        obtain ⟨j₀, hj₀a, hHaj₀⟩ := hIso
        -- On component `c = compOf a`, `F.DB w k - F.DB w a` is a REAL multiple of `F.b w`!
        -- Wait: just check `(B w * (B w)ᴴ) a b = ((B w)ᴴ * B w) a b` by reducing to `F.b w ≠ 0` (if `0`, diagonal)!
        by_cases hbw : F.b w = 0
        · have hBw : F.B w = Matrix.diagonal (F.DB w) := by rw [F.hB w, hbw, zero_smul, add_zero]
          rw [hBw]
          have hH : (Matrix.diagonal (F.DB w))ᴴ = Matrix.diagonal (fun k => star (F.DB w k)) := by
            ext u v; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
            by_cases h : v = u
            · subst h; simp
            · simp [h, Ne.symm h]
          rw [hH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          simp only [Matrix.diagonal_apply]; by_cases h : a = b <;> simp [h, mul_comm]
        · let αw : M → ℝ := fun k => ((F.DB w k - F.DB w a) * star (F.b w)).re / Complex.normSq (F.b w)
          have hNS : 0 < Complex.normSq (F.b w) := Complex.normSq_pos.mpr hbw
          have hEdgeW : ∀ u v, u ≠ v → H u v ≠ 0 →
              F.DB w u - F.b w * (αw u : ℂ) = F.DB w v - F.b w * (αw v : ℂ) := by
            intro u v huv hHuv
            obtain ⟨t, ht⟩ := hCol u v huv hHuv
            have hα_diff : αw u - αw v = t := by
              dsimp only [αw]
              have hSub : (F.DB w u - F.DB w a) - (F.DB w v - F.DB w a) = (t : ℂ) * F.b w := by linear_combination ht
              have hRe : ((F.DB w u - F.DB w a) * star (F.b w)).re -
                  ((F.DB w v - F.DB w a) * star (F.b w)).re = t * Complex.normSq (F.b w) := by
                have hM : (F.DB w u - F.DB w a) * star (F.b w) - (F.DB w v - F.DB w a) * star (F.b w) =
                    ((t * Complex.normSq (F.b w) : ℝ) : ℂ) := by
                  have hN : F.b w * star (F.b w) = (Complex.normSq (F.b w) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
                  push_cast; linear_combination star (F.b w) * hSub + (t : ℂ) * hN
                have := congrArg Complex.re hM
                simpa [Complex.sub_re] using this
              rw [div_sub_div_same, div_eq_iff hNS.ne']; linarith
            have hαc : (αw u : ℂ) - (αw v : ℂ) = (t : ℂ) := by exact_mod_cast hα_diff
            linear_combination ht - F.b w * hαc
          have hDBw_c : ∀ k, compOf H F.hH_herm k = compOf H F.hH_herm a →
              F.DB w k = F.DB w a + F.b w * (αw k : ℂ) := by
            intro k hk
            have hEq := const_on_comp_of_edge_eq F.hH_herm (fun x => F.DB w x - F.b w * (αw x : ℂ)) hEdgeW hk
            have hαa : αw a = 0 := by simp [αw]
            simp only [hαa, Complex.ofReal_zero, mul_zero, sub_zero] at hEq
            linear_combination hEq
          -- On `c := compOf a`, `B w|_c = z • 1 + b w • M₀` with `M₀` Hermitian, so normal!
          let c := compOf H F.hH_herm a
          let J := {k : M // compOf H F.hH_herm k = c}
          let M₀ : CMatrix J J := Matrix.diagonal (fun k : J => (αw k.1 : ℂ)) + Matrix.of (fun (u v : J) => H u.1 v.1)
          have hM₀_h : M₀.IsHermitian := by
            ext u v; simp only [M₀, Matrix.add_apply, Matrix.conjTranspose_apply,
              Matrix.diagonal_apply, Matrix.of_apply, star_add]
            have hH := congrFun (congrFun F.hH_herm.eq u.1) v.1
            simp only [Matrix.conjTranspose_apply] at hH
            rw [hH]; by_cases h : u = v
            · subst h; simp
            · simp [h, Ne.symm h]
          let BJ : CMatrix J J := F.DB w a • (1 : CMatrix J J) + F.b w • M₀
          have hBJ_eq : ∀ u v : J, F.B w u.1 v.1 = BJ u v := fun u v => by
            rw [F.hB w]
            simp only [BJ, M₀, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
              Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
            by_cases huv : u = v
            · subst huv; simp only [ite_true, F.hH_diag u.1, mul_zero, add_zero, mul_one, hDBw_c u.1 u.2]
            · have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
              simp [huv, huv']
          have hBJ_norm : BJ * BJᴴ = BJᴴ * BJ := by
            have hBJH : BJᴴ = star (F.DB w a) • (1 : CMatrix J J) + star (F.b w) • M₀ := by
              simp only [BJ, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
                Matrix.conjTranspose_one, hM₀_h.eq]
            rw [hBJH]
            simp only [BJ, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one]
            ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
          have hL : (F.B w * (F.B w)ᴴ) a b = (BJ * BJᴴ) ⟨a, rfl⟩ ⟨b, hab_c.symm⟩ := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
            have hS : ∑ k : M, F.B w a k * star (F.B w b k) =
                ∑ k ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c), F.B w a k * star (F.B w b k) := by
              symm; apply Finset.sum_subset (Finset.filter_subset _ _)
              intro k _ hk; rw [h1 a k (Ne.symm (by simpa using hk)), zero_mul]
            rw [hS, Finset.sum_subtype (p := fun y => compOf H F.hH_herm y = c)
              (Finset.univ.filter (fun y => compOf H F.hH_herm y = c)) (fun _ => by simp)]
            refine Finset.sum_congr rfl fun k _ => by rw [hBJ_eq ⟨a, rfl⟩ k, hBJ_eq ⟨b, hab_c.symm⟩ k]
          have hR : ((F.B w)ᴴ * F.B w) a b = (BJᴴ * BJ) ⟨a, rfl⟩ ⟨b, hab_c.symm⟩ := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
            have hS : ∑ k : M, star (F.B w k a) * F.B w k b =
                ∑ k ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c), star (F.B w k a) * F.B w k b := by
              symm; apply Finset.sum_subset (Finset.filter_subset _ _)
              intro k _ hk; rw [h1 k a (by simpa using hk), star_zero, zero_mul]
            rw [hS, Finset.sum_subtype (p := fun y => compOf H F.hH_herm y = c)
              (Finset.univ.filter (fun y => compOf H F.hH_herm y = c)) (fun _ => by simp)]
            refine Finset.sum_congr rfl fun k _ => by rw [hBJ_eq k ⟨a, rfl⟩, hBJ_eq k ⟨b, hab_c.symm⟩]
          rw [hL, hR, hBJ_norm]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hL0 : ∑ k : M, F.B w a k * star (F.B w b k) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hka : compOf H F.hH_herm k = compOf H F.hH_herm a
        · rw [h1 b k (fun h => hab_c (h.trans hka).symm), star_zero, mul_zero]
        · rw [h1 a k (Ne.symm hka), zero_mul]
      have hR0 : ∑ k : M, star (F.B w k a) * F.B w k b = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hka : compOf H F.hH_herm k = compOf H F.hH_herm a
        · rw [h1 k b (fun h => hab_c (hka.symm.trans h)), mul_zero]
        · rw [h1 k a hka, star_zero, zero_mul]
      rw [hL0, hR0]
  have hB1B2_comm : F.B v₁ * F.B v₂ = F.B v₂ * F.B v₁ := by
    ext a b
    have h1 : ∀ w u v, compOf H F.hH_herm u ≠ compOf H F.hH_herm v → F.B w u v = 0 := fun w u v hne => by
      have huv : u ≠ v := fun h => hne (by rw [h])
      rw [F.hB w]; simp [huv, H_eq_zero_across_comp H F.hH_herm hne]
    by_cases hab_c : compOf H F.hH_herm a = compOf H F.hH_herm b
    · by_cases hIso : ∀ x, x ≠ a → H a x = 0
      · have hba : b = a := by
          have hR := (compOf_eq_iff H F.hH_herm a b).mp hab_c
          exact (Relation.ReflTransGen.cases_head hR).elim Eq.symm fun ⟨_, hStep, _⟩ =>
            (hStep.2 (hIso _ hStep.1.symm)).elim
        subst b
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hka : k = a
        · subst hka; ring
        · have hB0 : ∀ w, F.B w a k = 0 := fun w => by rw [F.hB w]; simp [Ne.symm hka, hIso k hka]
          rw [hB0 v₁, hB0 v₂]; simp
      · push_neg at hIso
        obtain ⟨j₀, hj₀a, hHaj₀⟩ := hIso
        let c := compOf H F.hH_herm a
        have hj₀_c : compOf H F.hH_herm j₀ = c :=
          ((compOf_eq_iff H F.hH_herm a j₀).mpr (Relation.ReflTransGen.single ⟨hj₀a.symm, hHaj₀⟩)).symm
        obtain ⟨z₁, z₂, α, hα⟩ := hAff c a j₀ rfl hj₀_c hHaj₀
        let J := {k : M // compOf H F.hH_herm k = c}
        let M₀ : CMatrix J J := Matrix.diagonal (fun k : J => (α k.1 : ℂ)) + Matrix.of (fun (u v : J) => H u.1 v.1)
        let B1J : CMatrix J J := z₁ • (1 : CMatrix J J) + F.b v₁ • M₀
        let B2J : CMatrix J J := z₂ • (1 : CMatrix J J) + F.b v₂ • M₀
        have hB1J : ∀ u v : J, F.B v₁ u.1 v.1 = B1J u v := fun u v => by
          rw [F.hB v₁]
          simp only [B1J, M₀, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases huv : u = v
          · subst huv; simp [(hα u.1 u.2).1, F.hH_diag u.1]
          · have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h); simp [huv, huv']
        have hB2J : ∀ u v : J, F.B v₂ u.1 v.1 = B2J u v := fun u v => by
          rw [F.hB v₂]
          simp only [B2J, M₀, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases huv : u = v
          · subst huv; simp [(hα u.1 u.2).2, F.hH_diag u.1]
          · have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h); simp [huv, huv']
        have hC : B1J * B2J = B2J * B1J := by
          simp only [B1J, B2J, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
          ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        have hL : (F.B v₁ * F.B v₂) a b = (B1J * B2J) ⟨a, rfl⟩ ⟨b, hab_c.symm⟩ := by
          rw [Matrix.mul_apply]
          have hS : ∑ k : M, F.B v₁ a k * F.B v₂ k b =
              ∑ k ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c), F.B v₁ a k * F.B v₂ k b := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro k _ hk; rw [h1 v₁ a k (Ne.symm (by simpa using hk)), zero_mul]
          rw [hS, Finset.sum_subtype (p := fun y => compOf H F.hH_herm y = c)
            (Finset.univ.filter (fun y => compOf H F.hH_herm y = c)) (fun _ => by simp)]
          refine Finset.sum_congr rfl fun k _ => by rw [hB1J ⟨a, rfl⟩ k, hB2J k ⟨b, hab_c.symm⟩]
        have hR : (F.B v₂ * F.B v₁) a b = (B2J * B1J) ⟨a, rfl⟩ ⟨b, hab_c.symm⟩ := by
          rw [Matrix.mul_apply]
          have hS : ∑ k : M, F.B v₂ a k * F.B v₁ k b =
              ∑ k ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c), F.B v₂ a k * F.B v₁ k b := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro k _ hk; rw [h1 v₂ a k (Ne.symm (by simpa using hk)), zero_mul]
          rw [hS, Finset.sum_subtype (p := fun y => compOf H F.hH_herm y = c)
            (Finset.univ.filter (fun y => compOf H F.hH_herm y = c)) (fun _ => by simp)]
          refine Finset.sum_congr rfl fun k _ => by rw [hB2J ⟨a, rfl⟩ k, hB1J k ⟨b, hab_c.symm⟩]
        rw [hL, hR, hC]
    · simp only [Matrix.mul_apply]
      have hL0 : ∑ k : M, F.B v₁ a k * F.B v₂ k b = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hka : compOf H F.hH_herm k = compOf H F.hH_herm a
        · rw [h1 v₂ k b (fun h => hab_c (hka.symm.trans h)), mul_zero]
        · rw [h1 v₁ a k (Ne.symm hka), zero_mul]
      have hR0 : ∑ k : M, F.B v₂ a k * F.B v₁ k b = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hka : compOf H F.hH_herm k = compOf H F.hH_herm a
        · rw [h1 v₁ k b (fun h => hab_c (hka.symm.trans h)), mul_zero]
        · rw [h1 v₂ a k (Ne.symm hka), zero_mul]
      rw [hL0, hR0]
  exact ⟨hAff,
    hNormal_of v₁ (fun a b hab hHab => let ⟨t, ht1, _⟩ := hEdge_collin a b hab hHab; ⟨t, ht1⟩),
    hNormal_of v₂ (fun a b hab hHab => let ⟨t, _, ht2⟩ := hEdge_collin a b hab hHab; ⟨t, ht2⟩),
    hB1B2_comm⟩

end Case2Rank1CompReduction

/-! ### Section 4: Unified Basis-Free Joint-Eigenspace Master (`Case 2a` & `Case 3`)

For ANY `F : R3BlockFamily M H (-1)` with `cK v₁ = cK v₂ = 0` and globally commuting normal
`B v₁, B v₂`, proves with **100% zero cross-component leakage**:
1. `r3_joint_eigenspace_identities`: Every joint eigenvector `ψM` of `(B₁, B₂)` inside `ker K₁ ∩ ker K₂`
   satisfies `K_j (A_k ψM) = 0`, `B_j (A_k ψM) = ζ_j (A_k ψM)`, `(A₃ - E₃) ψM = 2 Im(ζ₁ star ζ₂) ψM`,
   `B₃ ψM = -i (ζ₂ A₁ ψM - ζ₁ A₂ ψM)`, `B_j (B₃ ψM) = ζ_j (B₃ ψM)`, and `B_j (K₃ ψM) = ζ_j (K₃ ψM)`.
2. `r3_commuting_B_comp_dichotomy`: On every non-isolated component `c` where `DK₁|_c = DK₂|_c = 0`,
   `B₁|_c = z₁ I + b₁ M₀`, `B₂|_c = z₂ I + b₂ M₀` (`b₁ ≠ 0 ∨ b₂ ≠ 0`), proves `K₃|_c = κ₃ I + cK₃ M₀`,
   `B₃|_c = z₃ I + b₃ M₀`, `|Spec(M₀)| = 2` (`(M₀ - λ₀ I)(M₀ - λ₁ I) = 0`), and the exact dichotomy:
   - **Subcase I (`cK v₃ = 0`):** `K₃|_c = 0` AND component-wise Pure-Choi on `c` (zero leakage of
     `A v, E v` out of `c`, and `restrictToComp c (A v), restrictToComp c (E v) ∈ InStrictB2L (restrictH c)`!),
   - **Subcase II (`cK v₃ ≠ 0`):** Exact Control D on `c` (`k₃(λ₁) = ±2, ζ₁(λ₁) = ζ₂(λ₁) = ζ₃(λ₁) = 0`,
     `k₃(λ₀) = 0`).
-/

section UnifiedJointEigenspaceMaster

/-- **Basis-Free Zero-Leakage Joint-Eigenspace Identities (`r = 3` Equatorial):**
Holds globally on ALL of `M` for any `ψM ∈ ker K₁ ∩ ker K₂` with `B₁ ψM = ζ₁ ψM, B₂ ψM = ζ₂ ψM`,
whenever `F.cK v₁ = F.cK v₂ = 0` and `B₁, B₂` are globally commuting normal matrices. -/
theorem r3_joint_eigenspace_identities
    {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0)
    (hB1_norm : F.B v₁ * (F.B v₁)ᴴ = (F.B v₁)ᴴ * F.B v₁)
    (hB2_norm : F.B v₂ * (F.B v₂)ᴴ = (F.B v₂)ᴴ * F.B v₂)
    (hB12_comm : F.B v₁ * F.B v₂ = F.B v₂ * F.B v₁)
    (ψM : M → ℂ) (ζ₁ ζ₂ : ℂ)
    (hK1 : Matrix.diagonal (fun k => (F.DK v₁ k : ℂ)) *ᵥ ψM = 0)
    (hK2 : Matrix.diagonal (fun k => (F.DK v₂ k : ℂ)) *ᵥ ψM = 0)
    (hB1 : F.B v₁ *ᵥ ψM = ζ₁ • ψM)
    (hB2 : F.B v₂ *ᵥ ψM = ζ₂ • ψM) :
    (F.B v₁ *ᵥ (F.A v₁ *ᵥ ψM) = ζ₁ • (F.A v₁ *ᵥ ψM) ∧
     F.B v₂ *ᵥ (F.A v₂ *ᵥ ψM) = ζ₂ • (F.A v₂ *ᵥ ψM) ∧
     F.B v₁ *ᵥ (F.A v₂ *ᵥ ψM) = ζ₁ • (F.A v₂ *ᵥ ψM) ∧
     F.B v₂ *ᵥ (F.A v₁ *ᵥ ψM) = ζ₂ • (F.A v₁ *ᵥ ψM)) ∧
    (Matrix.diagonal (fun k => (F.DK v₁ k : ℂ)) *ᵥ (F.A v₁ *ᵥ ψM) = 0 ∧
     Matrix.diagonal (fun k => (F.DK v₂ k : ℂ)) *ᵥ (F.A v₂ *ᵥ ψM) = 0 ∧
     Matrix.diagonal (fun k => (F.DK v₁ k : ℂ)) *ᵥ (F.A v₂ *ᵥ ψM) = 0 ∧
     Matrix.diagonal (fun k => (F.DK v₂ k : ℂ)) *ᵥ (F.A v₁ *ᵥ ψM) = 0) ∧
    (F.A v₃ - F.E v₃) *ᵥ ψM = ((2 * (ζ₁ * star ζ₂).im : ℝ) : ℂ) • ψM ∧
    F.B v₃ *ᵥ ψM = (-Complex.I) • (ζ₂ • (F.A v₁ *ᵥ ψM) - ζ₁ • (F.A v₂ *ᵥ ψM)) ∧
    (F.B v₁ *ᵥ (F.B v₃ *ᵥ ψM) = ζ₁ • (F.B v₃ *ᵥ ψM) ∧
     F.B v₂ *ᵥ (F.B v₃ *ᵥ ψM) = ζ₂ • (F.B v₃ *ᵥ ψM)) ∧
    (F.B v₁ *ᵥ ((F.A v₃ + F.E v₃) *ᵥ ψM) = ζ₁ • ((F.A v₃ + F.E v₃) *ᵥ ψM) ∧
     F.B v₂ *ᵥ ((F.A v₃ + F.E v₃) *ᵥ ψM) = ζ₂ • ((F.A v₃ + F.E v₃) *ᵥ ψM)) := by
  let K₁ : CMatrix M M := Matrix.diagonal (fun k => (F.DK v₁ k : ℂ))
  let K₂ : CMatrix M M := Matrix.diagonal (fun k => (F.DK v₂ k : ℂ))
  have hB1H : (F.B v₁)ᴴ *ᵥ ψM = star ζ₁ • ψM := normal_conjTranspose_eigenvector (F.B v₁) hB1_norm ζ₁ ψM hB1
  have hB2H : (F.B v₂)ᴴ *ᵥ ψM = star ζ₂ • ψM := normal_conjTranspose_eigenvector (F.B v₂) hB2_norm ζ₂ ψM hB2
  have hE1_eq : F.E v₁ = K₁ - F.A v₁ := by
    simpa [K₁, hc1] using F.eq_E_of_equatorial v₁
  have hE2_eq : F.E v₂ = K₂ - F.A v₂ := by
    simpa [K₂, hc2] using F.eq_E_of_equatorial v₂
  have hE1_ψ : F.E v₁ *ᵥ ψM = -(F.A v₁ *ᵥ ψM) := by
    rw [hE1_eq, Matrix.sub_mulVec, hK1, zero_sub]
  have hE2_ψ : F.E v₂ *ᵥ ψM = -(F.A v₂ *ᵥ ψM) := by
    rw [hE2_eq, Matrix.sub_mulVec, hK2, zero_sub]
  -- (1) `B_j *ᵥ (A_k *ᵥ ψM) = ζ_j • (A_k *ᵥ ψM)` via `normal_sq_mulVec_zero`:
  have hB1A1 : F.B v₁ *ᵥ (F.A v₁ *ᵥ ψM) = ζ₁ • (F.A v₁ *ᵥ ψM) := by
    have h := congrArg (fun X => X *ᵥ ψM) (F.hSq01 v₁); dsimp only at h
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB1, hE1_ψ,
      Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.zero_mulVec] at h
    exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)).symm
  have hB2A2 : F.B v₂ *ᵥ (F.A v₂ *ᵥ ψM) = ζ₂ • (F.A v₂ *ᵥ ψM) := by
    have h := congrArg (fun X => X *ᵥ ψM) (F.hSq01 v₂); dsimp only at h
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB2, hE2_ψ,
      Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.zero_mulVec] at h
    exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)).symm
  let N₁ : CMatrix M M := F.B v₁ - ζ₁ • (1 : CMatrix M M)
  let N₂ : CMatrix M M := F.B v₂ - ζ₂ • (1 : CMatrix M M)
  have hN1_norm : N₁ * N₁ᴴ = N₁ᴴ * N₁ := by
    dsimp only [N₁]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hB1_norm]
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hN12_comm : N₁ * N₂ = N₂ * N₁ := by
    dsimp only [N₁, N₂]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hB12_comm]
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hN1_A1 : N₁ *ᵥ (F.A v₁ *ᵥ ψM) = 0 := by
    dsimp only [N₁]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hB1A1, sub_self]
  have hN_sum : N₂ *ᵥ (F.A v₁ *ᵥ ψM) + N₁ *ᵥ (F.A v₂ *ᵥ ψM) = 0 := by
    have h := congrArg (fun X => X *ᵥ ψM) (F.hAnti01 v₁ v₂ v₃ hONB); dsimp only at h
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hB1, hB2, hE1_ψ, hE2_ψ,
      Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.zero_mulVec] at h
    ext i
    have hi := congrFun h i
    simp only [N₁, N₂, Pi.add_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi
  have hN1_sq_A2 : N₁ *ᵥ (N₁ *ᵥ (F.A v₂ *ᵥ ψM)) = 0 := by
    have h1 := congrArg (fun u => N₁ *ᵥ u) hN_sum; dsimp only at h1
    rw [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec, hN12_comm,
      ← Matrix.mulVec_mulVec, hN1_A1, Matrix.mulVec_zero, zero_add] at h1
    exact h1
  have hN1_A2 : N₁ *ᵥ (F.A v₂ *ᵥ ψM) = 0 :=
    normal_sq_mulVec_zero N₁ hN1_norm (F.A v₂ *ᵥ ψM) hN1_sq_A2
  have hN2_A1 : N₂ *ᵥ (F.A v₁ *ᵥ ψM) = 0 := by
    rw [hN1_A2, add_zero] at hN_sum; exact hN_sum
  have hB1A2 : F.B v₁ *ᵥ (F.A v₂ *ᵥ ψM) = ζ₁ • (F.A v₂ *ᵥ ψM) := by
    dsimp only [N₁] at hN1_A2
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hN1_A2
    exact sub_eq_zero.mp hN1_A2
  have hB2A1 : F.B v₂ *ᵥ (F.A v₁ *ᵥ ψM) = ζ₂ • (F.A v₁ *ᵥ ψM) := by
    dsimp only [N₂] at hN2_A1
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hN2_A1
    exact sub_eq_zero.mp hN2_A1
  -- (2) `K_j *ᵥ (A_k *ᵥ ψM) = 0`:
  have hK1' : K₁ *ᵥ ψM = 0 := hK1
  have hK2' : K₂ *ᵥ ψM = 0 := hK2
  have hK1A1 : K₁ *ᵥ (F.A v₁ *ᵥ ψM) = 0 := by
    have hEq := F.eq_diff_of_equatorial v₁
    rw [hE1_eq, hB1_norm, add_sub_cancel_right] at hEq
    have hMul : (K₁ - F.A v₁) * (K₁ - F.A v₁) - F.A v₁ * F.A v₁ =
        K₁ * K₁ - K₁ * F.A v₁ - F.A v₁ * K₁ := by noncomm_ring
    rw [hMul] at hEq
    have hv := congrArg (fun X => X *ᵥ ψM) hEq; dsimp only at hv
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hK1', Matrix.mulVec_zero,
      Matrix.zero_mulVec, zero_sub, sub_zero, neg_eq_zero] at hv
    exact hv
  have hK2A2 : K₂ *ᵥ (F.A v₂ *ᵥ ψM) = 0 := by
    have hEq := F.eq_diff_of_equatorial v₂
    rw [hE2_eq, hB2_norm, add_sub_cancel_right] at hEq
    have hMul : (K₂ - F.A v₂) * (K₂ - F.A v₂) - F.A v₂ * F.A v₂ =
        K₂ * K₂ - K₂ * F.A v₂ - F.A v₂ * K₂ := by noncomm_ring
    rw [hMul] at hEq
    have hv := congrArg (fun X => X *ᵥ ψM) hEq; dsimp only at hv
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hK2', Matrix.mulVec_zero,
      Matrix.zero_mulVec, zero_sub, sub_zero, neg_eq_zero] at hv
    exact hv
  have hAnti11 : (F.B v₁)ᴴ * F.B v₂ + F.E v₁ * F.E v₂ + ((F.B v₂)ᴴ * F.B v₁ + F.E v₂ * F.E v₁) = 0 := by
    have h1 := F.hProd11 v₁ v₂ v₃ hONB
    have h2 := F.hProd11 v₂ v₁ (-v₃) (isOrientedONB_swap_neg hONB)
    have hEm3 : F.E (-v₃) = -F.E v₃ := map_neg F.E v₃
    rw [h1, h2, hEm3, smul_neg, add_neg_cancel]
  have hK_sum : K₁ *ᵥ (F.A v₂ *ᵥ ψM) + K₂ *ᵥ (F.A v₁ *ᵥ ψM) = 0 := by
    have h00 := congrArg (fun X => X *ᵥ ψM) (F.hAnti00 v₁ v₂ v₃ hONB); dsimp only at h00
    have h11 := congrArg (fun X => X *ᵥ ψM) hAnti11; dsimp only at h11
    have hE12 : (F.E v₁ * F.E v₂) *ᵥ ψM = (F.A v₁ * F.A v₂) *ᵥ ψM - K₁ *ᵥ (F.A v₂ *ᵥ ψM) := by
      rw [← Matrix.mulVec_mulVec, hE2_ψ, Matrix.mulVec_neg, hE1_eq, Matrix.sub_mulVec,
        neg_sub, Matrix.mulVec_mulVec]
    have hE21 : (F.E v₂ * F.E v₁) *ᵥ ψM = (F.A v₂ * F.A v₁) *ᵥ ψM - K₂ *ᵥ (F.A v₁ *ᵥ ψM) := by
      rw [← Matrix.mulVec_mulVec, hE1_ψ, Matrix.mulVec_neg, hE2_eq, Matrix.sub_mulVec,
        neg_sub, Matrix.mulVec_mulVec]
    have hBB00 : (F.B v₁ * (F.B v₂)ᴴ + F.B v₂ * (F.B v₁)ᴴ) *ᵥ ψM =
        (ζ₁ * star ζ₂ + ζ₂ * star ζ₁) • ψM := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB2H, hB1H,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hB1, hB2, smul_smul, smul_smul, ← add_smul]
      congr 1; ring
    have hBB11 : ((F.B v₁)ᴴ * F.B v₂ + (F.B v₂)ᴴ * F.B v₁) *ᵥ ψM =
        (ζ₁ * star ζ₂ + ζ₂ * star ζ₁) • ψM := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB2, hB1,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hB1H, hB2H, smul_smul, smul_smul, ← add_smul]
      congr 1; ring
    ext m
    have h0m := congrFun h00 m
    have h1m := congrFun h11 m
    have hB0m := congrFun hBB00 m
    have hB1m := congrFun hBB11 m
    have hE12m := congrFun hE12 m
    have hE21m := congrFun hE21 m
    simp only [Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Matrix.zero_mulVec] at h0m h1m hB0m hB1m hE12m hE21m ⊢
    linear_combination h0m - h1m + hE12m + hE21m + hB1m - hB0m
  have hK1A2 : K₁ *ᵥ (F.A v₂ *ᵥ ψM) = 0 := by
    ext m
    have h1 := congrFun hK1A1 m
    have h3 := congrFun hK_sum m
    simp only [K₁, K₂, Matrix.mulVec_diagonal, Pi.add_apply, Pi.zero_apply] at h1 h3 ⊢
    have hSq : ((F.DK v₁ m : ℂ) ^ 2) * (F.A v₂ *ᵥ ψM) m = 0 := by
      linear_combination (F.DK v₁ m : ℂ) * h3 - (F.DK v₂ m : ℂ) * h1
    rcases mul_eq_zero.mp hSq with hD | hA
    · have hD0 : (F.DK v₁ m : ℂ) = 0 := eq_zero_of_pow_eq_zero hD
      rw [hD0, zero_mul]
    · rw [hA, mul_zero]
  have hK2A1 : K₂ *ᵥ (F.A v₁ *ᵥ ψM) = 0 := by
    rw [hK1A2, zero_add] at hK_sum; exact hK_sum
  -- (3) `(A₃ - E₃) *ᵥ ψM = 2 Im(ζ₁ star ζ₂) • ψM`:
  have hAE_diff : (F.A v₃ - F.E v₃) *ᵥ ψM = ((2 * (ζ₁ * star ζ₂).im : ℝ) : ℂ) • ψM := by
    have h00 := congrArg (fun X => X *ᵥ ψM) (F.hProd00 v₁ v₂ v₃ hONB); dsimp only at h00
    have h11 := congrArg (fun X => X *ᵥ ψM) (F.hProd11 v₁ v₂ v₃ hONB); dsimp only at h11
    have hE12 : (F.E v₁ * F.E v₂) *ᵥ ψM = (F.A v₁ * F.A v₂) *ᵥ ψM := by
      rw [← Matrix.mulVec_mulVec, hE2_ψ, Matrix.mulVec_neg, hE1_eq, Matrix.sub_mulVec,
        hK1A2, zero_sub, neg_neg, Matrix.mulVec_mulVec]
    have hB00 : (F.B v₁ * (F.B v₂)ᴴ) *ᵥ ψM = (ζ₁ * star ζ₂) • ψM := by
      rw [← Matrix.mulVec_mulVec, hB2H, Matrix.mulVec_smul, hB1, smul_smul]; congr 1; ring
    have hB11 : ((F.B v₁)ᴴ * F.B v₂) *ᵥ ψM = (star ζ₁ * ζ₂) • ψM := by
      rw [← Matrix.mulVec_mulVec, hB2, Matrix.mulVec_smul, hB1H, smul_smul]; congr 1; ring
    have hImDiff : ζ₁ * star ζ₂ - star ζ₁ * ζ₂ = Complex.I * ((2 * (ζ₁ * star ζ₂).im : ℝ) : ℂ) := by
      have hConj : star (ζ₁ * star ζ₂) = star ζ₁ * ζ₂ := by rw [star_mul', star_star]
      rw [← hConj]; apply Complex.ext <;> simp; ring
    ext m
    have h0m := congrFun h00 m
    have h1m := congrFun h11 m
    have hE12m := congrFun hE12 m
    have hB0m := congrFun hB00 m
    have hB1m := congrFun hB11 m
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at h0m h1m hB0m hB1m ⊢
    have hIC : Complex.I * ((F.A v₃ *ᵥ ψM) m - (F.E v₃ *ᵥ ψM) m) =
        Complex.I * (((2 * (ζ₁ * star ζ₂).im : ℝ) : ℂ) * ψM m) := by
      linear_combination -h0m + h1m - hE12m + hB0m - hB1m + hImDiff * ψM m
    exact mul_left_cancel₀ Complex.I_ne_zero hIC
  -- (4) `B₃ *ᵥ ψM = -i (ζ₂ A₁ ψM - ζ₁ A₂ ψM)`:
  have hB3_ψ : F.B v₃ *ᵥ ψM = (-Complex.I) • (ζ₂ • (F.A v₁ *ᵥ ψM) - ζ₁ • (F.A v₂ *ᵥ ψM)) := by
    have h := congrArg (fun X => X *ᵥ ψM) (F.hProd01 v₁ v₂ v₃ hONB); dsimp only at h
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB2, hE2_ψ,
      Matrix.mulVec_smul, Matrix.mulVec_neg, hB1A2, Matrix.smul_mulVec] at h
    ext m
    have hm := congrFun h m
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hm ⊢
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination Complex.I * hm + (F.B v₃ *ᵥ ψM) m * hI2
  -- (5) `B_j *ᵥ (B₃ *ᵥ ψM) = ζ_j • (B₃ *ᵥ ψM)`:
  have hB1B3 : F.B v₁ *ᵥ (F.B v₃ *ᵥ ψM) = ζ₁ • (F.B v₃ *ᵥ ψM) := by
    rw [hB3_ψ, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hB1A1, hB1A2]
    ext m; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hB2B3 : F.B v₂ *ᵥ (F.B v₃ *ᵥ ψM) = ζ₂ • (F.B v₃ *ᵥ ψM) := by
    rw [hB3_ψ, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hB2A1, hB2A2]
    ext m; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  -- (6) `B₁ *ᵥ ((A₃ + E₃) *ᵥ ψM) = ζ₁ • ((A₃ + E₃) *ᵥ ψM)` (and `B₂` by swap!):
  have hBK3_gen : ∀ (u₁ u₂ u₃ : Fin 3 → ℝ) (huONB : IsOrientedONB u₁ u₂ u₃)
      (z₁ z₂ : ℂ),
      F.B u₁ *ᵥ ψM = z₁ • ψM → F.B u₂ *ᵥ ψM = z₂ • ψM →
      (F.B u₁)ᴴ *ᵥ ψM = star z₁ • ψM → (F.B u₂)ᴴ *ᵥ ψM = star z₂ • ψM →
      (F.A u₃ - F.E u₃) *ᵥ ψM = ((2 * (z₁ * star z₂).im : ℝ) : ℂ) • ψM →
      F.B u₃ *ᵥ ψM = (-Complex.I) • (z₂ • (F.A u₁ *ᵥ ψM) - z₁ • (F.A u₂ *ᵥ ψM)) →
      F.B u₁ *ᵥ ((F.A u₃ + F.E u₃) *ᵥ ψM) = z₁ • ((F.A u₃ + F.E u₃) *ᵥ ψM) := by
    intro u₁ u₂ u₃ huONB z₁ z₂ hz1 hz2 hz1H hz2H hDiff hB3u
    have hu13 : IsOrientedONB u₁ u₃ (-u₂) := isOrientedONB_13m2 huONB
    have hP01 := congrArg (fun X => X *ᵥ ψM) (F.hProd01 u₁ u₃ (-u₂) hu13); dsimp only at hP01
    have hBm2 : F.B (-u₂) = -F.B u₂ := map_neg F.B u₂
    rw [hBm2, smul_neg, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.neg_mulVec, Matrix.smul_mulVec, hz2] at hP01
    have hA1sq : (F.A u₁ * F.A u₁) *ᵥ ψM = (1 - z₁ * star z₁) • ψM := by
      have hS := congrArg (fun X => X *ᵥ ψM) (F.hSq00 u₁); dsimp only at hS
      have hBB : (F.B u₁ * (F.B u₁)ᴴ) *ᵥ ψM = (z₁ * star z₁) • ψM := by
        rw [← Matrix.mulVec_mulVec, hz1H, Matrix.mulVec_smul, hz1, smul_smul]; congr 1; ring
      rw [huONB.1, Complex.ofReal_one, one_smul, Matrix.add_mulVec, hBB, Matrix.one_mulVec] at hS
      ext m
      have hm := congrFun hS m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm ⊢
      linear_combination hm
    have hA1A2 : (F.A u₁ * F.A u₂) *ᵥ ψM = Complex.I • (F.A u₃ *ᵥ ψM) - (z₁ * star z₂) • ψM := by
      have hP := congrArg (fun X => X *ᵥ ψM) (F.hProd00 u₁ u₂ u₃ huONB); dsimp only at hP
      have hBB : (F.B u₁ * (F.B u₂)ᴴ) *ᵥ ψM = (z₁ * star z₂) • ψM := by
        rw [← Matrix.mulVec_mulVec, hz2H, Matrix.mulVec_smul, hz1, smul_smul]; congr 1; ring
      rw [Matrix.add_mulVec, hBB, Matrix.smul_mulVec] at hP
      ext m
      have hm := congrFun hP m
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hm ⊢
      linear_combination hm
    let η : ℝ := (z₁ * star z₂).im
    have hA3_split : F.A u₃ *ᵥ ψM = ((1 / 2 : ℂ)) • ((F.A u₃ + F.E u₃) *ᵥ ψM) + (η : ℂ) • ψM := by
      ext m
      have hm := congrFun hDiff m
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hm ⊢
      push_cast at hm; linear_combination hm / 2
    have hE3_split : F.E u₃ *ᵥ ψM = ((1 / 2 : ℂ)) • ((F.A u₃ + F.E u₃) *ᵥ ψM) - (η : ℂ) • ψM := by
      ext m
      have hm := congrFun hDiff m
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hm ⊢
      push_cast at hm; linear_combination -hm / 2
    have hA1B3 : F.A u₁ *ᵥ (F.B u₃ *ᵥ ψM) =
        (-(z₁ / 2)) • ((F.A u₃ + F.E u₃) *ᵥ ψM) + (-Complex.I * z₂ + z₁ * (η : ℂ)) • ψM := by
      rw [hB3u, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA1sq, hA1A2, hA3_split]
      have hIm : Complex.I * (2 * (η : ℂ)) = z₁ * star z₂ - star z₁ * z₂ := by
        have hConj : star (z₁ * star z₂) = star z₁ * z₂ := by rw [star_mul', star_star]
        rw [← hConj]; apply Complex.ext <;> simp [η]; ring
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      ext m
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination
        (Complex.I * z₁ * ψM m) * hIm
        + (z₁ * ((1 / 2 : ℂ) * ((F.A u₃ + F.E u₃) *ᵥ ψM) m - (η : ℂ) * ψM m)) * hI2
    have hB1E3 : F.B u₁ *ᵥ (F.E u₃ *ᵥ ψM) =
        ((1 / 2 : ℂ)) • (F.B u₁ *ᵥ ((F.A u₃ + F.E u₃) *ᵥ ψM)) - ((η : ℂ) * z₁) • ψM := by
      rw [hE3_split, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hz1, smul_smul]
    rw [hA1B3, hB1E3] at hP01
    ext m
    have hm := congrFun hP01 m
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hm ⊢
    linear_combination 2 * hm
  have hB1K3 : F.B v₁ *ᵥ ((F.A v₃ + F.E v₃) *ᵥ ψM) = ζ₁ • ((F.A v₃ + F.E v₃) *ᵥ ψM) :=
    hBK3_gen v₁ v₂ v₃ hONB ζ₁ ζ₂ hB1 hB2 hB1H hB2H hAE_diff hB3_ψ
  have hB2K3 : F.B v₂ *ᵥ ((F.A v₃ + F.E v₃) *ᵥ ψM) = ζ₂ • ((F.A v₃ + F.E v₃) *ᵥ ψM) := by
    have hSwap := isOrientedONB_swap_neg hONB
    have hAm3 : F.A (-v₃) = -F.A v₃ := map_neg F.A v₃
    have hEm3 : F.E (-v₃) = -F.E v₃ := map_neg F.E v₃
    have hBm3 : F.B (-v₃) = -F.B v₃ := map_neg F.B v₃
    have hImFlip : (ζ₂ * star ζ₁).im = -(ζ₁ * star ζ₂).im := by
      have hC : star (ζ₁ * star ζ₂) = ζ₂ * star ζ₁ := by rw [star_mul', star_star]; ring
      rw [← hC, Complex.star_def, Complex.conj_im]
    have hDiff' : (F.A (-v₃) - F.E (-v₃)) *ᵥ ψM = ((2 * (ζ₂ * star ζ₁).im : ℝ) : ℂ) • ψM := by
      rw [hAm3, hEm3, hImFlip]
      ext m
      have hm := congrFun hAE_diff m
      simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul] at hm ⊢
      push_cast at hm ⊢; linear_combination -hm
    have hB3' : F.B (-v₃) *ᵥ ψM = (-Complex.I) • (ζ₁ • (F.A v₂ *ᵥ ψM) - ζ₂ • (F.A v₁ *ᵥ ψM)) := by
      rw [hBm3, Matrix.neg_mulVec, hB3_ψ]
      ext m; simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hRaw := hBK3_gen v₂ v₁ (-v₃) hSwap ζ₂ ζ₁ hB2 hB1 hB2H hB1H hDiff' hB3'
    rw [hAm3, hEm3] at hRaw
    ext m
    have hm := congrFun hRaw m
    have hAdd : ((-F.A v₃ + -F.E v₃) *ᵥ ψM) = -((F.A v₃ + F.E v₃) *ᵥ ψM) := by
      ext k; simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply]; ring
    rw [hAdd, Matrix.mulVec_neg] at hm
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hm ⊢
    linear_combination -hm
  exact ⟨⟨hB1A1, hB2A2, hB1A2, hB2A1⟩, ⟨hK1A1, hK2A2, hK1A2, hK2A1⟩,
    hAE_diff, hB3_ψ, ⟨hB1B3, hB2B3⟩, ⟨hB1K3, hB2K3⟩⟩

/-- Helper: exact scalar laws on a unit joint eigenvector `ψM` of `B v₁, B v₂, B v₃, A v₃ + E v₃`.
Extracted from `r3_commuting_B_comp_dichotomy` so every theorem stays well under 200k heartbeats. -/
lemma r3_joint_eigenspace_scalars {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    {v₁ v₂ v₃ : Fin 3 → ℝ} (hONB : IsOrientedONB v₁ v₂ v₃)
    (hB1_norm : F.B v₁ * (F.B v₁)ᴴ = (F.B v₁)ᴴ * F.B v₁)
    (hB2_norm : F.B v₂ * (F.B v₂)ᴴ = (F.B v₂)ᴴ * F.B v₂)
    (ψM : M → ℂ) (ζ₁ ζ₂ ζ₃ : ℂ) (k₃ : ℝ)
    (hψ_norm : ∑ x : M, star (ψM x) * ψM x = 1)
    (hB1_ψM : F.B v₁ *ᵥ ψM = ζ₁ • ψM)
    (hB2_ψM : F.B v₂ *ᵥ ψM = ζ₂ • ψM)
    (hB3_ψM : F.B v₃ *ᵥ ψM = ζ₃ • ψM)
    (hB3H_ψM : (F.B v₃)ᴴ *ᵥ ψM = star ζ₃ • ψM)
    (hA3_ψM : F.A v₃ *ᵥ ψM = (((k₃ / 2 + (ζ₁ * star ζ₂).im : ℝ) : ℂ)) • ψM)
    (hE3_ψM : F.E v₃ *ᵥ ψM = (((k₃ / 2 - (ζ₁ * star ζ₂).im : ℝ) : ℂ)) • ψM)
    (hB3f : F.B v₃ *ᵥ ψM = (-Complex.I) • (ζ₂ • (F.A v₁ *ᵥ ψM) - ζ₁ • (F.A v₂ *ᵥ ψM))) :
    k₃ * (ζ₁ * star ζ₂).im = 0 ∧
    (k₃ : ℂ) * ζ₃ = 0 ∧
    k₃ ^ 2 / 4 + (ζ₁ * star ζ₂).im ^ 2 + Complex.normSq ζ₃ = 1 ∧
    Complex.normSq ζ₃ = Complex.normSq ζ₁ + Complex.normSq ζ₂ - 2 * (ζ₁ * star ζ₂).im ^ 2 ∧
    k₃ ^ 2 / 2 + Complex.normSq ζ₁ + Complex.normSq ζ₂ + Complex.normSq ζ₃ = 2 ∧
    Complex.normSq ζ₁ ≤ 1 ∧ Complex.normSq ζ₂ ≤ 1 := by
  let η₃ : ℝ := (ζ₁ * star ζ₂).im
  have hψ_ne : ∃ x : M, ψM x ≠ 0 := by
    by_contra h0; push_neg at h0
    have hZ : ∑ x : M, star (ψM x) * ψM x = 0 := Finset.sum_eq_zero fun x _ => by simp [h0 x]
    rw [hZ] at hψ_norm; exact zero_ne_one hψ_norm
  obtain ⟨x₀, hx₀⟩ := hψ_ne
  have hkζ3 : (k₃ : ℂ) * ζ₃ = 0 := by
    have h := congrArg (fun X => (X *ᵥ ψM) x₀) (F.hSq01 v₃); dsimp only at h
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB3_ψM, hE3_ψM,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hA3_ψM, hB3_ψM, smul_smul, smul_smul,
      Matrix.zero_mulVec] at h
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h
    have hFac : ((k₃ : ℂ) * ζ₃) * ψM x₀ = 0 := by push_cast at h; linear_combination h
    exact (mul_eq_zero.mp hFac).resolve_right hx₀
  have hSq00_k : (k₃ / 2 + η₃) ^ 2 + Complex.normSq ζ₃ = 1 := by
    have h := congrArg (fun X => (X *ᵥ ψM) x₀) (F.hSq00 v₃); dsimp only at h
    rw [hONB.2.2.1, Complex.ofReal_one, one_smul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hA3_ψM, hB3H_ψM, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hA3_ψM, hB3_ψM, smul_smul, smul_smul, Matrix.one_mulVec] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    have hNS : ζ₃ * star ζ₃ = (Complex.normSq ζ₃ : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    have hFac : ((((k₃ / 2 + η₃) ^ 2 + Complex.normSq ζ₃ - 1 : ℝ) : ℂ)) * ψM x₀ = 0 := by
      push_cast at h ⊢; linear_combination h - ψM x₀ * hNS
    linarith [Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_right hx₀)]
  have hSq11_k : (k₃ / 2 - η₃) ^ 2 + Complex.normSq ζ₃ = 1 := by
    have h := congrArg (fun X => (X *ᵥ ψM) x₀) (F.hSq11 v₃); dsimp only at h
    rw [hONB.2.2.1, Complex.ofReal_one, one_smul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hB3_ψM, hE3_ψM, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hB3H_ψM, hE3_ψM, smul_smul, smul_smul, Matrix.one_mulVec] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    have hNS : star ζ₃ * ζ₃ = (Complex.normSq ζ₃ : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hFac : ((((k₃ / 2 - η₃) ^ 2 + Complex.normSq ζ₃ - 1 : ℝ) : ℂ)) * ψM x₀ = 0 := by
      push_cast at h ⊢; linear_combination h - ψM x₀ * hNS
    linarith [Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_right hx₀)]
  have hkη3 : k₃ * η₃ = 0 := by linarith
  have hSum1 : k₃ ^ 2 / 4 + η₃ ^ 2 + Complex.normSq ζ₃ = 1 := by linarith
  have hA1sq_ψ : (F.A v₁ * F.A v₁) *ᵥ ψM = ((1 - Complex.normSq ζ₁ : ℝ) : ℂ) • ψM := by
    have h := congrArg (fun X => X *ᵥ ψM) (F.hSq00 v₁); dsimp only at h
    have hB1H := normal_conjTranspose_eigenvector (F.B v₁) hB1_norm ζ₁ ψM hB1_ψM
    have hBB : (F.B v₁ * (F.B v₁)ᴴ) *ᵥ ψM = (ζ₁ * star ζ₁) • ψM := by
      rw [← Matrix.mulVec_mulVec, hB1H, Matrix.mulVec_smul, hB1_ψM, smul_smul]; congr 1; ring
    rw [hONB.1, Complex.ofReal_one, one_smul, Matrix.add_mulVec, hBB, Matrix.one_mulVec] at h
    have hNS : ζ₁ * star ζ₁ = (Complex.normSq ζ₁ : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    ext m; have hm := congrFun h m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm ⊢
    push_cast; linear_combination hm - hNS * ψM m
  have hA2sq_ψ : (F.A v₂ * F.A v₂) *ᵥ ψM = ((1 - Complex.normSq ζ₂ : ℝ) : ℂ) • ψM := by
    have h := congrArg (fun X => X *ᵥ ψM) (F.hSq00 v₂); dsimp only at h
    have hB2H := normal_conjTranspose_eigenvector (F.B v₂) hB2_norm ζ₂ ψM hB2_ψM
    have hBB : (F.B v₂ * (F.B v₂)ᴴ) *ᵥ ψM = (ζ₂ * star ζ₂) • ψM := by
      rw [← Matrix.mulVec_mulVec, hB2H, Matrix.mulVec_smul, hB2_ψM, smul_smul]; congr 1; ring
    rw [hONB.2.1, Complex.ofReal_one, one_smul, Matrix.add_mulVec, hBB, Matrix.one_mulVec] at h
    have hNS : ζ₂ * star ζ₂ = (Complex.normSq ζ₂ : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    ext m; have hm := congrFun h m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm ⊢
    push_cast; linear_combination hm - hNS * ψM m
  have hA1A2_ψ : (F.A v₁ * F.A v₂) *ᵥ ψM =
      (Complex.I * (((k₃ / 2 + η₃ : ℝ) : ℂ)) - ζ₁ * star ζ₂) • ψM := by
    have h := congrArg (fun X => X *ᵥ ψM) (F.hProd00 v₁ v₂ v₃ hONB); dsimp only at h
    have hB2H := normal_conjTranspose_eigenvector (F.B v₂) hB2_norm ζ₂ ψM hB2_ψM
    have hBB : (F.B v₁ * (F.B v₂)ᴴ) *ᵥ ψM = (ζ₁ * star ζ₂) • ψM := by
      rw [← Matrix.mulVec_mulVec, hB2H, Matrix.mulVec_smul, hB1_ψM, smul_smul]; congr 1; ring
    rw [Matrix.add_mulVec, hBB, Matrix.smul_mulVec, hA3_ψM, smul_smul] at h
    ext m; have hm := congrFun h m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm ⊢
    linear_combination hm
  have hInnerA11 : ∑ m : M, star ((F.A v₁ *ᵥ ψM) m) * (F.A v₁ *ᵥ ψM) m =
      ((1 - Complex.normSq ζ₁ : ℝ) : ℂ) := by
    have h1 := inner_mulVec_eq_conjTranspose (F.A v₁) ψM (F.A v₁ *ᵥ ψM)
    rw [(F.A_herm v₁).eq, Matrix.mulVec_mulVec, hA1sq_ψ] at h1
    rw [← h1]
    have hEq : ∑ m : M, star (ψM m) * (((1 - Complex.normSq ζ₁ : ℝ) : ℂ) • ψM) m =
        ((1 - Complex.normSq ζ₁ : ℝ) : ℂ) * ∑ m : M, star (ψM m) * ψM m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hEq, hψ_norm, mul_one]
  have hInnerA22 : ∑ m : M, star ((F.A v₂ *ᵥ ψM) m) * (F.A v₂ *ᵥ ψM) m =
      ((1 - Complex.normSq ζ₂ : ℝ) : ℂ) := by
    have h1 := inner_mulVec_eq_conjTranspose (F.A v₂) ψM (F.A v₂ *ᵥ ψM)
    rw [(F.A_herm v₂).eq, Matrix.mulVec_mulVec, hA2sq_ψ] at h1
    rw [← h1]
    have hEq : ∑ m : M, star (ψM m) * (((1 - Complex.normSq ζ₂ : ℝ) : ℂ) • ψM) m =
        ((1 - Complex.normSq ζ₂ : ℝ) : ℂ) * ∑ m : M, star (ψM m) * ψM m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hEq, hψ_norm, mul_one]
  have hInnerA12 : ∑ m : M, star ((F.A v₁ *ᵥ ψM) m) * (F.A v₂ *ᵥ ψM) m =
      Complex.I * (((k₃ / 2 + η₃ : ℝ) : ℂ)) - ζ₁ * star ζ₂ := by
    have h1 := inner_mulVec_eq_conjTranspose (F.A v₁) ψM (F.A v₂ *ᵥ ψM)
    rw [(F.A_herm v₁).eq, Matrix.mulVec_mulVec, hA1A2_ψ] at h1
    rw [← h1]
    have hEq : ∑ m : M, star (ψM m) * ((Complex.I * (((k₃ / 2 + η₃ : ℝ) : ℂ)) - ζ₁ * star ζ₂) • ψM) m =
        (Complex.I * (((k₃ / 2 + η₃ : ℝ) : ℂ)) - ζ₁ * star ζ₂) * ∑ m : M, star (ψM m) * ψM m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hEq, hψ_norm, mul_one]
  have hInnerA21 : ∑ m : M, star ((F.A v₂ *ᵥ ψM) m) * (F.A v₁ *ᵥ ψM) m =
      -Complex.I * (((k₃ / 2 + η₃ : ℝ) : ℂ)) - star ζ₁ * ζ₂ := by
    have hS := congrArg star hInnerA12
    have hLHS : star (∑ m : M, star ((F.A v₁ *ᵥ ψM) m) * (F.A v₂ *ᵥ ψM) m) =
        ∑ m : M, star ((F.A v₂ *ᵥ ψM) m) * (F.A v₁ *ᵥ ψM) m := by
      rw [star_sum]; refine Finset.sum_congr rfl fun m _ => by rw [star_mul', star_star]; ring
    rw [hLHS] at hS
    simp only [star_sub, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_conj] at hS
    rw [Complex.star_def]
    linear_combination hS
  have hLe1 : Complex.normSq ζ₁ ≤ 1 := by
    have hNN : 0 ≤ (∑ m : M, star ((F.A v₁ *ᵥ ψM) m) * (F.A v₁ *ᵥ ψM) m).re := by
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun m _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    rw [hInnerA11, Complex.ofReal_re] at hNN; linarith
  have hLe2 : Complex.normSq ζ₂ ≤ 1 := by
    have hNN : 0 ≤ (∑ m : M, star ((F.A v₂ *ᵥ ψM) m) * (F.A v₂ *ᵥ ψM) m).re := by
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun m _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    rw [hInnerA22, Complex.ofReal_re] at hNN; linarith
  have hNormB3_L : ∑ m : M, star ((F.B v₃ *ᵥ ψM) m) * (F.B v₃ *ᵥ ψM) m =
      (Complex.normSq ζ₃ : ℂ) := by
    simp_rw [hB3_ψM, Pi.smul_apply, smul_eq_mul, star_mul']
    have hEq : ∑ m : M, star ζ₃ * star (ψM m) * (ζ₃ * ψM m) =
        (ζ₃ * star ζ₃) * ∑ m : M, star (ψM m) * ψM m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hEq, hψ_norm, mul_one, Complex.star_def, Complex.mul_conj]
  have hNormB3_R : ∑ m : M, star ((F.B v₃ *ᵥ ψM) m) * (F.B v₃ *ᵥ ψM) m =
      ((Complex.normSq ζ₁ + Complex.normSq ζ₂ - 2 * η₃ ^ 2 : ℝ) : ℂ) := by
    have hTerm : ∀ m : M,
        star ((F.B v₃ *ᵥ ψM) m) * (F.B v₃ *ᵥ ψM) m =
        (Complex.normSq ζ₂ : ℂ) * (star ((F.A v₁ *ᵥ ψM) m) * (F.A v₁ *ᵥ ψM) m) +
        (Complex.normSq ζ₁ : ℂ) * (star ((F.A v₂ *ᵥ ψM) m) * (F.A v₂ *ᵥ ψM) m) -
        (star ζ₂ * ζ₁) * (star ((F.A v₁ *ᵥ ψM) m) * (F.A v₂ *ᵥ ψM) m) -
        (star ζ₁ * ζ₂) * (star ((F.A v₂ *ᵥ ψM) m) * (F.A v₁ *ᵥ ψM) m) := by
      intro m
      rw [hB3f]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, star_mul', star_sub, star_neg,
        Complex.star_def, Complex.conj_I, neg_neg]
      have hNS1 : (starRingEnd ℂ) ζ₁ * ζ₁ = (Complex.normSq ζ₁ : ℂ) := by
        rw [mul_comm]; exact Complex.mul_conj _
      have hNS2 : (starRingEnd ℂ) ζ₂ * ζ₂ = (Complex.normSq ζ₂ : ℂ) := by
        rw [mul_comm]; exact Complex.mul_conj _
      rw [← hNS1, ← hNS2]
      ring_nf; rw [Complex.I_sq]; ring
    rw [Finset.sum_congr rfl (fun m _ => hTerm m), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hInnerA11, hInnerA22, hInnerA12, hInnerA21]
    let w : ℂ := ζ₁ * star ζ₂
    have hw_star : star w = star ζ₁ * ζ₂ := by dsimp only [w]; rw [star_mul', star_star]
    have hw_ns : w * star w = (Complex.normSq ζ₁ : ℂ) * (Complex.normSq ζ₂ : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
      dsimp only [w]
      rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]; push_cast; rfl
    have hw_im : w - star w = 2 * Complex.I * (η₃ : ℂ) := by
      apply Complex.ext <;> simp [w, η₃]; ring
    have hw_sq : w ^ 2 + (star w) ^ 2 = 2 * (Complex.normSq ζ₁ : ℂ) * (Complex.normSq ζ₂ : ℂ) -
        4 * ((η₃ : ℂ) ^ 2) := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hSubSq : (w - star w) ^ 2 = (2 * Complex.I * (η₃ : ℂ)) ^ 2 := congrArg (· ^ 2) hw_im
      linear_combination hSubSq + 2 * hw_ns + 4 * (η₃ : ℂ) ^ 2 * hI2
    have hkηc : (k₃ : ℂ) * (η₃ : ℂ) = 0 := by exact_mod_cast hkη3
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hw_def1 : star ζ₂ * ζ₁ = w := by dsimp only [w]; ring
    have hw_def2 : star ζ₁ * ζ₂ = star w := hw_star.symm
    rw [hw_def1, hw_def2]
    push_cast
    linear_combination hw_sq - Complex.I * ((k₃ : ℂ) / 2 + (η₃ : ℂ)) * hw_im -
      (2 * (η₃ : ℂ) ^ 2 + (k₃ : ℂ) * (η₃ : ℂ)) * hI2 + hkηc
  have hNormEq : Complex.normSq ζ₃ = Complex.normSq ζ₁ + Complex.normSq ζ₂ - 2 * η₃ ^ 2 := by
    have h := congrArg Complex.re (hNormB3_L.symm.trans hNormB3_R)
    simpa only [Complex.ofReal_re] using h
  have hQuad : k₃ ^ 2 / 2 + Complex.normSq ζ₁ + Complex.normSq ζ₂ + Complex.normSq ζ₃ = 2 := by
    linarith
  exact ⟨hkη3, hkζ3, hSum1, hNormEq, hQuad, hLe1, hLe2⟩

/-- Helper: if a Hermitian matrix `X` has zero leakage out of component `c` via a 2-point
eigenbasis `ψM` of `M₀ = diag(α|_c) + restrictH H hH c`, then `X` has zero cross-component
leakage out of `c` and `restrictToComp H hH c X ∈ InStrictB2L (restrictH H hH c)`. -/
lemma r3_pure_choi_of_comp_eigenvectors {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (hH : H.IsHermitian) (hH_diag : ∀ i, H i i = 0)
    (c : GraphComp H hH) (α : M → ℝ)
    (Q : CMatrix { k : M // compOf H hH k = c } { k : M // compOf H hH k = c })
    (μ : { k : M // compOf H hH k = c } → ℝ)
    (hQ_right : Q * Qᴴ = 1)
    (hSpec : (Matrix.diagonal (fun k : { k : M // compOf H hH k = c } => (α k.1 : ℂ)) +
      restrictH H hH c) = Q * Matrix.diagonal (fun k => (μ k : ℂ)) * Qᴴ)
    (k₀ k₁ : { k : M // compOf H hH k = c }) (hμ_ne : μ k₀ ≠ μ k₁)
    (hμ_two : ∀ k, μ k = μ k₀ ∨ μ k = μ k₁)
    (X : CMatrix M M) (hXh : X.IsHermitian) (f : ℝ → ℂ)
    (hEig : ∀ k : { k : M // compOf H hH k = c },
      X *ᵥ (fun x => if hx : compOf H hH x = c then Q ⟨x, hx⟩ k else 0) =
      f (μ k) • (fun x => if hx : compOf H hH x = c then Q ⟨x, hx⟩ k else 0)) :
    (∀ i j, compOf H hH i = c → compOf H hH j ≠ c → X i j = 0) ∧
    InStrictB2L (restrictH H hH c) (restrictToComp H hH c X) := by
  let J := { k : M // compOf H hH k = c }
  let M₀ : CMatrix J J := Matrix.diagonal (fun k : J => (α k.1 : ℂ)) + restrictH H hH c
  let ψM : J → M → ℂ := fun k x => if hx : compOf H hH x = c then Q ⟨x, hx⟩ k else 0
  have hBasis : ∀ (y : J) (x : M),
      (∑ k : J, star (Q y k) * ψM k x) = if x = y.1 then 1 else 0 := by
    intro y x
    by_cases hx : compOf H hH x = c
    · have h1 : ∑ k : J, star (Q y k) * ψM k x = (Q * Qᴴ) ⟨x, hx⟩ y := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => by
          simp only [ψM, hx, dite_true, Matrix.conjTranspose_apply]; ring
      rw [h1, hQ_right, Matrix.one_apply]
      by_cases hxy : x = y.1
      · rw [if_pos (Subtype.ext hxy), if_pos hxy]
      · have hSub : (⟨x, hx⟩ : J) ≠ y := fun h => hxy (congrArg Subtype.val h)
        rw [if_neg hSub, if_neg hxy]
    · have hxy : x ≠ y.1 := fun h => hx (h ▸ y.2)
      simp [ψM, hx, hxy]
  have hCol : ∀ (y : J) (x : M), X x y.1 = ∑ k : J, star (Q y k) * (f (μ k) * ψM k x) := by
    intro y x
    have hLHS : X x y.1 = ∑ z : M, X x z * (if z = y.1 then 1 else 0) := by
      rw [Finset.sum_eq_single y.1]
      · simp
      · intro z _ hzy; simp [hzy]
      · intro h0; exact (h0 (Finset.mem_univ y.1)).elim
    rw [hLHS]
    have hSub : ∀ z : M, X x z * (if z = y.1 then 1 else 0) =
        ∑ k : J, star (Q y k) * (X x z * ψM k z) := by
      intro z; rw [← hBasis y z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl (fun z _ => hSub z), Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    have hEk := congrFun (hEig k) x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hEk
    rw [hEk]
  constructor
  · intro i j hi hj
    have hji : X j i = 0 := by
      rw [hCol ⟨i, hi⟩ j]
      exact Finset.sum_eq_zero fun k _ => by simp [ψM, hj]
    have hSym : X i j = star (X j i) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hXh.eq i) j).symm
    rw [hSym, hji, star_zero]
  · let c₁ : ℂ := (f (μ k₁) - f (μ k₀)) / ((μ k₁ - μ k₀ : ℝ) : ℂ)
    let c₀ : ℂ := f (μ k₀) - c₁ * (μ k₀ : ℂ)
    have hμ_diff : ((μ k₁ - μ k₀ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hμ_ne))
    have hf_aff : ∀ k : J, f (μ k) = c₀ + c₁ * (μ k : ℂ) := by
      intro k
      rcases hμ_two k with hk | hk <;> rw [hk]
      · dsimp only [c₀]; ring
      · dsimp only [c₀, c₁]
        have hSub : ((μ k₁ : ℂ) - (μ k₀ : ℂ)) = ((μ k₁ - μ k₀ : ℝ) : ℂ) := by push_cast; rfl
        calc f (μ k₁) = f (μ k₀) + (f (μ k₁) - f (μ k₀)) := by ring
          _ = f (μ k₀) + (f (μ k₁) - f (μ k₀)) / ((μ k₁ - μ k₀ : ℝ) : ℂ) * ((μ k₁ - μ k₀ : ℝ) : ℂ) := by
              rw [div_mul_cancel₀ _ hμ_diff]
          _ = f (μ k₀) - (f (μ k₁) - f (μ k₀)) / ((μ k₁ - μ k₀ : ℝ) : ℂ) * (μ k₀ : ℂ) +
              (f (μ k₁) - f (μ k₀)) / ((μ k₁ - μ k₀ : ℝ) : ℂ) * (μ k₁ : ℂ) := by rw [← hSub]; ring
    have hX_eq : restrictToComp H hH c X = c₀ • (1 : CMatrix J J) + c₁ • M₀ := by
      ext u v
      have hC := hCol v u.1
      simp only [restrictToComp, ψM, u.2, dite_true] at hC ⊢
      rw [hC]
      have hLHS : ∑ k : J, star (Q v k) * (f (μ k) * Q u k) =
          (Q * Matrix.diagonal (fun k : J => c₀ + c₁ * (μ k : ℂ)) * Qᴴ) u v := by
        rw [Matrix.mul_apply]
        have hT : ∀ k : J, (Q * Matrix.diagonal (fun j : J => c₀ + c₁ * (μ j : ℂ))) u k * Qᴴ k v =
            star (Q v k) * (f (μ k) * Q u k) := fun k => by
          rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hf_aff k]; ring
        exact (Finset.sum_congr rfl fun k _ => hT k).symm
      rw [hLHS]
      have hD_split : Matrix.diagonal (fun k : J => c₀ + c₁ * (μ k : ℂ)) =
          c₀ • (1 : CMatrix J J) + c₁ • Matrix.diagonal (fun k : J => (μ k : ℂ)) := by
        ext a b; simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        by_cases h : a = b
        · subst h; simp
        · simp [h]
      rw [hD_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_right, ← hSpec]
    refine ⟨fun u : J => c₀ + c₁ * (α u.1 : ℂ), c₁, ?_⟩
    rw [hX_eq]
    ext u v; simp only [M₀, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp [restrictH, restrictToComp, hH_diag u.1]
    · simp [huv]

/-- Helper: in Subcase I (`cK v₃ = 0, κ₃ = 0`), every joint eigenvector `ψM` of `B₁, B₂, B₃`
is an eigenvector of `A₁, E₁, A₂, E₂, A₃, E₃` with eigenvalues depending only on `μ`. -/
lemma r3_comp_pureChoi_A_eigs {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    {v₁ v₂ v₃ : Fin 3 → ℝ} (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0)
    (hB1_norm : F.B v₁ * (F.B v₁)ᴴ = (F.B v₁)ᴴ * F.B v₁)
    (hB2_norm : F.B v₂ * (F.B v₂)ᴴ = (F.B v₂)ᴴ * F.B v₂)
    (z₁ z₂ z₃ : ℂ) (μ : ℝ) (ψM : M → ℂ)
    (hB1 : F.B v₁ *ᵥ ψM = (z₁ + F.b v₁ * (μ : ℂ)) • ψM)
    (hB2 : F.B v₂ *ᵥ ψM = (z₂ + F.b v₂ * (μ : ℂ)) • ψM)
    (hB3H : (F.B v₃)ᴴ *ᵥ ψM = star (z₃ + F.b v₃ * (μ : ℂ)) • ψM)
    (hK1 : (Matrix.diagonal (fun x => (F.DK v₁ x : ℂ))) *ᵥ ψM = 0)
    (hK2 : (Matrix.diagonal (fun x => (F.DK v₂ x : ℂ))) *ᵥ ψM = 0)
    (hA3 : F.A v₃ *ᵥ ψM = ((((z₁ + F.b v₁ * (μ : ℂ)) * star (z₂ + F.b v₂ * (μ : ℂ))).im : ℝ) : ℂ) • ψM)
    (hE3 : F.E v₃ *ᵥ ψM = (-((((z₁ + F.b v₁ * (μ : ℂ)) * star (z₂ + F.b v₂ * (μ : ℂ))).im : ℝ) : ℂ)) • ψM)
    (hSum1 : ((z₁ + F.b v₁ * (μ : ℂ)) * star (z₂ + F.b v₂ * (μ : ℂ))).im ^ 2 +
      Complex.normSq (z₃ + F.b v₃ * (μ : ℂ)) = 1)
    (hQuad : Complex.normSq (z₁ + F.b v₁ * (μ : ℂ)) + Complex.normSq (z₂ + F.b v₂ * (μ : ℂ)) +
      Complex.normSq (z₃ + F.b v₃ * (μ : ℂ)) = 2)
    (hLe1 : Complex.normSq (z₁ + F.b v₁ * (μ : ℂ)) ≤ 1)
    (hLe2 : Complex.normSq (z₂ + F.b v₂ * (μ : ℂ)) ≤ 1) :
    let z1of : ℝ → ℂ := fun t => z₁ + F.b v₁ * (t : ℂ)
    let z2of : ℝ → ℂ := fun t => z₂ + F.b v₂ * (t : ℂ)
    let z3of : ℝ → ℂ := fun t => z₃ + F.b v₃ * (t : ℂ)
    let ηof : ℝ → ℝ := fun t => (z1of t * star (z2of t)).im
    let f₁ : ℝ → ℂ := fun t =>
      if ηof t ^ 2 = 1 then 0 else
        (-Complex.I * (z2of t * star (z3of t)) + (ηof t : ℂ) * (z1of t * star (z3of t))) /
          ((1 - ηof t ^ 2 : ℝ) : ℂ)
    let f₂ : ℝ → ℂ := fun t =>
      if ηof t ^ 2 = 1 then 0 else
        (Complex.I * (z1of t * star (z3of t)) + (ηof t : ℂ) * (z2of t * star (z3of t))) /
          ((1 - ηof t ^ 2 : ℝ) : ℂ)
    F.A v₁ *ᵥ ψM = f₁ μ • ψM ∧ F.E v₁ *ᵥ ψM = (-f₁ μ) • ψM ∧
    F.A v₂ *ᵥ ψM = f₂ μ • ψM ∧ F.E v₂ *ᵥ ψM = (-f₂ μ) • ψM ∧
    F.A v₃ *ᵥ ψM = (ηof μ : ℂ) • ψM ∧ F.E v₃ *ᵥ ψM = (-(ηof μ : ℂ)) • ψM := by
  intro z1of z2of z3of ηof f₁ f₂
  have hE1k : F.E v₁ *ᵥ ψM = -(F.A v₁ *ᵥ ψM) := by
    have hE1 : F.E v₁ = Matrix.diagonal (fun x => (F.DK v₁ x : ℂ)) - F.A v₁ := by
      simpa [hc1] using F.eq_E_of_equatorial v₁
    rw [hE1, Matrix.sub_mulVec, hK1, zero_sub]
  have hE2k : F.E v₂ *ᵥ ψM = -(F.A v₂ *ᵥ ψM) := by
    have hE2 : F.E v₂ = Matrix.diagonal (fun x => (F.DK v₂ x : ℂ)) - F.A v₂ := by
      simpa [hc2] using F.eq_E_of_equatorial v₂
    rw [hE2, Matrix.sub_mulVec, hK2, zero_sub]
  have hA1A2 : F.A v₁ *ᵥ ψM = f₁ μ • ψM ∧ F.A v₂ *ᵥ ψM = f₂ μ • ψM := by
    by_cases hη1 : ηof μ ^ 2 = 1
    · have hζ30 : Complex.normSq (z3of μ) = 0 := by
        change ηof μ ^ 2 + Complex.normSq (z3of μ) = 1 at hSum1; linarith
      have hSum2 : Complex.normSq (z1of μ) + Complex.normSq (z2of μ) = 2 := by
        change Complex.normSq (z1of μ) + Complex.normSq (z2of μ) + Complex.normSq (z3of μ) = 2 at hQuad
        linarith
      have hNS1 : Complex.normSq (z1of μ) = 1 := by linarith
      have hNS2 : Complex.normSq (z2of μ) = 1 := by linarith
      have hKillA : ∀ (v : Fin 3 → ℝ) (z : ℂ),
          vec3Dot v v = 1 → F.B v *ᵥ ψM = z • ψM → (F.B v)ᴴ *ᵥ ψM = star z • ψM →
          Complex.normSq z = 1 → F.A v *ᵥ ψM = 0 := by
        intro v z hvv hBv hBvH hNS
        have hA2 : (F.A v * F.A v) *ᵥ ψM = 0 := by
          have h := congrArg (fun X => X *ᵥ ψM) (F.hSq00 v); dsimp only at h
          have hBB : (F.B v * (F.B v)ᴴ) *ᵥ ψM = (z * star z) • ψM := by
            rw [← Matrix.mulVec_mulVec, hBvH, Matrix.mulVec_smul, hBv, smul_smul]; congr 1; ring
          rw [hvv, Complex.ofReal_one, one_smul, Matrix.add_mulVec, hBB, Matrix.one_mulVec] at h
          have hZ : z * star z = 1 := by rw [Complex.star_def, Complex.mul_conj, hNS]; simp
          rw [hZ, one_smul] at h
          exact add_right_cancel (b := ψM) (by simpa using h)
        have hNorm : (F.A v * (F.A v)ᴴ) = (F.A v)ᴴ * F.A v := by rw [(F.A_herm v).eq]
        exact normal_sq_mulVec_zero (F.A v) hNorm ψM (by rwa [Matrix.mulVec_mulVec])
      have hA10 : F.A v₁ *ᵥ ψM = 0 :=
        hKillA v₁ (z1of μ) hONB.1 hB1 (normal_conjTranspose_eigenvector (F.B v₁) hB1_norm (z1of μ) ψM hB1) hNS1
      have hA20 : F.A v₂ *ᵥ ψM = 0 :=
        hKillA v₂ (z2of μ) hONB.2.1 hB2 (normal_conjTranspose_eigenvector (F.B v₂) hB2_norm (z2of μ) ψM hB2) hNS2
      simp only [f₁, f₂, hη1, ite_true, zero_smul, hA10, hA20, and_self]
    · have hCyc1 : IsOrientedONB v₂ v₃ v₁ := isOrientedONB_cycle1 hONB
      have hCyc2 : IsOrientedONB v₃ v₁ v₂ := isOrientedONB_cycle2 hONB
      have hEq1 : Complex.I • (F.A v₁ *ᵥ ψM) =
          (ηof μ : ℂ) • (F.A v₂ *ᵥ ψM) + (z2of μ * star (z3of μ)) • ψM := by
        have h := congrArg (fun X => X *ᵥ ψM) (F.hProd00 v₂ v₃ v₁ hCyc1); dsimp only at h
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA3, hB3H,
          Matrix.mulVec_smul, Matrix.mulVec_smul, hB2, smul_smul, Matrix.smul_mulVec,
          mul_comm (star (z3of μ))] at h
        exact h.symm
      have hEq2 : (-Complex.I) • (F.A v₂ *ᵥ ψM) =
          (ηof μ : ℂ) • (F.A v₁ *ᵥ ψM) + (z1of μ * star (z3of μ)) • ψM := by
        have hAdj := congrArg Matrix.conjTranspose (F.hProd00 v₃ v₁ v₂ hCyc2)
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
          (F.A_herm v₃).eq, (F.A_herm v₁).eq, (F.A_herm v₂).eq,
          Complex.star_def, Complex.conj_I] at hAdj
        have h := congrArg (fun X => X *ᵥ ψM) hAdj; dsimp only at h
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA3, hB3H,
          Matrix.mulVec_smul, Matrix.mulVec_smul, hB1, smul_smul, Matrix.smul_mulVec,
          mul_comm (star (z3of μ))] at h
        exact h.symm
      have hDen_ne : ((1 - ηof μ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hη1))
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      constructor
      · ext m
        have h1m := congrFun hEq1 m; have h2m := congrFun hEq2 m
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f₁, hη1, ite_false] at h1m h2m ⊢
        have hLin : ((1 - ηof μ ^ 2 : ℝ) : ℂ) * (F.A v₁ *ᵥ ψM) m =
            (-Complex.I * (z2of μ * star (z3of μ)) +
              (ηof μ : ℂ) * (z1of μ * star (z3of μ))) * ψM m := by
          push_cast
          linear_combination -Complex.I * h1m + (ηof μ : ℂ) * h2m + (F.A v₁ *ᵥ ψM) m * hI2
        rw [div_mul_eq_mul_div, eq_div_iff hDen_ne]; linear_combination hLin
      · ext m
        have h1m := congrFun hEq1 m; have h2m := congrFun hEq2 m
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f₂, hη1, ite_false] at h1m h2m ⊢
        have hLin : ((1 - ηof μ ^ 2 : ℝ) : ℂ) * (F.A v₂ *ᵥ ψM) m =
            (Complex.I * (z1of μ * star (z3of μ)) +
              (ηof μ : ℂ) * (z2of μ * star (z3of μ))) * ψM m := by
          push_cast
          linear_combination Complex.I * h2m + (ηof μ : ℂ) * h1m + (F.A v₂ *ᵥ ψM) m * hI2
        rw [div_mul_eq_mul_div, eq_div_iff hDen_ne]; linear_combination hLin
  refine ⟨hA1A2.1, ?_, hA1A2.2, ?_, hA3, hE3⟩
  · rw [hE1k, hA1A2.1, neg_smul]
  · rw [hE2k, hA1A2.2, neg_smul]

/-- Helper: if `restrictToComp H hH c (diag d + s • H)` commutes with
`M₀ := diag(α|_c) + restrictH H hH c`, then `d` is affine in `α` on component `c`. -/
lemma r3_aff_of_comm_M0 {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (hH : H.IsHermitian) (hH_diag : ∀ i, H i i = 0)
    (c : GraphComp H hH) (i₀ : M) (hi₀_c : compOf H hH i₀ = c) (α : M → ℝ)
    (d : M → ℂ) (s : ℂ)
    (hComm :
      let M₀ : CMatrix { k : M // compOf H hH k = c } { k : M // compOf H hH k = c } :=
        Matrix.diagonal (fun k => (α k.1 : ℂ)) + restrictH H hH c
      M₀ * restrictToComp H hH c (Matrix.diagonal d + s • H) =
      restrictToComp H hH c (Matrix.diagonal d + s • H) * M₀) :
    ∀ i : M, compOf H hH i = c → d i = (d i₀ - s * (α i₀ : ℂ)) + s * (α i : ℂ) := by
  let J := { k : M // compOf H hH k = c }
  let M₀ : CMatrix J J := Matrix.diagonal (fun k : J => (α k.1 : ℂ)) + restrictH H hH c
  let XJ : CMatrix J J := restrictToComp H hH c (Matrix.diagonal d + s • H)
  have hComm' : M₀ * XJ = XJ * M₀ := hComm
  have hEdge : ∀ a b, a ≠ b → H a b ≠ 0 →
      (if compOf H hH a = c then d a - s * (α a : ℂ) else 0) =
      (if compOf H hH b = c then d b - s * (α b : ℂ) else 0) := by
    intro a b hab hHab
    by_cases ha : compOf H hH a = c
    · have hb : compOf H hH b = c :=
        ha.symm.trans ((compOf_eq_iff H hH a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)) |>.symm
      rw [if_pos ha, if_pos hb]
      let D : CMatrix J J := Matrix.diagonal (fun x : J => d x.1 - s * (α x.1 : ℂ))
      have hSplit : XJ = D + s • M₀ := by
        ext u v; simp only [XJ, restrictToComp, D, M₀, restrictH, Matrix.add_apply,
          Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases huv : u = v
        · subst huv; simp [hH_diag u.1]
        · have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h); simp [huv, huv']
      have hCommD : M₀ * D = D * M₀ := by
        have h1 : M₀ * D + s • (M₀ * M₀) = D * M₀ + s • (M₀ * M₀) := by
          calc M₀ * D + s • (M₀ * M₀)
              = M₀ * D + M₀ * (s • M₀) := by rw [Matrix.mul_smul]
            _ = M₀ * (D + s • M₀) := by rw [← Matrix.mul_add]
            _ = M₀ * XJ := by rw [← hSplit]
            _ = XJ * M₀ := hComm'
            _ = (D + s • M₀) * M₀ := by rw [hSplit]
            _ = D * M₀ + s • (M₀ * M₀) := by rw [Matrix.add_mul, Matrix.smul_mul]
        exact add_right_cancel h1
      have hEntry := congrFun (congrFun hCommD ⟨a, ha⟩) ⟨b, hb⟩
      have habJ : (⟨a, ha⟩ : J) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val h)
      simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, M₀, restrictH, restrictToComp,
        Matrix.add_apply, Matrix.diagonal_apply, habJ, ite_false, zero_add] at hEntry
      have hSub : ((d b - s * (α b : ℂ)) - (d a - s * (α a : ℂ))) * H a b = 0 := by
        linear_combination hEntry
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_right hHab)).symm
    · have hb : compOf H hH b ≠ c := fun hb => ha <|
        ((compOf_eq_iff H hH a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)).trans hb
      rw [if_neg ha, if_neg hb]
  intro i hi
  have hEq := const_on_comp_of_edge_eq hH
    (fun x => if compOf H hH x = c then d x - s * (α x : ℂ) else 0)
    hEdge (hi.trans hi₀_c.symm)
  dsimp only at hEq; rw [if_pos hi, if_pos hi₀_c] at hEq
  linear_combination hEq

/-- **Unified Component Dichotomy under Commuting Normal `(B₁, B₂)` (`Case 2a` & `Case 3`):**
On any non-isolated component `c` where `DK₁|_c = DK₂|_c = 0` and `B₁|_c, B₂|_c` are affine in
`M₀ := diag(α) + restrictH H hH c` with `b₁ ≠ 0 ∨ b₂ ≠ 0`:
1. `K₃|_c = κ₃ I + cK₃ M₀` and `B₃|_c = z₃ I + b₃ M₀`,
2. `M₀` has exact 2-point spectrum `{λ₀, λ₁}` (`λ₀ ≠ λ₁`, `(M₀ - λ₀ I)(M₀ - λ₁ I) = 0`), AND
3. Exact dichotomy on `F.cK v₃`:
   - **Subcase I (`F.cK v₃ = 0`):** `κ₃ = 0` and **Component-Wise Pure-Choi on `c`** — for EVERY
     `v : Fin 3 → ℝ`, `F.A v` and `F.E v` have zero cross-component leakage out of `c`, and
     their restrictions to `c` lie in `InStrictB2L (restrictH H F.hH_herm c)`!
   - **Subcase II (`F.cK v₃ ≠ 0`):** **Exact Control D on `c`** — one eigenvalue `λ_hit ∈ {λ₀, λ₁}`
     has `(κ₃ + cK₃ λ_hit)² = 4` and `ζ₁(λ_hit) = ζ₂(λ_hit) = ζ₃(λ_hit) = 0`, while the other
     `λ_zero` has `κ₃ + cK₃ λ_zero = 0`! -/
theorem r3_commuting_B_comp_dichotomy
    {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0)
    (hB1_norm : F.B v₁ * (F.B v₁)ᴴ = (F.B v₁)ᴴ * F.B v₁)
    (hB2_norm : F.B v₂ * (F.B v₂)ᴴ = (F.B v₂)ᴴ * F.B v₂)
    (hB12_comm : F.B v₁ * F.B v₂ = F.B v₂ * F.B v₁)
    (hb_ne : F.b v₁ ≠ 0 ∨ F.b v₂ ≠ 0)
    (c : GraphComp H F.hH_herm) (i₀ j₀ : M)
    (hi₀_c : compOf H F.hH_herm i₀ = c) (hj₀_c : compOf H F.hH_herm j₀ = c)
    (hHij₀ : H i₀ j₀ ≠ 0)
    (hDK1_c : ∀ i, compOf H F.hH_herm i = c → F.DK v₁ i = 0)
    (hDK2_c : ∀ i, compOf H F.hH_herm i = c → F.DK v₂ i = 0)
    (z₁ z₂ : ℂ) (α : M → ℝ)
    (hAff : ∀ i, compOf H F.hH_herm i = c →
      F.DB v₁ i = z₁ + F.b v₁ * (α i : ℂ) ∧ F.DB v₂ i = z₂ + F.b v₂ * (α i : ℂ)) :
    let J := {k : M // compOf H F.hH_herm k = c}
    let M₀ : CMatrix J J := Matrix.diagonal (fun k : J => (α k.1 : ℂ)) + restrictH H F.hH_herm c
    ∃ (κ₃ : ℝ) (z₃ : ℂ) (lam₀ lam₁ : ℝ),
      (∀ i, compOf H F.hH_herm i = c →
        F.DK v₃ i = κ₃ + F.cK v₃ * α i ∧ F.DB v₃ i = z₃ + F.b v₃ * (α i : ℂ)) ∧
      lam₀ ≠ lam₁ ∧
      (M₀ - (lam₀ : ℂ) • (1 : CMatrix J J)) * (M₀ - (lam₁ : ℂ) • (1 : CMatrix J J)) = 0 ∧
      ((F.cK v₃ = 0 ∧ κ₃ = 0 ∧
        (∀ v : Fin 3 → ℝ,
          (∀ i j, compOf H F.hH_herm i = c → compOf H F.hH_herm j ≠ c →
            F.A v i j = 0 ∧ F.E v i j = 0) ∧
          InStrictB2L (restrictH H F.hH_herm c) (restrictToComp H F.hH_herm c (F.A v)) ∧
          InStrictB2L (restrictH H F.hH_herm c) (restrictToComp H F.hH_herm c (F.E v)))) ∨
       (F.cK v₃ ≠ 0 ∧
        κ₃ + F.cK v₃ * lam₀ = 0 ∧
        (κ₃ + F.cK v₃ * lam₁) ^ 2 = 4 ∧
        z₁ + F.b v₁ * (lam₁ : ℂ) = 0 ∧
        z₂ + F.b v₂ * (lam₁ : ℂ) = 0 ∧
        z₃ + F.b v₃ * (lam₁ : ℂ) = 0)) := by
  let J := {k : M // compOf H F.hH_herm k = c}
  let M₀ : CMatrix J J := Matrix.diagonal (fun k : J => (α k.1 : ℂ)) + restrictH H F.hH_herm c
  have hM₀_h : M₀.IsHermitian := by
    ext u v
    simp only [M₀, Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      restrictH, restrictToComp, star_add]
    have hH := congrFun (congrFun F.hH_herm.eq u.1) v.1
    simp only [Matrix.conjTranspose_apply] at hH
    rw [hH]; by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  let Q : CMatrix J J := (hM₀_h.eigenvectorUnitary : CMatrix J J)
  let μ : J → ℝ := hM₀_h.eigenvalues
  have hQ_left : Qᴴ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM₀_h.eigenvectorUnitary
  have hQ_right : Q * Qᴴ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM₀_h.eigenvectorUnitary
  have hSpec : M₀ = Q * Matrix.diagonal (fun k : J => (μ k : ℂ)) * Qᴴ := by
    simpa only [Q, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM₀_h.spectral_theorem
  have hM₀_Q : M₀ * Q = Q * Matrix.diagonal (fun k : J => (μ k : ℂ)) := by
    rw [hSpec, Matrix.mul_assoc, Matrix.mul_assoc, hQ_left, Matrix.mul_one]
  -- Columns `ψ k : J → ℂ` of `Q` and their zero-padded lifts `ψM k : M → ℂ`:
  let ψ : J → (J → ℂ) := fun k x => Q x k
  let ψM : J → (M → ℂ) := fun k x => if hx : compOf H F.hH_herm x = c then ψ k ⟨x, hx⟩ else 0
  have hψ_norm : ∀ k : J, ∑ x : M, star (ψM k x) * ψM k x = 1 := by
    intro k
    have hS : ∑ x : M, star (ψM k x) * ψM k x =
        ∑ x ∈ Finset.univ.filter (fun y => compOf H F.hH_herm y = c), star (ψM k x) * ψM k x := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x _ hx; have hxc : compOf H F.hH_herm x ≠ c := by simpa using hx
      simp [ψM, hxc]
    rw [hS, Finset.sum_subtype (p := fun y => compOf H F.hH_herm y = c)
      (Finset.univ.filter (fun y => compOf H F.hH_herm y = c)) (fun _ => by simp)]
    have hEq : ∑ x : J, star (ψM k x.1) * ψM k x.1 = (Qᴴ * Q) k k := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun x _ => by
        simp [ψM, ψ, x.2, Matrix.conjTranspose_apply]
    rw [hEq, hQ_left]; simp
  have hM₀_ψ : ∀ k : J, M₀ *ᵥ ψ k = (μ k : ℂ) • ψ k := by
    intro k; ext x
    have h := congrFun (congrFun hM₀_Q x) k
    rw [Matrix.mul_diagonal] at h
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, ψ, mul_comm] using h
  -- Helper: action of any `L_ℂ(H)` matrix `X = diag d + s • H` on `ψM k` stays supported on `c`!
  have hL_act_ψM : ∀ (d : M → ℂ) (s : ℂ) (k : J),
      let X : CMatrix M M := Matrix.diagonal d + s • H
      let XJ : CMatrix J J := restrictToComp H F.hH_herm c X
      ∀ x : M, (X *ᵥ ψM k) x =
        if hx : compOf H F.hH_herm x = c then (XJ *ᵥ ψ k) ⟨x, hx⟩ else 0 := by
    intro d s k X XJ x
    rw [Matrix.mulVec, dotProduct]
    have hS : ∑ y : M, X x y * ψM k y =
        ∑ y ∈ Finset.univ.filter (fun z => compOf H F.hH_herm z = c), X x y * ψM k y := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro y _ hy; have hyc : compOf H F.hH_herm y ≠ c := by simpa using hy
      simp [ψM, hyc]
    rw [hS, Finset.sum_subtype (p := fun z => compOf H F.hH_herm z = c)
      (Finset.univ.filter (fun z => compOf H F.hH_herm z = c)) (fun _ => by simp)]
    by_cases hx : compOf H F.hH_herm x = c
    · rw [dif_pos hx, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun y _ => by simp [ψM, y.2, XJ, restrictToComp]
    · rw [dif_neg hx]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hxy : x ≠ y.1 := fun h => hx (h ▸ y.2)
      have hH0 : H x y.1 = 0 := H_eq_zero_across_comp H F.hH_herm (y.2.symm ▸ hx)
      simp [X, hxy, hH0]
  -- `B₁, B₂` eigenvalues on `ψM k` and `K₁, K₂` kill `ψM k`:
  have hB1J_eq : restrictToComp H F.hH_herm c (F.B v₁) = z₁ • (1 : CMatrix J J) + F.b v₁ • M₀ := by
    ext u v; simp only [restrictToComp, F.hB v₁, M₀, restrictH, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp [(hAff u.1 u.2).1, F.hH_diag u.1]
    · have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h); simp [huv, huv']
  have hB2J_eq : restrictToComp H F.hH_herm c (F.B v₂) = z₂ • (1 : CMatrix J J) + F.b v₂ • M₀ := by
    ext u v; simp only [restrictToComp, F.hB v₂, M₀, restrictH, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp [(hAff u.1 u.2).2, F.hH_diag u.1]
    · have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h); simp [huv, huv']
  let ζ₁ : J → ℂ := fun k => z₁ + F.b v₁ * (μ k : ℂ)
  let ζ₂ : J → ℂ := fun k => z₂ + F.b v₂ * (μ k : ℂ)
  have hB1_ψM : ∀ k : J, F.B v₁ *ᵥ ψM k = ζ₁ k • ψM k := fun k => by
    ext x
    have h := hL_act_ψM (F.DB v₁) (F.b v₁) k x
    rw [← F.hB v₁] at h; rw [h]
    by_cases hx : compOf H F.hH_herm x = c
    · rw [dif_pos hx, hB1J_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hM₀_ψ k]
      simp only [ψM, hx, dite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ζ₁]; ring
    · simp [ψM, hx]
  have hB2_ψM : ∀ k : J, F.B v₂ *ᵥ ψM k = ζ₂ k • ψM k := fun k => by
    ext x
    have h := hL_act_ψM (F.DB v₂) (F.b v₂) k x
    rw [← F.hB v₂] at h; rw [h]
    by_cases hx : compOf H F.hH_herm x = c
    · rw [dif_pos hx, hB2J_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hM₀_ψ k]
      simp only [ψM, hx, dite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ζ₂]; ring
    · simp [ψM, hx]
  have hK1_ψM : ∀ k : J, Matrix.diagonal (fun x => (F.DK v₁ x : ℂ)) *ᵥ ψM k = 0 := fun k => by
    ext x; simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases hx : compOf H F.hH_herm x = c
    · rw [hDK1_c x hx]; simp
    · simp [ψM, hx]
  have hK2_ψM : ∀ k : J, Matrix.diagonal (fun x => (F.DK v₂ x : ℂ)) *ᵥ ψM k = 0 := fun k => by
    ext x; simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases hx : compOf H F.hH_herm x = c
    · rw [hDK2_c x hx]; simp
    · simp [ψM, hx]
  -- Apply `r3_joint_eigenspace_identities` to EVERY `ψM k`:
  have hJE := fun k : J =>
    r3_joint_eigenspace_identities F v₁ v₂ v₃ hONB hc1 hc2 hB1_norm hB2_norm hB12_comm
      (ψM k) (ζ₁ k) (ζ₂ k) (hK1_ψM k) (hK2_ψM k) (hB1_ψM k) (hB2_ψM k)
  -- Step 1: `M₀` commutes with `B₃J` and `K₃J` → `DK₃|_c = κ₃ + cK₃ α` and `DB₃|_c = z₃ + b₃ α`!
  let B₃J : CMatrix J J := restrictToComp H F.hH_herm c (F.B v₃)
  let K₃J : CMatrix J J := restrictToComp H F.hH_herm c (F.A v₃ + F.E v₃)
  have hK3_eq : F.A v₃ + F.E v₃ = Matrix.diagonal (fun x => (F.DK v₃ x : ℂ)) + (F.cK v₃ : ℂ) • H := by
    have hK := F.hK v₃
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add] at hK
    have hComm : F.E v₃ + F.A v₃ = F.A v₃ + F.E v₃ := add_comm _ _
    rw [← hComm]; exact hK
  have hLift_B_comm : ∀ (X : CMatrix M M) (d : M → ℂ) (s : ℂ),
      X = Matrix.diagonal d + s • H →
      (∀ k : J, F.B v₁ *ᵥ (X *ᵥ ψM k) = ζ₁ k • (X *ᵥ ψM k) ∧
                F.B v₂ *ᵥ (X *ᵥ ψM k) = ζ₂ k • (X *ᵥ ψM k)) →
      M₀ * restrictToComp H F.hH_herm c X = restrictToComp H F.hH_herm c X * M₀ := by
    intro X d s hX hB_eig
    let XJ := restrictToComp H F.hH_herm c X
    have hM_eig : ∀ k : J, M₀ *ᵥ (XJ *ᵥ ψ k) = (μ k : ℂ) • (XJ *ᵥ ψ k) := by
      intro k
      have hSupp : ∀ x : M, (X *ᵥ ψM k) x =
          if hx : compOf H F.hH_herm x = c then (XJ *ᵥ ψ k) ⟨x, hx⟩ else 0 := by
        intro x; simpa [hX, XJ] using hL_act_ψM d s k x
      have hAct : ∀ (w : Fin 3 → ℝ) (zw : ℂ),
          restrictToComp H F.hH_herm c (F.B w) = zw • (1 : CMatrix J J) + F.b w • M₀ →
          F.B w *ᵥ (X *ᵥ ψM k) = (zw + F.b w * (μ k : ℂ)) • (X *ᵥ ψM k) →
          F.b w ≠ 0 → M₀ *ᵥ (XJ *ᵥ ψ k) = (μ k : ℂ) • (XJ *ᵥ ψ k) := by
        intro w zw hBwJ hEig hbw
        ext x
        have hLHS : (F.B w *ᵥ (X *ᵥ ψM k)) x.1 = ((zw • (1 : CMatrix J J) + F.b w • M₀) *ᵥ (XJ *ᵥ ψ k)) x := by
          rw [Matrix.mulVec, dotProduct]
          have hS : ∑ y : M, F.B w x.1 y * (X *ᵥ ψM k) y =
              ∑ y ∈ Finset.univ.filter (fun z => compOf H F.hH_herm z = c), F.B w x.1 y * (X *ᵥ ψM k) y := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro y _ hy; have hyc : compOf H F.hH_herm y ≠ c := by simpa using hy
            rw [hSupp y, dif_neg hyc, mul_zero]
          rw [hS, Finset.sum_subtype (p := fun z => compOf H F.hH_herm z = c)
            (Finset.univ.filter (fun z => compOf H F.hH_herm z = c)) (fun _ => by simp)]
          rw [← hBwJ, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun y _ => by rw [hSupp y.1, dif_pos y.2]; rfl
        have hEq := congrFun hEig x.1
        simp only [Pi.smul_apply, smul_eq_mul] at hEq
        rw [hLHS, hSupp x.1, dif_pos x.2] at hEq
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul] at hEq ⊢
        have hFac : F.b w * ((M₀ *ᵥ (XJ *ᵥ ψ k)) x - (μ k : ℂ) * (XJ *ᵥ ψ k) x) = 0 := by
          linear_combination hEq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left hbw)
      rcases hb_ne with hb1 | hb2
      · exact hAct v₁ z₁ hB1J_eq (hB_eig k).1 hb1
      · exact hAct v₂ z₂ hB2J_eq (hB_eig k).2 hb2
    -- Deduce `M₀ * XJ = XJ * M₀` from `∀ k, (M₀ * XJ) *ᵥ ψ k = (XJ * M₀) *ᵥ ψ k` via unitary `Q`!
    have hMQ : (M₀ * XJ) * Q = (XJ * M₀) * Q := by
      ext x k
      have h1 : ((M₀ * XJ) * Q) x k = (M₀ *ᵥ (XJ *ᵥ ψ k)) x := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, ψ, Finset.mul_sum]
      have h2 : ((XJ * M₀) * Q) x k = (XJ *ᵥ (M₀ *ᵥ ψ k)) x := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, ψ, Finset.mul_sum]
      rw [h1, h2, hM_eig k, hM₀_ψ k, Matrix.mulVec_smul]
    calc M₀ * XJ = (M₀ * XJ) * (Q * Qᴴ) := by rw [hQ_right, Matrix.mul_one]
      _ = ((M₀ * XJ) * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = ((XJ * M₀) * Q) * Qᴴ := by rw [hMQ]
      _ = (XJ * M₀) * (Q * Qᴴ) := by simp only [Matrix.mul_assoc]
      _ = XJ * M₀ := by rw [hQ_right, Matrix.mul_one]
  have hComm_B3 : M₀ * B₃J = B₃J * M₀ :=
    hLift_B_comm (F.B v₃) (F.DB v₃) (F.b v₃) (F.hB v₃) (fun k => (hJE k).2.2.2.2.1)
  have hComm_K3 : M₀ * K₃J = K₃J * M₀ :=
    hLift_B_comm (F.A v₃ + F.E v₃) (fun x => (F.DK v₃ x : ℂ)) (F.cK v₃ : ℂ) hK3_eq
      (fun k => (hJE k).2.2.2.2.2)
  -- Extract affine constants `κ₃ : ℝ` and `z₃ : ℂ`:
  let κ₃ : ℝ := F.DK v₃ i₀ - F.cK v₃ * α i₀
  let z₃ : ℂ := F.DB v₃ i₀ - F.b v₃ * (α i₀ : ℂ)
  have hDK3_aff : ∀ i, compOf H F.hH_herm i = c → F.DK v₃ i = κ₃ + F.cK v₃ * α i := by
    intro i hi
    have hC := r3_aff_of_comm_M0 F.hH_herm F.hH_diag c i₀ hi₀_c α
      (fun x => (F.DK v₃ x : ℂ)) (F.cK v₃ : ℂ) (by simpa [K₃J, hK3_eq] using hComm_K3) i hi
    have hR := congrArg Complex.re hC
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at hR
    dsimp only [κ₃]; linarith
  have hDB3_aff : ∀ i, compOf H F.hH_herm i = c → F.DB v₃ i = z₃ + F.b v₃ * (α i : ℂ) :=
    r3_aff_of_comm_M0 F.hH_herm F.hH_diag c i₀ hi₀_c α
      (F.DB v₃) (F.b v₃) (by simpa [B₃J, F.hB v₃] using hComm_B3)
  -- Step 2: Exact quadratic eigenvalue equation `k₃(μ k)² / 2 + |ζ₁|² + |ζ₂|² + |ζ₃|² = 2`!
  let ζ₃ : J → ℂ := fun k => z₃ + F.b v₃ * (μ k : ℂ)
  let k₃ : J → ℝ := fun k => κ₃ + F.cK v₃ * μ k
  let η₃ : J → ℝ := fun k => (ζ₁ k * star (ζ₂ k)).im
  have hB3J_eq : B₃J = z₃ • (1 : CMatrix J J) + F.b v₃ • M₀ := by
    ext u v; simp only [B₃J, restrictToComp, F.hB v₃, M₀, restrictH, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp [hDB3_aff u.1 u.2, F.hH_diag u.1]
    · have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h); simp [huv, huv']
  have hK3J_eq : K₃J = (κ₃ : ℂ) • (1 : CMatrix J J) + (F.cK v₃ : ℂ) • M₀ := by
    ext u v; simp only [K₃J, restrictToComp, hK3_eq, M₀, restrictH, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp [hDK3_aff u.1 u.2, F.hH_diag u.1]
    · have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h); simp [huv, huv']
  have hB3_ψM : ∀ k : J, F.B v₃ *ᵥ ψM k = ζ₃ k • ψM k := fun k => by
    ext x
    have h := hL_act_ψM (F.DB v₃) (F.b v₃) k x
    rw [← F.hB v₃] at h; rw [h]
    by_cases hx : compOf H F.hH_herm x = c
    · rw [dif_pos hx]; change (B₃J *ᵥ ψ k) ⟨x, hx⟩ = _
      rw [hB3J_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hM₀_ψ k]
      simp only [ψM, hx, dite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ζ₃]; ring
    · simp [ψM, hx]
  have hB3H_ψM : ∀ k : J, (F.B v₃)ᴴ *ᵥ ψM k = star (ζ₃ k) • ψM k := fun k => by
    have hB3H_inL : (F.B v₃)ᴴ = Matrix.diagonal (fun x => star (F.DB v₃ x)) + star (F.b v₃) • H := by
      rw [F.hB v₃, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, F.hH_herm.eq]
      congr 1; ext a b; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : b = a
      · subst h; simp
      · simp [h, Ne.symm h]
    have hB3JH : restrictToComp H F.hH_herm c (F.B v₃)ᴴ = star z₃ • (1 : CMatrix J J) + star (F.b v₃) • M₀ := by
      have h1 : restrictToComp H F.hH_herm c (F.B v₃)ᴴ = B₃Jᴴ := by
        ext u v; simp [restrictToComp, B₃J, Matrix.conjTranspose_apply]
      rw [h1, hB3J_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hM₀_h.eq]
    ext x
    have h := hL_act_ψM (fun y => star (F.DB v₃ y)) (star (F.b v₃)) k x
    rw [← hB3H_inL] at h; rw [h]
    by_cases hx : compOf H F.hH_herm x = c
    · rw [dif_pos hx, hB3JH, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hM₀_ψ k]
      simp only [ψM, hx, dite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ζ₃,
        star_add, star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    · simp [ψM, hx]
  have hK3_ψM : ∀ k : J, (F.A v₃ + F.E v₃) *ᵥ ψM k = (k₃ k : ℂ) • ψM k := fun k => by
    ext x
    have h := hL_act_ψM (fun y => (F.DK v₃ y : ℂ)) (F.cK v₃ : ℂ) k x
    rw [← hK3_eq] at h; rw [h]
    by_cases hx : compOf H F.hH_herm x = c
    · rw [dif_pos hx]; change (K₃J *ᵥ ψ k) ⟨x, hx⟩ = _
      rw [hK3J_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hM₀_ψ k]
      simp only [ψM, hx, dite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, k₃]; push_cast; ring
    · simp [ψM, hx]
  have hA3_ψM : ∀ k : J, F.A v₃ *ᵥ ψM k = (((k₃ k / 2 + η₃ k : ℝ) : ℂ)) • ψM k := fun k => by
    ext x
    have h1 := congrFun (hK3_ψM k) x
    have h2 := congrFun (hJE k).2.2.1 x
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at h1 h2 ⊢
    push_cast at h2 ⊢; linear_combination (h1 + h2) / 2
  have hE3_ψM : ∀ k : J, F.E v₃ *ᵥ ψM k = (((k₃ k / 2 - η₃ k : ℝ) : ℂ)) • ψM k := fun k => by
    ext x
    have h1 := congrFun (hK3_ψM k) x
    have h2 := congrFun (hJE k).2.2.1 x
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at h1 h2 ⊢
    push_cast at h2 ⊢; linear_combination (h1 - h2) / 2
  -- Extract the exact scalar laws for EVERY `k : J`:
  have hScalar : ∀ k : J,
      k₃ k * η₃ k = 0 ∧
      (k₃ k : ℂ) * ζ₃ k = 0 ∧
      k₃ k ^ 2 / 4 + η₃ k ^ 2 + Complex.normSq (ζ₃ k) = 1 ∧
      Complex.normSq (ζ₃ k) = Complex.normSq (ζ₁ k) + Complex.normSq (ζ₂ k) - 2 * η₃ k ^ 2 ∧
      k₃ k ^ 2 / 2 + Complex.normSq (ζ₁ k) + Complex.normSq (ζ₂ k) + Complex.normSq (ζ₃ k) = 2 ∧
      Complex.normSq (ζ₁ k) ≤ 1 ∧ Complex.normSq (ζ₂ k) ≤ 1 := fun k =>
    r3_joint_eigenspace_scalars F hONB hB1_norm hB2_norm (ψM k) (ζ₁ k) (ζ₂ k) (ζ₃ k) (k₃ k)
      (hψ_norm k) (hB1_ψM k) (hB2_ψM k) (hB3_ψM k) (hB3H_ψM k) (hA3_ψM k) (hE3_ψM k) (hJE k).2.2.2.1
  -- Step 3: Strictly convex quadratic in `μ k` → exact 2-point spectrum `{λ₀, λ₁}`!
  let Aq : ℝ := F.cK v₃ ^ 2 / 2 + Complex.normSq (F.b v₁) + Complex.normSq (F.b v₂) + Complex.normSq (F.b v₃)
  let Bq : ℝ := κ₃ * F.cK v₃ + 2 * (z₁ * star (F.b v₁)).re + 2 * (z₂ * star (F.b v₂)).re + 2 * (z₃ * star (F.b v₃)).re
  let Cq : ℝ := κ₃ ^ 2 / 2 + Complex.normSq z₁ + Complex.normSq z₂ + Complex.normSq z₃ - 2
  have hAq_pos : 0 < Aq := by
    dsimp only [Aq]
    rcases hb_ne with hb1 | hb2
    · linarith [sq_nonneg (F.cK v₃), Complex.normSq_pos.mpr hb1, Complex.normSq_nonneg (F.b v₂),
        Complex.normSq_nonneg (F.b v₃)]
    · linarith [sq_nonneg (F.cK v₃), Complex.normSq_nonneg (F.b v₁), Complex.normSq_pos.mpr hb2,
        Complex.normSq_nonneg (F.b v₃)]
  have hQuad_μ : ∀ k : J, Aq * μ k ^ 2 + Bq * μ k + Cq = 0 := by
    intro k
    have hNS_aff : ∀ (z b : ℂ) (t : ℝ),
        Complex.normSq (z + b * (t : ℂ)) = Complex.normSq z + 2 * (z * star b).re * t + Complex.normSq b * t ^ 2 := by
      intro z b t
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    have hQ := (hScalar k).2.2.2.2.1
    dsimp only [k₃, ζ₁, ζ₂, ζ₃] at hQ
    rw [hNS_aff z₁ (F.b v₁) (μ k), hNS_aff z₂ (F.b v₂) (μ k), hNS_aff z₃ (F.b v₃) (μ k)] at hQ
    dsimp only [Aq, Bq, Cq]; linear_combination hQ
  -- `M₀` is non-scalar (`H i₀ j₀ ≠ 0` with `i₀ ≠ j₀`), so `∃ k₀ k₁, μ k₀ ≠ μ k₁`!
  have hExists_two : ∃ k₀ k₁ : J, μ k₀ ≠ μ k₁ := by
    by_contra hAll; push_neg at hAll
    let x₀ : J := ⟨i₀, hi₀_c⟩
    let y₀ : J := ⟨j₀, hj₀_c⟩
    have hM_scalar : M₀ = (μ x₀ : ℂ) • (1 : CMatrix J J) := by
      have hD : Matrix.diagonal (fun k : J => (μ k : ℂ)) = (μ x₀ : ℂ) • (1 : CMatrix J J) := by
        ext a b; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases h : a = b
        · subst h; simp [hAll a x₀]
        · simp [h]
      rw [hSpec, hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQ_right]
    have hxy : x₀ ≠ y₀ := by
      intro hEq
      have hij : i₀ = j₀ := congrArg Subtype.val hEq
      subst hij; exact hHij₀ (F.hH_diag i₀)
    have hEnt := congrFun (congrFun hM_scalar x₀) y₀
    simp only [M₀, restrictH, restrictToComp, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.one_apply, hxy, ite_false, zero_add, smul_eq_mul, mul_zero] at hEnt
    exact hHij₀ hEnt
  obtain ⟨k₀, k₁, hμ_ne⟩ := hExists_two
  have hμ_two : ∀ k : J, μ k = μ k₀ ∨ μ k = μ k₁ := by
    intro k
    have h0 := hQuad_μ k₀; have h1 := hQuad_μ k₁; have hk := hQuad_μ k
    have hB_eq : Bq = -Aq * (μ k₀ + μ k₁) := by
      have hSub : (μ k₁ - μ k₀) * (Aq * (μ k₀ + μ k₁) + Bq) = 0 := by linear_combination h1 - h0
      linarith [(mul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr (Ne.symm hμ_ne))]
    have hProd : Aq * ((μ k - μ k₀) * (μ k - μ k₁)) = 0 := by
      linear_combination hk - h0 - (μ k - μ k₀) * hB_eq
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left hAq_pos.ne') with hA | hB
    · left; linarith
    · right; linarith
  have hMinPoly_of : ∀ (a b : ℝ), (∀ k : J, μ k = a ∨ μ k = b) →
      (M₀ - (a : ℂ) • (1 : CMatrix J J)) * (M₀ - (b : ℂ) • (1 : CMatrix J J)) = 0 := by
    intro a b hSpec2
    have hD0 : (Matrix.diagonal (fun k : J => (μ k : ℂ)) - (a : ℂ) • (1 : CMatrix J J)) *
        (Matrix.diagonal (fun k : J => (μ k : ℂ)) - (b : ℂ) • (1 : CMatrix J J)) = 0 := by
      ext u v
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, Matrix.zero_apply]
      by_cases huv : u = v
      · subst huv; simp only [ite_true]
        rcases hSpec2 u with hu | hu <;> rw [hu] <;> ring
      · simp [huv]
    have h1 : M₀ - (a : ℂ) • (1 : CMatrix J J) =
        Q * (Matrix.diagonal (fun k : J => (μ k : ℂ)) - (a : ℂ) • (1 : CMatrix J J)) * Qᴴ := by
      rw [hSpec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_right]
    have h2 : M₀ - (b : ℂ) • (1 : CMatrix J J) =
        Q * (Matrix.diagonal (fun k : J => (μ k : ℂ)) - (b : ℂ) • (1 : CMatrix J J)) * Qᴴ := by
      rw [hSpec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_right]
    rw [h1, h2]
    calc Q * (Matrix.diagonal (fun k : J => (μ k : ℂ)) - (a : ℂ) • 1) * Qᴴ *
          (Q * (Matrix.diagonal (fun k : J => (μ k : ℂ)) - (b : ℂ) • 1) * Qᴴ)
        = Q * ((Matrix.diagonal (fun k : J => (μ k : ℂ)) - (a : ℂ) • 1) * (Qᴴ * Q) *
          (Matrix.diagonal (fun k : J => (μ k : ℂ)) - (b : ℂ) • 1)) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQ_left, Matrix.mul_one, hD0, Matrix.mul_zero, Matrix.zero_mul]
  -- Step 4: Exact dichotomy on `F.cK v₃ = 0` vs `F.cK v₃ ≠ 0`!
  by_cases hc3 : F.cK v₃ = 0
  · -- Subcase I: `F.cK v₃ = 0` → `κ₃ = 0` and Component-Wise Pure-Choi on `c`!
    have hκ3_zero : κ₃ = 0 := by
      by_contra hκ_ne
      have hKill : ∀ k : J, ζ₁ k = 0 ∧ ζ₂ k = 0 := by
        intro k
        have hSc := hScalar k
        have hk_eq : k₃ k = κ₃ := by simp [k₃, hc3]
        rw [hk_eq] at hSc
        have hη0 : η₃ k = 0 := (mul_eq_zero.mp hSc.1).resolve_left hκ_ne
        have hζ30 : ζ₃ k = 0 := (mul_eq_zero.mp hSc.2.1).resolve_left (Complex.ofReal_ne_zero.mpr hκ_ne)
        have hκ4 : κ₃ ^ 2 = 4 := by
          have h := hSc.2.2.1; rw [hη0, hζ30, map_zero] at h; linarith
        have hSum0 : Complex.normSq (ζ₁ k) + Complex.normSq (ζ₂ k) = 0 := by
          have h := hSc.2.2.2.2.1; rw [hκ4, hζ30, map_zero] at h; linarith
        exact ⟨Complex.normSq_eq_zero.mp (le_antisymm (by linarith [Complex.normSq_nonneg (ζ₂ k)]) (Complex.normSq_nonneg _)),
               Complex.normSq_eq_zero.mp (le_antisymm (by linarith [Complex.normSq_nonneg (ζ₁ k)]) (Complex.normSq_nonneg _))⟩
      have h0 := hKill k₀; have h1 := hKill k₁
      have hμ_diff : ((μ k₀ - μ k₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hμ_ne)
      rcases hb_ne with hb1 | hb2
      · have hEq : F.b v₁ * ((μ k₀ - μ k₁ : ℝ) : ℂ) = 0 := by
          dsimp only [ζ₁] at h0 h1; push_cast; linear_combination h0.1 - h1.1
        exact hb1 ((mul_eq_zero.mp hEq).resolve_right hμ_diff)
      · have hEq : F.b v₂ * ((μ k₀ - μ k₁ : ℝ) : ℂ) = 0 := by
          dsimp only [ζ₂] at h0 h1; push_cast; linear_combination h0.2 - h1.2
        exact hb2 ((mul_eq_zero.mp hEq).resolve_right hμ_diff)
    have hA_eig_of_μ : ∃ (f₁ f₂ f₃ : ℝ → ℂ), ∀ k : J,
        F.A v₁ *ᵥ ψM k = f₁ (μ k) • ψM k ∧ F.E v₁ *ᵥ ψM k = (-f₁ (μ k)) • ψM k ∧
        F.A v₂ *ᵥ ψM k = f₂ (μ k) • ψM k ∧ F.E v₂ *ᵥ ψM k = (-f₂ (μ k)) • ψM k ∧
        F.A v₃ *ᵥ ψM k = f₃ (μ k) • ψM k ∧ F.E v₃ *ᵥ ψM k = (-f₃ (μ k)) • ψM k := by
      let z1of : ℝ → ℂ := fun t => z₁ + F.b v₁ * (t : ℂ)
      let z2of : ℝ → ℂ := fun t => z₂ + F.b v₂ * (t : ℂ)
      let z3of : ℝ → ℂ := fun t => z₃ + F.b v₃ * (t : ℂ)
      let ηof : ℝ → ℝ := fun t => (z1of t * star (z2of t)).im
      let f₁ : ℝ → ℂ := fun t =>
        if ηof t ^ 2 = 1 then 0 else
          (-Complex.I * (z2of t * star (z3of t)) + (ηof t : ℂ) * (z1of t * star (z3of t))) /
            ((1 - ηof t ^ 2 : ℝ) : ℂ)
      let f₂ : ℝ → ℂ := fun t =>
        if ηof t ^ 2 = 1 then 0 else
          (Complex.I * (z1of t * star (z3of t)) + (ηof t : ℂ) * (z2of t * star (z3of t))) /
            ((1 - ηof t ^ 2 : ℝ) : ℂ)
      let f₃ : ℝ → ℂ := fun t => (ηof t : ℂ)
      refine ⟨f₁, f₂, f₃, fun k => ?_⟩
      have hk0 : k₃ k = 0 := by simp [k₃, hc3, hκ3_zero]
      have hSc := hScalar k
      exact r3_comp_pureChoi_A_eigs F hONB hc1 hc2 hB1_norm hB2_norm z₁ z₂ z₃ (μ k) (ψM k)
        (hB1_ψM k) (hB2_ψM k) (hB3H_ψM k) (hK1_ψM k) (hK2_ψM k)
        (by simpa only [hk0, zero_div, zero_add] using hA3_ψM k)
        (by simpa only [hk0, zero_div, zero_sub, Complex.ofReal_neg] using hE3_ψM k)
        (by have h := hSc.2.2.1; rw [hk0] at h; linarith)
        (by have h := hSc.2.2.2.2.1; rw [hk0] at h; linarith)
        hSc.2.2.2.2.2.1 hSc.2.2.2.2.2.2
    have hPure_of_eig : ∀ (X : CMatrix M M) (hXh : X.IsHermitian) (f : ℝ → ℂ),
        (∀ k : J, X *ᵥ ψM k = f (μ k) • ψM k) →
        (∀ i j, compOf H F.hH_herm i = c → compOf H F.hH_herm j ≠ c → X i j = 0) ∧
        InStrictB2L (restrictH H F.hH_herm c) (restrictToComp H F.hH_herm c X) :=
      fun X hXh f hEig =>
        r3_pure_choi_of_comp_eigenvectors F.hH_herm F.hH_diag c α Q μ hQ_right hSpec
          k₀ k₁ hμ_ne hμ_two X hXh f hEig
    obtain ⟨f₁, f₂, f₃, hf⟩ := hA_eig_of_μ
    have hP_A1 := hPure_of_eig (F.A v₁) (F.A_herm v₁) f₁ (fun k => (hf k).1)
    have hP_E1 := hPure_of_eig (F.E v₁) (F.E_herm v₁) (fun t => -f₁ t) (fun k => (hf k).2.1)
    have hP_A2 := hPure_of_eig (F.A v₂) (F.A_herm v₂) f₂ (fun k => (hf k).2.2.1)
    have hP_E2 := hPure_of_eig (F.E v₂) (F.E_herm v₂) (fun t => -f₂ t) (fun k => (hf k).2.2.2.1)
    have hP_A3 := hPure_of_eig (F.A v₃) (F.A_herm v₃) f₃ (fun k => (hf k).2.2.2.2.1)
    have hP_E3 := hPure_of_eig (F.E v₃) (F.E_herm v₃) (fun t => -f₃ t) (fun k => (hf k).2.2.2.2.2)
    refine ⟨κ₃, z₃, μ k₀, μ k₁, fun i hi => ⟨hDK3_aff i hi, hDB3_aff i hi⟩, hμ_ne,
      hMinPoly_of (μ k₀) (μ k₁) hμ_two, Or.inl ⟨hc3, hκ3_zero, fun v => ?_⟩⟩
    have hv := vec3_onb_expand hONB v
    have hRsmul : ∀ (r : ℝ) (X : CMatrix M M), r • X = (r : ℂ) • X := fun r X => by
      ext i j; simp [Complex.real_smul]
    have hAv : F.A v = (vec3Dot v v₁ : ℂ) • F.A v₁ + (vec3Dot v v₂ : ℂ) • F.A v₂ +
        (vec3Dot v v₃ : ℂ) • F.A v₃ := by
      conv_lhs => rw [hv]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hRsmul, hRsmul, hRsmul]
    have hEv : F.E v = (vec3Dot v v₁ : ℂ) • F.E v₁ + (vec3Dot v v₂ : ℂ) • F.E v₂ +
        (vec3Dot v v₃ : ℂ) • F.E v₃ := by
      conv_lhs => rw [hv]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hRsmul, hRsmul, hRsmul]
    refine ⟨fun i j hi hj => ?_, ?_, ?_⟩
    · rw [hAv, hEv]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        hP_A1.1 i j hi hj, hP_A2.1 i j hi hj, hP_A3.1 i j hi hj,
        hP_E1.1 i j hi hj, hP_E2.1 i j hi hj, hP_E3.1 i j hi hj, mul_zero, add_zero, and_self]
    · have hR : restrictToComp H F.hH_herm c (F.A v) =
          (vec3Dot v v₁ : ℂ) • restrictToComp H F.hH_herm c (F.A v₁) +
          (vec3Dot v v₂ : ℂ) • restrictToComp H F.hH_herm c (F.A v₂) +
          (vec3Dot v v₃ : ℂ) • restrictToComp H F.hH_herm c (F.A v₃) := by
        ext a b; simp [restrictToComp, hAv]
      rw [hR]
      exact inStrictB2L_add (inStrictB2L_add (inStrictB2L_smul _ hP_A1.2)
        (inStrictB2L_smul _ hP_A2.2)) (inStrictB2L_smul _ hP_A3.2)
    · have hR : restrictToComp H F.hH_herm c (F.E v) =
          (vec3Dot v v₁ : ℂ) • restrictToComp H F.hH_herm c (F.E v₁) +
          (vec3Dot v v₂ : ℂ) • restrictToComp H F.hH_herm c (F.E v₂) +
          (vec3Dot v v₃ : ℂ) • restrictToComp H F.hH_herm c (F.E v₃) := by
        ext a b; simp [restrictToComp, hEv]
      rw [hR]
      exact inStrictB2L_add (inStrictB2L_add (inStrictB2L_smul _ hP_E1.2)
        (inStrictB2L_smul _ hP_E2.2)) (inStrictB2L_smul _ hP_E3.2)
  · -- Subcase II: `F.cK v₃ ≠ 0` → Exact Control D on `c`!
    have hHit_of_ne : ∀ k : J, k₃ k ≠ 0 →
        k₃ k ^ 2 = 4 ∧ ζ₁ k = 0 ∧ ζ₂ k = 0 ∧ ζ₃ k = 0 := by
      intro k hk_ne
      have hSc := hScalar k
      have hη0 : η₃ k = 0 := (mul_eq_zero.mp hSc.1).resolve_left hk_ne
      have hζ30 : ζ₃ k = 0 := (mul_eq_zero.mp hSc.2.1).resolve_left (Complex.ofReal_ne_zero.mpr hk_ne)
      have hk4 : k₃ k ^ 2 = 4 := by have h := hSc.2.2.1; rw [hη0, hζ30, map_zero] at h; linarith
      have hSum0 : Complex.normSq (ζ₁ k) + Complex.normSq (ζ₂ k) = 0 := by
        have h := hSc.2.2.2.2.1; rw [hk4, hζ30, map_zero] at h; linarith
      exact ⟨hk4,
        Complex.normSq_eq_zero.mp (le_antisymm (by linarith [Complex.normSq_nonneg (ζ₂ k)]) (Complex.normSq_nonneg _)),
        Complex.normSq_eq_zero.mp (le_antisymm (by linarith [Complex.normSq_nonneg (ζ₁ k)]) (Complex.normSq_nonneg _)),
        hζ30⟩
    have hNotBoth : ¬ (k₃ k₀ ≠ 0 ∧ k₃ k₁ ≠ 0) := by
      rintro ⟨h0, h1⟩
      have hH0 := hHit_of_ne k₀ h0; have hH1 := hHit_of_ne k₁ h1
      have hμ_diff : ((μ k₀ - μ k₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hμ_ne)
      rcases hb_ne with hb1 | hb2
      · have hEq : F.b v₁ * ((μ k₀ - μ k₁ : ℝ) : ℂ) = 0 := by
          dsimp only [ζ₁] at hH0 hH1; push_cast; linear_combination hH0.2.1 - hH1.2.1
        exact hb1 ((mul_eq_zero.mp hEq).resolve_right hμ_diff)
      · have hEq : F.b v₂ * ((μ k₀ - μ k₁ : ℝ) : ℂ) = 0 := by
          dsimp only [ζ₂] at hH0 hH1; push_cast; linear_combination hH0.2.2.1 - hH1.2.2.1
        exact hb2 ((mul_eq_zero.mp hEq).resolve_right hμ_diff)
    have hAtLeastOne : k₃ k₀ ≠ 0 ∨ k₃ k₁ ≠ 0 := by
      by_contra h0; push_neg at h0
      have hSub : F.cK v₃ * (μ k₀ - μ k₁) = 0 := by dsimp only [k₃] at h0; linarith
      exact hc3 ((mul_eq_zero.mp hSub).resolve_right (sub_ne_zero.mpr hμ_ne))
    by_cases hk0_zero : k₃ k₀ = 0
    · have hk1_ne : k₃ k₁ ≠ 0 := hAtLeastOne.resolve_left (not_not.mpr hk0_zero)
      have hH1 := hHit_of_ne k₁ hk1_ne
      exact ⟨κ₃, z₃, μ k₀, μ k₁, fun i hi => ⟨hDK3_aff i hi, hDB3_aff i hi⟩, hμ_ne,
        hMinPoly_of (μ k₀) (μ k₁) hμ_two, Or.inr ⟨hc3, hk0_zero, hH1.1, hH1.2.1, hH1.2.2.1, hH1.2.2.2⟩⟩
    · have hk1_zero : k₃ k₁ = 0 := by
        by_contra h1; exact hNotBoth ⟨hk0_zero, h1⟩
      have hH0 := hHit_of_ne k₀ hk0_zero
      have hμ_two' : ∀ k : J, μ k = μ k₁ ∨ μ k = μ k₀ := fun k => (hμ_two k).symm
      exact ⟨κ₃, z₃, μ k₁, μ k₀, fun i hi => ⟨hDK3_aff i hi, hDB3_aff i hi⟩, Ne.symm hμ_ne,
        hMinPoly_of (μ k₁) (μ k₀) hμ_two', Or.inr ⟨hc3, hk1_zero, hH0.1, hH0.2.1, hH0.2.2.1, hH0.2.2.2⟩⟩

end UnifiedJointEigenspaceMaster

/-! ### Section 5: Master One-Site Classification (`r = 3`, Literal `QuantumContext B`) -/

section MasterOneSiteClassification

/-- **Universal Commuting-Normal Theorem on `ker(F.cK)`:**
For EVERY equatorial block family `F : R3BlockFamily M H (-1)` and EVERY oriented ONB `(v₁, v₂, v₃)`
with `F.cK v₁ = 0` and `F.cK v₂ = 0`, `F.B v₁` and `F.B v₂` are globally commuting normal matrices! -/
theorem r3_universal_ker_cK_B_comm_normal
    {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0) :
    F.B v₁ * (F.B v₁)ᴴ = (F.B v₁)ᴴ * F.B v₁ ∧
    F.B v₂ * (F.B v₂)ᴴ = (F.B v₂)ᴴ * F.B v₂ ∧
    F.B v₁ * F.B v₂ = F.B v₂ * F.B v₁ := by
  by_cases hR2 : (F.b v₁ * star (F.b v₂)).im ≠ 0
  · exact (r3_rank2_B1_B2_affine_and_commuting_normal F v₁ v₂ v₃ hONB hc1 hc2 hR2).2
  · push_neg at hR2
    by_cases hZero : F.b v₁ = 0 ∧ F.b v₂ = 0
    · -- Rank 0: both `B v₁` and `B v₂` are diagonal!
      have hB1 : F.B v₁ = Matrix.diagonal (F.DB v₁) := by rw [F.hB v₁, hZero.1, zero_smul, add_zero]
      have hB2 : F.B v₂ = Matrix.diagonal (F.DB v₂) := by rw [F.hB v₂, hZero.2, zero_smul, add_zero]
      have hDiagNorm : ∀ d : M → ℂ,
          Matrix.diagonal d * (Matrix.diagonal d)ᴴ = (Matrix.diagonal d)ᴴ * Matrix.diagonal d := fun d => by
        have hH : (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun k => star (d k)) := by
          ext a b; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases h : b = a
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [hH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        ext a b; simp only [Matrix.diagonal_apply]; by_cases h : a = b <;> simp [h, mul_comm]
      refine ⟨by rw [hB1]; exact hDiagNorm _, by rw [hB2]; exact hDiagNorm _, ?_⟩
      rw [hB1, hB2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext a b; simp only [Matrix.diagonal_apply]; by_cases h : a = b <;> simp [h, mul_comm]
    · -- Rank 1: rotate `(v₁, v₂)` to `(w₁, w₂)` with `b w₁ = 0, b w₂ ≠ 0`, phase-rotate `B` so `b w₂ = r > 0`!
      have hNormSqPos : 0 < Complex.normSq (F.b v₁) + Complex.normSq (F.b v₂) := by
        by_cases h1 : F.b v₁ = 0
        · have h2 : F.b v₂ ≠ 0 := fun h2 => hZero ⟨h1, h2⟩
          linarith [Complex.normSq_nonneg (F.b v₁), Complex.normSq_pos.mpr h2]
        · linarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg (F.b v₂)]
      let R : ℝ := Real.sqrt (Complex.normSq (F.b v₁) + Complex.normSq (F.b v₂))
      have hR_pos : 0 < R := Real.sqrt_pos.mpr hNormSqPos
      -- Pick a unit complex phase `u` (`u * star u = 1`) aligning `F.b v₁, F.b v₂` to `ℝ`:
      have hPhase : ∃ u : ℂ, u * star u = 1 ∧ (u * F.b v₁).im = 0 ∧ (u * F.b v₂).im = 0 := by
        by_cases h1 : F.b v₁ = 0
        · have h2 : F.b v₂ ≠ 0 := fun h2 => hZero ⟨h1, h2⟩
          let n2 : ℝ := Real.sqrt (Complex.normSq (F.b v₂))
          have hn2_pos : 0 < n2 := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr h2)
          let u : ℂ := star (F.b v₂) / (n2 : ℂ)
          have hu : u * star u = 1 := by
            dsimp only [u]; rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
            have hM : (starRingEnd ℂ) (F.b v₂) * F.b v₂ = (Complex.normSq (F.b v₂) : ℂ) := by
              rw [mul_comm]; exact Complex.mul_conj _
            have hn2_sq : (n2 : ℂ) * (n2 : ℂ) = (Complex.normSq (F.b v₂) : ℂ) := by
              have hsq : n2 * n2 = Complex.normSq (F.b v₂) := Real.mul_self_sqrt (Complex.normSq_nonneg _)
              exact_mod_cast hsq
            rw [div_mul_div_comm, hM, hn2_sq, div_self (Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr h2).ne')]
          refine ⟨u, hu, by simp [h1], ?_⟩
          have hVal : u * F.b v₂ = (n2 : ℂ) := by
            dsimp only [u]
            have hM : star (F.b v₂) * F.b v₂ = (Complex.normSq (F.b v₂) : ℂ) := by
              rw [mul_comm, Complex.star_def]; exact Complex.mul_conj _
            have hsq : (n2 : ℂ) * (n2 : ℂ) = (Complex.normSq (F.b v₂) : ℂ) := by
              exact_mod_cast Real.mul_self_sqrt (Complex.normSq_nonneg _)
            rw [div_mul_eq_mul_div, hM, ← hsq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hn2_pos.ne')]
          rw [hVal, Complex.ofReal_im]
        · let n1 : ℝ := Real.sqrt (Complex.normSq (F.b v₁))
          have hn1_pos : 0 < n1 := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr h1)
          let u : ℂ := star (F.b v₁) / (n1 : ℂ)
          have hu : u * star u = 1 := by
            dsimp only [u]; rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
            have hM : (starRingEnd ℂ) (F.b v₁) * F.b v₁ = (Complex.normSq (F.b v₁) : ℂ) := by
              rw [mul_comm]; exact Complex.mul_conj _
            have hn1_sq : (n1 : ℂ) * (n1 : ℂ) = (Complex.normSq (F.b v₁) : ℂ) := by
              exact_mod_cast Real.mul_self_sqrt (Complex.normSq_nonneg _)
            rw [div_mul_div_comm, hM, hn1_sq, div_self (Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr h1).ne')]
          have hVal1 : u * F.b v₁ = (n1 : ℂ) := by
            dsimp only [u]
            have hM : star (F.b v₁) * F.b v₁ = (Complex.normSq (F.b v₁) : ℂ) := by
              rw [mul_comm, Complex.star_def]; exact Complex.mul_conj _
            have hsq : (n1 : ℂ) * (n1 : ℂ) = (Complex.normSq (F.b v₁) : ℂ) := by
              exact_mod_cast Real.mul_self_sqrt (Complex.normSq_nonneg _)
            rw [div_mul_eq_mul_div, hM, ← hsq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hn1_pos.ne')]
          have hIm2 : (u * F.b v₂).im = 0 := by
            have hC : (star (F.b v₁) * F.b v₂).im = -(F.b v₁ * star (F.b v₂)).im := by
              have hS : star (F.b v₁ * star (F.b v₂)) = star (F.b v₁) * F.b v₂ := by rw [star_mul', star_star]
              rw [← hS, Complex.star_def, Complex.conj_im]
            dsimp only [u]
            rw [div_mul_eq_mul_div, Complex.div_ofReal_im, hC, hR2, neg_zero, zero_div]
          exact ⟨u, hu, by rw [hVal1, Complex.ofReal_im], hIm2⟩
      obtain ⟨u, hu, hIm1, hIm2⟩ := hPhase
      let G := phaseRotateB F u hu
      let x1 : ℝ := (G.b v₁).re
      let x2 : ℝ := (G.b v₂).re
      have hGb1 : G.b v₁ = (x1 : ℂ) := Complex.ext rfl (by simpa [G, phaseRotateB] using hIm1)
      have hGb2 : G.b v₂ = (x2 : ℂ) := Complex.ext rfl (by simpa [G, phaseRotateB] using hIm2)
      have hXsq : x1 ^ 2 + x2 ^ 2 = R ^ 2 := by
        have h1 : Complex.normSq (G.b v₁) = Complex.normSq (F.b v₁) := by
          change Complex.normSq (u * F.b v₁) = _
          rw [Complex.normSq_mul]
          have huN : Complex.normSq u = 1 := by
            have h := congrArg Complex.re hu
            rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at h; exact h
          rw [huN, one_mul]
        have h2 : Complex.normSq (G.b v₂) = Complex.normSq (F.b v₂) := by
          change Complex.normSq (u * F.b v₂) = _
          rw [Complex.normSq_mul]
          have huN : Complex.normSq u = 1 := by
            have h := congrArg Complex.re hu
            rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at h; exact h
          rw [huN, one_mul]
        rw [hGb1, Complex.normSq_ofReal] at h1
        rw [hGb2, Complex.normSq_ofReal] at h2
        have hRsq : R ^ 2 = Complex.normSq (F.b v₁) + Complex.normSq (F.b v₂) := Real.sq_sqrt hNormSqPos.le
        linarith
      let cθ : ℝ := x2 / R
      let sθ : ℝ := -x1 / R
      have hcs : cθ ^ 2 + sθ ^ 2 = 1 := by
        dsimp only [cθ, sθ]
        have hRne : R ^ 2 ≠ 0 := pow_ne_zero 2 hR_pos.ne'
        field_simp [hR_pos.ne']; linarith
      let w₁ : Fin 3 → ℝ := cθ • v₁ + sθ • v₂
      let w₂ : Fin 3 → ℝ := (-sθ) • v₁ + cθ • v₂
      have hwONB : IsOrientedONB w₁ w₂ v₃ := isOrientedONB_rotate_plane hONB cθ sθ hcs
      have hGw1_cK : G.cK w₁ = 0 := by simp [G, phaseRotateB, w₁, map_add, map_smul, hc1, hc2]
      have hGw2_cK : G.cK w₂ = 0 := by simp [G, phaseRotateB, w₂, map_add, map_smul, hc1, hc2]
      have hGw1_b : G.b w₁ = 0 := by
        simp only [w₁, map_add, map_smul, hGb1, hGb2, Complex.real_smul]
        have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
        dsimp only [cθ, sθ]; push_cast; field_simp [hRne]; ring
      have hGw2_b : G.b w₂ = (R : ℂ) := by
        simp only [w₂, map_add, map_smul, hGb1, hGb2, Complex.real_smul]
        have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
        have hXsqC : (x1 : ℂ) ^ 2 + (x2 : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast hXsq
        dsimp only [cθ, sθ]; push_cast; field_simp [hRne]; linear_combination hXsqC
      obtain ⟨hNw1, hNw2, hC12⟩ :=
        r3_rank1_B1_B2_commuting_normal G w₁ w₂ v₃ hwONB hGw1_cK hGw2_cK R hR_pos hGw1_b hGw2_b
      -- Express `v₁, v₂` in terms of `w₁, w₂` (`v₁ = cθ w₁ - sθ w₂`, `v₂ = sθ w₁ + cθ w₂`)!
      have hv1_eq : v₁ = cθ • w₁ + (-sθ) • w₂ := by
        ext k; simp only [w₁, w₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -(v₁ k) * hcs
      have hv2_eq : v₂ = sθ • w₁ + cθ • w₂ := by
        ext k; simp only [w₁, w₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -(v₂ k) * hcs
      -- Since `G.B w₁, G.B w₂` are commuting normal, by Fuglede's lemma (`B₁ B₂ᴴ = B₂ᴴ B₁`, Wait: `G.B w₁` is DIAGONAL!),
      -- `G.B w₁` commutes with `(G.B w₂)ᴴ` TOO (`G.B w₁ = diag` commutes with `G.B w₂` ↔ commutes with `(G.B w₂)ᴴ`!)!
      have hC12H : G.B w₁ * (G.B w₂)ᴴ = (G.B w₂)ᴴ * G.B w₁ := by
        have hB1d : G.B w₁ = Matrix.diagonal (G.DB w₁) := by rw [G.hB w₁, hGw1_b, zero_smul, add_zero]
        have hB2H : (G.B w₂)ᴴ = Matrix.diagonal (fun k => star (G.DB w₂ k)) + (R : ℂ) • H := by
          rw [G.hB w₂, hGw2_b, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, G.hH_herm.eq,
            Complex.star_def, Complex.conj_ofReal]
          congr 1; ext a b; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases h : b = a
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [hB1d, hB2H]
        ext a b
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply,
          Matrix.smul_apply, smul_eq_mul]
        by_cases hab : a = b
        · subst hab; simp; ring
        · simp only [hab, ite_false, zero_add]
          have hEnt := congrFun (congrFun hC12 a) b
          rw [hB1d, G.hB w₂, hGw2_b] at hEnt
          simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
            Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, hab, ite_false, zero_add] at hEnt
          linear_combination hEnt
      have hC21H : G.B w₂ * (G.B w₁)ᴴ = (G.B w₁)ᴴ * G.B w₂ := by
        have h := congrArg Matrix.conjTranspose hC12H
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
      have hLinNorm : ∀ a b : ℝ,
          let X := G.B (a • w₁ + b • w₂)
          X * Xᴴ = Xᴴ * X := by
        intro a b X
        have hX : X = (a : ℂ) • G.B w₁ + (b : ℂ) • G.B w₂ := by
          dsimp only [X]; rw [map_add, map_smul, map_smul]
          ext i j; simp [Complex.real_smul]
        rw [hX, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          hNw1, hNw2, hC12H, hC21H]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hLinComm : G.B v₁ * G.B v₂ = G.B v₂ * G.B v₁ := by
        have h1 : G.B v₁ = (cθ : ℂ) • G.B w₁ + ((-sθ : ℝ) : ℂ) • G.B w₂ := by
          conv_lhs => rw [hv1_eq]
          rw [map_add, map_smul, map_smul]; ext i j; simp [Complex.real_smul]
        have h2 : G.B v₂ = (sθ : ℂ) • G.B w₁ + (cθ : ℂ) • G.B w₂ := by
          conv_lhs => rw [hv2_eq]
          rw [map_add, map_smul, map_smul]; ext i j; simp [Complex.real_smul]
        rw [h1, h2]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hC12]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hGN1 : G.B v₁ * (G.B v₁)ᴴ = (G.B v₁)ᴴ * G.B v₁ := by
        rw [hv1_eq]; exact hLinNorm cθ (-sθ)
      have hGN2 : G.B v₂ * (G.B v₂)ᴴ = (G.B v₂)ᴴ * G.B v₂ := by
        rw [hv2_eq]; exact hLinNorm sθ cθ
      have hu_ne : u ≠ 0 := fun h => by rw [h, zero_mul] at hu; exact zero_ne_one hu
      have hUnwrapNorm : ∀ v, G.B v * (G.B v)ᴴ = (G.B v)ᴴ * G.B v →
          F.B v * (F.B v)ᴴ = (F.B v)ᴴ * F.B v := by
        intro v h
        change (u • F.B v) * (u • F.B v)ᴴ = (u • F.B v)ᴴ * (u • F.B v) at h
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, smul_smul, mul_comm (star u) u, hu, one_smul, one_smul] at h
        exact h
      refine ⟨hUnwrapNorm v₁ hGN1, hUnwrapNorm v₂ hGN2, ?_⟩
      change (u • F.B v₁) * (u • F.B v₂) = (u • F.B v₂) * (u • F.B v₁) at hLinComm
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul] at hLinComm
      have hu2_ne : u * u ≠ 0 := mul_ne_zero hu_ne hu_ne
      ext a b
      have h := congrFun (congrFun hLinComm a) b
      simp only [Matrix.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ hu2_ne h

/-- **6-Line Core Involution Lemma:**
If on a non-isolated component `c` of `H`, `2 r (H|_c²) + (s a + s b) H = 0` holds at every
off-diagonal pair `(a, b)` with `r > 0` and real `s`, then `M₁ := restrictH H hH c + diag(s/(2r))`
has strictly diagonal square `M₁² = δ² • 1` (`δ > 0`), so `Gtilde := δ⁻¹ • M₁` is a Hermitian involution! -/
theorem r3_involution_of_inL_block_sq_diag
    {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (hH : H.IsHermitian) (hH_diag : ∀ i, H i i = 0)
    (c : GraphComp H hH) (i₀ j₀ : M)
    (hi₀_c : compOf H hH i₀ = c) (hj₀_c : compOf H hH j₀ = c) (hHij₀ : H i₀ j₀ ≠ 0)
    (r : ℝ) (hr : 0 < r) (s : M → ℝ)
    (hOff : ∀ (a b : {i : M // compOf H hH i = c}), a ≠ b →
      ((2 * r : ℝ) : ℂ) * (restrictH H hH c * restrictH H hH c) a b +
      (((s a.1 + s b.1 : ℝ) : ℂ)) * H a.1 b.1 = 0) :
    ∃ (Δ' : {i : M // compOf H hH i = c} → ℝ) (δ : ℝ), 0 < δ ∧
      let Gtilde := ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun i => (Δ' i : ℂ)))
      Gtilde.IsHermitian ∧ Gtilde * Gtilde = 1 := by
  let J := {i : M // compOf H hH i = c}
  let Δ' : J → ℝ := fun x => s x.1 / (2 * r)
  let M₁ : CMatrix J J := restrictH H hH c + Matrix.diagonal (fun x => (Δ' x : ℂ))
  have hM₁_h : M₁.IsHermitian := by
    ext u v; simp only [M₁, restrictH, restrictToComp, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.diagonal_apply, star_add]
    have h1 := congrFun (congrFun hH.eq u.1) v.1
    simp only [Matrix.conjTranspose_apply] at h1
    rw [h1]; congr 1
    by_cases huv : v = u
    · subst huv; simp
    · simp [huv, Ne.symm huv]
  have hM₁_sq_off : ∀ u v : J, u ≠ v → (M₁ * M₁) u v = 0 := by
    intro u v huv
    have hExp : (M₁ * M₁) u v = (restrictH H hH c * restrictH H hH c) u v +
        (((Δ' u + Δ' v : ℝ) : ℂ)) * H u.1 v.1 := by
      simp only [M₁, Matrix.add_mul, Matrix.mul_add, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.diagonal_mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply, huv, ite_false,
        add_zero, restrictH, restrictToComp]
      push_cast; ring
    rw [hExp]
    have hO := hOff u v huv
    have h2r : ((2 * r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hSum : ((2 * r : ℝ) : ℂ) * (((Δ' u + Δ' v : ℝ) : ℂ)) = ((s u.1 + s v.1 : ℝ) : ℂ) := by
      dsimp only [Δ']
      have hR : (2 * r) * (s u.1 / (2 * r) + s v.1 / (2 * r)) = s u.1 + s v.1 := by
        field_simp [hr.ne']
      exact_mod_cast hR
    have hMul : ((2 * r : ℝ) : ℂ) * ((restrictH H hH c * restrictH H hH c) u v +
        (((Δ' u + Δ' v : ℝ) : ℂ)) * H u.1 v.1) = 0 := by
      linear_combination hO + H u.1 v.1 * hSum
    exact (mul_eq_zero.mp hMul).resolve_left h2r
  have hM₁_sq_diag : M₁ * M₁ = Matrix.diagonal (fun u : J => (M₁ * M₁) u u) := by
    ext u v; simp only [Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, hM₁_sq_off u v huv]
  -- `M₁` commutes with `M₁² = diag(γ)`, so `γ` is constant on connected component `c`!
  have hComm : M₁ * Matrix.diagonal (fun u : J => (M₁ * M₁) u u) =
      Matrix.diagonal (fun u : J => (M₁ * M₁) u u) * M₁ := by
    rw [← hM₁_sq_diag, Matrix.mul_assoc]
  have hγ_const : ∀ u : J, (M₁ * M₁) u u = (M₁ * M₁) ⟨i₀, hi₀_c⟩ ⟨i₀, hi₀_c⟩ := by
    have hEdge : ∀ a b : M, a ≠ b → H a b ≠ 0 →
        (if ha : compOf H hH a = c then (M₁ * M₁) ⟨a, ha⟩ ⟨a, ha⟩ else 0) =
        (if hb : compOf H hH b = c then (M₁ * M₁) ⟨b, hb⟩ ⟨b, hb⟩ else 0) := by
      intro a b hab hHab
      by_cases ha : compOf H hH a = c
      · have hb : compOf H hH b = c :=
          ha.symm.trans ((compOf_eq_iff H hH a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)) |>.symm
        rw [dif_pos ha, dif_pos hb]
        have hEnt := congrFun (congrFun hComm ⟨a, ha⟩) ⟨b, hb⟩
        have habJ : (⟨a, ha⟩ : J) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val h)
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, M₁, restrictH, restrictToComp,
          Matrix.add_apply, Matrix.diagonal_apply, habJ, ite_false, add_zero] at hEnt
        have hSub : ((M₁ * M₁) ⟨b, hb⟩ ⟨b, hb⟩ - (M₁ * M₁) ⟨a, ha⟩ ⟨a, ha⟩) * H a b = 0 := by
          linear_combination hEnt
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_right hHab)).symm
      · have hb : compOf H hH b ≠ c := fun hb => ha <|
          ((compOf_eq_iff H hH a b).mpr (Relation.ReflTransGen.single ⟨hab, hHab⟩)).trans hb
        rw [dif_neg ha, dif_neg hb]
    intro u
    have hEq := const_on_comp_of_edge_eq hH
      (fun x => if hx : compOf H hH x = c then (M₁ * M₁) ⟨x, hx⟩ ⟨x, hx⟩ else 0)
      hEdge (u.2.trans hi₀_c.symm)
    simpa [u.2, hi₀_c] using hEq
  let x₀ : J := ⟨i₀, hi₀_c⟩
  let y₀ : J := ⟨j₀, hj₀_c⟩
  have hxy_ne : x₀ ≠ y₀ := by
    intro hEq; have hij : i₀ = j₀ := congrArg Subtype.val hEq
    subst hij; exact hHij₀ (hH_diag i₀)
  have hγ_real_pos : ∃ γ : ℝ, 0 < γ ∧ (M₁ * M₁) x₀ x₀ = (γ : ℂ) := by
    have hSum : (M₁ * M₁) x₀ x₀ = ∑ k : J, (Complex.normSq (M₁ x₀ k) : ℂ) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hSym : M₁ k x₀ = star (M₁ x₀ k) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM₁_h.eq k) x₀).symm
      rw [hSym, Complex.star_def, Complex.mul_conj]
    refine ⟨∑ k : J, Complex.normSq (M₁ x₀ k), ?_, by rw [hSum]; push_cast; rfl⟩
    have hTermPos : 0 < Complex.normSq (M₁ x₀ y₀) := by
      have hVal : M₁ x₀ y₀ = H i₀ j₀ := by simp [M₁, restrictH, restrictToComp, hxy_ne, x₀, y₀]
      rw [hVal]; exact Complex.normSq_pos.mpr hHij₀
    exact lt_of_lt_of_le hTermPos
      (Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (M₁ x₀ k)) (Finset.mem_univ y₀))
  obtain ⟨γ, hγ_pos, hγ_eq⟩ := hγ_real_pos
  let δ : ℝ := Real.sqrt γ
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hγ_pos
  refine ⟨Δ', δ, hδ_pos, ?_, ?_⟩
  · change (((δ : ℂ)⁻¹) • M₁).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM₁_h.eq, Complex.star_def,
      map_inv₀, Complex.conj_ofReal]
  · change (((δ : ℂ)⁻¹) • M₁) * (((δ : ℂ)⁻¹) • M₁) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM₁_sq_diag]
    have hδsq : (δ : ℂ)⁻¹ * (δ : ℂ)⁻¹ * (γ : ℂ) = 1 := by
      have hsq : (δ : ℂ) * (δ : ℂ) = (γ : ℂ) := by exact_mod_cast Real.mul_self_sqrt hγ_pos.le
      rw [← hsq]; field_simp [Complex.ofReal_ne_zero.mpr hδ_pos.ne']
    ext u v; simp only [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; rw [if_pos rfl, if_pos rfl, hγ_const u, hγ_eq, hδsq]
    · simp [huv]

/-- **Theorem R1 (`rank_ℝ(b|_P) = 0`) + Exact `S₋` Involution:**
When `F.cK v₁ = F.cK v₂ = 0` and `F.b v₁ = F.b v₂ = 0`, let `S₊ := {i | F.DK v₁ i ≠ 0 ∨ F.DK v₂ i ≠ 0}`.
1. `B v₁, B v₂, B v₃` all vanish on `S₊` (`DB v₁ i = DB v₂ i = 0` and `B v₃ i j = 0`),
2. `A v, E v, B v` all have zero cross-entries between `S₊` and `S₋` for EVERY `v : Fin 3 → ℝ`,
3. If `cK v₃ ≠ 0 ∨ b v₃ ≠ 0`, then `H` has ZERO edges between `S₊` and `S₋`,
4. If `b v₃ ≠ 0`, then EVERY non-isolated component `c` lies entirely in `S₋`,
5. On EVERY non-isolated component `c ⊆ S₋`, if `cK v₃ ≠ 0 ∨ b v₃ ≠ 0`, then `H|_c` admits a
   Hermitian involution `Gtilde = δ⁻¹ (restrictH H hH c + diag Δ')` with `Gtilde² = 1`! -/
theorem r3_rank0_theorem_R1
    {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0)
    (hb1 : F.b v₁ = 0) (hb2 : F.b v₂ = 0) :
    let Splus : Set M := {i | F.DK v₁ i ≠ 0 ∨ F.DK v₂ i ≠ 0}
    (∀ i ∈ Splus, F.DB v₁ i = 0 ∧ F.DB v₂ i = 0 ∧ ∀ j, F.B v₃ i j = 0) ∧
    (∀ v, ∀ i ∈ Splus, ∀ j ∉ Splus, F.A v i j = 0 ∧ F.E v i j = 0 ∧ F.B v i j = 0) ∧
    ((F.cK v₃ ≠ 0 ∨ F.b v₃ ≠ 0) → ∀ i ∈ Splus, ∀ j ∉ Splus, H i j = 0) ∧
    (F.b v₃ ≠ 0 → ∀ (c : GraphComp H F.hH_herm) (i₀ j₀ : M),
      compOf H F.hH_herm i₀ = c → compOf H F.hH_herm j₀ = c → H i₀ j₀ ≠ 0 →
      ∀ i, compOf H F.hH_herm i = c → i ∉ Splus) ∧
    ((F.cK v₃ ≠ 0 ∨ F.b v₃ ≠ 0) → ∀ (c : GraphComp H F.hH_herm) (i₀ j₀ : M),
      compOf H F.hH_herm i₀ = c → compOf H F.hH_herm j₀ = c → H i₀ j₀ ≠ 0 →
      (∀ i, compOf H F.hH_herm i = c → i ∉ Splus) →
      ∃ (Δ' : {i : M // compOf H F.hH_herm i = c} → ℝ) (δ : ℝ), 0 < δ ∧
        let Gtilde := ((δ : ℂ)⁻¹) • (restrictH H F.hH_herm c + Matrix.diagonal (fun i => (Δ' i : ℂ)))
        Gtilde.IsHermitian ∧ Gtilde * Gtilde = 1) := by
  intro Splus
  -- Polynomial product lemma on `ℝ²`: if `∀ x y : ℝ, (a₁ x + a₂ y) * (b₁ x + b₂ y) = 0` with `a₁ ≠ 0 ∨ a₂ ≠ 0`, then `b₁ = b₂ = 0`!
  have hPoly : ∀ (a₁ a₂ : ℝ) (b₁ b₂ : ℂ), (a₁ ≠ 0 ∨ a₂ ≠ 0) →
      (∀ x y : ℝ, (((a₁ * x + a₂ * y : ℝ) : ℂ)) * ((x : ℂ) * b₁ + (y : ℂ) * b₂) = 0) →
      b₁ = 0 ∧ b₂ = 0 := by
    intro a₁ a₂ b₁ b₂ ha hAll
    have hOne : ∀ (a₁ a₂ : ℝ) (b₁ b₂ : ℂ), a₁ ≠ 0 →
        (∀ x y : ℝ, (((a₁ * x + a₂ * y : ℝ) : ℂ)) * ((x : ℂ) * b₁ + (y : ℂ) * b₂) = 0) →
        b₁ = 0 ∧ b₂ = 0 := by
      intro a₁ a₂ b₁ b₂ ha1 hP
      have hb1 : b₁ = 0 := by
        have h := hP 1 0; simp only [mul_one, mul_zero, add_zero, Complex.ofReal_one,
          Complex.ofReal_zero, one_mul, zero_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr ha1)
      have h_ne : ∃ x : ℝ, a₁ * x + a₂ ≠ 0 := by
        by_cases h0 : a₂ = 0
        · exact ⟨1, by simp [h0, ha1]⟩
        · exact ⟨0, by simp [h0]⟩
      obtain ⟨x, hx⟩ := h_ne
      have hb2 : b₂ = 0 := by
        have h := hP x 1; rw [hb1] at h
        simp only [mul_one, mul_zero, zero_add, Complex.ofReal_one, one_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hx)
      exact ⟨hb1, hb2⟩
    rcases ha with ha1 | ha2
    · exact hOne a₁ a₂ b₁ b₂ ha1 hAll
    · have hSwap := hOne a₂ a₁ b₂ b₁ ha2 (fun x y => by
        have h := hAll y x
        have h1 : a₂ * x + a₁ * y = a₁ * y + a₂ * x := by ring
        have h2 : (x : ℂ) * b₂ + (y : ℂ) * b₁ = (y : ℂ) * b₁ + (x : ℂ) * b₂ := by ring
        rw [h1, h2]; exact h)
      exact ⟨hSwap.2, hSwap.1⟩
  -- For EVERY `v = x v₁ + y v₂` in `P`: `B v = diag(DB v)` and `K v = diag(DK v)`!
  have hP_diag : ∀ x y : ℝ,
      let v := x • v₁ + y • v₂
      F.B v = Matrix.diagonal (F.DB v) ∧
      F.E v = Matrix.diagonal (fun k => (F.DK v k : ℂ)) - F.A v := by
    intro x y v
    have hcv : F.cK v = 0 := by simp [v, map_add, map_smul, hc1, hc2]
    have hbv : F.b v = 0 := by simp [v, map_add, map_smul, hb1, hb2]
    refine ⟨by rw [F.hB v, hbv, zero_smul, add_zero], ?_⟩
    simpa [hcv] using F.eq_E_of_equatorial v
  -- Step 1: `∀ i ∈ Splus, DB v₁ i = 0 ∧ DB v₂ i = 0`!
  have hDB_zero : ∀ i ∈ Splus, F.DB v₁ i = 0 ∧ F.DB v₂ i = 0 := by
    intro i hi
    refine hPoly (F.DK v₁ i) (F.DK v₂ i) (F.DB v₁ i) (F.DB v₂ i) hi (fun x y => ?_)
    let v := x • v₁ + y • v₂
    have hPd := hP_diag x y
    have hSq := congrFun (congrFun (F.hSq01 v) i) i
    rw [hPd.1, hPd.2, Matrix.mul_sub] at hSq
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply, ite_true] at hSq
    have hDKv : F.DK v i = F.DK v₁ i * x + F.DK v₂ i * y := by
      simp only [v, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hDBv : F.DB v i = (x : ℂ) * F.DB v₁ i + (y : ℂ) * F.DB v₂ i := by
      simp only [v, map_add, map_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    rw [← hDKv, ← hDBv]; linear_combination hSq
  -- Step 2: `∀ i ∈ Splus, ∀ j ∉ Splus, A v₁ i j = A v₂ i j = E v₁ i j = E v₂ i j = 0`!
  have hAE_cross12 : ∀ i ∈ Splus, ∀ j ∉ Splus,
      F.A v₁ i j = 0 ∧ F.A v₂ i j = 0 ∧ F.E v₁ i j = 0 ∧ F.E v₂ i j = 0 := by
    intro i hi j hj
    have hj0 : F.DK v₁ j = 0 ∧ F.DK v₂ j = 0 := by
      dsimp only [Splus, Set.mem_setOf_eq] at hj; push_neg at hj; exact hj
    have hA12 : F.A v₁ i j = 0 ∧ F.A v₂ i j = 0 := by
      refine hPoly (F.DK v₁ i) (F.DK v₂ i) (F.A v₁ i j) (F.A v₂ i j) hi (fun x y => ?_)
      let v := x • v₁ + y • v₂
      have hPd := hP_diag x y
      have hBnorm : F.B v * (F.B v)ᴴ = (F.B v)ᴴ * F.B v := by
        rw [hPd.1]
        have hH : (Matrix.diagonal (F.DB v))ᴴ = Matrix.diagonal (fun k => star (F.DB v k)) := by
          ext a b; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases h : b = a
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [hH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        ext a b; simp only [Matrix.diagonal_apply]; by_cases h : a = b <;> simp [h, mul_comm]
      have hDiff := F.eq_diff_of_equatorial v
      rw [hBnorm, add_sub_cancel_right, hPd.2] at hDiff
      have hMul : (Matrix.diagonal (fun k => (F.DK v k : ℂ)) - F.A v) *
          (Matrix.diagonal (fun k => (F.DK v k : ℂ)) - F.A v) - F.A v * F.A v =
          Matrix.diagonal (fun k => (F.DK v k : ℂ)) * Matrix.diagonal (fun k => (F.DK v k : ℂ)) -
          Matrix.diagonal (fun k => (F.DK v k : ℂ)) * F.A v -
          F.A v * Matrix.diagonal (fun k => (F.DK v k : ℂ)) := by noncomm_ring
      rw [hMul] at hDiff
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      have hEnt := congrFun (congrFun hDiff i) j
      simp only [Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply, hij, ite_false] at hEnt
      have hDKj : F.DK v j = 0 := by
        simp only [v, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj0.1, hj0.2]; ring
      have hDKi : F.DK v i = F.DK v₁ i * x + F.DK v₂ i * y := by
        simp only [v, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hAij : F.A v i j = (x : ℂ) * F.A v₁ i j + (y : ℂ) * F.A v₂ i j := by
        simp only [v, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      rw [hDKj, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub, neg_eq_zero] at hEnt
      rw [← hDKi, ← hAij]; exact hEnt
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have hE1 : F.E v₁ i j = 0 := by
      have h := congrFun (congrFun (hP_diag 1 0).2 i) j
      simp only [one_smul, zero_smul, add_zero, Matrix.sub_apply, Matrix.diagonal_apply, hij,
        ite_false, hA12.1, sub_self] at h
      exact h
    have hE2 : F.E v₂ i j = 0 := by
      have h := congrFun (congrFun (hP_diag 0 1).2 i) j
      simp only [one_smul, zero_smul, zero_add, Matrix.sub_apply, Matrix.diagonal_apply, hij,
        ite_false, hA12.2, sub_self] at h
      exact h
    exact ⟨hA12.1, hA12.2, hE1, hE2⟩
  -- Step 3: `B v₃` vanishes on `Splus × M`, AND `A v₃, E v₃` vanish on `Splus × Sminus`!
  have hB1d : F.B v₁ = Matrix.diagonal (F.DB v₁) := by rw [F.hB v₁, hb1, zero_smul, add_zero]
  have hB2d : F.B v₂ = Matrix.diagonal (F.DB v₂) := by rw [F.hB v₂, hb2, zero_smul, add_zero]
  have hB3_Splus : ∀ i ∈ Splus, ∀ j, F.B v₃ i j = 0 := by
    intro i hi j
    have hP := congrFun (congrFun (F.hProd01 v₁ v₂ v₃ hONB) i) j
    rw [hB1d, hB2d] at hP
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      smul_eq_mul, (hDB_zero i hi).1, zero_mul, add_zero] at hP
    by_cases hj : j ∈ Splus
    · rw [(hDB_zero j hj).2, mul_zero] at hP
      exact (mul_eq_zero.mp hP.symm).resolve_left Complex.I_ne_zero
    · rw [(hAE_cross12 i hi j hj).1, zero_mul] at hP
      exact (mul_eq_zero.mp hP.symm).resolve_left Complex.I_ne_zero
  have hAE_cross3 : ∀ i ∈ Splus, ∀ j ∉ Splus, F.A v₃ i j = 0 ∧ F.E v₃ i j = 0 := by
    intro i hi j hj
    have hP00 := congrFun (congrFun (F.hProd00 v₁ v₂ v₃ hONB) i) j
    have hP11 := congrFun (congrFun (F.hProd11 v₁ v₂ v₃ hONB) i) j
    rw [hB1d, hB2d] at hP00 hP11
    have hA12_0 : (F.A v₁ * F.A v₂) i j = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ Splus
      · rw [(hAE_cross12 k hk j hj).2.1, mul_zero]
      · rw [(hAE_cross12 i hi k hk).1, zero_mul]
    have hE12_0 : (F.E v₁ * F.E v₂) i j = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ Splus
      · rw [(hAE_cross12 k hk j hj).2.2.2, mul_zero]
      · rw [(hAE_cross12 i hi k hk).2.2.1, zero_mul]
    have hB00_0 : (Matrix.diagonal (F.DB v₁) * (Matrix.diagonal (F.DB v₂))ᴴ) i j = 0 := by
      simp only [Matrix.diagonal_mul, (hDB_zero i hi).1, zero_mul]
    have hB11_0 : ((Matrix.diagonal (F.DB v₁))ᴴ * Matrix.diagonal (F.DB v₂)) i j = 0 := by
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [Matrix.mul_diagonal]
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Ne.symm hij, ite_false,
        star_zero, zero_mul]
    rw [Matrix.add_apply, hA12_0, hB00_0, add_zero, Matrix.smul_apply, smul_eq_mul] at hP00
    rw [Matrix.add_apply, hB11_0, hE12_0, add_zero, Matrix.smul_apply, smul_eq_mul] at hP11
    exact ⟨(mul_eq_zero.mp hP00.symm).resolve_left Complex.I_ne_zero,
           (mul_eq_zero.mp hP11.symm).resolve_left Complex.I_ne_zero⟩
  have hAll_cross : ∀ v, ∀ i ∈ Splus, ∀ j ∉ Splus, F.A v i j = 0 ∧ F.E v i j = 0 ∧ F.B v i j = 0 := by
    intro v i hi j hj
    have hv := vec3_onb_expand hONB v
    have hAv : F.A v = vec3Dot v v₁ • F.A v₁ + vec3Dot v v₂ • F.A v₂ + vec3Dot v v₃ • F.A v₃ := by
      conv_lhs => rw [hv]; rw [map_add, map_add, map_smul, map_smul, map_smul]
    have hEv : F.E v = vec3Dot v v₁ • F.E v₁ + vec3Dot v v₂ • F.E v₂ + vec3Dot v v₃ • F.E v₃ := by
      conv_lhs => rw [hv]; rw [map_add, map_add, map_smul, map_smul, map_smul]
    have hBv : F.B v = vec3Dot v v₁ • F.B v₁ + vec3Dot v v₂ • F.B v₂ + vec3Dot v v₃ • F.B v₃ := by
      conv_lhs => rw [hv]; rw [map_add, map_add, map_smul, map_smul, map_smul]
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have hB1ij : F.B v₁ i j = 0 := by rw [hB1d]; simp [hij]
    have hB2ij : F.B v₂ i j = 0 := by rw [hB2d]; simp [hij]
    refine ⟨?_, ?_, ?_⟩
    · rw [hAv]; simp [(hAE_cross12 i hi j hj).1, (hAE_cross12 i hi j hj).2.1, (hAE_cross3 i hi j hj).1]
    · rw [hEv]; simp [(hAE_cross12 i hi j hj).2.2.1, (hAE_cross12 i hi j hj).2.2.2, (hAE_cross3 i hi j hj).2]
    · rw [hBv]; simp [hB1ij, hB2ij, hB3_Splus i hi j]
  have hH_cross : (F.cK v₃ ≠ 0 ∨ F.b v₃ ≠ 0) → ∀ i ∈ Splus, ∀ j ∉ Splus, H i j = 0 := by
    intro hNe i hi j hj
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rcases hNe with hc3 | hb3
    · have hK := congrFun (congrFun (F.hK v₃) i) j
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add,
        Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, hij, ite_false,
        zero_add, (hAE_cross3 i hi j hj).1, (hAE_cross3 i hi j hj).2, add_zero] at hK
      exact (mul_eq_zero.mp hK.symm).resolve_left (Complex.ofReal_ne_zero.mpr hc3)
    · have hB := congrFun (congrFun (F.hB v₃) i) j
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
        hij, ite_false, zero_add, hB3_Splus i hi j] at hB
      exact (mul_eq_zero.mp hB.symm).resolve_left hb3
  have hb3_no_Splus : F.b v₃ ≠ 0 → ∀ (c : GraphComp H F.hH_herm) (i₀ j₀ : M),
      compOf H F.hH_herm i₀ = c → compOf H F.hH_herm j₀ = c → H i₀ j₀ ≠ 0 →
      ∀ i, compOf H F.hH_herm i = c → i ∉ Splus := by
    intro hb3 c i₀ j₀ hi₀ hj₀ hHij₀ i hi hiS
    have hAllS : ∀ x, compOf H F.hH_herm x = c → x ∈ Splus := by
      have hInd : ∀ x y, Relation.ReflTransGen (fun a b => a ≠ b ∧ H a b ≠ 0) x y →
          (x ∈ Splus → y ∈ Splus) := by
        intro x y hPath
        induction hPath with
        | refl => exact id
        | tail _ hStep ih =>
          intro hx; have hMid := ih hx
          by_contra hy; exact hStep.2 (hH_cross (Or.inr hb3) _ hMid _ hy)
      intro x hx
      exact hInd i x ((compOf_eq_iff H F.hH_herm i x).mp (hi.trans hx.symm)) hiS
    have hi₀S : i₀ ∈ Splus := hAllS i₀ hi₀
    have hij₀ : i₀ ≠ j₀ := fun h => hHij₀ (h ▸ F.hH_diag i₀)
    have hB := congrFun (congrFun (F.hB v₃) i₀) j₀
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      hij₀, ite_false, zero_add, hB3_Splus i₀ hi₀S j₀] at hB
    exact hHij₀ ((mul_eq_zero.mp hB.symm).resolve_left hb3)
  -- Step 4: On any non-isolated `c ⊆ Sminus`, `U₃|_c ∈ M₂(L_ℂ(H|_c))` → `Gtilde² = 1`!
  have hSminus_inv : (F.cK v₃ ≠ 0 ∨ F.b v₃ ≠ 0) → ∀ (c : GraphComp H F.hH_herm) (i₀ j₀ : M),
      compOf H F.hH_herm i₀ = c → compOf H F.hH_herm j₀ = c → H i₀ j₀ ≠ 0 →
      (∀ i, compOf H F.hH_herm i = c → i ∉ Splus) →
      ∃ (Δ' : {i : M // compOf H F.hH_herm i = c} → ℝ) (δ : ℝ), 0 < δ ∧
        let Gtilde := ((δ : ℂ)⁻¹) • (restrictH H F.hH_herm c + Matrix.diagonal (fun i => (Δ' i : ℂ)))
        Gtilde.IsHermitian ∧ Gtilde * Gtilde = 1 := by
    intro hNe c i₀ j₀ hi₀ hj₀ hHij₀ hcSm
    -- On `Sminus`: `E₁ = -A₁`, `E₂ = -A₂`, and `A₁, A₂` have zero cross-entries between `Splus` and `Sminus`,
    -- so `A₃ - E₃` is diagonal on `c`!
    have hAE3_diff : ∀ a b, compOf H F.hH_herm a = c → compOf H F.hH_herm b = c → a ≠ b →
        F.A v₃ a b = F.E v₃ a b := by
      intro a b ha hb hab
      have hP00 := congrFun (congrFun (F.hProd00 v₁ v₂ v₃ hONB) a) b
      have hP11 := congrFun (congrFun (F.hProd11 v₁ v₂ v₃ hONB) a) b
      rw [hB1d, hB2d] at hP00 hP11
      have hB00 : (Matrix.diagonal (F.DB v₁) * (Matrix.diagonal (F.DB v₂))ᴴ) a b = 0 := by
        rw [Matrix.diagonal_mul]; simp [Matrix.conjTranspose_apply, Ne.symm hab]
      have hB11 : ((Matrix.diagonal (F.DB v₁))ᴴ * Matrix.diagonal (F.DB v₂)) a b = 0 := by
        rw [Matrix.mul_diagonal]; simp [Matrix.conjTranspose_apply, Ne.symm hab]
      have hE12_eq : (F.E v₁ * F.E v₂) a b = (F.A v₁ * F.A v₂) a b := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ Splus
        · have hA1ak : F.A v₁ a k = 0 := by
            have hS := (congrFun (congrFun (F.A_herm v₁).eq a) k).symm
            simp only [Matrix.conjTranspose_apply] at hS
            rw [hS, (hAE_cross12 k hk a (hcSm a ha)).1, star_zero]
          have hE1ak : F.E v₁ a k = 0 := by
            have hS := (congrFun (congrFun (F.E_herm v₁).eq a) k).symm
            simp only [Matrix.conjTranspose_apply] at hS
            rw [hS, (hAE_cross12 k hk a (hcSm a ha)).2.2.1, star_zero]
          rw [hA1ak, hE1ak, zero_mul, zero_mul]
        · have hk0 : F.DK v₁ k = 0 ∧ F.DK v₂ k = 0 := by
            dsimp only [Splus, Set.mem_setOf_eq] at hk; push_neg at hk; exact hk
          have ha0 : F.DK v₁ a = 0 := by
            have h := hcSm a ha; dsimp only [Splus, Set.mem_setOf_eq] at h; push_neg at h; exact h.1
          have hE1 : F.E v₁ a k = -F.A v₁ a k := by
            have h := congrFun (congrFun (hP_diag 1 0).2 a) k
            simp only [one_smul, zero_smul, add_zero, Matrix.sub_apply, Matrix.diagonal_apply] at h
            by_cases h1 : a = k
            · subst h1; simp [ha0] at h; exact h
            · simp [h1] at h; exact h
          have hE2 : F.E v₂ k b = -F.A v₂ k b := by
            have h := congrFun (congrFun (hP_diag 0 1).2 k) b
            simp only [one_smul, zero_smul, zero_add, Matrix.sub_apply, Matrix.diagonal_apply] at h
            by_cases h2 : k = b
            · subst h2; simp [hk0.2] at h; exact h
            · simp [h2] at h; exact h
          rw [hE1, hE2, neg_mul_neg]
      rw [Matrix.add_apply, hB00, add_zero, Matrix.smul_apply, smul_eq_mul] at hP00
      rw [Matrix.add_apply, hB11, zero_add, hE12_eq, Matrix.smul_apply, smul_eq_mul] at hP11
      exact mul_left_cancel₀ Complex.I_ne_zero (hP00.symm.trans hP11)
    -- Therefore on `c`, for `a ≠ b`: `A₃ a b = E₃ a b = (cK v₃ / 2) H a b` AND ZERO leakage out of `c`!
    -- Wait: what about `a ∈ c, k ∉ c`? Look at `A₃ a k` when `k ∉ c`!
    -- For ANY `k ∈ Sminus` with `k ∉ c`: `A₃ a k = E₃ a k` (same proof works for ANY `a, k ∈ Sminus`!),
    -- so `A₃ a k = E₃ a k = (1/2) K₃ a k = (cK v₃ / 2) H a k = 0`!
    have hAE3_Sm : ∀ a k, a ∉ Splus → k ∉ Splus → a ≠ k →
        F.A v₃ a k = ((F.cK v₃ / 2 : ℝ) : ℂ) * H a k ∧
        F.E v₃ a k = ((F.cK v₃ / 2 : ℝ) : ℂ) * H a k := by
      intro a k ha hk hak
      have hP00 := congrFun (congrFun (F.hProd00 v₁ v₂ v₃ hONB) a) k
      have hP11 := congrFun (congrFun (F.hProd11 v₁ v₂ v₃ hONB) a) k
      rw [hB1d, hB2d] at hP00 hP11
      have hB00 : (Matrix.diagonal (F.DB v₁) * (Matrix.diagonal (F.DB v₂))ᴴ) a k = 0 := by
        rw [Matrix.diagonal_mul]; simp [Matrix.conjTranspose_apply, Ne.symm hak]
      have hB11 : ((Matrix.diagonal (F.DB v₁))ᴴ * Matrix.diagonal (F.DB v₂)) a k = 0 := by
        rw [Matrix.mul_diagonal]; simp [Matrix.conjTranspose_apply, Ne.symm hak]
      have hE12_eq : (F.E v₁ * F.E v₂) a k = (F.A v₁ * F.A v₂) a k := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ Splus
        · have hA1 : F.A v₁ a x = 0 := by
            have hS := (congrFun (congrFun (F.A_herm v₁).eq a) x).symm
            simp only [Matrix.conjTranspose_apply] at hS
            rw [hS, (hAE_cross12 x hx a ha).1, star_zero]
          have hE1 : F.E v₁ a x = 0 := by
            have hS := (congrFun (congrFun (F.E_herm v₁).eq a) x).symm
            simp only [Matrix.conjTranspose_apply] at hS
            rw [hS, (hAE_cross12 x hx a ha).2.2.1, star_zero]
          rw [hA1, hE1, zero_mul, zero_mul]
        · have hx0 : F.DK v₁ x = 0 ∧ F.DK v₂ x = 0 := by
            dsimp only [Splus, Set.mem_setOf_eq] at hx; push_neg at hx; exact hx
          have ha0 : F.DK v₁ a = 0 := by
            dsimp only [Splus, Set.mem_setOf_eq] at ha; push_neg at ha; exact ha.1
          have hE1 : F.E v₁ a x = -F.A v₁ a x := by
            have h := congrFun (congrFun (hP_diag 1 0).2 a) x
            simp only [one_smul, zero_smul, add_zero, Matrix.sub_apply, Matrix.diagonal_apply] at h
            by_cases h1 : a = x
            · subst h1; simp [ha0] at h; exact h
            · simp [h1] at h; exact h
          have hE2 : F.E v₂ x k = -F.A v₂ x k := by
            have h := congrFun (congrFun (hP_diag 0 1).2 x) k
            simp only [one_smul, zero_smul, zero_add, Matrix.sub_apply, Matrix.diagonal_apply] at h
            by_cases h2 : x = k
            · subst h2; simp [hx0.2] at h; exact h
            · simp [h2] at h; exact h
          rw [hE1, hE2, neg_mul_neg]
      rw [Matrix.add_apply, hB00, add_zero, Matrix.smul_apply, smul_eq_mul] at hP00
      rw [Matrix.add_apply, hB11, zero_add, hE12_eq, Matrix.smul_apply, smul_eq_mul] at hP11
      have hEq : F.A v₃ a k = F.E v₃ a k := mul_left_cancel₀ Complex.I_ne_zero (hP00.symm.trans hP11)
      have hK := congrFun (congrFun (F.hK v₃) a) k
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add,
        Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, hak, ite_false,
        zero_add] at hK
      have hA : F.A v₃ a k = ((F.cK v₃ / 2 : ℝ) : ℂ) * H a k := by
        push_cast; linear_combination (hK + hEq) / 2
      exact ⟨hA, hEq.symm.trans hA⟩
    have hAE3_all : ∀ a k, compOf H F.hH_herm a = c → a ≠ k →
        F.A v₃ a k = ((F.cK v₃ / 2 : ℝ) : ℂ) * H a k ∧
        F.E v₃ a k = ((F.cK v₃ / 2 : ℝ) : ℂ) * H a k := by
      intro a k ha hak
      by_cases hk : k ∈ Splus
      · have hH0 : H a k = 0 := by
          have h1 := hH_cross hNe k hk a (hcSm a ha)
          have hSym := congrFun (congrFun F.hH_herm.eq a) k
          simp only [Matrix.conjTranspose_apply] at hSym
          rw [← hSym, h1, star_zero]
        have hA0 : F.A v₃ a k = 0 := by
          have hS := (congrFun (congrFun (F.A_herm v₃).eq a) k).symm
          simp only [Matrix.conjTranspose_apply] at hS
          rw [hS, (hAE_cross3 k hk a (hcSm a ha)).1, star_zero]
        have hE0 : F.E v₃ a k = 0 := by
          have hS := (congrFun (congrFun (F.E_herm v₃).eq a) k).symm
          simp only [Matrix.conjTranspose_apply] at hS
          rw [hS, (hAE_cross3 k hk a (hcSm a ha)).2, star_zero]
        simp [hH0, hA0, hE0]
      · exact hAE3_Sm a k (hcSm a ha) hk hak
    -- Now add the off-diagonal `(a, b)` entries of `F.hSq00 v₃` and `F.hSq11 v₃`!
    let r : ℝ := (F.cK v₃ / 2) ^ 2 + Complex.normSq (F.b v₃)
    have hr : 0 < r := by
      dsimp only [r]
      rcases hNe with hc3 | hb3
      · linarith [sq_pos_of_ne_zero (div_ne_zero hc3 two_ne_zero), Complex.normSq_nonneg (F.b v₃)]
      · linarith [sq_nonneg (F.cK v₃ / 2), Complex.normSq_pos.mpr hb3]
    let s : M → ℝ := fun x => (F.cK v₃ / 2) * F.DK v₃ x + 2 * (star (F.b v₃) * F.DB v₃ x).re
    refine r3_involution_of_inL_block_sq_diag F.hH_herm F.hH_diag c i₀ j₀ hi₀ hj₀ hHij₀ r hr s ?_
    intro a b hab
    have habM : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have h00 := congrFun (congrFun (F.hSq00 v₃) a.1) b.1
    have h11 := congrFun (congrFun (F.hSq11 v₃) a.1) b.1
    simp only [hONB.2.2.1, Complex.ofReal_one, one_smul, Matrix.add_apply, Matrix.one_apply,
      habM, ite_false] at h00 h11
    -- Split `∑ k : M` into `k = a.1`, `k = b.1`, and `k ≠ a.1, k ≠ b.1` (only `k ∈ c` survives!)
    have hSumH2 : ∑ k : M, (if k = a.1 ∨ k = b.1 then (0 : ℂ) else H a.1 k * H k b.1) =
        (restrictH H F.hH_herm c * restrictH H F.hH_herm c) a b := by
      have hSub : ∑ k : M, (if k = a.1 ∨ k = b.1 then (0 : ℂ) else H a.1 k * H k b.1) =
          ∑ k : M, H a.1 k * H k b.1 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = a.1 ∨ k = b.1
        · rw [if_pos hk]
          rcases hk with rfl | rfl <;> simp [F.hH_diag]
        · rw [if_neg hk]
      rw [hSub]
      have hFilt : ∑ k : M, H a.1 k * H k b.1 =
          ∑ k ∈ Finset.univ.filter (fun z => compOf H F.hH_herm z = c), H a.1 k * H k b.1 := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k _ hk; have hkc : compOf H F.hH_herm k ≠ c := by simpa using hk
        rw [H_eq_zero_across_comp H F.hH_herm (a.2.trans_ne hkc.symm), zero_mul]
      rw [hFilt, Finset.sum_subtype (p := fun z => compOf H F.hH_herm z = c)
        (Finset.univ.filter (fun z => compOf H F.hH_herm z = c)) (fun _ => by simp), Matrix.mul_apply]
      rfl
    have hA2 : (F.A v₃ * F.A v₃) a.1 b.1 =
        ((F.cK v₃ / 2 : ℝ) : ℂ) ^ 2 * (restrictH H F.hH_herm c * restrictH H F.hH_herm c) a b +
        ((F.cK v₃ / 2 : ℝ) : ℂ) * (F.A v₃ a.1 a.1 + F.A v₃ b.1 b.1) * H a.1 b.1 := by
      rw [Matrix.mul_apply, ← hSumH2, Finset.mul_sum]
      have hTerms : ∑ k : M, F.A v₃ a.1 k * F.A v₃ k b.1 =
          F.A v₃ a.1 a.1 * F.A v₃ a.1 b.1 + F.A v₃ a.1 b.1 * F.A v₃ b.1 b.1 +
          ∑ k : M, (if k = a.1 ∨ k = b.1 then (0 : ℂ) else F.A v₃ a.1 k * F.A v₃ k b.1) := by
        have hSplit : ∀ k : M, F.A v₃ a.1 k * F.A v₃ k b.1 =
            (if k = a.1 then F.A v₃ a.1 a.1 * F.A v₃ a.1 b.1 else 0) +
            (if k = b.1 then F.A v₃ a.1 b.1 * F.A v₃ b.1 b.1 else 0) +
            (if k = a.1 ∨ k = b.1 then 0 else F.A v₃ a.1 k * F.A v₃ k b.1) := fun k => by
          by_cases hka : k = a.1
          · subst hka; simp [habM]
          · by_cases hkb : k = b.1
            · subst hkb; simp [Ne.symm habM]
            · simp [hka, hkb]
        rw [Finset.sum_congr rfl (fun k _ => hSplit k), Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      rw [hTerms, (hAE3_all a.1 b.1 a.2 habM).1]
      have hMid : ∑ k : M, (if k = a.1 ∨ k = b.1 then (0 : ℂ) else F.A v₃ a.1 k * F.A v₃ k b.1) =
          ∑ k : M, ((F.cK v₃ / 2 : ℝ) : ℂ) ^ 2 * (if k = a.1 ∨ k = b.1 then (0 : ℂ) else H a.1 k * H k b.1) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = a.1 ∨ k = b.1
        · simp [hk]
        · push_neg at hk
          rw [if_neg (by tauto), if_neg (by tauto), (hAE3_all a.1 k a.2 (Ne.symm hk.1)).1]
          have hkb : F.A v₃ k b.1 = ((F.cK v₃ / 2 : ℝ) : ℂ) * H k b.1 := by
            have hS := (congrFun (congrFun (F.A_herm v₃).eq k) b.1).symm
            have hHS := (congrFun (congrFun F.hH_herm.eq k) b.1).symm
            simp only [Matrix.conjTranspose_apply] at hS hHS
            rw [hS, (hAE3_all b.1 k b.2 (Ne.symm hk.2)).1, star_mul', Complex.star_def,
              Complex.conj_ofReal, ← Complex.star_def, ← hHS]
          rw [hkb]; ring
      rw [hMid]; ring
    have hE2 : (F.E v₃ * F.E v₃) a.1 b.1 =
        ((F.cK v₃ / 2 : ℝ) : ℂ) ^ 2 * (restrictH H F.hH_herm c * restrictH H F.hH_herm c) a b +
        ((F.cK v₃ / 2 : ℝ) : ℂ) * (F.E v₃ a.1 a.1 + F.E v₃ b.1 b.1) * H a.1 b.1 := by
      rw [Matrix.mul_apply, ← hSumH2, Finset.mul_sum]
      have hTerms : ∑ k : M, F.E v₃ a.1 k * F.E v₃ k b.1 =
          F.E v₃ a.1 a.1 * F.E v₃ a.1 b.1 + F.E v₃ a.1 b.1 * F.E v₃ b.1 b.1 +
          ∑ k : M, (if k = a.1 ∨ k = b.1 then (0 : ℂ) else F.E v₃ a.1 k * F.E v₃ k b.1) := by
        have hSplit : ∀ k : M, F.E v₃ a.1 k * F.E v₃ k b.1 =
            (if k = a.1 then F.E v₃ a.1 a.1 * F.E v₃ a.1 b.1 else 0) +
            (if k = b.1 then F.E v₃ a.1 b.1 * F.E v₃ b.1 b.1 else 0) +
            (if k = a.1 ∨ k = b.1 then 0 else F.E v₃ a.1 k * F.E v₃ k b.1) := fun k => by
          by_cases hka : k = a.1
          · subst hka; simp [habM]
          · by_cases hkb : k = b.1
            · subst hkb; simp [Ne.symm habM]
            · simp [hka, hkb]
        rw [Finset.sum_congr rfl (fun k _ => hSplit k), Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      rw [hTerms, (hAE3_all a.1 b.1 a.2 habM).2]
      have hMid : ∑ k : M, (if k = a.1 ∨ k = b.1 then (0 : ℂ) else F.E v₃ a.1 k * F.E v₃ k b.1) =
          ∑ k : M, ((F.cK v₃ / 2 : ℝ) : ℂ) ^ 2 * (if k = a.1 ∨ k = b.1 then (0 : ℂ) else H a.1 k * H k b.1) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = a.1 ∨ k = b.1
        · simp [hk]
        · push_neg at hk
          rw [if_neg (by tauto), if_neg (by tauto), (hAE3_all a.1 k a.2 (Ne.symm hk.1)).2]
          have hkb : F.E v₃ k b.1 = ((F.cK v₃ / 2 : ℝ) : ℂ) * H k b.1 := by
            have hS := (congrFun (congrFun (F.E_herm v₃).eq k) b.1).symm
            have hHS := (congrFun (congrFun F.hH_herm.eq k) b.1).symm
            simp only [Matrix.conjTranspose_apply] at hS hHS
            rw [hS, (hAE3_all b.1 k b.2 (Ne.symm hk.2)).2, star_mul', Complex.star_def,
              Complex.conj_ofReal, ← Complex.star_def, ← hHS]
          rw [hkb]; ring
      rw [hMid]; ring
    have hBBH : (F.B v₃ * (F.B v₃)ᴴ) a.1 b.1 =
        (Complex.normSq (F.b v₃) : ℂ) * (restrictH H F.hH_herm c * restrictH H F.hH_herm c) a b +
        (F.DB v₃ a.1 * star (F.b v₃) + F.b v₃ * star (F.DB v₃ b.1)) * H a.1 b.1 := by
      have hBH : (F.B v₃)ᴴ = Matrix.diagonal (fun k => star (F.DB v₃ k)) + star (F.b v₃) • H := by
        rw [F.hB v₃, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, F.hH_herm.eq]
        congr 1; ext x y; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : y = x
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hBH, F.hB v₃, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.diagonal_mul_diagonal]
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
        habM, ite_false, zero_add]
      have hHH : (H * H) a.1 b.1 = (restrictH H F.hH_herm c * restrictH H F.hH_herm c) a b := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        have hF : ∑ k : M, H a.1 k * H k b.1 =
            ∑ k ∈ Finset.univ.filter (fun z => compOf H F.hH_herm z = c), H a.1 k * H k b.1 := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro k _ hk; have hkc : compOf H F.hH_herm k ≠ c := by simpa using hk
          rw [H_eq_zero_across_comp H F.hH_herm (a.2.trans_ne hkc.symm), zero_mul]
        rw [hF, Finset.sum_subtype (p := fun z => compOf H F.hH_herm z = c)
          (Finset.univ.filter (fun z => compOf H F.hH_herm z = c)) (fun _ => by simp)]
        rfl
      have hNS : F.b v₃ * star (F.b v₃) = (Complex.normSq (F.b v₃) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [hHH]; linear_combination (restrictH H F.hH_herm c * restrictH H F.hH_herm c) a b * hNS
    have hBHB : ((F.B v₃)ᴴ * F.B v₃) a.1 b.1 =
        (Complex.normSq (F.b v₃) : ℂ) * (restrictH H F.hH_herm c * restrictH H F.hH_herm c) a b +
        (star (F.DB v₃ a.1) * F.b v₃ + star (F.b v₃) * F.DB v₃ b.1) * H a.1 b.1 := by
      have hBH : (F.B v₃)ᴴ = Matrix.diagonal (fun k => star (F.DB v₃ k)) + star (F.b v₃) • H := by
        rw [F.hB v₃, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, F.hH_herm.eq]
        congr 1; ext x y; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : y = x
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hBH, F.hB v₃, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.diagonal_mul_diagonal]
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
        habM, ite_false, zero_add]
      have hHH : (H * H) a.1 b.1 = (restrictH H F.hH_herm c * restrictH H F.hH_herm c) a b := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        have hF : ∑ k : M, H a.1 k * H k b.1 =
            ∑ k ∈ Finset.univ.filter (fun z => compOf H F.hH_herm z = c), H a.1 k * H k b.1 := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro k _ hk; have hkc : compOf H F.hH_herm k ≠ c := by simpa using hk
          rw [H_eq_zero_across_comp H F.hH_herm (a.2.trans_ne hkc.symm), zero_mul]
        rw [hF, Finset.sum_subtype (p := fun z => compOf H F.hH_herm z = c)
          (Finset.univ.filter (fun z => compOf H F.hH_herm z = c)) (fun _ => by simp)]
        rfl
      have hNS : star (F.b v₃) * F.b v₃ = (Complex.normSq (F.b v₃) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [hHH]; linear_combination (restrictH H F.hH_herm c * restrictH H F.hH_herm c) a b * hNS
    have hKaa : F.A v₃ a.1 a.1 + F.E v₃ a.1 a.1 = (F.DK v₃ a.1 : ℂ) := by
      have h := congrFun (congrFun (F.hK v₃) a.1) a.1
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add,
        Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, ite_true,
        F.hH_diag a.1, mul_zero, add_zero] at h
      linear_combination h
    have hKbb : F.A v₃ b.1 b.1 + F.E v₃ b.1 b.1 = (F.DK v₃ b.1 : ℂ) := by
      have h := congrFun (congrFun (F.hK v₃) b.1) b.1
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add,
        Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, ite_true,
        F.hH_diag b.1, mul_zero, add_zero] at h
      linear_combination h
    have hRePair : ∀ z w : ℂ, z * star w + star z * w = ((2 * (star w * z).re : ℝ) : ℂ) := fun z w => by
      apply Complex.ext <;> simp <;> ring
    have hRa := hRePair (F.DB v₃ a.1) (F.b v₃)
    have hRb := hRePair (F.DB v₃ b.1) (F.b v₃)
    rw [hA2, hBBH] at h00
    rw [hBHB, hE2] at h11
    dsimp only [r, s]; push_cast at h00 h11 hRa hRb ⊢
    linear_combination h00 + h11 -
      ((F.cK v₃ : ℂ) / 2) * H a.1 b.1 * (hKaa + hKbb) - H a.1 b.1 * (hRa + hRb)
  exact ⟨fun i hi => ⟨(hDB_zero i hi).1, (hDB_zero i hi).2, hB3_Splus i hi⟩,
    hAll_cross, hH_cross, hb3_no_Splus, hSminus_inv⟩

/-- **Control B Involution Theorem:**
Whenever `r3_rank1_subcaseB2_structure` lands in Subcase B2 (`G.cK ≡ 0`, `G.b v₁ = 0`, `G.b v₂ = r > 0`,
`(G.b v₃).im = 0`), rotating `(v₂, v₃)` to align `G.b` and invoking `r3_rank0_theorem_R1` produces an
exact Hermitian involution `Gtilde = δ⁻¹ (restrictH H hH c + diag Δ')` (`Gtilde² = 1`) on EVERY
non-isolated component `c` of `H`! -/
theorem r3_controlB_comp_involution
    {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (G : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : G.cK v₁ = 0) (hc2 : G.cK v₂ = 0) (hc3 : G.cK v₃ = 0)
    (r : ℝ) (hr : 0 < r) (hb1 : G.b v₁ = 0) (hb2 : G.b v₂ = (r : ℂ)) (hb3_im : (G.b v₃).im = 0)
    (c : GraphComp H G.hH_herm) (i₀ j₀ : M)
    (hi₀_c : compOf H G.hH_herm i₀ = c) (hj₀_c : compOf H G.hH_herm j₀ = c) (hHij₀ : H i₀ j₀ ≠ 0) :
    ∃ (Δ' : {i : M // compOf H G.hH_herm i = c} → ℝ) (δ : ℝ), 0 < δ ∧
      let Gtilde := ((δ : ℂ)⁻¹) • (restrictH H G.hH_herm c + Matrix.diagonal (fun i => (Δ' i : ℂ)))
      Gtilde.IsHermitian ∧ Gtilde * Gtilde = 1 := by
  let r₃ : ℝ := (G.b v₃).re
  have hGb3 : G.b v₃ = (r₃ : ℂ) := Complex.ext rfl hb3_im
  let R : ℝ := Real.sqrt (r ^ 2 + r₃ ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos hr, sq_nonneg r₃])
  have hRsq : R ^ 2 = r ^ 2 + r₃ ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg r, sq_nonneg r₃])
  let cθ : ℝ := r / R
  let sθ : ℝ := r₃ / R
  have hcs : cθ ^ 2 + sθ ^ 2 = 1 := by
    dsimp only [cθ, sθ]; field_simp [hR_pos.ne']; linarith
  -- Rotate `(v₂, v₃)` inside `IsOrientedONB v₂ v₃ v₁` (`isOrientedONB_cycle1 hONB`)!
  have hCyc : IsOrientedONB v₂ v₃ v₁ := isOrientedONB_cycle1 hONB
  have hRot : IsOrientedONB (cθ • v₂ + sθ • v₃) ((-sθ) • v₂ + cθ • v₃) v₁ :=
    isOrientedONB_rotate_plane hCyc cθ sθ hcs
  -- Cycle to `(v₁, (-sθ) v₂ + cθ v₃, cθ v₂ + sθ v₃)`? Wait: `cycle2 hRot` is `(v₁, cθ v₂ + sθ v₃, (-sθ) v₂ + cθ v₃)`,
  -- then `13m2` gives `(v₁, (-sθ) v₂ + cθ v₃, -(cθ v₂ + sθ v₃))`!
  let u₁ : Fin 3 → ℝ := v₁
  let u₂ : Fin 3 → ℝ := (-sθ) • v₂ + cθ • v₃
  let u₃ : Fin 3 → ℝ := -(cθ • v₂ + sθ • v₃)
  have huONB : IsOrientedONB u₁ u₂ u₃ := isOrientedONB_13m2 (isOrientedONB_cycle2 hRot)
  have hu1_cK : G.cK u₁ = 0 := hc1
  have hu2_cK : G.cK u₂ = 0 := by simp [u₂, map_add, map_smul, hc2, hc3]
  have hu1_b : G.b u₁ = 0 := hb1
  have hu2_b : G.b u₂ = 0 := by
    simp only [u₂, map_add, map_smul, hb2, hGb3, Complex.real_smul]
    dsimp only [cθ, sθ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR_pos.ne']; ring
  have hu3_b : G.b u₃ ≠ 0 := by
    have hVal : G.b u₃ = (-(R : ℝ) : ℂ) := by
      simp only [u₃, map_neg, map_add, map_smul, hb2, hGb3, Complex.real_smul]
      have hRsqC : (R : ℂ) ^ 2 = (r : ℂ) ^ 2 + (r₃ : ℂ) ^ 2 := by exact_mod_cast hRsq
      dsimp only [cθ, sθ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR_pos.ne']
      linear_combination hRsqC
    rw [hVal]; exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hR_pos.ne')
  have hR1 := r3_rank0_theorem_R1 G u₁ u₂ u₃ huONB hu1_cK hu2_cK hu1_b hu2_b
  have hNoSp := hR1.2.2.2.1 hu3_b c i₀ j₀ hi₀_c hj₀_c hHij₀
  exact hR1.2.2.2.2 (Or.inr hu3_b) c i₀ j₀ hi₀_c hj₀_c hHij₀ hNoSp

end MasterOneSiteClassification

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Classify
