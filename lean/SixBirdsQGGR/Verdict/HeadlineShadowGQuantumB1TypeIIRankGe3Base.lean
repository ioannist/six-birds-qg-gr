import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRank2CellPartition

/-!
# Whole-Cell Closure of `B1_TYPEII_C1_RANK_GE3` (`dim ker(ω) ≤ 1`) for `V2.V.ROWS.Q.B1_TYPEII`

Strictly additive child module on top of frozen
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRank2CellPartition` (`B1_TYPEII_RANK_2CELL_V2`)
and frozen Module `#226` `SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIAutomatonClose`.
ZERO edits to any frozen Lean file or frozen overlay.

Discharges 100% of whole cell `B1_TYPEII_C1_RANK_GE3` (`TypeIICell_RankGe3 ctx`, i.e.,
`Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1`, covering all
`rank(ω) ∈ {3, 4}` across every finite nonempty bus `B`, arbitrary real orthogonal `VA, VB`,
every literal `word : List (LocalLetter B)` with `ctx.T = localCircuit word` and
`∀ l ∈ word, l.toMatrix ∈ ctx.G`, and every positive mediator input `ρ`).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB1R12 ChunkR2TypeIIStep1
open ChunkR2TypeIIBlocks ChunkR2TypeIIFreeBase ChunkR2TypeIIFreeStep12
open HeadlineShadowGQuantumB1R12TypeII
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

section B1TypeIIRankGe3Close

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)
local notation "SiteMat" => CMatrix (Qubit × Bus) (Qubit × Bus)

/-! ### Section 1: General-`VA, VB` Spectral Identities, Swap Kernel Invariance & Nilpotent Commutant -/

/-- `2×2` `uY`-compressed Bob block `Ω_{s1, s2}(b1, b2) := ∑ a1 a2, star (uY s1 a1) * ω (a1, b1) (a2, b2) * uY s2 a2`. -/
def omegaBlockB (ω : CMatrix Path Path) (s1 s2 : Qubit) : CMatrix Qubit Qubit :=
  Matrix.of fun b1 b2 : Qubit =>
    ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s1 a1) * ω (a1, b1) (a2, b2) * uY s2 a2

/-- **General-`VA, VB` Identity 1 (`typeII_M01_quad_re_pos`):**
For EVERY `TypeIIContextData ctx VA VB` (arbitrary real orthogonal `VA, VB`, all ranks `{2,3,4}`),
every `s1, s2 : Qubit`, and every nonzero `v : Qubit → ℂ`, `0 < Re ⟨v | Ω_{s1, s2} | v⟩`. -/
theorem typeII_M01_quad_re_pos
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (s1 s2 : Qubit)
    {v : Qubit → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (omegaBlockB ctx.ω.matrix s1 s2).mulVec v).re := by
  have hPos := r2_typeII_omega_block_quad_re_pos data s1 s2 v hv
  have hEq : star v ⬝ᵥ (omegaBlockB ctx.ω.matrix s1 s2).mulVec v =
      ∑ b1 : Qubit, ∑ b2 : Qubit, star (v b1) *
        (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s1 a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY s2 a2) *
        v b2 := by
    simp only [dotProduct, Matrix.mulVec, omegaBlockB, Matrix.of_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b2 _ => by ring
  rw [hEq]
  exact hPos

/-- **General-`VA, VB` Identity 1b (`typeII_M01_trace_re_pos`):**
For EVERY `TypeIIContextData ctx VA VB` and every `s1, s2 : Qubit`,
`0 < (Matrix.trace (omegaBlockB ctx.ω.matrix s1 s2)).re` (hence `Tr(Ω_{s1, s2}) ≠ 0`). -/
theorem typeII_M01_trace_re_pos
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (s1 s2 : Qubit) :
    0 < (Matrix.trace (omegaBlockB ctx.ω.matrix s1 s2)).re := by
  let e0 : Qubit → ℂ := ![1, 0]
  let e1 : Qubit → ℂ := ![0, 1]
  have he0 : e0 ≠ 0 := fun h => by have := congrFun h 0; simp [e0] at this
  have he1 : e1 ≠ 0 := fun h => by have := congrFun h 1; simp [e1] at this
  have h0 := typeII_M01_quad_re_pos data s1 s2 he0
  have h1 := typeII_M01_quad_re_pos data s1 s2 he1
  have hSum : Matrix.trace (omegaBlockB ctx.ω.matrix s1 s2) =
      (star e0 ⬝ᵥ (omegaBlockB ctx.ω.matrix s1 s2).mulVec e0) +
      (star e1 ⬝ᵥ (omegaBlockB ctx.ω.matrix s1 s2).mulVec e1) := by
    simp [Matrix.trace, Matrix.diag, dotProduct, Matrix.mulVec, e0, e1, Fin.sum_univ_two]
  rw [hSum, Complex.add_re]
  linarith

/-- **General-`VA, VB` Identity 2 (`typeII_M01_det_ne_zero`):**
For EVERY `TypeIIContextData ctx VA VB` (arbitrary real orthogonal `VA, VB`, all ranks `{2,3,4}`)
and every `s1, s2 : Qubit`, `(omegaBlockB ctx.ω.matrix s1 s2).det ≠ 0`. -/
theorem typeII_M01_det_ne_zero
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (s1 s2 : Qubit) :
    (omegaBlockB ctx.ω.matrix s1 s2).det ≠ 0 := by
  intro hDet0
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet0
  exact r2_typeII_omega_block_mulVec_ne_zero data s1 s2 v hv_ne hv_ker

/-- **General-`VA, VB` Uniform `uY ⊗ uY` Weight (`typeII_uY_prob_eq_quarter`):**
For EVERY `TypeIIContextData ctx VA VB` (arbitrary real orthogonal `VA, VB`, all ranks `{2,3,4}`)
and all `sA, sB : Qubit`, `⟨uY sA, uY sB | ω | uY sA, uY sB⟩ = 1 / 4`. -/
theorem typeII_uY_prob_eq_quarter
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (sA sB : Qubit) :
    ∑ p1 : Path, ∑ p2 : Path,
      star (uY sA p1.1 * uY sB p1.2) * ctx.ω.matrix p1 p2 * (uY sA p2.1 * uY sB p2.2) = 1 / 4 := by
  have hRedB_sym : reducedB ctx.ω.matrix 0 1 = reducedB ctx.ω.matrix 1 0 := by
    have hHerm : ∀ i j, star (reducedB ctx.ω.matrix j i) = reducedB ctx.ω.matrix i j := by
      intro i j
      have hH := congrFun (congrFun ctx.ω.positive.1.eq (0, i)) (0, j)
      have hH1 := congrFun (congrFun ctx.ω.positive.1.eq (1, i)) (1, j)
      simp only [reducedB, Fin.sum_univ_two, star_add]
      simpa [Matrix.conjTranspose_apply] using congrArg₂ (· + ·) hH hH1
    have hReal : ∀ i j, (reducedB ctx.ω.matrix i j).im = 0 := by
      have hEq : reducedB ctx.ω.matrix = VB * Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)] * VBᴴ := by
        calc reducedB ctx.ω.matrix
            = (VB * VBᴴ) * reducedB ctx.ω.matrix * (VB * VBᴴ) := by rw [data.hVB2]; simp
          _ = VB * (VBᴴ * reducedB ctx.ω.matrix * VB) * VBᴴ := by simp only [Matrix.mul_assoc]
          _ = VB * Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)] * VBᴴ := by rw [data.hVBDiag]
      intro i j
      rw [hEq]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, ite_false,
        show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
        mul_zero, add_zero, zero_add]
      simp [Complex.add_im, Complex.mul_im, Complex.conj_im, data.hVBReal]
    have h01 := hHerm 0 1
    apply Complex.ext
    · have := congrArg Complex.re h01; simpa [Complex.star_def] using this.symm
    · rw [hReal 0 1, hReal 1 0]
  have hRedB_tr : reducedB ctx.ω.matrix 0 0 + reducedB ctx.ω.matrix 1 1 = 1 := by
    have hTr := ctx.ω.trace_one
    simpa [Matrix.trace, Matrix.diag, reducedB, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc,
      add_comm, add_left_comm] using hTr
  have hReduce :
      ∑ p1 : Path, ∑ p2 : Path,
        star (uY sA p1.1 * uY sB p1.2) * ctx.ω.matrix p1 p2 * (uY sA p2.1 * uY sB p2.2) =
      (2 : ℂ)⁻¹ * ∑ b1 : Qubit, ∑ b2 : Qubit,
        star (uY sB b1) * reducedB ctx.ω.matrix b1 b2 * uY sB b2 := by
    have h1 :
        ∑ p1 : Path, ∑ p2 : Path,
          star (uY sA p1.1 * uY sB p1.2) * ctx.ω.matrix p1 p2 * (uY sA p2.1 * uY sB p2.2) =
        ∑ b1 : Qubit, ∑ b2 : Qubit,
          star (uY sB b1) *
            (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY sA a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY sA a2) *
            uY sB b2 := by
      simp only [Fintype.sum_prod_type, star_mul']
      simp only [Fin.sum_univ_two]
      ring
    rw [h1]
    simp_rw [data.hDiagA sA]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b2 _ => by ring
  rw [hReduce]
  have hr2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hu00 : uY 0 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp [uY, one_div]
  have hu01 : uY 0 1 = Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp [uY, one_div]
  have hu10 : uY 1 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp [uY, one_div]
  have hu11 : uY 1 1 = -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by simp [uY, one_div]
  have hQuad : ∑ b1 : Qubit, ∑ b2 : Qubit,
      star (uY sB b1) * reducedB ctx.ω.matrix b1 b2 * uY sB b2 = (2 : ℂ)⁻¹ := by
    fin_cases sB
    · simp only [Fin.sum_univ_two, Fin.mk_zero, hu00, hu01, Complex.star_def, map_mul, map_inv₀,
        Complex.conj_I, Complex.conj_ofReal]
      ring_nf
      rw [Complex.I_sq, hr2]
      linear_combination (2 : ℂ)⁻¹ * hRedB_tr + Complex.I * (2 : ℂ)⁻¹ * hRedB_sym
    · simp only [Fin.sum_univ_two, Fin.mk_one, hu10, hu11, Complex.star_def, map_mul, map_neg,
        map_inv₀, Complex.conj_I, Complex.conj_ofReal]
      ring_nf
      rw [Complex.I_sq, hr2]
      linear_combination (2 : ℂ)⁻¹ * hRedB_tr - Complex.I * (2 : ℂ)⁻¹ * hRedB_sym
  rw [hQuad]
  norm_num

/-- **Swap Invariance of Cell 1 (`typeIICell_RankGe3_swap`):**
`TypeIICell_RankGe3 ctx.swap ↔ TypeIICell_RankGe3 ctx` because `swapPathMatrix` is a
linear equivalence conjugating `Matrix.toLin' ctx.ω.matrix`. -/
theorem typeIICell_RankGe3_swap (ctx : QuantumContext B) :
    TypeIICell_RankGe3 ctx.swap ↔ TypeIICell_RankGe3 ctx := by
  let e : (Path → ℂ) ≃ₗ[ℂ] (Path → ℂ) :=
    { toFun := fun v p => v p.swap
      invFun := fun v p => v p.swap
      left_inv := fun v => by ext ⟨a, b⟩; rfl
      right_inv := fun v => by ext ⟨a, b⟩; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hKerEquiv :
      LinearMap.ker (Matrix.toLin' ctx.swap.ω.matrix) ≃ₗ[ℂ]
        LinearMap.ker (Matrix.toLin' ctx.ω.matrix) := by
    refine
      { toFun := fun ⟨v, hv⟩ => ⟨e v, ?_⟩
        invFun := fun ⟨v, hv⟩ => ⟨e v, ?_⟩
        left_inv := fun ⟨v, _⟩ => by apply Subtype.ext; ext ⟨a, b⟩; rfl
        right_inv := fun ⟨v, _⟩ => by apply Subtype.ext; ext ⟨a, b⟩; rfl
        map_add' := fun _ _ => by apply Subtype.ext; rfl
        map_smul' := fun _ _ => by apply Subtype.ext; rfl }
    · rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
      ext ⟨a, b⟩
      have hAt := congrFun hv (b, a)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_prod_type] at hAt ⊢
      rw [Finset.sum_comm]
      exact hAt
    · rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
      ext ⟨a, b⟩
      have hAt := congrFun hv (b, a)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_prod_type] at hAt ⊢
      rw [Finset.sum_comm]
      exact hAt
  have hDim := LinearEquiv.finrank_eq hKerEquiv
  simp only [TypeIICell_RankGe3, hDim]

/-- **2×2 Positive Semidefinite Unique Square Root (`posSemidef_eq_of_sq_eq_qubit`):**
If `A, B : CMatrix Qubit Qubit` are positive semidefinite with `A * A = B * B`, then `A = B`.
(Used to deduce `R_0 = R_1` directly from `R_0 * V_0ᴴ = R_1 * V_1ᴴ` and `U_0 * A = A * U_0`
from `U_0 * A² * U_0ᴴ = A²`!) -/
lemma posSemidef_eq_of_sq_eq_qubit {A B : CMatrix Qubit Qubit}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hSq : A * A = B * B) : A = B := by
  -- Use `hA.isHermitian.spectral_theorem` on `A` and `B`, OR even simpler:
  -- For any eigenvector `v` of `B` with eigenvalue `μ ≥ 0`: `(A - μ I)(A + μ I) v = (A^2 - B^2) v = 0`.
  -- Let `w := (A - μ I) v`; then `wᴴ (A + μ I) w = 0`? Wait: `A w = - μ w` ⇒ `0 ≤ wᴴ A w = - μ ‖w‖² ≤ 0`!
  -- If `μ > 0`, `‖w‖ = 0` so `w = 0`, i.e. `A v = μ v = B v`!
  -- If `μ = 0`, `B v = 0` ⇒ `A^2 v = B^2 v = 0` ⇒ `‖A v‖² = vᴴ A^2 v = 0` ⇒ `A v = 0 = B v`!
  -- SO `A v = B v` ON EVERY EIGENVECTOR `v` OF `B`, HENCE `A = B`! (ZERO CFC, 20 LINES!)
  have hEig : ∀ (μ : ℝ) (v : Qubit → ℂ), 0 ≤ μ → B.mulVec v = (μ : ℂ) • v → A.mulVec v = B.mulVec v := by
    intro μ v hμ hv
    rw [hv]
    by_cases hμ0 : μ = 0
    · subst hμ0
      simp only [Complex.ofReal_zero, zero_smul] at hv ⊢
      have hA2v : (A * A).mulVec v = 0 := by
        rw [hSq, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      have hNorm : star (A.mulVec v) ⬝ᵥ A.mulVec v = 0 := by
        have hHerm : Aᴴ = A := hA.1
        calc star (A.mulVec v) ⬝ᵥ A.mulVec v
            = star (Aᴴ.mulVec v) ⬝ᵥ A.mulVec v := by rw [hHerm]
          _ = star v ⬝ᵥ A.mulVec (A.mulVec v) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
                Fin.sum_univ_two, star_add, star_mul', star_star]
              ring
          _ = star v ⬝ᵥ (A * A).mulVec v := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hA2v, dotProduct_zero]
      ext i
      have hSum : ∑ j : Qubit, ‖A.mulVec v j‖ ^ 2 = 0 := by
        have hRe := congrArg Complex.re hNorm
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hRe
        rw [← hRe]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hSum i (Finset.mem_univ i)))
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
      let w : Qubit → ℂ := A.mulVec v - (μ : ℂ) • v
      have hAw : A.mulVec w = -((μ : ℂ) • w) := by
        have hA2v : A.mulVec (A.mulVec v) = ((μ : ℂ) * (μ : ℂ)) • v := by
          rw [Matrix.mulVec_mulVec, hSq, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv,
            smul_smul]
        ext i
        simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.neg_apply,
          Pi.smul_apply, smul_eq_mul]
        have hi := congrFun hA2v i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        rw [hi]; ring
      have hQuad_nonneg : 0 ≤ (star w ⬝ᵥ A.mulVec w).re :=
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 w)).1
      have hQuad_eq : (star w ⬝ᵥ A.mulVec w).re = -μ * (∑ j : Qubit, ‖w j‖ ^ 2) := by
        rw [hAw, dotProduct_neg, dotProduct_smul, smul_eq_mul, Complex.neg_re,
          Complex.re_ofReal_mul]
        have hNormW : (star w ⬝ᵥ w).re = ∑ j : Qubit, ‖w j‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        rw [hNormW]; ring
      rw [hQuad_eq] at hQuad_nonneg
      have hSumZero : ∑ j : Qubit, ‖w j‖ ^ 2 = 0 := by
        have hNonneg : 0 ≤ ∑ j : Qubit, ‖w j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
        nlinarith
      have hw0 : w = 0 := by
        ext i
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hSumZero i (Finset.mem_univ i)))
      exact sub_eq_zero.mp hw0
  -- Apply `hEig` to the orthonormal eigenbasis of `B`!
  have hH : B.IsHermitian := hB.1
  let U : CMatrix Qubit Qubit := (hH.eigenvectorUnitary : CMatrix Qubit Qubit)
  have hU_mul : U * Uᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hU_left : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hDiag : B * U = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have hSpec : B = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      simpa [U, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
    calc B * U = (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) * U :=
          congrArg (· * U) hSpec
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by rw [hU_left, Matrix.mul_one]
  have hColEq : ∀ j : Qubit, A.mulVec (fun i => U i j) = B.mulVec (fun i => U i j) := by
    intro j
    apply hEig (hH.eigenvalues j) (fun i => U i j) (hB.eigenvalues_nonneg j)
    ext i
    have hij := congrFun (congrFun hDiag i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm] using hij
  have hAU_eq_BU : A * U = B * U := by
    ext i j
    exact congrFun (hColEq j) i
  calc A = A * (U * Uᴴ) := by rw [hU_mul, Matrix.mul_one]
    _ = (A * U) * Uᴴ := by rw [Matrix.mul_assoc]
    _ = (B * U) * Uᴴ := by rw [hAU_eq_BU]
    _ = B * (U * Uᴴ) := by rw [Matrix.mul_assoc]
    _ = B := by rw [hU_mul, Matrix.mul_one]

/-- **4-Line Nilpotent Commutant Law (`unitary_comm_redA_nilp_eq`):**
If `M : CMatrix Qubit Qubit` is strictly positive definite (`M.PosDef`), `Q : CMatrix Path Path`
is unitary (`Qᴴ * Q = 1 ∧ Q * Qᴴ = 1`), and `Q` commutes with `N := M ⊗ₖ |uY t⟩⟨uY (1 - t)|`,
then there exists a `2×2` unitary `U0` commuting with `M` such that
`Q = U0 ⊗ₖ |uY t⟩⟨uY t| + U0 ⊗ₖ |uY (1 - t)⟩⟨uY (1 - t)| = U0 ⊗ₖ 1`! -/
theorem unitary_comm_posDef_nilp_eq
    {M : CMatrix Qubit Qubit} (hM : M.PosDef) {t : Qubit}
    {Q : CMatrix Path Path} (hQL : Qᴴ * Q = 1) (hQR : Q * Qᴴ = 1)
    (hComm : Q * (M ⊗ₖ Matrix.vecMulVec (uY t) (star (uY (1 - t)))) =
             (M ⊗ₖ Matrix.vecMulVec (uY t) (star (uY (1 - t)))) * Q) :
    ∃ U0 : CMatrix Qubit Qubit, U0ᴴ * U0 = 1 ∧ U0 * U0ᴴ = 1 ∧ U0 * M = M * U0 ∧
      Q = U0 ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  have huY_orth : ∀ s1 s2 : Qubit, ∑ b : Qubit, star (uY s1 b) * uY s2 b = if s1 = s2 then 1 else 0 := by
    have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    intro s1 s2; fin_cases s1 <;> fin_cases s2 <;>
      (simp [uY, Fin.sum_univ_two]; try (ring_nf; rw [inv_pow, hsq]; norm_num))
  have ht_ne : t ≠ 1 - t := by fin_cases t <;> decide
  have huYMat_L : uYMatᴴ * uYMat = 1 := by
    ext s1 s2
    simpa [uYMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using huY_orth s1 s2
  have huYMat_R : uYMat * uYMatᴴ = 1 := mul_eq_one_comm.mp huYMat_L
  let UY : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ uYMat
  have hUY_L : UYᴴ * UY = 1 := by
    simp only [UY, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, huYMat_L, Matrix.one_kronecker_one]
  have hUY_R : UY * UYᴴ = 1 := mul_eq_one_comm.mp hUY_L
  let Qy : CMatrix Path Path := UYᴴ * Q * UY
  let Qblk : Qubit → Qubit → CMatrix Qubit Qubit := fun s1 s2 =>
    Matrix.of fun a1 a2 => Qy (a1, s1) (a2, s2)
  have hQy_L : Qyᴴ * Qy = 1 := by
    calc Qyᴴ * Qy = UYᴴ * Qᴴ * (UY * UYᴴ) * Q * UY := by
          simp only [Qy, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = UYᴴ * (Qᴴ * Q) * UY := by rw [hUY_R]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hQL, Matrix.mul_one, hUY_L]
  have hQy_R : Qy * Qyᴴ = 1 := by
    calc Qy * Qyᴴ = UYᴴ * Q * (UY * UYᴴ) * Qᴴ * UY := by
          simp only [Qy, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = UYᴴ * (Q * Qᴴ) * UY := by rw [hUY_R]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hQR, Matrix.mul_one, hUY_L]
  have hNilpConj :
      uYMatᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * uYMat = matUnit t (1 - t) := by
    ext s1 s2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      uYMat, matUnit, Pi.star_apply]
    have hFac :
        (∑ b2 : Qubit, (∑ b1 : Qubit, star (uY s1 b1) * (uY t b1 * star (uY (1 - t) b2))) * uY s2 b2) =
        (∑ b1 : Qubit, star (uY s1 b1) * uY t b1) * (∑ b2 : Qubit, star (uY (1 - t) b2) * uY s2 b2) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hFac, huY_orth s1 t, huY_orth (1 - t) s2]
    by_cases h1 : s1 = t <;> by_cases h2 : s2 = 1 - t
    · rw [if_pos h1, if_pos h2.symm, if_pos ⟨h1, h2⟩, one_mul]
    · rw [if_neg (Ne.symm h2), mul_zero, if_neg (fun h => h2 h.2)]
    · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
    · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
  have hQy_comm : Qy * (M ⊗ₖ matUnit t (1 - t)) = (M ⊗ₖ matUnit t (1 - t)) * Qy := by
    have hN : UYᴴ * (M ⊗ₖ Matrix.vecMulVec (uY t) (star (uY (1 - t)))) * UY = M ⊗ₖ matUnit t (1 - t) := by
      simp only [UY, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hNilpConj]
    rw [← hN]
    calc Qy * (UYᴴ * (M ⊗ₖ Matrix.vecMulVec (uY t) (star (uY (1 - t)))) * UY)
        = UYᴴ * Q * (UY * UYᴴ) * (M ⊗ₖ Matrix.vecMulVec (uY t) (star (uY (1 - t)))) * UY := by
            simp only [Qy, Matrix.mul_assoc]
      _ = UYᴴ * (Q * (M ⊗ₖ Matrix.vecMulVec (uY t) (star (uY (1 - t))))) * UY := by
            rw [hUY_R]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = UYᴴ * ((M ⊗ₖ Matrix.vecMulVec (uY t) (star (uY (1 - t)))) * Q) * UY := by rw [hComm]
      _ = UYᴴ * (M ⊗ₖ Matrix.vecMulVec (uY t) (star (uY (1 - t)))) * (UY * UYᴴ) * Q * UY := by
            rw [hUY_R]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (UYᴴ * (M ⊗ₖ Matrix.vecMulVec (uY t) (star (uY (1 - t)))) * UY) * Qy := by
            simp only [Qy, Matrix.mul_assoc]
  have hBlkEq : ∀ s1 s2 : Qubit,
      (if s2 = 1 - t then Qblk s1 t * M else 0) =
      (if s1 = t then M * Qblk (1 - t) s2 else 0) := by
    intro s1 s2
    ext a1 a2
    have h := congrFun (congrFun hQy_comm (a1, s1)) (a2, s2)
    have hL : (Qy * (M ⊗ₖ matUnit t (1 - t))) (a1, s1) (a2, s2) =
        (if s2 = 1 - t then Qblk s1 t * M else 0) a1 a2 := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, matUnit, Fintype.sum_prod_type]
      by_cases hs2 : s2 = 1 - t
      · rw [if_pos hs2]
        simp only [Qblk, Matrix.mul_apply, Matrix.of_apply]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single t]
        · simp [hs2]
        · intro s _ hs; simp [hs]
        · intro h0; exact (h0 (Finset.mem_univ t)).elim
      · rw [if_neg hs2, Matrix.zero_apply]
        apply Finset.sum_eq_zero; intro a' _; apply Finset.sum_eq_zero; intro s _
        simp [hs2]
    have hR : ((M ⊗ₖ matUnit t (1 - t)) * Qy) (a1, s1) (a2, s2) =
        (if s1 = t then M * Qblk (1 - t) s2 else 0) a1 a2 := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, matUnit, Fintype.sum_prod_type]
      by_cases hs1 : s1 = t
      · rw [if_pos hs1]
        simp only [Qblk, Matrix.mul_apply, Matrix.of_apply]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_eq_single (1 - t)]
        · simp [hs1]
        · intro s _ hs; simp [hs]
        · intro h0; exact (h0 (Finset.mem_univ (1 - t))).elim
      · rw [if_neg hs1, Matrix.zero_apply]
        apply Finset.sum_eq_zero; intro a' _; apply Finset.sum_eq_zero; intro s _
        simp [hs1]
    rw [hL, hR] at h
    exact h
  have hM_det : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hPos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hv_ne
    rw [hv_ker, dotProduct_zero] at hPos
    exact lt_irrefl 0 hPos
  have hM_mul_cancel_right : ∀ X : CMatrix Qubit Qubit, X * M = 0 → X = 0 := by
    intro X hX
    have hInv := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det)
    calc X = X * (M * M⁻¹) := by rw [hInv, Matrix.mul_one]
      _ = (X * M) * M⁻¹ := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hX, Matrix.zero_mul]
  have hM_mul_cancel_left : ∀ X : CMatrix Qubit Qubit, M * X = 0 → X = 0 := by
    intro X hX
    have hInv := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det)
    calc X = (M⁻¹ * M) * X := by rw [hInv, Matrix.one_mul]
      _ = M⁻¹ * (M * X) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hX, Matrix.mul_zero]
  have hOff1 : Qblk (1 - t) t = 0 := by
    have h := hBlkEq (1 - t) (1 - t)
    rw [if_pos rfl, if_neg ht_ne.symm] at h
    exact hM_mul_cancel_right _ h
  have hDiagComm : Qblk t t * M = M * Qblk (1 - t) (1 - t) := by
    have h := hBlkEq t (1 - t)
    rw [if_pos rfl, if_pos rfl] at h
    exact h
  have hQtt_L : (Qblk t t)ᴴ * Qblk t t = 1 := by
    ext a1 a2
    have h := congrFun (congrFun hQy_L (a1, t)) (a2, t)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] at h ⊢
    have hSum2 : ∀ a : Qubit,
        (∑ s : Qubit, star (Qy (a, s) (a1, t)) * Qy (a, s) (a2, t)) =
        star (Qblk t t a a1) * Qblk t t a a2 := by
      intro a
      rw [Finset.sum_eq_single t]
      · rfl
      · intro s _ hs
        have hs' : s = 1 - t := by fin_cases t <;> fin_cases s <;> first | exact (hs rfl).elim | rfl
        have hz : Qy (a, s) (a1, t) = 0 := by
          rw [hs']; exact congrFun (congrFun hOff1 a) a1
        rw [hz, star_zero, zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ t)).elim
    simp_rw [hSum2] at h
    simpa [Prod.mk.injEq] using h
  have hQtt_R : Qblk t t * (Qblk t t)ᴴ = 1 := mul_eq_one_comm.mp hQtt_L
  have hOff2 : Qblk t (1 - t) = 0 := by
    have hZero : Qblk t (1 - t) * (Qblk t (1 - t))ᴴ = 0 := by
      ext a1 a2
      have h := congrFun (congrFun hQy_R (a1, t)) (a2, t)
      have h1 := congrFun (congrFun hQtt_R a1) a2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Matrix.zero_apply, Fintype.sum_prod_type] at h h1 ⊢
      have hSplit : ∀ a : Qubit,
          (∑ s : Qubit, Qy (a1, t) (a, s) * star (Qy (a2, t) (a, s))) =
          Qblk t t a1 a * star (Qblk t t a2 a) + Qblk t (1 - t) a1 a * star (Qblk t (1 - t) a2 a) := by
        intro a; fin_cases t <;> simp [Qblk, Fin.sum_univ_two, add_comm]
      simp_rw [hSplit, Finset.sum_add_distrib] at h
      simp only [Prod.mk.injEq, and_true] at h
      rw [h1] at h
      linear_combination h
    ext a1 a2
    have hDiag := congrFun (congrFun hZero a1) a1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at hDiag
    have hSum : ∑ j : Qubit, ‖Qblk t (1 - t) a1 j‖ ^ 2 = 0 := by
      have hRe := congrArg Complex.re hDiag
      simp only [Complex.re_sum, Complex.zero_re] at hRe
      rw [← hRe]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hSum a2 (Finset.mem_univ a2)))
  have hQ1t_L : (Qblk (1 - t) (1 - t))ᴴ * Qblk (1 - t) (1 - t) = 1 := by
    ext a1 a2
    have h := congrFun (congrFun hQy_L (a1, 1 - t)) (a2, 1 - t)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] at h ⊢
    have hSum2 : ∀ a : Qubit,
        (∑ s : Qubit, star (Qy (a, s) (a1, 1 - t)) * Qy (a, s) (a2, 1 - t)) =
        star (Qblk (1 - t) (1 - t) a a1) * Qblk (1 - t) (1 - t) a a2 := by
      intro a
      rw [Finset.sum_eq_single (1 - t)]
      · rfl
      · intro s _ hs
        have hs' : s = t := by fin_cases t <;> fin_cases s <;> first | exact (hs rfl).elim | rfl
        have hz : Qy (a, s) (a1, 1 - t) = 0 := by
          rw [hs']; exact congrFun (congrFun hOff2 a) a1
        rw [hz, star_zero, zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ (1 - t))).elim
    simp_rw [hSum2] at h
    simpa [Prod.mk.injEq] using h
  have hQ1t_R : Qblk (1 - t) (1 - t) * (Qblk (1 - t) (1 - t))ᴴ = 1 := mul_eq_one_comm.mp hQ1t_L
  have hM_sq : (Qblk t t * M * (Qblk t t)ᴴ) * (Qblk t t * M * (Qblk t t)ᴴ) = M * M := by
    have h1 : Qblk t t * M * (Qblk t t)ᴴ * (Qblk t t * M * (Qblk t t)ᴴ) =
        (Qblk t t * M) * (Qblk t t * M)ᴴ := by
      have hMH : Mᴴ = M := hM.posSemidef.1
      calc Qblk t t * M * (Qblk t t)ᴴ * (Qblk t t * M * (Qblk t t)ᴴ)
          = Qblk t t * M * ((Qblk t t)ᴴ * Qblk t t) * M * (Qblk t t)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = (Qblk t t * M) * (Mᴴ * (Qblk t t)ᴴ) := by
            rw [hQtt_L, Matrix.mul_one, hMH]; simp only [Matrix.mul_assoc]
        _ = (Qblk t t * M) * (Qblk t t * M)ᴴ := by rw [Matrix.conjTranspose_mul]
    rw [h1, hDiagComm, Matrix.conjTranspose_mul, hM.posSemidef.1.eq]
    calc (M * Qblk (1 - t) (1 - t)) * ((Qblk (1 - t) (1 - t))ᴴ * M)
        = M * (Qblk (1 - t) (1 - t) * (Qblk (1 - t) (1 - t))ᴴ) * M := by
          simp only [Matrix.mul_assoc]
      _ = M * M := by rw [hQ1t_R, Matrix.mul_one]
  have hConjEq : Qblk t t * M * (Qblk t t)ᴴ = M :=
    posSemidef_eq_of_sq_eq_qubit (hM.posSemidef.mul_mul_conjTranspose_same _) hM.posSemidef hM_sq
  have hCommU0 : Qblk t t * M = M * Qblk t t := by
    calc Qblk t t * M = (Qblk t t * M * (Qblk t t)ᴴ) * Qblk t t := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hQtt_L, Matrix.mul_one]
      _ = M * Qblk t t := by rw [hConjEq]
  have hU0_eq_U1 : Qblk (1 - t) (1 - t) = Qblk t t := by
    have hDiff : M * (Qblk (1 - t) (1 - t) - Qblk t t) = 0 := by
      rw [Matrix.mul_sub, ← hDiagComm, hCommU0, sub_self]
    exact sub_eq_zero.mp (hM_mul_cancel_left _ hDiff)
  refine ⟨Qblk t t, hQtt_L, hQtt_R, hCommU0, ?_⟩
  have hQy_eq : Qy = Qblk t t ⊗ₖ (1 : CMatrix Qubit Qubit) := by
    ext ⟨a1, s1⟩ ⟨a2, s2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    fin_cases t <;> fin_cases s1 <;> fin_cases s2
    · change Qblk 0 0 a1 a2 = _; simp
    · change Qblk 0 1 a1 a2 = _; simp [show Qblk 0 1 = 0 from hOff2]
    · change Qblk 1 0 a1 a2 = _; simp [show Qblk 1 0 = 0 from hOff1]
    · change Qblk 1 1 a1 a2 = _; simp [show Qblk 1 1 = Qblk 0 0 from hU0_eq_U1]
    · change Qblk 0 0 a1 a2 = _; simp [show Qblk 0 0 = Qblk 1 1 from hU0_eq_U1]
    · change Qblk 0 1 a1 a2 = _; simp [show Qblk 0 1 = 0 from hOff1]
    · change Qblk 1 0 a1 a2 = _; simp [show Qblk 1 0 = 0 from hOff2]
    · change Qblk 1 1 a1 a2 = _; simp
  calc Q = (UY * UYᴴ) * Q * (UY * UYᴴ) := by rw [hUY_R, Matrix.one_mul, Matrix.mul_one]
    _ = UY * Qy * UYᴴ := by simp only [Qy, Matrix.mul_assoc]
    _ = UY * (Qblk t t ⊗ₖ (1 : CMatrix Qubit Qubit)) * UYᴴ := by rw [hQy_eq]
    _ = ((1 : CMatrix Qubit Qubit) * Qblk t t * (1 : CMatrix Qubit Qubit)) ⊗ₖ (uYMat * 1 * uYMatᴴ) := by
        simp only [UY, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul]
    _ = Qblk t t ⊗ₖ (1 : CMatrix Qubit Qubit) := by simp [huYMat_R]

/-! ### Section 2: Global `A ↔ B`-Symmetric 4-State Automaton (`AutoStateRankGe3`) & Derived Laws -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma qubit_cases (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q <;> simp

omit [Nonempty B] in
lemma partialTraceRight_mul_matUnit
    (ω : CMatrix Path Path) (W : JointMat) (m j : Bus) :
    partialTraceRight (W * (ω ⊗ₖ matUnit m j) * Wᴴ) =
      ∑ r : Bus, mediatorBlock W r m * ω * (mediatorBlock W r j)ᴴ := by
  ext p1 p2
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, mediatorBlock]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun q2 _ => ?_
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single m]
    · refine Finset.sum_congr rfl fun q1 _ => ?_
      simp [Matrix.kroneckerMap_apply, matUnit]
    · intro k _ hk
      apply Finset.sum_eq_zero; intro q1 _
      simp [Matrix.kroneckerMap_apply, matUnit, hk]
    · intro h0; exact (h0 (Finset.mem_univ m)).elim
  · intro k _ hk
    apply Finset.sum_eq_zero; intro q2 _
    have hZ : ∑ x : Whole Bus, W (p1, r) x * (ω ⊗ₖ matUnit m j) x (q2, k) = 0 := by
      apply Finset.sum_eq_zero; intro ⟨q1, k1⟩ _
      simp [Matrix.kroneckerMap_apply, matUnit, hk]
    rw [hZ, zero_mul]
  · intro h0; exact (h0 (Finset.mem_univ j)).elim

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- State 1 (`ColSole`): `1×1` closed block `{m} → {r0}` with arbitrary unitary `W_{r0, m} ∈ U(4)`. -/
def ColSole (W : JointMat) (m : Bus) : Prop :=
  ∃ r0 : Bus,
    (∀ r : Bus, r ≠ r0 → mediatorBlock W r m = 0) ∧
    (∀ c : Bus, c ≠ m → mediatorBlock W r0 c = 0)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- State 2 (`ColRayA2`): `2×2` closed block `{m, m1} → {r0, r1}` with constant Alice ray `UA(:,0)`
on `m`, orthogonal ray `UA(:,1)` on `m1`, orthogonal `2×4` coisometries `R00, R10`, and `V0, V1 ∈ U(2)`. -/
def ColRayA2 (W : JointMat) (m : Bus) : Prop :=
  ∃ (m1 r0 r1 : Bus) (UA V0 V1 : CMatrix Qubit Qubit) (R00 R10 : CMatrix Qubit Path),
    m1 ≠ m ∧ r0 ≠ r1 ∧
    UAᴴ * UA = 1 ∧ UA * UAᴴ = 1 ∧
    V0ᴴ * V0 = 1 ∧ V0 * V0ᴴ = 1 ∧ V1ᴴ * V1 = 1 ∧ V1 * V1ᴴ = 1 ∧
    R00 * R00ᴴ = 1 ∧ R10 * R10ᴴ = 1 ∧ R00 * R10ᴴ = 0 ∧
    (∀ r : Bus, r ≠ r0 → r ≠ r1 → mediatorBlock W r m = 0 ∧ mediatorBlock W r m1 = 0) ∧
    (∀ c : Bus, c ≠ m → c ≠ m1 → mediatorBlock W r0 c = 0 ∧ mediatorBlock W r1 c = 0) ∧
    (∀ a b c d, W ((c, d), r0) ((a, b), m) = UA c 0 * R00 d (a, b)) ∧
    (∀ a b c d, W ((c, d), r0) ((a, b), m1) = UA c 1 * (V0 * R00) d (a, b)) ∧
    (∀ a b c d, W ((c, d), r1) ((a, b), m) = UA c 0 * R10 d (a, b)) ∧
    (∀ a b c d, W ((c, d), r1) ((a, b), m1) = -(UA c 1 * (V1 * R10) d (a, b)))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- State 3 (`ColRayB2`): exact `swapWholeMatrix` (`A ↔ B`) dual of `ColRayA2`. -/
def ColRayB2 (W : JointMat) (m : Bus) : Prop :=
  ColRayA2 (swapWholeMatrix W) m

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- `A`-split 4-column `RayAB4` row: all 4 columns share ONE unit input ket `ψ : Path → ℂ`,
and their 4 output kets form an `A`-split ONB `(|UA_i⟩ ⊗ |UB_{i, j}⟩)`. -/
def RowRayAB4A (W : JointMat) (row : Bus) : Prop :=
  ∃ (col : Qubit → Qubit → Bus) (UA : CMatrix Qubit Qubit) (UB : Qubit → CMatrix Qubit Qubit)
    (ζ : Qubit → Qubit → ℂ) (ψ : Path → ℂ),
    (∀ i1 j1 i2 j2, col i1 j1 = col i2 j2 → i1 = i2 ∧ j1 = j2) ∧
    UAᴴ * UA = 1 ∧ UA * UAᴴ = 1 ∧
    (∀ i, (UB i)ᴴ * UB i = 1 ∧ UB i * (UB i)ᴴ = 1) ∧
    (∀ i j, ‖ζ i j‖ = 1) ∧
    (∑ p : Path, star (ψ p) * ψ p = 1) ∧
    (∀ q : Bus, (∀ i j, q ≠ col i j) → mediatorBlock W row q = 0) ∧
    (∀ i j a b c d, W ((c, d), row) ((a, b), col i j) =
      ζ i j * UA c i * UB i d j * star (ψ (a, b)))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- `A ↔ B`-symmetric `RayAB4` row (`A`-split or `B`-split). -/
def RowRayAB4 (W : JointMat) (row : Bus) : Prop :=
  RowRayAB4A W row ∨ RowRayAB4A (swapWholeMatrix W) row

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- State 4 (`ColRayAB4`): `A ↔ B`-symmetric `2×2`-grid column state with 4 distinct `RowRayAB4`
rows, constant product ray `vA ⊗ vB`, ONB input kets `ψ a b`, and transverse Bob & Alice partners. -/
def ColRayAB4 (W : JointMat) (m : Bus) : Prop :=
  ∃ (r : Qubit → Qubit → Bus) (vA vB : Qubit → ℂ)
    (η : Qubit → Qubit → ℂ) (ψ : Qubit → Qubit → Path → ℂ)
    (mB : Qubit → Bus) (vBperp : Qubit → ℂ) (vAB : Qubit → Qubit → ℂ) (ηB : Qubit → Qubit → ℂ)
    (mA : Qubit → Bus) (vAperp : Qubit → ℂ) (vBA : Qubit → Qubit → ℂ) (ηA : Qubit → Qubit → ℂ),
    (∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2) ∧
    (∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k m = 0) ∧
    (∑ c : Qubit, star (vA c) * vA c = 1) ∧
    (∑ d : Qubit, star (vB d) * vB d = 1) ∧
    (∀ a b, ‖η a b‖ = 1) ∧
    (∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p =
      if a1 = a2 ∧ b1 = b2 then 1 else 0) ∧
    (∀ a b x y c d, W ((c, d), r a b) ((x, y), m) =
      η a b * vA c * vB d * star (ψ a b (x, y))) ∧
    (∀ a b, RowRayAB4 W (r a b)) ∧
    -- Bob partners mB 0, mB 1
    (∑ d : Qubit, star (vBperp d) * vBperp d = 1) ∧
    (∑ d : Qubit, star (vB d) * vBperp d = 0) ∧
    (∀ a, mB a ≠ m) ∧
    (∀ a, ∑ c : Qubit, star (vAB a c) * vAB a c = 1) ∧
    (∀ a b, ‖ηB a b‖ = 1) ∧
    (∀ a, η a 0 * star (ηB a 0) + η a 1 * star (ηB a 1) = 0) ∧
    (∀ a b x y c d, W ((c, d), r a b) ((x, y), mB a) =
      ηB a b * vAB a c * vBperp d * star (ψ a b (x, y))) ∧
    ((mB 0 = mB 1 ∧ vAB 1 = vAB 0) ∨ ∀ a b, mediatorBlock W (r (1 - a) b) (mB a) = 0) ∧
    -- Alice partners mA 0, mA 1
    (∑ c : Qubit, star (vAperp c) * vAperp c = 1) ∧
    (∑ c : Qubit, star (vA c) * vAperp c = 0) ∧
    (∀ b, mA b ≠ m) ∧
    (∀ b, ∑ d : Qubit, star (vBA b d) * vBA b d = 1) ∧
    (∀ a b, ‖ηA a b‖ = 1) ∧
    (∀ b, η 0 b * star (ηA 0 b) + η 1 b * star (ηA 1 b) = 0) ∧
    (∀ a b x y c d, W ((c, d), r a b) ((x, y), mA b) =
      ηA a b * vAperp c * vBA b d * star (ψ a b (x, y))) ∧
    ((mA 0 = mA 1 ∧ vBA 1 = vBA 0) ∨ ∀ a b, mediatorBlock W (r a (1 - b)) (mA b) = 0) ∧
    (∀ a b, mB a ≠ mA b)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- State 5 (`ColHalfMergeA`): 3-row rank-3 half-merge column `{k0, l0, l1}` with Bob partner
`mB` sharing `{k0, l0, l1}` (`vB ⊥ vBp`), Alice partner `mA1` on `{l0, l1}` (`wA ⊥ wAp`),
rank-2 coisometry `L0` on `k0` (2 nonzero cols `{m, mB}`), and `RowRayAB4` rows `l0, l1`. -/
def ColHalfMergeA (W : JointMat) (m : Bus) : Prop :=
  ∃ (mB mA1 k0 l0 l1 : Bus)
    (wA wAp vB vBp vBA : Qubit → ℂ)
    (L0 : CMatrix Qubit Path) (V0 : CMatrix Qubit Qubit)
    (η0 η1 ηB0 ηB1 ηA0 ηA1 : ℂ) (ψ0 ψ1 : Path → ℂ),
    mB ≠ m ∧ mA1 ≠ m ∧ mA1 ≠ mB ∧
    k0 ≠ l0 ∧ k0 ≠ l1 ∧ l0 ≠ l1 ∧
    (∑ c : Qubit, star (wA c) * wA c = 1) ∧
    (∑ c : Qubit, star (wAp c) * wAp c = 1) ∧
    (∑ c : Qubit, star (wA c) * wAp c = 0) ∧
    (∑ d : Qubit, star (vB d) * vB d = 1) ∧
    (∑ d : Qubit, star (vBp d) * vBp d = 1) ∧
    (∑ d : Qubit, star (vB d) * vBp d = 0) ∧
    (∑ d : Qubit, star (vBA d) * vBA d = 1) ∧
    L0 * L0ᴴ = 1 ∧ V0ᴴ * V0 = 1 ∧ V0 * V0ᴴ = 1 ∧
    ‖η0‖ = 1 ∧ ‖η1‖ = 1 ∧ ‖ηB0‖ = 1 ∧ ‖ηB1‖ = 1 ∧ ‖ηA0‖ = 1 ∧ ‖ηA1‖ = 1 ∧
    (∑ p : Path, star (ψ0 p) * ψ0 p = 1) ∧
    (∑ p : Path, star (ψ1 p) * ψ1 p = 1) ∧
    (∑ p : Path, star (ψ0 p) * ψ1 p = 0) ∧
    L0.mulVec ψ0 = 0 ∧ L0.mulVec ψ1 = 0 ∧
    RowRayAB4 W l0 ∧ RowRayAB4 W l1 ∧
    (∀ r : Bus, r ≠ k0 → r ≠ l0 → r ≠ l1 → mediatorBlock W r m = 0 ∧ mediatorBlock W r mB = 0) ∧
    (∀ c : Bus, c ≠ m → c ≠ mB → mediatorBlock W k0 c = 0) ∧
    (∀ x y c d, W ((c, d), k0) ((x, y), m) = vB d * L0 c (x, y)) ∧
    (∀ x y c d, W ((c, d), k0) ((x, y), mB) = vBp d * (V0 * L0) c (x, y)) ∧
    (∀ x y c d, W ((c, d), l0) ((x, y), m) = η0 * wA c * vB d * star (ψ0 (x, y))) ∧
    (∀ x y c d, W ((c, d), l1) ((x, y), m) = η1 * wA c * vB d * star (ψ1 (x, y))) ∧
    (∀ x y c d, W ((c, d), l0) ((x, y), mB) = ηB0 * wA c * vBp d * star (ψ0 (x, y))) ∧
    (∀ x y c d, W ((c, d), l1) ((x, y), mB) = ηB1 * wA c * vBp d * star (ψ1 (x, y))) ∧
    (∀ x y c d, W ((c, d), l0) ((x, y), mA1) = ηA0 * wAp c * vBA d * star (ψ0 (x, y))) ∧
    (∀ x y c d, W ((c, d), l1) ((x, y), mA1) = ηA1 * wAp c * vBA d * star (ψ1 (x, y))) ∧
    η0 * star ηA0 + η1 * star ηA1 = 0 ∧
    η0 * star ηB0 = η1 * star ηB1

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- State 6 (`ColHalfMergeB`): exact `swapWholeMatrix` (`A ↔ B`) dual of `ColHalfMergeA`. -/
def ColHalfMergeB (W : JointMat) (m : Bus) : Prop :=
  ColHalfMergeA (swapWholeMatrix W) m

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Per-column 6-state automaton predicate (`Sole | RayA2 | RayB2 | RayAB4 | HalfMergeA | HalfMergeB`). -/
def AutoColRankGe3 (W : JointMat) (m : Bus) : Prop :=
  ColSole W m ∨ ColRayA2 W m ∨ ColRayB2 W m ∨ ColRayAB4 W m ∨ ColHalfMergeA W m ∨ ColHalfMergeB W m

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Global 4-state automaton invariant across all columns of `W`. -/
def AutoStateRankGe3 (W : JointMat) : Prop :=
  ∀ m : Bus, AutoColRankGe3 W m

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma mediatorBlock_swapWholeMatrix_zero {W : JointMat} {r c : Bus}
    (h : mediatorBlock W r c = 0) : mediatorBlock (swapWholeMatrix W) r c = 0 := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  exact congrFun (congrFun h (p2, p1)) (q2, q1)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma colSole_swap {W : JointMat} {m : Bus} :
    ColSole (swapWholeMatrix W) m ↔ ColSole W m := by
  have hImp : ∀ U : JointMat, ColSole U m → ColSole (swapWholeMatrix U) m := by
    rintro U ⟨r0, hCol, hRow⟩
    exact ⟨r0, fun r hr => mediatorBlock_swapWholeMatrix_zero (hCol r hr),
      fun c hc => mediatorBlock_swapWholeMatrix_zero (hRow c hc)⟩
  exact ⟨fun h => by simpa [swapWholeMatrix_involutive] using hImp _ h, hImp W⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma rowRayAB4_swap {W : JointMat} {row : Bus} :
    RowRayAB4 (swapWholeMatrix W) row ↔ RowRayAB4 W row := by
  unfold RowRayAB4
  rw [swapWholeMatrix_involutive, or_comm]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma colRayAB4_swap {W : JointMat} {m : Bus} :
    ColRayAB4 (swapWholeMatrix W) m ↔ ColRayAB4 W m := by
  have hImp : ∀ U : JointMat, ColRayAB4 U m → ColRayAB4 (swapWholeMatrix U) m := by
    rintro U ⟨r, vA, vB, η, ψ, mB, vBperp, vAB, ηB, mA, vAperp, vBA, ηA,
      hrInj, hSupp, hvA, hvB, hη, hψ, hW, hRows,
      hvBp, hvBorth, hmBne, hvAB, hηB, hηBorth, hWB, hDisjB,
      hvAp, hvAorth, hmAne, hvBA, hηA, hηAorth, hWA, hDisjA, hmBneA⟩
    refine ⟨fun a b => r b a, vB, vA, fun a b => η b a, fun a b p => ψ b a p.swap,
      mA, vAperp, vBA, fun a b => ηA b a,
      mB, vBperp, vAB, fun a b => ηB b a,
      ?_, ?_, hvB, hvA, fun a b => hη b a, ?_, ?_, ?_,
      hvAp, hvAorth, hmAne, hvBA, fun a b => hηA b a, hηAorth, ?_, ?_,
      hvBp, hvBorth, hmBne, hvAB, fun a b => hηB b a, hηBorth, ?_, ?_,
      fun a b => (hmBneA b a).symm⟩
    · intro a1 b1 a2 b2 hEq
      have ⟨h1, h2⟩ := hrInj b1 a1 b2 a2 hEq
      exact ⟨h2, h1⟩
    · intro k hk
      exact mediatorBlock_swapWholeMatrix_zero (hSupp k fun a b => hk b a)
    · intro a1 b1 a2 b2
      have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
        (fun p : Path => star (ψ b1 a1 p) * ψ b2 a2 p)
      have hRes := hψ b1 a1 b2 a2
      rw [← hSw] at hRes
      convert hRes using 1
      by_cases h1 : a1 = a2 <;> by_cases h2 : b1 = b2 <;> simp [h1, h2]
    · intro a b x y c d
      change U ((d, c), r b a) ((y, x), m) = _
      rw [hW b a y x d c]; simp only [Prod.swap_prod_mk]; ring
    · intro a b; exact rowRayAB4_swap.mpr (hRows b a)
    · intro a b x y c d
      change U ((d, c), r b a) ((y, x), mA a) = _
      rw [hWA b a y x d c]; simp only [Prod.swap_prod_mk]; ring
    · rcases hDisjA with ⟨hEq, hv⟩ | hDisj
      · exact Or.inl ⟨hEq, hv⟩
      · exact Or.inr fun a b => mediatorBlock_swapWholeMatrix_zero (hDisj b a)
    · intro a b x y c d
      change U ((d, c), r b a) ((y, x), mB b) = _
      rw [hWB b a y x d c]; simp only [Prod.swap_prod_mk]; ring
    · rcases hDisjB with ⟨hEq, hv⟩ | hDisj
      · exact Or.inl ⟨hEq, hv⟩
      · exact Or.inr fun a b => mediatorBlock_swapWholeMatrix_zero (hDisj b a)
  exact ⟨fun h => by simpa [swapWholeMatrix_involutive] using hImp _ h, hImp W⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma autoColRankGe3_swap {W : JointMat} {m : Bus} :
    AutoColRankGe3 (swapWholeMatrix W) m ↔ AutoColRankGe3 W m := by
  unfold AutoColRankGe3 ColRayB2 ColHalfMergeB
  rw [colSole_swap, swapWholeMatrix_involutive, colRayAB4_swap]
  tauto

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem autoStateRankGe3_swap {W : JointMat} :
    AutoStateRankGe3 (swapWholeMatrix W) ↔ AutoStateRankGe3 W :=
  ⟨fun h m => autoColRankGe3_swap.mp (h m), fun h m => autoColRankGe3_swap.mpr (h m)⟩

omit [Fintype B] [Nonempty B] in
theorem autoStateRankGe3_one : AutoStateRankGe3 (1 : JointMat) := by
  intro m
  left
  refine ⟨m, fun r hr => ?_, fun c hc => ?_⟩
  · ext ⟨c1, d1⟩ ⟨a1, b1⟩; simp [mediatorBlock, hr]
  · ext ⟨c1, d1⟩ ⟨a1, b1⟩; simp [mediatorBlock, Ne.symm hc]

omit [Fintype B] [Nonempty B] in
/-- Direct bridge from `AutoColRankGe3 W m` to frozen `#226` `IsTypeIIAutomatonColV12 W m`
or a constant-Bob-ray / constant-Alice-ray factorized column (both immediately PPT). -/
theorem autoColRankGe3_to_colV12 {W : JointMat} {m : Bus} (h : AutoColRankGe3 W m) :
    IsTypeIIAutomatonColV12 W m ∨
    (∃ (vB : Qubit → ℂ) (G : Bus → Path → Qubit → ℂ),
      ∀ a b c d k, W ((c, d), k) ((a, b), m) = vB d * G k (a, b) c) ∨
    (∃ (vA : Qubit → ℂ) (F : Bus → Path → Qubit → ℂ),
      ∀ a b c d k, W ((c, d), k) ((a, b), m) = vA c * F k (a, b) d) := by
  rcases h with ⟨r0, hCol, _⟩ |
      ⟨m1, r0, r1, UA, V0, V1, R00, R10, _, _, _, _, _, _, _, _, _, _, _, hSupp, _, hW0, _, hW1, _⟩ |
      hB2 |
      ⟨r, vA, vB, η, ψ, _, _, _, _, _, _, _, _, _, hSupp, _, _, _, _, hW, _⟩ |
      ⟨mB, mA1, k0, l0, l1, wA, wAp, vB, vBp, vBA, L0, V0, η0, η1, _, _, _, _, ψ0, ψ1,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hSupp, _, hWk0, _, hWl0, hWl1, _⟩ |
      ⟨mB, mA1, k0, l0, l1, wA, wAp, vB, vBp, vBA, L0, V0, η0, η1, _, _, _, _, ψ0, ψ1,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hSupp, _, hWk0, _, hWl0, hWl1, _⟩
  · left; exact Or.inl ⟨r0, hCol⟩
  · left; right; left
    refine ⟨r0, r1, fun _ c => UA c 0,
      fun k p d => if k = r0 then R00 d p else if k = r1 then R10 d p else 0,
      fun k h0 h1 => (hSupp k h0 h1).1, fun a b c d k => ?_⟩
    by_cases hk0 : k = r0
    · subst hk0; simp only [ite_true]; exact hW0 a b c d
    · by_cases hk1 : k = r1
      · subst hk1; simp only [hk0, ite_false, ite_true]; exact hW1 a b c d
      · simp only [hk0, hk1, ite_false, mul_zero]
        exact congrFun (congrFun (hSupp k hk0 hk1).1 (c, d)) (a, b)
  · left; rw [← isTypeIIAutomatonColV12_swap]
    rcases hB2 with ⟨m1, r0, r1, UA, V0, V1, R00, R10, _, _, _, _, _, _, _, _, _, _, _, hSupp, _, hW0, _, hW1, _⟩
    right; left
    refine ⟨r0, r1, fun _ c => UA c 0,
      fun k p d => if k = r0 then R00 d p else if k = r1 then R10 d p else 0,
      fun k h0 h1 => (hSupp k h0 h1).1, fun a b c d k => ?_⟩
    by_cases hk0 : k = r0
    · subst hk0; simp only [ite_true]; exact hW0 a b c d
    · by_cases hk1 : k = r1
      · subst hk1; simp only [hk0, ite_false, ite_true]; exact hW1 a b c d
      · simp only [hk0, hk1, ite_false, mul_zero]
        exact congrFun (congrFun (hSupp k hk0 hk1).1 (c, d)) (a, b)
  · left; right; right; right
    refine ⟨r 0 0, r 0 1, r 1 0, r 1 1, fun _ c => vA c, fun _ d => vB d,
      fun k p =>
        if k = r 0 0 then η 0 0 * star (ψ 0 0 p)
        else if k = r 0 1 then η 0 1 * star (ψ 0 1 p)
        else if k = r 1 0 then η 1 0 * star (ψ 1 0 p)
        else if k = r 1 1 then η 1 1 * star (ψ 1 1 p) else 0,
      fun k h00 h01 h10 h11 => hSupp k fun a b => by fin_cases a <;> fin_cases b <;> assumption,
      fun a b c d k => ?_⟩
    by_cases h00 : k = r 0 0
    · subst h00; simp only [ite_true]; rw [hW 0 0 a b c d]; ring
    · by_cases h01 : k = r 0 1
      · subst h01; simp only [h00, ite_false, ite_true]; rw [hW 0 1 a b c d]; ring
      · by_cases h10 : k = r 1 0
        · subst h10; simp only [h00, h01, ite_false, ite_true]; rw [hW 1 0 a b c d]; ring
        · by_cases h11 : k = r 1 1
          · subst h11; simp only [h00, h01, h10, ite_false, ite_true]; rw [hW 1 1 a b c d]; ring
          · simp only [h00, h01, h10, h11, ite_false, mul_zero]
            exact congrFun (congrFun (hSupp k fun i j => by fin_cases i <;> fin_cases j <;> assumption) (c, d)) (a, b)
  · right; left
    refine ⟨vB, fun k p c =>
      if k = k0 then L0 c p
      else if k = l0 then η0 * wA c * star (ψ0 p)
      else if k = l1 then η1 * wA c * star (ψ1 p) else 0, fun a b c d k => ?_⟩
    by_cases hk0 : k = k0
    · subst hk0; simp only [ite_true]; exact hWk0 a b c d
    · by_cases hl0 : k = l0
      · subst hl0; simp only [hk0, ite_false, ite_true]; rw [hWl0 a b c d]; ring
      · by_cases hl1 : k = l1
        · subst hl1; simp only [hk0, hl0, ite_false, ite_true]; rw [hWl1 a b c d]; ring
        · simp only [hk0, hl0, hl1, ite_false, mul_zero]
          exact congrFun (congrFun (hSupp k hk0 hl0 hl1).1 (c, d)) (a, b)
  · right; right
    refine ⟨vB, fun k p d =>
      if k = k0 then L0 d p.swap
      else if k = l0 then η0 * wA d * star (ψ0 p.swap)
      else if k = l1 then η1 * wA d * star (ψ1 p.swap) else 0, fun a b c d k => ?_⟩
    by_cases hk0 : k = k0
    · subst hk0; simp only [ite_true]; exact hWk0 b a d c
    · by_cases hl0 : k = l0
      · subst hl0; simp only [hk0, ite_false, ite_true]
        have h := hWl0 b a d c; change W ((c, d), k) ((a, b), m) = _ at h; rw [h]; simp; ring
      · by_cases hl1 : k = l1
        · subst hl1; simp only [hk0, hl0, ite_false, ite_true]
          have h := hWl1 b a d c; change W ((c, d), k) ((a, b), m) = _ at h; rw [h]; simp; ring
        · simp only [hk0, hl0, hl1, ite_false, mul_zero]
          have hz := mediatorBlock_swapWholeMatrix_zero (hSupp k hk0 hl0 hl1).1
          rw [swapWholeMatrix_involutive] at hz
          exact congrFun (congrFun hz (c, d)) (a, b)

omit [Nonempty B] in
/-- Unitarity of the single `4×4` block of a `ColSole` column. -/
lemma colSole_unitary {W : JointMat} (hWL : Wᴴ * W = 1) (hWR : W * Wᴴ = 1)
    {m r0 : Bus}
    (hCol : ∀ r : Bus, r ≠ r0 → mediatorBlock W r m = 0)
    (hRow : ∀ c : Bus, c ≠ m → mediatorBlock W r0 c = 0) :
    (mediatorBlock W r0 m)ᴴ * mediatorBlock W r0 m = 1 ∧
    mediatorBlock W r0 m * (mediatorBlock W r0 m)ᴴ = 1 := by
  constructor
  · ext p1 p2
    have h := congrFun (congrFun hWL (p1, m)) (p2, m)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h ⊢
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r0] at h
    · simpa [mediatorBlock, Prod.mk.injEq] using h
    · intro r _ hr
      apply Finset.sum_eq_zero; intro q _
      have hz := congrFun (congrFun (hCol r hr) q) p1
      change W (q, r) (p1, m) = 0 at hz
      rw [hz, star_zero, zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ r0)).elim
  · ext p1 p2
    have h := congrFun (congrFun hWR (p1, r0)) (p2, r0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h ⊢
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m] at h
    · simpa [mediatorBlock, Prod.mk.injEq] using h
    · intro c _ hc
      apply Finset.sum_eq_zero; intro q _
      have hz := congrFun (congrFun (hRow c hc) p1) q
      change W (p1, r0) (q, c) = 0 at hz
      rw [hz, zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ m)).elim

/-- **Automatic Cell-1 (`dim ker(ω) ≤ 1`) Consequences for `ColRayA2`:**
On EVERY `ColRayA2` block of `W ∈ ctx.G` under `TypeIICell_RankGe3 ctx`:
1. `R0 = R1` (`R00 * ω * R00ᴴ = R10 * ω * R10ᴴ`),
2. `R0.det ≠ 0`,
3. `V0 = V1`,
4. `V0ᴴ * ωB_minus * V0 = ωB_plus` (so `V0` is NOT a scalar multiple of `pauliOp 2`!). -/
theorem colRayA2_props
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (hKer : TypeIICell_RankGe3 ctx)
    {W : JointMat} (hW : W ∈ ctx.G)
    {m m1 r0 r1 : Bus} {UA V0 V1 : CMatrix Qubit Qubit} {R00 R10 : CMatrix Qubit Path}
    (hm1 : m1 ≠ m) (hr01 : r0 ≠ r1)
    (hUAL : UAᴴ * UA = 1) (hUAR : UA * UAᴴ = 1)
    (hV0L : V0ᴴ * V0 = 1) (_hV0R : V0 * V0ᴴ = 1)
    (hV1L : V1ᴴ * V1 = 1) (_hV1R : V1 * V1ᴴ = 1)
    (hR00 : R00 * R00ᴴ = 1) (hR10 : R10 * R10ᴴ = 1) (hRorth : R00 * R10ᴴ = 0)
    (hSuppCol : ∀ r : Bus, r ≠ r0 → r ≠ r1 → mediatorBlock W r m = 0 ∧ mediatorBlock W r m1 = 0)
    (hSuppRow : ∀ c : Bus, c ≠ m → c ≠ m1 → mediatorBlock W r0 c = 0 ∧ mediatorBlock W r1 c = 0)
    (hW00 : ∀ a b c d, W ((c, d), r0) ((a, b), m) = UA c 0 * R00 d (a, b))
    (hW01 : ∀ a b c d, W ((c, d), r0) ((a, b), m1) = UA c 1 * (V0 * R00) d (a, b))
    (hW10 : ∀ a b c d, W ((c, d), r1) ((a, b), m) = UA c 0 * R10 d (a, b))
    (hW11 : ∀ a b c d, W ((c, d), r1) ((a, b), m1) = -(UA c 1 * (V1 * R10) d (a, b))) :
    let R0 := R00 * ctx.ω.matrix * R00ᴴ
    let R1 := R10 * ctx.ω.matrix * R10ᴴ
    R0 = R1 ∧ R0.det ≠ 0 ∧ V0 = V1 ∧ (∀ γ : ℂ, V0 ≠ γ • pauliOp 2) := by
  intro R0 R1
  have hAnnM := (ctx.hAnn W hW (matUnit m m1) (data.hB1 m m1 hm1.symm)).1
  rw [partialTraceRight_mul_matUnit] at hAnnM
  -- Compute mediatorBlock W r0 m * ω * (mediatorBlock W r0 m1)ᴴ = |UA0⟩⟨UA1| ⊗ (R0 * V0ᴴ)
  have hSub : ∑ r : Bus, mediatorBlock W r m * ctx.ω.matrix * (mediatorBlock W r m1)ᴴ =
      mediatorBlock W r0 m * ctx.ω.matrix * (mediatorBlock W r0 m1)ᴴ +
      mediatorBlock W r1 m * ctx.ω.matrix * (mediatorBlock W r1 m1)ᴴ := by
    have h1 : ∑ r : Bus, mediatorBlock W r m * ctx.ω.matrix * (mediatorBlock W r m1)ᴴ =
        ∑ r ∈ ({r0, r1} : Finset Bus), mediatorBlock W r m * ctx.ω.matrix * (mediatorBlock W r m1)ᴴ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [(hSuppCol r hr.1 hr.2).1, Matrix.zero_mul, Matrix.zero_mul]
    rw [h1, Finset.sum_pair hr01]
  rw [hSub] at hAnnM
  have hT0 : ∀ c1 d1 c2 d2,
      (mediatorBlock W r0 m * ctx.ω.matrix * (mediatorBlock W r0 m1)ᴴ) (c1, d1) (c2, d2) =
      UA c1 0 * star (UA c2 1) * (R0 * V0ᴴ) d1 d2 := by
    intro c1 d1 c2 d2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
    have hL : ∀ p2 : Path,
        (∑ p1 : Path, W ((c1, d1), r0) (p1, m) * ctx.ω.matrix p1 p2) *
          star (W ((c2, d2), r0) (p2, m1)) =
        UA c1 0 * star (UA c2 1) *
          ((∑ p1 : Path, R00 d1 p1 * ctx.ω.matrix p1 p2) * star ((V0 * R00) d2 p2)) := by
      intro p2
      rcases p2 with ⟨a2, b2⟩
      rw [hW01 a2 b2 c2 d2, star_mul']
      have hIn : ∑ p1 : Path, W ((c1, d1), r0) (p1, m) * ctx.ω.matrix p1 (a2, b2) =
          UA c1 0 * ∑ p1 : Path, R00 d1 p1 * ctx.ω.matrix p1 (a2, b2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ⟨a1, b1⟩ _ => by rw [hW00 a1 b1 c1 d1]; ring
      rw [hIn]; ring
    simp_rw [hL, ← Finset.mul_sum]
    congr 1
    have hV : ∀ p2 : Path, star ((V0 * R00) d2 p2) = ∑ d' : Qubit, star (R00 d' p2) * star (V0 d2 d') := by
      intro p2; simp only [Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul']; ring
    simp_rw [hV, Finset.mul_sum]
    simp only [R0, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p2 _ => by ring
  have hT1 : ∀ c1 d1 c2 d2,
      (mediatorBlock W r1 m * ctx.ω.matrix * (mediatorBlock W r1 m1)ᴴ) (c1, d1) (c2, d2) =
      -(UA c1 0 * star (UA c2 1) * (R1 * V1ᴴ) d1 d2) := by
    intro c1 d1 c2 d2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
    have hL : ∀ p2 : Path,
        (∑ p1 : Path, W ((c1, d1), r1) (p1, m) * ctx.ω.matrix p1 p2) *
          star (W ((c2, d2), r1) (p2, m1)) =
        -(UA c1 0 * star (UA c2 1) *
          ((∑ p1 : Path, R10 d1 p1 * ctx.ω.matrix p1 p2) * star ((V1 * R10) d2 p2))) := by
      intro p2
      rcases p2 with ⟨a2, b2⟩
      rw [hW11 a2 b2 c2 d2, star_neg, star_mul']
      have hIn : ∑ p1 : Path, W ((c1, d1), r1) (p1, m) * ctx.ω.matrix p1 (a2, b2) =
          UA c1 0 * ∑ p1 : Path, R10 d1 p1 * ctx.ω.matrix p1 (a2, b2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ⟨a1, b1⟩ _ => by rw [hW10 a1 b1 c1 d1]; ring
      rw [hIn]; ring
    simp_rw [hL, Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 2
    have hV : ∀ p2 : Path, star ((V1 * R10) d2 p2) = ∑ d' : Qubit, star (R10 d' p2) * star (V1 d2 d') := by
      intro p2; simp only [Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul']; ring
    simp_rw [hV, Finset.mul_sum]
    simp only [R1, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p2 _ => by ring
  have hRV : R0 * V0ᴴ = R1 * V1ᴴ := by
    -- Pick c1, c2 with UA c1 0 ≠ 0 and UA c2 1 ≠ 0 from UAᴴ * UA = 1
    have hCol0 : ∃ c1 : Qubit, UA c1 0 ≠ 0 := by
      by_contra hAll; push_neg at hAll
      have h1 := congrFun (congrFun hUAL 0) 0
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h1
    have hCol1 : ∃ c2 : Qubit, UA c2 1 ≠ 0 := by
      by_contra hAll; push_neg at hAll
      have h1 := congrFun (congrFun hUAL 1) 1
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h1
    obtain ⟨c1, hc1⟩ := hCol0
    obtain ⟨c2, hc2⟩ := hCol1
    ext d1 d2
    have hAt := congrFun (congrFun hAnnM (c1, d1)) (c2, d2)
    rw [Matrix.add_apply, Matrix.zero_apply, hT0, hT1] at hAt
    have hFac : UA c1 0 * star (UA c2 1) * ((R0 * V0ᴴ) d1 d2 - (R1 * V1ᴴ) d1 d2) = 0 := by
      linear_combination hAt
    have hNZ : UA c1 0 * star (UA c2 1) ≠ 0 := mul_ne_zero hc1 (star_ne_zero.mpr hc2)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left hNZ)
  have hR0_psd : R0.PosSemidef := ctx.ω.positive.mul_mul_conjTranspose_same R00
  have hR1_psd : R1.PosSemidef := ctx.ω.positive.mul_mul_conjTranspose_same R10
  have hR0_sq : R0 * R0 = R1 * R1 := by
    have h0H : R0ᴴ = R0 := hR0_psd.1
    have h1H : R1ᴴ = R1 := hR1_psd.1
    have h0C : (R0 * V0ᴴ)ᴴ = V0 * R0ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h1C : (R1 * V1ᴴ)ᴴ = V1 * R1ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc R0 * R0 = R0 * (V0ᴴ * V0) * R0 := by rw [hV0L, Matrix.mul_one]
      _ = (R0 * V0ᴴ) * (V0 * R0ᴴ) := by rw [h0H]; simp only [Matrix.mul_assoc]
      _ = (R0 * V0ᴴ) * (R0 * V0ᴴ)ᴴ := by rw [h0C]
      _ = (R1 * V1ᴴ) * (R1 * V1ᴴ)ᴴ := by rw [hRV]
      _ = (R1 * V1ᴴ) * (V1 * R1ᴴ) := by rw [h1C]
      _ = R1 * (V1ᴴ * V1) * R1 := by rw [h1H]; simp only [Matrix.mul_assoc]
      _ = R1 * R1 := by rw [hV1L, Matrix.mul_one]
  have hR_eq : R0 = R1 := posSemidef_eq_of_sq_eq_qubit hR0_psd hR1_psd hR0_sq
  have hR0_det : R0.det ≠ 0 :=
    typeII_det_ne_zero_of_ker_le_one ctx.ω.positive hKer hR00 hR10 hRorth hR_eq
  have hV_eq : V0 = V1 := by
    rw [← hR_eq] at hRV
    have hInv := Matrix.nonsing_inv_mul R0 (isUnit_iff_ne_zero.mpr hR0_det)
    have hVH : V0ᴴ = V1ᴴ := by
      calc V0ᴴ = (R0⁻¹ * R0) * V0ᴴ := by rw [hInv, Matrix.one_mul]
        _ = R0⁻¹ * (R0 * V0ᴴ) := by rw [Matrix.mul_assoc]
        _ = R0⁻¹ * (R0 * V1ᴴ) := by rw [hRV]
        _ = (R0⁻¹ * R0) * V1ᴴ := by simp only [Matrix.mul_assoc]
        _ = V1ᴴ := by rw [hInv, Matrix.one_mul]
    simpa [Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose hVH
  refine ⟨hR_eq, hR0_det, hV_eq, ?_⟩
  -- Lemma L5: `V0 ≠ γ • pauliOp 2` from `ctx.hAnn Wᴴ (matUnit r0 r1) = 0`!
  intro γ hV0_Y
  have hWadj : Wᴴ ∈ ctx.G := ctx.hG_adj W hW
  have hAnnAdj := (ctx.hAnn Wᴴ hWadj (matUnit r0 r1) (data.hB1 r0 r1 hr01)).1
  rw [partialTraceRight_mul_matUnit] at hAnnAdj
  have hSubA : ∑ c : Bus, mediatorBlock Wᴴ c r0 * ctx.ω.matrix * (mediatorBlock Wᴴ c r1)ᴴ =
      (mediatorBlock W r0 m)ᴴ * ctx.ω.matrix * mediatorBlock W r1 m +
      (mediatorBlock W r0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W r1 m1 := by
    have hBlkH : ∀ c r : Bus, mediatorBlock Wᴴ c r = (mediatorBlock W r c)ᴴ := fun c r => by
      ext p1 p2; rfl
    simp_rw [hBlkH, Matrix.conjTranspose_conjTranspose]
    have h1 : ∑ c : Bus, (mediatorBlock W r0 c)ᴴ * ctx.ω.matrix * mediatorBlock W r1 c =
        ∑ c ∈ ({m, m1} : Finset Bus), (mediatorBlock W r0 c)ᴴ * ctx.ω.matrix * mediatorBlock W r1 c := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rw [(hSuppRow c hc.1 hc.2).1, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
    rw [h1, Finset.sum_pair hm1.symm]
  rw [hSubA] at hAnnAdj
  -- Define ωB_plus := ⟨UA0|_A ω |UA0⟩_A and ωB_minus := ⟨UA1|_A ω |UA1⟩_A
  let ωBp : CMatrix Qubit Qubit := Matrix.of fun d1 d2 =>
    ∑ c1 : Qubit, ∑ c2 : Qubit, star (UA c1 0) * ctx.ω.matrix (c1, d1) (c2, d2) * UA c2 0
  let ωBm : CMatrix Qubit Qubit := Matrix.of fun d1 d2 =>
    ∑ c1 : Qubit, ∑ c2 : Qubit, star (UA c1 1) * ctx.ω.matrix (c1, d1) (c2, d2) * UA c2 1
  have hSumωB : ωBp + ωBm = reducedB ctx.ω.matrix := by
    ext d1 d2
    simp only [ωBp, ωBm, Matrix.add_apply, Matrix.of_apply, reducedB]
    have hComp : ∀ c1 c2 : Qubit,
        star (UA c1 0) * UA c2 0 + star (UA c1 1) * UA c2 1 = if c1 = c2 then 1 else 0 := by
      intro c1 c2
      have h := congrFun (congrFun hUAR c2) c1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
        mul_comm, eq_comm] using h
    calc (∑ c1, ∑ c2, star (UA c1 0) * ctx.ω.matrix (c1, d1) (c2, d2) * UA c2 0) +
          (∑ c1, ∑ c2, star (UA c1 1) * ctx.ω.matrix (c1, d1) (c2, d2) * UA c2 1)
        = ∑ c1 : Qubit, ∑ c2 : Qubit,
            (star (UA c1 0) * UA c2 0 + star (UA c1 1) * UA c2 1) * ctx.ω.matrix (c1, d1) (c2, d2) := by
          simp only [Fin.sum_univ_two]; ring
      _ = ∑ c1 : Qubit, ∑ c2 : Qubit, (if c1 = c2 then 1 else 0) * ctx.ω.matrix (c1, d1) (c2, d2) := by
          simp_rw [hComp]
      _ = ∑ c1 : Qubit, ctx.ω.matrix (c1, d1) (c1, d2) := by
          refine Finset.sum_congr rfl fun c1 _ => by simp
  -- Multiply hAnnAdj on left by R00 and on right by R10ᴴ to get `ωBp - V0ᴴ * ωBm * V0 = 0`!
  have hConjωB : ωBp = V0ᴴ * ωBm * V0 := by
    have hM : R00 * ((mediatorBlock W r0 m)ᴴ * ctx.ω.matrix * mediatorBlock W r1 m +
        (mediatorBlock W r0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W r1 m1) * R10ᴴ = 0 := by
      rw [hAnnAdj, Matrix.mul_zero, Matrix.zero_mul]
    have hTerm0 : (mediatorBlock W r0 m)ᴴ * ctx.ω.matrix * mediatorBlock W r1 m = R00ᴴ * ωBp * R10 := by
      ext p1 p2
      rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, ωBp, Matrix.of_apply,
        Fintype.sum_prod_type]
      simp_rw [hW00, hW10, star_mul']
      simp only [Fin.sum_univ_two]; ring
    have hTerm1 : (mediatorBlock W r0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W r1 m1 =
        -(R00ᴴ * (V0ᴴ * ωBm * V0) * R10) := by
      ext p1 p2
      rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.neg_apply, mediatorBlock,
        ωBm, Matrix.of_apply, Fintype.sum_prod_type]
      simp_rw [hW01, hW11, hV_eq, star_mul']
      simp only [Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul']; ring
    rw [hTerm0, hTerm1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul] at hM
    have hSimp : ∀ X : CMatrix Qubit Qubit, R00 * (R00ᴴ * X * R10) * R10ᴴ = X := fun X => by
      calc R00 * (R00ᴴ * X * R10) * R10ᴴ
          = (R00 * R00ᴴ) * X * (R10 * R10ᴴ) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hR00, hR10, Matrix.one_mul, Matrix.mul_one]
    rw [hSimp ωBp, hSimp (V0ᴴ * ωBm * V0)] at hM
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hM)
  -- Since V0 = γ • Y with V0ᴴ * V0 = 1, `star γ * γ = 1` and `Y * ωB * Y = ωB`, forcing `dB0 = dB1`!
  have hY_sq : pauliOp 2 * pauliOp 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliOp, pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  have hY_herm : (pauliOp 2)ᴴ = pauliOp 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliOp, pauliY, Matrix.conjTranspose_apply]
  have hγ_unit : star γ * γ = 1 := by
    have h1 := hV0L
    rw [hV0_Y, Matrix.conjTranspose_smul, hY_herm, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hY_sq] at h1
    have h00 := congrFun (congrFun h1 0) 0
    simpa [Matrix.smul_apply, Matrix.one_apply] using h00
  have hY_swap : pauliOp 2 * ωBm * pauliOp 2 = ωBp := by
    calc pauliOp 2 * ωBm * pauliOp 2
        = (star γ * γ) • (pauliOp 2 * ωBm * pauliOp 2) := by rw [hγ_unit, one_smul]
      _ = (star γ • pauliOp 2) * ωBm * (γ • pauliOp 2) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
      _ = V0ᴴ * ωBm * V0 := by rw [hV0_Y, Matrix.conjTranspose_smul, hY_herm]
      _ = ωBp := hConjωB.symm
  have hY_comm_ωB : pauliOp 2 * reducedB ctx.ω.matrix * pauliOp 2 = reducedB ctx.ω.matrix := by
    rw [← hSumωB, Matrix.mul_add, Matrix.add_mul, hY_swap]
    have hSwap2 : pauliOp 2 * ωBp * pauliOp 2 = ωBm := by
      rw [← hY_swap]
      calc pauliOp 2 * (pauliOp 2 * ωBm * pauliOp 2) * pauliOp 2
          = (pauliOp 2 * pauliOp 2) * ωBm * (pauliOp 2 * pauliOp 2) := by simp only [Matrix.mul_assoc]
        _ = ωBm := by rw [hY_sq, Matrix.one_mul, Matrix.mul_one]
    rw [hSwap2, add_comm]
  -- Since `reducedB ω` is real symmetric, `Y * reducedB ω * Y = reducedB ω` forces `reducedB ω = a • 1` ⇒ `dB0 = dB1`!
  have hRedEq : reducedB ctx.ω.matrix = VB * Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)] * VBᴴ := by
    calc reducedB ctx.ω.matrix
        = (VB * VBᴴ) * reducedB ctx.ω.matrix * (VB * VBᴴ) := by rw [data.hVB2]; simp
      _ = VB * (VBᴴ * reducedB ctx.ω.matrix * VB) * VBᴴ := by simp only [Matrix.mul_assoc]
      _ = VB * Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)] * VBᴴ := by rw [data.hVBDiag]
  have hReal : ∀ i j, (reducedB ctx.ω.matrix i j).im = 0 := by
    intro i j; rw [hRedEq]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, ite_false,
      show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, mul_zero, add_zero, zero_add]
    simp [Complex.add_im, Complex.mul_im, Complex.conj_im, data.hVBReal]
  have hSym : reducedB ctx.ω.matrix 0 1 = reducedB ctx.ω.matrix 1 0 := by
    have hH0 := congrFun (congrFun ctx.ω.positive.1.eq (0, 0)) (0, 1)
    have hH1 := congrFun (congrFun ctx.ω.positive.1.eq (1, 0)) (1, 1)
    have hH : star (reducedB ctx.ω.matrix 1 0) = reducedB ctx.ω.matrix 0 1 := by
      simp only [reducedB, Fin.sum_univ_two, star_add]
      simpa [Matrix.conjTranspose_apply] using congrArg₂ (· + ·) hH0 hH1
    apply Complex.ext
    · have := congrArg Complex.re hH; simpa [Complex.star_def] using this.symm
    · rw [hReal 0 1, hReal 1 0]
  have h00_11 : reducedB ctx.ω.matrix 0 0 = reducedB ctx.ω.matrix 1 1 := by
    have h := congrFun (congrFun hY_comm_ωB 0) 0
    simp [pauliOp, pauliY, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h
    linear_combination -h - reducedB ctx.ω.matrix 1 1 * Complex.I_sq
  have h01_0 : reducedB ctx.ω.matrix 0 1 = 0 := by
    have h := congrFun (congrFun hY_comm_ωB 0) 1
    simp [pauliOp, pauliY, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hSym] at h
    linear_combination hSym - ((2 : ℂ)⁻¹) * (h - reducedB ctx.ω.matrix 1 0 * Complex.I_sq)
  let a0 : ℂ := reducedB ctx.ω.matrix 0 0
  have hScalar : reducedB ctx.ω.matrix = a0 • (1 : CMatrix Qubit Qubit) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a0, h00_11, h01_0, ← hSym]
  have hDiagScalar : Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)] =
      a0 • (1 : CMatrix Qubit Qubit) := by
    calc Matrix.diagonal ![(data.dB0 : ℂ), (data.dB1 : ℂ)]
        = VBᴴ * reducedB ctx.ω.matrix * VB := data.hVBDiag.symm
      _ = VBᴴ * (a0 • (1 : CMatrix Qubit Qubit)) * VB := by rw [hScalar]
      _ = a0 • (VBᴴ * VB) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = a0 • (1 : CMatrix Qubit Qubit) := by rw [data.hVB1]
  have hd0 := congrFun (congrFun hDiagScalar 0) 0
  have hd1 := congrFun (congrFun hDiagScalar 1) 1
  simp at hd0 hd1
  exact data.hdBne (Complex.ofReal_injective (hd0.trans hd1.symm))

/-- **Universal Positive Weight Law (`colRayAB4_p_eq_quarter`):**
For EVERY `ColRayAB4` column `m` of `W ∈ ctx.G`, across ALL 4 partner topologies
(`4×4`, `A`-ring, `B`-ring, 2D torus), ALL four input weights satisfy
`p(a, b) := ⟨ψ a b | ω | ψ a b⟩ = 1 / 4`! -/
theorem colRayAB4_p_eq_quarter
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) {m : Bus}
    {r : Qubit → Qubit → Bus} {vA vB : Qubit → ℂ}
    {η : Qubit → Qubit → ℂ} {ψ : Qubit → Qubit → Path → ℂ}
    {mB : Qubit → Bus} {vBperp : Qubit → ℂ} {vAB : Qubit → Qubit → ℂ} {ηB : Qubit → Qubit → ℂ}
    {mA : Qubit → Bus} {vAperp : Qubit → ℂ} {vBA : Qubit → Qubit → ℂ} {ηA : Qubit → Qubit → ℂ}
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    (hSupp : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k m = 0)
    (hvA : ∑ c : Qubit, star (vA c) * vA c = 1)
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1)
    (hη : ∀ a b, ‖η a b‖ = 1)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p =
      if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hWcol : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m) =
      η a b * vA c * vB d * star (ψ a b (x, y)))
    (hvBp : ∑ d : Qubit, star (vBperp d) * vBperp d = 1)
    (hmBne : ∀ a, mB a ≠ m)
    (hvAB : ∀ a, ∑ c : Qubit, star (vAB a c) * vAB a c = 1)
    (hηB : ∀ a b, ‖ηB a b‖ = 1)
    (hηBorth : ∀ a, η a 0 * star (ηB a 0) + η a 1 * star (ηB a 1) = 0)
    (hWB : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB a) =
      ηB a b * vAB a c * vBperp d * star (ψ a b (x, y)))
    (hDisjB : (mB 0 = mB 1 ∧ vAB 1 = vAB 0) ∨ ∀ a b, mediatorBlock W (r (1 - a) b) (mB a) = 0)
    (hvAp : ∑ c : Qubit, star (vAperp c) * vAperp c = 1)
    (hmAne : ∀ b, mA b ≠ m)
    (hvBA : ∀ b, ∑ d : Qubit, star (vBA b d) * vBA b d = 1)
    (hηA : ∀ a b, ‖ηA a b‖ = 1)
    (hηAorth : ∀ b, η 0 b * star (ηA 0 b) + η 1 b * star (ηA 1 b) = 0)
    (hWA : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA b) =
      ηA a b * vAperp c * vBA b d * star (ψ a b (x, y)))
    (hDisjA : (mA 0 = mA 1 ∧ vBA 1 = vBA 0) ∨ ∀ a b, mediatorBlock W (r a (1 - b)) (mA b) = 0)
    (hmBneA : ∀ a b, mB a ≠ mA b) :
    ∀ a b : Qubit,
      ∑ p1 : Path, ∑ p2 : Path, star (ψ a b p1) * ctx.ω.matrix p1 p2 * ψ a b p2 = 1 / 4 := by
  let P : Qubit → Qubit → ℂ := fun a b =>
    ∑ p1 : Path, ∑ p2 : Path, star (ψ a b p1) * ctx.ω.matrix p1 p2 * ψ a b p2
  -- First prove `P 0 0 + P 0 1 + P 1 0 + P 1 1 = 1` (since `{ψ a b}` is an ONB of `ℂ⁴`!)
  have hPsum : P 0 0 + P 0 1 + P 1 0 + P 1 1 = 1 := by
    let U : CMatrix Path Path := Matrix.of fun p q => ψ q.1 q.2 p
    have hUL : Uᴴ * U = 1 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
        using hψ a1 b1 a2 b2
    have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
    have hTr : Matrix.trace (Uᴴ * ctx.ω.matrix * U) = 1 := by
      rw [Matrix.trace_mul_cycle, hUR, Matrix.one_mul, ctx.ω.trace_one]
    have hExp : Matrix.trace (Uᴴ * ctx.ω.matrix * U) = P 0 0 + P 0 1 + P 1 0 + P 1 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, U,
        Matrix.of_apply, P, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    exact hExp.symm.trans hTr
  -- Each `P a b` is real (`(P a b).im = 0`) because `ctx.ω.matrix` is Hermitian!
  have hPreal : ∀ a b, (P a b).im = 0 := by
    intro a b
    have hHerm : star (P a b) = P a b := by
      simp only [P, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
      have hH := congrFun (congrFun ctx.ω.positive.1.eq p1) p2
      simp only [Matrix.conjTranspose_apply] at hH
      rw [hH]; ring
    have hIm := congrArg Complex.im hHerm
    simp only [Complex.star_def, Complex.conj_im] at hIm
    linarith
  -- Helper: any unit-norm vector `u : Qubit → ℂ` has a nonzero coordinate
  have hExNZ : ∀ u : Qubit → ℂ, (∑ i : Qubit, star (u i) * u i = 1) → ∃ i : Qubit, u i ≠ 0 := by
    intro u hu
    by_contra hAll; push_neg at hAll
    simp [hAll] at hu
  -- Helper: unit-norm complex number is nonzero and `star z * z = 1`
  have hUnitNZ : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 0 := fun z hz h0 => by rw [h0, norm_zero] at hz; norm_num at hz
  have hUnitMul : ∀ z : ℂ, ‖z‖ = 1 → star z * z = 1 := fun z hz => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  -- Helper: rank-1 block product formula
  have hTermCalc : ∀ (row col1 col2 : Bus) (c1 c2 : ℂ) (u1 v1 u2 v2 : Qubit → ℂ) (φ : Path → ℂ),
      (∀ x y c d, W ((c, d), row) ((x, y), col1) = c1 * u1 c * v1 d * star (φ (x, y))) →
      (∀ x y c d, W ((c, d), row) ((x, y), col2) = c2 * u2 c * v2 d * star (φ (x, y))) →
      ∀ c d c' d', (mediatorBlock W row col1 * ctx.ω.matrix * (mediatorBlock W row col2)ᴴ) (c, d) (c', d') =
        (c1 * star c2 * (∑ p1 : Path, ∑ p2 : Path, star (φ p1) * ctx.ω.matrix p1 p2 * φ p2)) *
        (u1 c * v1 d * star (u2 c') * star (v2 d')) := by
    intro row col1 col2 c1 c2 u1 v1 u2 v2 φ h1 h2 c d c' d'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
    have hIn : ∀ p2 : Path,
        (∑ p1 : Path, W ((c, d), row) (p1, col1) * ctx.ω.matrix p1 p2) *
          star (W ((c', d'), row) (p2, col2)) =
        (c1 * star c2 * (u1 c * v1 d * star (u2 c') * star (v2 d'))) *
          (∑ p1 : Path, star (φ p1) * ctx.ω.matrix p1 p2 * φ p2) := by
      intro ⟨x2, y2⟩
      rw [h2 x2 y2 c' d', star_mul', star_mul', star_mul', star_star]
      have hL : ∑ p1 : Path, W ((c, d), row) (p1, col1) * ctx.ω.matrix p1 (x2, y2) =
          (c1 * u1 c * v1 d) * ∑ p1 : Path, star (φ p1) * ctx.ω.matrix p1 (x2, y2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ⟨x1, y1⟩ _ => by rw [h1 x1 y1 c d]; ring
      rw [hL, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p1 _ => by ring
    simp_rw [hIn, ← Finset.mul_sum]
    rw [Finset.sum_comm]; ring
  -- Helper: sum over `r : Bus` restricts to `r a b`
  have hRestrictM : ∀ q : Bus,
      ∑ k : Bus, mediatorBlock W k m * ctx.ω.matrix * (mediatorBlock W k q)ᴴ =
      ∑ a : Qubit, ∑ b : Qubit,
        mediatorBlock W (r a b) m * ctx.ω.matrix * (mediatorBlock W (r a b) q)ᴴ := by
    intro q
    let f : Path → Bus := fun p => r p.1 p.2
    have hfInj : Function.Injective f := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
      have ⟨h1, h2⟩ := hrInj a1 b1 a2 b2 h; exact Prod.ext h1 h2
    have hSub : ∑ k : Bus, mediatorBlock W k m * ctx.ω.matrix * (mediatorBlock W k q)ᴴ =
        ∑ k ∈ Finset.univ.image f, mediatorBlock W k m * ctx.ω.matrix * (mediatorBlock W k q)ᴴ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      have hNot : ∀ a b, k ≠ r a b := fun a b hEq =>
        hk (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, hEq.symm⟩)
      rw [hSupp k hNot, Matrix.zero_mul, Matrix.zero_mul]
    rw [hSub, Finset.sum_image (fun x _ y _ h => hfInj h), Fintype.sum_prod_type]
  -- Extract the scalar `ctx.hAnn W` equations for both `hDisjB` and `hDisjA`!
  have hEqB_disj : (∀ a b, mediatorBlock W (r (1 - a) b) (mB a) = 0) →
      P 0 0 = P 0 1 ∧ P 1 0 = P 1 1 := by
    intro hD
    have hOne : ∀ a : Qubit, P a 0 = P a 1 := by
      intro a
      have hAnn := (ctx.hAnn W hW (matUnit m (mB a)) (data.hB1 m (mB a) (hmBne a).symm)).1
      rw [partialTraceRight_mul_matUnit, hRestrictM] at hAnn
      obtain ⟨c0, hc0⟩ := hExNZ vA hvA
      obtain ⟨d0, hd0⟩ := hExNZ vB hvB
      obtain ⟨c1, hc1⟩ := hExNZ (vAB a) (hvAB a)
      obtain ⟨d1, hd1⟩ := hExNZ vBperp hvBp
      have hAt := congrFun (congrFun hAnn (c0, d0)) (c1, d1)
      simp only [Matrix.sum_apply, Matrix.zero_apply] at hAt
      rw [Finset.sum_eq_single a] at hAt
      · rw [Fin.sum_univ_two, hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol a 0) (hWB a 0),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol a 1) (hWB a 1)] at hAt
        have hRel : η a 1 * star (ηB a 1) = -(η a 0 * star (ηB a 0)) := by
          linear_combination hηBorth a
        rw [hRel] at hAt
        have hFac : (η a 0 * star (ηB a 0)) * (vA c0 * vB d0 * star (vAB a c1) * star (vBperp d1)) *
            (P a 0 - P a 1) = 0 := by linear_combination hAt
        have hNZ1 : η a 0 * star (ηB a 0) ≠ 0 :=
          mul_ne_zero (hUnitNZ _ (hη a 0)) (star_ne_zero.mpr (hUnitNZ _ (hηB a 0)))
        have hNZ2 : vA c0 * vB d0 * star (vAB a c1) * star (vBperp d1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hd0) (star_ne_zero.mpr hc1)) (star_ne_zero.mpr hd1)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hNZ1 hNZ2))
      · intro a' _ ha'
        have haEq : a' = 1 - a := by fin_cases a <;> fin_cases a' <;> first | exact (ha' rfl).elim | rfl
        subst haEq
        apply Finset.sum_eq_zero; intro b _
        rw [hD a b, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_apply]
      · intro h0; exact (h0 (Finset.mem_univ a)).elim
    exact ⟨hOne 0, hOne 1⟩
  have hEqA_disj : (∀ a b, mediatorBlock W (r a (1 - b)) (mA b) = 0) →
      P 0 0 = P 1 0 ∧ P 0 1 = P 1 1 := by
    intro hD
    have hOne : ∀ b : Qubit, P 0 b = P 1 b := by
      intro b
      have hAnn := (ctx.hAnn W hW (matUnit m (mA b)) (data.hB1 m (mA b) (hmAne b).symm)).1
      rw [partialTraceRight_mul_matUnit, hRestrictM] at hAnn
      obtain ⟨c0, hc0⟩ := hExNZ vA hvA
      obtain ⟨d0, hd0⟩ := hExNZ vB hvB
      obtain ⟨c1, hc1⟩ := hExNZ vAperp hvAp
      obtain ⟨d1, hd1⟩ := hExNZ (vBA b) (hvBA b)
      have hAt := congrFun (congrFun hAnn (c0, d0)) (c1, d1)
      simp only [Matrix.sum_apply, Matrix.zero_apply] at hAt
      rw [Finset.sum_comm, Finset.sum_eq_single b] at hAt
      · rw [Fin.sum_univ_two, hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 0 b) (hWA 0 b),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 1 b) (hWA 1 b)] at hAt
        have hRel : η 1 b * star (ηA 1 b) = -(η 0 b * star (ηA 0 b)) := by
          linear_combination hηAorth b
        rw [hRel] at hAt
        have hFac : (η 0 b * star (ηA 0 b)) * (vA c0 * vB d0 * star (vAperp c1) * star (vBA b d1)) *
            (P 0 b - P 1 b) = 0 := by linear_combination hAt
        have hNZ1 : η 0 b * star (ηA 0 b) ≠ 0 :=
          mul_ne_zero (hUnitNZ _ (hη 0 b)) (star_ne_zero.mpr (hUnitNZ _ (hηA 0 b)))
        have hNZ2 : vA c0 * vB d0 * star (vAperp c1) * star (vBA b d1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hd0) (star_ne_zero.mpr hc1)) (star_ne_zero.mpr hd1)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hNZ1 hNZ2))
      · intro b' _ hb'
        have hbEq : b' = 1 - b := by fin_cases b <;> fin_cases b' <;> first | exact (hb' rfl).elim | rfl
        subst hbEq
        apply Finset.sum_eq_zero; intro a _
        rw [hD a b, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_apply]
      · intro h0; exact (h0 (Finset.mem_univ b)).elim
    exact ⟨hOne 0, hOne 1⟩
  -- Helper: when `mB 0 = mB 1`, column `mB 0` has support `⊆ {r a b}` by unitarity of `W`!
  have hSupp_mB0 : mB 0 = mB 1 → vAB 1 = vAB 0 →
      ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k (mB 0) = 0 := by
    intro hmB hvEq k hk
    have hUnit := (ctx.hG_unit W hW).1
    -- Sum of ‖W (p, r a b) (q, mB 0)‖² over (a,b) and p equals 4 (matching Tr(1) = 4)!
    -- Equivalently: for each q, ∑_{a,b} ∑_p |W (p, r a b) (q, mB 0)|² = ∑_{a,b} |ψ a b q|² = 1!
    let U : CMatrix Path Path := Matrix.of fun p q => ψ q.1 q.2 p
    have hUL : Uᴴ * U = 1 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
        using hψ a1 b1 a2 b2
    have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
    ext p q
    have hDiag := congrFun (congrFun hUnit (q, mB 0)) (q, mB 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at hDiag
    rw [Fintype.sum_prod_type] at hDiag
    have hSubSum : ∑ a : Qubit, ∑ b : Qubit, ∑ p' : Path,
        star (W (p', r a b) (q, mB 0)) * W (p', r a b) (q, mB 0) = 1 := by
      have hTerm : ∀ a b : Qubit, ∑ p' : Path,
          star (W (p', r a b) (q, mB 0)) * W (p', r a b) (q, mB 0) =
          ψ a b q * star (ψ a b q) := by
        intro a b
        rcases q with ⟨x, y⟩
        have hEqW : ∀ c d, W ((c, d), r a b) ((x, y), mB 0) =
            ηB a b * vAB 0 c * vBperp d * star (ψ a b (x, y)) := by
          intro c d
          have h1 := hWB a b x y c d
          rcases qubit_cases a with rfl | rfl
          · exact h1
          · rw [← hmB, hvEq] at h1; exact h1
        simp only [Fintype.sum_prod_type]
        simp_rw [hEqW, star_mul', star_star]
        have hFac : ∑ c : Qubit, ∑ d : Qubit,
            (star (ηB a b) * star (vAB 0 c) * star (vBperp d) * ψ a b (x, y)) *
              (ηB a b * vAB 0 c * vBperp d * star (ψ a b (x, y))) =
            (star (ηB a b) * ηB a b) * (∑ c : Qubit, star (vAB 0 c) * vAB 0 c) *
              (∑ d : Qubit, star (vBperp d) * vBperp d) * (ψ a b (x, y) * star (ψ a b (x, y))) := by
          simp only [Fin.sum_univ_two]; ring
        rw [hFac, hUnitMul _ (hηB a b), hvAB 0, hvBp, one_mul, one_mul, one_mul]
      simp_rw [hTerm]
      have hURq := congrFun (congrFun hUR q) q
      simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fintype.sum_prod_type] using hURq
    -- Now compare ∑_{k' : Bus} ∑_{p'} ‖W (p', k') (q, mB 0)‖² = 1 with the subset {r a b} summing to 1!
    let f : Path → Bus := fun x => r x.1 x.2
    have hfInj : Function.Injective f := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
      have ⟨h1, h2⟩ := hrInj a1 b1 a2 b2 h; exact Prod.ext h1 h2
    have hRe := congrArg Complex.re hDiag
    simp only [Complex.re_sum, Complex.one_re] at hRe
    rw [Finset.sum_comm] at hRe
    have hSumNorm : ∑ k' : Bus, ∑ p' : Path, ‖W (p', k') (q, mB 0)‖ ^ 2 = 1 := by
      rw [← hRe]
      refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun p' _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hSubNorm : ∑ k' ∈ Finset.univ.image f, ∑ p' : Path, ‖W (p', k') (q, mB 0)‖ ^ 2 = 1 := by
      rw [Finset.sum_image (fun x _ y _ h => hfInj h), Fintype.sum_prod_type]
      have hSubRe := congrArg Complex.re hSubSum
      simp only [Complex.re_sum, Complex.one_re] at hSubRe
      rw [← hSubRe]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun p' _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hCompl : ∑ k' ∈ Finset.univ \ Finset.univ.image f, ∑ p' : Path, ‖W (p', k') (q, mB 0)‖ ^ 2 = 0 := by
      have hSplit := Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image f))
        (f := fun k' => ∑ p' : Path, ‖W (p', k') (q, mB 0)‖ ^ 2)
      linarith
    have hkMem : k ∈ Finset.univ \ Finset.univ.image f := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
      intro ⟨a, b⟩ hEq; exact hk a b hEq.symm
    have hkZero : ∑ p' : Path, ‖W (p', k) (q, mB 0)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hCompl k hkMem
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hkZero p (Finset.mem_univ p)))
  -- Now split into the 4 topologies (`hDisjB × hDisjA`)!
  rcases hDisjB with ⟨hmB_eq, hvAB_eq⟩ | hDB
  · rcases hDisjA with ⟨hmA_eq, hvBA_eq⟩ | hDA
    · -- Topology 4: Closed `4×4` (`mB 0 = mB 1`, `mA 0 = mA 1`)!
      let α0 := η 0 0 * star (ηB 0 0)
      let β0 := η 0 0 * star (ηA 0 0)
      let lam : ℂ := (η 1 0 * star (ηB 1 0)) * star α0
      let mu : ℂ := (η 0 1 * star (ηA 0 1)) * star β0
      have hα0_nz : α0 ≠ 0 := mul_ne_zero (hUnitNZ _ (hη 0 0)) (star_ne_zero.mpr (hUnitNZ _ (hηB 0 0)))
      have hβ0_nz : β0 ≠ 0 := mul_ne_zero (hUnitNZ _ (hη 0 0)) (star_ne_zero.mpr (hUnitNZ _ (hηA 0 0)))
      have hα0_norm : ‖α0‖ = 1 := by simp [α0, hη 0 0, hηB 0 0]
      have hβ0_norm : ‖β0‖ = 1 := by simp [β0, hη 0 0, hηA 0 0]
      have hlam_norm : ‖lam‖ = 1 := by simp [lam, hη 1 0, hηB 1 0, hα0_norm]
      have hmu_norm : ‖mu‖ = 1 := by simp [mu, hη 0 1, hηA 0 1, hβ0_norm]
      have hWB0 : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB 0) =
          ηB a b * vAB 0 c * vBperp d * star (ψ a b (x, y)) := by
        intro a b x y c d; rcases qubit_cases a with rfl | rfl
        · exact hWB 0 b x y c d
        · have h := hWB 1 b x y c d; rwa [← hmB_eq, hvAB_eq] at h
      have hWA0 : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA 0) =
          ηA a b * vAperp c * vBA 0 d * star (ψ a b (x, y)) := by
        intro a b x y c d; rcases qubit_cases b with rfl | rfl
        · exact hWA a 0 x y c d
        · have h := hWA a 1 x y c d; rwa [← hmA_eq, hvBA_eq] at h
      have hα10 : η 1 0 * star (ηB 1 0) = lam * α0 := by
        simp only [lam, mul_assoc, hUnitMul α0 hα0_norm, mul_one]
      have hα01 : η 0 1 * star (ηB 0 1) = -α0 := by linear_combination hηBorth 0
      have hα11 : η 1 1 * star (ηB 1 1) = -(lam * α0) := by
        have h := hηBorth 1; rw [hα10] at h; linear_combination h
      have hβ01 : η 0 1 * star (ηA 0 1) = mu * β0 := by
        simp only [mu, mul_assoc, hUnitMul β0 hβ0_norm, mul_one]
      have hβ10 : η 1 0 * star (ηA 1 0) = -β0 := by linear_combination hηAorth 0
      have hβ11 : η 1 1 * star (ηA 1 1) = -(mu * β0) := by
        have h := hηAorth 1; rw [hβ01] at h; linear_combination h
      -- (E1) from `ctx.hAnn W (matUnit m (mB 0))`
      have hE1 : (P 0 0 - P 0 1) + lam * (P 1 0 - P 1 1) = 0 := by
        have hAnn := (ctx.hAnn W hW (matUnit m (mB 0)) (data.hB1 m (mB 0) (hmBne 0).symm)).1
        rw [partialTraceRight_mul_matUnit, hRestrictM] at hAnn
        obtain ⟨c0, hc0⟩ := hExNZ vA hvA
        obtain ⟨d0, hd0⟩ := hExNZ vB hvB
        obtain ⟨c1, hc1⟩ := hExNZ (vAB 0) (hvAB 0)
        obtain ⟨d1, hd1⟩ := hExNZ vBperp hvBp
        have hAt := congrFun (congrFun hAnn (c0, d0)) (c1, d1)
        simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.zero_apply, Fin.sum_univ_two] at hAt
        rw [hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 0 0) (hWB0 0 0),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 0 1) (hWB0 0 1),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 1 0) (hWB0 1 0),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 1 1) (hWB0 1 1),
          hα01, hα10, hα11] at hAt
        have hFac : α0 * (vA c0 * vB d0 * star (vAB 0 c1) * star (vBperp d1)) *
            ((P 0 0 - P 0 1) + lam * (P 1 0 - P 1 1)) = 0 := by linear_combination hAt
        have hNZ2 : vA c0 * vB d0 * star (vAB 0 c1) * star (vBperp d1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hd0) (star_ne_zero.mpr hc1)) (star_ne_zero.mpr hd1)
        exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hα0_nz hNZ2)
      -- (E2) from `ctx.hAnn W (matUnit m (mA 0))`
      have hE2 : (P 0 0 - P 1 0) + mu * (P 0 1 - P 1 1) = 0 := by
        have hAnn := (ctx.hAnn W hW (matUnit m (mA 0)) (data.hB1 m (mA 0) (hmAne 0).symm)).1
        rw [partialTraceRight_mul_matUnit, hRestrictM] at hAnn
        obtain ⟨c0, hc0⟩ := hExNZ vA hvA
        obtain ⟨d0, hd0⟩ := hExNZ vB hvB
        obtain ⟨c1, hc1⟩ := hExNZ vAperp hvAp
        obtain ⟨d1, hd1⟩ := hExNZ (vBA 0) (hvBA 0)
        have hAt := congrFun (congrFun hAnn (c0, d0)) (c1, d1)
        simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.zero_apply, Fin.sum_univ_two] at hAt
        rw [hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 0 0) (hWA0 0 0),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 0 1) (hWA0 0 1),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 1 0) (hWA0 1 0),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 1 1) (hWA0 1 1),
          hβ01, hβ10, hβ11] at hAt
        have hFac : β0 * (vA c0 * vB d0 * star (vAperp c1) * star (vBA 0 d1)) *
            ((P 0 0 - P 1 0) + mu * (P 0 1 - P 1 1)) = 0 := by linear_combination hAt
        have hNZ2 : vA c0 * vB d0 * star (vAperp c1) * star (vBA 0 d1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hd0) (star_ne_zero.mpr hc1)) (star_ne_zero.mpr hd1)
        exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hβ0_nz hNZ2)
      have hmB_ne_mA : mB 0 ≠ mA 0 := hmBneA 0 0
      have hE3 : P 0 0 - mu * P 0 1 - star lam * P 1 0 + star lam * mu * P 1 1 = 0 := by
        have hAnn := (ctx.hAnn W hW (matUnit (mB 0) (mA 0)) (data.hB1 (mB 0) (mA 0) hmB_ne_mA)).1
        rw [partialTraceRight_mul_matUnit] at hAnn
        -- Restrict sum over k to {r a b} using hSupp_mB0
        have hSubB : ∑ k : Bus, mediatorBlock W k (mB 0) * ctx.ω.matrix * (mediatorBlock W k (mA 0))ᴴ =
            ∑ a : Qubit, ∑ b : Qubit,
              mediatorBlock W (r a b) (mB 0) * ctx.ω.matrix * (mediatorBlock W (r a b) (mA 0))ᴴ := by
          let f : Path → Bus := fun x => r x.1 x.2
          have hfInj : Function.Injective f := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
            have ⟨h1, h2⟩ := hrInj a1 b1 a2 b2 h; exact Prod.ext h1 h2
          have hSub : ∑ k : Bus, mediatorBlock W k (mB 0) * ctx.ω.matrix * (mediatorBlock W k (mA 0))ᴴ =
              ∑ k ∈ Finset.univ.image f, mediatorBlock W k (mB 0) * ctx.ω.matrix * (mediatorBlock W k (mA 0))ᴴ := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
            have hNot : ∀ a b, k ≠ r a b := fun a b hEq =>
              hk (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, hEq.symm⟩)
            rw [hSupp_mB0 hmB_eq hvAB_eq k hNot, Matrix.zero_mul, Matrix.zero_mul]
          rw [hSub, Finset.sum_image (fun x _ y _ h => hfInj h), Fintype.sum_prod_type]
        rw [hSubB] at hAnn
        obtain ⟨c0, hc0⟩ := hExNZ (vAB 0) (hvAB 0)
        obtain ⟨d0, hd0⟩ := hExNZ vBperp hvBp
        obtain ⟨c1, hc1⟩ := hExNZ vAperp hvAp
        obtain ⟨d1, hd1⟩ := hExNZ (vBA 0) (hvBA 0)
        have hAt := congrFun (congrFun hAnn (c0, d0)) (c1, d1)
        simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.zero_apply, Fin.sum_univ_two] at hAt
        rw [hTermCalc _ _ _ _ _ _ _ _ _ _ (hWB0 0 0) (hWA0 0 0),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWB0 0 1) (hWA0 0 1),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWB0 1 0) (hWA0 1 0),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWB0 1 1) (hWA0 1 1)] at hAt
        have hRatio : ∀ a b, ηB a b * star (ηA a b) = star (η a b * star (ηB a b)) * (η a b * star (ηA a b)) := by
          intro a b
          calc ηB a b * star (ηA a b)
              = (star (η a b) * η a b) * (ηB a b * star (ηA a b)) := by rw [hUnitMul _ (hη a b), one_mul]
            _ = star (η a b * star (ηB a b)) * (η a b * star (ηA a b)) := by rw [star_mul', star_star]; ring
        rw [hRatio 0 0, hRatio 0 1, hRatio 1 0, hRatio 1 1,
          hα01, hα10, hα11, hβ01, hβ10, hβ11] at hAt
        simp only [star_neg, star_mul'] at hAt
        have hFac : (star α0 * β0) * (vAB 0 c0 * vBperp d0 * star (vAperp c1) * star (vBA 0 d1)) *
            (P 0 0 - mu * P 0 1 - star lam * P 1 0 + star lam * mu * P 1 1) = 0 := by
          dsimp only [α0, β0] at hAt ⊢; simp only [star_mul'] at hAt ⊢; linear_combination hAt
        have hNZ1 : star α0 * β0 ≠ 0 := mul_ne_zero (star_ne_zero.mpr hα0_nz) hβ0_nz
        have hNZ2 : vAB 0 c0 * vBperp d0 * star (vAperp c1) * star (vBA 0 d1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hd0) (star_ne_zero.mpr hc1)) (star_ne_zero.mpr hd1)
        exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hNZ1 hNZ2)
      -- Solve (E1), (E2), (E3), hPsum!
      have hAllQuarter : P 0 0 = 1 / 4 ∧ P 0 1 = 1 / 4 ∧ P 1 0 = 1 / 4 ∧ P 1 1 = 1 / 4 := by
        by_cases hLamIm : lam.im = 0
        · have hLamSign : lam = 1 ∨ lam = -1 := by
            have hN : lam.re ^ 2 = 1 := by
              have h := congrArg (fun x : ℝ => x ^ 2) hlam_norm
              dsimp only at h
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hLamIm] at h
              linarith
            rcases sq_eq_one_iff.mp hN with h1 | hm1
            · left; exact Complex.ext h1 (by simpa using hLamIm)
            · right; exact Complex.ext hm1 (by simpa using hLamIm)
          by_cases hMuIm : mu.im = 0
          · have hMuSign : mu = 1 ∨ mu = -1 := by
              have hN : mu.re ^ 2 = 1 := by
                have h := congrArg (fun x : ℝ => x ^ 2) hmu_norm
                dsimp only at h
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hMuIm] at h
                linarith
              rcases sq_eq_one_iff.mp hN with h1 | hm1
              · left; exact Complex.ext h1 (by simpa using hMuIm)
              · right; exact Complex.ext hm1 (by simpa using hMuIm)
            rcases hLamSign with hL | hL <;> rcases hMuSign with hM | hM
            · rw [hL] at hE1 hE3; rw [hM] at hE2 hE3; simp only [star_one, one_mul] at hE1 hE2 hE3
              refine ⟨by linear_combination (hPsum + hE1 + hE2 + hE3) / 4,
                by linear_combination (hPsum - hE1 + hE2 - hE3) / 4,
                by linear_combination (hPsum + hE1 - hE2 - hE3) / 4,
                by linear_combination (hPsum - hE1 - hE2 + hE3) / 4⟩
            · rw [hL] at hE1 hE3; rw [hM] at hE2 hE3; simp only [star_one, one_mul, neg_one_mul] at hE1 hE2 hE3
              refine ⟨by linear_combination (hPsum + hE1 + hE2 + hE3) / 4,
                by linear_combination (hPsum - hE1 - hE2 + hE3) / 4,
                by linear_combination (hPsum + hE1 - hE2 - hE3) / 4,
                by linear_combination (hPsum - hE1 + hE2 - hE3) / 4⟩
            · rw [hL] at hE1 hE3; rw [hM] at hE2 hE3; simp only [star_neg, star_one, neg_one_mul, one_mul] at hE1 hE2 hE3
              refine ⟨by linear_combination (hPsum + hE1 + hE2 + hE3) / 4,
                by linear_combination (hPsum - hE1 + hE2 - hE3) / 4,
                by linear_combination (hPsum - hE1 - hE2 + hE3) / 4,
                by linear_combination (hPsum + hE1 - hE2 - hE3) / 4⟩
            · rw [hL] at hE1 hE3; rw [hM] at hE2 hE3; simp only [star_neg, star_one, neg_one_mul] at hE1 hE2 hE3
              exfalso
              have h01 : (1 : ℂ) = 0 := by linear_combination hE3 - hPsum
              exact one_ne_zero h01
          · -- `mu.im ≠ 0`: Im(E2) gives `P 0 1 = P 1 1`, then E2 gives `P 0 0 = P 1 0`!
            have hE2Im := congrArg Complex.im hE2
            simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.zero_im,
              hPreal, mul_zero, sub_zero, zero_add] at hE2Im
            have h01_11 : P 0 1 = P 1 1 := Complex.ext
              (sub_eq_zero.mp ((mul_eq_zero.mp hE2Im).resolve_left hMuIm)) (by rw [hPreal, hPreal])
            have h00_10 : P 0 0 = P 1 0 := by linear_combination hE2 - mu * h01_11
            rw [h01_11, h00_10] at hE3 hPsum
            rcases hLamSign with hL | hL
            · rw [hL] at hE1; rw [h01_11, h00_10] at hE1
              have hEq : P 1 0 = P 1 1 := by linear_combination hE1 / 2
              refine ⟨by linear_combination h00_10 + hEq + (hPsum - 2 * hEq) / 4,
                by linear_combination h01_11 + (hPsum - 2 * hEq) / 4,
                by linear_combination hEq + (hPsum - 2 * hEq) / 4,
                by linear_combination (hPsum - 2 * hEq) / 4⟩
            · rw [hL] at hE3; simp only [star_neg, star_one, neg_one_mul] at hE3
              have hFac : 2 * (P 1 0 - mu * P 1 1) = 0 := by linear_combination hE3
              have hIm3 := congrArg Complex.im hFac
              simp only [Complex.mul_im, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat,
                Complex.zero_im, hPreal, mul_zero, zero_mul, zero_sub] at hIm3
              have hP11_0 : P 1 1 = 0 := Complex.ext
                (by have : mu.im * (P 1 1).re = 0 := by linarith
                    exact (mul_eq_zero.mp this).resolve_left hMuIm) (hPreal 1 1)
              have hP10_0 : P 1 0 = 0 := by linear_combination hFac / 2 + mu * hP11_0
              exfalso
              have h01 : (1 : ℂ) = 0 := by linear_combination 2 * hP10_0 + 2 * hP11_0 - hPsum
              exact one_ne_zero h01
        · -- `lam.im ≠ 0`: Im(E1) gives `P 1 0 = P 1 1`, then E1 gives `P 0 0 = P 0 1`!
          have hE1Im := congrArg Complex.im hE1
          simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.zero_im,
            hPreal, mul_zero, sub_zero, zero_add] at hE1Im
          have h10_11 : P 1 0 = P 1 1 := Complex.ext
            (sub_eq_zero.mp ((mul_eq_zero.mp hE1Im).resolve_left hLamIm)) (by rw [hPreal, hPreal])
          have h00_01 : P 0 0 = P 0 1 := by linear_combination hE1 - lam * h10_11
          rw [h10_11, h00_01] at hE2 hE3 hPsum
          have hFac3 : (1 - mu) * (P 0 1 - star lam * P 1 1) = 0 := by linear_combination hE3
          rcases mul_eq_zero.mp hFac3 with hMu1 | hZero3
          · have hMuEq : mu = 1 := (sub_eq_zero.mp hMu1).symm
            rw [hMuEq] at hE2
            have hEq : P 0 1 = P 1 1 := by linear_combination hE2 / 2
            refine ⟨by linear_combination h00_01 + hEq + (hPsum - 2 * hEq) / 4,
              by linear_combination hEq + (hPsum - 2 * hEq) / 4,
              by linear_combination h10_11 + (hPsum - 2 * hEq) / 4,
              by linear_combination (hPsum - 2 * hEq) / 4⟩
          · have hIm3 := congrArg Complex.im hZero3
            simp only [Complex.sub_im, Complex.mul_im, Complex.star_def, Complex.conj_im,
              Complex.zero_im, hPreal, mul_zero, neg_mul, sub_neg_eq_add, zero_add] at hIm3
            have hP11_0 : P 1 1 = 0 := Complex.ext
              ((mul_eq_zero.mp hIm3).resolve_left hLamIm) (hPreal 1 1)
            have hP01_0 : P 0 1 = 0 := by linear_combination hZero3 + star lam * hP11_0
            exfalso
            have h01 : (1 : ℂ) = 0 := by linear_combination 2 * hP01_0 + 2 * hP11_0 - hPsum
            exact one_ne_zero h01
      intro a b; change P a b = 1 / 4
      rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
      · exact hAllQuarter.1
      · exact hAllQuarter.2.1
      · exact hAllQuarter.2.2.1
      · exact hAllQuarter.2.2.2
    · -- Topology 2: Split-Alice `B`-ring (`mB 0 = mB 1`, `mA 0 ≠ mA 1`)!
      obtain ⟨h00_10, h01_11⟩ := hEqA_disj hDA
      let α0 := η 0 0 * star (ηB 0 0)
      let lam : ℂ := (η 1 0 * star (ηB 1 0)) * star α0
      have hα0_nz : α0 ≠ 0 := mul_ne_zero (hUnitNZ _ (hη 0 0)) (star_ne_zero.mpr (hUnitNZ _ (hηB 0 0)))
      have hα0_norm : ‖α0‖ = 1 := by simp [α0, hη 0 0, hηB 0 0]
      have hWB0 : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB 0) =
          ηB a b * vAB 0 c * vBperp d * star (ψ a b (x, y)) := by
        intro a b x y c d; rcases qubit_cases a with rfl | rfl
        · exact hWB 0 b x y c d
        · have h := hWB 1 b x y c d; rwa [← hmB_eq, hvAB_eq] at h
      have hα10 : η 1 0 * star (ηB 1 0) = lam * α0 := by
        simp only [lam, mul_assoc, hUnitMul α0 hα0_norm, mul_one]
      have hα01 : η 0 1 * star (ηB 0 1) = -α0 := by linear_combination hηBorth 0
      have hα11 : η 1 1 * star (ηB 1 1) = -(lam * α0) := by
        have h := hηBorth 1; rw [hα10] at h; linear_combination h
      have hmB_ne_mA : ∀ b, mB 0 ≠ mA b := fun b => hmBneA 0 b
      -- From `(mB 0, mA b)`: `(1 - star lam) * P 0 b = 0` for `b = 0, 1`!
      have hLamEq : ∀ b : Qubit, (1 - star lam) * P 0 b = 0 := by
        intro b
        have hAnn := (ctx.hAnn W hW (matUnit (mB 0) (mA b)) (data.hB1 (mB 0) (mA b) (hmB_ne_mA b))).1
        rw [partialTraceRight_mul_matUnit] at hAnn
        have hSubB : ∑ k : Bus, mediatorBlock W k (mB 0) * ctx.ω.matrix * (mediatorBlock W k (mA b))ᴴ =
            ∑ a : Qubit, ∑ b' : Qubit,
              mediatorBlock W (r a b') (mB 0) * ctx.ω.matrix * (mediatorBlock W (r a b') (mA b))ᴴ := by
          let f : Path → Bus := fun x => r x.1 x.2
          have hfInj : Function.Injective f := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
            have ⟨h1, h2⟩ := hrInj a1 b1 a2 b2 h; exact Prod.ext h1 h2
          have hSub : ∑ k : Bus, mediatorBlock W k (mB 0) * ctx.ω.matrix * (mediatorBlock W k (mA b))ᴴ =
              ∑ k ∈ Finset.univ.image f, mediatorBlock W k (mB 0) * ctx.ω.matrix * (mediatorBlock W k (mA b))ᴴ := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
            have hNot : ∀ a b', k ≠ r a b' := fun a b' hEq =>
              hk (Finset.mem_image.mpr ⟨(a, b'), Finset.mem_univ _, hEq.symm⟩)
            rw [hSupp_mB0 hmB_eq hvAB_eq k hNot, Matrix.zero_mul, Matrix.zero_mul]
          rw [hSub, Finset.sum_image (fun x _ y _ h => hfInj h), Fintype.sum_prod_type]
        rw [hSubB] at hAnn
        obtain ⟨c0, hc0⟩ := hExNZ (vAB 0) (hvAB 0)
        obtain ⟨d0, hd0⟩ := hExNZ vBperp hvBp
        obtain ⟨c1, hc1⟩ := hExNZ vAperp hvAp
        obtain ⟨d1, hd1⟩ := hExNZ (vBA b) (hvBA b)
        have hAt := congrFun (congrFun hAnn (c0, d0)) (c1, d1)
        simp only [Matrix.sum_apply, Matrix.zero_apply] at hAt
        rw [Finset.sum_comm, Finset.sum_eq_single b] at hAt
        · rw [Fin.sum_univ_two, hTermCalc _ _ _ _ _ _ _ _ _ _ (hWB0 0 b) (hWA 0 b),
            hTermCalc _ _ _ _ _ _ _ _ _ _ (hWB0 1 b) (hWA 1 b)] at hAt
          have hRatio : ∀ a, ηB a b * star (ηA a b) = star (η a b * star (ηB a b)) * (η a b * star (ηA a b)) := by
            intro a
            calc ηB a b * star (ηA a b)
                = (star (η a b) * η a b) * (ηB a b * star (ηA a b)) := by rw [hUnitMul _ (hη a b), one_mul]
              _ = star (η a b * star (ηB a b)) * (η a b * star (ηA a b)) := by rw [star_mul', star_star]; ring
          have hA1 : η 1 b * star (ηA 1 b) = -(η 0 b * star (ηA 0 b)) := by linear_combination hηAorth b
          have hB1 : η 1 b * star (ηB 1 b) = lam * (η 0 b * star (ηB 0 b)) := by
            rcases qubit_cases b with rfl | rfl
            · exact hα10
            · rw [hα01, hα11]; ring
          have hPb : P 1 b = P 0 b := by rcases qubit_cases b with rfl | rfl <;> [exact h00_10.symm; exact h01_11.symm]
          change (ηB 0 b * star (ηA 0 b) * P 0 b) * _ + (ηB 1 b * star (ηA 1 b) * P 1 b) * _ = 0 at hAt
          rw [hRatio 0, hRatio 1, hA1, hB1, hPb] at hAt
          have hFac : (star (η 0 b * star (ηB 0 b)) * (η 0 b * star (ηA 0 b))) *
              (vAB 0 c0 * vBperp d0 * star (vAperp c1) * star (vBA b d1)) *
              ((1 - star lam) * P 0 b) = 0 := by
            simp only [star_mul'] at hAt ⊢; linear_combination hAt
          have hNZ1 : star (η 0 b * star (ηB 0 b)) * (η 0 b * star (ηA 0 b)) ≠ 0 :=
            mul_ne_zero (star_ne_zero.mpr (mul_ne_zero (hUnitNZ _ (hη 0 b)) (star_ne_zero.mpr (hUnitNZ _ (hηB 0 b)))))
              (mul_ne_zero (hUnitNZ _ (hη 0 b)) (star_ne_zero.mpr (hUnitNZ _ (hηA 0 b))))
          have hNZ2 : vAB 0 c0 * vBperp d0 * star (vAperp c1) * star (vBA b d1) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hd0) (star_ne_zero.mpr hc1)) (star_ne_zero.mpr hd1)
          exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hNZ1 hNZ2)
        · intro b' _ hb'
          have hbEq : b' = 1 - b := by fin_cases b <;> fin_cases b' <;> first | exact (hb' rfl).elim | rfl
          subst hbEq
          apply Finset.sum_eq_zero; intro a _
          rw [hDA a b, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_apply]
        · intro h0; exact (h0 (Finset.mem_univ b)).elim
      have hSum01 : P 0 0 + P 0 1 = 1 / 2 := by linear_combination (hPsum + h00_10 + h01_11) / 2
      have hLam1 : lam = 1 := by
        have h0 : (1 - star lam) * (P 0 0 + P 0 1) = 0 := by linear_combination hLamEq 0 + hLamEq 1
        rw [hSum01] at h0
        have h1 : star lam = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (by norm_num))).symm
        simpa using congrArg star h1
      -- Now `(m, mB 0)` gives `2 * (P 0 0 - P 0 1) = 0`!
      have hE1 : (1 + lam) * (P 0 0 - P 0 1) = 0 := by
        have hAnn := (ctx.hAnn W hW (matUnit m (mB 0)) (data.hB1 m (mB 0) (hmBne 0).symm)).1
        rw [partialTraceRight_mul_matUnit, hRestrictM] at hAnn
        obtain ⟨c0, hc0⟩ := hExNZ vA hvA
        obtain ⟨d0, hd0⟩ := hExNZ vB hvB
        obtain ⟨c1, hc1⟩ := hExNZ (vAB 0) (hvAB 0)
        obtain ⟨d1, hd1⟩ := hExNZ vBperp hvBp
        have hAt := congrFun (congrFun hAnn (c0, d0)) (c1, d1)
        simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.zero_apply, Fin.sum_univ_two] at hAt
        rw [hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 0 0) (hWB0 0 0),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 0 1) (hWB0 0 1),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 1 0) (hWB0 1 0),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 1 1) (hWB0 1 1),
          hα01, hα10, hα11] at hAt
        have hFac : α0 * (vA c0 * vB d0 * star (vAB 0 c1) * star (vBperp d1)) *
            ((1 + lam) * (P 0 0 - P 0 1)) = 0 := by
          linear_combination hAt + lam * α0 * (vA c0 * vB d0 * star (vAB 0 c1) * star (vBperp d1)) * (h00_10 - h01_11)
        have hNZ2 : vA c0 * vB d0 * star (vAB 0 c1) * star (vBperp d1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hd0) (star_ne_zero.mpr hc1)) (star_ne_zero.mpr hd1)
        exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hα0_nz hNZ2)
      rw [hLam1] at hE1
      have h00_01 : P 0 0 = P 0 1 := by linear_combination hE1 / 2
      intro a b; change P a b = 1 / 4
      rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
      · linear_combination (hSum01 + h00_01) / 2
      · linear_combination (hSum01 - h00_01) / 2
      · linear_combination -h00_10 + (hSum01 + h00_01) / 2
      · linear_combination -h01_11 + (hSum01 - h00_01) / 2
  · rcases hDisjA with ⟨hmA_eq, hvBA_eq⟩ | hDA
    · -- Topology 3: Split-Bob `A`-ring (`mB 0 ≠ mB 1`, `mA 0 = mA 1`) — exact dual of Topology 2!
      obtain ⟨h00_01, h10_11⟩ := hEqB_disj hDB
      -- Helper: column `mA 0` has support `⊆ {r a b}` by unitarity of `W`
      have hSupp_mA0 : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k (mA 0) = 0 := by
        intro k hk
        have hUnit := (ctx.hG_unit W hW).1
        let U : CMatrix Path Path := Matrix.of fun p q => ψ q.1 q.2 p
        have hUL : Uᴴ * U = 1 := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
            using hψ a1 b1 a2 b2
        have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
        ext p q
        have hDiag := congrFun (congrFun hUnit (q, mA 0)) (q, mA 0)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at hDiag
        rw [Fintype.sum_prod_type] at hDiag
        have hSubSum : ∑ a : Qubit, ∑ b : Qubit, ∑ p' : Path,
            star (W (p', r a b) (q, mA 0)) * W (p', r a b) (q, mA 0) = 1 := by
          have hTerm : ∀ a b : Qubit, ∑ p' : Path,
              star (W (p', r a b) (q, mA 0)) * W (p', r a b) (q, mA 0) =
              ψ a b q * star (ψ a b q) := by
            intro a b; rcases q with ⟨x, y⟩
            have hEqW : ∀ c d, W ((c, d), r a b) ((x, y), mA 0) =
                ηA a b * vAperp c * vBA 0 d * star (ψ a b (x, y)) := by
              intro c d; have h1 := hWA a b x y c d; rcases qubit_cases b with rfl | rfl
              · exact h1
              · rw [← hmA_eq, hvBA_eq] at h1; exact h1
            simp only [Fintype.sum_prod_type]
            simp_rw [hEqW, star_mul', star_star]
            have hFac : ∑ c : Qubit, ∑ d : Qubit,
                (star (ηA a b) * star (vAperp c) * star (vBA 0 d) * ψ a b (x, y)) *
                  (ηA a b * vAperp c * vBA 0 d * star (ψ a b (x, y))) =
                (star (ηA a b) * ηA a b) * (∑ c : Qubit, star (vAperp c) * vAperp c) *
                  (∑ d : Qubit, star (vBA 0 d) * vBA 0 d) * (ψ a b (x, y) * star (ψ a b (x, y))) := by
              simp only [Fin.sum_univ_two]; ring
            rw [hFac, hUnitMul _ (hηA a b), hvAp, hvBA 0, one_mul, one_mul, one_mul]
          simp_rw [hTerm]
          have hURq := congrFun (congrFun hUR q) q
          simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
            Fintype.sum_prod_type] using hURq
        let f : Path → Bus := fun x => r x.1 x.2
        have hfInj : Function.Injective f := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
          have ⟨h1, h2⟩ := hrInj a1 b1 a2 b2 h; exact Prod.ext h1 h2
        have hRe := congrArg Complex.re hDiag
        simp only [Complex.re_sum, Complex.one_re] at hRe
        rw [Finset.sum_comm] at hRe
        have hSumNorm : ∑ k' : Bus, ∑ p' : Path, ‖W (p', k') (q, mA 0)‖ ^ 2 = 1 := by
          rw [← hRe]
          refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun p' _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have hSubNorm : ∑ k' ∈ Finset.univ.image f, ∑ p' : Path, ‖W (p', k') (q, mA 0)‖ ^ 2 = 1 := by
          rw [Finset.sum_image (fun x _ y _ h => hfInj h), Fintype.sum_prod_type]
          have hSubRe := congrArg Complex.re hSubSum
          simp only [Complex.re_sum, Complex.one_re] at hSubRe
          rw [← hSubRe]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun p' _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have hCompl : ∑ k' ∈ Finset.univ \ Finset.univ.image f, ∑ p' : Path, ‖W (p', k') (q, mA 0)‖ ^ 2 = 0 := by
          have hSplit := Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image f))
            (f := fun k' => ∑ p' : Path, ‖W (p', k') (q, mA 0)‖ ^ 2)
          linarith
        have hkMem : k ∈ Finset.univ \ Finset.univ.image f := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
          intro ⟨a, b⟩ hEq; exact hk a b hEq.symm
        have hkZero : ∑ p' : Path, ‖W (p', k) (q, mA 0)‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hCompl k hkMem
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hkZero p (Finset.mem_univ p)))
      let β0 := η 0 0 * star (ηA 0 0)
      let mu : ℂ := (η 0 1 * star (ηA 0 1)) * star β0
      have hβ0_nz : β0 ≠ 0 := mul_ne_zero (hUnitNZ _ (hη 0 0)) (star_ne_zero.mpr (hUnitNZ _ (hηA 0 0)))
      have hβ0_norm : ‖β0‖ = 1 := by simp [β0, hη 0 0, hηA 0 0]
      have hWA0 : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA 0) =
          ηA a b * vAperp c * vBA 0 d * star (ψ a b (x, y)) := by
        intro a b x y c d; rcases qubit_cases b with rfl | rfl
        · exact hWA a 0 x y c d
        · have h := hWA a 1 x y c d; rwa [← hmA_eq, hvBA_eq] at h
      have hβ01 : η 0 1 * star (ηA 0 1) = mu * β0 := by
        simp only [mu, mul_assoc, hUnitMul β0 hβ0_norm, mul_one]
      have hβ10 : η 1 0 * star (ηA 1 0) = -β0 := by linear_combination hηAorth 0
      have hβ11 : η 1 1 * star (ηA 1 1) = -(mu * β0) := by
        have h := hηAorth 1; rw [hβ01] at h; linear_combination h
      have hMuEq : ∀ a : Qubit, (1 - star mu) * P a 0 = 0 := by
        intro a
        have hAnn := (ctx.hAnn W hW (matUnit (mA 0) (mB a)) (data.hB1 (mA 0) (mB a) (hmBneA a 0).symm)).1
        rw [partialTraceRight_mul_matUnit] at hAnn
        have hSubA : ∑ k : Bus, mediatorBlock W k (mA 0) * ctx.ω.matrix * (mediatorBlock W k (mB a))ᴴ =
            ∑ a' : Qubit, ∑ b : Qubit,
              mediatorBlock W (r a' b) (mA 0) * ctx.ω.matrix * (mediatorBlock W (r a' b) (mB a))ᴴ := by
          let f : Path → Bus := fun x => r x.1 x.2
          have hfInj : Function.Injective f := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
            have ⟨h1, h2⟩ := hrInj a1 b1 a2 b2 h; exact Prod.ext h1 h2
          have hSub : ∑ k : Bus, mediatorBlock W k (mA 0) * ctx.ω.matrix * (mediatorBlock W k (mB a))ᴴ =
              ∑ k ∈ Finset.univ.image f, mediatorBlock W k (mA 0) * ctx.ω.matrix * (mediatorBlock W k (mB a))ᴴ := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
            have hNot : ∀ a' b, k ≠ r a' b := fun a' b hEq =>
              hk (Finset.mem_image.mpr ⟨(a', b), Finset.mem_univ _, hEq.symm⟩)
            rw [hSupp_mA0 k hNot, Matrix.zero_mul, Matrix.zero_mul]
          rw [hSub, Finset.sum_image (fun x _ y _ h => hfInj h), Fintype.sum_prod_type]
        rw [hSubA] at hAnn
        obtain ⟨c0, hc0⟩ := hExNZ vAperp hvAp
        obtain ⟨d0, hd0⟩ := hExNZ (vBA 0) (hvBA 0)
        obtain ⟨c1, hc1⟩ := hExNZ (vAB a) (hvAB a)
        obtain ⟨d1, hd1⟩ := hExNZ vBperp hvBp
        have hAt := congrFun (congrFun hAnn (c0, d0)) (c1, d1)
        simp only [Matrix.sum_apply, Matrix.zero_apply] at hAt
        rw [Finset.sum_eq_single a] at hAt
        · rw [Fin.sum_univ_two, hTermCalc _ _ _ _ _ _ _ _ _ _ (hWA0 a 0) (hWB a 0),
            hTermCalc _ _ _ _ _ _ _ _ _ _ (hWA0 a 1) (hWB a 1)] at hAt
          have hRatio : ∀ b, ηA a b * star (ηB a b) = star (η a b * star (ηA a b)) * (η a b * star (ηB a b)) := by
            intro b
            calc ηA a b * star (ηB a b)
                = (star (η a b) * η a b) * (ηA a b * star (ηB a b)) := by rw [hUnitMul _ (hη a b), one_mul]
              _ = star (η a b * star (ηA a b)) * (η a b * star (ηB a b)) := by rw [star_mul', star_star]; ring
          have hB1 : η a 1 * star (ηB a 1) = -(η a 0 * star (ηB a 0)) := by linear_combination hηBorth a
          have hA1 : η a 1 * star (ηA a 1) = mu * (η a 0 * star (ηA a 0)) := by
            rcases qubit_cases a with rfl | rfl
            · exact hβ01
            · rw [hβ10, hβ11]; ring
          have hPa : P a 1 = P a 0 := by rcases qubit_cases a with rfl | rfl <;> [exact h00_01.symm; exact h10_11.symm]
          change (ηA a 0 * star (ηB a 0) * P a 0) * _ + (ηA a 1 * star (ηB a 1) * P a 1) * _ = 0 at hAt
          rw [hRatio 0, hRatio 1, hB1, hA1, hPa] at hAt
          have hFac : (star (η a 0 * star (ηA a 0)) * (η a 0 * star (ηB a 0))) *
              (vAperp c0 * vBA 0 d0 * star (vAB a c1) * star (vBperp d1)) *
              ((1 - star mu) * P a 0) = 0 := by
            simp only [star_mul'] at hAt ⊢; linear_combination hAt
          have hNZ1 : star (η a 0 * star (ηA a 0)) * (η a 0 * star (ηB a 0)) ≠ 0 :=
            mul_ne_zero (star_ne_zero.mpr (mul_ne_zero (hUnitNZ _ (hη a 0)) (star_ne_zero.mpr (hUnitNZ _ (hηA a 0)))))
              (mul_ne_zero (hUnitNZ _ (hη a 0)) (star_ne_zero.mpr (hUnitNZ _ (hηB a 0))))
          have hNZ2 : vAperp c0 * vBA 0 d0 * star (vAB a c1) * star (vBperp d1) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hd0) (star_ne_zero.mpr hc1)) (star_ne_zero.mpr hd1)
          exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hNZ1 hNZ2)
        · intro a' _ ha'
          have haEq : a' = 1 - a := by fin_cases a <;> fin_cases a' <;> first | exact (ha' rfl).elim | rfl
          subst haEq
          apply Finset.sum_eq_zero; intro b _
          rw [hDB a b, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_apply]
        · intro h0; exact (h0 (Finset.mem_univ a)).elim
      have hSum10 : P 0 0 + P 1 0 = 1 / 2 := by linear_combination (hPsum + h00_01 + h10_11) / 2
      have hMu1 : mu = 1 := by
        have h0 : (1 - star mu) * (P 0 0 + P 1 0) = 0 := by linear_combination hMuEq 0 + hMuEq 1
        rw [hSum10] at h0
        have h1 : star mu = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (by norm_num))).symm
        simpa using congrArg star h1
      have hE2 : (1 + mu) * (P 0 0 - P 1 0) = 0 := by
        have hAnn := (ctx.hAnn W hW (matUnit m (mA 0)) (data.hB1 m (mA 0) (hmAne 0).symm)).1
        rw [partialTraceRight_mul_matUnit, hRestrictM] at hAnn
        obtain ⟨c0, hc0⟩ := hExNZ vA hvA
        obtain ⟨d0, hd0⟩ := hExNZ vB hvB
        obtain ⟨c1, hc1⟩ := hExNZ vAperp hvAp
        obtain ⟨d1, hd1⟩ := hExNZ (vBA 0) (hvBA 0)
        have hAt := congrFun (congrFun hAnn (c0, d0)) (c1, d1)
        simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.zero_apply, Fin.sum_univ_two] at hAt
        rw [hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 0 0) (hWA0 0 0),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 0 1) (hWA0 0 1),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 1 0) (hWA0 1 0),
          hTermCalc _ _ _ _ _ _ _ _ _ _ (hWcol 1 1) (hWA0 1 1),
          hβ01, hβ10, hβ11] at hAt
        have hFac : β0 * (vA c0 * vB d0 * star (vAperp c1) * star (vBA 0 d1)) *
            ((1 + mu) * (P 0 0 - P 1 0)) = 0 := by
          linear_combination hAt + mu * β0 * (vA c0 * vB d0 * star (vAperp c1) * star (vBA 0 d1)) * (h00_01 - h10_11)
        have hNZ2 : vA c0 * vB d0 * star (vAperp c1) * star (vBA 0 d1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hd0) (star_ne_zero.mpr hc1)) (star_ne_zero.mpr hd1)
        exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hβ0_nz hNZ2)
      rw [hMu1] at hE2
      have h00_10 : P 0 0 = P 1 0 := by linear_combination hE2 / 2
      intro a b; change P a b = 1 / 4
      rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
      · linear_combination (hSum10 + h00_10) / 2
      · linear_combination -h00_01 + (hSum10 + h00_10) / 2
      · linear_combination (hSum10 - h00_10) / 2
      · linear_combination -h10_11 + (hSum10 - h00_10) / 2
    · -- Topology 1: 2D torus (`mB 0 ≠ mB 1`, `mA 0 ≠ mA 1`)!
      obtain ⟨h00_01, h10_11⟩ := hEqB_disj hDB
      obtain ⟨h00_10, h01_11⟩ := hEqA_disj hDA
      intro a b; change P a b = 1 / 4
      rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
      · linear_combination (hPsum + h00_01 + 2 * h00_10 + h10_11) / 4
      · linear_combination (hPsum - 3 * h00_01 + 2 * h00_10 + h10_11) / 4
      · linear_combination (hPsum + h00_01 - 2 * h00_10 + h10_11) / 4
      · linear_combination (hPsum + h00_01 - 2 * h00_10 - 3 * h10_11) / 4

/-! ### Section 3: `localLiftA` Action Helpers, Lemma L1, and Complete `Sole` Step (`colSole_stepA`) -/

omit [DecidableEq B] [Nonempty B] in
lemma localLiftA_mul_apply (g : SiteMat) (W : JointMat) (c d a b : Qubit) (r m : Bus) :
    (localLiftA g * W) ((c, d), r) ((a, b), m) =
      ∑ k : Bus, ∑ a' : Qubit, g (c, r) (a', k) * W ((a', d), k) ((a, b), m) := by
  simp only [Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single d]
  · simp [localLiftA, agLayout]
  · intro b' _ hb'
    have hLift : localLiftA g ((c, d), r) ((a', b'), k) = 0 := by
      simp [localLiftA, agLayout, hb'.symm]
    rw [hLift, zero_mul]
  · intro h0; exact (h0 (Finset.mem_univ d)).elim

omit [Nonempty B] in
lemma isMonomialCol_row_zero {g : SiteMat} (hgU : g * gᴴ = 1)
    {r0 l0 : Bus} {A0 : CMatrix Qubit Qubit}
    (hA0R : A0 * A0ᴴ = 1)
    (hCol : ∀ a c r, g (c, r) (a, r0) = if r = l0 then A0 c a else 0) :
    ∀ a c k, k ≠ r0 → g (c, l0) (a, k) = 0 := by
  intro a c k hk
  have hDiag := congrFun (congrFun hgU (c, l0)) (c, l0)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at hDiag
  rw [Fintype.sum_prod_type, Finset.sum_comm] at hDiag
  have hAtR0 : ∑ a' : Qubit, g (c, l0) (a', r0) * star (g (c, l0) (a', r0)) = 1 := by
    have h1 := congrFun (congrFun hA0R c) c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at h1
    simpa [hCol] using h1
  have hRe := congrArg Complex.re hDiag
  simp only [Complex.re_sum, Complex.one_re] at hRe
  have hSumNorm : ∑ k' : Bus, ∑ a' : Qubit, ‖g (c, l0) (a', k')‖ ^ 2 = 1 := by
    rw [← hRe]
    refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hR0Norm : ∑ a' : Qubit, ‖g (c, l0) (a', r0)‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re hAtR0
    simp only [Complex.re_sum, Complex.one_re] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hRest : ∑ k' ∈ Finset.univ.erase r0, ∑ a' : Qubit, ‖g (c, l0) (a', k')‖ ^ 2 = 0 := by
    have hSplit := Finset.add_sum_erase Finset.univ (fun k' => ∑ a' : Qubit, ‖g (c, l0) (a', k')‖ ^ 2)
      (Finset.mem_univ r0)
    linarith
  have hkZero : ∑ a' : Qubit, ‖g (c, l0) (a', k)‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hRest k
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hkZero a (Finset.mem_univ a)))

omit [Nonempty B] in
lemma localLiftA_mul_row_mono {g : SiteMat} (hgU : g * gᴴ = 1) (W : JointMat)
    {r0 l0 : Bus} {A0 : CMatrix Qubit Qubit}
    (hA0R : A0 * A0ᴴ = 1)
    (hCol : ∀ a c r, g (c, r) (a, r0) = if r = l0 then A0 c a else 0)
    (c d a b : Qubit) (q : Bus) :
    (localLiftA g * W) ((c, d), l0) ((a, b), q) =
      ∑ a' : Qubit, A0 c a' * W ((a', d), r0) ((a, b), q) := by
  rw [localLiftA_mul_apply, Finset.sum_eq_single r0]
  · refine Finset.sum_congr rfl fun a' _ => by rw [hCol a' c l0, if_pos rfl]
  · intro k _ hk
    apply Finset.sum_eq_zero; intro a' _
    rw [isMonomialCol_row_zero hgU hA0R hCol a' c k hk, zero_mul]
  · intro h0; exact (h0 (Finset.mem_univ r0)).elim

omit [Nonempty B] in
lemma localLiftA_mul_row_pair (g : SiteMat) (W : JointMat)
    {r0 r1 k0 k1 : Bus} {sA tA : Qubit} {z00 z10 z01 z11 : ℂ}
    (hk01 : k0 ≠ k1) (hr01 : r1 ≠ r0)
    (hCol0 : ∀ a c m, g (c, m) (a, r0) =
      uY sA c * (if m = k0 then z00 * star (uY tA a) else if m = k1 then z10 * star (uY (1 - tA) a) else 0))
    (hCol1 : ∀ a c m, g (c, m) (a, r1) =
      uY (1 - sA) c * (if m = k0 then z01 * star (uY tA a) else if m = k1 then z11 * star (uY (1 - tA) a) else 0))
    (hRow0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r1)
    (hRow1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r0 ∨ i' = r1) :
    (∀ c d a b q, (localLiftA g * W) ((c, d), k0) ((a, b), q) =
      uY sA c * z00 * (∑ a' : Qubit, star (uY tA a') * W ((a', d), r0) ((a, b), q)) +
      uY (1 - sA) c * z01 * (∑ a' : Qubit, star (uY tA a') * W ((a', d), r1) ((a, b), q))) ∧
    (∀ c d a b q, (localLiftA g * W) ((c, d), k1) ((a, b), q) =
      uY sA c * z10 * (∑ a' : Qubit, star (uY (1 - tA) a') * W ((a', d), r0) ((a, b), q)) +
      uY (1 - sA) c * z11 * (∑ a' : Qubit, star (uY (1 - tA) a') * W ((a', d), r1) ((a, b), q))) := by
  constructor
  · intro c d a b q
    rw [localLiftA_mul_apply]
    have hSub : ∑ k : Bus, ∑ a' : Qubit, g (c, k0) (a', k) * W ((a', d), k) ((a, b), q) =
        ∑ k ∈ ({r0, r1} : Finset Bus), ∑ a' : Qubit, g (c, k0) (a', k) * W ((a', d), k) ((a, b), q) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      apply Finset.sum_eq_zero; intro a' _
      have hz : g (c, k0) (a', k) = 0 := by
        by_contra hne; rcases hRow0 a' c k hne with rfl | rfl <;> [exact hk.1 rfl; exact hk.2 rfl]
      rw [hz, zero_mul]
    rw [hSub, Finset.sum_pair hr01.symm]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by rw [hCol0, if_pos rfl]; ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by rw [hCol1, if_pos rfl]; ring
  · intro c d a b q
    rw [localLiftA_mul_apply]
    have hSub : ∑ k : Bus, ∑ a' : Qubit, g (c, k1) (a', k) * W ((a', d), k) ((a, b), q) =
        ∑ k ∈ ({r0, r1} : Finset Bus), ∑ a' : Qubit, g (c, k1) (a', k) * W ((a', d), k) ((a, b), q) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      apply Finset.sum_eq_zero; intro a' _
      have hz : g (c, k1) (a', k) = 0 := by
        by_contra hne; rcases hRow1 a' c k hne with rfl | rfl <;> [exact hk.1 rfl; exact hk.2 rfl]
      rw [hz, zero_mul]
    rw [hSub, Finset.sum_pair hr01.symm]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by rw [hCol0, if_neg hk01.symm, if_pos rfl]; ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by rw [hCol1, if_neg hk01.symm, if_pos rfl]; ring

/-! #### Lemma L1: Nilpotent Rank-2 (`|uY t⟩⟨uY (1-t)| ⊗ M`, `M.det ≠ 0`) Obstructions -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Auxiliary: for `N := Xᴴ * (|uY t⟩⟨uY (1-t)| ⊗ₖ M) * X` (`X ∈ U(4)`, `M.det ≠ 0`),
`N * N = 0` and there exist `v0, v1` whose images `N *ᵥ v0, N *ᵥ v1` are linearly independent! -/
lemma nilp_rank2_core {t : Qubit} {M : CMatrix Qubit Qubit} (hMdet : M.det ≠ 0)
    {X : CMatrix Path Path} (_hXL : Xᴴ * X = 1) (hXR : X * Xᴴ = 1) :
    let N : CMatrix Path Path := Xᴴ * (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) * X
    N * N = 0 ∧
    ∃ v0 v1 : Path → ℂ, ∀ c0 c1 : ℂ,
      c0 • N.mulVec v0 + c1 • N.mulVec v1 = 0 → c0 = 0 ∧ c1 = 0 := by
  intro N
  have huY_orth : ∀ s1 s2 : Qubit, ∑ a : Qubit, star (uY s1 a) * uY s2 a = if s1 = s2 then 1 else 0 := by
    have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    intro s1 s2; fin_cases s1 <;> fin_cases s2 <;>
      (simp [uY, Fin.sum_univ_two]; try (ring_nf; rw [inv_pow, hsq]; norm_num))
  have ht_ne : t ≠ 1 - t := by rcases qubit_cases t with rfl | rfl <;> decide
  have hE_sq : Matrix.vecMulVec (uY t) (star (uY (1 - t))) * Matrix.vecMulVec (uY t) (star (uY (1 - t))) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
    have hFac : ∑ k : Qubit, uY t i * star (uY (1 - t) k) * (uY t k * star (uY (1 - t) j)) =
        (uY t i * star (uY (1 - t) j)) * (∑ k : Qubit, star (uY (1 - t) k) * uY t k) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hFac, huY_orth (1 - t) t, if_neg ht_ne.symm, mul_zero]
  constructor
  · calc N * N
        = Xᴴ * (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) * (X * Xᴴ) *
            (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) * X := by
          simp only [N, Matrix.mul_assoc]
      _ = Xᴴ * ((Matrix.vecMulVec (uY t) (star (uY (1 - t))) * Matrix.vecMulVec (uY t) (star (uY (1 - t)))) ⊗ₖ
            (M * M)) * X := by
          rw [hXR, Matrix.mul_one]
          have hAssoc : Xᴴ * (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) *
              (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) * X =
            Xᴴ * ((Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) *
              (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M)) * X := by simp only [Matrix.mul_assoc]
          rw [hAssoc, ← Matrix.mul_kronecker_mul]
      _ = 0 := by rw [hE_sq, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  · let w0 : Path → ℂ := fun p => uY (1 - t) p.1 * (if p.2 = 0 then 1 else 0)
    let w1 : Path → ℂ := fun p => uY (1 - t) p.1 * (if p.2 = 1 then 1 else 0)
    refine ⟨Xᴴ.mulVec w0, Xᴴ.mulVec w1, fun c0 c1 hLin => ?_⟩
    have hX_lin : X.mulVec (c0 • N.mulVec (Xᴴ.mulVec w0) + c1 • N.mulVec (Xᴴ.mulVec w1)) = 0 := by
      rw [hLin, Matrix.mulVec_zero]
    have hAction : ∀ w : Path → ℂ, X.mulVec (N.mulVec (Xᴴ.mulVec w)) =
        (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M).mulVec w := fun w => by
      have hSimp : X * (Xᴴ * (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) * X * Xᴴ) =
          Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M := by
        calc X * (Xᴴ * (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) * X * Xᴴ)
            = (X * Xᴴ) * (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) * (X * Xᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M := by rw [hXR, Matrix.one_mul, Matrix.mul_one]
      calc X.mulVec (N.mulVec (Xᴴ.mulVec w))
          = (X * (Xᴴ * (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) * X * Xᴴ)).mulVec w := by
            simp only [N, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M).mulVec w := by rw [hSimp]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAction, hAction] at hX_lin
    have hEval : ∀ (j : Qubit) (a b : Qubit),
        ((Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M).mulVec
          (fun p => uY (1 - t) p.1 * (if p.2 = j then 1 else 0))) (a, b) =
        uY t a * M b j := by
      intro j a b
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, Fintype.sum_prod_type]
      have hSum : ∑ x : Qubit, ∑ y : Qubit,
          uY t a * star (uY (1 - t) x) * M b y * (uY (1 - t) x * (if y = j then 1 else 0)) =
          uY t a * (∑ x : Qubit, star (uY (1 - t) x) * uY (1 - t) x) * M b j := by
        rcases qubit_cases j with rfl | rfl <;> (simp only [Fin.sum_univ_two, ite_true, ite_false,
          show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide]; ring)
      rw [hSum, huY_orth (1 - t) (1 - t), if_pos rfl, mul_one]
    have hMvec : M.mulVec ![c0, c1] = 0 := by
      have hu0 : uY t 0 ≠ 0 := by
        have h : uY t 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rcases qubit_cases t with rfl | rfl <;> simp [uY, one_div]
        rw [h]; exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
      ext b
      have hAt := congrFun hX_lin (0, b)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w0, w1, hEval] at hAt
      have hFac : uY t 0 * (M.mulVec ![c0, c1] b) = 0 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination hAt
      exact (mul_eq_zero.mp hFac).resolve_left hu0
    have hZeroVec : ![c0, c1] = 0 := by
      by_contra hne
      exact hMdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨![c0, c1], hne, hMvec⟩)
    exact ⟨congrFun hZeroVec 0, congrFun hZeroVec 1⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Lemma L1(1):** Nilpotent rank-2 `N` cannot equal `Rᴴ * A * R` for a `2×4` coisometry `R`. -/
lemma nilp_rank2_ne_coisom_conj {t : Qubit} {M : CMatrix Qubit Qubit} (hMdet : M.det ≠ 0)
    {X : CMatrix Path Path} (hXL : Xᴴ * X = 1) (hXR : X * Xᴴ = 1)
    {R : CMatrix Qubit Path} (hRR : R * Rᴴ = 1) (A : CMatrix Qubit Qubit) :
    Xᴴ * (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) * X ≠ Rᴴ * A * R := by
  intro hEq
  obtain ⟨hNsq, v0, v1, hInd⟩ := nilp_rank2_core hMdet hXL hXR
  set N := Xᴴ * (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) * X
  have hAsq : A * A = 0 := by
    calc A * A = (R * Rᴴ) * A * (R * Rᴴ) * A * (R * Rᴴ) := by rw [hRR]; simp only [Matrix.one_mul, Matrix.mul_one]
      _ = R * ((Rᴴ * A * R) * (Rᴴ * A * R)) * Rᴴ := by simp only [Matrix.mul_assoc]
      _ = R * (N * N) * Rᴴ := by rw [hEq]
      _ = 0 := by rw [hNsq, Matrix.mul_zero, Matrix.zero_mul]
  have hAdet : A.det = 0 := by
    by_contra hne
    have hA0 : A = 0 := by
      calc A = (A⁻¹ * A) * A := by rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hne), Matrix.one_mul]
        _ = A⁻¹ * (A * A) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hAsq, Matrix.mul_zero]
    rw [hA0, Matrix.det_zero ⟨0⟩] at hne; exact hne rfl
  have hATdet : Aᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hAdet
  obtain ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hATdet
  have hu_ann : ∀ w : Qubit → ℂ, u ⬝ᵥ A.mulVec w = 0 := by
    intro w
    have h1 : (Aᵀ.mulVec u) ⬝ᵥ w = 0 := by rw [hu_ker, zero_dotProduct]
    rw [← h1]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_two]; ring
  let w0 : Qubit → ℂ := A.mulVec (R.mulVec v0)
  let w1 : Qubit → ℂ := A.mulVec (R.mulVec v1)
  have hN0 : N.mulVec v0 = Rᴴ.mulVec w0 := by
    rw [hEq]; simp only [w0, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hN1 : N.mulVec v1 = Rᴴ.mulVec w1 := by
    rw [hEq]; simp only [w1, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hW_ind : ∀ c0 c1 : ℂ, c0 • w0 + c1 • w1 = 0 → c0 = 0 ∧ c1 = 0 := by
    intro c0 c1 hW0
    apply hInd c0 c1
    rw [hN0, hN1]
    have hEqL : c0 • Rᴴ.mulVec w0 + c1 • Rᴴ.mulVec w1 = Rᴴ.mulVec (c0 • w0 + c1 • w1) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [hEqL, hW0, Matrix.mulVec_zero]
  let Wmat : CMatrix Qubit Qubit := Matrix.of fun i j => if j = 0 then w0 i else w1 i
  have hWdet : Wmat.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hc_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hLin : c 0 • w0 + c 1 • w1 = 0 := by
      ext i
      have hi := congrFun hc_ker i
      simp only [Matrix.mulVec, dotProduct, Wmat, Matrix.of_apply, Fin.sum_univ_two, ite_true,
        show (1 : Qubit) ≠ 0 by decide, ite_false, Pi.zero_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination hi
    have ⟨h0, h1⟩ := hW_ind (c 0) (c 1) hLin
    apply hc_ne; ext i; rcases qubit_cases i with rfl | rfl <;> assumption
  have hWT_u : Wmatᵀ.mulVec u = 0 := by
    ext j; rcases qubit_cases j with rfl | rfl
    · have h0 : u ⬝ᵥ w0 = 0 := hu_ann (R.mulVec v0)
      simpa [Matrix.mulVec, dotProduct, Wmat, Matrix.transpose_apply, Fin.sum_univ_two, mul_comm] using h0
    · have h1 : u ⬝ᵥ w1 = 0 := hu_ann (R.mulVec v1)
      simpa [Matrix.mulVec, dotProduct, Wmat, Matrix.transpose_apply, Fin.sum_univ_two, mul_comm] using h1
  have hWTdet : Wmatᵀ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu_ne, hWT_u⟩
  rw [Matrix.det_transpose] at hWTdet
  exact hWdet hWTdet

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Lemma L1(3):** Nilpotent rank-2 `N` cannot equal `c • H` for any Hermitian `H` (`Hᴴ = H`). -/
lemma nilp_rank2_ne_scalar_herm {t : Qubit} {M : CMatrix Qubit Qubit} (hMdet : M.det ≠ 0)
    {X : CMatrix Path Path} (hXL : Xᴴ * X = 1) (hXR : X * Xᴴ = 1)
    {H : CMatrix Path Path} (hH : Hᴴ = H) (c : ℂ) :
    Xᴴ * (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) * X ≠ c • H := by
  intro hEq
  obtain ⟨hNsq, v0, v1, hInd⟩ := nilp_rank2_core hMdet hXL hXR
  set N := Xᴴ * (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) * X
  have hN_ne : N ≠ 0 := by
    intro h0
    have h1 := (hInd 1 0 (by rw [h0]; simp)).1
    exact one_ne_zero h1
  by_cases hc : c = 0
  · rw [hc, zero_smul] at hEq; exact hN_ne hEq
  · have hHsq : H * H = 0 := by
      have h1 : (c * c) • (H * H) = 0 := by
        calc (c * c) • (H * H) = (c • H) * (c • H) := by simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = N * N := by rw [hEq]
          _ = 0 := hNsq
      exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero hc hc)
    have hNNH : N * Nᴴ = 0 := by
      rw [hEq, Matrix.conjTranspose_smul, hH, Matrix.smul_mul, Matrix.mul_smul, hHsq, smul_zero, smul_zero]
    apply hN_ne
    ext p q
    have hDiag := congrFun (congrFun hNNH p) p
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at hDiag
    have hSum : ∑ r : Path, ‖N p r‖ ^ 2 = 0 := by
      have hRe := congrArg Complex.re hDiag
      simp only [Complex.re_sum, Complex.zero_re] at hRe
      rw [← hRe]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hSum q (Finset.mem_univ q)))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Lemma L1(rank-1):** Nilpotent rank-2 `N` cannot equal any rank-1 matrix `u ⊗ vᵀ`. -/
lemma nilp_rank2_ne_rank1 {t : Qubit} {M : CMatrix Qubit Qubit} (hMdet : M.det ≠ 0)
    {X : CMatrix Path Path} (hXL : Xᴴ * X = 1) (hXR : X * Xᴴ = 1)
    (u v : Path → ℂ) :
    Xᴴ * (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) * X ≠ Matrix.vecMulVec u v := by
  intro hEq
  obtain ⟨_, v0, v1, hInd⟩ := nilp_rank2_core hMdet hXL hXR
  set N := Xᴴ * (Matrix.vecMulVec (uY t) (star (uY (1 - t))) ⊗ₖ M) * X
  have hAct : ∀ w : Path → ℂ, N.mulVec w = (v ⬝ᵥ w) • u := fun w => by
    ext p
    rw [hEq]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => by ring
  by_cases h0 : v ⬝ᵥ v0 = 0
  · have h1 := (hInd 1 0 (by rw [hAct v0, h0]; simp)).1
    exact one_ne_zero h1
  · have hLin : (v ⬝ᵥ v1) • N.mulVec v0 + (-(v ⬝ᵥ v0)) • N.mulVec v1 = 0 := by
      rw [hAct v0, hAct v1, smul_smul, smul_smul, ← add_smul]
      have : (v ⬝ᵥ v1) * (v ⬝ᵥ v0) + -(v ⬝ᵥ v0) * (v ⬝ᵥ v1) = 0 := by ring
      rw [this, zero_smul]
    have h2 := (hInd (v ⬝ᵥ v1) (-(v ⬝ᵥ v0)) hLin).2
    exact h0 (neg_eq_zero.mp h2)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma swapPathMatrix_mul_eq (A C : CMatrix Path Path) :
    swapPathMatrix (A * C) = swapPathMatrix A * swapPathMatrix C := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [swapPathMatrix, Matrix.submatrix_apply, Matrix.mul_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk]
  exact (Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
    (fun p : Path => A (b1, a1) p * C p (b2, a2))).symm

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma swapPathMatrix_conjTranspose_eq (A : CMatrix Path Path) :
    swapPathMatrix Aᴴ = (swapPathMatrix A)ᴴ := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩; rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma swapPathMatrix_one_eq :
    swapPathMatrix (1 : CMatrix Path Path) = 1 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.one_apply, Prod.mk.injEq, and_comm]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma swapPathMatrix_kronecker_eq (A C : CMatrix Qubit Qubit) :
    swapPathMatrix (A ⊗ₖ C) = C ⊗ₖ A := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [swapPathMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]

lemma reducedB_posDef
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) :
    (reducedB ctx.ω.matrix).PosDef := by
  have hH : (reducedB ctx.ω.matrix).IsHermitian := by
    ext i j
    have hH0 := congrFun (congrFun ctx.ω.positive.1.eq (0, i)) (0, j)
    have hH1 := congrFun (congrFun ctx.ω.positive.1.eq (1, i)) (1, j)
    simp only [Matrix.conjTranspose_apply, reducedB, Fin.sum_univ_two, star_add]
    simpa [Matrix.conjTranspose_apply] using congrArg₂ (· + ·) hH0 hH1
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun {v} hv => ?_⟩
  have hR := reducedB_quad_pos data v hv
  have hIm : 0 = (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v).im := by
    have hSelf : star (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v) =
        star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v := by
      have h00 : star (reducedB ctx.ω.matrix 0 0) = reducedB ctx.ω.matrix 0 0 :=
        congrFun (congrFun hH.eq 0) 0
      have h11 : star (reducedB ctx.ω.matrix 1 1) = reducedB ctx.ω.matrix 1 1 :=
        congrFun (congrFun hH.eq 1) 1
      have h01 : star (reducedB ctx.ω.matrix 1 0) = reducedB ctx.ω.matrix 0 1 :=
        congrFun (congrFun hH.eq 0) 1
      have h10 : star (reducedB ctx.ω.matrix 0 1) = reducedB ctx.ω.matrix 1 0 :=
        congrFun (congrFun hH.eq 1) 0
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul',
        star_star, h00, h11, h01, h10]
      ring
    have hI := congrArg Complex.im hSelf
    simp only [Complex.star_def, Complex.conj_im] at hI; linarith
  have hEq : star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v =
      ∑ b1 : Qubit, ∑ b2 : Qubit, star (v b1) * reducedB ctx.ω.matrix b1 b2 * v b2 := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
  rw [Complex.pos_iff]
  exact ⟨by rw [hEq]; exact hR, hIm⟩

/-- **Complete `ColSole` Step Under `localLiftA g` (`colSole_stepA`):**
Under `AutoStateRankGe3 W` and `W, localLiftA g ∈ ctx.G`, EVERY `ColSole` column `m` of `W`
transitions to `ColSole (localLiftA g * W) m ∨ ColRayA2 (localLiftA g * W) m`! -/
theorem colSole_stepA
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m : Bus} (hS : ColSole W m) :
    ColSole (localLiftA g * W) m ∨ ColRayA2 (localLiftA g * W) m := by
  obtain ⟨r0, hCol0, hRow0⟩ := hS
  have hgUnit := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have hgUnitR : g * gᴴ = 1 := hgUnit.1
  have hWUnit := ctx.hG_unit W hW
  have hXUnit := colSole_unitary hWUnit.1 hWUnit.2 hCol0 hRow0
  rcases r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA g hg r0 with hMono | hPair
  · -- Case 1: `MonoA` on `r0` → `ColSole`!
    obtain ⟨l0, A0, hA0L, hA0R, hColG⟩ := hMono
    left
    refine ⟨l0, ?_, ?_⟩
    · intro r hr
      ext ⟨c, d⟩ ⟨a, b⟩
      change (localLiftA g * W) ((c, d), r) ((a, b), m) = 0
      rw [localLiftA_mul_apply, Finset.sum_eq_single r0]
      · apply Finset.sum_eq_zero; intro a' _
        rw [hColG a' c r, if_neg hr, zero_mul]
      · intro k _ hk
        apply Finset.sum_eq_zero; intro a' _
        have hz := congrFun (congrFun (hCol0 k hk) (a', d)) (a, b)
        change W ((a', d), k) ((a, b), m) = 0 at hz
        rw [hz, mul_zero]
      · intro h0; exact (h0 (Finset.mem_univ r0)).elim
    · intro q hq
      ext ⟨c, d⟩ ⟨a, b⟩
      change (localLiftA g * W) ((c, d), l0) ((a, b), q) = 0
      rw [localLiftA_mul_row_mono hgUnitR W hA0R hColG]
      apply Finset.sum_eq_zero; intro a' _
      have hz := congrFun (congrFun (hRow0 q hq) (a', d)) (a, b)
      change W ((a', d), r0) ((a, b), q) = 0 at hz
      rw [hz, mul_zero]
  · -- Case 2: `PairA` on `{r0, r1} → {k0, k1}` → `ColRayA2`!
    obtain ⟨r1, k0, k1, sA, tA, z00, z10, z01, z11, hr10, hk01,
      hz00, hz10, hz01, hz11, hzOrth, hColG0, hColG1, hRowG0, hRowG1⟩ := hPair
    have hUnitNZ : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 0 := fun z hz h0 => by rw [h0, norm_zero] at hz; norm_num at hz
    have hUnitMul : ∀ z : ℂ, ‖z‖ = 1 → star z * z = 1 := fun z hz => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
    have hZRatio : star z01 * z11 = -(star z00 * z10) := by
      have h1 : z01 * star z00 + z11 * star z10 = 0 := by
        have := congrArg star hzOrth
        simp only [star_add, star_mul', star_star, star_zero] at this
        linear_combination this
      have h2 := congrArg (fun w => star z01 * z10 * w) h1
      simp only [mul_zero] at h2
      -- Use `star z01 * z01 = 1` and `z10 * star z10 = 1`
      have h01m := hUnitMul z01 hz01
      have h10m : z10 * star z10 = 1 := by rw [mul_comm]; exact hUnitMul z10 hz10
      have hExpand : star z01 * z10 * (z01 * star z00 + z11 * star z10) =
          (star z01 * z01) * (star z00 * z10) + (z10 * star z10) * (star z01 * z11) := by ring
      rw [hExpand, h01m, h10m, one_mul, one_mul] at h2
      linear_combination h2
    -- Pick a column `m1` hitting row `r1` (`m1 ≠ m` since `S(W, m) = {r0}` and `r1 ≠ r0`)
    have hExM1 : ∃ m1 : Bus, mediatorBlock W r1 m1 ≠ 0 := by
      by_contra hAll; push_neg at hAll
      have h1 := congrFun (congrFun hWUnit.2 ((0, 0), r1)) ((0, 0), r1)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at h1
      rw [Fintype.sum_prod_type, Finset.sum_comm] at h1
      have hZ : ∑ c : Bus, ∑ q : Path, W ((0, 0), r1) (q, c) * star (W ((0, 0), r1) (q, c)) = 0 := by
        apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro q _
        have hz := congrFun (congrFun (hAll c) (0, 0)) q
        change W ((0, 0), r1) (q, c) = 0 at hz
        rw [hz, zero_mul]
      rw [hZ] at h1; exact zero_ne_one h1
    obtain ⟨m1, hm1_nz⟩ := hExM1
    have hm1_ne : m1 ≠ m := by
      intro hEq; subst hEq; exact hm1_nz (hCol0 r1 hr10)
    -- Compute `ctx.hAnn (localLiftA g * W)ᴴ (matUnit k0 k1) = 0`!
    set W' : JointMat := localLiftA g * W
    have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
    have hW'adj : W'ᴴ ∈ ctx.G := ctx.hG_adj _ hW'mem
    have hAnnAdj := (ctx.hAnn W'ᴴ hW'adj (matUnit k0 k1) (data.hB1 k0 k1 hk01)).1
    rw [partialTraceRight_mul_matUnit] at hAnnAdj
    have hBlkH : ∀ c r : Bus, mediatorBlock W'ᴴ c r = (mediatorBlock W' r c)ᴴ := fun c r => by
      ext p1 p2; rfl
    simp_rw [hBlkH, Matrix.conjTranspose_conjTranspose] at hAnnAdj
    obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk01 hr10 hColG0 hColG1 hRowG0 hRowG1
    -- For ANY column `q ≠ m`, `W_{r0, q} = 0`, so `(g W)_{k0, q}` and `(g W)_{k1, q}` come ONLY from `r1`!
    -- And for `q = m`, `W_{r1, m} = 0`, so `(g W)_{k0, m}` and `(g W)_{k1, m}` come ONLY from `r0`!
    let Mhalf : CMatrix Qubit Qubit := ((2 : ℂ)⁻¹) • reducedB ctx.ω.matrix
    have hPosRedB : (reducedB ctx.ω.matrix).PosDef := reducedB_posDef data
    have hMhalf_det : Mhalf.det ≠ 0 := by
      have hRedDet : (reducedB ctx.ω.matrix).det ≠ 0 := by
        intro h0
        obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        have hP := (Matrix.posDef_iff_dotProduct_mulVec.mp hPosRedB).2 hv_ne
        rw [hv_ker, dotProduct_zero] at hP; exact lt_irrefl 0 hP
      rw [Matrix.det_smul, Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (by norm_num))) hRedDet
    let N0 : CMatrix Path Path := Matrix.vecMulVec (uY tA) (star (uY (1 - tA))) ⊗ₖ Mhalf
    have hTermM : (mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 m =
        (star z00 * z10) • ((mediatorBlock W r0 m)ᴴ * N0 * mediatorBlock W r0 m) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        mediatorBlock, N0, Mhalf, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Fintype.sum_prod_type]
      have hW'0 : ∀ c d x y, W' ((c, d), k0) ((x, y), m) =
          uY sA c * z00 * (∑ a' : Qubit, star (uY tA a') * W ((a', d), r0) ((x, y), m)) := by
        intro c d x y; dsimp only [W']; rw [hK0]
        have hz : ∀ a' : Qubit, W ((a', d), r1) ((x, y), m) = 0 := fun a' =>
          congrFun (congrFun (hCol0 r1 hr10) (a', d)) (x, y)
        simp [hz]
      have hW'1 : ∀ c d x y, W' ((c, d), k1) ((x, y), m) =
          uY sA c * z10 * (∑ a' : Qubit, star (uY (1 - tA) a') * W ((a', d), r0) ((x, y), m)) := by
        intro c d x y; dsimp only [W']; rw [hK1]
        have hz : ∀ a' : Qubit, W ((a', d), r1) ((x, y), m) = 0 := fun a' =>
          congrFun (congrFun (hCol0 r1 hr10) (a', d)) (x, y)
        simp [hz]
      simp_rw [hW'0, hW'1, star_mul']
      have hDiag := data.hDiagA sA
      -- Collapse c1, c2 sums using data.hDiagA sA!
      have hCollapse :
          ∑ x : Qubit, ∑ y : Qubit,
            (∑ c1 : Qubit, ∑ d1 : Qubit,
              star (uY sA c1) * star z00 * star (∑ a' : Qubit, star (uY tA a') * W ((a', d1), r0) ((a1, b1), m)) *
                ctx.ω.matrix (c1, d1) (x, y)) *
              (uY sA x * z10 * ∑ a' : Qubit, star (uY (1 - tA) a') * W ((a', y), r0) ((a2, b2), m)) =
          star z00 * z10 * ∑ d1 : Qubit, ∑ d2 : Qubit,
            star (∑ a' : Qubit, star (uY tA a') * W ((a', d1), r0) ((a1, b1), m)) *
              (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY sA c1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY sA c2) *
              (∑ a' : Qubit, star (uY (1 - tA) a') * W ((a', d2), r0) ((a2, b2), m)) := by
        simp only [Fin.sum_univ_two]; ring
      rw [hCollapse]
      simp_rw [hDiag]
      simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    have hTermOther : ∀ q : Bus, q ≠ m →
        (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 q =
        (star z01 * z11) • ((mediatorBlock W r1 q)ᴴ * N0 * mediatorBlock W r1 q) := by
      intro q hqm
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        mediatorBlock, N0, Mhalf, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Fintype.sum_prod_type]
      have hW'0 : ∀ c d x y, W' ((c, d), k0) ((x, y), q) =
          uY (1 - sA) c * z01 * (∑ a' : Qubit, star (uY tA a') * W ((a', d), r1) ((x, y), q)) := by
        intro c d x y; dsimp only [W']; rw [hK0]
        have hz : ∀ a' : Qubit, W ((a', d), r0) ((x, y), q) = 0 := fun a' =>
          congrFun (congrFun (hRow0 q hqm) (a', d)) (x, y)
        simp [hz]
      have hW'1 : ∀ c d x y, W' ((c, d), k1) ((x, y), q) =
          uY (1 - sA) c * z11 * (∑ a' : Qubit, star (uY (1 - tA) a') * W ((a', d), r1) ((x, y), q)) := by
        intro c d x y; dsimp only [W']; rw [hK1]
        have hz : ∀ a' : Qubit, W ((a', d), r0) ((x, y), q) = 0 := fun a' =>
          congrFun (congrFun (hRow0 q hqm) (a', d)) (x, y)
        simp [hz]
      simp_rw [hW'0, hW'1, star_mul']
      have hDiag := data.hDiagA (1 - sA)
      have hCollapse :
          ∑ x : Qubit, ∑ y : Qubit,
            (∑ c1 : Qubit, ∑ d1 : Qubit,
              star (uY (1 - sA) c1) * star z01 * star (∑ a' : Qubit, star (uY tA a') * W ((a', d1), r1) ((a1, b1), q)) *
                ctx.ω.matrix (c1, d1) (x, y)) *
              (uY (1 - sA) x * z11 * ∑ a' : Qubit, star (uY (1 - tA) a') * W ((a', y), r1) ((a2, b2), q)) =
          star z01 * z11 * ∑ d1 : Qubit, ∑ d2 : Qubit,
            star (∑ a' : Qubit, star (uY tA a') * W ((a', d1), r1) ((a1, b1), q)) *
              (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - sA) c1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY (1 - sA) c2) *
              (∑ a' : Qubit, star (uY (1 - tA) a') * W ((a', d2), r1) ((a2, b2), q)) := by
        simp only [Fin.sum_univ_two]; ring
      rw [hCollapse]
      simp_rw [hDiag]
      simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    -- Extract the master identity `Xᴴ * N0 * X = ∑_{q ≠ m} W_{r1, q}ᴴ * N0 * W_{r1, q}`!
    have hMaster : (mediatorBlock W r0 m)ᴴ * N0 * mediatorBlock W r0 m =
        ∑ q ∈ Finset.univ.erase m, (mediatorBlock W r1 q)ᴴ * N0 * mediatorBlock W r1 q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hTermM] at hAnnAdj
      have hRest : ∑ q ∈ Finset.univ.erase m, (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 q =
          -(star z00 * z10) • ∑ q ∈ Finset.univ.erase m, (mediatorBlock W r1 q)ᴴ * N0 * mediatorBlock W r1 q := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [hTermOther q (Finset.mem_erase.mp hq).1, hZRatio]
      rw [hRest, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hAnnAdj
      have hNZ : star z00 * z10 ≠ 0 := mul_ne_zero (star_ne_zero.mpr (hUnitNZ _ hz00)) (hUnitNZ _ hz10)
      exact sub_eq_zero.mp ((smul_eq_zero.mp hAnnAdj).resolve_left hNZ)
    -- Helper kills for any row `r1` of `RayA2`, `RayB2`, or `RowRayAB4` type!
    have hKillRowA2 : ∀ (m1' : Bus) (UA' V : CMatrix Qubit Qubit) (R : CMatrix Qubit Path) (sgn : ℂ),
        m1' ≠ m1 → UA'ᴴ * UA' = 1 → UA' * UA'ᴴ = 1 → Vᴴ * V = 1 → (sgn = 1 ∨ sgn = -1) →
        (∀ c : Bus, c ≠ m1 → c ≠ m1' → mediatorBlock W r1 c = 0) →
        (∀ a b c d, W ((c, d), r1) ((a, b), m1) = UA' c 0 * R d (a, b)) →
        (∀ a b c d, W ((c, d), r1) ((a, b), m1') = sgn * (UA' c 1 * (V * R) d (a, b))) →
        False := by
      intro m1' UA' V R sgn hm1' hUA'L hUA'R hVL hsgn hSupp1 hM1e hM1'e
      have hm1'_ne_m : m1' ≠ m := by
        intro hEq
        have h0 : mediatorBlock W r1 m1' = 0 := by rw [hEq]; exact hCol0 r1 hr10
        have hCol1 : ∃ c : Qubit, UA' c 1 ≠ 0 := by
          by_contra hAll; push_neg at hAll
          have h1 := congrFun (congrFun hUA'L 1) 1
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h1
        obtain ⟨c, hc⟩ := hCol1
        have hAll0 : ∀ a b d, (V * R) d (a, b) = 0 := fun a b d => by
          have hz := congrFun (congrFun h0 (c, d)) (a, b)
          change W ((c, d), r1) ((a, b), m1') = 0 at hz
          rw [hM1'e] at hz
          have hSgnNZ : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hSgnNZ)).resolve_left hc
        have hVR0 : V * R = 0 := by ext d ⟨a, b⟩; exact hAll0 a b d
        have hR0 : R = 0 := by
          calc R = (Vᴴ * V) * R := by rw [hVL, Matrix.one_mul]
            _ = Vᴴ * (V * R) := by rw [Matrix.mul_assoc]
            _ = 0 := by rw [hVR0, Matrix.mul_zero]
        have hW0 : mediatorBlock W r1 m1 = 0 := by
          ext ⟨c', d'⟩ ⟨a', b'⟩; change W ((c', d'), r1) ((a', b'), m1) = 0
          rw [hM1e, hR0, Matrix.zero_apply, mul_zero]
        exact hm1_nz hW0
      let α0 : ℂ := (∑ c : Qubit, star (UA' c 0) * uY tA c) * (∑ c : Qubit, star (uY (1 - tA) c) * UA' c 0)
      have hα1 : (∑ c : Qubit, star (UA' c 1) * uY tA c) * (∑ c : Qubit, star (uY (1 - tA) c) * UA' c 1) = -α0 := by
        have hComp : ∀ c1 c2 : Qubit,
            UA' c1 0 * star (UA' c2 0) + UA' c1 1 * star (UA' c2 1) = if c1 = c2 then 1 else 0 := by
          intro c1 c2
          have h := congrFun (congrFun hUA'R c1) c2
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two] using h
        have hSum : α0 + (∑ c : Qubit, star (UA' c 1) * uY tA c) * (∑ c : Qubit, star (uY (1 - tA) c) * UA' c 1) = 0 := by
          have hExp : α0 + (∑ c : Qubit, star (UA' c 1) * uY tA c) * (∑ c : Qubit, star (uY (1 - tA) c) * UA' c 1) =
              ∑ c1 : Qubit, ∑ c2 : Qubit,
                star (uY (1 - tA) c1) * (UA' c1 0 * star (UA' c2 0) + UA' c1 1 * star (UA' c2 1)) * uY tA c2 := by
            simp only [α0, Fin.sum_univ_two]; ring
          rw [hExp]; simp_rw [hComp]
          have hOrth : ∑ c : Qubit, star (uY (1 - tA) c) * uY tA c = 0 := by
            have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
            rcases qubit_cases tA with rfl | rfl <;>
              (simp [uY, Fin.sum_univ_two]; ring_nf; rw [inv_pow, hsq]; norm_num)
          have hCol : ∑ c1 : Qubit, ∑ c2 : Qubit,
              star (uY (1 - tA) c1) * (if c1 = c2 then 1 else 0) * uY tA c2 =
              ∑ c : Qubit, star (uY (1 - tA) c) * uY tA c := by
            refine Finset.sum_congr rfl fun c1 _ => by simp
          rw [hCol, hOrth]
        linear_combination hSum
      let H : CMatrix Path Path := Rᴴ * (Mhalf - Vᴴ * Mhalf * V) * R
      have hMhalf_H : Mhalfᴴ = Mhalf := by
        ext i j
        have hH0 := congrFun (congrFun ctx.ω.positive.1.eq (0, i)) (0, j)
        have hH1 := congrFun (congrFun ctx.ω.positive.1.eq (1, i)) (1, j)
        simp only [Mhalf, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
          star_mul', reducedB, Fin.sum_univ_two, star_add]
        have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
        rw [h2]; congr 1
        simpa [Matrix.conjTranspose_apply] using congrArg₂ (· + ·) hH0 hH1
      have hH_herm : Hᴴ = H := by
        simp only [H, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
          hMhalf_H, Matrix.mul_assoc]
      have hRHS_eq : ∑ q ∈ Finset.univ.erase m, (mediatorBlock W r1 q)ᴴ * N0 * mediatorBlock W r1 q = α0 • H := by
        have hSub : ∑ q ∈ Finset.univ.erase m, (mediatorBlock W r1 q)ᴴ * N0 * mediatorBlock W r1 q =
            ∑ q ∈ ({m1, m1'} : Finset Bus), (mediatorBlock W r1 q)ᴴ * N0 * mediatorBlock W r1 q := by
          refine (Finset.sum_subset ?_ fun q _ hq => ?_).symm
          · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl <;> exact Finset.mem_erase.mpr ⟨by assumption, Finset.mem_univ _⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
            rw [hSupp1 q hq.1 hq.2, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
        rw [hSub, Finset.sum_pair hm1'.symm]
        have hSgnSq : star sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> simp
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
          Matrix.sub_apply, smul_eq_mul, mediatorBlock, N0, H, Matrix.kroneckerMap_apply,
          Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type]
        simp_rw [hM1e, hM1'e, star_mul']
        have hT0 :
            ∑ x : Qubit, ∑ y : Qubit,
              (∑ c1 : Qubit, ∑ d1 : Qubit, star (UA' c1 0) * star (R d1 (a1, b1)) *
                (uY tA c1 * star (uY (1 - tA) x) * Mhalf d1 y)) * (UA' x 0 * R y (a2, b2)) =
            α0 * ∑ d1 : Qubit, ∑ d2 : Qubit, star (R d1 (a1, b1)) * Mhalf d1 d2 * R d2 (a2, b2) := by
          simp only [α0, Fin.sum_univ_two]; ring
        have hT1 :
            ∑ x : Qubit, ∑ y : Qubit,
              (∑ c1 : Qubit, ∑ d1 : Qubit, star sgn * (star (UA' c1 1) * star ((V * R) d1 (a1, b1))) *
                (uY tA c1 * star (uY (1 - tA) x) * Mhalf d1 y)) * (sgn * (UA' x 1 * (V * R) y (a2, b2))) =
            (star sgn * sgn) *
              ((∑ c : Qubit, star (UA' c 1) * uY tA c) * (∑ c : Qubit, star (uY (1 - tA) c) * UA' c 1)) *
              ∑ d1 : Qubit, ∑ d2 : Qubit, star ((V * R) d1 (a1, b1)) * Mhalf d1 d2 * (V * R) d2 (a2, b2) := by
          simp only [Fin.sum_univ_two]; ring
        rw [hT0, hT1, hSgnSq, one_mul, hα1]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul']; ring
      rw [hRHS_eq] at hMaster
      exact nilp_rank2_ne_scalar_herm hMhalf_det hXUnit.1 hXUnit.2 hH_herm α0 hMaster
    have hKillRowB2 : ∀ (m1' : Bus) (UB' U : CMatrix Qubit Qubit) (L : CMatrix Qubit Path) (sgn : ℂ),
        m1' ≠ m1 → UB'ᴴ * UB' = 1 → L * Lᴴ = 1 → Uᴴ * U = 1 → (sgn = 1 ∨ sgn = -1) →
        (∀ c : Bus, c ≠ m1 → c ≠ m1' → mediatorBlock W r1 c = 0) →
        (∀ a b c d, W ((c, d), r1) ((a, b), m1) = UB' d 0 * L c (b, a)) →
        (∀ a b c d, W ((c, d), r1) ((a, b), m1') = sgn * (UB' d 1 * (U * L) c (b, a))) →
        False := by
      intro m1' UB' U L sgn hm1' hUB'L hLL hUL hsgn hSupp1 hM1e hM1'e
      let Lsw : CMatrix Qubit Path := Matrix.of fun c p => L c p.swap
      have hLswL : Lsw * Lswᴴ = 1 := by
        ext c1 c2
        have h1 := congrFun (congrFun hLL c1) c2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Lsw, Matrix.of_apply] at h1 ⊢
        have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => L c1 p * star (L c2 p))
        simpa using hSw.trans h1
      have hm1'_ne_m : m1' ≠ m := by
        intro hEq
        have h0 : mediatorBlock W r1 m1' = 0 := by rw [hEq]; exact hCol0 r1 hr10
        have hCol1 : ∃ d : Qubit, UB' d 1 ≠ 0 := by
          by_contra hAll; push_neg at hAll
          have h1 := congrFun (congrFun hUB'L 1) 1
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h1
        obtain ⟨d, hd⟩ := hCol1
        have hUL0 : U * L = 0 := by
          ext c ⟨b, a⟩
          have hz := congrFun (congrFun h0 (c, d)) (a, b)
          change W ((c, d), r1) ((a, b), m1') = 0 at hz
          rw [hM1'e] at hz
          have hSgnNZ : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hSgnNZ)).resolve_left hd
        have hL0 : L = 0 := by
          calc L = (Uᴴ * U) * L := by rw [hUL, Matrix.one_mul]
            _ = Uᴴ * (U * L) := by rw [Matrix.mul_assoc]
            _ = 0 := by rw [hUL0, Matrix.mul_zero]
        have h1 := congrFun (congrFun hLL 0) 0
        simp [hL0] at h1
      let c0 : ℂ := ∑ d1 : Qubit, ∑ d2 : Qubit, star (UB' d1 0) * Mhalf d1 d2 * UB' d2 0
      let c1 : ℂ := ∑ d1 : Qubit, ∑ d2 : Qubit, star (UB' d1 1) * Mhalf d1 d2 * UB' d2 1
      let E01 : CMatrix Qubit Qubit := Matrix.vecMulVec (uY tA) (star (uY (1 - tA)))
      let Amat : CMatrix Qubit Qubit := c0 • E01 + c1 • (Uᴴ * E01 * U)
      have hRHS_eq : ∑ q ∈ Finset.univ.erase m, (mediatorBlock W r1 q)ᴴ * N0 * mediatorBlock W r1 q =
          Lswᴴ * Amat * Lsw := by
        have hSub : ∑ q ∈ Finset.univ.erase m, (mediatorBlock W r1 q)ᴴ * N0 * mediatorBlock W r1 q =
            ∑ q ∈ ({m1, m1'} : Finset Bus), (mediatorBlock W r1 q)ᴴ * N0 * mediatorBlock W r1 q := by
          refine (Finset.sum_subset ?_ fun q _ hq => ?_).symm
          · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl <;> exact Finset.mem_erase.mpr ⟨by assumption, Finset.mem_univ _⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
            rw [hSupp1 q hq.1 hq.2, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
        rw [hSub, Finset.sum_pair hm1'.symm]
        have hSgnSq : star sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> simp
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
          smul_eq_mul, mediatorBlock, N0, Lsw, Amat, E01, Matrix.of_apply, Matrix.kroneckerMap_apply,
          Matrix.vecMulVec_apply, Pi.star_apply, Prod.swap_prod_mk, Fintype.sum_prod_type]
        simp_rw [hM1e, hM1'e, star_mul']
        have hT0 :
            ∑ x : Qubit, ∑ y : Qubit,
              (∑ c1' : Qubit, ∑ d1' : Qubit, star (UB' d1' 0) * star (L c1' (b1, a1)) *
                (uY tA c1' * star (uY (1 - tA) x) * Mhalf d1' y)) * (UB' y 0 * L x (b2, a2)) =
            c0 * ∑ c1' : Qubit, ∑ c2' : Qubit,
              star (L c1' (b1, a1)) * (uY tA c1' * star (uY (1 - tA) c2')) * L c2' (b2, a2) := by
          simp only [c0, Fin.sum_univ_two]; ring
        have hT1 :
            ∑ x : Qubit, ∑ y : Qubit,
              (∑ c1' : Qubit, ∑ d1' : Qubit, star sgn * (star (UB' d1' 1) * star ((U * L) c1' (b1, a1))) *
                (uY tA c1' * star (uY (1 - tA) x) * Mhalf d1' y)) * (sgn * (UB' y 1 * (U * L) x (b2, a2))) =
            (star sgn * sgn) * c1 * ∑ c1' : Qubit, ∑ c2' : Qubit,
              star ((U * L) c1' (b1, a1)) * (uY tA c1' * star (uY (1 - tA) c2')) * (U * L) c2' (b2, a2) := by
          simp only [c1, Fin.sum_univ_two]; ring
        rw [hT0, hT1, hSgnSq, one_mul]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul']; ring
      rw [hRHS_eq] at hMaster
      exact nilp_rank2_ne_coisom_conj hMhalf_det hXUnit.1 hXUnit.2 hLswL Amat hMaster
    have hKillRowAB4 : RowRayAB4 W r1 → False := by
      intro hRow1
      have hRowFac : ∃ (ψ : Path → ℂ) (F : Bus → Path → ℂ),
          ∀ q c d p, W ((c, d), r1) (p, q) = F q (c, d) * star (ψ p) := by
        rcases hRow1 with ⟨col, UA', UB', ζ, ψ, hInj, _, _, _, _, _, hSuppR, hEnt⟩ |
            ⟨col, UA', UB', ζ, ψ, hInj, _, _, _, _, _, hSuppR, hEnt⟩
        · refine ⟨ψ, fun q p => if h : ∃ ij : Path, col ij.1 ij.2 = q then
              ζ h.choose.1 h.choose.2 * UA' p.1 h.choose.1 * UB' h.choose.1 p.2 h.choose.2 else 0,
            fun q c d ⟨x, y⟩ => ?_⟩
          dsimp only
          by_cases h : ∃ ij : Path, col ij.1 ij.2 = q
          · rw [dif_pos h]; have hEq := h.choose_spec
            have hE := hEnt h.choose.1 h.choose.2 x y c d; rwa [hEq] at hE
          · rw [dif_neg h, zero_mul]
            exact congrFun (congrFun (hSuppR q fun i j hEq => h ⟨(i, j), hEq.symm⟩) (c, d)) (x, y)
        · refine ⟨fun p => ψ p.swap, fun q p => if h : ∃ ij : Path, col ij.1 ij.2 = q then
              ζ h.choose.1 h.choose.2 * UA' p.2 h.choose.1 * UB' h.choose.1 p.1 h.choose.2 else 0,
            fun q c d ⟨x, y⟩ => ?_⟩
          dsimp only
          by_cases h : ∃ ij : Path, col ij.1 ij.2 = q
          · rw [dif_pos h]; have hEq := h.choose_spec
            have hE2 : W ((c, d), r1) ((x, y), col h.choose.1 h.choose.2) =
                ζ h.choose.1 h.choose.2 * UA' d h.choose.1 * UB' h.choose.1 c h.choose.2 * star (ψ (x, y).swap) := by
              change swapWholeMatrix W ((d, c), r1) ((y, x), col h.choose.1 h.choose.2) = _
              simpa [Prod.swap_prod_mk] using hEnt h.choose.1 h.choose.2 y x d c
            rwa [hEq] at hE2
          · rw [dif_neg h, zero_mul]
            have hz := mediatorBlock_swapWholeMatrix_zero (hSuppR q fun i j hEq => h ⟨(i, j), hEq.symm⟩)
            rw [swapWholeMatrix_involutive] at hz; exact congrFun (congrFun hz (c, d)) (x, y)
      obtain ⟨ψ, F, hF⟩ := hRowFac
      let coeff : ℂ := ∑ q ∈ Finset.univ.erase m,
        ∑ p1 : Path, ∑ p2 : Path, star (F q p1) * N0 p1 p2 * F q p2
      have hRHS_eq : ∑ q ∈ Finset.univ.erase m, (mediatorBlock W r1 q)ᴴ * N0 * mediatorBlock W r1 q =
          Matrix.vecMulVec (fun p => coeff * ψ p) (fun p => star (ψ p)) := by
        ext p1 p2
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.vecMulVec_apply, mediatorBlock, coeff]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hF' : ∀ u v, W (u, r1) (v, q) = F q u * star (ψ v) := fun ⟨c, d⟩ v => hF q c d v
        simp_rw [hF', star_mul', star_star]; simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      rw [hRHS_eq] at hMaster
      exact nilp_rank2_ne_rank1 hMhalf_det hXUnit.1 hXUnit.2 _ _ hMaster
    -- Now classify `m1` via `hAuto m1` and kill all 5 non-Sole states using `hKillRow*`!
    have hM1Sole : ColSole W m1 := by
      rcases hAuto m1 with hSole1 | hA2 | hB2 | hAB4 | hHMA | hHMB
      · exact hSole1
      · exfalso
        obtain ⟨m1', ra, rb, UA', V0', V1', R00', R10', hm1', _, hUA'L, hUA'R,
          hV0'L, _, hV1'L, _, _, _, _, hSuppC', hSuppR', hWa0, hWa1, hWb0, hWb1⟩ := hA2
        have hr1_in : r1 = ra ∨ r1 = rb := by
          by_contra hNot; push_neg at hNot; exact hm1_nz (hSuppC' r1 hNot.1 hNot.2).1
        rcases hr1_in with rfl | rfl
        · exact hKillRowA2 m1' UA' V0' R00' 1 hm1' hUA'L hUA'R hV0'L (Or.inl rfl)
            (fun c h1 h2 => (hSuppR' c h1 h2).1) hWa0 (fun a b c d => by simp [hWa1])
        · exact hKillRowA2 m1' UA' V1' R10' (-1) hm1' hUA'L hUA'R hV1'L (Or.inr rfl)
            (fun c h1 h2 => (hSuppR' c h1 h2).2) hWb0 (fun a b c d => by simp [hWb1])
      · exfalso
        obtain ⟨m1', ra, rb, UB', U0', U1', L00', L10', hm1', _, hUB'L, _,
          hU0'L, _, hU1'L, _, hL00', hL10', _, hSuppC', hSuppR', hWa0, hWa1, hWb0, hWb1⟩ := hB2
        have hr1_in : r1 = ra ∨ r1 = rb := by
          by_contra hNot; push_neg at hNot
          have hz := mediatorBlock_swapWholeMatrix_zero (hSuppC' r1 hNot.1 hNot.2).1
          rw [swapWholeMatrix_involutive] at hz; exact hm1_nz hz
        rcases hr1_in with rfl | rfl
        · exact hKillRowB2 m1' UB' U0' L00' 1 hm1' hUB'L hL00' hU0'L (Or.inl rfl)
            (fun c h1 h2 => by
              have hz := mediatorBlock_swapWholeMatrix_zero (hSuppR' c h1 h2).1
              simpa [swapWholeMatrix_involutive] using hz)
            (fun a b c d => hWa0 b a d c) (fun a b c d => by simpa using hWa1 b a d c)
        · exact hKillRowB2 m1' UB' U1' L10' (-1) hm1' hUB'L hL10' hU1'L (Or.inr rfl)
            (fun c h1 h2 => by
              have hz := mediatorBlock_swapWholeMatrix_zero (hSuppR' c h1 h2).2
              simpa [swapWholeMatrix_involutive] using hz)
            (fun a b c d => hWb0 b a d c) (fun a b c d => by simpa using hWb1 b a d c)
      · exfalso
        obtain ⟨r, _, _, _, _, _, _, _, _, _, _, _, _, _, hSuppC', _, _, _, _, _, hRows', _⟩ := hAB4
        have hr1_in : ∃ a b, r1 = r a b := by
          by_contra hNot; push_neg at hNot; exact hm1_nz (hSuppC' r1 hNot)
        obtain ⟨a0, b0, hr1_eq⟩ := hr1_in
        exact hKillRowAB4 (hr1_eq ▸ hRows' a0 b0)
      · exfalso
        obtain ⟨mB, _, k0, l0, l1, _, _, vB, vBp, _, L0, V0, _, _, _, _, _, _, _, _,
          hmB, _, _, _, _, _, _, _, _, hvB, hvBp, hvBorth, _, hL0, hV0L, _, _, _, _, _, _, _,
          _, _, _, _, _, hRowl0, hRowl1, hSuppC', hSuppK0, hWk0, hWk0B, _⟩ := hHMA
        by_cases hk : r1 = k0
        · subst hk
          let UB' : CMatrix Qubit Qubit := fun d j => if j = 0 then vB d else vBp d
          have hUB'L : UB'ᴴ * UB' = 1 := by
            ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, UB']
            rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
            · simpa using hvB
            · simpa using hvBorth
            · have hs := congrArg star hvBorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
              simpa [Fin.sum_univ_two, mul_comm] using hs
            · simpa using hvBp
          let Lsw0 : CMatrix Qubit Path := Matrix.of fun c p => L0 c p.swap
          have hLsw0 : Lsw0 * Lsw0ᴴ = 1 := by
            ext c1 c2
            have h1 := congrFun (congrFun hL0 c1) c2
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Lsw0, Matrix.of_apply] at h1 ⊢
            have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => L0 c1 p * star (L0 c2 p))
            simpa using hSw.trans h1
          exact hKillRowB2 mB UB' V0 Lsw0 1 hmB hUB'L hLsw0 hV0L (Or.inl rfl) hSuppK0
            (fun a b c d => by simpa [UB', Lsw0] using hWk0 a b c d)
            (fun a b c d => by
              have hE := hWk0B a b c d
              simpa [UB', Lsw0, Matrix.mul_apply, Fin.sum_univ_two] using hE)
        · by_cases hl0 : r1 = l0
          · exact hKillRowAB4 (hl0 ▸ hRowl0)
          · by_cases hl1 : r1 = l1
            · exact hKillRowAB4 (hl1 ▸ hRowl1)
            · exact hm1_nz (hSuppC' r1 hk hl0 hl1).1
      · exfalso
        obtain ⟨mA, _, k0, l0, l1, _, _, vA, vAp, _, R0, V0, _, _, _, _, _, _, _, _,
          hmA, _, _, _, _, _, _, _, _, hvA, hvAp, hvAorth, _, _, hV0L, _, _, _, _, _, _, _,
          _, _, _, _, _, hRowl0, hRowl1, hSuppC', hSuppK0, hWk0, hWk0A, _⟩ := hHMB
        by_cases hk : r1 = k0
        · subst hk
          let UA' : CMatrix Qubit Qubit := fun c j => if j = 0 then vA c else vAp c
          have hUA'L : UA'ᴴ * UA' = 1 := by
            ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, UA']
            rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
            · simpa using hvA
            · simpa using hvAorth
            · have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
              simpa [Fin.sum_univ_two, mul_comm] using hs
            · simpa using hvAp
          have hUA'R : UA' * UA'ᴴ = 1 := mul_eq_one_comm.mp hUA'L
          let Rsw0 : CMatrix Qubit Path := Matrix.of fun d p => R0 d p.swap
          exact hKillRowA2 mA UA' V0 Rsw0 1 hmA hUA'L hUA'R hV0L (Or.inl rfl)
            (fun c h1 h2 => by
              have hz := mediatorBlock_swapWholeMatrix_zero (hSuppK0 c h1 h2)
              simpa [swapWholeMatrix_involutive] using hz)
            (fun a b c d => by simpa [UA', Rsw0] using hWk0 b a d c)
            (fun a b c d => by
              have hE := hWk0A b a d c
              simpa [UA', Rsw0, Matrix.mul_apply, Fin.sum_univ_two] using hE)
        · by_cases hl0 : r1 = l0
          · exact hKillRowAB4 (hl0 ▸ rowRayAB4_swap.mp hRowl0)
          · by_cases hl1 : r1 = l1
            · exact hKillRowAB4 (hl1 ▸ rowRayAB4_swap.mp hRowl1)
            · have hz := mediatorBlock_swapWholeMatrix_zero (hSuppC' r1 hk hl0 hl1).1
              rw [swapWholeMatrix_involutive] at hz; exact hm1_nz hz
    -- Now `ColSole W m1`! So `S(Wᴴ, r1) = {m1}` and `X1 := mediatorBlock W r1 m1 ∈ U(4)`!
    obtain ⟨r1', hCol1', hRow1'⟩ := hM1Sole
    have hr1'_eq : r1' = r1 := by
      by_contra hne; exact hm1_nz (hCol1' r1 (Ne.symm hne))
    subst r1'
    have hX1Unit := colSole_unitary hWUnit.1 hWUnit.2 hCol1' hRow1'
    have hX1Master : (mediatorBlock W r0 m)ᴴ * N0 * mediatorBlock W r0 m =
        (mediatorBlock W r1 m1)ᴴ * N0 * mediatorBlock W r1 m1 := by
      rw [hMaster, Finset.sum_eq_single m1]
      · intro q hq hqm1
        rw [hRow1' q hqm1, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
      · intro hNot; exact (hNot (Finset.mem_erase.mpr ⟨hm1_ne, Finset.mem_univ m1⟩)).elim
    -- Set `Q := swapPathMatrix (X1 * X0ᴴ)` and apply Section 1's `unitary_comm_posDef_nilp_eq`!
    set X0 : CMatrix Path Path := mediatorBlock W r0 m
    set X1 : CMatrix Path Path := mediatorBlock W r1 m1
    let Q : CMatrix Path Path := swapPathMatrix (X1 * X0ᴴ)
    have hQL : Qᴴ * Q = 1 := by
      have h1 : (X1 * X0ᴴ)ᴴ * (X1 * X0ᴴ) = 1 := by
        calc (X1 * X0ᴴ)ᴴ * (X1 * X0ᴴ)
            = X0 * (X1ᴴ * X1) * X0ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = 1 := by rw [hX1Unit.1, Matrix.mul_one, hXUnit.2]
      have hSw := congrArg swapPathMatrix h1
      rw [swapPathMatrix_mul_eq, swapPathMatrix_conjTranspose_eq, swapPathMatrix_one_eq] at hSw
      exact hSw
    have hQR : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQL
    have hCommQ : Q * (reducedB ctx.ω.matrix ⊗ₖ Matrix.vecMulVec (uY tA) (star (uY (1 - tA)))) =
        (reducedB ctx.ω.matrix ⊗ₖ Matrix.vecMulVec (uY tA) (star (uY (1 - tA)))) * Q := by
      have hN0_comm : (X1 * X0ᴴ) * N0 = N0 * (X1 * X0ᴴ) := by
        calc (X1 * X0ᴴ) * N0 = X1 * (X0ᴴ * N0 * X0) * X0ᴴ := by
              calc (X1 * X0ᴴ) * N0 = (X1 * X0ᴴ) * N0 * (X0 * X0ᴴ) := by rw [hXUnit.2, Matrix.mul_one]
                _ = X1 * (X0ᴴ * N0 * X0) * X0ᴴ := by simp only [Matrix.mul_assoc]
          _ = X1 * (X1ᴴ * N0 * X1) * X0ᴴ := by rw [hX1Master]
          _ = (X1 * X1ᴴ) * N0 * (X1 * X0ᴴ) := by simp only [Matrix.mul_assoc]
          _ = N0 * (X1 * X0ᴴ) := by rw [hX1Unit.2, Matrix.one_mul]
      have hUnscale : (X1 * X0ᴴ) * (Matrix.vecMulVec (uY tA) (star (uY (1 - tA))) ⊗ₖ reducedB ctx.ω.matrix) =
          (Matrix.vecMulVec (uY tA) (star (uY (1 - tA))) ⊗ₖ reducedB ctx.ω.matrix) * (X1 * X0ᴴ) := by
        have h1 : N0 = ((2 : ℂ)⁻¹) • (Matrix.vecMulVec (uY tA) (star (uY (1 - tA))) ⊗ₖ reducedB ctx.ω.matrix) := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [N0, Mhalf, Matrix.kroneckerMap_apply]; ring
        rw [h1, Matrix.mul_smul, Matrix.smul_mul] at hN0_comm
        have h2 := congrArg (fun Z => (2 : ℂ) • Z) hN0_comm
        simpa [smul_smul] using h2
      have hSw := congrArg swapPathMatrix hUnscale
      rw [swapPathMatrix_mul_eq (X1 * X0ᴴ), swapPathMatrix_mul_eq _ (X1 * X0ᴴ), swapPathMatrix_kronecker_eq] at hSw
      exact hSw
    obtain ⟨VB0, hVB0L, hVB0R, _, hQeq⟩ := unitary_comm_posDef_nilp_eq hPosRedB hQL hQR hCommQ
    have hX1_eq : X1 = ((1 : CMatrix Qubit Qubit) ⊗ₖ VB0) * X0 := by
      have h1 := congrArg swapPathMatrix hQeq
      simp only [Q, ChunkR2TypeIIStep1.swapPathMatrix_involutive, swapPathMatrix_kronecker_eq] at h1
      calc X1 = (X1 * X0ᴴ) * X0 := by rw [Matrix.mul_assoc, hXUnit.1, Matrix.mul_one]
        _ = ((1 : CMatrix Qubit Qubit) ⊗ₖ VB0) * X0 := by rw [h1]
    -- Finally assemble `ColRayA2 W' m` on `{m, m1} → {k0, k1}`!
    right
    let UAnew : CMatrix Qubit Qubit := Matrix.of fun c j => if j = 0 then uY sA c else uY (1 - sA) c
    let R00 : CMatrix Qubit Path := Matrix.of fun d p => z00 * ∑ a' : Qubit, star (uY tA a') * X0 (a', d) p
    let R10 : CMatrix Qubit Path := Matrix.of fun d p => z10 * ∑ a' : Qubit, star (uY (1 - tA) a') * X0 (a', d) p
    let V0new : CMatrix Qubit Qubit := (z01 * star z00) • VB0
    let V1new : CMatrix Qubit Qubit := (-(z11 * star z10)) • VB0
    have huY_orth : ∀ s1 s2 : Qubit, ∑ a : Qubit, star (uY s1 a) * uY s2 a = if s1 = s2 then 1 else 0 := by
      have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
      intro s1 s2; fin_cases s1 <;> fin_cases s2 <;>
        (simp [uY, Fin.sum_univ_two]; try (ring_nf; rw [inv_pow, hsq]; norm_num))
    have hUAL : UAnewᴴ * UAnew = 1 := by
      ext j1 j2
      rcases qubit_cases j1 with rfl | rfl <;> rcases qubit_cases j2 with rfl | rfl
      · simpa [UAnew, Matrix.mul_apply, Matrix.conjTranspose_apply] using huY_orth sA sA
      · have hne : sA ≠ 1 - sA := by rcases qubit_cases sA with rfl | rfl <;> decide
        simpa [UAnew, Matrix.mul_apply, Matrix.conjTranspose_apply, hne] using huY_orth sA (1 - sA)
      · have hne : 1 - sA ≠ sA := by rcases qubit_cases sA with rfl | rfl <;> decide
        simpa [UAnew, Matrix.mul_apply, Matrix.conjTranspose_apply, hne] using huY_orth (1 - sA) sA
      · simpa [UAnew, Matrix.mul_apply, Matrix.conjTranspose_apply] using huY_orth (1 - sA) (1 - sA)
    have hUAR : UAnew * UAnewᴴ = 1 := mul_eq_one_comm.mp hUAL
    have hV0L : V0newᴴ * V0new = 1 := by
      simp only [V0new, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hVB0L]
      have h1 : (z01 * star z00) * star (z01 * star z00) = 1 := by
        calc (z01 * star z00) * star (z01 * star z00)
            = (star z01 * z01) * (star z00 * z00) := by rw [star_mul', star_star]; ring
          _ = 1 := by rw [hUnitMul z01 hz01, hUnitMul z00 hz00, one_mul]
      rw [h1, one_smul]
    have hV0R : V0new * V0newᴴ = 1 := mul_eq_one_comm.mp hV0L
    have hV1L : V1newᴴ * V1new = 1 := by
      simp only [V1new, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hVB0L]
      have h1 : (-(z11 * star z10)) * star (-(z11 * star z10)) = 1 := by
        calc (-(z11 * star z10)) * star (-(z11 * star z10))
            = (star z11 * z11) * (star z10 * z10) := by rw [star_neg, star_mul', star_star]; ring
          _ = 1 := by rw [hUnitMul z11 hz11, hUnitMul z10 hz10, one_mul]
      rw [h1, one_smul]
    have hV1R : V1new * V1newᴴ = 1 := mul_eq_one_comm.mp hV1L
    have hR00 : R00 * R00ᴴ = 1 := by
      ext d1 d2
      simp only [R00, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      have hSum : ∑ p : Path, (z00 * ∑ a1 : Qubit, star (uY tA a1) * X0 (a1, d1) p) *
            star (z00 * ∑ a2 : Qubit, star (uY tA a2) * X0 (a2, d2) p) =
          (star z00 * z00) * ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY tA a1) * uY tA a2 *
            (∑ p : Path, X0 (a1, d1) p * star (X0 (a2, d2) p)) := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      rw [hSum, hUnitMul z00 hz00, one_mul]
      have hX0R : ∀ a1 a2, ∑ p : Path, X0 (a1, d1) p * star (X0 (a2, d2) p) =
          if a1 = a2 ∧ d1 = d2 then 1 else 0 := fun a1 a2 => by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using
          congrFun (congrFun hXUnit.2 (a1, d1)) (a2, d2)
      simp_rw [hX0R]
      by_cases hd : d1 = d2
      · subst hd; simp only [and_true, ite_true]
        have hDiag : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY tA a1) * uY tA a2 * (if a1 = a2 then 1 else 0) =
            ∑ a1 : Qubit, star (uY tA a1) * uY tA a1 := by
          refine Finset.sum_congr rfl fun a1 _ => by simp
        rw [hDiag, huY_orth tA tA, if_pos rfl]
      · simp [hd]
    have hR10 : R10 * R10ᴴ = 1 := by
      ext d1 d2
      simp only [R10, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      have hSum : ∑ p : Path, (z10 * ∑ a1 : Qubit, star (uY (1 - tA) a1) * X0 (a1, d1) p) *
            star (z10 * ∑ a2 : Qubit, star (uY (1 - tA) a2) * X0 (a2, d2) p) =
          (star z10 * z10) * ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - tA) a1) * uY (1 - tA) a2 *
            (∑ p : Path, X0 (a1, d1) p * star (X0 (a2, d2) p)) := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      rw [hSum, hUnitMul z10 hz10, one_mul]
      have hX0R : ∀ a1 a2, ∑ p : Path, X0 (a1, d1) p * star (X0 (a2, d2) p) =
          if a1 = a2 ∧ d1 = d2 then 1 else 0 := fun a1 a2 => by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using
          congrFun (congrFun hXUnit.2 (a1, d1)) (a2, d2)
      simp_rw [hX0R]
      by_cases hd : d1 = d2
      · subst hd; simp only [and_true, ite_true]
        have hDiag : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - tA) a1) * uY (1 - tA) a2 * (if a1 = a2 then 1 else 0) =
            ∑ a1 : Qubit, star (uY (1 - tA) a1) * uY (1 - tA) a1 := by
          refine Finset.sum_congr rfl fun a1 _ => by simp
        rw [hDiag, huY_orth (1 - tA) (1 - tA), if_pos rfl]
      · simp [hd]
    have hRorth : R00 * R10ᴴ = 0 := by
      ext d1 d2
      simp only [R00, R10, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.zero_apply]
      have hSum : ∑ p : Path, (z00 * ∑ a1 : Qubit, star (uY tA a1) * X0 (a1, d1) p) *
            star (z10 * ∑ a2 : Qubit, star (uY (1 - tA) a2) * X0 (a2, d2) p) =
          (z00 * star z10) * ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY tA a1) * uY (1 - tA) a2 *
            (∑ p : Path, X0 (a1, d1) p * star (X0 (a2, d2) p)) := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      rw [hSum]
      have hX0R : ∀ a1 a2, ∑ p : Path, X0 (a1, d1) p * star (X0 (a2, d2) p) =
          if a1 = a2 ∧ d1 = d2 then 1 else 0 := fun a1 a2 => by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using
          congrFun (congrFun hXUnit.2 (a1, d1)) (a2, d2)
      simp_rw [hX0R]
      by_cases hd : d1 = d2
      · subst hd; simp only [and_true]
        have hDiag : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY tA a1) * uY (1 - tA) a2 * (if a1 = a2 then 1 else 0) =
            ∑ a1 : Qubit, star (uY tA a1) * uY (1 - tA) a1 := by
          refine Finset.sum_congr rfl fun a1 _ => by simp
        rw [hDiag, huY_orth tA (1 - tA), if_neg (by rcases qubit_cases tA with rfl | rfl <;> decide), mul_zero]
      · simp [hd]
    refine ⟨m1, k0, k1, UAnew, V0new, V1new, R00, R10, hm1_ne, hk01, hUAL, hUAR,
      hV0L, hV0R, hV1L, hV1R, hR00, hR10, hRorth, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr0 hr1
      constructor
      · ext ⟨c, d⟩ ⟨a, b⟩
        change (localLiftA g * W) ((c, d), r) ((a, b), m) = 0
        rw [localLiftA_mul_apply, Finset.sum_eq_single r0]
        · apply Finset.sum_eq_zero; intro a' _
          rw [hColG0, if_neg hr0, if_neg hr1, mul_zero, zero_mul]
        · intro k _ hk; apply Finset.sum_eq_zero; intro a' _
          have hz := congrFun (congrFun (hCol0 k hk) (a', d)) (a, b)
          change W ((a', d), k) ((a, b), m) = 0 at hz; rw [hz, mul_zero]
        · intro h0; exact (h0 (Finset.mem_univ r0)).elim
      · ext ⟨c, d⟩ ⟨a, b⟩
        change (localLiftA g * W) ((c, d), r) ((a, b), m1) = 0
        rw [localLiftA_mul_apply, Finset.sum_eq_single r1]
        · apply Finset.sum_eq_zero; intro a' _
          rw [hColG1, if_neg hr0, if_neg hr1, mul_zero, zero_mul]
        · intro k _ hk; apply Finset.sum_eq_zero; intro a' _
          have hz := congrFun (congrFun (hCol1' k hk) (a', d)) (a, b)
          change W ((a', d), k) ((a, b), m1) = 0 at hz; rw [hz, mul_zero]
        · intro h0; exact (h0 (Finset.mem_univ r1)).elim
    · intro q hqm hqm1
      constructor
      · ext ⟨c, d⟩ ⟨a, b⟩
        change (localLiftA g * W) ((c, d), k0) ((a, b), q) = 0
        rw [hK0]
        have hz0 : ∀ a', W ((a', d), r0) ((a, b), q) = 0 := fun a' => congrFun (congrFun (hRow0 q hqm) (a', d)) (a, b)
        have hz1 : ∀ a', W ((a', d), r1) ((a, b), q) = 0 := fun a' => congrFun (congrFun (hRow1' q hqm1) (a', d)) (a, b)
        simp [hz0, hz1]
      · ext ⟨c, d⟩ ⟨a, b⟩
        change (localLiftA g * W) ((c, d), k1) ((a, b), q) = 0
        rw [hK1]
        have hz0 : ∀ a', W ((a', d), r0) ((a, b), q) = 0 := fun a' => congrFun (congrFun (hRow0 q hqm) (a', d)) (a, b)
        have hz1 : ∀ a', W ((a', d), r1) ((a, b), q) = 0 := fun a' => congrFun (congrFun (hRow1' q hqm1) (a', d)) (a, b)
        simp [hz0, hz1]
    · intro a b c d
      dsimp only [W']; rw [hK0]
      have hz1 : ∀ a', W ((a', d), r1) ((a, b), m) = 0 := fun a' => congrFun (congrFun (hCol0 r1 hr10) (a', d)) (a, b)
      simp only [hz1, mul_zero, Finset.sum_const_zero, add_zero, UAnew, R00, X0, mediatorBlock,
        Matrix.of_apply, ite_true]
      ring
    · intro a b c d
      dsimp only [W']; rw [hK0]
      have hz0 : ∀ a', W ((a', d), r0) ((a, b), m1) = 0 := fun a' => congrFun (congrFun (hRow0 m1 hm1_ne) (a', d)) (a, b)
      simp only [hz0, mul_zero, Finset.sum_const_zero, zero_add, UAnew, V0new, R00, Matrix.of_apply,
        show (1 : Qubit) ≠ 0 by decide, ite_false, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
      have hX1At : ∀ a', W ((a', d), r1) ((a, b), m1) = ∑ d' : Qubit, VB0 d d' * X0 (a', d') (a, b) := fun a' => by
        have h := congrFun (congrFun hX1_eq (a', d)) (a, b)
        simp only [X1, mediatorBlock, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type] at h
        rw [Finset.sum_eq_single a'] at h
        · simpa using h
        · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [hx.symm]
        · intro h0; exact (h0 (Finset.mem_univ a')).elim
      simp_rw [hX1At]
      have hZ00 : z01 * star z00 * z00 = z01 := by rw [mul_assoc, hUnitMul z00 hz00, mul_one]
      have hSwapSum : ∑ a' : Qubit, star (uY tA a') * ∑ d' : Qubit, VB0 d d' * X0 (a', d') (a, b) =
          ∑ d' : Qubit, VB0 d d' * ∑ a' : Qubit, star (uY tA a') * X0 (a', d') (a, b) := by
        simp only [Fin.sum_univ_two]; ring
      rw [hSwapSum]
      calc uY (1 - sA) c * z01 * ∑ d' : Qubit, VB0 d d' * ∑ a' : Qubit, star (uY tA a') * X0 (a', d') (a, b)
          = uY (1 - sA) c * (z01 * star z00 * z00) * ∑ d' : Qubit, VB0 d d' * ∑ a' : Qubit, star (uY tA a') * X0 (a', d') (a, b) := by
            rw [hZ00]
        _ = uY (1 - sA) c * ∑ d' : Qubit, z01 * star z00 * VB0 d d' * (z00 * ∑ a' : Qubit, star (uY tA a') * X0 (a', d') (a, b)) := by
            simp only [Fin.sum_univ_two]; ring
    · intro a b c d
      dsimp only [W']; rw [hK1]
      have hz1 : ∀ a', W ((a', d), r1) ((a, b), m) = 0 := fun a' => congrFun (congrFun (hCol0 r1 hr10) (a', d)) (a, b)
      simp only [hz1, mul_zero, Finset.sum_const_zero, add_zero, UAnew, R10, X0, mediatorBlock,
        Matrix.of_apply, ite_true]
      ring
    · intro a b c d
      dsimp only [W']; rw [hK1]
      have hz0 : ∀ a', W ((a', d), r0) ((a, b), m1) = 0 := fun a' => congrFun (congrFun (hRow0 m1 hm1_ne) (a', d)) (a, b)
      simp only [hz0, mul_zero, Finset.sum_const_zero, zero_add, UAnew, V1new, R10, Matrix.of_apply,
        show (1 : Qubit) ≠ 0 by decide, ite_false, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
      have hX1At : ∀ a', W ((a', d), r1) ((a, b), m1) = ∑ d' : Qubit, VB0 d d' * X0 (a', d') (a, b) := fun a' => by
        have h := congrFun (congrFun hX1_eq (a', d)) (a, b)
        simp only [X1, mediatorBlock, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type] at h
        rw [Finset.sum_eq_single a'] at h
        · simpa using h
        · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [hx.symm]
        · intro h0; exact (h0 (Finset.mem_univ a')).elim
      simp_rw [hX1At]
      have hZ10 : z11 * star z10 * z10 = z11 := by rw [mul_assoc, hUnitMul z10 hz10, mul_one]
      have hSwapSum : ∑ a' : Qubit, star (uY (1 - tA) a') * ∑ d' : Qubit, VB0 d d' * X0 (a', d') (a, b) =
          ∑ d' : Qubit, VB0 d d' * ∑ a' : Qubit, star (uY (1 - tA) a') * X0 (a', d') (a, b) := by
        simp only [Fin.sum_univ_two]; ring
      rw [hSwapSum]
      calc uY (1 - sA) c * z11 * ∑ d' : Qubit, VB0 d d' * ∑ a' : Qubit, star (uY (1 - tA) a') * X0 (a', d') (a, b)
          = uY (1 - sA) c * (z11 * star z10 * z10) * ∑ d' : Qubit, VB0 d d' * ∑ a' : Qubit, star (uY (1 - tA) a') * X0 (a', d') (a, b) := by
            rw [hZ10]
        _ = -(uY (1 - sA) c * ∑ d' : Qubit, -(z11 * star z10) * VB0 d d' * (z10 * ∑ a' : Qubit, star (uY (1 - tA) a') * X0 (a', d') (a, b))) := by
            simp only [Fin.sum_univ_two]; ring

end B1TypeIIRankGe3Close

end SixBirdsQGGR.Verdict
