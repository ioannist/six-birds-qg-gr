import SixBirdsQGGR.Mediation.SpanningMatterReadout
import SixBirdsQGGR.Foundation.Negativity
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A positive two-qubit state with negative partial transpose supplies every
local spectator block direction. The proof uses the original complex matrix
state and original partial transpose. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000
open Matrix
open scoped BigOperators Matrix ComplexOrder Kronecker

namespace SixBirdsQGGR.Mediation.EntangledMatterSpan
open Classification SpanningMatterReadout

private abbrev Q := Fin 2
private abbrev Pair := Q × Q

private def leftFilter (U : CMatrix Q Q) (R : CMatrix Pair Pair) : CMatrix Pair Pair :=
  (U ⊗ₖ (1 : CMatrix Q Q)) * R * (U ⊗ₖ (1 : CMatrix Q Q))ᴴ

private theorem filter_apply (U : CMatrix Q Q) (R : CMatrix Pair Pair) (i j b d : Q) :
    leftFilter U R (i,b) (j,d) =
      ∑ a : Q, ∑ c : Q, U i a * R (a,b) (c,d) * star (U j c) := by
  fin_cases d <;>
    simp [leftFilter, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite] <;> ring

private theorem partialTranspose_filter (U : CMatrix Q Q) (R : CMatrix Pair Pair) :
    partialTranspose (leftFilter U R) = leftFilter U (partialTranspose R) := by
  ext ⟨i,b⟩ ⟨j,d⟩
  simp only [partialTranspose, filter_apply]

private theorem filter_mul (U V : CMatrix Q Q) (R : CMatrix Pair Pair) :
    leftFilter U (leftFilter V R) = leftFilter (U * V) R := by
  unfold leftFilter
  have h : (U * V) ⊗ₖ (1 : CMatrix Q Q) =
      (U ⊗ₖ (1 : CMatrix Q Q)) * (V ⊗ₖ (1 : CMatrix Q Q)) := by
    rw [← Matrix.mul_kronecker_mul, one_mul]
  rw [h, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem ppt_of_filter (U V : CMatrix Q Q) (hVU : V * U = 1)
    (R : CMatrix Pair Pair) (h : (partialTranspose (leftFilter U R)).PosSemidef) :
    (partialTranspose R).PosSemidef := by
  rw [partialTranspose_filter] at h
  have recover : (leftFilter V (leftFilter U (partialTranspose R))).PosSemidef :=
    h.mul_mul_conjTranspose_same _
  rwa [filter_mul, hVU, leftFilter, Matrix.one_kronecker_one,
    Matrix.conjTranspose_one, one_mul, mul_one] at recover

private def diagBlock (R : CMatrix Pair Pair) (i : Q) : CMatrix Q Q :=
  R.submatrix (fun j => (i,j)) (fun j => (i,j))

private theorem col_zero_of_diag_zero (R : CMatrix Pair Pair) (h : R.PosSemidef)
    (k j : Pair) (hz : R k k = 0) : R j k = 0 := by
  classical
  have hdot : star (Pi.single k (1 : ℂ)) ⬝ᵥ (R *ᵥ Pi.single k 1) = 0 := by
    simp [Matrix.col, hz]
  have hv := (h.dotProduct_mulVec_zero_iff (Pi.single k 1)).mp hdot
  simpa [Matrix.mulVec_single_one, Matrix.col] using congrFun hv j

private theorem ppt_of_zero_diagBlock (R : CMatrix Pair Pair) (h : R.PosSemidef)
    (i : Q) (hz : diagBlock R i = 0) : (partialTranspose R).PosSemidef := by
  have col (b : Q) (j : Pair) : R j (i,b) = 0 :=
    col_zero_of_diag_zero R h _ _ (congrFun (congrFun hz b) b)
  have row (b : Q) (j : Pair) : R (i,b) j = 0 := by
    have eq := congrFun (congrFun h.isHermitian.eq (i,b)) j
    simpa [Matrix.conjTranspose_apply, col] using eq.symm
  have eq : partialTranspose R = Rᵀ := by
    ext ⟨a,b⟩ ⟨c,d⟩
    change R (a,d) (c,b) = R (c,d) (a,b)
    by_cases hac : a = c
    · rw [hac]
    · have hi : i = a ∨ i = c := by
        fin_cases a <;> fin_cases c <;> fin_cases i <;> simp_all
      rcases hi with ha | hc
      · subst i
        rw [row, col]
      · subst i
        rw [col, row]
  rw [eq]
  exact h.transpose

private theorem ppt_of_equal_diagBlocks (R : CMatrix Pair Pair) (h : R.PosSemidef)
    (heq : diagBlock R 0 = diagBlock R 1) : (partialTranspose R).PosSemidef := by
  let swap : Pair → Pair := fun i => (1-i.1, i.2)
  have hp := (h.submatrix swap).transpose
  have eq : partialTranspose R = (R.submatrix swap swap)ᵀ := by
    ext ⟨a,b⟩ ⟨c,d⟩
    change R (a,d) (c,b) = R (1-c,d) (1-a,b)
    have hbd : R (0,d) (0,b) = R (1,d) (1,b) := congrFun (congrFun heq d) b
    fin_cases a <;> fin_cases c <;> simp_all
  rw [eq]
  exact hp

private theorem diagBlock_filter_diagonal (f : Q → ℝ) (R : CMatrix Pair Pair) (i : Q) :
    diagBlock (leftFilter (Matrix.diagonal (fun j => (f j : ℂ))) R) i =
      (f i)^2 • diagBlock R i := by
  ext b d
  fin_cases i <;>
    simp [diagBlock, filter_apply, Matrix.diagonal_apply, ite_mul, Complex.real_smul,
      pow_two] <;> ring

private theorem ppt_of_diagonal_relation (R : CMatrix Pair Pair) (h : R.PosSemidef)
    (lam : Q → ℝ) (hne : lam ≠ 0)
    (rel : lam 0 • diagBlock R 0 + lam 1 • diagBlock R 1 = 0) :
    (partialTranspose R).PosSemidef := by
  classical
  by_cases hz : ∃ i, diagBlock R i = 0
  · obtain ⟨i,hi⟩ := hz
    exact ppt_of_zero_diagBlock R h i hi
  let t : Q → ℝ := fun i => (Matrix.trace (diagBlock R i)).re
  have ht (i : Q) : 0 < t i := by
    have hp : (diagBlock R i).PosSemidef := h.submatrix _
    have htrace := hp.trace_nonneg
    have hn := (Complex.nonneg_iff.mp htrace)
    apply lt_of_le_of_ne hn.1
    intro zero
    apply hz
    refine ⟨i, hp.trace_eq_zero_iff.mp ?_⟩
    exact Complex.ext zero.symm (by simpa using hn.2.symm)
  have htRel : lam 0 * t 0 + lam 1 * t 1 = 0 := by
    have tr := congrArg (fun M : CMatrix Q Q => (Matrix.trace M).re) rel
    simpa [Matrix.trace_add, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, t] using tr
  have hn0 : lam 0 ≠ 0 := by
    intro hl
    have hn1 : lam 1 = 0 := by
      have eq : lam 1 * t 1 = 0 := by simpa [hl] using htRel
      exact (mul_eq_zero.mp eq).resolve_right (ne_of_gt (ht 1))
    apply hne
    funext i
    fin_cases i <;> assumption
  have same : t 1 • diagBlock R 0 = t 0 • diagBlock R 1 := by
    ext b d
    have he := congrFun (congrFun rel b) d
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      Matrix.zero_apply] at he ⊢
    have hct : (lam 0 : ℂ) * (t 0 : ℂ) + (lam 1 : ℂ) * (t 1 : ℂ) = 0 := by
      exact_mod_cast htRel
    apply (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hn0))
    linear_combination (t 1 : ℂ) * he - diagBlock R 1 b d * hct
  let f : Q → ℝ := fun i => if i = 0 then Real.sqrt (t 1) else Real.sqrt (t 0)
  have hf (i : Q) : f i ≠ 0 := by
    fin_cases i
    · simpa [f] using ne_of_gt (Real.sqrt_pos.2 (ht 1))
    · simpa [f] using ne_of_gt (Real.sqrt_pos.2 (ht 0))
  let U : CMatrix Q Q := Matrix.diagonal (fun i => (f i : ℂ))
  let V : CMatrix Q Q := Matrix.diagonal (fun i => (f i : ℂ)⁻¹)
  have hVU : V * U = 1 := by
    ext i j
    by_cases he : i = j
    · subst j
      simp [U, V, hf]
    · simp [U, V, he]
  have hF : (leftFilter U R).PosSemidef := h.mul_mul_conjTranspose_same _
  refine ppt_of_filter U V hVU R (ppt_of_equal_diagBlocks _ hF ?_)
  change diagBlock (leftFilter (Matrix.diagonal fun i => (f i : ℂ)) R) 0 =
    diagBlock (leftFilter (Matrix.diagonal fun i => (f i : ℂ)) R) 1
  rw [diagBlock_filter_diagonal, diagBlock_filter_diagonal]
  simp [f, Real.sq_sqrt (ht 0).le, Real.sq_sqrt (ht 1).le, same]

private theorem filter_spectatorBlock (U : CMatrix Q Q) (R : CMatrix Pair Pair)
    (b d : Q) :
    spectatorBlock (leftFilter U R) b d = U * spectatorBlock R b d * Uᴴ := by
  ext i j
  simp [spectatorBlock, filter_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  ring

/-- A nonzero Hermitian local annihilator of all spectator blocks forces
positive partial transpose of the original joint matrix. -/
theorem ppt_of_hermitian_annihilator (R : CMatrix Pair Pair) (h : R.PosSemidef)
    (H : CMatrix Q Q) (hH : H.IsHermitian) (hne : H ≠ 0)
    (ann : ∀ b d : Q, Matrix.trace (H * spectatorBlock R b d) = 0) :
    (partialTranspose R).PosSemidef := by
  let V := hH.eigenvectorUnitary
  let U : CMatrix Q Q := V
  let lam := hH.eigenvalues
  let D : CMatrix Q Q := Matrix.diagonal (fun i => (lam i : ℂ))
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self V
  have hD : U * D * Uᴴ = H := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_apply] using hH.spectral_theorem.symm
  have hlam : lam ≠ 0 := by
    intro eq
    apply hne
    rw [← hD]
    simp [D, eq]
  have rel : lam 0 • diagBlock (leftFilter Uᴴ R) 0 +
      lam 1 • diagBlock (leftFilter Uᴴ R) 1 = 0 := by
    ext b d
    have htrace : Matrix.trace (D * spectatorBlock (leftFilter Uᴴ R) b d) = 0 := by
      rw [filter_spectatorBlock, Matrix.conjTranspose_conjTranspose]
      let S := spectatorBlock R b d
      calc
        Matrix.trace (D * (Uᴴ * S * U)) = Matrix.trace ((D * Uᴴ * S) * U) := by
          simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((U * D * Uᴴ) * S) := by
          rw [Matrix.trace_mul_comm (D * Uᴴ * S) U]
          simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hD]; exact ann b d
    simpa [D, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      Fin.sum_univ_two, diagBlock, spectatorBlock, Complex.real_smul] using htrace
  have hF : (leftFilter Uᴴ R).PosSemidef := h.mul_mul_conjTranspose_same _
  exact ppt_of_filter Uᴴ U hU R (ppt_of_diagonal_relation _ hF lam hlam rel)

private theorem trace_dual (L : Module.Dual ℂ (CMatrix Q Q)) :
    ∃ H : CMatrix Q Q, ∀ X, Matrix.trace (H * X) = L X := by
  classical
  let H : CMatrix Q Q := fun i j => L (Matrix.single j i 1)
  refine ⟨H, fun X => ?_⟩
  have linear : L X = ∑ i : Q, ∑ j : Q, X i j * L (Matrix.single i j 1) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) by simp [Matrix.smul_single],
      map_smul, smul_eq_mul]
  rw [linear]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, H]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private theorem spectator_conjTranspose (R : CMatrix Pair Pair)
    (h : R.IsHermitian) (b d : Q) :
    (spectatorBlock R b d)ᴴ = spectatorBlock R d b := by
  ext i j
  change star (R (j,b) (i,d)) = R (i,d) (j,b)
  exact congrFun (congrFun h.eq (i,d)) (j,b)

private theorem hermitian_annihilator_of_not_spans (R : CMatrix Pair Pair)
    (h : R.IsHermitian) (hspan : ¬ SpansLocal R) :
    ∃ H : CMatrix Q Q, H.IsHermitian ∧ H ≠ 0 ∧
      ∀ b d : Q, Matrix.trace (H * spectatorBlock R b d) = 0 := by
  classical
  let W := Submodule.span ℂ (Set.range (fun p : Q × Q => spectatorBlock R p.1 p.2))
  have hW : W.dualAnnihilator ≠ ⊥ := by
    intro eq
    exact hspan (Submodule.dualAnnihilator_eq_bot_iff.mp eq)
  obtain ⟨L, hL, hLne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨H, htrace⟩ := trace_dual L
  have hHne : H ≠ 0 := by
    intro eq
    apply hLne
    ext X
    simpa [eq] using (htrace X).symm
  have vanishes (b d : Q) : Matrix.trace (H * spectatorBlock R b d) = 0 :=
    (htrace _).trans ((Submodule.mem_dualAnnihilator _).mp hL _
      (Submodule.subset_span ⟨(b,d), rfl⟩))
  have starVanishes (b d : Q) : Matrix.trace (Hᴴ * spectatorBlock R b d) = 0 := by
    have eq : Matrix.trace (Hᴴ * spectatorBlock R b d) =
        star (Matrix.trace (H * spectatorBlock R d b)) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        spectator_conjTranspose _ h, Matrix.trace_mul_comm]
    rw [eq, vanishes, star_zero]
  by_cases hsum : H + Hᴴ = 0
  · refine ⟨Complex.I • (H - Hᴴ), ?_, ?_, ?_⟩
    · change (Complex.I • (H - Hᴴ))ᴴ = Complex.I • (H - Hᴴ)
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul,
        smul_sub]
      abel
    · intro eq
      have hd := (smul_eq_zero.mp eq).resolve_left Complex.I_ne_zero
      have he := sub_eq_zero.mp hd
      apply hHne
      have htwo : (2 : ℂ) • H = 0 := by
        rw [two_smul]
        exact (congrArg (fun K => H + K) he).trans hsum
      exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
    · intro b d
      rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub,
        vanishes, starVanishes, sub_self, smul_zero]
  · refine ⟨H + Hᴴ, ?_, hsum, ?_⟩
    · change (H + Hᴴ)ᴴ = H + Hᴴ
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
    · intro b d
      rw [Matrix.add_mul, Matrix.trace_add, vanishes, starVanishes, add_zero]

/-- A positive state with negative partial transpose forces the whole left
local input space to be available on its actual matrix blocks. -/
theorem spansLocal_of_not_ppt (R : CMatrix Pair Pair) (h : R.PosSemidef)
    (hnpt : ¬ (partialTranspose R).PosSemidef) : SpansLocal R := by
  by_contra deficient
  obtain ⟨H, hH, hne, ann⟩ := hermitian_annihilator_of_not_spans R h.isHermitian deficient
  exact hnpt (ppt_of_hermitian_annihilator R h H hH hne ann)

/-- The same original joint state supplies both local spans. Swapping the
two matter labels moves the partial transpose to the other site. -/
theorem both_local_spans_of_not_ppt (R : CMatrix Pair Pair) (h : R.PosSemidef)
    (hnpt : ¬ (partialTranspose R).PosSemidef) :
    SpansLocal R ∧
      SpansLocal (R.submatrix (Equiv.prodComm Q Q) (Equiv.prodComm Q Q)) := by
  refine ⟨spansLocal_of_not_ppt R h hnpt, ?_⟩
  let swap := Equiv.prodComm Q Q
  apply spansLocal_of_not_ppt _ (h.submatrix swap)
  intro hp
  have eq : (partialTranspose (R.submatrix swap swap))ᵀ =
      (partialTranspose R).submatrix swap swap := rfl
  have ht := hp.transpose
  rw [eq] at ht
  exact hnpt ((Matrix.posSemidef_submatrix_equiv swap).mp ht)

/-- Return directly from the original trace-norm GIE readout on a density. -/
theorem both_local_spans_of_positive_negativity (R : Density Pair)
    (hn : 0 < negativity (partialTranspose R.matrix)) :
    SpansLocal R.matrix ∧
      SpansLocal (R.matrix.submatrix (Equiv.prodComm Q Q) (Equiv.prodComm Q Q)) := by
  apply both_local_spans_of_not_ppt R.matrix R.positive
  intro hp
  have htrace : Matrix.trace (partialTranspose R.matrix) = 1 := by
    change Matrix.trace R.matrix = 1
    exact R.trace_one
  have hz : negativity (partialTranspose R.matrix) = 0 := by
    rw [negativity_eq_sum_negative _ hp.isHermitian htrace]
    apply Finset.sum_eq_zero
    intro i _
    exact max_eq_left (neg_nonpos.mpr (hp.eigenvalues_nonneg i))
  exact (ne_of_gt hn) hz

end SixBirdsQGGR.Mediation.EntangledMatterSpan

#print axioms SixBirdsQGGR.Mediation.EntangledMatterSpan.ppt_of_hermitian_annihilator
#print axioms SixBirdsQGGR.Mediation.EntangledMatterSpan.spansLocal_of_not_ppt
#print axioms SixBirdsQGGR.Mediation.EntangledMatterSpan.both_local_spans_of_not_ppt
#print axioms SixBirdsQGGR.Mediation.EntangledMatterSpan.both_local_spans_of_positive_negativity
