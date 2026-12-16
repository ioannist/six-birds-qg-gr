import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIFinish

/-! Terminal column constraints valid for singular as well as invertible blocks. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIComplete

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish HeadlineShadowGQuantumB2NativeR1MixedMaster
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose

open private matterBlock matterBlock_mul matterBlock_kronecker from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private matterBlock_adjoint matterBlock_single_conjugation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private physicalSign physicalSign_injective from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

open private temporal_power_mem temporal_branch_unitary from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private temporal_single paired_cross_rank_le_six from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2CloseAll
open private temporalInput from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose

open private kronecker_sum_right from SixBirdsQGGR.Verdict.HeadlineShadowGDecision

open private strict_phase_not_diagonal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose
open private iterate_succ_cycle site_powers_admitted tensor_injective from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinish

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A block that is isometric on its initial space fills its entire range in
the corresponding unitary row. Every other block in that row is orthogonal
to its range, even when the block has deficient rank. -/
private theorem row_orthogonal_of_projection_gram {ι : Type*} [Fintype ι]
    (A : ι → Matter) (i j : ι) (hij : i ≠ j)
    (hRow : ∑ k, A k * (A k)ᴴ = 1)
    (hProj : (A i * (A i)ᴴ) * (A i * (A i)ᴴ) = A i * (A i)ᴴ) :
    (A i)ᴴ * A j = 0 := by
  classical
  let P := A i * (A i)ᴴ
  have hP : Pᴴ = P := Matrix.isHermitian_mul_conjTranspose_self _
  have hSandwich : ∑ k, (P * A k) * (P * A k)ᴴ = P := by
    calc
      _ = ∑ k, P * (A k * (A k)ᴴ) * P := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.conjTranspose_mul, hP, Matrix.mul_assoc]
      _ = P := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, hRow, Matrix.mul_one, hProj]
  have hTerm : (P * A i) * (P * A i)ᴴ = P := by
    rw [Matrix.conjTranspose_mul, hP, Matrix.mul_assoc P, ← Matrix.mul_assoc (A i)]
    change P * (P * P) = P
    rw [hProj, hProj]
  have hRest : (∑ k ∈ Finset.univ.erase i, (P * A k) * (P * A k)ᴴ) = 0 := by
    have he := Finset.sum_erase_add Finset.univ
      (fun k => (P * A k) * (P * A k)ᴴ) (Finset.mem_univ i)
    beta_reduce at he
    rw [hTerm, hSandwich] at he
    exact add_right_cancel (he.trans (zero_add P).symm)
  have hTrace : ∑ k ∈ Finset.univ.erase i, ((P * A k) * (P * A k)ᴴ).trace = 0 := by
    rw [← Matrix.trace_sum, hRest, Matrix.trace_zero]
  have hZero : ((P * A j) * (P * A j)ᴴ).trace = 0 := by
    apply (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      (Matrix.posSemidef_self_mul_conjTranspose (P * A k)).trace_nonneg)).1 hTrace
    simp [hij.symm]
  exact (Matrix.self_mul_conjTranspose_mul_eq_zero (A i) (A j)).1
    (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hZero)

omit [Nonempty B] in
private theorem population_single (ω : Matter) (W : Gate B) (r i j : Label B) :
    (compressedEffect ω W r * matUnit i j).trace =
      (matterBlock W r i * ω * (matterBlock W r j)ᴴ).trace := by
  have h : matUnit i j = Matrix.single i j (1 : ℂ) := by
    ext a b
    simp [matUnit, Matrix.single_apply, eq_comm]
  rw [h, compressedEffect_trace_eq_diag_sum]
  change (matterBlock (W * (ω ⊗ₖ Matrix.single i j 1) * Wᴴ) r r).trace = _
  rw [matterBlock_single_conjugation]

/-- Projection range Grams throughout one input column force phase silence
at that column. The statement includes zero and nonzero singular blocks
and imposes no restriction on the pairing traces or on the phase support. -/
theorem ctx_phase_zero_of_projection_gram_column (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i ≠ j)
    (hProj : ∀ r, let A := matterBlock ctx.T r i; (A * Aᴴ) * (A * Aᴴ) = A * Aᴴ) :
    H i j = 0 := by
  have hRow (r : Label B) :
      ∑ k, matterBlock ctx.T r k * (matterBlock ctx.T r k)ᴴ = (1 : Matter) := by
    have he := congrArg (fun W => matterBlock W r r) (ctx.hG_unit _ ctx.hT_mem).2
    change matterBlock (ctx.T * ctx.Tᴴ) r r = matterBlock 1 r r at he
    rw [matterBlock_mul] at he
    simp_rw [matterBlock_adjoint] at he
    rw [he]
    ext a b
    simp [matterBlock, Matrix.one_apply]
  have hPop (r : Label B) : (compressedEffect ctx.ω.matrix ctx.T r * matUnit j i).trace = 0 := by
    rw [population_single, Matrix.trace_mul_cycle,
      row_orthogonal_of_projection_gram (matterBlock ctx.T r) i j hij (hRow r) (hProj r),
      Matrix.zero_mul, Matrix.trace_zero]
  have hIn : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) := by
    refine ⟨hPop, fun a => ?_⟩
    rw [trace_orderProj_mul]
    exact Finset.sum_eq_zero fun b _ => by
      have hn : ¬ ((a,b) = j ∧ (a,b) = i) := fun h => hij (h.2.symm.trans h.1)
      simp [matUnit, hn]
  simpa only [trace_mul_matUnit] using ((hk _).1 hIn).2

/-- Reversing the terminal word detects a nonzero inverse population
pairing as a phase edge, with no invertibility hypothesis. -/
theorem ctx_inverse_pairing_phase_edge (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i r s : Label B) (hrs : r ≠ s)
    (hOverlap : ((matterBlock ctx.T r i)ᴴ * ctx.ω.matrix * matterBlock ctx.T s i).trace ≠ 0) :
    H s r ≠ 0 := by
  intro hForbidden
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit r s) := by
    apply (hk _).2
    refine ⟨fun j => ?_, (trace_mul_matUnit H r s).trans hForbidden⟩
    have hn : ¬ (j = r ∧ j = s) := fun h => hrs (h.1.symm.trans h.2)
    simp [matUnit, hn]
  have he := (ctx.hAnn _ (ctx.hG_adj _ ctx.hT_mem) _ hX).2 i
  rw [population_single, matterBlock_adjoint, matterBlock_adjoint,
    Matrix.conjTranspose_conjTranspose] at he
  exact hOverlap he

private theorem reached_column_block (ctx : QuantumContext B) (A : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      A ⊗ₖ Matrix.diagonal f) (r i : Label B) :
    physicalSign r.1 • (matterBlock ctx.T r i * ctx.ω.matrix) =
      f i • (matterBlock ctx.T r i * A) := by
  let Z : Gate B := outputOrderSign Prod.fst
  have hEq : (Z * ctx.T) * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      ctx.T * (A ⊗ₖ Matrix.diagonal f) := by
    rw [← hCompare]
    change _ = ctx.T * ((ctx.Tᴴ * Z * ctx.T) * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)))
    simp only [← Matrix.mul_assoc, (ctx.hG_unit _ ctx.hT_mem).2, Matrix.one_mul]
  have hDiag (W : Gate B) (M : Matter) (d : Label B → ℂ) :
      matterBlock (W * (M ⊗ₖ Matrix.diagonal d)) r i =
        d i • (matterBlock W r i * M) := by
    rw [matterBlock_mul, Finset.sum_eq_single i]
    · simp only [matterBlock_kronecker, Matrix.diagonal_apply_eq, Matrix.mul_smul]
    · intro j _ hj
      simp [matterBlock_kronecker, Matrix.diagonal_apply_ne _ hj]
    · simp
  have hRow : matterBlock (Z * ctx.T) r i = physicalSign r.1 • matterBlock ctx.T r i := by
    ext p q
    change (Z * ctx.T) (p,r) (q,i) = _
    simp only [Z, outputOrderSign, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    rfl
  have he := congrArg (fun W => matterBlock W r i) hEq
  change matterBlock ((Z * ctx.T) * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) r i =
    matterBlock (ctx.T * (A ⊗ₖ Matrix.diagonal f)) r i at he
  simpa only [← Matrix.diagonal_one, hDiag, hRow, one_smul, Matrix.smul_mul] using he

/-- The actual reached comparison puts two arms of one input column in
the same physical output order whenever their preparation-weighted
cross block is nonzero. In particular both arms may be singular. -/
theorem ctx_terminal_weighted_overlap_same_order (ctx : QuantumContext B)
    (A : Matter) (hA : A.IsHermitian) (f : Label B → ℂ) (hf : ∀ i, star (f i) = f i)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      A ⊗ₖ Matrix.diagonal f) (i r s : Label B)
    (hOverlap : matterBlock ctx.T r i * ctx.ω.matrix * (matterBlock ctx.T s i)ᴴ ≠ 0) :
    r.1 = s.1 := by
  let R := matterBlock ctx.T r i
  let S := matterBlock ctx.T s i
  have hRight : physicalSign r.1 • (R * ctx.ω.matrix * Sᴴ) =
      f i • (R * A * Sᴴ) := by
    simpa only [Matrix.smul_mul] using
      congrArg (fun M : Matter => M * Sᴴ) (reached_column_block ctx A f hCompare r i)
  have hStar (c : Qubit) : star (physicalSign c) = physicalSign c := by
    fin_cases c <;> simp [physicalSign]
  have hLeft : physicalSign s.1 • (R * ctx.ω.matrix * Sᴴ) =
      f i • (R * A * Sᴴ) := by
    have he := congrArg Matrix.conjTranspose (reached_column_block ctx A f hCompare s i)
    simpa only [Matrix.conjTranspose_smul, hStar, hf, Matrix.conjTranspose_mul,
      ctx.ω.positive.isHermitian.eq, hA.eq, Matrix.mul_smul, Matrix.mul_assoc] using
      congrArg (fun M : Matter => R * M) he
  apply physicalSign_injective
  have he := hRight.trans hLeft.symm
  exact (sub_eq_zero.mp ((smul_eq_zero.mp
    (show (physicalSign r.1 - physicalSign s.1) • (R * ctx.ω.matrix * Sᴴ) = 0 by
      rw [sub_smul, he, sub_self])).resolve_right hOverlap))

private theorem clocked_population_single (ctx : QuantumContext B)
    (W : Gate B) (n : ℕ) (k r s : Label B) :
    (compressedEffect ctx.ω.matrix
      (W * sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n) k * matUnit r s).trace =
      (matterBlock W k r * clockedMatter ctx r.1 s.1 n * (matterBlock W k s)ᴴ).trace := by
  let D : Gate B := sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n
  have hUnit : matUnit r s = Matrix.single r s (1 : ℂ) := by
    ext a b
    simp [matUnit, Matrix.single_apply, eq_comm]
  rw [hUnit, compressedEffect_trace_eq_diag_sum]
  change (matterBlock ((W * D) * (ctx.ω.matrix ⊗ₖ Matrix.single r s 1) * (W * D)ᴴ) k k).trace = _
  rw [Matrix.conjTranspose_mul]
  have hAssoc : (W * D) * (ctx.ω.matrix ⊗ₖ Matrix.single r s 1) * (Dᴴ * Wᴴ) =
      W * temporalInput ctx n (Matrix.single r s 1) * Wᴴ := by
    simp only [temporalInput, D, Matrix.mul_assoc]
  rw [hAssoc, temporal_single, matterBlock_single_conjugation]

/-- At a column missing one arm of a nonzero phase anchor, the actual
right-clocked inverse has no off-diagonal population footprint. The phase
may have both same-order and cross-order edges. -/
theorem ctx_clocked_inverse_pairings_zero_of_missing_arm (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y i : Label B) (he : H y x ≠ 0)
    (hMissing : matterBlock ctx.T x i = 0 ∨ matterBlock ctx.T y i = 0)
    (n : ℕ) (r s : Label B) (hrs : r ≠ s) :
    ((matterBlock ctx.T r i)ᴴ * clockedMatter ctx r.1 s.1 n * matterBlock ctx.T s i).trace = 0 := by
  let W := ctx.Tᴴ * sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n
  have hW : W ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_adj _ ctx.hT_mem) _ (temporal_power_mem ctx n)
  obtain ⟨d,c,hEffect⟩ := compressedEffect_in_L_real ctx H hH hd
    (fun h => he (by simp [h])) hk W hW i
  have hFormula (u v : Label B) (huv : u ≠ v) :
      ((matterBlock ctx.T u i)ᴴ * clockedMatter ctx u.1 v.1 n *
        matterBlock ctx.T v i).trace = (c : ℂ) * H v u := by
    rw [← Matrix.conjTranspose_conjTranspose (matterBlock ctx.T v i),
      ← matterBlock_adjoint, ← matterBlock_adjoint, ← clocked_population_single]
    change (compressedEffect ctx.ω.matrix W i * matUnit u v).trace = _
    rw [trace_mul_matUnit, hEffect]
    simp [Matrix.diagonal_apply_ne _ huv.symm, Complex.real_smul]
  have hxy : x ≠ y := fun h => he (h ▸ hd y)
  have hc : (c : ℂ) = 0 := by
    have hz : ((matterBlock ctx.T x i)ᴴ * clockedMatter ctx x.1 y.1 n *
        matterBlock ctx.T y i).trace = 0 := by
      rcases hMissing with h | h <;> simp [h]
    exact (mul_eq_zero.mp ((hFormula x y hxy).symm.trans hz)).resolve_right he
  rw [hFormula r s hrs, hc, zero_mul]

private theorem matrix_zero_of_posDef_trace_mul_zero (Q P : Matter)
    (hQ : Q.PosDef) (hP : P.PosSemidef) (ht : (Q * P).trace = 0) : P = 0 := by
  obtain ⟨L,hL⟩ : ∃ L : Matter, Q = Lᴴ * L :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.posSemidef.nonneg
  obtain ⟨S,hS⟩ : ∃ S : Matter, P = S * Sᴴ := by
    obtain ⟨U,hU⟩ : ∃ U : Matter, P = Uᴴ * U :=
      CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
    exact ⟨Uᴴ, by simpa only [Matrix.conjTranspose_conjTranspose] using hU⟩
  obtain ⟨J,hJ⟩ := hQ.isUnit.exists_left_inv
  have hTrace : ((L * S) * (L * S)ᴴ).trace = 0 := by
    calc
      _ = ((L * S * Sᴴ) * Lᴴ).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Q * P).trace := by
        rw [Matrix.trace_mul_comm _ Lᴴ, hL, hS]
        simp only [Matrix.mul_assoc]
      _ = 0 := ht
  have hZero := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hTrace
  have hSzero : S = 0 := by
    calc
      S = (J * Q) * S := by rw [hJ, Matrix.one_mul]
      _ = 0 := by rw [hL, Matrix.mul_assoc J, Matrix.mul_assoc Lᴴ, hZero,
        Matrix.mul_zero, Matrix.mul_zero]
  simp [hS, hSzero]

/-- Clocked inverse silence excludes a cross edge at a singular column
whose arms are in one physical order and whose raw pair products lie on
positive rays. A positive definite finite clock sum suffices even for a
singular preparation. No support condition on the other phase edges is used. -/
theorem ctx_phase_zero_of_clock_positive_column (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y i j : Label B) (he : H y x ≠ 0) (hij : i ≠ j)
    (hMissing : matterBlock ctx.T x i = 0 ∨ matterBlock ctx.T y i = 0)
    (a : Qubit) (hOrder : ∀ r, matterBlock ctx.T r i ≠ 0 → r.1 = a)
    (N : Finset ℕ) (hPos : (∑ n ∈ N, clockedMatter ctx a a n).PosDef)
    (hRays : ∀ r s, r ≠ s → ∃ (z : ℂ) (P : Matter), P.PosSemidef ∧
      matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ = z • P) :
    H i j = 0 := by
  let A (r : Label B) := matterBlock ctx.T r i
  have hRaw (r s : Label B) (hrs : r ≠ s) : A r * (A s)ᴴ = 0 := by
    by_cases hr : A r = 0
    · simp [hr]
    by_cases hs : A s = 0
    · simp [hs]
    obtain ⟨z,P,hP,hE⟩ := hRays r s hrs
    change A r * (A s)ᴴ = z • P at hE
    by_cases hz : z = 0
    · simpa only [hz, zero_smul] using hE
    have hTrace (n : ℕ) : (clockedMatter ctx a a n * P).trace = 0 := by
      have h := ctx_clocked_inverse_pairings_zero_of_missing_arm ctx H hH hd hk
        x y i he hMissing n s r hrs.symm
      change ((A s)ᴴ * clockedMatter ctx s.1 r.1 n * A r).trace = 0 at h
      rw [hOrder r hr, hOrder s hs, Matrix.trace_mul_cycle, hE, Matrix.smul_mul,
        Matrix.trace_smul, Matrix.trace_mul_comm P, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hz
    have hSum : ((∑ n ∈ N, clockedMatter ctx a a n) * P).trace = 0 := by
      simp only [Matrix.sum_mul, Matrix.trace_sum]
      exact Finset.sum_eq_zero fun n _ => hTrace n
    rw [hE, matrix_zero_of_posDef_trace_mul_zero _ P hPos hP hSum, smul_zero]
  have hCol : ∑ r, (A r)ᴴ * A r = (1 : Matter) := by
    have h := congrArg (fun W => matterBlock W i i) (ctx.hG_unit _ ctx.hT_mem).1
    change matterBlock (ctx.Tᴴ * ctx.T) i i = matterBlock 1 i i at h
    rw [matterBlock_mul] at h
    simp_rw [matterBlock_adjoint] at h
    change (∑ r, (A r)ᴴ * A r) = matterBlock 1 i i at h
    rw [h]
    ext u v
    simp [matterBlock, Matrix.one_apply]
  apply ctx_phase_zero_of_projection_gram_column ctx H hk i j hij
  intro r
  change (A r * (A r)ᴴ) * (A r * (A r)ᴴ) = A r * (A r)ᴴ
  have hPart : A r * (A r)ᴴ * A r = A r := by
    have h := congrArg (fun M : Matter => A r * M) hCol
    simp only [Matrix.mul_sum, ← Matrix.mul_assoc, Matrix.mul_one] at h
    rw [Finset.sum_eq_single r] at h
    · exact h
    · intro s _ hs
      rw [hRaw r s hs.symm, Matrix.zero_mul]
    · simp
  rw [← Matrix.mul_assoc, hPart]

/-- For a scalar matter sign on the prepared support, the reached comparison
supplies the one-order and missing-arm hypotheses when each nonzero arm is
visible on that support. This applies to singular matter blocks. -/
theorem ctx_phase_zero_of_weighted_clock_positive_column (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (ε : ℂ) (hSign : K * ctx.ω.matrix = ε • ctx.ω.matrix)
    (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y i j r₀ : Label B) (hCross : x.1 ≠ y.1) (he : H y x ≠ 0) (hij : i ≠ j)
    (hr₀ : matterBlock ctx.T r₀ i ≠ 0)
    (hVisible : ∀ r, matterBlock ctx.T r i ≠ 0 →
      matterBlock ctx.T r i * ctx.ω.matrix ≠ 0)
    (N : Finset ℕ) (hPos : (∑ n ∈ N, clockedMatter ctx r₀.1 r₀.1 n).PosDef)
    (hRays : ∀ r s, r ≠ s → ∃ (z : ℂ) (P : Matter), P.PosSemidef ∧
      matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ = z • P) :
    H i j = 0 := by
  have hAt (r : Label B) (hr : matterBlock ctx.T r i ≠ 0) :
      physicalSign r.1 = f i * ε := by
    have hh := reached_column_block ctx (K * ctx.ω.matrix) f hCompare r i
    rw [hSign, Matrix.mul_smul, smul_smul] at hh
    apply sub_eq_zero.mp
    apply (smul_eq_zero.mp (show
        (physicalSign r.1 - f i * ε) • (matterBlock ctx.T r i * ctx.ω.matrix) = 0 by
      rw [sub_smul, hh, sub_self])).resolve_right (hVisible r hr)
  have hOrder (r : Label B) (hr : matterBlock ctx.T r i ≠ 0) : r.1 = r₀.1 :=
    physicalSign_injective ((hAt r hr).trans (hAt r₀ hr₀).symm)
  have hMissing : matterBlock ctx.T x i = 0 ∨ matterBlock ctx.T y i = 0 := by
    by_cases hx : matterBlock ctx.T x i = 0
    · exact Or.inl hx
    · exact Or.inr (by
        by_contra hy
        exact hCross ((hOrder x hx).trans (hOrder y hy).symm))
  exact ctx_phase_zero_of_clock_positive_column ctx H hH hd hk
    x y i j he hij hMissing r₀.1 hOrder N hPos hRays

private theorem clocked_order_population (ctx : QuantumContext B)
    (W : Gate B) (a : Qubit) (P : BusMat B)
    (hP : W * ((1 : Matter) ⊗ₖ orderProj a) * Wᴴ = (1 : Matter) ⊗ₖ P)
    (n : ℕ) (i j : Label B) :
    (∑ k ∈ Finset.univ.filter (fun k : Label B => k.1 = a),
      (compressedEffect ctx.ω.matrix
        (Wᴴ * sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n) k * matUnit i j).trace) =
      (clockedMatter ctx i.1 j.1 n).trace * P j i := by
  let S := Finset.univ.filter (fun k : Label B => k.1 = a)
  let M := clockedMatter ctx i.1 j.1 n
  let Y := Wᴴ * (M ⊗ₖ matUnit i j) * W
  have hS : diagProj S = (orderProj (B := B) a) := by
    simp [S, diagProj, orderProj]
  have hRead (k : Label B) :
      (compressedEffect ctx.ω.matrix
        (Wᴴ * sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n) k * matUnit i j).trace =
      (((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * Y).trace := by
    rw [clocked_population_single]
    change (matterBlock Wᴴ k i * M * (matterBlock Wᴴ k j)ᴴ).trace = _
    rw [← population_single, compressedEffect_trace_duality, Matrix.conjTranspose_conjTranspose]
  simp_rw [hRead]
  change (∑ k ∈ S, (((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * Y).trace) = _
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, ← kronecker_sum_right, ← diagProj_eq_sum_single,
    hS]
  have hY : (((1 : Matter) ⊗ₖ orderProj a) * Y).trace =
      ((W * ((1 : Matter) ⊗ₖ orderProj a) * Wᴴ) * (M ⊗ₖ matUnit i j)).trace := by
    dsimp only [Y]
    rw [← Matrix.mul_assoc _ _ W, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hY, hP, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker,
    trace_mul_matUnit]

private theorem clocked_same_order_trace (ctx : QuantumContext B) (c : Qubit) (n : ℕ) :
    (clockedMatter ctx c c n).trace = 1 := by
  unfold clockedMatter
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (temporal_branch_unitary ctx c n).1,
    Matrix.one_mul, ctx.ω.trace_one]

private theorem clocked_pair_eq_of_trace_one (ctx : QuantumContext B) (n : ℕ)
    (h : (clockedMatter ctx 0 1 n).trace = 1) :
    clockedMatter ctx 0 1 n = clockedMatter ctx 1 0 n := by
  obtain ⟨S,hS⟩ : ∃ S : Matter, ctx.ω.matrix = S * Sᴴ := by
    obtain ⟨R,hR⟩ : ∃ R : Matter, ctx.ω.matrix = Rᴴ * R :=
      CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ctx.ω.positive.nonneg
    exact ⟨Rᴴ, by simpa only [Matrix.conjTranspose_conjTranspose] using hR⟩
  let L (c : Qubit) := (ctx.LA c ⊗ₖ ctx.LB c) ^ n
  let V (c : Qubit) := L c * S
  have hProd (a b : Qubit) : V a * (V b)ᴴ = clockedMatter ctx a b n := by
    rw [clockedMatter, hS]
    simp only [V, L, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hRev : (clockedMatter ctx 1 0 n).trace = 1 := by
    rw [← hProd, ← Matrix.conjTranspose_conjTranspose (V 1), ← Matrix.conjTranspose_mul,
      Matrix.trace_conjTranspose, hProd, h, star_one]
  have hZero : ((V 0 - V 1) * (V 0 - V 1)ᴴ).trace = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hProd, hProd, hProd, hProd,
      h, hRev, clocked_same_order_trace, clocked_same_order_trace]
    simp
  have hEq := sub_eq_zero.mp (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hZero)
  rw [← hProd, ← hProd, hEq]

/-- With both kinds of strict phase edge, an admitted mediator-valued
order transport must be diagonal. Clocking a same-order edge fixes the
phase coefficient and a cross-order edge tests it at every clock power. -/
theorem ctx_mixed_phase_mediator_order_transport_diagonal (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y u v : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (huv : u.1 = v.1)
    (hxy : H y x ≠ 0) (he : H v u ≠ 0)
    (W : Gate B) (hW : W ∈ ctx.G) (a : Qubit) (P : BusMat B)
    (hP : W * ((1 : Matter) ⊗ₖ orderProj a) * Wᴴ = (1 : Matter) ⊗ₖ P) :
    P = Matrix.diagonal (fun k => P k k) := by
  have hn : H ≠ 0 := fun h => hxy (by simp [h])
  obtain ⟨d,c,hLine⟩ := ctx_mediator_order_transport_in_phase_line ctx H hH hd hn hk W hW a P hP
  have hEntry (i j : Label B) (hnij : i ≠ j) : P j i = (c : ℂ) * H j i := by
    rw [hLine]
    simp [Matrix.diagonal_apply_ne _ hnij.symm, Complex.real_smul]
  have hxy' : x ≠ y := fun h => hxy (h ▸ hd y)
  have huv' : u ≠ v := fun h => he (h ▸ hd v)
  have hc : (c : ℂ) = 0 := by
    by_contra hc
    have hClock (n : ℕ) : (clockedMatter ctx 0 1 n).trace = 1 := by
      let S := Finset.univ.filter (fun k : Label B => k.1 = a)
      let D : Gate B := sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n
      have hMem := ctx.hG_mul _ (ctx.hG_adj _ hW) _ (temporal_power_mem ctx n)
      choose e t ht using (fun k => compressedEffect_in_L_real ctx H hH hd hn hk
        (Wᴴ * D) hMem k)
      have hSum (i j : Label B) (hij : i ≠ j) :
          (clockedMatter ctx i.1 j.1 n).trace * P j i =
            (∑ k ∈ S, (t k : ℂ)) * H j i := by
        rw [← clocked_order_population ctx W a P hP n i j, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        change (compressedEffect ctx.ω.matrix (Wᴴ * D) k * matUnit i j).trace = _
        rw [trace_mul_matUnit, ht k]
        simp [Matrix.diagonal_apply_ne _ hij.symm, Complex.real_smul]
      have hSame := hSum u v huv'
      rw [huv, clocked_same_order_trace, one_mul, hEntry u v huv'] at hSame
      have hCoeff := mul_right_cancel₀ he hSame
      have hCross := hSum x y hxy'
      rw [hx, hy, hEntry x y hxy', ← hCoeff] at hCross
      exact mul_right_cancel₀ (mul_ne_zero hc hxy)
        (hCross.trans (one_mul ((c : ℂ) * H y x)).symm)
    have h6 := paired_cross_rank_le_six ctx ⊥ (by simp) (fun n i j => by
      simp only [clocked_pair_eq_of_trace_one ctx n (hClock n), sub_self, Submodule.zero_mem])
    omega
  have hOff (i j : Label B) (hij : i ≠ j) : P i j = 0 := by
    rw [hEntry j i hij.symm, hc, zero_mul]
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hij, hOff i j hij]

/-- A mixed phase is impossible when the backward terminal order history
remains mediator valued. This return places no rank or invertibility
condition on individual terminal blocks. -/
theorem ctx_no_mixed_phase_of_mediator_order_history (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y u v : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (huv : u.1 = v.1)
    (hxy : H y x ≠ 0) (he : H v u ≠ 0)
    (hOrbit : ∀ n : ℕ, ∃ D : BusMat B,
      (ctx.Tᴴ ^ n) * ((1 : Matter) ⊗ₖ orderProj 0) * (ctx.Tᴴ ^ n)ᴴ =
        (1 : Matter) ⊗ₖ D) : False := by
  let P := (1 : Matter) ⊗ₖ (orderProj (B := B) 0)
  let step (A : Gate B) := ctx.Tᴴ * A * ctx.T
  have hUnit := ctx.hG_unit _ ctx.hT_mem
  have hUndo (A : Gate B) : ctx.T * step A * ctx.Tᴴ = A := by
    calc
      _ = (ctx.T * ctx.Tᴴ) * A * (ctx.T * ctx.Tᴴ) := by simp only [step, Matrix.mul_assoc]
      _ = _ := by rw [hUnit.2, Matrix.one_mul, Matrix.mul_one]
  have hInj : Function.Injective step := by
    intro A C heq
    rw [← hUndo A, heq, hUndo]
  have hIter (n : ℕ) : step^[n] P = ctx.Tᴴ ^ n * P * (ctx.Tᴴ ^ n)ᴴ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      simp only [step, Matrix.mul_assoc]
  choose D hD using hOrbit
  have hLift (n : ℕ) : step^[n] P = (1 : Matter) ⊗ₖ D n := (hIter n).trans (hD n)
  have hDiag (n : ℕ) : D n = Matrix.diagonal (fun i => D n i i) :=
    ctx_mixed_phase_mediator_order_transport_diagonal ctx H hH hd hk hr
      x y u v hx hy huv hxy he _ (site_powers_admitted ctx _ ctx.hT_mem n) 0 _ (hD n)
  have hSquare : ∀ n, step^[n] P * step^[n] P = step^[n] P := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply, P, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        orderProj, Matrix.diagonal_mul_diagonal]
      congr 2
      funext i
      split <;> simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc
        _ = ctx.Tᴴ * (step^[n] P * (ctx.T * ctx.Tᴴ) * step^[n] P) * ctx.T := by
          simp only [step, Matrix.mul_assoc]
        _ = _ := by rw [hUnit.2, Matrix.mul_one, ih]
  have hEntry (n : ℕ) (i : Label B) : D n i i = 0 ∨ D n i i = 1 := by
    have hh := hSquare n
    rw [hLift, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at hh
    have hIdem : D n * D n = D n := tensor_injective hh
    have hp := congrFun (congrFun (congrArg (fun A : BusMat B => A * A) (hDiag n)) i) i
    dsimp only at hp
    rw [hIdem, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hp
    exact (mul_eq_zero.mp (show D n i i * (D n i i - 1) = 0 by
      rw [mul_sub, mul_one, ← hp, sub_self])).imp id sub_eq_zero.mp
  let support (n : ℕ) := Finset.univ.filter (fun i : Label B => D n i i = 1)
  have hSupport (n : ℕ) : D n = diagProj (support n) := by
    conv_lhs => rw [hDiag n]
    unfold diagProj
    congr 1
    funext i
    rcases hEntry n i with hz | ho
    · simp [support, hz]
    · simp [support, ho]
  obtain ⟨n,hCycle⟩ := iterate_succ_cycle step hInj P support (by
    intro i j hh
    rw [hLift, hLift, hSupport, hSupport, hh])
  apply strict_phase_not_diagonal ctx H hd (fun h => hxy (by simp [h])) hk
  apply orderPreserving_implies_diagonalB1 ctx (support n)
  rw [← hSupport, ← hLift, show ctx.Tᴴ * step^[n] P * ctx.T = step (step^[n] P) from rfl,
    hCycle]

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIComplete
