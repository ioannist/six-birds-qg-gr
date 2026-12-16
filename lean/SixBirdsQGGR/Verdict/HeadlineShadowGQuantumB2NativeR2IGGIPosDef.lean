import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIOrderSpan

/-! Strict cross-order IG/GI subfamilies with a constructed order-span witness. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIPosDef

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeR2IGGIOrderSpan
open HeadlineShadowGQuantumB2NativeR2CloseAll HeadlineShadowGQuantumB2NativeR1MixedFinish
open HeadlineShadowGQuantumB2NativeR12Master HeadlineShadowGQuantumB2NativeR12Close
open HeadlineShadowGQuantumB2NativeR1Mixed

open private matterBlock matterBlock_mul temporal_pow_block from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private matterBlock_adjoint inQuantumShadowKernel_swap_iff diagFactor_apply
  siteBSlice_active from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private orderEffectOnProbe_matUnit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIOrderSpan

open private scalar_monomial_perm swap_word from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIClose
open private siteBSlice from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private local_power_adjoint_mul two_qubit_kronecker_pow temporal_power_mem from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private population_single from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIComplete

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private def covectorGram (v : Qubit → ℂ) : QMat := Matrix.vecMulVec (star v) v

private def clockTurn (v : Qubit → ℂ) (L : QMat) : ℂ :=
  v 0 * (v ᵥ* L) 1 - v 1 * (v ᵥ* L) 0

private theorem covectorGram_rotate (v : Qubit → ℂ) (L : QMat) :
    Lᴴ * covectorGram v * L = covectorGram (v ᵥ* L) := by
  ext i j
  simp [covectorGram, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul,
    dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_two, star_add, star_mul]
  ring

private theorem covectorGram_add_rotate_posDef (v : Qubit → ℂ) (L : QMat)
    (hTurn : clockTurn v L ≠ 0) : (covectorGram v + covectorGram (v ᵥ* L)).PosDef := by
  let A : QMat := fun i j => if i = 0 then v j else (v ᵥ* L) j
  have hdet : A.det = clockTurn v L := by
    simp [A, clockTurn, Matrix.det_fin_two]
  have hUnit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (hdet.trans_ne hTurn))
  have hGram : Aᴴ * A = covectorGram v + covectorGram (v ᵥ* L) := by
    ext i j
    simp [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      covectorGram, Matrix.vecMulVec_apply]
  rw [← hGram]
  simpa only [Matrix.mul_one] using
    (Matrix.PosDef.one (n := Qubit) (R := ℂ)).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.mpr hUnit)

private def clockAt (ctx : QuantumContext B) (c : Qubit) : Matter := ctx.LA c ⊗ₖ ctx.LB c

private theorem clock_conjugate_block (ctx : QuantumContext B) (n : ℕ)
    (W : Gate B) (r s : Label B) :
    matterBlock ((sharedTemporalOp ctx.LA ctx.LB ^ n)ᴴ * W *
      sharedTemporalOp ctx.LA ctx.LB ^ n) s r =
      (clockAt ctx s.1 ^ n)ᴴ * matterBlock W s r * clockAt ctx r.1 ^ n := by
  have hLeft (t : Label B) :
      matterBlock ((sharedTemporalOp ctx.LA ctx.LB ^ n)ᴴ * W) s t =
        (clockAt ctx s.1 ^ n)ᴴ * matterBlock W s t := by
    rw [matterBlock_mul, Finset.sum_eq_single s]
    · rw [matterBlock_adjoint, temporal_pow_block, if_pos rfl]
      rfl
    · intro i _ hi
      rw [matterBlock_adjoint, temporal_pow_block, if_neg hi, Matrix.conjTranspose_zero, Matrix.zero_mul]
    · simp
  rw [matterBlock_mul, Finset.sum_eq_single r]
  · rw [hLeft, temporal_pow_block, if_pos rfl]
    rfl
  · intro j _ hj
    rw [temporal_pow_block, if_neg hj, Matrix.mul_zero]
  · simp

private theorem clock_pow_mem (ctx : QuantumContext B) (k : ℕ) : ctx.T ^ k ∈ ctx.G := by
  induction k with
  | zero => simpa only [pow_zero] using ctx.hG_one
  | succ k ih => rw [pow_succ]; exact ctx.hG_mul _ ih _ ctx.hT_mem

private theorem order_block_mem (ctx : QuantumContext B) (W : Gate B) (hW : W ∈ ctx.G)
    (r s : Label B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit r s)) :
    matterBlock (Wᴴ * outputOrderSign Prod.fst * W) s r ∈ orderKernelSpan ctx := by
  rw [← orderEffectOnProbe_matUnit]
  exact Submodule.subset_span ⟨(⟨W, hW⟩, ⟨matUnit r s, hX⟩), rfl⟩

private theorem clocked_order_blocks (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r s : Label B) (hrs : r ≠ s) (hOrder : r.1 = s.1) (hMissing : H s r = 0)
    (k : ℕ) (Q : Matter) (z : ℂ) (hz : z ≠ 0)
    (hBlock : matterBlock ((ctx.T ^ k)ᴴ * outputOrderSign Prod.fst * ctx.T ^ k) s r = z • Q) :
    Q + (clockAt ctx r.1)ᴴ * Q * clockAt ctx r.1 ∈ orderKernelSpan ctx := by
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit r s) := by
    apply (hk _).mpr
    refine ⟨fun i => ?_, by rwa [trace_mul_matUnit]⟩
    simp [matUnit, show ¬ (i = r ∧ i = s) from fun e => hrs (e.1.symm.trans e.2)]
  let W := ctx.T ^ k
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hW : W ∈ ctx.G := clock_pow_mem ctx k
  have hFirst := order_block_mem ctx W hW r s hX
  have hSecond := order_block_mem ctx (W * D) (ctx.hG_mul _ hW _ ctx.hD_mem) r s hX
  change matterBlock (Wᴴ * outputOrderSign Prod.fst * W) s r = z • Q at hBlock
  rw [hBlock] at hFirst
  have hEq : (W * D)ᴴ * outputOrderSign Prod.fst * (W * D) =
      Dᴴ * (Wᴴ * outputOrderSign Prod.fst * W) * D := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hConjugate := clock_conjugate_block ctx 1 (Wᴴ * outputOrderSign Prod.fst * W) r s
  simp only [pow_one] at hConjugate
  rw [hEq, hConjugate, ← hOrder, hBlock, Matrix.mul_smul, Matrix.smul_mul] at hSecond
  simpa only [smul_smul, inv_mul_cancel₀ hz, one_smul] using (orderKernelSpan ctx).add_mem
    ((orderKernelSpan ctx).smul_mem z⁻¹ hFirst) ((orderKernelSpan ctx).smul_mem z⁻¹ hSecond)

/-- In the IG frame, a rank-one factor at a missing same-order edge gives
an explicit positive-definite witness when the actual clock turns its ray. -/
theorem ctx_ig_posDef_orderKernelSpan_of_turned_rankOne (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r s : Label B) (hrs : r ≠ s) (hOrder : r.1 = s.1) (hMissing : H s r = 0)
    (k : ℕ) (v : Qubit → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hBlock : matterBlock ((ctx.T ^ k)ᴴ * outputOrderSign Prod.fst * ctx.T ^ k) s r =
      z • (Matrix.vecMulVec (star v) v ⊗ₖ (1 : QMat)))
    (hTurn : v 0 * (v ᵥ* ctx.LA r.1) 1 - v 1 * (v ᵥ* ctx.LA r.1) 0 ≠ 0) :
    ∃ M ∈ orderKernelSpan ctx, M.PosDef := by
  let P := covectorGram v
  have hMem := clocked_order_blocks ctx H hk r s hrs hOrder hMissing k (P ⊗ₖ (1 : QMat)) z hz hBlock
  have hRotate : (clockAt ctx r.1)ᴴ * (P ⊗ₖ (1 : QMat)) * clockAt ctx r.1 =
      covectorGram (v ᵥ* ctx.LA r.1) ⊗ₖ (1 : QMat) := by
    simp only [clockAt, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      (ctx.hLB_unit r.1).1, P, covectorGram_rotate]
  rw [hRotate, ← Matrix.add_kronecker] at hMem
  exact ⟨_, hMem, (covectorGram_add_rotate_posDef v _ hTurn).kronecker Matrix.PosDef.one⟩

/-- Site exchange gives a positive-definite witness for the GI frame. -/
theorem ctx_gi_posDef_orderKernelSpan_of_turned_rankOne (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r s : Label B) (hrs : r ≠ s) (hOrder : r.1 = s.1) (hMissing : H s r = 0)
    (k : ℕ) (v : Qubit → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hBlock : matterBlock ((ctx.T ^ k)ᴴ * outputOrderSign Prod.fst * ctx.T ^ k) s r =
      z • ((1 : QMat) ⊗ₖ Matrix.vecMulVec (star v) v))
    (hTurn : v 0 * (v ᵥ* ctx.LB r.1) 1 - v 1 * (v ᵥ* ctx.LB r.1) 0 ≠ 0) :
    ∃ M ∈ orderKernelSpan ctx, M.PosDef := by
  let P := covectorGram v
  have hMem := clocked_order_blocks ctx H hk r s hrs hOrder hMissing k ((1 : QMat) ⊗ₖ P) z hz hBlock
  have hRotate : (clockAt ctx r.1)ᴴ * ((1 : QMat) ⊗ₖ P) * clockAt ctx r.1 =
      (1 : QMat) ⊗ₖ covectorGram (v ᵥ* ctx.LB r.1) := by
    simp only [clockAt, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      (ctx.hLA_unit r.1).1, P, covectorGram_rotate]
  rw [hRotate, ← Matrix.kronecker_add] at hMem
  exact ⟨_, hMem, Matrix.PosDef.one.kronecker (covectorGram_add_rotate_posDef v _ hTurn)⟩

/-- A clock-turned rank-one backward block closes the native threshold in
both site orientations, with no restriction on the preparation rank. -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_turned_rankOne
    (m : Model) (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r s : Label B) (hrs : r ≠ s) (hOrder : r.1 = s.1) (hMissing : H s r = 0)
    (k : ℕ) (v : Qubit → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hGeometry :
      (matterBlock ((ctx.T ^ k)ᴴ * outputOrderSign Prod.fst * ctx.T ^ k) s r =
          z • (Matrix.vecMulVec (star v) v ⊗ₖ (1 : QMat)) ∧
        v 0 * (v ᵥ* ctx.LA r.1) 1 - v 1 * (v ᵥ* ctx.LA r.1) 0 ≠ 0) ∨
      (matterBlock ((ctx.T ^ k)ᴴ * outputOrderSign Prod.fst * ctx.T ^ k) s r =
          z • ((1 : QMat) ⊗ₖ Matrix.vecMulVec (star v) v) ∧
        v 0 * (v ᵥ* ctx.LB r.1) 1 - v 1 * (v ᵥ* ctx.LB r.1) 0 ≠ 0)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hWitness : ∃ M ∈ orderKernelSpan ctx, M.PosDef := by
    rcases hGeometry with ⟨hBlock, hTurn⟩ | ⟨hBlock, hTurn⟩
    · exact ctx_ig_posDef_orderKernelSpan_of_turned_rankOne ctx H hk r s hrs hOrder hMissing
        k v z hz hBlock hTurn
    · exact ctx_gi_posDef_orderKernelSpan_of_turned_rankOne ctx H hk r s hrs hOrder hMissing
        k v z hz hBlock hTurn
  obtain ⟨M, hMem, hPos⟩ := hWitness
  exact quantum_strict_b2_r2_iggi_cross_not_gie_of_posDef_orderKernelSpan m ctx M hMem hPos

private theorem psd_mul_zero_of_trace_zero (P Q : Matter) (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) (hZero : (P * Q).trace = 0) : P * Q = 0 := by
  obtain ⟨L, hL⟩ : ∃ L : Matter, P = Lᴴ * L :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  obtain ⟨S, hS⟩ : ∃ S : Matter, Q = Sᴴ * S :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  have hTrace : ((L * Sᴴ) * (L * Sᴴ)ᴴ).trace = 0 := by
    calc
      _ = ((L * (Sᴴ * S)) * Lᴴ).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (P * Q).trace := by
        rw [← hS, hL, Matrix.trace_mul_comm (L * Q) Lᴴ, Matrix.mul_assoc]
      _ = 0 := hZero
  have hGram := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hTrace
  rw [hL, hS, Matrix.mul_assoc Lᴴ, ← Matrix.mul_assoc L Sᴴ, hGram,
    Matrix.zero_mul, Matrix.mul_zero]

private theorem clocked_slice_commute_of_zero (ctx : QuantumContext B) (c : Qubit)
    (Q : QMat) (hQ : Q.IsHermitian) (n : ℕ)
    (hZero : ((1 : QMat) ⊗ₖ Q) * clockedMatter ctx c c n = 0) (i j : Qubit) :
    Commute (ctx.LB c ^ n * siteBSlice ctx.ω.matrix i j * (ctx.LB c ^ n)ᴴ) Q := by
  let A := ctx.LA c ^ n
  let U := ctx.LB c ^ n
  let E : Matter := (1 : QMat) ⊗ₖ U
  let F : Matter := A ⊗ₖ (1 : QMat)
  let P : Matter := (1 : QMat) ⊗ₖ Q
  let Ω := E * ctx.ω.matrix * Eᴴ
  have hEQ : clockedMatter ctx c c n = F * Ω * Fᴴ := by
    rw [clockedMatter, two_qubit_kronecker_pow]
    have he : A ⊗ₖ U = F * E := by simp [F, E, ← Matrix.mul_kronecker_mul]
    change (A ⊗ₖ U) * ctx.ω.matrix * (A ⊗ₖ U)ᴴ = _
    rw [he, Matrix.conjTranspose_mul]
    simp only [Ω, Matrix.mul_assoc]
  have hUnit : Fᴴ * F = 1 := by
    simp only [F, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_kronecker_one,
      A, local_power_adjoint_mul _ (ctx.hLA_unit c).1 n]
  have hComm : P * F = F * P := by
    simp [P, F, ← Matrix.mul_kronecker_mul]
  change P * clockedMatter ctx c c n = 0 at hZero
  have hSand : Fᴴ * (P * clockedMatter ctx c c n) * F = Fᴴ * (0 : Matter) * F :=
    congrArg (fun M : Matter => Fᴴ * M * F) hZero
  have hForm : Fᴴ * (P * (F * Ω * Fᴴ)) * F = P * Ω := by
    calc
      _ = (Fᴴ * F) * (P * Ω) * (Fᴴ * F) := by
        have hs : P * (F * Ω * Fᴴ) = F * (P * Ω) * Fᴴ := by
          calc
            _ = (P * F) * Ω * Fᴴ := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hComm, Matrix.mul_assoc F P Ω]
        rw [hs]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUnit, Matrix.one_mul, Matrix.mul_one]
  rw [hEQ, hForm, Matrix.mul_zero, Matrix.zero_mul] at hSand
  have hRight : Ω * P = 0 := by
    have hAdj := congrArg Matrix.conjTranspose hSand
    simpa only [Ω, P, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
      ctx.ω.positive.isHermitian.eq, hQ.eq, Matrix.conjTranspose_zero,
      Matrix.mul_assoc] using hAdj
  have hSlice : siteBSlice Ω i j = U * siteBSlice ctx.ω.matrix i j * Uᴴ := by
    simpa only [Ω, E, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] using
      siteBSlice_active U Uᴴ ctx.ω.matrix i j
  have hLeftSlice := siteBSlice_active Q (1 : QMat) Ω i j
  rw [Matrix.one_kronecker_one, Matrix.mul_one, show (1 : QMat) ⊗ₖ Q = P from rfl,
    hSand, hSlice, Matrix.mul_one] at hLeftSlice
  have hRightSlice := siteBSlice_active (1 : QMat) Q Ω i j
  rw [Matrix.one_kronecker_one, Matrix.one_mul, show (1 : QMat) ⊗ₖ Q = P from rfl,
    hRight, hSlice, Matrix.one_mul] at hRightSlice
  exact hRightSlice.symm.trans hLeftSlice

/-- The order-span trace law excludes every nonzero one-sided positive
semidefinite block on a missing same-order edge when that site's
same-order clock slices have dimension at least three. In particular the
statement also covers a rank-one factor fixed by the local clock. -/
theorem ctx_false_of_oneSided_psd_orderBlock (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r s : Label B) (hrs : r ≠ s) (hOrder : r.1 = s.1) (hMissing : H s r = 0)
    (hRank : 3 ≤ Module.finrank ℂ (matterClockSliceSubspace ctx r.1 r.1))
    (W : Gate B) (hW : W ∈ ctx.G) (Q : QMat) (hQ : Q.PosSemidef) (hQ0 : Q ≠ 0)
    (z : ℂ) (hz : z ≠ 0)
    (hBlock : matterBlock (Wᴴ * outputOrderSign Prod.fst * W) s r = z • ((1 : QMat) ⊗ₖ Q)) :
    False := by
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit r s) := by
    refine (hk _).mpr ⟨fun i => ?_, by rwa [trace_mul_matUnit]⟩
    simp [matUnit, show ¬ (i = r ∧ i = s) from fun e => hrs (e.1.symm.trans e.2)]
  let P : Matter := (1 : QMat) ⊗ₖ Q
  have hTrace (n : ℕ) : (P * clockedMatter ctx r.1 r.1 n).trace = 0 := by
    let D : Gate B := sharedTemporalOp ctx.LA ctx.LB ^ n
    have hMem := order_block_mem ctx (W * D) (ctx.hG_mul _ hW _ (temporal_power_mem ctx n)) r s hX
    have hEq : (W * D)ᴴ * outputOrderSign Prod.fst * (W * D) =
        Dᴴ * (Wᴴ * outputOrderSign Prod.fst * W) * D := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have ht := ctx_orderKernelSpan_trace_zero ctx hMem
    rw [hEq, clock_conjugate_block, ← hOrder, hBlock, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at ht
    have hZero := (mul_eq_zero.mp ht).resolve_left hz
    change (ctx.ω.matrix * ((clockAt ctx r.1 ^ n)ᴴ * P * clockAt ctx r.1 ^ n)).trace = 0 at hZero
    rw [clockedMatter]
    change (P * ((clockAt ctx r.1 ^ n) * ctx.ω.matrix * (clockAt ctx r.1 ^ n)ᴴ)).trace = 0
    calc
      _ = (((clockAt ctx r.1 ^ n)ᴴ * P * clockAt ctx r.1 ^ n) * ctx.ω.matrix).trace := by
        rw [← Matrix.mul_assoc P, Matrix.trace_mul_cycle]
        simp only [Matrix.mul_assoc]
      _ = _ := (Matrix.trace_mul_comm _ _).trans hZero
  have hKill (n : ℕ) : P * clockedMatter ctx r.1 r.1 n = 0 :=
    psd_mul_zero_of_trace_zero _ _ (Matrix.PosSemidef.one.kronecker hQ)
      (ctx.ω.positive.mul_mul_conjTranspose_same _) (hTrace n)
  let F : QMat →ₗ[ℂ] QMat := LinearMap.mulRight ℂ Q - LinearMap.mulLeft ℂ Q
  have hLe : matterClockSliceSubspace ctx r.1 r.1 ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,i,j⟩,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr
      (clocked_slice_commute_of_zero ctx r.1 Q hQ.isHermitian n (hKill n) i j).eq)
  obtain ⟨μ, hScalar⟩ := clockSlicesScalarCommutant_of_finrank_ge_three _ hRank Q
    (fun S hS => sub_eq_zero.mp (LinearMap.mem_ker.mp (hLe hS)))
  have hμ : μ ≠ 0 := fun h => hQ0 (by rw [hScalar, h, zero_smul])
  have hz0 := hTrace 0
  simp only [clockedMatter, pow_zero, Matrix.one_mul, Matrix.conjTranspose_one,
    P, hScalar, Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.smul_mul,
    Matrix.trace_smul, ctx.ω.trace_one, smul_eq_mul, mul_one] at hz0
  exact hμ hz0

/-- A one-sided semidefinite backward block excludes the native threshold
in either matter frame. The tested clock slice rank is on the site carrying
that block, independently of the rank of the whole preparation. -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_oneSided_psd_orderBlock
    (m : Model) (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r s : Label B) (hrs : r ≠ s) (hOrder : r.1 = s.1) (hMissing : H s r = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (Q : QMat) (hQ : Q.PosSemidef) (hQ0 : Q ≠ 0)
    (z : ℂ) (hz : z ≠ 0)
    (hGeometry :
      (3 ≤ Module.finrank ℂ (matterClockSliceSubspace ctx r.1 r.1) ∧
        matterBlock (Wᴴ * outputOrderSign Prod.fst * W) s r = z • ((1 : QMat) ⊗ₖ Q)) ∨
      (3 ≤ Module.finrank ℂ (matterClockSliceSubspace ctx.swap r.1 r.1) ∧
        matterBlock (Wᴴ * outputOrderSign Prod.fst * W) s r = z • (Q ⊗ₖ (1 : QMat)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  exfalso
  rcases hGeometry with ⟨hRank, hBlock⟩ | ⟨hRank, hBlock⟩
  · exact ctx_false_of_oneSided_psd_orderBlock ctx H hk r s hrs hOrder hMissing hRank
      W hW Q hQ hQ0 z hz hBlock
  · let Z : Gate B := outputOrderSign Prod.fst
    have hZ : swapWholeMatrix Z = Z := by
      ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
      simp [Z, swapWholeMatrix, swapWholeEquiv, outputOrderSign, Matrix.diagonal_apply,
        and_comm]
    have hMem : swapWholeMatrix W ∈ ctx.swap.G := by
      change swapWholeMatrix (swapWholeMatrix W) ∈ ctx.G
      rwa [swapWholeMatrix_involutive]
    have hSwap : matterBlock ((swapWholeMatrix W)ᴴ * Z * swapWholeMatrix W) s r =
        z • ((1 : QMat) ⊗ₖ Q) := by
      rw [← swapWholeMatrix_conjTranspose, ← hZ, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
      change swapPathMatrix (matterBlock (Wᴴ * Z * W) s r) = _
      change matterBlock (Wᴴ * Z * W) s r = z • (Q ⊗ₖ (1 : QMat)) at hBlock
      rw [hBlock]
      change z • swapPathMatrix (Q ⊗ₖ (1 : QMat)) = _
      rw [swapPathMatrix_kronecker]
    exact ctx_false_of_oneSided_psd_orderBlock ctx.swap H
      (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X))
      r s hrs hOrder hMissing hRank _ hMem Q hQ hQ0 z hz hSwap

/-- All thin-site letters route each joint thin-qubit and mediator row to
at most one input. Distinct thin-qubit rows can use different mediator routes. -/
def ThinSiteRowRouting (word : List (LocalLetter B)) : Prop :=
  ∀ g : SiteGate B, LocalLetter.siteA g ∈ word →
    ∃ src : Qubit × Label B → Qubit × Label B,
      ∀ p q, q ≠ src p → g p q = 0

private def RoutedRows (W : Gate B) : Prop :=
  ∃ src : Qubit × Label B → Qubit × Label B,
    ∀ p q : Whole (Label B), (q.1.1, q.2) ≠ src (p.1.1, p.2) → W p q = 0

omit [Nonempty B] in
private theorem routedRows_mul {U V : Gate B} (hU : RoutedRows U) (hV : RoutedRows V) :
    RoutedRows (U * V) := by
  obtain ⟨f, hf⟩ := hU
  obtain ⟨g, hg⟩ := hV
  refine ⟨g ∘ f, fun p q hq => ?_⟩
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : (j.1.1, j.2) = f (p.1.1, p.2)
  · rw [hg j q (by rw [hj]; exact hq), mul_zero]
  · rw [hf p j hj, zero_mul]

omit [Nonempty B] in
private theorem routedRows_circuit (word : List (LocalLetter B))
    (hRoute : ∀ l ∈ word, RoutedRows l.toMatrix) : RoutedRows (localCircuit word) := by
  induction word with
  | nil =>
    exact ⟨id, fun p q h => Matrix.one_apply_ne (fun e => h (e ▸ rfl))⟩
  | cons l s ih =>
    exact routedRows_mul (ih (fun u hu => hRoute u (List.mem_cons_of_mem _ hu)))
      (hRoute l List.mem_cons_self)

omit [Nonempty B] in
private theorem routedRows_kernel (ω : Matter) (W : Gate B) (hRoute : RoutedRows W)
    (i j : Label B) (hij : i ≠ j) : InQuantumShadowKernel ω W (matUnit i j) := by
  obtain ⟨f, hf⟩ := hRoute
  constructor
  · intro r
    rw [population_single, Matrix.trace]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hj : j = (f (p.1,r)).2
    · have hZero : (∑ a : Path, matterBlock W r i p a * ω a q) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        change W (p,r) (a,i) * ω a q = 0
        rw [hf _ _ (fun e => hij ((congrArg Prod.snd e).trans hj.symm)), zero_mul]
      rw [hZero, zero_mul]
    · have hZero : matterBlock W r j p q = 0 :=
        hf (p,r) (q,j) (fun e => hj (congrArg Prod.snd e))
      rw [hZero, star_zero, mul_zero]
  · intro a
    rw [trace_orderProj_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [matUnit, show ¬ ((a,b) = i ∧ (a,b) = j) from fun e => hij (e.1.symm.trans e.2)]

/-- Cross-order IG is impossible for a row-routed thin-site alphabet.
Full-site row routing is derived from the full-site clock rank and signed
admission. The thin-site row choices may depend on the thin-qubit bit. -/
theorem ctx_ig_cross_false_of_thinSiteRowRouting
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G) (hThin : ThinSiteRowRouting word) : False := by
  have hRoute : RoutedRows ctx.T := by
    rw [← hT]
    apply routedRows_circuit
    intro l hl
    cases l with
    | siteA g =>
      obtain ⟨f, hf⟩ := hThin g hl
      refine ⟨f, ?_⟩
      rintro ⟨⟨a,b⟩,r⟩ ⟨⟨c,d⟩,i⟩ hh
      simp [LocalLetter.toMatrix, hf (a,r) (c,i) hh]
    | siteB g =>
      obtain ⟨V, U, hV, _, rfl, hMono⟩ :=
        ctx_IG_full_siteB_monomial ctx H hH hd hk hFull hr x y hx hy he g (hMem _ hl)
      obtain ⟨f, hf⟩ := scalar_monomial_perm V hV.1 hMono
      refine ⟨fun p => (p.1, f.symm p.2), ?_⟩
      rintro ⟨⟨a,b⟩,r⟩ ⟨⟨c,d⟩,i⟩ hh
      by_cases hac : a = c
      · subst c
        have hv : V r i = 0 := by
          by_contra hn
          have heq := (hf r i).mp hn
          apply hh
          simp [heq]
        simp [LocalLetter.toMatrix, diagFactor_apply, hv]
      · simp [LocalLetter.toMatrix, hac]
  have hne : y ≠ x := by
    intro e
    have ho := congrArg Prod.fst e
    rw [hx, hy] at ho
    exact (by decide : (1 : Qubit) ≠ 0) ho
  apply he
  simpa only [trace_mul_matUnit] using ((hk _).mp (routedRows_kernel _ _ hRoute y x hne)).2

/-- The row-routing family is excluded in either IG/GI orientation for
all finite nonempty buses and all source ranks. -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_thinSiteRowRouting
    (m : Model) (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hProfile :
      ((∀ a b, matterClockSliceSubspace ctx a b = ⊤) ∧
        7 ≤ Module.finrank ℂ (crossRectangleImage ctx) ∧ ThinSiteRowRouting word) ∨
      ((∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤) ∧
        7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap) ∧
        ThinSiteRowRouting (word.map LocalLetter.swap))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  exfalso
  rcases hProfile with ⟨hFull, hr, hThin⟩ | ⟨hFull, hr, hThin⟩
  · exact ctx_ig_cross_false_of_thinSiteRowRouting ctx H hH hd hk hFull hr x y hx hy he
      word hT hMem hThin
  · obtain ⟨hT', hMem'⟩ := swap_word ctx word hT hMem
    exact ctx_ig_cross_false_of_thinSiteRowRouting ctx.swap H hH hd
      (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)) hFull hr x y hx hy he
      _ hT' hMem' hThin

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIPosDef
