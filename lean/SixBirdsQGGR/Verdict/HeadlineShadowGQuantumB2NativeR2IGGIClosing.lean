import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIFinal

/-! Prepared overlaps and the forward order reflection in the strict cross-order case. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIClosing

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR2IGGIComplete HeadlineShadowGQuantumB2NativeR2IGGIFinal

open private matterBlock matterBlock_mul from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private matterBlock_adjoint from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private faithful_terminal_overlap_clock_trace_zero overlap_zero_of_clock_moments
  phase_zero_of_column_population from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIFinal
open private labelProj compressedEffect_as_weighted_sum from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master
open private physicalSign physicalSign_injective from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedFinish

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Every label incident to the strict phase has two distinct arms with
nonzero overlap on the actual preparation support. -/
theorem ctx_phase_requires_prepared_overlap (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (P : Matter) (hP : P.IsHermitian) (hIdem : P * P = P)
    (hSupport : ctx.ω.matrix * P = ctx.ω.matrix)
    (i j : Label B) (hij : i ≠ j) (he : H i j ≠ 0) :
    ∃ r s : Label B, r ≠ s ∧
      (matterBlock ctx.T r i * P) * (matterBlock ctx.T s i * P)ᴴ ≠ 0 := by
  by_contra! hOrth
  apply he (ctx_phase_zero_of_prepared_projection_gram_column ctx H hk
    P hP hIdem hSupport i j hij ?_)
  intro r
  let A (s : Label B) := matterBlock ctx.T s i
  let C (s : Label B) := A s * P
  have hCol : ∑ s, (A s)ᴴ * A s = (1 : Matter) := by
    have h := congrArg (fun W => matterBlock W i i) (ctx.hG_unit _ ctx.hT_mem).1
    change matterBlock (ctx.Tᴴ * ctx.T) i i = matterBlock 1 i i at h
    rw [matterBlock_mul] at h
    simp_rw [matterBlock_adjoint] at h
    change (∑ s, (A s)ᴴ * A s) = matterBlock 1 i i at h
    rw [h]
    ext a b
    simp [matterBlock, Matrix.one_apply]
  have hPrep : ∑ s, (C s)ᴴ * C s = P := by
    calc
      _ = P * (∑ s, (A s)ᴴ * A s) * P := by
        simp only [C, Matrix.conjTranspose_mul, hP.eq, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.mul_assoc]
      _ = P := by rw [hCol, Matrix.mul_one, hIdem]
  have hFix : C r * P = C r := by
    change (A r * P) * P = A r * P
    rw [Matrix.mul_assoc, hIdem]
  have hTrio : C r * (C r)ᴴ * C r = C r := by
    have hh : (∑ s, (C r * (C s)ᴴ) * C s) = C r := by
      simpa only [Matrix.mul_sum, Matrix.mul_assoc, hFix] using
        congrArg (fun M : Matter => C r * M) hPrep
    rw [Finset.sum_eq_single r] at hh
    · exact hh
    · intro s _ hs
      rw [show C r * (C s)ᴴ = 0 from hOrth r s hs.symm, Matrix.zero_mul]
    · simp
  change (C r * (C r)ᴴ) * (C r * (C r)ᴴ) = C r * (C r)ᴴ
  rw [← Matrix.mul_assoc, hTrio]

open private population_single from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIComplete

/-- Each row detecting an off-diagonal population has a nonzero
density-weighted overlap with a distinct row in the same physical order. -/
theorem ctx_nonzero_population_requires_same_order_weighted_overlap
    (ctx : QuantumContext B) (A : Matter) (hA : A.IsHermitian)
    (f : Label B → ℂ) (hf : ∀ i, star (f i) = f i)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      A ⊗ₖ Matrix.diagonal f)
    (r i j : Label B) (hij : i ≠ j)
    (hPop : (compressedEffect ctx.ω.matrix ctx.T r * matUnit j i).trace ≠ 0) :
    ∃ s : Label B, r ≠ s ∧ r.1 = s.1 ∧
      matterBlock ctx.T r i * ctx.ω.matrix * (matterBlock ctx.T s i)ᴴ ≠ 0 := by
  let L (s : Label B) := matterBlock ctx.T s i
  let V (s : Label B) := matterBlock ctx.T s j
  have hExists : ∃ s : Label B, r ≠ s ∧ L r * ctx.ω.matrix * (L s)ᴴ ≠ 0 := by
    by_contra! hOrth
    have hCol : ∑ s, (L s)ᴴ * V s = 0 := by
      have hh := congrArg (fun W => matterBlock W i j) (ctx.hG_unit _ ctx.hT_mem).1
      change matterBlock (ctx.Tᴴ * ctx.T) i j = matterBlock 1 i j at hh
      rw [matterBlock_mul] at hh
      simp_rw [matterBlock_adjoint] at hh
      change (∑ s, (L s)ᴴ * V s) = matterBlock 1 i j at hh
      rw [hh]
      ext p q
      simp [matterBlock, hij]
    have hSum : (∑ s, (L r * ctx.ω.matrix * (L s)ᴴ) * V s) = 0 := by
      simpa only [Matrix.mul_sum, Matrix.mul_assoc, Matrix.mul_zero] using
        congrArg (fun M : Matter => (L r * ctx.ω.matrix) * M) hCol
    rw [Finset.sum_eq_single r] at hSum
    · obtain ⟨Q,hQ⟩ : ∃ Q : Matter, ctx.ω.matrix = Qᴴ * Q :=
        CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ctx.ω.positive.nonneg
      let F := L r * Qᴴ
      have hGram : F * Fᴴ = L r * ctx.ω.matrix * (L r)ᴴ := by
        rw [hQ]
        simp only [F, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      have hF : Fᴴ * V r = 0 :=
        (Matrix.self_mul_conjTranspose_mul_eq_zero F (V r)).mp (by rw [hGram]; exact hSum)
      have hZero : ctx.ω.matrix * ((L r)ᴴ * V r) = 0 := by
        rw [hQ, Matrix.mul_assoc]
        have hStep : Q * ((L r)ᴴ * V r) = 0 := by
          simpa only [F, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc] using hF
        rw [hStep, Matrix.mul_zero]
      apply hPop
      rw [population_single, Matrix.trace_mul_cycle]
      change (((L r)ᴴ * V r) * ctx.ω.matrix).trace = 0
      rw [Matrix.trace_mul_comm, hZero, Matrix.trace_zero]
    · intro s _ hs
      rw [hOrth s hs.symm, Matrix.zero_mul]
    · simp
  obtain ⟨s,hrs,hNonzero⟩ := hExists
  exact ⟨s,hrs,ctx_terminal_weighted_overlap_same_order ctx A hA f hf hCompare
    i r s hNonzero,hNonzero⟩

private def forwardOrderReflection (ctx : QuantumContext B) : Gate B :=
  ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ

private theorem forward_order_block (ctx : QuantumContext B) (r s : Label B) :
    matterBlock (forwardOrderReflection ctx) r s =
      ∑ i, physicalSign i.1 • (matterBlock ctx.T r i * (matterBlock ctx.T s i)ᴴ) := by
  rw [forwardOrderReflection, matterBlock_mul]
  simp_rw [matterBlock_adjoint]
  apply Finset.sum_congr rfl
  intro i _
  have hh : matterBlock (ctx.T * outputOrderSign Prod.fst) r i =
      physicalSign i.1 • matterBlock ctx.T r i := by
    ext a b
    simp only [matterBlock, Matrix.submatrix_apply, outputOrderSign,
      Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, physicalSign]
    exact mul_comm _ _
  rw [hh, Matrix.smul_mul]

private theorem cross_population_zero_of_forward_order_commute
    (ctx : QuantumContext B) (k i j : Label B) (hij : i.1 ≠ j.1)
    (hForward : Commute (forwardOrderReflection ctx) (labelProj k)) :
    compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
  let Z : Gate B := outputOrderSign Prod.fst
  let E : Gate B := labelProj k
  let Ω : Gate B := ctx.ω.matrix ⊗ₖ (1 : BusMat B)
  have hu := ctx.hG_unit _ ctx.hT_mem
  have hMove : Commute Z (ctx.Tᴴ * E * ctx.T) := by
    have he := congrArg (fun X : Gate B => ctx.Tᴴ * X * ctx.T) hForward.eq
    change ctx.Tᴴ * ((ctx.T * Z * ctx.Tᴴ) * E) * ctx.T =
      ctx.Tᴴ * (E * (ctx.T * Z * ctx.Tᴴ)) * ctx.T at he
    calc
      _ = ctx.Tᴴ * ((ctx.T * Z * ctx.Tᴴ) * E) * ctx.T := by
        simp only [← Matrix.mul_assoc, hu.1, Matrix.one_mul]
      _ = ctx.Tᴴ * (E * (ctx.T * Z * ctx.Tᴴ)) * ctx.T := he
      _ = _ := by simp only [Matrix.mul_assoc, hu.1, Matrix.mul_one]
  have hΩ : Commute Z Ω := by
    show Z * Ω = Ω * Z
    ext ⟨p,u⟩ ⟨q,v⟩
    by_cases h : u = v
    · subst v
      simp [Z, Ω, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.kroneckerMap_apply, mul_comm]
    · simp [Z, Ω, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.kroneckerMap_apply, h]
  have hWeighted := hMove.mul_right hΩ
  rw [compressedEffect_as_weighted_sum]
  apply Finset.sum_eq_zero
  intro p _
  have h := congrFun (congrFun hWeighted.eq (p,i)) (p,j)
  let a := (ctx.Tᴴ * E * ctx.T * Ω) (p,i) (p,j)
  have hSign : physicalSign i.1 * a = physicalSign j.1 * a := by
    rw [mul_comm (physicalSign j.1)]
    simpa only [Z, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.diagonal_apply_eq, physicalSign, a] using h
  exact (mul_eq_zero.mp (show (physicalSign i.1 - physicalSign j.1) * a = 0 by
    rw [sub_mul, hSign, sub_self])).resolve_left
      (sub_ne_zero.mpr (fun h => hij (physicalSign_injective h)))

private theorem forward_order_commutes_label (ctx : QuantumContext B)
    (hDiag : ∀ r s, r ≠ s → matterBlock (forwardOrderReflection ctx) r s = 0)
    (k : Label B) : Commute (forwardOrderReflection ctx) (labelProj k) := by
  have hE : labelProj k =
      Matrix.diagonal fun z : Whole (Label B) => if z.2 = k then (1 : ℂ) else 0 := by
    ext ⟨a,r⟩ ⟨b,s⟩
    simp only [labelProj, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply,
      Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases h : a = b
    · subst b
      by_cases hrs : r = s
      · subst s
        by_cases hr : r = k <;> simp [hr, Ne.symm]
      · by_cases hr : r = k
        · subst r
          simp [hrs]
        · simp [hrs, Ne.symm hr]
    · simp [h]
  show forwardOrderReflection ctx * labelProj k = labelProj k * forwardOrderReflection ctx
  rw [hE]
  ext ⟨a,r⟩ ⟨b,s⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hrs : r = s
  · subst s
    exact mul_comm _ _
  · have hh := congrFun (congrFun (hDiag r s hrs) a) b
    change forwardOrderReflection ctx (a,r) (b,s) = 0 at hh
    simp [hh]

/-- A faithful strict cross-order edge forces a nonzero same-order
off-diagonal block of the forward sign reflection invisible to every
reverse clock moment. This block is a single signed sum over all columns. -/
theorem ctx_faithful_cross_requires_clock_invisible_forward_order_block
    (ctx : QuantumContext B) (hω : IsUnit ctx.ω.matrix) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (hK : K.IsHermitian) (f : Label B → ℂ) (hf : ∀ i, star (f i) = f i)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label B) (hCross : x.1 ≠ y.1) (he : H x y ≠ 0) :
    ∃ r s : Label B, r ≠ s ∧ r.1 = s.1 ∧
      let F := matterBlock (ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ) r s
      F ≠ 0 ∧ ∀ n : ℕ, (clockedMatter ctx s.1 r.1 n * F).trace = 0 := by
  have hSome : ∃ r s : Label B, r ≠ s ∧
      matterBlock (forwardOrderReflection ctx) r s ≠ 0 := by
    by_contra! hDiag
    apply he (phase_zero_of_column_population ctx H hk x y
      (fun h => hCross (congrArg Prod.fst h)) ?_)
    intro k
    rw [trace_mul_matUnit]
    exact cross_population_zero_of_forward_order_commute ctx k x y hCross
      (forward_order_commutes_label ctx hDiag k)
  obtain ⟨r,s,hrs,hNonzero⟩ := hSome
  have hOrder : r.1 = s.1 := by
    by_contra hne
    apply hNonzero
    rw [forward_order_block]
    exact Finset.sum_eq_zero fun i _ => by
      rw [ctx_faithful_terminal_cross_order_overlap_zero ctx hω K hK f hf hCompare
        i r s hne, smul_zero]
  refine ⟨r,s,hrs,hOrder,hNonzero,fun n => ?_⟩
  change (clockedMatter ctx s.1 r.1 n * matterBlock (forwardOrderReflection ctx) r s).trace = 0
  rw [forward_order_block, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.mul_smul, Matrix.trace_smul,
    faithful_terminal_overlap_clock_trace_zero ctx hω H hk K f hCompare x y hCross he i r s hrs n,
    smul_zero]

/-- It suffices to test clock-span coverage for the aggregate forward order
blocks. Individual overlaps in different columns may lie outside the span. -/
theorem ctx_no_faithful_cross_of_forward_order_clock_span
    (ctx : QuantumContext B) (hω : IsUnit ctx.ω.matrix) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (hK : K.IsHermitian) (f : Label B → ℂ) (hf : ∀ i, star (f i) = f i)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hSpan : ∀ r s : Label B, r ≠ s → r.1 = s.1 →
      (matterBlock (ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ) r s)ᴴ ∈
        Submodule.span ℂ (Set.range (clockedMatter ctx s.1 r.1)))
    (x y : Label B) (hCross : x.1 ≠ y.1) : H x y = 0 := by
  by_contra he
  obtain ⟨r,s,hrs,hOrder,hNe,hMoment⟩ :=
    ctx_faithful_cross_requires_clock_invisible_forward_order_block ctx hω H hk K hK
      f hf hCompare x y hCross he
  exact hNe (overlap_zero_of_clock_moments ctx s.1 r.1 _ hMoment (hSpan r s hrs hOrder))

/-- The same row pair detected in the forward reflection is coupled in
some backward reflection beyond the first iterate. -/
theorem ctx_faithful_cross_requires_clock_blind_forward_and_backward_coupling
    (ctx : QuantumContext B) (hω : IsUnit ctx.ω.matrix) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (hK : K.IsHermitian) (f : Label B → ℂ) (hf : ∀ i, star (f i) = f i)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (x y : Label B) (hCross : x.1 ≠ y.1) (he : H x y ≠ 0) :
    ∃ r s : Label B, r ≠ s ∧ r.1 = s.1 ∧
      (let F := matterBlock (ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ) r s
       F ≠ 0 ∧ ∀ n : ℕ, (clockedMatter ctx s.1 r.1 n * F).trace = 0) ∧
      ∃ n : ℕ, 2 ≤ n ∧
        matterBlock ((ctx.Tᴴ ^ n) * outputOrderSign Prod.fst * (ctx.Tᴴ ^ n)ᴴ) r s ≠ 0 := by
  obtain ⟨r,s,hrs,hOrder,hNe,hMoment⟩ :=
    ctx_faithful_cross_requires_clock_invisible_forward_order_block ctx hω H hk K hK
      f hf hCompare x y hCross he
  refine ⟨r,s,hrs,hOrder,⟨hNe,hMoment⟩,?_⟩
  let Z : Gate B := outputOrderSign Prod.fst
  let L : Gate B →ₗ[ℂ] Matter :=
    { toFun := fun W => matterBlock W r s
      map_add' := fun W V => by rfl
      map_smul' := fun c W => by rfl }
  have hu := ctx.hG_unit _ ctx.hT_mem
  have hBack : ∃ n : ℕ, matterBlock ((ctx.Tᴴ ^ n) * Z * (ctx.Tᴴ ^ n)ᴴ) r s ≠ 0 := by
    by_contra! hZero
    have hh := inverse_word_annihilation_of_forward_powers ctx.Tᴴ (1 : Gate B)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hu.1)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hu.2)
      L Z (fun n => by simpa only [Matrix.one_mul] using hZero n)
    exact hNe (by simpa only [Matrix.one_mul, Matrix.conjTranspose_conjTranspose] using hh)
  obtain ⟨n,hn⟩ := hBack
  refine ⟨n,?_,hn⟩
  have h0 : n ≠ 0 := by
    intro h
    subst n
    apply hn
    simp only [pow_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    ext a b
    simp [Z, outputOrderSign, matterBlock, hrs]
  have h1 : n ≠ 1 := by
    intro h
    subst n
    apply hn
    obtain ⟨Q,hQ⟩ := hω.exists_right_inv
    have hJ : reachedOrderReflection ctx = K ⊗ₖ Matrix.diagonal f := by
      have hh := congrArg (fun W : Gate B => W * (Q ⊗ₖ (1 : BusMat B))) hCompare
      simpa only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQ, Matrix.mul_one,
        Matrix.one_kronecker_one] using hh
    change matterBlock ((ctx.Tᴴ ^ 1) * Z * (ctx.Tᴴ ^ 1)ᴴ) r s = 0
    rw [pow_one, Matrix.conjTranspose_conjTranspose]
    change matterBlock (reachedOrderReflection ctx) r s = 0
    rw [hJ]
    ext a b
    simp [matterBlock, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hrs]
  omega

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIClosing
