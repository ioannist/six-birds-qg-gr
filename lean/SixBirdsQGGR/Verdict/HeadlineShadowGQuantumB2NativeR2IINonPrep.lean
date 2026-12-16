import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIApplicability

/-! Signed order normalization and rank-one terminal flattening in strict B2. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IINonPrep

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IIApplicability HeadlineShadowGQuantumB2NativeR2IIFinal
open HeadlineShadowGQuantumB2NativeR2IIFinish HeadlineShadowGQuantumB2NativeR2IIComplete

open private orderWeight outputOrderSign_tensor weighted_population_effects strict_order_independent
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIApplicability
open private single_conjugate_diag from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIComplete
open private commute_label_diagonal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIFinal

private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private theorem pullback_conjugate (U A : Gate B) (hU : Uᴴ * U = 1) :
    Uᴴ * (U * A * Uᴴ) * U = A := by
  calc
    _ = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]

private theorem single_sign_order_normalizing_square_false (ctx : QuantumContext B)
    (hStrict : ¬ IsDiagonalB1 ctx)
    (hPrepare : Commute ctx.T (ctx.ω.matrix ⊗ₖ (1 : BusMat B)))
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hSquare : (ctx.T ^ 2)ᴴ * outputOrderSign (M := Label B) Prod.fst * (ctx.T ^ 2) =
      (s : ℂ) • outputOrderSign (M := Label B) Prod.fst)
    (e : ℝ) (he : e = 1 ∨ e = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (e : ℂ) • (ctx.ω.matrix ⊗ₖ Matrix.diagonal f)) : False := by
  let Ω : Gate B := ctx.ω.matrix ⊗ₖ (1 : BusMat B)
  let Z : Gate B := outputOrderSign Prod.fst
  let F : Gate B := (1 : Matter) ⊗ₖ Matrix.diagonal f
  let T := ctx.T
  let J := Tᴴ * Z * T
  have hU : Tᴴ * T = 1 := (ctx.hG_unit _ ctx.hT_mem).1
  have hV : T * Tᴴ = 1 := (ctx.hG_unit _ ctx.hT_mem).2
  have hJ : J * Ω = (e : ℂ) • (Ω * F) := by
    simpa only [Ω, F, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      using hCompare
  have hReverse : J = (s : ℂ) • (T * Z * Tᴴ) := by
    have hSq : Tᴴ * J * T = (s : ℂ) • Z := by
      simpa only [T, J, Z, pow_two, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hSquare
    have h := congrArg (fun A : Gate B => T * A * Tᴴ) hSq
    have hBack : T * (Tᴴ * J * T) * Tᴴ = J := by
      calc
        _ = (T * Tᴴ) * J * (T * Tᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV, Matrix.one_mul, Matrix.mul_one]
    dsimp only at h
    rw [hBack, Matrix.mul_smul, Matrix.smul_mul] at h
    exact h
  have hPrep : T * Ω = Ω * T := hPrepare.eq
  have hAdjPrep : Tᴴ * Ω = Ω * Tᴴ := by
    have h := congrArg (fun A : Gate B => Tᴴ * A * Tᴴ) hPrep
    simpa only [Matrix.mul_assoc, hV, Matrix.mul_one, ← Matrix.mul_assoc Tᴴ T,
      hU, Matrix.one_mul] using h.symm
  have hLeft : Tᴴ * (J * Ω) * T = (s : ℂ) • (Z * Ω) := by
    rw [hReverse, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      _ = Tᴴ * (T * (Z * Ω) * Tᴴ) * T := by
        simp only [Matrix.mul_assoc, hAdjPrep]
      _ = _ := pullback_conjugate _ _ hU
  have hRight : Tᴴ * ((e : ℂ) • (Ω * F)) * T =
      (e : ℂ) • (Ω * (Tᴴ * F * T)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc Tᴴ Ω F, hAdjPrep]
    simp only [Matrix.mul_assoc]
  have hPull : Ω * (Tᴴ * F * T) = ((e * s : ℝ) : ℂ) • (Z * Ω) := by
    have h := congrArg (fun A : Gate B => Tᴴ * A * T) hJ
    change (Tᴴ * (J * Ω)) * T = (Tᴴ * ((e : ℂ) • (Ω * F))) * T at h
    rw [hLeft, hRight] at h
    have he2 : (e : ℂ) * (e : ℂ) = 1 := by rcases he with h | h <;> norm_num [h]
    simpa only [smul_smul, he2, one_smul, Complex.ofReal_mul] using
      (congrArg ((e : ℂ) • ·) h).symm
  have hSign : ∑ k : Label B, (f k).re • compressedEffect ctx.ω.matrix T k =
      (e * s) • Matrix.diagonal orderWeight := by
    have hfR (k : Label B) : ((f k).re : ℂ) = f k := by
      rcases hf k with h | h <;> simp [h]
    have hCast : (∑ k : Label B, (f k).re • compressedEffect ctx.ω.matrix T k) =
        ∑ k : Label B, f k • compressedEffect ctx.ω.matrix T k := by
      apply Finset.sum_congr rfl
      intro k _
      change ((f k).re : ℂ) • compressedEffect ctx.ω.matrix T k = _
      rw [hfR]
    rw [hCast]
    ext i j
    rw [weighted_population_effects]
    change (∑ p : Path, (Ω * (Tᴴ * F * T)) (p,i) (p,j)) = _
    rw [hPull, show Z = _ from outputOrderSign_tensor, show Ω = _ from rfl,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    change (∑ p : Path, (((e * s : ℝ) : ℂ) • (ctx.ω.matrix ⊗ₖ Matrix.diagonal orderWeight))
      (p,i) (p,j)) = (((e * s : ℝ) : ℂ) • Matrix.diagonal orderWeight) i j
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, ← Finset.mul_sum,
      ← Finset.sum_mul]
    change ((e * s : ℝ) : ℂ) * (ctx.ω.matrix.trace * Matrix.diagonal orderWeight i j) = _
    rw [ctx.ω.trace_one, one_mul]
  have hP : (orderProj (B := B) 0) =
      (1 / 2 : ℝ) • ((1 : BusMat B) + (e * s) • ((e * s) • Matrix.diagonal orderWeight)) := by
    have he2 : (e * s) * (e * s) = 1 := by
      rcases he with h | h <;> rcases hs with h' | h' <;> norm_num [h, h']
    rw [smul_smul, he2, one_smul]
    ext i j
    by_cases hi : i = j
    · subst j
      by_cases ho : i.1 = 0 <;> norm_num [orderProj, orderWeight, Matrix.diagonal_apply,
        Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, ho]
    · simp [orderProj, hi]
  apply strict_order_independent ctx hStrict (fun k => (1 / 2 : ℝ) * (1 + (e * s) * (f k).re))
  rw [hP, ← hSign, ← sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one T hU,
    Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul]
  conv_lhs => arg 2; arg 1; rw [← one_smul ℝ (compressedEffect ctx.ω.matrix T k)]
  rw [← add_smul, smul_smul]

/-- At flat rank two, a preparation-preserving terminal with a signed
order-normalizing square has diagonal shadow, including order reversal. -/
theorem strict_b2_r2_ii_flat_signed_square_false
    (ctx : QuantumContext B) (hStrict : ¬ IsDiagonalB1 ctx)
    (hFlat : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix)
    (hPrepare : Commute ctx.T (ctx.ω.matrix ⊗ₖ (1 : BusMat B)))
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hSquare : (ctx.T ^ 2)ᴴ * outputOrderSign (M := Label B) Prod.fst * (ctx.T ^ 2) =
      (s : ℂ) • outputOrderSign (M := Label B) Prod.fst)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) : False := by
  rcases ctx_flat_rank_two_comparison_uniform_all_bus ctx hFlat K f hK hComm hSq
      hCompare hStrict with hp | hm
  · exact single_sign_order_normalizing_square_false ctx hStrict hPrepare f hf s hs hSquare
      1 (Or.inl rfl) (by simpa only [hp, Complex.ofReal_one, one_smul] using hCompare)
  · apply single_sign_order_normalizing_square_false ctx hStrict hPrepare f hf s hs hSquare
      (-1) (Or.inr rfl)
    rw [hCompare, hm]
    ext i j
    simp [Matrix.kroneckerMap_apply]

/-- The shared clock itself supplies an admitted compensating frame.
A signed order-normalizing clocked square excludes the flat
preparation-preserving subfamily when the clock preserves the preparation. -/
theorem strict_b2_r2_ii_flat_clocked_square_false
    (ctx : QuantumContext B) (hStrict : ¬ IsDiagonalB1 ctx)
    (hFlat : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix)
    (hPrepare : Commute ctx.T (ctx.ω.matrix ⊗ₖ (1 : BusMat B)))
    (hClock : Commute (sharedTemporalOp ctx.LA ctx.LB) (ctx.ω.matrix ⊗ₖ (1 : BusMat B)))
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hSquare : let W := ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T
      Wᴴ * outputOrderSign (M := Label B) Prod.fst * W =
        (s : ℂ) • outputOrderSign (M := Label B) Prod.fst)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) : False := by
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let Z : Gate B := outputOrderSign Prod.fst
  let W := ctx.T * D * ctx.T
  have hD (i j : Whole (Label B)) (h : i.2 ≠ j.2) : Dᴴ i j = 0 := by
    rcases i with ⟨p,i⟩
    rcases j with ⟨q,j⟩
    change i ≠ j at h
    simp [D, Matrix.conjTranspose_apply, sharedTemporalOp,
      Matrix.kroneckerMap_apply, orderProj, h.symm]
  let hMem := ctx.hG_adj _ ctx.hD_mem
  let S := stripOutputFrame ctx Dᴴ hMem hD
  have hST : S.T = D * ctx.T := by
    change Dᴴᴴ * ctx.T = _
    rw [Matrix.conjTranspose_conjTranspose]
  have hSD : ¬ IsDiagonalB1 S := fun h =>
    hStrict (fun i j hij => (stripOutputFrame_kernel ctx Dᴴ hMem hD _).mp (h i j hij))
  have hDZ : Commute D Z := by
    have hDiag (i j : Whole (Label B)) (h : i.2 ≠ j.2) : D i j = 0 := by
      simpa only [Matrix.conjTranspose_apply, star_eq_zero] using hD j i h.symm
    exact commute_label_diagonal D hDiag orderWeight
  have hOrd : Dᴴ * Z * D = Z := by
    rw [Matrix.mul_assoc, ← hDZ.eq, ← Matrix.mul_assoc,
      (ctx.hG_unit _ ctx.hD_mem).1, Matrix.one_mul]
  have hSS : S.T ^ 2 = D * W := by rw [hST, pow_two]; simp only [W, Matrix.mul_assoc]
  have hSSign : (S.T ^ 2)ᴴ * Z * (S.T ^ 2) = (s : ℂ) • Z := by
    rw [hSS, Matrix.conjTranspose_mul]
    calc
      _ = Wᴴ * (Dᴴ * Z * D) * W := by simp only [Matrix.mul_assoc]
      _ = (s : ℂ) • Z := by rw [hOrd]; exact hSquare
  have hSComp : reachedOrderReflection S * (S.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * S.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    change reachedOrderReflection S * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) = _
    rw [show reachedOrderReflection S = _ from stripOutputFrame_comparison ctx Dᴴ hMem hD]
    exact hCompare
  apply strict_b2_r2_ii_flat_signed_square_false S hSD hFlat _ s hs hSSign
    K f hf hK hComm hSq hSComp
  change Commute S.T (ctx.ω.matrix ⊗ₖ (1 : BusMat B))
  rw [hST]
  exact hClock.mul_left hPrepare

/-- The nonflat spectral return and both flat square-normalization returns
at the literal native threshold. The flat branch may reverse order or
normalize only after inserting the shared clock. -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_signed_normalizing_square
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Label (Fin rest)) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (hRank : ctx.ω.matrix.rank = 2)
    (hStrict : ¬ IsDiagonalB1 ctx) (ρ : Density (Label (Fin rest)))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hPrepare : Commute ctx.T (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))))
    (hNormalize : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix →
      let Z := outputOrderSign (M := Label (Fin rest)) Prod.fst
      let D := sharedTemporalOp ctx.LA ctx.LB
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ((ctx.T ^ 2)ᴴ * Z * (ctx.T ^ 2) = (s : ℂ) • Z ∨
          (Commute D (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) ∧
            (ctx.T * D * ctx.T)ᴴ * Z * (ctx.T * D * ctx.T) = (s : ℂ) • Z))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  by_cases hFlat : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix
  · obtain ⟨K,f,hf,_,hK,hComm,hSq,hCompare⟩ :=
      ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
    obtain ⟨s,hs,hNorm | ⟨hClock,hNorm⟩⟩ := hNormalize hFlat
    · exact (strict_b2_r2_ii_flat_signed_square_false ctx hStrict hFlat hPrepare
        s hs hNorm K f hf hK hComm hSq hCompare).elim
    · exact (strict_b2_r2_ii_flat_clocked_square_false ctx hStrict hFlat hPrepare
        hClock s hs hNorm K f hf hK hComm hSq hCompare).elim
  · exact quantum_strict_b2_r2_ii_not_gie_of_nonflat_preparation_preserving m ctx ρ hOut
      hRank hFlat hPrepare

/-- The terminal flattening has rank at most one precisely when all these
two-by-two minors vanish. The condition uses only the entries of the
distinguished terminal. -/
def TerminalTensorMinorsVanish (T : Gate B) : Prop :=
  ∀ (p q r s : Path) (i j k l : Label B),
    T (p,i) (q,j) * T (r,k) (s,l) = T (p,k) (q,l) * T (r,i) (s,j)

omit [DecidableEq B] [Nonempty B] in
private theorem tensor_of_minors (T : Gate B) (hT : T ≠ 0)
    (hMinors : TerminalTensorMinorsVanish T) :
    ∃ (V : Matter) (U : BusMat B), T = V ⊗ₖ U := by
  obtain ⟨r,k,s,l,h⟩ : ∃ (r : Path) (k : Label B) (s : Path) (l : Label B), T (r,k) (s,l) ≠ 0 := by
    by_contra! hz
    exact hT (Matrix.ext fun ⟨r,k⟩ ⟨s,l⟩ => hz r k s l)
  refine ⟨fun p q => T (p,k) (q,l), fun i j => T (r,i) (s,j) / T (r,k) (s,l), ?_⟩
  ext ⟨p,i⟩ ⟨q,j⟩
  simp only [Matrix.kroneckerMap_apply, ← mul_div_assoc]
  exact (eq_div_iff h).mpr (hMinors p q r s i j k l)

private theorem normalize_tensor_factors (V : Matter) (U : BusMat B)
    (h : (V ⊗ₖ U)ᴴ * (V ⊗ₖ U) = 1) :
    ∃ (A : Matter) (R : BusMat B), Aᴴ * A = 1 ∧ Rᴴ * R = 1 ∧
      V ⊗ₖ U = A ⊗ₖ R := by
  classical
  let i : Label B := Classical.choice inferInstance
  let p : Path := (0,0)
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul] at h
  have hEntry (a b : Path) (j k : Label B) :
      (Vᴴ * V) a b * (Uᴴ * U) j k =
        (1 : Matter) a b * (1 : BusMat B) j k := by
    have he := congrFun (congrFun h (a,j)) (b,k)
    rw [← Matrix.one_kronecker_one] at he
    exact he
  let t : ℝ := ∑ a : Path, ‖V a p‖ ^ 2
  have hReal : (Vᴴ * V) p p = (t : ℂ) := by
    simp only [t, Matrix.mul_apply, Matrix.conjTranspose_apply, ← Complex.ofReal_sum,
      ← Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']
  have hOne : (t : ℂ) * (Uᴴ * U) i i = 1 := by
    simpa only [hReal, Matrix.one_apply_eq, one_mul] using hEntry p p i i
  have ht : 0 < t := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    intro ht
    change 0 = t at ht
    rw [← ht, Complex.ofReal_zero, zero_mul] at hOne
    exact zero_ne_one hOne
  let z : ℂ := (Real.sqrt t : ℝ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hzstar : star z = z := by simp [z]
  have hzz : z * z = (t : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
  have hG : Vᴴ * V = (t : ℂ) • (1 : Matter) := by
    ext a b
    change (Vᴴ * V) a b = (t : ℂ) * (1 : Matter) a b
    apply mul_right_cancel₀ (show (Uᴴ * U) i i ≠ 0 by intro h0; simp [h0] at hOne)
    calc
      _ = (1 : Matter) a b := by simpa using hEntry a b i i
      _ = _ := by rw [mul_right_comm, hOne, one_mul]
  refine ⟨z⁻¹ • V, z • U, ?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_smul, star_inv₀, hzstar, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hG]
    rw [← hzz]
    have hCancel : z⁻¹ * (z⁻¹ * (z * z)) = 1 := by field_simp
    rw [hCancel, one_smul]
  · simp only [Matrix.conjTranspose_smul, hzstar, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hzz]
    ext j k
    simpa [hReal] using hEntry p p j k
  · ext ⟨a,j⟩ ⟨b,k⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      _ = (z⁻¹ * z) * (V a b * U j k) := by rw [inv_mul_cancel₀ hz, one_mul]
      _ = _ := by ring

omit [Nonempty B] in
private theorem tensor_population_trace (ω V : Matter) (U X : BusMat B)
    (hω : ω.trace = 1) (hV : Vᴴ * V = 1) (k : Label B) :
    (compressedEffect ω (V ⊗ₖ U) k * X).trace = (U * X * Uᴴ) k k := by
  rw [compressedEffect_trace_eq_diag_sum, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul]
  change (V * ω * Vᴴ).trace * (U * X * Uᴴ) k k = _
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V ω, hV,
    Matrix.one_mul, hω, one_mul]

/-- A rank-one terminal across matter versus mediator is incompatible
with strict B2. Its matter factor can be entangling and can change the
prepared density. The factorization and its unitary normalization follow
from the actual terminal minors. -/
theorem strict_b2_false_of_terminal_tensor_minors (ctx : QuantumContext B)
    (hStrict : ¬ IsDiagonalB1 ctx) (hMinors : TerminalTensorMinorsVanish ctx.T)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) : False := by
  have hT := (ctx.hG_unit _ ctx.hT_mem).1
  obtain ⟨V,U,hVU⟩ := tensor_of_minors ctx.T
    (fun h => by rw [h, Matrix.mul_zero] at hT; exact zero_ne_one hT) hMinors
  obtain ⟨A,R,hA,hR,hAR⟩ := normalize_tensor_factors V U (hVU ▸ hT)
  have hFact := hVU.trans hAR
  obtain ⟨H,_,hDiag,hNe,_,hKer,_⟩ := (quantum_shadow_dichotomy ctx).resolve_left hStrict
  let Z : BusMat B := Matrix.diagonal orderWeight
  have hJ : reachedOrderReflection ctx = (1 : Matter) ⊗ₖ (Rᴴ * Z * R) := by
    unfold reachedOrderReflection
    rw [hFact, outputOrderSign_tensor, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hA]
  rw [hJ, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at hCompare
  let e := (K * ctx.ω.matrix).trace
  have hJr : Rᴴ * Z * R = e • Matrix.diagonal f := by
    ext i j
    have he := congrArg (fun M : Gate B => ∑ p : Path, M (p,i) (p,j)) hCompare
    simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul] at he
    change ctx.ω.matrix.trace * (Rᴴ * Z * R) i j =
      (K * ctx.ω.matrix).trace * Matrix.diagonal f i j at he
    simpa only [ctx.ω.trace_one, one_mul, Matrix.smul_apply, smul_eq_mul, e] using he
  have hRight : R * Rᴴ = 1 := mul_eq_one_comm.mp hR
  have hRoute : Z * R = R * Matrix.diagonal (fun i => e * f i) := by
    have he := congrArg (R * ·) hJr
    have hLeft : R * (Rᴴ * Z * R) = Z * R := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc R Rᴴ Z, hRight, Matrix.one_mul]
    dsimp only at he
    have hDiag : e • Matrix.diagonal f = Matrix.diagonal (fun i => e * f i) := by
      ext i j
      by_cases h : i = j
      · subst j
        simp
      · simp [h]
    rwa [hLeft, hDiag] at he
  have hEntry (k i : Label B) (hi : R k i ≠ 0) : orderWeight k = e * f i := by
    have hh := congrFun (congrFun hRoute k) i
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (R k i)] at hh
    exact mul_right_cancel₀ hi hh
  have hEdge : ∀ i j, H i j ≠ 0 → e * f i = e * f j := by
    intro i j hij
    by_contra hn
    have hne : i ≠ j := fun h => hn (congrArg (fun k => e * f k) h)
    let X : BusMat B := Matrix.single j i 1
    have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      constructor
      · intro k
        rw [hFact, tensor_population_trace ctx.ω.matrix A R X ctx.ω.trace_one hA]
        dsimp only [X]
        rw [single_conjugate_diag, Matrix.conjTranspose_apply]
        by_cases hi : R k i = 0
        · simp [hi]
        by_cases hj : R k j = 0
        · simp [hj]
        exact (hn ((hEntry k i hi).symm.trans (hEntry k j hj))).elim
      · intro c
        simp [X, Matrix.trace_mul_single, orderProj, Matrix.diagonal_apply_ne _ hne]
    have h := ((hKer X).mp hX).2
    exact hij (by simpa [X, Matrix.trace_mul_single] using h)
  apply strict_b2_false_of_scalar_population_transport ctx H hDiag hNe hKer R
    ⟨hR,hRight⟩ (fun i => e * f i) hEdge
  · exact hRoute
  · intro X k
    rw [hFact]
    exact tensor_population_trace ctx.ω.matrix A R X ctx.ω.trace_one hA k
  · intro X k
    rw [hFact, ← Matrix.mul_kronecker_mul]
    apply tensor_population_trace _ _ _ _ ctx.ω.trace_one
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A A, hA, Matrix.one_mul, hA]

/-- Native threshold exclusion for the rank-one flattening subfamily,
including its preparation-changing terminals. -/
theorem quantum_model_strict_b2_not_gie_of_terminal_tensor_minors
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Label (Fin rest)) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (hStrict : ¬ IsDiagonalB1 ctx)
    (hMinors : TerminalTensorMinorsVanish ctx.T) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨K,f,_,_,_,_,_,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  exact (strict_b2_false_of_terminal_tensor_minors ctx hStrict hMinors K f hCompare).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IINonPrep
