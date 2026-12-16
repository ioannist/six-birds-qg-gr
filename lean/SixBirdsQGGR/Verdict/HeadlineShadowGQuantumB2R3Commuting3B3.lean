import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Final3B3

/-! A commuting-branch PPT return when the terminal, on the prepared support,
permutes matter paths independently in orthogonal mediator sectors. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Commuting3B3

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3

open private traceRight_mediator_basis_invariant from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

private abbrev PMat := CMatrix Path Path
private abbrev Bus (B : Type) := Qubit × B
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

private abbrev liftBasis {B : Type} (Q : CMatrix (Bus B) (Bus B)) : Gate B :=
  (1 : PMat) ⊗ₖ Q

private theorem ppt_of_equal_diagonal_single_coherence (R : PMat) (hR : R.PosSemidef)
    (hDiag : ∀ p q, R p p = R q q) (u v : Path)
    (hOff : ∀ p q, p ≠ q → (p, q) ≠ (u, v) → (p, q) ≠ (v, u) → R p q = 0) :
    (Classification.partialTranspose R).PosSemidef := by
  let flip := (Equiv.refl Qubit).prodCongr (Equiv.swap (0 : Qubit) 1)
  let x (p q : Path) : Path × Path := ((p.1, q.2), (q.1, p.2))
  let y (a b p q : Path) : Path × Path :=
    if a.2 = b.2 then (p, q) else if a.1 = b.1 then (q, p) else (flip p, flip q)
  let outside (a b : Path) (z : Path × Path) : Prop :=
    z.1 ≠ z.2 ∧ z ≠ (a, b) ∧ z ≠ (b, a)
  have hIndices : ∀ a b p q : Path,
      x p q = y a b p q ∨
      ((x p q).1 = (x p q).2 ∧ (y a b p q).1 = (y a b p q).2) ∨
      (outside a b (x p q) ∧ outside a b (y a b p q)) := by
    dsimp only [x, y, outside, flip]
    decide
  have he : Classification.partialTranspose R =
      if u.2 = v.2 then R else if u.1 = v.1 then Rᵀ else R.submatrix flip flip := by
    ext p q
    have h : R (x p q).1 (x p q).2 = R (y u v p q).1 (y u v p q).2 := by
      rcases hIndices u v p q with he | ⟨hl, hr⟩ | ⟨hl, hr⟩
      · rw [he]
      · rw [← hl, ← hr]
        exact hDiag _ _
      · rw [hOff _ _ hl.1 hl.2.1 hl.2.2, hOff _ _ hr.1 hr.2.1 hr.2.2]
    by_cases hB : u.2 = v.2
    · simpa only [Classification.partialTranspose, x, y, if_pos hB] using h
    · by_cases hA : u.1 = v.1
      · simpa only [Classification.partialTranspose, x, y, if_neg hB, if_pos hA,
          Matrix.transpose_apply] using h
      · simpa only [Classification.partialTranspose, x, y, if_neg hB, if_neg hA,
          Matrix.submatrix_apply] using h
  rw [he]
  split
  · exact hR
  · split
    · exact hR.transpose
    · exact hR.submatrix flip

section Sectors

variable {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

private theorem sector_path_permutation_ppt (ω : PMat) (hω : ω.PosSemidef)
    (hDiag : ∀ p q, ω p p = ω q q) (u v : Path)
    (hOff : ∀ p q, p ≠ q → (p, q) ≠ (u, v) → (p, q) ≠ (v, u) → ω p q = 0)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (V : Gate B) (hV : Vᴴ * V = 1) (tag : Bus B → C) (σ : C → Equiv.Perm Path)
    (hSupport : ∀ p q i j, V (p, i) (q, j) ≠ 0 → tag i = tag j ∧ p = σ (tag i) q) :
    (Classification.partialTranspose (partialTraceRight (V * (ω ⊗ₖ ρ) * Vᴴ))).PosSemidef := by
  let S := V * (ω ⊗ₖ ρ) * Vᴴ
  have hS : S.PosSemidef := (hω.kronecker hρ).mul_mul_conjTranspose_same V
  let F (a : C) (p : Path) : CMatrix (Bus B) (Bus B) :=
    fun i j => if tag i = a then V (p, i) ((σ a).symm p, j) else 0
  let R (a : C) : PMat :=
    fun p q => ∑ i, if tag i = a then S (p, i) (q, i) else 0
  have hR (a : C) : (R a).PosSemidef := by
    have he : R a = ∑ i, if tag i = a then S.submatrix (fun p : Path => (p, i))
        (fun p : Path => (p, i)) else 0 := by
      ext p q
      simp only [R, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : tag i = a <;> simp [hi]
    rw [he]
    apply Matrix.posSemidef_sum
    intro i _
    split
    · exact hS.submatrix _
    · exact Matrix.PosSemidef.zero
  have hAt (a : C) (i : Bus B) (hi : tag i = a) (p q : Path) :
      S (p, i) (q, i) =
        ω ((σ a).symm p) ((σ a).symm q) * (F a p * ρ * (F a q)ᴴ) i i := by
    have hz (x y : Path) (j : Bus B) (hy : y ≠ (σ a).symm x) : V (x, i) (y, j) = 0 := by
      by_contra hn
      have hh := (hSupport x y i j hn).2
      rw [hi] at hh
      exact hy ((σ a).eq_symm_apply.mpr hh.symm)
    change (V * (ω ⊗ₖ ρ) * Vᴴ) (p, i) (q, i) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ((σ a).symm q)]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, F, hi, if_true,
        Matrix.kroneckerMap_apply]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ((σ a).symm p)]
      · simp only [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      · intro t _ ht
        apply Finset.sum_eq_zero
        intro j _
        rw [hz p t j ht, zero_mul]
      · simp
    · intro t _ ht
      apply Finset.sum_eq_zero
      intro k _
      rw [Matrix.conjTranspose_apply, hz q t k ht, star_zero, mul_zero]
    · simp
  have hEval (a : C) (p q : Path) :
      R a p q = ω ((σ a).symm p) ((σ a).symm q) * (F a p * ρ * (F a q)ᴴ).trace := by
    rw [Matrix.trace, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : tag i = a
    · simpa only [if_pos hi] using hAt a i hi p q
    · have hrow (j : Bus B) : (F a p * ρ) i j = 0 := by simp [Matrix.mul_apply, F, hi]
      rw [if_neg hi, Matrix.diag_apply, Matrix.mul_apply]
      simp only [hrow, zero_mul, Finset.sum_const_zero, mul_zero]
  have hGram (a : C) (p : Path) :
      (F a p)ᴴ * F a p = Matrix.diagonal (fun j => if tag j = a then (1 : ℂ) else 0) := by
    ext j k
    by_cases hj : tag j = a
    · have h := congrFun (congrFun hV ((σ a).symm p, j)) ((σ a).symm p, k)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p] at h
      · rw [Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply] at h ⊢
        have hz (i : Bus B) (hi : tag i ≠ a) : V (p, i) ((σ a).symm p, j) = 0 :=
          by_contra fun hn => hi ((hSupport _ _ _ _ hn).1.trans hj)
        rw [Matrix.diagonal_apply, if_pos hj]
        simp only [Matrix.one_apply, Prod.mk.injEq, true_and] at h
        rw [← h]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : tag i = a <;> simp [F, hi, hz]
      · intro t _ ht
        apply Finset.sum_eq_zero
        intro i _
        have hz : V (t, i) ((σ a).symm p, j) = 0 := by
          by_contra hn
          obtain ⟨hc, ht'⟩ := hSupport _ _ _ _ hn
          rw [hc, hj, Equiv.apply_symm_apply] at ht'
          exact ht ht'
        rw [Matrix.conjTranspose_apply, hz, star_zero, zero_mul]
      · simp
    · have hz (i : Bus B) : F a p i j = 0 := by
        by_cases hi : tag i = a
        · change (if tag i = a then V (p, i) ((σ a).symm p, j) else 0) = 0
          rw [if_pos hi]
          by_contra hn
          exact hj ((hSupport _ _ _ _ hn).1.symm.trans hi)
        · simp [F, hi]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, hz, hj]
  have hPpt (a : C) : (Classification.partialTranspose (R a)).PosSemidef := by
    refine ppt_of_equal_diagonal_single_coherence (R a) (hR a) ?_ (σ a u) (σ a v) ?_
    · have hTrace (p : Path) : (F a p * ρ * (F a p)ᴴ).trace =
          (Matrix.diagonal (fun j => if tag j = a then (1 : ℂ) else 0) * ρ).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hGram]
      intro p q
      rw [hEval a p p, hEval a q q, hTrace, hTrace, hDiag ((σ a).symm p) ((σ a).symm q)]
    · intro p q hpq h₁ h₂
      have hDiff : (σ a).symm p ≠ (σ a).symm q := fun h => hpq ((σ a).symm.injective h)
      have hPair (s t : Path) (h : ((σ a).symm p, (σ a).symm q) = (s, t)) :
          (p, q) = (σ a s, σ a t) := by
        have h' := congrArg (fun z : Path × Path => (σ a z.1, σ a z.2)) h
        simpa only [Equiv.apply_symm_apply] using h'
      rw [hEval, hOff _ _ hDiff (fun h => h₁ (hPair u v h)) (fun h => h₂ (hPair v u h)),
        zero_mul]
  have hSum : partialTraceRight S = ∑ a, R a := by
    ext p q
    simp only [R, partialTraceRight, Matrix.sum_apply]
    rw [Finset.sum_comm]
    simp
  change (Classification.partialTranspose (partialTraceRight S)).PosSemidef
  rw [hSum]
  have hPT : Classification.partialTranspose (∑ a, R a) =
      ∑ a, Classification.partialTranspose (R a) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Classification.partialTranspose, Matrix.sum_apply]
  rw [hPT]
  exact Matrix.posSemidef_sum _ fun a _ => hPpt a

variable [Nonempty B]

/-- On the support of the preparation, the actual terminal may be replaced
by a unitary that permutes the four paths in each mediator sector. The path
permutations may differ between sectors and need not be local. -/
theorem r3_3B3_terminal_ppt_of_sector_path_permutations (ctx : QuantumContext B)
    (hDiag : ∀ p q, ctx.ω.matrix p p = ctx.ω.matrix q q) (u v : Path)
    (hOff : ∀ p q, p ≠ q → (p, q) ≠ (u, v) → (p, q) ≠ (v, u) → ctx.ω.matrix p q = 0)
    (V : Gate B) (hV : Vᴴ * V = 1)
    (Qin Qout : CMatrix (Bus B) (Bus B)) (hout : Qoutᴴ * Qout = 1)
    (hAgree : ctx.T * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (liftBasis Qout * V * (liftBasis Qin)ᴴ) * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))
    (tag : Bus B → C) (σ : C → Equiv.Perm Path)
    (hSupport : ∀ p q i j, V (p, i) (q, j) ≠ 0 → tag i = tag j ∧ p = σ (tag i) q)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef := by
  let W := liftBasis Qout * V * (liftBasis Qin)ᴴ
  let A := ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  let P := liftBasis ρ
  have hAP : A * P = ctx.ω.matrix ⊗ₖ ρ := by
    simp [A, P, ← Matrix.mul_kronecker_mul]
  have hPA : P * A = ctx.ω.matrix ⊗ₖ ρ := by
    simp [A, P, ← Matrix.mul_kronecker_mul]
  change ctx.T * A = W * A at hAgree
  have hAdj : A * ctx.Tᴴ = A * Wᴴ := by
    simpa [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      ctx.ω.positive.isHermitian.eq] using congrArg Matrix.conjTranspose hAgree
  have hLift : ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ =
      W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ := by
    calc
      _ = (ctx.T * A) * P * ctx.Tᴴ := by rw [Matrix.mul_assoc ctx.T A P, hAP]
      _ = W * P * (A * ctx.Tᴴ) := by rw [hAgree]; noncomm_ring [hAP.trans hPA.symm]
      _ = _ := by rw [hAdj, ← hPA]; noncomm_ring
  let ρ' := Qinᴴ * ρ * Qin
  have hρ' : ρ'.PosSemidef := hρ.conjTranspose_mul_mul_same Qin
  have hFrame : (liftBasis Qin)ᴴ * (ctx.ω.matrix ⊗ₖ ρ) * liftBasis Qin =
      ctx.ω.matrix ⊗ₖ ρ' := by
    simp [ρ', Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have hFrame' : W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ =
      liftBasis Qout * (V * (ctx.ω.matrix ⊗ₖ ρ') * Vᴴ) * (liftBasis Qout)ᴴ := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← hFrame]
    noncomm_ring
  rw [hLift, hFrame']
  have hbasis := traceRight_mediator_basis_invariant Qoutᴴ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hout)
    (V * (ctx.ω.matrix ⊗ₖ ρ') * Vᴴ)
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] at hbasis
  rw [show (liftBasis Qout)ᴴ = (1 : PMat) ⊗ₖ Qoutᴴ from by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one], hbasis]
  exact sector_path_permutation_ppt _ ctx.ω.positive hDiag u v hOff ρ' hρ' V hV tag σ hSupport

/-- Literal negative GIE-threshold return for the sector-permutation
commuting subcase, on every finite nonempty bus. -/
theorem quantum_strict_b2_r3_3b3_not_gie_of_sector_path_permutations
    (m : Model) (ctx : QuantumContext B) (ρ : Density (Bus B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ))
    (hDiag : ∀ p q, ctx.ω.matrix p p = ctx.ω.matrix q q) (u v : Path)
    (hOff : ∀ p q, p ≠ q → (p, q) ≠ (u, v) → (p, q) ≠ (v, u) → ctx.ω.matrix p q = 0)
    (V : Gate B) (hV : Vᴴ * V = 1)
    (Qin Qout : CMatrix (Bus B) (Bus B)) (hout : Qoutᴴ * Qout = 1)
    (hAgree : ctx.T * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (liftBasis Qout * V * (liftBasis Qin)ᴴ) * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))
    (tag : Bus B → C) (σ : C → Equiv.Perm Path)
    (hSupport : ∀ p q i j, V (p, i) (q, j) ≠ 0 → tag i = tag j ∧ p = σ (tag i) q) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact r3_3B3_terminal_ppt_of_sector_path_permutations ctx hDiag u v hOff
    V hV Qin Qout hout hAgree tag σ hSupport ρ.matrix ρ.positive

end Sectors

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Commuting3B3
