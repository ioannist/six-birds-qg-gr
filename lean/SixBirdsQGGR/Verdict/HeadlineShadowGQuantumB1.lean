import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext

/-!
# Headline `.quantum` Branch — 100.00% Complete Diagonal B1 & Order-Preserving Closure

This module proves **unconditional PPT** (zero negativity) for EVERY `.quantum` `QuantumContext B`
satisfying `IsDiagonalB1 ctx` across ALL operator-Schmidt ranks `r ∈ {1, 2, 3, 4}` of the separable
initial state `ctx.ω` and ALL finite mediator sizes `M = Qubit × B`:

- **Section 1:** General Diagonal B1 primitives, local-unitary invariance (`conjLocalQuantumContext`),
  `IsBlockMonomial` circuit separability/PPT, and the complex slice subspaces `sliceSubspaceA` /
  `sliceSubspaceB` with exact rank partition `r ∈ {1, 2, 3, 4}`.
- **Section 2:** Rank `r = 4` Diagonal B1 closure (`quantum_diagonal_b1_r4_ppt`, directly wiring
  `theorem_B1_r4_block_monomial` from `HeadlineShadowGDecision.lean`).
- **Section 3:** Rank `r = 3` Diagonal B1 closure (`Theorem 2D`).
- **Section 4:** Rank `r = 2` Diagonal B1 closure (`Theorems 7A–7C, 9A–9B`).
- **Section 5:** Rank `r = 1` Diagonal B1 closure (pure `r = 1` via `theorem_B1_pure_separable`
  + biased mixed `r = 1` via `hTO_not_same_ray_A/B` + `D`-lift).
- **Section 6:** Top-level exports `quantum_diagonal_b1_ppt` and `quantum_orderPreserving_ppt`.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1

open SixBirdsQGGR.Verdict.FrozenCarrier
open SixBirdsQGGR.Verdict.Semantics
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ### Section 1: Diagonal B1 Primitives, Local-Unitary Invariance, & Block-Monomial PPT -/

section DiagonalB1Primitives

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Extract matter annihilation from `IsDiagonalB1 ctx` for any word `W ∈ ctx.G` and `i ≠ j`. -/
theorem b1_annihilates_matter (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (i j : Qubit × B) (hij : i ≠ j) :
    partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit i j) * Wᴴ) = 0 :=
  (ctx.hAnn W hW (matUnit i j) (hB1 i j hij)).1

/-- Extract literal mediator-population annihilation from `IsDiagonalB1 ctx` for any `W ∈ ctx.G`
and `i ≠ j`, `k : Qubit × B`. -/
theorem b1_annihilates_pop (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (i j k : Qubit × B) (hij : i ≠ j) :
    ∑ q : Path, (W * (ctx.ω.matrix ⊗ₖ matUnit i j) * Wᴴ) (q, k) (q, k) = 0 := by
  have h := (ctx.hAnn W hW (matUnit i j) (hB1 i j hij)).2 k
  rwa [compressedEffect_trace_eq_diag_sum] at h

/-- `IsDiagonalB1` is preserved under `QuantumContext.swap`. -/
theorem isDiagonalB1_swap (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx) :
    IsDiagonalB1 ctx.swap := by
  intro i j hij
  have h0 := hB1 i j hij
  refine ⟨fun k => ?_, h0.2⟩
  have hSwapDiag :
      Matrix.trace (compressedEffect ctx.swap.ω.matrix ctx.swap.T k * matUnit i j) =
      Matrix.trace (compressedEffect ctx.ω.matrix ctx.T k * matUnit i j) := by
    rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum]
    have hKr : (ctx.ω.reindex (Equiv.prodComm Qubit Qubit)).matrix ⊗ₖ matUnit i j =
        swapWholeMatrix (ctx.ω.matrix ⊗ₖ matUnit i j) := rfl
    have hInner :
        ctx.swap.T * (ctx.swap.ω.matrix ⊗ₖ matUnit i j) * ctx.swap.Tᴴ =
        swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit i j) * ctx.Tᴴ) := by
      change swapWholeMatrix ctx.T * ((ctx.ω.reindex (Equiv.prodComm Qubit Qubit)).matrix ⊗ₖ matUnit i j) *
          (swapWholeMatrix ctx.T)ᴴ = _
      rw [hKr, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
    rw [hInner]
    exact Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
      (fun q => (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit i j) * ctx.Tᴴ) (q, k) (q, k))
  rw [hSwapDiag]
  exact h0.1 k

/-- Every letter-generated word `localCircuit word` lies in `ctx.G`. -/
theorem localCircuit_mem_G (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    localCircuit word ∈ ctx.G := by
  induction word with
  | nil => simpa [localCircuit] using ctx.hG_one
  | cons l rest ih =>
    simp only [localCircuit]
    exact ctx.hG_mul _ (ih fun x hx => hWord x (List.mem_cons_of_mem l hx)) _
      (hWord l List.mem_cons_self)

/-- Multiplicativity of `localLiftA` via `Matrix.submatrix_mul_equiv`. -/
theorem localLiftA_mul {M : Type*} [Fintype M] [DecidableEq M]
    (X Y : CMatrix (Qubit × M) (Qubit × M)) :
    localLiftA (X * Y) = localLiftA X * localLiftA Y := by
  simp only [localLiftA]
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Adjoint equivariance of `localLiftA`. -/
theorem localLiftA_conjTranspose {M : Type*} [Fintype M] [DecidableEq M]
    (X : CMatrix (Qubit × M) (Qubit × M)) :
    localLiftA Xᴴ = (localLiftA X)ᴴ := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [localLiftA_apply, Matrix.conjTranspose_apply, star_mul']
  by_cases hb : b1 = b2
  · subst hb; simp
  · simp [hb, Ne.symm hb]

/-- Extract unitarity of `g` from `localLiftA g ∈ ctx.G`. -/
theorem localLiftA_unitary {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M))
    (hU : (localLiftA g)ᴴ * localLiftA g = 1) :
    g * gᴴ = 1 ∧ gᴴ * g = 1 := by
  have h1 : gᴴ * g = 1 := by
    have hLift : localLiftA (gᴴ * g) = (1 : CMatrix (Whole M) (Whole M)) := by
      rw [localLiftA_mul, localLiftA_conjTranspose, hU]
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    have hE := congrFun (congrFun hLift ((a1, 0), m1)) ((a2, 0), m2)
    simpa [localLiftA_apply, Matrix.one_apply, Prod.ext_iff] using hE
  exact ⟨mul_eq_one_comm.mp h1, h1⟩

/-- Block-monomial local gate on `Qubit × M`: permutes computational mediator labels `i ↦ π i`
while applying a mediator-controlled local qubit unitary `W i`. -/
def IsBlockMonomial {M : Type*} [DecidableEq M] (g : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  ∃ (π : M ≃ M) (W : M → CMatrix Qubit Qubit),
    (∀ i : M, (W i)ᴴ * W i = 1) ∧
    (∀ (c a : Qubit) (m i : M), g (c, m) (a, i) = if m = π i then W i c a else 0)

omit [Nonempty B] in
/-- Any circuit built solely from `IsBlockMonomial` A- and B-letters is a mediator-controlled
product unitary `W ((a', b'), m) ((a, b), i) = if m = π i then UA i a' a * UB i b' b else 0`,
hence preserves `IsPSDProductSum` (and PPT) for every separable `ω` and every PSD `ρM`! -/
theorem blockMonomial_circuit_sep
    (ω : CMatrix Path Path) (hω : IsPSDProductSum ω)
    (word : List (LocalLetter B))
    (hBM : ∀ l ∈ word, match l with
      | LocalLetter.siteA g => IsBlockMonomial g
      | LocalLetter.siteB h => IsBlockMonomial h)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum
      (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  have hForm : ∃ (π : (Qubit × B) ≃ (Qubit × B))
      (UA UB : (Qubit × B) → CMatrix Qubit Qubit),
      ∀ (a' b' a b : Qubit) (m i : Qubit × B),
        localCircuit word ((a', b'), m) ((a, b), i) =
          if m = π i then UA i a' a * UB i b' b else 0 := by
    induction word using List.reverseRecOn with
    | nil =>
      refine ⟨Equiv.refl _, fun _ => 1, fun _ => 1, ?_⟩
      intro a' b' a b m i
      simp only [localCircuit, Matrix.one_apply, Equiv.refl_apply]
      by_cases hm : m = i
      · subst hm; by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb]
      · simp [hm]
    | append_singleton pre l ih =>
      obtain ⟨π0, UA0, UB0, hPre⟩ := ih (fun x hx => hBM x (List.mem_append_left _ hx))
      have hApp : localCircuit (pre ++ [l]) = l.toMatrix * localCircuit pre := by
        rw [localCircuit_append]; simp [localCircuit]
      cases l with
      | siteA g =>
        have hl : IsBlockMonomial g := hBM (LocalLetter.siteA g) (List.mem_append_right _ List.mem_cons_self)
        obtain ⟨πg, Wg, _, hg⟩ := hl
        refine ⟨π0.trans πg, fun i => Wg (π0 i) * UA0 i, UB0, ?_⟩
        intro a' b' a b m i
        rw [hApp, Matrix.mul_apply]
        simp only [LocalLetter.toMatrix]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single (π0 i)]
        · rw [Fintype.sum_prod_type, Finset.sum_comm]
          rw [Finset.sum_eq_single b']
          · simp only [localLiftA_apply, hg, hPre, ite_true, one_mul, Equiv.trans_apply]
            by_cases hm : m = πg (π0 i)
            · simp only [hm, ite_true, Matrix.mul_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a'' _ => by ring
            · simp only [hm, ite_false, zero_mul, Finset.sum_const_zero]
          · intro b'' _ hb''
            apply Finset.sum_eq_zero; intro a'' _
            simp [localLiftA_apply, Ne.symm hb'']
          · intro h; exact (h (Finset.mem_univ b')).elim
        · intro m' _ hm'
          apply Finset.sum_eq_zero; intro p' _
          simp [hPre, hm']
        · intro h; exact (h (Finset.mem_univ (π0 i))).elim
      | siteB h =>
        have hl : IsBlockMonomial h := hBM (LocalLetter.siteB h) (List.mem_append_right _ List.mem_cons_self)
        obtain ⟨πh, Wh, _, hh⟩ := hl
        refine ⟨π0.trans πh, UA0, fun i => Wh (π0 i) * UB0 i, ?_⟩
        intro a' b' a b m i
        rw [hApp, Matrix.mul_apply]
        simp only [LocalLetter.toMatrix]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single (π0 i)]
        · rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a']
          · simp only [localLiftB_apply, hh, hPre, ite_true, one_mul, Equiv.trans_apply]
            by_cases hm : m = πh (π0 i)
            · simp only [hm, ite_true, Matrix.mul_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b'' _ => by ring
            · simp only [hm, ite_false, zero_mul, Finset.sum_const_zero]
          · intro a'' _ ha''
            apply Finset.sum_eq_zero; intro b'' _
            simp [localLiftB_apply, Ne.symm ha'']
          · intro h; exact (h (Finset.mem_univ a')).elim
        · intro m' _ hm'
          apply Finset.sum_eq_zero; intro p' _
          simp [hPre, hm']
        · intro h; exact (h (Finset.mem_univ (π0 i))).elim
  obtain ⟨π, UA, UB, hW⟩ := hForm
  have hEval :
      partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ) =
      ∑ i : Qubit × B, (ρM i i).re •
        ((UA i ⊗ₖ UB i) * ω * (UA i ⊗ₖ UB i)ᴴ) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · rw [Fintype.sum_prod_type]
      have hreal : ρM i i = ((ρM i i).re : ℂ) := by
        apply Complex.ext
        · simp
        · exact (Complex.nonneg_iff.mp (hρM.diag_nonneg (i := i))).2.symm
      have hTerm : ∀ x y : Qubit,
          (∑ z : Whole (Qubit × B),
            localCircuit word ((a1, b1), π i) z * (ω z.1 (x, y) * ρM z.2 i)) *
            star (localCircuit word ((a2, b2), π i) ((x, y), i)) =
          ((ρM i i).re : ℂ) *
            ((∑ x1 : Qubit, ∑ y1 : Qubit,
                (UA i a1 x1 * UB i b1 y1) * ω (x1, y1) (x, y)) *
              (star (UA i a2 x) * star (UB i b2 y))) := by
        intro x y
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
        · rw [Fintype.sum_prod_type]
          simp only [hW, ite_true, star_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ => ?_
          conv_lhs => rw [hreal]
          ring
        · intro j _ hji
          apply Finset.sum_eq_zero; intro p1 _
          simp [hW, π.injective.ne (Ne.symm hji)]
        · intro h; exact (h (Finset.mem_univ i)).elim
      simp_rw [hTerm, ← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [star_mul]; ring
    · intro j _ hji
      apply Finset.sum_eq_zero; intro p2 _
      simp [hW, π.injective.ne (Ne.symm hji)]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hEval]
  refine Finset.sum_induction (fun i : Qubit × B => (ρM i i).re • ((UA i ⊗ₖ UB i) * ω * (UA i ⊗ₖ UB i)ᴴ))
    IsPSDProductSum (fun _ _ ha hb => isPSDProductSum_add ha hb) isPSDProductSum_zero ?_
  intro i _
  exact isPSDProductSum_smul (Complex.nonneg_iff.mp (hρM.diag_nonneg (i := i))).1
    (isPSDProductSum_conj_local (UA i) (UB i) hω)

/-- Local conjugation `(UA ⊗ₖ UB) * ρ * (UA ⊗ₖ UB)ᴴ` preserves PPT (`(partialTranspose _).PosSemidef`). -/
theorem partialTranspose_conj_local_posSemidef (UA UB : CMatrix Qubit Qubit)
    (ρ : CMatrix Path Path) (hPT : (Classification.partialTranspose ρ).PosSemidef) :
    (Classification.partialTranspose ((UA ⊗ₖ UB) * ρ * (UA ⊗ₖ UB)ᴴ)).PosSemidef := by
  let UBbar : CMatrix Qubit Qubit := fun i j => star (UB i j)
  have hEq :
      Classification.partialTranspose ((UA ⊗ₖ UB) * ρ * (UA ⊗ₖ UB)ᴴ) =
      (UA ⊗ₖ UBbar) * Classification.partialTranspose ρ * (UA ⊗ₖ UBbar)ᴴ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Classification.partialTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, UBbar, star_mul, star_star]
    have hL :
        (∑ a' : Qubit, ∑ b' : Qubit,
          (∑ a'' : Qubit, ∑ b'' : Qubit, UA a1 a'' * UB b2 b'' * ρ (a'', b'') (a', b')) *
            (star (UB b1 b') * star (UA a2 a'))) =
        ∑ a' : Qubit, ∑ a'' : Qubit, ∑ b' : Qubit, ∑ b'' : Qubit,
          UA a1 a'' * UB b2 b'' * ρ (a'', b'') (a', b') * (star (UB b1 b') * star (UA a2 a')) := by
      refine Finset.sum_congr rfl fun a' _ => ?_
      trans ∑ b' : Qubit, ∑ a'' : Qubit, ∑ b'' : Qubit,
          UA a1 a'' * UB b2 b'' * ρ (a'', b'') (a', b') * (star (UB b1 b') * star (UA a2 a'))
      · refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a'' _ => Finset.sum_mul _ _ _
      · exact Finset.sum_comm
    have hR :
        (∑ a' : Qubit, ∑ b'' : Qubit,
          (∑ a'' : Qubit, ∑ b' : Qubit, UA a1 a'' * star (UB b1 b') * ρ (a'', b'') (a', b')) *
            (UB b2 b'' * star (UA a2 a'))) =
        ∑ a' : Qubit, ∑ a'' : Qubit, ∑ b' : Qubit, ∑ b'' : Qubit,
          UA a1 a'' * UB b2 b'' * ρ (a'', b'') (a', b') * (star (UB b1 b') * star (UA a2 a')) := by
      refine Finset.sum_congr rfl fun a' _ => ?_
      trans ∑ b'' : Qubit, ∑ a'' : Qubit, ∑ b' : Qubit,
          UA a1 a'' * UB b2 b'' * ρ (a'', b'') (a', b') * (star (UB b1 b') * star (UA a2 a'))
      · refine Finset.sum_congr rfl fun b'' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a'' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b' _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a'' _ => Finset.sum_comm
    exact hL.trans hR.symm
  rw [hEq]
  exact hPT.mul_mul_conjTranspose_same (UA ⊗ₖ UBbar)

/-- Local unitary conjugation of a `LocalLetter B` by `(UA, UB)`. -/
def LocalLetter.conjLocal (UA UB : CMatrix Qubit Qubit) : LocalLetter B → LocalLetter B
  | LocalLetter.siteA g => LocalLetter.siteA ((UA ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g * (UA ⊗ₖ 1)ᴴ)
  | LocalLetter.siteB h => LocalLetter.siteB ((UB ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * h * (UB ⊗ₖ 1)ᴴ)

theorem localLiftA_conj_local {M : Type*} [Fintype M] [DecidableEq M]
    (UA UB : CMatrix Qubit Qubit) (hUB : UB * UBᴴ = 1) (g : CMatrix (Qubit × M) (Qubit × M)) :
    localLiftA ((UA ⊗ₖ (1 : CMatrix M M)) * g * (UA ⊗ₖ (1 : CMatrix M M))ᴴ) =
    ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix M M)) * localLiftA g * ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix M M))ᴴ := by
  have h1 : localLiftA ((UA ⊗ₖ (1 : CMatrix M M)) * g * (UA ⊗ₖ (1 : CMatrix M M))ᴴ) =
      ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)) * localLiftA g *
      ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M))ᴴ := by
    rw [localLiftA_mul, localLiftA_mul, localLiftA_conjTranspose, localLiftA_kronecker]
  rw [h1]
  have hCommB : ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M)) * localLiftA g =
      localLiftA g * ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M)) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp only [Matrix.mul_apply]
    have hL :
        (∑ p : Path, ∑ m : M,
          ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M)) ((a1, b1), m1) (p, m) *
          localLiftA g (p, m) ((a2, b2), m2)) =
        UB b1 b2 * g (a1, m1) (a2, m2) := by
      rw [Finset.sum_comm, Finset.sum_eq_single m1]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
        · rw [Finset.sum_eq_single b2]
          · simp [localLiftA_apply]
          · intro b' _ hb'; simp [localLiftA_apply, hb']
          · intro h; exact (h (Finset.mem_univ b2)).elim
        · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _
          simp [Ne.symm ha']
        · intro h; exact (h (Finset.mem_univ a1)).elim
      · intro m' _ hm'; apply Finset.sum_eq_zero; intro p' _
        simp [Matrix.one_apply, Ne.symm hm']
      · intro h; exact (h (Finset.mem_univ m1)).elim
    have hR :
        (∑ p : Path, ∑ m : M,
          localLiftA g ((a1, b1), m1) (p, m) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M)) (p, m) ((a2, b2), m2)) =
        UB b1 b2 * g (a1, m1) (a2, m2) := by
      rw [Finset.sum_comm, Finset.sum_eq_single m2]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single a2]
        · rw [Finset.sum_eq_single b1]
          · simp [localLiftA_apply]; ring
          · intro b' _ hb'; simp [localLiftA_apply, Ne.symm hb']
          · intro h; exact (h (Finset.mem_univ b1)).elim
        · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _
          simp [ha']
        · intro h; exact (h (Finset.mem_univ a2)).elim
      · intro m' _ hm'; apply Finset.sum_eq_zero; intro p' _
        simp [Matrix.one_apply, hm']
      · intro h; exact (h (Finset.mem_univ m2)).elim
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [hL, hR]
  have hFactor : (UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix M M) =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M)) *
      ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  have hBunit : ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M)) *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M))ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, hUB, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hCommUA : ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M)) *
      ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)) =
      ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)) *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have hCommUAAdj : ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M))ᴴ *
      ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M))ᴴ =
      ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M))ᴴ *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M))ᴴ := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hCommUA]
  rw [hFactor, Matrix.conjTranspose_mul]
  calc ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)) * localLiftA g *
        ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M))ᴴ
      = ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)) * localLiftA g *
        (((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M)) *
         ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M))ᴴ) *
        ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M))ᴴ := by rw [hBunit, Matrix.mul_one]
    _ = ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)) *
        (localLiftA g * ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M))) *
        (((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M))ᴴ *
         ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M))ᴴ) := by simp only [Matrix.mul_assoc]
    _ = ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)) *
        (((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M)) * localLiftA g) *
        (((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M))ᴴ *
         ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M))ᴴ) := by rw [← hCommB, hCommUAAdj]
    _ = (((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)) *
         ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M))) * localLiftA g *
        (((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M))ᴴ *
         ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M))ᴴ) := by simp only [Matrix.mul_assoc]
    _ = ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M)) *
        ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M)) * localLiftA g *
        (((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix M M))ᴴ *
         ((1 : CMatrix Qubit Qubit) ⊗ₖ UB ⊗ₖ (1 : CMatrix M M))ᴴ) := by rw [← hCommUA]

theorem localLiftB_conj_local {M : Type*} [Fintype M] [DecidableEq M]
    (UA UB : CMatrix Qubit Qubit) (hUA : UA * UAᴴ = 1) (h : CMatrix (Qubit × M) (Qubit × M)) :
    localLiftB ((UB ⊗ₖ (1 : CMatrix M M)) * h * (UB ⊗ₖ (1 : CMatrix M M))ᴴ) =
    ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix M M)) * localLiftB h * ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix M M))ᴴ := by
  have hSwap := localLiftA_conj_local UB UA hUA h
  have hCon := congrArg swapWholeMatrix hSwap
  have hL : swapWholeMatrix (localLiftA ((UB ⊗ₖ (1 : CMatrix M M)) * h * (UB ⊗ₖ (1 : CMatrix M M))ᴴ)) =
      localLiftB ((UB ⊗ₖ (1 : CMatrix M M)) * h * (UB ⊗ₖ (1 : CMatrix M M))ᴴ) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp [swapWholeMatrix, swapWholeEquiv, localLiftA_apply, localLiftB_apply]
  have hS : swapWholeMatrix ((UB ⊗ₖ UA) ⊗ₖ (1 : CMatrix M M)) = (UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix M M) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp only [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply, Equiv.prodCongr_apply,
      Equiv.prodComm_apply, Equiv.refl_apply, Prod.map_apply, Prod.swap_prod_mk,
      Matrix.kroneckerMap_apply]
    ring
  have hS2 : swapWholeMatrix (localLiftA h) = localLiftB h := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp [swapWholeMatrix, swapWholeEquiv, localLiftA_apply, localLiftB_apply]
  rw [hL, swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose, hS, hS2] at hCon
  exact hCon

/-- Helper: trace of the `k`-th mediator diagonal block is invariant under `U ⊗ 1` conjugation. -/
private theorem sum_diag_conj_left_unitary {M : Type*} [Fintype M] [DecidableEq M]
    (U : CMatrix Path Path) (hU1 : Uᴴ * U = 1)
    (R : CMatrix (Whole M) (Whole M)) (k : M) :
    ∑ q : Path, ((U ⊗ₖ (1 : CMatrix M M)) * R * (U ⊗ₖ (1 : CMatrix M M))ᴴ) (q, k) (q, k) =
    ∑ p : Path, R (p, k) (p, k) := by
  have hSlice : ∀ q : Path, ((U ⊗ₖ (1 : CMatrix M M)) * R * (U ⊗ₖ (1 : CMatrix M M))ᴴ) (q, k) (q, k) =
      ∑ p2 : Path, ∑ p1 : Path, U q p1 * R (p1, k) (p2, k) * star (U q p2) := by
    intro q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro h; exact (h (Finset.mem_univ k)).elim
    · intro m _ hm; simp [Ne.symm hm]
    · intro h; exact (h (Finset.mem_univ k)).elim
  simp_rw [hSlice]
  rw [Finset.sum_comm]
  trans ∑ p2 : Path, ∑ p1 : Path, (∑ q : Path, star (U q p2) * U q p1) * R (p1, k) (p2, k)
  · refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => by ring
  · refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [Finset.sum_eq_single p2]
    · have h1 : (∑ q : Path, star (U q p2) * U q p2) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU1 p2) p2
      rw [h1, one_mul]
    · intro p1 _ hp1
      have h0 : (∑ q : Path, star (U q p2) * U q p1) = 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Ne.symm hp1] using congrFun (congrFun hU1 p2) p1
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ p2)).elim

/-- Helper: `partialTraceRight ((U ⊗ 1) * R * (U ⊗ 1)ᴴ) = U * partialTraceRight R * Uᴴ`. -/
theorem partialTraceRight_conj_left {M : Type*} [Fintype M] [DecidableEq M]
    (U : CMatrix Path Path) (R : CMatrix (Whole M) (Whole M)) :
    partialTraceRight ((U ⊗ₖ (1 : CMatrix M M)) * R * (U ⊗ₖ (1 : CMatrix M M))ᴴ) =
    U * partialTraceRight R * Uᴴ := by
  ext p1 p2
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply]
  trans ∑ m : M, ∑ q2 : Path, ∑ q1 : Path, U p1 q1 * R (q1, m) (q2, m) * star (U p2 q2)
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q2 _ => ?_
    rw [Finset.sum_eq_single m]
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q1 _ => ?_
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hm'; simp [Ne.symm hm']
      · intro h; exact (h (Finset.mem_univ m)).elim
    · intro m' _ hm'; simp [Ne.symm hm']
    · intro h; exact (h (Finset.mem_univ m)).elim
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q2 _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q1 _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]

/-- Local unitary conjugation of `QuantumContext B` by `(UA, UB)`: shifts `ω ↦ (UA ⊗ UB) ω (UA ⊗ UB)ᴴ`
and conjugates `LA, LB, G, T` correspondingly, preserving ALL context invariants and `IsDiagonalB1`. -/
def conjLocalQuantumContext (ctx : QuantumContext B)
    (UA UB : CMatrix Qubit Qubit)
    (hUA1 : UAᴴ * UA = 1) (hUA2 : UA * UAᴴ = 1)
    (hUB1 : UBᴴ * UB = 1) (hUB2 : UB * UBᴴ = 1) : QuantumContext B :=
  let U : CMatrix Path Path := UA ⊗ₖ UB
  let UW : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := U ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))
  have hU1 : Uᴴ * U = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA1, hUB1, Matrix.one_kronecker_one]
  have hU2 : U * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA2, hUB2, Matrix.one_kronecker_one]
  have hUW1 : UWᴴ * UW = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hU1, Matrix.mul_one, Matrix.one_kronecker_one]
  have hUW2 : UW * UWᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hU2, Matrix.mul_one, Matrix.one_kronecker_one]
  have hConjCancel : ∀ (A B' : CMatrix Qubit Qubit),
      Aᴴ * A = 1 → A * Aᴴ = 1 → (A * B' * Aᴴ)ᴴ * (A * B' * Aᴴ) = A * (B'ᴴ * B') * Aᴴ := by
    intro A B' h1 _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A, h1, Matrix.one_mul]
  { ω := ctx.ω.encode U hU1
    hSep := by
      obtain ⟨n, p, α, β, hp, hsum, hω⟩ := ctx.hSep
      refine ⟨n, p, fun i => (α i).encode UA hUA1, fun i => (β i).encode UB hUB1, hp, hsum, ?_⟩
      change U * ctx.ω.matrix * Uᴴ = _
      rw [hω, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Density.encode, Matrix.mul_smul, Matrix.smul_mul, U]
      congr 1
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    LA := fun c => UA * ctx.LA c * UAᴴ
    LB := fun c => UB * ctx.LB c * UBᴴ
    hLA_unit := fun c => by
      have h1 : (UA * ctx.LA c * UAᴴ)ᴴ * (UA * ctx.LA c * UAᴴ) = 1 := by
        rw [hConjCancel UA (ctx.LA c) hUA1 hUA2, (ctx.hLA_unit c).1, Matrix.mul_one, hUA2]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    hLB_unit := fun c => by
      have h1 : (UB * ctx.LB c * UBᴴ)ᴴ * (UB * ctx.LB c * UBᴴ) = 1 := by
        rw [hConjCancel UB (ctx.LB c) hUB1 hUB2, (ctx.hLB_unit c).1, Matrix.mul_one, hUB2]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    hLA_sim := by
      obtain ⟨V, hV1, hV2, hEq⟩ := ctx.hLA_sim
      have h1 : (UA * V * UAᴴ)ᴴ * (UA * V * UAᴴ) = 1 := by
        rw [hConjCancel UA V hUA1 hUA2, hV1, Matrix.mul_one, hUA2]
      refine ⟨UA * V * UAᴴ, h1, mul_eq_one_comm.mp h1, ?_⟩
      rw [hEq]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc UAᴴ UA, hUA1, Matrix.one_mul, ← Matrix.mul_assoc UAᴴ UA, hUA1, Matrix.one_mul]
    hLB_sim := by
      obtain ⟨V, hV1, hV2, hEq⟩ := ctx.hLB_sim
      have h1 : (UB * V * UBᴴ)ᴴ * (UB * V * UBᴴ) = 1 := by
        rw [hConjCancel UB V hUB1 hUB2, hV1, Matrix.mul_one, hUB2]
      refine ⟨UB * V * UBᴴ, h1, mul_eq_one_comm.mp h1, ?_⟩
      rw [hEq]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc UBᴴ UB, hUB1, Matrix.one_mul, ← Matrix.mul_assoc UBᴴ UB, hUB1, Matrix.one_mul]
    hTO_not_prop := by
      have hUnconj : ∀ (A X : CMatrix Qubit Qubit), Aᴴ * A = 1 → Aᴴ * (A * X * Aᴴ) * A = X := by
        intro A X h1
        rw [← Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc Aᴴ A, h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
      constructor
      · intro μ hEq
        apply ctx.hTO_not_prop.1 μ
        have h1 := congrArg (fun M => UAᴴ * M * UA) hEq
        simp only [Matrix.mul_smul, Matrix.smul_mul] at h1
        rwa [hUnconj UA _ hUA1, hUnconj UA _ hUA1] at h1
      · intro μ hEq
        apply ctx.hTO_not_prop.2 μ
        have h1 := congrArg (fun M => UBᴴ * M * UB) hEq
        simp only [Matrix.mul_smul, Matrix.smul_mul] at h1
        rwa [hUnconj UB _ hUB1, hUnconj UB _ hUB1] at h1
    hTO_not_same_ray_A := by
      intro u τ hτ hω hSame
      apply ctx.hTO_not_same_ray_A (fun i => UAᴴ.mulVec (u i)) (fun i => UBᴴ * τ i * UB)
      · intro i; exact (hτ i).conjTranspose_mul_mul_same UB
      · have h1 := congrArg (fun M => Uᴴ * M * U) hω
        dsimp only at h1
        change Uᴴ * (U * ctx.ω.matrix * Uᴴ) * U = _ at h1
        have hL : Uᴴ * (U * ctx.ω.matrix * Uᴴ) * U = ctx.ω.matrix := by
          rw [← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, Matrix.mul_assoc, hU1, Matrix.mul_one]
        rw [hL] at h1
        rw [h1, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        congr 1
        ext a1 a2
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
          Matrix.mulVec, dotProduct, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul, star_star]
        ring
      · intro i
        obtain ⟨μ, hμ⟩ := hSame i
        refine ⟨μ, ?_⟩
        have h2 := congrArg (UAᴴ.mulVec) hμ
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h2
        have hL0 : UAᴴ * (UA * ctx.LA 0 * UAᴴ) = ctx.LA 0 * UAᴴ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUA1, Matrix.one_mul]
        have hL1 : UAᴴ * (UA * ctx.LA 1 * UAᴴ) = ctx.LA 1 * UAᴴ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUA1, Matrix.one_mul]
        rw [hL0, hL1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h2
        exact h2
    hTO_not_same_ray_B := by
      intro σ v hσ hω hSame
      apply ctx.hTO_not_same_ray_B (fun i => UAᴴ * σ i * UA) (fun i => UBᴴ.mulVec (v i))
      · intro i; exact (hσ i).conjTranspose_mul_mul_same UA
      · have h1 := congrArg (fun M => Uᴴ * M * U) hω
        dsimp only at h1
        change Uᴴ * (U * ctx.ω.matrix * Uᴴ) * U = _ at h1
        have hL : Uᴴ * (U * ctx.ω.matrix * Uᴴ) * U = ctx.ω.matrix := by
          rw [← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, Matrix.mul_assoc, hU1, Matrix.mul_one]
        rw [hL] at h1
        rw [h1, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        congr 1
        ext b1 b2
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
          Matrix.mulVec, dotProduct, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul, star_star]
        ring
      · intro i
        obtain ⟨μ, hμ⟩ := hSame i
        refine ⟨μ, ?_⟩
        have h2 := congrArg (UBᴴ.mulVec) hμ
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h2
        have hL0 : UBᴴ * (UB * ctx.LB 0 * UBᴴ) = ctx.LB 0 * UBᴴ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUB1, Matrix.one_mul]
        have hL1 : UBᴴ * (UB * ctx.LB 1 * UBᴴ) = ctx.LB 1 * UBᴴ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUB1, Matrix.one_mul]
        rw [hL0, hL1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h2
        exact h2
    G := { W | UWᴴ * W * UW ∈ ctx.G }
    hG_unit := by
      intro W hW
      have hU := ctx.hG_unit _ hW
      have h1 : Wᴴ * W = 1 := by
        have hEq : UW * ((UWᴴ * W * UW)ᴴ * (UWᴴ * W * UW)) * UWᴴ = Wᴴ * W := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc UW UWᴴ, hUW2, Matrix.one_mul,
            ← Matrix.mul_assoc UW UWᴴ, hUW2, Matrix.one_mul, Matrix.mul_one]
        rw [← hEq, hU.1, Matrix.mul_one, hUW2]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    hG_one := by
      change UWᴴ * 1 * UW ∈ ctx.G
      rw [Matrix.mul_one, hUW1]; exact ctx.hG_one
    hG_mul := by
      intro W₁ h₁ W₂ h₂
      change UWᴴ * (W₁ * W₂) * UW ∈ ctx.G
      have hEq : UWᴴ * (W₁ * W₂) * UW = (UWᴴ * W₁ * UW) * (UWᴴ * W₂ * UW) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc UW UWᴴ, hUW2, Matrix.one_mul]
      rw [hEq]; exact ctx.hG_mul _ h₁ _ h₂
    hG_adj := by
      intro W hW
      change UWᴴ * Wᴴ * UW ∈ ctx.G
      have hEq : UWᴴ * Wᴴ * UW = (UWᴴ * W * UW)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hEq]; exact ctx.hG_adj _ hW
    hD_mem := by
      change UWᴴ * sharedTemporalOp (B := B) (fun c => UA * ctx.LA c * UAᴴ)
        (fun c => UB * ctx.LB c * UBᴴ) * UW ∈ ctx.G
      have hEq : UWᴴ * sharedTemporalOp (B := B) (fun c => UA * ctx.LA c * UAᴴ)
          (fun c => UB * ctx.LB c * UBᴴ) * UW = sharedTemporalOp (B := B) ctx.LA ctx.LB := by
        simp only [sharedTemporalOp, Matrix.mul_sum, Matrix.sum_mul, UW, U]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one]
        congr 1
        congr 1
        · rw [← Matrix.mul_assoc UAᴴ, ← Matrix.mul_assoc UAᴴ UA, hUA1, Matrix.one_mul, Matrix.mul_assoc, hUA1, Matrix.mul_one]
        · rw [← Matrix.mul_assoc UBᴴ, ← Matrix.mul_assoc UBᴴ UB, hUB1, Matrix.one_mul, Matrix.mul_assoc, hUB1, Matrix.mul_one]
      rw [hEq]; exact ctx.hD_mem
    T := UW * ctx.T * UWᴴ
    hT_mem := by
      change UWᴴ * (UW * ctx.T * UWᴴ) * UW ∈ ctx.G
      rw [← Matrix.mul_assoc UWᴴ, ← Matrix.mul_assoc UWᴴ UW, hUW1, Matrix.one_mul, Matrix.mul_assoc, hUW1, Matrix.mul_one]
      exact ctx.hT_mem
    hAnn := by
      have hInnerEq : ∀ (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
          (X : CMatrix (Qubit × B) (Qubit × B)),
          W * ((U * ctx.ω.matrix * Uᴴ) ⊗ₖ X) * Wᴴ =
          UW * ((UWᴴ * W * UW) * (ctx.ω.matrix ⊗ₖ X) * (UWᴴ * W * UW)ᴴ) * UWᴴ := by
        intro W X
        have hK : (U * ctx.ω.matrix * Uᴴ) ⊗ₖ X = UW * (ctx.ω.matrix ⊗ₖ X) * UWᴴ := by
          have hUWh : UWᴴ = Uᴴ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) := by
            show (U ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))ᴴ = Uᴴ ⊗ₖ 1
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
          rw [hUWh]
          show (U * ctx.ω.matrix * Uᴴ) ⊗ₖ X = (U ⊗ₖ 1) * (ctx.ω.matrix ⊗ₖ X) * (Uᴴ ⊗ₖ 1)
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        rw [hK]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc UW UWᴴ, hUW2, Matrix.one_mul]
        simp only [Matrix.mul_one]
      have hConjDiag : ∀ (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
          (X : CMatrix (Qubit × B) (Qubit × B)) (j : Qubit × B),
          Matrix.trace (compressedEffect (U * ctx.ω.matrix * Uᴴ) W j * X) =
          Matrix.trace (compressedEffect ctx.ω.matrix (UWᴴ * W * UW) j * X) := by
        intro W X j
        rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum, hInnerEq]
        exact sum_diag_conj_left_unitary U hU1 _ j
      intro W hW X hX
      have hX' : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
        refine ⟨fun j => ?_, hX.2⟩
        have h0 := hX.1 j
        change Matrix.trace (compressedEffect (U * ctx.ω.matrix * Uᴴ) (UW * ctx.T * UWᴴ) j * X) = 0 at h0
        rw [hConjDiag] at h0
        have hT0 : UWᴴ * (UW * ctx.T * UWᴴ) * UW = ctx.T := by
          rw [← Matrix.mul_assoc UWᴴ, ← Matrix.mul_assoc UWᴴ UW, hUW1, Matrix.one_mul, Matrix.mul_assoc, hUW1, Matrix.mul_one]
        rwa [hT0] at h0
      have h0 := ctx.hAnn (UWᴴ * W * UW) hW X hX'
      refine ⟨?_, fun j => ?_⟩
      · change partialTraceRight (W * ((U * ctx.ω.matrix * Uᴴ) ⊗ₖ X) * Wᴴ) = 0
        rw [hInnerEq, partialTraceRight_conj_left, h0.1, Matrix.mul_zero, Matrix.zero_mul]
      · change Matrix.trace (compressedEffect (U * ctx.ω.matrix * Uᴴ) W j * X) = 0
        rw [hConjDiag]
        exact h0.2 j }

theorem isDiagonalB1_conjLocal (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (UA UB : CMatrix Qubit Qubit)
    (hUA1 : UAᴴ * UA = 1) (hUA2 : UA * UAᴴ = 1)
    (hUB1 : UBᴴ * UB = 1) (hUB2 : UB * UBᴴ = 1) :
    IsDiagonalB1 (conjLocalQuantumContext ctx UA UB hUA1 hUA2 hUB1 hUB2) := by
  intro i j hij
  let U : CMatrix Path Path := UA ⊗ₖ UB
  let UW : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := U ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))
  have hU1 : Uᴴ * U = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA1, hUB1, Matrix.one_kronecker_one]
  have hUW1 : UWᴴ * UW = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hU1, Matrix.mul_one, Matrix.one_kronecker_one]
  refine ⟨fun k => ?_, (hB1 i j hij).2⟩
  rw [compressedEffect_trace_eq_diag_sum]
  change ∑ q : Path, ((UW * ctx.T * UWᴴ) * ((U * ctx.ω.matrix * Uᴴ) ⊗ₖ matUnit i j) *
      (UW * ctx.T * UWᴴ)ᴴ) (q, k) (q, k) = 0
  have hInner : (UW * ctx.T * UWᴴ) * ((U * ctx.ω.matrix * Uᴴ) ⊗ₖ matUnit i j) * (UW * ctx.T * UWᴴ)ᴴ =
      UW * (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit i j) * ctx.Tᴴ) * UWᴴ := by
    have hK : (U * ctx.ω.matrix * Uᴴ) ⊗ₖ matUnit i j = UW * (ctx.ω.matrix ⊗ₖ matUnit i j) * UWᴴ := by
      have hUWh : UWᴴ = Uᴴ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) := by
        show (U ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))ᴴ = Uᴴ ⊗ₖ 1
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [hUWh]
      show (U * ctx.ω.matrix * Uᴴ) ⊗ₖ matUnit i j = (U ⊗ₖ 1) * (ctx.ω.matrix ⊗ₖ matUnit i j) * (Uᴴ ⊗ₖ 1)
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hK]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc UWᴴ UW, hUW1, Matrix.one_mul,
      ← Matrix.mul_assoc UWᴴ UW, hUW1, Matrix.one_mul]
  rw [hInner, sum_diag_conj_left_unitary U hU1]
  exact b1_annihilates_pop ctx hB1 ctx.T ctx.hT_mem i j k hij

/-- Universal Diagonal B1 computational-basis convexity: for ANY `W ∈ ctx.G` and ANY PSD `ρM`,
`partialTraceRight (W * (ctx.ω ⊗ ρM) * Wᴴ)` equals the nonnegative combination of the
computational-basis outputs `partialTraceRight (W * (ctx.ω ⊗ matUnit i i) * Wᴴ)`. -/
theorem b1_output_eq_diag_sum (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ) =
    ∑ i : Qubit × B, (ρM i i).re • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit i i) * Wᴴ) := by
  have hDecomp : ρM = ∑ i : Qubit × B, ∑ j : Qubit × B, ρM i j • matUnit i j := by
    ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, matUnit, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact (h (Finset.mem_univ c)).elim
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
    · intro h; exact (h (Finset.mem_univ r)).elim
  let Φ : CMatrix (Qubit × B) (Qubit × B) →ₗ[ℂ] CMatrix Path Path :=
    { toFun := fun X => partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ)
      map_add' := fun X Y => by
        have hK : ctx.ω.matrix ⊗ₖ (X + Y) = ctx.ω.matrix ⊗ₖ X + ctx.ω.matrix ⊗ₖ Y := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply, mul_add]
        rw [hK, Matrix.mul_add, Matrix.add_mul]
        ext p1 p2; simp [partialTraceRight, Finset.sum_add_distrib]
      map_smul' := fun c X => by
        have hK : ctx.ω.matrix ⊗ₖ (c • X) = c • (ctx.ω.matrix ⊗ₖ X) := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
        rw [hK, Matrix.mul_smul, Matrix.smul_mul]
        ext p1 p2; simp [partialTraceRight, Finset.mul_sum] }
  have hLinear :
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ) =
      ∑ i : Qubit × B, ∑ j : Qubit × B,
        ρM i j • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit i j) * Wᴴ) := by
    change Φ ρM = ∑ i : Qubit × B, ∑ j : Qubit × B, ρM i j • Φ (matUnit i j)
    conv_lhs => rw [hDecomp]
    simp only [map_sum, map_smul]
  rw [hLinear]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · have hreal : ρM i i = ((ρM i i).re : ℂ) := by
      apply Complex.ext
      · simp
      · exact (Complex.nonneg_iff.mp (hρM.diag_nonneg (i := i))).2.symm
    ext p1 p2
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [hreal]
  · intro j _ hji
    rw [b1_annihilates_matter ctx hB1 W hW i j (Ne.symm hji), smul_zero]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- Local-unitary reduction of PPT: proving PPT on `conjLocalQuantumContext ctx UA UB` and the
conjugated word immediately implies PPT on `ctx` and `word`! -/
theorem ppt_of_conjLocal_ppt (ctx : QuantumContext B)
    (UA UB : CMatrix Qubit Qubit)
    (hUA1 : UAᴴ * UA = 1) (hUA2 : UA * UAᴴ = 1)
    (hUB1 : UBᴴ * UB = 1) (hUB2 : UB * UBᴴ = 1)
    (word : List (LocalLetter B)) (ρM : Density (Qubit × B))
    (hPT : (Classification.partialTranspose (partialTraceRight
      (localCircuit (word.map (LocalLetter.conjLocal UA UB)) *
        ((conjLocalQuantumContext ctx UA UB hUA1 hUA2 hUB1 hUB2).ω.matrix ⊗ₖ ρM.matrix) *
        (localCircuit (word.map (LocalLetter.conjLocal UA UB)))ᴴ))).PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))).PosSemidef := by
  let U : CMatrix Path Path := UA ⊗ₖ UB
  let UW : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := U ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))
  have hU1 : Uᴴ * U = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA1, hUB1, Matrix.one_kronecker_one]
  have hU2 : U * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA2, hUB2, Matrix.one_kronecker_one]
  have hUW1 : UWᴴ * UW = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hU1, Matrix.mul_one, Matrix.one_kronecker_one]
  have hUW2 : UW * UWᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hU2, Matrix.mul_one, Matrix.one_kronecker_one]
  have hCircAll : ∀ w : List (LocalLetter B),
      localCircuit (w.map (LocalLetter.conjLocal UA UB)) = UW * localCircuit w * UWᴴ := by
    intro w
    induction w with
    | nil => simp [localCircuit, hUW2]
    | cons l rest ih =>
      simp only [List.map_cons, localCircuit, ih]
      have hLet : (LocalLetter.conjLocal UA UB l).toMatrix = UW * l.toMatrix * UWᴴ := by
        cases l with
        | siteA g => exact localLiftA_conj_local UA UB hUB2 g
        | siteB h => exact localLiftB_conj_local UA UB hUA2 h
      rw [hLet]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc UWᴴ UW, hUW1, Matrix.one_mul]
  have hCirc := hCircAll word
  have hOut :
      partialTraceRight (localCircuit (word.map (LocalLetter.conjLocal UA UB)) *
        ((conjLocalQuantumContext ctx UA UB hUA1 hUA2 hUB1 hUB2).ω.matrix ⊗ₖ ρM.matrix) *
        (localCircuit (word.map (LocalLetter.conjLocal UA UB)))ᴴ) =
      U * partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ) * Uᴴ := by
    rw [hCirc]
    have hK : (conjLocalQuantumContext ctx UA UB hUA1 hUA2 hUB1 hUB2).ω.matrix ⊗ₖ ρM.matrix =
        UW * (ctx.ω.matrix ⊗ₖ ρM.matrix) * UWᴴ := by
      have hUWh : UWᴴ = Uᴴ ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)) := by
        show (U ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B)))ᴴ = Uᴴ ⊗ₖ 1
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [hUWh]
      show (U * ctx.ω.matrix * Uᴴ) ⊗ₖ ρM.matrix = (U ⊗ₖ 1) * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (Uᴴ ⊗ₖ 1)
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hK]
    have hMid :
        (UW * localCircuit word * UWᴴ) * (UW * (ctx.ω.matrix ⊗ₖ ρM.matrix) * UWᴴ) *
          (UW * localCircuit word * UWᴴ)ᴴ =
        UW * (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ) * UWᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc UWᴴ UW, hUW1, Matrix.one_mul,
        ← Matrix.mul_assoc UWᴴ UW, hUW1, Matrix.one_mul]
    rw [hMid]
    exact partialTraceRight_conj_left U _
  rw [hOut] at hPT
  have hUnconj := partialTranspose_conj_local_posSemidef UAᴴ UBᴴ _ hPT
  have hEq :
      (UAᴴ ⊗ₖ UBᴴ) * (U * partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ) * Uᴴ) *
        (UAᴴ ⊗ₖ UBᴴ)ᴴ =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ) := by
    have h1 : (UAᴴ ⊗ₖ UBᴴ) = Uᴴ := (Matrix.conjTranspose_kronecker UA UB).symm
    rw [h1, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ U,
      hU1, Matrix.one_mul, Matrix.mul_assoc, hU1, Matrix.mul_one]
  rwa [hEq] at hUnconj

/-- Reduced `A`-marginal `ω_A = Tr_B(ω)`. -/
def reducedA (ω : CMatrix Path Path) : CMatrix Qubit Qubit :=
  fun a1 a2 => ∑ b : Qubit, ω (a1, b) (a2, b)

/-- Reduced `B`-marginal `ω_B = Tr_A(ω)`. -/
def reducedB (ω : CMatrix Path Path) : CMatrix Qubit Qubit :=
  fun b1 b2 => ∑ a : Qubit, ω (a, b1) (a, b2)

theorem trace_reducedA (ω : Density Path) : Matrix.trace (reducedA ω.matrix) = 1 := by
  have h := ω.trace_one
  simpa [Matrix.trace, Matrix.diag_apply, reducedA, Fintype.sum_prod_type] using h

theorem trace_reducedB (ω : Density Path) : Matrix.trace (reducedB ω.matrix) = 1 := by
  have h := ω.trace_one
  rw [Matrix.trace] at h ⊢
  simp only [Matrix.diag_apply, reducedB, Fintype.sum_prod_type] at h ⊢
  rw [Finset.sum_comm]
  exact h

/-- `A`-slice of `ω` along any `O : CMatrix Qubit Qubit`: `sliceA ω O = Tr_B((I_A ⊗ O) ω)`. -/
def sliceA (ω : CMatrix Path Path) (O : CMatrix Qubit Qubit) : CMatrix Qubit Qubit :=
  fun a1 a2 => ∑ b1 : Qubit, ∑ b2 : Qubit, ω (a1, b1) (a2, b2) * O b2 b1

/-- Linear map `O ↦ sliceA ω O = Tr_B((I_A ⊗ O) ω)`. -/
def sliceALinear (ω : CMatrix Path Path) : CMatrix Qubit Qubit →ₗ[ℂ] CMatrix Qubit Qubit where
  toFun := sliceA ω
  map_add' := fun O₁ O₂ => by ext a1 a2; simp only [sliceA, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := fun c O => by
    ext a1 a2
    simp only [sliceA, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring

/-- Complex `A`-slice subspace `S_A^ω := range (sliceALinear ω)`. -/
def sliceSubspaceA (ω : CMatrix Path Path) : Submodule ℂ (CMatrix Qubit Qubit) :=
  LinearMap.range (sliceALinear ω)

theorem reducedA_mem_sliceSubspaceA (ω : CMatrix Path Path) :
    reducedA ω ∈ sliceSubspaceA ω := by
  refine ⟨1, ?_⟩
  ext a1 a2
  simp only [sliceALinear, LinearMap.coe_mk, AddHom.coe_mk, sliceA, reducedA, Matrix.one_apply]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.sum_eq_single b1]
  · simp
  · intro b2 _ hb2; simp [hb2]
  · intro h; exact (h (Finset.mem_univ b1)).elim

/-- Exact `oneSiteA` B1 slicing lemma: for any `g` with `localLiftA g ∈ ctx.G` under `IsDiagonalB1 ctx`,
EVERY slice `Y ∈ sliceSubspaceA ctx.ω.matrix` satisfies `partialTraceRight (g * (Y ⊗ matUnit i j) * gᴴ) = 0`
for all `i ≠ j`, AND `partialTraceLeftQ (g * (reducedA ctx.ω.matrix ⊗ matUnit i j) * gᴴ) k k = 0`! -/
theorem oneSiteA_b1_of_slice (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    (∀ Y ∈ sliceSubspaceA ctx.ω.matrix, ∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (g * (Y ⊗ₖ matUnit i j) * gᴴ) = 0) ∧
    (∀ i j k : Qubit × B, i ≠ j →
      partialTraceLeftQ (g * (reducedA ctx.ω.matrix ⊗ₖ matUnit i j) * gᴴ) k k = 0) := by
  constructor
  · rintro _ ⟨O, rfl⟩ i j hij
    have hMat := b1_annihilates_matter ctx hB1 (localLiftA g) hg i j hij
    ext c1 c2
    have hSum : ∑ b1 : Qubit, ∑ b2 : Qubit,
        partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ matUnit i j) * (localLiftA g)ᴴ)
          (c1, b1) (c2, b2) * O b2 b1 = 0 := by
      simp [hMat]
    simp only [Matrix.zero_apply]
    rw [← hSum]
    simp only [sliceALinear, LinearMap.coe_mk, AddHom.coe_mk, sliceA, partialTraceRight, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit]
    have hLHS :
        (∑ m : Qubit × B, ∑ x2 : Qubit × (Qubit × B),
          (∑ x1 : Qubit × (Qubit × B),
            g (c1, m) x1 *
              ((∑ b1 : Qubit, ∑ b2 : Qubit, ctx.ω.matrix (x1.1, b1) (x2.1, b2) * O b2 b1) *
               if x1.2 = i ∧ x2.2 = j then 1 else 0)) *
          star (g (c2, m) x2)) =
        ∑ m : Qubit × B, ∑ a2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
          g (c1, m) (a1, i) * ctx.ω.matrix (a1, b1) (a2, b2) * O b2 b1 * star (g (c2, m) (a2, j)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_eq_single i]
        · simp only [and_self, ite_true, mul_one, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
        · intro m1 _ hm1; simp [hm1]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · intro m2 _ hm2
        have h0 : ∀ x1 : Qubit × (Qubit × B), ¬ (x1.2 = i ∧ m2 = j) := fun _ h => hm2 h.2
        simp [h0]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hRHS :
        (∑ b1 : Qubit, ∑ b2 : Qubit,
          (∑ m : Qubit × B, ∑ y2 : Whole (Qubit × B),
            (∑ y1 : Whole (Qubit × B),
              localLiftA g ((c1, b1), m) y1 *
                (ctx.ω.matrix y1.1 y2.1 * if y1.2 = i ∧ y2.2 = j then 1 else 0)) *
            star (localLiftA g ((c2, b2), m) y2)) *
          O b2 b1) =
        ∑ m : Qubit × B, ∑ a2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
          g (c1, m) (a1, i) * ctx.ω.matrix (a1, b1) (a2, b2) * O b2 b1 * star (g (c2, m) (a2, j)) := by
      have hInner : ∀ b1 b2 : Qubit,
          (∑ m : Qubit × B, ∑ y2 : Whole (Qubit × B),
            (∑ y1 : Whole (Qubit × B),
              localLiftA g ((c1, b1), m) y1 *
                (ctx.ω.matrix y1.1 y2.1 * if y1.2 = i ∧ y2.2 = j then 1 else 0)) *
            star (localLiftA g ((c2, b2), m) y2)) *
          O b2 b1 =
          ∑ m : Qubit × B, ∑ a2 : Qubit, ∑ a1 : Qubit,
            g (c1, m) (a1, i) * ctx.ω.matrix (a1, b1) (a2, b2) * O b2 b1 * star (g (c2, m) (a2, j)) := by
        intro b1 b2
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_mul, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_eq_single b2]
        · rw [Finset.sum_mul, Finset.sum_eq_single j]
          · simp only [localLiftA_apply, ite_true, one_mul]
            rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.sum_eq_single b1]
            · rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_eq_single i]
              · simp [localLiftA_apply]; ring
              · intro m1 _ hm1; simp [hm1]
              · intro h; exact (h (Finset.mem_univ i)).elim
            · intro b1' _ hb1'
              rw [Finset.sum_mul, Finset.sum_mul]
              apply Finset.sum_eq_zero; intro m1 _; simp [localLiftA_apply, Ne.symm hb1']
            · intro h; exact (h (Finset.mem_univ b1)).elim
          · intro m2 _ hm2
            have h0 : ∀ y1 : Whole (Qubit × B), ¬ (y1.2 = i ∧ m2 = j) := fun _ h => hm2 h.2
            simp [h0]
          · intro h; exact (h (Finset.mem_univ j)).elim
        · intro b2' _ hb2'
          rw [Finset.sum_mul]
          apply Finset.sum_eq_zero; intro m2 _; simp [localLiftA_apply, Ne.symm hb2']
        · intro h; exact (h (Finset.mem_univ b2)).elim
      simp_rw [hInner]
      trans ∑ b1 : Qubit, ∑ m : Qubit × B, ∑ a2 : Qubit, ∑ a1 : Qubit, ∑ b2 : Qubit,
          g (c1, m) (a1, i) * ctx.ω.matrix (a1, b1) (a2, b2) * O b2 b1 * star (g (c2, m) (a2, j))
      · refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_comm]
    exact hLHS.trans hRHS.symm
  · intro i j k hij
    have hPop := b1_annihilates_pop ctx hB1 (localLiftA g) hg i j k hij
    rw [← hPop]
    simp only [partialTraceLeftQ, reducedA, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, matUnit]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hL :
        (∑ x2 : Qubit × (Qubit × B),
          (∑ x1 : Qubit × (Qubit × B),
            g (a, k) x1 *
              ((∑ b : Qubit, ctx.ω.matrix (x1.1, b) (x2.1, b)) * if x1.2 = i ∧ x2.2 = j then 1 else 0)) *
          star (g (a, k) x2)) =
        ∑ b : Qubit, ∑ a2 : Qubit, ∑ a1 : Qubit,
          g (a, k) (a1, i) * ctx.ω.matrix (a1, b) (a2, b) * star (g (a, k) (a2, j)) := by
      have h1 :
          (∑ x2 : Qubit × (Qubit × B),
            (∑ x1 : Qubit × (Qubit × B),
              g (a, k) x1 *
                ((∑ b : Qubit, ctx.ω.matrix (x1.1, b) (x2.1, b)) * if x1.2 = i ∧ x2.2 = j then 1 else 0)) *
            star (g (a, k) x2)) =
          ∑ a2 : Qubit, ∑ a1 : Qubit, ∑ b : Qubit,
            g (a, k) (a1, i) * ctx.ω.matrix (a1, b) (a2, b) * star (g (a, k) (a2, j)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_eq_single j]
        · rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.sum_eq_single i]
          · simp only [and_self, ite_true, mul_one, Finset.mul_sum, Finset.sum_mul]
          · intro m1 _ hm1; simp [hm1]
          · intro h; exact (h (Finset.mem_univ i)).elim
        · intro m2 _ hm2
          have h0 : ∀ x1 : Qubit × (Qubit × B), ¬ (x1.2 = i ∧ m2 = j) := fun _ h => hm2 h.2
          simp [h0]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [h1]
      trans ∑ a2 : Qubit, ∑ b : Qubit, ∑ a1 : Qubit,
          g (a, k) (a1, i) * ctx.ω.matrix (a1, b) (a2, b) * star (g (a, k) (a2, j))
      · refine Finset.sum_congr rfl fun a2 _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    have hR :
        (∑ b : Qubit, ∑ y2 : Whole (Qubit × B),
          (∑ y1 : Whole (Qubit × B),
            localLiftA g ((a, b), k) y1 *
              (ctx.ω.matrix y1.1 y2.1 * if y1.2 = i ∧ y2.2 = j then 1 else 0)) *
          star (localLiftA g ((a, b), k) y2)) =
        ∑ b : Qubit, ∑ a2 : Qubit, ∑ a1 : Qubit,
          g (a, k) (a1, i) * ctx.ω.matrix (a1, b) (a2, b) * star (g (a, k) (a2, j)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single j]
        · simp only [localLiftA_apply, ite_true, one_mul]
          rw [Fintype.sum_prod_type, Finset.sum_mul, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_mul, Finset.sum_eq_single i]
            · simp [localLiftA_apply]
            · intro m1 _ hm1; simp [hm1]
            · intro h; exact (h (Finset.mem_univ i)).elim
          · intro b1 _ hb1; rw [Finset.sum_mul]; apply Finset.sum_eq_zero; intro m1 _; simp [localLiftA_apply, Ne.symm hb1]
          · intro h; exact (h (Finset.mem_univ b)).elim
        · intro m2 _ hm2
          have h0 : ∀ y1 : Whole (Qubit × B), ¬ (y1.2 = i ∧ m2 = j) := fun _ h => hm2 h.2
          simp [h0]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · intro b2 _ hb2; apply Finset.sum_eq_zero; intro m2 _; simp [localLiftA_apply, Ne.symm hb2]
      · intro h; exact (h (Finset.mem_univ b)).elim
    exact hL.trans hR.symm

/-- Exact dimension bounds `1 ≤ Module.finrank ℂ (sliceSubspaceA ω.matrix) ≤ 4`. -/
theorem finrank_sliceSubspaceA_bounds (ω : Density Path) :
    1 ≤ Module.finrank ℂ (sliceSubspaceA ω.matrix) ∧
    Module.finrank ℂ (sliceSubspaceA ω.matrix) ≤ 4 := by
  constructor
  · have hNe : reducedA ω.matrix ≠ 0 := by
      intro h0
      have hTr := trace_reducedA ω
      rw [h0, Matrix.trace_zero] at hTr
      exact zero_ne_one hTr
    have hPos : 0 < Module.finrank ℂ (sliceSubspaceA ω.matrix) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨reducedA ω.matrix, reducedA_mem_sliceSubspaceA ω.matrix⟩,
        fun h => hNe (congrArg Subtype.val h)⟩
    omega
  · calc Module.finrank ℂ (sliceSubspaceA ω.matrix)
        ≤ Module.finrank ℂ (CMatrix Qubit Qubit) := Submodule.finrank_le _
      _ = 4 := by
        rw [Module.finrank_matrix]
        simp

/-- Operator-Schmidt symmetry: `sliceSubspaceA` of `ctx.swap.ω` has the exact same complex dimension
as `sliceSubspaceA` of `ctx.ω`! -/
theorem finrank_sliceSubspaceA_swap (ω : CMatrix Path Path) :
    Module.finrank ℂ (sliceSubspaceA (swapPathMatrix ω)) =
    Module.finrank ℂ (sliceSubspaceA ω) := by
  let f := sliceALinear ω
  let g := sliceALinear (swapPathMatrix ω)
  have hAdj : ∀ O P : CMatrix Qubit Qubit,
      Matrix.trace (f O * P) = Matrix.trace (O * g P) := by
    intro O P
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, f, g, sliceALinear,
      LinearMap.coe_mk, AddHom.coe_mk, sliceA, swapPathMatrix, Matrix.submatrix_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Finset.sum_mul, Finset.mul_sum]
    trans ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
        ω (a1, b1) (a2, b2) * O b2 b1 * P a2 a1
    · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
        Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
    · trans ∑ b2 : Qubit, ∑ b1 : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit,
          ω (a1, b1) (a2, b2) * O b2 b1 * P a2 a1
      · rw [Finset.sum_comm]
        trans ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ b1 : Qubit, ∑ a1 : Qubit,
            ω (a1, b1) (a2, b2) * O b2 b1 * P a2 a1
        · refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.sum_comm]
          trans ∑ b1 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit,
              ω (a1, b1) (a2, b2) * O b2 b1 * P a2 a1
          · refine Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
          · rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b2 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b1 _ =>
          Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by ring
  let pair : CMatrix Qubit Qubit →ₗ[ℂ] Module.Dual ℂ (CMatrix Qubit Qubit) :=
    { toFun := fun P =>
        { toFun := fun X => Matrix.trace (X * P)
          map_add' := fun X Y => by rw [Matrix.add_mul, Matrix.trace_add]
          map_smul' := fun c X => by rw [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] }
      map_add' := fun P₁ P₂ => by ext X; simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c P => by ext X; simp [Matrix.trace_smul] }
  have hPairInj : Function.Injective pair := by
    intro P₁ P₂ hEq
    ext a b
    have h1 := LinearMap.congr_fun hEq (matUnit b a)
    simp only [pair, LinearMap.coe_mk, AddHom.coe_mk] at h1
    have hTr : ∀ P : CMatrix Qubit Qubit, Matrix.trace (matUnit b a * P) = P a b := by
      intro P
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ a)).elim
      · intro r _ hr; apply Finset.sum_eq_zero; intro k _; simp [hr]
      · intro h; exact (h (Finset.mem_univ b)).elim
    rwa [hTr, hTr] at h1
  have hKerEq : LinearMap.ker g =
      Submodule.comap pair (Submodule.dualAnnihilator (LinearMap.range f)) := by
    ext P
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.mem_dualAnnihilator,
      LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro hP O
      change Matrix.trace (f O * P) = 0
      rw [hAdj, hP, Matrix.mul_zero, Matrix.trace_zero]
    · intro hVan
      have h0 : pair (g P) = 0 := by
        ext O
        change Matrix.trace (O * g P) = 0
        rw [← hAdj]
        exact hVan O
      exact hPairInj (by rwa [map_zero])
  have hPairBij : Function.Bijective pair :=
    ⟨hPairInj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq.symm) |>.mp hPairInj⟩
  let pairEquiv : CMatrix Qubit Qubit ≃ₗ[ℂ] Module.Dual ℂ (CMatrix Qubit Qubit) :=
    LinearEquiv.ofBijective pair hPairBij
  have hKerRank : Module.finrank ℂ (LinearMap.ker g) =
      Module.finrank ℂ (Submodule.dualAnnihilator (LinearMap.range f)) := by
    rw [hKerEq]
    exact (LinearEquiv.ofSubmodule' pairEquiv _).finrank_eq
  have hDual := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range f)
  have hRN := LinearMap.finrank_range_add_finrank_ker g
  change Module.finrank ℂ (LinearMap.range g) = Module.finrank ℂ (LinearMap.range f)
  omega

end DiagonalB1Primitives

/-! ### Section 2: Rank `r = 4` Diagonal B1 Closure -/

section Rank4DiagonalB1

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Rank `r = 4` Diagonal B1 Closure (Arbitrary Finite `B`, Arbitrary Depth):**
When `Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 4`, BOTH `sliceSubspaceA` and `sliceSubspaceB`
equal `⊤ = M_2(ℂ)`. By `theorem_B1_r4_block_monomial` (`HeadlineShadowGDecision.lean`), every
`siteA g ∈ ctx.G` and every `siteB h ∈ ctx.G` is `IsBlockMonomial`, hence `blockMonomial_circuit_sep`
yields unconditional `IsPSDProductSum` (and PPT) on every word and every PSD mediator state `ρM`! -/
theorem quantum_diagonal_b1_r4_ppt (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr4 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 4)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B)) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))).PosSemidef := by
  have hTopA : sliceSubspaceA ctx.ω.matrix = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hr4, Module.finrank_matrix]; simp)
  have hTopB : sliceSubspaceA ctx.swap.ω.matrix = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    change Module.finrank ℂ (sliceSubspaceA (swapPathMatrix ctx.ω.matrix)) = _
    rw [finrank_sliceSubspaceA_swap, hr4, Module.finrank_matrix]; simp
  have hBM_A : ∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      localLiftA g ∈ ctx.G → IsBlockMonomial g := by
    intro g hg
    have hgAdj : localLiftA gᴴ ∈ ctx.G := by
      rw [localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
    have hUg := localLiftA_unitary g (ctx.hG_unit _ hg).1
    have hSlice := oneSiteA_b1_of_slice ctx hB1 g hg
    have hSliceAdj := oneSiteA_b1_of_slice ctx hB1 gᴴ hgAdj
    exact theorem_B1_r4_block_monomial g hUg.1 hUg.2
      (fun X i j hij => hSlice.1 X (by rw [hTopA]; trivial) i j hij)
      (fun X i j hij => by
        simpa only [Matrix.conjTranspose_conjTranspose] using
          hSliceAdj.1 X (by rw [hTopA]; trivial) i j hij)
      (reducedA ctx.ω.matrix) (trace_reducedA ctx.ω) (fun i j hij k => hSlice.2 i j k hij)
  have hBM_B : ∀ h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      localLiftB h ∈ ctx.G → IsBlockMonomial h := by
    intro h hh
    have hB1s := isDiagonalB1_swap ctx hB1
    have hSw : localLiftA h ∈ ctx.swap.G := by
      change swapWholeMatrix (localLiftA h) ∈ ctx.G
      have hEq : swapWholeMatrix (localLiftA h) = localLiftB h := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        simp [swapWholeMatrix, swapWholeEquiv, localLiftA_apply, localLiftB_apply]
      rwa [hEq]
    have hSwAdj : localLiftA hᴴ ∈ ctx.swap.G := by
      rw [localLiftA_conjTranspose]; exact ctx.swap.hG_adj _ hSw
    have hUh := localLiftA_unitary h (ctx.swap.hG_unit _ hSw).1
    have hSlice := oneSiteA_b1_of_slice ctx.swap hB1s h hSw
    have hSliceAdj := oneSiteA_b1_of_slice ctx.swap hB1s hᴴ hSwAdj
    exact theorem_B1_r4_block_monomial h hUh.1 hUh.2
      (fun X i j hij => hSlice.1 X (by rw [hTopB]; trivial) i j hij)
      (fun X i j hij => by
        simpa only [Matrix.conjTranspose_conjTranspose] using
          hSliceAdj.1 X (by rw [hTopB]; trivial) i j hij)
      (reducedA ctx.swap.ω.matrix) (trace_reducedA ctx.swap.ω) (fun i j hij k => hSlice.2 i j k hij)
  have hBM_all : ∀ l ∈ word, match l with
      | LocalLetter.siteA g => IsBlockMonomial g
      | LocalLetter.siteB h => IsBlockMonomial h := by
    intro l hl
    have hm := hWord l hl
    cases l with
    | siteA g => exact hBM_A g hm
    | siteB h => exact hBM_B h hm
  exact isPSDProductSum_ppt
    (blockMonomial_circuit_sep ctx.ω.matrix (isPSDProductSum_of_separable ctx.hSep)
      word hBM_all ρM.matrix ρM.positive)

end Rank4DiagonalB1

/-! ### Section 3: Rank `r = 3` Diagonal B1 Closure (Arbitrary Finite `B`, Arbitrary Depth) -/

section Rank3DiagonalB1

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem qubit_one_ne_zero : (1 : Qubit) ≠ 0 := by decide
private theorem qubit_zero_ne_one : (0 : Qubit) ≠ 1 := by decide

/-- Uniqueness of PSD square root: if `A, B` are PSD and `A * A = B * B`, then `A = B`. -/
theorem posSemidef_eq_of_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : CMatrix ι ι) (hA : A.PosSemidef) (hB : B.PosSemidef) (hSq : A * A = B * B) :
    A = B := by
  let U : CMatrix ι ι := hA.isHermitian.eigenvectorUnitary
  let d : ι → ℝ := hA.isHermitian.eigenvalues
  let V : CMatrix ι ι := hB.isHermitian.eigenvectorUnitary
  let e : ι → ℝ := hB.isHermitian.eigenvalues
  have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hV1 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary
  have hV2 : V * Vᴴ = 1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hSpecA : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  have hSpecB : B = V * Matrix.diagonal (fun i => (e i : ℂ)) * Vᴴ := by
    simpa only [V, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hB.isHermitian.spectral_theorem
  let D : CMatrix ι ι := Matrix.diagonal (fun i => (d i : ℂ))
  let E : CMatrix ι ι := Matrix.diagonal (fun i => (e i : ℂ))
  let W : CMatrix ι ι := Uᴴ * V
  have hA2 : A * A = U * (D * D) * Uᴴ := by
    rw [hSpecA]
    calc (U * D * Uᴴ) * (U * D * Uᴴ)
        = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hB2 : B * B = V * (E * E) * Vᴴ := by
    rw [hSpecB]
    calc (V * E * Vᴴ) * (V * E * Vᴴ)
        = V * E * (Vᴴ * V) * E * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (E * E) * Vᴴ := by rw [hV1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hComm2 : (D * D) * W = W * (E * E) := by
    have h1 := congrArg (fun X => Uᴴ * X * V) hSq
    rw [hA2, hB2] at h1
    have hL : Uᴴ * (U * (D * D) * Uᴴ) * V = (D * D) * W := by
      calc Uᴴ * (U * (D * D) * Uᴴ) * V
          = (Uᴴ * U) * (D * D) * (Uᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = (D * D) * W := by rw [hU1, Matrix.one_mul]
    have hR : Uᴴ * (V * (E * E) * Vᴴ) * V = W * (E * E) := by
      calc Uᴴ * (V * (E * E) * Vᴴ) * V
          = (Uᴴ * V) * (E * E) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = W * (E * E) := by rw [hV1, Matrix.mul_one]
    dsimp only at h1
    rw [hL, hR] at h1
    exact h1
  have hComm : D * W = W * E := by
    ext i j
    have hij := congrFun (congrFun hComm2 i) j
    have hDD : D * D = Matrix.diagonal (fun k => ((d k * d k : ℝ) : ℂ)) := by
      simp only [D, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]
    have hEE : E * E = Matrix.diagonal (fun k => ((e k * e k : ℝ) : ℂ)) := by
      simp only [E, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]
    rw [hDD, hEE, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    simp only [D, E, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hw : W i j = 0
    · simp [hw]
    · have hsqEq : ((d i * d i : ℝ) : ℂ) = ((e j * e j : ℝ) : ℂ) := by
        have hmul : ((d i * d i : ℝ) : ℂ) * W i j = ((e j * e j : ℝ) : ℂ) * W i j := by
          simpa [mul_comm] using hij
        exact mul_right_cancel₀ hw hmul
      have hsqR : d i * d i = e j * e j := Complex.ofReal_injective hsqEq
      have hdi : 0 ≤ d i := hA.eigenvalues_nonneg i
      have hej : 0 ≤ e j := hB.eigenvalues_nonneg j
      have hde : d i = e j := by nlinarith
      rw [hde]; ring
  rw [hSpecA, hSpecB]
  calc U * D * Uᴴ
      = U * D * (Uᴴ * (V * Vᴴ)) := by rw [hV2, Matrix.mul_one]
    _ = U * (D * W) * Vᴴ := by simp only [W, Matrix.mul_assoc]
    _ = U * (W * E) * Vᴴ := by rw [hComm]
    _ = (U * Uᴴ) * V * E * Vᴴ := by simp only [W, Matrix.mul_assoc]
    _ = V * E * Vᴴ := by rw [hU2, Matrix.one_mul]

/-- Local unitary conjugation formula on `sliceA`: `sliceA ((UA ⊗ UB) ω (UA ⊗ UB)ᴴ) O = UA * sliceA ω (UBᴴ * O * UB) * UAᴴ`. -/
theorem sliceA_conj_local (ω : CMatrix Path Path)
    (UA UB O : CMatrix Qubit Qubit) :
    sliceA ((UA ⊗ₖ UB) * ω * (UA ⊗ₖ UB)ᴴ) O =
    UA * sliceA ω (UBᴴ * O * UB) * UAᴴ := by
  ext a1 a2
  simp only [sliceA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, star_mul]
  ring

/-- Local unitary conjugation `(UA ⊗ₖ UB)` preserves `Module.finrank ℂ (sliceSubspaceA ω)`. -/
theorem finrank_sliceSubspaceA_conjLocal (ω : CMatrix Path Path)
    (UA UB : CMatrix Qubit Qubit)
    (hUA1 : UAᴴ * UA = 1) (hUA2 : UA * UAᴴ = 1)
    (hUB1 : UBᴴ * UB = 1) (_hUB2 : UB * UBᴴ = 1) :
    Module.finrank ℂ (sliceSubspaceA ((UA ⊗ₖ UB) * ω * (UA ⊗ₖ UB)ᴴ)) =
    Module.finrank ℂ (sliceSubspaceA ω) := by
  have hSliceConj : ∀ O : CMatrix Qubit Qubit,
      sliceA ((UA ⊗ₖ UB) * ω * (UA ⊗ₖ UB)ᴴ) O =
      UA * sliceA ω (UBᴴ * O * UB) * UAᴴ := sliceA_conj_local ω UA UB
  let conjA : CMatrix Qubit Qubit ≃ₗ[ℂ] CMatrix Qubit Qubit :=
    { toFun := fun X => UA * X * UAᴴ
      invFun := fun X => UAᴴ * X * UA
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp
      left_inv := fun X => by
        calc UAᴴ * (UA * X * UAᴴ) * UA
            = (UAᴴ * UA) * X * (UAᴴ * UA) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [hUA1, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun X => by
        calc UA * (UAᴴ * X * UA) * UAᴴ
            = (UA * UAᴴ) * X * (UA * UAᴴ) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [hUA2, Matrix.one_mul, Matrix.mul_one] }
  have hMap : sliceSubspaceA ((UA ⊗ₖ UB) * ω * (UA ⊗ₖ UB)ᴴ) =
      Submodule.map conjA.toLinearMap (sliceSubspaceA ω) := by
    ext Y
    simp only [sliceSubspaceA, LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨O, rfl⟩
      refine ⟨sliceA ω (UBᴴ * O * UB), ⟨UBᴴ * O * UB, rfl⟩, ?_⟩
      exact (hSliceConj O).symm
    · rintro ⟨Z, ⟨O, rfl⟩, rfl⟩
      refine ⟨UB * O * UBᴴ, ?_⟩
      change sliceA ((UA ⊗ₖ UB) * ω * (UA ⊗ₖ UB)ᴴ) (UB * O * UBᴴ) = UA * sliceA ω O * UAᴴ
      rw [hSliceConj]
      have hCancel : UBᴴ * (UB * O * UBᴴ) * UB = O := by
        calc UBᴴ * (UB * O * UBᴴ) * UB
            = (UBᴴ * UB) * O * (UBᴴ * UB) := by simp only [Matrix.mul_assoc]
          _ = O := by rw [hUB1, Matrix.one_mul, Matrix.mul_one]
      rw [hCancel]
  rw [hMap]
  exact (Submodule.equivMapOfInjective conjA.toLinearMap conjA.injective (sliceSubspaceA ω)).symm.finrank_eq

/-- `reducedA ω.matrix` is positive semidefinite for any `ω : Density Path`. -/
theorem reducedA_posSemidef (ω : Density Path) : (reducedA ω.matrix).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext a1 a2
    simp only [Matrix.conjTranspose_apply, reducedA, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hH := congrFun (congrFun ω.positive.isHermitian (a1, b)) (a2, b)
    simpa [Matrix.conjTranspose_apply] using hH
  · intro x
    have hSum : star x ⬝ᵥ (reducedA ω.matrix).mulVec x =
        ∑ b : Qubit,
          star (fun p : Path => if p.2 = b then x p.1 else 0) ⬝ᵥ
            ω.matrix.mulVec (fun p : Path => if p.2 = b then x p.1 else 0) := by
      simp [dotProduct, Matrix.mulVec, reducedA, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    rw [hSum]
    exact Finset.sum_nonneg fun b _ =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp ω.positive).2 _

/-- If `1 < Module.finrank ℂ (sliceSubspaceA ω.matrix)`, then BOTH diagonal entries of
`reducedA ω.matrix` are strictly positive (`0 < (reducedA ω.matrix a a).re`). -/
theorem reducedA_pos_diag_of_finrank_gt_one (ω : Density Path)
    (hgt : 1 < Module.finrank ℂ (sliceSubspaceA ω.matrix)) (a : Qubit) :
    0 < (reducedA ω.matrix a a).re := by
  have hnn : 0 ≤ (reducedA ω.matrix a a).re :=
    (Complex.nonneg_iff.mp ((reducedA_posSemidef ω).diag_nonneg (i := a))).1
  rcases hnn.lt_or_eq with hpos | hzero
  · exact hpos
  · exfalso
    have hdiag0 : reducedA ω.matrix a a = 0 := by
      apply Complex.ext
      · simp [← hzero]
      · exact (Complex.nonneg_iff.mp ((reducedA_posSemidef ω).diag_nonneg (i := a))).2.symm
    have hωdiag0 : ∀ b : Qubit, ω.matrix (a, b) (a, b) = 0 := by
      have hre : ∑ b : Qubit, (ω.matrix (a, b) (a, b)).re = 0 := by
        have h1 := congrArg Complex.re hdiag0
        simpa [reducedA, Complex.re_sum] using h1
      intro b
      have hbre : (ω.matrix (a, b) (a, b)).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
          (Complex.nonneg_iff.mp (ω.positive.diag_nonneg (i := (a, b')))).1).mp hre b (Finset.mem_univ b)
      apply Complex.ext
      · exact hbre
      · exact (Complex.nonneg_iff.mp (ω.positive.diag_nonneg (i := (a, b)))).2.symm
    have hRow0 : ∀ (b : Qubit) (p : Path), ω.matrix (a, b) p = 0 ∧ ω.matrix p (a, b) = 0 :=
      fun b p => posSemidef_row_zero_of_diag_zero ω.matrix ω.positive (a, b) (hωdiag0 b) p
    let a' : Qubit := 1 - a
    have ha'_ne : a' ≠ a := by fin_cases a <;> decide
    have hSub : sliceSubspaceA ω.matrix ≤ Submodule.span ℂ ({matUnit a' a'} : Set (CMatrix Qubit Qubit)) := by
      rintro _ ⟨O, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨sliceA ω.matrix O a' a', ?_⟩
      ext r c
      simp only [Matrix.smul_apply, matUnit, smul_eq_mul, sliceALinear, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hr : r = a'
      · subst hr
        by_cases hc : c = a'
        · subst hc; simp
        · have hca : c = a := by fin_cases a <;> fin_cases c <;> simp_all [a']
          subst hca; simp only [hc, and_false, ite_false, mul_zero]
          symm
          apply Finset.sum_eq_zero; intro b1 _
          apply Finset.sum_eq_zero; intro b2 _
          rw [(hRow0 b2 (a', b1)).2, zero_mul]
      · have hra : r = a := by fin_cases a <;> fin_cases r <;> simp_all [a']
        subst hra; simp only [hr, false_and, ite_false, mul_zero]
        symm
        apply Finset.sum_eq_zero; intro b1 _
        apply Finset.sum_eq_zero; intro b2 _
        rw [(hRow0 b1 (c, b2)).1, zero_mul]
    have hle : Module.finrank ℂ (sliceSubspaceA ω.matrix) ≤ 1 := by
      calc Module.finrank ℂ (sliceSubspaceA ω.matrix)
          ≤ Module.finrank ℂ (Submodule.span ℂ ({matUnit a' a'} : Set (CMatrix Qubit Qubit))) :=
            Submodule.finrank_mono hSub
        _ ≤ 1 := by simpa using finrank_span_le_card ({matUnit a' a'} : Set (CMatrix Qubit Qubit))
    omega

/-- For any `r = 3` density `ω`, `sliceSubspaceA ω.matrix` is the trace-orthogonal complement of a
nonzero Hermitian `2×2` matrix `N`. -/
theorem r3_exists_hermitian_perp (ω : Density Path)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ω.matrix) = 3) :
    ∃ N : CMatrix Qubit Qubit, N.IsHermitian ∧ N ≠ 0 ∧
      ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA ω.matrix ↔ Matrix.trace (N * Y) = 0 := by
  have hAnnRank : Module.finrank ℂ (Submodule.dualAnnihilator (sliceSubspaceA ω.matrix)) = 1 := by
    have hD := Subspace.finrank_add_finrank_dualAnnihilator_eq (sliceSubspaceA ω.matrix)
    have hFull : Module.finrank ℂ (CMatrix Qubit Qubit) = 4 := by
      rw [Module.finrank_matrix]; simp
    omega
  have hAnnNeBot : Submodule.dualAnnihilator (sliceSubspaceA ω.matrix) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hAnnRank
    omega
  obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAnnNeBot
  let N0 : CMatrix Qubit Qubit := fun a b => φ (matUnit b a)
  have hφ_eq : ∀ Y : CMatrix Qubit Qubit, φ Y = Matrix.trace (N0 * Y) := by
    intro Y
    have hY : Y = ∑ b : Qubit, ∑ a : Qubit, Y b a • matUnit b a := by
      ext r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, matUnit, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact (h (Finset.mem_univ c)).elim
      · intro b _ hb; apply Finset.sum_eq_zero; intro a _; simp [Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ r)).elim
    conv_lhs => rw [hY]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, N0]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hN0_ne : N0 ≠ 0 := by
    intro h0; apply hφ_ne; ext Y; rw [hφ_eq, h0, Matrix.zero_mul, Matrix.trace_zero]; rfl
  have hN0_ann : ∀ Y ∈ sliceSubspaceA ω.matrix, Matrix.trace (N0 * Y) = 0 := by
    intro Y hY
    rw [← hφ_eq]
    have hmem : ∀ w ∈ sliceSubspaceA ω.matrix, φ w = 0 := by simpa using hφ_mem
    exact hmem Y hY
  have hSliceAdj : ∀ Y ∈ sliceSubspaceA ω.matrix, Yᴴ ∈ sliceSubspaceA ω.matrix := by
    rintro _ ⟨O, rfl⟩
    refine ⟨Oᴴ, ?_⟩
    ext a1 a2
    simp only [sliceALinear, LinearMap.coe_mk, AddHom.coe_mk, sliceA, Matrix.conjTranspose_apply,
      star_sum, star_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
    have hH := congrFun (congrFun ω.positive.isHermitian (a1, b2)) (a2, b1)
    simp only [Matrix.conjTranspose_apply] at hH
    rw [hH]; ring
  have hN0Adj_ann : ∀ Y ∈ sliceSubspaceA ω.matrix, Matrix.trace (N0ᴴ * Y) = 0 := by
    intro Y hY
    have h1 := congrArg star (hN0_ann Yᴴ (hSliceAdj Y hY))
    have hTrStar : star (Matrix.trace (N0 * Yᴴ)) = Matrix.trace (N0ᴴ * Y) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hTrStar, star_zero] at h1
    exact h1
  let H1 : CMatrix Qubit Qubit := N0 + N0ᴴ
  let H2 : CMatrix Qubit Qubit := Complex.I • (N0 - N0ᴴ)
  have hH1_herm : H1.IsHermitian := by
    simp [Matrix.IsHermitian, H1, Matrix.conjTranspose_add, add_comm]
  have hH2_herm : H2.IsHermitian := by
    change H2ᴴ = H2
    ext i j
    simp [Matrix.conjTranspose_apply, H2]
    ring
  have hNotBothZero : H1 ≠ 0 ∨ H2 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hN0_ne
    ext i j
    have h1 := congrFun (congrFun h.1 i) j
    have h2 := congrFun (congrFun h.2 i) j
    simp only [H1, H2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at h1 h2
    have h2' : N0 i j - N0ᴴ i j = 0 := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      exact (mul_eq_zero.mp h2).resolve_left hI
    have hsum : (2 : ℂ) * N0 i j = 0 := by linear_combination h1 + h2'
    exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
  have hFinish : ∀ N : CMatrix Qubit Qubit, N.IsHermitian → N ≠ 0 →
      (∀ Y ∈ sliceSubspaceA ω.matrix, Matrix.trace (N * Y) = 0) →
      ∃ N' : CMatrix Qubit Qubit, N'.IsHermitian ∧ N' ≠ 0 ∧
        ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA ω.matrix ↔ Matrix.trace (N' * Y) = 0 := by
    intro N hNh hNne hNann
    refine ⟨N, hNh, hNne, fun Y => ?_⟩
    let ψ : CMatrix Qubit Qubit →ₗ[ℂ] ℂ :=
      { toFun := fun Z => Matrix.trace (N * Z)
        map_add' := fun Z1 Z2 => by rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c Z => by simp }
    have hLe : sliceSubspaceA ω.matrix ≤ LinearMap.ker ψ := fun Z hZ => hNann Z hZ
    have hNeZero : ψ ≠ 0 := by
      intro h0
      apply hNne
      ext a b
      have h1 := LinearMap.congr_fun h0 (matUnit b a)
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, matUnit] at h1
      rw [Finset.sum_eq_single a] at h1
      · rw [Finset.sum_eq_single b] at h1
        · simpa using h1
        · intro c _ hc; simp [hc]
        · intro h; exact (h (Finset.mem_univ b)).elim
      · intro c _ hc
        apply Finset.sum_eq_zero; intro d _
        simp [hc]
      · intro h; exact (h (Finset.mem_univ a)).elim
    have hRangeRank : Module.finrank ℂ (LinearMap.range ψ) = 1 := by
      have hle1 : Module.finrank ℂ (LinearMap.range ψ) ≤ 1 := by
        calc Module.finrank ℂ (LinearMap.range ψ) ≤ Module.finrank ℂ ℂ := Submodule.finrank_le _
          _ = 1 := Module.finrank_self ℂ
      have hne0 : LinearMap.range ψ ≠ ⊥ := by
        intro hb; apply hNeZero; ext Z
        have : ψ Z ∈ (⊥ : Submodule ℂ ℂ) := by rw [← hb]; exact ⟨Z, rfl⟩
        simpa using this
      have hpos : 0 < Module.finrank ℂ (LinearMap.range ψ) :=
        Nat.pos_of_ne_zero fun h0 => hne0 (Submodule.finrank_eq_zero.mp h0)
      omega
    have hKerRank : Module.finrank ℂ (LinearMap.ker ψ) = 3 := by
      have hRN := LinearMap.finrank_range_add_finrank_ker ψ
      have hFull : Module.finrank ℂ (CMatrix Qubit Qubit) = 4 := by
        rw [Module.finrank_matrix]; simp
      omega
    have hEq : sliceSubspaceA ω.matrix = LinearMap.ker ψ :=
      Submodule.eq_of_le_of_finrank_eq hLe (by rw [hr3, hKerRank])
    rw [hEq]; rfl
  rcases hNotBothZero with h1 | h2
  · exact hFinish H1 hH1_herm h1 fun Y hY => by
      simp only [H1, Matrix.add_mul, Matrix.trace_add, hN0_ann Y hY, hN0Adj_ann Y hY, add_zero]
  · exact hFinish H2 hH2_herm h2 fun Y hY => by
      simp only [H2, Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub,
        hN0_ann Y hY, hN0Adj_ann Y hY, sub_zero, smul_zero]

/-- Diagonalize the Hermitian annihilator `N` of an `r = 3` state into `diag(d0, d1)` with `d0 > 0 > d1`
via a local `A`-unitary `UA`. -/
theorem r3_diag_perp_of_hermitian (ω : Density Path)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ω.matrix) = 3) :
    ∃ (UA : CMatrix Qubit Qubit) (d0 d1 : ℝ),
      UAᴴ * UA = 1 ∧ UA * UAᴴ = 1 ∧ 0 < d0 ∧ d1 < 0 ∧
      ∀ Y : CMatrix Qubit Qubit,
        Y ∈ sliceSubspaceA ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix *
          (UA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) ↔
        (d0 : ℂ) * Y 0 0 + (d1 : ℂ) * Y 1 1 = 0 := by
  obtain ⟨N, hNh, hNne, hNiff⟩ := r3_exists_hermitian_perp ω hr3
  let V : CMatrix Qubit Qubit := hNh.eigenvectorUnitary
  let ev : Qubit → ℝ := hNh.eigenvalues
  have hV1 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hNh.eigenvectorUnitary
  have hV2 : V * Vᴴ = 1 := Unitary.coe_mul_star_self hNh.eigenvectorUnitary
  have hSpec : N = V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ := by
    simpa only [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hNh.spectral_theorem
  have hSliceV : ∀ Y : CMatrix Qubit Qubit,
      Y ∈ sliceSubspaceA ((Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix *
        (Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) ↔
      (ev 0 : ℂ) * Y 0 0 + (ev 1 : ℂ) * Y 1 1 = 0 := by
    have hCongr : ∀ O : CMatrix Qubit Qubit,
        sliceA ((Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix *
          (Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) O = Vᴴ * sliceA ω.matrix O * V := fun O => by
      simpa using sliceA_conj_local ω.matrix Vᴴ 1 O
    intro Y
    have hMem : Y ∈ sliceSubspaceA ((Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix *
          (Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) ↔ V * Y * Vᴴ ∈ sliceSubspaceA ω.matrix := by
      constructor
      · rintro ⟨O, rfl⟩
        change V * sliceA ((Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix *
          (Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) O * Vᴴ ∈ sliceSubspaceA ω.matrix
        rw [hCongr O]
        refine ⟨O, ?_⟩
        change sliceA ω.matrix O = V * (Vᴴ * sliceA ω.matrix O * V) * Vᴴ
        calc sliceA ω.matrix O = 1 * sliceA ω.matrix O * 1 := by simp
          _ = (V * Vᴴ) * sliceA ω.matrix O * (V * Vᴴ) := by rw [hV2]
          _ = V * (Vᴴ * sliceA ω.matrix O * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      · rintro ⟨O, hO⟩
        refine ⟨O, ?_⟩
        change sliceA ((Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix *
          (Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) O = Y
        rw [hCongr O]
        change Vᴴ * (sliceALinear ω.matrix O) * V = Y
        rw [hO]
        calc Vᴴ * (V * Y * Vᴴ) * V = (Vᴴ * V) * Y * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = Y := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
    rw [hMem, hNiff, hSpec]
    have hTr : Matrix.trace (V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ * (V * Y * Vᴴ)) =
        (ev 0 : ℂ) * Y 0 0 + (ev 1 : ℂ) * Y 1 1 := by
      have h1 : V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ * (V * Y * Vᴴ) =
          V * (Matrix.diagonal (fun i => (ev i : ℂ)) * Y) * Vᴴ := by
        calc V * Matrix.diagonal (fun i => (ev i : ℂ)) * Vᴴ * (V * Y * Vᴴ)
            = V * Matrix.diagonal (fun i => (ev i : ℂ)) * (Vᴴ * V) * Y * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = V * (Matrix.diagonal (fun i => (ev i : ℂ)) * Y) * Vᴴ := by
              rw [hV1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_cycle, hV1, Matrix.one_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Fin.sum_univ_two]
    rw [hTr]
  -- Check that `ev 0` and `ev 1` have strictly opposite signs using `reducedA` of the conjugated density.
  let ωV : Density Path :=
    { matrix := (Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix * (Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ
      positive := ω.positive.mul_mul_conjTranspose_same _
      trace_one := by
        rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, hV2, Matrix.mul_one,
          Matrix.one_kronecker_one, Matrix.one_mul]
        exact ω.trace_one }
  have hr3V : Module.finrank ℂ (sliceSubspaceA ωV.matrix) = 3 := by
    have h1 := finrank_sliceSubspaceA_conjLocal ω.matrix Vᴴ 1 (by simpa using hV2)
      (by simpa using hV1) (by simp) (by simp)
    simpa [ωV] using h1.trans hr3
  have hp0 : 0 < (reducedA ωV.matrix 0 0).re := reducedA_pos_diag_of_finrank_gt_one ωV (by omega) 0
  have hp1 : 0 < (reducedA ωV.matrix 1 1).re := reducedA_pos_diag_of_finrank_gt_one ωV (by omega) 1
  have hOrth : (ev 0 : ℂ) * reducedA ωV.matrix 0 0 + (ev 1 : ℂ) * reducedA ωV.matrix 1 1 = 0 :=
    (hSliceV (reducedA ωV.matrix)).mp (reducedA_mem_sliceSubspaceA ωV.matrix)
  have hOrthRe : ev 0 * (reducedA ωV.matrix 0 0).re + ev 1 * (reducedA ωV.matrix 1 1).re = 0 := by
    have h1 := congrArg Complex.re hOrth
    simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h1
  have hNotBoth0 : ev 0 ≠ 0 ∨ ev 1 ≠ 0 := by
    by_contra h; push_neg at h; apply hNne; rw [hSpec]
    have hd : Matrix.diagonal (fun i : Qubit => (ev i : ℂ)) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h.1, h.2]
    rw [hd, Matrix.mul_zero, Matrix.zero_mul]
  have hOpp : (0 < ev 0 ∧ ev 1 < 0) ∨ (0 < ev 1 ∧ ev 0 < 0) := by
    rcases lt_trichotomy (ev 0) 0 with hlt | heq | hgt
    · right; exact ⟨by nlinarith, hlt⟩
    · exfalso
      have h1 : ev 1 = 0 := by nlinarith
      rcases hNotBoth0 with h0 | h0 <;> exact h0 (by assumption)
    · left; exact ⟨hgt, by nlinarith⟩
  rcases hOpp with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact ⟨Vᴴ, ev 0, ev 1, by simpa using hV2, by simpa using hV1, h0, h1, hSliceV⟩
  · let X : CMatrix Qubit Qubit := fun i j => if i ≠ j then 1 else 0
    have hX1 : Xᴴ * X = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
    have hX2 : X * Xᴴ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨X * Vᴴ, ev 1, ev 0, ?_, ?_, h1, h0, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc V * Xᴴ * (X * Vᴴ) = V * (Xᴴ * X) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hX1, Matrix.mul_one, hV2]
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc X * Vᴴ * (V * Xᴴ) = X * (Vᴴ * V) * Xᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hV1, Matrix.mul_one, hX2]
    · intro Y
      have hStep : ((X * Vᴴ) ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix *
            ((X * Vᴴ) ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ =
          (X ⊗ₖ (1 : CMatrix Qubit Qubit)) * ωV.matrix * (X ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
        have hL : (X * Vᴴ) ⊗ₖ (1 : CMatrix Qubit Qubit) =
            (X ⊗ₖ (1 : CMatrix Qubit Qubit)) * (Vᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rw [hL, Matrix.conjTranspose_mul]
        simp only [ωV, Matrix.mul_assoc]
      rw [hStep]
      have hCongrX : ∀ O : CMatrix Qubit Qubit,
          sliceA ((X ⊗ₖ (1 : CMatrix Qubit Qubit)) * ωV.matrix * (X ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) O =
          X * sliceA ωV.matrix O * Xᴴ := fun O => by
        simpa using sliceA_conj_local ωV.matrix X 1 O
      have hMemX : Y ∈ sliceSubspaceA ((X ⊗ₖ (1 : CMatrix Qubit Qubit)) * ωV.matrix *
            (X ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) ↔ Xᴴ * Y * X ∈ sliceSubspaceA ωV.matrix := by
        constructor
        · rintro ⟨O, rfl⟩
          refine ⟨O, ?_⟩
          change sliceA ωV.matrix O = Xᴴ * sliceA ((X ⊗ₖ (1 : CMatrix Qubit Qubit)) * ωV.matrix *
            (X ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) O * X
          rw [hCongrX O]
          calc sliceA ωV.matrix O = 1 * sliceA ωV.matrix O * 1 := by simp
            _ = (Xᴴ * X) * sliceA ωV.matrix O * (Xᴴ * X) := by rw [hX1]
            _ = Xᴴ * (X * sliceA ωV.matrix O * Xᴴ) * X := by simp only [Matrix.mul_assoc]
        · rintro ⟨O, hO⟩
          refine ⟨O, ?_⟩
          change sliceA ((X ⊗ₖ (1 : CMatrix Qubit Qubit)) * ωV.matrix *
            (X ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) O = Y
          rw [hCongrX O]
          change X * (sliceALinear ωV.matrix O) * Xᴴ = Y
          rw [hO]
          calc X * (Xᴴ * Y * X) * Xᴴ = (X * Xᴴ) * Y * (X * Xᴴ) := by simp only [Matrix.mul_assoc]
            _ = Y := by rw [hX2, Matrix.one_mul, Matrix.mul_one]
      rw [hMemX, hSliceV]
      have h00 : (Xᴴ * Y * X) 0 0 = Y 1 1 := by
        simp [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      have h11 : (Xᴴ * Y * X) 1 1 = Y 0 0 := by
        simp [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      rw [h00, h11, add_comm]

private theorem complex_mul_star_eq_normSq (z : ℂ) :
    z * star z = (Complex.normSq z : ℂ) := by
  simpa [Complex.star_def] using Complex.mul_conj z

/-- Helper: pairwise orthogonal nonzero vectors in `M → ℂ` are linearly independent, so their
cardinality is bounded by `Fintype.card M`. -/
private theorem card_le_of_pairwise_ortho_ne_zero {M ι : Type*} [Fintype M] [Fintype ι] [DecidableEq ι]
    (v : ι → M → ℂ)
    (hOrtho : ∀ i j : ι, i ≠ j → ∑ m : M, star (v i m) * v j m = 0)
    (hNe : ∀ i : ι, v i ≠ 0) :
    Fintype.card ι ≤ Fintype.card M := by
  have hLI : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hdot : ∑ m : M, star (v i m) * (∑ j : ι, c j • v j) m = 0 := by
      rw [hc]; simp
    have hEval : (∑ m : M, star (v i m) * (∑ j : ι, c j • v j) m) =
        c i * (∑ m : M, star (v i m) * v i m) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun m _ => by ring
      · intro j _ hji
        have hpull : (∑ m : M, star (v i m) * (c j * v j m)) =
            c j * (∑ m : M, star (v i m) * v j m) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        rw [hpull, hOrtho i j (Ne.symm hji), mul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hEval] at hdot
    have hNormNe : (∑ m : M, star (v i m) * v i m) ≠ 0 := by
      intro h0
      apply hNe i
      ext m
      have hre := congrArg Complex.re h0
      have hsum : ∑ m' : M, Complex.normSq (v i m') = 0 := by
        simpa [Complex.re_sum, mul_comm, complex_mul_star_eq_normSq] using hre
      have hm0 : Complex.normSq (v i m) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m' _ => Complex.normSq_nonneg _).mp hsum m (Finset.mem_univ m)
      exact Complex.normSq_eq_zero.mp hm0
    exact (mul_eq_zero.mp hdot).resolve_right hNormNe
  have h1 := LinearIndependent.fintype_card_le_finrank hLI
  simpa [Module.finrank_pi] using h1

/-- Helper (extracted from `r3_oneSite_decomposition`): spectral & bipartite-sign obstruction on
the scaled Gram matrix `Cmat` of Type-A indices. -/
private theorem r3_gram_spectral_obstruction {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgU1 : gᴴ * g = 1)
    (d0 d1 : ℝ) (hd0 : 0 < d0) (hd1 : d1 < 0)
    (isM : M → Prop) [DecidablePred isM]
    (UM : M → CMatrix Qubit Qubit) (φM : M → M → ℂ)
    (ψA : M → Qubit → ℂ) (V0 V1 : M → M → ℂ)
    (hM_prop : ∀ i, isM i → (UM i)ᴴ * UM i = 1 ∧ (∑ m : M, star (φM i m) * φM i m = 1) ∧
      ∀ (a c : Qubit) (m : M), g (c, m) (a, i) = UM i c a * φM i m)
    (hA_prop : ∀ i, ¬ isM i → (∑ c : Qubit, ψA i c * star (ψA i c) = 1) ∧
      (∑ m : M, star (V0 i m) * V0 i m = 1) ∧ (∑ m : M, star (V1 i m) * V1 i m = 1) ∧
      (∑ m : M, star (V0 i m) * V1 i m = 0) ∧
      ∀ (a c : Qubit) (m : M), g (c, m) (a, i) = ψA i c * (if a = 0 then V0 i m else V1 i m))
    (hMM_ortho : ∀ i j, isM i → isM j → i ≠ j → ∑ m : M, star (φM i m) * φM j m = 0)
    (hMA_ortho : ∀ i j, isM i → ¬ isM j →
      (∑ m : M, star (φM i m) * V0 j m = 0) ∧ (∑ m : M, star (φM i m) * V1 j m = 0))
    (hAA_gram : ∀ i j, ¬ isM i → ¬ isM j → i ≠ j →
      (∑ m : M, star (V0 i m) * V1 j m = 0) ∧
      (∑ m : M, star (V1 i m) * V0 j m = 0) ∧
      ((d1 : ℂ) * (∑ m : M, star (V0 i m) * V0 j m) = (d0 : ℂ) * (∑ m : M, star (V1 i m) * V1 j m))) :
    (∀ i j, ¬ isM i → ¬ isM j → ∑ m : M, star (V0 i m) * V1 j m = 0) ∧
    ((∃ i, ¬ isM i) → d0 + d1 = 0) ∧
    (d0 + d1 = 0 →
      ∃ (C : M → M → ℂ) (s : M → ℝ),
        (∀ i, C i i = 0) ∧
        (∀ i j, C j i = star (C i j)) ∧
        (∀ i j, ¬ isM i → ¬ isM j → i ≠ j →
          (∑ m : M, star (V0 i m) * V0 j m = C i j) ∧
          (∑ m : M, star (V1 i m) * V1 j m = - C i j)) ∧
        (∀ i, ¬ isM i → s i = 1 ∨ s i = -1) ∧
        (∀ i j, ¬ isM i → ¬ isM j → C i j ≠ 0 →
          s i = - s j ∧ ∑ c : Qubit, star (ψA i c) * ψA j c = 0) ∧
        (∀ i, ¬ isM i → ∑ j : M, (if ¬ isM j then C i j * C j i else 0) = 1)) := by
  let IA := {i : M // ¬ isM i}
  let Cmat : CMatrix IA IA := fun i j =>
    if i = j then 0 else ((d0 : ℂ)⁻¹) * (∑ m : M, star (V0 i.1 m) * V0 j.1 m)
  have hCmat_herm : Cmat.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Cmat]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ite_false, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
        star_sum]
      rw [mul_comm]; congr 1
      refine Finset.sum_congr rfl fun m _ => by simp only [starRingEnd_self_apply]
  let UC : CMatrix IA IA := hCmat_herm.eigenvectorUnitary
  let lam : IA → ℝ := hCmat_herm.eigenvalues
  have hUC1 : UCᴴ * UC = 1 := Unitary.coe_star_mul_self hCmat_herm.eigenvectorUnitary
  have hSpecC : Cmat = UC * Matrix.diagonal (fun s => (lam s : ℂ)) * UCᴴ := by
    simpa only [UC, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hCmat_herm.spectral_theorem
  have hCmat_eig : ∀ s : IA, Cmat.mulVec (fun i => UC i s) = (lam s : ℂ) • (fun i => UC i s) := by
    intro s; ext i
    have h1 : (Cmat * UC) i s = (UC * Matrix.diagonal (fun t => (lam t : ℂ))) i s := by
      rw [hSpecC]
      calc (UC * Matrix.diagonal (fun t => (lam t : ℂ)) * UCᴴ * UC) i s
          = (UC * Matrix.diagonal (fun t => (lam t : ℂ)) * (UCᴴ * UC)) i s := by simp only [Matrix.mul_assoc]
        _ = (UC * Matrix.diagonal (fun t => (lam t : ℂ))) i s := by rw [hUC1, Matrix.mul_one]
    change ∑ j : IA, Cmat i j * UC j s = (lam s : ℂ) * UC i s
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at h1
    rw [mul_comm]; exact h1
  let w0 : IA → M → ℂ := fun s m => ∑ i : IA, UC i s * V0 i.1 m
  let w1 : IA → M → ℂ := fun s m => ∑ i : IA, UC i s * V1 i.1 m
  have hd0c : (d0 : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hV0_gram : ∀ i j : IA, ∑ m : M, star (V0 i.1 m) * V0 j.1 m =
      (if i = j then 1 else 0) + (d0 : ℂ) * Cmat i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [Cmat, ite_true, mul_zero, add_zero]; exact (hA_prop i.1 i.2).2.1
    · simp only [Cmat, hij, ite_false, zero_add, mul_inv_cancel_left₀ hd0c]
  have hV1_gram : ∀ i j : IA, ∑ m : M, star (V1 i.1 m) * V1 j.1 m =
      (if i = j then 1 else 0) + (d1 : ℂ) * Cmat i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [Cmat, ite_true, mul_zero, add_zero]; exact (hA_prop i.1 i.2).2.2.1
    · have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      have hG := (hAA_gram i.1 j.1 i.2 j.2 hij').2.2
      simp only [Cmat, hij, ite_false, zero_add]
      apply mul_left_cancel₀ hd0c
      rw [← hG]; field_simp [hd0c]
  have hw0_gram : ∀ s t : IA, ∑ m : M, star (w0 s m) * w0 t m =
      if s = t then ((1 + d0 * lam s : ℝ) : ℂ) else 0 := by
    intro s t
    have h1 : (∑ m : M, star (w0 s m) * w0 t m) =
        ∑ i : IA, ∑ j : IA, star (UC i s) * ((if i = j then 1 else 0) + (d0 : ℂ) * Cmat i j) * UC j t := by
      have hExp : ∀ m : M, star (w0 s m) * w0 t m =
          ∑ i : IA, ∑ j : IA, star (UC i s) * UC j t * (star (V0 i.1 m) * V0 j.1 m) := by
        intro m; dsimp only [w0]; rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [star_mul]; ring
      simp_rw [hExp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hV0_gram]; ring
    rw [h1]
    have h2 : (∑ i : IA, ∑ j : IA, star (UC i s) * ((if i = j then 1 else 0) + (d0 : ℂ) * Cmat i j) * UC j t) =
        (1 + (d0 : ℂ) * (lam t : ℂ)) * (∑ i : IA, star (UC i s) * UC i t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heig := congrFun (hCmat_eig t) i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
      have hSplitSum : (∑ j : IA, star (UC i s) * ((if i = j then 1 else 0) + (d0 : ℂ) * Cmat i j) * UC j t) =
          star (UC i s) * UC i t + (d0 : ℂ) * star (UC i s) * (∑ j : IA, Cmat i j * UC j t) := by
        have hIterm : (∑ j : IA, star (UC i s) * (if i = j then (1 : ℂ) else 0) * UC j t) =
            star (UC i s) * UC i t := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [Finset.mul_sum, ← hIterm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hSplitSum, heig]; ring
    rw [h2]
    have hUst : ∑ i : IA, star (UC i s) * UC i t = if s = t then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hUC1 s) t
    rw [hUst]
    by_cases hst : s = t
    · subst hst; simp [Complex.ofReal_add, Complex.ofReal_mul]
    · simp [hst]
  have hw1_gram : ∀ s t : IA, ∑ m : M, star (w1 s m) * w1 t m =
      if s = t then ((1 + d1 * lam s : ℝ) : ℂ) else 0 := by
    intro s t
    have h1 : (∑ m : M, star (w1 s m) * w1 t m) =
        ∑ i : IA, ∑ j : IA, star (UC i s) * ((if i = j then 1 else 0) + (d1 : ℂ) * Cmat i j) * UC j t := by
      have hExp : ∀ m : M, star (w1 s m) * w1 t m =
          ∑ i : IA, ∑ j : IA, star (UC i s) * UC j t * (star (V1 i.1 m) * V1 j.1 m) := by
        intro m; dsimp only [w1]; rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [star_mul]; ring
      simp_rw [hExp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hV1_gram]; ring
    rw [h1]
    have h2 : (∑ i : IA, ∑ j : IA, star (UC i s) * ((if i = j then 1 else 0) + (d1 : ℂ) * Cmat i j) * UC j t) =
        (1 + (d1 : ℂ) * (lam t : ℂ)) * (∑ i : IA, star (UC i s) * UC i t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heig := congrFun (hCmat_eig t) i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
      have hSplitSum : (∑ j : IA, star (UC i s) * ((if i = j then 1 else 0) + (d1 : ℂ) * Cmat i j) * UC j t) =
          star (UC i s) * UC i t + (d1 : ℂ) * star (UC i s) * (∑ j : IA, Cmat i j * UC j t) := by
        have hIterm : (∑ j : IA, star (UC i s) * (if i = j then (1 : ℂ) else 0) * UC j t) =
            star (UC i s) * UC i t := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [Finset.mul_sum, ← hIterm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hSplitSum, heig]; ring
    rw [h2]
    have hUst : ∑ i : IA, star (UC i s) * UC i t = if s = t then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hUC1 s) t
    rw [hUst]
    by_cases hst : s = t
    · subst hst; simp [Complex.ofReal_add, Complex.ofReal_mul]
    · simp [hst]
  have hV01_all : ∀ i j, ¬ isM i → ¬ isM j → ∑ m : M, star (V0 i m) * V1 j m = 0 := by
    intro i j hi hj
    by_cases hij : i = j
    · subst hij; exact (hA_prop i hi).2.2.2.1
    · exact (hAA_gram i j hi hj hij).1
  have hw01_ortho : ∀ s t : IA, ∑ m : M, star (w0 s m) * w1 t m = 0 := by
    intro s t
    have hExp : ∀ m : M, star (w0 s m) * w1 t m =
        ∑ i : IA, ∑ j : IA, star (UC i s) * UC j t * (star (V0 i.1 m) * V1 j.1 m) := by
      intro m; dsimp only [w0, w1]; rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [star_mul]; ring
    simp_rw [hExp]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j _
    rw [← Finset.mul_sum, hV01_all i.1 j.1 i.2 j.2, mul_zero]
  have hφw0_ortho : ∀ (i : M) (hi : isM i) (s : IA), ∑ m : M, star (φM i m) * w0 s m = 0 := by
    intro i hi s
    simp only [w0, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j _
    have hpull : (∑ m : M, star (φM i m) * (UC j s * V0 j.1 m)) =
        UC j s * ∑ m : M, star (φM i m) * V0 j.1 m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hpull, (hMA_ortho i j.1 hi j.2).1, mul_zero]
  have hφw1_ortho : ∀ (i : M) (hi : isM i) (s : IA), ∑ m : M, star (φM i m) * w1 s m = 0 := by
    intro i hi s
    simp only [w1, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j _
    have hpull : (∑ m : M, star (φM i m) * (UC j s * V1 j.1 m)) =
        UC j s * ∑ m : M, star (φM i m) * V1 j.1 m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hpull, (hMA_ortho i j.1 hi j.2).2, mul_zero]
  have hLamZero : ∀ s : IA, 1 + d0 * lam s = 0 ∨ 1 + d1 * lam s = 0 := by
    let IM := {i : M // isM i}
    let S0 := {s : IA // 1 + d0 * lam s ≠ 0}
    let S1 := {s : IA // 1 + d1 * lam s ≠ 0}
    let fam : (IM ⊕ S0 ⊕ S1) → M → ℂ := fun x =>
      match x with
      | Sum.inl i => φM i.1
      | Sum.inr (Sum.inl s) => w0 s.1
      | Sum.inr (Sum.inr s) => w1 s.1
    have hSymm0 : ∀ (u v : M → ℂ), (∑ m : M, star (u m) * v m = 0) →
        ∑ m : M, star (v m) * u m = 0 := by
      intro u v h
      have hs := congrArg star h
      simpa [star_sum, star_mul, mul_comm] using hs
    have hCard := card_le_of_pairwise_ortho_ne_zero fam (by
      intro x y hxy
      rcases x with i | (s | s) <;> rcases y with j | (t | t)
      · exact hMM_ortho i.1 j.1 i.2 j.2 (fun h => hxy (congrArg Sum.inl (Subtype.ext h)))
      · exact hφw0_ortho i.1 i.2 t.1
      · exact hφw1_ortho i.1 i.2 t.1
      · exact hSymm0 _ _ (hφw0_ortho j.1 j.2 s.1)
      · have hst : s.1 ≠ t.1 := fun h => hxy (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h))
        simpa [hst] using hw0_gram s.1 t.1
      · exact hw01_ortho s.1 t.1
      · exact hSymm0 _ _ (hφw1_ortho j.1 j.2 s.1)
      · exact hSymm0 _ _ (hw01_ortho t.1 s.1)
      · have hst : s.1 ≠ t.1 := fun h => hxy (congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h))
        simpa [hst] using hw1_gram s.1 t.1) (by
      intro x h0
      rcases x with i | (s | s)
      · have h1 := (hM_prop i.1 i.2).2.1; simp [fam, h0] at h1
      · have h1 := hw0_gram s.1 s.1
        simp only [fam] at h0; simp only [h0, Pi.zero_apply, star_zero, mul_zero,
          Finset.sum_const_zero, ite_true] at h1
        exact s.2 (Complex.ofReal_injective h1.symm)
      · have h1 := hw1_gram s.1 s.1
        simp only [fam] at h0; simp only [h0, Pi.zero_apply, star_zero, mul_zero,
          Finset.sum_const_zero, ite_true] at h1
        exact s.2 (Complex.ofReal_injective h1.symm))
    simp only [Fintype.card_sum] at hCard
    have hPart : Fintype.card IM + Fintype.card IA = Fintype.card M := by
      have hle : Fintype.card IM ≤ Fintype.card M := Fintype.card_subtype_le isM
      have hc : Fintype.card IA = Fintype.card M - Fintype.card IM := Fintype.card_subtype_compl isM
      omega
    have hS01 : Fintype.card S0 + Fintype.card S1 ≤ Fintype.card IA := by omega
    have hNotBoth : ∀ t : IA, 1 + d0 * lam t ≠ 0 ∨ 1 + d1 * lam t ≠ 0 := by
      intro t
      by_contra h; push_neg at h
      have hlam0 : lam t = 0 := by nlinarith
      rw [hlam0] at h; norm_num at h
    intro s
    by_contra hs; push_neg at hs
    have hCount : Fintype.card IA + 1 ≤ Fintype.card S0 + Fintype.card S1 := by
      have hCard0 : Fintype.card S0 = (Finset.univ.filter fun t : IA => 1 + d0 * lam t ≠ 0).card :=
        Fintype.card_subtype _
      have hCard1 : Fintype.card S1 = (Finset.univ.filter fun t : IA => 1 + d1 * lam t ≠ 0).card :=
        Fintype.card_subtype _
      rw [hCard0, hCard1]
      have hUnion : (Finset.univ.filter fun t : IA => 1 + d0 * lam t ≠ 0) ∪
          (Finset.univ.filter fun t : IA => 1 + d1 * lam t ≠ 0) = Finset.univ := by
        ext t; simp [hNotBoth t]
      have hInter : s ∈ (Finset.univ.filter fun t : IA => 1 + d0 * lam t ≠ 0) ∩
          (Finset.univ.filter fun t : IA => 1 + d1 * lam t ≠ 0) := by
        simp [hs]
      have hCardUI := Finset.card_union_add_card_inter
        (Finset.univ.filter fun t : IA => 1 + d0 * lam t ≠ 0)
        (Finset.univ.filter fun t : IA => 1 + d1 * lam t ≠ 0)
      rw [hUnion, Finset.card_univ] at hCardUI
      have hPos : 1 ≤ ((Finset.univ.filter fun t : IA => 1 + d0 * lam t ≠ 0) ∩
          (Finset.univ.filter fun t : IA => 1 + d1 * lam t ≠ 0)).card :=
        Finset.card_pos.mpr ⟨s, hInter⟩
      omega
    omega
  have hCmat_ortho : ∀ i j : IA, Cmat i j ≠ 0 → ∑ c : Qubit, star (ψA i.1 c) * ψA j.1 c = 0 := by
    intro i j hcij
    have hij : i ≠ j := fun h => hcij (by simp [Cmat, h])
    have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    have hu := congrFun (congrFun hgU1 (0, i.1)) (0, j.1)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq, hij', and_false, ite_false] at hu
    have hProd : (∑ c : Qubit, star (ψA i.1 c) * ψA j.1 c) * ((d0 : ℂ) * Cmat i j) = 0 := by
      have hV := hV0_gram i j
      simp only [hij, ite_false, zero_add] at hV
      rw [← hV, ← hu, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [(hA_prop i.1 i.2).2.2.2.2 0 c m, (hA_prop j.1 j.2).2.2.2.2 0 c m]
      simp only [ite_true, star_mul]; ring
    exact (mul_eq_zero.mp hProd).resolve_right (mul_ne_zero hd0c hcij)
  have hBipSign : ∃ sA : IA → ℝ, (∀ i : IA, sA i = 1 ∨ sA i = -1) ∧
      ∀ i j : IA, Cmat i j ≠ 0 → sA i = - sA j := by
    let isProp : IA → IA → Prop := fun i j => ∃ c : ℂ, ψA j.1 = c • ψA i.1
    let isOrth : IA → IA → Prop := fun i j => ∑ c : Qubit, star (ψA i.1 c) * ψA j.1 c = 0
    have h2D_orth_orth : ∀ u v w : Qubit → ℂ,
        (∑ c : Qubit, u c * star (u c) = 1) →
        (∑ c : Qubit, v c * star (v c) = 1) →
        (∑ c : Qubit, w c * star (w c) = 1) →
        (∑ c : Qubit, star (u c) * v c = 0) →
        (∑ c : Qubit, star (v c) * w c = 0) →
        ∃ α : ℂ, w = α • u := by
      intro u v w hu hv hw huv hvw
      have huv' : star (u 0) * v 0 + star (u 1) * v 1 = 0 := by simpa [Fin.sum_univ_two] using huv
      have hvw' : star (v 0) * w 0 + star (v 1) * w 1 = 0 := by simpa [Fin.sum_univ_two] using hvw
      have hDet : u 0 * w 1 - u 1 * w 0 = 0 := by
        have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
          by_contra h; push_neg at h; simp [Fin.sum_univ_two, h.1, h.2] at hv
        rcases hv01 with hv0 | hv1
        · have hconj : u 0 * star (v 0) + u 1 * star (v 1) = 0 := by
            have hs := congrArg star huv'; simpa [star_add, star_mul, mul_comm] using hs
          have h1 : star (v 0) * (u 0 * w 1 - u 1 * w 0) = 0 := by
            linear_combination w 1 * hconj - u 1 * hvw'
          exact (mul_eq_zero.mp h1).resolve_left (by simp [hv0])
        · have hconj : u 0 * star (v 0) + u 1 * star (v 1) = 0 := by
            have hs := congrArg star huv'; simpa [star_add, star_mul, mul_comm] using hs
          have h1 : star (v 1) * (u 0 * w 1 - u 1 * w 0) = 0 := by
            linear_combination u 0 * hvw' - w 0 * hconj
          exact (mul_eq_zero.mp h1).resolve_left (by simp [hv1])
      have hu01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra h; push_neg at h; simp [Fin.sum_univ_two, h.1, h.2] at hu
      rcases hu01 with hu0 | hu1
      · refine ⟨w 0 * (u 0)⁻¹, ?_⟩; ext q; fin_cases q
        · simp [mul_assoc, inv_mul_cancel₀ hu0]
        · simp only [Pi.smul_apply, smul_eq_mul]
          apply mul_left_cancel₀ hu0
          calc u 0 * w 1 = u 1 * w 0 := by linear_combination hDet
            _ = u 0 * (w 0 * (u 0)⁻¹ * u 1) := by field_simp [hu0]
      · refine ⟨w 1 * (u 1)⁻¹, ?_⟩; ext q; fin_cases q
        · simp only [Pi.smul_apply, smul_eq_mul]
          apply mul_left_cancel₀ hu1
          calc u 1 * w 0 = u 0 * w 1 := by linear_combination -hDet
            _ = u 1 * (w 1 * (u 1)⁻¹ * u 0) := by field_simp [hu1]
        · simp [mul_assoc, inv_mul_cancel₀ hu1]
    let E : IA → IA → Prop := fun i j => isProp i j ∨ isOrth i j
    have hE_refl : ∀ i, E i i := fun i => Or.inl ⟨1, by simp⟩
    have hE_symm : ∀ {i j}, E i j → E j i := by
      intro i j h
      rcases h with ⟨c, hc⟩ | ho
      · have hcne : c ≠ 0 := by
          intro h0; have h1 := (hA_prop j.1 j.2).1; simp [hc, h0] at h1
        exact Or.inl ⟨c⁻¹, by rw [hc, smul_smul, inv_mul_cancel₀ hcne, one_smul]⟩
      · right
        have hs := congrArg star ho
        simpa [isOrth, star_sum, star_mul, mul_comm] using hs
    have hE_trans : ∀ {i j k}, E i j → E j k → E i k := by
      intro i j k hij hjk
      rcases hij with ⟨c1, hc1⟩ | ho1 <;> rcases hjk with ⟨c2, hc2⟩ | ho2
      · exact Or.inl ⟨c2 * c1, by rw [hc2, hc1, smul_smul]⟩
      · right; simp only [isOrth] at ho2 ⊢
        have hc1ne : c1 ≠ 0 := by intro h0; have h1 := (hA_prop j.1 j.2).1; simp [hc1, h0] at h1
        have hpull : (∑ q : Qubit, star (ψA j.1 q) * ψA k.1 q) =
            star c1 * ∑ q : Qubit, star (ψA i.1 q) * ψA k.1 q := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by rw [hc1]; simp [star_mul]; ring
        rw [hpull] at ho2
        exact (mul_eq_zero.mp ho2).resolve_left (by simp [hc1ne])
      · right; simp only [isOrth] at ho1 ⊢
        have hpull : (∑ q : Qubit, star (ψA i.1 q) * ψA k.1 q) =
            c2 * ∑ q : Qubit, star (ψA i.1 q) * ψA j.1 q := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by rw [hc2]; simp; ring
        rw [hpull, ho1, mul_zero]
      · exact Or.inl (h2D_orth_orth (ψA i.1) (ψA j.1) (ψA k.1)
          (hA_prop i.1 i.2).1 (hA_prop j.1 j.2).1 (hA_prop k.1 k.2).1 ho1 ho2)
    let setoid : Setoid IA := ⟨E, ⟨hE_refl, hE_symm, hE_trans⟩⟩
    let rep : IA → IA := fun i => Quotient.out (Quotient.mk setoid i)
    have hRepEq : ∀ {i j}, E i j → rep i = rep j := fun h => by
      simp only [rep]; congr 1; exact Quotient.sound h
    have hRepRel : ∀ i, E (rep i) i := fun i => Quotient.exact (Quotient.out_eq (Quotient.mk setoid i))
    let sA : IA → ℝ := fun i => if isProp (rep i) i then 1 else -1
    refine ⟨sA, fun i => by by_cases h : isProp (rep i) i <;> simp [sA, h], ?_⟩
    intro i j hcij
    have ho : isOrth i j := hCmat_ortho i j hcij
    have hR : rep i = rep j := hRepEq (Or.inr ho)
    have hNotBothProp : ¬ (isProp (rep i) i ∧ isProp (rep j) j) := by
      rintro ⟨⟨ci, hci⟩, ⟨cj, hcj⟩⟩
      rw [← hR] at hcj
      have hcine : ci ≠ 0 := by intro h0; have h1 := (hA_prop i.1 i.2).1; simp [hci, h0] at h1
      have hcjne : cj ≠ 0 := by intro h0; have h1 := (hA_prop j.1 j.2).1; simp [hcj, h0] at h1
      have h1 : (∑ q : Qubit, star (ψA i.1 q) * ψA j.1 q) = star ci * cj * 1 := by
        have hn : ∑ q : Qubit, star (ψA (rep i).1 q) * ψA (rep i).1 q = 1 := by
          simpa [mul_comm] using (hA_prop (rep i).1 (rep i).2).1
        rw [← hn, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by rw [hci, hcj]; simp [star_mul]; ring
      rw [ho] at h1
      have hprod : star ci * cj = 0 := by simpa using h1.symm
      rcases mul_eq_zero.mp hprod with h0 | h0
      · exact hcine (by simpa using h0)
      · exact hcjne h0
    have hNotBothOrth : ¬ (¬ isProp (rep i) i ∧ ¬ isProp (rep j) j) := by
      rintro ⟨hni, hnj⟩
      have hoi : isOrth (rep i) i := (hRepRel i).resolve_left hni
      have hoj : isOrth (rep i) j := by rw [hR]; exact (hRepRel j).resolve_left hnj
      have hoi' : isOrth i (rep i) := by
        have hs := congrArg star hoi; simpa [isOrth, star_sum, star_mul, mul_comm] using hs
      obtain ⟨α, hα⟩ := h2D_orth_orth (ψA i.1) (ψA (rep i).1) (ψA j.1)
        (hA_prop i.1 i.2).1 (hA_prop (rep i).1 (rep i).2).1 (hA_prop j.1 j.2).1 hoi' hoj
      have hαne : α ≠ 0 := by intro h0; have h1 := (hA_prop j.1 j.2).1; simp [hα, h0] at h1
      have h1 : (∑ q : Qubit, star (ψA i.1 q) * ψA j.1 q) = α * 1 := by
        have hn : ∑ q : Qubit, star (ψA i.1 q) * ψA i.1 q = 1 := by
          simpa [mul_comm] using (hA_prop i.1 i.2).1
        rw [← hn, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by rw [hα]; simp; ring
      rw [ho] at h1
      exact hαne (by simpa using h1.symm)
    by_cases hiP : isProp (rep i) i <;> by_cases hjP : isProp (rep j) j
    · exact (hNotBothProp ⟨hiP, hjP⟩).elim
    · simp [sA, hiP, hjP]
    · simp [sA, hiP, hjP]
    · exact (hNotBothOrth ⟨hiP, hjP⟩).elim
  obtain ⟨sA, hsA_pm, hsA_flip⟩ := hBipSign
  have hTiltKill : (∃ i, ¬ isM i) → d0 + d1 = 0 := by
    rintro ⟨i0, hi0⟩
    let s0 : IA := ⟨i0, hi0⟩
    let v : IA → ℂ := fun i => UC i s0
    let w : IA → ℂ := fun i => (sA i : ℂ) * v i
    have hw_eig : Cmat.mulVec w = (-(lam s0) : ℂ) • w := by
      ext i
      have heig := congrFun (hCmat_eig s0) i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, w, v] at heig ⊢
      have hflip : ∀ j : IA, Cmat i j * ((sA j : ℂ) * UC j s0) = -((sA i : ℂ) * (Cmat i j * UC j s0)) := by
        intro j
        by_cases hc : Cmat i j = 0
        · simp [hc]
        · have hs := hsA_flip i j hc
          have hsc : (sA j : ℂ) = -(sA i : ℂ) := by exact_mod_cast (by linarith : sA j = -sA i)
          rw [hsc]; ring
      simp_rw [hflip, Finset.sum_neg_distrib, ← Finset.mul_sum, heig]; ring
    have hw_ne : w ≠ 0 := by
      intro h0
      have hv0 : ∀ i : IA, v i = 0 := fun i => by
        have hi := congrFun h0 i
        have hsne : (sA i : ℂ) ≠ 0 := by
          rcases hsA_pm i with h1 | h1 <;> rw [h1] <;> norm_num
        exact (mul_eq_zero.mp hi).resolve_left hsne
      have h1 := congrFun (congrFun hUC1 s0) s0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hzero : (∑ i : IA, star (UC i s0) * UC i s0) = 0 := by
        apply Finset.sum_eq_zero; intro i _; simp [v] at hv0; simp [hv0 i]
      rw [hzero] at h1; norm_num at h1
    have hExT : ∃ t : IA, ∑ i : IA, star (UC i t) * w i ≠ 0 := by
      by_contra hall; push_neg at hall
      apply hw_ne; ext j
      have hU2 : UC * UCᴴ = 1 := Unitary.coe_mul_star_self hCmat_herm.eigenvectorUnitary
      have h1 : w = (UC * UCᴴ).mulVec w := by rw [hU2, Matrix.one_mulVec]
      rw [h1, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero; intro t _
      have hcol : ∑ i : IA, UCᴴ t i * w i = 0 := by simpa [Matrix.conjTranspose_apply] using hall t
      rw [hcol, mul_zero]
    obtain ⟨t, ht⟩ := hExT
    have hEqLam : (lam t : ℂ) * (∑ i : IA, star (UC i t) * w i) =
        (-(lam s0) : ℂ) * (∑ i : IA, star (UC i t) * w i) := by
      have hLHS : ∑ i : IA, star (UC i t) * (Cmat.mulVec w i) =
          (lam t : ℂ) * (∑ i : IA, star (UC i t) * w i) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hAdj : ∀ j : IA, (∑ i : IA, star (UC i t) * (Cmat i j * w j)) =
            (lam t : ℂ) * (star (UC j t) * w j) := by
          intro j
          have heig := congrArg star (congrFun (hCmat_eig t) j)
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, star_sum, star_mul] at heig
          have hlamR : star (lam t : ℂ) = (lam t : ℂ) := by simp
          rw [hlamR] at heig
          have hCstar : ∀ i : IA, star (Cmat j i) = Cmat i j := fun i => by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hCmat_herm i) j
          simp_rw [hCstar] at heig
          calc (∑ i : IA, star (UC i t) * (Cmat i j * w j))
              = (∑ i : IA, star (UC i t) * Cmat i j) * w j := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = (star (UC j t) * (lam t : ℂ)) * w j := by rw [heig]
            _ = (lam t : ℂ) * (star (UC j t) * w j) := by ring
        simp_rw [hAdj]
      rw [← hLHS, hw_eig]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hNegLam : lam t = - lam s0 := by
      have hc := mul_right_cancel₀ ht hEqLam
      exact_mod_cast hc
    rcases hLamZero s0 with hs0 | hs0 <;> rcases hLamZero t with ht0 | ht0
    · rw [hNegLam] at ht0; linarith
    · rw [hNegLam] at ht0
      have hne : lam s0 ≠ 0 := by intro h0; rw [h0] at hs0; linarith
      have hmul : (d0 + d1) * lam s0 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right hne
    · rw [hNegLam] at ht0
      have hne : lam s0 ≠ 0 := by intro h0; rw [h0] at hs0; linarith
      have hmul : (d0 + d1) * lam s0 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right hne
    · rw [hNegLam] at ht0; linarith
  refine ⟨hV01_all, hTiltKill, ?_⟩
  intro hEq0
  let C : M → M → ℂ := fun i j =>
    if hi : ¬ isM i then if hj : ¬ isM j then (d0 : ℂ) * Cmat ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  let s : M → ℝ := fun i => if hi : ¬ isM i then sA ⟨i, hi⟩ else 1
  have hd1_eq : d1 = -d0 := by linarith
  refine ⟨C, s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; by_cases hi : ¬ isM i <;> simp [C, hi, Cmat]
  · intro i j
    by_cases hi : ¬ isM i
    · by_cases hj : ¬ isM j
      · simp only [C, dif_pos hi, dif_pos hj, star_mul, Complex.star_def, Complex.conj_ofReal]
        rw [mul_comm]; congr 1
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hCmat_herm ⟨j, hj⟩) ⟨i, hi⟩).symm
      · simp only [C, dif_pos hi, dif_neg hj, star_zero]
    · by_cases hj : ¬ isM j
      · simp only [C, dif_neg hi, dif_pos hj, star_zero]
      · simp only [C, dif_neg hi, dif_neg hj, star_zero]
  · intro i j hi hj hij
    have hne : (⟨i, hi⟩ : IA) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
    have h0 := hV0_gram ⟨i, hi⟩ ⟨j, hj⟩
    have h1 := hV1_gram ⟨i, hi⟩ ⟨j, hj⟩
    simp only [hne, ite_false, zero_add] at h0 h1
    simp only [C, dif_pos hi, dif_pos hj]
    refine ⟨h0, ?_⟩
    rw [h1, hd1_eq]; push_cast; ring
  · intro i hi; simpa [s, hi] using hsA_pm ⟨i, hi⟩
  · intro i j hi hj hcij
    simp only [C, dif_pos hi, dif_pos hj] at hcij
    have hcm : Cmat ⟨i, hi⟩ ⟨j, hj⟩ ≠ 0 := (mul_ne_zero_iff.mp hcij).2
    exact ⟨by simpa [s, hi, hj] using hsA_flip ⟨i, hi⟩ ⟨j, hj⟩ hcm,
      hCmat_ortho ⟨i, hi⟩ ⟨j, hj⟩ hcm⟩
  · intro i hi
    have hSqId : ((d0 : ℂ) • Cmat) * ((d0 : ℂ) • Cmat) = 1 := by
      have hSpecD : (d0 : ℂ) • Cmat = UC * Matrix.diagonal (fun t => ((d0 * lam t : ℝ) : ℂ)) * UCᴴ := by
        rw [hSpecC, ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext a b
        by_cases hab : a = b
        · subst hab; simp [Complex.ofReal_mul]
        · simp [hab]
      rw [hSpecD]
      have hD2 : Matrix.diagonal (fun t : IA => ((d0 * lam t : ℝ) : ℂ)) *
          Matrix.diagonal (fun t : IA => ((d0 * lam t : ℝ) : ℂ)) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext a b
        by_cases hab : a = b
        · subst hab
          have hpm : d0 * lam a = -1 ∨ d0 * lam a = 1 := by
            rcases hLamZero a with h | h
            · left; linarith
            · right; rw [hd1_eq] at h; linarith
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          rcases hpm with h | h
          · rw [h]; norm_num
          · rw [h]; norm_num
        · simp [hab]
      calc (UC * Matrix.diagonal (fun t => ((d0 * lam t : ℝ) : ℂ)) * UCᴴ) *
            (UC * Matrix.diagonal (fun t => ((d0 * lam t : ℝ) : ℂ)) * UCᴴ)
          = UC * Matrix.diagonal (fun t => ((d0 * lam t : ℝ) : ℂ)) * (UCᴴ * UC) *
            Matrix.diagonal (fun t => ((d0 * lam t : ℝ) : ℂ)) * UCᴴ := by simp only [Matrix.mul_assoc]
        _ = UC * (Matrix.diagonal (fun t => ((d0 * lam t : ℝ) : ℂ)) *
            Matrix.diagonal (fun t => ((d0 * lam t : ℝ) : ℂ))) * UCᴴ := by
              rw [hUC1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [hD2, Matrix.mul_one]
              exact Unitary.coe_mul_star_self hCmat_herm.eigenvectorUnitary
    have hEntry := congrFun (congrFun hSqId ⟨i, hi⟩) ⟨i, hi⟩
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at hEntry
    rw [← hEntry, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j hj => (⟨j, (Finset.mem_filter.mp hj).2⟩ : IA))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
      (fun j hj => by
        have hj' : ¬ isM j := (Finset.mem_filter.mp hj).2
        simp only [C, dif_pos hi, dif_pos hj'])

/-- **Lemma 4.3.1 (Core `r = 3` One-Site Trichotomy & Bipartite Gram Obstruction, Arbitrary Finite `M`):**
Given `d0 > 0 > d1` and a unitary `g` on `Qubit × M` obeying one-site B1 on
`{Y : d0 * Y 0 0 + d1 * Y 1 1 = 0}`, every index `i : M` splits into Type-M (`isM i`) or
Type-A (`¬ isM i`), and if ANY Type-A index exists then `d0 + d1 = 0` (equatorial plane) with
exact Hermitian involution `C` (`C^2 = 1`, zero diagonal, bipartite sign `s : I_A → {±1}`). -/
theorem r3_oneSite_decomposition {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgU1 : gᴴ * g = 1)
    (d0 d1 : ℝ) (hd0 : 0 < d0) (hd1 : d1 < 0)
    (hB1 : ∀ Y : CMatrix Qubit Qubit, (d0 : ℂ) * Y 0 0 + (d1 : ℂ) * Y 1 1 = 0 →
      ∀ i j : M, i ≠ j → partialTraceRight (g * (Y ⊗ₖ matUnit i j) * gᴴ) = 0) :
    ∃ (isM : M → Prop) (_ : DecidablePred isM)
      (UM : M → CMatrix Qubit Qubit) (φM : M → M → ℂ)
      (ψA : M → Qubit → ℂ) (V0 V1 : M → M → ℂ),
      (∀ i, isM i → (UM i)ᴴ * UM i = 1 ∧ (∑ m : M, star (φM i m) * φM i m = 1) ∧
        ∀ (a c : Qubit) (m : M), g (c, m) (a, i) = UM i c a * φM i m) ∧
      (∀ i, ¬ isM i → (∑ c : Qubit, ψA i c * star (ψA i c) = 1) ∧
        (∑ m : M, star (V0 i m) * V0 i m = 1) ∧
        (∑ m : M, star (V1 i m) * V1 i m = 1) ∧
        (∑ m : M, star (V0 i m) * V1 i m = 0) ∧
        ∀ (a c : Qubit) (m : M), g (c, m) (a, i) = ψA i c * (if a = 0 then V0 i m else V1 i m)) ∧
      (∀ i j, isM i → isM j → i ≠ j → ∑ m : M, star (φM i m) * φM j m = 0) ∧
      (∀ i j, isM i → ¬ isM j →
        (∑ m : M, star (φM i m) * V0 j m = 0) ∧ (∑ m : M, star (φM i m) * V1 j m = 0)) ∧
      (∀ i j, ¬ isM i → ¬ isM j → ∑ m : M, star (V0 i m) * V1 j m = 0) ∧
      ((∃ i, ¬ isM i) → d0 + d1 = 0) ∧
      (d0 + d1 = 0 →
        ∃ (C : M → M → ℂ) (s : M → ℝ),
          (∀ i, C i i = 0) ∧
          (∀ i j, C j i = star (C i j)) ∧
          (∀ i j, ¬ isM i → ¬ isM j → i ≠ j →
            (∑ m : M, star (V0 i m) * V0 j m = C i j) ∧
            (∑ m : M, star (V1 i m) * V1 j m = - C i j)) ∧
          (∀ i, ¬ isM i → (s i = 1 ∨ s i = -1)) ∧
          (∀ i j, ¬ isM i → ¬ isM j → C i j ≠ 0 →
            s i = - s j ∧ ∑ c : Qubit, star (ψA i c) * ψA j c = 0) ∧
          (∀ i, ¬ isM i → ∑ j : M, (if ¬ isM j then C i j * C j i else 0) = 1)) := by
  have hden : 0 < d0 - d1 := by linarith
  let p0 : ℝ := Real.sqrt (-d1 / (d0 - d1))
  let p1 : ℝ := Real.sqrt (d0 / (d0 - d1))
  have hp0_pos : 0 < p0 := Real.sqrt_pos.mpr (div_pos (by linarith) hden)
  have hp1_pos : 0 < p1 := Real.sqrt_pos.mpr (div_pos hd0 hden)
  have hp0_sq : p0 * p0 = -d1 / (d0 - d1) := Real.mul_self_sqrt (le_of_lt (div_pos (by linarith) hden))
  have hp1_sq : p1 * p1 = d0 / (d0 - d1) := Real.mul_self_sqrt (le_of_lt (div_pos hd0 hden))
  have hp_sum : p0 * p0 + p1 * p1 = 1 := by rw [hp0_sq, hp1_sq]; field_simp; ring
  have hp_orth : d0 * (p0 * p0) + d1 * (p1 * p1) = 0 := by rw [hp0_sq, hp1_sq]; field_simp; ring
  let a0 : Qubit → ℂ := fun q => if q = 0 then (p0 : ℂ) else (p1 : ℂ)
  let a1 : Qubit → ℂ := fun q => if q = 0 then (p0 : ℂ) else -(p1 : ℂ)
  let a2 : Qubit → ℂ := fun q => if q = 0 then (p0 : ℂ) else Complex.I * (p1 : ℂ)
  have h10 : (1 : Qubit) ≠ 0 := by decide
  have ha0_norm : ∑ q : Qubit, a0 q * star (a0 q) = 1 := by
    simp only [Fin.sum_univ_two, a0, ite_true, h10, ite_false, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast hp_sum
  have ha1_norm : ∑ q : Qubit, a1 q * star (a1 q) = 1 := by
    simp only [Fin.sum_univ_two, a1, ite_true, h10, ite_false,
      Complex.star_def, map_neg, Complex.conj_ofReal, neg_mul_neg]
    exact_mod_cast hp_sum
  have ha2_norm : ∑ q : Qubit, a2 q * star (a2 q) = 1 := by
    simp only [Fin.sum_univ_two, a2, ite_true, h10, ite_false,
      Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hI : Complex.I * (p1 : ℂ) * (-Complex.I * (p1 : ℂ)) = (p1 : ℂ) * (p1 : ℂ) := by
      calc Complex.I * (p1 : ℂ) * (-Complex.I * (p1 : ℂ))
          = -(Complex.I * Complex.I) * ((p1 : ℂ) * (p1 : ℂ)) := by ring
        _ = (p1 : ℂ) * (p1 : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hI]; exact_mod_cast hp_sum
  have hProjOrth : ∀ (a : Qubit → ℂ),
      a 0 * star (a 0) = ((p0 * p0 : ℝ) : ℂ) → a 1 * star (a 1) = ((p1 * p1 : ℝ) : ℂ) →
      (d0 : ℂ) * (Matrix.vecMulVec a (star a)) 0 0 + (d1 : ℂ) * (Matrix.vecMulVec a (star a)) 1 1 = 0 := by
    intro a h0 h1
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, h0, h1]
    exact_mod_cast hp_orth
  obtain ⟨η0, φ0, hη0, hφ0, hg0⟩ := lemmaR_row_space_orthogonality g hgU1 a0 ha0_norm
    (hB1 _ (hProjOrth a0 (by simp [a0, Complex.ofReal_mul]) (by simp [a0, h10, Complex.ofReal_mul])))
  obtain ⟨η1, φ1, hη1, hφ1, hg1⟩ := lemmaR_row_space_orthogonality g hgU1 a1 ha1_norm
    (hB1 _ (hProjOrth a1 (by simp [a1, Complex.ofReal_mul]) (by simp [a1, h10, Complex.ofReal_mul])))
  obtain ⟨η2, φ2, hη2, hφ2, hg2⟩ := lemmaR_row_space_orthogonality g hgU1 a2 ha2_norm
    (hB1 _ (hProjOrth a2 (by simp [a2, Complex.ofReal_mul]) (by
      simp only [a2, h10, ite_false, star_mul,
        Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul]
      calc Complex.I * (p1 : ℂ) * ((p1 : ℂ) * -Complex.I)
          = -(Complex.I * Complex.I) * ((p1 : ℂ) * (p1 : ℂ)) := by ring
        _ = (p1 : ℂ) * (p1 : ℂ) := by rw [Complex.I_mul_I]; ring)))
  -- Express `g (c, m) (0, i)` and `g (c, m) (1, i)` via `a0, a1`, and use `a2 = ((1+I)/2) a0 + ((1-I)/2) a1`.
  have hCol0 : ∀ (i : M) (c : Qubit) (m : M),
      g (c, m) (0, i) = ((2 * p0 : ℝ) : ℂ)⁻¹ * (η0 i c * φ0 i m + η1 i c * φ1 i m) := by
    intro i c m
    have e0 := hg0 i c m; have e1 := hg1 i c m
    simp only [Fin.sum_univ_two, a0, a1, ite_true, h10, ite_false] at e0 e1
    have hp0ne : ((2 * p0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 2 * p0 ≠ 0)
    apply mul_left_cancel₀ hp0ne
    rw [mul_inv_cancel_left₀ hp0ne]
    push_cast
    linear_combination e0 + e1
  have hCol1 : ∀ (i : M) (c : Qubit) (m : M),
      g (c, m) (1, i) = ((2 * p1 : ℝ) : ℂ)⁻¹ * (η0 i c * φ0 i m - η1 i c * φ1 i m) := by
    intro i c m
    have e0 := hg0 i c m; have e1 := hg1 i c m
    simp only [Fin.sum_univ_two, a0, a1, ite_true, h10, ite_false] at e0 e1
    have hp1ne : ((2 * p1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 2 * p1 ≠ 0)
    apply mul_left_cancel₀ hp1ne
    rw [mul_inv_cancel_left₀ hp1ne]
    push_cast
    linear_combination e0 - e1
  have hLin2 : ∀ (i : M) (c : Qubit) (m : M),
      η2 i c * φ2 i m = ((1 + Complex.I) / 2) * (η0 i c * φ0 i m) +
        ((1 - Complex.I) / 2) * (η1 i c * φ1 i m) := by
    intro i c m
    have e0 := hg0 i c m; have e1 := hg1 i c m; have e2 := hg2 i c m
    simp only [Fin.sum_univ_two, a0, a1, a2, ite_true, h10, ite_false] at e0 e1 e2
    linear_combination -e2 + ((1 + Complex.I) / 2) * e0 + ((1 - Complex.I) / 2) * e1
  -- For each `i`, either `φ1 i` is proportional to `φ0 i` (`isM i`), OR `η1 i` is proportional to `η0 i`.
  let isM : M → Prop := fun i => ∃ lam0 : ℂ, ∀ m : M, φ1 i m = lam0 * φ0 i m
  have hSplit : ∀ i : M, isM i ∨ ∃ μ : ℂ, ∀ c : Qubit, η1 i c = μ * η0 i c := by
    intro i
    by_cases hM : isM i
    · exact Or.inl hM
    · right
      -- Pick `c0` with `η0 i c0 ≠ 0` and `m0` with `φ0 i m0 ≠ 0`.
      have hExC : ∃ c0 : Qubit, η0 i c0 ≠ 0 := by
        by_contra hall; push_neg at hall
        have h1 := hη0 i; simp [hall] at h1
      obtain ⟨c0, hc0⟩ := hExC
      have hDet : ∀ (c : Qubit) (m1 m2 : M),
          (η0 i c0 * η1 i c - η0 i c * η1 i c0) * (φ0 i m1 * φ1 i m2 - φ0 i m2 * φ1 i m1) = 0 := by
        intro c m1 m2
        have h11 := hLin2 i c0 m1; have h12 := hLin2 i c0 m2
        have h21 := hLin2 i c m1; have h22 := hLin2 i c m2
        have hzero : (η2 i c0 * φ2 i m1) * (η2 i c * φ2 i m2) -
            (η2 i c0 * φ2 i m2) * (η2 i c * φ2 i m1) = 0 := by ring
        rw [h11, h12, h21, h22] at hzero
        have hfact :
            (((1 + Complex.I) / 2) * (η0 i c0 * φ0 i m1) + ((1 - Complex.I) / 2) * (η1 i c0 * φ1 i m1)) *
              (((1 + Complex.I) / 2) * (η0 i c * φ0 i m2) + ((1 - Complex.I) / 2) * (η1 i c * φ1 i m2)) -
            (((1 + Complex.I) / 2) * (η0 i c0 * φ0 i m2) + ((1 - Complex.I) / 2) * (η1 i c0 * φ1 i m2)) *
              (((1 + Complex.I) / 2) * (η0 i c * φ0 i m1) + ((1 - Complex.I) / 2) * (η1 i c * φ1 i m1)) =
            ((1 + Complex.I) / 2) * ((1 - Complex.I) / 2) *
              ((η0 i c0 * η1 i c - η0 i c * η1 i c0) * (φ0 i m1 * φ1 i m2 - φ0 i m2 * φ1 i m1)) := by ring
        rw [hfact] at hzero
        have hcne : ((1 + Complex.I) / 2) * ((1 - Complex.I) / 2) ≠ 0 := by
          have : ((1 + Complex.I) / 2) * ((1 - Complex.I) / 2) = (1 / 2 : ℂ) := by
            have := Complex.I_mul_I; linear_combination -this / 4
          rw [this]; norm_num
        exact (mul_eq_zero.mp hzero).resolve_left hcne
      have hExPair : ∃ m1 m2 : M, φ0 i m1 * φ1 i m2 - φ0 i m2 * φ1 i m1 ≠ 0 := by
        by_contra hall; push_neg at hall
        have hExM : ∃ m0 : M, φ0 i m0 ≠ 0 := by
          by_contra hm0; push_neg at hm0
          have h1 := hφ0 i i; simp [hm0] at h1
        obtain ⟨m0, hm0⟩ := hExM
        apply hM
        refine ⟨φ1 i m0 * (φ0 i m0)⁻¹, fun m => ?_⟩
        have h0 := hall m0 m
        apply mul_left_cancel₀ hm0
        calc φ0 i m0 * φ1 i m = φ0 i m * φ1 i m0 := by linear_combination h0
          _ = φ0 i m0 * (φ1 i m0 * (φ0 i m0)⁻¹ * φ0 i m) := by field_simp [hm0]
      obtain ⟨m1, m2, hm12⟩ := hExPair
      refine ⟨η1 i c0 * (η0 i c0)⁻¹, fun c => ?_⟩
      have h0 := (mul_eq_zero.mp (hDet c m1 m2)).resolve_right hm12
      apply mul_left_cancel₀ hc0
      calc η0 i c0 * η1 i c = η0 i c * η1 i c0 := by linear_combination h0
        _ = η0 i c0 * (η1 i c0 * (η0 i c0)⁻¹ * η0 i c) := by field_simp [hc0]
  -- Construct `UM, φM` on `isM` and `ψA, V0, V1` on `¬ isM`.
  let φM : M → M → ℂ := fun i => φ0 i
  let UM : M → CMatrix Qubit Qubit := fun i c a =>
    if a = 0 then ∑ m : M, star (φM i m) * g (c, m) (0, i)
    else ∑ m : M, star (φM i m) * g (c, m) (1, i)
  let ψA : M → Qubit → ℂ := fun i => η0 i
  let V0 : M → M → ℂ := fun i m => ∑ c : Qubit, star (ψA i c) * g (c, m) (0, i)
  let V1 : M → M → ℂ := fun i m => ∑ c : Qubit, star (ψA i c) * g (c, m) (1, i)
  have hM_prop : ∀ i, isM i → (UM i)ᴴ * UM i = 1 ∧ (∑ m : M, star (φM i m) * φM i m = 1) ∧
      ∀ (a c : Qubit) (m : M), g (c, m) (a, i) = UM i c a * φM i m := by
    intro i ⟨lam0, hlam0⟩
    have hφNorm : ∑ m : M, star (φM i m) * φM i m = 1 := by simpa [φM] using hφ0 i i
    have hFact : ∀ (a c : Qubit) (m : M), g (c, m) (a, i) = UM i c a * φM i m := by
      intro a c m
      fin_cases a
      · have h0 : ∀ m', g (c, m') (0, i) = (((2 * p0 : ℝ) : ℂ)⁻¹ * (η0 i c + lam0 * η1 i c)) * φM i m' := by
          intro m'; rw [hCol0, hlam0]; simp only [φM]; ring
        have hU0 : UM i c 0 = ((2 * p0 : ℝ) : ℂ)⁻¹ * (η0 i c + lam0 * η1 i c) := by
          simp only [UM, ite_true, h0]
          have hpull : (∑ m' : M, star (φM i m') * (((2 * p0 : ℝ) : ℂ)⁻¹ * (η0 i c + lam0 * η1 i c) * φM i m')) =
              ((2 * p0 : ℝ) : ℂ)⁻¹ * (η0 i c + lam0 * η1 i c) * ∑ m' : M, star (φM i m') * φM i m' := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => by ring
          rw [hpull, hφNorm, mul_one]
        change g (c, m) (0, i) = UM i c 0 * φM i m
        rw [hU0, h0]
      · have h1 : ∀ m', g (c, m') (1, i) = (((2 * p1 : ℝ) : ℂ)⁻¹ * (η0 i c - lam0 * η1 i c)) * φM i m' := by
          intro m'; rw [hCol1, hlam0]; simp only [φM]; ring
        have hU1 : UM i c 1 = ((2 * p1 : ℝ) : ℂ)⁻¹ * (η0 i c - lam0 * η1 i c) := by
          simp only [UM, qubit_one_ne_zero, ite_false, h1]
          have hpull : (∑ m' : M, star (φM i m') * (((2 * p1 : ℝ) : ℂ)⁻¹ * (η0 i c - lam0 * η1 i c) * φM i m')) =
              ((2 * p1 : ℝ) : ℂ)⁻¹ * (η0 i c - lam0 * η1 i c) * ∑ m' : M, star (φM i m') * φM i m' := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => by ring
          rw [hpull, hφNorm, mul_one]
        change g (c, m) (1, i) = UM i c 1 * φM i m
        rw [hU1, h1]
    refine ⟨?_, hφNorm, hFact⟩
    ext a1 a2
    have hu := congrFun (congrFun hgU1 (a1, i)) (a2, i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq, and_true] at hu ⊢
    rw [← hu]
    trans (∑ c : Qubit, star (UM i c a1) * UM i c a2) * (∑ m : M, star (φM i m) * φM i m)
    · rw [hφNorm, mul_one]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hFact a1 c m, hFact a2 c m, star_mul]; ring
  have hA_prop : ∀ i, ¬ isM i → (∑ c : Qubit, ψA i c * star (ψA i c) = 1) ∧
      (∑ m : M, star (V0 i m) * V0 i m = 1) ∧
      (∑ m : M, star (V1 i m) * V1 i m = 1) ∧
      (∑ m : M, star (V0 i m) * V1 i m = 0) ∧
      ∀ (a c : Qubit) (m : M), g (c, m) (a, i) = ψA i c * (if a = 0 then V0 i m else V1 i m) := by
    intro i hi
    have hμ : ∃ μ : ℂ, ∀ c : Qubit, η1 i c = μ * η0 i c := (hSplit i).resolve_left hi
    obtain ⟨μ, hμ⟩ := hμ
    have hψNorm : ∑ c : Qubit, ψA i c * star (ψA i c) = 1 := hη0 i
    have hψNorm' : ∑ c : Qubit, star (ψA i c) * ψA i c = 1 := by
      simpa [mul_comm] using hψNorm
    have hFact : ∀ (a c : Qubit) (m : M), g (c, m) (a, i) = ψA i c * (if a = 0 then V0 i m else V1 i m) := by
      intro a c m
      fin_cases a
      · have h0 : ∀ c', g (c', m) (0, i) = ψA i c' * (((2 * p0 : ℝ) : ℂ)⁻¹ * (φ0 i m + μ * φ1 i m)) := by
          intro c'; rw [hCol0, hμ]; simp only [ψA]; ring
        have hV0 : V0 i m = ((2 * p0 : ℝ) : ℂ)⁻¹ * (φ0 i m + μ * φ1 i m) := by
          simp only [V0, h0]
          have hpull : (∑ c' : Qubit, star (ψA i c') * (ψA i c' * (((2 * p0 : ℝ) : ℂ)⁻¹ * (φ0 i m + μ * φ1 i m)))) =
              (∑ c' : Qubit, star (ψA i c') * ψA i c') * (((2 * p0 : ℝ) : ℂ)⁻¹ * (φ0 i m + μ * φ1 i m)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c' _ => by ring
          rw [hpull, hψNorm', one_mul]
        change g (c, m) (0, i) = ψA i c * (if (0 : Qubit) = 0 then V0 i m else V1 i m)
        simp only [ite_true, hV0, h0]
      · have h1 : ∀ c', g (c', m) (1, i) = ψA i c' * (((2 * p1 : ℝ) : ℂ)⁻¹ * (φ0 i m - μ * φ1 i m)) := by
          intro c'; rw [hCol1, hμ]; simp only [ψA]; ring
        have hV1 : V1 i m = ((2 * p1 : ℝ) : ℂ)⁻¹ * (φ0 i m - μ * φ1 i m) := by
          simp only [V1, h1]
          have hpull : (∑ c' : Qubit, star (ψA i c') * (ψA i c' * (((2 * p1 : ℝ) : ℂ)⁻¹ * (φ0 i m - μ * φ1 i m)))) =
              (∑ c' : Qubit, star (ψA i c') * ψA i c') * (((2 * p1 : ℝ) : ℂ)⁻¹ * (φ0 i m - μ * φ1 i m)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c' _ => by ring
          rw [hpull, hψNorm', one_mul]
        change g (c, m) (1, i) = ψA i c * (if (1 : Qubit) = 0 then V0 i m else V1 i m)
        simp only [qubit_one_ne_zero, ite_false, hV1, h1]
    have hGram : ∀ a1 a2 : Qubit,
        ∑ m : M, star (if a1 = 0 then V0 i m else V1 i m) * (if a2 = 0 then V0 i m else V1 i m) =
        if a1 = a2 then 1 else 0 := by
      intro a1 a2
      have hu := congrFun (congrFun hgU1 (a1, i)) (a2, i)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
        Prod.mk.injEq, and_true] at hu
      rw [← hu]
      trans (∑ c : Qubit, star (ψA i c) * ψA i c) *
          (∑ m : M, star (if a1 = 0 then V0 i m else V1 i m) * (if a2 = 0 then V0 i m else V1 i m))
      · rw [hψNorm', one_mul]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hFact a1 c m, hFact a2 c m, star_mul]; ring
    exact ⟨hψNorm, by simpa using hGram 0 0, by simpa using hGram 1 1, by simpa using hGram 0 1, hFact⟩
  -- Orthogonality relations from `hφ0, hφ1, hφ2`:
  have hMM_ortho : ∀ i j, isM i → isM j → i ≠ j → ∑ m : M, star (φM i m) * φM j m = 0 := by
    intro i j _ _ hij; simpa [φM, hij] using hφ0 i j
  have hMA_ortho : ∀ i j, isM i → ¬ isM j →
      (∑ m : M, star (φM i m) * V0 j m = 0) ∧ (∑ m : M, star (φM i m) * V1 j m = 0) := by
    intro i j ⟨lami, hlami⟩ hj
    have hij : i ≠ j := fun h => hj (h ▸ ⟨lami, hlami⟩)
    have hμj : ∃ μj : ℂ, ∀ c : Qubit, η1 j c = μj * η0 j c := (hSplit j).resolve_left hj
    obtain ⟨μj, hμj⟩ := hμj
    have hφ0ij : ∑ m : M, star (φ0 i m) * φ0 j m = 0 := by simpa [hij] using hφ0 i j
    have hφ1ij : ∑ m : M, star (φ0 i m) * φ1 j m = 0 := by
      have hlamne : lami ≠ 0 := by
        intro h0; have h1 := hφ1 i i; simp [hlami, h0] at h1
      have h1 : ∑ m : M, star (φ1 i m) * φ1 j m = 0 := by simpa [hij] using hφ1 i j
      have h2 : ∑ m : M, star (φ1 i m) * φ1 j m = star lami * ∑ m : M, star (φ0 i m) * φ1 j m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [hlami, star_mul]; ring
      rw [h2] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by simp [hlamne])
    have hψjNorm' : ∑ c : Qubit, star (ψA j c) * ψA j c = 1 := by simpa [mul_comm] using (hA_prop j hj).1
    have hV0j : ∀ m, V0 j m = ((2 * p0 : ℝ) : ℂ)⁻¹ * (φ0 j m + μj * φ1 j m) := by
      intro m
      have h0 : ∀ c', g (c', m) (0, j) = ψA j c' * (((2 * p0 : ℝ) : ℂ)⁻¹ * (φ0 j m + μj * φ1 j m)) := by
        intro c'; rw [hCol0, hμj]; simp only [ψA]; ring
      simp only [V0, h0]
      have hpull : (∑ c' : Qubit, star (ψA j c') * (ψA j c' * (((2 * p0 : ℝ) : ℂ)⁻¹ * (φ0 j m + μj * φ1 j m)))) =
          (∑ c' : Qubit, star (ψA j c') * ψA j c') * (((2 * p0 : ℝ) : ℂ)⁻¹ * (φ0 j m + μj * φ1 j m)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c' _ => by ring
      rw [hpull, hψjNorm', one_mul]
    have hV1j : ∀ m, V1 j m = ((2 * p1 : ℝ) : ℂ)⁻¹ * (φ0 j m - μj * φ1 j m) := by
      intro m
      have h1 : ∀ c', g (c', m) (1, j) = ψA j c' * (((2 * p1 : ℝ) : ℂ)⁻¹ * (φ0 j m - μj * φ1 j m)) := by
        intro c'; rw [hCol1, hμj]; simp only [ψA]; ring
      simp only [V1, h1]
      have hpull : (∑ c' : Qubit, star (ψA j c') * (ψA j c' * (((2 * p1 : ℝ) : ℂ)⁻¹ * (φ0 j m - μj * φ1 j m)))) =
          (∑ c' : Qubit, star (ψA j c') * ψA j c') * (((2 * p1 : ℝ) : ℂ)⁻¹ * (φ0 j m - μj * φ1 j m)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c' _ => by ring
      rw [hpull, hψjNorm', one_mul]
    constructor
    · simp_rw [φM, hV0j]
      have hS : (∑ m : M, star (φ0 i m) * (((2 * p0 : ℝ) : ℂ)⁻¹ * (φ0 j m + μj * φ1 j m))) =
          ((2 * p0 : ℝ) : ℂ)⁻¹ * ((∑ m : M, star (φ0 i m) * φ0 j m) + μj * (∑ m : M, star (φ0 i m) * φ1 j m)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hS, hφ0ij, hφ1ij]; ring
    · simp_rw [φM, hV1j]
      have hS : (∑ m : M, star (φ0 i m) * (((2 * p1 : ℝ) : ℂ)⁻¹ * (φ0 j m - μj * φ1 j m))) =
          ((2 * p1 : ℝ) : ℂ)⁻¹ * ((∑ m : M, star (φ0 i m) * φ0 j m) - μj * (∑ m : M, star (φ0 i m) * φ1 j m)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hS, hφ0ij, hφ1ij]; ring
  -- Gram relations on Type-A indices: `⟨V0 i, V1 j⟩ = 0` and `d1 * ⟨V0 i, V0 j⟩ = d0 * ⟨V1 i, V1 j⟩` (`i ≠ j`)!
  have hAA_gram : ∀ i j, ¬ isM i → ¬ isM j → i ≠ j →
      (∑ m : M, star (V0 i m) * V1 j m = 0) ∧
      (∑ m : M, star (V1 i m) * V0 j m = 0) ∧
      ((d1 : ℂ) * (∑ m : M, star (V0 i m) * V0 j m) = (d0 : ℂ) * (∑ m : M, star (V1 i m) * V1 j m)) := by
    intro i j hi hj hij
    -- Compute `⟨a_μ | V_iᴴ V_j | a_μ⟩ = 0` for `μ = 0, 1, 2` from `hφ0, hφ1, hφ2`!
    have hEval : ∀ (a : Qubit → ℂ) (η : M → Qubit → ℂ) (φ : M → M → ℂ),
        (∀ k, ∑ c : Qubit, η k c * star (η k c) = 1) →
        (∑ m : M, star (φ i m) * φ j m = 0) →
        (∀ (k : M) (c : Qubit) (m : M), ∑ q : Qubit, g (c, m) (q, k) * a q = η k c * φ k m) →
        star (a 0) * a 0 * (∑ m : M, star (V0 i m) * V0 j m) +
        star (a 0) * a 1 * (∑ m : M, star (V0 i m) * V1 j m) +
        star (a 1) * a 0 * (∑ m : M, star (V1 i m) * V0 j m) +
        star (a 1) * a 1 * (∑ m : M, star (V1 i m) * V1 j m) = 0 := by
      intro a η φ _hη hφ01 hgA
      have hRowSimple : ∀ k, ¬ isM k → ∃ ν : ℂ, ∀ m : M, a 0 * V0 k m + a 1 * V1 k m = ν * φ k m := by
        intro k hk
        have hExC : ∃ c0 : Qubit, ψA k c0 ≠ 0 := by
          by_contra hall; push_neg at hall
          have h1 := (hA_prop k hk).1; simp [hall] at h1
        obtain ⟨c0, hc0⟩ := hExC
        refine ⟨η k c0 * (ψA k c0)⁻¹, fun m => ?_⟩
        have h1 := hgA k c0 m
        simp only [Fin.sum_univ_two, (hA_prop k hk).2.2.2.2, ite_true, qubit_one_ne_zero, ite_false] at h1
        apply mul_left_cancel₀ hc0
        calc ψA k c0 * (a 0 * V0 k m + a 1 * V1 k m) = η k c0 * φ k m := by linear_combination h1
          _ = ψA k c0 * (η k c0 * (ψA k c0)⁻¹ * φ k m) := by field_simp [hc0]
      obtain ⟨νi, hνi⟩ := hRowSimple i hi
      obtain ⟨νj, hνj⟩ := hRowSimple j hj
      have h0 : ∑ m : M, star (a 0 * V0 i m + a 1 * V1 i m) * (a 0 * V0 j m + a 1 * V1 j m) = 0 := by
        simp_rw [hνi, hνj]
        have hpull : (∑ m : M, star (νi * φ i m) * (νj * φ j m)) =
            star νi * νj * ∑ m : M, star (φ i m) * φ j m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by simp only [star_mul]; ring
        rw [hpull, hφ01, mul_zero]
      rw [← h0]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by simp only [star_add, star_mul]; ring
    set G00 : ℂ := ∑ m : M, star (V0 i m) * V0 j m
    set G01 : ℂ := ∑ m : M, star (V0 i m) * V1 j m
    set G10 : ℂ := ∑ m : M, star (V1 i m) * V0 j m
    set G11 : ℂ := ∑ m : M, star (V1 i m) * V1 j m
    have e0 : star (a0 0) * a0 0 * G00 + star (a0 0) * a0 1 * G01 +
        star (a0 1) * a0 0 * G10 + star (a0 1) * a0 1 * G11 = 0 :=
      hEval a0 η0 φ0 hη0 (by simpa [hij] using hφ0 i j) hg0
    have e1 : star (a1 0) * a1 0 * G00 + star (a1 0) * a1 1 * G01 +
        star (a1 1) * a1 0 * G10 + star (a1 1) * a1 1 * G11 = 0 :=
      hEval a1 η1 φ1 hη1 (by simpa [hij] using hφ1 i j) hg1
    have e2 : star (a2 0) * a2 0 * G00 + star (a2 0) * a2 1 * G01 +
        star (a2 1) * a2 0 * G10 + star (a2 1) * a2 1 * G11 = 0 :=
      hEval a2 η2 φ2 hη2 (by simpa [hij] using hφ2 i j) hg2
    simp only [a0, a1, a2, ite_true, h10, ite_false, Complex.star_def,
      map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I] at e0 e1 e2
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hp01ne : (p0 : ℂ) * (p1 : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hp0_pos hp1_pos).ne'
    have hSum01 : G01 + G10 = 0 := by
      have h1 : 2 * ((p0 : ℂ) * (p1 : ℂ)) * (G01 + G10) = 0 := by linear_combination e0 - e1
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hp01ne)
    have hDiff01 : G01 - G10 = 0 := by
      have h1 : Complex.I * ((p0 : ℂ) * (p1 : ℂ)) * (G01 - G10) = 0 := by
        linear_combination e2 - (e0 + e1) / 2 + (p1 : ℂ) * (p1 : ℂ) * G11 * hI2
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero Complex.I_ne_zero hp01ne)
    have hG01 : G01 = 0 := by
      have : (2 : ℂ) * G01 = 0 := by linear_combination hSum01 + hDiff01
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hG10 : G10 = 0 := by linear_combination hSum01 - hG01
    have hDiag : (p0 : ℂ) * (p0 : ℂ) * G00 + (p1 : ℂ) * (p1 : ℂ) * G11 = 0 := by
      have : (2 : ℂ) * ((p0 : ℂ) * (p0 : ℂ) * G00 + (p1 : ℂ) * (p1 : ℂ) * G11) = 0 := by
        linear_combination e0 + e1
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hDiag2 : (d1 : ℂ) * G00 = (d0 : ℂ) * G11 := by
      have hp0c : (p0 : ℂ) * (p0 : ℂ) = (-d1 : ℂ) / ((d0 - d1 : ℝ) : ℂ) := by
        exact_mod_cast hp0_sq
      have hp1c : (p1 : ℂ) * (p1 : ℂ) = (d0 : ℂ) / ((d0 - d1 : ℝ) : ℂ) := by
        exact_mod_cast hp1_sq
      have hdne : ((d0 - d1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden.ne'
      rw [hp0c, hp1c] at hDiag
      have hmul : ((d0 - d1 : ℝ) : ℂ) * ((-↑d1 / ↑(d0 - d1)) * G00 + (↑d0 / ↑(d0 - d1)) * G11) = 0 := by
        rw [hDiag, mul_zero]
      have hmul2 : -↑d1 * G00 + ↑d0 * G11 = 0 := by
        calc -↑d1 * G00 + ↑d0 * G11
            = ((d0 - d1 : ℝ) : ℂ) * ((-↑d1 / ↑(d0 - d1)) * G00 + (↑d0 / ↑(d0 - d1)) * G11) := by
                field_simp [hdne]
          _ = 0 := hmul
      linear_combination -hmul2
    exact ⟨hG01, hG10, hDiag2⟩
  letI : DecidablePred isM := Classical.decPred isM
  obtain ⟨hV01_all, hTiltKill, hEqC⟩ := r3_gram_spectral_obstruction g hgU1 d0 d1 hd0 hd1 isM
    UM φM ψA V0 V1 hM_prop hA_prop hMM_ortho hMA_ortho hAA_gram
  exact ⟨isM, Classical.decPred isM, UM, φM, ψA, V0, V1,
    hM_prop, hA_prop, hMM_ortho, hMA_ortho, hV01_all, hTiltKill, hEqC⟩

/-- **Tilted `r = 3` One-Site Block-Monomiality (`Lemma 4.3.1` Part 2, Arbitrary Finite `M`):**
When `d0 > 0 > d1` and `d0 + d1 ≠ 0`, any one-site unitary `g` whose `g, gᴴ` obey `r = 3` B1
plus `pop(g)` on a trace-1 `ωA` is strictly `IsBlockMonomial g`! -/
theorem r3_oneSite_tilted_blockMonomial {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgU1 : gᴴ * g = 1) (hgU2 : g * gᴴ = 1)
    (d0 d1 : ℝ) (hd0 : 0 < d0) (hd1 : d1 < 0) (hTilt : d0 + d1 ≠ 0)
    (hB1 : ∀ Y : CMatrix Qubit Qubit, (d0 : ℂ) * Y 0 0 + (d1 : ℂ) * Y 1 1 = 0 →
      ∀ i j : M, i ≠ j → partialTraceRight (g * (Y ⊗ₖ matUnit i j) * gᴴ) = 0)
    (hB1Adj : ∀ Y : CMatrix Qubit Qubit, (d0 : ℂ) * Y 0 0 + (d1 : ℂ) * Y 1 1 = 0 →
      ∀ i j : M, i ≠ j → partialTraceRight (gᴴ * (Y ⊗ₖ matUnit i j) * g) = 0)
    (ωA : CMatrix Qubit Qubit) (hTrωA : Matrix.trace ωA = 1)
    (hPop : ∀ i j k : M, i ≠ j →
      partialTraceLeftQ (g * (ωA ⊗ₖ matUnit i j) * gᴴ) k k = 0) :
    IsBlockMonomial g := by
  obtain ⟨isM, _, UM, φM, _, _, _, hM, _, _, _, _, hKill, _⟩ :=
    r3_oneSite_decomposition g hgU1 d0 d1 hd0 hd1 hB1
  obtain ⟨isM', _, UM', φM', _, _, _, hM', _, _, _, _, hKill', _⟩ :=
    r3_oneSite_decomposition gᴴ (by simpa using hgU2) d0 d1 hd0 hd1
      (fun Y hY i j hij => by simpa [Matrix.conjTranspose_conjTranspose] using hB1Adj Y hY i j hij)
  have hAllM : ∀ i : M, isM i := fun i => by
    by_contra hi; exact hTilt (hKill ⟨i, hi⟩)
  have hAllM' : ∀ k : M, isM' k := fun k => by
    by_contra hk; exact hTilt (hKill' ⟨k, hk⟩)
  -- For every `k` and `i ≠ j`, `φM i k * star (φM j k) = 0`!
  have hSingleSupp : ∀ (k i j : M), i ≠ j → φM i k * star (φM j k) = 0 := by
    intro k i j hij
    by_contra hne
    have hi0 : φM i k ≠ 0 := (mul_ne_zero_iff.mp hne).1
    have hj0 : φM j k ≠ 0 := by
      have : star (φM j k) ≠ 0 := (mul_ne_zero_iff.mp hne).2
      intro h0; exact this (by simp [h0])
    -- From `gᴴ (c, i) (a, k) = UM' k c a * φM' k i` and `gᴴ (c, i) (a, k) = star (g (a, k) (c, i))`,
    -- we get `(UM i)ᴴ c a * star (φM i k) = UM' k c a * φM' k i` for all `a, c`!
    have hRel : ∀ (m : M) (a c : Qubit),
        star (UM m a c) * star (φM m k) = UM' k c a * φM' k m := by
      intro m a c
      have h1 : gᴴ (c, m) (a, k) = star (g (a, k) (c, m)) := rfl
      rw [(hM' k (hAllM' k)).2.2 a c m, (hM m (hAllM m)).2.2 c a k, star_mul] at h1
      simpa [mul_comm] using h1.symm
    have hφ'i : φM' k i ≠ 0 := by
      intro h0
      have hAll0 : ∀ c a : Qubit, UM i a c = 0 := fun c a => by
        have h1 := hRel i a c; rw [h0, mul_zero] at h1
        have hs : star (UM i a c) = 0 := (mul_eq_zero.mp h1).resolve_right (by simp [hi0])
        simpa using congrArg star hs
      have h1 := congrFun (congrFun (hM i (hAllM i)).1 0) 0
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll0] at h1
    -- Express `UM j` as a scalar multiple `α • UM i` (from both being proportional to `(UM' k)ᴴ`)!
    let α : ℂ := star ((φM' k j * (φM' k i)⁻¹) * (star (φM i k) * (star (φM j k))⁻¹))
    have hUM_eq : ∀ a c : Qubit, UM j a c = α * UM i a c := by
      intro a c
      have hi1 := hRel i a c
      have hj1 := hRel j a c
      have hEqStar : star (UM j a c) = star α * star (UM i a c) := by
        simp only [α, star_star]
        have hsj : star (φM j k) ≠ 0 := by simp [hj0]
        apply mul_right_cancel₀ hsj
        calc star (UM j a c) * star (φM j k) = UM' k c a * φM' k j := hj1
          _ = (UM' k c a * φM' k i) * (φM' k j * (φM' k i)⁻¹) := by
              rw [mul_assoc, mul_comm (φM' k i), mul_assoc, inv_mul_cancel₀ hφ'i, mul_one]
          _ = (star (UM i a c) * star (φM i k)) * (φM' k j * (φM' k i)⁻¹) := by rw [← hi1]
          _ = (φM' k j * (φM' k i)⁻¹ * (star (φM i k) * (star (φM j k))⁻¹) * star (UM i a c)) *
              star (φM j k) := by
              have hinv : (star (φM j k))⁻¹ * star (φM j k) = 1 := inv_mul_cancel₀ hsj
              calc (star (UM i a c) * star (φM i k)) * (φM' k j * (φM' k i)⁻¹)
                  = (star (UM i a c) * star (φM i k)) * (φM' k j * (φM' k i)⁻¹) * 1 := by ring
                _ = (star (UM i a c) * star (φM i k)) * (φM' k j * (φM' k i)⁻¹) *
                    ((star (φM j k))⁻¹ * star (φM j k)) := by rw [hinv]
                _ = (φM' k j * (φM' k i)⁻¹ * (star (φM i k) * (star (φM j k))⁻¹) * star (UM i a c)) *
                    star (φM j k) := by ring
      simpa [star_mul, mul_comm] using congrArg star hEqStar
    have hα_ne : α ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun (hM j (hAllM j)).1 0) 0
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hUM_eq, h0] at h1
    -- Substitute `UM j = α • UM i` into `hPop i j k hij`: `star α * Tr(ωA) * φM i k * star (φM j k) = 0`!
    have hp := hPop i j k hij
    have hpEval : partialTraceLeftQ (g * (ωA ⊗ₖ matUnit i j) * gᴴ) k k =
        star α * Matrix.trace ωA * (φM i k * star (φM j k)) := by
      simp only [partialTraceLeftQ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, matUnit]
      have hInner : ∀ c : Qubit,
          (∑ x2 : Qubit × M, (∑ x1 : Qubit × M,
            g (c, k) x1 * (ωA x1.1 x2.1 * if x1.2 = i ∧ x2.2 = j then 1 else 0)) * star (g (c, k) x2)) =
          star α * (φM i k * star (φM j k)) *
            (∑ a1 : Qubit, ∑ a2 : Qubit, UM i c a1 * ωA a1 a2 * star (UM i c a2)) := by
        intro c
        rw [Fintype.sum_prod_type]
        trans ∑ a2 : Qubit, ∑ a1 : Qubit,
            g (c, k) (a1, i) * ωA a1 a2 * star (g (c, k) (a2, j))
        · refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.sum_eq_single j]
          · rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.sum_eq_single i]
            · simp
            · intro m1 _ hm1; simp [hm1]
            · intro h; exact (h (Finset.mem_univ i)).elim
          · intro m2 _ hm2
            have h0 : ∀ x1 : Qubit × M, ¬ (x1.2 = i ∧ m2 = j) := fun _ h => hm2 h.2
            simp [h0]
          · intro h; exact (h (Finset.mem_univ j)).elim
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [(hM i (hAllM i)).2.2 a1 c k, (hM j (hAllM j)).2.2 a2 c k, hUM_eq, star_mul, star_mul]
          ring
      simp_rw [hInner, ← Finset.mul_sum]
      have hTrEq : (∑ c : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, UM i c a1 * ωA a1 a2 * star (UM i c a2)) =
          Matrix.trace ωA := by
        have h1 : (∑ c : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, UM i c a1 * ωA a1 a2 * star (UM i c a2)) =
            Matrix.trace (UM i * ωA * (UM i)ᴴ) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
        rw [h1, Matrix.trace_mul_cycle, (hM i (hAllM i)).1, Matrix.one_mul]
      rw [hTrEq]; ring
    rw [hpEval, hTrωA, mul_one] at hp
    exact hne ((mul_eq_zero.mp hp).resolve_left (by simp [hα_ne]))
  -- Each `φM i` has a unique support point `π i`, and `π` is a bijection on finite `M`!
  have hExK : ∀ i : M, ∃ k : M, φM i k ≠ 0 := fun i => by
    by_contra hall; push_neg at hall
    have h1 := (hM i (hAllM i)).2.1; simp [hall] at h1
  choose πFun hπNe using hExK
  have hπInj : Function.Injective πFun := by
    intro i j hij
    by_contra hne
    have h0 := hSingleSupp (πFun i) i j hne
    rw [hij] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact hπNe i (by rwa [hij])
    · exact hπNe j (by simpa using congrArg star h2)
  let π : M ≃ M := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπInj)
  have hφZero : ∀ i k : M, k ≠ π i → φM i k = 0 := by
    intro i k hk
    obtain ⟨j, rfl⟩ := π.surjective k
    have hji : i ≠ j := fun h => hk (by rw [h])
    have h0 := hSingleSupp (π j) i j hji
    exact (mul_eq_zero.mp h0).resolve_right (by simpa [π] using hπNe j)
  have hNorm1 : ∀ i : M, star (φM i (π i)) * φM i (π i) = 1 := by
    intro i
    have h1 := (hM i (hAllM i)).2.1
    rw [Finset.sum_eq_single (π i)] at h1
    · exact h1
    · intro k _ hk; rw [hφZero i k hk, mul_zero]
    · intro h; exact (h (Finset.mem_univ (π i))).elim
  refine ⟨π, fun i => φM i (π i) • UM i, ?_, ?_⟩
  · intro i
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hNorm1 i,
      one_smul, (hM i (hAllM i)).1]
  · intro c a m i
    rw [(hM i (hAllM i)).2.2 a c m]
    by_cases hm : m = π i
    · subst hm; simp [Matrix.smul_apply, smul_eq_mul, mul_comm]
    · rw [hφZero i m hm, mul_zero, if_neg hm]

/-- **Equatorial `r = 3` (`N_A = Z_A`) One-Site Gate Classification Predicate (`Lemma 4.3.2`):**
Every computational mediator label `i : M` is either a Type-M singleton (`i ↦ m`) or belongs to a
disjoint Type-A pair `{i, j}` mapped onto a computational pair `{k0, k1}` as an exact `Z_A`-basis
monomial swap `SWAP * CZ` (up to diagonal phases and bit-flip). -/
def IsR3EquatorGate {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  ∃ isM : M → Prop,
    (∀ i : M, isM i → ∃ (m : M) (U : CMatrix Qubit Qubit),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ (a c : Qubit) (m' : M), g (c, m') (a, i) = if m' = m then U c a else 0) ∧
    (∀ i : M, ¬ isM i → ∃ (j k0 k1 : M) (s : Qubit) (α β γ δ : ℂ),
      ¬ isM j ∧ j ≠ i ∧ k0 ≠ k1 ∧
      star α * α = 1 ∧ star β * β = 1 ∧ star γ * γ = 1 ∧ star δ * δ = 1 ∧
      α * δ + β * γ = 0 ∧
      (∀ (c : Qubit) (m' : M), g (c, m') (0, i) = if c = s ∧ m' = k0 then α else 0) ∧
      (∀ (c : Qubit) (m' : M), g (c, m') (1, i) = if c = s ∧ m' = k1 then β else 0) ∧
      (∀ (c : Qubit) (m' : M), g (c, m') (0, j) = if c ≠ s ∧ m' = k0 then γ else 0) ∧
      (∀ (c : Qubit) (m' : M), g (c, m') (1, j) = if c ≠ s ∧ m' = k1 then δ else 0))

/-- Helper: given a Hermitian bipartite involution `C` on `IA = {i : ¬ isM i}` with Gram matrices
`⟨V0 j, V0 k⟩ = δ_{jk} + C j k` and `⟨V1 j, V1 k⟩ = δ_{jk} - C j k`, `V0` and `V1` satisfy the
exact opposite-sign identities `∑_{j ∈ IA} C j i * V0 j = + V0 i` and `∑_{j ∈ IA} C j i * V1 j = - V1 i`. -/
private theorem opp_sign_of_bipartite_invol {M : Type*} [Fintype M] [DecidableEq M]
    (isM : M → Prop) [DecidablePred isM] (V0 V1 : M → M → ℂ) (C : M → M → ℂ) (s : M → ℝ)
    (hNorm0 : ∀ i, ¬ isM i → ∑ m : M, star (V0 i m) * V0 i m = 1)
    (hNorm1 : ∀ i, ¬ isM i → ∑ m : M, star (V1 i m) * V1 i m = 1)
    (hCdiag : ∀ i, C i i = 0)
    (hCherm : ∀ i j, C j i = star (C i j))
    (hCgram : ∀ i j, ¬ isM i → ¬ isM j → i ≠ j →
      (∑ m : M, star (V0 i m) * V0 j m = C i j) ∧ (∑ m : M, star (V1 i m) * V1 j m = - C i j))
    (hs_pm : ∀ i, ¬ isM i → s i = 1 ∨ s i = -1)
    (hs_flip : ∀ i j, ¬ isM i → ¬ isM j → C i j ≠ 0 → s i = - s j)
    (hCsq : ∀ i, ¬ isM i → ∑ j : M, (if ¬ isM j then C i j * C j i else 0) = 1) :
    ∀ (i : M), ¬ isM i →
      (∀ m : M, (∑ j : M, if ¬ isM j then C j i * V0 j m else 0) = V0 i m) ∧
      (∀ m : M, (∑ j : M, if ¬ isM j then C j i * V1 j m else 0) = - V1 i m) := by
  intro i hi
  have hNormZero : ∀ (u : M → ℂ), (∑ m : M, star (u m) * u m = 0) → ∀ m : M, u m = 0 := by
    intro u hu m
    have hre : ∑ m' : M, Complex.normSq (u m') = 0 := by
      simpa [Complex.re_sum, mul_comm, complex_mul_star_eq_normSq] using congrArg Complex.re hu
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun m' _ => Complex.normSq_nonneg _).mp hre m (Finset.mem_univ m))
  have hV0G : ∀ j k : M, ¬ isM j → ¬ isM k →
      ∑ m : M, star (V0 j m) * V0 k m = (if j = k then 1 else 0) + C j k := by
    intro j k hj hk
    by_cases hjk : j = k
    · subst hjk; simp only [ite_true, hCdiag, add_zero]; exact hNorm0 j hj
    · simp only [hjk, ite_false, zero_add]; exact (hCgram j k hj hk hjk).1
  have hV1G : ∀ j k : M, ¬ isM j → ¬ isM k →
      ∑ m : M, star (V1 j m) * V1 k m = (if j = k then 1 else 0) - C j k := by
    intro j k hj hk
    by_cases hjk : j = k
    · subst hjk; simp only [ite_true, hCdiag, sub_zero]; exact hNorm1 j hj
    · simp only [hjk, ite_false, zero_sub]; exact (hCgram j k hj hk hjk).2
  have hSameSignZero : ∀ j k : M, ¬ isM j → ¬ isM k → C j i ≠ 0 → C k i ≠ 0 → C j k = 0 := by
    intro j k hj hk hji hki
    by_contra hjk
    have hs1 := hs_flip j i hj hi hji
    have hs2 := hs_flip k i hk hi hki
    have hs3 := hs_flip j k hj hk hjk
    rcases hs_pm i hi with h | h <;> linarith
  have hStarC : ∀ j : M, star (C j i) = C i j := fun j => by rw [hCherm i j, star_star]
  constructor
  · intro m
    have hu0 := hNormZero (fun m' => (∑ j : M, if ¬ isM j then C j i * V0 j m' else 0) - V0 i m') ?_ m
    · exact sub_eq_zero.mp hu0
    · let S : M → ℂ := fun m' => ∑ j : M, if ¬ isM j then C j i * V0 j m' else 0
      have hSS : ∑ m' : M, star (S m') * S m' = 1 := by
        have hStep1 : (∑ m' : M, star (S m') * S m') =
            ∑ j : M, ∑ k : M, (if ¬ isM j then star (C j i) else 0) *
              (if ¬ isM k then C k i else 0) * (∑ m' : M, star (V0 j m') * V0 k m') := by
          have hExp : ∀ m' : M, star (S m') * S m' =
              ∑ j : M, ∑ k : M,
                (if ¬ isM j then star (C j i) else 0) * (if ¬ isM k then C k i else 0) *
                  (star (V0 j m') * V0 k m') := by
            intro m'
            dsimp only [S]
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hj : ¬ isM j <;> by_cases hk : ¬ isM k <;> (simp [hj, hk, star_mul]; try ring)
          simp_rw [hExp]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]
        rw [hStep1, ← hCsq i hi]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ¬ isM j
        · rw [Finset.sum_eq_single j]
          · rw [if_pos hj, if_pos hj, if_pos hj, hV0G j j hj hj, if_pos rfl, hCdiag, add_zero, mul_one, hStarC j]
          · intro k _ hkj
            by_cases hk : ¬ isM k
            · by_cases hji : C j i = 0
              · simp [hji]
              · by_cases hki : C k i = 0
                · simp [hki]
                · rw [if_pos hj, if_pos hk, hV0G j k hj hk, if_neg (Ne.symm hkj),
                    hSameSignZero j k hj hk hji hki, add_zero, mul_zero]
            · simp [hk]
          · intro h; exact (h (Finset.mem_univ j)).elim
        · simp [hj]
      have hSV : ∑ m' : M, star (S m') * V0 i m' = 1 := by
        have hStep1 : (∑ m' : M, star (S m') * V0 i m') =
            ∑ j : M, (if ¬ isM j then star (C j i) else 0) * (∑ m' : M, star (V0 j m') * V0 i m') := by
          simp only [S, star_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m' _ => ?_
          by_cases hj : ¬ isM j <;> (simp [hj, star_mul]; try ring)
        rw [hStep1, ← hCsq i hi]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ¬ isM j
        · by_cases hji : j = i
          · subst hji; simp [hj, hCdiag]
          · rw [if_pos hj, if_pos hj, hV0G j i hj hi, if_neg hji, zero_add, hStarC j]
        · simp [hj]
      have hVS : ∑ m' : M, star (V0 i m') * S m' = 1 := by
        have hs := congrArg star hSV; simpa [star_sum, star_mul, mul_comm] using hs
      have hExpand : (∑ m' : M, star (S m' - V0 i m') * (S m' - V0 i m')) =
          (∑ m' : M, star (S m') * S m') - (∑ m' : M, star (S m') * V0 i m') -
          (∑ m' : M, star (V0 i m') * S m') + (∑ m' : M, star (V0 i m') * V0 i m') := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m' _ => by simp only [star_sub]; ring
      rw [hExpand, hSS, hSV, hVS, hNorm0 i hi]; ring
  · intro m
    have hu0 := hNormZero (fun m' => (∑ j : M, if ¬ isM j then C j i * V1 j m' else 0) + V1 i m') ?_ m
    · linear_combination hu0
    · let S : M → ℂ := fun m' => ∑ j : M, if ¬ isM j then C j i * V1 j m' else 0
      have hSS : ∑ m' : M, star (S m') * S m' = 1 := by
        have hStep1 : (∑ m' : M, star (S m') * S m') =
            ∑ j : M, ∑ k : M, (if ¬ isM j then star (C j i) else 0) *
              (if ¬ isM k then C k i else 0) * (∑ m' : M, star (V1 j m') * V1 k m') := by
          have hExp : ∀ m' : M, star (S m') * S m' =
              ∑ j : M, ∑ k : M,
                (if ¬ isM j then star (C j i) else 0) * (if ¬ isM k then C k i else 0) *
                  (star (V1 j m') * V1 k m') := by
            intro m'
            dsimp only [S]
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hj : ¬ isM j <;> by_cases hk : ¬ isM k <;> (simp [hj, hk, star_mul]; try ring)
          simp_rw [hExp]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]
        rw [hStep1, ← hCsq i hi]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ¬ isM j
        · rw [Finset.sum_eq_single j]
          · rw [if_pos hj, if_pos hj, if_pos hj, hV1G j j hj hj, if_pos rfl, hCdiag, sub_zero, mul_one, hStarC j]
          · intro k _ hkj
            by_cases hk : ¬ isM k
            · by_cases hji : C j i = 0
              · simp [hji]
              · by_cases hki : C k i = 0
                · simp [hki]
                · rw [if_pos hj, if_pos hk, hV1G j k hj hk, if_neg (Ne.symm hkj),
                    hSameSignZero j k hj hk hji hki, sub_zero, mul_zero]
            · simp [hk]
          · intro h; exact (h (Finset.mem_univ j)).elim
        · simp [hj]
      have hSV : ∑ m' : M, star (S m') * V1 i m' = -1 := by
        have hStep1 : (∑ m' : M, star (S m') * V1 i m') =
            ∑ j : M, (if ¬ isM j then star (C j i) else 0) * (∑ m' : M, star (V1 j m') * V1 i m') := by
          simp only [S, star_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m' _ => ?_
          by_cases hj : ¬ isM j <;> (simp [hj, star_mul]; try ring)
        rw [hStep1, show (-1 : ℂ) = -(∑ j : M, if ¬ isM j then C i j * C j i else 0) by rw [hCsq i hi],
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ¬ isM j
        · by_cases hji : j = i
          · subst hji; simp [hj, hCdiag]
          · rw [if_pos hj, if_pos hj, hV1G j i hj hi, if_neg hji, zero_sub, hStarC j]; ring
        · simp [hj]
      have hVS : ∑ m' : M, star (V1 i m') * S m' = -1 := by
        have hs := congrArg star hSV; simpa [star_sum, star_mul, mul_comm] using hs
      have hExpand : (∑ m' : M, star (S m' + V1 i m') * (S m' + V1 i m')) =
          (∑ m' : M, star (S m') * S m') + (∑ m' : M, star (S m') * V1 i m') +
          (∑ m' : M, star (V1 i m') * S m') + (∑ m' : M, star (V1 i m') * V1 i m') := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m' _ => by simp only [star_add]; ring
      rw [hExpand, hSS, hSV, hVS, hNorm1 i hi]; ring

/-- **Lemma 4.3.2 (Complete Arbitrary-`M` Equatorial `r = 3` One-Site Classification):**
Under `d0 > 0 > d1`, `d0 + d1 = 0` (`N_A = Z_A`, so `sliceSubspaceA = {Y : Y 0 0 = Y 1 1}`),
every unitary `g` whose `g, gᴴ` obey `r = 3` B1 plus `pop(g)` on `ωA` (`Tr ωA = 1`, `ωA 0 0 = ωA 1 1 = 1/2`)
satisfies `IsR3EquatorGate g`! -/
theorem r3_oneSite_equator_classification {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgU1 : gᴴ * g = 1) (hgU2 : g * gᴴ = 1)
    (hB1 : ∀ Y : CMatrix Qubit Qubit, Y 0 0 - Y 1 1 = 0 →
      ∀ i j : M, i ≠ j → partialTraceRight (g * (Y ⊗ₖ matUnit i j) * gᴴ) = 0)
    (hB1Adj : ∀ Y : CMatrix Qubit Qubit, Y 0 0 - Y 1 1 = 0 →
      ∀ i j : M, i ≠ j → partialTraceRight (gᴴ * (Y ⊗ₖ matUnit i j) * g) = 0)
    (ωA : CMatrix Qubit Qubit) (hωA00 : ωA 0 0 = (1 / 2 : ℂ)) (hωA11 : ωA 1 1 = (1 / 2 : ℂ))
    (hPop : ∀ i j k : M, i ≠ j →
      partialTraceLeftQ (g * (ωA ⊗ₖ matUnit i j) * gᴴ) k k = 0)
    (hPopAdj : ∀ i j k : M, i ≠ j →
      partialTraceLeftQ (gᴴ * (ωA ⊗ₖ matUnit i j) * g) k k = 0) :
    IsR3EquatorGate g := by
  have hB1' : ∀ Y : CMatrix Qubit Qubit, ((1 : ℝ) : ℂ) * Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0 →
      ∀ i j : M, i ≠ j → partialTraceRight (g * (Y ⊗ₖ matUnit i j) * gᴴ) = 0 := by
    intro Y hY; exact hB1 Y (by simpa [sub_eq_add_neg] using hY)
  have hB1Adj' : ∀ Y : CMatrix Qubit Qubit, ((1 : ℝ) : ℂ) * Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0 →
      ∀ i j : M, i ≠ j → partialTraceRight (gᴴ * (Y ⊗ₖ matUnit i j) * g) = 0 := by
    intro Y hY; exact hB1Adj Y (by simpa [sub_eq_add_neg] using hY)
  obtain ⟨isM, instM, UM, φM, ψA, V0, V1, hM, hA, hMM, hMA, hV01, _, hEqC⟩ :=
    r3_oneSite_decomposition g hgU1 1 (-1) (by norm_num) (by norm_num) hB1'
  obtain ⟨isM', instM', UM', φM', ψA', V0', V1', hM', hA', hMM', hMA', hV01', _, hEqC'⟩ :=
    r3_oneSite_decomposition gᴴ (by simpa using hgU2) 1 (-1) (by norm_num) (by norm_num)
      (fun Y hY i j hij => by simpa [Matrix.conjTranspose_conjTranspose] using hB1Adj' Y hY i j hij)
  letI : DecidablePred isM := instM
  letI : DecidablePred isM' := instM'
  obtain ⟨C, s, hCdiag, hCherm, hCgram, hs_pm, hs_flip, hCsq⟩ := hEqC (by norm_num)
  obtain ⟨C', s', hC'diag, hC'herm, hC'gram, hs'_pm, hs'_flip, hC'sq⟩ := hEqC' (by norm_num)
  have hOppSign := opp_sign_of_bipartite_invol isM V0 V1 C s
    (fun i hi => (hA i hi).2.1) (fun i hi => (hA i hi).2.2.1)
    hCdiag hCherm hCgram hs_pm (fun i j hi hj hc => (hs_flip i j hi hj hc).1) hCsq
  -- Step 1: Every `k ∈ I_A(gᴴ)` has `ψA' k 0 = 0 ∨ ψA' k 1 = 0`, and `φM i k = 0` for all `i ∈ I_M(g)`.
  have hAdj_A_basis : ∀ k : M, ¬ isM' k →
      (ψA' k 0 = 0 ∨ ψA' k 1 = 0) ∧ (∀ i : M, isM i → φM i k = 0) := by
    intro k hk
    have hMzero : ∀ i : M, isM i → φM i k = 0 := by
      intro i hi
      by_contra hne
      have hRel : ∀ a c : Qubit, star (UM i a c) * star (φM i k) =
          ψA' k c * (if a = 0 then V0' k i else V1' k i) := by
        intro a c
        have h1 : gᴴ (c, i) (a, k) = star (g (a, k) (c, i)) := rfl
        rw [(hA' k hk).2.2.2.2 a c i, (hM i hi).2.2 c a k, star_mul] at h1
        simpa [mul_comm] using h1.symm
      have hDet : (UM i 0 0 * UM i 1 1 - UM i 0 1 * UM i 1 0) = 0 := by
        have h00 := hRel 0 0; have h01 := hRel 0 1
        have h10 := hRel 1 0; have h11 := hRel 1 1
        simp only [ite_true, qubit_one_ne_zero, ite_false] at h00 h01 h10 h11
        have hStarDet : (star (UM i 0 0) * star (UM i 1 1) - star (UM i 0 1) * star (UM i 1 0)) *
            (star (φM i k) * star (φM i k)) = 0 := by
          calc (star (UM i 0 0) * star (UM i 1 1) - star (UM i 0 1) * star (UM i 1 0)) *
                (star (φM i k) * star (φM i k))
              = (star (UM i 0 0) * star (φM i k)) * (star (UM i 1 1) * star (φM i k)) -
                (star (UM i 0 1) * star (φM i k)) * (star (UM i 1 0) * star (φM i k)) := by ring
            _ = (ψA' k 0 * V0' k i) * (ψA' k 1 * V1' k i) -
                (ψA' k 1 * V0' k i) * (ψA' k 0 * V1' k i) := by rw [h00, h01, h10, h11]
            _ = 0 := by ring
        have hS0 := (mul_eq_zero.mp hStarDet).resolve_right (mul_ne_zero (by simp [hne]) (by simp [hne]))
        simpa [star_sub, star_mul, mul_comm] using congrArg star hS0
      have hU00 := congrFun (congrFun (hM i hi).1 0) 0
      have hU11 := congrFun (congrFun (hM i hi).1 1) 1
      have hU01 := congrFun (congrFun (hM i hi).1 0) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply,
        ite_true, qubit_zero_ne_one, ite_false] at hU00 hU11 hU01
      have hDetNorm : (UM i 0 0 * UM i 1 1 - UM i 0 1 * UM i 1 0) *
          star (UM i 0 0 * UM i 1 1 - UM i 0 1 * UM i 1 0) = 1 := by
        simp only [star_sub, star_mul]
        have hU10 : star (UM i 0 1) * UM i 0 0 + star (UM i 1 1) * UM i 1 0 = 0 := by
          have hs := congrArg star hU01; simpa [star_add, star_mul, mul_comm] using hs
        calc (UM i 0 0 * UM i 1 1 - UM i 0 1 * UM i 1 0) *
              (star (UM i 1 1) * star (UM i 0 0) - star (UM i 1 0) * star (UM i 0 1))
            = (star (UM i 0 0) * UM i 0 0 + star (UM i 1 0) * UM i 1 0) *
                (star (UM i 0 1) * UM i 0 1 + star (UM i 1 1) * UM i 1 1) -
              (star (UM i 0 0) * UM i 0 1 + star (UM i 1 0) * UM i 1 1) *
                (star (UM i 0 1) * UM i 0 0 + star (UM i 1 1) * UM i 1 0) := by ring
          _ = 1 * 1 - 0 * 0 := by rw [hU00, hU11, hU01, hU10]
          _ = 1 := by ring
      rw [hDet, zero_mul] at hDetNorm; norm_num at hDetNorm
    refine ⟨?_, hMzero⟩
    by_contra hBoth; push_neg at hBoth
    have hRelA : ∀ (i : M) (_ : ¬ isM i) (a : Qubit),
        star (ψA i a) * star (V0 i k) = ψA' k 0 * (if a = 0 then V0' k i else V1' k i) ∧
        star (ψA i a) * star (V1 i k) = ψA' k 1 * (if a = 0 then V0' k i else V1' k i) := by
      intro i hi a
      constructor
      · have h1 : gᴴ (0, i) (a, k) = star (g (a, k) (0, i)) := rfl
        rw [(hA' k hk).2.2.2.2 a 0 i, (hA i hi).2.2.2.2 0 a k, star_mul] at h1
        simpa [mul_comm] using h1.symm
      · have h1 : gᴴ (1, i) (a, k) = star (g (a, k) (1, i)) := rfl
        rw [(hA' k hk).2.2.2.2 a 1 i, (hA i hi).2.2.2.2 1 a k, star_mul] at h1
        simpa [qubit_one_ne_zero, mul_comm] using h1.symm
    have hPropV : ∀ i : M, ¬ isM i → ψA' k 1 * star (V0 i k) = ψA' k 0 * star (V1 i k) := by
      intro i hi
      have hExA : ∃ a : Qubit, ψA i a ≠ 0 := by
        by_contra hall; push_neg at hall; have h1 := (hA i hi).1; simp [hall] at h1
      obtain ⟨a, ha⟩ := hExA
      have h0 := (hRelA i hi a).1
      have h1 := (hRelA i hi a).2
      apply mul_left_cancel₀ (show star (ψA i a) ≠ 0 by simp [ha])
      linear_combination ψA' k 1 * h0 - ψA' k 0 * h1
    have hV0_zero : ∀ i : M, ¬ isM i → V0 i k = 0 := by
      intro i hi
      have h1 := congrArg star ((hOppSign i hi).1 k)
      have h2 := congrArg star ((hOppSign i hi).2 k)
      simp only [star_sum, star_neg] at h1 h2
      have hEq1 : ψA' k 1 * star (V0 i k) =
          ∑ j : M, if ¬ isM j then star (C j i) * (ψA' k 1 * star (V0 j k)) else 0 := by
        rw [← h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ¬ isM j <;> (simp [hj, star_mul]; try ring)
      have hEq2 : ψA' k 0 * (- star (V1 i k)) =
          ∑ j : M, if ¬ isM j then star (C j i) * (ψA' k 0 * star (V1 j k)) else 0 := by
        rw [← h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ¬ isM j <;> (simp [hj, star_mul]; try ring)
      have hSameRHS : (∑ j : M, if ¬ isM j then star (C j i) * (ψA' k 1 * star (V0 j k)) else 0) =
          ∑ j : M, if ¬ isM j then star (C j i) * (ψA' k 0 * star (V1 j k)) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ¬ isM j
        · simp only [hj, hPropV j hj]
        · simp [hj]
      have hZero : (2 : ℂ) * (ψA' k 1 * star (V0 i k)) = 0 := by
        have h3 : ψA' k 1 * star (V0 i k) = ψA' k 0 * (- star (V1 i k)) :=
          hEq1.trans (hSameRHS.trans hEq2.symm)
        linear_combination h3 + hPropV i hi
      have hs0 : star (V0 i k) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left (by norm_num))).resolve_left hBoth.2
      simpa using congrArg star hs0
    have hV1_zero : ∀ i : M, ¬ isM i → V1 i k = 0 := fun i hi => by
      have h1 := hPropV i hi; rw [hV0_zero i hi, star_zero, mul_zero] at h1
      have hs0 : star (V1 i k) = 0 := (mul_eq_zero.mp h1.symm).resolve_left hBoth.1
      simpa using congrArg star hs0
    have hRowZero : ∀ (c : Qubit) (a : Qubit) (i : M), g (c, k) (a, i) = 0 := by
      intro c a i
      by_cases hi : isM i
      · rw [(hM i hi).2.2 a c k, hMzero i hi, mul_zero]
      · rw [(hA i hi).2.2.2.2 a c k]
        fin_cases a <;> simp [hV0_zero i hi, hV1_zero i hi]
    have h1 := congrFun (congrFun hgU2 (0, k)) (0, k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, hRowZero, zero_mul, Finset.sum_const_zero] at h1
    norm_num at h1
  -- Symmetrically, applying the exact same opposite-sign argument to `gᴴ` gives `ψA i 0 = 0 ∨ ψA i 1 = 0`
  -- and `φM' k i = 0` for all `k ∈ I_M(gᴴ)` and `i ∈ I_A(g)`!
  have hFwd_A_basis : ∀ i : M, ¬ isM i →
      (ψA i 0 = 0 ∨ ψA i 1 = 0) ∧ (∀ k : M, isM' k → φM' k i = 0) := by
    have hOppSign' := opp_sign_of_bipartite_invol isM' V0' V1' C' s'
      (fun k hk => (hA' k hk).2.1) (fun k hk => (hA' k hk).2.2.1)
      hC'diag hC'herm hC'gram hs'_pm (fun k l hk hl hc => (hs'_flip k l hk hl hc).1) hC'sq
    intro i hi
    have hM'zero : ∀ k : M, isM' k → φM' k i = 0 := by
      intro k hk
      by_contra hne
      have hRel : ∀ a c : Qubit, star (UM' k a c) * star (φM' k i) =
          ψA i c * (if a = 0 then V0 i k else V1 i k) := by
        intro a c
        have h1 : g (c, k) (a, i) = star (gᴴ (a, i) (c, k)) := by simp [Matrix.conjTranspose_apply]
        rw [(hA i hi).2.2.2.2 a c k, (hM' k hk).2.2 c a i, star_mul] at h1
        simpa [mul_comm] using h1.symm
      have hDet : (UM' k 0 0 * UM' k 1 1 - UM' k 0 1 * UM' k 1 0) = 0 := by
        have h00 := hRel 0 0; have h01 := hRel 0 1
        have h10 := hRel 1 0; have h11 := hRel 1 1
        simp only [ite_true, qubit_one_ne_zero, ite_false] at h00 h01 h10 h11
        have hStarDet : (star (UM' k 0 0) * star (UM' k 1 1) - star (UM' k 0 1) * star (UM' k 1 0)) *
            (star (φM' k i) * star (φM' k i)) = 0 := by
          calc (star (UM' k 0 0) * star (UM' k 1 1) - star (UM' k 0 1) * star (UM' k 1 0)) *
                (star (φM' k i) * star (φM' k i))
              = (star (UM' k 0 0) * star (φM' k i)) * (star (UM' k 1 1) * star (φM' k i)) -
                (star (UM' k 0 1) * star (φM' k i)) * (star (UM' k 1 0) * star (φM' k i)) := by ring
            _ = (ψA i 0 * V0 i k) * (ψA i 1 * V1 i k) - (ψA i 1 * V0 i k) * (ψA i 0 * V1 i k) := by
                rw [h00, h01, h10, h11]
            _ = 0 := by ring
        have hS0 := (mul_eq_zero.mp hStarDet).resolve_right (mul_ne_zero (by simp [hne]) (by simp [hne]))
        simpa [star_sub, star_mul, mul_comm] using congrArg star hS0
      have hU00 := congrFun (congrFun (hM' k hk).1 0) 0
      have hU11 := congrFun (congrFun (hM' k hk).1 1) 1
      have hU01 := congrFun (congrFun (hM' k hk).1 0) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply,
        ite_true, qubit_zero_ne_one, ite_false] at hU00 hU11 hU01
      have hDetNorm : (UM' k 0 0 * UM' k 1 1 - UM' k 0 1 * UM' k 1 0) *
          star (UM' k 0 0 * UM' k 1 1 - UM' k 0 1 * UM' k 1 0) = 1 := by
        simp only [star_sub, star_mul]
        have hU10 : star (UM' k 0 1) * UM' k 0 0 + star (UM' k 1 1) * UM' k 1 0 = 0 := by
          have hs := congrArg star hU01; simpa [star_add, star_mul, mul_comm] using hs
        calc (UM' k 0 0 * UM' k 1 1 - UM' k 0 1 * UM' k 1 0) *
              (star (UM' k 1 1) * star (UM' k 0 0) - star (UM' k 1 0) * star (UM' k 0 1))
            = (star (UM' k 0 0) * UM' k 0 0 + star (UM' k 1 0) * UM' k 1 0) *
                (star (UM' k 0 1) * UM' k 0 1 + star (UM' k 1 1) * UM' k 1 1) -
              (star (UM' k 0 0) * UM' k 0 1 + star (UM' k 1 0) * UM' k 1 1) *
                (star (UM' k 0 1) * UM' k 0 0 + star (UM' k 1 1) * UM' k 1 0) := by ring
          _ = 1 * 1 - 0 * 0 := by rw [hU00, hU11, hU01, hU10]
          _ = 1 := by ring
      rw [hDet, zero_mul] at hDetNorm; norm_num at hDetNorm
    refine ⟨?_, hM'zero⟩
    by_contra hBoth; push_neg at hBoth
    have hRelA : ∀ (k : M) (_ : ¬ isM' k) (a : Qubit),
        star (ψA' k a) * star (V0' k i) = ψA i 0 * (if a = 0 then V0 i k else V1 i k) ∧
        star (ψA' k a) * star (V1' k i) = ψA i 1 * (if a = 0 then V0 i k else V1 i k) := by
      intro k hk a
      constructor
      · have h1 : g (0, k) (a, i) = star (gᴴ (a, i) (0, k)) := by simp [Matrix.conjTranspose_apply]
        rw [(hA i hi).2.2.2.2 a 0 k, (hA' k hk).2.2.2.2 0 a i, star_mul] at h1
        simpa [mul_comm] using h1.symm
      · have h1 : g (1, k) (a, i) = star (gᴴ (a, i) (1, k)) := by simp [Matrix.conjTranspose_apply]
        rw [(hA i hi).2.2.2.2 a 1 k, (hA' k hk).2.2.2.2 1 a i, star_mul] at h1
        simpa [qubit_one_ne_zero, mul_comm] using h1.symm
    have hPropV : ∀ k : M, ¬ isM' k → ψA i 1 * star (V0' k i) = ψA i 0 * star (V1' k i) := by
      intro k hk
      have hExA : ∃ a : Qubit, ψA' k a ≠ 0 := by
        by_contra hall; push_neg at hall; have h1 := (hA' k hk).1; simp [hall] at h1
      obtain ⟨a, ha⟩ := hExA
      have h0 := (hRelA k hk a).1; have h1 := (hRelA k hk a).2
      apply mul_left_cancel₀ (show star (ψA' k a) ≠ 0 by simp [ha])
      linear_combination ψA i 1 * h0 - ψA i 0 * h1
    have hV0_zero : ∀ k : M, ¬ isM' k → V0' k i = 0 := by
      intro k hk
      have h1 := congrArg star ((hOppSign' k hk).1 i)
      have h2 := congrArg star ((hOppSign' k hk).2 i)
      simp only [star_sum, star_neg] at h1 h2
      have hEq1 : ψA i 1 * star (V0' k i) =
          ∑ j : M, if ¬ isM' j then star (C' j k) * (ψA i 1 * star (V0' j i)) else 0 := by
        rw [← h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ¬ isM' j <;> (simp [hj, star_mul]; try ring)
      have hEq2 : ψA i 0 * (- star (V1' k i)) =
          ∑ j : M, if ¬ isM' j then star (C' j k) * (ψA i 0 * star (V1' j i)) else 0 := by
        rw [← h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ¬ isM' j <;> (simp [hj, star_mul]; try ring)
      have hSameRHS : (∑ j : M, if ¬ isM' j then star (C' j k) * (ψA i 1 * star (V0' j i)) else 0) =
          ∑ j : M, if ¬ isM' j then star (C' j k) * (ψA i 0 * star (V1' j i)) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ¬ isM' j
        · simp only [hj, hPropV j hj]
        · simp [hj]
      have hZero : (2 : ℂ) * (ψA i 1 * star (V0' k i)) = 0 := by
        have h3 : ψA i 1 * star (V0' k i) = ψA i 0 * (- star (V1' k i)) :=
          hEq1.trans (hSameRHS.trans hEq2.symm)
        linear_combination h3 + hPropV k hk
      have hs0 : star (V0' k i) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left (by norm_num))).resolve_left hBoth.2
      simpa using congrArg star hs0
    have hV1_zero : ∀ k : M, ¬ isM' k → V1' k i = 0 := fun k hk => by
      have h1 := hPropV k hk; rw [hV0_zero k hk, star_zero, mul_zero] at h1
      have hs0 : star (V1' k i) = 0 := (mul_eq_zero.mp h1.symm).resolve_left hBoth.1
      simpa using congrArg star hs0
    have hColZero : ∀ (c a : Qubit) (k : M), g (c, k) (a, i) = 0 := by
      intro c a k
      have h1 : g (c, k) (a, i) = star (gᴴ (a, i) (c, k)) := by simp [Matrix.conjTranspose_apply]
      rw [h1]
      by_cases hk : isM' k
      · rw [(hM' k hk).2.2 c a i, hM'zero k hk, mul_zero, star_zero]
      · rw [(hA' k hk).2.2.2.2 c a i]
        fin_cases c <;> simp [hV0_zero k hk, hV1_zero k hk]
    have h1 := congrFun (congrFun hgU1 (0, i)) (0, i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, hColZero, mul_zero, Finset.sum_const_zero] at h1
    norm_num at h1
  -- Step 2: Type-M block-monomiality on `isM i` (exact same `pop` proof as tilted case, since `φM i` is supported only on `isM' k`!).
  have hTrωA : Matrix.trace ωA = 1 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hωA00, hωA11]; norm_num
  have hSingleSuppM : ∀ (k i j : M), isM i → isM j → i ≠ j → φM i k * star (φM j k) = 0 := by
    intro k i j hi hj hij
    by_cases hk : isM' k
    · by_contra hne
      have hi0 : φM i k ≠ 0 := (mul_ne_zero_iff.mp hne).1
      have hj0 : φM j k ≠ 0 := by
        have : star (φM j k) ≠ 0 := (mul_ne_zero_iff.mp hne).2
        intro h0; exact this (by simp [h0])
      have hRel : ∀ (m : M) (hm : isM m) (a c : Qubit),
          star (UM m a c) * star (φM m k) = UM' k c a * φM' k m := by
        intro m hm a c
        have h1 : gᴴ (c, m) (a, k) = star (g (a, k) (c, m)) := rfl
        rw [(hM' k hk).2.2 a c m, (hM m hm).2.2 c a k, star_mul] at h1
        simpa [mul_comm] using h1.symm
      have hφ'i : φM' k i ≠ 0 := by
        intro h0
        have hAll0 : ∀ c a : Qubit, UM i a c = 0 := fun c a => by
          have h1 := hRel i hi a c; rw [h0, mul_zero] at h1
          have hs : star (UM i a c) = 0 := (mul_eq_zero.mp h1).resolve_right (by simp [hi0])
          simpa using congrArg star hs
        have h1 := congrFun (congrFun (hM i hi).1 0) 0
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll0] at h1
      let α : ℂ := star ((φM' k j * (φM' k i)⁻¹) * (star (φM i k) * (star (φM j k))⁻¹))
      have hUM_eq : ∀ a c : Qubit, UM j a c = α * UM i a c := by
        intro a c
        have hi1 := hRel i hi a c; have hj1 := hRel j hj a c
        have hEqStar : star (UM j a c) = star α * star (UM i a c) := by
          simp only [α, star_star]
          have hsj : star (φM j k) ≠ 0 := by simp [hj0]
          apply mul_right_cancel₀ hsj
          calc star (UM j a c) * star (φM j k) = UM' k c a * φM' k j := hj1
            _ = (UM' k c a * φM' k i) * (φM' k j * (φM' k i)⁻¹) := by
                rw [mul_assoc, mul_comm (φM' k i), mul_assoc, inv_mul_cancel₀ hφ'i, mul_one]
            _ = (star (UM i a c) * star (φM i k)) * (φM' k j * (φM' k i)⁻¹) := by rw [← hi1]
            _ = (φM' k j * (φM' k i)⁻¹ * (star (φM i k) * (star (φM j k))⁻¹) * star (UM i a c)) *
                star (φM j k) := by
                have hinv : (star (φM j k))⁻¹ * star (φM j k) = 1 := inv_mul_cancel₀ hsj
                calc (star (UM i a c) * star (φM i k)) * (φM' k j * (φM' k i)⁻¹)
                    = (star (UM i a c) * star (φM i k)) * (φM' k j * (φM' k i)⁻¹) * 1 := by ring
                  _ = (star (UM i a c) * star (φM i k)) * (φM' k j * (φM' k i)⁻¹) *
                      ((star (φM j k))⁻¹ * star (φM j k)) := by rw [hinv]
                  _ = (φM' k j * (φM' k i)⁻¹ * (star (φM i k) * (star (φM j k))⁻¹) * star (UM i a c)) *
                      star (φM j k) := by ring
        simpa [star_mul, mul_comm] using congrArg star hEqStar
      have hα_ne : α ≠ 0 := by
        intro h0
        have h1 := congrFun (congrFun (hM j hj).1 0) 0
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hUM_eq, h0] at h1
      have hp := hPop i j k hij
      have hpEval : partialTraceLeftQ (g * (ωA ⊗ₖ matUnit i j) * gᴴ) k k =
          star α * Matrix.trace ωA * (φM i k * star (φM j k)) := by
        simp only [partialTraceLeftQ, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, matUnit]
        have hInner : ∀ c : Qubit,
            (∑ x2 : Qubit × M, (∑ x1 : Qubit × M,
              g (c, k) x1 * (ωA x1.1 x2.1 * if x1.2 = i ∧ x2.2 = j then 1 else 0)) * star (g (c, k) x2)) =
            star α * (φM i k * star (φM j k)) *
              (∑ a1 : Qubit, ∑ a2 : Qubit, UM i c a1 * ωA a1 a2 * star (UM i c a2)) := by
          intro c
          rw [Fintype.sum_prod_type]
          trans ∑ a2 : Qubit, ∑ a1 : Qubit, g (c, k) (a1, i) * ωA a1 a2 * star (g (c, k) (a2, j))
          · refine Finset.sum_congr rfl fun a2 _ => ?_
            rw [Finset.sum_eq_single j]
            · rw [Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_eq_single i]
              · simp
              · intro m1 _ hm1; simp [hm1]
              · intro h; exact (h (Finset.mem_univ i)).elim
            · intro m2 _ hm2
              have h0 : ∀ x1 : Qubit × M, ¬ (x1.2 = i ∧ m2 = j) := fun _ h => hm2 h.2
              simp [h0]
            · intro h; exact (h (Finset.mem_univ j)).elim
          · rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a2 _ => ?_
            rw [(hM i hi).2.2 a1 c k, (hM j hj).2.2 a2 c k, hUM_eq, star_mul, star_mul]; ring
        simp_rw [hInner, ← Finset.mul_sum]
        have hTrEq : (∑ c : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, UM i c a1 * ωA a1 a2 * star (UM i c a2)) =
            Matrix.trace ωA := by
          have h1 : (∑ c : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, UM i c a1 * ωA a1 a2 * star (UM i c a2)) =
              Matrix.trace (UM i * ωA * (UM i)ᴴ) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
          rw [h1, Matrix.trace_mul_cycle, (hM i hi).1, Matrix.one_mul]
        rw [hTrEq]; ring
      rw [hpEval, hTrωA, mul_one] at hp
      exact hne ((mul_eq_zero.mp hp).resolve_left (by simp [hα_ne]))
    · rw [(hAdj_A_basis k hk).2 i hi, zero_mul]
  -- Step 3: On `I_A(g)`, `V0 i` and `V1 i` are supported on DISJOINT subsets of `I_A(gᴴ)` (`ψA' k 1 = 0` vs `ψA' k 0 = 0`),
  -- and `pop(g)` on `i ≠ i'` with the SAME `ψA`-basis bit forces EACH `V0 i` and `V1 i` to be a single basis vector!
  have hSuppDisjoint : ∀ (i : M) (_ : ¬ isM i) (k : M),
      (V0 i k ≠ 0 → ¬ isM' k ∧ ψA' k 1 = 0) ∧ (V1 i k ≠ 0 → ¬ isM' k ∧ ψA' k 0 = 0) := by
    intro i hi k
    have hExC : ∃ c : Qubit, ψA i c ≠ 0 := by
      by_contra hall; push_neg at hall; have h1 := (hA i hi).1; simp [hall] at h1
    obtain ⟨c, hc⟩ := hExC
    constructor
    · intro hv0
      have hgk : g (c, k) (0, i) ≠ 0 := by
        rw [(hA i hi).2.2.2.2 0 c k]; simp [hc, hv0]
      have hk : ¬ isM' k := by
        intro hmk
        have h0 : g (c, k) (0, i) = 0 := by
          have h1 : g (c, k) (0, i) = star (gᴴ (0, i) (c, k)) := by simp [Matrix.conjTranspose_apply]
          rw [h1, (hM' k hmk).2.2 c 0 i, (hFwd_A_basis i hi).2 k hmk, mul_zero, star_zero]
        exact hgk h0
      refine ⟨hk, ?_⟩
      rcases (hAdj_A_basis k hk).1 with h0 | h1
      · exfalso
        have h0' : g (c, k) (0, i) = 0 := by
          have h1 : g (c, k) (0, i) = star (gᴴ (0, i) (c, k)) := by simp [Matrix.conjTranspose_apply]
          rw [h1, (hA' k hk).2.2.2.2 c 0 i, h0, zero_mul, star_zero]
        exact hgk h0'
      · exact h1
    · intro hv1
      have hgk : g (c, k) (1, i) ≠ 0 := by
        rw [(hA i hi).2.2.2.2 1 c k]; simp [hc, hv1]
      have hk : ¬ isM' k := by
        intro hmk
        have h0 : g (c, k) (1, i) = 0 := by
          have h1 : g (c, k) (1, i) = star (gᴴ (1, i) (c, k)) := by simp [Matrix.conjTranspose_apply]
          rw [h1, (hM' k hmk).2.2 c 1 i, (hFwd_A_basis i hi).2 k hmk, mul_zero, star_zero]
        exact hgk h0
      refine ⟨hk, ?_⟩
      rcases (hAdj_A_basis k hk).1 with h0 | h1
      · exact h0
      · exfalso
        have h0' : g (c, k) (1, i) = 0 := by
          have h1' : g (c, k) (1, i) = star (gᴴ (1, i) (c, k)) := by simp [Matrix.conjTranspose_apply]
          rw [h1', (hA' k hk).2.2.2.2 c 1 i, h1, zero_mul, star_zero]
        exact hgk h0'
  -- Consequently, for ANY `i ≠ j` in `I_A(g)` having the SAME `ψA`-bit (`⟨ψA j, ψA i⟩ ≠ 0`),
  -- `pop(g)` gives `V0 i k * star (V0 j k) = 0` AND `V1 i k * star (V1 j k) = 0` for EVERY `k`!
  have hPopA_same : ∀ (i j : M) (_ : ¬ isM i) (_ : ¬ isM j) (_ : i ≠ j),
      (∑ c : Qubit, star (ψA j c) * ψA i c ≠ 0) →
      ∀ k : M, V0 i k * star (V0 j k) = 0 ∧ V1 i k * star (V1 j k) = 0 := by
    intro i j hi hj hij hInner k
    have hp := hPop i j k hij
    have hpEval : partialTraceLeftQ (g * (ωA ⊗ₖ matUnit i j) * gᴴ) k k =
        (∑ c : Qubit, star (ψA j c) * ψA i c) *
          ((1 / 2 : ℂ) * (V0 i k * star (V0 j k) + V1 i k * star (V1 j k))) := by
      simp only [partialTraceLeftQ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, matUnit]
      have hTerm : ∀ c : Qubit,
          (∑ x2 : Qubit × M, (∑ x1 : Qubit × M,
            g (c, k) x1 * (ωA x1.1 x2.1 * if x1.2 = i ∧ x2.2 = j then 1 else 0)) * star (g (c, k) x2)) =
          star (ψA j c) * ψA i c *
            (ωA 0 0 * (V0 i k * star (V0 j k)) + ωA 0 1 * (V0 i k * star (V1 j k)) +
             ωA 1 0 * (V1 i k * star (V0 j k)) + ωA 1 1 * (V1 i k * star (V1 j k))) := by
        intro c
        rw [Fintype.sum_prod_type]
        trans ∑ a2 : Qubit, ∑ a1 : Qubit, g (c, k) (a1, i) * ωA a1 a2 * star (g (c, k) (a2, j))
        · refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.sum_eq_single j]
          · rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.sum_eq_single i]
            · simp
            · intro m1 _ hm1; simp [hm1]
            · intro h; exact (h (Finset.mem_univ i)).elim
          · intro m2 _ hm2
            have h0 : ∀ x1 : Qubit × M, ¬ (x1.2 = i ∧ m2 = j) := fun _ h => hm2 h.2
            simp [h0]
          · intro h; exact (h (Finset.mem_univ j)).elim
        · simp only [Fin.sum_univ_two, (hA i hi).2.2.2.2, (hA j hj).2.2.2.2, ite_true,
            qubit_one_ne_zero, ite_false, star_mul]
          ring
      simp_rw [hTerm, ← Finset.sum_mul, hωA00, hωA11]
      -- Cross terms `V0 i k * star (V1 j k)` and `V1 i k * star (V0 j k)` BOTH vanish by `hSuppDisjoint`!
      have hCross01 : V0 i k * star (V1 j k) = 0 := by
        by_contra hne
        have hv0 : V0 i k ≠ 0 := (mul_ne_zero_iff.mp hne).1
        have hv1 : V1 j k ≠ 0 := fun h0 => (mul_ne_zero_iff.mp hne).2 (by simp [h0])
        have h1 := (hSuppDisjoint i hi k).1 hv0
        have h2 := (hSuppDisjoint j hj k).2 hv1
        have hn := (hA' k h1.1).1
        simp [Fin.sum_univ_two, h1.2, h2.2] at hn
      have hCross10 : V1 i k * star (V0 j k) = 0 := by
        by_contra hne
        have hv1 : V1 i k ≠ 0 := (mul_ne_zero_iff.mp hne).1
        have hv0 : V0 j k ≠ 0 := fun h0 => (mul_ne_zero_iff.mp hne).2 (by simp [h0])
        have h1 := (hSuppDisjoint i hi k).2 hv1
        have h2 := (hSuppDisjoint j hj k).1 hv0
        have hn := (hA' k h1.1).1
        simp [Fin.sum_univ_two, h1.2, h2.2] at hn
      rw [hCross01, hCross10]; ring
    rw [hpEval] at hp
    have hSum0 : V0 i k * star (V0 j k) + V1 i k * star (V1 j k) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hInner)).resolve_left (by norm_num)
    -- By `hSuppDisjoint`, at most one of `V0 i k` and `V1 i k` can be nonzero!
    by_cases hv0 : V0 i k = 0
    · exact ⟨by simp [hv0], by simpa [hv0] using hSum0⟩
    · have hv1 : V1 i k = 0 := by
        by_contra hv1'
        have h1 := (hSuppDisjoint i hi k).1 hv0
        have h2 := (hSuppDisjoint i hi k).2 hv1'
        have hn := (hA' k h1.1).1
        simp [Fin.sum_univ_two, h1.2, h2.2] at hn
      exact ⟨by simpa [hv1] using hSum0, by simp [hv1]⟩
  -- Step 4: Each `V0 i` and `V1 i` (`¬ isM i`) has SINGLE-POINT computational support!
  -- Proof: Suppose `V0 i k ≠ 0` and `V0 i k' ≠ 0` (`k ≠ k'`). For any `j ∈ IA` with `ψA j` same-bit as `ψA i`:
  -- `j ≠ i → V0 j k = 0 ∧ V0 j k' = 0`. Since `g` maps `I_A(g)` onto `I_A(gᴴ)`, every `k ∈ I_A(gᴴ)` with `ψA' k 1 = 0`
  -- has `V0' k i ≠ 0` only on `I_A(g)`. Actually even cleaner: apply `hPopA_same` to `g` AND to `gᴴ`!
  -- Wait: for `k ∈ I_A(gᴴ)` with `ψA' k 1 = 0` (`ψA' k 0 ≠ 0`), `|g (c, k) (0, i)| = |ψA i c| * |V0 i k|`
  -- equals `|gᴴ (0, i) (c, k)| = |ψA' k 0| * |if c = 0 then V0' k i else V1' k i|`!
  -- Since `V0 i k ≠ 0`, `k` has `ψA' k 1 = 0` and `|ψA' k 0| = 1`, so `V0 i k` and `V0 i k'` BOTH nonzero
  -- means `V0' k i ≠ 0` AND `V0' k' i ≠ 0` (when `ψA i 0 ≠ 0`), violating `hPopA_same` for `gᴴ` on `(k, k')` at `i`!!
  have hPopA_same_adj : ∀ (k l : M) (_ : ¬ isM' k) (_ : ¬ isM' l) (_ : k ≠ l),
      (∑ c : Qubit, star (ψA' l c) * ψA' k c ≠ 0) →
      ∀ i : M, V0' k i * star (V0' l i) = 0 ∧ V1' k i * star (V1' l i) = 0 := by
    intro k l hk hl hkl hInner i
    have hp := hPopAdj k l i hkl
    have hSuppDisjoint' : ∀ (m : M) (_ : ¬ isM' m) (r : M),
        (V0' m r ≠ 0 → ¬ isM r ∧ ψA r 1 = 0) ∧ (V1' m r ≠ 0 → ¬ isM r ∧ ψA r 0 = 0) := by
      intro m hm r
      have hExC : ∃ c : Qubit, ψA' m c ≠ 0 := by
        by_contra hall; push_neg at hall; have h1 := (hA' m hm).1; simp [hall] at h1
      obtain ⟨c, hc⟩ := hExC
      constructor
      · intro hv0
        have hgm : gᴴ (c, r) (0, m) ≠ 0 := by rw [(hA' m hm).2.2.2.2 0 c r]; simp [hc, hv0]
        have hr : ¬ isM r := by
          intro hmr
          have h0 : gᴴ (c, r) (0, m) = 0 := by
            have h1 : gᴴ (c, r) (0, m) = star (g (0, m) (c, r)) := rfl
            rw [h1, (hM r hmr).2.2 c 0 m, (hAdj_A_basis m hm).2 r hmr, mul_zero, star_zero]
          exact hgm h0
        refine ⟨hr, ?_⟩
        rcases (hFwd_A_basis r hr).1 with h0 | h1
        · exfalso
          have h0' : gᴴ (c, r) (0, m) = 0 := by
            have h1 : gᴴ (c, r) (0, m) = star (g (0, m) (c, r)) := rfl
            rw [h1, (hA r hr).2.2.2.2 c 0 m, h0, zero_mul, star_zero]
          exact hgm h0'
        · exact h1
      · intro hv1
        have hgm : gᴴ (c, r) (1, m) ≠ 0 := by rw [(hA' m hm).2.2.2.2 1 c r]; simp [hc, hv1]
        have hr : ¬ isM r := by
          intro hmr
          have h0 : gᴴ (c, r) (1, m) = 0 := by
            have h1 : gᴴ (c, r) (1, m) = star (g (1, m) (c, r)) := rfl
            rw [h1, (hM r hmr).2.2 c 1 m, (hAdj_A_basis m hm).2 r hmr, mul_zero, star_zero]
          exact hgm h0
        refine ⟨hr, ?_⟩
        rcases (hFwd_A_basis r hr).1 with h0 | h1
        · exact h0
        · exfalso
          have h0' : gᴴ (c, r) (1, m) = 0 := by
            have h1' : gᴴ (c, r) (1, m) = star (g (1, m) (c, r)) := rfl
            rw [h1', (hA r hr).2.2.2.2 c 1 m, h1, zero_mul, star_zero]
          exact hgm h0'
    have hpEval : partialTraceLeftQ (gᴴ * (ωA ⊗ₖ matUnit k l) * g) i i =
        (∑ c : Qubit, star (ψA' l c) * ψA' k c) *
          ((1 / 2 : ℂ) * (V0' k i * star (V0' l i) + V1' k i * star (V1' l i))) := by
      simp only [partialTraceLeftQ, Matrix.mul_apply, Matrix.kroneckerMap_apply, matUnit]
      have hTerm : ∀ c : Qubit,
          (∑ x2 : Qubit × M, (∑ x1 : Qubit × M,
            gᴴ (c, i) x1 * (ωA x1.1 x2.1 * if x1.2 = k ∧ x2.2 = l then 1 else 0)) * g x2 (c, i)) =
          star (ψA' l c) * ψA' k c *
            (ωA 0 0 * (V0' k i * star (V0' l i)) + ωA 0 1 * (V0' k i * star (V1' l i)) +
             ωA 1 0 * (V1' k i * star (V0' l i)) + ωA 1 1 * (V1' k i * star (V1' l i))) := by
        intro c
        rw [Fintype.sum_prod_type]
        trans ∑ a2 : Qubit, ∑ a1 : Qubit, gᴴ (c, i) (a1, k) * ωA a1 a2 * star (gᴴ (c, i) (a2, l))
        · refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.sum_eq_single l]
          · rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.sum_eq_single k]
            · simp [Matrix.conjTranspose_apply]
            · intro m1 _ hm1; simp [hm1]
            · intro h; exact (h (Finset.mem_univ k)).elim
          · intro m2 _ hm2
            have h0 : ∀ x1 : Qubit × M, ¬ (x1.2 = k ∧ m2 = l) := fun _ h => hm2 h.2
            simp [h0]
          · intro h; exact (h (Finset.mem_univ l)).elim
        · simp only [Fin.sum_univ_two, (hA' k hk).2.2.2.2, (hA' l hl).2.2.2.2, ite_true,
            qubit_one_ne_zero, ite_false, star_mul]
          ring
      simp_rw [hTerm, ← Finset.sum_mul, hωA00, hωA11]
      have hCross01 : V0' k i * star (V1' l i) = 0 := by
        by_contra hne
        have hv0 : V0' k i ≠ 0 := (mul_ne_zero_iff.mp hne).1
        have hv1 : V1' l i ≠ 0 := fun h0 => (mul_ne_zero_iff.mp hne).2 (by simp [h0])
        have h1 := (hSuppDisjoint' k hk i).1 hv0
        have h2 := (hSuppDisjoint' l hl i).2 hv1
        have hn := (hA i h1.1).1
        simp [Fin.sum_univ_two, h1.2, h2.2] at hn
      have hCross10 : V1' k i * star (V0' l i) = 0 := by
        by_contra hne
        have hv1 : V1' k i ≠ 0 := (mul_ne_zero_iff.mp hne).1
        have hv0 : V0' l i ≠ 0 := fun h0 => (mul_ne_zero_iff.mp hne).2 (by simp [h0])
        have h1 := (hSuppDisjoint' k hk i).2 hv1
        have h2 := (hSuppDisjoint' l hl i).1 hv0
        have hn := (hA i h1.1).1
        simp [Fin.sum_univ_two, h1.2, h2.2] at hn
      rw [hCross01, hCross10]; ring
    rw [hpEval] at hp
    have hSum0 : V0' k i * star (V0' l i) + V1' k i * star (V1' l i) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hInner)).resolve_left (by norm_num)
    by_cases hv0 : V0' k i = 0
    · exact ⟨by simp [hv0], by simpa [hv0] using hSum0⟩
    · have hv1 : V1' k i = 0 := by
        by_contra hv1'
        have h1 := (hSuppDisjoint' k hk i).1 hv0
        have h2 := (hSuppDisjoint' k hk i).2 hv1'
        have hn := (hA i h1.1).1
        simp [Fin.sum_univ_two, h1.2, h2.2] at hn
      exact ⟨by simpa [hv1] using hSum0, by simp [hv1]⟩
  -- Now prove single-point support for `V0 i` and `V1 i` (`¬ isM i`)!
  have hSingleA : ∀ (i : M) (_ : ¬ isM i),
      (∃ k0 : M, ∀ k : M, k ≠ k0 → V0 i k = 0) ∧ (∃ k1 : M, ∀ k : M, k ≠ k1 → V1 i k = 0) := by
    intro i hi
    have hEx0 : ∃ k0 : M, V0 i k0 ≠ 0 := by
      by_contra hall; push_neg at hall; have h1 := (hA i hi).2.1; simp [hall] at h1
    have hEx1 : ∃ k1 : M, V1 i k1 ≠ 0 := by
      by_contra hall; push_neg at hall; have h1 := (hA i hi).2.2.1; simp [hall] at h1
    obtain ⟨k0, hk0⟩ := hEx0
    obtain ⟨k1, hk1⟩ := hEx1
    have hExC : ∃ s0 : Qubit, ψA i s0 ≠ 0 := by
      by_contra hall; push_neg at hall; have h1 := (hA i hi).1; simp [hall] at h1
    obtain ⟨s0, hs0⟩ := hExC
    constructor
    · refine ⟨k0, fun k hk => ?_⟩
      by_contra hvk
      have hdk0 := (hSuppDisjoint i hi k0).1 hk0
      have hdk := (hSuppDisjoint i hi k).1 hvk
      have hψk0 : ψA' k0 0 ≠ 0 := by
        intro h0; have hn := (hA' k0 hdk0.1).1; simp [Fin.sum_univ_two, h0, hdk0.2] at hn
      have hψk : ψA' k 0 ≠ 0 := by
        intro h0; have hn := (hA' k hdk.1).1; simp [Fin.sum_univ_two, h0, hdk.2] at hn
      have hIn : ∑ c : Qubit, star (ψA' k c) * ψA' k0 c ≠ 0 := by
        simp only [Fin.sum_univ_two, hdk.2, hdk0.2, star_zero, mul_zero, add_zero]
        exact mul_ne_zero (by simp [hψk]) hψk0
      have hRel : ∀ l : M, ¬ isM' l → V0 i l ≠ 0 →
          (if s0 = 0 then V0' l i else V1' l i) ≠ 0 := by
        intro l hl hvl h0
        have h1 : g (s0, l) (0, i) = star (gᴴ (0, i) (s0, l)) := by simp [Matrix.conjTranspose_apply]
        rw [(hA i hi).2.2.2.2 0 s0 l, (hA' l hl).2.2.2.2 s0 0 i, h0, mul_zero, star_zero] at h1
        simp only [ite_true] at h1
        exact (mul_ne_zero hs0 hvl) h1
      have hpa := hPopA_same_adj k0 k hdk0.1 hdk.1 (Ne.symm hk) hIn i
      have hz1 := hRel k0 hdk0.1 hk0
      have hz2 := hRel k hdk.1 hvk
      fin_cases s0
      · simp at hz1 hz2
        exact (mul_ne_zero hz1 (by simp [hz2])) hpa.1
      · simp at hz1 hz2
        exact (mul_ne_zero hz1 (by simp [hz2])) hpa.2
    · refine ⟨k1, fun k hk => ?_⟩
      by_contra hvk
      have hdk1 := (hSuppDisjoint i hi k1).2 hk1
      have hdk := (hSuppDisjoint i hi k).2 hvk
      have hψk1 : ψA' k1 1 ≠ 0 := by
        intro h0; have hn := (hA' k1 hdk1.1).1; simp [Fin.sum_univ_two, h0, hdk1.2] at hn
      have hψk : ψA' k 1 ≠ 0 := by
        intro h0; have hn := (hA' k hdk.1).1; simp [Fin.sum_univ_two, h0, hdk.2] at hn
      have hIn : ∑ c : Qubit, star (ψA' k c) * ψA' k1 c ≠ 0 := by
        simp only [Fin.sum_univ_two, hdk.2, hdk1.2, star_zero, mul_zero, zero_add]
        exact mul_ne_zero (by simp [hψk]) hψk1
      have hRel : ∀ l : M, ¬ isM' l → V1 i l ≠ 0 →
          (if s0 = 0 then V0' l i else V1' l i) ≠ 0 := by
        intro l hl hvl h0
        have h1 : g (s0, l) (1, i) = star (gᴴ (1, i) (s0, l)) := by simp [Matrix.conjTranspose_apply]
        rw [(hA i hi).2.2.2.2 1 s0 l, (hA' l hl).2.2.2.2 s0 1 i, h0, mul_zero, star_zero] at h1
        simp only [qubit_one_ne_zero, ite_false] at h1
        exact (mul_ne_zero hs0 hvl) h1
      have hpa := hPopA_same_adj k1 k hdk1.1 hdk.1 (Ne.symm hk) hIn i
      have hz1 := hRel k1 hdk1.1 hk1
      have hz2 := hRel k hdk.1 hvk
      fin_cases s0
      · simp at hz1 hz2
        exact (mul_ne_zero hz1 (by simp [hz2])) hpa.1
      · simp at hz1 hz2
        exact (mul_ne_zero hz1 (by simp [hz2])) hpa.2
  -- Assemble `IsR3EquatorGate g`!
  refine ⟨isM, ?_, ?_⟩
  · -- Type-M singletons: `φM i` has unique support `m` (`hSingleSuppM` + `hAdj_A_basis` + `hM` + `gᴴ` bijectivity).
    intro i hi
    have hExM : ∃ m : M, φM i m ≠ 0 := by
      by_contra hall; push_neg at hall; have h1 := (hM i hi).2.1; simp [hall] at h1
    obtain ⟨m, hm⟩ := hExM
    have hZeroOther : ∀ m' : M, m' ≠ m → φM i m' = 0 := by
      intro m' hm'
      by_contra hne
      have hmM' : isM' m := by by_contra h; exact hm ((hAdj_A_basis m h).2 i hi)
      have hm'M' : isM' m' := by by_contra h; exact hne ((hAdj_A_basis m' h).2 i hi)
      have hRel' : ∀ (k : M) (hk : isM' k) (a c : Qubit),
          star (UM' k a c) * star (φM' k i) = UM i c a * φM i k := by
        intro k hk a c
        have h1 : g (c, k) (a, i) = star (gᴴ (a, i) (c, k)) := by simp [Matrix.conjTranspose_apply]
        rw [(hM i hi).2.2 a c k, (hM' k hk).2.2 c a i, star_mul] at h1
        simpa [mul_comm] using h1.symm
      have hφ'ne : ∀ (k : M) (hk : isM' k), φM i k ≠ 0 → φM' k i ≠ 0 := by
        intro k hk hfk h0
        have hAll0 : ∀ c a : Qubit, UM i c a = 0 := fun c a => by
          have h1 := hRel' k hk a c; rw [h0, star_zero, mul_zero] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_right hfk
        have h1 := congrFun (congrFun (hM i hi).1 0) 0
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll0] at h1
      have hφ'm : φM' m i ≠ 0 := hφ'ne m hmM' hm
      have hφ'm' : φM' m' i ≠ 0 := hφ'ne m' hm'M' hne
      let α : ℂ := star ((φM i m' * (φM i m)⁻¹) * (star (φM' m i) * (star (φM' m' i))⁻¹))
      have hUM'_eq : ∀ a c : Qubit, UM' m' a c = α * UM' m a c := by
        intro a c
        have h1 := hRel' m hmM' a c; have h2 := hRel' m' hm'M' a c
        have hEqStar : star (UM' m' a c) = star α * star (UM' m a c) := by
          simp only [α, star_star]
          have hs' : star (φM' m' i) ≠ 0 := by simp [hφ'm']
          apply mul_right_cancel₀ hs'
          calc star (UM' m' a c) * star (φM' m' i) = UM i c a * φM i m' := h2
            _ = (UM i c a * φM i m) * (φM i m' * (φM i m)⁻¹) := by
                rw [mul_assoc, mul_comm (φM i m), mul_assoc, inv_mul_cancel₀ hm, mul_one]
            _ = (star (UM' m a c) * star (φM' m i)) * (φM i m' * (φM i m)⁻¹) := by rw [← h1]
            _ = (φM i m' * (φM i m)⁻¹ * (star (φM' m i) * (star (φM' m' i))⁻¹) * star (UM' m a c)) *
                star (φM' m' i) := by
                have hinv : (star (φM' m' i))⁻¹ * star (φM' m' i) = 1 := inv_mul_cancel₀ hs'
                calc (star (UM' m a c) * star (φM' m i)) * (φM i m' * (φM i m)⁻¹)
                    = (star (UM' m a c) * star (φM' m i)) * (φM i m' * (φM i m)⁻¹) * 1 := by ring
                  _ = (star (UM' m a c) * star (φM' m i)) * (φM i m' * (φM i m)⁻¹) *
                      ((star (φM' m' i))⁻¹ * star (φM' m' i)) := by rw [hinv]
                  _ = _ := by ring
        simpa [star_mul, mul_comm] using congrArg star hEqStar
      have hα_ne : α ≠ 0 := by
        intro h0
        have h1 := congrFun (congrFun (hM' m' hm'M').1 0) 0
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hUM'_eq, h0] at h1
      have hp := hPopAdj m m' i (Ne.symm hm')
      have hpEval : partialTraceLeftQ (gᴴ * (ωA ⊗ₖ matUnit m m') * g) i i =
          star α * Matrix.trace ωA * (φM' m i * star (φM' m' i)) := by
        simp only [partialTraceLeftQ, Matrix.mul_apply, Matrix.kroneckerMap_apply, matUnit]
        have hInner : ∀ c : Qubit,
            (∑ x2 : Qubit × M, (∑ x1 : Qubit × M,
              gᴴ (c, i) x1 * (ωA x1.1 x2.1 * if x1.2 = m ∧ x2.2 = m' then 1 else 0)) * g x2 (c, i)) =
            star α * (φM' m i * star (φM' m' i)) *
              (∑ a1 : Qubit, ∑ a2 : Qubit, UM' m c a1 * ωA a1 a2 * star (UM' m c a2)) := by
          intro c
          rw [Fintype.sum_prod_type]
          trans ∑ a2 : Qubit, ∑ a1 : Qubit, gᴴ (c, i) (a1, m) * ωA a1 a2 * star (gᴴ (c, i) (a2, m'))
          · refine Finset.sum_congr rfl fun a2 _ => ?_
            rw [Finset.sum_eq_single m']
            · rw [Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_eq_single m]
              · simp [Matrix.conjTranspose_apply]
              · intro m1 _ hm1; simp [hm1]
              · intro h; exact (h (Finset.mem_univ m)).elim
            · intro m2 _ hm2
              have h0 : ∀ x1 : Qubit × M, ¬ (x1.2 = m ∧ m2 = m') := fun _ h => hm2 h.2
              simp [h0]
            · intro h; exact (h (Finset.mem_univ m')).elim
          · rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a2 _ => ?_
            rw [(hM' m hmM').2.2 a1 c i, (hM' m' hm'M').2.2 a2 c i, hUM'_eq, star_mul, star_mul]; ring
        simp_rw [hInner, ← Finset.mul_sum]
        have hTrEq : (∑ c : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, UM' m c a1 * ωA a1 a2 * star (UM' m c a2)) =
            Matrix.trace ωA := by
          have h1 : (∑ c : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, UM' m c a1 * ωA a1 a2 * star (UM' m c a2)) =
              Matrix.trace (UM' m * ωA * (UM' m)ᴴ) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
          rw [h1, Matrix.trace_mul_cycle, (hM' m hmM').1, Matrix.one_mul]
        rw [hTrEq]; ring
      rw [hpEval, hTrωA, mul_one] at hp
      have hsα : star α ≠ 0 := fun h0 => hα_ne (by simpa using congrArg star h0)
      have hsm' : star (φM' m' i) ≠ 0 := fun h0 => hφ'm' (by simpa using congrArg star h0)
      exact (mul_ne_zero hsα (mul_ne_zero hφ'm hsm')) hp
    have hNorm : star (φM i m) * φM i m = 1 := by
      have h1 := (hM i hi).2.1
      rw [Finset.sum_eq_single m] at h1
      · exact h1
      · intro m' _ hm'; rw [hZeroOther m' hm', mul_zero]
      · intro h; exact (h (Finset.mem_univ m)).elim
    have hU1 : (φM i m • UM i)ᴴ * (φM i m • UM i) = 1 := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hNorm, one_smul, (hM i hi).1]
    refine ⟨m, φM i m • UM i, hU1, mul_eq_one_comm.mp hU1, fun a c m' => ?_⟩
    rw [(hM i hi).2.2 a c m']
    by_cases h' : m' = m
    · subst h'; simp [Matrix.smul_apply, smul_eq_mul, mul_comm]
    · rw [hZeroOther m' h', mul_zero, if_neg h']
  · -- Type-A pairs: each `i ∈ I_A(g)` has unique outputs `k0 ≠ k1`, unique partner `j ≠ i` with `C i j ≠ 0`!
    intro i hi
    obtain ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩⟩ := hSingleA i hi
    have hV0_norm : star (V0 i k0) * V0 i k0 = 1 := by
      have h1 := (hA i hi).2.1
      rw [Finset.sum_eq_single k0] at h1
      · exact h1
      · intro k _ hk; rw [hk0 k hk, mul_zero]
      · intro h; exact (h (Finset.mem_univ k0)).elim
    have hV1_norm : star (V1 i k1) * V1 i k1 = 1 := by
      have h1 := (hA i hi).2.2.1
      rw [Finset.sum_eq_single k1] at h1
      · exact h1
      · intro k _ hk; rw [hk1 k hk, mul_zero]
      · intro h; exact (h (Finset.mem_univ k1)).elim
    have hk01 : k0 ≠ k1 := by
      intro heq; subst heq
      have h1 := (hA i hi).2.2.2.1
      rw [Finset.sum_eq_single k0] at h1
      · have hv0 : V0 i k0 ≠ 0 := by intro h0; simp [h0] at hV0_norm
        have hv1 : V1 i k0 ≠ 0 := by intro h0; simp [h0] at hV1_norm
        exact (mul_ne_zero (by simp [hv0]) hv1) h1
      · intro k _ hk; rw [hk0 k hk, star_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ k0)).elim
    -- Find `j ∈ IA` with `C i j ≠ 0` (exists since `∑_{j ∈ IA} C i j * C j i = 1`).
    have hExJ : ∃ j : M, ¬ isM j ∧ C i j ≠ 0 := by
      by_contra hall; push_neg at hall
      have h1 := hCsq i hi
      have h0 : (∑ j : M, if ¬ isM j then C i j * C j i else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        by_cases hj : ¬ isM j
        · simp [hj, hall j hj]
        · simp [hj]
      rw [h0] at h1; norm_num at h1
    obtain ⟨j, hj, hcij⟩ := hExJ
    have hji : j ≠ i := fun h => hcij (by rw [h, hCdiag])
    obtain ⟨⟨l0, hl0⟩, ⟨l1, hl1⟩⟩ := hSingleA j hj
    -- Since `C i j = ∑ m, star (V0 i m) * V0 j m = star (V0 i k0) * V0 j k0 ≠ 0`, `V0 j k0 ≠ 0`, so `l0 = k0`!
    have hCij_eq0 : C i j = star (V0 i k0) * V0 j k0 := by
      have h1 := (hCgram i j hi hj (Ne.symm hji)).1
      rw [Finset.sum_eq_single k0] at h1
      · exact h1.symm
      · intro k _ hk; rw [hk0 k hk, star_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ k0)).elim
    have hCij_eq1 : - C i j = star (V1 i k1) * V1 j k1 := by
      have h1 := (hCgram i j hi hj (Ne.symm hji)).2
      rw [Finset.sum_eq_single k1] at h1
      · exact h1.symm
      · intro k _ hk; rw [hk1 k hk, star_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ k1)).elim
    have hVj0_ne : V0 j k0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hCij_eq0; exact hcij hCij_eq0
    have hVj1_ne : V1 j k1 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hCij_eq1; exact hcij (neg_eq_zero.mp hCij_eq1)
    have hl0_eq : l0 = k0 := by by_contra hne; exact hVj0_ne (hl0 k0 (Ne.symm hne))
    have hl1_eq : l1 = k1 := by by_contra hne; exact hVj1_ne (hl1 k1 (Ne.symm hne))
    subst l0; subst l1
    have hVj0_norm : star (V0 j k0) * V0 j k0 = 1 := by
      have h1 := (hA j hj).2.1
      rw [Finset.sum_eq_single k0] at h1
      · exact h1
      · intro k _ hk; rw [hl0 k hk, mul_zero]
      · intro h; exact (h (Finset.mem_univ k0)).elim
    have hVj1_norm : star (V1 j k1) * V1 j k1 = 1 := by
      have h1 := (hA j hj).2.2.1
      rw [Finset.sum_eq_single k1] at h1
      · exact h1
      · intro k _ hk; rw [hl1 k hk, mul_zero]
      · intro h; exact (h (Finset.mem_univ k1)).elim
    -- Extract the qubit bit `s : Qubit` for `ψA i` (and complementary bit `1 - s` for `ψA j` since `⟨ψA i, ψA j⟩ = 0`)!
    have hψOrtho := (hs_flip i j hi hj hcij).2
    rcases (hFwd_A_basis i hi).1 with hψi0 | hψi1
    · -- `ψA i 0 = 0`, so `s = 1`, `ψA i 1` has unit norm, and `ψA j 1 = 0`, `ψA j 0` has unit norm!
      have hψi1_norm : star (ψA i 1) * ψA i 1 = 1 := by
        have h1 := (hA i hi).1; simp only [Fin.sum_univ_two, hψi0, zero_mul, zero_add] at h1; rwa [mul_comm] at h1
      have hψj1 : ψA j 1 = 0 := by
        simp only [Fin.sum_univ_two, hψi0, star_zero, zero_mul, zero_add] at hψOrtho
        have hne : star (ψA i 1) ≠ 0 := by intro h0; simp [h0] at hψi1_norm
        exact (mul_eq_zero.mp hψOrtho).resolve_left hne
      have hψj0_norm : star (ψA j 0) * ψA j 0 = 1 := by
        have h1 := (hA j hj).1; simp only [Fin.sum_univ_two, hψj1, zero_mul, add_zero] at h1; rwa [mul_comm] at h1
      refine ⟨j, k0, k1, 1, ψA i 1 * V0 i k0, ψA i 1 * V1 i k1, ψA j 0 * V0 j k0, ψA j 0 * V1 j k1,
        hj, hji, hk01, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · calc star (ψA i 1 * V0 i k0) * (ψA i 1 * V0 i k0)
            = (star (ψA i 1) * ψA i 1) * (star (V0 i k0) * V0 i k0) := by simp only [star_mul]; ring
          _ = 1 := by rw [hψi1_norm, hV0_norm, mul_one]
      · calc star (ψA i 1 * V1 i k1) * (ψA i 1 * V1 i k1)
            = (star (ψA i 1) * ψA i 1) * (star (V1 i k1) * V1 i k1) := by simp only [star_mul]; ring
          _ = 1 := by rw [hψi1_norm, hV1_norm, mul_one]
      · calc star (ψA j 0 * V0 j k0) * (ψA j 0 * V0 j k0)
            = (star (ψA j 0) * ψA j 0) * (star (V0 j k0) * V0 j k0) := by simp only [star_mul]; ring
          _ = 1 := by rw [hψj0_norm, hVj0_norm, mul_one]
      · calc star (ψA j 0 * V1 j k1) * (ψA j 0 * V1 j k1)
            = (star (ψA j 0) * ψA j 0) * (star (V1 j k1) * V1 j k1) := by simp only [star_mul]; ring
          _ = 1 := by rw [hψj0_norm, hVj1_norm, mul_one]
      · -- `α * δ + β * γ = ψA i 1 * ψA j 0 * (V0 i k0 * V1 j k1 + V1 i k1 * V0 j k0) = 0`!
        have hRelV : V0 i k0 * V1 j k1 + V1 i k1 * V0 j k0 = 0 := by
          calc V0 i k0 * V1 j k1 + V1 i k1 * V0 j k0
              = V0 i k0 * ((V1 i k1 * star (V1 i k1)) * V1 j k1) +
                V1 i k1 * ((V0 i k0 * star (V0 i k0)) * V0 j k0) := by
                  linear_combination -V0 i k0 * V1 j k1 * hV1_norm - V1 i k1 * V0 j k0 * hV0_norm
            _ = V0 i k0 * V1 i k1 * (star (V1 i k1) * V1 j k1 + star (V0 i k0) * V0 j k0) := by ring
            _ = V0 i k0 * V1 i k1 * (- C i j + C i j) := by rw [← hCij_eq1, ← hCij_eq0]
            _ = 0 := by ring
        calc (ψA i 1 * V0 i k0) * (ψA j 0 * V1 j k1) + (ψA i 1 * V1 i k1) * (ψA j 0 * V0 j k0)
            = ψA i 1 * ψA j 0 * (V0 i k0 * V1 j k1 + V1 i k1 * V0 j k0) := by ring
          _ = 0 := by rw [hRelV, mul_zero]
      · intro c m'; rw [(hA i hi).2.2.2.2 0 c m']; simp only [ite_true]
        fin_cases c
        · simp [hψi0]
        · by_cases hm : m' = k0 <;> simp [hm, hk0]
      · intro c m'; rw [(hA i hi).2.2.2.2 1 c m']; simp only [qubit_one_ne_zero, ite_false]
        fin_cases c
        · simp [hψi0]
        · by_cases hm : m' = k1 <;> simp [hm, hk1]
      · intro c m'; rw [(hA j hj).2.2.2.2 0 c m']; simp only [ite_true]
        fin_cases c
        · by_cases hm : m' = k0 <;> simp [hm, hl0]
        · simp [hψj1]
      · intro c m'; rw [(hA j hj).2.2.2.2 1 c m']; simp only [qubit_one_ne_zero, ite_false]
        fin_cases c
        · by_cases hm : m' = k1 <;> simp [hm, hl1]
        · simp [hψj1]
    · -- `ψA i 1 = 0`, so `s = 0`, `ψA i 0` has unit norm, and `ψA j 0 = 0`, `ψA j 1` has unit norm!
      have hψi0_norm : star (ψA i 0) * ψA i 0 = 1 := by
        have h1 := (hA i hi).1; simp only [Fin.sum_univ_two, hψi1, zero_mul, add_zero] at h1; rwa [mul_comm] at h1
      have hψj0 : ψA j 0 = 0 := by
        simp only [Fin.sum_univ_two, hψi1, star_zero, zero_mul, add_zero] at hψOrtho
        have hne : star (ψA i 0) ≠ 0 := by intro h0; simp [h0] at hψi0_norm
        exact (mul_eq_zero.mp hψOrtho).resolve_left hne
      have hψj1_norm : star (ψA j 1) * ψA j 1 = 1 := by
        have h1 := (hA j hj).1; simp only [Fin.sum_univ_two, hψj0, zero_mul, zero_add] at h1; rwa [mul_comm] at h1
      refine ⟨j, k0, k1, 0, ψA i 0 * V0 i k0, ψA i 0 * V1 i k1, ψA j 1 * V0 j k0, ψA j 1 * V1 j k1,
        hj, hji, hk01, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · calc star (ψA i 0 * V0 i k0) * (ψA i 0 * V0 i k0)
            = (star (ψA i 0) * ψA i 0) * (star (V0 i k0) * V0 i k0) := by simp only [star_mul]; ring
          _ = 1 := by rw [hψi0_norm, hV0_norm, mul_one]
      · calc star (ψA i 0 * V1 i k1) * (ψA i 0 * V1 i k1)
            = (star (ψA i 0) * ψA i 0) * (star (V1 i k1) * V1 i k1) := by simp only [star_mul]; ring
          _ = 1 := by rw [hψi0_norm, hV1_norm, mul_one]
      · calc star (ψA j 1 * V0 j k0) * (ψA j 1 * V0 j k0)
            = (star (ψA j 1) * ψA j 1) * (star (V0 j k0) * V0 j k0) := by simp only [star_mul]; ring
          _ = 1 := by rw [hψj1_norm, hVj0_norm, mul_one]
      · calc star (ψA j 1 * V1 j k1) * (ψA j 1 * V1 j k1)
            = (star (ψA j 1) * ψA j 1) * (star (V1 j k1) * V1 j k1) := by simp only [star_mul]; ring
          _ = 1 := by rw [hψj1_norm, hVj1_norm, mul_one]
      · have hRelV : V0 i k0 * V1 j k1 + V1 i k1 * V0 j k0 = 0 := by
          calc V0 i k0 * V1 j k1 + V1 i k1 * V0 j k0
              = V0 i k0 * ((V1 i k1 * star (V1 i k1)) * V1 j k1) +
                V1 i k1 * ((V0 i k0 * star (V0 i k0)) * V0 j k0) := by
                  linear_combination -V0 i k0 * V1 j k1 * hV1_norm - V1 i k1 * V0 j k0 * hV0_norm
            _ = V0 i k0 * V1 i k1 * (star (V1 i k1) * V1 j k1 + star (V0 i k0) * V0 j k0) := by ring
            _ = V0 i k0 * V1 i k1 * (- C i j + C i j) := by rw [← hCij_eq1, ← hCij_eq0]
            _ = 0 := by ring
        calc (ψA i 0 * V0 i k0) * (ψA j 1 * V1 j k1) + (ψA i 0 * V1 i k1) * (ψA j 1 * V0 j k0)
            = ψA i 0 * ψA j 1 * (V0 i k0 * V1 j k1 + V1 i k1 * V0 j k0) := by ring
          _ = 0 := by rw [hRelV, mul_zero]
      · intro c m'; rw [(hA i hi).2.2.2.2 0 c m']; simp only [ite_true]
        fin_cases c
        · by_cases hm : m' = k0 <;> simp [hm, hk0]
        · simp [hψi1]
      · intro c m'; rw [(hA i hi).2.2.2.2 1 c m']; simp only [qubit_one_ne_zero, ite_false]
        fin_cases c
        · by_cases hm : m' = k1 <;> simp [hm, hk1]
        · simp [hψi1]
      · intro c m'; rw [(hA j hj).2.2.2.2 0 c m']; simp only [ite_true]
        fin_cases c
        · simp [hψj0]
        · by_cases hm : m' = k0 <;> simp [hm, hl0]
      · intro c m'; rw [(hA j hj).2.2.2.2 1 c m']; simp only [qubit_one_ne_zero, ite_false]
        fin_cases c
        · simp [hψj0]
        · by_cases hm : m' = k1 <;> simp [hm, hl1]

/-! #### Section 3B.1: Local-Unitary PPT Wrappers, Marginal Invertibility, & Block-Monomial Lift -/

/-- Any `4×4` PSD matrix `R` whose `A`-conjugate `(UAᴴ ⊗ I_B) * R * (UA ⊗ I_B)` has equal `A`-diagonal
blocks is PPT (via `lemmaE_equal_diagonal_blocks_ppt` + `partialTranspose_conj_local_posSemidef`). -/
theorem ppt_of_equal_diag_blocks_localA (R : CMatrix Path Path) (hR : R.PosSemidef)
    (UA : CMatrix Qubit Qubit) (_hUA1 : UAᴴ * UA = 1) (hUA2 : UA * UAᴴ = 1)
    (heq : ∀ b1 b2 : Qubit,
      ((UAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * R * (UAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (0, b1) (0, b2) =
      ((UAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * R * (UAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (1, b1) (1, b2)) :
    (Classification.partialTranspose R).PosSemidef := by
  let U : CMatrix Path Path := UAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)
  have hR' : (U * R * Uᴴ).PosSemidef := hR.mul_mul_conjTranspose_same U
  have hPT' : (Classification.partialTranspose (U * R * Uᴴ)).PosSemidef :=
    lemmaE_equal_diagonal_blocks_ppt (U * R * Uᴴ) hR' heq
  have hBack := partialTranspose_conj_local_posSemidef UA (1 : CMatrix Qubit Qubit) (U * R * Uᴴ) hPT'
  have hEq : (UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * (U * R * Uᴴ) * (UA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ = R := by
    have hL : (UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * U = 1 := by
      dsimp only [U]
      rw [← Matrix.mul_kronecker_mul, hUA2, Matrix.mul_one, Matrix.one_kronecker_one]
    have hR0 : Uᴴ * (UA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ = 1 := by
      dsimp only [U]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, hUA2, Matrix.mul_one,
        Matrix.one_kronecker_one]
    calc (UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * (U * R * Uᴴ) * (UA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ
        = ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * U) * R * (Uᴴ * (UA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * R * 1 := by rw [hL, hR0]
      _ = R := by rw [Matrix.one_mul, Matrix.mul_one]
  rwa [hEq] at hBack

/-- Symmetric `B`-side equal-diagonal-blocks PPT lemma. -/
theorem ppt_of_equal_diag_blocks_localB (R : CMatrix Path Path) (hR : R.PosSemidef)
    (UB : CMatrix Qubit Qubit) (hUB1 : UBᴴ * UB = 1) (hUB2 : UB * UBᴴ = 1)
    (heq : ∀ a1 a2 : Qubit,
      (((1 : CMatrix Qubit Qubit) ⊗ₖ UBᴴ) * R * ((1 : CMatrix Qubit Qubit) ⊗ₖ UBᴴ)ᴴ) (a1, 0) (a2, 0) =
      (((1 : CMatrix Qubit Qubit) ⊗ₖ UBᴴ) * R * ((1 : CMatrix Qubit Qubit) ⊗ₖ UBᴴ)ᴴ) (a1, 1) (a2, 1)) :
    (Classification.partialTranspose R).PosSemidef := by
  have hSwapPos : (swapPathMatrix R).PosSemidef := by
    simpa [swapPathMatrix] using hR.submatrix (Equiv.prodComm Qubit Qubit)
  have hSwapPT : (Classification.partialTranspose (swapPathMatrix R)).PosSemidef := by
    refine ppt_of_equal_diag_blocks_localA (swapPathMatrix R) hSwapPos UB hUB1 hUB2 ?_
    intro a1 a2
    have hEqM : ∀ p q : Path,
        ((UBᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * swapPathMatrix R * (UBᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) p q =
        (((1 : CMatrix Qubit Qubit) ⊗ₖ UBᴴ) * R * ((1 : CMatrix Qubit Qubit) ⊗ₖ UBᴴ)ᴴ) (p.2, p.1) (q.2, q.1) := by
      intro ⟨b1, a1'⟩ ⟨b2, a2'⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    rw [hEqM (0, a1) (0, a2), hEqM (1, a1) (1, a2)]
    exact heq a1 a2
  have hPT_eq : Classification.partialTranspose R =
      (swapPathMatrix (Classification.partialTranspose (swapPathMatrix R)))ᵀ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, swapPathMatrix, Matrix.transpose_apply]
  rw [hPT_eq]
  exact (hSwapPT.submatrix (Equiv.prodComm Qubit Qubit)).transpose

/-- Any pure-A product matrix `(Matrix.vecMulVec ψ (star ψ)) ⊗ₖ σ` with `σ.PosSemidef` is PPT. -/
theorem ppt_of_pure_prodA (ψ : Qubit → ℂ) (σ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) :
    (Classification.partialTranspose (Matrix.vecMulVec ψ (star ψ) ⊗ₖ σ)).PosSemidef := by
  have hRank1 : (Matrix.vecMulVec ψ (star ψ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian]; ext a b
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul]
    · have hEq : star x ⬝ᵥ (Matrix.vecMulVec ψ (star ψ)).mulVec x =
          star (∑ b : Qubit, star (ψ b) * x b) * (∑ b : Qubit, star (ψ b) * x b) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          Fin.sum_univ_two, star_add, star_mul, star_star]
        ring
      rw [hEq, mul_comm, complex_mul_star_eq_normSq]
      exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
  have hPT : Classification.partialTranspose (Matrix.vecMulVec ψ (star ψ) ⊗ₖ σ) =
      Matrix.vecMulVec ψ (star ψ) ⊗ₖ σᵀ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  rw [hPT]
  exact hRank1.kronecker hσ.transpose

/-- Any pure-B product matrix `σ ⊗ₖ (Matrix.vecMulVec φ (star φ))` with `σ.PosSemidef` is PPT. -/
theorem ppt_of_pure_prodB (σ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (φ : Qubit → ℂ) :
    (Classification.partialTranspose (σ ⊗ₖ Matrix.vecMulVec φ (star φ))).PosSemidef := by
  have hRank1 : (Matrix.vecMulVec φ (star φ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian]; ext a b
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul]
    · have hEq : star x ⬝ᵥ (Matrix.vecMulVec φ (star φ)).mulVec x =
          star (∑ b : Qubit, star (φ b) * x b) * (∑ b : Qubit, star (φ b) * x b) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          Fin.sum_univ_two, star_add, star_mul, star_star]
        ring
      rw [hEq, mul_comm, complex_mul_star_eq_normSq]
      exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
  have hPT : Classification.partialTranspose (σ ⊗ₖ Matrix.vecMulVec φ (star φ)) =
      σ ⊗ₖ (Matrix.vecMulVec φ (star φ))ᵀ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, mul_comm]
  rw [hPT]
  exact hσ.kronecker hRank1.transpose

/-- If `Module.finrank ℂ (sliceSubspaceA ω.matrix) ≥ 2`, then `reducedA ω.matrix` is strictly positive
definite (all eigenvalues `> 0`), hence invertible! -/
theorem reducedA_posDef_of_finrank_ge_two (ω : Density Path)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA ω.matrix)) :
    (reducedA ω.matrix).PosDef := by
  have hPSD := reducedA_posSemidef ω
  let hH := hPSD.isHermitian
  let U : CMatrix Qubit Qubit := hH.eigenvectorUnitary
  let d : Qubit → ℝ := hH.eigenvalues
  have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hSpec : reducedA ω.matrix = U * Matrix.diagonal (fun a => (d a : ℂ)) * Uᴴ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hPosEig : ∀ a : Qubit, 0 < d a := by
    intro a
    by_contra hle
    have hda0 : d a = 0 := le_antisymm (not_lt.mp hle) (hPSD.eigenvalues_nonneg a)
    let ω' : CMatrix Path Path := (Uᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix * (Uᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ
    have hω'PSD : ω'.PosSemidef := ω.positive.mul_mul_conjTranspose_same _
    have hRedSlice : ∀ M0 : CMatrix Path Path, reducedA M0 = sliceA M0 (1 : CMatrix Qubit Qubit) := by
      intro M0; ext a1 a2; simp [reducedA, sliceA, Matrix.one_apply, Fin.sum_univ_two]
    have hRed' : reducedA ω' = Matrix.diagonal (fun k => (d k : ℂ)) := by
      have h1 : reducedA ω' = Uᴴ * reducedA ω.matrix * U := by
        rw [hRedSlice ω', hRedSlice ω.matrix]
        simpa [Matrix.conjTranspose_one] using
          sliceA_conj_local ω.matrix Uᴴ (1 : CMatrix Qubit Qubit) (1 : CMatrix Qubit Qubit)
      rw [h1, hSpec]
      calc Uᴴ * (U * Matrix.diagonal (fun k => (d k : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (fun k => (d k : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k => (d k : ℂ)) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    have hDiagZero : ∀ b : Qubit, ω' (a, b) (a, b) = 0 := by
      have hSum : ∑ b : Qubit, (ω' (a, b) (a, b)).re = 0 := by
        have h1 := congrArg Complex.re (congrFun (congrFun hRed' a) a)
        simp only [reducedA, Matrix.diagonal_apply_eq, Complex.re_sum, hda0, Complex.ofReal_zero,
          Complex.zero_re] at h1
        exact h1
      have hnn : ∀ b : Qubit, 0 ≤ (ω' (a, b) (a, b)).re :=
        fun b => (Complex.nonneg_iff.mp (hω'PSD.diag_nonneg (i := (a, b)))).1
      intro b
      have hre := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hnn b').mp hSum b (Finset.mem_univ b)
      exact Complex.ext hre (Complex.nonneg_iff.mp (hω'PSD.diag_nonneg (i := (a, b)))).2.symm
    have hRowZero : ∀ (b : Qubit) (q : Path), ω' (a, b) q = 0 ∧ ω' q (a, b) = 0 :=
      fun b q => posSemidef_row_zero_of_diag_zero ω' hω'PSD (a, b) (hDiagZero b) q
    let a' : Qubit := if a = 0 then 1 else 0
    have hNeToEq : ∀ x : Qubit, x ≠ a' → x = a := fun x hx => by
      fin_cases a <;> fin_cases x <;> simp_all [a']
    have hSub : sliceSubspaceA ω' ≤ Submodule.span ℂ ({matUnit a' a'} : Set (CMatrix Qubit Qubit)) := by
      rintro Y ⟨O, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨sliceA ω' O a' a', ?_⟩
      ext r c
      simp only [Matrix.smul_apply, smul_eq_mul, matUnit]
      by_cases hr' : r = a'
      · by_cases hc' : c = a'
        · subst hr'; subst hc'; simp [sliceALinear]
        · have hca : c = a := hNeToEq c hc'
          simp only [hc', and_false, ite_false, mul_zero]
          rw [hca]
          change 0 = ∑ b1 : Qubit, ∑ b2 : Qubit, ω' (r, b1) (a, b2) * O b2 b1
          symm
          apply Finset.sum_eq_zero; intro b1 _; apply Finset.sum_eq_zero; intro b2 _
          rw [(hRowZero b2 (r, b1)).2, zero_mul]
      · have hra : r = a := hNeToEq r hr'
        simp only [hr', false_and, ite_false, mul_zero]
        rw [hra]
        change 0 = ∑ b1 : Qubit, ∑ b2 : Qubit, ω' (a, b1) (c, b2) * O b2 b1
        symm
        apply Finset.sum_eq_zero; intro b1 _; apply Finset.sum_eq_zero; intro b2 _
        rw [(hRowZero b1 (c, b2)).1, zero_mul]
    have hLe1 : Module.finrank ℂ (sliceSubspaceA ω') ≤ 1 :=
      le_trans (Submodule.finrank_mono hSub) (le_trans (finrank_span_le_card _) (by simp))
    have hEqRank : Module.finrank ℂ (sliceSubspaceA ω') = Module.finrank ℂ (sliceSubspaceA ω.matrix) :=
      finrank_sliceSubspaceA_conjLocal ω.matrix Uᴴ 1 (by simpa using hU2) (by simpa using hU1)
        (by simp) (by simp)
    omega
  rw [hH.posDef_iff_eigenvalues_pos]
  exact hPosEig

/-- Symmetric `B`-side: `2 ≤ finrank (sliceSubspaceA ω.matrix)` implies `(reducedB ω.matrix).PosDef`. -/
theorem reducedB_posDef_of_finrank_ge_two (ω : Density Path)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA ω.matrix)) :
    (reducedB ω.matrix).PosDef := by
  let ωs : Density Path := ω.reindex (Equiv.prodComm Qubit Qubit)
  have hr' : 2 ≤ Module.finrank ℂ (sliceSubspaceA ωs.matrix) := by
    have hEq : ωs.matrix = swapPathMatrix ω.matrix := rfl
    rw [hEq, finrank_sliceSubspaceA_swap]
    exact hr
  have hA := reducedA_posDef_of_finrank_ge_two ωs hr'
  have hEqB : reducedA ωs.matrix = reducedB ω.matrix := by
    ext b1 b2; simp [reducedA, reducedB, ωs, Density.reindex, Matrix.submatrix_apply]
  rwa [hEqB] at hA

/-- Any `PosDef` matrix is left- and right-cancellable (`A * X = 0 → X = 0`, `X * A = 0 → X = 0`). -/
theorem posDef_invertible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) (hA : A.PosDef) :
    ∃ Ainv : CMatrix ι ι, A * Ainv = 1 ∧ Ainv * A = 1 := by
  let hH := hA.isHermitian
  let U : CMatrix ι ι := hH.eigenvectorUnitary
  let d : ι → ℝ := hH.eigenvalues
  have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hSpec : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hPos : ∀ i, d i ≠ 0 := fun i => (hH.posDef_iff_eigenvalues_pos.mp hA i).ne'
  refine ⟨U * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Uᴴ, ?_, ?_⟩
  · conv_lhs => rw [hSpec]
    have hD : Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hPos i))]
      · simp [hij]
    calc (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (d i : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (d i : ℂ)) *
          Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ))) * Uᴴ := by rw [hU1, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by rw [hD]
      _ = 1 := by rw [Matrix.mul_one, hU2]
  · conv_lhs => rw [hSpec]
    have hD : Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hPos i))]
      · simp [hij]
    calc (U * Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (d i : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ((d i)⁻¹ : ℂ)) *
          Matrix.diagonal (fun i => (d i : ℂ))) * Uᴴ := by rw [hU1, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by rw [hD]
      _ = 1 := by rw [Matrix.mul_one, hU2]

/-- Every `IsBlockMonomial` gate trivially satisfies `IsR3EquatorGate` (with `isM := fun _ => True`). -/
theorem isBlockMonomial_to_isR3EquatorGate {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hBM : IsBlockMonomial g) :
    IsR3EquatorGate g := by
  obtain ⟨π, W, hW, hg⟩ := hBM
  refine ⟨fun _ => True, fun i _ => ⟨π i, W i, hW i, mul_eq_one_comm.mp (hW i), fun a c m' => hg c a m' i⟩,
    fun _ h => (h trivial).elim⟩

/-! #### Section 3B.2: Core Algebraic Kill Lemmas (Nilpotent Rank-2 & Single-Pair Rigidity) -/

/-- Every `2×2` complex nilpotent matrix `M` (`M * M = 0`) has rank `≤ 1`: `∃ u w, M = vecMulVec u w`. -/
theorem nilpotent_2x2_rank_le_one (M : CMatrix Qubit Qubit) (hSq : M * M = 0) :
    ∃ u w : Qubit → ℂ, ∀ a b : Qubit, M a b = u a * w b := by
  have h00 := congrFun (congrFun hSq 0) 0
  have h01 := congrFun (congrFun hSq 0) 1
  have h10 := congrFun (congrFun hSq 1) 0
  have h11 := congrFun (congrFun hSq 1) 1
  simp only [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  have hDet : M 0 0 * M 1 1 = M 0 1 * M 1 0 := by
    by_cases h01z : M 0 1 = 0
    · rw [h01z, zero_mul] at h00 ⊢
      have h0 : M 0 0 = 0 := by simpa [add_zero] using h00
      rw [h0, zero_mul]
    · have hTr : M 0 0 + M 1 1 = 0 := by
        have h : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination h01
        exact (mul_eq_zero.mp h).resolve_left h01z
      linear_combination M 0 0 * hTr - h00
  by_cases h00z : M 0 0 = 0
  · rw [h00z, zero_mul] at hDet
    rcases mul_eq_zero.mp hDet.symm with h01z | h10z
    · have h11z : M 1 1 = 0 := by
        have : M 1 1 * M 1 1 = 0 := by linear_combination h11 - M 1 0 * h01z
        exact mul_self_eq_zero.mp this
      refine ⟨fun a => if a = 0 then 0 else 1, fun b => if b = 0 then M 1 0 else 0, ?_⟩
      intro a b; fin_cases a <;> fin_cases b <;> simp [h00z, h01z, h11z]
    · have h11z : M 1 1 = 0 := by
        have : M 1 1 * M 1 1 = 0 := by linear_combination h11 - h10z * M 0 1
        exact mul_self_eq_zero.mp this
      refine ⟨fun a => if a = 0 then 1 else 0, fun b => if b = 0 then 0 else M 0 1, ?_⟩
      intro a b; fin_cases a <;> fin_cases b <;> simp [h00z, h10z, h11z]
  · refine ⟨fun a => if a = 0 then M 0 0 else M 1 0, fun b => if b = 0 then 1 else M 0 1 * (M 0 0)⁻¹, ?_⟩
    intro a b; fin_cases a <;> fin_cases b
    · simp
    · change M 0 1 = M 0 0 * (M 0 1 * (M 0 0)⁻¹)
      rw [← mul_assoc, mul_comm (M 0 0), mul_assoc, mul_inv_cancel₀ h00z, mul_one]
    · simp
    · change M 1 1 = M 1 0 * (M 0 1 * (M 0 0)⁻¹)
      apply mul_left_cancel₀ h00z
      calc M 0 0 * M 1 1 = M 0 1 * M 1 0 := hDet
        _ = M 1 0 * M 0 1 * (M 0 0 * (M 0 0)⁻¹) := by rw [mul_inv_cancel₀ h00z, mul_one]; ring
        _ = M 0 0 * (M 1 0 * (M 0 1 * (M 0 0)⁻¹)) := by ring

/-- **4-Line Rank-2 Nilpotent Kill:** For any unitary `U` on `Path`, any positive-definite `ωB` on `Qubit`,
any `2×4` isometry `A0` (`A0 * A0ᴴ = 1`), and any `2×2` matrix `M`, we NEVER have
`Uᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * U = A0ᴴ * M * A0`! -/
theorem nilpotent_rank2_ne_compressed_2x2 (U : CMatrix Path Path) (_hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (ωB : CMatrix Qubit Qubit) (hωB : ωB.PosDef)
    (A0 : Matrix Qubit Path ℂ) (hA0 : A0 * A0ᴴ = 1) (M : CMatrix Qubit Qubit) :
    Uᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * U ≠ A0ᴴ * M * A0 := by
  intro hEq
  let X : CMatrix Path Path := Uᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * U
  have hXsq : X * X = 0 := by
    have hEsq : matUnit (0 : Qubit) 1 * matUnit (0 : Qubit) 1 = 0 := by
      ext a b; simp [Matrix.mul_apply, matUnit, Fin.sum_univ_two]
    calc X * X
        = Uᴴ * ((matUnit (0 : Qubit) 1 ⊗ₖ ωB) * (U * Uᴴ) * (matUnit (0 : Qubit) 1 ⊗ₖ ωB)) * U := by
            simp only [X, Matrix.mul_assoc]
      _ = Uᴴ * ((matUnit (0 : Qubit) 1 * matUnit (0 : Qubit) 1) ⊗ₖ (ωB * ωB)) * U := by
            rw [hU2, Matrix.mul_one, ← Matrix.mul_kronecker_mul]
      _ = 0 := by rw [hEsq]; ext p q; simp
  have hMsq : M * M = 0 := by
    have h1 : (A0ᴴ * M * A0) * (A0ᴴ * M * A0) = 0 := by rwa [← hEq]
    calc M * M
        = (A0 * A0ᴴ) * M * (A0 * A0ᴴ) * M * (A0 * A0ᴴ) := by
            rw [hA0, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      _ = A0 * ((A0ᴴ * M * A0) * (A0ᴴ * M * A0)) * A0ᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨u, w, hM⟩ := nilpotent_2x2_rank_le_one M hMsq
  have hRank1 : ∃ u' w' : Qubit → ℂ, ∀ b1 b2 : Qubit, ωB b1 b2 = u' b1 * w' b2 := by
    have hConj : matUnit (0 : Qubit) 1 ⊗ₖ ωB = U * (A0ᴴ * M * A0) * Uᴴ := by
      calc matUnit (0 : Qubit) 1 ⊗ₖ ωB
          = (U * Uᴴ) * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * (U * Uᴴ) := by
              rw [hU2, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (A0ᴴ * M * A0) * Uᴴ := by rw [hEq]
    let uVec : Path → ℂ := fun p => ∑ a : Qubit, (U * A0ᴴ) p a * u a
    let wVec : Path → ℂ := fun q => ∑ b : Qubit, w b * (A0 * Uᴴ) b q
    refine ⟨fun b1 => uVec (0, b1), fun b2 => wVec (1, b2), fun b1 b2 => ?_⟩
    have hEnt := congrFun (congrFun hConj (0, b1)) (1, b2)
    simp [Matrix.kroneckerMap_apply, matUnit] at hEnt
    rw [hEnt]
    have hAssoc : U * (A0ᴴ * M * A0) * Uᴴ = (U * A0ᴴ) * M * (A0 * Uᴴ) := by simp only [Matrix.mul_assoc]
    rw [hAssoc]
    simp only [Matrix.mul_apply, hM, uVec, wVec, Fin.sum_univ_two]
    ring
  obtain ⟨u', w', hωB_r1⟩ := hRank1
  obtain ⟨ωBinv, hInv, _⟩ := posDef_invertible ωB hωB
  have hDet0 : ωB 0 0 * ωB 1 1 - ωB 0 1 * ωB 1 0 = 0 := by rw [hωB_r1, hωB_r1, hωB_r1, hωB_r1]; ring
  have h00 := congrFun (congrFun hInv 0) 0
  have h01 := congrFun (congrFun hInv 0) 1
  have h10 := congrFun (congrFun hInv 1) 0
  have h11 := congrFun (congrFun hInv 1) 1
  simp only [Matrix.mul_apply, Matrix.one_apply, ite_true, qubit_zero_ne_one, qubit_one_ne_zero,
    ite_false, Fin.sum_univ_two] at h00 h01 h10 h11
  have hContra : (1 : ℂ) = 0 := by
    calc (1 : ℂ)
        = (ωB 0 0 * ωBinv 0 0 + ωB 0 1 * ωBinv 1 0) * (ωB 1 0 * ωBinv 0 1 + ωB 1 1 * ωBinv 1 1) -
          (ωB 0 0 * ωBinv 0 1 + ωB 0 1 * ωBinv 1 1) * (ωB 1 0 * ωBinv 0 0 + ωB 1 1 * ωBinv 1 0) := by
            rw [h00, h11, h01, h10]; ring
      _ = (ωB 0 0 * ωB 1 1 - ωB 0 1 * ωB 1 0) * (ωBinv 0 0 * ωBinv 1 1 - ωBinv 0 1 * ωBinv 1 0) := by ring
      _ = 0 := by rw [hDet0, zero_mul]
  norm_num at hContra

/-- **12-Line Single-Pair Equal-Blocks Rigidity (`r3_equator_single_pair_eq_blocks`):**
In `r = 3` Equatorial (`ω_{00} = ω_{11} = (1/2) ωB`, `ωB.PosDef`), whenever `W` maps two distinct
inputs `i ≠ j` as singletons onto `{m, m'}` (`U_i, U_j` unitary on `Path`) and a Type-A `g` pairs
`{m, m'}` into `{k0, k1}` (`α*δ + β*γ = 0`) such that `g * W` and `(g * W)ᴴ` obey `mat = 0` on
`E_{i, j}` and `E_{k0, k1}` respectively:
1. `∃ R00 : CMatrix Qubit Qubit`, unitary, `R00 * ωB = ωB * R00 ∧ U_j = ((1 : CMatrix Qubit Qubit) ⊗ₖ R00) * U_i`;
2. `U_i * ω * U_iᴴ` has equal `A`-diagonal blocks (`∀ b1 b2, (U_i * ω * U_iᴴ) (0, b1) (0, b2) = (U_i * ω * U_iᴴ) (1, b1) (1, b2)`). -/
theorem r3_equator_single_pair_eq_blocks {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (hωEqA : ∀ b1 b2 : Qubit, ω (0, b1) (0, b2) = ω (1, b1) (1, b2))
    (hωB_pd : (reducedB ω).PosDef)
    (W : CMatrix (Whole M) (Whole M)) (g : CMatrix (Qubit × M) (Qubit × M))
    (i j m m' k0 k1 : M) (hij : i ≠ j) (_hmm' : m ≠ m') (hk01 : k0 ≠ k1)
    (Ui Uj : CMatrix Path Path)
    (hUi1 : Uiᴴ * Ui = 1) (hUi2 : Ui * Uiᴴ = 1)
    (hUj1 : Ujᴴ * Uj = 1) (hUj2 : Uj * Ujᴴ = 1)
    (hWi : ∀ q p m1, W (q, m1) (p, i) = if m1 = m then Ui q p else 0)
    (hWj : ∀ q p m1, W (q, m1) (p, j) = if m1 = m' then Uj q p else 0)
    (hW_col_m : ∀ q p i1, i1 ≠ i → W (q, m) (p, i1) = 0)
    (hW_col_m' : ∀ q p i1, i1 ≠ j → W (q, m') (p, i1) = 0)
    (s : Qubit) (α β γ δ : ℂ)
    (hα : star α * α = 1) (hβ : star β * β = 1) (hγ : star γ * γ = 1) (hδ : star δ * δ = 1)
    (hCZ : α * δ + β * γ = 0)
    (hg_m0 : ∀ c m1, g (c, m1) (0, m) = if c = s ∧ m1 = k0 then α else 0)
    (hg_m1 : ∀ c m1, g (c, m1) (1, m) = if c = s ∧ m1 = k1 then β else 0)
    (hg_m'0 : ∀ c m1, g (c, m1) (0, m') = if c ≠ s ∧ m1 = k0 then γ else 0)
    (hg_m'1 : ∀ c m1, g (c, m1) (1, m') = if c ≠ s ∧ m1 = k1 then δ else 0)
    (hg_row_k0 : ∀ c a m1, m1 ≠ m → m1 ≠ m' → g (c, k0) (a, m1) = 0)
    (hg_row_k1 : ∀ c a m1, m1 ≠ m → m1 ≠ m' → g (c, k1) (a, m1) = 0)
    (hMatFwd : partialTraceRight ((localLiftA g * W) * (ω ⊗ₖ matUnit i j) * (localLiftA g * W)ᴴ) = 0)
    (hMatAdj : partialTraceRight ((localLiftA g * W)ᴴ * (ω ⊗ₖ matUnit k0 k1) * (localLiftA g * W)) = 0) :
    (∃ R00 : CMatrix Qubit Qubit,
      R00ᴴ * R00 = 1 ∧ R00 * R00ᴴ = 1 ∧ R00 * reducedB ω = reducedB ω * R00 ∧
      Uj = ((1 : CMatrix Qubit Qubit) ⊗ₖ R00) * Ui) ∧
    (∀ b1 b2 : Qubit, (Ui * ω * Uiᴴ) (0, b1) (0, b2) = (Ui * ω * Uiᴴ) (1, b1) (1, b2)) := by
  let ωB : CMatrix Qubit Qubit := reducedB ω
  have hω_half : ∀ (a b1 b2 : Qubit), ω (a, b1) (a, b2) = (1 / 2 : ℂ) * ωB b1 b2 := by
    intro a b1 b2
    simp only [ωB, reducedB, Fin.sum_univ_two]
    fin_cases a
    · change ω (0, b1) (0, b2) = (1 / 2 : ℂ) * (ω (0, b1) (0, b2) + ω (1, b1) (1, b2))
      rw [hωEqA b1 b2]; ring
    · change ω (1, b1) (1, b2) = (1 / 2 : ℂ) * (ω (0, b1) (0, b2) + ω (1, b1) (1, b2))
      rw [hωEqA b1 b2]; ring
  have hα_ne : α ≠ 0 := by intro h0; simp [h0] at hα
  have hβ_ne : β ≠ 0 := by intro h0; simp [h0] at hβ
  have hγ_ne : γ ≠ 0 := by intro h0; simp [h0] at hγ
  have hδ_ne : δ ≠ 0 := by intro h0; simp [h0] at hδ
  have hRel1 : star γ * δ = - (star α * β) := by
    have h1 := congrArg (fun z => star α * star γ * z) hCZ
    simp only [mul_zero] at h1
    linear_combination h1 - star α * β * hγ - star γ * δ * hα
  have hRel2 : β * star δ = - (α * star γ) := by
    have h1 := congrArg (fun z => star γ * star δ * z) hCZ
    simp only [mul_zero] at h1
    linear_combination h1 - α * star γ * hδ - β * star δ * hγ
  have hGW_i : ∀ (c b : Qubit) (m1 : M) (p : Path),
      (localLiftA g * W) ((c, b), m1) (p, i) =
        if c = s ∧ m1 = k0 then α * Ui (0, b) p
        else if c = s ∧ m1 = k1 then β * Ui (1, b) p else 0 := by
    intro c b m1 p
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
      · simp only [Fin.sum_univ_two, Fin.isValue, localLiftA_apply, hWi, ite_true, one_mul, hg_m0, hg_m1]
        by_cases h0 : c = s ∧ m1 = k0
        · simp [h0, hk01]
        · by_cases h1 : c = s ∧ m1 = k1 <;> simp [h0, h1, hk01.symm]
      · intro b' _ hb'; apply Finset.sum_eq_zero; intro a' _; simp [localLiftA_apply, Ne.symm hb']
      · intro h; exact (h (Finset.mem_univ b)).elim
    · intro m2 _ hm2; apply Finset.sum_eq_zero; intro q _; simp [hWi, hm2]
    · intro h; exact (h (Finset.mem_univ m)).elim
  have hGW_j : ∀ (c b : Qubit) (m1 : M) (p : Path),
      (localLiftA g * W) ((c, b), m1) (p, j) =
        if c ≠ s ∧ m1 = k0 then γ * Uj (0, b) p
        else if c ≠ s ∧ m1 = k1 then δ * Uj (1, b) p else 0 := by
    intro c b m1 p
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m']
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
      · simp only [Fin.sum_univ_two, Fin.isValue, localLiftA_apply, hWj, ite_true, one_mul, hg_m'0, hg_m'1]
        by_cases h0 : c ≠ s ∧ m1 = k0
        · simp [h0, hk01]
        · by_cases h1 : c ≠ s ∧ m1 = k1 <;> simp [h0, h1, hk01.symm]
      · intro b' _ hb'; apply Finset.sum_eq_zero; intro a' _; simp [localLiftA_apply, Ne.symm hb']
      · intro h; exact (h (Finset.mem_univ b)).elim
    · intro m2 _ hm2; apply Finset.sum_eq_zero; intro q _; simp [hWj, hm2]
    · intro h; exact (h (Finset.mem_univ m')).elim
  have hGW_row_k : ∀ (k : M), (k = k0 ∨ k = k1) → ∀ (c b : Qubit) (p : Path) (i1 : M),
      i1 ≠ i → i1 ≠ j → (localLiftA g * W) ((c, b), k) (p, i1) = 0 := by
    intro k hk c b p i1 hi1 hj1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_eq_zero; intro m1 _
    apply Finset.sum_eq_zero; intro ⟨a1, b1⟩ _
    by_cases h1 : m1 = m
    · subst h1; rw [hW_col_m _ _ i1 hi1, mul_zero]
    · by_cases h2 : m1 = m'
      · subst h2; rw [hW_col_m' _ _ i1 hj1, mul_zero]
      · rcases hk with rfl | rfl
        · simp [localLiftA_apply, hg_row_k0 c a1 m1 h1 h2]
        · simp [localLiftA_apply, hg_row_k1 c a1 m1 h1 h2]
  have hAdjEq : Uiᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * Ui = Ujᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * Uj := by
    have hEntry : ∀ p1 p2 : Path,
        (star α * β * (1 / 2 : ℂ)) * (Uiᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * Ui) p1 p2 +
        (star γ * δ * (1 / 2 : ℂ)) * (Ujᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * Uj) p1 p2 = 0 := by
      intro p1 p2
      have h0 := congrFun (congrFun hMatAdj p1) p2
      simp only [partialTraceRight, Matrix.zero_apply] at h0
      rw [← h0]
      have hEvalM : ∀ (m1 : M),
          ((localLiftA g * W)ᴴ * (ω ⊗ₖ matUnit k0 k1) * (localLiftA g * W)) (p1, m1) (p2, m1) =
          ∑ q1 : Path, ∑ q2 : Path,
            star ((localLiftA g * W) (q1, k0) (p1, m1)) * ω q1 q2 * (localLiftA g * W) (q2, k1) (p2, m1) := by
        intro m1
        set GW : CMatrix (Whole M) (Whole M) := localLiftA g * W
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit]
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k1]
        · have hSumK0 : ∀ q2 : Path,
              (∑ x : Whole M, star (GW x (p1, m1)) *
                (ω x.1 q2 * if x.2 = k0 ∧ k1 = k1 then 1 else 0)) *
                GW (q2, k1) (p2, m1) =
              ∑ q1 : Path, star (GW (q1, k0) (p1, m1)) * ω q1 q2 *
                GW (q2, k1) (p2, m1) := by
            intro q2
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k0]
            · rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun q1 _ => by simp [mul_assoc]
            · intro x _ hx; apply Finset.sum_eq_zero; intro q1 _; simp [hx]
            · intro h; exact (h (Finset.mem_univ k0)).elim
          trans (∑ q2 : Path, ∑ q1 : Path,
              star (GW (q1, k0) (p1, m1)) * ω q1 q2 * GW (q2, k1) (p2, m1))
          · exact Finset.sum_congr rfl fun q2 _ => hSumK0 q2
          · exact Finset.sum_comm
        · intro x _ hx
          apply Finset.sum_eq_zero; intro q2 _
          have hZ : (∑ y : Whole M, star (GW y (p1, m1)) *
              (ω y.1 q2 * if y.2 = k0 ∧ x = k1 then 1 else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro y _; simp [hx]
          rw [hZ, zero_mul]
        · intro h; exact (h (Finset.mem_univ k1)).elim
      simp_rw [hEvalM]
      have hSplit : (∑ m1 : M, ∑ q1 : Path, ∑ q2 : Path,
            star ((localLiftA g * W) (q1, k0) (p1, m1)) * ω q1 q2 * (localLiftA g * W) (q2, k1) (p2, m1)) =
          (∑ q1 : Path, ∑ q2 : Path,
            star ((localLiftA g * W) (q1, k0) (p1, i)) * ω q1 q2 * (localLiftA g * W) (q2, k1) (p2, i)) +
          (∑ q1 : Path, ∑ q2 : Path,
            star ((localLiftA g * W) (q1, k0) (p1, j)) * ω q1 q2 * (localLiftA g * W) (q2, k1) (p2, j)) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
        have hRest : (∑ m1 ∈ (Finset.univ.erase j).erase i, ∑ q1 : Path, ∑ q2 : Path,
            star ((localLiftA g * W) (q1, k0) (p1, m1)) * ω q1 q2 * (localLiftA g * W) (q2, k1) (p2, m1)) = 0 := by
          apply Finset.sum_eq_zero; intro m1 hm1
          have hi1 : m1 ≠ i := (Finset.mem_erase.mp hm1).1
          have hj1 : m1 ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hm1).2).1
          apply Finset.sum_eq_zero; intro ⟨c1, b1⟩ _; apply Finset.sum_eq_zero; intro ⟨c2, b2⟩ _
          rw [hGW_row_k k0 (Or.inl rfl) c1 b1 p1 m1 hi1 hj1, star_zero, zero_mul, zero_mul]
        rw [hRest, zero_add]
      rw [hSplit]
      have hTermI : (∑ q1 : Path, ∑ q2 : Path,
            star ((localLiftA g * W) (q1, k0) (p1, i)) * ω q1 q2 * (localLiftA g * W) (q2, k1) (p2, i)) =
          (star α * β * (1 / 2 : ℂ)) * (Uiᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * Ui) p1 p2 := by
        simp only [Fintype.sum_prod_type, hGW_i, hk01, hk01.symm, and_false, and_true, ite_false]
        rw [Finset.sum_eq_single s]
        · simp only [ite_true]
          have hInn : ∀ b1 : Qubit, (∑ c2 : Qubit, ∑ b2 : Qubit,
              star (α * Ui (0, b1) p1) * ω (s, b1) (c2, b2) * (if c2 = s then β * Ui (1, b2) p2 else 0)) =
              ∑ b2 : Qubit, star (α * Ui (0, b1) p1) * ((1 / 2 : ℂ) * ωB b1 b2) * (β * Ui (1, b2) p2) := by
            intro b1
            rw [Finset.sum_eq_single s]
            · refine Finset.sum_congr rfl fun b2 _ => by simp only [ite_true, hω_half s b1 b2]
            · intro c2 _ hc2; apply Finset.sum_eq_zero; intro b2 _; simp [hc2]
            · intro h; exact (h (Finset.mem_univ s)).elim
          simp_rw [hInn]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit,
            Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, qubit_zero_ne_one, qubit_one_ne_zero,
            ite_true, ite_false, false_and, true_and, one_mul, zero_mul,
            mul_zero, add_zero, zero_add, star_mul]
          ring
        · intro c1 _ hc1; apply Finset.sum_eq_zero; intro b1 _; simp [hc1]
        · intro h; exact (h (Finset.mem_univ s)).elim
      have hTermJ : (∑ q1 : Path, ∑ q2 : Path,
            star ((localLiftA g * W) (q1, k0) (p1, j)) * ω q1 q2 * (localLiftA g * W) (q2, k1) (p2, j)) =
          (star γ * δ * (1 / 2 : ℂ)) * (Ujᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * Uj) p1 p2 := by
        let s' : Qubit := if s = 0 then 1 else 0
        have hs'_ne : s' ≠ s := by fin_cases s <;> decide
        have hEqS' : ∀ c : Qubit, c ≠ s ↔ c = s' := fun c => by fin_cases s <;> fin_cases c <;> simp [s']
        simp only [Fintype.sum_prod_type, hGW_j, hk01, hk01.symm, and_false, and_true, ite_false]
        rw [Finset.sum_eq_single s']
        · have hInn : ∀ b1 : Qubit, (∑ c2 : Qubit, ∑ b2 : Qubit,
              star (if s' ≠ s then γ * Uj (0, b1) p1 else 0) * ω (s', b1) (c2, b2) *
                (if c2 ≠ s then δ * Uj (1, b2) p2 else 0)) =
              ∑ b2 : Qubit, star (γ * Uj (0, b1) p1) * ((1 / 2 : ℂ) * ωB b1 b2) * (δ * Uj (1, b2) p2) := by
            intro b1
            rw [Finset.sum_eq_single s']
            · refine Finset.sum_congr rfl fun b2 _ => by rw [if_pos hs'_ne, if_pos hs'_ne, hω_half s' b1 b2]
            · intro c2 _ hc2; apply Finset.sum_eq_zero; intro b2 _
              have hc2s : ¬ (c2 ≠ s) := fun h => hc2 ((hEqS' c2).mp h)
              simp [hc2s]
            · intro h; exact (h (Finset.mem_univ s')).elim
          simp_rw [hInn]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit,
            Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, qubit_zero_ne_one, qubit_one_ne_zero,
            ite_true, ite_false, false_and, true_and, one_mul, zero_mul,
            mul_zero, add_zero, zero_add, star_mul]
          ring
        · intro c1 _ hc1; apply Finset.sum_eq_zero; intro b1 _
          have hc1s : ¬ (c1 ≠ s) := fun h => hc1 ((hEqS' c1).mp h)
          simp [hc1s]
        · intro h; exact (h (Finset.mem_univ s')).elim
      rw [hTermI, hTermJ]
    ext p1 p2
    have h1 := hEntry p1 p2
    rw [hRel1] at h1
    have hFac : (star α * β * (1 / 2 : ℂ)) *
        ((Uiᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * Ui) p1 p2 -
         (Ujᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * Uj) p1 p2) = 0 := by linear_combination h1
    have hc_ne : star α * β * (1 / 2 : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simp [hα_ne]) hβ_ne) (by norm_num)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left hc_ne)
  let R : CMatrix Path Path := Uj * Uiᴴ
  have hR1 : Rᴴ * R = 1 := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ujᴴ Uj, hUj1, Matrix.one_mul, hUi2]
  have hR2 : R * Rᴴ = 1 := mul_eq_one_comm.mp hR1
  have hComm01 : R * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) = (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * R := by
    have h1 := congrArg (fun X => Uj * X * Uiᴴ) hAdjEq
    dsimp only at h1
    have hL : Uj * (Uiᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * Ui) * Uiᴴ =
        R * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) := by
      simp only [R, Matrix.mul_assoc]; rw [hUi2, Matrix.mul_one]
    have hR0 : Uj * (Ujᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * Uj) * Uiᴴ =
        (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * R := by
      calc Uj * (Ujᴴ * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * Uj) * Uiᴴ
          = (Uj * Ujᴴ) * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * (Uj * Uiᴴ) := by simp only [Matrix.mul_assoc]
        _ = (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * R := by rw [hUj2, Matrix.one_mul]
    rw [hL, hR0] at h1; exact h1
  have hComm00 : R * (matUnit (0 : Qubit) 0 ⊗ₖ ωB) = (matUnit (0 : Qubit) 0 ⊗ₖ ωB) * R := by
    let P0 : CMatrix Path Path := matUnit (0 : Qubit) 0 ⊗ₖ ωB
    have hP0_psd : P0.PosSemidef := by
      have hE0 : (matUnit (0 : Qubit) 0).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by rw [Matrix.IsHermitian]; ext a b; fin_cases a <;> fin_cases b <;> simp [matUnit],
          fun x => ?_⟩
        have hEq : star x ⬝ᵥ (matUnit (0 : Qubit) 0).mulVec x = star (x 0) * x 0 := by
          simp [dotProduct, Matrix.mulVec, matUnit, Fin.sum_univ_two]
        rw [hEq, mul_comm, complex_mul_star_eq_normSq]
        exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
      exact hE0.kronecker hωB_pd.posSemidef
    have hSqEq : (R * P0 * Rᴴ) * (R * P0 * Rᴴ) = P0 * P0 := by
      have hP0sq : P0 * P0 = (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * (matUnit (0 : Qubit) 1 ⊗ₖ ωB)ᴴ := by
        rw [Matrix.conjTranspose_kronecker, hωB_pd.isHermitian.eq, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul]
        congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, matUnit]
      have hConj01 : R * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * Rᴴ = matUnit (0 : Qubit) 1 ⊗ₖ ωB := by
        rw [hComm01, Matrix.mul_assoc, hR2, Matrix.mul_one]
      calc (R * P0 * Rᴴ) * (R * P0 * Rᴴ)
          = R * (P0 * (Rᴴ * R) * P0) * Rᴴ := by simp only [Matrix.mul_assoc]
        _ = R * (P0 * P0) * Rᴴ := by rw [hR1, Matrix.mul_one]
        _ = (R * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * Rᴴ) * (R * (matUnit (0 : Qubit) 1 ⊗ₖ ωB) * Rᴴ)ᴴ := by
            rw [hP0sq]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Rᴴ R, hR1, Matrix.one_mul]
        _ = P0 * P0 := by rw [hConj01, hP0sq]
    have hEq := posSemidef_eq_of_sq_eq (R * P0 * Rᴴ) P0 (hP0_psd.mul_mul_conjTranspose_same R) hP0_psd hSqEq
    calc R * P0 = (R * P0 * Rᴴ) * R := by simp only [Matrix.mul_assoc, hR1, Matrix.mul_one]
      _ = P0 * R := by rw [hEq]
  obtain ⟨ωBinv, hωInvR, hωInvL⟩ := posDef_invertible ωB hωB_pd
  let R00 : CMatrix Qubit Qubit := fun b1 b2 => R (0, b1) (0, b2)
  let R01 : CMatrix Qubit Qubit := fun b1 b2 => R (0, b1) (1, b2)
  let R10 : CMatrix Qubit Qubit := fun b1 b2 => R (1, b1) (0, b2)
  let R11 : CMatrix Qubit Qubit := fun b1 b2 => R (1, b1) (1, b2)
  have hBlock00 : R00 * ωB = ωB * R00 ∧ ωB * R01 = 0 ∧ R10 * ωB = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · ext b1 b2
      have h := congrFun (congrFun hComm00 (0, b1)) (0, b2)
      simpa [R00, Matrix.mul_apply, Matrix.kroneckerMap_apply, matUnit, Fintype.sum_prod_type, Fin.sum_univ_two] using h
    · ext b1 b2
      have h := congrFun (congrFun hComm00 (0, b1)) (1, b2)
      simpa [R01, Matrix.mul_apply, Matrix.kroneckerMap_apply, matUnit, Fintype.sum_prod_type, Fin.sum_univ_two] using h.symm
    · ext b1 b2
      have h := congrFun (congrFun hComm00 (1, b1)) (0, b2)
      simpa [R10, Matrix.mul_apply, Matrix.kroneckerMap_apply, matUnit, Fintype.sum_prod_type, Fin.sum_univ_two] using h
  have hR01_zero : R01 = 0 := by
    calc R01 = (ωBinv * ωB) * R01 := by rw [hωInvL, Matrix.one_mul]
      _ = ωBinv * (ωB * R01) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hBlock00.2.1, Matrix.mul_zero]
  have hR10_zero : R10 = 0 := by
    calc R10 = R10 * (ωB * ωBinv) := by rw [hωInvR, Matrix.mul_one]
      _ = (R10 * ωB) * ωBinv := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hBlock00.2.2, Matrix.zero_mul]
  have hR00_eq_R11 : R00 = R11 := by
    have h01_eq : R00 * ωB = ωB * R11 := by
      ext b1 b2
      have h := congrFun (congrFun hComm01 (0, b1)) (1, b2)
      simpa [R00, R11, Matrix.mul_apply, Matrix.kroneckerMap_apply, matUnit, Fintype.sum_prod_type, Fin.sum_univ_two] using h
    calc R00 = (ωBinv * ωB) * R00 := by rw [hωInvL, Matrix.one_mul]
      _ = ωBinv * (R00 * ωB) := by rw [Matrix.mul_assoc, hBlock00.1]
      _ = ωBinv * (ωB * R11) := by rw [h01_eq]
      _ = (ωBinv * ωB) * R11 := by rw [← Matrix.mul_assoc]
      _ = R11 := by rw [hωInvL, Matrix.one_mul]
  have hR_eq : R = (1 : CMatrix Qubit Qubit) ⊗ₖ R00 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases a2
    · simp [R00]
    · have := congrFun (congrFun hR01_zero b1) b2; simpa [R01] using this
    · have := congrFun (congrFun hR10_zero b1) b2; simpa [R10] using this
    · have := congrFun (congrFun hR00_eq_R11 b1) b2; simpa [R00, R11] using this.symm
  have hR00_unit : R00ᴴ * R00 = 1 := by
    have h1 : ((1 : CMatrix Qubit Qubit) ⊗ₖ R00)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ R00) = 1 := by
      rwa [← hR_eq]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at h1
    ext b1 b2
    have he := congrFun (congrFun h1 (0, b1)) (0, b2)
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff] using he
  have hUj_eq : Uj = ((1 : CMatrix Qubit Qubit) ⊗ₖ R00) * Ui := by
    rw [← hR_eq]; simp only [R, Matrix.mul_assoc, hUi1, Matrix.mul_one]
  refine ⟨⟨R00, hR00_unit, mul_eq_one_comm.mp hR00_unit, hBlock00.1, hUj_eq⟩, ?_⟩
  let s' : Qubit := if s = 0 then 1 else 0
  have hs'_ne : s' ≠ s := by fin_cases s <;> decide
  have hEqB : ∀ b1 b2 : Qubit,
      ((Ui * ω * Uiᴴ) (0, b1) (0, b2) - (Ui * ω * Uiᴴ) (1, b1) (1, b2)) = 0 := by
    have hMulR0 : ∀ b1 b2 : Qubit,
        (∑ b3 : Qubit, ((Ui * ω * Uiᴴ) (0, b1) (0, b3) - (Ui * ω * Uiᴴ) (1, b1) (1, b3)) * star (R00 b2 b3)) = 0 := by
      intro b1 b2
      have h0 := congrFun (congrFun hMatFwd (s, b1)) (s', b2)
      simp only [partialTraceRight, Matrix.zero_apply] at h0
      have hTermM : ∀ m1 : M,
          ((localLiftA g * W) * (ω ⊗ₖ matUnit i j) * (localLiftA g * W)ᴴ) ((s, b1), m1) ((s', b2), m1) =
          ∑ p1 : Path, ∑ p2 : Path,
            (localLiftA g * W) ((s, b1), m1) (p1, i) * ω p1 p2 *
            star ((localLiftA g * W) ((s', b2), m1) (p2, j)) := by
        intro m1
        set GW : CMatrix (Whole M) (Whole M) := localLiftA g * W
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit]
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j]
        · have hSumI : ∀ p2 : Path,
              (∑ x : Whole M, GW ((s, b1), m1) x *
                (ω x.1 p2 * if x.2 = i ∧ j = j then 1 else 0)) *
                star (GW ((s', b2), m1) (p2, j)) =
              ∑ p1 : Path, GW ((s, b1), m1) (p1, i) * ω p1 p2 *
                star (GW ((s', b2), m1) (p2, j)) := by
            intro p2
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
            · rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p1 _ => by simp [mul_assoc]
            · intro x _ hx; apply Finset.sum_eq_zero; intro p1 _; simp [hx]
            · intro h; exact (h (Finset.mem_univ i)).elim
          trans (∑ p2 : Path, ∑ p1 : Path,
              GW ((s, b1), m1) (p1, i) * ω p1 p2 * star (GW ((s', b2), m1) (p2, j)))
          · exact Finset.sum_congr rfl fun p2 _ => hSumI p2
          · exact Finset.sum_comm
        · intro x _ hx
          apply Finset.sum_eq_zero; intro p2 _
          have hZ : (∑ y : Whole M, GW ((s, b1), m1) y *
              (ω y.1 p2 * if y.2 = i ∧ x = j then 1 else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro y _; simp [hx]
          rw [hZ, zero_mul]
        · intro h; exact (h (Finset.mem_univ j)).elim
      simp_rw [hTermM, hGW_i, hGW_j] at h0
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k1)] at h0
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hk01, Finset.mem_univ k0⟩)] at h0
      have hRest0 : (∑ m1 ∈ (Finset.univ.erase k1).erase k0, ∑ p1 : Path, ∑ p2 : Path,
          (if True ∧ m1 = k0 then α * Ui (0, b1) p1 else if True ∧ m1 = k1 then β * Ui (1, b1) p1 else 0) *
          ω p1 p2 * star (if s' ≠ s ∧ m1 = k0 then γ * Uj (0, b2) p2
            else if s' ≠ s ∧ m1 = k1 then δ * Uj (1, b2) p2 else 0)) = 0 := by
        apply Finset.sum_eq_zero; intro m1 hm1
        have h1 : m1 ≠ k0 := (Finset.mem_erase.mp hm1).1
        have h2 : m1 ≠ k1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm1).2).1
        simp [h1, h2]
      rw [hRest0, zero_add] at h0
      simp only [and_true, and_false, hk01, hk01.symm, ite_true, ite_false,
        if_pos hs'_ne, star_mul] at h0
      have hUj_app : ∀ (a b : Qubit) (p : Path), Uj (a, b) p = ∑ b3 : Qubit, R00 b b3 * Ui (a, b3) p := by
        intro a b p; rw [hUj_eq, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp [Matrix.kroneckerMap_apply]
        · intro a' _ ha'; apply Finset.sum_eq_zero; intro b3 _; simp [Matrix.kroneckerMap_apply, Ne.symm ha']
        · intro h; exact (h (Finset.mem_univ a)).elim
      have hS0 : (∑ p1 : Path, ∑ p2 : Path, α * Ui (0, b1) p1 * ω p1 p2 * (star (Uj (0, b2) p2) * star γ)) =
          (α * star γ) * ∑ b3 : Qubit, (Ui * ω * Uiᴴ) (0, b1) (0, b3) * star (R00 b2 b3) := by
        symm
        have hExp : ∀ b3 : Qubit, (Ui * ω * Uiᴴ) (0, b1) (0, b3) =
            ∑ p1 : Path, ∑ p2 : Path, Ui (0, b1) p1 * ω p1 p2 * star (Ui (0, b3) p2) := by
          intro b3; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        simp_rw [hExp, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p2 _ => ?_
        rw [hUj_app, star_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b3 _ => by rw [star_mul]; ring
      have hS1 : (∑ p1 : Path, ∑ p2 : Path, β * Ui (1, b1) p1 * ω p1 p2 * (star (Uj (1, b2) p2) * star δ)) =
          (β * star δ) * ∑ b3 : Qubit, (Ui * ω * Uiᴴ) (1, b1) (1, b3) * star (R00 b2 b3) := by
        symm
        have hExp : ∀ b3 : Qubit, (Ui * ω * Uiᴴ) (1, b1) (1, b3) =
            ∑ p1 : Path, ∑ p2 : Path, Ui (1, b1) p1 * ω p1 p2 * star (Ui (1, b3) p2) := by
          intro b3; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        simp_rw [hExp, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p2 _ => ?_
        rw [hUj_app, star_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b3 _ => by rw [star_mul]; ring
      rw [hS0, hS1, hRel2] at h0
      have hFac : (α * star γ) * (∑ b3 : Qubit,
          ((Ui * ω * Uiᴴ) (0, b1) (0, b3) - (Ui * ω * Uiᴴ) (1, b1) (1, b3)) * star (R00 b2 b3)) = 0 := by
        have : (∑ b3 : Qubit, ((Ui * ω * Uiᴴ) (0, b1) (0, b3) - (Ui * ω * Uiᴴ) (1, b1) (1, b3)) * star (R00 b2 b3)) =
            (∑ b3 : Qubit, (Ui * ω * Uiᴴ) (0, b1) (0, b3) * star (R00 b2 b3)) -
            (∑ b3 : Qubit, (Ui * ω * Uiᴴ) (1, b1) (1, b3) * star (R00 b2 b3)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b3 _ => by ring
        rw [this]; linear_combination h0
      exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hα_ne (by simp [hγ_ne]))
    -- Multiply on the right by `R00` to cancel `R00ᴴ`!
    let Δ : CMatrix Qubit Qubit := fun b1 b2 => (Ui * ω * Uiᴴ) (0, b1) (0, b2) - (Ui * ω * Uiᴴ) (1, b1) (1, b2)
    have hΔR : Δ * R00ᴴ = 0 := by
      ext b1 b2; simpa [Δ, Matrix.mul_apply, Matrix.conjTranspose_apply] using hMulR0 b1 b2
    have hΔ0 : Δ = 0 := by
      calc Δ = Δ * (R00ᴴ * R00) := by rw [hR00_unit, Matrix.mul_one]
        _ = (Δ * R00ᴴ) * R00 := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hΔR, Matrix.zero_mul]
    intro b1 b2; exact congrFun (congrFun hΔ0 b1) b2
  intro b1 b2; exact sub_eq_zero.mp (hEqB b1 b2)

/-! #### Section 3B.3: Equatorial `r = 3` Group Monomiality, `M_A` Invariance & Connected-Component Closure -/

/-- A `2×2` complex matrix is `Z`-monomial if it is either diagonal or anti-diagonal. -/
def IsZMonomial2x2 (U : CMatrix Qubit Qubit) : Prop :=
  (U 0 1 = 0 ∧ U 1 0 = 0) ∨ (U 0 0 = 0 ∧ U 1 1 = 0)

theorem isZMonomial2x2_one : IsZMonomial2x2 (1 : CMatrix Qubit Qubit) :=
  Or.inl ⟨by simp, by simp⟩

theorem isZMonomial2x2_conjTranspose {U : CMatrix Qubit Qubit} (h : IsZMonomial2x2 U) :
    IsZMonomial2x2 Uᴴ := by
  rcases h with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · exact Or.inl ⟨by simp [Matrix.conjTranspose_apply, h10], by simp [Matrix.conjTranspose_apply, h01]⟩
  · exact Or.inr ⟨by simp [Matrix.conjTranspose_apply, h00], by simp [Matrix.conjTranspose_apply, h11]⟩

theorem isZMonomial2x2_mul {U V : CMatrix Qubit Qubit}
    (hU : IsZMonomial2x2 U) (hV : IsZMonomial2x2 V) :
    IsZMonomial2x2 (U * V) := by
  rcases hU with ⟨u01, u10⟩ | ⟨u00, u11⟩ <;> rcases hV with ⟨v01, v10⟩ | ⟨v00, v11⟩
  · left; exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, u01, v01],
      by simp [Matrix.mul_apply, Fin.sum_univ_two, u10, v10]⟩
  · right; exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, u01, v00],
      by simp [Matrix.mul_apply, Fin.sum_univ_two, u10, v11]⟩
  · right; exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, u00, v10],
      by simp [Matrix.mul_apply, Fin.sum_univ_two, u11, v01]⟩
  · left; exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, u00, v11],
      by simp [Matrix.mul_apply, Fin.sum_univ_two, u11, v00]⟩

/-- For any unitary `U : CMatrix Qubit Qubit`, `IsZMonomial2x2 U` iff `U` maps each `Z`-basis
vector to a scalar multiple of a `Z`-basis vector (`∀ a, U 0 a = 0 ∨ U 1 a = 0`). -/
theorem isZMonomial2x2_of_cols {U : CMatrix Qubit Qubit} (hU1 : Uᴴ * U = 1)
    (hCols : ∀ a : Qubit, U 0 a = 0 ∨ U 1 a = 0) : IsZMonomial2x2 U := by
  have h01 := congrFun (congrFun hU1 0) 1
  have h00 := congrFun (congrFun hU1 0) 0
  have h11 := congrFun (congrFun hU1 1) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true, ite_false,
    qubit_zero_ne_one, Fin.sum_univ_two] at h01 h00 h11
  rcases hCols 0 with h00z | h10z
  · rcases hCols 1 with h01z | h11z
    · rw [h00z, h01z, star_zero, zero_mul, zero_add] at h01
      rw [h00z, star_zero, zero_mul, zero_add] at h00
      rw [h01z, star_zero, zero_mul, zero_add] at h11
      have h10ne : U 1 0 ≠ 0 := fun h => by simp [h] at h00
      have h11ne : U 1 1 ≠ 0 := fun h => by simp [h] at h11
      rcases mul_eq_zero.mp h01 with h1 | h2
      · exact (h10ne (star_eq_zero.mp h1)).elim
      · exact (h11ne h2).elim
    · exact Or.inr ⟨h00z, h11z⟩
  · rcases hCols 1 with h01z | h11z
    · exact Or.inl ⟨h01z, h10z⟩
    · rw [h10z, h11z, star_zero, zero_mul, add_zero] at h01
      rw [h10z, star_zero, zero_mul, add_zero] at h00
      rw [h11z, star_zero, zero_mul, add_zero] at h11
      have h00ne : U 0 0 ≠ 0 := fun h => by simp [h] at h00
      have h01ne : U 0 1 ≠ 0 := fun h => by simp [h] at h11
      rcases mul_eq_zero.mp h01 with h1 | h2
      · exact (h00ne (star_eq_zero.mp h1)).elim
      · exact (h01ne h2).elim

/-- **5-Line `r = 3` Equator Unitary Rigidity (`r3_eqA_unitary_monomial`):**
When `finrank (sliceSubspaceA ω) = 3` and `ω (0, b1) (0, b2) = ω (1, b1) (1, b2)` (`Z_A ⊥ sliceSubspaceA ω`),
any `2×2` unitary `U` such that `(U ⊗ₖ 1) * ω * (U ⊗ₖ 1)ᴴ` STILL has equal `A`-diagonal blocks MUST be
`Z`-monomial (`IsZMonomial2x2 U`)! -/
theorem r3_eqA_unitary_monomial (ω : CMatrix Path Path)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ω) = 3)
    (hωEqA : ∀ b1 b2 : Qubit, ω (0, b1) (0, b2) = ω (1, b1) (1, b2))
    (U : CMatrix Qubit Qubit) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hEqU : ∀ b1 b2 : Qubit,
      ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (0, b1) (0, b2) =
      ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (1, b1) (1, b2)) :
    IsZMonomial2x2 U := by
  -- Step 1: `sliceSubspaceA ω` equals the 3D kernel of `φ(X) = X 0 0 - X 1 1`.
  let φ : CMatrix Qubit Qubit →ₗ[ℂ] ℂ :=
    { toFun := fun X => X 0 0 - X 1 1
      map_add' := fun X Y => by simp; ring
      map_smul' := fun c X => by simp; ring }
  have hLeKer : sliceSubspaceA ω ≤ LinearMap.ker φ := by
    rintro X ⟨O, rfl⟩
    rw [LinearMap.mem_ker]
    change (∑ b1 : Qubit, ∑ b2 : Qubit, ω (0, b1) (0, b2) * O b2 b1) -
      (∑ b1 : Qubit, ∑ b2 : Qubit, ω (1, b1) (1, b2) * O b2 b1) = 0
    have hEq : (∑ b1 : Qubit, ∑ b2 : Qubit, ω (0, b1) (0, b2) * O b2 b1) =
        ∑ b1 : Qubit, ∑ b2 : Qubit, ω (1, b1) (1, b2) * O b2 b1 :=
      Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by rw [hωEqA b1 b2]
    rw [hEq, sub_self]
  have hSurj : Function.Surjective φ := fun z =>
    ⟨z • matUnit (0 : Qubit) 0, by simp [φ, matUnit]⟩
  have hKerRank : Module.finrank ℂ (LinearMap.ker φ) = 3 := by
    have hRN := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hSurj, finrank_top, Module.finrank_self,
      Module.finrank_matrix] at hRN
    simp at hRN; omega
  have hEqKer : sliceSubspaceA ω = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hLeKer (by rw [hr3, hKerRank])
  -- Step 2: `U * X * Uᴴ` has equal diagonal entries for every `X ∈ sliceSubspaceA ω`,
  -- in particular for `X = matUnit 0 1` and `X = matUnit 1 0`!
  have hDiagU : ∀ X : CMatrix Qubit Qubit, X ∈ sliceSubspaceA ω →
      (U * X * Uᴴ) 0 0 = (U * X * Uᴴ) 1 1 := by
    rintro X ⟨O, rfl⟩
    have hS : sliceA ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) O =
        U * sliceA ω O * Uᴴ := by
      have h1 := sliceA_conj_local ω U 1 O
      simpa [Matrix.mul_one, Matrix.one_mul] using h1
    have h0011 : sliceA ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) O 0 0 =
        sliceA ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) O 1 1 :=
      Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by rw [hEqU b1 b2]
    change (U * sliceA ω O * Uᴴ) 0 0 = (U * sliceA ω O * Uᴴ) 1 1
    rw [← hS]; exact h0011
  have hE01_mem : matUnit (0 : Qubit) 1 ∈ sliceSubspaceA ω := by
    rw [hEqKer, LinearMap.mem_ker]; simp [φ, matUnit]
  have hE01 := hDiagU (matUnit 0 1) hE01_mem
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matUnit, Fin.sum_univ_two, Fin.isValue,
    qubit_zero_ne_one, qubit_one_ne_zero, ite_true, ite_false, and_true, and_false, false_and,
    mul_one, mul_zero, add_zero] at hE01
  -- `hE01 : U 0 0 * star (U 0 1) = U 1 0 * star (U 1 1)`.
  -- Combine with unitarity of rows `U * Uᴴ = 1`: `U 0 0 * star (U 1 0) + U 0 1 * star (U 1 1) = 0`,
  -- and columns `Uᴴ * U = 1`: `star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1 = 0`.
  have hCol01 := congrFun (congrFun hU1 0) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_false,
    qubit_zero_ne_one, Fin.sum_univ_two] at hCol01
  -- Take `star` of `hCol01`: `U 0 0 * star (U 0 1) + U 1 0 * star (U 1 1) = 0`!
  have hCol01s : U 0 0 * star (U 0 1) + U 1 0 * star (U 1 1) = 0 := by
    have h := congrArg star hCol01
    simp only [star_add, star_mul, star_star, star_zero] at h
    linear_combination h
  have hProd0 : U 0 0 * star (U 0 1) = 0 := by
    have h2 : (2 : ℂ) * (U 0 0 * star (U 0 1)) = 0 := by linear_combination hCol01s + hE01
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hProd1 : U 1 0 * star (U 1 1) = 0 := by linear_combination hProd0 - hE01
  have hRow0 := congrFun (congrFun hU2 0) 0
  have hRow1 := congrFun (congrFun hU2 1) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true,
    Fin.sum_univ_two] at hRow0 hRow1
  rcases mul_eq_zero.mp hProd0 with h00z | h01zs
  · have h01ne : U 0 1 ≠ 0 := fun h => by simp [h00z, h] at hRow0
    have h11z : U 1 1 = 0 := by
      rw [h00z, star_zero, zero_mul, zero_add] at hCol01
      rcases mul_eq_zero.mp hCol01 with h10s | h11
      · have h10z : U 1 0 = 0 := star_eq_zero.mp h10s
        -- Then column 0 is all zero, contradicting `Uᴴ * U = 1`!
        have hC0 := congrFun (congrFun hU1 0) 0
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00z, h10z] at hC0
      · exact h11
    exact Or.inr ⟨h00z, h11z⟩
  · have h01z : U 0 1 = 0 := star_eq_zero.mp h01zs
    have h10z : U 1 0 = 0 := by
      rw [h01z, mul_zero, zero_add] at hCol01
      rcases mul_eq_zero.mp hCol01 with h10s | h11
      · exact star_eq_zero.mp h10s
      · have hC1 := congrFun (congrFun hU1 1) 1
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01z, h11] at hC1
    exact Or.inl ⟨h01z, h10z⟩

/-- Column `m` of `g` is a Type-A (splitting) column if it does NOT map into a single mediator index. -/
def IsTypeAOn {M : Type*} [DecidableEq M] (g : CMatrix (Qubit × M) (Qubit × M)) (m : M) : Prop :=
  ¬ ∃ m' : M, ∀ (c a : Qubit) (m1 : M), m1 ≠ m' → g (c, m1) (a, m) = 0

/-- The active Type-A mediator subset `M_A(ctx)`: indices `m` split by at least one `g ∈ G_A`. -/
def InMA (ctx : QuantumContext B) (m : Qubit × B) : Prop :=
  ∃ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
    localLiftA g ∈ ctx.G ∧ IsTypeAOn g m

/-- For any `IsR3EquatorGate g`, its `isM` predicate coincides EXACTLY with `¬ IsTypeAOn g m`! -/
theorem isR3EquatorGate_typeA_iff {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (isM : M → Prop)
    (hM : ∀ i : M, isM i → ∃ (m : M) (U : CMatrix Qubit Qubit),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ (a c : Qubit) (m' : M), g (c, m') (a, i) = if m' = m then U c a else 0)
    (hA : ∀ i : M, ¬ isM i → ∃ (j k0 k1 : M) (s : Qubit) (α β γ δ : ℂ),
      ¬ isM j ∧ j ≠ i ∧ k0 ≠ k1 ∧
      star α * α = 1 ∧ star β * β = 1 ∧ star γ * γ = 1 ∧ star δ * δ = 1 ∧
      α * δ + β * γ = 0 ∧
      (∀ (c : Qubit) (m' : M), g (c, m') (0, i) = if c = s ∧ m' = k0 then α else 0) ∧
      (∀ (c : Qubit) (m' : M), g (c, m') (1, i) = if c = s ∧ m' = k1 then β else 0) ∧
      (∀ (c : Qubit) (m' : M), g (c, m') (0, j) = if c ≠ s ∧ m' = k0 then γ else 0) ∧
      (∀ (c : Qubit) (m' : M), g (c, m') (1, j) = if c ≠ s ∧ m' = k1 then δ else 0))
    (i : M) :
    IsTypeAOn g i ↔ ¬ isM i := by
  constructor
  · intro hT hisM
    obtain ⟨m, U, _, _, hg⟩ := hM i hisM
    exact hT ⟨m, fun c a m1 hm1 => by rw [hg a c m1, if_neg hm1]⟩
  · intro hnotM ⟨m', hm'⟩
    obtain ⟨j, k0, k1, s, α, β, γ, δ, _, _, hk01, hα, hβ, _, _, _, h0, h1, _, _⟩ := hA i hnotM
    have hα_ne : α ≠ 0 := fun h => by simp [h] at hα
    have hβ_ne : β ≠ 0 := fun h => by simp [h] at hβ
    have hk0_eq : k0 = m' := by
      by_contra hne
      have hz := hm' s 0 k0 hne
      rw [h0 s k0, if_pos ⟨rfl, rfl⟩] at hz
      exact hα_ne hz
    have hk1_eq : k1 = m' := by
      by_contra hne
      have hz := hm' s 1 k1 hne
      rw [h1 s k1, if_pos ⟨rfl, rfl⟩] at hz
      exact hβ_ne hz
    exact hk01 (hk0_eq.trans hk1_eq.symm)

/-- **10-Line Group Closure Lemma (`r3_equator_gA_monomial_on_MA`):**
If every `g ∈ G_A` satisfies `IsR3EquatorGate g`, then for every `m ∈ M_A` and every `g ∈ G_A`:
1. Every output index `m'` with `∃ c a, g (c, m') (a, m) ≠ 0` ALSO lies in `M_A`;
2. If `g` is Type-M on `m` with `2×2` unitary `W_m`, then `IsZMonomial2x2 W_m`! -/
theorem r3_equator_gA_monomial_on_MA (ctx : QuantumContext B)
    (hGenA : ∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (m : Qubit × B) (hm : InMA ctx m)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G) :
    (∀ (c a : Qubit) (m' : Qubit × B), g (c, m') (a, m) ≠ 0 → InMA ctx m') ∧
    (∀ (m' : Qubit × B) (W : CMatrix Qubit Qubit),
      Wᴴ * W = 1 → W * Wᴴ = 1 →
      (∀ (a c : Qubit) (m1 : Qubit × B), g (c, m1) (a, m) = if m1 = m' then W c a else 0) →
      IsZMonomial2x2 W) := by
  obtain ⟨g1, hg1, hT1⟩ := hm
  obtain ⟨isM1, hM1, hA1⟩ := hGenA g1 hg1
  have hnotM1 : ¬ isM1 m := (isR3EquatorGate_typeA_iff g1 isM1 hM1 hA1 m).mp hT1
  obtain ⟨j1, k0, k1, s1, α1, β1, γ1, δ1, _, _, hk01, hα1, hβ1, _, _, _, hg1_0, hg1_1, _, _⟩ :=
    hA1 m hnotM1
  have hα1_ne : α1 ≠ 0 := fun h => by simp [h] at hα1
  have hβ1_ne : β1 ≠ 0 := fun h => by simp [h] at hβ1
  obtain ⟨isM, hM, hA⟩ := hGenA g hg
  have hMon : ∀ (m' : Qubit × B) (W : CMatrix Qubit Qubit),
      Wᴴ * W = 1 → W * Wᴴ = 1 →
      (∀ (a c : Qubit) (m1 : Qubit × B), g (c, m1) (a, m) = if m1 = m' then W c a else 0) →
      IsZMonomial2x2 W ∧ InMA ctx m' := by
    intro m' W hW1 hW2 hgCol
    have hgAdj : localLiftA gᴴ ∈ ctx.G := by
      rw [localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
    have hg1g : localLiftA (g1 * gᴴ) ∈ ctx.G := by
      rw [localLiftA_mul]; exact ctx.hG_mul _ hg1 _ hgAdj
    -- First compute column `m'` of `gᴴ` using unitarity of `g`:
    have hgU := localLiftA_unitary g (ctx.hG_unit _ hg).1
    have hgAdjCol : ∀ (a c : Qubit) (m1 : Qubit × B),
        gᴴ (c, m1) (a, m') = if m1 = m then Wᴴ c a else 0 := by
      intro a c m1
      by_cases hm1 : m1 = m
      · subst hm1
        simp only [ite_true, Matrix.conjTranspose_apply, hgCol c a m']
      · simp only [hm1, ite_false]
        -- Look at `(gᴴ * g) (c, m1) (·, m)` = `0` since `m1 ≠ m`!
        have hOrth : ∀ b : Qubit, (gᴴ * g) (c, m1) (b, m) = 0 := by
          intro b; rw [hgU.2, Matrix.one_apply, if_neg (by intro h; exact hm1 (congrArg Prod.snd h))]
        have hSum : ∀ b : Qubit, ∑ a' : Qubit, gᴴ (c, m1) (a', m') * W a' b = 0 := by
          intro b
          have h := hOrth b
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m'] at h
          · simpa [hgCol] using h
          · intro m2 _ hm2; apply Finset.sum_eq_zero; intro a' _; simp [hgCol, hm2]
          · intro hmem; exact (hmem (Finset.mem_univ m')).elim
        calc gᴴ (c, m1) (a, m')
            = ∑ a' : Qubit, gᴴ (c, m1) (a', m') * (1 : CMatrix Qubit Qubit) a' a := by
                simp [Matrix.one_apply]
          _ = ∑ a' : Qubit, gᴴ (c, m1) (a', m') * (W * Wᴴ) a' a := by rw [hW2]
          _ = ∑ b : Qubit, (∑ a' : Qubit, gᴴ (c, m1) (a', m') * W a' b) * Wᴴ b a := by
                simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ => by ring
          _ = 0 := by simp_rw [hSum, zero_mul, Finset.sum_const_zero]
    -- Compute column `m'` of `g1 * gᴴ`!
    have hProdCol : ∀ (a c : Qubit) (m1 : Qubit × B),
        (g1 * gᴴ) (c, m1) (a, m') =
          if c = s1 ∧ m1 = k0 then α1 * Wᴴ 0 a
          else if c = s1 ∧ m1 = k1 then β1 * Wᴴ 1 a else 0 := by
      intro a c m1
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m]
      · simp only [Fin.sum_univ_two, Fin.isValue, hgAdjCol, ite_true, hg1_0, hg1_1]
        by_cases h0 : c = s1 ∧ m1 = k0
        · simp [h0, hk01]
        · by_cases h1 : c = s1 ∧ m1 = k1 <;> simp [h0, h1, hk01.symm]
      · intro m2 _ hm2; apply Finset.sum_eq_zero; intro b _
        rw [hgAdjCol a b m2, if_neg hm2, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ m)).elim
    -- `g1 * gᴴ` MUST be Type-A on `m'`, AND every column of `Wᴴ` has a zero entry!
    obtain ⟨isMp, hMp, hAp⟩ := hGenA (g1 * gᴴ) hg1g
    have hnotMp : ¬ isMp m' := by
      intro hisMp
      obtain ⟨m2, U2, _, _, h2⟩ := hMp m' hisMp
      have h0zero : ∀ a : Qubit, m2 ≠ k0 → Wᴴ 0 a = 0 := by
        intro a hne
        have h := hProdCol a s1 k0
        rw [h2 a s1 k0, if_neg (Ne.symm hne), if_pos ⟨rfl, rfl⟩] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hα1_ne
      have h1zero : ∀ a : Qubit, m2 ≠ k1 → Wᴴ 1 a = 0 := by
        intro a hne
        have h := hProdCol a s1 k1
        rw [h2 a s1 k1, if_neg (Ne.symm hne), if_neg (by simp [hk01.symm]), if_pos ⟨rfl, rfl⟩] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hβ1_ne
      by_cases hm2k0 : m2 = k0
      · have hne1 : m2 ≠ k1 := hm2k0 ▸ hk01
        have hC0 : Wᴴ 1 0 = 0 := h1zero 0 hne1
        have hC1 : Wᴴ 1 1 = 0 := h1zero 1 hne1
        have hR1' := congrFun (congrFun hW1 1) 1
        rw [Matrix.mul_apply, Fin.sum_univ_two, hC0, hC1] at hR1'
        simp at hR1'
      · have hC0 : Wᴴ 0 0 = 0 := h0zero 0 hm2k0
        have hC1 : Wᴴ 0 1 = 0 := h0zero 1 hm2k0
        have hR0' := congrFun (congrFun hW1 0) 0
        rw [Matrix.mul_apply, Fin.sum_univ_two, hC0, hC1] at hR0'
        simp at hR0'
    have hInMA' : InMA ctx m' :=
      ⟨g1 * gᴴ, hg1g, (isR3EquatorGate_typeA_iff (g1 * gᴴ) isMp hMp hAp m').mpr hnotMp⟩
    obtain ⟨_, l0, l1, sp, _, _, _, _, _, _, hl01, _, _, _, _, _, hp0, hp1, _, _⟩ := hAp m' hnotMp
    have hCols : ∀ a : Qubit, Wᴴ 0 a = 0 ∨ Wᴴ 1 a = 0 := by
      intro a
      by_cases h0 : Wᴴ 0 a = 0
      · exact Or.inl h0
      · right
        by_contra h1
        have hnz0 : (g1 * gᴴ) (s1, k0) (a, m') ≠ 0 := by
          rw [hProdCol, if_pos ⟨rfl, rfl⟩]; exact mul_ne_zero hα1_ne h0
        have hnz1 : (g1 * gᴴ) (s1, k1) (a, m') ≠ 0 := by
          rw [hProdCol, if_neg (by simp [hk01.symm]), if_pos ⟨rfl, rfl⟩]; exact mul_ne_zero hβ1_ne h1
        match a with
        | 0 =>
          rw [hp0] at hnz0 hnz1
          have h1' : k0 = l0 := by by_contra h; simp [h] at hnz0
          have h2' : k1 = l0 := by by_contra h; simp [h] at hnz1
          exact hk01 (h1'.trans h2'.symm)
        | 1 =>
          rw [hp1] at hnz0 hnz1
          have h1' : k0 = l1 := by by_contra h; simp [h] at hnz0
          have h2' : k1 = l1 := by by_contra h; simp [h] at hnz1
          exact hk01 (h1'.trans h2'.symm)
    have hWAdj_mon : IsZMonomial2x2 Wᴴ :=
      isZMonomial2x2_of_cols (by simpa [Matrix.conjTranspose_conjTranspose] using hW2) hCols
    exact ⟨by simpa [Matrix.conjTranspose_conjTranspose] using isZMonomial2x2_conjTranspose hWAdj_mon,
      hInMA'⟩
  refine ⟨?_, fun m' W hW1 hW2 hgCol => (hMon m' W hW1 hW2 hgCol).1⟩
  intro c a m' hnz
  by_cases hisM : isM m
  · obtain ⟨m0, W, hW1, hW2, hgCol⟩ := hM m hisM
    have hm'eq : m' = m0 := by
      by_contra hne; exact hnz (by rw [hgCol a c m', if_neg hne])
    subst hm'eq
    exact (hMon m' W hW1 hW2 hgCol).2
  · -- `g` itself is Type-A on `m`, so `gᴴ` is Type-A on `k0', k1'`!
    obtain ⟨j, k0', k1', s, α, β, γ, δ, _, hjm, hk', hα, hβ, hγ, hδ, _, hg0, hg1', hgj0, hgj1⟩ :=
      hA m hisM
    have hα_ne : α ≠ 0 := fun h => by simp [h] at hα
    have hβ_ne : β ≠ 0 := fun h => by simp [h] at hβ
    have hγ_ne : γ ≠ 0 := fun h => by simp [h] at hγ
    have hδ_ne : δ ≠ 0 := fun h => by simp [h] at hδ
    have hgAdj : localLiftA gᴴ ∈ ctx.G := by
      rw [localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
    have hm'_mem : m' = k0' ∨ m' = k1' := by
      match a with
      | 0 => rw [hg0] at hnz; left; by_contra h; simp [h] at hnz
      | 1 => rw [hg1'] at hnz; right; by_contra h; simp [h] at hnz
    refine ⟨gᴴ, hgAdj, ?_⟩
    rintro ⟨m2, hm2⟩
    let s' : Qubit := if s = 0 then 1 else 0
    have hs'_ne : s' ≠ s := by fin_cases s <;> decide
    rcases hm'_mem with rfl | rfl
    · have hm_eq : m = m2 := by
        by_contra hne
        have h := hm2 0 s m hne
        simp only [Matrix.conjTranspose_apply, hg0, and_self, ite_true] at h
        exact hα_ne (star_eq_zero.mp h)
      have hj_eq : j = m2 := by
        by_contra hne
        have h := hm2 0 s' j hne
        simp only [Matrix.conjTranspose_apply, hgj0, and_true, if_pos hs'_ne] at h
        exact hγ_ne (star_eq_zero.mp h)
      exact hjm (hj_eq.trans hm_eq.symm)
    · have hm_eq : m = m2 := by
        by_contra hne
        have h := hm2 1 s m hne
        simp only [Matrix.conjTranspose_apply, hg1', and_self, ite_true] at h
        exact hβ_ne (star_eq_zero.mp h)
      have hj_eq : j = m2 := by
        by_contra hne
        have h := hm2 1 s' j hne
        simp only [Matrix.conjTranspose_apply, hgj1, and_true, if_pos hs'_ne] at h
        exact hδ_ne (star_eq_zero.mp h)
      exact hjm (hj_eq.trans hm_eq.symm)

/-- 6-line entry formula for `localLiftA g * localLiftB h`. -/
theorem localLiftA_mul_localLiftB_apply {M : Type*} [Fintype M] [DecidableEq M]
    (g h : CMatrix (Qubit × M) (Qubit × M)) (c d a b : Qubit) (m' u : M) :
    (localLiftA g * localLiftB h) ((c, d), m') ((a, b), u) =
      ∑ m2 : M, g (c, m') (a, m2) * h (d, m2) (b, u) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m2 _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single d]
    · simp [localLiftA_apply, localLiftB_apply]
    · intro d' _ hd'; simp [localLiftA_apply, Ne.symm hd']
    · intro hmem; exact (hmem (Finset.mem_univ d)).elim
  · intro a' _ ha'; apply Finset.sum_eq_zero; intro d' _; simp [localLiftB_apply, ha']
  · intro hmem; exact (hmem (Finset.mem_univ a)).elim

/-- Helper: in `r = 3` Equator B (`hωEqB`), a `localLiftA g` cannot be Type-A on `lA` (`b = bA`)
and Type-M on `lM` (`b = bM ≠ bA`) across a Type-B pair `{u, v} → {lA, lM}` of `h ∈ G_B`. -/
private theorem r3_equator_MA_no_straddle_aux (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqB : ∀ a1 a2 : Qubit, ctx.ω.matrix (a1, 0) (a2, 0) = ctx.ω.matrix (a1, 1) (a2, 1))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (u v lA lM mM : Qubit × B) (huv : u ≠ v) (bA bM sA sB : Qubit) (hbAM : bA ≠ bM)
    (aU aV bU bV : ℂ) (hbU : star bU * bU = 1) (hbV : star bV * bV = 1)
    (W1 : CMatrix Qubit Qubit) (hW12 : W1 * W1ᴴ = 1)
    (hgA : ∀ c a m', c ≠ sA → g (c, m') (a, lA) = 0)
    (hgM : ∀ a c m', g (c, m') (a, lM) = if m' = mM then W1 c a else 0)
    (hh_uA : ∀ d m', h (d, m') (bA, u) = if d = sB ∧ m' = lA then aU else 0)
    (hh_uM : ∀ d m', h (d, m') (bM, u) = if d = sB ∧ m' = lM then bU else 0)
    (hh_vA : ∀ d m', h (d, m') (bA, v) = if d ≠ sB ∧ m' = lA then aV else 0)
    (hh_vM : ∀ d m', h (d, m') (bM, v) = if d ≠ sB ∧ m' = lM then bV else 0) : False := by
  let W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := localLiftA g * localLiftB h
  have hMat := b1_annihilates_matter ctx hB1 W (ctx.hG_mul _ hg _ hh) u v huv
  let sA' : Qubit := if sA = 0 then 1 else 0
  have hsA'_ne : sA' ≠ sA := by fin_cases sA <;> decide
  let sB' : Qubit := if sB = 0 then 1 else 0
  have hsB'_ne : sB' ≠ sB := by fin_cases sB <;> decide
  have hQuB : ∀ b : Qubit, b = bA ∨ b = bM := fun b => by
    fin_cases bA <;> fin_cases bM <;> fin_cases b <;> simp_all
  have hWu : ∀ (a b : Qubit) (m' : Qubit × B),
      W ((sA', sB), m') ((a, b), u) =
        if b = bM ∧ m' = mM then W1 sA' a * bU else 0 := by
    intro a b m'
    dsimp only [W]
    rw [localLiftA_mul_localLiftB_apply]
    rcases hQuB b with rfl | rfl
    · rw [if_neg (fun h => hbAM h.1)]
      apply Finset.sum_eq_zero; intro m2 _
      by_cases hm2 : m2 = lA
      · subst hm2; rw [hgA sA' a m' hsA'_ne, zero_mul]
      · rw [hh_uA sB m2, if_neg (fun h => hm2 h.2), mul_zero]
    · rw [Finset.sum_eq_single lM]
      · rw [hh_uM sB lM, if_pos ⟨rfl, rfl⟩, hgM a sA' m']
        by_cases hm : m' = mM <;> simp [hm]
      · intro m2 _ hm2; rw [hh_uM sB m2, if_neg (fun h => hm2 h.2), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ lM)).elim
  have hWv : ∀ (a b : Qubit) (m' : Qubit × B),
      W ((sA', sB'), m') ((a, b), v) =
        if b = bM ∧ m' = mM then W1 sA' a * bV else 0 := by
    intro a b m'
    dsimp only [W]
    rw [localLiftA_mul_localLiftB_apply]
    rcases hQuB b with rfl | rfl
    · rw [if_neg (fun h => hbAM h.1)]
      apply Finset.sum_eq_zero; intro m2 _
      by_cases hm2 : m2 = lA
      · subst hm2; rw [hgA sA' a m' hsA'_ne, zero_mul]
      · rw [hh_vA sB' m2, if_neg (fun h => hm2 h.2), mul_zero]
    · rw [Finset.sum_eq_single lM]
      · rw [hh_vM sB' lM, if_pos ⟨hsB'_ne, rfl⟩, hgM a sA' m']
        by_cases hm : m' = mM <;> simp [hm]
      · intro m2 _ hm2; rw [hh_vM sB' m2, if_neg (fun h => hm2 h.2), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ lM)).elim
  have hHalfA : ∀ a1 a2 : Qubit,
      ctx.ω.matrix (a1, bM) (a2, bM) = (1 / 2 : ℂ) * reducedA ctx.ω.matrix a1 a2 := by
    intro a1 a2
    simp only [reducedA, Fin.sum_univ_two]
    fin_cases bM
    · change ctx.ω.matrix (a1, 0) (a2, 0) =
        (1 / 2 : ℂ) * (ctx.ω.matrix (a1, 0) (a2, 0) + ctx.ω.matrix (a1, 1) (a2, 1))
      rw [hωEqB a1 a2]; ring
    · change ctx.ω.matrix (a1, 1) (a2, 1) =
        (1 / 2 : ℂ) * (ctx.ω.matrix (a1, 0) (a2, 0) + ctx.ω.matrix (a1, 1) (a2, 1))
      rw [hωEqB a1 a2]; ring
  have hEnt := congrFun (congrFun hMat (sA', sB)) (sA', sB')
  simp only [partialTraceRight, Matrix.zero_apply] at hEnt
  have hTerm : ∀ m' : Qubit × B,
      (W * (ctx.ω.matrix ⊗ₖ matUnit u v) * Wᴴ) ((sA', sB), m') ((sA', sB'), m') =
      if m' = mM then
        (bU * star bV) * ((1 / 2 : ℂ) * (W1 * reducedA ctx.ω.matrix * W1ᴴ) sA' sA')
      else 0 := by
    intro m'
    have hExpand : (W * (ctx.ω.matrix ⊗ₖ matUnit u v) * Wᴴ) ((sA', sB), m') ((sA', sB'), m') =
        ∑ p1 : Path, ∑ p2 : Path,
          W ((sA', sB), m') (p1, u) * ctx.ω.matrix p1 p2 * star (W ((sA', sB'), m') (p2, v)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single v]
      · have hInn : ∀ p2 : Path,
            (∑ y : Whole (Qubit × B), W ((sA', sB), m') y *
              (ctx.ω.matrix y.1 p2 * if y.2 = u ∧ v = v then 1 else 0)) *
              star (W ((sA', sB'), m') (p2, v)) =
            ∑ p1 : Path, W ((sA', sB), m') (p1, u) * ctx.ω.matrix p1 p2 *
              star (W ((sA', sB'), m') (p2, v)) := by
          intro p2
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u]
          · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p1 _ => by simp [mul_assoc]
          · intro x _ hx; apply Finset.sum_eq_zero; intro p1 _; simp [hx]
          · intro hmem; exact (hmem (Finset.mem_univ u)).elim
        trans (∑ p2 : Path, ∑ p1 : Path,
          W ((sA', sB), m') (p1, u) * ctx.ω.matrix p1 p2 * star (W ((sA', sB'), m') (p2, v)))
        · exact Finset.sum_congr rfl fun p2 _ => hInn p2
        · exact Finset.sum_comm
      · intro x _ hx; apply Finset.sum_eq_zero; intro p2 _
        have hZ : (∑ y : Whole (Qubit × B), W ((sA', sB), m') y *
            (ctx.ω.matrix y.1 p2 * if y.2 = u ∧ x = v then 1 else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro y _; simp [hx]
        rw [hZ, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ v)).elim
    rw [hExpand]
    by_cases hm' : m' = mM
    · subst m'
      rw [if_pos rfl, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single bM]
      · have hInn2 : ∀ a1 : Qubit,
            (∑ p2 : Path, W ((sA', sB), mM) ((a1, bM), u) * ctx.ω.matrix (a1, bM) p2 *
              star (W ((sA', sB'), mM) (p2, v))) =
            ∑ a2 : Qubit, (W1 sA' a1 * bU) * ((1 / 2 : ℂ) * reducedA ctx.ω.matrix a1 a2) *
              star (W1 sA' a2 * bV) := by
          intro a1
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single bM]
          · refine Finset.sum_congr rfl fun a2 _ => by
              rw [hWu, hWv, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, hHalfA a1 a2]
          · intro b2 _ hb2; apply Finset.sum_eq_zero; intro a2 _
            rw [hWv, if_neg (fun h => hb2 h.1), star_zero, mul_zero]
          · intro hmem; exact (hmem (Finset.mem_univ bM)).elim
        simp_rw [hInn2]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul]
        ring
      · intro b1 _ hb1; apply Finset.sum_eq_zero; intro a1 _; apply Finset.sum_eq_zero; intro p2 _
        rw [hWu, if_neg (fun h => hb1 h.1), zero_mul, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ bM)).elim
    · rw [if_neg hm']
      apply Finset.sum_eq_zero; intro ⟨a1, b1⟩ _; apply Finset.sum_eq_zero; intro p2 _
      rw [hWu, if_neg (fun h => hm' h.2), zero_mul, zero_mul]
  simp_rw [hTerm] at hEnt
  rw [Finset.sum_ite_eq' Finset.univ mM] at hEnt
  simp only [Finset.mem_univ, ite_true] at hEnt
  have hbU_ne : bU ≠ 0 := fun h => by simp [h] at hbU
  have hbV_ne : bV ≠ 0 := fun h => by simp [h] at hbV
  have hZeroDiag : (W1 * reducedA ctx.ω.matrix * W1ᴴ) sA' sA' = 0 := by
    rcases mul_eq_zero.mp hEnt with h1 | h2
    · exact (mul_ne_zero hbU_ne (by simp [hbV_ne]) h1).elim
    · exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hPD : (reducedA ctx.ω.matrix).PosDef :=
    reducedA_posDef_of_finrank_ge_two ctx.ω (by omega)
  let vVec : Qubit → ℂ := fun a => W1ᴴ a sA'
  have hv_ne : vVec ≠ 0 := by
    intro hv0
    have h1 := congrFun (congrFun hW12 sA') sA'
    simp only [Matrix.mul_apply, Matrix.one_apply, ite_true] at h1
    have h0 : ∑ a : Qubit, W1 sA' a * W1ᴴ a sA' = 0 := by
      apply Finset.sum_eq_zero; intro a _
      have ha : vVec a = 0 := congrFun hv0 a
      simp [vVec] at ha; rw [ha, zero_mul]
    rw [h0] at h1; norm_num at h1
  have hPos := Matrix.PosDef.dotProduct_mulVec_pos hPD hv_ne
  have hEqQuad : star vVec ⬝ᵥ (reducedA ctx.ω.matrix).mulVec vVec =
      (W1 * reducedA ctx.ω.matrix * W1ᴴ) sA' sA' := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, vVec, Matrix.conjTranspose_apply,
      Pi.star_apply, star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by ring
  rw [hEqQuad, hZeroDiag] at hPos
  exact lt_irrefl 0 hPos

/-- **4-Line `M_A` Invariance Under Type-B Gates (`r3_equator_MA_closed_under_hB_typeB`):**
In `r = 3` `(Equator A, Equator B)`, if `h ∈ G_B` is Type-B pairing `{u, v} → {l0, l1}` and `g ∈ G_A`
is `IsR3EquatorGate`, then `isMg l0 ↔ isMg l1`! -/
theorem r3_equator_MA_closed_under_hB_typeB (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqB : ∀ a1 a2 : Qubit, ctx.ω.matrix (a1, 0) (a2, 0) = ctx.ω.matrix (a1, 1) (a2, 1))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (isMg : (Qubit × B) → Prop)
    (hMg : ∀ i, isMg i → ∃ m U, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ a c m', g (c, m') (a, i) = if m' = m then U c a else 0)
    (hAg : ∀ i, ¬ isMg i → ∃ j k0 k1 s α β γ δ,
      ¬ isMg j ∧ j ≠ i ∧ k0 ≠ k1 ∧
      star α * α = 1 ∧ star β * β = 1 ∧ star γ * γ = 1 ∧ star δ * δ = 1 ∧
      α * δ + β * γ = 0 ∧
      (∀ c m', g (c, m') (0, i) = if c = s ∧ m' = k0 then α else 0) ∧
      (∀ c m', g (c, m') (1, i) = if c = s ∧ m' = k1 then β else 0) ∧
      (∀ c m', g (c, m') (0, j) = if c ≠ s ∧ m' = k0 then γ else 0) ∧
      (∀ c m', g (c, m') (1, j) = if c ≠ s ∧ m' = k1 then δ else 0))
    (u v l0 l1 : Qubit × B) (huv : u ≠ v) (sB : Qubit)
    (αB βB γB δB : ℂ)
    (hαB : star αB * αB = 1) (hβB : star βB * βB = 1)
    (hγB : star γB * γB = 1) (hδB : star δB * δB = 1)
    (hh_u0 : ∀ d m', h (d, m') (0, u) = if d = sB ∧ m' = l0 then αB else 0)
    (hh_u1 : ∀ d m', h (d, m') (1, u) = if d = sB ∧ m' = l1 then βB else 0)
    (hh_v0 : ∀ d m', h (d, m') (0, v) = if d ≠ sB ∧ m' = l0 then γB else 0)
    (hh_v1 : ∀ d m', h (d, m') (1, v) = if d ≠ sB ∧ m' = l1 then δB else 0) :
    isMg l0 ↔ isMg l1 := by
  constructor
  · intro his0; by_contra hnot1
    obtain ⟨m0, W0, _, hW02, hgm0⟩ := hMg l0 his0
    obtain ⟨_, _, _, sA, _, _, _, _, _, _, _, _, _, _, _, _, hg0, hg1, _, _⟩ := hAg l1 hnot1
    have hgA : ∀ c a m', c ≠ sA → g (c, m') (a, l1) = 0 := fun c a m' hc => by
      match a with
      | 0 => rw [hg0, if_neg (fun h => hc h.1)]
      | 1 => rw [hg1, if_neg (fun h => hc h.1)]
    exact r3_equator_MA_no_straddle_aux ctx hB1 hr3 hωEqB g h hg hh u v l1 l0 m0 huv
      1 0 sA sB qubit_one_ne_zero βB δB αB γB hαB hγB W0 hW02 hgA hgm0 hh_u1 hh_u0 hh_v1 hh_v0
  · intro his1; by_contra hnot0
    obtain ⟨m1, W1, _, hW12, hgm1⟩ := hMg l1 his1
    obtain ⟨_, _, _, sA, _, _, _, _, _, _, _, _, _, _, _, _, hg0, hg1, _, _⟩ := hAg l0 hnot0
    have hgA : ∀ c a m', c ≠ sA → g (c, m') (a, l0) = 0 := fun c a m' hc => by
      match a with
      | 0 => rw [hg0, if_neg (fun h => hc h.1)]
      | 1 => rw [hg1, if_neg (fun h => hc h.1)]
    exact r3_equator_MA_no_straddle_aux ctx hB1 hr3 hωEqB g h hg hh u v l0 l1 m1 huv
      0 1 sA sB qubit_zero_ne_one αB γB βB δB hβB hδB W1 hW12 hgA hgm1 hh_u0 hh_u1 hh_v0 hh_v1

/-! #### Section 3B.4: `Z_A`-Controlled `B`-Unitary Invariant & Equatorial `r = 3` Closure -/

/-- A whole-system unitary `W` is `Z_A`-controlled on an invariant mediator subset `S ⊆ Qubit × B`
if on every `i ∈ S` and `a ∈ Qubit`, `W` maps `(a, ·, i)` to a single `(c(a,i), ·, m(a,i))` (`m(a,i) ∈ S`)
via a `2×2` unitary `V(a, i)` on `B`. -/
def IsZAControlledBShape {M : Type*} [DecidableEq M]
    (W : CMatrix (Whole M) (Whole M)) (S : Set M) : Prop :=
  (∀ q p m' i, i ∈ S → m' ∉ S → W (q, m') (p, i) = 0) ∧
  (∀ i ∈ S, ∃ (c : Qubit → Qubit) (m : Qubit → M) (V : Qubit → CMatrix Qubit Qubit),
    (∀ a, m a ∈ S) ∧
    (∀ a, (V a)ᴴ * V a = 1 ∧ V a * (V a)ᴴ = 1) ∧
    (∀ a a' b' b m', W ((a', b'), m') ((a, b), i) =
      if a' = c a ∧ m' = m a then V a b' b else 0))

/-- `IsZAControlledBOn` adds the equal-`ω_B`-conjugate invariant `V 0 * ωB * V 0ᴴ = V 1 * ωB * V 1ᴴ`. -/
def IsZAControlledBOn {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M)) (S : Set M) : Prop :=
  (∀ q p m' i, i ∈ S → m' ∉ S → W (q, m') (p, i) = 0) ∧
  (∀ i ∈ S, ∃ (c : Qubit → Qubit) (m : Qubit → M) (V : Qubit → CMatrix Qubit Qubit),
    (∀ a, m a ∈ S) ∧
    (∀ a, (V a)ᴴ * V a = 1 ∧ V a * (V a)ᴴ = 1) ∧
    (∀ a a' b' b m', W ((a', b'), m') ((a, b), i) =
      if a' = c a ∧ m' = m a then V a b' b else 0) ∧
    V 0 * reducedB ω * (V 0)ᴴ = V 1 * reducedB ω * (V 1)ᴴ)

/-- Helper: in `r = 3` Equator A (`hr3`, `hωEqA`), the off-diagonal `A`-block `ω_{01}` is nonzero. -/
private theorem r3_omega_offdiag_ne_zero (ω : Density Path)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ω.matrix) = 3)
    (hωEqA : ∀ b1 b2 : Qubit, ω.matrix (0, b1) (0, b2) = ω.matrix (1, b1) (1, b2)) :
    ∃ b1 b2 : Qubit, ω.matrix (0, b1) (1, b2) ≠ 0 := by
  by_contra hAll
  push_neg at hAll
  have h10 : ∀ b1 b2 : Qubit, ω.matrix (1, b1) (0, b2) = 0 := by
    intro b1 b2
    have hHerm := congrFun (congrFun ω.positive.isHermitian.eq (1, b1)) (0, b2)
    simp only [Matrix.conjTranspose_apply] at hHerm
    rw [← hHerm, hAll b2 b1, star_zero]
  have hSub : sliceSubspaceA ω.matrix ≤ Submodule.span ℂ ({(1 : CMatrix Qubit Qubit)} : Set (CMatrix Qubit Qubit)) := by
    rintro Y ⟨O, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨sliceA ω.matrix O 0 0, ?_⟩
    ext r c
    match r, c with
    | 0, 0 => simp [sliceALinear]
    | 0, 1 =>
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, qubit_zero_ne_one, ite_false, mul_zero]
      change 0 = ∑ b1 : Qubit, ∑ b2 : Qubit, ω.matrix (0, b1) (1, b2) * O b2 b1
      symm; apply Finset.sum_eq_zero; intro b1 _; apply Finset.sum_eq_zero; intro b2 _
      rw [hAll b1 b2, zero_mul]
    | 1, 0 =>
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, qubit_one_ne_zero, ite_false, mul_zero]
      change 0 = ∑ b1 : Qubit, ∑ b2 : Qubit, ω.matrix (1, b1) (0, b2) * O b2 b1
      symm; apply Finset.sum_eq_zero; intro b1 _; apply Finset.sum_eq_zero; intro b2 _
      rw [h10 b1 b2, zero_mul]
    | 1, 1 =>
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_true, mul_one]
      change ∑ b1 : Qubit, ∑ b2 : Qubit, ω.matrix (0, b1) (0, b2) * O b2 b1 =
        ∑ b1 : Qubit, ∑ b2 : Qubit, ω.matrix (1, b1) (1, b2) * O b2 b1
      exact Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by rw [hωEqA b1 b2]
  have hLe1 : Module.finrank ℂ (sliceSubspaceA ω.matrix) ≤ 1 :=
    le_trans (Submodule.finrank_mono hSub) (le_trans (finrank_span_le_card _) (by simp))
  omega

/-- Helper: if a unitary `W` maps `S` into `S` (`i ∈ S, m' ∉ S → W (q, m') (p, i) = 0`), then `W` also
maps `Sᶜ` into `Sᶜ` (`m' ∈ S, i ∉ S → W (q, m') (p, i) = 0`)! -/
private theorem unitary_block_diag_of_invariant {M : Type*} [Fintype M] [DecidableEq M]
    (W : CMatrix (Whole M) (Whole M)) (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1)
    (S : Set M) [DecidablePred (· ∈ S)]
    (hInv : ∀ q p m' i, i ∈ S → m' ∉ S → W (q, m') (p, i) = 0) :
    ∀ q p m' i, m' ∈ S → i ∉ S → W (q, m') (p, i) = 0 := by
  -- Compare total Frobenius norm squared on `S × S` via columns (`hW1`) vs rows (`hW2`)!
  have hColSum : (∑ i : M, if i ∈ S then ∑ p : Path, ∑ m' : M, if m' ∈ S then
      ∑ q : Path, Complex.normSq (W (q, m') (p, i)) else 0 else 0) =
      4 * ((Finset.univ.filter (· ∈ S)).card : ℝ) := by
    have hEach : ∀ i : M, i ∈ S →
        (∑ p : Path, ∑ m' : M, if m' ∈ S then ∑ q : Path, Complex.normSq (W (q, m') (p, i)) else 0) = 4 := by
      intro i hi
      have hP : ∀ p : Path, (∑ m' : M, if m' ∈ S then ∑ q : Path, Complex.normSq (W (q, m') (p, i)) else 0) = 1 := by
        intro p
        have h1 := congrArg Complex.re (congrFun (congrFun hW1 (p, i)) (p, i))
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true,
          Complex.one_re, Complex.re_sum, mul_comm (star _), complex_mul_star_eq_normSq,
          Complex.ofReal_re] at h1
        rw [Fintype.sum_prod_type, Finset.sum_comm] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun m' _ => ?_
        by_cases hm' : m' ∈ S
        · simp [hm']
        · simp only [hm', ite_false]; symm
          apply Finset.sum_eq_zero; intro q _
          rw [hInv q p m' i hi hm', Complex.normSq_zero]
      simp [hP]
    calc (∑ i : M, if i ∈ S then ∑ p : Path, ∑ m' : M, if m' ∈ S then ∑ q : Path, Complex.normSq (W (q, m') (p, i)) else 0 else 0)
        = ∑ i : M, if i ∈ S then (4 : ℝ) else 0 :=
            Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi, hEach]
      _ = 4 * ((Finset.univ.filter (· ∈ S)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hRowSum : (∑ m' : M, if m' ∈ S then ∑ q : Path, ∑ i : M,
      ∑ p : Path, Complex.normSq (W (q, m') (p, i)) else 0) =
      4 * ((Finset.univ.filter (· ∈ S)).card : ℝ) := by
    have hEach : ∀ m' : M, (∑ q : Path, ∑ i : M, ∑ p : Path, Complex.normSq (W (q, m') (p, i))) = 4 := by
      intro m'
      have hQ : ∀ q : Path, (∑ i : M, ∑ p : Path, Complex.normSq (W (q, m') (p, i))) = 1 := by
        intro q
        have h2 := congrArg Complex.re (congrFun (congrFun hW2 (q, m')) (q, m'))
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true,
          Complex.one_re, Complex.re_sum, complex_mul_star_eq_normSq, Complex.ofReal_re] at h2
        rw [Fintype.sum_prod_type, Finset.sum_comm] at h2
        exact h2
      simp [hQ]
    calc (∑ m' : M, if m' ∈ S then ∑ q : Path, ∑ i : M, ∑ p : Path, Complex.normSq (W (q, m') (p, i)) else 0)
        = ∑ m' : M, if m' ∈ S then (4 : ℝ) else 0 :=
            Finset.sum_congr rfl fun m' _ => by by_cases hm' : m' ∈ S <;> simp [hm', hEach]
      _ = 4 * ((Finset.univ.filter (· ∈ S)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hOutSum : (∑ m' : M, if m' ∈ S then ∑ q : Path, ∑ i : M, if i ∉ S then
      ∑ p : Path, Complex.normSq (W (q, m') (p, i)) else 0 else 0) = 0 := by
    have hSplit : (∑ m' : M, if m' ∈ S then ∑ q : Path, ∑ i : M, ∑ p : Path, Complex.normSq (W (q, m') (p, i)) else 0) =
        (∑ i : M, if i ∈ S then ∑ p : Path, ∑ m' : M, if m' ∈ S then ∑ q : Path, Complex.normSq (W (q, m') (p, i)) else 0 else 0) +
        (∑ m' : M, if m' ∈ S then ∑ q : Path, ∑ i : M, if i ∉ S then ∑ p : Path, Complex.normSq (W (q, m') (p, i)) else 0 else 0) := by
      have hSwap : (∑ i : M, if i ∈ S then ∑ p : Path, ∑ m' : M, if m' ∈ S then ∑ q : Path, Complex.normSq (W (q, m') (p, i)) else 0 else 0) =
          ∑ m' : M, if m' ∈ S then ∑ q : Path, ∑ i : M, if i ∈ S then ∑ p : Path, Complex.normSq (W (q, m') (p, i)) else 0 else 0 := by
        simp only [← Finset.sum_filter]
        trans (∑ i ∈ Finset.univ.filter (· ∈ S), ∑ m' ∈ Finset.univ.filter (· ∈ S),
            ∑ p : Path, ∑ q : Path, Complex.normSq (W (q, m') (p, i)))
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m' _ => ?_
        trans (∑ i ∈ Finset.univ.filter (· ∈ S), ∑ q : Path, ∑ p : Path, Complex.normSq (W (q, m') (p, i)))
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        exact Finset.sum_comm
      rw [hSwap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m' _ => ?_
      by_cases hm' : m' ∈ S
      · simp only [hm', ite_true, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S <;> simp [hi]
      · simp [hm']
    linarith [hColSum, hRowSum, hSplit]
  intro q p m' i hm' hi
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => by
    split_ifs <;> try exact le_rfl
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _]).mp hOutSum m' (Finset.mem_univ m')
  simp only [hm', ite_true] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _]).mp h1 q (Finset.mem_univ q)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by
    split_ifs <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _]).mp h2 i (Finset.mem_univ i)
  simp only [hi, not_false_eq_true, ite_true] at h3
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp h3 p (Finset.mem_univ p)
  exact Complex.normSq_eq_zero.mp h4

/-- **15-Line Universal `V0 ωB V0ᴴ = V1 ωB V1ᴴ` Theorem (`r3_zAControlledB_equal_omegaB`):**
For ANY `W ∈ ctx.G` satisfying `IsZAControlledBShape W S` on `S ⊆ Qubit × B`, whenever `i ∈ S`
splits (`m 0 ≠ m 1`), `IsDiagonalB1 ctx` forces `V 0 * reducedB ω * (V 0)ᴴ = V 1 * reducedB ω * (V 1)ᴴ`! -/
theorem r3_zAControlledB_equal_omegaB (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqA : ∀ b1 b2 : Qubit, ctx.ω.matrix (0, b1) (0, b2) = ctx.ω.matrix (1, b1) (1, b2))
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (S : Set (Qubit × B)) (hShape : IsZAControlledBShape W S)
    (i : Qubit × B) (_hi : i ∈ S)
    (c : Qubit → Qubit) (m : Qubit → Qubit × B) (V : Qubit → CMatrix Qubit Qubit)
    (hmS : ∀ a, m a ∈ S) (hVU : ∀ a, (V a)ᴴ * V a = 1 ∧ V a * (V a)ᴴ = 1)
    (hWi : ∀ a a' b' b m', W ((a', b'), m') ((a, b), i) =
      if a' = c a ∧ m' = m a then V a b' b else 0)
    (hmNe : m 0 ≠ m 1) :
    V 0 * reducedB ctx.ω.matrix * (V 0)ᴴ = V 1 * reducedB ctx.ω.matrix * (V 1)ᴴ := by
  classical
  have hWunit := ctx.hG_unit W hW
  have hBlockOut := unitary_block_diag_of_invariant W hWunit.1 hWunit.2 S hShape.1
  let ωB : CMatrix Qubit Qubit := reducedB ctx.ω.matrix
  have hωB_pd : ωB.PosDef := reducedB_posDef_of_finrank_ge_two ctx.ω (by omega)
  have hω_half : ∀ (a b1 b2 : Qubit), ctx.ω.matrix (a, b1) (a, b2) = (1 / 2 : ℂ) * ωB b1 b2 := by
    intro a b1 b2; simp only [ωB, reducedB, Fin.sum_univ_two]
    fin_cases a
    · change ctx.ω.matrix (0, b1) (0, b2) = (1 / 2 : ℂ) * (ctx.ω.matrix (0, b1) (0, b2) + ctx.ω.matrix (1, b1) (1, b2))
      rw [hωEqA b1 b2]; ring
    · change ctx.ω.matrix (1, b1) (1, b2) = (1 / 2 : ℂ) * (ctx.ω.matrix (0, b1) (0, b2) + ctx.ω.matrix (1, b1) (1, b2))
      rw [hωEqA b1 b2]; ring
  -- Step 1: Find `(a', j)` (`j ∈ S`, `j ≠ i`) hitting `((c 0)', 0, m 0)`!
  let c0' : Qubit := if c 0 = 0 then 1 else 0
  have hc0'_ne : c0' ≠ c 0 := by
    generalize hc0 : c 0 = c0v
    fin_cases c0v <;> simp [c0', hc0]
  have hRowNZ : ∃ (p : Path) (j : Qubit × B), W ((c0', 0), m 0) (p, j) ≠ 0 := by
    by_contra hAll; push_neg at hAll
    have h2 := congrFun (congrFun hWunit.2 ((c0', 0), m 0)) ((c0', 0), m 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at h2
    have hZ : ∑ x : Whole (Qubit × B), W ((c0', 0), m 0) x * star (W ((c0', 0), m 0) x) = 0 := by
      apply Finset.sum_eq_zero; rintro ⟨p, j⟩ _; rw [hAll p j, zero_mul]
    rw [hZ] at h2; norm_num at h2
  obtain ⟨⟨a', b0⟩, j, hWnz⟩ := hRowNZ
  have hjS : j ∈ S := by
    by_contra hjnot; exact hWnz (hBlockOut (c0', 0) (a', b0) (m 0) j (hmS 0) hjnot)
  obtain ⟨cj, mj, Vj, hmjS, hVjU, hWj⟩ := hShape.2 j hjS
  have hcj_eq : cj a' = c0' := by
    by_contra hne; exact hWnz (by rw [hWj, if_neg (fun h => hne h.1.symm)])
  have hmj_eq : mj a' = m 0 := by
    by_contra hne; exact hWnz (by rw [hWj, if_neg (fun h => hne h.2.symm)])
  have hij : i ≠ j := by
    intro heq; subst heq
    have h1 := hWi a' c0' 0 b0 (m 0)
    rw [h1] at hWnz
    fin_cases a'
    · exact hc0'_ne (by by_contra h; exact hWnz (if_neg (fun hp => h hp.1)))
    · exact hmNe (by by_contra h; exact hWnz (if_neg (fun hp => h hp.2)))
  -- Step 2: Evaluate `Tr_M(W * (ω ⊗ E_{i, j}) * Wᴴ) = 0` at `((c 0, b1), (c0', b2))`!
  have hMatFwd := b1_annihilates_matter ctx hB1 W hW i j hij
  let a'' : Qubit := if a' = 0 then 1 else 0
  have ha''_ne : a'' ≠ a' := by fin_cases a' <;> decide
  have hQuA : ∀ x : Qubit, x = a' ∨ x = a'' := fun x => by fin_cases a' <;> fin_cases x <;> simp [a'']
  let ωBlk : Qubit → Qubit → CMatrix Qubit Qubit := fun a1 a2 x y => ctx.ω.matrix (a1, x) (a2, y)
  -- Compute `(W * (ω ⊗ E_{i, j}) * Wᴴ) ((c 0, b1), m') ((c0', b2), m')`:
  have hFwdTerm : ∀ (b1 b2 : Qubit) (m' : Qubit × B),
      (W * (ctx.ω.matrix ⊗ₖ matUnit i j) * Wᴴ) ((c 0, b1), m') ((c0', b2), m') =
        (if m' = m 0 then
          (V 0 * ωBlk 0 a' * (Vj a')ᴴ) b1 b2 else 0) +
        (if m' = m 1 ∧ c 1 = c 0 ∧ mj a'' = m 1 ∧ cj a'' = c0' then
          (V 1 * ωBlk 1 a'' * (Vj a'')ᴴ) b1 b2 else 0) := by
    intro b1 b2 m'
    have hExp : (W * (ctx.ω.matrix ⊗ₖ matUnit i j) * Wᴴ) ((c 0, b1), m') ((c0', b2), m') =
        ∑ p1 : Path, ∑ p2 : Path,
          W ((c 0, b1), m') (p1, i) * ctx.ω.matrix p1 p2 * star (W ((c0', b2), m') (p2, j)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j]
      · have hInn : ∀ p2 : Path,
            (∑ y : Whole (Qubit × B), W ((c 0, b1), m') y *
              (ctx.ω.matrix y.1 p2 * if y.2 = i ∧ j = j then 1 else 0)) *
              star (W ((c0', b2), m') (p2, j)) =
            ∑ p1 : Path, W ((c 0, b1), m') (p1, i) * ctx.ω.matrix p1 p2 *
              star (W ((c0', b2), m') (p2, j)) := by
          intro p2
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
          · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p1 _ => by simp [mul_assoc]
          · intro x _ hx; apply Finset.sum_eq_zero; intro p1 _; simp [hx]
          · intro hmem; exact (hmem (Finset.mem_univ i)).elim
        trans (∑ p2 : Path, ∑ p1 : Path,
          W ((c 0, b1), m') (p1, i) * ctx.ω.matrix p1 p2 * star (W ((c0', b2), m') (p2, j)))
        · exact Finset.sum_congr rfl fun p2 _ => hInn p2
        · exact Finset.sum_comm
      · intro x _ hx; apply Finset.sum_eq_zero; intro p2 _
        have hZ : (∑ y : Whole (Qubit × B), W ((c 0, b1), m') y *
            (ctx.ω.matrix y.1 p2 * if y.2 = i ∧ x = j then 1 else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro y _; simp [hx]
        rw [hZ, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    rw [hExp, Fintype.sum_prod_type, Fin.sum_univ_two]
    -- Split `p1 = (0, x1)` vs `(1, x1)` and `p2 = (a', x2)` vs `(a'', x2)`!
    have hP0 : (∑ x1 : Qubit, ∑ p2 : Path, W ((c 0, b1), m') ((0, x1), i) * ctx.ω.matrix (0, x1) p2 *
        star (W ((c0', b2), m') (p2, j))) =
        if m' = m 0 then (V 0 * ωBlk 0 a' * (Vj a')ᴴ) b1 b2 else 0 := by
      by_cases hm0 : m' = m 0
      · subst hm0; rw [if_pos rfl]
        have hInn : ∀ x1 : Qubit,
            (∑ p2 : Path, W ((c 0, b1), m 0) ((0, x1), i) * ctx.ω.matrix (0, x1) p2 *
              star (W ((c0', b2), m 0) (p2, j))) =
            ∑ x2 : Qubit, V 0 b1 x1 * ctx.ω.matrix (0, x1) (a', x2) * star (Vj a' b2 x2) := by
          intro x1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single a']
          · refine Finset.sum_congr rfl fun x2 _ => by
              rw [hWi, hWj, hcj_eq, hmj_eq, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
          · intro a2 _ ha2; apply Finset.sum_eq_zero; intro x2 _
            -- `W ((c0', b2), m 0) ((a2, x2), j) = 0` since `a2 ≠ a'` would collide with `a'` on `(c0', m 0)`!
            have hZero : W ((c0', b2), m 0) ((a2, x2), j) = 0 := by
              rw [hWj]; split_ifs with hp
              · -- Contradiction with unitarity: both `(a', ·, j)` and `(a2, ·, j)` land on `(c0', m 0)`!
                exfalso
                have hOrth : ∀ b' : Qubit, (Wᴴ * W) ((a', b0), j) ((a2, b'), j) = 0 := by
                  intro b'; rw [hWunit.1, Matrix.one_apply, if_neg (fun h => ha2 (congrArg (fun z => z.1.1) h).symm)]
                have hProd0 : ∀ b' : Qubit, ((Vj a')ᴴ * Vj a2) b0 b' = 0 := by
                  intro b'
                  have h := hOrth b'
                  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (m 0)] at h
                  · rw [Fintype.sum_prod_type, Finset.sum_eq_single c0'] at h
                    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hWj, hcj_eq, hmj_eq, hp.1, hp.2] using h
                    · intro a3 _ ha3; apply Finset.sum_eq_zero; intro b3 _
                      rw [Matrix.conjTranspose_apply, hWj, if_neg (fun h' => ha3 (h'.1.trans hcj_eq)), star_zero, zero_mul]
                    · intro hmem; exact (hmem (Finset.mem_univ c0')).elim
                  · intro m3 _ hm3; apply Finset.sum_eq_zero; intro ⟨a3, b3⟩ _
                    rw [Matrix.conjTranspose_apply, hWj, if_neg (fun h' => hm3 (h'.2.trans hmj_eq)), star_zero, zero_mul]
                  · intro hmem; exact (hmem (Finset.mem_univ (m 0))).elim
                have hU0 : (((Vj a')ᴴ * Vj a2) * ((Vj a2)ᴴ * Vj a')) b0 b0 = 0 := by
                  rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro x _
                  rw [hProd0 x, zero_mul]
                have hU1 : (((Vj a')ᴴ * Vj a2) * ((Vj a2)ᴴ * Vj a')) b0 b0 = 1 := by
                  calc (((Vj a')ᴴ * Vj a2) * ((Vj a2)ᴴ * Vj a')) b0 b0
                      = ((Vj a')ᴴ * (Vj a2 * (Vj a2)ᴴ) * Vj a') b0 b0 := by simp only [Matrix.mul_assoc]
                    _ = ((Vj a')ᴴ * Vj a') b0 b0 := by rw [(hVjU a2).2, Matrix.mul_one]
                    _ = 1 := by rw [(hVjU a').1, Matrix.one_apply_eq]
                rw [hU0] at hU1; norm_num at hU1
              · rfl
            rw [hZero, star_zero, mul_zero]
          · intro hmem; exact (hmem (Finset.mem_univ a')).elim
        simp_rw [hInn]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ωBlk, Finset.sum_mul]
        exact Finset.sum_comm
      · rw [if_neg hm0]; apply Finset.sum_eq_zero; intro x1 _; apply Finset.sum_eq_zero; intro p2 _
        rw [hWi, if_neg (fun h => hm0 h.2), zero_mul, zero_mul]
    have hP1 : (∑ x1 : Qubit, ∑ p2 : Path, W ((c 0, b1), m') ((1, x1), i) * ctx.ω.matrix (1, x1) p2 *
        star (W ((c0', b2), m') (p2, j))) =
        if m' = m 1 ∧ c 1 = c 0 ∧ mj a'' = m 1 ∧ cj a'' = c0' then
          (V 1 * ωBlk 1 a'' * (Vj a'')ᴴ) b1 b2 else 0 := by
      by_cases hAll : m' = m 1 ∧ c 1 = c 0 ∧ mj a'' = m 1 ∧ cj a'' = c0'
      · rcases hAll with ⟨rfl, hc1, hmj1, hcj1⟩
        rw [if_pos ⟨rfl, hc1, hmj1, hcj1⟩]
        have hInn : ∀ x1 : Qubit,
            (∑ p2 : Path, W ((c 0, b1), m 1) ((1, x1), i) * ctx.ω.matrix (1, x1) p2 *
              star (W ((c0', b2), m 1) (p2, j))) =
            ∑ x2 : Qubit, V 1 b1 x1 * ctx.ω.matrix (1, x1) (a'', x2) * star (Vj a'' b2 x2) := by
          intro x1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single a'']
          · refine Finset.sum_congr rfl fun x2 _ => by
              rw [hWi, hWj, hc1, hmj1, hcj1, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
          · intro a2 _ ha2; apply Finset.sum_eq_zero; intro x2 _
            have ha2' : a2 = a' := (hQuA a2).resolve_right ha2
            subst ha2'
            rw [hWj, hmj_eq, if_neg (fun h => hmNe h.2.symm), star_zero, mul_zero]
          · intro hmem; exact (hmem (Finset.mem_univ a'')).elim
        simp_rw [hInn]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ωBlk, Finset.sum_mul]
        exact Finset.sum_comm
      · rw [if_neg hAll]
        apply Finset.sum_eq_zero; intro x1 _; apply Finset.sum_eq_zero; intro ⟨a2, x2⟩ _
        by_cases hLeft : c 0 = c 1 ∧ m' = m 1
        · rcases hLeft with ⟨hc1, rfl⟩
          rcases hQuA a2 with rfl | rfl
          · rw [hWj, hmj_eq, if_neg (fun h => hmNe h.2.symm), star_zero, mul_zero]
          · rw [hWj]
            split_ifs with hRight
            · exact (hAll ⟨rfl, hc1.symm, hRight.2.symm, hRight.1.symm⟩).elim
            · rw [star_zero, mul_zero]
        · rw [hWi, if_neg hLeft, zero_mul, zero_mul]
    rw [hP0, hP1]
  -- Now sum `hFwdTerm` over `m'`!
  have hSumFwd : ∀ b1 b2 : Qubit,
      (V 0 * ωBlk 0 a' * (Vj a')ᴴ) b1 b2 +
      (if c 1 = c 0 ∧ mj a'' = m 1 ∧ cj a'' = c0' then
        (V 1 * ωBlk 1 a'' * (Vj a'')ᴴ) b1 b2 else 0) = 0 := by
    intro b1 b2
    have h0 := congrFun (congrFun hMatFwd (c 0, b1)) (c0', b2)
    simp only [partialTraceRight, Matrix.zero_apply] at h0
    simp_rw [hFwdTerm] at h0
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (m 0)] at h0
    have hS1 : (∑ x : Qubit × B, if x = m 1 ∧ c 1 = c 0 ∧ mj a'' = m 1 ∧ cj a'' = c0' then
        (V 1 * ωBlk 1 a'' * (Vj a'')ᴴ) b1 b2 else 0) =
        if c 1 = c 0 ∧ mj a'' = m 1 ∧ cj a'' = c0' then
          (V 1 * ωBlk 1 a'' * (Vj a'')ᴴ) b1 b2 else 0 := by
      by_cases hC : c 1 = c 0 ∧ mj a'' = m 1 ∧ cj a'' = c0'
      · rw [if_pos hC]; simp [hC]
      · rw [if_neg hC]; simp [hC]
    simpa [hS1] using h0
  -- Because `ωBlk 0 a' ≠ 0`, the `if`-condition MUST hold!
  have hNZ0 : ∃ b1 b2 : Qubit, (V 0 * ωBlk 0 a' * (Vj a')ᴴ) b1 b2 ≠ 0 := by
    have hM0_ne : ωBlk 0 a' ≠ 0 := by
      intro h0
      match a', h0 with
      | 0, h0 =>
        have hTr : Matrix.trace ωB = 1 := trace_reducedB ctx.ω
        have h00 : ωB 0 0 = 0 := by
          have := congrFun (congrFun h0 0) 0
          simp only [ωBlk, Matrix.zero_apply, hω_half] at this
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        have h11 : ωB 1 1 = 0 := by
          have := congrFun (congrFun h0 1) 1
          simp only [ωBlk, Matrix.zero_apply, hω_half] at this
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        simp [Matrix.trace, Fin.sum_univ_two, h00, h11] at hTr
      | 1, h0 =>
        obtain ⟨x1, x2, hne⟩ := r3_omega_offdiag_ne_zero ctx.ω hr3 hωEqA
        exact hne (congrFun (congrFun h0 x1) x2)
    by_contra hAll; push_neg at hAll
    have hProd0 : V 0 * ωBlk 0 a' * (Vj a')ᴴ = 0 := by ext b1 b2; exact hAll b1 b2
    have hM0z : ωBlk 0 a' = 0 := by
      calc ωBlk 0 a' = ((V 0)ᴴ * V 0) * ωBlk 0 a' * ((Vj a')ᴴ * Vj a') := by rw [(hVU 0).1, (hVjU a').1, Matrix.one_mul, Matrix.mul_one]
        _ = (V 0)ᴴ * (V 0 * ωBlk 0 a' * (Vj a')ᴴ) * Vj a' := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hProd0, Matrix.mul_zero, Matrix.zero_mul]
    exact hM0_ne hM0z
  have hPartner : c 1 = c 0 ∧ mj a'' = m 1 ∧ cj a'' = c0' := by
    by_contra hnot
    obtain ⟨b1, b2, hne⟩ := hNZ0
    have h := hSumFwd b1 b2
    rw [if_neg hnot, add_zero] at h
    exact hne h
  rcases hPartner with ⟨hc1, hmj1, hcj1⟩
  -- Step 3: Rule out `a' = 1` using `Tr_M(Wᴴ * (ω ⊗ E_{m 0, m 1}) * W) = 0` at `(0, ·; 1, ·)`!
  have ha'_zero : a' = 0 := by
    by_contra ha'ne
    have ha'1 : a' = 1 := match a', ha'ne with | 0, h => (h rfl).elim | 1, _ => rfl
    have ha''0 : a'' = 0 := by simp [a'', ha'1]
    have hMatAdj := b1_annihilates_matter ctx hB1 Wᴴ (ctx.hG_adj W hW) (m 0) (m 1) hmNe
    rw [Matrix.conjTranspose_conjTranspose] at hMatAdj
    -- In `Wᴴ * (ω ⊗ E_{m 0, m 1}) * W`, ONLY `k = i` contributes to `((0, b1), k; (1, b2), k)`!
    have hOnlyI : ∀ (k : Qubit × B) (b1 b2 : Qubit), k ≠ i →
        (Wᴴ * (ctx.ω.matrix ⊗ₖ matUnit (m 0) (m 1)) * W) ((0, b1), k) ((1, b2), k) = 0 := by
      intro k b1 b2 hki
      -- For `m 0`, the ONLY nonzero entries in column `(·, m 0)` of `Wᴴ` (row `(·, m 0)` of `W`) are
      -- `(0, ·, i)` (at `c 0`) and `(1, ·, j)` (at `c0'`). So `W ((q1, m 0), (0, b1, k)) = 0` for `k ≠ i`!
      have hColZero : ∀ q1 : Path, W (q1, m 0) ((0, b1), k) = 0 := by
        intro ⟨qA, qB⟩
        by_cases hkS : k ∈ S
        · obtain ⟨ck, mk, Vk, _, hVkU, hWk⟩ := hShape.2 k hkS
          rw [hWk]; split_ifs with hp
          · exfalso
            -- Either `qA = c 0` (collides with `(0, ·, i)` on `(c 0, m 0)`) or `qA = c0'` (collides with `(1, ·, j)` on `(c0', m 0)`)!
            have hqSplit : qA = c 0 ∨ qA = c0' := by
              generalize hc0 : c 0 = c0v
              fin_cases c0v <;> fin_cases qA <;> simp [c0', hc0]
            rcases hqSplit with rfl | rfl
            · -- `(Wᴴ * W) ((0, b1), k) ((0, b'), i) = 0` since `k ≠ i`, yet equals `(Vk 0)ᴴ * V 0`!
              have hProd0 : ∀ b' : Qubit, ((Vk 0)ᴴ * V 0) b1 b' = 0 := by
                intro b'
                have h := congrFun (congrFun hWunit.1 ((0, b1), k)) ((0, b'), i)
                rw [Matrix.one_apply, if_neg (fun heq => hki (congrArg Prod.snd heq))] at h
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (m 0)] at h
                · rw [Fintype.sum_prod_type, Finset.sum_eq_single (c 0)] at h
                  · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hWk, hWi, hp.1, hp.2] using h
                  · intro a3 _ ha3; apply Finset.sum_eq_zero; intro b3 _
                    rw [Matrix.conjTranspose_apply, hWk, if_neg (fun h' => ha3 (h'.1.trans hp.1.symm)), star_zero, zero_mul]
                  · intro hmem; exact (hmem (Finset.mem_univ (c 0))).elim
                · intro m3 _ hm3; apply Finset.sum_eq_zero; intro ⟨a3, b3⟩ _
                  rw [Matrix.conjTranspose_apply, hWk, if_neg (fun h' => hm3 (h'.2.trans hp.2.symm)), star_zero, zero_mul]
                · intro hmem; exact (hmem (Finset.mem_univ (m 0))).elim
              have h0 : (((Vk 0)ᴴ * V 0) * ((V 0)ᴴ * Vk 0)) b1 b1 = 0 := by
                rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro x _
                rw [hProd0 x, zero_mul]
              have h1 : (((Vk 0)ᴴ * V 0) * ((V 0)ᴴ * Vk 0)) b1 b1 = 1 := by
                calc (((Vk 0)ᴴ * V 0) * ((V 0)ᴴ * Vk 0)) b1 b1
                    = ((Vk 0)ᴴ * (V 0 * (V 0)ᴴ) * Vk 0) b1 b1 := by simp only [Matrix.mul_assoc]
                  _ = ((Vk 0)ᴴ * Vk 0) b1 b1 := by rw [(hVU 0).2, Matrix.mul_one]
                  _ = 1 := by rw [(hVkU 0).1, Matrix.one_apply_eq]
              rw [h0] at h1; norm_num at h1
            · -- `qA = c0'`: collides with `(1, ·, j)` on `(c0', m 0)` (distinct since `0 ≠ 1`)!
              have hProd0 : ∀ b' : Qubit, ((Vk 0)ᴴ * Vj a') b1 b' = 0 := by
                intro b'
                have h := congrFun (congrFun hWunit.1 ((0, b1), k)) ((a', b'), j)
                rw [Matrix.one_apply, if_neg (fun heq => by
                  have := congrArg (fun z => z.1.1) heq; rw [ha'1] at this; exact qubit_zero_ne_one this)] at h
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (m 0)] at h
                · rw [Fintype.sum_prod_type, Finset.sum_eq_single c0'] at h
                  · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hWk, hWj, hp.1, hp.2, hcj_eq, hmj_eq] using h
                  · intro a3 _ ha3; apply Finset.sum_eq_zero; intro b3 _
                    rw [Matrix.conjTranspose_apply, hWk, if_neg (fun h' => ha3 (h'.1.trans hp.1.symm)), star_zero, zero_mul]
                  · intro hmem; exact (hmem (Finset.mem_univ c0')).elim
                · intro m3 _ hm3; apply Finset.sum_eq_zero; intro ⟨a3, b3⟩ _
                  rw [Matrix.conjTranspose_apply, hWk, if_neg (fun h' => hm3 (h'.2.trans hp.2.symm)), star_zero, zero_mul]
                · intro hmem; exact (hmem (Finset.mem_univ (m 0))).elim
              have h0 : (((Vk 0)ᴴ * Vj a') * ((Vj a')ᴴ * Vk 0)) b1 b1 = 0 := by
                rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro x _
                rw [hProd0 x, zero_mul]
              have h1 : (((Vk 0)ᴴ * Vj a') * ((Vj a')ᴴ * Vk 0)) b1 b1 = 1 := by
                calc (((Vk 0)ᴴ * Vj a') * ((Vj a')ᴴ * Vk 0)) b1 b1
                    = ((Vk 0)ᴴ * (Vj a' * (Vj a')ᴴ) * Vk 0) b1 b1 := by simp only [Matrix.mul_assoc]
                  _ = ((Vk 0)ᴴ * Vk 0) b1 b1 := by rw [(hVjU a').2, Matrix.mul_one]
                  _ = 1 := by rw [(hVkU 0).1, Matrix.one_apply_eq]
              rw [h0] at h1; norm_num at h1
          · rfl
        · exact hBlockOut (qA, qB) (0, b1) (m 0) k (hmS 0) hkS
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit]
      apply Finset.sum_eq_zero; intro x _
      have hZ : ∑ y : Whole (Qubit × B), star (W y ((0, b1), k)) *
          (ctx.ω.matrix y.1 x.1 * if y.2 = m 0 ∧ x.2 = m 1 then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; rintro ⟨q1, m1'⟩ _
        by_cases hm1' : m1' = m 0
        · subst hm1'; rw [hColZero q1, star_zero, zero_mul]
        · simp [hm1']
      rw [hZ, zero_mul]
    -- Therefore `((V 0)ᴴ * ((1/2) ωB) * V 1) b1 b2 = 0` for all `b1, b2`!
    have hV0ωV1 : (V 0)ᴴ * ωB * V 1 = 0 := by
      ext b1 b2
      have h0 := congrFun (congrFun hMatAdj (0, b1)) (1, b2)
      simp only [partialTraceRight, Matrix.zero_apply] at h0
      rw [Finset.sum_eq_single i] at h0
      · -- Evaluate the `i` term: `(1 / 2) * ((V 0)ᴴ * ωB * V 1) b1 b2 = 0`!
        have hTermI : (Wᴴ * (ctx.ω.matrix ⊗ₖ matUnit (m 0) (m 1)) * W) ((0, b1), i) ((1, b2), i) =
            (1 / 2 : ℂ) * ((V 0)ᴴ * ωB * V 1) b1 b2 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit]
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (m 1)]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single (c 0)]
            · have hInn : ∀ x2 : Qubit,
                  (∑ y : Whole (Qubit × B), star (W y ((0, b1), i)) *
                    (ctx.ω.matrix y.1 (c 0, x2) * if y.2 = m 0 ∧ m 1 = m 1 then 1 else 0)) *
                    W ((c 0, x2), m 1) ((1, b2), i) =
                  ∑ x1 : Qubit, star (V 0 x1 b1) * ((1 / 2 : ℂ) * ωB x1 x2) * V 1 x2 b2 := by
                intro x2
                rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (m 0)]
                · rw [Fintype.sum_prod_type, Finset.sum_eq_single (c 0)]
                  · rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun x1 _ => by
                      rw [hWi, hWi, hc1, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩,
                        mul_one, hω_half (c 0) x1 x2]
                  · intro a1 _ ha1; apply Finset.sum_eq_zero; intro x1 _
                    rw [hWi, if_neg (fun h => ha1 h.1), star_zero, zero_mul]
                  · intro hmem; exact (hmem (Finset.mem_univ (c 0))).elim
                · intro m3 _ hm3; apply Finset.sum_eq_zero; intro q1 _; simp [hm3]
                · intro hmem; exact (hmem (Finset.mem_univ (m 0))).elim
              trans (∑ x2 : Qubit, ∑ x1 : Qubit, star (V 0 x1 b1) * ((1 / 2 : ℂ) * ωB x1 x2) * V 1 x2 b2)
              · exact Finset.sum_congr rfl fun x2 _ => hInn x2
              · simp only [Fin.sum_univ_two]
                ring
            · intro a2 _ ha2; apply Finset.sum_eq_zero; intro x2 _
              rw [hWi, hc1, if_neg (fun h => ha2 h.1), mul_zero]
            · intro hmem; exact (hmem (Finset.mem_univ (c 0))).elim
          · intro m3 _ hm3; apply Finset.sum_eq_zero; intro ⟨a2, x2⟩ _
            rw [hWi, if_neg (fun h => hm3 h.2), mul_zero]
          · intro hmem; exact (hmem (Finset.mem_univ (m 1))).elim
        rw [hTermI] at h0
        exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
      · intro k _ hki; exact hOnlyI k b1 b2 hki
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim
    have hωB0 : ωB = 0 := by
      calc ωB = (V 0 * (V 0)ᴴ) * ωB * (V 1 * (V 1)ᴴ) := by rw [(hVU 0).2, (hVU 1).2, Matrix.one_mul, Matrix.mul_one]
        _ = V 0 * ((V 0)ᴴ * ωB * V 1) * (V 1)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hV0ωV1, Matrix.mul_zero, Matrix.zero_mul]
    have hTr := trace_reducedB ctx.ω
    change Matrix.trace ωB = 1 at hTr
    rw [hωB0, Matrix.trace_zero] at hTr; norm_num at hTr
  -- Step 4: With `a' = 0` (`a'' = 1`), `hSumFwd` gives `V 0 * ωB * (Vj 0)ᴴ = - (V 1 * ωB * (Vj 1)ᴴ)`!
  have ha''_one : a'' = 1 := by simp [a'', ha'_zero]
  have hEqNeg : V 0 * ωB * (Vj 0)ᴴ = - (V 1 * ωB * (Vj 1)ᴴ) := by
    ext b1 b2
    have h := hSumFwd b1 b2
    rw [if_pos ⟨hc1, hmj1, hcj1⟩] at h
    have h0 : (V 0 * ωBlk 0 a' * (Vj a')ᴴ) =
        (1 / 2 : ℂ) • (V 0 * ωB * (Vj 0)ᴴ) := by
      rw [ha'_zero]; ext r s
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, ωBlk, hω_half 0, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have h1 : (V 1 * ωBlk 1 a'' * (Vj a'')ᴴ) =
        (1 / 2 : ℂ) • (V 1 * ωB * (Vj 1)ᴴ) := by
      rw [ha''_one]; ext r s
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, ωBlk, hω_half 1, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h0, h1] at h
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at h ⊢
    have hFac : (1 / 2 : ℂ) * ((V 0 * ωB * (Vj 0)ᴴ) b1 b2 + (V 1 * ωB * (Vj 1)ᴴ) b1 b2) = 0 := by
      linear_combination h
    have hAdd := (mul_eq_zero.mp hFac).resolve_left (by norm_num)
    linear_combination hAdd
  -- Square both sides via `X * Xᴴ` and apply `posSemidef_eq_of_sq_eq`!
  have hSqEq : (V 0 * ωB * (V 0)ᴴ) * (V 0 * ωB * (V 0)ᴴ) =
      (V 1 * ωB * (V 1)ᴴ) * (V 1 * ωB * (V 1)ᴴ) := by
    have hL : (V 0 * ωB * (Vj 0)ᴴ) * (V 0 * ωB * (Vj 0)ᴴ)ᴴ =
        (V 0 * ωB * (V 0)ᴴ) * (V 0 * ωB * (V 0)ᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hωB_pd.isHermitian.eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Vj 0)ᴴ (Vj 0), (hVjU 0).1, Matrix.one_mul,
        ← Matrix.mul_assoc (V 0)ᴴ (V 0), (hVU 0).1, Matrix.one_mul]
    have hR : (- (V 1 * ωB * (Vj 1)ᴴ)) * (- (V 1 * ωB * (Vj 1)ᴴ))ᴴ =
        (V 1 * ωB * (V 1)ᴴ) * (V 1 * ωB * (V 1)ᴴ) := by
      simp only [Matrix.conjTranspose_neg, neg_mul, mul_neg, neg_neg,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hωB_pd.isHermitian.eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Vj 1)ᴴ (Vj 1), (hVjU 1).1, Matrix.one_mul,
        ← Matrix.mul_assoc (V 1)ᴴ (V 1), (hVU 1).1, Matrix.one_mul]
    rw [← hL, ← hR, hEqNeg]
  exact posSemidef_eq_of_sq_eq _ _ (hωB_pd.posSemidef.mul_mul_conjTranspose_same (V 0))
    (hωB_pd.posSemidef.mul_mul_conjTranspose_same (V 1)) hSqEq

/-- **10-Line PPT Return of `IsZAControlledBOn`:**
For any `W` satisfying `IsZAControlledBOn ω W S` (unitary `W`) and any `i ∈ S`, the physical-basis
output `Tr_M(W (ω ⊗ |i⟩⟨i|) Wᴴ)` is ALWAYS PPT (`(partialTranspose _).PosSemidef`)! -/
theorem r3_zAControlledB_ppt {M : Type*} [Fintype M] [DecidableEq M]
    (ω : Density Path)
    (hωEqA : ∀ b1 b2 : Qubit, ω.matrix (0, b1) (0, b2) = ω.matrix (1, b1) (1, b2))
    (W : CMatrix (Whole M) (Whole M)) (S : Set M)
    (hInv : IsZAControlledBOn ω.matrix W S)
    (i : M) (hi : i ∈ S) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ω.matrix ⊗ₖ matUnit i i) * Wᴴ))).PosSemidef := by
  obtain ⟨c, m, V, _, hVU, hWi, hEqωB⟩ := hInv.2 i hi
  let ρ : CMatrix Path Path := partialTraceRight (W * (ω.matrix ⊗ₖ matUnit i i) * Wᴴ)
  have hω_half : ∀ (a b1 b2 : Qubit), ω.matrix (a, b1) (a, b2) = (1 / 2 : ℂ) * reducedB ω.matrix b1 b2 := by
    intro a b1 b2; simp only [reducedB, Fin.sum_univ_two]
    fin_cases a
    · change ω.matrix (0, b1) (0, b2) = (1 / 2 : ℂ) * (ω.matrix (0, b1) (0, b2) + ω.matrix (1, b1) (1, b2))
      rw [hωEqA b1 b2]; ring
    · change ω.matrix (1, b1) (1, b2) = (1 / 2 : ℂ) * (ω.matrix (0, b1) (0, b2) + ω.matrix (1, b1) (1, b2))
      rw [hωEqA b1 b2]; ring
  have hMatUnitPSD : (matUnit i i : CMatrix M M).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian]; ext r s; by_cases h1 : r = i <;> by_cases h2 : s = i <;> simp [matUnit, h1, h2],
      fun x => ?_⟩
    have hEq : star x ⬝ᵥ (matUnit i i).mulVec x = star (x i) * x i := by
      simp only [dotProduct, Matrix.mulVec, matUnit, Pi.star_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro hmem; exact (hmem (Finset.mem_univ i)).elim
      · intro j _ hj; simp [hj]
      · intro hmem; exact (hmem (Finset.mem_univ i)).elim
    rw [hEq, mul_comm, complex_mul_star_eq_normSq]
    exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
  have hρPSD : ρ.PosSemidef :=
    partialTraceRight_posSemidef ((ω.positive.kronecker hMatUnitPSD).mul_mul_conjTranspose_same W)
  have hρExpand : ∀ (a1 b1 a2 b2 : Qubit),
      ρ (a1, b1) (a2, b2) =
        ∑ m' : M, ∑ p1 : Path, ∑ p2 : Path,
          W ((a1, b1), m') (p1, i) * ω.matrix p1 p2 * star (W ((a2, b2), m') (p2, i)) := by
    intro a1 b1 a2 b2
    simp only [ρ, partialTraceRight]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
    · have hInn : ∀ p2 : Path,
          (∑ y : Whole M, W ((a1, b1), m') y * (ω.matrix y.1 p2 * if y.2 = i ∧ i = i then 1 else 0)) *
            star (W ((a2, b2), m') (p2, i)) =
          ∑ p1 : Path, W ((a1, b1), m') (p1, i) * ω.matrix p1 p2 * star (W ((a2, b2), m') (p2, i)) := by
        intro p2
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
        · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p1 _ => by simp [mul_assoc]
        · intro x _ hx; apply Finset.sum_eq_zero; intro p1 _; simp [hx]
        · intro hmem; exact (hmem (Finset.mem_univ i)).elim
      trans (∑ p2 : Path, ∑ p1 : Path, W ((a1, b1), m') (p1, i) * ω.matrix p1 p2 * star (W ((a2, b2), m') (p2, i)))
      · exact Finset.sum_congr rfl fun p2 _ => hInn p2
      · exact Finset.sum_comm
    · intro x _ hx; apply Finset.sum_eq_zero; intro p2 _
      have hZ : (∑ y : Whole M, W ((a1, b1), m') y * (ω.matrix y.1 p2 * if y.2 = i ∧ x = i then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero; intro y _; simp [hx]
      rw [hZ, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  by_cases hmEq : m 0 = m 1
  · -- Case 1: `m 0 = m 1`: `ρ` has equal `A`-diagonal blocks (after `UA = 1`)!
    -- Notice `c 0 ≠ c 1`? Even if `c 0 = c 1`, then `ρ` is `|c 0⟩⟨c 0| ⊗ σ` (pure product on A)!
    by_cases hcEq : c 0 = c 1
    · let ψ : Qubit → ℂ := fun a => if a = c 0 then 1 else 0
      let σ : CMatrix Qubit Qubit := fun b1 b2 => ρ (c 0, b1) (c 0, b2)
      have hσPSD : σ.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by rw [Matrix.IsHermitian]; ext b1 b2; exact congrFun (congrFun hρPSD.isHermitian.eq (c 0, b1)) (c 0, b2),
          fun v => ?_⟩
        let x : Path → ℂ := fun p => if p.1 = c 0 then v p.2 else 0
        have hEq : star v ⬝ᵥ σ.mulVec v = star x ⬝ᵥ ρ.mulVec x := by
          symm
          simp only [dotProduct, Matrix.mulVec, σ, x, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (c 0)]
          · refine Finset.sum_congr rfl fun b1 _ => ?_
            simp only [ite_true, Pi.star_apply]; congr 1
            rw [Finset.sum_eq_single (c 0)]
            · simp
            · intro a _ ha; apply Finset.sum_eq_zero; intro b2 _; simp [ha]
            · intro hmem; exact (hmem (Finset.mem_univ (c 0))).elim
          · intro a _ ha; apply Finset.sum_eq_zero; intro b1 _; simp [ha]
          · intro hmem; exact (hmem (Finset.mem_univ (c 0))).elim
        rw [hEq]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρPSD).2 x
      have hρEq : ρ = Matrix.vecMulVec ψ (star ψ) ⊗ₖ σ := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, ψ, σ]
        by_cases h1 : a1 = c 0 <;> by_cases h2 : a2 = c 0
        · subst h1; subst h2; simp
        · simp only [h1, h2, ite_true, ite_false, star_zero, mul_zero, zero_mul]
          rw [hρExpand]; apply Finset.sum_eq_zero; intro m' _; apply Finset.sum_eq_zero; intro p1 _
          apply Finset.sum_eq_zero; intro ⟨a', x2⟩ _
          rw [hWi a', if_neg (fun hp => h2 (hp.1.trans (match a' with | 0 => rfl | 1 => hcEq.symm))), star_zero, mul_zero]
        · simp only [h1, ite_false, zero_mul]
          rw [hρExpand]; apply Finset.sum_eq_zero; intro m' _; apply Finset.sum_eq_zero; intro ⟨a', x1⟩ _
          apply Finset.sum_eq_zero; intro p2 _
          rw [hWi a', if_neg (fun hp => h1 (hp.1.trans (match a' with | 0 => rfl | 1 => hcEq.symm))), zero_mul, zero_mul]
        · simp only [h1, ite_false, zero_mul]
          rw [hρExpand]; apply Finset.sum_eq_zero; intro m' _; apply Finset.sum_eq_zero; intro ⟨a', x1⟩ _
          apply Finset.sum_eq_zero; intro p2 _
          rw [hWi a', if_neg (fun hp => h1 (hp.1.trans (match a' with | 0 => rfl | 1 => hcEq.symm))), zero_mul, zero_mul]
      change (Classification.partialTranspose ρ).PosSemidef
      rw [hρEq]; exact ppt_of_pure_prodA ψ σ hσPSD
    · -- `c 0 ≠ c 1`: diagonal `A`-blocks are `(1/2) V 0 ωB V 0ᴴ` and `(1/2) V 1 ωB V 1ᴴ`, which are EQUAL!
      have hDiag : ∀ a : Qubit, ∀ b1 b2 : Qubit,
          ρ (c a, b1) (c a, b2) = (1 / 2 : ℂ) * (V a * reducedB ω.matrix * (V a)ᴴ) b1 b2 := by
        intro a b1 b2
        rw [hρExpand, Finset.sum_eq_single (m a)]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
          · have hInn : ∀ x1 : Qubit,
                (∑ p2 : Path, W ((c a, b1), m a) ((a, x1), i) * ω.matrix (a, x1) p2 *
                  star (W ((c a, b2), m a) (p2, i))) =
                ∑ x2 : Qubit, V a b1 x1 * ((1 / 2 : ℂ) * reducedB ω.matrix x1 x2) * star (V a b2 x2) := by
              intro x1
              rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
              · refine Finset.sum_congr rfl fun x2 _ => by
                  rw [hWi, hWi, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, hω_half a x1 x2]
              · intro a2 _ ha2; apply Finset.sum_eq_zero; intro x2 _
                have hcne : c a ≠ c a2 := match a, a2, ha2 with
                  | 0, 0, h => (h rfl).elim
                  | 0, 1, _ => hcEq
                  | 1, 0, _ => Ne.symm hcEq
                  | 1, 1, h => (h rfl).elim
                rw [hWi a2, if_neg (fun hp => hcne hp.1), star_zero, mul_zero]
              · intro hmem; exact (hmem (Finset.mem_univ a)).elim
            simp_rw [hInn]
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
            ring
          · intro a1 _ ha1; apply Finset.sum_eq_zero; intro x1 _; apply Finset.sum_eq_zero; intro p2 _
            have hcne : c a ≠ c a1 := match a, a1, ha1 with
              | 0, 0, h => (h rfl).elim
              | 0, 1, _ => hcEq
              | 1, 0, _ => Ne.symm hcEq
              | 1, 1, h => (h rfl).elim
            rw [hWi a1, if_neg (fun hp => hcne hp.1), zero_mul, zero_mul]
          · intro hmem; exact (hmem (Finset.mem_univ a)).elim
        · intro m' _ hm'; apply Finset.sum_eq_zero; intro ⟨a1, x1⟩ _; apply Finset.sum_eq_zero; intro p2 _
          have hmne : m' ≠ m a1 := by
            match a, a1, hm' with
            | 0, 0, h => exact h
            | 0, 1, h => exact hmEq ▸ h
            | 1, 0, h => exact hmEq.symm ▸ h
            | 1, 1, h => exact h
          rw [hWi a1, if_neg (fun hp => hmne hp.2), zero_mul, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ (m a))).elim
      have hEqDiag : ∀ b1 b2 : Qubit, ρ (0, b1) (0, b2) = ρ (1, b1) (1, b2) := by
        intro b1 b2
        have h01 : ρ (c 0, b1) (c 0, b2) = ρ (c 1, b1) (c 1, b2) := by
          rw [hDiag 0, hDiag 1, hEqωB]
        match h : c 0, h' : c 1 with
        | 0, 0 => exact (hcEq (h.trans h'.symm)).elim
        | 0, 1 => simpa [h, h'] using h01
        | 1, 0 => simpa [h, h'] using h01.symm
        | 1, 1 => exact (hcEq (h.trans h'.symm)).elim
      exact ppt_of_equal_diag_blocks_localA ρ hρPSD 1 (by simp) (by simp)
        (by intro b1 b2; simpa using hEqDiag b1 b2)
  · -- Case 2: `m 0 ≠ m 1`: `ρ = |c 0⟩⟨c 0| ⊗ (1/2) V 0 ωB V 0ᴴ + |c 1⟩⟨c 1| ⊗ (1/2) V 1 ωB V 1ᴴ`!
    let ψ0 : Qubit → ℂ := fun a => if a = c 0 then 1 else 0
    let ψ1 : Qubit → ℂ := fun a => if a = c 1 then 1 else 0
    let σ0 : CMatrix Qubit Qubit := (1 / 2 : ℂ) • (V 0 * reducedB ω.matrix * (V 0)ᴴ)
    let σ1 : CMatrix Qubit Qubit := (1 / 2 : ℂ) • (V 1 * reducedB ω.matrix * (V 1)ᴴ)
    have hωB_psd : (reducedB ω.matrix).PosSemidef := by
      have h := reducedA_posSemidef (ω.reindex (Equiv.prodComm Qubit Qubit))
      have hEq : reducedA (ω.reindex (Equiv.prodComm Qubit Qubit)).matrix = reducedB ω.matrix := by
        ext b1 b2; simp [reducedA, reducedB, Density.reindex, Matrix.submatrix_apply]
      rwa [hEq] at h
    have hHalfNonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
    have hσ0 : σ0.PosSemidef := by
      have hsm := (hωB_psd.mul_mul_conjTranspose_same (V 0)).smul hHalfNonneg
      have hEq : σ0 = (1 / 2 : ℝ) • (V 0 * reducedB ω.matrix * (V 0)ᴴ) := by
        ext r s; simp [σ0, Complex.real_smul]
      rwa [hEq]
    have hσ1 : σ1.PosSemidef := by
      have hsm := (hωB_psd.mul_mul_conjTranspose_same (V 1)).smul hHalfNonneg
      have hEq : σ1 = (1 / 2 : ℝ) • (V 1 * reducedB ω.matrix * (V 1)ᴴ) := by
        ext r s; simp [σ1, Complex.real_smul]
      rwa [hEq]
    have hρSum : ρ = Matrix.vecMulVec ψ0 (star ψ0) ⊗ₖ σ0 + Matrix.vecMulVec ψ1 (star ψ1) ⊗ₖ σ1 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      rw [hρExpand, ← Finset.sum_erase_add _ _ (Finset.mem_univ (m 1)),
        ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hmEq, Finset.mem_univ (m 0)⟩)]
      have hRest : ∑ m' ∈ (Finset.univ.erase (m 1)).erase (m 0), ∑ p1 : Path, ∑ p2 : Path,
          W ((a1, b1), m') (p1, i) * ω.matrix p1 p2 * star (W ((a2, b2), m') (p2, i)) = 0 := by
        apply Finset.sum_eq_zero; intro m' hm'
        have h0' : m' ≠ m 0 := (Finset.mem_erase.mp hm').1
        have h1' : m' ≠ m 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm').2).1
        apply Finset.sum_eq_zero; intro ⟨a, x1⟩ _; apply Finset.sum_eq_zero; intro p2 _
        have hne : m' ≠ m a := match a with | 0 => h0' | 1 => h1'
        rw [hWi a, if_neg (fun hp => hne hp.2), zero_mul, zero_mul]
      rw [hRest, zero_add]
      have hT0 : (∑ p1 : Path, ∑ p2 : Path,
          W ((a1, b1), m 0) (p1, i) * ω.matrix p1 p2 * star (W ((a2, b2), m 0) (p2, i))) =
          (Matrix.vecMulVec ψ0 (star ψ0) ⊗ₖ σ0) (a1, b1) (a2, b2) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single 0]
        · by_cases h1 : a1 = c 0 <;> by_cases h2 : a2 = c 0
          · subst h1; subst h2
            have hInn : ∀ x1 : Qubit,
                (∑ p2 : Path, W ((c 0, b1), m 0) ((0, x1), i) * ω.matrix (0, x1) p2 *
                  star (W ((c 0, b2), m 0) (p2, i))) =
                ∑ x2 : Qubit, V 0 b1 x1 * ((1 / 2 : ℂ) * reducedB ω.matrix x1 x2) * star (V 0 b2 x2) := by
              intro x1
              rw [Fintype.sum_prod_type, Finset.sum_eq_single 0]
              · refine Finset.sum_congr rfl fun x2 _ => by
                  rw [hWi 0, hWi 0, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, hω_half 0 x1 x2]
              · intro a' _ ha'; apply Finset.sum_eq_zero; intro x2 _
                have ha'1 : a' = 1 := match a', ha' with | 0, h => (h rfl).elim | 1, _ => rfl
                subst ha'1; rw [hWi 1, if_neg (fun hp => hmEq hp.2), star_zero, mul_zero]
              · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
            simp_rw [hInn]
            simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, ψ0, σ0,
              ite_true, star_one, mul_one, one_mul, Matrix.smul_apply, smul_eq_mul,
              Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
            ring
          · simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, ψ0, h1, h2,
              ite_true, ite_false, star_zero, mul_zero, zero_mul]
            apply Finset.sum_eq_zero; intro x1 _; apply Finset.sum_eq_zero; intro ⟨a', x2⟩ _
            match a' with
            | 0 => rw [hWi 0 a2, if_neg (fun hp => h2 hp.1), star_zero, mul_zero]
            | 1 => rw [hWi 1 a2, if_neg (fun hp => hmEq hp.2), star_zero, mul_zero]
          · simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, ψ0, h1,
              ite_false, zero_mul]
            apply Finset.sum_eq_zero; intro x1 _; apply Finset.sum_eq_zero; intro p2 _
            rw [hWi 0, if_neg (fun hp => h1 hp.1), zero_mul, zero_mul]
          · simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, ψ0, h1,
              ite_false, zero_mul]
            apply Finset.sum_eq_zero; intro x1 _; apply Finset.sum_eq_zero; intro p2 _
            rw [hWi 0, if_neg (fun hp => h1 hp.1), zero_mul, zero_mul]
        · intro a' _ ha'; apply Finset.sum_eq_zero; intro x1 _; apply Finset.sum_eq_zero; intro p2 _
          have ha'1 : a' = 1 := match a', ha' with | 0, h => (h rfl).elim | 1, _ => rfl
          subst ha'1; rw [hWi 1, if_neg (fun hp => hmEq hp.2), zero_mul, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
      have hT1 : (∑ p1 : Path, ∑ p2 : Path,
          W ((a1, b1), m 1) (p1, i) * ω.matrix p1 p2 * star (W ((a2, b2), m 1) (p2, i))) =
          (Matrix.vecMulVec ψ1 (star ψ1) ⊗ₖ σ1) (a1, b1) (a2, b2) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single 1]
        · by_cases h1 : a1 = c 1 <;> by_cases h2 : a2 = c 1
          · subst h1; subst h2
            have hInn : ∀ x1 : Qubit,
                (∑ p2 : Path, W ((c 1, b1), m 1) ((1, x1), i) * ω.matrix (1, x1) p2 *
                  star (W ((c 1, b2), m 1) (p2, i))) =
                ∑ x2 : Qubit, V 1 b1 x1 * ((1 / 2 : ℂ) * reducedB ω.matrix x1 x2) * star (V 1 b2 x2) := by
              intro x1
              rw [Fintype.sum_prod_type, Finset.sum_eq_single 1]
              · refine Finset.sum_congr rfl fun x2 _ => by
                  rw [hWi 1, hWi 1, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, hω_half 1 x1 x2]
              · intro a' _ ha'; apply Finset.sum_eq_zero; intro x2 _
                have ha'0 : a' = 0 := match a', ha' with | 0, _ => rfl | 1, h => (h rfl).elim
                subst ha'0; rw [hWi 0, if_neg (fun hp => hmEq hp.2.symm), star_zero, mul_zero]
              · intro hmem; exact (hmem (Finset.mem_univ 1)).elim
            simp_rw [hInn]
            simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, ψ1, σ1,
              ite_true, star_one, mul_one, one_mul, Matrix.smul_apply, smul_eq_mul,
              Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
            ring
          · simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, ψ1, h1, h2,
              ite_true, ite_false, star_zero, mul_zero, zero_mul]
            apply Finset.sum_eq_zero; intro x1 _; apply Finset.sum_eq_zero; intro ⟨a', x2⟩ _
            match a' with
            | 0 => rw [hWi 0 a2, if_neg (fun hp => hmEq hp.2.symm), star_zero, mul_zero]
            | 1 => rw [hWi 1 a2, if_neg (fun hp => h2 hp.1), star_zero, mul_zero]
          · simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, ψ1, h1,
              ite_false, zero_mul]
            apply Finset.sum_eq_zero; intro x1 _; apply Finset.sum_eq_zero; intro p2 _
            rw [hWi 1, if_neg (fun hp => h1 hp.1), zero_mul, zero_mul]
          · simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, ψ1, h1,
              ite_false, zero_mul]
            apply Finset.sum_eq_zero; intro x1 _; apply Finset.sum_eq_zero; intro p2 _
            rw [hWi 1, if_neg (fun hp => h1 hp.1), zero_mul, zero_mul]
        · intro a' _ ha'; apply Finset.sum_eq_zero; intro x1 _; apply Finset.sum_eq_zero; intro p2 _
          have ha'0 : a' = 0 := match a', ha' with | 0, _ => rfl | 1, h => (h rfl).elim
          subst ha'0; rw [hWi 0, if_neg (fun hp => hmEq hp.2.symm), zero_mul, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ 1)).elim
      simp only [Matrix.add_apply, hT0, hT1]
    change (Classification.partialTranspose ρ).PosSemidef
    rw [hρSum]
    have hPTAdd : Classification.partialTranspose
        (Matrix.vecMulVec ψ0 (star ψ0) ⊗ₖ σ0 + Matrix.vecMulVec ψ1 (star ψ1) ⊗ₖ σ1) =
        Classification.partialTranspose (Matrix.vecMulVec ψ0 (star ψ0) ⊗ₖ σ0) +
        Classification.partialTranspose (Matrix.vecMulVec ψ1 (star ψ1) ⊗ₖ σ1) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Classification.partialTranspose]
    rw [hPTAdd]
    exact (ppt_of_pure_prodA ψ0 σ0 hσ0).add (ppt_of_pure_prodA ψ1 σ1 hσ1)

/-! #### Section 3B.4 Part 2A: Connected Components & Cases 1–3 (`BlockMonomial`, `EquatorA–TiltedB`, `TiltedA–EquatorB`) -/

theorem localLiftB_mul {M : Type*} [Fintype M] [DecidableEq M]
    (X Y : CMatrix (Qubit × M) (Qubit × M)) :
    localLiftB (X * Y) = localLiftB X * localLiftB Y := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  rw [localLiftB_apply]
  by_cases ha : a1 = a2
  · subst ha
    rw [if_pos rfl, one_mul, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    symm
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
    · refine Finset.sum_congr rfl fun b' _ => by simp [localLiftB_apply]
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; simp [localLiftB_apply, Ne.symm ha']
    · intro h; exact (h (Finset.mem_univ a1)).elim
  · rw [if_neg ha, zero_mul]
    symm; apply Finset.sum_eq_zero; intro m' _; apply Finset.sum_eq_zero; intro ⟨a', b'⟩ _
    by_cases h1 : a1 = a'
    · subst h1; simp [localLiftB_apply, ha]
    · simp [localLiftB_apply, h1]

theorem localLiftB_conjTranspose {M : Type*} [Fintype M] [DecidableEq M]
    (X : CMatrix (Qubit × M) (Qubit × M)) :
    localLiftB Xᴴ = (localLiftB X)ᴴ := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [localLiftB_apply, Matrix.conjTranspose_apply]
  by_cases ha : a1 = a2
  · subst ha; simp
  · simp [ha, Ne.symm ha]

theorem localLiftB_unitary {M : Type*} [Fintype M] [DecidableEq M]
    (h : CMatrix (Qubit × M) (Qubit × M))
    (hU : (localLiftB h)ᴴ * localLiftB h = 1) :
    hᴴ * h = 1 ∧ h * hᴴ = 1 := by
  have h1 : hᴴ * h = 1 := by
    ext ⟨b1, m1⟩ ⟨b2, m2⟩
    have hEq := congrFun (congrFun hU ((0, b1), m1)) ((0, b2), m2)
    rw [← localLiftB_conjTranspose, ← localLiftB_mul] at hEq
    simpa [localLiftB_apply, Matrix.one_apply] using hEq
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

theorem swapWholeMatrix_localLiftA {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) :
    swapWholeMatrix (localLiftA g) = localLiftB g := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp [swapWholeMatrix, swapWholeEquiv, localLiftA_apply, localLiftB_apply]

theorem swapWholeMatrix_localLiftB {M : Type*} [Fintype M] [DecidableEq M]
    (h : CMatrix (Qubit × M) (Qubit × M)) :
    swapWholeMatrix (localLiftB h) = localLiftA h := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp [swapWholeMatrix, swapWholeEquiv, localLiftA_apply, localLiftB_apply]

/-- One-step connectivity on `Qubit × B` induced by all local generators `localLiftA g, localLiftB h ∈ ctx.G`. -/
def LinkStep (ctx : QuantumContext B) (m1 m2 : Qubit × B) : Prop :=
  (∃ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
    localLiftA g ∈ ctx.G ∧ ∃ c a : Qubit, g (c, m2) (a, m1) ≠ 0) ∨
  (∃ h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
    localLiftB h ∈ ctx.G ∧ ∃ d b : Qubit, h (d, m2) (b, m1) ≠ 0)

theorem linkStep_symm (ctx : QuantumContext B) {m1 m2 : Qubit × B}
    (h : LinkStep ctx m1 m2) : LinkStep ctx m2 m1 := by
  rcases h with ⟨g, hg, c, a, hnz⟩ | ⟨hB, hh, d, b, hnz⟩
  · left
    refine ⟨gᴴ, by rw [localLiftA_conjTranspose]; exact ctx.hG_adj _ hg, a, c, ?_⟩
    simpa [Matrix.conjTranspose_apply] using hnz
  · right
    refine ⟨hBᴴ, by rw [localLiftB_conjTranspose]; exact ctx.hG_adj _ hh, b, d, ?_⟩
    simpa [Matrix.conjTranspose_apply] using hnz

/-- Connected component of `i0` under `LinkStep ctx`. -/
def InComp (ctx : QuantumContext B) (i0 m : Qubit × B) : Prop :=
  Relation.ReflTransGen (LinkStep ctx) i0 m

theorem inComp_refl (ctx : QuantumContext B) (i0 : Qubit × B) : InComp ctx i0 i0 :=
  Relation.ReflTransGen.refl

theorem inComp_trans (ctx : QuantumContext B) {x y z : Qubit × B}
    (h1 : InComp ctx x y) (h2 : InComp ctx y z) : InComp ctx x z :=
  Relation.ReflTransGen.trans h1 h2

theorem inComp_symm (ctx : QuantumContext B) {x y : Qubit × B}
    (h : InComp ctx x y) : InComp ctx y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (linkStep_symm ctx hstep) ih

theorem localLiftA_preserves_comp (ctx : QuantumContext B) (i0 : Qubit × B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (q p : Path) (m' i : Qubit × B) (hi : InComp ctx i0 i) (hm' : ¬ InComp ctx i0 m') :
    localLiftA g (q, m') (p, i) = 0 := by
  rcases q with ⟨c, b'⟩; rcases p with ⟨a, b⟩
  rw [localLiftA_apply]
  split_ifs with hb
  · rw [one_mul]; by_contra hnz
    exact hm' (inComp_trans ctx hi (Relation.ReflTransGen.single (Or.inl ⟨g, hg, c, a, hnz⟩)))
  · rw [zero_mul]

theorem localLiftB_preserves_comp (ctx : QuantumContext B) (i0 : Qubit × B)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (q p : Path) (m' i : Qubit × B) (hi : InComp ctx i0 i) (hm' : ¬ InComp ctx i0 m') :
    localLiftB h (q, m') (p, i) = 0 := by
  rcases q with ⟨a', d⟩; rcases p with ⟨a, b⟩
  rw [localLiftB_apply]
  split_ifs with ha
  · rw [one_mul]; by_contra hnz
    exact hm' (inComp_trans ctx hi (Relation.ReflTransGen.single (Or.inr ⟨h, hh, d, b, hnz⟩)))
  · rw [zero_mul]

theorem localCircuit_preserves_comp (ctx : QuantumContext B) (i0 : Qubit × B)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    ∀ q p m' i, InComp ctx i0 i → ¬ InComp ctx i0 m' →
      localCircuit word (q, m') (p, i) = 0 := by
  induction word using List.reverseRecOn with
  | nil =>
    intro q p m' i hi hm'
    simp only [localCircuit, Matrix.one_apply]
    exact if_neg (fun heq => by have hm : m' = i := congrArg Prod.snd heq; exact hm' (hm ▸ hi))
  | append_singleton u l ih =>
    have hu : ∀ x ∈ u, x.toMatrix ∈ ctx.G := fun x hx => hWord x (List.mem_append_left [l] hx)
    have hl : l.toMatrix ∈ ctx.G := hWord l (List.mem_append_right u List.mem_cons_self)
    have hPresL : ∀ q p m' i, InComp ctx i0 i → ¬ InComp ctx i0 m' → l.toMatrix (q, m') (p, i) = 0 := by
      cases l with
      | siteA g => exact localLiftA_preserves_comp ctx i0 g hl
      | siteB h => exact localLiftB_preserves_comp ctx i0 h hl
    intro q p m' i hi hm'
    rw [localCircuit_append]
    have hL1 : localCircuit [l] = l.toMatrix := by simp [localCircuit]
    rw [hL1, Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro m2 _
    by_cases hm2 : InComp ctx i0 m2
    · rw [hPresL q r m' m2 hm2 hm', zero_mul]
    · rw [ih hu r p m2 i hi hm2, mul_zero]

/-- **Case 1 (Pure Type-M Component):** If every `localLiftA g ∈ ctx.G` and `localLiftB h ∈ ctx.G`
is Type-M (block-monomial) on component `C = {m | InComp ctx i0 m}`, then `localCircuit word` acts
on `i0` as a single product unitary `UA ⊗ UB` at a single output label `mOut ∈ C`, hence PPT! -/
theorem r3_blockMonomial_on_comp_ppt (ctx : QuantumContext B) (i0 : Qubit × B)
    (hNoA : ∀ g, localLiftA g ∈ ctx.G → ∀ m, InComp ctx i0 m →
      ∃ (m' : Qubit × B) (U : CMatrix Qubit Qubit), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        ∀ a c m1, g (c, m1) (a, m) = if m1 = m' then U c a else 0)
    (hNoB : ∀ h, localLiftB h ∈ ctx.G → ∀ m, InComp ctx i0 m →
      ∃ (m' : Qubit × B) (V : CMatrix Qubit Qubit), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
        ∀ b d m1, h (d, m1) (b, m) = if m1 = m' then V d b else 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit i0 i0) *
        (localCircuit word)ᴴ))).PosSemidef := by
  have hSingle : ∃ (mOut : Qubit × B) (UA UB : CMatrix Qubit Qubit),
      InComp ctx i0 mOut ∧
      UAᴴ * UA = 1 ∧ UA * UAᴴ = 1 ∧ UBᴴ * UB = 1 ∧ UB * UBᴴ = 1 ∧
      ∀ q p m', localCircuit word (q, m') (p, i0) = if m' = mOut then (UA ⊗ₖ UB) q p else 0 := by
    induction word using List.reverseRecOn with
    | nil =>
      refine ⟨i0, 1, 1, inComp_refl ctx i0, by simp, by simp, by simp, by simp, ?_⟩
      intro ⟨a', b'⟩ ⟨a, b⟩ m'
      simp only [localCircuit, Matrix.one_apply, Matrix.kroneckerMap_apply]
      by_cases hm' : m' = i0
      · subst hm'; by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb]
      · simp [hm']
    | append_singleton u l ih =>
      have hu : ∀ x ∈ u, x.toMatrix ∈ ctx.G := fun x hx => hWord x (List.mem_append_left [l] hx)
      have hl : l.toMatrix ∈ ctx.G := hWord l (List.mem_append_right u List.mem_cons_self)
      obtain ⟨m1, UA, UB, hm1C, hUA1, hUA2, hUB1, hUB2, hU⟩ := ih hu
      have hL1 : localCircuit [l] = l.toMatrix := by simp [localCircuit]
      cases l with
      | siteA g =>
        obtain ⟨m2, U2, hU2_1, hU2_2, hg⟩ := hNoA g hl m1 hm1C
        have hm2C : InComp ctx i0 m2 := by
          have hnz : ∃ c a, g (c, m2) (a, m1) ≠ 0 := by
            by_contra hAll; push_neg at hAll
            have h0 := congrFun (congrFun hU2_1 0) 0
            rw [Matrix.mul_apply, Fin.sum_univ_two] at h0
            have hz0 : U2 0 0 = 0 := by simpa [hg] using hAll 0 0
            have hz1 : U2 1 0 = 0 := by simpa [hg] using hAll 1 0
            simp [Matrix.conjTranspose_apply, hz0, hz1] at h0
          obtain ⟨c, a, hca⟩ := hnz
          exact inComp_trans ctx hm1C (Relation.ReflTransGen.single (Or.inl ⟨g, hl, c, a, hca⟩))
        refine ⟨m2, U2 * UA, UB, hm2C,
          by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U2ᴴ, hU2_1, Matrix.one_mul, hUA1],
          by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UA, hUA2, Matrix.one_mul, hU2_2],
          hUB1, hUB2, ?_⟩
        intro ⟨c, d⟩ ⟨a, b⟩ m'
        rw [localCircuit_append, hL1, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm,
          Finset.sum_eq_single m1]
        · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single d]
          · simp only [LocalLetter.toMatrix, localLiftA_apply, ite_true, hg, hU,
              Matrix.kroneckerMap_apply, Matrix.mul_apply]
            by_cases hm' : m' = m2
            · subst hm'; simp only [ite_true, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => by ring
            · simp [hm']
          · intro b' _ hb'; apply Finset.sum_eq_zero; intro a' _
            simp [LocalLetter.toMatrix, localLiftA_apply, Ne.symm hb']
          · intro hmem; exact (hmem (Finset.mem_univ d)).elim
        · intro mx _ hmx; apply Finset.sum_eq_zero; intro r _; rw [hU, if_neg hmx, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ m1)).elim
      | siteB h =>
        obtain ⟨m2, V2, hV2_1, hV2_2, hh⟩ := hNoB h hl m1 hm1C
        have hm2C : InComp ctx i0 m2 := by
          have hnz : ∃ d b, h (d, m2) (b, m1) ≠ 0 := by
            by_contra hAll; push_neg at hAll
            have h0 := congrFun (congrFun hV2_1 0) 0
            rw [Matrix.mul_apply, Fin.sum_univ_two] at h0
            have hz0 : V2 0 0 = 0 := by simpa [hh] using hAll 0 0
            have hz1 : V2 1 0 = 0 := by simpa [hh] using hAll 1 0
            simp [Matrix.conjTranspose_apply, hz0, hz1] at h0
          obtain ⟨d, b, hdb⟩ := hnz
          exact inComp_trans ctx hm1C (Relation.ReflTransGen.single (Or.inr ⟨h, hl, d, b, hdb⟩))
        refine ⟨m2, UA, V2 * UB, hm2C, hUA1, hUA2,
          by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V2ᴴ, hV2_1, Matrix.one_mul, hUB1],
          by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UB, hUB2, Matrix.one_mul, hV2_2],
          ?_⟩
        intro ⟨c, d⟩ ⟨a, b⟩ m'
        rw [localCircuit_append, hL1, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm,
          Finset.sum_eq_single m1]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
          · simp only [LocalLetter.toMatrix, localLiftB_apply, ite_true, hh, hU,
              Matrix.kroneckerMap_apply, Matrix.mul_apply]
            by_cases hm' : m' = m2
            · subst hm'; simp only [ite_true, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
            · simp [hm']
          · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _
            simp [LocalLetter.toMatrix, localLiftB_apply, Ne.symm ha']
          · intro hmem; exact (hmem (Finset.mem_univ c)).elim
        · intro mx _ hmx; apply Finset.sum_eq_zero; intro r _; rw [hU, if_neg hmx, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ m1)).elim
  obtain ⟨mOut, UA, UB, _, _, _, _, _, hW⟩ := hSingle
  have hOut : partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit i0 i0) * (localCircuit word)ᴴ) =
      (UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ := by
    ext q1 q2
    simp only [partialTraceRight]
    rw [Finset.sum_eq_single mOut]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i0]
      · refine Finset.sum_congr rfl fun p2 _ => ?_
        congr 1
        · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i0]
          · refine Finset.sum_congr rfl fun p1 _ => by
              rw [hW q1 p1 mOut, if_pos rfl]
              simp only [Matrix.kroneckerMap_apply, matUnit, ite_true, and_self, mul_one]
          · intro m1 _ hm1; apply Finset.sum_eq_zero; intro p1 _
            simp [Matrix.kroneckerMap_apply, matUnit, hm1]
          · intro hmem; exact (hmem (Finset.mem_univ i0)).elim
        · congr 1; rw [hW q2 p2 mOut, if_pos rfl]
      · intro m2 _ hm2; apply Finset.sum_eq_zero; intro p2 _
        have hZ : ∑ y : Whole (Qubit × B), localCircuit word (q1, mOut) y *
            (ctx.ω.matrix ⊗ₖ matUnit i0 i0) y (p2, m2) = 0 := by
          apply Finset.sum_eq_zero; intro y _
          simp [Matrix.kroneckerMap_apply, matUnit, hm2]
        rw [hZ, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ i0)).elim
    · intro m' _ hm'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit]
      apply Finset.sum_eq_zero; intro x _
      have hZ : ∑ y : Whole (Qubit × B), localCircuit word (q1, m') y *
          (ctx.ω.matrix y.1 x.1 * if y.2 = i0 ∧ x.2 = i0 then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro ⟨p1, m1⟩ _
        by_cases h1 : m1 = i0
        · subst h1; rw [hW q1 p1 m', if_neg hm', zero_mul]
        · simp [h1]
      rw [hZ, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ mOut)).elim
  rw [hOut]
  exact partialTranspose_conj_local_posSemidef UA UB ctx.ω.matrix
    (isPSDProductSum_ppt (isPSDProductSum_of_separable ctx.hSep))

/-- Helper for Case 2: if `g0` is Type-A on `{m0, m0'} → {k0, k1}` and `W_fwd ∈ ctx.G` maps `m0`
as a singleton `Ui` to `m'` while mapping `(0, ·, m0')` to `q0` and `(1, ·, m0')` to `q1` with `q0 ≠ q1`,
then `IsDiagonalB1 ctx` gives `False` on `(localLiftA g0 * W_fwdᴴ)ᴴ` and `E_{k0, k1}`! -/
private theorem r3_case2_disjoint_kill (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (_hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqA : ∀ b1 b2 : Qubit, ctx.ω.matrix (0, b1) (0, b2) = ctx.ω.matrix (1, b1) (1, b2))
    (g0 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg0 : localLiftA g0 ∈ ctx.G)
    (W_fwd : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W_fwd ∈ ctx.G)
    (m0 m0' k0 k1 m' q0 q1 : Qubit × B) (hk01 : k0 ≠ k1) (hq01 : q0 ≠ q1)
    (s : Qubit) (α β γ δ : ℂ) (hα : star α * α = 1) (hβ : star β * β = 1)
    (hg_m0_0 : ∀ c m1, g0 (c, m1) (0, m0) = if c = s ∧ m1 = k0 then α else 0)
    (hg_m0_1 : ∀ c m1, g0 (c, m1) (1, m0) = if c = s ∧ m1 = k1 then β else 0)
    (hg_m0'_0 : ∀ c m1, g0 (c, m1) (0, m0') = if c ≠ s ∧ m1 = k0 then γ else 0)
    (hg_m0'_1 : ∀ c m1, g0 (c, m1) (1, m0') = if c ≠ s ∧ m1 = k1 then δ else 0)
    (hg_row_k0 : ∀ c a m1, m1 ≠ m0 → m1 ≠ m0' → g0 (c, k0) (a, m1) = 0)
    (hg_row_k1 : ∀ c a m1, m1 ≠ m0 → m1 ≠ m0' → g0 (c, k1) (a, m1) = 0)
    (Ui : CMatrix Path Path) (hUi1 : Uiᴴ * Ui = 1) (hUi2 : Ui * Uiᴴ = 1)
    (hW_m0 : ∀ q p m1, W_fwd (q, m1) (p, m0) = if m1 = m' then Ui q p else 0)
    (hW_m0'_0 : ∀ q b m1, m1 ≠ q0 → W_fwd (q, m1) ((0, b), m0') = 0)
    (hW_m0'_1 : ∀ q b m1, m1 ≠ q1 → W_fwd (q, m1) ((1, b), m0') = 0) : False := by
  let Q : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := W_fwd * (localLiftA g0)ᴴ
  have hQ : Q ∈ ctx.G := ctx.hG_mul _ hW _ (ctx.hG_adj _ hg0)
  have hMat := b1_annihilates_matter ctx hB1 Q hQ k0 k1 hk01
  have hWunit := ctx.hG_unit W_fwd hW
  have hα_ne : α ≠ 0 := fun h => by simp [h] at hα
  have hβ_ne : β ≠ 0 := fun h => by simp [h] at hβ
  -- Row `m'` of `W_fwd` is supported ONLY on column `m0` (unitarity of `W_fwd` and `Ui`)!
  have hRowM' : ∀ q p m1, m1 ≠ m0 → W_fwd (q, m') (p, m1) = 0 := by
    intro q p m1 hm1
    have hOrth : ∀ p' : Path, (W_fwdᴴ * W_fwd) (p', m0) (p, m1) = 0 := by
      intro p'; rw [hWunit.1, Matrix.one_apply, if_neg (fun heq => hm1 (congrArg Prod.snd heq).symm)]
    have hSum : ∀ p' : Path, ∑ r : Path, Uiᴴ p' r * W_fwd (r, m') (p, m1) = 0 := by
      intro p'
      have h := hOrth p'
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m'] at h
      · simpa [Matrix.conjTranspose_apply, hW_m0] using h
      · intro mx _ hmx; apply Finset.sum_eq_zero; intro r _
        rw [Matrix.conjTranspose_apply, hW_m0, if_neg hmx, star_zero, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ m')).elim
    calc W_fwd (q, m') (p, m1)
        = ∑ r : Path, (1 : CMatrix Path Path) q r * W_fwd (r, m') (p, m1) := by simp [Matrix.one_apply]
      _ = ∑ r : Path, (Ui * Uiᴴ) q r * W_fwd (r, m') (p, m1) := by rw [hUi2]
      _ = ∑ p' : Path, Ui q p' * (∑ r : Path, Uiᴴ p' r * W_fwd (r, m') (p, m1)) := by
            simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by simp_rw [hSum, mul_zero, Finset.sum_const_zero]
  -- Evaluate `Q (q, k) (p, k0)` and `Q (q, k) (p, k1)`:
  have hQ_k0 : ∀ (q : Path) (k : Qubit × B) (c b : Qubit),
      Q (q, k) ((c, b), k0) =
        (if c = s ∧ k = m' then star α * Ui q (0, b) else 0) +
        (if c ≠ s ∧ k = q0 then star γ * W_fwd (q, q0) ((0, b), m0') else 0) := by
    intro q k c b
    simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    -- Only `m1 ∈ {m0, m0'}` can have `g0 (c, k0) (a, m1) ≠ 0`!
    have hm0_ne : m0 ≠ m0' := by
      intro heq; subst heq
      have h0 := hg_m0_0 s k0; have h1 := hg_m0'_0 s k0
      rw [h0] at h1; simp [hα_ne] at h1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m0'),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hm0_ne, Finset.mem_univ m0⟩)]
    have hRest : ∑ x ∈ (Finset.univ.erase m0').erase m0,
        ∑ p : Path, W_fwd (q, k) (p, x) * star (localLiftA g0 ((c, b), k0) (p, x)) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hx0 : x ≠ m0 := (Finset.mem_erase.mp hx).1
      have hx0' : x ≠ m0' := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      apply Finset.sum_eq_zero; intro ⟨a, b1⟩ _
      rw [localLiftA_apply, hg_row_k0 c a x hx0 hx0']; simp
    rw [hRest, zero_add]
    have hT0 : (∑ p : Path, W_fwd (q, k) (p, m0) * star (localLiftA g0 ((c, b), k0) (p, m0))) =
        if c = s ∧ k = m' then star α * Ui q (0, b) else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
      · simp only [Fin.sum_univ_two, Fin.isValue, localLiftA_apply, ite_true, one_mul, hg_m0_0, hg_m0_1,
          hk01, and_false, ite_false, star_zero, mul_zero, add_zero, hW_m0]
        by_cases hcs : c = s <;> by_cases hkm : k = m' <;> simp [hcs, hkm, mul_comm]
      · intro b1 _ hb1; apply Finset.sum_eq_zero; intro a _; simp [localLiftA_apply, Ne.symm hb1]
      · intro hmem; exact (hmem (Finset.mem_univ b)).elim
    have hT0' : (∑ p : Path, W_fwd (q, k) (p, m0') * star (localLiftA g0 ((c, b), k0) (p, m0'))) =
        if c ≠ s ∧ k = q0 then star γ * W_fwd (q, q0) ((0, b), m0') else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
      · simp only [Fin.sum_univ_two, Fin.isValue, localLiftA_apply, ite_true, one_mul, hg_m0'_0, hg_m0'_1,
          hk01, and_false, ite_false, star_zero, mul_zero, add_zero]
        by_cases hcs : c ≠ s <;> by_cases hkq : k = q0
        · subst hkq; simp [hcs, mul_comm]
        · simp [hcs, hkq, hW_m0'_0 q b k hkq]
        · simp [hcs]
        · simp [hcs]
      · intro b1 _ hb1; apply Finset.sum_eq_zero; intro a _; simp [localLiftA_apply, Ne.symm hb1]
      · intro hmem; exact (hmem (Finset.mem_univ b)).elim
    rw [hT0, hT0']
  have hQ_k1 : ∀ (q : Path) (k : Qubit × B) (c b : Qubit),
      Q (q, k) ((c, b), k1) =
        (if c = s ∧ k = m' then star β * Ui q (1, b) else 0) +
        (if c ≠ s ∧ k = q1 then star δ * W_fwd (q, q1) ((1, b), m0') else 0) := by
    intro q k c b
    simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hm0_ne : m0 ≠ m0' := by
      intro heq; subst heq
      have h0 := hg_m0_0 s k0; have h1 := hg_m0'_0 s k0
      rw [h0] at h1; simp [hα_ne] at h1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m0'),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hm0_ne, Finset.mem_univ m0⟩)]
    have hRest : ∑ x ∈ (Finset.univ.erase m0').erase m0,
        ∑ p : Path, W_fwd (q, k) (p, x) * star (localLiftA g0 ((c, b), k1) (p, x)) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hx0 : x ≠ m0 := (Finset.mem_erase.mp hx).1
      have hx0' : x ≠ m0' := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      apply Finset.sum_eq_zero; intro ⟨a, b1⟩ _
      rw [localLiftA_apply, hg_row_k1 c a x hx0 hx0']; simp
    rw [hRest, zero_add]
    have hT0 : (∑ p : Path, W_fwd (q, k) (p, m0) * star (localLiftA g0 ((c, b), k1) (p, m0))) =
        if c = s ∧ k = m' then star β * Ui q (1, b) else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
      · simp only [Fin.sum_univ_two, Fin.isValue, localLiftA_apply, ite_true, one_mul, hg_m0_0, hg_m0_1,
          hk01.symm, and_false, ite_false, star_zero, mul_zero, zero_add, hW_m0]
        by_cases hcs : c = s <;> by_cases hkm : k = m' <;> simp [hcs, hkm, mul_comm]
      · intro b1 _ hb1; apply Finset.sum_eq_zero; intro a _; simp [localLiftA_apply, Ne.symm hb1]
      · intro hmem; exact (hmem (Finset.mem_univ b)).elim
    have hT0' : (∑ p : Path, W_fwd (q, k) (p, m0') * star (localLiftA g0 ((c, b), k1) (p, m0'))) =
        if c ≠ s ∧ k = q1 then star δ * W_fwd (q, q1) ((1, b), m0') else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
      · simp only [Fin.sum_univ_two, Fin.isValue, localLiftA_apply, ite_true, one_mul, hg_m0'_0, hg_m0'_1,
          hk01.symm, and_false, ite_false, star_zero, mul_zero, zero_add]
        by_cases hcs : c ≠ s <;> by_cases hkq : k = q1
        · subst hkq; simp [hcs, mul_comm]
        · simp [hcs, hkq, hW_m0'_1 q b k hkq]
        · simp [hcs]
        · simp [hcs]
      · intro b1 _ hb1; apply Finset.sum_eq_zero; intro a _; simp [localLiftA_apply, Ne.symm hb1]
      · intro hmem; exact (hmem (Finset.mem_univ b)).elim
    rw [hT0, hT0']
  -- Since `q0 ≠ q1`, for EVERY `k ≠ m'`, EITHER `Q(·, k; ·, k0) = 0` OR `Q(·, k; ·, k1) = 0`!
  -- And for `k = m'`, `W_fwd (q, m') (·, m0') = 0` (by `hRowM'` since `m0' ≠ m0`)!
  have hm0'_ne : m0' ≠ m0 := by
    intro heq; subst heq
    have h0 := hg_m0_0 s k0; have h1 := hg_m0'_0 s k0
    rw [h0] at h1; simp [hα_ne] at h1
  -- Therefore `Tr_M(Q (ω ⊗ E_{k0, k1}) Qᴴ) = (star α * β / 2) * Ui * (matUnit 0 1 ⊗ₖ ωB) * Uiᴴ = 0`!
  have hω_half : ∀ (b1 b2 : Qubit), ctx.ω.matrix (s, b1) (s, b2) = (1 / 2 : ℂ) * reducedB ctx.ω.matrix b1 b2 := by
    intro b1 b2; simp only [reducedB, Fin.sum_univ_two]
    match s with
    | 0 => change ctx.ω.matrix (0, b1) (0, b2) = (1 / 2 : ℂ) * (ctx.ω.matrix (0, b1) (0, b2) + ctx.ω.matrix (1, b1) (1, b2))
           rw [hωEqA b1 b2]; ring
    | 1 => change ctx.ω.matrix (1, b1) (1, b2) = (1 / 2 : ℂ) * (ctx.ω.matrix (0, b1) (0, b2) + ctx.ω.matrix (1, b1) (1, b2))
           rw [hωEqA b1 b2]; ring
  have hProd0 : Ui * (matUnit (0 : Qubit) 1 ⊗ₖ reducedB ctx.ω.matrix) * Uiᴴ = 0 := by
    ext r1 r2
    have h0 := congrFun (congrFun hMat r1) r2
    simp only [partialTraceRight, Matrix.zero_apply] at h0
    have hTerm : ∀ k : Qubit × B,
        (Q * (ctx.ω.matrix ⊗ₖ matUnit k0 k1) * Qᴴ) (r1, k) (r2, k) =
        if k = m' then
          (star α * β * (1 / 2 : ℂ)) * (Ui * (matUnit (0 : Qubit) 1 ⊗ₖ reducedB ctx.ω.matrix) * Uiᴴ) r1 r2
        else 0 := by
      intro k
      have hExp : (Q * (ctx.ω.matrix ⊗ₖ matUnit k0 k1) * Qᴴ) (r1, k) (r2, k) =
          ∑ p1 : Path, ∑ p2 : Path, Q (r1, k) (p1, k0) * ctx.ω.matrix p1 p2 * star (Q (r2, k) (p2, k1)) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit]
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k1]
        · have hInn : ∀ p2 : Path,
              (∑ y : Whole (Qubit × B), Q (r1, k) y * (ctx.ω.matrix y.1 p2 * if y.2 = k0 ∧ k1 = k1 then 1 else 0)) *
                star (Q (r2, k) (p2, k1)) =
              ∑ p1 : Path, Q (r1, k) (p1, k0) * ctx.ω.matrix p1 p2 * star (Q (r2, k) (p2, k1)) := by
            intro p2
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k0]
            · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p1 _ => by simp [mul_assoc]
            · intro x _ hx; apply Finset.sum_eq_zero; intro p1 _; simp [hx]
            · intro hmem; exact (hmem (Finset.mem_univ k0)).elim
          trans (∑ p2 : Path, ∑ p1 : Path, Q (r1, k) (p1, k0) * ctx.ω.matrix p1 p2 * star (Q (r2, k) (p2, k1)))
          · exact Finset.sum_congr rfl fun p2 _ => hInn p2
          · exact Finset.sum_comm
        · intro x _ hx; apply Finset.sum_eq_zero; intro p2 _
          have hZ : ∑ y : Whole (Qubit × B), Q (r1, k) y * (ctx.ω.matrix y.1 p2 * if y.2 = k0 ∧ x = k1 then 1 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro y _; simp [hx]
          rw [hZ, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ k1)).elim
      rw [hExp]
      by_cases hkm : k = m'
      · rw [hkm, if_pos rfl]
        have hQ0' : ∀ c b, Q (r1, m') ((c, b), k0) = if c = s then star α * Ui r1 (0, b) else 0 := by
          intro c b; rw [hQ_k0]
          by_cases hmq : m' = q0
          · rw [hmq]
            have h0z : W_fwd (r1, q0) ((0, b), m0') = 0 := hmq ▸ hRowM' r1 (0, b) m0' hm0'_ne
            rw [h0z, mul_zero]
            by_cases hcs : c = s <;> simp [hcs]
          · by_cases hcs : c = s <;> simp [hcs, hmq]
        have hQ1' : ∀ c b, Q (r2, m') ((c, b), k1) = if c = s then star β * Ui r2 (1, b) else 0 := by
          intro c b; rw [hQ_k1]
          by_cases hmq : m' = q1
          · rw [hmq]
            have h0z : W_fwd (r2, q1) ((1, b), m0') = 0 := hmq ▸ hRowM' r2 (1, b) m0' hm0'_ne
            rw [h0z, mul_zero]
            by_cases hcs : c = s <;> simp [hcs]
          · by_cases hcs : c = s <;> simp [hcs, hmq]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
        · have hInn : ∀ b1 : Qubit,
              (∑ p2 : Path, Q (r1, m') ((s, b1), k0) * ctx.ω.matrix (s, b1) p2 * star (Q (r2, m') (p2, k1))) =
              ∑ b2 : Qubit, (star α * Ui r1 (0, b1)) * ((1 / 2 : ℂ) * reducedB ctx.ω.matrix b1 b2) *
                (β * star (Ui r2 (1, b2))) := by
            intro b1
            rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
            · refine Finset.sum_congr rfl fun b2 _ => by
                rw [hQ0', hQ1', if_pos rfl, if_pos rfl, hω_half b1 b2, star_mul, star_star, mul_comm (star (Ui r2 (1, b2)))]
            · intro c _ hc; apply Finset.sum_eq_zero; intro b2 _
              rw [hQ1', if_neg hc, star_zero, mul_zero]
            · intro hmem; exact (hmem (Finset.mem_univ s)).elim
          trans (∑ b1 : Qubit, ∑ b2 : Qubit, (star α * Ui r1 (0, b1)) *
            ((1 / 2 : ℂ) * reducedB ctx.ω.matrix b1 b2) * (β * star (Ui r2 (1, b2))))
          · exact Finset.sum_congr rfl fun b1 _ => hInn b1
          · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit,
              Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, qubit_zero_ne_one, qubit_one_ne_zero,
              ite_true, ite_false, and_true, and_false, false_and, one_mul, zero_mul]
            ring
        · intro c _ hc; apply Finset.sum_eq_zero; intro b1 _; apply Finset.sum_eq_zero; intro p2 _
          rw [hQ0', if_neg hc, zero_mul, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ s)).elim
      · rw [if_neg hkm]
        apply Finset.sum_eq_zero; intro ⟨c1, b1⟩ _; apply Finset.sum_eq_zero; intro ⟨c2, b2⟩ _
        by_cases hkq0 : k = q0
        · rw [hkq0]
          have hQ1z : Q (r2, q0) ((c2, b2), k1) = 0 := by
            rw [hQ_k1]; simp [hkq0 ▸ hkm, hq01]
          rw [hQ1z, star_zero, mul_zero]
        · have hQ0z : Q (r1, k) ((c1, b1), k0) = 0 := by rw [hQ_k0]; simp [hkm, hkq0]
          rw [hQ0z, zero_mul, zero_mul]
    simp_rw [hTerm] at h0
    rw [Finset.sum_ite_eq' Finset.univ m', if_pos (Finset.mem_univ m')] at h0
    have hCoef : star α * β * (1 / 2 : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hα_ne) hβ_ne) (by norm_num)
    exact (mul_eq_zero.mp h0).resolve_left hCoef
  have hE0 : matUnit (0 : Qubit) 1 ⊗ₖ reducedB ctx.ω.matrix = 0 := by
    calc matUnit (0 : Qubit) 1 ⊗ₖ reducedB ctx.ω.matrix
        = (Uiᴴ * Ui) * (matUnit (0 : Qubit) 1 ⊗ₖ reducedB ctx.ω.matrix) * (Uiᴴ * Ui) := by
            rw [hUi1, Matrix.one_mul, Matrix.mul_one]
      _ = Uiᴴ * (Ui * (matUnit (0 : Qubit) 1 ⊗ₖ reducedB ctx.ω.matrix) * Uiᴴ) * Ui := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hProd0, Matrix.mul_zero, Matrix.zero_mul]
  have hωB0 : reducedB ctx.ω.matrix = 0 := by
    ext b1 b2
    have h := congrFun (congrFun hE0 (0, b1)) (1, b2)
    simpa [Matrix.kroneckerMap_apply, matUnit] using h
  have hTr := trace_reducedB ctx.ω
  rw [hωB0, Matrix.trace_zero] at hTr; norm_num at hTr

/-- Helper for Case 2: if `g0` is Type-A on `{m0, m0'} → {k0, k1}` and `W_fwd ∈ ctx.G` maps `m0`
as a singleton `U_tot ⊗ V_tot` to `m'` and `m0'` as a singleton `Uj` to `q` (`q ≠ m'`), then
`IsZMonomial2x2 U_tot`! -/
private theorem r3_case2_singleton_zmon (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqA : ∀ b1 b2 : Qubit, ctx.ω.matrix (0, b1) (0, b2) = ctx.ω.matrix (1, b1) (1, b2))
    (g0 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg0 : localLiftA g0 ∈ ctx.G)
    (W_fwd : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W_fwd ∈ ctx.G)
    (m0 m0' k0 k1 m' q : Qubit × B) (hmm' : m0 ≠ m0') (hk01 : k0 ≠ k1) (hmq : m' ≠ q)
    (s : Qubit) (α β γ δ : ℂ)
    (hα : star α * α = 1) (hβ : star β * β = 1) (hγ : star γ * γ = 1) (hδ : star δ * δ = 1)
    (hCZ : α * δ + β * γ = 0)
    (hg_m0_0 : ∀ c m1, g0 (c, m1) (0, m0) = if c = s ∧ m1 = k0 then α else 0)
    (hg_m0_1 : ∀ c m1, g0 (c, m1) (1, m0) = if c = s ∧ m1 = k1 then β else 0)
    (hg_m0'_0 : ∀ c m1, g0 (c, m1) (0, m0') = if c ≠ s ∧ m1 = k0 then γ else 0)
    (hg_m0'_1 : ∀ c m1, g0 (c, m1) (1, m0') = if c ≠ s ∧ m1 = k1 then δ else 0)
    (hg_row_k0 : ∀ c a m1, m1 ≠ m0 → m1 ≠ m0' → g0 (c, k0) (a, m1) = 0)
    (hg_row_k1 : ∀ c a m1, m1 ≠ m0 → m1 ≠ m0' → g0 (c, k1) (a, m1) = 0)
    (Utot Vtot : CMatrix Qubit Qubit)
    (hUt1 : Utotᴴ * Utot = 1) (hUt2 : Utot * Utotᴴ = 1)
    (hVt1 : Vtotᴴ * Vtot = 1) (hVt2 : Vtot * Vtotᴴ = 1)
    (Uj : CMatrix Path Path) (hUj1 : Ujᴴ * Uj = 1) (hUj2 : Uj * Ujᴴ = 1)
    (hW_m0 : ∀ r p m1, W_fwd (r, m1) (p, m0) = if m1 = m' then (Utot ⊗ₖ Vtot) r p else 0)
    (hW_m0' : ∀ r p m1, W_fwd (r, m1) (p, m0') = if m1 = q then Uj r p else 0) :
    IsZMonomial2x2 Utot := by
  let Ui : CMatrix Path Path := Utotᴴ ⊗ₖ Vtotᴴ
  have hUi1 : Uiᴴ * Ui = 1 := by
    simp only [Ui, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, hUt2, hVt2, Matrix.one_kronecker_one]
  have hUi2 : Ui * Uiᴴ = 1 := by
    simp only [Ui, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, hUt1, hVt1, Matrix.one_kronecker_one]
  have hWunit := ctx.hG_unit W_fwd hW
  have hColRow : ∀ (m_in m_out : Qubit × B) (U : CMatrix Path Path),
      U * Uᴴ = 1 → (∀ r p m1, W_fwd (r, m1) (p, m_in) = if m1 = m_out then U r p else 0) →
      ∀ r p m1, W_fwdᴴ (r, m1) (p, m_out) = if m1 = m_in then Uᴴ r p else 0 := by
    intro m_in m_out U hU2 hCol r p m1
    by_cases hm1 : m1 = m_in
    · subst hm1; simp [Matrix.conjTranspose_apply, hCol]
    · rw [if_neg hm1]
      have hOrth : ∀ p' : Path, (W_fwdᴴ * W_fwd) (p', m_in) (r, m1) = 0 := by
        intro p'; rw [hWunit.1, Matrix.one_apply, if_neg (fun heq => hm1 (congrArg Prod.snd heq).symm)]
      have hSum : ∀ p' : Path, ∑ x : Path, Uᴴ p' x * W_fwd (x, m_out) (r, m1) = 0 := by
        intro p'; have h := hOrth p'
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m_out] at h
        · simpa [Matrix.conjTranspose_apply, hCol] using h
        · intro mx _ hmx; apply Finset.sum_eq_zero; intro x _
          rw [Matrix.conjTranspose_apply, hCol, if_neg hmx, star_zero, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ m_out)).elim
      have hZero : W_fwd (p, m_out) (r, m1) = 0 := by
        calc W_fwd (p, m_out) (r, m1)
            = ∑ x : Path, (U * Uᴴ) p x * W_fwd (x, m_out) (r, m1) := by rw [hU2]; simp [Matrix.one_apply]
          _ = ∑ p' : Path, U p p' * (∑ x : Path, Uᴴ p' x * W_fwd (x, m_out) (r, m1)) := by
                simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun x _ => by ring
          _ = 0 := by simp_rw [hSum, mul_zero, Finset.sum_const_zero]
      rw [Matrix.conjTranspose_apply, hZero, star_zero]
  have hU_m0_2 : (Utot ⊗ₖ Vtot) * (Utot ⊗ₖ Vtot)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUt2, hVt2, Matrix.one_kronecker_one]
  have hAdj_m' : ∀ r p m1, W_fwdᴴ (r, m1) (p, m') = if m1 = m0 then Ui r p else 0 := by
    intro r p m1
    simpa [Ui, Matrix.conjTranspose_kronecker] using hColRow m0 m' (Utot ⊗ₖ Vtot) hU_m0_2 hW_m0 r p m1
  have hAdj_q : ∀ r p m1, W_fwdᴴ (r, m1) (p, q) = if m1 = m0' then Ujᴴ r p else 0 :=
    hColRow m0' q Uj hUj2 hW_m0'
  have hGW_mem : localLiftA g0 * W_fwdᴴ ∈ ctx.G := ctx.hG_mul _ hg0 _ (ctx.hG_adj _ hW)
  have hEqPair := r3_equator_single_pair_eq_blocks ctx.ω.matrix hωEqA
    (reducedB_posDef_of_finrank_ge_two ctx.ω (by omega))
    W_fwdᴴ g0 m' q m0 m0' k0 k1 hmq hmm' hk01 Ui Ujᴴ hUi1 hUi2
    (by simpa [Matrix.conjTranspose_conjTranspose] using hUj2)
    (by simpa [Matrix.conjTranspose_conjTranspose] using hUj1)
    hAdj_m' hAdj_q
    (fun r p i1 hi1 => by rw [Matrix.conjTranspose_apply, hW_m0, if_neg hi1, star_zero])
    (fun r p i1 hi1 => by rw [Matrix.conjTranspose_apply, hW_m0', if_neg hi1, star_zero])
    s α β γ δ hα hβ hγ hδ hCZ hg_m0_0 hg_m0_1 hg_m0'_0 hg_m0'_1 hg_row_k0 hg_row_k1
    (b1_annihilates_matter ctx hB1 _ hGW_mem m' q hmq)
    (by
      have h := b1_annihilates_matter ctx hB1 _ (ctx.hG_adj _ hGW_mem) k0 k1 hk01
      rwa [Matrix.conjTranspose_conjTranspose] at h)
  -- Strip `1 ⊗ Vtotᴴ` from `Ui = (1 ⊗ Vtotᴴ) * (Utotᴴ ⊗ 1)`!
  have hEqUt : ∀ b1 b2 : Qubit,
      ((Utotᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (Utotᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (0, b1) (0, b2) =
      ((Utotᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (Utotᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (1, b1) (1, b2) := by
    let M : CMatrix Path Path :=
      (Utotᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (Utotᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ
    have hUiFac : Ui = ((1 : CMatrix Qubit Qubit) ⊗ₖ Vtotᴴ) * (Utotᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    let MBlk : Qubit → CMatrix Qubit Qubit := fun a b1 b2 => M (a, b1) (a, b2)
    have hBlk : ∀ a : Qubit, (fun b1 b2 => (Ui * ctx.ω.matrix * Uiᴴ) (a, b1) (a, b2)) =
        Vtotᴴ * MBlk a * Vtot := by
      intro a; ext b1 b2
      have h1 : Ui * ctx.ω.matrix * Uiᴴ =
          ((1 : CMatrix Qubit Qubit) ⊗ₖ Vtotᴴ) * M * ((1 : CMatrix Qubit Qubit) ⊗ₖ Vtot) := by
        simp only [M, hUiFac, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, MBlk, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · simp only [ite_true, one_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x2 _ => ?_
        rw [Finset.sum_eq_single a]
        · simp only [ite_true, one_mul]
        · intro a1 _ ha1; apply Finset.sum_eq_zero; intro x1 _; simp [Ne.symm ha1]
        · intro hmem; exact (hmem (Finset.mem_univ a)).elim
      · intro a2 _ ha2; apply Finset.sum_eq_zero; intro x2 _; simp [ha2]
      · intro hmem; exact (hmem (Finset.mem_univ a)).elim
    have hVeq : Vtotᴴ * MBlk 0 * Vtot = Vtotᴴ * MBlk 1 * Vtot := by
      rw [← hBlk 0, ← hBlk 1]; ext b1 b2; exact hEqPair.2 b1 b2
    have hMeq : MBlk 0 = MBlk 1 := by
      calc MBlk 0 = (Vtot * Vtotᴴ) * MBlk 0 * (Vtot * Vtotᴴ) := by rw [hVt2, Matrix.one_mul, Matrix.mul_one]
        _ = Vtot * (Vtotᴴ * MBlk 0 * Vtot) * Vtotᴴ := by simp only [Matrix.mul_assoc]
        _ = Vtot * (Vtotᴴ * MBlk 1 * Vtot) * Vtotᴴ := by rw [hVeq]
        _ = (Vtot * Vtotᴴ) * MBlk 1 * (Vtot * Vtotᴴ) := by simp only [Matrix.mul_assoc]
        _ = MBlk 1 := by rw [hVt2, Matrix.one_mul, Matrix.mul_one]
    intro b1 b2; exact congrFun (congrFun hMeq b1) b2
  have hMonAdj := r3_eqA_unitary_monomial ctx.ω.matrix hr3 hωEqA Utotᴴ
    (by simpa [Matrix.conjTranspose_conjTranspose] using hUt2)
    (by simpa [Matrix.conjTranspose_conjTranspose] using hUt1) hEqUt
  simpa [Matrix.conjTranspose_conjTranspose] using isZMonomial2x2_conjTranspose hMonAdj

/-- Distance-bounded reachability from `M_A` in `LinkStep ctx`. -/
inductive ReachFromMA (ctx : QuantumContext B) : ℕ → Qubit × B → Prop
  | base (m : Qubit × B) (hm : InMA ctx m) : ReachFromMA ctx 0 m
  | step {k : ℕ} {m1 m2 : Qubit × B} (hr : ReachFromMA ctx k m1) (hs : LinkStep ctx m1 m2) :
      ReachFromMA ctx (k + 1) m2

theorem reachFromMA_of_inComp (ctx : QuantumContext B) {m0 m : Qubit × B}
    (hm0 : InMA ctx m0) (hc : InComp ctx m0 m) : ∃ k, ReachFromMA ctx k m := by
  induction hc with
  | refl => exact ⟨0, ReachFromMA.base m0 hm0⟩
  | tail _ hstep ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, ReachFromMA.step hk hstep⟩

/-- Every `IsR3EquatorGate g` sends any fixed `(a, r)` into a SINGLE output mediator label `q`. -/
private theorem isR3EquatorGate_single_out {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : IsR3EquatorGate g) (a : Qubit) (r : M) :
    ∃ q : M, ∀ c m1, m1 ≠ q → g (c, m1) (a, r) = 0 := by
  obtain ⟨isM, hM, hA⟩ := hg
  by_cases hisM : isM r
  · obtain ⟨q, _, _, _, hcol⟩ := hM r hisM
    exact ⟨q, fun c m1 hm1 => by rw [hcol, if_neg hm1]⟩
  · obtain ⟨_, k0, k1, _, _, _, _, _, _, _, _, _, _, _, _, _, hg0, hg1, _, _⟩ := hA r hisM
    match a with
    | 0 => exact ⟨k0, fun c m1 hm1 => by rw [hg0, if_neg (fun h => hm1 h.2)]⟩
    | 1 => exact ⟨k1, fun c m1 hm1 => by rw [hg1, if_neg (fun h => hm1 h.2)]⟩

/-- Universal 2-way dichotomy for Case 2: given `m0 ∈ M_A ∩ C`, a `Z_A`-controlled `W_mid ∈ ctx.G`
mapping `m0 ↦ m` as `Up ⊗ Vp` (`IsZMonomial2x2 Up`) and mapping every `x ∈ M_A ∩ C` in `Z_A`-controlled
form, and `g ∈ G_A` Type-M on `m ↦ m'` with `U`, we MUST have `IsZMonomial2x2 U`! -/
private theorem r3_case2_step_zmon (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqA : ∀ b1 b2 : Qubit, ctx.ω.matrix (0, b1) (0, b2) = ctx.ω.matrix (1, b1) (1, b2))
    (hGenA : ∀ g, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (i0 m0 m m' : Qubit × B) (hm0C : InComp ctx i0 m0) (hm0A : InMA ctx m0)
    (W_mid : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hWmid : W_mid ∈ ctx.G)
    (Up Vp : CMatrix Qubit Qubit)
    (hUp1 : Upᴴ * Up = 1) (hUp2 : Up * Upᴴ = 1) (hUpMon : IsZMonomial2x2 Up)
    (hVp1 : Vpᴴ * Vp = 1) (hVp2 : Vp * Vpᴴ = 1)
    (hWmid_m0 : ∀ q p m1, W_mid (q, m1) (p, m0) = if m1 = m then (Up ⊗ₖ Vp) q p else 0)
    (hWmid_MA : ∀ x, InComp ctx i0 x → InMA ctx x →
      ∃ (cx : Qubit → Qubit) (rx : Qubit → Qubit × B) (Vx : Qubit → CMatrix Qubit Qubit),
        ∀ a a' b' b m1, W_mid ((a', b'), m1) ((a, b), x) =
          if a' = cx a ∧ m1 = rx a then Vx a b' b else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (U : CMatrix Qubit Qubit) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hgCol : ∀ a c m1, g (c, m1) (a, m) = if m1 = m' then U c a else 0) :
    IsZMonomial2x2 U := by
  obtain ⟨g0, hg0, hT0⟩ := hm0A
  obtain ⟨isM0, hM0, hA0⟩ := hGenA g0 hg0
  have hnotM0 : ¬ isM0 m0 := (isR3EquatorGate_typeA_iff g0 isM0 hM0 hA0 m0).mp hT0
  obtain ⟨m0', k0, k1, s, α, β, γ, δ, hnotM0', hm0'ne, hk01, hα, hβ, hγ, hδ, hCZ,
    hg0_0, hg0_1, hg0'_0, hg0'_1⟩ := hA0 m0 hnotM0
  have hα_ne : α ≠ 0 := fun h => by simp [h] at hα
  have hγ_ne : γ ≠ 0 := fun h => by simp [h] at hγ
  have hm0'_MA : InMA ctx m0' := ⟨g0, hg0, (isR3EquatorGate_typeA_iff g0 isM0 hM0 hA0 m0').mpr hnotM0'⟩
  have hm0'_C : InComp ctx i0 m0' := by
    let s' : Qubit := if s = 0 then 1 else 0
    have hs'_ne : s' ≠ s := by fin_cases s <;> decide
    have h1 : LinkStep ctx m0 k0 :=
      Or.inl ⟨g0, hg0, s, 0, by rw [hg0_0, if_pos ⟨rfl, rfl⟩]; exact hα_ne⟩
    have h2 : LinkStep ctx m0' k0 :=
      Or.inl ⟨g0, hg0, s', 0, by rw [hg0'_0, if_pos ⟨hs'_ne, rfl⟩]; exact hγ_ne⟩
    exact inComp_trans ctx (inComp_trans ctx hm0C (Relation.ReflTransGen.single h1))
      (Relation.ReflTransGen.single (linkStep_symm ctx h2))
  have hg0U := localLiftA_unitary g0 (ctx.hG_unit _ hg0).1
  have hRowK : ∀ (k : Qubit × B) (hki : k = k0 ∨ k = k1) (c a : Qubit) (m1 : Qubit × B),
      m1 ≠ m0 → m1 ≠ m0' → g0 (c, k) (a, m1) = 0 := by
    intro k hki c a m1 hm10 hm10'
    have h1 := congrArg Complex.re (congrFun (congrFun hg0U.1 (c, k)) (c, k))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true,
      Complex.one_re, Complex.re_sum, complex_mul_star_eq_normSq, Complex.ofReal_re] at h1
    rw [Fintype.sum_prod_type] at h1
    have hGe1 : (∑ x : Qubit × B, ∑ a1 : Qubit, Complex.normSq (g0 (c, k) (a1, x))) = 1 := by
      rwa [Finset.sum_comm] at h1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m0'),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨Ne.symm hm0'ne, Finset.mem_univ m0⟩)] at hGe1
    have hPair : (∑ a1 : Qubit, Complex.normSq (g0 (c, k) (a1, m0))) +
        (∑ a1 : Qubit, Complex.normSq (g0 (c, k) (a1, m0'))) = 1 := by
      rcases hki with rfl | rfl
      · by_cases hcs : c = s
        · subst hcs
          have hNormα : Complex.normSq α = 1 := by
            have := congrArg Complex.re hα
            rwa [mul_comm, complex_mul_star_eq_normSq, Complex.ofReal_re, Complex.one_re] at this
          simp [Fin.sum_univ_two, hg0_0, hg0_1, hg0'_0, hg0'_1, hk01, hNormα]
        · have hNormγ : Complex.normSq γ = 1 := by
            have := congrArg Complex.re hγ
            rwa [mul_comm, complex_mul_star_eq_normSq, Complex.ofReal_re, Complex.one_re] at this
          simp [Fin.sum_univ_two, hg0_0, hg0_1, hg0'_0, hg0'_1, hcs, hk01, hNormγ]
      · by_cases hcs : c = s
        · subst hcs
          have hNormβ : Complex.normSq β = 1 := by
            have := congrArg Complex.re hβ
            rwa [mul_comm, complex_mul_star_eq_normSq, Complex.ofReal_re, Complex.one_re] at this
          simp [Fin.sum_univ_two, hg0_0, hg0_1, hg0'_0, hg0'_1, hk01.symm, hNormβ]
        · have hNormδ : Complex.normSq δ = 1 := by
            have := congrArg Complex.re hδ
            rwa [mul_comm, complex_mul_star_eq_normSq, Complex.ofReal_re, Complex.one_re] at this
          simp [Fin.sum_univ_two, hg0_0, hg0_1, hg0'_0, hg0'_1, hcs, hk01.symm, hNormδ]
    have hRest0 : ∑ x ∈ (Finset.univ.erase m0').erase m0, ∑ a1 : Qubit, Complex.normSq (g0 (c, k) (a1, x)) = 0 := by
      linarith
    have hm1_mem : m1 ∈ (Finset.univ.erase m0').erase m0 :=
      Finset.mem_erase.mpr ⟨hm10, Finset.mem_erase.mpr ⟨hm10', Finset.mem_univ m1⟩⟩
    have hSum0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).mp hRest0 m1 hm1_mem
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hSum0 a (Finset.mem_univ a))
  let W_fwd : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := localLiftA g * W_mid
  have hWfwd : W_fwd ∈ ctx.G := ctx.hG_mul _ hg _ hWmid
  have hWfwdU := ctx.hG_unit W_fwd hWfwd
  let Utot : CMatrix Qubit Qubit := U * Up
  have hUt1 : Utotᴴ * Utot = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU1, Matrix.one_mul, hUp1]
  have hUt2 : Utot * Utotᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Up, hUp2, Matrix.one_mul, hU2]
  have hWfwd_m0 : ∀ r p m1, W_fwd (r, m1) (p, m0) = if m1 = m' then (Utot ⊗ₖ Vp) r p else 0 := by
    intro ⟨c, b'⟩ ⟨a, b⟩ m1
    simp only [W_fwd]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b']
      · simp only [localLiftA_apply, ite_true, hgCol, hWmid_m0, Matrix.kroneckerMap_apply, Utot, Matrix.mul_apply]
        by_cases hm1 : m1 = m'
        · subst hm1; simp only [ite_true, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
        · simp [hm1]
      · intro x _ hx; apply Finset.sum_eq_zero; intro a' _; simp [localLiftA_apply, Ne.symm hx]
      · intro hmem; exact (hmem (Finset.mem_univ b')).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro r _; rw [hWmid_m0, if_neg hmx, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ m)).elim
  obtain ⟨cx, rx, Vx, hWmid_m0'⟩ := hWmid_MA m0' hm0'_C hm0'_MA
  obtain ⟨q0, hq0⟩ := isR3EquatorGate_single_out g (hGenA g hg) (cx 0) (rx 0)
  obtain ⟨q1, hq1⟩ := isR3EquatorGate_single_out g (hGenA g hg) (cx 1) (rx 1)
  have hWfwd_m0'_0 : ∀ q b m1, m1 ≠ q0 → W_fwd (q, m1) ((0, b), m0') = 0 := by
    intro ⟨c, b'⟩ b m1 hm1
    simp only [W_fwd]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (rx 0)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single (cx 0)]
      · apply Finset.sum_eq_zero; intro b2 _
        rw [localLiftA_apply, hq0 c m1 hm1]; simp
      · intro a' _ ha'; apply Finset.sum_eq_zero; intro b2 _
        rw [hWmid_m0', if_neg (fun h => ha' h.1), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ (cx 0))).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨a', b2⟩ _
      rw [hWmid_m0', if_neg (fun h => hmx h.2), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ (rx 0))).elim
  have hWfwd_m0'_1 : ∀ q b m1, m1 ≠ q1 → W_fwd (q, m1) ((1, b), m0') = 0 := by
    intro ⟨c, b'⟩ b m1 hm1
    simp only [W_fwd]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (rx 1)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single (cx 1)]
      · apply Finset.sum_eq_zero; intro b2 _
        rw [localLiftA_apply, hq1 c m1 hm1]; simp
      · intro a' _ ha'; apply Finset.sum_eq_zero; intro b2 _
        rw [hWmid_m0', if_neg (fun h => ha' h.1), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ (cx 1))).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨a', b2⟩ _
      rw [hWmid_m0', if_neg (fun h => hmx h.2), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ (rx 1))).elim
  by_cases hqEq : q0 = q1
  · subst hqEq
    let Uj : CMatrix Path Path := fun r p => W_fwd (r, q0) (p, m0')
    have hWfwd_m0' : ∀ r p m1, W_fwd (r, m1) (p, m0') = if m1 = q0 then Uj r p else 0 := by
      intro r ⟨a, b⟩ m1
      by_cases hm1 : m1 = q0
      · subst hm1; simp [Uj]
      · rw [if_neg hm1]
        match a with
        | 0 => exact hWfwd_m0'_0 r b m1 hm1
        | 1 => exact hWfwd_m0'_1 r b m1 hm1
    have hUj1 : Ujᴴ * Uj = 1 := by
      ext p1 p2
      have h := congrFun (congrFun hWfwdU.1 (p1, m0')) (p2, m0')
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single q0] at h
      · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hWfwd_m0'] using h
      · intro mx _ hmx; apply Finset.sum_eq_zero; intro r _
        rw [Matrix.conjTranspose_apply, hWfwd_m0', if_neg hmx, star_zero, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ q0)).elim
    have hUj2 : Uj * Ujᴴ = 1 := mul_eq_one_comm.mp hUj1
    have hmq : m' ≠ q0 := by
      intro heq; subst heq
      have hOrth : ∀ p : Path, ((Utot ⊗ₖ Vp)ᴴ * Uj) (0, 0) p = 0 := by
        intro p
        have h := congrFun (congrFun hWfwdU.1 ((0, 0), m0)) (p, m0')
        rw [Matrix.one_apply, if_neg (fun heq => hm0'ne (congrArg Prod.snd heq).symm)] at h
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m'] at h
        · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hWfwd_m0, hWfwd_m0'] using h
        · intro mx _ hmx; apply Finset.sum_eq_zero; intro r _
          rw [Matrix.conjTranspose_apply, hWfwd_m0, if_neg hmx, star_zero, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ m')).elim
      have h0 : (((Utot ⊗ₖ Vp)ᴴ * Uj) * (Ujᴴ * (Utot ⊗ₖ Vp))) (0, 0) (0, 0) = 0 := by
        rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro p _; rw [hOrth p, zero_mul]
      have h1 : (((Utot ⊗ₖ Vp)ᴴ * Uj) * (Ujᴴ * (Utot ⊗ₖ Vp))) (0, 0) (0, 0) = 1 := by
        calc (((Utot ⊗ₖ Vp)ᴴ * Uj) * (Ujᴴ * (Utot ⊗ₖ Vp))) (0, 0) (0, 0)
            = ((Utot ⊗ₖ Vp)ᴴ * (Uj * Ujᴴ) * (Utot ⊗ₖ Vp)) (0, 0) (0, 0) := by simp only [Matrix.mul_assoc]
          _ = ((Utot ⊗ₖ Vp)ᴴ * (Utot ⊗ₖ Vp)) (0, 0) (0, 0) := by rw [hUj2, Matrix.mul_one]
          _ = 1 := by
              rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUt1, hVp1,
                Matrix.one_kronecker_one, Matrix.one_apply_eq]
      rw [h0] at h1; norm_num at h1
    have hUtMon := r3_case2_singleton_zmon ctx hB1 hr3 hωEqA g0 hg0 W_fwd hWfwd m0 m0' k0 k1 m' q0
      (Ne.symm hm0'ne) hk01 hmq s α β γ δ hα hβ hγ hδ hCZ hg0_0 hg0_1 hg0'_0 hg0'_1
      (hRowK k0 (Or.inl rfl)) (hRowK k1 (Or.inr rfl)) Utot Vp hUt1 hUt2 hVp1 hVp2
      Uj hUj1 hUj2 hWfwd_m0 hWfwd_m0'
    have hUeq : U = Utot * Upᴴ := by rw [Matrix.mul_assoc, hUp2, Matrix.mul_one]
    rw [hUeq]
    exact isZMonomial2x2_mul hUtMon (isZMonomial2x2_conjTranspose hUpMon)
  · exfalso
    exact r3_case2_disjoint_kill ctx hB1 hr3 hωEqA g0 hg0 W_fwd hWfwd m0 m0' k0 k1 m' q0 q1
      hk01 hqEq s α β γ δ hα hβ hg0_0 hg0_1 hg0'_0 hg0'_1
      (hRowK k0 (Or.inl rfl)) (hRowK k1 (Or.inr rfl)) (Utot ⊗ₖ Vp)
      (by rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUt1, hVp1, Matrix.one_kronecker_one])
      (by rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUt2, hVp2, Matrix.one_kronecker_one])
      hWfwd_m0 hWfwd_m0'_0 hWfwd_m0'_1

/-- **Case 2 Core Rigidity (`r3_case2_gA_zmon_on_comp`):** On any component `C = {m | InComp ctx i0 m}`
with `M_A ∩ C ≠ ∅` and `M_B ∩ C = ∅` (every `h ∈ G_B` is Type-M on `C`), EVERY `g` (`localLiftA g ∈ ctx.G`)
is `Z_A`-monomial on EVERY Type-M column `m ∈ C`! -/
theorem r3_case2_gA_zmon_on_comp (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqA : ∀ b1 b2 : Qubit, ctx.ω.matrix (0, b1) (0, b2) = ctx.ω.matrix (1, b1) (1, b2))
    (hGenA : ∀ g, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (i0 : Qubit × B)
    (hHasA : ∃ mA, InComp ctx i0 mA ∧ InMA ctx mA)
    (hNoB : ∀ h, localLiftB h ∈ ctx.G → ∀ m, InComp ctx i0 m →
      ∃ (m' : Qubit × B) (V : CMatrix Qubit Qubit), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
        ∀ b d m1, h (d, m1) (b, m) = if m1 = m' then V d b else 0) :
    ∀ m, InComp ctx i0 m → ∀ g, localLiftA g ∈ ctx.G →
      ∀ m' U, Uᴴ * U = 1 → U * Uᴴ = 1 →
        (∀ a c m1, g (c, m1) (a, m) = if m1 = m' then U c a else 0) →
        IsZMonomial2x2 U := by
  have hInd : ∀ k : ℕ,
      (∀ t ≤ k, ∀ m, InComp ctx i0 m → ReachFromMA ctx t m → ∀ g, localLiftA g ∈ ctx.G →
        ∀ m' U, Uᴴ * U = 1 → U * Uᴴ = 1 →
          (∀ a c m1, g (c, m1) (a, m) = if m1 = m' then U c a else 0) →
          IsZMonomial2x2 U) ∧
      (∀ t ≤ k, ∀ m, InComp ctx i0 m → ReachFromMA ctx t m →
        ∃ (m0 : Qubit × B) (Wp : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
          (Up Vp : CMatrix Qubit Qubit),
          InComp ctx i0 m0 ∧ InMA ctx m0 ∧ Wp ∈ ctx.G ∧
          Upᴴ * Up = 1 ∧ Up * Upᴴ = 1 ∧ IsZMonomial2x2 Up ∧
          Vpᴴ * Vp = 1 ∧ Vp * Vpᴴ = 1 ∧
          (∀ q p m1, Wp (q, m1) (p, m0) = if m1 = m then (Up ⊗ₖ Vp) q p else 0) ∧
          (∀ x, InComp ctx i0 x → InMA ctx x →
            ∃ (cx : Qubit → Qubit) (rx : Qubit → Qubit × B) (Vx : Qubit → CMatrix Qubit Qubit),
              (∀ a, InComp ctx i0 (rx a)) ∧
              (∀ a, ∃ s ≤ t, ReachFromMA ctx s (rx a)) ∧
              (∀ a, (Vx a)ᴴ * Vx a = 1 ∧ Vx a * (Vx a)ᴴ = 1) ∧
              (∀ a a' b' b m1, Wp ((a', b'), m1) ((a, b), x) =
                if a' = cx a ∧ m1 = rx a then Vx a b' b else 0))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro t ht m _ hr g hg m' U hU1 hU2 hgCol
        have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht; subst ht0
        cases hr with
        | base _ hmA => exact (r3_equator_gA_monomial_on_MA ctx hGenA m hmA g hg).2 m' U hU1 hU2 hgCol
      · intro t ht m hmC hr
        have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht; subst ht0
        cases hr with
        | base _ hmA =>
          refine ⟨m, 1, 1, 1, hmC, hmA, ctx.hG_one, by simp, by simp, isZMonomial2x2_one, by simp, by simp, ?_, ?_⟩
          · intro ⟨a', b'⟩ ⟨a, b⟩ m1
            by_cases hm1 : m1 = m
            · subst hm1; by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [Matrix.one_apply, Matrix.kroneckerMap_apply, ha, hb]
            · simp [hm1]
          · intro x hxC hxA
            refine ⟨id, fun _ => x, fun _ => 1, fun _ => hxC, fun _ => ⟨0, le_rfl, ReachFromMA.base x hxA⟩,
              fun _ => ⟨by simp, by simp⟩, ?_⟩
            intro a a' b' b m1
            dsimp only [id]
            by_cases h1 : a' = a ∧ m1 = x
            · rcases h1 with ⟨rfl, rfl⟩; simp [Matrix.one_apply]
            · rw [if_neg h1, Matrix.one_apply, if_neg (fun heq => h1 ⟨congrArg (fun z => z.1.1) heq, congrArg Prod.snd heq⟩)]
    | succ k ih =>
      have hG_zmon_le : ∀ s ≤ k, ∀ y, InComp ctx i0 y → ReachFromMA ctx s y →
          ∀ g, localLiftA g ∈ ctx.G →
            ∃ (cg : Qubit → Qubit) (mg : Qubit → Qubit × B) (αg : Qubit → ℂ),
              (∀ a, InComp ctx i0 (mg a)) ∧ (∀ a, ReachFromMA ctx (s + 1) (mg a)) ∧
              (∀ a, star (αg a) * αg a = 1) ∧
              (∀ a a' m1, g (a', m1) (a, y) = if a' = cg a ∧ m1 = mg a then αg a else 0) := by
        intro s hs y hyC hys g hg
        obtain ⟨isM, hM, hA⟩ := hGenA g hg
        by_cases hisM : isM y
        · obtain ⟨m1, U, hU1, hU2, hgCol⟩ := hM y hisM
          have hMon := ih.1 s hs y hyC hys g hg m1 U hU1 hU2 hgCol
          have hStep1 : LinkStep ctx y m1 := by
            have hnz : ∃ c a, g (c, m1) (a, y) ≠ 0 := by
              by_contra hAll; push_neg at hAll
              have h0 := congrFun (congrFun hU1 0) 0
              rw [Matrix.mul_apply, Fin.sum_univ_two] at h0
              have hz0 : U 0 0 = 0 := by simpa [hgCol] using hAll 0 0
              have hz1 : U 1 0 = 0 := by simpa [hgCol] using hAll 1 0
              simp [Matrix.conjTranspose_apply, hz0, hz1] at h0
            obtain ⟨c, a, hca⟩ := hnz; exact Or.inl ⟨g, hg, c, a, hca⟩
          have hm1C : InComp ctx i0 m1 := inComp_trans ctx hyC (Relation.ReflTransGen.single hStep1)
          have hm1R : ReachFromMA ctx (s + 1) m1 := ReachFromMA.step hys hStep1
          rcases hMon with ⟨h01, h10⟩ | ⟨h00, h11⟩
          · refine ⟨id, fun _ => m1, fun a => U a a, fun _ => hm1C, fun _ => hm1R, ?_, ?_⟩
            · intro a
              have h := congrFun (congrFun hU1 a) a
              match a with
              | 0 => simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h10] using h
              | 1 => simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01] using h
            · intro a a' m2; rw [hgCol]
              match a, a' with
              | 0, 0 => by_cases hm : m2 = m1 <;> simp [hm]
              | 0, 1 => simp [h10]
              | 1, 0 => simp [h01]
              | 1, 1 => by_cases hm : m2 = m1 <;> simp [hm]
          · refine ⟨fun a => if a = 0 then 1 else 0, fun _ => m1, fun a => if a = 0 then U 1 0 else U 0 1,
              fun _ => hm1C, fun _ => hm1R, ?_, ?_⟩
            · intro a
              have h := congrFun (congrFun hU1 a) a
              match a with
              | 0 => simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00] using h
              | 1 => simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h11] using h
            · intro a a' m2; rw [hgCol]
              match a, a' with
              | 0, 0 => simp [h00]
              | 0, 1 => by_cases hm : m2 = m1 <;> simp [hm]
              | 1, 0 => by_cases hm : m2 = m1 <;> simp [hm]
              | 1, 1 => simp [h11]
        · obtain ⟨_, k0, k1, sA, α, β, _, _, _, _, _, hα, hβ, _, _, _, hg0, hg1, _, _⟩ := hA y hisM
          have hα_ne : α ≠ 0 := fun h => by simp [h] at hα
          have hβ_ne : β ≠ 0 := fun h => by simp [h] at hβ
          have hS0 : LinkStep ctx y k0 := Or.inl ⟨g, hg, sA, 0, by rw [hg0, if_pos ⟨rfl, rfl⟩]; exact hα_ne⟩
          have hS1 : LinkStep ctx y k1 := Or.inl ⟨g, hg, sA, 1, by rw [hg1, if_pos ⟨rfl, rfl⟩]; exact hβ_ne⟩
          refine ⟨fun _ => sA, fun a => if a = 0 then k0 else k1, fun a => if a = 0 then α else β,
            fun a => match a with
              | 0 => inComp_trans ctx hyC (Relation.ReflTransGen.single hS0)
              | 1 => inComp_trans ctx hyC (Relation.ReflTransGen.single hS1),
            fun a => match a with
              | 0 => ReachFromMA.step hys hS0
              | 1 => ReachFromMA.step hys hS1,
            fun a => match a with | 0 => hα | 1 => hβ, ?_⟩
          intro a a' m2
          match a with
          | 0 => simpa using hg0 a' m2
          | 1 => simpa using hg1 a' m2
      have hPart2_succ : ∀ m, InComp ctx i0 m → ReachFromMA ctx (k + 1) m →
          ∃ (m0 : Qubit × B) (Wp : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
            (Up Vp : CMatrix Qubit Qubit),
            InComp ctx i0 m0 ∧ InMA ctx m0 ∧ Wp ∈ ctx.G ∧
            Upᴴ * Up = 1 ∧ Up * Upᴴ = 1 ∧ IsZMonomial2x2 Up ∧
            Vpᴴ * Vp = 1 ∧ Vp * Vpᴴ = 1 ∧
            (∀ q p m1, Wp (q, m1) (p, m0) = if m1 = m then (Up ⊗ₖ Vp) q p else 0) ∧
            (∀ x, InComp ctx i0 x → InMA ctx x →
              ∃ (cx : Qubit → Qubit) (rx : Qubit → Qubit × B) (Vx : Qubit → CMatrix Qubit Qubit),
                (∀ a, InComp ctx i0 (rx a)) ∧
                (∀ a, ∃ s ≤ k + 1, ReachFromMA ctx s (rx a)) ∧
                (∀ a, (Vx a)ᴴ * Vx a = 1 ∧ Vx a * (Vx a)ᴴ = 1) ∧
                (∀ a a' b' b m1, Wp ((a', b'), m1) ((a, b), x) =
                  if a' = cx a ∧ m1 = rx a then Vx a b' b else 0)) := by
        intro m hmC hr
        by_cases hmA : InMA ctx m
        · refine ⟨m, 1, 1, 1, hmC, hmA, ctx.hG_one, by simp, by simp, isZMonomial2x2_one, by simp, by simp, ?_, ?_⟩
          · intro ⟨a', b'⟩ ⟨a, b⟩ m1
            by_cases hm1 : m1 = m
            · subst hm1; by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [Matrix.one_apply, Matrix.kroneckerMap_apply, ha, hb]
            · simp [hm1]
          · intro x hxC hxA
            refine ⟨id, fun _ => x, fun _ => 1, fun _ => hxC, fun _ => ⟨0, Nat.zero_le _, ReachFromMA.base x hxA⟩,
              fun _ => ⟨by simp, by simp⟩, ?_⟩
            intro a a' b' b m1
            dsimp only [id]
            by_cases h1 : a' = a ∧ m1 = x
            · rcases h1 with ⟨rfl, rfl⟩; simp [Matrix.one_apply]
            · rw [if_neg h1, Matrix.one_apply, if_neg (fun heq => h1 ⟨congrArg (fun z => z.1.1) heq, congrArg Prod.snd heq⟩)]
        · cases hr with
          | step hr_prev hstep =>
            rename_i m_prev
            have hmPrevC : InComp ctx i0 m_prev :=
              inComp_trans ctx hmC (Relation.ReflTransGen.single (linkStep_symm ctx hstep))
            obtain ⟨m0, Wp0, Up0, Vp0, hm0C, hm0A, hWp0G, hUp0_1, hUp0_2, hUp0Mon, hVp0_1, hVp0_2,
              hWp0_m0, hWp0_MA⟩ := ih.2 k le_rfl m_prev hmPrevC hr_prev
            rcases hstep with ⟨g1, hg1, c1, a1, hnz1⟩ | ⟨h1, hh1, d1, b1, hnz1⟩
            · have hmPrevNotA : ¬ InMA ctx m_prev := fun hA =>
                hmA ((r3_equator_gA_monomial_on_MA ctx hGenA m_prev hA g1 hg1).1 c1 a1 m hnz1)
              obtain ⟨isM1, hM1, hA1⟩ := hGenA g1 hg1
              have hisM1 : isM1 m_prev := by
                by_contra hnotM
                exact hmPrevNotA ⟨g1, hg1, (isR3EquatorGate_typeA_iff g1 isM1 hM1 hA1 m_prev).mpr hnotM⟩
              obtain ⟨m_tgt, U1, hU1_1, hU1_2, hg1Col⟩ := hM1 m_prev hisM1
              have hm_eq : m = m_tgt := by
                by_contra hne; exact hnz1 (by rw [hg1Col, if_neg hne])
              subst hm_eq
              have hU1Mon := ih.1 k le_rfl m_prev hmPrevC hr_prev g1 hg1 m U1 hU1_1 hU1_2 hg1Col
              refine ⟨m0, localLiftA g1 * Wp0, U1 * Up0, Vp0, hm0C, hm0A, ctx.hG_mul _ hg1 _ hWp0G,
                by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U1ᴴ, hU1_1, Matrix.one_mul, hUp0_1],
                by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Up0, hUp0_2, Matrix.one_mul, hU1_2],
                isZMonomial2x2_mul hU1Mon hUp0Mon, hVp0_1, hVp0_2, ?_, ?_⟩
              · intro ⟨c, b'⟩ ⟨a, b⟩ m1
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m_prev]
                · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b']
                  · simp only [localLiftA_apply, ite_true, hg1Col, hWp0_m0, Matrix.kroneckerMap_apply, Matrix.mul_apply]
                    by_cases hm1 : m1 = m
                    · subst hm1; simp only [ite_true, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun x _ => by ring
                    · simp [hm1]
                  · intro x _ hx; apply Finset.sum_eq_zero; intro a' _; simp [localLiftA_apply, Ne.symm hx]
                  · intro hmem; exact (hmem (Finset.mem_univ b')).elim
                · intro mx _ hmx; apply Finset.sum_eq_zero; intro r _; rw [hWp0_m0, if_neg hmx, mul_zero]
                · intro hmem; exact (hmem (Finset.mem_univ m_prev)).elim
              · intro x hxC hxA
                obtain ⟨cx, rx, Vx, hrxC, hrxR, hVxU, hWx⟩ := hWp0_MA x hxC hxA
                have hAct : ∀ a : Qubit, ∃ (c' : Qubit) (m' : Qubit × B) (α' : ℂ),
                    InComp ctx i0 m' ∧ (∃ s ≤ k + 1, ReachFromMA ctx s m') ∧ star α' * α' = 1 ∧
                    (∀ a' m1, g1 (a', m1) (cx a, rx a) = if a' = c' ∧ m1 = m' then α' else 0) := by
                  intro a
                  obtain ⟨sa, hsa, hra⟩ := hrxR a
                  obtain ⟨cg, mg, αg, hmgC, hmgR, hαg, hgc⟩ := hG_zmon_le sa hsa (rx a) (hrxC a) hra g1 hg1
                  exact ⟨cg (cx a), mg (cx a), αg (cx a), hmgC (cx a),
                    ⟨sa + 1, Nat.succ_le_succ hsa, hmgR (cx a)⟩, hαg (cx a), fun a' m1 => hgc (cx a) a' m1⟩
                choose c' m' α' hm'C hm'R hα' hgAct using hAct
                refine ⟨c', m', fun a => α' a • Vx a, hm'C, hm'R, fun a => ?_, ?_⟩
                · constructor
                  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                      hα' a, one_smul, (hVxU a).1]
                  · rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
                      hα' a, one_smul, (hVxU a).2]
                · intro a a' b' b m1
                  dsimp only
                  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (rx a)]
                  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (cx a)]
                    · rw [Finset.sum_eq_single b']
                      · rw [localLiftA_apply, if_pos rfl, one_mul, hWx, if_pos ⟨rfl, rfl⟩, hgAct a a' m1]
                        by_cases h1 : a' = c' a ∧ m1 = m' a <;> simp [h1]
                      · intro b2 _ hb2; rw [localLiftA_apply, if_neg (Ne.symm hb2), zero_mul, zero_mul]
                      · intro hmem; exact (hmem (Finset.mem_univ b')).elim
                    · intro a2 _ ha2; apply Finset.sum_eq_zero; intro b2 _
                      rw [hWx, if_neg (fun h => ha2 h.1), mul_zero]
                    · intro hmem; exact (hmem (Finset.mem_univ (cx a))).elim
                  · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨a2, b2⟩ _
                    rw [hWx, if_neg (fun h => hmx h.2), mul_zero]
                  · intro hmem; exact (hmem (Finset.mem_univ (rx a))).elim
            · obtain ⟨m_tgt, V1, hV1_1, hV1_2, hh1Col⟩ := hNoB h1 hh1 m_prev hmPrevC
              have hm_eq : m = m_tgt := by
                by_contra hne; exact hnz1 (by rw [hh1Col, if_neg hne])
              subst hm_eq
              refine ⟨m0, localLiftB h1 * Wp0, Up0, V1 * Vp0, hm0C, hm0A, ctx.hG_mul _ hh1 _ hWp0G,
                hUp0_1, hUp0_2, hUp0Mon,
                by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V1ᴴ, hV1_1, Matrix.one_mul, hVp0_1],
                by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vp0, hVp0_2, Matrix.one_mul, hV1_2],
                ?_, ?_⟩
              · intro ⟨c, b'⟩ ⟨a, b⟩ m1
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m_prev]
                · rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
                  · simp only [localLiftB_apply, ite_true, hh1Col, hWp0_m0, Matrix.kroneckerMap_apply, Matrix.mul_apply]
                    by_cases hm1 : m1 = m
                    · subst hm1; simp only [ite_true, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun x _ => by ring
                    · simp [hm1]
                  · intro a' _ ha'; apply Finset.sum_eq_zero; intro x _; simp [localLiftB_apply, Ne.symm ha']
                  · intro hmem; exact (hmem (Finset.mem_univ c)).elim
                · intro mx _ hmx; apply Finset.sum_eq_zero; intro r _; rw [hWp0_m0, if_neg hmx, mul_zero]
                · intro hmem; exact (hmem (Finset.mem_univ m_prev)).elim
              · intro x hxC hxA
                obtain ⟨cx, rx, Vx, hrxC, hrxR, hVxU, hWx⟩ := hWp0_MA x hxC hxA
                have hAct : ∀ a : Qubit, ∃ (m' : Qubit × B) (V' : CMatrix Qubit Qubit),
                    InComp ctx i0 m' ∧ (∃ s ≤ k + 1, ReachFromMA ctx s m') ∧
                    V'ᴴ * V' = 1 ∧ V' * V'ᴴ = 1 ∧
                    (∀ b d m1, h1 (d, m1) (b, rx a) = if m1 = m' then V' d b else 0) := by
                  intro a
                  obtain ⟨m', V', hV'1, hV'2, hh'⟩ := hNoB h1 hh1 (rx a) (hrxC a)
                  obtain ⟨sa, hsa, hra⟩ := hrxR a
                  have hStep' : LinkStep ctx (rx a) m' := by
                    have hnz : ∃ d b, h1 (d, m') (b, rx a) ≠ 0 := by
                      by_contra hAll; push_neg at hAll
                      have h0 := congrFun (congrFun hV'1 0) 0
                      rw [Matrix.mul_apply, Fin.sum_univ_two] at h0
                      have hz0 : V' 0 0 = 0 := by simpa [hh'] using hAll 0 0
                      have hz1 : V' 1 0 = 0 := by simpa [hh'] using hAll 1 0
                      simp [Matrix.conjTranspose_apply, hz0, hz1] at h0
                    obtain ⟨d, b, hdb⟩ := hnz; exact Or.inr ⟨h1, hh1, d, b, hdb⟩
                  exact ⟨m', V', inComp_trans ctx (hrxC a) (Relation.ReflTransGen.single hStep'),
                    ⟨sa + 1, Nat.succ_le_succ hsa, ReachFromMA.step hra hStep'⟩, hV'1, hV'2, hh'⟩
                choose m' V' hm'C hm'R hV'1 hV'2 hhAct using hAct
                refine ⟨cx, m', fun a => V' a * Vx a, hm'C, hm'R, fun a => ?_, ?_⟩
                · exact ⟨by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V' a)ᴴ, hV'1 a, Matrix.one_mul, (hVxU a).1],
                    by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Vx a), (hVxU a).2, Matrix.one_mul, hV'2 a]⟩
                · intro a a' b' b m1
                  dsimp only
                  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (rx a)]
                  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (cx a)]
                    · by_cases h1' : a' = cx a ∧ m1 = m' a
                      · rcases h1' with ⟨rfl, rfl⟩
                        rw [if_pos ⟨rfl, rfl⟩, Matrix.mul_apply]
                        refine Finset.sum_congr rfl fun b2 _ => by
                          rw [localLiftB_apply, if_pos rfl, one_mul, hhAct, if_pos rfl, hWx, if_pos ⟨rfl, rfl⟩]
                      · rw [if_neg h1']
                        apply Finset.sum_eq_zero; intro b2 _
                        by_cases ha' : a' = cx a
                        · subst ha'
                          have hm1ne : m1 ≠ m' a := fun hm1 => h1' ⟨rfl, hm1⟩
                          rw [localLiftB_apply, if_pos rfl, one_mul, hhAct, if_neg hm1ne, zero_mul]
                        · rw [localLiftB_apply, if_neg ha', zero_mul, zero_mul]
                    · intro a2 _ ha2; apply Finset.sum_eq_zero; intro b2 _
                      rw [hWx, if_neg (fun h => ha2 h.1), mul_zero]
                    · intro hmem; exact (hmem (Finset.mem_univ (cx a))).elim
                  · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨a2, b2⟩ _
                    rw [hWx, if_neg (fun h => hmx h.2), mul_zero]
                  · intro hmem; exact (hmem (Finset.mem_univ (rx a))).elim
      refine ⟨?_, ?_⟩
      · intro t ht m hmC hr g hg m' U hU1 hU2 hgCol
        rcases Nat.lt_or_eq_of_le ht with hlt | rfl
        · exact ih.1 t (Nat.lt_succ_iff.mp hlt) m hmC hr g hg m' U hU1 hU2 hgCol
        · obtain ⟨m0, Wp, Up, Vp, hm0C, hm0A, hWpG, hUp1, hUp2, hUpMon, hVp1, hVp2, hWp_m0, hWp_MA⟩ :=
            hPart2_succ m hmC hr
          exact r3_case2_step_zmon ctx hB1 hr3 hωEqA hGenA i0 m0 m m' hm0C hm0A Wp hWpG Up Vp
            hUp1 hUp2 hUpMon hVp1 hVp2 hWp_m0
            (fun x hxC hxA => by
              obtain ⟨cx, rx, Vx, _, _, _, hWx⟩ := hWp_MA x hxC hxA
              exact ⟨cx, rx, Vx, hWx⟩)
            g hg U hU1 hU2 hgCol
      · intro t ht m hmC hr
        rcases Nat.lt_or_eq_of_le ht with hlt | rfl
        · exact ih.2 t (Nat.lt_succ_iff.mp hlt) m hmC hr
        · exact hPart2_succ m hmC hr
  intro m hmC g hg m' U hU1 hU2 hgCol
  obtain ⟨mA, hmAC, hmAA⟩ := hHasA
  have hmAm : InComp ctx mA m := inComp_trans ctx (inComp_symm ctx hmAC) hmC
  obtain ⟨k, hk⟩ := reachFromMA_of_inComp ctx hmAA hmAm
  exact (hInd k).1 k le_rfl m hmC hk g hg m' U hU1 hU2 hgCol

/-- **Case 2 Complete PPT Return (`r3_equatorA_tiltedB_on_comp_ppt`):** On any component `C` with
`M_A ∩ C ≠ ∅` and `M_B ∩ C = ∅` (every `h ∈ G_B` is Type-M on `C`), EVERY `localCircuit word`
satisfies `IsZAControlledBOn ctx.ω.matrix (localCircuit word) C`, hence outputs a PPT state on `i0`! -/
theorem r3_equatorA_tiltedB_on_comp_ppt (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqA : ∀ b1 b2 : Qubit, ctx.ω.matrix (0, b1) (0, b2) = ctx.ω.matrix (1, b1) (1, b2))
    (hGenA : ∀ g, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (i0 : Qubit × B)
    (hHasA : ∃ mA, InComp ctx i0 mA ∧ InMA ctx mA)
    (hNoB : ∀ h, localLiftB h ∈ ctx.G → ∀ m, InComp ctx i0 m →
      ∃ (m' : Qubit × B) (V : CMatrix Qubit Qubit), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
        ∀ b d m1, h (d, m1) (b, m) = if m1 = m' then V d b else 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit i0 i0) *
        (localCircuit word)ᴴ))).PosSemidef := by
  let C : Set (Qubit × B) := { m | InComp ctx i0 m }
  have hZmonA := r3_case2_gA_zmon_on_comp ctx hB1 hr3 hωEqA hGenA i0 hHasA hNoB
  -- Helper: every `g` (`localLiftA g ∈ ctx.G`) acts in `Z_A`-monomial form on every `m ∈ C`!
  have hG_act : ∀ g, localLiftA g ∈ ctx.G → ∀ m ∈ C,
      ∃ (cg : Qubit → Qubit) (mg : Qubit → Qubit × B) (αg : Qubit → ℂ),
        (∀ a, mg a ∈ C) ∧ (∀ a, star (αg a) * αg a = 1) ∧
        (∀ a a' m1, g (a', m1) (a, m) = if a' = cg a ∧ m1 = mg a then αg a else 0) := by
    intro g hg m hmC
    obtain ⟨isM, hM, hA⟩ := hGenA g hg
    by_cases hisM : isM m
    · obtain ⟨m1, U, hU1, hU2, hgCol⟩ := hM m hisM
      have hMon := hZmonA m hmC g hg m1 U hU1 hU2 hgCol
      have hm1C : m1 ∈ C := by
        have hnz : ∃ c a, g (c, m1) (a, m) ≠ 0 := by
          by_contra hAll; push_neg at hAll
          have h0 := congrFun (congrFun hU1 0) 0
          rw [Matrix.mul_apply, Fin.sum_univ_two] at h0
          have hz0 : U 0 0 = 0 := by simpa [hgCol] using hAll 0 0
          have hz1 : U 1 0 = 0 := by simpa [hgCol] using hAll 1 0
          simp [Matrix.conjTranspose_apply, hz0, hz1] at h0
        obtain ⟨c, a, hca⟩ := hnz
        exact inComp_trans ctx hmC (Relation.ReflTransGen.single (Or.inl ⟨g, hg, c, a, hca⟩))
      rcases hMon with ⟨h01, h10⟩ | ⟨h00, h11⟩
      · refine ⟨id, fun _ => m1, fun a => U a a, fun _ => hm1C, ?_, ?_⟩
        · intro a; have h := congrFun (congrFun hU1 a) a
          match a with
          | 0 => simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h10] using h
          | 1 => simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01] using h
        · intro a a' m2; rw [hgCol]
          match a, a' with
          | 0, 0 => by_cases hm : m2 = m1 <;> simp [hm]
          | 0, 1 => simp [h10]
          | 1, 0 => simp [h01]
          | 1, 1 => by_cases hm : m2 = m1 <;> simp [hm]
      · refine ⟨fun a => if a = 0 then 1 else 0, fun _ => m1, fun a => if a = 0 then U 1 0 else U 0 1,
          fun _ => hm1C, ?_, ?_⟩
        · intro a; have h := congrFun (congrFun hU1 a) a
          match a with
          | 0 => simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00] using h
          | 1 => simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h11] using h
        · intro a a' m2; rw [hgCol]
          match a, a' with
          | 0, 0 => simp [h00]
          | 0, 1 => by_cases hm : m2 = m1 <;> simp [hm]
          | 1, 0 => by_cases hm : m2 = m1 <;> simp [hm]
          | 1, 1 => simp [h11]
    · obtain ⟨_, k0, k1, sA, α, β, _, _, _, _, _, hα, hβ, _, _, _, hg0, hg1, _, _⟩ := hA m hisM
      have hα_ne : α ≠ 0 := fun h => by simp [h] at hα
      have hβ_ne : β ≠ 0 := fun h => by simp [h] at hβ
      have hk0C : k0 ∈ C := inComp_trans ctx hmC (Relation.ReflTransGen.single (Or.inl ⟨g, hg, sA, 0, by rw [hg0, if_pos ⟨rfl, rfl⟩]; exact hα_ne⟩))
      have hk1C : k1 ∈ C := inComp_trans ctx hmC (Relation.ReflTransGen.single (Or.inl ⟨g, hg, sA, 1, by rw [hg1, if_pos ⟨rfl, rfl⟩]; exact hβ_ne⟩))
      refine ⟨fun _ => sA, fun a => if a = 0 then k0 else k1, fun a => if a = 0 then α else β,
        fun a => match a with | 0 => hk0C | 1 => hk1C,
        fun a => match a with | 0 => hα | 1 => hβ, ?_⟩
      intro a a' m2
      match a with
      | 0 => simpa using hg0 a' m2
      | 1 => simpa using hg1 a' m2
  -- Prove `IsZAControlledBOn ctx.ω.matrix (localCircuit word) C` by `List.reverseRecOn`!
  have hInv : IsZAControlledBOn ctx.ω.matrix (localCircuit word) C := by
    induction word using List.reverseRecOn with
    | nil =>
      refine ⟨localCircuit_preserves_comp ctx i0 [] (fun _ h => nomatch h), fun i hiC => ?_⟩
      refine ⟨id, fun _ => i, fun _ => 1, fun _ => hiC, fun _ => ⟨by simp, by simp⟩, ?_, rfl⟩
      intro a a' b' b m'
      dsimp only [id]
      by_cases h1 : a' = a ∧ m' = i
      · rcases h1 with ⟨rfl, rfl⟩; simp [localCircuit, Matrix.one_apply]
      · rw [if_neg h1, localCircuit, Matrix.one_apply,
          if_neg (fun heq => h1 ⟨congrArg (fun z => z.1.1) heq, congrArg Prod.snd heq⟩)]
    | append_singleton u l ih =>
      have hu : ∀ x ∈ u, x.toMatrix ∈ ctx.G := fun x hx => hWord x (List.mem_append_left [l] hx)
      have hl : l.toMatrix ∈ ctx.G := hWord l (List.mem_append_right u List.mem_cons_self)
      have hW_mem : localCircuit (u ++ [l]) ∈ ctx.G := localCircuit_mem_G ctx (u ++ [l]) hWord
      have hIH := ih hu
      have hPres : ∀ q p m' i, i ∈ C → m' ∉ C → localCircuit (u ++ [l]) (q, m') (p, i) = 0 :=
        localCircuit_preserves_comp ctx i0 (u ++ [l]) hWord
      have hL1 : localCircuit [l] = l.toMatrix := by simp [localCircuit]
      cases l with
      | siteA g =>
        refine ⟨hPres, fun i hiC => ?_⟩
        obtain ⟨c, m, V, hmC, hVU, hWi, hEqωB⟩ := hIH.2 i hiC
        have hStep : ∀ a : Qubit, ∃ (c' : Qubit) (m' : Qubit × B) (α' : ℂ),
            m' ∈ C ∧ star α' * α' = 1 ∧
            (∀ a' m1, g (a', m1) (c a, m a) = if a' = c' ∧ m1 = m' then α' else 0) := by
          intro a
          obtain ⟨cg, mg, αg, hmgC, hαg, hgc⟩ := hG_act g hl (m a) (hmC a)
          exact ⟨cg (c a), mg (c a), αg (c a), hmgC (c a), hαg (c a), fun a' m1 => hgc (c a) a' m1⟩
        choose c' m' α' hm'C hα' hgAct using hStep
        refine ⟨c', m', fun a => α' a • V a, hm'C, fun a => ?_, ?_, ?_⟩
        · exact ⟨by rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hα' a, one_smul, (hVU a).1],
            by rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hα' a, one_smul, (hVU a).2]⟩
        · intro a a' b' b m1
          dsimp only
          rw [localCircuit_append, hL1, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (m a)]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single (c a)]
            · rw [Finset.sum_eq_single b']
              · rw [LocalLetter.toMatrix, localLiftA_apply, if_pos rfl, one_mul, hWi, if_pos ⟨rfl, rfl⟩, hgAct a a' m1]
                by_cases h1 : a' = c' a ∧ m1 = m' a <;> simp [h1]
              · intro b2 _ hb2; rw [LocalLetter.toMatrix, localLiftA_apply, if_neg (Ne.symm hb2), zero_mul, zero_mul]
              · intro hmem; exact (hmem (Finset.mem_univ b')).elim
            · intro a2 _ ha2; apply Finset.sum_eq_zero; intro b2 _
              rw [hWi, if_neg (fun h => ha2 h.1), mul_zero]
            · intro hmem; exact (hmem (Finset.mem_univ (c a))).elim
          · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨a2, b2⟩ _
            rw [hWi, if_neg (fun h => hmx h.2), mul_zero]
          · intro hmem; exact (hmem (Finset.mem_univ (m a))).elim
        · have hSc : ∀ a : Qubit, (α' a • V a) * reducedB ctx.ω.matrix * (α' a • V a)ᴴ =
              V a * reducedB ctx.ω.matrix * (V a)ᴴ := by
            intro a
            rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
              hα' a, one_smul]
          dsimp only; rw [hSc 0, hSc 1, hEqωB]
      | siteB h =>
        -- First establish `IsZAControlledBShape (localCircuit (u ++ [LocalLetter.siteB h])) C`!
        have hShapeAll : ∀ i ∈ C, ∃ (c : Qubit → Qubit) (m' : Qubit → Qubit × B) (V' : Qubit → CMatrix Qubit Qubit),
            (∀ a, m' a ∈ C) ∧ (∀ a, (V' a)ᴴ * V' a = 1 ∧ V' a * (V' a)ᴴ = 1) ∧
            (∀ a a' b' b m1, localCircuit (u ++ [LocalLetter.siteB h]) ((a', b'), m1) ((a, b), i) =
              if a' = c a ∧ m1 = m' a then V' a b' b else 0) ∧
            (m' 0 = m' 1 → V' 0 * reducedB ctx.ω.matrix * (V' 0)ᴴ = V' 1 * reducedB ctx.ω.matrix * (V' 1)ᴴ) := by
          intro i hiC
          obtain ⟨c, m, V, hmC, hVU, hWi, hEqωB⟩ := hIH.2 i hiC
          have hStep : ∀ a : Qubit, ∃ (m' : Qubit × B) (Vh : CMatrix Qubit Qubit),
              m' ∈ C ∧ Vhᴴ * Vh = 1 ∧ Vh * Vhᴴ = 1 ∧
              (∀ b d m1, h (d, m1) (b, m a) = if m1 = m' then Vh d b else 0) := by
            intro a
            obtain ⟨m', Vh, hVh1, hVh2, hhCol⟩ := hNoB h hl (m a) (hmC a)
            have hm'C : m' ∈ C := by
              have hnz : ∃ d b, h (d, m') (b, m a) ≠ 0 := by
                by_contra hAll; push_neg at hAll
                have h0 := congrFun (congrFun hVh1 0) 0
                rw [Matrix.mul_apply, Fin.sum_univ_two] at h0
                have hz0 : Vh 0 0 = 0 := by simpa [hhCol] using hAll 0 0
                have hz1 : Vh 1 0 = 0 := by simpa [hhCol] using hAll 1 0
                simp [Matrix.conjTranspose_apply, hz0, hz1] at h0
              obtain ⟨d, b, hdb⟩ := hnz
              exact inComp_trans ctx (hmC a) (Relation.ReflTransGen.single (Or.inr ⟨h, hl, d, b, hdb⟩))
            exact ⟨m', Vh, hm'C, hVh1, hVh2, hhCol⟩
          choose m' Vh hm'C hVh1 hVh2 hhAct using hStep
          refine ⟨c, m', fun a => Vh a * V a, hm'C, fun a => ?_, ?_, ?_⟩
          · exact ⟨by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Vh a)ᴴ, hVh1 a, Matrix.one_mul, (hVU a).1],
              by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V a), (hVU a).2, Matrix.one_mul, hVh2 a]⟩
          · intro a a' b' b m1
            dsimp only
            rw [localCircuit_append, hL1, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (m a)]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single (c a)]
              · by_cases h1 : a' = c a ∧ m1 = m' a
                · rcases h1 with ⟨rfl, rfl⟩
                  rw [if_pos ⟨rfl, rfl⟩, Matrix.mul_apply]
                  refine Finset.sum_congr rfl fun b2 _ => by
                    rw [LocalLetter.toMatrix, localLiftB_apply, if_pos rfl, one_mul, hhAct, if_pos rfl, hWi, if_pos ⟨rfl, rfl⟩]
                · rw [if_neg h1]
                  apply Finset.sum_eq_zero; intro b2 _
                  by_cases ha' : a' = c a
                  · subst ha'
                    have hm1ne : m1 ≠ m' a := fun hm1 => h1 ⟨rfl, hm1⟩
                    rw [LocalLetter.toMatrix, localLiftB_apply, if_pos rfl, one_mul, hhAct, if_neg hm1ne, zero_mul]
                  · rw [LocalLetter.toMatrix, localLiftB_apply, if_neg ha', zero_mul, zero_mul]
              · intro a2 _ ha2; apply Finset.sum_eq_zero; intro b2 _
                rw [hWi, if_neg (fun h => ha2 h.1), mul_zero]
              · intro hmem; exact (hmem (Finset.mem_univ (c a))).elim
            · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨a2, b2⟩ _
              rw [hWi, if_neg (fun h => hmx h.2), mul_zero]
            · intro hmem; exact (hmem (Finset.mem_univ (m a))).elim
          · intro hm'Eq
            have hmEq : m 0 = m 1 := by
              by_contra hmNe
              have hhU := localLiftB_unitary h (ctx.hG_unit _ hl).1
              have hProd0 : ∀ b' : Qubit, ((Vh 0)ᴴ * Vh 1) 0 b' = 0 := by
                intro b'
                have h0 := congrFun (congrFun hhU.1 (0, m 0)) (b', m 1)
                rw [Matrix.one_apply, if_neg (fun heq => hmNe (congrArg Prod.snd heq))] at h0
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (m' 0)] at h0
                · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hhAct, hm'Eq] using h0
                · intro mx _ hmx; apply Finset.sum_eq_zero; intro d _
                  rw [Matrix.conjTranspose_apply, hhAct 0, if_neg hmx, star_zero, zero_mul]
                · intro hmem; exact (hmem (Finset.mem_univ (m' 0))).elim
              have h0 : (((Vh 0)ᴴ * Vh 1) * ((Vh 1)ᴴ * Vh 0)) 0 0 = 0 := by
                rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro x _; rw [hProd0 x, zero_mul]
              have h1 : (((Vh 0)ᴴ * Vh 1) * ((Vh 1)ᴴ * Vh 0)) 0 0 = 1 := by
                calc (((Vh 0)ᴴ * Vh 1) * ((Vh 1)ᴴ * Vh 0)) 0 0
                    = ((Vh 0)ᴴ * (Vh 1 * (Vh 1)ᴴ) * Vh 0) 0 0 := by simp only [Matrix.mul_assoc]
                  _ = ((Vh 0)ᴴ * Vh 0) 0 0 := by rw [hVh2 1, Matrix.mul_one]
                  _ = 1 := by rw [hVh1 0, Matrix.one_apply_eq]
              rw [h0] at h1; norm_num at h1
            have hVhEq : Vh 0 = Vh 1 := by
              ext d b
              have h0 := hhAct 0 b d (m' 0)
              have h1 := hhAct 1 b d (m' 0)
              rw [hmEq] at h0
              rw [if_pos rfl] at h0
              rw [if_pos hm'Eq] at h1
              exact h0.symm.trans h1
            dsimp only; rw [hVhEq]
            calc (Vh 1 * V 0) * reducedB ctx.ω.matrix * (Vh 1 * V 0)ᴴ
                = Vh 1 * (V 0 * reducedB ctx.ω.matrix * (V 0)ᴴ) * (Vh 1)ᴴ := by
                    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
              _ = Vh 1 * (V 1 * reducedB ctx.ω.matrix * (V 1)ᴴ) * (Vh 1)ᴴ := by rw [hEqωB]
              _ = (Vh 1 * V 1) * reducedB ctx.ω.matrix * (Vh 1 * V 1)ᴴ := by
                    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        have hShape : IsZAControlledBShape (localCircuit (u ++ [LocalLetter.siteB h])) C :=
          ⟨hPres, fun i hiC => by
            obtain ⟨c, m', V', hm'C, hV'U, hWi', _⟩ := hShapeAll i hiC
            exact ⟨c, m', V', hm'C, hV'U, hWi'⟩⟩
        refine ⟨hPres, fun i hiC => ?_⟩
        obtain ⟨c, m', V', hm'C, hV'U, hWi', hEqIf⟩ := hShapeAll i hiC
        refine ⟨c, m', V', hm'C, hV'U, hWi', ?_⟩
        by_cases hm'Eq : m' 0 = m' 1
        · exact hEqIf hm'Eq
        · exact r3_zAControlledB_equal_omegaB ctx hB1 hr3 hωEqA _ hW_mem C hShape i hiC c m' V' hm'C hV'U hWi' hm'Eq
  exact r3_zAControlledB_ppt ctx.ω hωEqA (localCircuit word) C hInv i0 (inComp_refl ctx i0)

/-- **Case 3 Complete PPT Return (`r3_tiltedA_equatorB_on_comp_ppt`):** Exact `ctx.swap` mirror of Case 2! -/
theorem r3_tiltedA_equatorB_on_comp_ppt (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqB : ∀ a1 a2 : Qubit, ctx.ω.matrix (a1, 0) (a2, 0) = ctx.ω.matrix (a1, 1) (a2, 1))
    (hGenB : ∀ h, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    (i0 : Qubit × B)
    (hHasB : ∃ mB, InComp ctx i0 mB ∧ InMA ctx.swap mB)
    (hNoA : ∀ g, localLiftA g ∈ ctx.G → ∀ m, InComp ctx i0 m →
      ∃ (m' : Qubit × B) (U : CMatrix Qubit Qubit), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        ∀ a c m1, g (c, m1) (a, m) = if m1 = m' then U c a else 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit i0 i0) *
        (localCircuit word)ᴴ))).PosSemidef := by
  let swapL : LocalLetter B → LocalLetter B
    | .siteA g => .siteB g
    | .siteB h => .siteA h
  have hSwapCircuit : ∀ ws : List (LocalLetter B),
      localCircuit (ws.map swapL) = swapWholeMatrix (localCircuit ws) := by
    intro ws; induction ws with
    | nil => simp [localCircuit, swapWholeMatrix_one]
    | cons l s ih =>
      simp only [List.map_cons, localCircuit, ih, swapWholeMatrix_mul]
      cases l with
      | siteA g => simp [swapL, LocalLetter.toMatrix, swapWholeMatrix_localLiftA]
      | siteB h => simp [swapL, LocalLetter.toMatrix, swapWholeMatrix_localLiftB]
  have hSwapG_A : ∀ h, localLiftA h ∈ ctx.swap.G ↔ localLiftB h ∈ ctx.G := fun h => by
    change swapWholeMatrix (localLiftA h) ∈ ctx.G ↔ _; rw [swapWholeMatrix_localLiftA]
  have hSwapG_B : ∀ g, localLiftB g ∈ ctx.swap.G ↔ localLiftA g ∈ ctx.G := fun g => by
    change swapWholeMatrix (localLiftB g) ∈ ctx.G ↔ _; rw [swapWholeMatrix_localLiftB]
  have hCompSwap : ∀ x y, InComp ctx.swap x y ↔ InComp ctx x y := by
    have hStep : ∀ a b, LinkStep ctx.swap a b ↔ LinkStep ctx a b := fun a b => by
      simp only [LinkStep, hSwapG_A, hSwapG_B]; exact or_comm
    intro x y; constructor <;> intro h
    · induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih => exact Relation.ReflTransGen.tail ih ((hStep _ _).mp hs)
    · induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih => exact Relation.ReflTransGen.tail ih ((hStep _ _).mpr hs)
  have hWordSwap : ∀ l ∈ word.map swapL, l.toMatrix ∈ ctx.swap.G := by
    intro l hl; rcases List.mem_map.mp hl with ⟨l0, hl0, rfl⟩
    have hm := hWord l0 hl0
    cases l0 with
    | siteA g => exact (hSwapG_B g).mpr hm
    | siteB h => exact (hSwapG_A h).mpr hm
  have hPTs := r3_equatorA_tiltedB_on_comp_ppt ctx.swap (isDiagonalB1_swap ctx hB1)
    (by change Module.finrank ℂ (sliceSubspaceA (swapPathMatrix ctx.ω.matrix)) = 3
        rw [finrank_sliceSubspaceA_swap, hr3])
    (fun b1 b2 => hωEqB b1 b2)
    (fun h hh => hGenB h ((hSwapG_A h).mp hh))
    i0 (by obtain ⟨mB, hmBC, hmBA⟩ := hHasB; exact ⟨mB, (hCompSwap i0 mB).mpr hmBC, hmBA⟩)
    (fun g hg m hm => hNoA g ((hSwapG_B g).mp hg) m ((hCompSwap i0 m).mp hm))
    (word.map swapL) hWordSwap
  -- Undo `swapPathMatrix` under `partialTranspose`!
  have hEq : partialTraceRight (localCircuit (word.map swapL) * (ctx.swap.ω.matrix ⊗ₖ matUnit i0 i0) *
      (localCircuit (word.map swapL))ᴴ) =
      swapPathMatrix (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit i0 i0) *
        (localCircuit word)ᴴ)) := by
    rw [hSwapCircuit]
    have hKr : ctx.swap.ω.matrix ⊗ₖ matUnit i0 i0 = swapWholeMatrix (ctx.ω.matrix ⊗ₖ matUnit i0 i0) := rfl
    rw [hKr, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
  rw [hEq] at hPTs
  -- `partialTranspose (swapPathMatrix R) = swapPathMatrix (partialTranspose R)ᵀ`? Check directly:
  -- `(partialTranspose (swapPathMatrix R)) (a1, b1) (a2, b2) = (swapPathMatrix R) (a1, b2) (a2, b1) = R (b2, a1) (b1, a2) = (partialTranspose R) (b2, a2) (b1, a1) = (partialTranspose R)ᵀ (b1, a1) (b2, a2)`!
  -- Wait: `(partialTranspose R) (b2, a2) (b1, a1)` has `A` swapped with `B` AND transposed — i.e., `swapPathMatrix (partialTranspose R)ᵀ`!
  -- And `M.PosSemidef → (Mᵀ).PosSemidef` and `(swapPathMatrix M).PosSemidef`!
  let R : CMatrix Path Path :=
    partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit i0 i0) * (localCircuit word)ᴴ)
  change (Classification.partialTranspose R).PosSemidef
  have hRel : Classification.partialTranspose R =
      (swapPathMatrix (Classification.partialTranspose (swapPathMatrix R)))ᵀ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, swapPathMatrix, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [hRel]
  have hSwPSD : (swapPathMatrix (Classification.partialTranspose (swapPathMatrix R))).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hPTs ⊢
    refine ⟨by
      rw [Matrix.IsHermitian]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
      exact congrFun (congrFun hPTs.1.eq (b1, a1)) (b2, a2), fun x => ?_⟩
    let y : Path → ℂ := fun p => x p.swap
    have hQuad : star x ⬝ᵥ (swapPathMatrix (Classification.partialTranspose (swapPathMatrix R))).mulVec x =
        star y ⬝ᵥ (Classification.partialTranspose (swapPathMatrix R)).mulVec y := by
      simp only [dotProduct, Matrix.mulVec, swapPathMatrix, Matrix.submatrix_apply, Pi.star_apply, y]
      rw [← Equiv.sum_comp (Equiv.prodComm Qubit Qubit)]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      rw [← Equiv.sum_comp (Equiv.prodComm Qubit Qubit)]
      rfl
    rw [hQuad]; exact hPTs.2 y
  -- Transpose of a PSD matrix is PSD (`star x ⬝ᵥ Mᵀ.mulVec x = star (star x) ⬝ᵥ M.mulVec (star x)`!)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hSwPSD ⊢
  refine ⟨by
    rw [Matrix.IsHermitian]; ext p q
    have h := congrFun (congrFun hSwPSD.1.eq q) p
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h, fun x => ?_⟩
  have hEqT : star x ⬝ᵥ (swapPathMatrix (Classification.partialTranspose (swapPathMatrix R)))ᵀ.mulVec x =
      star (star x) ⬝ᵥ (swapPathMatrix (Classification.partialTranspose (swapPathMatrix R))).mulVec (star x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hEqT]; exact hSwPSD.2 (star x)

/-! #### Section 3B.4 Part 2B: Case 4 (`Equator A + Equator B`) & Top-Level `quantum_diagonal_b1_r3_ppt` -/

/-- Under both `hωEqA` and `hωEqB`, all four computational diagonal entries of `ω` equal `1 / 4`. -/
theorem r3_eqAB_diag_quarter (ω : Density Path)
    (hωEqA : ∀ b1 b2 : Qubit, ω.matrix (0, b1) (0, b2) = ω.matrix (1, b1) (1, b2))
    (hωEqB : ∀ a1 a2 : Qubit, ω.matrix (a1, 0) (a2, 0) = ω.matrix (a1, 1) (a2, 1)) :
    ∀ a b : Qubit, ω.matrix (a, b) (a, b) = (1 / 4 : ℂ) := by
  have h01 : ω.matrix (0, 0) (0, 0) = ω.matrix (0, 1) (0, 1) := hωEqB 0 0
  have h10 : ω.matrix (0, 0) (0, 0) = ω.matrix (1, 0) (1, 0) := hωEqA 0 0
  have h11 : ω.matrix (0, 1) (0, 1) = ω.matrix (1, 1) (1, 1) := hωEqA 1 1
  have hTr := ω.trace_one
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue] at hTr
  rw [← h01, ← h10, ← h11, ← h01] at hTr
  have h00 : ω.matrix (0, 0) (0, 0) = (1 / 4 : ℂ) := by
    have : (4 : ℂ) * ω.matrix (0, 0) (0, 0) = 1 := by linear_combination hTr
    calc ω.matrix (0, 0) (0, 0) = (1 / 4 : ℂ) * ((4 : ℂ) * ω.matrix (0, 0) (0, 0)) := by ring
      _ = (1 / 4 : ℂ) * 1 := by rw [this]
      _ = (1 / 4 : ℂ) := mul_one _
  intro a b
  match a, b with
  | 0, 0 => exact h00
  | 0, 1 => rw [← h01, h00]
  | 1, 0 => rw [← h10, h00]
  | 1, 1 => rw [← h11, ← h01, h00]

/-- Local transposition preserves `PosSemidef` (`(Mᵀ).PosSemidef` whenever `M.PosSemidef`). -/
private theorem posSemidef_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι ι) (hM : M.PosSemidef) : (Mᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨by
    rw [Matrix.IsHermitian]; ext p q
    have h := congrFun (congrFun hM.1.eq q) p
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h, fun x => ?_⟩
  have hEqT : star x ⬝ᵥ Mᵀ.mulVec x = star (star x) ⬝ᵥ M.mulVec (star x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hEqT]; exact hM.2 (star x)

/-- Swapping `A ↔ B` preserves `PosSemidef` (`(swapPathMatrix M).PosSemidef` whenever `M.PosSemidef`). -/
private theorem posSemidef_swapPathMatrix (M : CMatrix Path Path) (hM : M.PosSemidef) :
    (swapPathMatrix M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨by
    rw [Matrix.IsHermitian]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
    exact congrFun (congrFun hM.1.eq (b1, a1)) (b2, a2), fun x => ?_⟩
  let y : Path → ℂ := fun p => x p.swap
  have hQuad : star x ⬝ᵥ (swapPathMatrix M).mulVec x = star y ⬝ᵥ M.mulVec y := by
    simp only [dotProduct, Matrix.mulVec, swapPathMatrix, Matrix.submatrix_apply, Pi.star_apply, y]
    rw [← Equiv.sum_comp (Equiv.prodComm Qubit Qubit)]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1; rw [← Equiv.sum_comp (Equiv.prodComm Qubit Qubit)]; rfl
  rw [hQuad]; exact hM.2 y

private theorem diag_conj_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → ℂ) (M : CMatrix ι ι) (p q : ι) :
    (Matrix.diagonal ψ * M * (Matrix.diagonal ψ)ᴴ) p q = ψ p * M p q * star (ψ q) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [Pi.star_apply]

/-- **Diagonal-Phase PPT Congruence (`r3_eqAB_diag_phase_ppt`):**
For any PPT `Equator A + Equator B` state `ω` with `ω (0, 0) (0, 1) = 0 ∨ ω (0, 0) (1, 0) = 0`,
conjugating `ω` by ANY diagonal unitary `D = Matrix.diagonal φ` (`|φ p| = 1`) preserves PPT! -/
theorem r3_eqAB_diag_phase_ppt (ω : Density Path)
    (hPT : (Classification.partialTranspose ω.matrix).PosSemidef)
    (hωEqA : ∀ b1 b2 : Qubit, ω.matrix (0, b1) (0, b2) = ω.matrix (1, b1) (1, b2))
    (hωEqB : ∀ a1 a2 : Qubit, ω.matrix (a1, 0) (a2, 0) = ω.matrix (a1, 1) (a2, 1))
    (hZero : ω.matrix (0, 0) (0, 1) = 0 ∨ ω.matrix (0, 0) (1, 0) = 0)
    (φ : Path → ℂ) (hφ : ∀ p, star (φ p) * φ p = 1) :
    (Classification.partialTranspose
      (Matrix.diagonal φ * ω.matrix * (Matrix.diagonal φ)ᴴ)).PosSemidef := by
  have hAux : ∀ (ρ : Density Path),
      (Classification.partialTranspose ρ.matrix).PosSemidef →
      (∀ b1 b2 : Qubit, ρ.matrix (0, b1) (0, b2) = ρ.matrix (1, b1) (1, b2)) →
      ρ.matrix (0, 0) (0, 1) = 0 →
      ∀ (ψ : Path → ℂ), (∀ p, star (ψ p) * ψ p = 1) →
      (Classification.partialTranspose
        (Matrix.diagonal ψ * ρ.matrix * (Matrix.diagonal ψ)ᴴ)).PosSemidef := by
    intro ρ hρPT hρEqA hρ01 ψ hψ
    have hρ10 : ρ.matrix (0, 1) (0, 0) = 0 := by
      have h := congrFun (congrFun ρ.positive.isHermitian.eq (0, 1)) (0, 0)
      simpa [Matrix.conjTranspose_apply, hρ01] using h.symm
    have hρ1_01 : ρ.matrix (1, 0) (1, 1) = 0 := (hρEqA 0 1).symm.trans hρ01
    have hρ1_10 : ρ.matrix (1, 1) (1, 0) = 0 := (hρEqA 1 0).symm.trans hρ10
    let ψ' : Path → ℂ := fun p => star (ψ (if p.1 = 0 then 1 else 0, p.2))
    have hCong : Classification.partialTranspose (Matrix.diagonal ψ * ρ.matrix * (Matrix.diagonal ψ)ᴴ) =
        Matrix.diagonal ψ' * Classification.partialTranspose ρ.matrix * (Matrix.diagonal ψ')ᴴ := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Classification.partialTranspose, diag_conj_apply, ψ']
      fin_cases a1 <;> fin_cases a2
      · fin_cases b1 <;> fin_cases b2
        · have h1 : ψ (0, 0) * star (ψ (0, 0)) = 1 := by rw [mul_comm]; exact hψ (0, 0)
          have h2 : star (ψ (1, 0)) * star (star (ψ (1, 0))) = 1 := by rw [star_star]; exact hψ (1, 0)
          simp only [Fin.zero_eta, Fin.isValue, ite_true]
          calc ψ (0, 0) * ρ.matrix (0, 0) (0, 0) * star (ψ (0, 0))
              = (ψ (0, 0) * star (ψ (0, 0))) * ρ.matrix (0, 0) (0, 0) := by ring
            _ = (star (ψ (1, 0)) * star (star (ψ (1, 0)))) * ρ.matrix (0, 0) (0, 0) := by rw [h1, h2]
            _ = star (ψ (1, 0)) * ρ.matrix (0, 0) (0, 0) * star (star (ψ (1, 0))) := by ring
        · simp [hρ10]
        · simp [hρ01]
        · have h1 : ψ (0, 1) * star (ψ (0, 1)) = 1 := by rw [mul_comm]; exact hψ (0, 1)
          have h2 : star (ψ (1, 1)) * star (star (ψ (1, 1))) = 1 := by rw [star_star]; exact hψ (1, 1)
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true]
          calc ψ (0, 1) * ρ.matrix (0, 1) (0, 1) * star (ψ (0, 1))
              = (ψ (0, 1) * star (ψ (0, 1))) * ρ.matrix (0, 1) (0, 1) := by ring
            _ = (star (ψ (1, 1)) * star (star (ψ (1, 1)))) * ρ.matrix (0, 1) (0, 1) := by rw [h1, h2]
            _ = star (ψ (1, 1)) * ρ.matrix (0, 1) (0, 1) * star (star (ψ (1, 1))) := by ring
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, qubit_one_ne_zero, ite_false, star_star]; ring
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, qubit_one_ne_zero, ite_false, star_star]; ring
      · fin_cases b1 <;> fin_cases b2
        · have h1 : ψ (1, 0) * star (ψ (1, 0)) = 1 := by rw [mul_comm]; exact hψ (1, 0)
          have h2 : star (ψ (0, 0)) * star (star (ψ (0, 0))) = 1 := by rw [star_star]; exact hψ (0, 0)
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, qubit_one_ne_zero, ite_false]
          calc ψ (1, 0) * ρ.matrix (1, 0) (1, 0) * star (ψ (1, 0))
              = (ψ (1, 0) * star (ψ (1, 0))) * ρ.matrix (1, 0) (1, 0) := by ring
            _ = (star (ψ (0, 0)) * star (star (ψ (0, 0)))) * ρ.matrix (1, 0) (1, 0) := by rw [h1, h2]
            _ = star (ψ (0, 0)) * ρ.matrix (1, 0) (1, 0) * star (star (ψ (0, 0))) := by ring
        · simp [hρ1_10]
        · simp [hρ1_01]
        · have h1 : ψ (1, 1) * star (ψ (1, 1)) = 1 := by rw [mul_comm]; exact hψ (1, 1)
          have h2 : star (ψ (0, 1)) * star (star (ψ (0, 1))) = 1 := by rw [star_star]; exact hψ (0, 1)
          simp only [Fin.mk_one, Fin.isValue, qubit_one_ne_zero, ite_false]
          calc ψ (1, 1) * ρ.matrix (1, 1) (1, 1) * star (ψ (1, 1))
              = (ψ (1, 1) * star (ψ (1, 1))) * ρ.matrix (1, 1) (1, 1) := by ring
            _ = (star (ψ (0, 1)) * star (star (ψ (0, 1)))) * ρ.matrix (1, 1) (1, 1) := by rw [h1, h2]
            _ = star (ψ (0, 1)) * ρ.matrix (1, 1) (1, 1) * star (star (ψ (0, 1))) := by ring
    rw [hCong]
    exact hρPT.mul_mul_conjTranspose_same (Matrix.diagonal ψ')
  rcases hZero with hβ0 | hα0
  · exact hAux ω hPT hωEqA hβ0 φ hφ
  · let ωS : Density Path := ω.reindex (Equiv.prodComm Qubit Qubit)
    have hPTS : (Classification.partialTranspose ωS.matrix).PosSemidef := by
      have hRel : Classification.partialTranspose ωS.matrix =
          (swapPathMatrix (Classification.partialTranspose ω.matrix))ᵀ := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp [ωS, Classification.partialTranspose, swapPathMatrix, Matrix.transpose_apply,
          Matrix.submatrix_apply, Density.reindex]
      rw [hRel]
      exact posSemidef_transpose _ (posSemidef_swapPathMatrix _ hPT)
    have hRes := hAux ωS hPTS (fun b1 b2 => hωEqB b1 b2) hα0 (fun p => φ p.swap) (fun p => hφ p.swap)
    have hRel2 : Classification.partialTranspose (Matrix.diagonal φ * ω.matrix * (Matrix.diagonal φ)ᴴ) =
        (swapPathMatrix (Classification.partialTranspose
          (Matrix.diagonal (fun p : Path => φ p.swap) * ωS.matrix *
            (Matrix.diagonal (fun p : Path => φ p.swap))ᴴ)))ᵀ := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [Classification.partialTranspose, swapPathMatrix, Matrix.transpose_apply,
        Matrix.submatrix_apply, ωS, Density.reindex]
    rw [hRel2]
    exact posSemidef_transpose _ (posSemidef_swapPathMatrix _ hRes)

/-- **Factoring-Phase Monomial PPT Lemma (`r3_eqAB_factor_phase_ppt`):**
If `φ (0, 0) * star (φ (0, 1)) * star (φ (1, 0)) * φ (1, 1) = 1`, then `Matrix.diagonal φ = UA ⊗ UB`,
so conjugating any PPT `ω` by `Matrix.diagonal φ` preserves PPT! -/
theorem r3_eqAB_factor_phase_ppt (ω : Density Path)
    (hPT : (Classification.partialTranspose ω.matrix).PosSemidef)
    (φ : Path → ℂ) (hφ : ∀ p, star (φ p) * φ p = 1)
    (hFac : φ (0, 0) * star (φ (0, 1)) * star (φ (1, 0)) * φ (1, 1) = 1) :
    (Classification.partialTranspose
      (Matrix.diagonal φ * ω.matrix * (Matrix.diagonal φ)ᴴ)).PosSemidef := by
  let uA : Qubit → ℂ := fun a => match a with | 0 => 1 | 1 => φ (1, 0) * star (φ (0, 0))
  let uB : Qubit → ℂ := fun b => φ (0, b)
  have hFactor : ∀ a b : Qubit, φ (a, b) = uA a * uB b := by
    intro a b
    match a, b with
    | 0, 0 => simp [uA, uB]
    | 0, 1 => simp [uA, uB]
    | 1, 0 =>
      simp only [uA, uB]
      calc φ (1, 0) = φ (1, 0) * (star (φ (0, 0)) * φ (0, 0)) := by rw [hφ (0, 0), mul_one]
        _ = φ (1, 0) * star (φ (0, 0)) * φ (0, 0) := by ring
    | 1, 1 =>
      simp only [uA, uB]
      have h00 : φ (0, 0) * star (φ (0, 0)) = 1 := by rw [mul_comm]; exact hφ (0, 0)
      have h01 : star (φ (0, 1)) * φ (0, 1) = 1 := hφ (0, 1)
      have h10 : φ (1, 0) * star (φ (1, 0)) = 1 := by rw [mul_comm]; exact hφ (1, 0)
      calc φ (1, 1)
          = (φ (0, 0) * star (φ (0, 0))) * (φ (1, 0) * star (φ (1, 0))) * (star (φ (0, 1)) * φ (0, 1)) * φ (1, 1) := by
              rw [h00, h10, h01]; ring
        _ = (φ (1, 0) * star (φ (0, 0)) * φ (0, 1)) * (φ (0, 0) * star (φ (0, 1)) * star (φ (1, 0)) * φ (1, 1)) := by
              ring
        _ = φ (1, 0) * star (φ (0, 0)) * φ (0, 1) := by rw [hFac, mul_one]
  let UA : CMatrix Qubit Qubit := Matrix.diagonal uA
  let UB : CMatrix Qubit Qubit := Matrix.diagonal uB
  have hEq : Matrix.diagonal φ = UA ⊗ₖ UB := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [UA, UB, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2
    · subst ha; subst hb; simp [hFactor a1 b1]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  rw [hEq]
  exact partialTranspose_conj_local_posSemidef UA UB ω.matrix hPT

/-- **6-Line Universal Anti-CNOT Kill (`r3_case4_anti_cnot`):**
In `r = 3` `Equator A + Equator B`, no anti-diagonal `2×2` unitary `V = [[0, v0], [v1, 0]]` can satisfy
both `V * reducedB ω * Vᴴ = reducedB ω` AND `star v0 * ω (0, 0) (1, 1) = star v1 * ω (0, 1) (1, 0)`! -/
theorem r3_case4_anti_cnot (ω : Density Path)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ω.matrix) = 3)
    (hωEqA : ∀ b1 b2 : Qubit, ω.matrix (0, b1) (0, b2) = ω.matrix (1, b1) (1, b2))
    (hωEqB : ∀ a1 a2 : Qubit, ω.matrix (a1, 0) (a2, 0) = ω.matrix (a1, 1) (a2, 1))
    (v0 v1 : ℂ) (hv0 : star v0 * v0 = 1) (hv1 : star v1 * v1 = 1)
    (hβ : v0 * star v1 * ω.matrix (0, 1) (0, 0) = ω.matrix (0, 0) (0, 1))
    (hγδ : star v0 * ω.matrix (0, 0) (1, 1) = star v1 * ω.matrix (0, 1) (1, 0)) :
    False := by
  have hv0_ne : v0 ≠ 0 := fun h => by simp [h] at hv0
  have hsv0_ne : star v0 ≠ 0 := star_ne_zero.mpr hv0_ne
  -- Define `L : Mat(2,2) →ₗ[ℂ] (ℂ × ℂ)` by `M ↦ (M 0 0 - M 1 1, star v0 * M 0 1 - star v1 * M 1 0)`.
  let L : CMatrix Qubit Qubit →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun M => (M 0 0 - M 1 1, star v0 * M 0 1 - star v1 * M 1 0)
      map_add' := fun M N => by ext <;> simp <;> ring
      map_smul' := fun c M => by ext <;> simp <;> ring }
  -- Every `B`-slice `sliceA (swapPathMatrix ω.matrix) O` lies in `ker L`!
  have hSub : sliceSubspaceA (swapPathMatrix ω.matrix) ≤ LinearMap.ker L := by
    intro Y hY
    rcases hY with ⟨O, rfl⟩
    rw [LinearMap.mem_ker]
    have hHerm : ∀ p q : Path, star (ω.matrix q p) = ω.matrix p q := fun p q => by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun ω.positive.isHermitian.eq p) q
    have hβ' : star v0 * ω.matrix (0, 0) (0, 1) - star v1 * ω.matrix (0, 1) (0, 0) = 0 := by
      calc star v0 * ω.matrix (0, 0) (0, 1) - star v1 * ω.matrix (0, 1) (0, 0)
          = star v0 * (v0 * star v1 * ω.matrix (0, 1) (0, 0)) - star v1 * ω.matrix (0, 1) (0, 0) := by rw [hβ]
        _ = (star v0 * v0) * star v1 * ω.matrix (0, 1) (0, 0) - star v1 * ω.matrix (0, 1) (0, 0) := by ring
        _ = 0 := by rw [hv0]; ring
    have hγδ' : star v0 * ω.matrix (1, 0) (0, 1) - star v1 * ω.matrix (1, 1) (0, 0) = 0 := by
      have hConj := congrArg star hγδ
      simp only [star_mul', star_star, hHerm] at hConj
      have hv0' : v0 * star v0 = 1 := by rw [mul_comm]; exact hv0
      have hv1' : v1 * star v1 = 1 := by rw [mul_comm]; exact hv1
      calc star v0 * ω.matrix (1, 0) (0, 1) - star v1 * ω.matrix (1, 1) (0, 0)
          = star v0 * (v1 * star v1) * ω.matrix (1, 0) (0, 1) -
            star v1 * (v0 * star v0) * ω.matrix (1, 1) (0, 0) := by rw [hv1', hv0']; ring
        _ = star v0 * star v1 * (v1 * ω.matrix (1, 0) (0, 1) - v0 * ω.matrix (1, 1) (0, 0)) := by ring
        _ = 0 := by rw [← hConj, sub_self, mul_zero]
    ext
    · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, sliceALinear, sliceA, swapPathMatrix,
        Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Fin.sum_univ_two,
        Fin.isValue, Prod.fst_zero]
      have h00 := hωEqB 0 0; have h01 := hωEqB 0 1; have h10 := hωEqB 1 0; have h11 := hωEqB 1 1
      linear_combination O 0 0 * h00 + O 1 0 * h01 + O 0 1 * h10 + O 1 1 * h11
    · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, sliceALinear, sliceA, swapPathMatrix,
        Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Fin.sum_univ_two,
        Fin.isValue, Prod.snd_zero]
      have ha01 := hωEqA 0 1; have ha10 := hωEqA 1 0
      linear_combination O 0 0 * hβ' + O 1 1 * hβ' - O 1 1 * star v0 * ha01 + O 1 1 * star v1 * ha10 +
        O 1 0 * (hγδ) + O 0 1 * hγδ'
  -- `L` is surjective onto `ℂ × ℂ` (dimension 2), so `finrank (ker L) = 4 - 2 = 2`!
  have hSurj : Function.Surjective L := by
    intro ⟨z1, z2⟩
    refine ⟨z1 • matUnit (0 : Qubit) 0 + (z2 * (star v0)⁻¹) • matUnit (0 : Qubit) 1, ?_⟩
    ext
    · simp [L, matUnit]
    · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, matUnit, and_self, ite_true, qubit_zero_ne_one, qubit_one_ne_zero, and_false,
        false_and, ite_false, mul_one, mul_zero, add_zero, zero_add, sub_zero]
      calc star v0 * (z2 * (star v0)⁻¹) = (star v0 * (star v0)⁻¹) * z2 := by ring
        _ = z2 := by rw [mul_inv_cancel₀ hsv0_ne, one_mul]
  have hRk := LinearMap.finrank_range_add_finrank_ker L
  have hRange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hSurj
  rw [hRange, finrank_top] at hRk
  have hDimM : Module.finrank ℂ (CMatrix Qubit Qubit) = 4 := by
    rw [Module.finrank_matrix]; norm_num
  have hDimP : Module.finrank ℂ (ℂ × ℂ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [hDimM, hDimP] at hRk
  have hLe : Module.finrank ℂ (sliceSubspaceA (swapPathMatrix ω.matrix)) ≤
      Module.finrank ℂ (LinearMap.ker L) := Submodule.finrank_mono hSub
  rw [finrank_sliceSubspaceA_swap, hr3] at hLe
  omega

/-- **General 2-Way B-Split Non-Straddling & Same-`sA` Law (`r3_case4_bSplit_no_straddle_and_same_sA`):**
If `W ∈ ctx.G` is a 2-way B-split on `{i0, i1}` (`i0 ≠ i1`, `l0 ≠ l1`, `sB0 ≠ sB1`, unitaries `UA0, UA1`),
then for ANY `g` (`localLiftA g ∈ ctx.G`, `IsR3EquatorGate g`):
1. `isMg l0 ↔ isMg l1` (`g` cannot be Type-A on one of `{l0, l1}` and Type-M on the other!), AND
2. if `g` is Type-A on both `l0` (output `sA0`) and `l1` (output `sA1`), then `sA0 = sA1`! -/
theorem r3_case4_bSplit_no_straddle_and_same_sA (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqB : ∀ a1 a2 : Qubit, ctx.ω.matrix (a1, 0) (a2, 0) = ctx.ω.matrix (a1, 1) (a2, 1))
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (i0 i1 l0 l1 : Qubit × B) (hi01 : i0 ≠ i1) (_hl01 : l0 ≠ l1)
    (sB0 sB1 : Qubit) (hsB : sB0 ≠ sB1)
    (UA0 UA1 : CMatrix Qubit Qubit)
    (hUA0 : UA0ᴴ * UA0 = 1 ∧ UA0 * UA0ᴴ = 1)
    (hUA1 : UA1ᴴ * UA1 = 1 ∧ UA1 * UA1ᴴ = 1)
    (α0 α1 γ0 γ1 : ℂ)
    (hα0 : star α0 * α0 = 1) (hα1 : star α1 * α1 = 1)
    (hγ0 : star γ0 * γ0 = 1) (hγ1 : star γ1 * γ1 = 1)
    (hW_i0_0 : ∀ a a' b' m', W ((a', b'), m') ((a, 0), i0) = if b' = sB0 ∧ m' = l0 then α0 * UA0 a' a else 0)
    (hW_i0_1 : ∀ a a' b' m', W ((a', b'), m') ((a, 1), i0) = if b' = sB0 ∧ m' = l1 then α1 * UA1 a' a else 0)
    (hW_i1_0 : ∀ a a' b' m', W ((a', b'), m') ((a, 0), i1) = if b' = sB1 ∧ m' = l0 then γ0 * UA0 a' a else 0)
    (hW_i1_1 : ∀ a a' b' m', W ((a', b'), m') ((a, 1), i1) = if b' = sB1 ∧ m' = l1 then γ1 * UA1 a' a else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (isMg : (Qubit × B) → Prop)
    (hMg : ∀ i, isMg i → ∃ m U, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ a c m', g (c, m') (a, i) = if m' = m then U c a else 0)
    (hAg : ∀ i, ¬ isMg i → ∃ j k0 k1 s α β γ δ,
      ¬ isMg j ∧ j ≠ i ∧ k0 ≠ k1 ∧
      star α * α = 1 ∧ star β * β = 1 ∧ star γ * γ = 1 ∧ star δ * δ = 1 ∧
      α * δ + β * γ = 0 ∧
      (∀ c m', g (c, m') (0, i) = if c = s ∧ m' = k0 then α else 0) ∧
      (∀ c m', g (c, m') (1, i) = if c = s ∧ m' = k1 then β else 0) ∧
      (∀ c m', g (c, m') (0, j) = if c ≠ s ∧ m' = k0 then γ else 0) ∧
      (∀ c m', g (c, m') (1, j) = if c ≠ s ∧ m' = k1 then δ else 0)) :
    (isMg l0 ↔ isMg l1) ∧
    (∀ (sA0 sA1 : Qubit),
      (∀ c a m', c ≠ sA0 → g (c, m') (a, l0) = 0) →
      (∀ c a m', c ≠ sA1 → g (c, m') (a, l1) = 0) → sA0 = sA1) := by
  -- Helper: compute `((localLiftA g * W) * (ω ⊗ E_{i0, i1}) * (localLiftA g * W)ᴴ)` summed over `m'`!
  have hωA_posDef : (reducedA ctx.ω.matrix).PosDef :=
    reducedA_posDef_of_finrank_ge_two ctx.ω (by omega)
  have hω0_half : ∀ a1 a2 : Qubit, ctx.ω.matrix (a1, 0) (a2, 0) = (1 / 2 : ℂ) * reducedA ctx.ω.matrix a1 a2 := by
    intro a1 a2; simp only [reducedA, Fin.sum_univ_two, hωEqB a1 a2]; ring
  have hω1_half : ∀ a1 a2 : Qubit, ctx.ω.matrix (a1, 1) (a2, 1) = (1 / 2 : ℂ) * reducedA ctx.ω.matrix a1 a2 := by
    intro a1 a2; simp only [reducedA, Fin.sum_univ_two, hωEqB a1 a2]; ring
  let GW : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := localLiftA g * W
  have hGW_mem : GW ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hAnn := b1_annihilates_matter ctx hB1 GW hGW_mem i0 i1 hi01
  -- Expand `GW ((a', b'), m') ((a, b), i0)` and `((a, b), i1)`!
  have hAct0 : ∀ a a' b' m',
      GW ((a', b'), m') ((a, 0), i0) =
        if b' = sB0 then α0 * ∑ x : Qubit, g (a', m') (x, l0) * UA0 x a else 0 := by
    intro a a' b' m'
    dsimp only [GW]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single l0]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single sB0]
      · by_cases hb : b' = sB0
        · subst hb; rw [if_pos rfl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by
            rw [localLiftA_apply, if_pos rfl, one_mul, hW_i0_0, if_pos ⟨rfl, rfl⟩]; ring
        · rw [if_neg hb]; apply Finset.sum_eq_zero; intro x _
          rw [localLiftA_apply, if_neg hb, zero_mul, zero_mul]
      · intro b2 _ hb2; apply Finset.sum_eq_zero; intro x _
        rw [hW_i0_0, if_neg (fun h => hb2 h.1), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ sB0)).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _
      rw [hW_i0_0, if_neg (fun h => hmx h.2), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ l0)).elim
  have hAct1 : ∀ a a' b' m',
      GW ((a', b'), m') ((a, 1), i0) =
        if b' = sB0 then α1 * ∑ x : Qubit, g (a', m') (x, l1) * UA1 x a else 0 := by
    intro a a' b' m'
    dsimp only [GW]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single l1]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single sB0]
      · by_cases hb : b' = sB0
        · subst hb; rw [if_pos rfl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by
            rw [localLiftA_apply, if_pos rfl, one_mul, hW_i0_1, if_pos ⟨rfl, rfl⟩]; ring
        · rw [if_neg hb]; apply Finset.sum_eq_zero; intro x _
          rw [localLiftA_apply, if_neg hb, zero_mul, zero_mul]
      · intro b2 _ hb2; apply Finset.sum_eq_zero; intro x _
        rw [hW_i0_1, if_neg (fun h => hb2 h.1), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ sB0)).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _
      rw [hW_i0_1, if_neg (fun h => hmx h.2), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ l1)).elim
  have hAct0' : ∀ a a' b' m',
      GW ((a', b'), m') ((a, 0), i1) =
        if b' = sB1 then γ0 * ∑ x : Qubit, g (a', m') (x, l0) * UA0 x a else 0 := by
    intro a a' b' m'
    dsimp only [GW]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single l0]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single sB1]
      · by_cases hb : b' = sB1
        · subst hb; rw [if_pos rfl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by
            rw [localLiftA_apply, if_pos rfl, one_mul, hW_i1_0, if_pos ⟨rfl, rfl⟩]; ring
        · rw [if_neg hb]; apply Finset.sum_eq_zero; intro x _
          rw [localLiftA_apply, if_neg hb, zero_mul, zero_mul]
      · intro b2 _ hb2; apply Finset.sum_eq_zero; intro x _
        rw [hW_i1_0, if_neg (fun h => hb2 h.1), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ sB1)).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _
      rw [hW_i1_0, if_neg (fun h => hmx h.2), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ l0)).elim
  have hAct1' : ∀ a a' b' m',
      GW ((a', b'), m') ((a, 1), i1) =
        if b' = sB1 then γ1 * ∑ x : Qubit, g (a', m') (x, l1) * UA1 x a else 0 := by
    intro a a' b' m'
    dsimp only [GW]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single l1]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single sB1]
      · by_cases hb : b' = sB1
        · subst hb; rw [if_pos rfl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by
            rw [localLiftA_apply, if_pos rfl, one_mul, hW_i1_1, if_pos ⟨rfl, rfl⟩]; ring
        · rw [if_neg hb]; apply Finset.sum_eq_zero; intro x _
          rw [localLiftA_apply, if_neg hb, zero_mul, zero_mul]
      · intro b2 _ hb2; apply Finset.sum_eq_zero; intro x _
        rw [hW_i1_1, if_neg (fun h => hb2 h.1), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ sB1)).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _
      rw [hW_i1_1, if_neg (fun h => hmx h.2), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ l1)).elim
  -- Helper: evaluate `hAnn` at `((a', sB0), (a', sB1))`!
  have hAnnEval : ∀ a' : Qubit,
      ∑ m' : Qubit × B,
        ∑ p1 : Path, ∑ p2 : Path,
          GW ((a', sB0), m') (p1, i0) * ctx.ω.matrix p1 p2 *
            star (GW ((a', sB1), m') (p2, i1)) = 0 := by
    intro a'
    have h0 := congrFun (congrFun hAnn (a', sB0)) (a', sB1)
    simp only [partialTraceRight, Matrix.zero_apply] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun m' _ => ?_
    symm
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i1]
    · trans (∑ p2 : Path, ∑ p1 : Path,
        GW ((a', sB0), m') (p1, i0) * ctx.ω.matrix p1 p2 *
          star (GW ((a', sB1), m') (p2, i1)))
      · refine Finset.sum_congr rfl fun p2 _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i0]
        · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p1 _ => by simp [mul_assoc]
        · intro x _ hx; apply Finset.sum_eq_zero; intro p1 _; simp [hx]
        · intro hmem; exact (hmem (Finset.mem_univ i0)).elim
      · exact Finset.sum_comm
    · intro x _ hx; apply Finset.sum_eq_zero; intro p2 _
      have hZ : ∑ y : Whole (Qubit × B), GW ((a', sB0), m') y *
          (ctx.ω.matrix y.1 p2 * if y.2 = i0 ∧ x = i1 then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro y _; simp [hx]
      rw [hZ, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ i1)).elim
  -- Helper: if `g (a', ·) (·, l1) = 0` identically, then `g` CANNOT be Type-M on `l0`!
  have hKillM0 : ∀ a' : Qubit, (∀ x m', g (a', m') (x, l1) = 0) → ¬ isMg l0 := by
    intro a' hg1z his0
    obtain ⟨m0, U0, hU01, hU02, hg0⟩ := hMg l0 his0
    have hZ := hAnnEval a'
    rw [Finset.sum_eq_single m0] at hZ
    · have hSum : (∑ p1 : Path, ∑ p2 : Path,
          GW ((a', sB0), m0) (p1, i0) * ctx.ω.matrix p1 p2 *
            star (GW ((a', sB1), m0) (p2, i1))) =
          (α0 * star γ0 * (1 / 2 : ℂ)) * ((U0 * UA0) * reducedA ctx.ω.matrix * (U0 * UA0)ᴴ) a' a' := by
        have hCol0 : ∀ a : Qubit, GW ((a', sB0), m0) ((a, 0), i0) = α0 * (U0 * UA0) a' a := by
          intro a; rw [hAct0, if_pos rfl, Matrix.mul_apply]
          congr 1; exact Finset.sum_congr rfl fun x _ => by rw [hg0, if_pos rfl]
        have hCol0' : ∀ a : Qubit, GW ((a', sB1), m0) ((a, 0), i1) = γ0 * (U0 * UA0) a' a := by
          intro a; rw [hAct0', if_pos rfl, Matrix.mul_apply]
          congr 1; exact Finset.sum_congr rfl fun x _ => by rw [hg0, if_pos rfl]
        have hCol1 : ∀ a : Qubit, GW ((a', sB0), m0) ((a, 1), i0) = 0 := by
          intro a; rw [hAct1, if_pos rfl]; simp [hg1z]
        have hCol1' : ∀ a : Qubit, GW ((a', sB1), m0) ((a, 1), i1) = 0 := by
          intro a; rw [hAct1', if_pos rfl]; simp [hg1z]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, hCol0, hCol0', hCol1, hCol1',
          zero_mul, star_zero, mul_zero, add_zero, hω0_half, Matrix.mul_apply, Matrix.conjTranspose_apply,
          star_mul']
        ring
      rw [hSum] at hZ
      have hα0_ne : α0 ≠ 0 := fun h => by simp [h] at hα0
      have hγ0_ne : γ0 ≠ 0 := fun h => by simp [h] at hγ0
      have hCoef : α0 * star γ0 * (1 / 2 : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hα0_ne (star_ne_zero.mpr hγ0_ne)) (by norm_num)
      have hDiag0 : ((U0 * UA0) * reducedA ctx.ω.matrix * (U0 * UA0)ᴴ) a' a' = 0 :=
        (mul_eq_zero.mp hZ).resolve_left hCoef
      let v : Qubit → ℂ := fun a => star ((U0 * UA0) a' a)
      have hv_ne : v ≠ 0 := by
        intro hv
        have h1 := congrFun (congrFun (show (U0 * UA0) * (U0 * UA0)ᴴ = 1 by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UA0, hUA0.2,
            Matrix.one_mul, hU02]) a') a'
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
        have h0 : ∑ x : Qubit, (U0 * UA0) a' x * (U0 * UA0)ᴴ x a' = 0 :=
          Finset.sum_eq_zero fun x _ => by
            have hx : star ((U0 * UA0) a' x) = 0 := congrFun hv x
            simp [Matrix.conjTranspose_apply, hx]
        rw [h0] at h1; norm_num at h1
      have hQuad : star v ⬝ᵥ (reducedA ctx.ω.matrix).mulVec v =
          ((U0 * UA0) * reducedA ctx.ω.matrix * (U0 * UA0)ᴴ) a' a' := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, v, star_star, Fin.sum_univ_two, Fin.isValue]
        ring
      have hPos := (Matrix.posDef_iff_dotProduct_mulVec.mp hωA_posDef).2 hv_ne
      rw [hQuad, hDiag0] at hPos
      exact lt_irrefl _ hPos
    · intro mx _ hmx
      apply Finset.sum_eq_zero; intro ⟨a1, b1⟩ _; apply Finset.sum_eq_zero; intro ⟨a2, b2⟩ _
      match b1 with
      | 0 => rw [hAct0, if_pos rfl]; simp [hg0, hmx]
      | 1 => rw [hAct1, if_pos rfl]; simp [hg1z]
    · intro hmem; exact (hmem (Finset.mem_univ m0)).elim
  -- Symmetric helper: if `g (a', ·) (·, l0) = 0` identically, then `g` CANNOT be Type-M on `l1`!
  have hKillM1 : ∀ a' : Qubit, (∀ x m', g (a', m') (x, l0) = 0) → ¬ isMg l1 := by
    intro a' hg0z his1
    obtain ⟨m1, U1, hU11, hU12, hg1⟩ := hMg l1 his1
    have hZ := hAnnEval a'
    rw [Finset.sum_eq_single m1] at hZ
    · have hSum : (∑ p1 : Path, ∑ p2 : Path,
          GW ((a', sB0), m1) (p1, i0) * ctx.ω.matrix p1 p2 *
            star (GW ((a', sB1), m1) (p2, i1))) =
          (α1 * star γ1 * (1 / 2 : ℂ)) * ((U1 * UA1) * reducedA ctx.ω.matrix * (U1 * UA1)ᴴ) a' a' := by
        have hCol1 : ∀ a : Qubit, GW ((a', sB0), m1) ((a, 1), i0) = α1 * (U1 * UA1) a' a := by
          intro a; rw [hAct1, if_pos rfl, Matrix.mul_apply]
          congr 1; exact Finset.sum_congr rfl fun x _ => by rw [hg1, if_pos rfl]
        have hCol1' : ∀ a : Qubit, GW ((a', sB1), m1) ((a, 1), i1) = γ1 * (U1 * UA1) a' a := by
          intro a; rw [hAct1', if_pos rfl, Matrix.mul_apply]
          congr 1; exact Finset.sum_congr rfl fun x _ => by rw [hg1, if_pos rfl]
        have hCol0 : ∀ a : Qubit, GW ((a', sB0), m1) ((a, 0), i0) = 0 := by
          intro a; rw [hAct0, if_pos rfl]; simp [hg0z]
        have hCol0' : ∀ a : Qubit, GW ((a', sB1), m1) ((a, 0), i1) = 0 := by
          intro a; rw [hAct0', if_pos rfl]; simp [hg0z]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, hCol0, hCol0', hCol1, hCol1',
          zero_mul, star_zero, mul_zero, zero_add, hω1_half, Matrix.mul_apply, Matrix.conjTranspose_apply,
          star_mul']
        ring
      rw [hSum] at hZ
      have hα1_ne : α1 ≠ 0 := fun h => by simp [h] at hα1
      have hγ1_ne : γ1 ≠ 0 := fun h => by simp [h] at hγ1
      have hCoef : α1 * star γ1 * (1 / 2 : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hα1_ne (star_ne_zero.mpr hγ1_ne)) (by norm_num)
      have hDiag0 : ((U1 * UA1) * reducedA ctx.ω.matrix * (U1 * UA1)ᴴ) a' a' = 0 :=
        (mul_eq_zero.mp hZ).resolve_left hCoef
      let v : Qubit → ℂ := fun a => star ((U1 * UA1) a' a)
      have hv_ne : v ≠ 0 := by
        intro hv
        have h1 := congrFun (congrFun (show (U1 * UA1) * (U1 * UA1)ᴴ = 1 by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UA1, hUA1.2,
            Matrix.one_mul, hU12]) a') a'
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
        have h0 : ∑ x : Qubit, (U1 * UA1) a' x * (U1 * UA1)ᴴ x a' = 0 :=
          Finset.sum_eq_zero fun x _ => by
            have hx : star ((U1 * UA1) a' x) = 0 := congrFun hv x
            simp [Matrix.conjTranspose_apply, hx]
        rw [h0] at h1; norm_num at h1
      have hQuad : star v ⬝ᵥ (reducedA ctx.ω.matrix).mulVec v =
          ((U1 * UA1) * reducedA ctx.ω.matrix * (U1 * UA1)ᴴ) a' a' := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, v, star_star, Fin.sum_univ_two, Fin.isValue]
        ring
      have hPos := (Matrix.posDef_iff_dotProduct_mulVec.mp hωA_posDef).2 hv_ne
      rw [hQuad, hDiag0] at hPos
      exact lt_irrefl _ hPos
    · intro mx _ hmx
      apply Finset.sum_eq_zero; intro ⟨a1, b1⟩ _; apply Finset.sum_eq_zero; intro ⟨a2, b2⟩ _
      match b1 with
      | 0 => rw [hAct0, if_pos rfl]; simp [hg0z]
      | 1 => rw [hAct1, if_pos rfl]; simp [hg1, hmx]
    · intro hmem; exact (hmem (Finset.mem_univ m1)).elim
  constructor
  · constructor
    · intro his0; by_contra hnot1
      obtain ⟨_, _, _, sA1, _, _, _, _, _, _, _, _, _, _, _, _, hg1_0, hg1_1, _, _⟩ := hAg l1 hnot1
      let a' : Qubit := if sA1 = 0 then 1 else 0
      have ha'ne : a' ≠ sA1 := by fin_cases sA1 <;> decide
      exact hKillM0 a' (fun x m' => by match x with | 0 => rw [hg1_0, if_neg (fun h => ha'ne h.1)] | 1 => rw [hg1_1, if_neg (fun h => ha'ne h.1)]) his0
    · intro his1; by_contra hnot0
      obtain ⟨_, _, _, sA0, _, _, _, _, _, _, _, _, _, _, _, _, hg0_0, hg0_1, _, _⟩ := hAg l0 hnot0
      let a' : Qubit := if sA0 = 0 then 1 else 0
      have ha'ne : a' ≠ sA0 := by fin_cases sA0 <;> decide
      exact hKillM1 a' (fun x m' => by match x with | 0 => rw [hg0_0, if_neg (fun h => ha'ne h.1)] | 1 => rw [hg0_1, if_neg (fun h => ha'ne h.1)]) his1
  · -- Part 2: if `g` vanishes off `sA0` on `l0` and off `sA1` on `l1`, then `sA0 = sA1`!
    intro sA0 sA1 hg0z hg1z
    by_contra hsNe
    have hZ := hAnnEval sA0
    have hNo1 : ∀ a m', GW ((sA0, sB0), m') ((a, 1), i0) = 0 := fun a m' => by
      rw [hAct1, if_pos rfl]; simp [hg1z sA0 _ m' hsNe]
    have hNo1' : ∀ a m', GW ((sA0, sB1), m') ((a, 1), i1) = 0 := fun a m' => by
      rw [hAct1', if_pos rfl]; simp [hg1z sA0 _ m' hsNe]
    have hTerm : ∑ m' : Qubit × B, ∑ p1 : Path, ∑ p2 : Path,
          GW ((sA0, sB0), m') (p1, i0) * ctx.ω.matrix p1 p2 *
            star (GW ((sA0, sB1), m') (p2, i1)) =
        α0 * star γ0 * (1 / 2 : ℂ) := by
      have hgU := localLiftA_unitary g (ctx.hG_unit _ hg).1
      have hGOrth : ∀ x1 x2 : Qubit,
          ∑ m' : Qubit × B, g (sA0, m') (x1, l0) * star (g (sA0, m') (x2, l0)) =
            if x1 = x2 then 1 else 0 := by
        intro x1 x2
        have h1 := congrFun (congrFun hgU.2 (x2, l0)) (x1, l0)
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single sA0] at h1
        · have hRhs : (1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (x2, l0) (x1, l0) =
              if x1 = x2 then 1 else 0 := by
            simp only [Matrix.one_apply, Prod.mk.injEq, and_true, eq_comm]
          rw [hRhs] at h1
          rw [← h1]
          refine Finset.sum_congr rfl fun m' _ => by simp [Matrix.conjTranspose_apply, mul_comm]
        · intro c _ hc; apply Finset.sum_eq_zero; intro m' _
          simp [Matrix.conjTranspose_apply, hg0z c x1 m' hc]
        · intro hmem; exact (hmem (Finset.mem_univ sA0)).elim
      have hExpand : ∀ m' : Qubit × B,
          (∑ p1 : Path, ∑ p2 : Path,
            GW ((sA0, sB0), m') (p1, i0) * ctx.ω.matrix p1 p2 *
              star (GW ((sA0, sB1), m') (p2, i1))) =
          (α0 * star γ0 * (1 / 2 : ℂ)) *
            ∑ x1 : Qubit, ∑ x2 : Qubit,
              (g (sA0, m') (x1, l0) * star (g (sA0, m') (x2, l0))) *
                (UA0 * reducedA ctx.ω.matrix * UA0ᴴ) x1 x2 := by
        intro m'
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, hNo1, hNo1',
          zero_mul, star_zero, mul_zero, add_zero, hAct0, hAct0', ite_true, hω0_half,
          Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul', star_add]
        ring
      simp_rw [hExpand]
      rw [← Finset.mul_sum]
      have hSwapSum : (∑ m' : Qubit × B, ∑ x1 : Qubit, ∑ x2 : Qubit,
          g (sA0, m') (x1, l0) * star (g (sA0, m') (x2, l0)) *
            (UA0 * reducedA ctx.ω.matrix * UA0ᴴ) x1 x2) =
          Matrix.trace (UA0 * reducedA ctx.ω.matrix * UA0ᴴ) := by
        trans (∑ x1 : Qubit, ∑ x2 : Qubit,
          (∑ m' : Qubit × B, g (sA0, m') (x1, l0) * star (g (sA0, m') (x2, l0))) *
            (UA0 * reducedA ctx.ω.matrix * UA0ᴴ) x1 x2)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x2 _ => by rw [Finset.sum_mul]
        · simp_rw [hGOrth]
          simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      rw [hSwapSum, Matrix.trace_mul_cycle, hUA0.1, Matrix.one_mul, trace_reducedA ctx.ω, mul_one]
    rw [hTerm] at hZ
    have hα0_ne : α0 ≠ 0 := fun h => by simp [h] at hα0
    have hγ0_ne : γ0 ≠ 0 := fun h => by simp [h] at hγ0
    have hNe : α0 * star γ0 * (1 / 2 : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hα0_ne (star_ne_zero.mpr hγ0_ne)) (by norm_num)
    exact hNe hZ

/-- `Is2WayASplitOn W i0 i1 k0 k1`: `W` acts as a 2-way `Z_A`-splitting gate on `{i0, i1} → {k0, k1}`
with `i0 ≠ i1`, `k0 ≠ k1`, fixed output qubit `sA`, unitaries `VB0, VB1`, and phases `α, β, γ, δ`
satisfying `α * δ + β * γ = 0`. -/
def Is2WayASplitOn {M : Type*} [Fintype M] [DecidableEq M]
    (W : CMatrix (Whole M) (Whole M)) (i0 i1 k0 k1 : M) : Prop :=
  i0 ≠ i1 ∧ k0 ≠ k1 ∧
  ∃ (sA : Qubit) (VB0 VB1 : CMatrix Qubit Qubit) (α β γ δ : ℂ),
    VB0ᴴ * VB0 = 1 ∧ VB0 * VB0ᴴ = 1 ∧ VB1ᴴ * VB1 = 1 ∧ VB1 * VB1ᴴ = 1 ∧
    star α * α = 1 ∧ star β * β = 1 ∧ star γ * γ = 1 ∧ star δ * δ = 1 ∧
    α * δ + β * γ = 0 ∧
    (∀ b a' b' m', W ((a', b'), m') ((0, b), i0) = if a' = sA ∧ m' = k0 then α * VB0 b' b else 0) ∧
    (∀ b a' b' m', W ((a', b'), m') ((1, b), i0) = if a' = sA ∧ m' = k1 then β * VB1 b' b else 0) ∧
    (∀ b a' b' m', W ((a', b'), m') ((0, b), i1) = if a' ≠ sA ∧ m' = k0 then γ * VB0 b' b else 0) ∧
    (∀ b a' b' m', W ((a', b'), m') ((1, b), i1) = if a' ≠ sA ∧ m' = k1 then δ * VB1 b' b else 0)

/-- The extended `A`-splitting chamber `InEA ctx`: mediators reachable as either output of a 2-way
`Z_A`-split `W ∈ ctx.G`. -/
def InEA (ctx : QuantumContext B) (m : Qubit × B) : Prop :=
  ∃ W ∈ ctx.G, ∃ i0 i1 k0 k1, Is2WayASplitOn W i0 i1 k0 k1 ∧ (m = k0 ∨ m = k1)

/-- The extended `B`-splitting chamber `InEB ctx := InEA ctx.swap`. -/
def InEB (ctx : QuantumContext B) (m : Qubit × B) : Prop :=
  InEA ctx.swap m

theorem inMA_subset_inEA (ctx : QuantumContext B)
    (hGenA : ∀ g, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (m : Qubit × B) (hm : InMA ctx m) : InEA ctx m := by
  obtain ⟨g0, hg0, hT0⟩ := hm
  obtain ⟨isM0, hM0, hA0⟩ := hGenA g0 hg0
  have hnotM0 : ¬ isM0 m := (isR3EquatorGate_typeA_iff g0 isM0 hM0 hA0 m).mp hT0
  obtain ⟨mp, k0, k1, s, α, β, γ, δ, _, hmp_ne, hk01, hα, hβ, hγ, hδ, hCZ,
    hg0_0, hg0_1, hgp_0, hgp_1⟩ := hA0 m hnotM0
  have hg0U := localLiftA_unitary g0 (ctx.hG_unit _ hg0).1
  have hRowK : ∀ (k : Qubit × B) (hki : k = k0 ∨ k = k1) (c a : Qubit) (m1 : Qubit × B),
      m1 ≠ m → m1 ≠ mp → g0 (c, k) (a, m1) = 0 := by
    intro k hki c a m1 hm1 hm1p
    have h1 := congrArg Complex.re (congrFun (congrFun hg0U.1 (c, k)) (c, k))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true,
      Complex.one_re, Complex.re_sum, complex_mul_star_eq_normSq, Complex.ofReal_re] at h1
    rw [Fintype.sum_prod_type] at h1
    have hGe1 : (∑ x : Qubit × B, ∑ a1 : Qubit, Complex.normSq (g0 (c, k) (a1, x))) = 1 := by
      rwa [Finset.sum_comm] at h1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ mp),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hmp_ne.symm, Finset.mem_univ m⟩)] at hGe1
    have hPair : (∑ a1 : Qubit, Complex.normSq (g0 (c, k) (a1, m))) +
        (∑ a1 : Qubit, Complex.normSq (g0 (c, k) (a1, mp))) = 1 := by
      rcases hki with rfl | rfl
      · by_cases hcs : c = s
        · subst hcs
          have hN : Complex.normSq α = 1 := by
            have := congrArg Complex.re hα
            rwa [mul_comm, complex_mul_star_eq_normSq, Complex.ofReal_re, Complex.one_re] at this
          simp [Fin.sum_univ_two, hg0_0, hg0_1, hgp_0, hgp_1, hk01, hN]
        · have hN : Complex.normSq γ = 1 := by
            have := congrArg Complex.re hγ
            rwa [mul_comm, complex_mul_star_eq_normSq, Complex.ofReal_re, Complex.one_re] at this
          simp [Fin.sum_univ_two, hg0_0, hg0_1, hgp_0, hgp_1, hcs, hk01, hN]
      · by_cases hcs : c = s
        · subst hcs
          have hN : Complex.normSq β = 1 := by
            have := congrArg Complex.re hβ
            rwa [mul_comm, complex_mul_star_eq_normSq, Complex.ofReal_re, Complex.one_re] at this
          simp [Fin.sum_univ_two, hg0_0, hg0_1, hgp_0, hgp_1, hk01.symm, hN]
        · have hN : Complex.normSq δ = 1 := by
            have := congrArg Complex.re hδ
            rwa [mul_comm, complex_mul_star_eq_normSq, Complex.ofReal_re, Complex.one_re] at this
          simp [Fin.sum_univ_two, hg0_0, hg0_1, hgp_0, hgp_1, hcs, hk01.symm, hN]
    have hRest0 : ∑ x ∈ (Finset.univ.erase mp).erase m,
        ∑ a1 : Qubit, Complex.normSq (g0 (c, k) (a1, x)) = 0 := by linarith
    have hm1_mem : m1 ∈ (Finset.univ.erase mp).erase m :=
      Finset.mem_erase.mpr ⟨hm1, Finset.mem_erase.mpr ⟨hm1p, Finset.mem_univ m1⟩⟩
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      Finset.sum_nonneg fun a1 _ => Complex.normSq_nonneg _).mp hRest0 m1 hm1_mem
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun a1 _ =>
      Complex.normSq_nonneg _).mp hx0 a (Finset.mem_univ a))
  have hCZs : star α * star δ + star γ * star β = 0 := by
    have h := congrArg star hCZ
    simp only [star_add, star_mul, star_zero] at h
    linear_combination h
  have hStar1 : ∀ z : ℂ, star z * z = 1 → star (star z) * star z = 1 := fun z hz => by
    rw [star_star, mul_comm]; exact hz
  have hLiftAdj : (localLiftA g0)ᴴ ∈ ctx.G := ctx.hG_adj _ hg0
  have hs_cases : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases hs_cases with rfl | rfl
  · refine ⟨(localLiftA g0)ᴴ, hLiftAdj, k0, k1, m, mp, ?_, Or.inl rfl⟩
    refine ⟨hk01, hmp_ne.symm, (0 : Qubit), 1, 1, star α, star γ, star β, star δ,
      by simp, by simp, by simp, by simp,
      hStar1 α hα, hStar1 γ hγ, hStar1 β hβ, hStar1 δ hδ, hCZs, ?_, ?_, ?_, ?_⟩
    · intro b a' b' m'
      rw [Matrix.conjTranspose_apply, localLiftA_apply]
      by_cases hm' : m' = m
      · subst hm'; match a' with
        | 0 => by_cases hb : b = b' <;> simp [hg0_0, hb, Ne.symm, Matrix.one_apply]
        | 1 => simp [hg0_1, hk01]
      · by_cases hmp' : m' = mp
        · subst hmp'; match a' with
          | 0 => simp [hgp_0, hmp_ne]
          | 1 => simp [hgp_1]
        · simp [hRowK k0 (Or.inl rfl) 0 a' m' hm' hmp', hm']
    · intro b a' b' m'
      rw [Matrix.conjTranspose_apply, localLiftA_apply]
      by_cases hmp' : m' = mp
      · subst hmp'; match a' with
        | 0 => by_cases hb : b = b' <;> simp [hgp_0, hb, Ne.symm, Matrix.one_apply]
        | 1 => simp [hgp_1, hk01]
      · by_cases hm' : m' = m
        · subst hm'; match a' with
          | 0 => simp [hg0_0, hmp_ne.symm]
          | 1 => simp [hg0_1]
        · simp [hRowK k0 (Or.inl rfl) 1 a' m' hm' hmp', hmp']
    · intro b a' b' m'
      rw [Matrix.conjTranspose_apply, localLiftA_apply]
      by_cases hm' : m' = m
      · subst hm'; match a' with
        | 0 => simp [hg0_0, hk01.symm]
        | 1 => by_cases hb : b = b' <;> simp [hg0_1, hb, Ne.symm, Matrix.one_apply]
      · by_cases hmp' : m' = mp
        · subst hmp'; match a' with
          | 0 => simp [hgp_0]
          | 1 => simp [hgp_1, hmp_ne]
        · simp [hRowK k1 (Or.inr rfl) 0 a' m' hm' hmp', hm']
    · intro b a' b' m'
      rw [Matrix.conjTranspose_apply, localLiftA_apply]
      by_cases hmp' : m' = mp
      · subst hmp'; match a' with
        | 0 => simp [hgp_0, hk01.symm]
        | 1 => by_cases hb : b = b' <;> simp [hgp_1, hb, Ne.symm, Matrix.one_apply]
      · by_cases hm' : m' = m
        · subst hm'; match a' with
          | 0 => simp [hg0_0]
          | 1 => simp [hg0_1, hmp_ne.symm]
        · simp [hRowK k1 (Or.inr rfl) 1 a' m' hm' hmp', hmp']
  · refine ⟨(localLiftA g0)ᴴ, hLiftAdj, k0, k1, mp, m, ?_, Or.inr rfl⟩
    refine ⟨hk01, hmp_ne, (0 : Qubit), 1, 1, star γ, star α, star δ, star β,
      by simp, by simp, by simp, by simp,
      hStar1 γ hγ, hStar1 α hα, hStar1 δ hδ, hStar1 β hβ, by linear_combination hCZs, ?_, ?_, ?_, ?_⟩
    · intro b a' b' m'
      rw [Matrix.conjTranspose_apply, localLiftA_apply]
      by_cases hmp' : m' = mp
      · subst hmp'; match a' with
        | 0 => by_cases hb : b = b' <;> simp [hgp_0, hb, Ne.symm, Matrix.one_apply]
        | 1 => simp [hgp_1, hk01]
      · by_cases hm' : m' = m
        · subst hm'; match a' with
          | 0 => simp [hg0_0, hmp_ne.symm]
          | 1 => simp [hg0_1]
        · simp [hRowK k0 (Or.inl rfl) 0 a' m' hm' hmp', hmp']
    · intro b a' b' m'
      rw [Matrix.conjTranspose_apply, localLiftA_apply]
      by_cases hm' : m' = m
      · subst hm'; match a' with
        | 0 => by_cases hb : b = b' <;> simp [hg0_0, hb, Ne.symm, Matrix.one_apply]
        | 1 => simp [hg0_1, hk01]
      · by_cases hmp' : m' = mp
        · subst hmp'; match a' with
          | 0 => simp [hgp_0, hmp_ne]
          | 1 => simp [hgp_1]
        · simp [hRowK k0 (Or.inl rfl) 1 a' m' hm' hmp', hm']
    · intro b a' b' m'
      rw [Matrix.conjTranspose_apply, localLiftA_apply]
      by_cases hmp' : m' = mp
      · subst hmp'; match a' with
        | 0 => simp [hgp_0, hk01.symm]
        | 1 => by_cases hb : b = b' <;> simp [hgp_1, hb, Ne.symm, Matrix.one_apply]
      · by_cases hm' : m' = m
        · subst hm'; match a' with
          | 0 => simp [hg0_0]
          | 1 => simp [hg0_1, hmp_ne.symm]
        · simp [hRowK k1 (Or.inr rfl) 0 a' m' hm' hmp', hmp']
    · intro b a' b' m'
      rw [Matrix.conjTranspose_apply, localLiftA_apply]
      by_cases hm' : m' = m
      · subst hm'; match a' with
        | 0 => simp [hg0_0, hk01.symm]
        | 1 => by_cases hb : b = b' <;> simp [hg0_1, hb, Ne.symm, Matrix.one_apply]
      · by_cases hmp' : m' = mp
        · subst hmp'; match a' with
          | 0 => simp [hgp_0]
          | 1 => simp [hgp_1, hmp_ne]
        · simp [hRowK k1 (Or.inr rfl) 1 a' m' hm' hmp', hm']

/-- **2-Line No-Straddling Law for `g ∈ G_A` on a 2-Way A-Split (`r3_aSplit_no_straddle_gA`):**
If `W ∈ ctx.G` is a 2-way A-split on `(i0, i1) → (k0, k1)` and `g` (`localLiftA g ∈ ctx.G`,
`IsR3EquatorGate g`), then `g` CANNOT be Type-M on one of `{k0, k1}` and Type-A on the other! -/
theorem r3_aSplit_no_straddle_gA (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hωEqA : ∀ b1 b2 : Qubit, ctx.ω.matrix (0, b1) (0, b2) = ctx.ω.matrix (1, b1) (1, b2))
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (i0 i1 k0 k1 : Qubit × B) (hSplit : Is2WayASplitOn W i0 i1 k0 k1)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (isMg : (Qubit × B) → Prop)
    (hMg : ∀ i, isMg i → ∃ m U, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ a c m', g (c, m') (a, i) = if m' = m then U c a else 0)
    (hAg : ∀ i, ¬ isMg i → ∃ j l0 l1 s α β γ δ,
      ¬ isMg j ∧ j ≠ i ∧ l0 ≠ l1 ∧
      star α * α = 1 ∧ star β * β = 1 ∧ star γ * γ = 1 ∧ star δ * δ = 1 ∧
      α * δ + β * γ = 0 ∧
      (∀ c m', g (c, m') (0, i) = if c = s ∧ m' = l0 then α else 0) ∧
      (∀ c m', g (c, m') (1, i) = if c = s ∧ m' = l1 then β else 0) ∧
      (∀ c m', g (c, m') (0, j) = if c ≠ s ∧ m' = l0 then γ else 0) ∧
      (∀ c m', g (c, m') (1, j) = if c ≠ s ∧ m' = l1 then δ else 0)) :
    isMg k0 ↔ isMg k1 := by
  obtain ⟨hi01, _hk01, sA, VB0, VB1, α, β, γ, δ, hVB01, _, hVB11, _,
    hα, hβ, hγ, hδ, hCZ, hW00, hW01, hW10, hW11⟩ := hSplit
  let sA' : Qubit := if sA = 0 then 1 else 0
  have hsA'_ne : sA' ≠ sA := by fin_cases sA <;> decide
  have hQubitNe : ∀ x : Qubit, x ≠ sA ↔ x = sA' := by
    intro x; fin_cases sA <;> fin_cases x <;> simp [sA']
  have hω_half : ∀ a b1 b2 : Qubit, ctx.ω.matrix (a, b1) (a, b2) = (1 / 2 : ℂ) * reducedB ctx.ω.matrix b1 b2 := by
    intro a b1 b2; simp only [reducedB, Fin.sum_univ_two]
    match a with
    | 0 => rw [hωEqA b1 b2]; ring
    | 1 => rw [hωEqA b1 b2]; ring
  let GW : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := localLiftA g * W
  have hGW_mem : GW ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hAnn := b1_annihilates_matter ctx hB1 GW hGW_mem i0 i1 hi01
  -- Compute `GW` on `((0, b), i0)`, `((1, b), i0)`, `((0, b), i1)`, `((1, b), i1)`.
  have hGW00 : ∀ b a' b' m', GW ((a', b'), m') ((0, b), i0) = α * g (a', m') (sA, k0) * VB0 b' b := by
    intro b a' b' m'; dsimp only [GW]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k0]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single sA]
      · rw [Finset.sum_eq_single b']
        · rw [localLiftA_apply, if_pos rfl, one_mul, hW00, if_pos ⟨rfl, rfl⟩]; ring
        · intro b2 _ hb2; rw [localLiftA_apply, if_neg hb2.symm, zero_mul, zero_mul]
        · intro h; exact (h (Finset.mem_univ b')).elim
      · intro x _ hx; apply Finset.sum_eq_zero; intro b2 _; rw [hW00, if_neg (fun h => hx h.1), mul_zero]
      · intro h; exact (h (Finset.mem_univ sA)).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _; rw [hW00, if_neg (fun h => hmx h.2), mul_zero]
    · intro h; exact (h (Finset.mem_univ k0)).elim
  have hGW01 : ∀ b a' b' m', GW ((a', b'), m') ((1, b), i0) = β * g (a', m') (sA, k1) * VB1 b' b := by
    intro b a' b' m'; dsimp only [GW]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k1]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single sA]
      · rw [Finset.sum_eq_single b']
        · rw [localLiftA_apply, if_pos rfl, one_mul, hW01, if_pos ⟨rfl, rfl⟩]; ring
        · intro b2 _ hb2; rw [localLiftA_apply, if_neg hb2.symm, zero_mul, zero_mul]
        · intro h; exact (h (Finset.mem_univ b')).elim
      · intro x _ hx; apply Finset.sum_eq_zero; intro b2 _; rw [hW01, if_neg (fun h => hx h.1), mul_zero]
      · intro h; exact (h (Finset.mem_univ sA)).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _; rw [hW01, if_neg (fun h => hmx h.2), mul_zero]
    · intro h; exact (h (Finset.mem_univ k1)).elim
  have hGW10 : ∀ b a' b' m', GW ((a', b'), m') ((0, b), i1) = γ * g (a', m') (sA', k0) * VB0 b' b := by
    intro b a' b' m'; dsimp only [GW]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k0]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single sA']
      · rw [Finset.sum_eq_single b']
        · rw [localLiftA_apply, if_pos rfl, one_mul, hW10, if_pos ⟨hsA'_ne, rfl⟩]; ring
        · intro b2 _ hb2; rw [localLiftA_apply, if_neg hb2.symm, zero_mul, zero_mul]
        · intro h; exact (h (Finset.mem_univ b')).elim
      · intro x _ hx; apply Finset.sum_eq_zero; intro b2 _
        rw [hW10, if_neg (fun h => hx ((hQubitNe x).mp h.1)), mul_zero]
      · intro h; exact (h (Finset.mem_univ sA')).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _; rw [hW10, if_neg (fun h => hmx h.2), mul_zero]
    · intro h; exact (h (Finset.mem_univ k0)).elim
  have hGW11 : ∀ b a' b' m', GW ((a', b'), m') ((1, b), i1) = δ * g (a', m') (sA', k1) * VB1 b' b := by
    intro b a' b' m'; dsimp only [GW]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k1]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single sA']
      · rw [Finset.sum_eq_single b']
        · rw [localLiftA_apply, if_pos rfl, one_mul, hW11, if_pos ⟨hsA'_ne, rfl⟩]; ring
        · intro b2 _ hb2; rw [localLiftA_apply, if_neg hb2.symm, zero_mul, zero_mul]
        · intro h; exact (h (Finset.mem_univ b')).elim
      · intro x _ hx; apply Finset.sum_eq_zero; intro b2 _
        rw [hW11, if_neg (fun h => hx ((hQubitNe x).mp h.1)), mul_zero]
      · intro h; exact (h (Finset.mem_univ sA')).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _; rw [hW11, if_neg (fun h => hmx h.2), mul_zero]
    · intro h; exact (h (Finset.mem_univ k1)).elim
  -- Helper: if `g` is Type-M on `k_m` (`m0, U`) and Type-A on `k_a` (with output `s_g`, `l0, l1`),
  -- then `Tr_B(partialTraceRight (GW (ω ⊗ E_{i0, i1}) GWᴴ))` equals
  -- `c_m * (U |sA⟩⟨sA'| Uᴴ) + c_a * |s_g⟩⟨s_g|` = 0!
  -- Wait: on `k_a` (Type-A!), `g (c, m') (0, k_a)` has `m' = l0` and `g (c, m') (1, k_a)` has `m' = l1`
  -- with `l0 ≠ l1`!! So for `k_a`, `g (a1', m') (sA, k_a) * star (g (a2', m') (sA', k_a)) = 0` IDENTICALLY!!
  -- WHOA!! Because `sA ≠ sA'`, one lands on `l0` and the other lands on `l1 ≠ l0`!
  -- So the Type-A contribution is ZERO (not even `|s_g⟩⟨s_g|`!), leaving ONLY the nonzero `U |sA⟩⟨sA'| Uᴴ`!!
  have hKill : ∀ (m0 : Qubit × B) (U : CMatrix Qubit Qubit) (c0 : ℂ),
      Uᴴ * U = 1 → U * Uᴴ = 1 → c0 ≠ 0 →
      (∀ a1' a2' : Qubit,
        c0 * (U a1' sA * star (U a2' sA')) = 0) → False := by
    intro _ U c0 hU1 _ hc0 hEq
    have hZ : ∀ a1' a2', U a1' sA * star (U a2' sA') = 0 :=
      fun a1' a2' => (mul_eq_zero.mp (hEq a1' a2')).resolve_left hc0
    have hN0 : ∑ a1' : Qubit, star (U a1' sA) * U a1' sA = 1 := by
      have h1 := congrFun (congrFun hU1 sA) sA
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
    have hN1 : ∑ a2' : Qubit, star (U a2' sA') * U a2' sA' = 1 := by
      have h1 := congrFun (congrFun hU1 sA') sA'
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
    have hProd : (∑ a1' : Qubit, star (U a1' sA) * U a1' sA) *
        (∑ a2' : Qubit, star (U a2' sA') * U a2' sA') = 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero; intro a1' _
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero; intro a2' _
      have h0 := hZ a1' a2'
      calc star (U a1' sA) * U a1' sA * (star (U a2' sA') * U a2' sA')
          = (U a1' sA * star (U a2' sA')) * (star (U a1' sA) * U a2' sA') := by ring
        _ = 0 := by rw [h0, zero_mul]
    rw [hN0, hN1, mul_one] at hProd
    exact one_ne_zero hProd
  -- Evaluate `∑ b', partialTraceRight (GW (ω ⊗ E_{i0, i1}) GWᴴ) (a1', b') (a2', b') = 0`!
  have hTrB : ∀ a1' a2' : Qubit,
      ∑ m' : Qubit × B, ∑ b' : Qubit, ∑ p1 : Path, ∑ p2 : Path,
        GW ((a1', b'), m') (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), m') (p2, i1)) = 0 := by
    intro a1' a2'
    have hSum0 : ∑ b' : Qubit,
        partialTraceRight (GW * (ctx.ω.matrix ⊗ₖ matUnit i0 i1) * GWᴴ) (a1', b') (a2', b') = 0 :=
      Finset.sum_eq_zero fun b' _ => congrFun (congrFun hAnn (a1', b')) (a2', b')
    have hExp : (∑ b' : Qubit,
        partialTraceRight (GW * (ctx.ω.matrix ⊗ₖ matUnit i0 i1) * GWᴴ) (a1', b') (a2', b')) =
        ∑ m' : Qubit × B, ∑ b' : Qubit, ∑ p1 : Path, ∑ p2 : Path,
          GW ((a1', b'), m') (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), m') (p2, i1)) := by
      simp only [partialTraceRight]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b' _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i1]
      · trans (∑ p2 : Path, ∑ p1 : Path,
            GW ((a1', b'), m') (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), m') (p2, i1)))
        · refine Finset.sum_congr rfl fun p2 _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i0]
          · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p1 _ => by simp [mul_assoc]
          · intro x _ hx; apply Finset.sum_eq_zero; intro p1 _; simp [hx]
          · intro h; exact (h (Finset.mem_univ i0)).elim
        · exact Finset.sum_comm
      · intro x _ hx; apply Finset.sum_eq_zero; intro p2 _
        have hZ : ∑ y : Whole (Qubit × B), GW ((a1', b'), m') y *
            (ctx.ω.matrix y.1 p2 * if y.2 = i0 ∧ x = i1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [hx]
        rw [hZ, zero_mul]
      · intro h; exact (h (Finset.mem_univ i1)).elim
    rwa [hExp] at hSum0
  -- Helper: compute `∑ b' b1 b2, VB b' b1 * ω(a, b1; a, b2) * star (VB b' b2) = 1 / 2`!
  have hTrVB : ∀ (a : Qubit) (VB : CMatrix Qubit Qubit), VBᴴ * VB = 1 →
      ∑ b' : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
        VB b' b1 * ctx.ω.matrix (a, b1) (a, b2) * star (VB b' b2) = (1 / 2 : ℂ) := by
    intro a VB hVB1
    trans (∑ b1 : Qubit, ∑ b2 : Qubit,
        (∑ b' : Qubit, star (VB b' b2) * VB b' b1) * ctx.ω.matrix (a, b1) (a, b2))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' _ => by ring
    · have hOrth : ∀ b1 b2 : Qubit, (∑ b' : Qubit, star (VB b' b2) * VB b' b1) = if b2 = b1 then 1 else 0 := by
        intro b1 b2
        have h1 := congrFun (congrFun hVB1 b2) b1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
      simp_rw [hOrth, hω_half]
      simp [Fin.sum_univ_two]
      have hTr := trace_reducedB ctx.ω
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hTr
      linear_combination (1 / 2 : ℂ) * hTr
  -- For any Type-A mediator `k`, `g (a1', m') (sA, k) * star (g (a2', m') (sA', k)) = 0`!
  have hTypeA_disj : ∀ (k : Qubit × B) (hnot : ¬ isMg k) (a1' a2' : Qubit) (m' : Qubit × B),
      g (a1', m') (sA, k) * star (g (a2', m') (sA', k)) = 0 := by
    intro k hnot a1' a2' m'
    obtain ⟨_, l0, l1, sg, _, _, _, _, _, _, hl01, _, _, _, _, _, hg0, hg1, _, _⟩ := hAg k hnot
    have hsCases : (sA = 0 ∧ sA' = 1) ∨ (sA = 1 ∧ sA' = 0) := by fin_cases sA <;> simp [sA']
    rcases hsCases with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
    · rw [hs0, hs1, hg0, hg1]
      by_cases hm : m' = l0
      · subst hm; simp [hl01]
      · simp [hm]
    · rw [hs0, hs1, hg0, hg1]
      by_cases hm : m' = l1
      · subst hm; simp [hl01.symm]
      · simp [hm]
  -- Also note: `g (a1', m0) (sA, k_m)` is supported ONLY on `m' = m0`, while `g (a2', m0) (sA', k_a)`
  -- is ZERO on `m0` too? Wait: `m0` could equal `l0` or `l1`! Even better: `g` is UNITARY, so
  -- if `g` is Type-M on `k_m` (`k_m ↦ m0`), then `g (a', m0) (x, k_a) = 0` for ALL `x, a'` because `k_a ≠ k_m`!
  have hTypeM_row_zero : ∀ (km ka m0 : Qubit × B) (U : CMatrix Qubit Qubit),
      ka ≠ km → Uᴴ * U = 1 → U * Uᴴ = 1 →
      (∀ a c m', g (c, m') (a, km) = if m' = m0 then U c a else 0) →
      ∀ c a, g (c, m0) (a, ka) = 0 := by
    intro km ka m0 U hne _ hU2 hcol c a
    have hgU := localLiftA_unitary g (ctx.hG_unit _ hg).1
    have h1 := congrArg Complex.re (congrFun (congrFun hgU.1 (c, m0)) (c, m0))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true,
      Complex.one_re, Complex.re_sum, complex_mul_star_eq_normSq, Complex.ofReal_re] at h1
    rw [Fintype.sum_prod_type] at h1
    have hGe1 : (∑ x : Qubit × B, ∑ a1 : Qubit, Complex.normSq (g (c, m0) (a1, x))) = 1 := by
      rwa [Finset.sum_comm] at h1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ km)] at hGe1
    have hKm : ∑ a1 : Qubit, Complex.normSq (g (c, m0) (a1, km)) = 1 := by
      have hUrow := congrArg Complex.re (congrFun (congrFun hU2 c) c)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true,
        Complex.one_re, Complex.re_sum, complex_mul_star_eq_normSq, Complex.ofReal_re] at hUrow
      simpa [hcol] using hUrow
    have hRest0 : ∑ x ∈ Finset.univ.erase km, ∑ a1 : Qubit, Complex.normSq (g (c, m0) (a1, x)) = 0 := by linarith
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      Finset.sum_nonneg fun a1 _ => Complex.normSq_nonneg _).mp hRest0 ka (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ ka⟩)
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun a1 _ =>
      Complex.normSq_nonneg _).mp hx0 a (Finset.mem_univ a))
  have hα_ne : α ≠ 0 := fun h => by simp [h] at hα
  have hγ_ne : γ ≠ 0 := fun h => by simp [h] at hγ
  have hβ_ne : β ≠ 0 := fun h => by simp [h] at hβ
  have hδ_ne : δ ≠ 0 := fun h => by simp [h] at hδ
  constructor
  · intro his0; by_contra hnot1
    obtain ⟨m0, U0, hU01, hU02, hg0⟩ := hMg k0 his0
    have hOff1 : ∀ c a, g (c, m0) (a, k1) = 0 := hTypeM_row_zero k0 k1 m0 U0 _hk01.symm hU01 hU02 hg0
    refine hKill m0 U0 (α * star γ * (1 / 2 : ℂ)) hU01 hU02
      (mul_ne_zero (mul_ne_zero hα_ne (star_ne_zero.mpr hγ_ne)) (by norm_num)) fun a1' a2' => ?_
    have hZ := hTrB a1' a2'
    rw [Finset.sum_eq_single m0] at hZ
    · have hEq : (∑ b' : Qubit, ∑ p1 : Path, ∑ p2 : Path,
          GW ((a1', b'), m0) (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), m0) (p2, i1))) =
          (α * star γ * (1 / 2 : ℂ)) * (U0 a1' sA * star (U0 a2' sA')) := by
        have hTerm : ∀ b' : Qubit, (∑ p1 : Path, ∑ p2 : Path,
            GW ((a1', b'), m0) (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), m0) (p2, i1))) =
            (α * star γ * (U0 a1' sA * star (U0 a2' sA'))) *
              (∑ b1 : Qubit, ∑ b2 : Qubit, VB0 b' b1 * ctx.ω.matrix (0, b1) (0, b2) * star (VB0 b' b2)) := by
          intro b'
          simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
            hGW00, hGW01, hGW10, hGW11, hg0, ite_true, hOff1, mul_zero, zero_mul, star_zero,
            add_zero, star_mul']
          ring
        simp_rw [hTerm, ← Finset.mul_sum, hTrVB 0 VB0 hVB01]
        ring
      rwa [hEq] at hZ
    · intro mx _ hmx
      apply Finset.sum_eq_zero; intro b' _
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
        hGW00, hGW01, hGW10, hGW11, hg0, if_neg hmx, mul_zero, zero_mul, star_zero, zero_add, add_zero]
      have hD := hTypeA_disj k1 hnot1 a1' a2' mx
      have hEach : ∀ b1 b2 : Qubit,
          β * g (a1', mx) (sA, k1) * VB1 b' b1 * ctx.ω.matrix (1, b1) (1, b2) *
            star (δ * g (a2', mx) (sA', k1) * VB1 b' b2) = 0 := fun b1 b2 => by
        calc β * g (a1', mx) (sA, k1) * VB1 b' b1 * ctx.ω.matrix (1, b1) (1, b2) *
              star (δ * g (a2', mx) (sA', k1) * VB1 b' b2)
            = (g (a1', mx) (sA, k1) * star (g (a2', mx) (sA', k1))) *
              (β * star δ * VB1 b' b1 * ctx.ω.matrix (1, b1) (1, b2) * star (VB1 b' b2)) := by
                simp only [star_mul]; ring
          _ = 0 := by rw [hD, zero_mul]
      rw [hEach 0 0, hEach 0 1, hEach 1 0, hEach 1 1]; ring
    · intro h; exact (h (Finset.mem_univ m0)).elim
  · intro his1; by_contra hnot0
    obtain ⟨m1, U1, hU11, hU12, hg1⟩ := hMg k1 his1
    have hOff0 : ∀ c a, g (c, m1) (a, k0) = 0 := hTypeM_row_zero k1 k0 m1 U1 _hk01 hU11 hU12 hg1
    refine hKill m1 U1 (β * star δ * (1 / 2 : ℂ)) hU11 hU12
      (mul_ne_zero (mul_ne_zero hβ_ne (star_ne_zero.mpr hδ_ne)) (by norm_num)) fun a1' a2' => ?_
    have hZ := hTrB a1' a2'
    rw [Finset.sum_eq_single m1] at hZ
    · have hEq : (∑ b' : Qubit, ∑ p1 : Path, ∑ p2 : Path,
          GW ((a1', b'), m1) (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), m1) (p2, i1))) =
          (β * star δ * (1 / 2 : ℂ)) * (U1 a1' sA * star (U1 a2' sA')) := by
        have hTerm : ∀ b' : Qubit, (∑ p1 : Path, ∑ p2 : Path,
            GW ((a1', b'), m1) (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), m1) (p2, i1))) =
            (β * star δ * (U1 a1' sA * star (U1 a2' sA'))) *
              (∑ b1 : Qubit, ∑ b2 : Qubit, VB1 b' b1 * ctx.ω.matrix (1, b1) (1, b2) * star (VB1 b' b2)) := by
          intro b'
          simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
            hGW00, hGW01, hGW10, hGW11, hg1, ite_true, hOff0, mul_zero, zero_mul, star_zero,
            zero_add, star_mul']
          ring
        simp_rw [hTerm, ← Finset.mul_sum, hTrVB 1 VB1 hVB11]
        ring
      rwa [hEq] at hZ
    · intro mx _ hmx
      apply Finset.sum_eq_zero; intro b' _
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
        hGW00, hGW01, hGW10, hGW11, hg1, if_neg hmx, star_zero, mul_zero, zero_mul, add_zero]
      have hD := hTypeA_disj k0 hnot0 a1' a2' mx
      have hEach : ∀ b1 b2 : Qubit,
          α * g (a1', mx) (sA, k0) * VB0 b' b1 * ctx.ω.matrix (0, b1) (0, b2) *
            star (γ * g (a2', mx) (sA', k0) * VB0 b' b2) = 0 := fun b1 b2 => by
        calc α * g (a1', mx) (sA, k0) * VB0 b' b1 * ctx.ω.matrix (0, b1) (0, b2) *
              star (γ * g (a2', mx) (sA', k0) * VB0 b' b2)
            = (g (a1', mx) (sA, k0) * star (g (a2', mx) (sA', k0))) *
              (α * star γ * VB0 b' b1 * ctx.ω.matrix (0, b1) (0, b2) * star (VB0 b' b2)) := by
                simp only [star_mul]; ring
          _ = 0 := by rw [hD, zero_mul]
      rw [hEach 0 0, hEach 0 1, hEach 1 0, hEach 1 1]; ring
    · intro h; exact (h (Finset.mem_univ m1)).elim

/-- **Universal 2-Word `Z_A`-Rigidity Theorem (`r3_aSplit_typeM_gA_zmon`):**
If `W ∈ ctx.G` is a 2-way A-split on `(i0, i1) → (k0, k1)` and `g` (`localLiftA g ∈ ctx.G`)
is Type-M on `k0 ↦ n0` (`U0`) and `k1 ↦ n1` (`U1`), then:
1. `U1 = λ • U0` for some unit complex scalar `λ` (from Word 1: `localLiftA g * W` on `E_{i0, i1}`);
2. `IsZMonomial2x2 U0 ∧ IsZMonomial2x2 U1` (from Word 2: `Wᴴ * (localLiftA g)ᴴ` on `E_{n0, n1}` +
   `r3_eqA_unitary_monomial`);
3. `Is2WayASplitOn (localLiftA g * W) i0 i1 n0 n1` (so `n0, n1 ∈ InEA ctx`)! -/
theorem r3_aSplit_typeM_gA_zmon (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqA : ∀ b1 b2 : Qubit, ctx.ω.matrix (0, b1) (0, b2) = ctx.ω.matrix (1, b1) (1, b2))
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (i0 i1 k0 k1 n0 n1 : Qubit × B) (hSplit : Is2WayASplitOn W i0 i1 k0 k1)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (U0 U1 : CMatrix Qubit Qubit)
    (hU01 : U0ᴴ * U0 = 1) (hU02 : U0 * U0ᴴ = 1)
    (hU11 : U1ᴴ * U1 = 1) (hU12 : U1 * U1ᴴ = 1)
    (hg0 : ∀ a c m', g (c, m') (a, k0) = if m' = n0 then U0 c a else 0)
    (hg1 : ∀ a c m', g (c, m') (a, k1) = if m' = n1 then U1 c a else 0) :
    IsZMonomial2x2 U0 ∧ IsZMonomial2x2 U1 ∧ Is2WayASplitOn (localLiftA g * W) i0 i1 n0 n1 := by
  obtain ⟨hi01, hk01, sA, VB0, VB1, α, β, γ, δ, hVB01, hVB02, hVB11, hVB12,
    hα, hβ, hγ, hδ, hCZ, hW00, hW01, hW10, hW11⟩ := hSplit
  have hgU := localLiftA_unitary g (ctx.hG_unit _ hg).1
  -- First prove `n0 ≠ n1` from unitarity of `g` (`k0 ≠ k1`)!
  have hn01 : n0 ≠ n1 := by
    intro heq; subst heq
    have hAll0 : ∀ a : Qubit, ∑ c : Qubit, star (U0 c 0) * U1 c a = 0 := by
      intro a
      have ha := congrFun (congrFun hgU.2 (0, k0)) (a, k1)
      have hRa : (1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (0, k0) (a, k1) = 0 := by
        simp [hk01]
      rw [hRa, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single n0] at ha
      · simpa [Matrix.conjTranspose_apply, hg0, hg1] using ha
      · intro mx _ hmx; apply Finset.sum_eq_zero; intro c _; simp [Matrix.conjTranspose_apply, hg0, hmx]
      · intro h; exact (h (Finset.mem_univ n0)).elim
    have hMat : (U0ᴴ * U1) * (U0ᴴ * U1)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc U1, hU12, Matrix.one_mul, hU01]
    have hDiag := congrFun (congrFun hMat 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hDiag
    have hZ : ∑ a : Qubit, (U0ᴴ * U1) 0 a * (U0ᴴ * U1)ᴴ a 0 = 0 :=
      Finset.sum_eq_zero fun a _ => by
        have hEntry : (U0ᴴ * U1) 0 a = 0 := by simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hAll0 a
        rw [hEntry, zero_mul]
    rw [hZ] at hDiag; exact zero_ne_one hDiag
  let sA' : Qubit := if sA = 0 then 1 else 0
  have hsA'_ne : sA' ≠ sA := by fin_cases sA <;> decide
  have hQubitNe : ∀ x : Qubit, x ≠ sA ↔ x = sA' := by
    intro x; fin_cases sA <;> fin_cases x <;> simp [sA']
  have hω_half : ∀ a b1 b2 : Qubit, ctx.ω.matrix (a, b1) (a, b2) = (1 / 2 : ℂ) * reducedB ctx.ω.matrix b1 b2 := by
    intro a b1 b2; simp only [reducedB, Fin.sum_univ_two]
    match a with
    | 0 => rw [hωEqA b1 b2]; ring
    | 1 => rw [hωEqA b1 b2]; ring
  let GW : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := localLiftA g * W
  have hGW_mem : GW ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hGW00 : ∀ b a' b' m', GW ((a', b'), m') ((0, b), i0) = if m' = n0 then α * U0 a' sA * VB0 b' b else 0 := by
    intro b a' b' m'; dsimp only [GW]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k0]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single sA]
      · rw [Finset.sum_eq_single b']
        · rw [localLiftA_apply, if_pos rfl, one_mul, hW00, if_pos ⟨rfl, rfl⟩, hg0]
          by_cases hm : m' = n0
          · simp [hm]; ring
          · simp [hm]
        · intro b2 _ hb2; rw [localLiftA_apply, if_neg hb2.symm, zero_mul, zero_mul]
        · intro h; exact (h (Finset.mem_univ b')).elim
      · intro x _ hx; apply Finset.sum_eq_zero; intro b2 _; rw [hW00, if_neg (fun h => hx h.1), mul_zero]
      · intro h; exact (h (Finset.mem_univ sA)).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _; rw [hW00, if_neg (fun h => hmx h.2), mul_zero]
    · intro h; exact (h (Finset.mem_univ k0)).elim
  have hGW01 : ∀ b a' b' m', GW ((a', b'), m') ((1, b), i0) = if m' = n1 then β * U1 a' sA * VB1 b' b else 0 := by
    intro b a' b' m'; dsimp only [GW]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k1]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single sA]
      · rw [Finset.sum_eq_single b']
        · rw [localLiftA_apply, if_pos rfl, one_mul, hW01, if_pos ⟨rfl, rfl⟩, hg1]
          by_cases hm : m' = n1
          · simp [hm]; ring
          · simp [hm]
        · intro b2 _ hb2; rw [localLiftA_apply, if_neg hb2.symm, zero_mul, zero_mul]
        · intro h; exact (h (Finset.mem_univ b')).elim
      · intro x _ hx; apply Finset.sum_eq_zero; intro b2 _; rw [hW01, if_neg (fun h => hx h.1), mul_zero]
      · intro h; exact (h (Finset.mem_univ sA)).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _; rw [hW01, if_neg (fun h => hmx h.2), mul_zero]
    · intro h; exact (h (Finset.mem_univ k1)).elim
  have hGW10 : ∀ b a' b' m', GW ((a', b'), m') ((0, b), i1) = if m' = n0 then γ * U0 a' sA' * VB0 b' b else 0 := by
    intro b a' b' m'; dsimp only [GW]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k0]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single sA']
      · rw [Finset.sum_eq_single b']
        · rw [localLiftA_apply, if_pos rfl, one_mul, hW10, if_pos ⟨hsA'_ne, rfl⟩, hg0]
          by_cases hm : m' = n0
          · simp [hm]; ring
          · simp [hm]
        · intro b2 _ hb2; rw [localLiftA_apply, if_neg hb2.symm, zero_mul, zero_mul]
        · intro h; exact (h (Finset.mem_univ b')).elim
      · intro x _ hx; apply Finset.sum_eq_zero; intro b2 _
        rw [hW10, if_neg (fun h => hx ((hQubitNe x).mp h.1)), mul_zero]
      · intro h; exact (h (Finset.mem_univ sA')).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _; rw [hW10, if_neg (fun h => hmx h.2), mul_zero]
    · intro h; exact (h (Finset.mem_univ k0)).elim
  have hGW11 : ∀ b a' b' m', GW ((a', b'), m') ((1, b), i1) = if m' = n1 then δ * U1 a' sA' * VB1 b' b else 0 := by
    intro b a' b' m'; dsimp only [GW]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k1]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single sA']
      · rw [Finset.sum_eq_single b']
        · rw [localLiftA_apply, if_pos rfl, one_mul, hW11, if_pos ⟨hsA'_ne, rfl⟩, hg1]
          by_cases hm : m' = n1
          · simp [hm]; ring
          · simp [hm]
        · intro b2 _ hb2; rw [localLiftA_apply, if_neg hb2.symm, zero_mul, zero_mul]
        · intro h; exact (h (Finset.mem_univ b')).elim
      · intro x _ hx; apply Finset.sum_eq_zero; intro b2 _
        rw [hW11, if_neg (fun h => hx ((hQubitNe x).mp h.1)), mul_zero]
      · intro h; exact (h (Finset.mem_univ sA')).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _; rw [hW11, if_neg (fun h => hmx h.2), mul_zero]
    · intro h; exact (h (Finset.mem_univ k1)).elim
  -- **Word 1:** `GW` on `E_{i0, i1}` (tracing out `B`) forces `U0 |sA⟩⟨sA'| U0ᴴ = U1 |sA⟩⟨sA'| U1ᴴ`,
  -- hence `U1 = λ • U0` with `star λ * λ = 1`!
  have hβδ_eq : β * star δ = -(α * star γ) := by
    have h1 : β * star δ * (γ * δ) = -(α * star γ) * (γ * δ) := by
      calc β * star δ * (γ * δ) = (β * γ) * (star δ * δ) := by ring
        _ = (-(α * δ)) * 1 := by rw [hδ]; linear_combination hCZ
        _ = -(α * δ) := by ring
        _ = -(α * (star γ * γ) * δ) := by rw [hγ]; ring
        _ = -(α * star γ) * (γ * δ) := by ring
    have hγ_ne : γ ≠ 0 := fun h => by simp [h] at hγ
    have hδ_ne : δ ≠ 0 := fun h => by simp [h] at hδ
    exact mul_right_cancel₀ (mul_ne_zero hγ_ne hδ_ne) h1
  have hTrVB : ∀ (a : Qubit) (VB : CMatrix Qubit Qubit), VBᴴ * VB = 1 →
      ∑ b' : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
        VB b' b1 * ctx.ω.matrix (a, b1) (a, b2) * star (VB b' b2) = (1 / 2 : ℂ) := by
    intro a VB hVB1
    trans (∑ b1 : Qubit, ∑ b2 : Qubit,
        (∑ b' : Qubit, star (VB b' b2) * VB b' b1) * ctx.ω.matrix (a, b1) (a, b2))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' _ => by ring
    · have hOrth : ∀ b1 b2 : Qubit, (∑ b' : Qubit, star (VB b' b2) * VB b' b1) = if b2 = b1 then 1 else 0 := by
        intro b1 b2
        have h1 := congrFun (congrFun hVB1 b2) b1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
      simp_rw [hOrth, hω_half]
      simp [Fin.sum_univ_two]
      have hTr := trace_reducedB ctx.ω
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hTr
      linear_combination (1 / 2 : ℂ) * hTr
  have hAnn1 := b1_annihilates_matter ctx hB1 GW hGW_mem i0 i1 hi01
  have hRank1Eq : ∀ a1' a2' : Qubit, U0 a1' sA * star (U0 a2' sA') = U1 a1' sA * star (U1 a2' sA') := by
    intro a1' a2'
    have hSum0 : ∑ b' : Qubit,
        partialTraceRight (GW * (ctx.ω.matrix ⊗ₖ matUnit i0 i1) * GWᴴ) (a1', b') (a2', b') = 0 :=
      Finset.sum_eq_zero fun b' _ => congrFun (congrFun hAnn1 (a1', b')) (a2', b')
    have hExp : (∑ b' : Qubit,
        partialTraceRight (GW * (ctx.ω.matrix ⊗ₖ matUnit i0 i1) * GWᴴ) (a1', b') (a2', b')) =
        ∑ m' : Qubit × B, ∑ b' : Qubit, ∑ p1 : Path, ∑ p2 : Path,
          GW ((a1', b'), m') (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), m') (p2, i1)) := by
      simp only [partialTraceRight]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b' _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i1]
      · trans (∑ p2 : Path, ∑ p1 : Path,
            GW ((a1', b'), m') (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), m') (p2, i1)))
        · refine Finset.sum_congr rfl fun p2 _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i0]
          · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p1 _ => by simp [mul_assoc]
          · intro x _ hx; apply Finset.sum_eq_zero; intro p1 _; simp [hx]
          · intro h; exact (h (Finset.mem_univ i0)).elim
        · exact Finset.sum_comm
      · intro x _ hx; apply Finset.sum_eq_zero; intro p2 _
        have hZ : ∑ y : Whole (Qubit × B), GW ((a1', b'), m') y *
            (ctx.ω.matrix y.1 p2 * if y.2 = i0 ∧ x = i1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [hx]
        rw [hZ, zero_mul]
      · intro h; exact (h (Finset.mem_univ i1)).elim
    rw [hExp] at hSum0
    -- Only `m' = n0` and `m' = n1` survive!
    have hSumPair : (∑ m' : Qubit × B, ∑ b' : Qubit, ∑ p1 : Path, ∑ p2 : Path,
          GW ((a1', b'), m') (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), m') (p2, i1))) =
        (∑ b' : Qubit, ∑ p1 : Path, ∑ p2 : Path,
          GW ((a1', b'), n0) (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), n0) (p2, i1))) +
        (∑ b' : Qubit, ∑ p1 : Path, ∑ p2 : Path,
          GW ((a1', b'), n1) (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), n1) (p2, i1))) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ n1),
        ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hn01, Finset.mem_univ n0⟩)]
      have hRest : ∑ m' ∈ (Finset.univ.erase n1).erase n0, ∑ b' : Qubit, ∑ p1 : Path, ∑ p2 : Path,
          GW ((a1', b'), m') (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), m') (p2, i1)) = 0 := by
        apply Finset.sum_eq_zero; intro mx hmx
        have hx0 : mx ≠ n0 := (Finset.mem_erase.mp hmx).1
        have hx1 : mx ≠ n1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hmx).2).1
        apply Finset.sum_eq_zero; intro b' _
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
          hGW00, hGW01, hGW10, hGW11, hx0, hx1, ite_false, zero_mul, add_zero]
      rw [hRest, zero_add]
    rw [hSumPair] at hSum0
    have hN0 : (∑ b' : Qubit, ∑ p1 : Path, ∑ p2 : Path,
          GW ((a1', b'), n0) (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), n0) (p2, i1))) =
        (α * star γ * (1 / 2 : ℂ)) * (U0 a1' sA * star (U0 a2' sA')) := by
      have hT : ∀ b' : Qubit, (∑ p1 : Path, ∑ p2 : Path,
            GW ((a1', b'), n0) (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), n0) (p2, i1))) =
          (α * star γ * (U0 a1' sA * star (U0 a2' sA'))) *
            (∑ b1 : Qubit, ∑ b2 : Qubit, VB0 b' b1 * ctx.ω.matrix (0, b1) (0, b2) * star (VB0 b' b2)) := by
        intro b'
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
          hGW00, hGW01, hGW10, hGW11, ite_true, hn01, ite_false, mul_zero, zero_mul, star_zero,
          add_zero, star_mul']
        ring
      simp_rw [hT, ← Finset.mul_sum, hTrVB 0 VB0 hVB01]; ring
    have hN1 : (∑ b' : Qubit, ∑ p1 : Path, ∑ p2 : Path,
          GW ((a1', b'), n1) (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), n1) (p2, i1))) =
        -(α * star γ * (1 / 2 : ℂ)) * (U1 a1' sA * star (U1 a2' sA')) := by
      have hT : ∀ b' : Qubit, (∑ p1 : Path, ∑ p2 : Path,
            GW ((a1', b'), n1) (p1, i0) * ctx.ω.matrix p1 p2 * star (GW ((a2', b'), n1) (p2, i1))) =
          (β * star δ * (U1 a1' sA * star (U1 a2' sA'))) *
            (∑ b1 : Qubit, ∑ b2 : Qubit, VB1 b' b1 * ctx.ω.matrix (1, b1) (1, b2) * star (VB1 b' b2)) := by
        intro b'
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
          hGW00, hGW01, hGW10, hGW11, ite_true, hn01.symm, ite_false, mul_zero, zero_mul, star_zero,
          zero_add, star_mul']
        ring
      simp_rw [hT, ← Finset.mul_sum, hTrVB 1 VB1 hVB11, hβδ_eq]; ring
    rw [hN0, hN1] at hSum0
    have hα_ne : α ≠ 0 := fun h => by simp [h] at hα
    have hγ_ne : γ ≠ 0 := fun h => by simp [h] at hγ
    have hCoef : α * star γ * (1 / 2 : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hα_ne (star_ne_zero.mpr hγ_ne)) (by norm_num)
    have hFac : (α * star γ * (1 / 2 : ℂ)) *
        (U0 a1' sA * star (U0 a2' sA') - U1 a1' sA * star (U1 a2' sA')) = 0 := by
      linear_combination hSum0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left hCoef)
  -- Deduce `U1 = λ • U0` with `star λ * λ = 1`!
  let X : CMatrix Qubit Qubit := U0ᴴ * U1
  have hX1 : Xᴴ * X = 1 := by
    dsimp only [X]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc U0, hU02, Matrix.one_mul, hU11]
  have hX_eq : ∀ r c : Qubit, X r sA * star (X c sA') = if r = sA ∧ c = sA' then 1 else 0 := by
    intro r c
    have hL : X r sA * star (X c sA') =
        ∑ a1' : Qubit, ∑ a2' : Qubit, star (U0 a1' r) * (U1 a1' sA * star (U1 a2' sA')) * U0 a2' c := by
      simp only [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]
      ring
    rw [hL]
    simp_rw [← hRank1Eq]
    have hR : (∑ a1' : Qubit, ∑ a2' : Qubit, star (U0 a1' r) * (U0 a1' sA * star (U0 a2' sA')) * U0 a2' c) =
        (U0ᴴ * U0) r sA * star ((U0ᴴ * U0) c sA') := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]
      ring
    rw [hR, hU01, Matrix.one_apply, Matrix.one_apply]
    by_cases hr : r = sA <;> by_cases hc : c = sA' <;> simp [hr, hc]
  let lam : ℂ := X sA sA
  have hLam1 : lam * star (X sA' sA') = 1 := by simpa [lam] using hX_eq sA sA'
  have hX_off1 : X sA' sA = 0 := by
    have h0 := hX_eq sA' sA'
    rw [if_neg (fun h => hsA'_ne h.1)] at h0
    have hne : star (X sA' sA') ≠ 0 := fun h => by rw [h, mul_zero] at hLam1; exact zero_ne_one hLam1
    exact (mul_eq_zero.mp h0).resolve_right hne
  have hX_off2 : X sA sA' = 0 := by
    have h0 := hX_eq sA sA
    rw [if_neg (fun h => hsA'_ne h.2.symm)] at h0
    have hne : lam ≠ 0 := fun h => by rw [h, zero_mul] at hLam1; exact zero_ne_one hLam1
    exact star_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne)
  have hLamNorm : star lam * lam = 1 := by
    have h0 := congrFun (congrFun hX1 sA) sA
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h0
    have hSum : ∑ r : Qubit, Xᴴ sA r * X r sA = star lam * lam := by
      rw [Finset.sum_eq_single sA]
      · simp [lam, Matrix.conjTranspose_apply]
      · intro r _ hr
        have hr' : r = sA' := (hQubitNe r).mp hr
        subst hr'
        simp [Matrix.conjTranspose_apply, hX_off1]
      · intro h; exact (h (Finset.mem_univ sA)).elim
    rwa [hSum] at h0
  have hX_diag : X sA' sA' = lam := by
    have h1 : star (X sA' sA') = star lam := by
      calc star (X sA' sA') = (star lam * lam) * star (X sA' sA') := by rw [hLamNorm, one_mul]
        _ = star lam * (lam * star (X sA' sA')) := by ring
        _ = star lam := by rw [hLam1, mul_one]
    exact star_injective h1
  have hU1_eq : ∀ r c : Qubit, U1 r c = lam * U0 r c := by
    intro r c
    have hUX : U0 * X = U1 := by
      dsimp only [X]; rw [← Matrix.mul_assoc, hU02, Matrix.one_mul]
    rw [← hUX, Matrix.mul_apply]
    have hX_id : ∀ x y : Qubit, X x y = if x = y then lam else 0 := by
      intro x y
      by_cases hx : x = sA
      · rw [hx]
        by_cases hy : y = sA
        · rw [hy]; simp [lam]
        · have hy' : y = sA' := (hQubitNe y).mp hy
          rw [hy']; simp [hsA'_ne.symm, hX_off2]
      · have hx' : x = sA' := (hQubitNe x).mp hx
        rw [hx']
        by_cases hy : y = sA
        · rw [hy]; simp [hsA'_ne, hX_off1]
        · have hy' : y = sA' := (hQubitNe y).mp hy
          rw [hy']; simp [hX_diag]
    simp [hX_id, mul_comm]
  -- **Word 2:** `GWᴴ ∈ ctx.G` on `E_{n0, n1}` gives `((U0ᴴ ⊗ₖ 1) * ω * (U0ᴴ ⊗ₖ 1)ᴴ) (0, b1) (0, b2) = ... (1, b1) (1, b2)`!
  have hGW_adj_mem : GWᴴ ∈ ctx.G := ctx.hG_adj _ hGW_mem
  have hAnn2 := b1_annihilates_matter ctx hB1 GWᴴ hGW_adj_mem n0 n1 hn01
  -- Compute rows of `GW` at `((a', b'), n0)` and `((a', b'), n1)`!
  -- Because `GW` is unitary and `i0, i1` fill ALL 4 dimensions of `n0` and ALL 4 dimensions of `n1`,
  -- `GW ((a', b'), n0) (p, m)` is ZERO for ALL `m ∉ {i0, i1}`!
  have hGW_row_zero : ∀ (n : Qubit × B) (hn : n = n0 ∨ n = n1) (q p : Path) (m : Qubit × B),
      m ≠ i0 → m ≠ i1 → GW (q, n) (p, m) = 0 := by
    intro n hn ⟨a', b'⟩ p m hm0 hm1
    have hGWu := ctx.hG_unit GW hGW_mem
    have h1 := congrArg Complex.re (congrFun (congrFun hGWu.2 ((a', b'), n)) ((a', b'), n))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true,
      Complex.one_re, Complex.re_sum, complex_mul_star_eq_normSq, Complex.ofReal_re] at h1
    rw [Fintype.sum_prod_type] at h1
    have hGe1 : (∑ x : Qubit × B, ∑ r : Path, Complex.normSq (GW ((a', b'), n) (r, x))) = 1 := by
      rwa [Finset.sum_comm] at h1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i1),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i0⟩)] at hGe1
    have hNS1 : ∀ z : ℂ, star z * z = 1 → Complex.normSq z = 1 := fun z hz => by
      have := congrArg Complex.re hz
      rwa [mul_comm, complex_mul_star_eq_normSq, Complex.ofReal_re, Complex.one_re] at this
    have hVBRow : ∀ (VB : CMatrix Qubit Qubit), VB * VBᴴ = 1 →
        ∑ b : Qubit, Complex.normSq (VB b' b) = 1 := fun VB hVB2 => by
      have := congrArg Complex.re (congrFun (congrFun hVB2 b') b')
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.re_sum,
        complex_mul_star_eq_normSq] using this
    have hURow : ∀ (U : CMatrix Qubit Qubit), U * Uᴴ = 1 →
        Complex.normSq (U a' sA) + Complex.normSq (U a' sA') = 1 := fun U hU2 => by
      have h := congrArg Complex.re (congrFun (congrFun hU2 a') a')
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.one_re, Fin.sum_univ_two, Complex.add_re, complex_mul_star_eq_normSq,
        Complex.ofReal_re] at h
      fin_cases sA <;> simpa [sA', add_comm] using h
    have hPair : (∑ r : Path, Complex.normSq (GW ((a', b'), n) (r, i0))) +
        (∑ r : Path, Complex.normSq (GW ((a', b'), n) (r, i1))) = 1 := by
      rcases hn with rfl | rfl
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
          hGW00, hGW01, hGW10, hGW11, ite_true, hn01, ite_false, map_zero, add_zero, map_mul,
          hNS1 α hα, hNS1 γ hγ, one_mul]
        have hV0 := hVBRow VB0 hVB02; simp only [Fin.sum_univ_two] at hV0
        have hU0r := hURow U0 hU02
        calc Complex.normSq (U0 a' sA) * Complex.normSq (VB0 b' 0) +
              Complex.normSq (U0 a' sA) * Complex.normSq (VB0 b' 1) +
              (Complex.normSq (U0 a' sA') * Complex.normSq (VB0 b' 0) +
              Complex.normSq (U0 a' sA') * Complex.normSq (VB0 b' 1))
            = (Complex.normSq (U0 a' sA) + Complex.normSq (U0 a' sA')) *
              (Complex.normSq (VB0 b' 0) + Complex.normSq (VB0 b' 1)) := by ring
          _ = 1 := by rw [hU0r, hV0, mul_one]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
          hGW00, hGW01, hGW10, hGW11, ite_true, hn01.symm, ite_false, map_zero, zero_add, map_mul,
          hNS1 β hβ, hNS1 δ hδ, one_mul]
        have hV1 := hVBRow VB1 hVB12; simp only [Fin.sum_univ_two] at hV1
        have hU1r := hURow U1 hU12
        calc Complex.normSq (U1 a' sA) * Complex.normSq (VB1 b' 0) +
              Complex.normSq (U1 a' sA) * Complex.normSq (VB1 b' 1) +
              (Complex.normSq (U1 a' sA') * Complex.normSq (VB1 b' 0) +
              Complex.normSq (U1 a' sA') * Complex.normSq (VB1 b' 1))
            = (Complex.normSq (U1 a' sA) + Complex.normSq (U1 a' sA')) *
              (Complex.normSq (VB1 b' 0) + Complex.normSq (VB1 b' 1)) := by ring
          _ = 1 := by rw [hU1r, hV1, mul_one]
    have hRest0 : ∑ x ∈ (Finset.univ.erase i1).erase i0,
        ∑ r : Path, Complex.normSq (GW ((a', b'), n) (r, x)) = 0 := by linarith
    have hm_mem : m ∈ (Finset.univ.erase i1).erase i0 :=
      Finset.mem_erase.mpr ⟨hm0, Finset.mem_erase.mpr ⟨hm1, Finset.mem_univ m⟩⟩
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _).mp hRest0 m hm_mem
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      Complex.normSq_nonneg _).mp hx0 p (Finset.mem_univ p))
  -- Evaluate `hAnn2` at `((0, b1'), (1, b2'))`!
  have hS_eq : ∀ b1' b2' : Qubit,
      ∑ b1 : Qubit, ∑ b2 : Qubit,
        star (VB0 b1 b1') *
          (((U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (sA, b1) (sA, b2) -
           ((U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (sA', b1) (sA', b2)) *
        VB1 b2 b2' = 0 := by
    intro b1' b2'
    have h0 := congrFun (congrFun hAnn2 (0, b1')) (1, b2')
    simp only [partialTraceRight, Matrix.zero_apply] at h0
    have hExp : (∑ m' : Qubit × B,
        (GWᴴ * (ctx.ω.matrix ⊗ₖ matUnit n0 n1) * (GWᴴ)ᴴ) ((0, b1'), m') ((1, b2'), m')) =
        ∑ m' : Qubit × B, ∑ p1 : Path, ∑ p2 : Path,
          star (GW (p1, n0) ((0, b1'), m')) * ctx.ω.matrix p1 p2 * GW (p2, n1) ((1, b2'), m') := by
      refine Finset.sum_congr rfl fun m' _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit, star_star]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single n1]
      · trans (∑ p2 : Path, ∑ p1 : Path,
            star (GW (p1, n0) ((0, b1'), m')) * ctx.ω.matrix p1 p2 * GW (p2, n1) ((1, b2'), m'))
        · refine Finset.sum_congr rfl fun p2 _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single n0]
          · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p1 _ => by simp [mul_assoc]
          · intro x _ hx; apply Finset.sum_eq_zero; intro p1 _; simp [hx]
          · intro h; exact (h (Finset.mem_univ n0)).elim
        · exact Finset.sum_comm
      · intro x _ hx; apply Finset.sum_eq_zero; intro p2 _
        have hZ : ∑ y : Whole (Qubit × B), star (GW y ((0, b1'), m')) *
            (ctx.ω.matrix y.1 p2 * if y.2 = n0 ∧ x = n1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [hx]
        rw [hZ, zero_mul]
      · intro h; exact (h (Finset.mem_univ n1)).elim
    rw [hExp] at h0
    -- Only `m' = i0` and `m' = i1` survive!
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i1),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i0⟩)] at h0
    have hRest : ∑ m' ∈ (Finset.univ.erase i1).erase i0, ∑ p1 : Path, ∑ p2 : Path,
        star (GW (p1, n0) ((0, b1'), m')) * ctx.ω.matrix p1 p2 * GW (p2, n1) ((1, b2'), m') = 0 := by
      apply Finset.sum_eq_zero; intro mx hmx
      have hx0 : mx ≠ i0 := (Finset.mem_erase.mp hmx).1
      have hx1 : mx ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hmx).2).1
      apply Finset.sum_eq_zero; intro p1 _; apply Finset.sum_eq_zero; intro p2 _
      rw [hGW_row_zero n0 (Or.inl rfl) p1 (0, b1') mx hx0 hx1, star_zero, zero_mul, zero_mul]
    rw [hRest, zero_add] at h0
    have hγδ_eq : star γ * δ = -(star α * β) := by
      have h1 : (star γ * δ) * (α * γ) = -(star α * β) * (α * γ) := by
        calc (star γ * δ) * (α * γ) = (α * δ) * (star γ * γ) := by ring
          _ = (-(β * γ)) * 1 := by rw [hγ]; linear_combination hCZ
          _ = -(β * γ) := by ring
          _ = -(star α * α * β * γ) := by rw [hα]; ring
          _ = -(star α * β) * (α * γ) := by ring
      have hα_ne : α ≠ 0 := fun h => by simp [h] at hα
      have hγ_ne : γ ≠ 0 := fun h => by simp [h] at hγ
      exact mul_right_cancel₀ (mul_ne_zero hα_ne hγ_ne) h1
    have hConjEntry : ∀ (s : Qubit) (b1 b2 : Qubit),
        ((U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (s, b1) (s, b2) =
          ∑ a1 : Qubit, ∑ a2 : Qubit, star (U0 a1 s) * ctx.ω.matrix (a1, b1) (a2, b2) * U0 a2 s := by
      intro s b1 b2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Matrix.one_apply]
      fin_cases b1 <;> fin_cases b2 <;> simp <;> ring
    have hSumEq : (∑ p1 : Path, ∑ p2 : Path,
          star (GW (p1, n0) ((0, b1'), i0)) * ctx.ω.matrix p1 p2 * GW (p2, n1) ((1, b2'), i0)) +
        (∑ p1 : Path, ∑ p2 : Path,
          star (GW (p1, n0) ((0, b1'), i1)) * ctx.ω.matrix p1 p2 * GW (p2, n1) ((1, b2'), i1)) =
        (star α * β * lam) *
          ∑ b1 : Qubit, ∑ b2 : Qubit,
            star (VB0 b1 b1') *
              (((U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (sA, b1) (sA, b2) -
               ((U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (sA', b1) (sA', b2)) *
            VB1 b2 b2' := by
      simp only [hConjEntry, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
        hGW00, hGW01, hGW10, hGW11, ite_true, hU1_eq, star_mul]
      linear_combination
        (star (VB0 0 b1') * VB1 0 b2' * lam * (star (U0 0 sA') * ctx.ω.matrix (0, 0) (0, 0) * U0 0 sA' + star (U0 0 sA') * ctx.ω.matrix (0, 0) (1, 0) * U0 1 sA' + (star (U0 1 sA') * ctx.ω.matrix (1, 0) (0, 0) * U0 0 sA' + star (U0 1 sA') * ctx.ω.matrix (1, 0) (1, 0) * U0 1 sA')) +
         star (VB0 0 b1') * VB1 1 b2' * lam * (star (U0 0 sA') * ctx.ω.matrix (0, 0) (0, 1) * U0 0 sA' + star (U0 0 sA') * ctx.ω.matrix (0, 0) (1, 1) * U0 1 sA' + (star (U0 1 sA') * ctx.ω.matrix (1, 0) (0, 1) * U0 0 sA' + star (U0 1 sA') * ctx.ω.matrix (1, 0) (1, 1) * U0 1 sA')) +
         star (VB0 1 b1') * VB1 0 b2' * lam * (star (U0 0 sA') * ctx.ω.matrix (0, 1) (0, 0) * U0 0 sA' + star (U0 0 sA') * ctx.ω.matrix (0, 1) (1, 0) * U0 1 sA' + (star (U0 1 sA') * ctx.ω.matrix (1, 1) (0, 0) * U0 0 sA' + star (U0 1 sA') * ctx.ω.matrix (1, 1) (1, 0) * U0 1 sA')) +
         star (VB0 1 b1') * VB1 1 b2' * lam * (star (U0 0 sA') * ctx.ω.matrix (0, 1) (0, 1) * U0 0 sA' + star (U0 0 sA') * ctx.ω.matrix (0, 1) (1, 1) * U0 1 sA' + (star (U0 1 sA') * ctx.ω.matrix (1, 1) (0, 1) * U0 0 sA' + star (U0 1 sA') * ctx.ω.matrix (1, 1) (1, 1) * U0 1 sA'))) * hγδ_eq
    rw [hSumEq] at h0
    have hα_ne : α ≠ 0 := fun h => by simp [h] at hα
    have hβ_ne : β ≠ 0 := fun h => by simp [h] at hβ
    have hlam_ne : lam ≠ 0 := fun h => by simp [h] at hLamNorm
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hα_ne) hβ_ne) hlam_ne)
  -- Peel off invertible `VB0ᴴ` on the left and `VB1` on the right!
  let Dmat : CMatrix Qubit Qubit := fun b1 b2 =>
    ((U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (sA, b1) (sA, b2) -
    ((U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (sA', b1) (sA', b2)
  have hVB_D_VB : VB0ᴴ * Dmat * VB1 = 0 := by
    ext b1' b2'
    have h1 := hS_eq b1' b2'
    rw [Matrix.zero_apply, ← h1]
    simp only [Dmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    ring
  have hD_zero : Dmat = 0 := by
    calc Dmat = 1 * Dmat * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (VB0 * VB0ᴴ) * Dmat * (VB1 * VB1ᴴ) := by rw [hVB02, hVB12]
      _ = VB0 * (VB0ᴴ * Dmat * VB1) * VB1ᴴ := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hVB_D_VB, Matrix.mul_zero, Matrix.zero_mul]
  have hEqU0 : ∀ b1 b2 : Qubit,
      ((U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (0, b1) (0, b2) =
      ((U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (U0ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (1, b1) (1, b2) := by
    intro b1 b2
    have h0 := sub_eq_zero.mp (congrFun (congrFun hD_zero b1) b2)
    fin_cases sA
    · exact h0
    · exact h0.symm
  have hU0_mon : IsZMonomial2x2 U0 := by
    have hAdj := r3_eqA_unitary_monomial ctx.ω.matrix hr3 hωEqA U0ᴴ
      (by simpa using hU02) (by simpa using hU01) hEqU0
    simpa using isZMonomial2x2_conjTranspose hAdj
  have hU1_mon : IsZMonomial2x2 U1 := by
    rcases hU0_mon with ⟨h01, h10⟩ | ⟨h00, h11⟩
    · exact Or.inl ⟨by rw [hU1_eq, h01, mul_zero], by rw [hU1_eq, h10, mul_zero]⟩
    · exact Or.inr ⟨by rw [hU1_eq, h00, mul_zero], by rw [hU1_eq, h11, mul_zero]⟩
  refine ⟨hU0_mon, hU1_mon, ?_⟩
  -- Build `Is2WayASplitOn (localLiftA g * W) i0 i1 n0 n1`!
  rcases hU0_mon with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · -- `U0` is diagonal: `sA_new = sA`, `μ0 = U0 sA sA`, `μ1 = U0 sA' sA'`.
    have hμ0 : star (U0 sA sA) * U0 sA sA = 1 := by
      have h := congrFun (congrFun hU01 sA) sA
      fin_cases sA <;> simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01, h10] using h
    have hμ1 : star (U0 sA' sA') * U0 sA' sA' = 1 := by
      have h := congrFun (congrFun hU01 sA') sA'
      fin_cases sA <;> simpa [sA', Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01, h10] using h
    have hU0_diag : ∀ a' : Qubit, U0 a' sA = if a' = sA then U0 sA sA else 0 := fun a' => by
      fin_cases sA <;> fin_cases a' <;> simp [h01, h10]
    have hU0_diag' : ∀ a' : Qubit, U0 a' sA' = if a' ≠ sA then U0 sA' sA' else 0 := fun a' => by
      fin_cases sA <;> fin_cases a' <;> simp [sA', h01, h10]
    refine ⟨hi01, hn01, sA, VB0, VB1, α * U0 sA sA, β * lam * U0 sA sA, γ * U0 sA' sA', δ * lam * U0 sA' sA',
      hVB01, hVB02, hVB11, hVB12,
      by calc star (α * U0 sA sA) * (α * U0 sA sA)
          = (star α * α) * (star (U0 sA sA) * U0 sA sA) := by simp only [star_mul]; ring
        _ = 1 := by rw [hα, hμ0]; ring,
      by calc star (β * lam * U0 sA sA) * (β * lam * U0 sA sA)
          = (star β * β) * (star lam * lam) * (star (U0 sA sA) * U0 sA sA) := by simp only [star_mul]; ring
        _ = 1 := by rw [hβ, hLamNorm, hμ0]; ring,
      by calc star (γ * U0 sA' sA') * (γ * U0 sA' sA')
          = (star γ * γ) * (star (U0 sA' sA') * U0 sA' sA') := by simp only [star_mul]; ring
        _ = 1 := by rw [hγ, hμ1]; ring,
      by calc star (δ * lam * U0 sA' sA') * (δ * lam * U0 sA' sA')
          = (star δ * δ) * (star lam * lam) * (star (U0 sA' sA') * U0 sA' sA') := by simp only [star_mul]; ring
        _ = 1 := by rw [hδ, hLamNorm, hμ1]; ring,
      by linear_combination (lam * U0 sA sA * U0 sA' sA') * hCZ, ?_, ?_, ?_, ?_⟩
    · intro b a' b' m'; change GW ((a', b'), m') ((0, b), i0) = _
      rw [hGW00, hU0_diag]; by_cases ha : a' = sA <;> by_cases hm : m' = n0 <;> simp [ha, hm, mul_assoc]
    · intro b a' b' m'; change GW ((a', b'), m') ((1, b), i0) = _
      rw [hGW01, hU1_eq, hU0_diag]; by_cases ha : a' = sA <;> by_cases hm : m' = n1 <;> simp [ha, hm, mul_assoc]
    · intro b a' b' m'; change GW ((a', b'), m') ((0, b), i1) = _
      rw [hGW10, hU0_diag']; by_cases ha : a' = sA <;> by_cases hm : m' = n0 <;> simp [ha, hm, mul_assoc]
    · intro b a' b' m'; change GW ((a', b'), m') ((1, b), i1) = _
      rw [hGW11, hU1_eq, hU0_diag']; by_cases ha : a' = sA <;> by_cases hm : m' = n1 <;> simp [ha, hm, mul_assoc]
  · -- `U0` is anti-diagonal: `sA_new = sA'`, `μ0 = U0 sA' sA`, `μ1 = U0 sA sA'`.
    have hμ0 : star (U0 sA' sA) * U0 sA' sA = 1 := by
      have h := congrFun (congrFun hU01 sA) sA
      fin_cases sA <;> simpa [sA', Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00, h11] using h
    have hμ1 : star (U0 sA sA') * U0 sA sA' = 1 := by
      have h := congrFun (congrFun hU01 sA') sA'
      fin_cases sA <;> simpa [sA', Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00, h11] using h
    have hU0_anti : ∀ a' : Qubit, U0 a' sA = if a' = sA' then U0 sA' sA else 0 := fun a' => by
      fin_cases sA <;> fin_cases a' <;> simp [sA', h00, h11]
    have hU0_anti' : ∀ a' : Qubit, U0 a' sA' = if a' ≠ sA' then U0 sA sA' else 0 := fun a' => by
      fin_cases sA <;> fin_cases a' <;> simp [sA', h00, h11]
    refine ⟨hi01, hn01, sA', VB0, VB1, α * U0 sA' sA, β * lam * U0 sA' sA, γ * U0 sA sA', δ * lam * U0 sA sA',
      hVB01, hVB02, hVB11, hVB12,
      by calc star (α * U0 sA' sA) * (α * U0 sA' sA)
          = (star α * α) * (star (U0 sA' sA) * U0 sA' sA) := by simp only [star_mul]; ring
        _ = 1 := by rw [hα, hμ0]; ring,
      by calc star (β * lam * U0 sA' sA) * (β * lam * U0 sA' sA)
          = (star β * β) * (star lam * lam) * (star (U0 sA' sA) * U0 sA' sA) := by simp only [star_mul]; ring
        _ = 1 := by rw [hβ, hLamNorm, hμ0]; ring,
      by calc star (γ * U0 sA sA') * (γ * U0 sA sA')
          = (star γ * γ) * (star (U0 sA sA') * U0 sA sA') := by simp only [star_mul]; ring
        _ = 1 := by rw [hγ, hμ1]; ring,
      by calc star (δ * lam * U0 sA sA') * (δ * lam * U0 sA sA')
          = (star δ * δ) * (star lam * lam) * (star (U0 sA sA') * U0 sA sA') := by simp only [star_mul]; ring
        _ = 1 := by rw [hδ, hLamNorm, hμ1]; ring,
      by linear_combination (lam * U0 sA' sA * U0 sA sA') * hCZ, ?_, ?_, ?_, ?_⟩
    · intro b a' b' m'; change GW ((a', b'), m') ((0, b), i0) = _
      rw [hGW00, hU0_anti]; by_cases ha : a' = sA' <;> by_cases hm : m' = n0 <;> simp [ha, hm, mul_assoc]
    · intro b a' b' m'; change GW ((a', b'), m') ((1, b), i0) = _
      rw [hGW01, hU1_eq, hU0_anti]; by_cases ha : a' = sA' <;> by_cases hm : m' = n1 <;> simp [ha, hm, mul_assoc]
    · intro b a' b' m'; change GW ((a', b'), m') ((0, b), i1) = _
      rw [hGW10, hU0_anti']; by_cases ha : a' = sA' <;> by_cases hm : m' = n0 <;> simp [ha, hm, mul_assoc]
    · intro b a' b' m'; change GW ((a', b'), m') ((1, b), i1) = _
      rw [hGW11, hU1_eq, hU0_anti']; by_cases ha : a' = sA' <;> by_cases hm : m' = n1 <;> simp [ha, hm, mul_assoc]

/-- **Complete `InEA` Closure under `G_A` + `Z_A`-Monomiality (`r3_inEA_closed_gA_and_zmon`):**
For every `m ∈ InEA ctx` and every `g` (`localLiftA g ∈ ctx.G`):
1. Every output mediator `m'` with `∃ c a, g (c, m') (a, m) ≠ 0` lies in `InEA ctx`;
2. If `g` is Type-M at `m` (`m ↦ m'` with unitary `U`), then `IsZMonomial2x2 U`! -/
theorem r3_inEA_closed_gA_and_zmon (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqA : ∀ b1 b2 : Qubit, ctx.ω.matrix (0, b1) (0, b2) = ctx.ω.matrix (1, b1) (1, b2))
    (hGenA : ∀ g, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (m : Qubit × B) (hm : InEA ctx m)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G) :
    (∀ m' : Qubit × B, (∃ c a : Qubit, g (c, m') (a, m) ≠ 0) → InEA ctx m') ∧
    (∀ m' U, Uᴴ * U = 1 → U * Uᴴ = 1 →
      (∀ a c m1, g (c, m1) (a, m) = if m1 = m' then U c a else 0) → IsZMonomial2x2 U) := by
  obtain ⟨W, hW, i0, i1, k0, k1, hSplit, hmk⟩ := hm
  obtain ⟨isMg, hMg, hAg⟩ := hGenA g hg
  have hNoStr := r3_aSplit_no_straddle_gA ctx hB1 hωEqA W hW i0 i1 k0 k1 hSplit g hg isMg hMg hAg
  constructor
  · intro m' ⟨c, a, hnz⟩
    by_cases his0 : isMg k0
    · have his1 : isMg k1 := hNoStr.mp his0
      obtain ⟨n0, U0, hU01, hU02, hg0⟩ := hMg k0 his0
      obtain ⟨n1, U1, hU11, hU12, hg1⟩ := hMg k1 his1
      have hZ := r3_aSplit_typeM_gA_zmon ctx hB1 hr3 hωEqA W hW i0 i1 k0 k1 n0 n1 hSplit g hg
        U0 U1 hU01 hU02 hU11 hU12 hg0 hg1
      have hm'eq : m' = n0 ∨ m' = n1 := by
        rcases hmk with rfl | rfl
        · left; by_contra hne; exact hnz (by rw [hg0, if_neg hne])
        · right; by_contra hne; exact hnz (by rw [hg1, if_neg hne])
      exact ⟨localLiftA g * W, ctx.hG_mul _ hg _ hW, i0, i1, n0, n1, hZ.2.2, hm'eq⟩
    · have hnot1 : ¬ isMg k1 := fun h => his0 (hNoStr.mpr h)
      have hnotm : ¬ isMg m := by rcases hmk with rfl | rfl <;> assumption
      -- `g` is Type-A on `m`, so `g` itself witnesses `m' ∈ InEA ctx`!
      obtain ⟨mp, l0, l1, s, α, β, γ, δ, _, hmp_ne, hl01, hα, hβ, hγ, hδ, hCZ,
        hgm0, hgm1, hgp0, hgp1⟩ := hAg m hnotm
      have hm'eq : m' = l0 ∨ m' = l1 := by
        match a with
        | 0 => left; by_contra hne; exact hnz (by rw [hgm0, if_neg (fun h => hne h.2)])
        | 1 => right; by_contra hne; exact hnz (by rw [hgm1, if_neg (fun h => hne h.2)])
      refine ⟨localLiftA g, hg, m, mp, l0, l1, ?_, hm'eq⟩
      refine ⟨hmp_ne.symm, hl01, s, 1, 1, α, β, γ, δ,
        by simp, by simp, by simp, by simp, hα, hβ, hγ, hδ, hCZ, ?_, ?_, ?_, ?_⟩
      · intro b a' b' m1; rw [localLiftA_apply, hgm0]
        by_cases h1 : a' = s ∧ m1 = l0 <;> by_cases hb : b' = b <;> simp [h1, hb, Matrix.one_apply]
      · intro b a' b' m1; rw [localLiftA_apply, hgm1]
        by_cases h1 : a' = s ∧ m1 = l1 <;> by_cases hb : b' = b <;> simp [h1, hb, Matrix.one_apply]
      · intro b a' b' m1; rw [localLiftA_apply, hgp0]
        by_cases h1 : a' ≠ s ∧ m1 = l0 <;> by_cases hb : b' = b <;> simp [h1, hb, Matrix.one_apply]
      · intro b a' b' m1; rw [localLiftA_apply, hgp1]
        by_cases h1 : a' ≠ s ∧ m1 = l1 <;> by_cases hb : b' = b <;> simp [h1, hb, Matrix.one_apply]
  · intro m' U hU1 hU2 hCol
    have hism : isMg m := by
      by_contra hnot
      have hT : IsTypeAOn g m := (isR3EquatorGate_typeA_iff g isMg hMg hAg m).mpr hnot
      exact hT ⟨m', fun c a m1 hm1 => by rw [hCol, if_neg hm1]⟩
    have his0 : isMg k0 := by rcases hmk with rfl | rfl; exact hism; exact hNoStr.mpr hism
    have his1 : isMg k1 := hNoStr.mp his0
    obtain ⟨n0, U0, hU01, hU02, hg0⟩ := hMg k0 his0
    obtain ⟨n1, U1, hU11, hU12, hg1⟩ := hMg k1 his1
    have hZ := r3_aSplit_typeM_gA_zmon ctx hB1 hr3 hωEqA W hW i0 i1 k0 k1 n0 n1 hSplit g hg
      U0 U1 hU01 hU02 hU11 hU12 hg0 hg1
    have hSame : ∀ (n : Qubit × B) (V : CMatrix Qubit Qubit), V * Vᴴ = 1 →
        (∀ a c m1, g (c, m1) (a, m) = if m1 = n then V c a else 0) → U = V := by
      intro n V hV2 hVcol
      have hEqN : m' = n := by
        by_contra hne
        have hRow := congrFun (congrFun hU2 0) 0
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at hRow
        have hZ0 : ∑ a : Qubit, U 0 a * Uᴴ a 0 = 0 := Finset.sum_eq_zero fun a _ => by
          have h1 := hCol a 0 m'; rw [if_pos rfl] at h1
          have h2 := hVcol a 0 m'; rw [if_neg hne] at h2
          rw [← h1, h2, zero_mul]
        rw [hZ0] at hRow; exact zero_ne_one hRow
      subst hEqN
      ext c a
      have h1 := hCol a c m'; rw [if_pos rfl] at h1
      have h2 := hVcol a c m'; rw [if_pos rfl] at h2
      rw [← h1, h2]
    rcases hmk with rfl | rfl
    · rw [hSame n0 U0 hU02 hg0]; exact hZ.1
    · rw [hSame n1 U1 hU12 hg1]; exact hZ.2.1

/-- **`InEA` Closure under Type-M `G_B` Gates (`r3_inEA_closed_typeM_gB`):**
If `m ∈ InEA ctx` and `h` (`localLiftB h ∈ ctx.G`, `IsR3EquatorGate h`) is Type-M at `m`
mapping `m ↦ m'` with unitary `V`, then `m' ∈ InEA ctx`! -/
theorem r3_inEA_closed_typeM_gB (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqA : ∀ b1 b2 : Qubit, ctx.ω.matrix (0, b1) (0, b2) = ctx.ω.matrix (1, b1) (1, b2))
    (hGenB : ∀ h, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    (m m' : Qubit × B) (hm : InEA ctx m)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (V : CMatrix Qubit Qubit) (_hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1)
    (hhCol : ∀ b d m1, h (d, m1) (b, m) = if m1 = m' then V d b else 0) :
    InEA ctx m' := by
  obtain ⟨W, hW, i0, i1, k0, k1, hSplit, hmk⟩ := hm
  obtain ⟨hi01, hk01, sA, VB0, VB1, α, β, γ, δ, hVB01, hVB02, hVB11, hVB12,
    hα, hβ, hγ, hδ, hCZ, hW00, hW01, hW10, hW11⟩ := hSplit
  obtain ⟨isMh, hMh, hAh⟩ := hGenB h hh
  -- Apply `r3_case4_bSplit_no_straddle_and_same_sA` on `ctx.swap` to `swapWholeMatrix W` and `h`!
  have hB1s : IsDiagonalB1 ctx.swap := isDiagonalB1_swap ctx hB1
  have hr3s : Module.finrank ℂ (sliceSubspaceA ctx.swap.ω.matrix) = 3 := by
    change Module.finrank ℂ (sliceSubspaceA (swapPathMatrix ctx.ω.matrix)) = 3
    rw [finrank_sliceSubspaceA_swap]; exact hr3
  have hωEqBs : ∀ a1 a2 : Qubit, ctx.swap.ω.matrix (a1, 0) (a2, 0) = ctx.swap.ω.matrix (a1, 1) (a2, 1) :=
    fun a1 a2 => hωEqA a1 a2
  have hWs : swapWholeMatrix W ∈ ctx.swap.G := by
    change swapWholeMatrix (swapWholeMatrix W) ∈ ctx.G
    have hInv : swapWholeMatrix (swapWholeMatrix W) = W := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩; rfl
    rw [hInv]; exact hW
  have hhs : localLiftA h ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA h) ∈ ctx.G
    rw [swapWholeMatrix_localLiftA]; exact hh
  let sA' : Qubit := if sA = 0 then 1 else 0
  have hsA'_ne : sA' ≠ sA := by fin_cases sA <;> decide
  have hQubitNe : ∀ x : Qubit, x ≠ sA ↔ x = sA' := by
    intro x; fin_cases sA <;> fin_cases x <;> simp [sA']
  have hNoStr := (r3_case4_bSplit_no_straddle_and_same_sA ctx.swap hB1s hr3s hωEqBs
    (swapWholeMatrix W) hWs i0 i1 k0 k1 hi01 hk01 sA sA' hsA'_ne.symm
    VB0 VB1 ⟨hVB01, hVB02⟩ ⟨hVB11, hVB12⟩ α β γ δ hα hβ hγ hδ
    (fun a a' b' m1 => by simpa [swapWholeMatrix, swapWholeEquiv] using hW00 a b' a' m1)
    (fun a a' b' m1 => by simpa [swapWholeMatrix, swapWholeEquiv] using hW01 a b' a' m1)
    (fun a a' b' m1 => by
      change W ((b', a'), m1) ((0, a), i1) = _
      simp [hW10, hQubitNe])
    (fun a a' b' m1 => by
      change W ((b', a'), m1) ((1, a), i1) = _
      simp [hW11, hQubitNe])
    h hhs isMh hMh hAh).1
  have hism : isMh m := by
    by_contra hnot
    have hT : IsTypeAOn h m := (isR3EquatorGate_typeA_iff h isMh hMh hAh m).mpr hnot
    exact hT ⟨m', fun d b m1 hm1 => by rw [hhCol, if_neg hm1]⟩
  have his0 : isMh k0 := by rcases hmk with rfl | rfl; exact hism; exact hNoStr.mpr hism
  have his1 : isMh k1 := hNoStr.mp his0
  obtain ⟨n0, V0, hV01, hV02, hh0⟩ := hMh k0 his0
  obtain ⟨n1, V1, hV11, hV12, hh1⟩ := hMh k1 his1
  have hhU := localLiftB_unitary h (ctx.hG_unit _ hh).1
  have hn01 : n0 ≠ n1 := by
    intro heq; subst heq
    have hAll0 : ∀ b : Qubit, ∑ d : Qubit, star (V0 d 0) * V1 d b = 0 := by
      intro b
      have hb := congrFun (congrFun hhU.1 (0, k0)) (b, k1)
      have hRb : (1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (0, k0) (b, k1) = 0 := by
        simp [hk01]
      rw [hRb, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single n0] at hb
      · simpa [Matrix.conjTranspose_apply, hh0, hh1] using hb
      · intro mx _ hmx; apply Finset.sum_eq_zero; intro d _; simp [Matrix.conjTranspose_apply, hh0, hmx]
      · intro hm0; exact (hm0 (Finset.mem_univ n0)).elim
    have hMat : (V0ᴴ * V1) * (V0ᴴ * V1)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc V1, hV12, Matrix.one_mul, hV01]
    have hDiag := congrFun (congrFun hMat 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hDiag
    have hZ : ∑ b : Qubit, (V0ᴴ * V1) 0 b * (V0ᴴ * V1)ᴴ b 0 = 0 :=
      Finset.sum_eq_zero fun b _ => by
        have hE : (V0ᴴ * V1) 0 b = 0 := by simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hAll0 b
        rw [hE, zero_mul]
    rw [hZ] at hDiag; exact zero_ne_one hDiag
  have hm'eq : m' = n0 ∨ m' = n1 := by
    have hMatch : ∀ (n : Qubit × B) (Vx : CMatrix Qubit Qubit),
        (∀ b d m1, h (d, m1) (b, m) = if m1 = n then Vx d b else 0) → m' = n := by
      intro n Vx hVx
      by_contra hne
      have hRow := congrFun (congrFun hV2 0) 0
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hRow
      have hZ0 : ∑ b : Qubit, V 0 b * Vᴴ b 0 = 0 := Finset.sum_eq_zero fun b _ => by
        have h1 := hhCol b 0 m'; rw [if_pos rfl] at h1
        have h2 := hVx b 0 m'; rw [if_neg hne] at h2
        rw [← h1, h2, zero_mul]
      rw [hZ0] at hRow; exact zero_ne_one hRow
    rcases hmk with rfl | rfl
    · exact Or.inl (hMatch n0 V0 hh0)
    · exact Or.inr (hMatch n1 V1 hh1)
  refine ⟨localLiftB h * W, ctx.hG_mul _ hh _ hW, i0, i1, n0, n1, ?_, hm'eq⟩
  refine ⟨hi01, hn01, sA, V0 * VB0, V1 * VB1, α, β, γ, δ,
    by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V0ᴴ, hV01, Matrix.one_mul, hVB01],
    by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc VB0, hVB02, Matrix.one_mul, hV02],
    by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V1ᴴ, hV11, Matrix.one_mul, hVB11],
    by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc VB1, hVB12, Matrix.one_mul, hV12],
    hα, hβ, hγ, hδ, hCZ, ?_, ?_, ?_, ?_⟩
  · intro b a' b' m1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k0]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single sA]
      · by_cases h1 : a' = sA ∧ m1 = n0
        · rcases h1 with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b2 _ => by
            rw [localLiftB_apply, if_pos rfl, one_mul, hh0, if_pos rfl, hW00, if_pos ⟨rfl, rfl⟩]; ring
        · rw [if_neg h1]; apply Finset.sum_eq_zero; intro b2 _
          rw [localLiftB_apply, hh0]
          by_cases ha : a' = sA
          · have hm : m1 ≠ n0 := fun hm => h1 ⟨ha, hm⟩
            simp [ha, hm]
          · simp [ha]
      · intro x _ hx; apply Finset.sum_eq_zero; intro b2 _; rw [hW00, if_neg (fun h => hx h.1), mul_zero]
      · intro hm0; exact (hm0 (Finset.mem_univ sA)).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _; rw [hW00, if_neg (fun h => hmx h.2), mul_zero]
    · intro hm0; exact (hm0 (Finset.mem_univ k0)).elim
  · intro b a' b' m1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k1]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single sA]
      · by_cases h1 : a' = sA ∧ m1 = n1
        · rcases h1 with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b2 _ => by
            rw [localLiftB_apply, if_pos rfl, one_mul, hh1, if_pos rfl, hW01, if_pos ⟨rfl, rfl⟩]; ring
        · rw [if_neg h1]; apply Finset.sum_eq_zero; intro b2 _
          rw [localLiftB_apply, hh1]
          by_cases ha : a' = sA
          · have hm : m1 ≠ n1 := fun hm => h1 ⟨ha, hm⟩
            simp [ha, hm]
          · simp [ha]
      · intro x _ hx; apply Finset.sum_eq_zero; intro b2 _; rw [hW01, if_neg (fun h => hx h.1), mul_zero]
      · intro hm0; exact (hm0 (Finset.mem_univ sA)).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _; rw [hW01, if_neg (fun h => hmx h.2), mul_zero]
    · intro hm0; exact (hm0 (Finset.mem_univ k1)).elim
  · intro b a' b' m1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k0]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single sA']
      · by_cases h1 : a' ≠ sA ∧ m1 = n0
        · rcases h1 with ⟨ha, rfl⟩
          rw [if_pos ⟨ha, rfl⟩, Matrix.mul_apply, Finset.mul_sum]
          have ha' : a' = sA' := (hQubitNe a').mp ha
          refine Finset.sum_congr rfl fun b2 _ => by
            rw [localLiftB_apply, if_pos ha', one_mul, hh0, if_pos rfl, hW10, if_pos ⟨hsA'_ne, rfl⟩]; ring
        · rw [if_neg h1]; apply Finset.sum_eq_zero; intro b2 _
          rw [localLiftB_apply, hh0]
          by_cases ha : a' = sA'
          · have hm : m1 ≠ n0 := fun hm => h1 ⟨ha ▸ hsA'_ne, hm⟩
            simp [ha, hm]
          · simp [ha]
      · intro x _ hx; apply Finset.sum_eq_zero; intro b2 _
        rw [hW10, if_neg (fun h => hx ((hQubitNe x).mp h.1)), mul_zero]
      · intro hm0; exact (hm0 (Finset.mem_univ sA')).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _; rw [hW10, if_neg (fun h => hmx h.2), mul_zero]
    · intro hm0; exact (hm0 (Finset.mem_univ k0)).elim
  · intro b a' b' m1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k1]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single sA']
      · by_cases h1 : a' ≠ sA ∧ m1 = n1
        · rcases h1 with ⟨ha, rfl⟩
          rw [if_pos ⟨ha, rfl⟩, Matrix.mul_apply, Finset.mul_sum]
          have ha' : a' = sA' := (hQubitNe a').mp ha
          refine Finset.sum_congr rfl fun b2 _ => by
            rw [localLiftB_apply, if_pos ha', one_mul, hh1, if_pos rfl, hW11, if_pos ⟨hsA'_ne, rfl⟩]; ring
        · rw [if_neg h1]; apply Finset.sum_eq_zero; intro b2 _
          rw [localLiftB_apply, hh1]
          by_cases ha : a' = sA'
          · have hm : m1 ≠ n1 := fun hm => h1 ⟨ha ▸ hsA'_ne, hm⟩
            simp [ha, hm]
          · simp [ha]
      · intro x _ hx; apply Finset.sum_eq_zero; intro b2 _
        rw [hW11, if_neg (fun h => hx ((hQubitNe x).mp h.1)), mul_zero]
      · intro hm0; exact (hm0 (Finset.mem_univ sA')).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro ⟨x, b2⟩ _; rw [hW11, if_neg (fun h => hmx h.2), mul_zero]
    · intro hm0; exact (hm0 (Finset.mem_univ k1)).elim

/-- **`InEA ∪ InEB` Is 100% Closed Under ALL `LinkStep ctx` (`r3_inEA_union_inEB_closed`)!** -/
theorem r3_inEA_union_inEB_closed (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqA : ∀ b1 b2 : Qubit, ctx.ω.matrix (0, b1) (0, b2) = ctx.ω.matrix (1, b1) (1, b2))
    (hωEqB : ∀ a1 a2 : Qubit, ctx.ω.matrix (a1, 0) (a2, 0) = ctx.ω.matrix (a1, 1) (a2, 1))
    (hGenA : ∀ g, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (hGenB : ∀ h, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    {m1 m2 : Qubit × B} (hStep : LinkStep ctx m1 m2) (h1 : InEA ctx m1 ∨ InEB ctx m1) :
    InEA ctx m2 ∨ InEB ctx m2 := by
  have hB1s : IsDiagonalB1 ctx.swap := isDiagonalB1_swap ctx hB1
  have hr3s : Module.finrank ℂ (sliceSubspaceA ctx.swap.ω.matrix) = 3 := by
    change Module.finrank ℂ (sliceSubspaceA (swapPathMatrix ctx.ω.matrix)) = 3
    rw [finrank_sliceSubspaceA_swap]; exact hr3
  have hωEqAs : ∀ b1 b2 : Qubit, ctx.swap.ω.matrix (0, b1) (0, b2) = ctx.swap.ω.matrix (1, b1) (1, b2) :=
    fun b1 b2 => hωEqB b1 b2
  have hGenAs : ∀ h, localLiftA h ∈ ctx.swap.G → IsR3EquatorGate h := by
    intro h hh
    change swapWholeMatrix (localLiftA h) ∈ ctx.G at hh
    rw [swapWholeMatrix_localLiftA] at hh
    exact hGenB h hh
  have hGenBs : ∀ g, localLiftB g ∈ ctx.swap.G → IsR3EquatorGate g := by
    intro g hg
    change swapWholeMatrix (localLiftB g) ∈ ctx.G at hg
    rw [swapWholeMatrix_localLiftB] at hg
    exact hGenA g hg
  rcases hStep with ⟨g, hg, c, a, hnz⟩ | ⟨h, hh, d, b, hnz⟩
  · rcases h1 with hA1 | hB1m
    · exact Or.inl ((r3_inEA_closed_gA_and_zmon ctx hB1 hr3 hωEqA hGenA m1 hA1 g hg).1 m2 ⟨c, a, hnz⟩)
    · obtain ⟨isMg, hMg, hAg⟩ := hGenA g hg
      by_cases hisM : isMg m1
      · obtain ⟨n, U, hU1, hU2, hgCol⟩ := hMg m1 hisM
        have hm2n : m2 = n := by by_contra hne; exact hnz (by rw [hgCol, if_neg hne])
        subst hm2n
        have hgLift : localLiftB g ∈ ctx.swap.G := by
          change swapWholeMatrix (localLiftB g) ∈ ctx.G
          rw [swapWholeMatrix_localLiftB]; exact hg
        exact Or.inr (r3_inEA_closed_typeM_gB ctx.swap hB1s hr3s hωEqAs hGenBs m1 m2 hB1m g hgLift U hU1 hU2 hgCol)
      · have hm1A : InEA ctx m1 :=
          inMA_subset_inEA ctx hGenA m1 ⟨g, hg, (isR3EquatorGate_typeA_iff g isMg hMg hAg m1).mpr hisM⟩
        exact Or.inl ((r3_inEA_closed_gA_and_zmon ctx hB1 hr3 hωEqA hGenA m1 hm1A g hg).1 m2 ⟨c, a, hnz⟩)
  · rcases h1 with hA1 | hB1m
    · obtain ⟨isMh, hMh, hAh⟩ := hGenB h hh
      by_cases hisM : isMh m1
      · obtain ⟨n, V, hV1, hV2, hhCol⟩ := hMh m1 hisM
        have hm2n : m2 = n := by by_contra hne; exact hnz (by rw [hhCol, if_neg hne])
        subst hm2n
        exact Or.inl (r3_inEA_closed_typeM_gB ctx hB1 hr3 hωEqA hGenB m1 m2 hA1 h hh V hV1 hV2 hhCol)
      · have hhLift : localLiftA h ∈ ctx.swap.G := by
          change swapWholeMatrix (localLiftA h) ∈ ctx.G
          rw [swapWholeMatrix_localLiftA]; exact hh
        have hm1B : InEB ctx m1 :=
          inMA_subset_inEA ctx.swap hGenAs m1 ⟨h, hhLift, (isR3EquatorGate_typeA_iff h isMh hMh hAh m1).mpr hisM⟩
        exact Or.inr ((r3_inEA_closed_gA_and_zmon ctx.swap hB1s hr3s hωEqAs hGenAs m1 hm1B h hhLift).1 m2 ⟨d, b, hnz⟩)
    · have hhLift : localLiftA h ∈ ctx.swap.G := by
        change swapWholeMatrix (localLiftA h) ∈ ctx.G
        rw [swapWholeMatrix_localLiftA]; exact hh
      exact Or.inr ((r3_inEA_closed_gA_and_zmon ctx.swap hB1s hr3s hωEqAs hGenAs m1 hB1m h hhLift).1 m2 ⟨d, b, hnz⟩)

/-!
### Section 3B.4 Part 2B: Case 4 PPT Return & 3-Chamber Dynamics (`r3_equatorA_equatorB_on_comp_ppt`)
-/

/-- Conditional swap of input path qubits `(a, b) ↦ (b, a)` when `sw = true`. -/
def swapIf (sw : Bool) (p : Path) : Path :=
  if sw then p.swap else p

@[simp] theorem swapIf_false (p : Path) : swapIf false p = p := rfl
@[simp] theorem swapIf_true (p : Path) : swapIf true p = p.swap := rfl

theorem swapIf_involutive (sw : Bool) (p : Path) : swapIf sw (swapIf sw p) = p := by
  cases sw <;> simp

/-- Conditional swap of `ω : CMatrix Path Path` when `sw = true`. -/
def ωSw (ω : CMatrix Path Path) (sw : Bool) : CMatrix Path Path :=
  if sw then swapPathMatrix ω else ω

/-- 1-mediator `Z_A`-controlled-`B` column shape (allowing swapped input via `sw : Bool`). -/
def IsCol1A {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M)) (i : M) : Prop :=
  ∃ (sw : Bool) (m : M) (c : Qubit → Qubit) (V : Qubit → CMatrix Qubit Qubit),
    c 0 ≠ c 1 ∧ (∀ a, (V a)ᴴ * V a = 1 ∧ V a * (V a)ᴴ = 1) ∧
    (∀ a b a' b' m', W ((a', b'), m') (swapIf sw (a, b), i) =
      if a' = c a ∧ m' = m then V a b' b else 0) ∧
    V 0 * reducedB (ωSw ω sw) * (V 0)ᴴ = V 1 * reducedB (ωSw ω sw) * (V 1)ᴴ

/-- 1-mediator `Z_B`-controlled-`A` column shape (`IsCol1A` under `A ↔ B` swap). -/
def IsCol1B {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M)) (i : M) : Prop :=
  IsCol1A (swapPathMatrix ω) (swapWholeMatrix W) i

/-- **1-Mediator `IsCol1A` PPT Return (`r3_case4_col1A_ppt`):**
Any column `i` of `W` satisfying `IsCol1A ω.matrix W i` produces a PPT output state! -/
theorem r3_case4_col1A_ppt {M : Type*} [Fintype M] [DecidableEq M]
    (ω : Density Path)
    (hωEqA : ∀ b1 b2 : Qubit, ω.matrix (0, b1) (0, b2) = ω.matrix (1, b1) (1, b2))
    (hωEqB : ∀ a1 a2 : Qubit, ω.matrix (a1, 0) (a2, 0) = ω.matrix (a1, 1) (a2, 1))
    (W : CMatrix (Whole M) (Whole M)) (i : M)
    (h1A : IsCol1A ω.matrix W i) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ω.matrix ⊗ₖ matUnit i i) * Wᴴ))).PosSemidef := by
  obtain ⟨sw, m, c, V, _hc, hVU, hW, hEqωB⟩ := h1A
  let ω' : Density Path := if sw then ω.reindex (Equiv.prodComm Qubit Qubit) else ω
  have hω'_mat : ω'.matrix = ωSw ω.matrix sw := by
    cases sw <;> rfl
  have hω'_EqA : ∀ b1 b2 : Qubit, ω'.matrix (0, b1) (0, b2) = ω'.matrix (1, b1) (1, b2) := by
    intro b1 b2
    cases sw
    · exact hωEqA b1 b2
    · exact hωEqB b1 b2
  let W_u : CMatrix (Whole Unit) (Whole Unit) := fun q p =>
    if q.1.1 = c p.1.1 then V p.1.1 q.1.2 p.1.2 else 0
  have hInv : IsZAControlledBOn ω'.matrix W_u Set.univ := by
    refine ⟨fun _ _ _ _ _ hOut => absurd (Set.mem_univ _) hOut, fun _ _ => ?_⟩
    refine ⟨c, fun _ => (), V, fun _ => Set.mem_univ (), hVU, ?_, ?_⟩
    · intro a a' b' b m'
      simp [W_u]
    · rwa [hω'_mat]
  have hPT_u := r3_zAControlledB_ppt ω' hω'_EqA W_u Set.univ hInv () (Set.mem_univ ())
  have hEq : partialTraceRight (W * (ω.matrix ⊗ₖ matUnit i i) * Wᴴ) =
      partialTraceRight (W_u * (ω'.matrix ⊗ₖ matUnit () ()) * W_uᴴ) := by
    ext ⟨a1', b1'⟩ ⟨a2', b2'⟩
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, matUnit]
    have hL : (∑ m' : M, ∑ x : Whole M, (∑ y : Whole M, W ((a1', b1'), m') y *
          (ω.matrix y.1 x.1 * if y.2 = i ∧ x.2 = i then 1 else 0)) *
          star (W ((a2', b2'), m') x)) =
        ∑ p1 : Path, ∑ p2 : Path,
          W ((a1', b1'), m) (p1, i) * ω.matrix p1 p2 * star (W ((a2', b2'), m) (p2, i)) := by
      have hTerm : ∀ m' : M, (∑ x : Whole M, (∑ y : Whole M, W ((a1', b1'), m') y *
            (ω.matrix y.1 x.1 * if y.2 = i ∧ x.2 = i then 1 else 0)) *
            star (W ((a2', b2'), m') x)) =
          ∑ p1 : Path, ∑ p2 : Path,
            W ((a1', b1'), m') (p1, i) * ω.matrix p1 p2 * star (W ((a2', b2'), m') (p2, i)) := by
        intro m'
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
        · trans (∑ p2 : Path, ∑ p1 : Path,
              W ((a1', b1'), m') (p1, i) * ω.matrix p1 p2 * star (W ((a2', b2'), m') (p2, i)))
          · refine Finset.sum_congr rfl fun p2 _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
            · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p1 _ => by simp [mul_assoc]
            · intro mx _ hmx; apply Finset.sum_eq_zero; intro p1 _; simp [hmx]
            · intro h; exact (h (Finset.mem_univ i)).elim
          · exact Finset.sum_comm
        · intro mx _ hmx; apply Finset.sum_eq_zero; intro p2 _
          have hZ : ∑ y : Whole M, W ((a1', b1'), m') y *
              (ω.matrix y.1 p2 * if y.2 = i ∧ mx = i then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun y _ => by simp [hmx]
          rw [hZ, zero_mul]
        · intro h; exact (h (Finset.mem_univ i)).elim
      simp_rw [hTerm]
      rw [Finset.sum_eq_single m]
      · intro mx _ hmx; apply Finset.sum_eq_zero; intro p1 _; apply Finset.sum_eq_zero; intro p2 _
        have h0 : W ((a1', b1'), mx) (p1, i) = 0 := by
          have := hW (swapIf sw p1).1 (swapIf sw p1).2 a1' b1' mx
          rw [Prod.mk.eta, swapIf_involutive] at this
          rw [this, if_neg (fun h => hmx h.2)]
        rw [h0, zero_mul, zero_mul]
      · intro h; exact (h (Finset.mem_univ m)).elim
    have hR : (∑ m' : Unit, ∑ x : Whole Unit, (∑ y : Whole Unit, W_u ((a1', b1'), m') y *
          (ω'.matrix y.1 x.1 * if True ∧ True then 1 else 0)) *
          star (W_u ((a2', b2'), m') x)) =
        ∑ p1 : Path, ∑ p2 : Path,
          W_u ((a1', b1'), ()) (p1, ()) * ω'.matrix p1 p2 * star (W_u ((a2', b2'), ()) (p2, ())) := by
      simp only [and_self, ite_true, mul_one]
      rw [Fintype.sum_unique, Fintype.sum_prod_type]
      trans (∑ p2 : Path, ∑ p1 : Path,
          W_u ((a1', b1'), ()) (p1, ()) * ω'.matrix p1 p2 * star (W_u ((a2', b2'), ()) (p2, ())))
      · refine Finset.sum_congr rfl fun p2 _ => ?_
        rw [Fintype.sum_unique, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Fintype.sum_unique]
      · exact Finset.sum_comm
    rw [hL, hR]
    let eSw : Path ≃ Path := if sw then Equiv.prodComm Qubit Qubit else Equiv.refl Path
    have heSw : ∀ p : Path, eSw p = swapIf sw p := fun p => by cases sw <;> rfl
    rw [← Equiv.sum_comp eSw]
    refine Finset.sum_congr rfl fun ⟨a1, b1⟩ _ => ?_
    rw [← Equiv.sum_comp eSw]
    refine Finset.sum_congr rfl fun ⟨a2, b2⟩ _ => ?_
    rw [heSw, heSw, hW a1 b1 a1' b1' m, hW a2 b2 a2' b2' m]
    have hωEq : ω.matrix (swapIf sw (a1, b1)) (swapIf sw (a2, b2)) = ω'.matrix (a1, b1) (a2, b2) := by
      cases sw <;> rfl
    rw [hωEq]
    simp [W_u]
  rw [hEq]
  exact hPT_u

/-- **1-Mediator `IsCol1B` PPT Return (`r3_case4_col1B_ppt`):**
Mirror of `r3_case4_col1A_ppt` under `A ↔ B` swap! -/
theorem r3_case4_col1B_ppt {M : Type*} [Fintype M] [DecidableEq M]
    (ω : Density Path)
    (hωEqA : ∀ b1 b2 : Qubit, ω.matrix (0, b1) (0, b2) = ω.matrix (1, b1) (1, b2))
    (hωEqB : ∀ a1 a2 : Qubit, ω.matrix (a1, 0) (a2, 0) = ω.matrix (a1, 1) (a2, 1))
    (W : CMatrix (Whole M) (Whole M)) (i : M)
    (h1B : IsCol1B ω.matrix W i) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ω.matrix ⊗ₖ matUnit i i) * Wᴴ))).PosSemidef := by
  let ωS : Density Path := ω.reindex (Equiv.prodComm Qubit Qubit)
  have hRes := r3_case4_col1A_ppt ωS (fun b1 b2 => hωEqB b1 b2) (fun a1 a2 => hωEqA a1 a2)
    (swapWholeMatrix W) i h1B
  have hRel : Classification.partialTranspose (partialTraceRight (W * (ω.matrix ⊗ₖ matUnit i i) * Wᴴ)) =
      (swapPathMatrix (Classification.partialTranspose
        (partialTraceRight (swapWholeMatrix W * (ωS.matrix ⊗ₖ matUnit i i) * (swapWholeMatrix W)ᴴ))))ᵀ := by
    have hSwap : partialTraceRight (swapWholeMatrix W * (ωS.matrix ⊗ₖ matUnit i i) * (swapWholeMatrix W)ᴴ) =
        swapPathMatrix (partialTraceRight (W * (ω.matrix ⊗ₖ matUnit i i) * Wᴴ)) := by
      have hKr : ωS.matrix ⊗ₖ matUnit i i = swapWholeMatrix (ω.matrix ⊗ₖ matUnit i i) := rfl
      rw [hKr, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
    rw [hSwap]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, swapPathMatrix, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [hRel]
  exact posSemidef_transpose _ (posSemidef_swapPathMatrix _ hRes)

/-- **Product-Block Column Predicate (`IsProdBlockCol`):**
Every output mediator `m'` of column `i` of `W` factors as either `|u⟩_A ⊗ L_B` (fixed `A`-vector)
or `L_A ⊗ |v⟩_B` (fixed `B`-vector). Covers ALL of `S2A`, `S2B`, `S4`, and mixed `2, 1, 1`! -/
def IsProdBlockCol {M : Type*} [Fintype M] [DecidableEq M]
    (W : CMatrix (Whole M) (Whole M)) (i : M) : Prop :=
  ∀ m' : M,
    (∃ (u : Qubit → ℂ) (L : CMatrix Qubit Path),
      ∀ a' b' p, W ((a', b'), m') (p, i) = u a' * L b' p) ∨
    (∃ (v : Qubit → ℂ) (L : CMatrix Qubit Path),
      ∀ a' b' p, W ((a', b'), m') (p, i) = v b' * L a' p)

/-- **Universal Product-Block PPT Theorem (`r3_case4_prodBlockCol_ppt`):**
If column `i` of `W` satisfies `IsProdBlockCol W i`, then `Tr_M(W (ω ⊗ |i⟩⟨i|) Wᴴ)` is
unconditionally separable (sum of PSD tensor products), hence PPT! -/
theorem r3_case4_prodBlockCol_ppt {M : Type*} [Fintype M] [DecidableEq M]
    (ω : Density Path) (W : CMatrix (Whole M) (Whole M)) (i : M)
    (hProd : IsProdBlockCol W i) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ω.matrix ⊗ₖ matUnit i i) * Wᴴ))).PosSemidef := by
  let Km : M → CMatrix Path Path := fun m' q p => W (q, m') (p, i)
  have hSum : partialTraceRight (W * (ω.matrix ⊗ₖ matUnit i i) * Wᴴ) =
      ∑ m' : M, Km m' * ω.matrix * (Km m')ᴴ := by
    ext q1 q2
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, matUnit, Km]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun p2 _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
      · simp
      · intro mx _ hmx; apply Finset.sum_eq_zero; intro p1 _; simp [hmx]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro mx _ hmx; apply Finset.sum_eq_zero; intro p2 _
      have hZ : ∑ y : Whole M, W (q1, m') y *
          (ω.matrix y.1 p2 * if y.2 = i ∧ mx = i then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun y _ => by simp [hmx]
      rw [hZ, zero_mul]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hPT_sum : Classification.partialTranspose (partialTraceRight (W * (ω.matrix ⊗ₖ matUnit i i) * Wᴴ)) =
      ∑ m' : M, Classification.partialTranspose (Km m' * ω.matrix * (Km m')ᴴ) := by
    rw [hSum]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, Matrix.sum_apply]
  rw [hPT_sum]
  refine Finset.sum_induction (fun m' => Classification.partialTranspose (Km m' * ω.matrix * (Km m')ᴴ))
    Matrix.PosSemidef (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun m' _ => ?_)
  dsimp only
  have hVecPSD : ∀ u : Qubit → ℂ, (Matrix.vecMulVec u (star u)).PosSemidef := fun u => by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian]; ext r s; simp [Matrix.vecMulVec_apply, mul_comm], fun x => ?_⟩
    have hEq : star x ⬝ᵥ (Matrix.vecMulVec u (star u)).mulVec x =
        star (∑ r : Qubit, star (u r) * x r) * (∑ r : Qubit, star (u r) * x r) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        Fin.sum_univ_two, star_add, star_mul', star_star]
      ring
    rw [hEq, mul_comm, complex_mul_star_eq_normSq, Complex.nonneg_iff]
    exact ⟨by simp [Complex.normSq_nonneg], by simp⟩
  rcases hProd m' with ⟨u, L, hKm⟩ | ⟨v, L, hKm⟩
  · have hEq : Classification.partialTranspose (Km m' * ω.matrix * (Km m')ᴴ) =
        Matrix.vecMulVec u (star u) ⊗ₖ (L * ω.matrix * Lᴴ)ᵀ := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
        Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Km, hKm, star_mul']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p1 _ => by simp only [Pi.star_apply]; ring
    rw [hEq]
    exact (hVecPSD u).kronecker (posSemidef_transpose _ (ω.positive.mul_mul_conjTranspose_same L))
  · have hEq : Classification.partialTranspose (Km m' * ω.matrix * (Km m')ᴴ) =
        (L * ω.matrix * Lᴴ) ⊗ₖ (Matrix.vecMulVec v (star v))ᵀ := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
        Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Km, hKm, star_mul']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p1 _ => by simp only [Pi.star_apply]; ring
    rw [hEq]
    exact (ω.positive.mul_mul_conjTranspose_same L).kronecker (posSemidef_transpose _ (hVecPSD v))

/-- **3-Chamber `¬ InEA` Closure under `G_A` (`r3_not_inEA_closed_gA`):**
Every `g` (`localLiftA g ∈ ctx.G`) is Type-M on every `m ∉ InEA ctx`, mapping `m ↦ m'` with `m' ∉ InEA ctx`! -/
theorem r3_not_inEA_closed_gA (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3)
    (hωEqA : ∀ b1 b2 : Qubit, ctx.ω.matrix (0, b1) (0, b2) = ctx.ω.matrix (1, b1) (1, b2))
    (hGenA : ∀ g, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (m : Qubit × B) (hnot : ¬ InEA ctx m)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G) :
    ∃ (m' : Qubit × B) (U : CMatrix Qubit Qubit),
      ¬ InEA ctx m' ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ a c m1, g (c, m1) (a, m) = if m1 = m' then U c a else 0 := by
  obtain ⟨isMg, hMg, hAg⟩ := hGenA g hg
  have hisM : isMg m := by
    by_contra hnotM
    exact hnot (inMA_subset_inEA ctx hGenA m ⟨g, hg, (isR3EquatorGate_typeA_iff g isMg hMg hAg m).mpr hnotM⟩)
  obtain ⟨m', U, hU1, hU2, hgCol⟩ := hMg m hisM
  refine ⟨m', U, ?_, hU1, hU2, hgCol⟩
  intro hm'
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hnz : ∃ c a : Qubit, gᴴ (c, m) (a, m') ≠ 0 := by
    by_contra hAll; push_neg at hAll
    have h0 := congrFun (congrFun hU1 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h0
    have hz0 : U 0 0 = 0 := by
      have := hAll 0 0; rw [Matrix.conjTranspose_apply, hgCol, if_pos rfl] at this
      exact star_eq_zero.mp this
    have hz1 : U 1 0 = 0 := by
      have := hAll 0 1; rw [Matrix.conjTranspose_apply, hgCol, if_pos rfl] at this
      exact star_eq_zero.mp this
    simp [Matrix.conjTranspose_apply, hz0, hz1] at h0
  exact hnot ((r3_inEA_closed_gA_and_zmon ctx hB1 hr3 hωEqA hGenA m' hm' gᴴ hgAdj).1 m hnz)

end Rank3DiagonalB1

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1
