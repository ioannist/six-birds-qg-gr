import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext

/-! # Strict B2 Rank-3 (`r = 3`, `H ≠ 0`) Mechanization for `.quantum` Headline `.shadowG`

Mechanizes the complete repaired proof chain from
`archived-development-record` and
`COMPLETE_R3_STRICT_B2_CLOSURE.md` directly against `QuantumContext B` and
`not_gie_of_posSemidef_add_margin`:

1. **Section 1 — Universal Component-Pinching Lemma P & All-`ρM` PPT Return (`Theorem R5`):**
   - `componentPinch_posSemidef`, `sub_componentPinch_mem_shadowKernel`,
     `partialTraceRight_eq_componentPinch`, `partialTraceRight_eq_sum_componentPinch`
   - `factorized_strictB2_isPSDProductSum`, `factorized_strictB2_ppt` (reconciling Codex's
     Bell-pair-swap counterexample via `ctx.hAnn`)
   - `general_xstate_controlled_ppt` (`Lemma 3B.0` for arbitrary X-states & arbitrary finite `d`)
   - `control15_evenEven_ppt`, `control15_oddA_isPSDProductSum`, `control15_evenA_oddB_isPSDProductSum`
   - `not_gie_of_ppt_return` (zero-slack `E = 0` return to `not_gie_of_posSemidef_add_margin`)
2. **Section 2 — Tilted `r = 3` Strict B2 (`Theorem 4A`, Arbitrary Finite `d`, Zero KAK) & Pure-Choi (`Theorems 3A–3B`).**
3. **Section 3 — Equatorial `r = 3` Non-Choi Repair (`Theorems R1, R2.1–R2.3b, R3.1–R3.3`, Complex-`H` `Theorem 13B`, 5-Line Pauli-Sum Pure-Choi Collapse).**
4. **Section 4 — General Cross-Pair Mixing (`Theorems R4.1–R4.4`, Real-Subspace Complex-Line Kill `LOCK-1`/`LOCK-2`, Arbitrary-`q₀` Holonomy Lock) & Top-Level `r = 3` Strict B2 Assembly.**
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ### Section 1: Universal Component-Pinching Lemma P & All-`ρM` PPT Return (`Theorem R5`) -/

section ComponentPinchingAndPPT

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Coordinate projector `P_r` onto the `r`-th component `{m : M | comp m = r}` of a partition
`comp : M → ι`. -/
def componentProj {M ι : Type*} [DecidableEq M] [DecidableEq ι]
    (comp : M → ι) (r : ι) : CMatrix M M :=
  Matrix.diagonal fun m => if comp m = r then (1 : ℂ) else 0

/-- The `r`-th pinched diagonal block `P_r ρM P_r`. -/
def componentBlock {M ι : Type*} [Fintype M] [DecidableEq M] [DecidableEq ι]
    (comp : M → ι) (r : ι) (ρM : CMatrix M M) : CMatrix M M :=
  componentProj comp r * ρM * (componentProj comp r)ᴴ

/-- **Universal Component-Pinching CPTP Map** `E_H(ρM) = ∑ r, P_r ρM P_r`. -/
def componentPinch {M ι : Type*} [Fintype M] [DecidableEq M] [Fintype ι] [DecidableEq ι]
    (comp : M → ι) (ρM : CMatrix M M) : CMatrix M M :=
  ∑ r : ι, componentBlock comp r ρM

theorem componentProj_conjTranspose {M ι : Type*} [DecidableEq M] [DecidableEq ι]
    (comp : M → ι) (r : ι) :
    (componentProj comp r)ᴴ = componentProj comp r := by
  ext i j
  simp only [componentProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : j = i
  · subst h; by_cases hc : comp j = r <;> simp [hc]
  · simp [h, Ne.symm h]

theorem componentBlock_apply {M ι : Type*} [Fintype M] [DecidableEq M] [DecidableEq ι]
    (comp : M → ι) (r : ι) (ρM : CMatrix M M) (i j : M) :
    componentBlock comp r ρM i j =
      if comp i = r ∧ comp j = r then ρM i j else 0 := by
  rw [componentBlock, componentProj_conjTranspose, componentProj, Matrix.mul_assoc,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : comp i = r <;> by_cases hj : comp j = r <;> simp [hi, hj]

theorem componentPinch_apply {M ι : Type*} [Fintype M] [DecidableEq M] [Fintype ι] [DecidableEq ι]
    (comp : M → ι) (ρM : CMatrix M M) (i j : M) :
    componentPinch comp ρM i j = if comp i = comp j then ρM i j else 0 := by
  simp only [componentPinch, Matrix.sum_apply, componentBlock_apply]
  by_cases h : comp i = comp j
  · rw [if_pos h, Finset.sum_eq_single (comp i)]
    · simp [h]
    · intro r _ hr; simp [Ne.symm hr]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro r _
    have hnot : ¬ (comp i = r ∧ comp j = r) := fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
    simp [hnot]

/-- Each pinched block `P_r ρM P_r` is PSD whenever `ρM` is PSD. -/
theorem componentBlock_posSemidef {M ι : Type*} [Fintype M] [DecidableEq M] [DecidableEq ι]
    (comp : M → ι) (r : ι) (ρM : CMatrix M M) (hρ : ρM.PosSemidef) :
    (componentBlock comp r ρM).PosSemidef :=
  hρ.mul_mul_conjTranspose_same (componentProj comp r)

/-- **Universal Component-Pinching Lemma P (Part 1 — Unconditional PSD Preservation):**
`E_H(ρM) = ∑ r, P_r ρM P_r` is unconditionally PSD for every PSD `ρM` (unlike naive
orthogonal projection `Π_L(ρM)` which fails PSD on `|0,+⟩⟨0,+|`). -/
theorem componentPinch_posSemidef {M ι : Type*} [Fintype M] [DecidableEq M]
    [Fintype ι] [DecidableEq ι]
    (comp : M → ι) (ρM : CMatrix M M) (hρ : ρM.PosSemidef) :
    (componentPinch comp ρM).PosSemidef :=
  Finset.sum_induction (fun r => componentBlock comp r ρM) Matrix.PosSemidef
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
    (fun r _ => componentBlock_posSemidef comp r ρM hρ)

/-- **Universal Component-Pinching Lemma P (Part 2 — Exact `L⊥` Membership):**
If `H` has no edges crossing between distinct blocks of `comp` (`∀ i j, comp i ≠ comp j → H i j = 0`),
then `ρM - E_H(ρM)` has zero diagonal AND `Tr(H * (ρM - E_H(ρM))) = 0`, hence lies in
`InQuantumShadowKernel ctx.ω.matrix ctx.T`. -/
theorem sub_componentPinch_mem_shadowKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (comp : Qubit × B → ι)
    (hH_block : ∀ i j, comp i ≠ comp j → H i j = 0)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (ρM - componentPinch comp ρM) := by
  rw [hKern]
  refine ⟨fun i => ?_, ?_⟩
  · simp [Matrix.sub_apply, componentPinch_apply]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
      componentPinch_apply]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    by_cases h : comp j = comp i
    · simp [h]
    · rw [hH_block i j (Ne.symm h), zero_mul]

/-- Linearity of `partialTraceRight` under addition and subtraction. -/
theorem partialTraceRight_add {M : Type*} [Fintype M]
    (R₁ R₂ : CMatrix (Whole M) (Whole M)) :
    partialTraceRight (R₁ + R₂) = partialTraceRight R₁ + partialTraceRight R₂ := by
  ext a b; simp [partialTraceRight, Finset.sum_add_distrib]

theorem partialTraceRight_sub {M : Type*} [Fintype M]
    (R₁ R₂ : CMatrix (Whole M) (Whole M)) :
    partialTraceRight (R₁ - R₂) = partialTraceRight R₁ - partialTraceRight R₂ := by
  ext a b; simp [partialTraceRight, Finset.sum_sub_distrib]

theorem partialTraceRight_sum {M ι : Type*} [Fintype M]
    (s : Finset ι) (f : ι → CMatrix (Whole M) (Whole M)) :
    partialTraceRight (∑ r ∈ s, f r) = ∑ r ∈ s, partialTraceRight (f r) := by
  ext a b
  simp only [partialTraceRight, Matrix.sum_apply]
  exact Finset.sum_comm

/-- **Universal Component-Pinching Lemma P (Part 3 — Exact Channel Reduction on Literal `QuantumContext`):**
For EVERY `W ∈ ctx.G` and EVERY mediator matrix `ρM` (including arbitrary cross-sector coherences
and Bell pairs!), `Φ_W(ρM) = Φ_W(E_H(ρM)) = ∑ r, Φ_W(P_r ρM P_r)`. -/
theorem partialTraceRight_eq_componentPinch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (comp : Qubit × B → ι)
    (hH_block : ∀ i j, comp i ≠ comp j → H i j = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) :
    partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ) =
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentPinch comp ρM) * Wᴴ) := by
  have hKer := sub_componentPinch_mem_shadowKernel ctx H hKern comp hH_block ρM
  have hZero := (ctx.hAnn W hW _ hKer).1
  have hKrSub : ctx.ω.matrix ⊗ₖ (ρM - componentPinch comp ρM) =
      ctx.ω.matrix ⊗ₖ ρM - ctx.ω.matrix ⊗ₖ componentPinch comp ρM := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]; ring
  rw [hKrSub, Matrix.mul_sub, Matrix.sub_mul, partialTraceRight_sub] at hZero
  exact sub_eq_zero.mp hZero

theorem partialTraceRight_eq_sum_componentPinch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (comp : Qubit × B → ι)
    (hH_block : ∀ i j, comp i ≠ comp j → H i j = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) :
    partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ) =
      ∑ r : ι, partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock comp r ρM) * Wᴴ) := by
  rw [partialTraceRight_eq_componentPinch ctx H hKern comp hH_block W hW ρM]
  have hKrSum : ctx.ω.matrix ⊗ₖ componentPinch comp ρM =
      ∑ r : ι, ctx.ω.matrix ⊗ₖ componentBlock comp r ρM := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [componentPinch, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hKrSum, Matrix.mul_sum, Finset.sum_mul, partialTraceRight_sum]

/-- Every rank-1 diagonal matrix unit `Matrix.single r r (1 : ℂ)` is PSD. -/
theorem posSemidef_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι) :
    (Matrix.single r r (1 : ℂ) : CMatrix ι ι).PosSemidef := by
  have hEq : Matrix.single r r (1 : ℂ) =
      Matrix.vecMulVec (fun x : ι => if x = r then (1 : ℂ) else 0)
        (star (fun x : ι => if x = r then (1 : ℂ) else 0)) := by
    ext x y
    simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    by_cases hx : x = r
    · subst hx
      by_cases hy : y = x <;> simp [hy, Ne.symm]
    · simp [hx, Ne.symm hx]
  rw [hEq]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- **Corollary R5.1 (All-`ρM` Separability & PPT for Factorized Strict-B2 Unitaries — Codex Bell-Swap Reconciliation):**
Suppose `M = Qubit × B ≃ M₁ × M₂`, `H` has zero cross-`M₁` edges (`∀ i j, (e i).1 ≠ (e j).1 → H i j = 0`),
and `W ∈ ctx.G` factors across `(A, M₁) | (B, M₂)`:
`W ((a1, b1), m1) ((a2, b2), m2) = UA (a1, (e m1).1) (a2, (e m2).1) * UB (b1, (e m1).2) (b2, (e m2).2)`.
Then for **EVERY** PSD mediator state `ρM` (including Bell pairs and arbitrary cross-sector coherences!),
`partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ)` is `IsPSDProductSum`, hence unconditionally PPT! -/
theorem factorized_strictB2_isPSDProductSum {M₁ M₂ : Type*}
    [Fintype M₁] [DecidableEq M₁] [Fintype M₂] [DecidableEq M₂]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (e : Qubit × B ≃ M₁ × M₂)
    (hH_block : ∀ i j, (e i).1 ≠ (e j).1 → H i j = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (UA : CMatrix (Qubit × M₁) (Qubit × M₁))
    (UB : CMatrix (Qubit × M₂) (Qubit × M₂))
    (hW_fact : ∀ (a1 a2 b1 b2 : Qubit) (m1 m2 : Qubit × B),
      W ((a1, b1), m1) ((a2, b2), m2) =
        UA (a1, (e m1).1) (a2, (e m2).1) * UB (b1, (e m1).2) (b2, (e m2).2))
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ)) := by
  rw [partialTraceRight_eq_sum_componentPinch ctx H hKern (fun m => (e m).1) hH_block W hW ρM]
  obtain ⟨n, p, α, β, hp, _, hω⟩ := ctx.hSep
  -- Helper: `IsPSDProductSum` is closed under finite sums
  have hSumPSD : ∀ (s : Finset M₁) (f : M₁ → CMatrix Path Path),
      (∀ i ∈ s, IsPSDProductSum (f i)) → IsPSDProductSum (∑ i ∈ s, f i) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨Fin 0, inferInstance, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
      simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isPSDProductSum_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  apply hSumPSD
  intro r _
  -- For fixed `r : M₁`, define the PSD `M₂`-slice `τ_r m2a m2b := ρM (e.symm (r, m2a)) (e.symm (r, m2b))`.
  let τ : CMatrix M₂ M₂ := fun x y => ρM (e.symm (r, x)) (e.symm (r, y))
  have hτ_psd : τ.PosSemidef := by
    let E : CMatrix (Qubit × B) M₂ := fun m x => if m = e.symm (r, x) then 1 else 0
    have hEq : τ = Eᴴ * ρM * E := by
      ext x y
      simp only [τ, Matrix.mul_apply, Matrix.conjTranspose_apply, E]
      rw [Finset.sum_eq_single (e.symm (r, y))]
      · rw [Finset.sum_eq_single (e.symm (r, x))]
        · simp
        · intro m _ hm; simp [hm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro m _ hm; simp [hm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hEq]
    exact hρM.conjTranspose_mul_mul_same E
  -- Express `partialTraceRight (W * (ω ⊗ block_r) * Wᴴ)` as `∑ k : Fin n, σA_k ⊗ₖ σB_k`!
  let σA : Fin n → CMatrix Qubit Qubit := fun k a1 a2 =>
    (p k : ℂ) * ∑ u : M₁,
      (UA * ((α k).matrix ⊗ₖ Matrix.single r r (1 : ℂ)) * UAᴴ) (a1, u) (a2, u)
  let σB : Fin n → CMatrix Qubit Qubit := fun k b1 b2 =>
    ∑ v : M₂, (UB * ((β k).matrix ⊗ₖ τ) * UBᴴ) (b1, v) (b2, v)
  have hσA_psd : ∀ k : Fin n, (σA k).PosSemidef := by
    intro k
    have hSr : (Matrix.single r r (1 : ℂ) : CMatrix M₁ M₁).PosSemidef := posSemidef_single_one r
    have hBig : (UA * ((α k).matrix ⊗ₖ Matrix.single r r (1 : ℂ)) * UAᴴ).PosSemidef :=
      ((α k).positive.kronecker hSr).mul_mul_conjTranspose_same UA
    have hTr : (partialTraceRight (UA * ((α k).matrix ⊗ₖ Matrix.single r r (1 : ℂ)) * UAᴴ)).PosSemidef :=
      partialTraceRight_positive _ hBig
    have hScale : σA k = (p k) • partialTraceRight (UA * ((α k).matrix ⊗ₖ Matrix.single r r (1 : ℂ)) * UAᴴ) := by
      ext a1 a2
      simp [σA, partialTraceRight, Complex.real_smul]
    rw [hScale]
    exact hTr.smul (hp k)
  have hσB_psd : ∀ k : Fin n, (σB k).PosSemidef := by
    intro k
    have hBig : (UB * ((β k).matrix ⊗ₖ τ) * UBᴴ).PosSemidef :=
      ((β k).positive.kronecker hτ_psd).mul_mul_conjTranspose_same UB
    exact partialTraceRight_positive _ hBig
  -- Under `E : Whole (Qubit × B) ≃ (Qubit × M₁) × (Qubit × M₂)`, `W` IS literally `UA ⊗ₖ UB`!
  let E : Whole (Qubit × B) ≃ (Qubit × M₁) × (Qubit × M₂) :=
    { toFun := fun x => ((x.1.1, (e x.2).1), (x.1.2, (e x.2).2))
      invFun := fun y => ((y.1.1, y.2.1), e.symm (y.1.2, y.2.2))
      left_inv := by rintro ⟨⟨a, b⟩, m⟩; simp
      right_inv := by rintro ⟨⟨a, u⟩, ⟨b, v⟩⟩; simp }
  have hW_sub : W.submatrix E.symm E.symm = UA ⊗ₖ UB := by
    ext ⟨⟨a1, u1⟩, ⟨b1, v1⟩⟩ ⟨⟨a2, u2⟩, ⟨b2, v2⟩⟩
    simp [E, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hW_fact]
  have hIn_sub :
      (ctx.ω.matrix ⊗ₖ componentBlock (fun m => (e m).1) r ρM).submatrix E.symm E.symm =
        ∑ k : Fin n, (p k : ℂ) •
          (((α k).matrix ⊗ₖ Matrix.single r r (1 : ℂ)) ⊗ₖ ((β k).matrix ⊗ₖ τ)) := by
    ext ⟨⟨a1, u1⟩, ⟨b1, v1⟩⟩ ⟨⟨a2, u2⟩, ⟨b2, v2⟩⟩
    simp only [E, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, componentBlock_apply,
      hω, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      Matrix.single_apply, τ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : u1 = r <;> by_cases h2 : u2 = r
    · subst h1; subst h2; simp; ring
    · subst h1; simp [h2, Ne.symm h2]
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1]
  have hConj_sub :
      (W * (ctx.ω.matrix ⊗ₖ componentBlock (fun m => (e m).1) r ρM) * Wᴴ).submatrix E.symm E.symm =
        ∑ k : Fin n, (p k : ℂ) •
          ((UA * ((α k).matrix ⊗ₖ Matrix.single r r (1 : ℂ)) * UAᴴ) ⊗ₖ
           (UB * ((β k).matrix ⊗ₖ τ) * UBᴴ)) := by
    have h1 : (W * (ctx.ω.matrix ⊗ₖ componentBlock (fun m => (e m).1) r ρM) * Wᴴ).submatrix E.symm E.symm =
        (W.submatrix E.symm E.symm) *
          ((ctx.ω.matrix ⊗ₖ componentBlock (fun m => (e m).1) r ρM).submatrix E.symm E.symm) *
          (W.submatrix E.symm E.symm)ᴴ := by
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rw [h1, hW_sub, hIn_sub, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hAdj : (UA ⊗ₖ UB)ᴴ = UAᴴ ⊗ₖ UBᴴ := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    rw [hAdj, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  have hDecomp : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock (fun m => (e m).1) r ρM) * Wᴴ) =
      ∑ k : Fin n, σA k ⊗ₖ σB k := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply, σA, σB]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hPt : ∀ (u : M₁) (v : M₂),
        (W * (ctx.ω.matrix ⊗ₖ componentBlock (fun m => (e m).1) r ρM) * Wᴴ)
          ((a1, b1), e.symm (u, v)) ((a2, b2), e.symm (u, v)) =
        ∑ k : Fin n, (p k : ℂ) *
          (UA * ((α k).matrix ⊗ₖ Matrix.single r r (1 : ℂ)) * UAᴴ) (a1, u) (a2, u) *
          (UB * ((β k).matrix ⊗ₖ τ) * UBᴴ) (b1, v) (b2, v) := by
      intro u v
      have hEval := congrFun (congrFun hConj_sub ((a1, u), (b1, v))) ((a2, u), (b2, v))
      simpa only [E, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, smul_eq_mul, mul_assoc] using hEval
    simp_rw [hPt]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
  rw [hDecomp]
  exact ⟨Fin n, inferInstance, σA, σB, hσA_psd, hσB_psd, rfl⟩

/-- Direct PPT corollary of `factorized_strictB2_isPSDProductSum` (`Corollary R5.1`). -/
theorem factorized_strictB2_ppt {M₁ M₂ : Type*}
    [Fintype M₁] [DecidableEq M₁] [Fintype M₂] [DecidableEq M₂]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (e : Qubit × B ≃ M₁ × M₂)
    (hH_block : ∀ i j, (e i).1 ≠ (e j).1 → H i j = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (UA : CMatrix (Qubit × M₁) (Qubit × M₁))
    (UB : CMatrix (Qubit × M₂) (Qubit × M₂))
    (hW_fact : ∀ (a1 a2 b1 b2 : Qubit) (m1 m2 : Qubit × B),
      W ((a1, b1), m1) ((a2, b2), m2) =
        UA (a1, (e m1).1) (a2, (e m2).1) * UB (b1, (e m1).2) (b2, (e m2).2))
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ))).PosSemidef :=
  isPSDProductSum_ppt (factorized_strictB2_isPSDProductSum ctx H hKern e hH_block W hW UA UB hW_fact ρM hρM)

/-- **Lemma 3B.0 (Universal General X-State Controlled-Unitary Contraction PPT — Arbitrary Finite `M`):**
Let `ω` be ANY Hermitian X-state on `Path = Qubit × Qubit` with non-negative diagonal entries
`p(a, b) := (ω (a, b) (a, b)).re ≥ 0` and anti-diagonal coherences satisfying the PPT / separability
bounds `‖ω (0, 1) (1, 0)‖ ^ 2 ≤ p(0, 0) * p(1, 1)` and `‖ω (0, 0) (1, 1)‖ ^ 2 ≤ p(0, 1) * p(1, 0)`
(e.g., ANY separable X-state, including `ω_X(s₁, s₂) = (1/4)(I + s₁ X⊗X + s₂ Y⊗Y)` with `|s₁ ± s₂| ≤ 1`).
Then for EVERY `(A, B)`-controlled unitary `W = ∑_{a,b} |a,b⟩⟨a,b| ⊗ V_{a,b}` and EVERY mediator
density `ρM : Density M`, `partialTraceRight (W * (ω ⊗ₖ ρM.matrix) * Wᴴ)` is unconditionally PPT! -/
theorem general_xstate_controlled_ppt {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (hωH : ω.IsHermitian)
    (hωX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ω p q = 0)
    (hDiagNonneg : ∀ p : Path, 0 ≤ (ω p p).re)
    (hPPT1 : ‖ω (0, 1) (1, 0)‖ ^ 2 ≤ (ω (0, 0) (0, 0)).re * (ω (1, 1) (1, 1)).re)
    (hPPT2 : ‖ω (0, 0) (1, 1)‖ ^ 2 ≤ (ω (0, 1) (0, 1)).re * (ω (1, 0) (1, 0)).re)
    (V : Qubit → Qubit → CMatrix M M) (hV : ∀ a b, (V a b)ᴴ * V a b = 1)
    (ρM : Density M) :
    let W : CMatrix (Whole M) (Whole M) := fun x y =>
      if x.1 = y.1 then V x.1.1 x.1.2 x.2 y.2 else 0
    (Classification.partialTranspose (partialTraceRight (W * (ω ⊗ₖ ρM.matrix) * Wᴴ))).PosSemidef := by
  intro W
  let R := partialTraceRight (W * (ω ⊗ₖ ρM.matrix) * Wᴴ)
  have hR_eval : ∀ p q : Path,
      R p q = ω p q * Matrix.trace (V p.1 p.2 * ρM.matrix * (V q.1 q.2)ᴴ) := by
    intro p q
    simp only [R, partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag_apply, W]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m2 _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
      · simp only [ite_true, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m1 _ => by ring
      · intro p' _ hp'
        apply Finset.sum_eq_zero; intro m1 _; simp [Ne.symm hp']
      · intro h; exact (h (Finset.mem_univ p)).elim
    · intro q' _ hq'
      apply Finset.sum_eq_zero; intro m2 _; simp [Ne.symm hq']
    · intro h; exact (h (Finset.mem_univ q)).elim
  -- Exact Cauchy-Schwarz trace contraction `‖Tr(U₁ * ρM * U₂ᴴ)‖ ≤ 1`
  have hTrBound : ∀ (U₁ U₂ : CMatrix M M), U₁ᴴ * U₁ = 1 → U₂ᴴ * U₂ = 1 →
      ‖Matrix.trace (U₁ * ρM.matrix * U₂ᴴ)‖ ≤ 1 := by
    intro U₁ U₂ hU1 hU2
    let hρH := ρM.positive.isHermitian
    let Q : CMatrix M M := (hρH.eigenvectorUnitary : CMatrix M M)
    have hspec : ρM.matrix = Q * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Qᴴ := by
      simpa only [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hρH.spectral_theorem
    have hTrEq : Matrix.trace (U₁ * ρM.matrix * U₂ᴴ) =
        ∑ i : M, (hρH.eigenvalues i : ℂ) * ((U₂ * Q)ᴴ * (U₁ * Q)) i i := by
      conv_lhs => rw [hspec]
      have h1 : U₁ * (Q * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) * Qᴴ) * U₂ᴴ =
          (U₁ * Q * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ))) * (U₂ * Q)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      have h2 : (U₂ * Q)ᴴ * (U₁ * Q * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ))) =
          ((U₂ * Q)ᴴ * (U₁ * Q)) * Matrix.diagonal (fun i => (hρH.eigenvalues i : ℂ)) := by
        simp only [Matrix.mul_assoc]
      rw [h2]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hQQ : Qᴴ * Q = 1 := by
      simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hρH.eigenvectorUnitary
    have hEntryLe : ∀ i : M, ‖((U₂ * Q)ᴴ * (U₁ * Q)) i i‖ ≤ 1 := by
      intro i
      let v : M → ℂ := fun m => (U₂ * Q) m i
      let w : M → ℂ := fun m => (U₁ * Q) m i
      have hv : ∑ m : M, ‖v m‖ ^ 2 = 1 := by
        have hU2Q : (U₂ * Q)ᴴ * (U₂ * Q) = 1 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₂ᴴ, hU2,
            Matrix.one_mul, hQQ]
        have h1 := congrArg Complex.re (congrFun (congrFun hU2Q i) i)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Complex.one_re, Complex.re_sum] at h1
        refine (Eq.trans ?_ h1)
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rfl
      have hw : ∑ m : M, ‖w m‖ ^ 2 = 1 := by
        have hU1Q : (U₁ * Q)ᴴ * (U₁ * Q) = 1 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₁ᴴ, hU1,
            Matrix.one_mul, hQQ]
        have h1 := congrArg Complex.re (congrFun (congrFun hU1Q i) i)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Complex.one_re, Complex.re_sum] at h1
        refine (Eq.trans ?_ h1)
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rfl
      calc ‖((U₂ * Q)ᴴ * (U₁ * Q)) i i‖
          = ‖∑ m : M, star (v m) * w m‖ := rfl
        _ ≤ ∑ m : M, ‖star (v m) * w m‖ := norm_sum_le _ _
        _ = ∑ m : M, ‖v m‖ * ‖w m‖ := Finset.sum_congr rfl fun m _ => by rw [norm_mul, norm_star]
        _ ≤ ∑ m : M, (‖v m‖ ^ 2 + ‖w m‖ ^ 2) / 2 :=
            Finset.sum_le_sum fun m _ => by nlinarith [sq_nonneg (‖v m‖ - ‖w m‖)]
        _ = (∑ m : M, ‖v m‖ ^ 2 + ∑ m : M, ‖w m‖ ^ 2) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ = 1 := by rw [hv, hw]; norm_num
    have hSumLam : ∑ i : M, hρH.eigenvalues i = 1 := by
      have hTr := congrArg Complex.re ρM.trace_one
      rw [hρH.trace_eq_sum_eigenvalues] at hTr
      simpa [Complex.re_sum] using hTr
    calc ‖Matrix.trace (U₁ * ρM.matrix * U₂ᴴ)‖
        = ‖∑ i : M, (hρH.eigenvalues i : ℂ) * ((U₂ * Q)ᴴ * (U₁ * Q)) i i‖ := by rw [hTrEq]
      _ ≤ ∑ i : M, ‖(hρH.eigenvalues i : ℂ) * ((U₂ * Q)ᴴ * (U₁ * Q)) i i‖ := norm_sum_le _ _
      _ ≤ ∑ i : M, hρH.eigenvalues i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ρM.positive.eigenvalues_nonneg i)]
          exact mul_le_of_le_one_right (ρM.positive.eigenvalues_nonneg i) (hEntryLe i)
      _ = 1 := hSumLam
  have hDiagR : ∀ p : Path, R p p = ((ω p p).re : ℂ) := by
    intro p
    rw [hR_eval p p]
    have hTr1 : Matrix.trace (V p.1 p.2 * ρM.matrix * (V p.1 p.2)ᴴ) = 1 := by
      rw [Matrix.trace_mul_cycle, hV p.1 p.2, Matrix.one_mul, ρM.trace_one]
    have hReal : ω p p = ((ω p p).re : ℂ) := by
      have hS := congrFun (congrFun hωH.eq p) p
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hS
      have him := congrArg Complex.im hS
      simp only [Complex.conj_im] at him
      apply Complex.ext <;> simp [show (ω p p).im = 0 by linarith]
    rw [hTr1, mul_one]
    exact hReal
  have hZeroR : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → R p q = 0 := by
    intro p q hpq hnot
    rw [hR_eval p q, hωX p q hpq hnot, zero_mul]
  let z1 : ℂ := R (0, 1) (1, 0)
  let z2 : ℂ := R (0, 0) (1, 1)
  have hz1_sq : ‖z1‖ ^ 2 ≤ (ω (0, 0) (0, 0)).re * (ω (1, 1) (1, 1)).re := by
    have h1 : ‖z1‖ ≤ ‖ω (0, 1) (1, 0)‖ := by
      dsimp only [z1]; rw [hR_eval (0, 1) (1, 0), norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hTrBound _ _ (hV 0 1) (hV 1 0))
    have h2 : ‖z1‖ ^ 2 ≤ ‖ω (0, 1) (1, 0)‖ ^ 2 := by nlinarith [norm_nonneg z1]
    exact le_trans h2 hPPT1
  have hz2_sq : ‖z2‖ ^ 2 ≤ (ω (0, 1) (0, 1)).re * (ω (1, 0) (1, 0)).re := by
    have h1 : ‖z2‖ ≤ ‖ω (0, 0) (1, 1)‖ := by
      dsimp only [z2]; rw [hR_eval (0, 0) (1, 1), norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hTrBound _ _ (hV 0 0) (hV 1 1))
    have h2 : ‖z2‖ ^ 2 ≤ ‖ω (0, 0) (1, 1)‖ ^ 2 := by nlinarith [norm_nonneg z2]
    exact le_trans h2 hPPT2
  have hR_herm : R.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext p q
    simp only [Matrix.conjTranspose_apply, hR_eval, star_mul']
    have hωEq : star (ω q p) = ω p q := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hωH.eq p) q
    have hTrH : star (Matrix.trace (V q.1 q.2 * ρM.matrix * (V p.1 p.2)ᴴ)) =
        Matrix.trace (V p.1 p.2 * ρM.matrix * (V q.1 q.2)ᴴ) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, ρM.positive.isHermitian.eq, Matrix.mul_assoc]
    rw [hωEq, hTrH, mul_comm]
  let PT := Classification.partialTranspose R
  have hPTH : PT.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [PT, Classification.partialTranspose, Matrix.conjTranspose_apply]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hR_herm.eq (a1, b2)) (a2, b1)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hPTH, fun x => ?_⟩
  let d00 := (ω (0, 0) (0, 0)).re
  let d01 := (ω (0, 1) (0, 1)).re
  let d10 := (ω (1, 0) (1, 0)).re
  let d11 := (ω (1, 1) (1, 1)).re
  have hQuad : star x ⬝ᵥ PT.mulVec x =
      (((d00 * ‖x (0, 0)‖ ^ 2 + d11 * ‖x (1, 1)‖ ^ 2 + 2 * (star (x (0, 0)) * z1 * x (1, 1)).re) +
       (d01 * ‖x (0, 1)‖ ^ 2 + d10 * ‖x (1, 0)‖ ^ 2 + 2 * (star (x (0, 1)) * z2 * x (1, 0)).re) : ℝ) : ℂ) := by
    have hPT_conj : PT (1, 1) (0, 0) = star z1 ∧ PT (1, 0) (0, 1) = star z2 := by
      constructor
      · simpa [PT, Classification.partialTranspose, z1, Matrix.conjTranspose_apply] using
          (congrFun (congrFun hR_herm.eq (1, 0)) (0, 1)).symm
      · simpa [PT, Classification.partialTranspose, z2, Matrix.conjTranspose_apply] using
          (congrFun (congrFun hR_herm.eq (1, 1)) (0, 0)).symm
    have hZ : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → PT p q = 0 := by
      intro ⟨a1, b1⟩ ⟨a2, b2⟩ hpq hnot
      apply hZeroR (a1, b2) (a2, b1)
      · intro h; simp only [Prod.mk.injEq] at h
        by_cases ha : a1 = a2
        · subst ha; exact hpq (Prod.ext rfl h.2.symm)
        · exact ha h.1
      · intro h; exact hnot ⟨h.1, Ne.symm h.2⟩
    have hStarSelf : ∀ w : ℂ, star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      intro w; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hAddConj : ∀ w : ℂ, w + star w = ((2 * w.re : ℝ) : ℂ) := by
      intro w; apply Complex.ext
      · simp; ring
      · simp
    have hPT00 : PT (0, 0) (0, 0) = (d00 : ℂ) := hDiagR (0, 0)
    have hPT01 : PT (0, 1) (0, 1) = (d01 : ℂ) := hDiagR (0, 1)
    have hPT10 : PT (1, 0) (1, 0) = (d10 : ℂ) := hDiagR (1, 0)
    have hPT11 : PT (1, 1) (1, 1) = (d11 : ℂ) := hDiagR (1, 1)
    have hPT0011 : PT (0, 0) (1, 1) = z1 := rfl
    have hPT0110 : PT (0, 1) (1, 0) = z2 := rfl
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      hPT00, hPT01, hPT10, hPT11, hPT0011, hPT0110, hPT_conj.1, hPT_conj.2]
    rw [hZ (0, 0) (0, 1) (by decide) (by decide), hZ (0, 0) (1, 0) (by decide) (by decide),
      hZ (0, 1) (0, 0) (by decide) (by decide), hZ (0, 1) (1, 1) (by decide) (by decide),
      hZ (1, 0) (0, 0) (by decide) (by decide), hZ (1, 0) (1, 1) (by decide) (by decide),
      hZ (1, 1) (0, 1) (by decide) (by decide), hZ (1, 1) (1, 0) (by decide) (by decide)]
    have hc1 : star (x (1, 1)) * (star z1 * x (0, 0)) = star (star (x (0, 0)) * z1 * x (1, 1)) := by
      simp only [star_mul', star_star]; ring
    have hc2 : star (x (1, 0)) * (star z2 * x (0, 1)) = star (star (x (0, 1)) * z2 * x (1, 0)) := by
      simp only [star_mul', star_star]; ring
    have hReg :
        star (x (0, 0)) * ((d00 : ℂ) * x (0, 0) + 0 * x (0, 1) + (0 * x (1, 0) + z1 * x (1, 1))) +
        star (x (0, 1)) * (0 * x (0, 0) + (d01 : ℂ) * x (0, 1) + (z2 * x (1, 0) + 0 * x (1, 1))) +
        (star (x (1, 0)) * (0 * x (0, 0) + star z2 * x (0, 1) + ((d10 : ℂ) * x (1, 0) + 0 * x (1, 1))) +
         star (x (1, 1)) * (star z1 * x (0, 0) + 0 * x (0, 1) + (0 * x (1, 0) + (d11 : ℂ) * x (1, 1)))) =
        (d00 : ℂ) * (star (x (0, 0)) * x (0, 0)) + (d11 : ℂ) * (star (x (1, 1)) * x (1, 1)) +
          (star (x (0, 0)) * z1 * x (1, 1) + star (star (x (0, 0)) * z1 * x (1, 1))) +
        ((d01 : ℂ) * (star (x (0, 1)) * x (0, 1)) + (d10 : ℂ) * (star (x (1, 0)) * x (1, 0)) +
          (star (x (0, 1)) * z2 * x (1, 0) + star (star (x (0, 1)) * z2 * x (1, 0)))) := by
      rw [← hc1, ← hc2]; ring
    rw [hReg, hStarSelf, hStarSelf, hStarSelf, hStarSelf, hAddConj, hAddConj]
    push_cast; ring
  rw [hQuad, Complex.nonneg_iff]
  refine ⟨?_, (Complex.ofReal_im _).symm⟩
  rw [Complex.ofReal_re]
  -- Each 2×2 block `a u^2 + b v^2 + 2 Re(conj(x) z y) ≥ 0` because `a, b ≥ 0` and `|z|^2 ≤ a b`!
  have hBlock : ∀ (a b : ℝ) (u v z : ℂ), 0 ≤ a → 0 ≤ b → ‖z‖ ^ 2 ≤ a * b →
      0 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 + 2 * (star u * z * v).re := by
    intro a b u v z ha hb hz
    have hre : -(‖u‖ * ‖z‖ * ‖v‖) ≤ (star u * z * v).re := by
      have h1 : |(star u * z * v).re| ≤ ‖star u * z * v‖ := Complex.abs_re_le_norm _
      rw [norm_mul, norm_mul, norm_star] at h1
      exact neg_le_of_abs_le h1
    have hAM : ‖z‖ * ‖u‖ * ‖v‖ ≤ Real.sqrt a * ‖u‖ * (Real.sqrt b * ‖v‖) := by
      have hsq : ‖z‖ ≤ Real.sqrt a * Real.sqrt b := by
        rw [← Real.sqrt_mul ha]
        exact Real.le_sqrt_of_sq_le hz
      have hmul := mul_le_mul_of_nonneg_right hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      linarith
    have hSq : 0 ≤ (Real.sqrt a * ‖u‖ - Real.sqrt b * ‖v‖) ^ 2 := sq_nonneg _
    have haSq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have hbSq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    nlinarith
  have hB1 := hBlock d00 d11 (x (0, 0)) (x (1, 1)) z1 (hDiagNonneg (0, 0)) (hDiagNonneg (1, 1)) hz1_sq
  have hB2 := hBlock d01 d10 (x (0, 1)) (x (1, 0)) z2 (hDiagNonneg (0, 1)) (hDiagNonneg (1, 0)) hz2_sq
  linarith

/-- **Corollary R5.2 (Part A — Odd-`A` Parity of `Control 15`):**
If `W ∈ ctx.G` swaps `A` into a `comp`-sector (`∀ a1 a2 b1 b2 m1 m2, W ((a1, b1), m1) ((a2, b2), m2) ≠ 0 → π (comp m2) = a1`
for a map `π : ι → Qubit`) and `H` is block-diagonal across `comp`, then AFTER Component-Pinching
Lemma P, `W * (ctx.ω.matrix ⊗ₖ E_H(ρM)) * Wᴴ` is strictly `IsClassicalOnA` (`Z_A`-diagonal!),
so `partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ)` is `IsPSDProductSum` (hence PPT) for
**EVERY** PSD `ρM`! -/
theorem control15_oddA_isPSDProductSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (comp : Qubit × B → ι)
    (hH_block : ∀ i j, comp i ≠ comp j → H i j = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (π : ι → Qubit)
    (hSwapA : ∀ (a1 a2 b1 b2 : Qubit) (m1 m2 : Qubit × B),
      a1 ≠ π (comp m2) → W ((a1, b1), m1) ((a2, b2), m2) = 0)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ)) := by
  rw [partialTraceRight_eq_componentPinch ctx H hKern comp hH_block W hW ρM]
  apply isPSDProductSum_partialTraceRight_of_isClassicalOnA
  refine ⟨(ctx.ω.positive.kronecker (componentPinch_posSemidef comp ρM hρM)).mul_mul_conjTranspose_same W, ?_⟩
  intro a1 a2 b1 b2 m1 m2 ha12
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    componentPinch_apply]
  apply Finset.sum_eq_zero; intro x _
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero; intro y _
  by_cases h1 : a1 = π (comp y.2)
  · by_cases h2 : a2 = π (comp x.2)
    · have hne : comp y.2 ≠ comp x.2 := fun heq => ha12 (by rw [h1, h2, heq])
      simp [hne]
    · rw [hSwapA a2 x.1.1 b2 x.1.2 m2 x.2 h2, star_zero, mul_zero]
  · rw [hSwapA a1 y.1.1 b1 y.1.2 m1 y.2 h1, zero_mul, zero_mul]

/-- Any PSD two-qubit matrix `R` that is `Z_A`-diagonal (`∀ a1 ≠ a2, R (a1, b1) (a2, b2) = 0`)
decomposes as `|0⟩⟨0|_A ⊗ σ₀ + |1⟩⟨1|_A ⊗ σ₁`, hence is `IsPSDProductSum` (and PPT). -/
theorem isPSDProductSum_of_posSemidef_diagA (R : CMatrix Path Path) (hR_psd : R.PosSemidef)
    (hR_diagA : ∀ (a1 a2 b1 b2 : Qubit), a1 ≠ a2 → R (a1, b1) (a2, b2) = 0) :
    IsPSDProductSum R := by
  let P : Qubit → CMatrix Qubit Qubit := fun a => Matrix.single a a (1 : ℂ)
  let σ : Qubit → CMatrix Qubit Qubit := fun a b1 b2 => R (a, b1) (a, b2)
  have hP_psd : ∀ a : Qubit, (P a).PosSemidef := fun a => posSemidef_single_one a
  have hσ_psd : ∀ a : Qubit, (σ a).PosSemidef := by
    intro a
    let E : CMatrix Path Qubit := fun p b => if p = (a, b) then 1 else 0
    have hSub : σ a = Eᴴ * R * E := by
      ext b1 b2
      simp only [σ, Matrix.mul_apply, Matrix.conjTranspose_apply, E]
      rw [Finset.sum_eq_single (a, b2)]
      · rw [Finset.sum_eq_single (a, b1)]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hSub]; exact hR_psd.conjTranspose_mul_mul_same E
  have hDecomp : R = P 0 ⊗ₖ σ 0 + P 1 ⊗ₖ σ 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, P, σ, Matrix.single_apply]
    by_cases ha : a1 = a2
    · subst ha; fin_cases a1 <;> simp
    · have h0 : ¬ ((0 : Qubit) = a1 ∧ (0 : Qubit) = a2) := fun h => ha (h.1.symm.trans h.2)
      have h1 : ¬ ((1 : Qubit) = a1 ∧ (1 : Qubit) = a2) := fun h => ha (h.1.symm.trans h.2)
      simp only [h0, h1, ite_false, zero_mul, add_zero]
      exact hR_diagA a1 a2 b1 b2 ha
  rw [hDecomp]
  exact isPSDProductSum_add (isPSDProductSum_single (hP_psd 0) (hσ_psd 0))
    (isPSDProductSum_single (hP_psd 1) (hσ_psd 1))

/-- **Corollary R5.2 (Part B — Even-`A`, Odd-`B` Parity of `Control 15` on X-State `ω`):**
If `ω` has zero `A`-marginal coherence (`∀ a1 a2 b, a1 ≠ a2 → ω (a1, b) (a2, b) = 0`, satisfied by
every X-state!), and `W` preserves `A` up to `πA : Qubit ≃ Qubit` while mapping input `B` into
output mediator readout `readB : M → Qubit` (i.e. `W ((a1, b1), m1) ((a2, b2), m2) = 0` unless
`a1 = πA a2` and `readB m1 = b2`), then for **EVERY** PSD `ρM` (even BEFORE pinching!),
`partialTraceRight (W * (ω ⊗ₖ ρM) * Wᴴ)` is `Z_A`-diagonal (`IsPSDProductSum`), hence PPT! -/
theorem control15_evenA_oddB_isPSDProductSum {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (hω : ω.PosSemidef)
    (hω_no_A_coh : ∀ (a1 a2 b : Qubit), a1 ≠ a2 → ω (a1, b) (a2, b) = 0)
    (W : CMatrix (Whole M) (Whole M))
    (πA : Qubit ≃ Qubit) (readB : M → Qubit)
    (hPresA_swapB : ∀ (a1 a2 b1 b2 : Qubit) (m1 m2 : M),
      (a1 ≠ πA a2 ∨ readB m1 ≠ b2) → W ((a1, b1), m1) ((a2, b2), m2) = 0)
    (ρM : CMatrix M M) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (W * (ω ⊗ₖ ρM) * Wᴴ)) := by
  apply isPSDProductSum_of_posSemidef_diagA
  · exact partialTraceRight_positive _ ((hω.kronecker hρM).mul_mul_conjTranspose_same W)
  · intro a1 a2 b1 b2 ha12
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply]
    apply Finset.sum_eq_zero; intro m _
    apply Finset.sum_eq_zero; intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_eq_zero; intro y _
    by_cases h1 : a1 = πA y.1.1 ∧ readB m = y.1.2
    · by_cases h2 : a2 = πA x.1.1 ∧ readB m = x.1.2
      · have hyx_a : y.1.1 ≠ x.1.1 := fun h => ha12 (by rw [h1.1, h2.1, h])
        have hyx_b : y.1.2 = x.1.2 := h1.2.symm.trans h2.2
        have hω0 : ω y.1 x.1 = 0 := by
          have hy : y.1 = (y.1.1, x.1.2) := Prod.ext rfl hyx_b
          have hx : x.1 = (x.1.1, x.1.2) := rfl
          rw [hy, hx]
          exact hω_no_A_coh y.1.1 x.1.1 x.1.2 hyx_a
        rw [hω0, zero_mul, mul_zero, zero_mul]
      · have hnot : a2 ≠ πA x.1.1 ∨ readB m ≠ x.1.2 := by tauto
        rw [hPresA_swapB a2 x.1.1 b2 x.1.2 m x.2 hnot, star_zero, mul_zero]
    · have hnot : a1 ≠ πA y.1.1 ∨ readB m ≠ y.1.2 := by tauto
      rw [hPresA_swapB a1 y.1.1 b1 y.1.2 m y.2 hnot, zero_mul, zero_mul]

/-- **Zero-Slack Return Bridge to `not_gie_of_posSemidef_add_margin`:**
Any exact PPT proof `(Classification.partialTranspose nativeOutput.marginalRight.matrix).PosSemidef`
immediately contradicts `GIE+` at the native `11/1000` margin via `E = 0`. -/
theorem not_gie_of_ppt_return (m : Model)
    (hPPT : (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine not_gie_of_posSemidef_add_margin m 0 Matrix.PosSemidef.zero ?_ ?_
  · simpa only [add_zero] using hPPT
  · simp; norm_num

end ComponentPinchingAndPPT

/-! ### Section 2: Tilted `r = 3` Strict B2 (`Theorem 4A`, Arbitrary Finite `d`, Zero KAK) -/

section TiltedR3ArbitraryDim

/-- Euclidean inner product on `ℝ³ = Fin 3 → ℝ`. -/
def vec3Dot (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard right-handed cross product on `ℝ³ = Fin 3 → ℝ`. -/
def vec3Cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Predicate for a right-handed orthonormal basis `(v₁, v₂, v₃)` of `ℝ³`. -/
def IsOrientedONB (v₁ v₂ v₃ : Fin 3 → ℝ) : Prop :=
  vec3Dot v₁ v₁ = 1 ∧ vec3Dot v₂ v₂ = 1 ∧ vec3Dot v₃ v₃ = 1 ∧
  vec3Dot v₁ v₂ = 0 ∧ vec3Dot v₁ v₃ = 0 ∧ vec3Dot v₂ v₃ = 0 ∧
  v₃ = vec3Cross v₁ v₂

lemma vec3Dot_comm (u v : Fin 3 → ℝ) : vec3Dot u v = vec3Dot v u := by
  simp only [vec3Dot]; ring

lemma vec3Dot_self_nonneg (u : Fin 3 → ℝ) : 0 ≤ vec3Dot u u := by
  simp only [vec3Dot]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

lemma vec3Dot_self_eq_zero (u : Fin 3 → ℝ) : vec3Dot u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext k
    simp only [vec3Dot] at h
    fin_cases k
    · change u 0 = 0; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    · change u 1 = 0; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    · change u 2 = 0; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  · intro h; subst h; simp [vec3Dot]

lemma vec3Dot_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    vec3Dot (c • u) v = c * vec3Dot u v := by
  simp only [vec3Dot, Pi.smul_apply, smul_eq_mul]; ring

lemma vec3Dot_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    vec3Dot u (c • v) = c * vec3Dot u v := by
  simp only [vec3Dot, Pi.smul_apply, smul_eq_mul]; ring

lemma vec3Dot_add_left (u v w : Fin 3 → ℝ) :
    vec3Dot (u + v) w = vec3Dot u w + vec3Dot v w := by
  simp only [vec3Dot, Pi.add_apply]; ring

lemma vec3Dot_add_right (u v w : Fin 3 → ℝ) :
    vec3Dot u (v + w) = vec3Dot u v + vec3Dot u w := by
  simp only [vec3Dot, Pi.add_apply]; ring

lemma vec3Dot_cross_left (u v : Fin 3 → ℝ) : vec3Dot u (vec3Cross u v) = 0 := by
  simp only [vec3Dot, vec3Cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma vec3Dot_cross_right (u v : Fin 3 → ℝ) : vec3Dot v (vec3Cross u v) = 0 := by
  simp only [vec3Dot, vec3Cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma vec3Dot_cross_self (u v : Fin 3 → ℝ) :
    vec3Dot (vec3Cross u v) (vec3Cross u v) =
      vec3Dot u u * vec3Dot v v - vec3Dot u v ^ 2 := by
  simp only [vec3Dot, vec3Cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma isOrientedONB_cycle {v₁ v₂ v₃ : Fin 3 → ℝ} (h : IsOrientedONB v₁ v₂ v₃) :
    IsOrientedONB v₂ v₃ v₁ := by
  obtain ⟨h11, h22, h33, h12, h13, h23, hcr⟩ := h
  refine ⟨h22, h33, h11, h23, by rwa [vec3Dot_comm], by rwa [vec3Dot_comm], ?_⟩
  funext k
  have hc0 : v₃ 0 = v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1 := by rw [hcr]; rfl
  have hc1 : v₃ 1 = v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2 := by rw [hcr]; rfl
  have hc2 : v₃ 2 = v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 := by rw [hcr]; rfl
  simp only [vec3Dot] at h11 h22 h12
  fin_cases k
  · change v₁ 0 = v₂ 1 * v₃ 2 - v₂ 2 * v₃ 1; rw [hc1, hc2]; linear_combination -v₁ 0 * h22 + v₂ 0 * h12
  · change v₁ 1 = v₂ 2 * v₃ 0 - v₂ 0 * v₃ 2; rw [hc0, hc2]; linear_combination -v₁ 1 * h22 + v₂ 1 * h12
  · change v₁ 2 = v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0; rw [hc0, hc1]; linear_combination -v₁ 2 * h22 + v₂ 2 * h12

lemma isOrientedONB_decomp {v₁ v₂ v₃ : Fin 3 → ℝ} (h : IsOrientedONB v₁ v₂ v₃)
    (v : Fin 3 → ℝ) :
    v = vec3Dot v v₁ • v₁ + vec3Dot v v₂ • v₂ + vec3Dot v v₃ • v₃ := by
  obtain ⟨h11, h22, h33, h12, h13, h23, hcr⟩ := h
  -- Gram matrix of `(v₁, v₂, v₃)` is `I₃`, hence `∑ r, v_r i * v_r j = δ_{ij}`!
  have hM :
      Matrix.of (fun r c : Fin 3 => ![v₁, v₂, v₃] r c) *
      (Matrix.of (fun r c : Fin 3 => ![v₁, v₂, v₃] r c))ᵀ = 1 := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three]
    fin_cases r <;> fin_cases c <;>
      simpa [vec3Dot, vec3Dot_comm, mul_comm] using
        (by first | exact h11 | exact h22 | exact h33 | exact h12 | exact h13 | exact h23)
  have hM' := mul_eq_one_comm.mp hM
  funext k
  have hk := congrFun (congrFun hM' k)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec3Dot]
  have h0 : v₁ 0 * v₁ k + v₂ 0 * v₂ k + v₃ 0 * v₃ k = if k = 0 then 1 else 0 := by
    have := hk 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    simpa [mul_comm, eq_comm] using this
  have h1 : v₁ 1 * v₁ k + v₂ 1 * v₂ k + v₃ 1 * v₃ k = if k = 1 then 1 else 0 := by
    have := hk 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    simpa [mul_comm, eq_comm] using this
  have h2 : v₁ 2 * v₁ k + v₂ 2 * v₂ k + v₃ 2 * v₃ k = if k = 2 then 1 else 0 := by
    have := hk 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    simpa [mul_comm, eq_comm] using this
  have hEq : (v 0 * v₁ 0 + v 1 * v₁ 1 + v 2 * v₁ 2) * v₁ k +
      (v 0 * v₂ 0 + v 1 * v₂ 1 + v 2 * v₂ 2) * v₂ k +
      (v 0 * v₃ 0 + v 1 * v₃ 1 + v 2 * v₃ 2) * v₃ k =
      v 0 * (v₁ 0 * v₁ k + v₂ 0 * v₂ k + v₃ 0 * v₃ k) +
      v 1 * (v₁ 1 * v₁ k + v₂ 1 * v₂ k + v₃ 1 * v₃ k) +
      v 2 * (v₁ 2 * v₁ k + v₂ 2 * v₂ k + v₃ 2 * v₃ k) := by ring
  rw [hEq, h0, h1, h2]
  fin_cases k <;> simp

lemma exists_oriented_onb_of_unit (v₁ : Fin 3 → ℝ) (h1 : vec3Dot v₁ v₁ = 1) :
    ∃ v₂ v₃ : Fin 3 → ℝ, IsOrientedONB v₁ v₂ v₃ := by
  have hPick : ∃ e : Fin 3 → ℝ, 0 < vec3Dot (vec3Cross v₁ e) (vec3Cross v₁ e) := by
    let e0 : Fin 3 → ℝ := ![1, 0, 0]
    let e1 : Fin 3 → ℝ := ![0, 1, 0]
    by_cases h0 : 0 < vec3Dot (vec3Cross v₁ e0) (vec3Cross v₁ e0)
    · exact ⟨e0, h0⟩
    · refine ⟨e1, ?_⟩
      simp only [vec3Dot, vec3Cross, e0, e1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h0 h1 ⊢
      nlinarith [sq_nonneg (v₁ 0), sq_nonneg (v₁ 1), sq_nonneg (v₁ 2)]
  obtain ⟨e, he⟩ := hPick
  let w := vec3Cross v₁ e
  have hw_pos : 0 < vec3Dot w w := he
  let s := Real.sqrt (vec3Dot w w)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hw_pos
  let v₂ : Fin 3 → ℝ := s⁻¹ • w
  let v₃ : Fin 3 → ℝ := vec3Cross v₁ v₂
  have h22 : vec3Dot v₂ v₂ = 1 := by
    rw [vec3Dot_smul_left, vec3Dot_smul_right, ← mul_assoc, ← mul_inv,
      show s * s = vec3Dot w w from Real.mul_self_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
  have h12 : vec3Dot v₁ v₂ = 0 := by
    rw [vec3Dot_smul_right, vec3Dot_cross_left, mul_zero]
  have h33 : vec3Dot v₃ v₃ = 1 := by
    rw [vec3Dot_cross_self, h1, h22, h12]; norm_num
  exact ⟨v₂, v₃, h1, h22, h33, h12, vec3Dot_cross_left v₁ v₂, vec3Dot_cross_right v₁ v₂, rfl⟩

lemma exists_unit_orth_two (a b : Fin 3 → ℝ) :
    ∃ v : Fin 3 → ℝ, vec3Dot v v = 1 ∧ vec3Dot a v = 0 ∧ vec3Dot b v = 0 := by
  let c := vec3Cross a b
  by_cases hc : 0 < vec3Dot c c
  · let s := Real.sqrt (vec3Dot c c)
    refine ⟨s⁻¹ • c, ?_, ?_, ?_⟩
    · rw [vec3Dot_smul_left, vec3Dot_smul_right, ← mul_assoc, ← mul_inv,
        show s * s = vec3Dot c c from Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
    · rw [vec3Dot_smul_right, vec3Dot_cross_left, mul_zero]
    · rw [vec3Dot_smul_right, vec3Dot_cross_right, mul_zero]
  · have hc0 : vec3Dot c c = 0 := le_antisymm (not_lt.mp hc) (vec3Dot_self_nonneg c)
    have hcr0 : vec3Cross a b = 0 := (vec3Dot_self_eq_zero c).mp hc0
    by_cases ha : vec3Dot a a = 0
    · have ha0 : a = 0 := (vec3Dot_self_eq_zero a).mp ha
      by_cases hb : vec3Dot b b = 0
      · have hb0 : b = 0 := (vec3Dot_self_eq_zero b).mp hb
        refine ⟨![1, 0, 0], ?_, ?_, ?_⟩ <;> simp [ha0, hb0, vec3Dot]
      · have hb_pos : 0 < vec3Dot b b := lt_of_le_of_ne (vec3Dot_self_nonneg b) (Ne.symm hb)
        let u := (Real.sqrt (vec3Dot b b))⁻¹ • b
        have hu : vec3Dot u u = 1 := by
          rw [vec3Dot_smul_left, vec3Dot_smul_right, ← mul_assoc, ← mul_inv,
            Real.mul_self_sqrt hb_pos.le, inv_mul_cancel₀ hb_pos.ne']
        obtain ⟨v₂, _, hONB⟩ := exists_oriented_onb_of_unit u hu
        refine ⟨v₂, hONB.2.1, by simp [ha0, vec3Dot], ?_⟩
        have hbu : vec3Dot u v₂ = 0 := hONB.2.2.2.1
        rw [vec3Dot_smul_left] at hbu
        exact (mul_eq_zero.mp hbu).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hb_pos).ne')
    · have ha_pos : 0 < vec3Dot a a := lt_of_le_of_ne (vec3Dot_self_nonneg a) (Ne.symm ha)
      let u := (Real.sqrt (vec3Dot a a))⁻¹ • a
      have hu : vec3Dot u u = 1 := by
        rw [vec3Dot_smul_left, vec3Dot_smul_right, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt ha_pos.le, inv_mul_cancel₀ ha_pos.ne']
      obtain ⟨v₂, _, hONB⟩ := exists_oriented_onb_of_unit u hu
      have hav : vec3Dot a v₂ = 0 := by
        have h1 := hONB.2.2.2.1
        rw [vec3Dot_smul_left] at h1
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr ha_pos).ne')
      -- Since `a × b = 0` and `a ≠ 0`, `b = ((a·b)/(a·a)) • a`, hence `b · v₂ = 0`!
      have hbv : vec3Dot b v₂ = 0 := by
        have h0 := congrFun hcr0 0
        have h1 := congrFun hcr0 1
        have h2 := congrFun hcr0 2
        simp only [vec3Cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Pi.zero_apply] at h0 h1 h2
        have hSc : vec3Dot a a * vec3Dot b v₂ = vec3Dot a b * vec3Dot a v₂ := by
          simp only [vec3Dot]
          linear_combination -(a 2 * v₂ 1 - a 1 * v₂ 2) * h0 -
            (a 0 * v₂ 2 - a 2 * v₂ 0) * h1 - (a 1 * v₂ 0 - a 0 * v₂ 1) * h2
        rw [hav, mul_zero] at hSc
        exact (mul_eq_zero.mp hSc).resolve_left ha_pos.ne'
      exact ⟨v₂, hONB.2.1, hav, hbv⟩

lemma lin_eq_vec3Dot (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (v : Fin 3 → ℝ) :
    f v = vec3Dot ![f ![1, 0, 0], f ![0, 1, 0], f ![0, 0, 1]] v := by
  have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
    funext k; fin_cases k <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, vec3Dot, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

lemma sum_ite_eq_const_left {M : Type*} [Fintype M] [DecidableEq M] (a : M) (c : ℂ) :
    (∑ x : M, if x = a then c else 0) = c := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact (h (Finset.mem_univ a)).elim

lemma sum_ite_eq_const_right {M : Type*} [Fintype M] [DecidableEq M] (a : M) (c : ℂ) :
    (∑ x : M, if a = x then c else 0) = c := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx; simp [Ne.symm hx]
  · intro h; exact (h (Finset.mem_univ a)).elim

/-- Exact entrywise formula for `(diag D₁ + b₁ H) * (diag D₂ + b₂ H)ᴴ` with off-diagonal Hermitian `H`. -/
theorem inLC_mul_conjTranspose_apply {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH_herm : H.IsHermitian) (hH_diag : ∀ i, H i i = 0)
    (D₁ D₂ : M → ℂ) (b₁ b₂ : ℂ) (j k : M) :
    ((Matrix.diagonal D₁ + b₁ • H) * (Matrix.diagonal D₂ + b₂ • H)ᴴ) j k =
      (if j = k then D₁ j * star (D₂ k) else (D₁ j * star b₂ + b₁ * star (D₂ k)) * H j k) +
      (b₁ * star b₂) * (H * H) j k := by
  have hH_sym : ∀ r c : M, star (H c r) = H r c := fun r c => by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH_herm.eq r) c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, star_add, star_mul',
    apply_ite star, star_zero]
  by_cases hjk : j = k
  · subst hjk
    have hT : ∀ m : M,
        ((if j = m then D₁ j else 0) + b₁ * H j m) *
          ((if j = m then star (D₂ j) else 0) + star b₂ * star (H j m)) =
        (if j = m then D₁ j * star (D₂ j) else 0) + b₁ * star b₂ * (H j m * H m j) := by
      intro m; rw [hH_sym m j]
      by_cases hjm : j = m
      · subst hjm; simp [hH_diag j]
      · simp [hjm]; ring
    rw [Finset.sum_congr rfl fun m _ => hT m, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_ite_eq_const_right]
    simp
  · have hT : ∀ m : M,
        ((if j = m then D₁ j else 0) + b₁ * H j m) *
          ((if k = m then star (D₂ k) else 0) + star b₂ * star (H k m)) =
        (if j = m then D₁ j * star b₂ * H j k else 0) +
        (if k = m then b₁ * star (D₂ k) * H j k else 0) +
        b₁ * star b₂ * (H j m * H m k) := by
      intro m; rw [hH_sym m k]
      by_cases hjm : j = m
      · subst hjm; simp [Ne.symm hjk, hH_diag j]; ring
      · by_cases hkm : k = m
        · subst hkm; simp [hjm, hH_diag k]; ring
        · simp [hjm, hkm]; ring
    rw [Finset.sum_congr rfl fun m _ => hT m, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_ite_eq_const_right, sum_ite_eq_const_right]
    simp only [hjk, ite_false]
    ring

/-- Exact entrywise formula for `(diag D₁ + b₁ H)ᴴ * (diag D₂ + b₂ H)` with off-diagonal Hermitian `H`. -/
theorem inLC_conjTranspose_mul_apply {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH_herm : H.IsHermitian) (hH_diag : ∀ i, H i i = 0)
    (D₁ D₂ : M → ℂ) (b₁ b₂ : ℂ) (j k : M) :
    ((Matrix.diagonal D₁ + b₁ • H)ᴴ * (Matrix.diagonal D₂ + b₂ • H)) j k =
      (if j = k then star (D₁ j) * D₂ k else (star (D₁ j) * b₂ + star b₁ * D₂ k) * H j k) +
      (star b₁ * b₂) * (H * H) j k := by
  have hH_sym : ∀ r c : M, star (H c r) = H r c := fun r c => by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH_herm.eq r) c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, star_add, star_mul',
    apply_ite star, star_zero]
  by_cases hjk : j = k
  · subst hjk
    have hT : ∀ m : M,
        ((if m = j then star (D₁ m) else 0) + star b₁ * star (H m j)) *
          ((if m = j then D₂ m else 0) + b₂ * H m j) =
        (if m = j then star (D₁ j) * D₂ j else 0) + star b₁ * b₂ * (H j m * H m j) := by
      intro m; rw [hH_sym j m]
      by_cases hmj : m = j
      · subst hmj; simp [hH_diag m]
      · simp [hmj]; ring
    rw [Finset.sum_congr rfl fun m _ => hT m, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_ite_eq_const_left]
    simp
  · have hT : ∀ m : M,
        ((if m = j then star (D₁ m) else 0) + star b₁ * star (H m j)) *
          ((if m = k then D₂ m else 0) + b₂ * H m k) =
        (if m = j then star (D₁ j) * b₂ * H j k else 0) +
        (if m = k then star b₁ * D₂ k * H j k else 0) +
        star b₁ * b₂ * (H j m * H m k) := by
      intro m; rw [hH_sym j m]
      by_cases hmj : m = j
      · subst hmj; simp [hjk, hH_diag m]; ring
      · by_cases hmk : m = k
        · subst hmk; simp [hmj, hH_diag m]; ring
        · simp [hmj, hmk]; ring
    rw [Finset.sum_congr rfl fun m _ => hT m, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_ite_eq_const_left, sum_ite_eq_const_left]
    simp only [hjk, ite_false]
    ring

/-- Every `B = diag(D) + b • H ∈ L_ℂ` with off-diagonal Hermitian `H` satisfies the exact
**Row-Norm Isometry `(ISO)`**: `(Bᴴ * B) i i = (B * Bᴴ) i i` for every `i : M`. -/
theorem rowNorm_isometry_of_inLC {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH_herm : H.IsHermitian) (hH_diag : ∀ i, H i i = 0)
    (D : M → ℂ) (b : ℂ) (i : M) :
    let B : CMatrix M M := Matrix.diagonal D + b • H
    (Bᴴ * B) i i = (B * Bᴴ) i i := by
  intro B
  dsimp only [B]
  rw [inLC_conjTranspose_mul_apply H hH_herm hH_diag, inLC_mul_conjTranspose_apply H hH_herm hH_diag]
  simp only [ite_true]
  ring

/-- Exact `r = 3` one-site Pauli involution family in the `N_A = diag(1, lam)` basis:
covers BOTH **Tilted `r = 3`** (`lam ^ 2 ≠ 1`, Theorem 4A) AND **Equatorial `r = 3`**
(`lam = -1`, Theorems R1, R2.1–R2.3b, R3.1–R3.3) across arbitrary finite `M` and arbitrary
complex Hermitian off-diagonal `H`. -/
structure R3BlockFamily (M : Type*) [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (lam : ℝ) where
  hH_herm : H.IsHermitian
  hH_diag : ∀ i, H i i = 0
  A : (Fin 3 → ℝ) →ₗ[ℝ] CMatrix M M
  B : (Fin 3 → ℝ) →ₗ[ℝ] CMatrix M M
  E : (Fin 3 → ℝ) →ₗ[ℝ] CMatrix M M
  A_herm : ∀ v, (A v).IsHermitian
  E_herm : ∀ v, (E v).IsHermitian
  DK : (Fin 3 → ℝ) →ₗ[ℝ] (M → ℝ)
  cK : (Fin 3 → ℝ) →ₗ[ℝ] ℝ
  DB : (Fin 3 → ℝ) →ₗ[ℝ] (M → ℂ)
  b : (Fin 3 → ℝ) →ₗ[ℝ] ℂ
  hK : ∀ v, E v - (lam : ℂ) • A v = Matrix.diagonal (fun i => (DK v i : ℂ)) + (cK v : ℂ) • H
  hB : ∀ v, B v = Matrix.diagonal (DB v) + b v • H
  hSq00 : ∀ v, A v * A v + B v * (B v)ᴴ = ((vec3Dot v v : ℝ) : ℂ) • (1 : CMatrix M M)
  hSq11 : ∀ v, (B v)ᴴ * B v + E v * E v = ((vec3Dot v v : ℝ) : ℂ) • (1 : CMatrix M M)
  hSq01 : ∀ v, A v * B v + B v * E v = 0
  hProd00 : ∀ v₁ v₂ v₃, IsOrientedONB v₁ v₂ v₃ →
    A v₁ * A v₂ + B v₁ * (B v₂)ᴴ = Complex.I • A v₃
  hProd11 : ∀ v₁ v₂ v₃, IsOrientedONB v₁ v₂ v₃ →
    (B v₁)ᴴ * B v₂ + E v₁ * E v₂ = Complex.I • E v₃
  hProd01 : ∀ v₁ v₂ v₃, IsOrientedONB v₁ v₂ v₃ →
    A v₁ * B v₂ + B v₁ * E v₂ = Complex.I • B v₃
  hAnti00 : ∀ v₁ v₂ v₃, IsOrientedONB v₁ v₂ v₃ →
    A v₁ * A v₂ + A v₂ * A v₁ + B v₁ * (B v₂)ᴴ + B v₂ * (B v₁)ᴴ = 0
  hAnti01 : ∀ v₁ v₂ v₃, IsOrientedONB v₁ v₂ v₃ →
    A v₁ * B v₂ + B v₁ * E v₂ + A v₂ * B v₁ + B v₂ * E v₁ = 0

/-- Universal column-norm isometry `(ISO)` for any `R3BlockFamily`:
`∑ j, normSq (A v j i) = ∑ j, normSq (E v j i)` for all `v` and all `i`. -/
theorem R3BlockFamily.colNorm_A_eq_E {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} {lam : ℝ} (F : R3BlockFamily M H lam) (v : Fin 3 → ℝ) (i : M) :
    ∑ j : M, Complex.normSq (F.A v j i) = ∑ j : M, Complex.normSq (F.E v j i) := by
  have hIso : ((F.B v)ᴴ * F.B v) i i = (F.B v * (F.B v)ᴴ) i i := by
    rw [F.hB v]
    exact rowNorm_isometry_of_inLC H F.hH_herm F.hH_diag (F.DB v) (F.b v) i
  have h00 := congrFun (congrFun (F.hSq00 v) i) i
  have h11 := congrFun (congrFun (F.hSq11 v) i) i
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00 h11
  have hAE : (F.A v * F.A v) i i = (F.E v * F.E v) i i := by
    rw [hIso] at h11
    linear_combination h00 - h11
  have hNorm : ∀ (X : CMatrix M M), X.IsHermitian →
      ((X * X) i i).re = ∑ j : M, Complex.normSq (X j i) := by
    intro X hX
    simp only [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hSym : X i j = star (X j i) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hX.eq i) j).symm
    rw [hSym, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [← hNorm (F.A v) (F.A_herm v), ← hNorm (F.E v) (F.E_herm v), hAE]

/-- **Theorem 4A (Step 2 — Universal Diagonal Sign-Flip):**
For ANY tilted `r = 3` family (`lam ^ 2 ≠ 1`), `E v i i = -A v i i` for ALL `v : Fin 3 → ℝ`
and ALL `i : M`. -/
theorem R3BlockFamily.tilted_diag_antisym {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} {lam : ℝ} (F : R3BlockFamily M H lam) (hlam : lam ^ 2 ≠ 1)
    (v : Fin 3 → ℝ) (i : M) :
    F.E v i i = -F.A v i i := by
  let DKi : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => F.DK u i
      map_add' := fun u w => by simp [map_add]
      map_smul' := fun c u => by simp [map_smul] }
  let a : Fin 3 → ℝ := ![F.cK ![1, 0, 0], F.cK ![0, 1, 0], F.cK ![0, 0, 1]]
  let b : Fin 3 → ℝ := ![DKi ![1, 0, 0], DKi ![0, 1, 0], DKi ![0, 0, 1]]
  obtain ⟨v₁, hv1_unit, hv1_a, hv1_b⟩ := exists_unit_orth_two a b
  have hcK1 : F.cK v₁ = 0 := by rw [lin_eq_vec3Dot F.cK v₁]; exact hv1_a
  have hDK1 : F.DK v₁ i = 0 := by
    have : DKi v₁ = 0 := by rw [lin_eq_vec3Dot DKi v₁]; exact hv1_b
    exact this
  -- On `v₁`, column `i` of `K(v₁)` vanishes, so `E v₁ j i = lam * A v₁ j i` for all `j`!
  have hE1_col : ∀ j : M, F.E v₁ j i = (lam : ℂ) * F.A v₁ j i := by
    intro j
    have hK := congrFun (congrFun (F.hK v₁) j) i
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      hcK1, Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul] at hK
    have hDiag0 : (if j = i then (F.DK v₁ j : ℂ) else 0) = 0 := by
      by_cases hji : j = i
      · subst hji; simp [hDK1]
      · simp [hji]
    rw [hDiag0] at hK
    exact sub_eq_zero.mp hK
  have hA1_zero : ∀ j : M, F.A v₁ j i = 0 := by
    have hIso := F.colNorm_A_eq_E v₁ i
    have hE_norm : ∑ j : M, Complex.normSq (F.E v₁ j i) =
        lam ^ 2 * ∑ j : M, Complex.normSq (F.A v₁ j i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hE1_col j, map_mul, Complex.normSq_ofReal]; ring
    rw [hE_norm] at hIso
    have hSum0 : ∑ j : M, Complex.normSq (F.A v₁ j i) = 0 := by
      have hFact : (1 - lam ^ 2) * ∑ j : M, Complex.normSq (F.A v₁ j i) = 0 := by linarith
      exact (mul_eq_zero.mp hFact).resolve_left (sub_ne_zero.mpr (Ne.symm hlam))
    intro j
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp hSum0 j (Finset.mem_univ j))
  have hE1_zero : ∀ j : M, F.E v₁ j i = 0 := fun j => by rw [hE1_col j, hA1_zero j, mul_zero]
  obtain ⟨v₂, v₃, hONB⟩ := exists_oriented_onb_of_unit v₁ hv1_unit
  -- Helper: for any `w, u` with `IsOrientedONB w v₁ u`, `E u i i = -A u i i`!
  have hOrthAnti : ∀ (w u : Fin 3 → ℝ), IsOrientedONB w v₁ u → F.E u i i = -F.A u i i := by
    intro w u hO
    have hP00 := congrFun (congrFun (F.hProd00 w v₁ u hO) i) i
    have hP11 := congrFun (congrFun (F.hProd11 w v₁ u hO) i) i
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hP00 hP11
    have hAw0 : ∑ j : M, F.A w i j * F.A v₁ j i = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hA1_zero j, mul_zero]
    have hEw0 : ∑ j : M, F.E w i j * F.E v₁ j i = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hE1_zero j, mul_zero]
    rw [hAw0, zero_add] at hP00
    rw [hEw0, add_zero] at hP11
    -- Compute `(B w * (B v₁)ᴴ) i i` and `((B w)ᴴ * B v₁) i i` explicitly: they are complex conjugates!
    have hConj : ((F.B w)ᴴ * F.B v₁) i i = star ((F.B w * (F.B v₁)ᴴ) i i) := by
      have hH2_real : star ((H * H) i i) = (H * H) i i := by
        have hH2H : (H * H).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, F.hH_herm.eq]
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH2H.eq i) i
      rw [F.hB w, F.hB v₁, inLC_conjTranspose_mul_apply H F.hH_herm F.hH_diag,
        inLC_mul_conjTranspose_apply H F.hH_herm F.hH_diag]
      simp only [ite_true, star_add, star_mul', star_star, hH2_real]
    have hE_eq : Complex.I * F.E u i i = star (Complex.I * F.A u i i) := by
      have hB1 : (F.B w * (F.B v₁)ᴴ) i i = Complex.I * F.A u i i := by
        simpa only [Matrix.mul_apply] using hP00
      have hB2 : ((F.B w)ᴴ * F.B v₁) i i = Complex.I * F.E u i i := by
        simpa only [Matrix.mul_apply] using hP11
      rw [← hB2, hConj, hB1]
    have hA_real : star (F.A u i i) = F.A u i i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (F.A_herm u).eq i) i
    rw [star_mul', hA_real, Complex.star_def, Complex.conj_I] at hE_eq
    have hI : Complex.I * (F.E u i i + F.A u i i) = 0 := by linear_combination hE_eq
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero)
  -- Apply `hOrthAnti` to `(v₃, v₁, v₂)` and `(-v₂, v₁, v₃)`!
  have hO2 : IsOrientedONB v₃ v₁ v₂ := isOrientedONB_cycle (isOrientedONB_cycle hONB)
  have hO3 : IsOrientedONB (-v₂) v₁ v₃ := by
    obtain ⟨h11, h22, h33, h12, h13, h23, hcr⟩ := hONB
    refine ⟨?_, h11, h33, ?_, ?_, h13, ?_⟩
    · simp only [vec3Dot, Pi.neg_apply] at h22 ⊢; linarith
    · simp only [vec3Dot, Pi.neg_apply] at h12 ⊢; linarith
    · simp only [vec3Dot, Pi.neg_apply] at h23 ⊢; linarith
    · funext k; rw [hcr]; fin_cases k <;>
        simp [vec3Cross, Pi.neg_apply] <;> ring
  have hAnti1 : F.E v₁ i i = -F.A v₁ i i := by rw [hE1_zero i, hA1_zero i, neg_zero]
  have hAnti2 : F.E v₂ i i = -F.A v₂ i i := hOrthAnti v₃ v₂ hO2
  have hAnti3 : F.E v₃ i i = -F.A v₃ i i := hOrthAnti (-v₂) v₃ hO3
  rw [isOrientedONB_decomp hONB v]
  simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    hAnti1, hAnti2, hAnti3]
  ring

/-- **Theorem 4A (Step 3 — Exact Diagonality on `ker cK`):**
For ANY tilted `r = 3` family (`lam ^ 2 ≠ 1`) and ANY `v` with `cK v = 0`, both `A v` and `E v`
are strictly diagonal (`A v j i = 0` and `E v j i = 0` for all `j ≠ i`). -/
theorem R3BlockFamily.tilted_diag_on_ker_cK {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} {lam : ℝ} (F : R3BlockFamily M H lam) (hlam : lam ^ 2 ≠ 1)
    (v : Fin 3 → ℝ) (hv : F.cK v = 0) (j i : M) (hji : j ≠ i) :
    F.A v j i = 0 ∧ F.E v j i = 0 := by
  have hOff : ∀ k : M, k ≠ i → F.E v k i = (lam : ℂ) * F.A v k i := by
    intro k hki
    have hK := congrFun (congrFun (F.hK v) k) i
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      hv, Complex.ofReal_zero, zero_mul, add_zero, hki, ite_false, smul_eq_mul] at hK
    exact sub_eq_zero.mp hK
  have hIso := F.colNorm_A_eq_E v i
  have hSplitA : ∑ k : M, Complex.normSq (F.A v k i) =
      Complex.normSq (F.A v i i) + ∑ k ∈ Finset.univ.erase i, Complex.normSq (F.A v k i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hSplitE : ∑ k : M, Complex.normSq (F.E v k i) =
      Complex.normSq (F.E v i i) + ∑ k ∈ Finset.univ.erase i, Complex.normSq (F.E v k i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hDiagEq : Complex.normSq (F.E v i i) = Complex.normSq (F.A v i i) := by
    rw [F.tilted_diag_antisym hlam v i, Complex.normSq_neg]
  have hOffNorm : ∑ k ∈ Finset.univ.erase i, Complex.normSq (F.E v k i) =
      lam ^ 2 * ∑ k ∈ Finset.univ.erase i, Complex.normSq (F.A v k i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hOff k (Finset.ne_of_mem_erase hk), map_mul, Complex.normSq_ofReal]; ring
  rw [hSplitA, hSplitE, hDiagEq, hOffNorm] at hIso
  have hSum0 : ∑ k ∈ Finset.univ.erase i, Complex.normSq (F.A v k i) = 0 := by
    have hFact : (1 - lam ^ 2) * ∑ k ∈ Finset.univ.erase i, Complex.normSq (F.A v k i) = 0 := by
      linarith
    exact (mul_eq_zero.mp hFact).resolve_left (sub_ne_zero.mpr (Ne.symm hlam))
  have hAj : F.A v j i = 0 := Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp hSum0 j
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
  exact ⟨hAj, by rw [hOff j hji, hAj, mul_zero]⟩

/-- Helper: given any linear `cK : ℝ³ → ℝ` and `b : ℝ³ → ℂ`, there exists an oriented ONB
`(v₁, v₂, v₃)` of `ℝ³` with `cK v₁ = 0`, `cK v₂ = 0`, and `(b v₁ * star (b v₂)).re = 0`. -/
lemma exists_ker_cK_onb_orth_b (cK : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (b : (Fin 3 → ℝ) →ₗ[ℝ] ℂ) :
    ∃ v₁ v₂ v₃ : Fin 3 → ℝ,
      IsOrientedONB v₁ v₂ v₃ ∧ cK v₁ = 0 ∧ cK v₂ = 0 ∧ (b v₁ * star (b v₂)).re = 0 := by
  -- Step 1: get an oriented ONB `(u₁, u₂, u₃)` with `cK u₁ = 0` and `cK u₂ = 0`!
  have hBase : ∃ u₁ u₂ u₃ : Fin 3 → ℝ, IsOrientedONB u₁ u₂ u₃ ∧ cK u₁ = 0 ∧ cK u₂ = 0 := by
    let a : Fin 3 → ℝ := ![cK ![1, 0, 0], cK ![0, 1, 0], cK ![0, 0, 1]]
    by_cases ha : vec3Dot a a = 0
    · have ha0 : a = 0 := (vec3Dot_self_eq_zero a).mp ha
      refine ⟨![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ?_, ?_, ?_⟩
      · refine ⟨by simp [vec3Dot], by simp [vec3Dot], by simp [vec3Dot],
          by simp [vec3Dot], by simp [vec3Dot], by simp [vec3Dot], ?_⟩
        funext k; fin_cases k <;> simp [vec3Cross]
      · rw [lin_eq_vec3Dot cK]
        change vec3Dot a ![1, 0, 0] = 0
        rw [ha0]; simp [vec3Dot]
      · rw [lin_eq_vec3Dot cK]
        change vec3Dot a ![0, 1, 0] = 0
        rw [ha0]; simp [vec3Dot]
    · have ha_pos : 0 < vec3Dot a a := lt_of_le_of_ne (vec3Dot_self_nonneg a) (Ne.symm ha)
      let u₃ := (Real.sqrt (vec3Dot a a))⁻¹ • a
      have hu3 : vec3Dot u₃ u₃ = 1 := by
        rw [vec3Dot_smul_left, vec3Dot_smul_right, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt ha_pos.le, inv_mul_cancel₀ ha_pos.ne']
      obtain ⟨u₁, u₂, hO3⟩ := exists_oriented_onb_of_unit u₃ hu3
      have hO : IsOrientedONB u₁ u₂ u₃ := isOrientedONB_cycle hO3
      have hc1 : cK u₁ = 0 := by
        rw [lin_eq_vec3Dot cK]
        have h1 := hO3.2.2.2.1
        rw [vec3Dot_smul_left] at h1
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr ha_pos).ne')
      have hc2 : cK u₂ = 0 := by
        rw [lin_eq_vec3Dot cK]
        have h2 := hO3.2.2.2.2.1
        rw [vec3Dot_smul_left] at h2
        exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr ha_pos).ne')
      exact ⟨u₁, u₂, u₃, hO, hc1, hc2⟩
  obtain ⟨u₁, u₂, u₃, hO, hc1, hc2⟩ := hBase
  -- Step 2: rotate `(u₁, u₂)` by `θ ∈ [0, π/2]` via IVT on `φ(θ) = Re(b(v₁ θ) * star (b(v₂ θ)))`!
  let v₁ : ℝ → Fin 3 → ℝ := fun θ => Real.cos θ • u₁ + Real.sin θ • u₂
  let v₂ : ℝ → Fin 3 → ℝ := fun θ => (-Real.sin θ) • u₁ + Real.cos θ • u₂
  let φ : ℝ → ℝ := fun θ => (b (v₁ θ) * star (b (v₂ θ))).re
  have hφ_eq : ∀ θ : ℝ, φ θ =
      ((Complex.normSq (b u₂) - Complex.normSq (b u₁)) * Real.sin θ * Real.cos θ) +
      (b u₁ * star (b u₂)).re * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
    intro θ
    dsimp only [φ, v₁, v₂]
    simp only [map_add, map_smul, Complex.real_smul, star_add, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have hNS1 : (b u₁ * (starRingEnd ℂ) (b u₁)).re = Complex.normSq (b u₁) := by
      rw [Complex.mul_conj, Complex.ofReal_re]
    have hNS2 : (b u₂ * (starRingEnd ℂ) (b u₂)).re = Complex.normSq (b u₂) := by
      rw [Complex.mul_conj, Complex.ofReal_re]
    have hSym : (b u₂ * (starRingEnd ℂ) (b u₁)).re = (b u₁ * (starRingEnd ℂ) (b u₂)).re := by
      have hS : (starRingEnd ℂ) (b u₁ * (starRingEnd ℂ) (b u₂)) = b u₂ * (starRingEnd ℂ) (b u₁) := by
        simp [mul_comm]
      rw [← hS, Complex.conj_re]
    have hExpand :
        ((Real.cos θ : ℂ) * b u₁ + (Real.sin θ : ℂ) * b u₂) *
          (((-Real.sin θ : ℝ) : ℂ) * (starRingEnd ℂ) (b u₁) + (Real.cos θ : ℂ) * (starRingEnd ℂ) (b u₂)) =
        ((-Real.sin θ * Real.cos θ : ℝ) : ℂ) * (b u₁ * (starRingEnd ℂ) (b u₁)) +
        ((Real.sin θ * Real.cos θ : ℝ) : ℂ) * (b u₂ * (starRingEnd ℂ) (b u₂)) +
        ((Real.cos θ ^ 2 : ℝ) : ℂ) * (b u₁ * (starRingEnd ℂ) (b u₂)) +
        ((-(Real.sin θ ^ 2) : ℝ) : ℂ) * (b u₂ * (starRingEnd ℂ) (b u₁)) := by
      push_cast; ring
    rw [hExpand]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hNS1, hNS2, hSym]
    ring
  have hCont : Continuous φ := by
    have hfun : φ = fun θ =>
        ((Complex.normSq (b u₂) - Complex.normSq (b u₁)) * Real.sin θ * Real.cos θ) +
        (b u₁ * star (b u₂)).re * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := funext hφ_eq
    rw [hfun]; fun_prop
  have hφ0 : φ 0 = (b u₁ * star (b u₂)).re := by rw [hφ_eq]; simp
  have hφpi : φ (Real.pi / 2) = -(b u₁ * star (b u₂)).re := by rw [hφ_eq]; simp
  have hZero : ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), φ θ = 0 := by
    have hle : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    by_cases hpos : 0 ≤ φ 0
    · exact intermediate_value_Icc' hle hCont.continuousOn ⟨by linarith, hpos⟩
    · exact intermediate_value_Icc hle hCont.continuousOn ⟨le_of_not_ge hpos, by linarith⟩
  obtain ⟨θ, _, hθ⟩ := hZero
  obtain ⟨h11, h22, h33, h12, h13, h23, hcr⟩ := hO
  have hRotONB : IsOrientedONB (v₁ θ) (v₂ θ) u₃ := by
    refine ⟨?_, ?_, h33, ?_, ?_, ?_, ?_⟩
    · simp only [v₁, vec3Dot_add_left, vec3Dot_add_right, vec3Dot_smul_left, vec3Dot_smul_right,
        h11, h22, h12, vec3Dot_comm u₂ u₁]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    · simp only [v₂, vec3Dot_add_left, vec3Dot_add_right, vec3Dot_smul_left, vec3Dot_smul_right,
        h11, h22, h12, vec3Dot_comm u₂ u₁]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    · simp only [v₁, v₂, vec3Dot_add_left, vec3Dot_add_right, vec3Dot_smul_left, vec3Dot_smul_right,
        h11, h22, h12, vec3Dot_comm u₂ u₁]
      ring
    · simp only [v₁, vec3Dot_add_left, vec3Dot_smul_left, h13, h23]; ring
    · simp only [v₂, vec3Dot_add_left, vec3Dot_smul_left, h13, h23]; ring
    · funext k; rw [hcr]; fin_cases k
      · change u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1 =
          (Real.cos θ * u₁ 1 + Real.sin θ * u₂ 1) * (-Real.sin θ * u₁ 2 + Real.cos θ * u₂ 2) -
          (Real.cos θ * u₁ 2 + Real.sin θ * u₂ 2) * (-Real.sin θ * u₁ 1 + Real.cos θ * u₂ 1)
        linear_combination -(u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) * Real.sin_sq_add_cos_sq θ
      · change u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2 =
          (Real.cos θ * u₁ 2 + Real.sin θ * u₂ 2) * (-Real.sin θ * u₁ 0 + Real.cos θ * u₂ 0) -
          (Real.cos θ * u₁ 0 + Real.sin θ * u₂ 0) * (-Real.sin θ * u₁ 2 + Real.cos θ * u₂ 2)
        linear_combination -(u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2) * Real.sin_sq_add_cos_sq θ
      · change u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 =
          (Real.cos θ * u₁ 0 + Real.sin θ * u₂ 0) * (-Real.sin θ * u₁ 1 + Real.cos θ * u₂ 1) -
          (Real.cos θ * u₁ 1 + Real.sin θ * u₂ 1) * (-Real.sin θ * u₁ 0 + Real.cos θ * u₂ 0)
        linear_combination -(u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * Real.sin_sq_add_cos_sq θ
  refine ⟨v₁ θ, v₂ θ, u₃, hRotONB, ?_, ?_, hθ⟩
  · simp [v₁, hc1, hc2]
  · simp [v₂, hc1, hc2]

/-- **Theorem 4A (Complete Universal Arbitrary-Finite-`d` Tilted `r = 3` Strict B2 Non-Choi Vanishing — Zero KAK!):**
For ANY finite mediator type `M`, ANY off-diagonal Hermitian `H`, and ANY tilted `r = 3` family
with `lam ^ 2 ≠ 1` (i.e., `Tr(N_A) ≠ 0`), **every** `A v` and `E v` lies strictly inside
`L = D_M ⊕ ℝ H` (`M_g ≡ 0` identically): specifically, for ALL `v : Fin 3 → ℝ` and ALL `j ≠ k`,
`A v j k = -(cK v / (1 + lam)) * H j k` and `E v j k = (cK v / (1 + lam)) * H j k`! -/
theorem R3BlockFamily.theorem_4A_tilted_nonchoi_vanishes {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} {lam : ℝ} (F : R3BlockFamily M H lam) (hlam : lam ^ 2 ≠ 1) :
    ∀ (v : Fin 3 → ℝ) (j k : M), j ≠ k →
      F.A v j k = -((F.cK v / (1 + lam) : ℝ) : ℂ) * H j k ∧
      F.E v j k = ((F.cK v / (1 + lam) : ℝ) : ℂ) * H j k := by
  have h1p : (1 : ℝ) + lam ≠ 0 := fun h => hlam (by nlinarith)
  have h1m : (1 : ℝ) - lam ≠ 0 := fun h => hlam (by nlinarith)
  obtain ⟨v₁, v₂, v₃, hONB, hc1, hc2, hb_orth⟩ := exists_ker_cK_onb_orth_b F.cK F.b
  -- First prove the formula on `v₁, v₂, v₃`, then conclude for all `v` by linearity!
  have hv1_res : ∀ j k : M, j ≠ k → F.A v₁ j k = 0 ∧ F.E v₁ j k = 0 :=
    fun j k hjk => F.tilted_diag_on_ker_cK hlam v₁ hc1 j k hjk
  have hv2_res : ∀ j k : M, j ≠ k → F.A v₂ j k = 0 ∧ F.E v₂ j k = 0 :=
    fun j k hjk => F.tilted_diag_on_ker_cK hlam v₂ hc2 j k hjk
  have hv3_res : ∀ j k : M, j ≠ k →
      F.A v₃ j k = -((F.cK v₃ / (1 + lam) : ℝ) : ℂ) * H j k ∧
      F.E v₃ j k = ((F.cK v₃ / (1 + lam) : ℝ) : ℂ) * H j k := by
    intro j k hjk
    have hP00 := congrFun (congrFun (F.hProd00 v₁ v₂ v₃ hONB) j) k
    have hP11 := congrFun (congrFun (F.hProd11 v₁ v₂ v₃ hONB) j) k
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hP00 hP11
    have hAA0 : ∑ m : M, F.A v₁ j m * F.A v₂ m k = 0 := Finset.sum_eq_zero fun m _ => by
      by_cases hjm : j = m
      · subst hjm; rw [(hv2_res j k hjk).1, mul_zero]
      · rw [(hv1_res j m hjm).1, zero_mul]
    have hEE0 : ∑ m : M, F.E v₁ j m * F.E v₂ m k = 0 := Finset.sum_eq_zero fun m _ => by
      by_cases hjm : j = m
      · subst hjm; rw [(hv2_res j k hjk).2, mul_zero]
      · rw [(hv1_res j m hjm).2, zero_mul]
    rw [hAA0, zero_add] at hP00
    rw [hEE0, add_zero] at hP11
    -- Expand `(B v₁ * (B v₂)ᴴ) j k` and `((B v₁)ᴴ * B v₂) j k` explicitly for `j ≠ k`!
    let u : ℂ := F.DB v₁ j * star (F.b v₂) + F.b v₁ * star (F.DB v₂ k)
    let p : ℂ := F.b v₁ * star (F.b v₂)
    have hp_pureIm : star p = -p := by
      have hp_re : p.re = 0 := hb_orth
      apply Complex.ext
      · simp only [Complex.star_def, Complex.conj_re, Complex.neg_re, hp_re, neg_zero]
      · simp
    have hB00 : (F.B v₁ * (F.B v₂)ᴴ) j k = u * H j k + p * (H * H) j k := by
      rw [F.hB v₁, F.hB v₂, inLC_mul_conjTranspose_apply H F.hH_herm F.hH_diag]
      simp only [hjk, ite_false, u, p]
    have hB11 : ((F.B v₁)ᴴ * F.B v₂) j k = star u * H j k - p * (H * H) j k := by
      rw [F.hB v₁, F.hB v₂, inLC_conjTranspose_mul_apply H F.hH_herm F.hH_diag]
      simp only [hjk, ite_false]
      have hsp : star (F.b v₁) * F.b v₂ = -p := by
        have h1 : star p = star (F.b v₁) * F.b v₂ := by simp [p, star_mul']
        rw [← h1, hp_pureIm]
      rw [hsp]
      simp only [u, star_add, star_mul', star_star]
      ring
    have hIA : Complex.I * F.A v₃ j k = u * H j k + p * (H * H) j k := by
      rw [← hB00]; simpa only [Matrix.mul_apply] using hP00.symm
    have hIE : Complex.I * F.E v₃ j k = star u * H j k - p * (H * H) j k := by
      rw [← hB11]; simpa only [Matrix.mul_apply] using hP11.symm
    have hK3 : F.E v₃ j k - (lam : ℂ) * F.A v₃ j k = (F.cK v₃ : ℂ) * H j k := by
      have hK := congrFun (congrFun (F.hK v₃) j) k
      simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
        hjk, ite_false, zero_add, smul_eq_mul] using hK
    by_cases hH0 : H j k = 0
    · -- Case `H j k = 0`: `E = -A` and `E - lam A = 0` forces `A = E = 0`!
      rw [hH0, mul_zero, zero_add] at hIA
      rw [hH0, mul_zero, zero_sub] at hIE
      rw [hH0, mul_zero] at hK3
      have hSum0 : Complex.I * (F.A v₃ j k + F.E v₃ j k) = 0 := by linear_combination hIA + hIE
      have hEA : F.E v₃ j k = -F.A v₃ j k :=
        eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hSum0).resolve_left Complex.I_ne_zero)
      rw [hEA] at hK3
      have hA0 : F.A v₃ j k = 0 := by
        have hF : -((1 + lam : ℝ) : ℂ) * F.A v₃ j k = 0 := by
          push_cast; linear_combination hK3
        exact (mul_eq_zero.mp hF).resolve_left (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr h1p))
      rw [hA0, neg_zero] at hEA
      exact ⟨by simp [hA0, hH0], by simp [hEA, hH0]⟩
    · -- Case `H j k ≠ 0`: show `p * ((H * H) j k / H j k)` is purely imaginary!
      let η : ℂ := (H * H) j k / H j k
      have hH2_eq : (H * H) j k = η * H j k := (div_mul_cancel₀ _ hH0).symm
      have hpη_im : (p * η).re = 0 := by
        by_cases hp0 : p = 0
        · simp [hp0]
        · have hb1_ne : F.b v₁ ≠ 0 := fun h => hp0 (by simp [p, h])
          -- Since `A v₁, E v₁` are diagonal, `(B v₁ * B v₁ᴴ) j k = 0` and `(B v₁ᴴ * B v₁) j k = 0`!
          have hSq00_jk : (F.B v₁ * (F.B v₁)ᴴ) j k = 0 := by
            have h0 := congrFun (congrFun (F.hSq00 v₁) j) k
            simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
              hjk, ite_false, smul_zero] at h0
            have hA2 : ∑ m : M, F.A v₁ j m * F.A v₁ m k = 0 := Finset.sum_eq_zero fun m _ => by
              by_cases hjm : j = m
              · subst hjm; rw [(hv1_res j k hjk).1, mul_zero]
              · rw [(hv1_res j m hjm).1, zero_mul]
            rw [hA2, zero_add] at h0
            simpa only [Matrix.mul_apply] using h0
          have hSq11_jk : ((F.B v₁)ᴴ * F.B v₁) j k = 0 := by
            have h0 := congrFun (congrFun (F.hSq11 v₁) j) k
            simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
              hjk, ite_false, smul_zero] at h0
            have hE2 : ∑ m : M, F.E v₁ j m * F.E v₁ m k = 0 := Finset.sum_eq_zero fun m _ => by
              by_cases hjm : j = m
              · subst hjm; rw [(hv1_res j k hjk).2, mul_zero]
              · rw [(hv1_res j m hjm).2, zero_mul]
            rw [hE2, add_zero] at h0
            simpa only [Matrix.mul_apply] using h0
          -- Expand both for `B v₁ = diag(DB v₁) + b₁ H`:
          let v_jk : ℂ := F.DB v₁ j * star (F.b v₁) + F.b v₁ * star (F.DB v₁ k)
          have hE00 : (F.B v₁ * (F.B v₁)ᴴ) j k = (v_jk + (F.b v₁ * star (F.b v₁)) * η) * H j k := by
            rw [F.hB v₁, inLC_mul_conjTranspose_apply H F.hH_herm F.hH_diag]
            simp only [hjk, ite_false, hH2_eq, v_jk]; ring
          have hE11 : ((F.B v₁)ᴴ * F.B v₁) j k = (star v_jk + (F.b v₁ * star (F.b v₁)) * η) * H j k := by
            rw [F.hB v₁, inLC_conjTranspose_mul_apply H F.hH_herm F.hH_diag]
            simp only [hjk, ite_false, hH2_eq, v_jk, star_add, star_mul', star_star]; ring
          rw [hE00] at hSq00_jk
          rw [hE11] at hSq11_jk
          have h1 : v_jk + (F.b v₁ * star (F.b v₁)) * η = 0 :=
            (mul_eq_zero.mp hSq00_jk).resolve_right hH0
          have h2 : star v_jk + (F.b v₁ * star (F.b v₁)) * η = 0 :=
            (mul_eq_zero.mp hSq11_jk).resolve_right hH0
          have hv_real : v_jk.im = 0 := by
            have hDiff : v_jk - star v_jk = 0 := by linear_combination h1 - h2
            have hIm := congrArg Complex.im hDiff
            simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at hIm
            linarith
          have hb1_sq : F.b v₁ * star (F.b v₁) = (Complex.normSq (F.b v₁) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          rw [hb1_sq] at h1
          have hη_im : η.im = 0 := by
            have hIm := congrArg Complex.im h1
            simp only [Complex.add_im, hv_real, zero_add, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at hIm
            exact (mul_eq_zero.mp hIm).resolve_left (Complex.normSq_pos.mpr hb1_ne).ne'
          have hp_re : p.re = 0 := hb_orth
          simp only [Complex.mul_re, hp_re, hη_im, mul_zero, sub_zero, zero_mul]
      -- Now divide `i * (E v₃ j k - lam * A v₃ j k) = i * cK v₃ * H j k` by `H j k ≠ 0`!
      have hDiv : (star u - (lam : ℂ) * u) - ((1 + lam : ℝ) : ℂ) * (p * η) =
          Complex.I * (F.cK v₃ : ℂ) := by
        have hM : ((star u - (lam : ℂ) * u) - ((1 + lam : ℝ) : ℂ) * (p * η)) * H j k =
            (Complex.I * (F.cK v₃ : ℂ)) * H j k := by
          rw [hH2_eq] at hIA hIE
          push_cast
          linear_combination -hIE + (lam : ℂ) * hIA + Complex.I * hK3
        exact mul_right_cancel₀ hH0 hM
      have hRe := congrArg Complex.re hDiv
      have hIm := congrArg Complex.im hDiv
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, hpη_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero,
        zero_add] at hRe hIm
      have hu_re : u.re = 0 := by
        have : (1 - lam) * u.re = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left h1m
      have hu_pη : u.im + (p * η).im = -(F.cK v₃ / (1 + lam)) := by
        have hEq : (1 + lam) * (u.im + (p * η).im) = -F.cK v₃ := by
          rw [Complex.mul_im]; linarith
        field_simp [h1p]
        linarith
      have hA_val : F.A v₃ j k = -((F.cK v₃ / (1 + lam) : ℝ) : ℂ) * H j k := by
        have hIA' : Complex.I * F.A v₃ j k = (u + p * η) * H j k := by
          rw [hIA, hH2_eq]; ring
        have hup : u + p * η = Complex.I * (-((F.cK v₃ / (1 + lam) : ℝ) : ℂ)) := by
          apply Complex.ext
          · simp only [Complex.add_re, hu_re, hpη_im, add_zero, Complex.mul_re, Complex.I_re,
              Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, one_mul, neg_zero, sub_self]
          · rw [Complex.add_im, hu_pη]
            simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, neg_zero, zero_add]
        rw [hup] at hIA'
        have hIeq : Complex.I * (F.A v₃ j k - (-((F.cK v₃ / (1 + lam) : ℝ) : ℂ) * H j k)) = 0 := by
          linear_combination hIA'
        exact sub_eq_zero.mp ((mul_eq_zero.mp hIeq).resolve_left Complex.I_ne_zero)
      have hE_val : F.E v₃ j k = ((F.cK v₃ / (1 + lam) : ℝ) : ℂ) * H j k := by
        have h1 : F.E v₃ j k = (lam : ℂ) * F.A v₃ j k + (F.cK v₃ : ℂ) * H j k := by
          linear_combination hK3
        rw [h1, hA_val]
        have hSc : -((lam : ℂ) * ((F.cK v₃ / (1 + lam) : ℝ) : ℂ)) + (F.cK v₃ : ℂ) =
            ((F.cK v₃ / (1 + lam) : ℝ) : ℂ) := by
          norm_cast
          field_simp [h1p]
          ring
        linear_combination H j k * hSc
      exact ⟨hA_val, hE_val⟩
  -- Conclude for ALL `v : Fin 3 → ℝ` by expanding `v` in `(v₁, v₂, v₃)`!
  intro v j k hjk
  rw [isOrientedONB_decomp hONB v]
  simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    smul_eq_mul, (hv1_res j k hjk).1, (hv1_res j k hjk).2,
    (hv2_res j k hjk).1, (hv2_res j k hjk).2,
    (hv3_res j k hjk).1, (hv3_res j k hjk).2, hc1, hc2, mul_zero, zero_add]
  constructor <;> push_cast <;> ring

end TiltedR3ArbitraryDim

/-! ### Section 3: Equatorial `r = 3` Non-Choi Repair (`12A → 13B`, Ranks 0/1/2 & 5-Line Pauli-Sum) -/

section EquatorialR3Repair

/-- **Polynomial Product Lemma on `ℝ²`:** If `(a x + b y : ℂ) * (x z₁ + y z₂) = 0` for all
`x, y ∈ ℝ`, then either `a = 0 ∧ b = 0` or `z₁ = 0 ∧ z₂ = 0`. -/
theorem linear_product_zero_on_plane (a b : ℝ) (z₁ z₂ : ℂ)
    (h : ∀ x y : ℝ, ((a * x + b * y : ℝ) : ℂ) * ((x : ℂ) * z₁ + (y : ℂ) * z₂) = 0) :
    (a = 0 ∧ b = 0) ∨ (z₁ = 0 ∧ z₂ = 0) := by
  have h10 : (a : ℂ) * z₁ = 0 := by simpa using h 1 0
  have h01 : (b : ℂ) * z₂ = 0 := by simpa using h 0 1
  have h11 : ((a + b : ℝ) : ℂ) * (z₁ + z₂) = 0 := by simpa using h 1 1
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact Or.inl ⟨ha, hb⟩
    · right
      have hz2 : z₂ = 0 := (mul_eq_zero.mp h01).resolve_left (Complex.ofReal_ne_zero.mpr hb)
      rw [ha, zero_add, hz2, add_zero] at h11
      exact ⟨(mul_eq_zero.mp h11).resolve_left (Complex.ofReal_ne_zero.mpr hb), hz2⟩
  · right
    have hz1 : z₁ = 0 := (mul_eq_zero.mp h10).resolve_left (Complex.ofReal_ne_zero.mpr ha)
    by_cases hb : b = 0
    · rw [hb, add_zero, hz1, zero_add] at h11
      exact ⟨hz1, (mul_eq_zero.mp h11).resolve_left (Complex.ofReal_ne_zero.mpr ha)⟩
    · exact ⟨hz1, (mul_eq_zero.mp h01).resolve_left (Complex.ofReal_ne_zero.mpr hb)⟩

/-- Helper for equatorial `R3BlockFamily M H (-1)`: `E v = diag(DK v) + cK v • H - A v`. -/
lemma R3BlockFamily.eq_E_of_equatorial {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1)) (v : Fin 3 → ℝ) :
    F.E v = Matrix.diagonal (fun i => (F.DK v i : ℂ)) + (F.cK v : ℂ) • H - F.A v := by
  have hK := F.hK v
  ext i j
  have hij := congrFun (congrFun hK i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, Matrix.neg_apply,
    sub_neg_eq_add] at hij ⊢
  linear_combination hij

/-- Helper for equatorial `R3BlockFamily M H (-1)`: `(Eq-Diff)` `E v ^ 2 - A v ^ 2 + B vᴴ B v - B v B vᴴ = 0`. -/
lemma R3BlockFamily.eq_diff_of_equatorial {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1)) (v : Fin 3 → ℝ) :
    F.E v * F.E v - F.A v * F.A v + (F.B v)ᴴ * F.B v - F.B v * (F.B v)ᴴ = 0 := by
  have h00 := F.hSq00 v
  have h11 := F.hSq11 v
  ext i j
  have h0 := congrFun (congrFun h00 i) j
  have h1 := congrFun (congrFun h11 i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h0 h1 ⊢
  linear_combination h1 - h0

/-- **Theorem R1 (Global `12A` Repair — Case 1 `rank_ℝ(b|_P) = 0`, Simultaneous Block-Preservation for BOTH `U₁, U₂`):**
Given an equatorial family `F : R3BlockFamily M H (-1)` and an oriented ONB `(v₁, v₂, v₃)` with
`cK v₁ = cK v₂ = 0` and `b v₁ = b v₂ = 0`, let `S_+ := {i | DK v₁ i ≠ 0 ∨ DK v₂ i ≠ 0}`. Then:
1. For ALL `i ∈ S_+`, `DB v₁ i = 0 ∧ DB v₂ i = 0` (BOTH basis involutions simultaneously, even if `DK v₁ i = 0, DK v₂ i ≠ 0`!).
2. For ALL `i ∈ S_+` and `j ∉ S_+`, `A v₁ i j = 0 ∧ A v₂ i j = 0 ∧ E v₁ i j = 0 ∧ E v₂ i j = 0`.
3. Consequently `A v₃ i j = 0`, `E v₃ i j = 0`, and `B v₃ i j = 0` for all `i ∈ S_+`, `j ∉ S_+`.
4. **Crossing-Edge Kill:** Any crossing edge `H i j ≠ 0` (`i ∈ S_+`, `j ∉ S_+`) forces
   `cK v₃ = 0 ∧ b v₃ = 0` (hence `cK ≡ 0 ∧ b ≡ 0` on all of `ℝ³`, **Class D**)! -/
theorem R3BlockFamily.theorem_R1_global_12A_block_diag {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0)
    (hb1 : F.b v₁ = 0) (hb2 : F.b v₂ = 0) :
    let inSplus : M → Prop := fun i => F.DK v₁ i ≠ 0 ∨ F.DK v₂ i ≠ 0
    (∀ i, inSplus i → F.DB v₁ i = 0 ∧ F.DB v₂ i = 0) ∧
    (∀ i j, inSplus i → ¬ inSplus j →
      F.A v₁ i j = 0 ∧ F.A v₂ i j = 0 ∧ F.E v₁ i j = 0 ∧ F.E v₂ i j = 0 ∧
      F.A v₃ i j = 0 ∧ F.E v₃ i j = 0 ∧ F.B v₃ i j = 0) ∧
    ((∃ i j, inSplus i ∧ ¬ inSplus j ∧ H i j ≠ 0) → F.cK v₃ = 0 ∧ F.b v₃ = 0) := by
  intro inSplus
  -- For ANY `v = x v₁ + y v₂` in `P = span{v₁, v₂}`, `cK v = 0` and `b v = 0`:
  have hP_cK : ∀ x y : ℝ, F.cK (x • v₁ + y • v₂) = 0 := fun x y => by simp [hc1, hc2]
  have hP_b : ∀ x y : ℝ, F.b (x • v₁ + y • v₂) = 0 := fun x y => by simp [hb1, hb2]
  -- (1) Diagonal of `(Eq-01)` on `v ∈ P` gives `(DK v i) * (DB v i) = 0` for ALL `x, y ∈ ℝ`:
  have hPart1 : ∀ i, inSplus i → F.DB v₁ i = 0 ∧ F.DB v₂ i = 0 := by
    intro i hi
    have hProd : ∀ x y : ℝ,
        ((F.DK v₁ i * x + F.DK v₂ i * y : ℝ) : ℂ) *
          ((x : ℂ) * F.DB v₁ i + (y : ℂ) * F.DB v₂ i) = 0 := by
      intro x y
      let v := x • v₁ + y • v₂
      have hB_diag : F.B v = Matrix.diagonal (F.DB v) := by
        rw [F.hB v, hP_b x y, zero_smul, add_zero]
      have hE_eq : F.E v = Matrix.diagonal (fun k => (F.DK v k : ℂ)) - F.A v := by
        rw [F.eq_E_of_equatorial v, hP_cK x y, Complex.ofReal_zero, zero_smul, add_zero]
      have h01 := congrFun (congrFun (F.hSq01 v) i) i
      rw [hB_diag, hE_eq, Matrix.mul_sub] at h01
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.diagonal_apply, ite_true, Matrix.zero_apply] at h01
      have hEq : (F.DK v i : ℂ) * F.DB v i = 0 := by
        have hCancel : F.A v i i * F.DB v i + (F.DB v i * (F.DK v i : ℂ) - F.DB v i * F.A v i i) =
            (F.DK v i : ℂ) * F.DB v i := by ring
        rw [← hCancel]; exact h01
      have hDKv : F.DK v i = F.DK v₁ i * x + F.DK v₂ i * y := by
        simp only [v, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hDBv : F.DB v i = (x : ℂ) * F.DB v₁ i + (y : ℂ) * F.DB v₂ i := by
        simp only [v, map_add, map_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      rwa [hDKv, hDBv] at hEq
    rcases linear_product_zero_on_plane (F.DK v₁ i) (F.DK v₂ i) (F.DB v₁ i) (F.DB v₂ i) hProd with
      ⟨h1, h2⟩ | hDB
    · exfalso; rcases hi with h | h <;> exact h (by assumption)
    · exact hDB
  -- (2) Off-diagonal `(i, j)` (`i ∈ S_+`, `j ∉ S_+`) of `(Eq-Diff)` on `v ∈ P` gives `(DK v i) * A v i j = 0`:
  have hPart2_12 : ∀ i j, inSplus i → ¬ inSplus j →
      F.A v₁ i j = 0 ∧ F.A v₂ i j = 0 ∧ F.E v₁ i j = 0 ∧ F.E v₂ i j = 0 := by
    intro i j hi hj
    have hj1 : F.DK v₁ j = 0 := by
      by_contra h; exact hj (Or.inl h)
    have hj2 : F.DK v₂ j = 0 := by
      by_contra h; exact hj (Or.inr h)
    have hne : i ≠ j := fun heq => hj (heq ▸ hi)
    have hProd : ∀ x y : ℝ,
        ((F.DK v₁ i * x + F.DK v₂ i * y : ℝ) : ℂ) *
          ((x : ℂ) * F.A v₁ i j + (y : ℂ) * F.A v₂ i j) = 0 := by
      intro x y
      let v := x • v₁ + y • v₂
      have hB_diag : F.B v = Matrix.diagonal (F.DB v) := by
        rw [F.hB v, hP_b x y, zero_smul, add_zero]
      have hE_eq : F.E v = Matrix.diagonal (fun k => (F.DK v k : ℂ)) - F.A v := by
        rw [F.eq_E_of_equatorial v, hP_cK x y, Complex.ofReal_zero, zero_smul, add_zero]
      have hDiff := congrFun (congrFun (F.eq_diff_of_equatorial v) i) j
      -- Compute `(B vᴴ B v - B v B vᴴ) i j = 0` since `B v` is diagonal!
      have hBcomm : ((F.B v)ᴴ * F.B v) i j - (F.B v * (F.B v)ᴴ) i j = 0 := by
        rw [hB_diag, show (Matrix.diagonal (F.DB v))ᴴ = Matrix.diagonal (fun k => star (F.DB v k)) by
          ext r c; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases h : c = r
          · subst h; simp
          · simp [h, Ne.symm h]]
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, hne, ite_false, sub_self]
      have hE2_sub : (F.E v * F.E v - F.A v * F.A v) i j =
          -((F.DK v i : ℂ) + (F.DK v j : ℂ)) * F.A v i j := by
        rw [hE_eq]
        have hExp : (Matrix.diagonal (fun k => (F.DK v k : ℂ)) - F.A v) *
            (Matrix.diagonal (fun k => (F.DK v k : ℂ)) - F.A v) - F.A v * F.A v =
            Matrix.diagonal (fun k => (F.DK v k : ℂ)) * Matrix.diagonal (fun k => (F.DK v k : ℂ)) -
            Matrix.diagonal (fun k => (F.DK v k : ℂ)) * F.A v -
            F.A v * Matrix.diagonal (fun k => (F.DK v k : ℂ)) := by
          noncomm_ring
        rw [hExp]
        simp only [Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul,
          Matrix.mul_diagonal, Matrix.diagonal_apply, hne, ite_false]
        ring
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] at hDiff
      have hDKj : F.DK v j = 0 := by
        simp [v, hj1, hj2]
      have hEq : -((F.DK v i : ℂ) * F.A v i j) = 0 := by
        have h1 : (F.E v * F.E v - F.A v * F.A v) i j = -((F.DK v i : ℂ) * F.A v i j) := by
          rw [hE2_sub, hDKj]; simp
        have h2 : (F.E v * F.E v) i j - (F.A v * F.A v) i j = 0 := by
          linear_combination hDiff - hBcomm
        rw [← h1]; exact h2
      have hDKv : F.DK v i = F.DK v₁ i * x + F.DK v₂ i * y := by
        simp only [v, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hAv : F.A v i j = (x : ℂ) * F.A v₁ i j + (y : ℂ) * F.A v₂ i j := by
        simp only [v, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      rw [← neg_eq_zero]
      rwa [hDKv, hAv] at hEq
    rcases linear_product_zero_on_plane (F.DK v₁ i) (F.DK v₂ i) (F.A v₁ i j) (F.A v₂ i j) hProd with
      ⟨h1, h2⟩ | ⟨hA1, hA2⟩
    · exfalso; rcases hi with h | h <;> exact h (by assumption)
    · have hE1 : F.E v₁ i j = 0 := by
        rw [F.eq_E_of_equatorial v₁]; simp [hc1, hne, hA1]
      have hE2 : F.E v₂ i j = 0 := by
        rw [F.eq_E_of_equatorial v₂]; simp [hc2, hne, hA2]
      exact ⟨hA1, hA2, hE1, hE2⟩
  -- (3) Block-diagonality of `U₃ = -i U₁ U₂` across `S_+ ⊕ S_-`:
  have hPart2 : ∀ i j, inSplus i → ¬ inSplus j →
      F.A v₁ i j = 0 ∧ F.A v₂ i j = 0 ∧ F.E v₁ i j = 0 ∧ F.E v₂ i j = 0 ∧
      F.A v₃ i j = 0 ∧ F.E v₃ i j = 0 ∧ F.B v₃ i j = 0 := by
    intro i j hi hj
    obtain ⟨hA1, hA2, hE1, hE2⟩ := hPart2_12 i j hi hj
    have hne : i ≠ j := fun heq => hj (heq ▸ hi)
    have hSymA : ∀ v k l, inSplus k → ¬ inSplus l → F.A v k l = 0 → F.A v l k = 0 := by
      intro v k l _ _ h0
      have hS := congrFun (congrFun (F.A_herm v).eq l) k
      simp only [Matrix.conjTranspose_apply, h0, star_zero] at hS
      exact hS.symm
    have hA3 : F.A v₃ i j = 0 := by
      have hP := congrFun (congrFun (F.hProd00 v₁ v₂ v₃ hONB) i) j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hP
      have hS1 : ∑ k : M, F.A v₁ i k * F.A v₂ k j = 0 := Finset.sum_eq_zero fun k _ => by
        by_cases hk : inSplus k
        · rw [(hPart2_12 k j hk hj).2.1, mul_zero]
        · rw [(hPart2_12 i k hi hk).1, zero_mul]
      have hS2 : (F.B v₁ * (F.B v₂)ᴴ) i j = 0 := by
        rw [F.hB v₁, F.hB v₂, hb1, hb2, zero_smul, add_zero, add_zero,
          Matrix.diagonal_mul]
        simp [Matrix.conjTranspose_apply, Ne.symm hne]
      rw [hS1, zero_add] at hP
      have hI : Complex.I * F.A v₃ i j = 0 := by rw [← hP]; exact hS2
      exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
    have hE3 : F.E v₃ i j = 0 := by
      have hP := congrFun (congrFun (F.hProd11 v₁ v₂ v₃ hONB) i) j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hP
      have hS1 : ∑ k : M, F.E v₁ i k * F.E v₂ k j = 0 := Finset.sum_eq_zero fun k _ => by
        by_cases hk : inSplus k
        · rw [(hPart2_12 k j hk hj).2.2.2, mul_zero]
        · rw [(hPart2_12 i k hi hk).2.2.1, zero_mul]
      have hS2 : ((F.B v₁)ᴴ * F.B v₂) i j = 0 := by
        rw [F.hB v₁, F.hB v₂, hb1, hb2, zero_smul, add_zero, add_zero,
          Matrix.mul_diagonal]
        simp [Matrix.conjTranspose_apply, Ne.symm hne]
      rw [hS1, add_zero] at hP
      have hI : Complex.I * F.E v₃ i j = 0 := by rw [← hP]; exact hS2
      exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
    have hB3 : F.B v₃ i j = 0 := by
      have hP := congrFun (congrFun (F.hProd01 v₁ v₂ v₃ hONB) i) j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hP
      have hS1 : (F.A v₁ * F.B v₂) i j = 0 := by
        rw [F.hB v₂, hb2, zero_smul, add_zero, Matrix.mul_diagonal, hA1, zero_mul]
      have hS2 : (F.B v₁ * F.E v₂) i j = 0 := by
        rw [F.hB v₁, hb1, zero_smul, add_zero, Matrix.diagonal_mul, (hPart1 i hi).1, zero_mul]
      have hI : Complex.I * F.B v₃ i j = 0 := by
        rw [← hP]
        change (F.A v₁ * F.B v₂) i j + (F.B v₁ * F.E v₂) i j = 0
        rw [hS1, hS2, add_zero]
      exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
    exact ⟨hA1, hA2, hE1, hE2, hA3, hE3, hB3⟩
  -- (4) Crossing-edge kill:
  refine ⟨hPart1, hPart2, ?_⟩
  rintro ⟨i, j, hi, hj, hHij⟩
  have hne : i ≠ j := fun heq => hj (heq ▸ hi)
  obtain ⟨_, _, _, _, hA3, hE3, hB3⟩ := hPart2 i j hi hj
  have hc3 : F.cK v₃ = 0 := by
    have hK := congrFun (congrFun (F.hK v₃) i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, Matrix.neg_apply,
      sub_neg_eq_add, hne, ite_false, zero_add, hE3, hA3, add_zero, smul_eq_mul] at hK
    have h0 : (F.cK v₃ : ℂ) = 0 := (mul_eq_zero.mp hK.symm).resolve_right hHij
    exact Complex.ofReal_eq_zero.mp h0
  have hb3 : F.b v₃ = 0 := by
    have hB := congrFun (congrFun (F.hB v₃) i) j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, hne, ite_false,
      zero_add, hB3, smul_eq_mul] at hB
    exact (mul_eq_zero.mp hB.symm).resolve_right hHij
  exact ⟨hc3, hb3⟩

/-- **Lemma R2.1 (Exact Edge-Phase Identity for Arbitrary Complex Hermitian `H`):**
For ANY equatorial family `F : R3BlockFamily M H (-1)`, ANY `v ∈ ker cK`, and ANY `i ≠ j`,
with `α := DK v i + DK v j` and `β := ((DB v i - DB v j) * star (b v)).im`:
1. `(α : ℂ) * A v i j = -2 * i * β * H i j`,
2. `2 * i * β * A v i j = normSq (b v) * α * H i j`,
3. If `H i j ≠ 0`, `4 * β ^ 2 = normSq (b v) * α ^ 2`. -/
theorem R3BlockFamily.lemma_R2_1_edge_phase_identity {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v : Fin 3 → ℝ) (hv : F.cK v = 0) (i j : M) (hij : i ≠ j) :
    let α : ℝ := F.DK v i + F.DK v j
    let β : ℝ := ((F.DB v i - F.DB v j) * star (F.b v)).im
    ((α : ℂ) * F.A v i j = -2 * Complex.I * (β : ℂ) * H i j) ∧
    (2 * Complex.I * (β : ℂ) * F.A v i j = (Complex.normSq (F.b v) : ℂ) * (α : ℂ) * H i j) ∧
    (H i j ≠ 0 → 4 * β ^ 2 = Complex.normSq (F.b v) * α ^ 2) := by
  intro α β
  have hE : F.E v = Matrix.diagonal (fun k => (F.DK v k : ℂ)) - F.A v := by
    rw [F.eq_E_of_equatorial v, hv, Complex.ofReal_zero, zero_smul, add_zero]
  have hImSub : ∀ z : ℂ, star z - z = -2 * Complex.I * (z.im : ℂ) := by
    intro z
    apply Complex.ext
    · simp
    · simp; ring
  -- (1) From `(Eq-Diff)` at `(i, j)`:
  have hEq1 : (α : ℂ) * F.A v i j = -2 * Complex.I * (β : ℂ) * H i j := by
    have hDiff := congrFun (congrFun (F.eq_diff_of_equatorial v) i) j
    have hE2_sub : (F.E v * F.E v - F.A v * F.A v) i j = -(α : ℂ) * F.A v i j := by
      rw [hE]
      have hExp : (Matrix.diagonal (fun k => (F.DK v k : ℂ)) - F.A v) *
          (Matrix.diagonal (fun k => (F.DK v k : ℂ)) - F.A v) - F.A v * F.A v =
          Matrix.diagonal (fun k => (F.DK v k : ℂ)) * Matrix.diagonal (fun k => (F.DK v k : ℂ)) -
          Matrix.diagonal (fun k => (F.DK v k : ℂ)) * F.A v -
          F.A v * Matrix.diagonal (fun k => (F.DK v k : ℂ)) := by noncomm_ring
      rw [hExp]
      simp only [Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.diagonal_apply, hij, ite_false, α]
      push_cast; ring
    have hBcomm : ((F.B v)ᴴ * F.B v) i j - (F.B v * (F.B v)ᴴ) i j =
        -2 * Complex.I * (β : ℂ) * H i j := by
      rw [F.hB v, inLC_conjTranspose_mul_apply H F.hH_herm F.hH_diag,
        inLC_mul_conjTranspose_apply H F.hH_herm F.hH_diag]
      simp only [hij, ite_false]
      have hFact :
          (star (F.DB v i) * F.b v + star (F.b v) * F.DB v j) -
            (F.DB v i * star (F.b v) + F.b v * star (F.DB v j)) =
          star ((F.DB v i - F.DB v j) * star (F.b v)) - ((F.DB v i - F.DB v j) * star (F.b v)) := by
        simp only [star_mul', star_sub, star_star]; ring
      have hSub :
          ((star (F.DB v i) * F.b v + star (F.b v) * F.DB v j) * H i j +
            star (F.b v) * F.b v * (H * H) i j) -
          ((F.DB v i * star (F.b v) + F.b v * star (F.DB v j)) * H i j +
            F.b v * star (F.b v) * (H * H) i j) =
          ((star (F.DB v i) * F.b v + star (F.b v) * F.DB v j) -
            (F.DB v i * star (F.b v) + F.b v * star (F.DB v j))) * H i j := by ring
      rw [hSub, hFact, hImSub]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] at hDiff
    have hSum : -(α : ℂ) * F.A v i j + -2 * Complex.I * (β : ℂ) * H i j = 0 := by
      rw [← hE2_sub, ← hBcomm, Matrix.sub_apply]
      linear_combination hDiff
    linear_combination -hSum
  -- (2) From `star(b) * (Eq-01)_{ij} + b * star((Eq-01)_{ji})`, cancelling `[A, H]_{ij}` identically!
  have hEq2 : 2 * Complex.I * (β : ℂ) * F.A v i j =
      (Complex.normSq (F.b v) : ℂ) * (α : ℂ) * H i j := by
    have h01_ij := congrFun (congrFun (F.hSq01 v) i) j
    have h01_ji := congrFun (congrFun (F.hSq01 v) j) i
    have h01_expand : ∀ r c : M, r ≠ c →
        F.A v r c * (F.DB v c - F.DB v r) + F.b v * (F.A v * H - H * F.A v) r c +
          F.b v * (F.DK v c : ℂ) * H r c = 0 := by
      intro r c hrc
      have h0 := congrFun (congrFun (F.hSq01 v) r) c
      rw [hE, F.hB v] at h0
      have hAlg : F.A v * (Matrix.diagonal (F.DB v) + F.b v • H) +
          (Matrix.diagonal (F.DB v) + F.b v • H) *
            (Matrix.diagonal (fun k => (F.DK v k : ℂ)) - F.A v) =
          (F.A v * Matrix.diagonal (F.DB v) - Matrix.diagonal (F.DB v) * F.A v) +
          F.b v • (F.A v * H - H * F.A v) +
          Matrix.diagonal (F.DB v) * Matrix.diagonal (fun k => (F.DK v k : ℂ)) +
          F.b v • (H * Matrix.diagonal (fun k => (F.DK v k : ℂ))) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
          Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        abel
      rw [hAlg] at h0
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.smul_apply, hrc, ite_false,
        add_zero, smul_eq_mul, Matrix.zero_apply] at h0 ⊢
      linear_combination h0
    have hij_eq := h01_expand i j hij
    have hji_eq := h01_expand j i (Ne.symm hij)
    -- Conjugate `hji_eq` using `A = Aᴴ`, `H = Hᴴ`, and `star((A*H - H*A) j i) = -(A*H - H*A) i j`:
    have hA_sym : star (F.A v j i) = F.A v i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (F.A_herm v).eq i) j
    have hH_sym : star (H j i) = H i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun F.hH_herm.eq i) j
    have hComm_sym : star ((F.A v * H - H * F.A v) j i) = -(F.A v * H - H * F.A v) i j := by
      have hAdj : (F.A v * H - H * F.A v)ᴴ = -(F.A v * H - H * F.A v) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          (F.A_herm v).eq, F.hH_herm.eq]
        abel
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hAdj i) j
    have hji_conj : F.A v i j * (star (F.DB v i) - star (F.DB v j)) -
        star (F.b v) * (F.A v * H - H * F.A v) i j +
        star (F.b v) * (F.DK v i : ℂ) * H i j = 0 := by
      have hS := congrArg star hji_eq
      simp only [star_add, star_mul', star_sub, star_zero, hA_sym, hH_sym, hComm_sym,
        Complex.star_def, Complex.conj_ofReal] at hS ⊢
      linear_combination hS
    -- Combine `star(b) * hij_eq + b * hji_conj` to cancel `(A*H - H*A) i j` identically!
    have hComb : F.A v i j * (star ((F.DB v i - F.DB v j) * star (F.b v)) -
          ((F.DB v i - F.DB v j) * star (F.b v))) +
        (F.b v * star (F.b v)) * (α : ℂ) * H i j = 0 := by
      have hExpand :
          F.A v i j * (star ((F.DB v i - F.DB v j) * star (F.b v)) -
            ((F.DB v i - F.DB v j) * star (F.b v))) +
          (F.b v * star (F.b v)) * (α : ℂ) * H i j =
          star (F.b v) * (F.A v i j * (F.DB v j - F.DB v i) + F.b v * (F.A v * H - H * F.A v) i j +
            F.b v * (F.DK v j : ℂ) * H i j) +
          F.b v * (F.A v i j * (star (F.DB v i) - star (F.DB v j)) -
            star (F.b v) * (F.A v * H - H * F.A v) i j +
            star (F.b v) * (F.DK v i : ℂ) * H i j) := by
        simp only [α, star_mul', star_sub, star_star]; push_cast; ring
      rw [hExpand, hij_eq, hji_conj, mul_zero, mul_zero, add_zero]
    rw [hImSub, Complex.star_def, Complex.mul_conj] at hComb
    dsimp only [β]
    rw [Complex.star_def]
    linear_combination -hComb
  -- (3) Combine (1) and (2):
  refine ⟨hEq1, hEq2, ?_⟩
  intro hHij
  have hQuad : ((4 * β ^ 2 - Complex.normSq (F.b v) * α ^ 2 : ℝ) : ℂ) * H i j = 0 := by
    have h1 : (2 * Complex.I * (β : ℂ)) * ((α : ℂ) * F.A v i j) =
        (2 * Complex.I * (β : ℂ)) * (-2 * Complex.I * (β : ℂ) * H i j) :=
      congrArg (2 * Complex.I * (β : ℂ) * ·) hEq1
    have h2 : (α : ℂ) * (2 * Complex.I * (β : ℂ) * F.A v i j) =
        (α : ℂ) * ((Complex.normSq (F.b v) : ℂ) * (α : ℂ) * H i j) :=
      congrArg ((α : ℂ) * ·) hEq2
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination -h1 + h2 + 4 * (β : ℂ) ^ 2 * H i j * hI2
  have hZero := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hQuad).resolve_right hHij)
  linarith

/-- **Lemma R2.1 (Plane Corollary for `b v₁ = 0, b v₂ = r > 0`):**
On any edge `H i j ≠ 0` with `DK v₁ i + DK v₁ j ≠ 0 ∨ DK v₂ i + DK v₂ j ≠ 0`, there exists a
sign `η : ℝ` with `η ^ 2 = 1` such that:
- `(DB v₁ i).im - (DB v₁ j).im = -(η / 2) * (DK v₁ i + DK v₁ j)`,
- `(DB v₂ i).im - (DB v₂ j).im = -(η / 2) * (DK v₂ i + DK v₂ j)`,
- `A v₁ i j = 0` and `A v₂ i j = i * η * r * H i j`. -/
theorem R3BlockFamily.lemma_R2_1_plane_cor {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ : Fin 3 → ℝ) (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0)
    (r : ℝ) (hr : 0 < r) (hb1 : F.b v₁ = 0) (hb2 : F.b v₂ = (r : ℂ))
    (i j : M) (hij : i ≠ j) (hHij : H i j ≠ 0)
    (hAlpha_ne : F.DK v₁ i + F.DK v₁ j ≠ 0 ∨ F.DK v₂ i + F.DK v₂ j ≠ 0) :
    ∃ η : ℝ, η ^ 2 = 1 ∧
      ((F.DB v₁ i).im - (F.DB v₁ j).im = -(η / 2) * (F.DK v₁ i + F.DK v₁ j)) ∧
      ((F.DB v₂ i).im - (F.DB v₂ j).im = -(η / 2) * (F.DK v₂ i + F.DK v₂ j)) ∧
      F.A v₁ i j = 0 ∧ F.A v₂ i j = Complex.I * (η : ℂ) * (r : ℂ) * H i j := by
  let a1 : ℝ := F.DK v₁ i + F.DK v₁ j
  let a2 : ℝ := F.DK v₂ i + F.DK v₂ j
  let d1 : ℝ := (F.DB v₁ i).im - (F.DB v₁ j).im
  let d2 : ℝ := (F.DB v₂ i).im - (F.DB v₂ j).im
  have hQuad_xy : ∀ x y : ℝ, y ≠ 0 → 4 * (x * d1 + y * d2) ^ 2 = (x * a1 + y * a2) ^ 2 := by
    intro x y hy
    let v := x • v₁ + y • v₂
    have hv_cK : F.cK v = 0 := by simp [v, hc1, hc2]
    have hRes := (F.lemma_R2_1_edge_phase_identity v hv_cK i j hij).2.2 hHij
    have hbv : F.b v = ((y * r : ℝ) : ℂ) := by
      simp [v, hb1, hb2, Complex.real_smul]
    have hαv : F.DK v i + F.DK v j = x * a1 + y * a2 := by
      simp only [v, a1, a2, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hβv : ((F.DB v i - F.DB v j) * star (F.b v)).im = (y * r) * (x * d1 + y * d2) := by
      rw [hbv]
      simp only [v, d1, d2, map_add, map_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
        Complex.star_def, Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, Complex.add_im, mul_zero, zero_add]
      ring
    rw [hαv, hβv, hbv, Complex.normSq_ofReal] at hRes
    have hyr : (y * r) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hy hr.ne')
    have hF : (y * r) ^ 2 * (4 * (x * d1 + y * d2) ^ 2 - (x * a1 + y * a2) ^ 2) = 0 := by
      linear_combination hRes
    linarith [(mul_eq_zero.mp hF).resolve_left hyr]
  -- Evaluate at `(x, y) = (0, 1)`, `(1, 1)`, `(-1, 1)` to extract a single sign `η ∈ {±1}`!
  have h01 : 4 * d2 ^ 2 = a2 ^ 2 := by simpa using hQuad_xy 0 1 one_ne_zero
  have h11 : 4 * (d1 + d2) ^ 2 = (a1 + a2) ^ 2 := by simpa using hQuad_xy 1 1 one_ne_zero
  have hm11 : 4 * (-d1 + d2) ^ 2 = (-a1 + a2) ^ 2 := by simpa using hQuad_xy (-1) 1 one_ne_zero
  have h10 : 4 * d1 ^ 2 = a1 ^ 2 := by linarith
  have hCross : 4 * (d1 * d2) = a1 * a2 := by linarith
  have hSign : ∃ η : ℝ, η ^ 2 = 1 ∧ d1 = -(η / 2) * a1 ∧ d2 = -(η / 2) * a2 := by
    by_cases ha1 : a1 = 0
    · have ha2 : a2 ≠ 0 := hAlpha_ne.resolve_left (not_not.mpr ha1)
      have hd1 : d1 = 0 := by nlinarith
      have hSq : (2 * d2 - a2) * (2 * d2 + a2) = 0 := by linarith
      rcases mul_eq_zero.mp hSq with h | h
      · exact ⟨-1, by norm_num, by simp [ha1, hd1], by linarith⟩
      · exact ⟨1, by norm_num, by simp [ha1, hd1], by linarith⟩
    · have hSq : (2 * d1 - a1) * (2 * d1 + a1) = 0 := by linarith
      rcases mul_eq_zero.mp hSq with h | h
      · refine ⟨-1, by norm_num, by linarith, ?_⟩
        have hEq : a1 * (2 * d2 - a2) = 0 := by linear_combination hCross - 2 * d2 * h
        linarith [(mul_eq_zero.mp hEq).resolve_left ha1]
      · refine ⟨1, by norm_num, by linarith, ?_⟩
        have hEq : a1 * (2 * d2 + a2) = 0 := by linear_combination -hCross + 2 * d2 * h
        linarith [(mul_eq_zero.mp hEq).resolve_left ha1]
  obtain ⟨η, hη2, hd1, hd2⟩ := hSign
  -- Now plug into `(1)` of Lemma R2.1 on `x v₁ + y v₂` to deduce `A v₁ i j = 0` and `A v₂ i j = i η r H i j`!
  have hA_prod : ∀ x y : ℝ,
      ((a1 * x + a2 * y : ℝ) : ℂ) *
        ((x : ℂ) * F.A v₁ i j + (y : ℂ) * (F.A v₂ i j - Complex.I * (η : ℂ) * (r : ℂ) * H i j)) = 0 := by
    intro x y
    let v := x • v₁ + y • v₂
    have hv_cK : F.cK v = 0 := by simp [v, hc1, hc2]
    have hEq1 := (F.lemma_R2_1_edge_phase_identity v hv_cK i j hij).1
    have hbv : F.b v = ((y * r : ℝ) : ℂ) := by simp [v, hb1, hb2, Complex.real_smul]
    have hαv : F.DK v i + F.DK v j = a1 * x + a2 * y := by
      simp only [v, a1, a2, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hβv : ((F.DB v i - F.DB v j) * star (F.b v)).im =
        -(η / 2) * (y * r) * (a1 * x + a2 * y) := by
      rw [hbv]
      simp only [v, map_add, map_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
        Complex.star_def, Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, Complex.add_im, mul_zero, zero_add]
      have hD1 : (F.DB v₁ i).im - (F.DB v₁ j).im = d1 := rfl
      have hD2 : (F.DB v₂ i).im - (F.DB v₂ j).im = d2 := rfl
      linear_combination y * r * x * (hd1 - hD1) + y * r * y * (hd2 - hD2)
    have hAv : F.A v i j = (x : ℂ) * F.A v₁ i j + (y : ℂ) * F.A v₂ i j := by
      simp only [v, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    rw [hαv, hβv, hAv] at hEq1
    push_cast at hEq1 ⊢
    linear_combination hEq1
  rcases linear_product_zero_on_plane a1 a2 (F.A v₁ i j)
      (F.A v₂ i j - Complex.I * (η : ℂ) * (r : ℂ) * H i j) hA_prod with ⟨h1, h2⟩ | ⟨hA1, hA2⟩
  · exfalso; rcases hAlpha_ne with h | h <;> exact h (by assumption)
  · exact ⟨η, hη2, hd1, hd2, hA1, sub_eq_zero.mp hA2⟩

/-- **Lemma R2.2 (5-Line Crossing-Edge Kill for `S_+^{(1)} ⊕ S_-^{(1)}` in Case 2):**
When `b v₁ = 0` and `b v₂ = r > 0`, NO edge `H i j ≠ 0` can cross between `S_+^{(1)} = {i | DK v₁ i ≠ 0}`
and `S_-^{(1)} = {j | DK v₁ j = 0}`! -/
theorem R3BlockFamily.lemma_R2_2_crossing_edge_kill {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0)
    (r : ℝ) (hr : 0 < r) (hb1 : F.b v₁ = 0) (hb2 : F.b v₂ = (r : ℂ))
    (i j : M) (hi : F.DK v₁ i ≠ 0) (hj : F.DK v₁ j = 0) :
    H i j = 0 := by
  by_contra hHij
  have hij : i ≠ j := fun heq => hi (heq ▸ hj)
  -- On `U₁` alone (since `b v₁ = 0`, `cK v₁ = 0`), `DB v₁ i = 0` and `A v₁ i j = 0`:
  have hB1_diag : F.B v₁ = Matrix.diagonal (F.DB v₁) := by
    rw [F.hB v₁, hb1, zero_smul, add_zero]
  have hE1_eq : F.E v₁ = Matrix.diagonal (fun k => (F.DK v₁ k : ℂ)) - F.A v₁ := by
    rw [F.eq_E_of_equatorial v₁, hc1, Complex.ofReal_zero, zero_smul, add_zero]
  have hDB1_i : F.DB v₁ i = 0 := by
    have h01 := congrFun (congrFun (F.hSq01 v₁) i) i
    rw [hB1_diag, hE1_eq, Matrix.mul_sub] at h01
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.diagonal_apply, ite_true, Matrix.zero_apply] at h01
    have hEq : (F.DK v₁ i : ℂ) * F.DB v₁ i = 0 := by linear_combination h01
    exact (mul_eq_zero.mp hEq).resolve_left (Complex.ofReal_ne_zero.mpr hi)
  have hA1_ij : F.A v₁ i j = 0 := by
    have hAlpha : F.DK v₁ i + F.DK v₁ j ≠ 0 := by rw [hj, add_zero]; exact hi
    exact (F.lemma_R2_1_plane_cor v₁ v₂ hc1 hc2 r hr hb1 hb2 i j hij hHij (Or.inl hAlpha)).choose_spec.2.2.2.1
  have hAlpha : F.DK v₁ i + F.DK v₁ j ≠ 0 := by rw [hj, add_zero]; exact hi
  obtain ⟨η, hη2, hd1, _, _, hA2_ij⟩ :=
    F.lemma_R2_1_plane_cor v₁ v₂ hc1 hc2 r hr hb1 hb2 i j hij hHij (Or.inl hAlpha)
  rw [hDB1_i, Complex.zero_im, zero_sub, hj, add_zero] at hd1
  have hImD1_j : (F.DB v₁ j).im = (η / 2) * F.DK v₁ i := by linarith
  -- Now compare `B₃ i j` (from `U₁ U₂ = i U₃` & `{U₁, U₂}_{01} = 0`) and `star(B₃ j i)`!
  -- Specifically: from `U₁ U₂ = i U₃` and `U₁ U₂ + U₂ U₁ = 0`, `i B₃ = A₁ B₂ + B₁ E₂ = -(A₂ B₁ + B₂ E₁)`.
  have hB3_ij : Complex.I * F.B v₃ i j = -(F.A v₂ i j * F.DB v₁ j - (F.B v₂ * F.A v₁) i j) := by
    have hP := congrFun (congrFun (F.hProd01 v₁ v₂ v₃ hONB) i) j
    have hAnti := congrFun (congrFun (F.hAnti01 v₁ v₂ v₃ hONB) i) j
    have hEq : Complex.I * F.B v₃ i j = -(F.A v₂ * F.B v₁ + F.B v₂ * F.E v₁) i j := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hP hAnti ⊢
      linear_combination -hP + hAnti
    rw [hEq, hB1_diag, hE1_eq, Matrix.mul_sub]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_diagonal, hj, Complex.ofReal_zero,
      mul_zero, zero_sub]
    ring
  -- Similarly from `i B₃ j i = (A₁ B₂ + B₁ E₂) j i`, conjugate using `B₁ = diag(DB₁)` and `E₂ = DK₂ - A₂`:
  have hB3_ji_star : -Complex.I * star (F.B v₃ j i) =
      ((F.B v₂)ᴴ * F.A v₁) i j - F.A v₂ i j * star (F.DB v₁ j) := by
    have hP := congrFun (congrFun (F.hProd01 v₁ v₂ v₃ hONB) j) i
    have hE2_eq : F.E v₂ = Matrix.diagonal (fun k => (F.DK v₂ k : ℂ)) - F.A v₂ := by
      rw [F.eq_E_of_equatorial v₂, hc2, Complex.ofReal_zero, zero_smul, add_zero]
    rw [hB1_diag, hE2_eq, Matrix.mul_sub] at hP
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Ne.symm hij, ite_false, mul_zero, zero_sub] at hP
    have hS := congrArg star hP
    have hA1_H : star ((F.A v₁ * F.B v₂) j i) = ((F.B v₂)ᴴ * F.A v₁) i j := by
      have h1 : (F.A v₁ * F.B v₂)ᴴ = (F.B v₂)ᴴ * F.A v₁ := by
        rw [Matrix.conjTranspose_mul, (F.A_herm v₁).eq]
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h1 i) j
    have hA2_H : star (F.A v₂ j i) = F.A v₂ i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (F.A_herm v₂).eq i) j
    simp only [star_add, star_neg, star_mul', Complex.star_def, Complex.conj_I, hA1_H, hA2_H] at hS ⊢
    linear_combination -hS
  -- Subtracting `hB3_ij` and `hB3_ji_star`: `((B₂ - B₂ᴴ) * A₁) i j = 0` because `B₂ - B₂ᴴ` is diagonal and `A₁ i j = 0`!
  have hB2_skew_diag : ((F.B v₂ - (F.B v₂)ᴴ) * F.A v₁) i j = 0 := by
    have hSkew : F.B v₂ - (F.B v₂)ᴴ = Matrix.diagonal (fun k => F.DB v₂ k - star (F.DB v₂ k)) := by
      rw [F.hB v₂, hb2, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, F.hH_herm.eq,
        Complex.star_def, Complex.conj_ofReal]
      ext a c
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases h : a = c
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hSkew, Matrix.diagonal_mul, hA1_ij, mul_zero]
  have hComb : Complex.I * (F.B v₃ i j + star (F.B v₃ j i)) =
      -F.A v₂ i j * (F.DB v₁ j - star (F.DB v₁ j)) := by
    have hSub : (F.B v₂ * F.A v₁) i j - ((F.B v₂)ᴴ * F.A v₁) i j = 0 := by
      simpa only [Matrix.sub_mul, Matrix.sub_apply] using hB2_skew_diag
    linear_combination hB3_ij - hB3_ji_star + hSub
  -- Evaluate LHS = `i * (2 Re(b₃)) * H i j` and RHS = `r * DK v₁ i * H i j`:
  have hB3_sum : F.B v₃ i j + star (F.B v₃ j i) = ((2 * (F.b v₃).re : ℝ) : ℂ) * H i j := by
    have h1 := congrFun (congrFun (F.hB v₃) i) j
    have h2 := congrFun (congrFun (F.hB v₃) j) i
    have hH_sym : star (H j i) = H i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun F.hH_herm.eq i) j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, hij, Ne.symm hij,
      ite_false, zero_add, smul_eq_mul] at h1 h2
    rw [h1, h2, star_mul', hH_sym]
    have hRe : F.b v₃ + star (F.b v₃) = ((2 * (F.b v₃).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    calc F.b v₃ * H i j + star (F.b v₃) * H i j = (F.b v₃ + star (F.b v₃)) * H i j := by ring
      _ = ((2 * (F.b v₃).re : ℝ) : ℂ) * H i j := by rw [hRe]
  have hD1_diff : F.DB v₁ j - star (F.DB v₁ j) = 2 * Complex.I * ((F.DB v₁ j).im : ℂ) := by
    apply Complex.ext
    · simp
    · simp; ring
  rw [hB3_sum, hA2_ij, hD1_diff, hImD1_j] at hComb
  have hFinal : (Complex.I * ((2 * (F.b v₃).re : ℝ) : ℂ) - ((r * F.DK v₁ i : ℝ) : ℂ)) * H i j = 0 := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast at hComb ⊢
    linear_combination hComb - (η : ℂ) ^ 2 * (r : ℂ) * (F.DK v₁ i : ℂ) * H i j * hI2 +
      (r : ℂ) * (F.DK v₁ i : ℂ) * H i j * (by exact_mod_cast hη2 : (η : ℂ) ^ 2 = 1)
  have hSc := (mul_eq_zero.mp hFinal).resolve_right hHij
  have hRe := congrArg Complex.re hSc
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_sub, Complex.zero_re] at hRe
  have hZero : r * F.DK v₁ i = 0 := by linarith
  exact hi ((mul_eq_zero.mp hZero).resolve_left hr.ne')

/-- **Theorem R2.3a (4-Line Trace Kill of Every Component `J ⊆ S_+^{(1)}`, Arbitrary Non-Scalar `Y₂` & Complex `H`):**
On any finite bipartite component `J` with sign matrix `Σ = diag(sig)` (`sig i ^ 2 = 1`),
`Σ * H = -H * Σ`, real `d₁ > 0`, `r > 0`, arbitrary real diagonal `Y₂ = diag(y₂)`,
Hermitian `Σ`-odd `A1_odd` commuting with `Y₂` and satisfying `[A1_odd, H] = -(i d₁ / r) Y₂ Σ`,
and `[B3_odd, H] = 0` for `B3_odd = -(i d₁ r / 2) Σ H + A1_odd Y₂`: **`H = 0`**! -/
theorem theorem_R2_3a_kill_Splus_rank1 {J : Type*} [Fintype J] [DecidableEq J]
    (H A1_odd : CMatrix J J) (hH_herm : H.IsHermitian)
    (sig y₂ : J → ℝ) (hsig : ∀ i, sig i ^ 2 = 1)
    (d₁ r : ℝ) (hd₁ : 0 < d₁) (hr : 0 < r)
    (hBip : Matrix.diagonal (fun i => (sig i : ℂ)) * H = -H * Matrix.diagonal (fun i => (sig i : ℂ)))
    (hCommY : A1_odd * Matrix.diagonal (fun i => (y₂ i : ℂ)) =
              Matrix.diagonal (fun i => (y₂ i : ℂ)) * A1_odd)
    (hCommH : A1_odd * H - H * A1_odd =
              (-Complex.I * ((d₁ / r : ℝ) : ℂ)) •
                (Matrix.diagonal (fun i => (y₂ i : ℂ)) * Matrix.diagonal (fun i => (sig i : ℂ))))
    (hB3_comm :
      let Smat := Matrix.diagonal (fun i => (sig i : ℂ))
      let Y := Matrix.diagonal (fun i => (y₂ i : ℂ))
      let B3_odd := (-Complex.I * ((d₁ * r / 2 : ℝ) : ℂ)) • (Smat * H) + A1_odd * Y
      B3_odd * H - H * B3_odd = 0) :
    H = 0 := by
  let Smat : CMatrix J J := Matrix.diagonal (fun i => (sig i : ℂ))
  let Y : CMatrix J J := Matrix.diagonal (fun i => (y₂ i : ℂ))
  have hS2 : Smat * Smat = 1 := by
    ext i j
    simp only [Smat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp only [ite_true]; norm_cast; nlinarith [hsig i]
    · simp [h]
  have hSY : Smat * Y = Y * Smat := by
    ext i j; simp only [Smat, Y, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]; ring
  -- Evaluate `0 = Tr(Smat * [B3_odd, H]) = -i * d₁ * (r * ‖H‖_F² + (1/r) * ∑ y₂^2)`!
  have hTr0 : Matrix.trace (Smat * (((-Complex.I * ((d₁ * r / 2 : ℝ) : ℂ)) • (Smat * H) + A1_odd * Y) * H -
      H * ((-Complex.I * ((d₁ * r / 2 : ℝ) : ℂ)) • (Smat * H) + A1_odd * Y))) = 0 := by
    rw [hB3_comm, Matrix.mul_zero, Matrix.trace_zero]
  have hT1 : Matrix.trace (Smat * (Smat * H * H - H * (Smat * H))) = 2 * Matrix.trace (H * H) := by
    have h1 : Smat * (Smat * H * H - H * (Smat * H)) = H * H - Smat * H * Smat * H := by
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hS2, Matrix.one_mul]
    have h2 : Smat * H * Smat * H = -(H * H) := by
      calc Smat * H * Smat * H = (-H * Smat) * Smat * H := by rw [hBip]
        _ = -H * (Smat * Smat) * H := by simp only [Matrix.mul_assoc, Matrix.neg_mul]
        _ = -(H * H) := by rw [hS2, Matrix.mul_one, Matrix.neg_mul]
    rw [h1, h2, sub_neg_eq_add, Matrix.trace_add]; ring
  have hT2 : Matrix.trace (Smat * (A1_odd * Y * H - H * (A1_odd * Y))) =
      Matrix.trace (Smat * Y * (A1_odd * H - H * A1_odd)) := by
    have h1 : Matrix.trace (Smat * (A1_odd * Y * H)) = Matrix.trace (Smat * Y * (A1_odd * H)) := by
      dsimp only [Y]; rw [hCommY]; simp only [Matrix.mul_assoc]
    have h2 : Matrix.trace (Smat * (H * (A1_odd * Y))) = Matrix.trace (Smat * Y * (H * A1_odd)) := by
      calc Matrix.trace (Smat * (H * (A1_odd * Y)))
          = Matrix.trace ((Smat * H * A1_odd) * Y) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Y * (Smat * H * A1_odd)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Y * Smat) * (H * A1_odd)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Smat * Y * (H * A1_odd)) := by rw [hSY]
    rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2, ← Matrix.trace_sub, ← Matrix.mul_sub]
  have hSplit :
      Smat * (((-Complex.I * ((d₁ * r / 2 : ℝ) : ℂ)) • (Smat * H) + A1_odd * Y) * H -
        H * ((-Complex.I * ((d₁ * r / 2 : ℝ) : ℂ)) • (Smat * H) + A1_odd * Y)) =
      (-Complex.I * ((d₁ * r / 2 : ℝ) : ℂ)) • (Smat * (Smat * H * H - H * (Smat * H))) +
        Smat * (A1_odd * Y * H - H * (A1_odd * Y)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hSplit, Matrix.trace_add, Matrix.trace_smul, hT1, hT2, hCommH, Matrix.mul_smul,
    Matrix.trace_smul] at hTr0
  -- Simplify `Smat * Y * (Y * Smat) = Y * Y` using `hSY` and `hS2`:
  have hYY : Smat * Y * (Y * Smat) = Y * Y := by
    calc Smat * Y * (Y * Smat) = Smat * (Y * Y) * Smat := by simp only [Matrix.mul_assoc]
      _ = (Smat * Y) * (Y * Smat) := by simp only [Matrix.mul_assoc]
      _ = (Y * Smat) * (Y * Smat) := by rw [hSY]
      _ = Y * (Smat * Y) * Smat := by simp only [Matrix.mul_assoc]
      _ = Y * (Y * Smat) * Smat := by rw [hSY]
      _ = Y * Y * (Smat * Smat) := by simp only [Matrix.mul_assoc]
      _ = Y * Y := by rw [hS2, Matrix.mul_one]
  rw [hYY] at hTr0
  have hTrH2 : Matrix.trace (H * H) = ((∑ i : J, ∑ j : J, Complex.normSq (H j i) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hSym : H i j = star (H j i) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH_herm.eq i) j).symm
    rw [hSym, mul_comm, Complex.star_def, Complex.mul_conj]
  have hTrY2 : Matrix.trace (Y * Y) = ((∑ i : J, y₂ i ^ 2 : ℝ) : ℂ) := by
    simp only [Y, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, ite_true, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [hTrH2, hTrY2] at hTr0
  have hIm := congrArg Complex.im hTr0
  simp only [smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.zero_im, zero_mul, mul_zero, neg_zero,
    add_zero, zero_add, sub_zero] at hIm
  have hFrob0 : ∑ i : J, ∑ j : J, Complex.normSq (H j i) = 0 := by
    have hSumY : 0 ≤ ∑ i : J, y₂ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hSumH : 0 ≤ ∑ i : J, ∑ j : J, Complex.normSq (H j i) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    have hdr : 0 < d₁ / r := div_pos hd₁ hr
    have hdr2 : 0 < d₁ * r := mul_pos hd₁ hr
    nlinarith
  ext j i
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
    Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _).mp hFrob0 i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => Complex.normSq_nonneg _).mp h1 j
    (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp h2

/-- **Lemma R2.3b (Rigorous Derivation of `13B`'s Exact Hypothesis on `S_-^{(1)}`):**
On ANY edge `H i j ≠ 0` inside `S_-^{(1)}` (`DK v₁ i = 0 ∧ DK v₁ j = 0`) with `b v₁ = 0` and
`b v₂ = r > 0`: **`(DB v₁ i).im = (DB v₁ j).im`** unconditionally (covering BOTH `DK v₂ i + DK v₂ j ≠ 0`
via Lemma R2.1 AND `DK v₂ i + DK v₂ j = 0` via the `xy`-coefficient of `β_σ = 0`!). -/
theorem R3BlockFamily.lemma_R2_3b_im_D1_const_on_edge {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ : Fin 3 → ℝ) (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0)
    (r : ℝ) (hr : 0 < r) (hb1 : F.b v₁ = 0) (hb2 : F.b v₂ = (r : ℂ))
    (i j : M) (hij : i ≠ j) (hHij : H i j ≠ 0)
    (hi : F.DK v₁ i = 0) (hj : F.DK v₁ j = 0) :
    (F.DB v₁ i).im = (F.DB v₁ j).im := by
  by_cases h2 : F.DK v₂ i + F.DK v₂ j ≠ 0
  · obtain ⟨η, _, hd1, _, _, _⟩ :=
      F.lemma_R2_1_plane_cor v₁ v₂ hc1 hc2 r hr hb1 hb2 i j hij hHij (Or.inr h2)
    rw [hi, hj, add_zero, mul_zero] at hd1
    linarith
  · push_neg at h2
    -- Evaluate `4 β(x v₁ + v₂)^2 = |b|^2 * α^2 = 0` at `x = 1` and `x = -1`:
    have hAt : ∀ x : ℝ, (x * ((F.DB v₁ i).im - (F.DB v₁ j).im) +
        ((F.DB v₂ i).im - (F.DB v₂ j).im)) = 0 := by
      intro x
      let v := x • v₁ + (1 : ℝ) • v₂
      have hv_cK : F.cK v = 0 := by simp [v, hc1, hc2]
      have hRes := (F.lemma_R2_1_edge_phase_identity v hv_cK i j hij).2.2 hHij
      have hα0 : F.DK v i + F.DK v j = 0 := by
        simp only [v, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi, hj,
          mul_zero, zero_add, one_mul]; exact h2
      have hbv : F.b v = (r : ℂ) := by simp [v, hb1, hb2]
      have hβv : ((F.DB v i - F.DB v j) * star (F.b v)).im =
          r * (x * ((F.DB v₁ i).im - (F.DB v₁ j).im) + ((F.DB v₂ i).im - (F.DB v₂ j).im)) := by
        rw [hbv]
        simp only [v, map_add, map_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
          Complex.star_def, Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, Complex.add_im, one_mul, mul_zero, zero_add]
        ring
      rw [hα0, hβv] at hRes
      have hβ0 : r * (x * ((F.DB v₁ i).im - (F.DB v₁ j).im) +
          ((F.DB v₂ i).im - (F.DB v₂ j).im)) = 0 := by nlinarith
      exact (mul_eq_zero.mp hβ0).resolve_left hr.ne'
    have h1 := hAt 1
    have hm1 := hAt (-1)
    linarith

/-- **Theorem 13B (Generalized Complex-`H`, Complex-`D₂`, Arbitrary-`D_{K,2}` 4-Line Frobenius-Norm Kill):**
Given `F : R3BlockFamily M H (-1)`, `IsOrientedONB v₁ v₂ v₃`, `cK v₁ = cK v₂ = 0`, `b v₁ = 0`,
`b v₂ = r > 0`, and two subsets `Jα Jβ : Finset M` on which:
- `DK v₁ = 0` on `Jα ∪ Jβ`,
- `DB v₁ = (lamα + i c₁)` on `Jα` and `(lamβ + i c₁)` on `Jβ` with `lamα ≠ lamβ`,
- `A v₁` is block-diagonal across `Jα` and `Jβ` (`∀ k, (i ∈ Jα ∧ k ∉ Jα → A v₁ i k = 0) ∧ (k ∉ Jβ ∧ j ∈ Jβ → A v₁ k j = 0)` —
  which follows automatically from `[A v₁, DB v₁] = 0` when `Jα, Jβ` are distinct eigenspaces of `Re(DB v₁)`!).
Then **`∀ i ∈ Jα, ∀ j ∈ Jβ, H i j = 0`**! -/
theorem R3BlockFamily.theorem_13B_complex_frobenius_kill {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0)
    (r : ℝ) (hr : 0 < r) (hb1 : F.b v₁ = 0) (hb2 : F.b v₂ = (r : ℂ))
    (Jα Jβ : Finset M) (lamα lamβ c₁ : ℝ) (hlam : lamα ≠ lamβ)
    (hDK1_α : ∀ i ∈ Jα, F.DK v₁ i = 0) (hDK1_β : ∀ j ∈ Jβ, F.DK v₁ j = 0)
    (hDB1_α : ∀ i ∈ Jα, F.DB v₁ i = (lamα : ℂ) + Complex.I * (c₁ : ℂ))
    (hDB1_β : ∀ j ∈ Jβ, F.DB v₁ j = (lamβ : ℂ) + Complex.I * (c₁ : ℂ))
    (hA1_α : ∀ i ∈ Jα, ∀ k, k ∉ Jα → F.A v₁ i k = 0)
    (hA1_β : ∀ j ∈ Jβ, ∀ k, k ∉ Jβ → F.A v₁ k j = 0) :
    ∀ i ∈ Jα, ∀ j ∈ Jβ, H i j = 0 := by
  have hDisj : ∀ i ∈ Jα, ∀ j ∈ Jβ, i ≠ j := by
    intro i hi j hj heq; subst heq
    have h1 := hDB1_α i hi
    have h2 := hDB1_β i hj
    have hEq : (lamα : ℂ) = (lamβ : ℂ) := by linear_combination h2 - h1
    exact hlam (Complex.ofReal_injective hEq)
  have hB1_diag : F.B v₁ = Matrix.diagonal (F.DB v₁) := by
    rw [F.hB v₁, hb1, zero_smul, add_zero]
  have hE1_eq : F.E v₁ = Matrix.diagonal (fun k => (F.DK v₁ k : ℂ)) - F.A v₁ := by
    rw [F.eq_E_of_equatorial v₁, hc1, Complex.ofReal_zero, zero_smul, add_zero]
  have hE2_eq : F.E v₂ = Matrix.diagonal (fun k => (F.DK v₂ k : ℂ)) - F.A v₂ := by
    rw [F.eq_E_of_equatorial v₂, hc2, Complex.ofReal_zero, zero_smul, add_zero]
  -- Define the `(Jα, Jβ)` block commutator `D_diff i j := ∑ k ∈ Jα, A₁ i k * H k j - ∑ k ∈ Jβ, H i k * A₁ k j`!
  let D_diff : M → M → ℂ := fun i j =>
    (∑ k ∈ Jα, F.A v₁ i k * H k j) - (∑ k ∈ Jβ, H i k * F.A v₁ k j)
  -- Step 1: From `{U₁, U₂}_{01}` on `(i, j) ∈ Jα × Jβ`, exact formula `A₂ i j = (r / (lamα - lamβ)) * D_diff i j`!
  have hA2_formula : ∀ i ∈ Jα, ∀ j ∈ Jβ,
      F.A v₂ i j = ((r / (lamα - lamβ) : ℝ) : ℂ) * D_diff i j := by
    intro i hi j hj
    have hij : i ≠ j := hDisj i hi j hj
    have hAnti := congrFun (congrFun (F.hAnti01 v₁ v₂ v₃ hONB) i) j
    rw [hB1_diag, hE1_eq, hE2_eq, F.hB v₂, hb2] at hAnti
    -- Expand `(A₁ B₂ + B₁ E₂ + A₂ B₁ + B₂ E₁) i j = 0` at `i ∈ Jα, j ∈ Jβ` (`DK₁ j = 0`, `DB₁ i - DB₁ j = lamα - lamβ`)!
    have hT1 : (F.A v₁ * (Matrix.diagonal (F.DB v₂) + (r : ℂ) • H)) i j =
        (r : ℂ) * ∑ k ∈ Jα, F.A v₁ i k * H k j := by
      rw [Matrix.mul_add, Matrix.mul_smul]
      simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
      have hA1_ij : F.A v₁ i j = 0 := hA1_α i hi j (fun hjα => hDisj j hjα j hj rfl)
      rw [hA1_ij, zero_mul, zero_add, Matrix.mul_apply]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ Jα)]
      intro k _ hk; rw [hA1_α i hi k hk, zero_mul]
    have hT2 : (Matrix.diagonal (F.DB v₁) * (Matrix.diagonal (fun k => (F.DK v₂ k : ℂ)) - F.A v₂)) i j =
        -F.DB v₁ i * F.A v₂ i j := by
      rw [Matrix.mul_sub, Matrix.diagonal_mul_diagonal]
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.diagonal_apply, hij, ite_false,
        zero_sub, neg_mul]
    have hT3 : (F.A v₂ * Matrix.diagonal (F.DB v₁)) i j = F.A v₂ i j * F.DB v₁ j := by
      rw [Matrix.mul_diagonal]
    have hT4 : ((Matrix.diagonal (F.DB v₂) + (r : ℂ) • H) *
        (Matrix.diagonal (fun k => (F.DK v₁ k : ℂ)) - F.A v₁)) i j =
        -(r : ℂ) * ∑ k ∈ Jβ, H i k * F.A v₁ k j := by
      rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.diagonal_mul_diagonal,
        Matrix.smul_mul, Matrix.smul_mul]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply, hij, ite_false,
        zero_add, hDK1_β j hj, Complex.ofReal_zero, mul_zero]
      have hA1_ij : F.A v₁ i j = 0 := hA1_α i hi j (fun hjα => hDisj j hjα j hj rfl)
      rw [hA1_ij, mul_zero, zero_add, zero_sub, neg_mul, Matrix.mul_apply]
      congr 2
      rw [← Finset.sum_subset (Finset.subset_univ Jβ)]
      intro k _ hk; rw [hA1_β j hj k hk, mul_zero]
    have hSum0 : (r : ℂ) * D_diff i j - ((lamα - lamβ : ℝ) : ℂ) * F.A v₂ i j = 0 := by
      have h0 : (F.A v₁ * (Matrix.diagonal (F.DB v₂) + (r : ℂ) • H)) i j +
          (Matrix.diagonal (F.DB v₁) * (Matrix.diagonal (fun k => (F.DK v₂ k : ℂ)) - F.A v₂)) i j +
          (F.A v₂ * Matrix.diagonal (F.DB v₁)) i j +
          ((Matrix.diagonal (F.DB v₂) + (r : ℂ) • H) *
            (Matrix.diagonal (fun k => (F.DK v₁ k : ℂ)) - F.A v₁)) i j = 0 := by
        simpa only [Matrix.add_apply, Matrix.zero_apply] using hAnti
      rw [hT1, hT2, hT3, hT4, hDB1_α i hi, hDB1_β j hj] at h0
      simp only [D_diff]; push_cast; linear_combination h0
    have hne : ((lamα - lamβ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlam)
    have hMul : ((lamα - lamβ : ℝ) : ℂ) * F.A v₂ i j = (r : ℂ) * D_diff i j := by
      linear_combination -hSum0
    have hRes : F.A v₂ i j = (r : ℂ) / ((lamα - lamβ : ℝ) : ℂ) * D_diff i j := by
      rw [div_mul_eq_mul_div, eq_div_iff hne]; linear_combination hMul
    simpa only [Complex.ofReal_div] using hRes
  -- Step 2: From `K₃ = A₃ + E₃ = -i ([A₁, A₂] + [B₁ᴴ, B₂] - A₁ DK₂)` (using `{U₁, U₂}_{00} = 0`),
  -- compute `(K₃) i j = cK v₃ * H i j` at `(i, j) ∈ Jα × Jβ`:
  have hK3_ij : ∀ i ∈ Jα, ∀ j ∈ Jβ,
      (F.cK v₃ : ℂ) * H i j =
        -Complex.I * ((∑ k ∈ Jα, F.A v₁ i k * F.A v₂ k j) - (∑ k ∈ Jβ, F.A v₂ i k * F.A v₁ k j) +
          (r : ℂ) * ((lamα - lamβ : ℝ) : ℂ) * H i j) := by
    intro i hi j hj
    have hij : i ≠ j := hDisj i hi j hj
    have hP00 := congrFun (congrFun (F.hProd00 v₁ v₂ v₃ hONB) i) j
    have hP11 := congrFun (congrFun (F.hProd11 v₁ v₂ v₃ hONB) i) j
    have hAnti00 := congrFun (congrFun (F.hAnti00 v₁ v₂ v₃ hONB) i) j
    -- `i (A₃ + E₃) = A₁ A₂ + B₁ B₂ᴴ + B₁ᴴ B₂ + E₁ E₂`, subtract `{U₁, U₂}_{00} = 0`:
    have hComb : Complex.I * (F.A v₃ i j + F.E v₃ i j) =
        ((F.A v₁ * F.A v₂ - F.A v₂ * F.A v₁) i j +
         ((F.B v₁)ᴴ * F.B v₂ - F.B v₂ * (F.B v₁)ᴴ) i j -
         (F.A v₁ * Matrix.diagonal (fun k => (F.DK v₂ k : ℂ))) i j) := by
      -- First expand `E₁ * E₂` at `(i, j)` using `DK₁ i = 0`:
      have hE1E2 : (F.E v₁ * F.E v₂) i j =
          (F.A v₁ * F.A v₂) i j - (F.A v₁ * Matrix.diagonal (fun k => (F.DK v₂ k : ℂ))) i j := by
        rw [hE1_eq, hE2_eq]
        have hExp : (Matrix.diagonal (fun k => (F.DK v₁ k : ℂ)) - F.A v₁) *
            (Matrix.diagonal (fun k => (F.DK v₂ k : ℂ)) - F.A v₂) =
            Matrix.diagonal (fun k => (F.DK v₁ k : ℂ)) * Matrix.diagonal (fun k => (F.DK v₂ k : ℂ)) -
            Matrix.diagonal (fun k => (F.DK v₁ k : ℂ)) * F.A v₂ -
            F.A v₁ * Matrix.diagonal (fun k => (F.DK v₂ k : ℂ)) + F.A v₁ * F.A v₂ := by
          noncomm_ring
        rw [hExp]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul, Matrix.diagonal_apply, hij, ite_false, hDK1_α i hi,
          Complex.ofReal_zero, zero_mul, sub_zero, zero_sub]
        ring
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at hP00 hP11 hAnti00 ⊢
      linear_combination -hP00 - hP11 + hAnti00 + hE1E2
    have hK3_lhs : F.A v₃ i j + F.E v₃ i j = (F.cK v₃ : ℂ) * H i j := by
      have hK := congrFun (congrFun (F.hK v₃) i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
        Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, Matrix.neg_apply,
        sub_neg_eq_add, hij, ite_false, zero_add, smul_eq_mul] at hK
      linear_combination hK
    have hADK0 : (F.A v₁ * Matrix.diagonal (fun k => (F.DK v₂ k : ℂ))) i j = 0 := by
      rw [Matrix.mul_diagonal]
      rw [hA1_α i hi j (fun hjα => hDisj j hjα j hj rfl), zero_mul]
    have hBcomm : ((F.B v₁)ᴴ * F.B v₂ - F.B v₂ * (F.B v₁)ᴴ) i j =
        (r : ℂ) * ((lamα - lamβ : ℝ) : ℂ) * H i j := by
      rw [hB1_diag, F.hB v₂, hb2]
      have hB1H : (Matrix.diagonal (F.DB v₁))ᴴ = Matrix.diagonal (fun k => star (F.DB v₁ k)) := by
        ext a c; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : c = a
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hB1H, Matrix.mul_add, Matrix.add_mul, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, hij, ite_false, zero_add,
        hDB1_α i hi, hDB1_β j hj, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      push_cast; ring
    have hAcomm : (F.A v₁ * F.A v₂ - F.A v₂ * F.A v₁) i j =
        (∑ k ∈ Jα, F.A v₁ i k * F.A v₂ k j) - (∑ k ∈ Jβ, F.A v₂ i k * F.A v₁ k j) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      congr 1
      · rw [← Finset.sum_subset (Finset.subset_univ Jα)]
        intro k _ hk; rw [hA1_α i hi k hk, zero_mul]
      · rw [← Finset.sum_subset (Finset.subset_univ Jβ)]
        intro k _ hk; rw [hA1_β j hj k hk, mul_zero]
    rw [hK3_lhs, hADK0, hBcomm, hAcomm, sub_zero] at hComb
    have hMulI := congrArg (-Complex.I * ·) hComb
    have hI2 : -Complex.I * Complex.I = 1 := by
      rw [neg_mul, show Complex.I * Complex.I = -1 from Complex.I_mul_I, neg_neg]
    calc (F.cK v₃ : ℂ) * H i j = (-Complex.I * Complex.I) * ((F.cK v₃ : ℂ) * H i j) := by
            rw [hI2, one_mul]
      _ = -Complex.I * (Complex.I * ((F.cK v₃ : ℂ) * H i j)) := by ring
      _ = _ := hMulI
  -- Step 3: Take Hilbert-Schmidt inner product `∑ i ∈ Jα, ∑ j ∈ Jβ, star (H i j) * (cK v₃ * H i j)`!
  have hIP : (F.cK v₃ : ℂ) * ((∑ i ∈ Jα, ∑ j ∈ Jβ, Complex.normSq (H i j) : ℝ) : ℂ) =
      -Complex.I * (((r / (lamα - lamβ) : ℝ) : ℂ) *
        (((∑ i ∈ Jα, ∑ j ∈ Jβ, Complex.normSq (D_diff i j) : ℝ) : ℂ) +
         (((lamα - lamβ) ^ 2 : ℝ) : ℂ) *
          ((∑ i ∈ Jα, ∑ j ∈ Jβ, Complex.normSq (H i j) : ℝ) : ℂ))) := by
    have hLHS : ∑ i ∈ Jα, ∑ j ∈ Jβ, star (H i j) * ((F.cK v₃ : ℂ) * H i j) =
        (F.cK v₃ : ℂ) * ((∑ i ∈ Jα, ∑ j ∈ Jβ, Complex.normSq (H i j) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, ← Complex.mul_conj]; ring
    rw [← hLHS]
    have hTerm : ∀ i ∈ Jα, ∀ j ∈ Jβ,
        star (H i j) * ((F.cK v₃ : ℂ) * H i j) =
          -Complex.I * (star (H i j) * ((∑ k ∈ Jα, F.A v₁ i k * F.A v₂ k j) -
            (∑ k ∈ Jβ, F.A v₂ i k * F.A v₁ k j)) +
            (r : ℂ) * ((lamα - lamβ : ℝ) : ℂ) * (Complex.normSq (H i j) : ℂ)) := by
      intro i hi j hj
      rw [hK3_ij i hi j hj, ← Complex.mul_conj, Complex.star_def]
      ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hTerm i hi j hj]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    -- Show `∑ i ∈ Jα, ∑ j ∈ Jβ, star (H i j) * (∑ k ∈ Jα, A₁ i k A₂ k j - ∑ k ∈ Jβ, A₂ i k A₁ k j)`
    -- equals `(r / (lamα - lamβ)) * ∑ i ∈ Jα, ∑ j ∈ Jβ, normSq (D_diff i j)`!
    have hFrobD :
        ∑ i ∈ Jα, ∑ j ∈ Jβ, star (H i j) *
          ((∑ k ∈ Jα, F.A v₁ i k * F.A v₂ k j) - (∑ k ∈ Jβ, F.A v₂ i k * F.A v₁ k j)) =
        ((r / (lamα - lamβ) : ℝ) : ℂ) * ((∑ i ∈ Jα, ∑ j ∈ Jβ, Complex.normSq (D_diff i j) : ℝ) : ℂ) := by
      have hA_sym : ∀ r c : M, star (F.A v₁ c r) = F.A v₁ r c := fun r c => by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (F.A_herm v₁).eq r) c
      have hPartA :
          ∑ i ∈ Jα, ∑ j ∈ Jβ, star (H i j) * (∑ k ∈ Jα, F.A v₁ i k * F.A v₂ k j) =
          ∑ k ∈ Jα, ∑ j ∈ Jβ, star (∑ i ∈ Jα, F.A v₁ k i * H i j) * F.A v₂ k j := by
        simp_rw [Finset.mul_sum]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul', hA_sym i k]; ring
      have hPartB :
          ∑ i ∈ Jα, ∑ j ∈ Jβ, star (H i j) * (∑ k ∈ Jβ, F.A v₂ i k * F.A v₁ k j) =
          ∑ i ∈ Jα, ∑ k ∈ Jβ, star (∑ j ∈ Jβ, H i j * F.A v₁ j k) * F.A v₂ i k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul', hA_sym k j]; ring
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hPartA, hPartB]
      calc (∑ k ∈ Jα, ∑ j ∈ Jβ, star (∑ i ∈ Jα, F.A v₁ k i * H i j) * F.A v₂ k j) -
            (∑ i ∈ Jα, ∑ k ∈ Jβ, star (∑ j ∈ Jβ, H i j * F.A v₁ j k) * F.A v₂ i k)
          = ∑ i ∈ Jα, ∑ j ∈ Jβ, star (D_diff i j) * F.A v₂ i j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [D_diff, star_sub, sub_mul]
        _ = ∑ i ∈ Jα, ∑ j ∈ Jβ, ((r / (lamα - lamβ) : ℝ) : ℂ) * (Complex.normSq (D_diff i j) : ℂ) := by
            refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
            rw [hA2_formula i hi j hj, ← Complex.mul_conj, Complex.star_def]; ring
        _ = _ := by simp only [Complex.ofReal_sum, Finset.mul_sum]
    rw [hFrobD]
    have hAlg : (r : ℂ) * ((lamα - lamβ : ℝ) : ℂ) =
        ((r / (lamα - lamβ) : ℝ) : ℂ) * (((lamα - lamβ) ^ 2 : ℝ) : ℂ) := by
      have hne : lamα - lamβ ≠ 0 := sub_ne_zero.mpr hlam
      norm_cast; field_simp [hne]
    rw [mul_add]
    congr 1
    simp only [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    linear_combination (Complex.normSq (H i j) : ℂ) * hAlg
  -- Step 4: Equate imaginary parts! LHS is purely real (`im = 0`), RHS is strictly imaginary!
  have hIm := congrArg Complex.im hIP
  simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    zero_mul, mul_zero, neg_zero, add_zero, zero_add, sub_zero] at hIm
  have hFrobH0 : ∑ i ∈ Jα, ∑ j ∈ Jβ, Complex.normSq (H i j) = 0 := by
    have hD_nn : 0 ≤ ∑ i ∈ Jα, ∑ j ∈ Jβ, Complex.normSq (D_diff i j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    have hH_nn : 0 ≤ ∑ i ∈ Jα, ∑ j ∈ Jβ, Complex.normSq (H i j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    have hne : r / (lamα - lamβ) ≠ 0 := div_ne_zero hr.ne' (sub_ne_zero.mpr hlam)
    have hSq : 0 < (lamα - lamβ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hlam)
    have hSum0 : (∑ i ∈ Jα, ∑ j ∈ Jβ, Complex.normSq (D_diff i j)) +
        (lamα - lamβ) ^ 2 * (∑ i ∈ Jα, ∑ j ∈ Jβ, Complex.normSq (H i j)) = 0 := by
      have hProd : (r / (lamα - lamβ)) *
          ((∑ i ∈ Jα, ∑ j ∈ Jβ, Complex.normSq (D_diff i j)) +
           (lamα - lamβ) ^ 2 * (∑ i ∈ Jα, ∑ j ∈ Jβ, Complex.normSq (H i j))) = 0 := by linarith
      exact (mul_eq_zero.mp hProd).resolve_left hne
    nlinarith
  intro i hi j hj
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
    Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _).mp hFrobH0 i hi
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => Complex.normSq_nonneg _).mp h1 j hj
  exact Complex.normSq_eq_zero.mp h2

/-- **Theorem R2.3b (Subcase-A 1-Line / 3-Line `c₃ = 0` Trace Kill):**
On any finite subspace/block where `A₁` (Hermitian) commutes with `H_sub` (`A₁ * H_sub = H_sub * A₁`)
and `c₃ • H_sub = -i • (A₁ * A₂ - A₂ * A₁)` with `H_sub ≠ 0`: **`c₃ = 0`**! -/
theorem theorem_R2_3b_subcaseA_c3_zero {J : Type*} [Fintype J] [DecidableEq J]
    (H_sub A₁ A₂ : CMatrix J J) (hH_ne : H_sub ≠ 0) (hA₁ : A₁.IsHermitian)
    (hComm : A₁ * H_sub = H_sub * A₁) (c₃ : ℝ)
    (hEq : (c₃ : ℂ) • H_sub = (-Complex.I) • (A₁ * A₂ - A₂ * A₁)) :
    c₃ = 0 := by
  have hTr : Matrix.trace (H_subᴴ * ((c₃ : ℂ) • H_sub)) = 0 := by
    rw [hEq, Matrix.mul_smul, Matrix.trace_smul]
    have hZero : Matrix.trace (H_subᴴ * (A₁ * A₂ - A₂ * A₁)) = 0 := by
      have hAdj : H_subᴴ * A₁ = A₁ * H_subᴴ := by
        have h1 := congrArg Matrix.conjTranspose hComm
        simpa only [Matrix.conjTranspose_mul, hA₁.eq] using h1
      rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, hAdj,
        Matrix.mul_assoc, Matrix.trace_mul_comm A₁, ← Matrix.mul_assoc, sub_self]
    rw [hZero, smul_zero]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hTr
  have hNorm_pos : 0 < ∑ i : J, ∑ j : J, Complex.normSq (H_sub j i) := by
    by_contra hle
    have h0 : ∑ i : J, ∑ j : J, Complex.normSq (H_sub j i) = 0 :=
      le_antisymm (not_lt.mp hle)
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
    apply hH_ne; ext j i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _).mp h0 i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => Complex.normSq_nonneg _).mp h1 j
      (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp h2
  have hTrEq : Matrix.trace (H_subᴴ * H_sub) = ((∑ i : J, ∑ j : J, Complex.normSq (H_sub j i) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  rw [hTrEq] at hTr
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hTr).resolve_right (Complex.ofReal_ne_zero.mpr hNorm_pos.ne'))

/-- **Theorem R3.1 (Case 3 `rank_ℝ(b|_P) = 2` Quadratic-Form Rank Kill):**
If `b v₁` and `b v₂` are `ℝ`-linearly independent in `ℂ` (equivalently `(b v₁ * star (b v₂)).im ≠ 0`),
then on EVERY edge `H i j ≠ 0`, `DK v₁ i + DK v₁ j = 0 ∧ DK v₂ i + DK v₂ j = 0`!
(In particular, zero crossing edges between `S_+` and `S_-`, and every `J ⊆ S_+` is bipartite!) -/
theorem R3BlockFamily.theorem_R3_1_rank2_bipartite_edges {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ : Fin 3 → ℝ) (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0)
    (hRank2 : (F.b v₁ * star (F.b v₂)).im ≠ 0)
    (i j : M) (hij : i ≠ j) (hHij : H i j ≠ 0) :
    F.DK v₁ i + F.DK v₁ j = 0 ∧ F.DK v₂ i + F.DK v₂ j = 0 := by
  let a1 : ℝ := F.DK v₁ i + F.DK v₁ j
  let a2 : ℝ := F.DK v₂ i + F.DK v₂ j
  by_contra hNot
  -- Since `(a1, a2) ≠ (0, 0)`, pick a nonzero vector `(x₀, y₀) = (-a2, a1)` with `a1 * x₀ + a2 * y₀ = 0`!
  -- Also pick `(x₁, y₁) = (a1, a2)` with `a1 * x₁ + a2 * y₁ = a1^2 + a2^2 > 0`!
  -- Wait: on `v(t) = (x₀ + t x₁) v₁ + (y₀ + t y₁) v₂`, Lemma R2.1 gives `4 β(t)^2 = |b(t)|^2 * (t (a1^2 + a2^2))^2`.
  -- Notice `β(t)` is a quadratic polynomial in `t` with `β(0) = 0`, so `β(t) = t * (p + q t)`.
  -- Dividing by `t^2` for `t ≠ 0` gives `4 (p + q t)^2 = (a1^2 + a2^2)^2 * |b(t)|^2` for all `t ≠ 0`,
  -- contradicting strict positivity of `|b(t)|^2` (discriminant of `|b(t)|^2` is `< 0`, whereas `(p + q t)^2` has discriminant `= 0`!)!
  have ha_pos : 0 < a1 ^ 2 + a2 ^ 2 := by
    have : a1 ≠ 0 ∨ a2 ≠ 0 := by tauto
    rcases this with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg a1, sq_nonneg a2]
  let w₀ : Fin 3 → ℝ := (-a2) • v₁ + a1 • v₂
  let w₁ : Fin 3 → ℝ := a1 • v₁ + a2 • v₂
  let bw₀ : ℂ := F.b w₀
  let bw₁ : ℂ := F.b w₁
  -- Check `(bw₀ * star bw₁).im ≠ 0` (det = -(a1^2 + a2^2) * Im(b₁ b₂*) ≠ 0)!
  have hDet_ne : (bw₀ * star bw₁).im ≠ 0 := by
    have hEq : (bw₀ * star bw₁).im = -(a1 ^ 2 + a2 ^ 2) * (F.b v₁ * star (F.b v₂)).im := by
      have hAlg : bw₀ * star bw₁ =
          ((-(a1 * a2) * Complex.normSq (F.b v₁) + a1 * a2 * Complex.normSq (F.b v₂) : ℝ) : ℂ) +
          ((-(a2 ^ 2) : ℝ) : ℂ) * (F.b v₁ * star (F.b v₂)) +
          ((a1 ^ 2 : ℝ) : ℂ) * (F.b v₂ * star (F.b v₁)) := by
        simp only [bw₀, bw₁, w₀, w₁, map_add, map_smul, Complex.real_smul, star_add, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        have hN1 : F.b v₁ * (starRingEnd ℂ) (F.b v₁) = (Complex.normSq (F.b v₁) : ℂ) :=
          Complex.mul_conj _
        have hN2 : F.b v₂ * (starRingEnd ℂ) (F.b v₂) = (Complex.normSq (F.b v₂) : ℂ) :=
          Complex.mul_conj _
        push_cast
        linear_combination -(a1 * a2 : ℂ) * hN1 + (a1 * a2 : ℂ) * hN2
      have hS : (F.b v₂ * star (F.b v₁)).im = -(F.b v₁ * star (F.b v₂)).im := by
        have h1 : (starRingEnd ℂ) (F.b v₁ * star (F.b v₂)) = F.b v₂ * star (F.b v₁) := by
          simp [mul_comm]
        rw [← h1, Complex.conj_im]
      rw [hAlg]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, zero_add, add_zero, hS]
      ring
    rw [hEq]
    exact mul_ne_zero (neg_ne_zero.mpr ha_pos.ne') hRank2
  -- Evaluate Lemma R2.1 at `v(t) = w₀ + t • w₁`:
  let β_fn : ℝ → ℝ := fun t => ((F.DB (w₀ + t • w₁) i - F.DB (w₀ + t • w₁) j) * star (F.b (w₀ + t • w₁))).im
  have hQuad_t : ∀ t : ℝ,
      4 * β_fn t ^ 2 = Complex.normSq (bw₀ + (t : ℂ) * bw₁) * (t * (a1 ^ 2 + a2 ^ 2)) ^ 2 := by
    intro t
    have hv_cK : F.cK (w₀ + t • w₁) = 0 := by simp [w₀, w₁, hc1, hc2]
    have hRes := (F.lemma_R2_1_edge_phase_identity (w₀ + t • w₁) hv_cK i j hij).2.2 hHij
    have hα : F.DK (w₀ + t • w₁) i + F.DK (w₀ + t • w₁) j = t * (a1 ^ 2 + a2 ^ 2) := by
      simp only [w₀, w₁, a1, a2, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hbt : F.b (w₀ + t • w₁) = bw₀ + (t : ℂ) * bw₁ := by
      simp only [bw₀, bw₁, map_add, map_smul, Complex.real_smul]
    dsimp only [β_fn]
    rw [hα, hbt] at hRes
    rw [hbt]
    exact hRes
  -- Write `β_fn t = c0 + c1 * t + c2 * t^2`; at `t = 0`, `c0 = 0`, so `β_fn t = t * (c1 + c2 * t)`!
  let c0 : ℝ := ((F.DB w₀ i - F.DB w₀ j) * star bw₀).im
  let c1 : ℝ := ((F.DB w₀ i - F.DB w₀ j) * star bw₁ + (F.DB w₁ i - F.DB w₁ j) * star bw₀).im
  let c2 : ℝ := ((F.DB w₁ i - F.DB w₁ j) * star bw₁).im
  have hβ_poly : ∀ t : ℝ, β_fn t = c0 + c1 * t + c2 * t ^ 2 := by
    intro t
    dsimp only [β_fn, c0, c1, c2, bw₀, bw₁]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hExp :
        ((F.DB w₀ i + (t : ℂ) * F.DB w₁ i) - (F.DB w₀ j + (t : ℂ) * F.DB w₁ j)) *
          ((starRingEnd ℂ) (F.b w₀) + (t : ℂ) * (starRingEnd ℂ) (F.b w₁)) =
        (F.DB w₀ i - F.DB w₀ j) * (starRingEnd ℂ) (F.b w₀) +
        (t : ℂ) * ((F.DB w₀ i - F.DB w₀ j) * (starRingEnd ℂ) (F.b w₁) +
          (F.DB w₁ i - F.DB w₁ j) * (starRingEnd ℂ) (F.b w₀)) +
        ((t ^ 2 : ℝ) : ℂ) * ((F.DB w₁ i - F.DB w₁ j) * (starRingEnd ℂ) (F.b w₁)) := by
      push_cast; ring
    rw [hExp]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    ring
  have hc0 : c0 = 0 := by
    have h0 := hQuad_t 0
    rw [hβ_poly 0] at h0
    nlinarith
  -- For every `t ≠ 0`, divide by `t^2`: `4 (c1 + c2 t)^2 = (a1^2 + a2^2)^2 * normSq(bw₀ + t bw₁)`!
  have hIdent : ∀ t : ℝ, t ≠ 0 →
      4 * (c1 + c2 * t) ^ 2 = (a1 ^ 2 + a2 ^ 2) ^ 2 * Complex.normSq (bw₀ + (t : ℂ) * bw₁) := by
    intro t ht
    have h1 := hQuad_t t
    rw [hβ_poly t, hc0, zero_add] at h1
    have hF : t ^ 2 * (4 * (c1 + c2 * t) ^ 2 -
        (a1 ^ 2 + a2 ^ 2) ^ 2 * Complex.normSq (bw₀ + (t : ℂ) * bw₁)) = 0 := by
      linear_combination h1
    linarith [(mul_eq_zero.mp hF).resolve_left (pow_ne_zero 2 ht)]
  -- Match coefficients of `1, t, t^2` by evaluating at `t = 1, -1, 2`!
  have hNS_exp : ∀ t : ℝ, Complex.normSq (bw₀ + (t : ℂ) * bw₁) =
      Complex.normSq bw₀ + 2 * (bw₀ * star bw₁).re * t + Complex.normSq bw₁ * t ^ 2 := by
    intro t
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, zero_mul, sub_zero, add_zero]
    ring
  have h1 := hIdent 1 one_ne_zero
  have hm1 := hIdent (-1) (by norm_num)
  have h2 := hIdent 2 (by norm_num)
  rw [hNS_exp] at h1 hm1 h2
  -- Extract the 3 polynomial coefficients: `4 c1^2 = S^2 |bw₀|^2`, `4 c1 c2 = S^2 Re(bw₀ bw₁*)`, `4 c2^2 = S^2 |bw₁|^2`!
  have hC0 : 4 * c1 ^ 2 = (a1 ^ 2 + a2 ^ 2) ^ 2 * Complex.normSq bw₀ := by linarith
  have hC1 : 4 * (c1 * c2) = (a1 ^ 2 + a2 ^ 2) ^ 2 * (bw₀ * star bw₁).re := by linarith
  have hC2 : 4 * c2 ^ 2 = (a1 ^ 2 + a2 ^ 2) ^ 2 * Complex.normSq bw₁ := by linarith
  -- Discriminant identity: `|bw₀|^2 |bw₁|^2 - Re(bw₀ bw₁*)^2 = Im(bw₀ bw₁*)^2 > 0`, contradicting `(4 c1^2)(4 c2^2) = (4 c1 c2)^2`!
  have hDisc0 : (a1 ^ 2 + a2 ^ 2) ^ 4 *
      (Complex.normSq bw₀ * Complex.normSq bw₁ - (bw₀ * star bw₁).re ^ 2) = 0 := by
    have hP1 : (4 * c1 ^ 2) * (4 * c2 ^ 2) =
        (a1 ^ 2 + a2 ^ 2) ^ 4 * (Complex.normSq bw₀ * Complex.normSq bw₁) := by
      rw [hC0, hC2]; ring
    have hP2 : (4 * (c1 * c2)) ^ 2 = (a1 ^ 2 + a2 ^ 2) ^ 4 * (bw₀ * star bw₁).re ^ 2 := by
      rw [hC1]; ring
    linear_combination hP2 - hP1
  have hLagrange : Complex.normSq bw₀ * Complex.normSq bw₁ - (bw₀ * star bw₁).re ^ 2 =
      (bw₀ * star bw₁).im ^ 2 := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hLagrange] at hDisc0
  have hPos : 0 < (a1 ^ 2 + a2 ^ 2) ^ 4 * (bw₀ * star bw₁).im ^ 2 :=
    mul_pos (pow_pos ha_pos 4) (sq_pos_of_ne_zero hDet_ne)
  linarith

/-- Standard 2×2 Pauli `X` matrix on `Qubit = Fin 2`. -/
def pauliX : CMatrix Qubit Qubit := !![0, 1; 1, 0]

/-- Standard 2×2 Pauli `Y` matrix on `Qubit = Fin 2`. -/
def pauliY : CMatrix Qubit Qubit := !![0, -Complex.I; Complex.I, 0]

/-- Standard 2×2 Pauli `Z` matrix on `Qubit = Fin 2`. -/
def pauliZ : CMatrix Qubit Qubit := !![1, 0; 0, -1]

/-- **Theorem R3.3 (5-Line Pauli-Sum Identity & Arbitrary-Multiplicity Pure-Choi Collapse):**
Let `V` be ANY finite multiplicity space, `x y : Fin 3 → ℝ`, and `A : Fin 3 → CMatrix V V` Hermitian
such that the three involutions `U k := (x k : ℂ) • (pauliX ⊗ₖ 1) + (y k : ℂ) • (pauliY ⊗ₖ 1) + (pauliZ ⊗ₖ A k)`
satisfy:
- `A k * A k = ((1 - x k ^ 2 - y k ^ 2 : ℝ) : ℂ) • 1` (from `U k ^ 2 = 1`),
- `∑ k, U k * (pauliX ⊗ₖ 1) * U k = -(pauliX ⊗ₖ 1)` and `∑ k, U k * (pauliY ⊗ₖ 1) * U k = -(pauliY ⊗ₖ 1)`,
- `U 0 * U 1 = Complex.I • U 2` (orientation).
Then:
1. `vec3Dot x x = 1 ∧ vec3Dot y y = 1 ∧ vec3Dot x y = 0` (hence `∑ k, (x k ^ 2 + y k ^ 2) = 2`),
2. For EVERY `k : Fin 3`, **`A k = ((vec3Cross x y k : ℝ) : ℂ) • (1 : CMatrix V V)`** (strictly scalar on `V`, forcing Pure-Choi!). -/
theorem theorem_R3_3_pauli_sum_pure_choi {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (x y : Fin 3 → ℝ) (A : Fin 3 → CMatrix V V)
    (hSq : ∀ k : Fin 3, A k * A k = ((1 - x k ^ 2 - y k ^ 2 : ℝ) : ℂ) • (1 : CMatrix V V))
    (hTwirlX :
      let U : Fin 3 → CMatrix (Qubit × V) (Qubit × V) := fun k =>
        (x k : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) +
        (y k : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) +
        (pauliZ ⊗ₖ A k)
      ∑ k : Fin 3, U k * (pauliX ⊗ₖ (1 : CMatrix V V)) * U k = -(pauliX ⊗ₖ (1 : CMatrix V V)))
    (hTwirlY :
      let U : Fin 3 → CMatrix (Qubit × V) (Qubit × V) := fun k =>
        (x k : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) +
        (y k : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) +
        (pauliZ ⊗ₖ A k)
      ∑ k : Fin 3, U k * (pauliY ⊗ₖ (1 : CMatrix V V)) * U k = -(pauliY ⊗ₖ (1 : CMatrix V V)))
    (hOrient :
      let U : Fin 3 → CMatrix (Qubit × V) (Qubit × V) := fun k =>
        (x k : ℂ) • (pauliX ⊗ₖ (1 : CMatrix V V)) +
        (y k : ℂ) • (pauliY ⊗ₖ (1 : CMatrix V V)) +
        (pauliZ ⊗ₖ A k)
      U 0 * U 1 = Complex.I • U 2) :
    vec3Dot x x = 1 ∧ vec3Dot y y = 1 ∧ vec3Dot x y = 0 ∧
    (∀ k : Fin 3, A k = ((vec3Cross x y k : ℝ) : ℂ) • (1 : CMatrix V V)) := by
  -- 2×2 Pauli multiplication table (verified by `ext a b; fin_cases a <;> fin_cases b <;> simp`)
  have hXX : pauliX * pauliX = (1 : CMatrix Qubit Qubit) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  have hYY : pauliY * pauliY = (1 : CMatrix Qubit Qubit) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  have hZZ : pauliZ * pauliZ = (1 : CMatrix Qubit Qubit) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hXY : pauliX * pauliY = Complex.I • pauliZ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hYX : pauliY * pauliX = (-Complex.I) • pauliZ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hYZ : pauliY * pauliZ = Complex.I • pauliX := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hZY : pauliZ * pauliY = (-Complex.I) • pauliX := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hZX : pauliZ * pauliX = Complex.I • pauliY := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hXZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  let I_V : CMatrix V V := 1
  let U : Fin 3 → CMatrix (Qubit × V) (Qubit × V) := fun k =>
    (x k : ℂ) • (pauliX ⊗ₖ I_V) + (y k : ℂ) • (pauliY ⊗ₖ I_V) + (pauliZ ⊗ₖ A k)
  -- Exact Kronecker conjugation formulas:
  -- `U k * (X ⊗ 1) * U k = (2 x_k^2 - 1)(X ⊗ 1) + (2 x_k y_k)(Y ⊗ 1) + (2 x_k)(Z ⊗ A_k)`
  have hUX : ∀ k : Fin 3,
      U k * (pauliX ⊗ₖ I_V) * U k =
        ((2 * x k ^ 2 - 1 : ℝ) : ℂ) • (pauliX ⊗ₖ I_V) +
        ((2 * x k * y k : ℝ) : ℂ) • (pauliY ⊗ₖ I_V) +
        ((2 * x k : ℝ) : ℂ) • (pauliZ ⊗ₖ A k) := by
    intro k
    have hL : U k * (pauliX ⊗ₖ I_V) =
        (x k : ℂ) • ((1 : CMatrix Qubit Qubit) ⊗ₖ I_V) +
        (-Complex.I * (y k : ℂ)) • (pauliZ ⊗ₖ I_V) +
        Complex.I • (pauliY ⊗ₖ A k) := by
      simp only [U, Matrix.add_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, hXX, hYX, hZX,
        Matrix.mul_one, I_V, Matrix.smul_kronecker, smul_smul]
      congr 1; congr 1
      ext a b; simp [mul_comm]
    rw [hL]
    simp only [U, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hYY, hZZ, hYX, hYZ,
      hZY, hZX, hSq k, I_V, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    ext ⟨a1, v1⟩ ⟨a2, v2⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination
      ((y k : ℂ) ^ 2 * ((pauliX ⊗ₖ (1 : CMatrix V V)) (a1, v1) (a2, v2)) +
        ((1 - x k ^ 2 - y k ^ 2 : ℂ) * ((pauliX ⊗ₖ (1 : CMatrix V V)) (a1, v1) (a2, v2))) -
        (x k : ℂ) * (y k : ℂ) * ((pauliY ⊗ₖ (1 : CMatrix V V)) (a1, v1) (a2, v2)) -
        (x k : ℂ) * ((pauliZ ⊗ₖ A k) (a1, v1) (a2, v2))) * hI2
  have hUY : ∀ k : Fin 3,
      U k * (pauliY ⊗ₖ I_V) * U k =
        ((2 * x k * y k : ℝ) : ℂ) • (pauliX ⊗ₖ I_V) +
        ((2 * y k ^ 2 - 1 : ℝ) : ℂ) • (pauliY ⊗ₖ I_V) +
        ((2 * y k : ℝ) : ℂ) • (pauliZ ⊗ₖ A k) := by
    intro k
    have hL : U k * (pauliY ⊗ₖ I_V) =
        (Complex.I * (x k : ℂ)) • (pauliZ ⊗ₖ I_V) +
        (y k : ℂ) • ((1 : CMatrix Qubit Qubit) ⊗ₖ I_V) +
        (-Complex.I) • (pauliX ⊗ₖ A k) := by
      simp only [U, Matrix.add_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, hXY, hYY, hZY,
        Matrix.mul_one, I_V, Matrix.smul_kronecker, smul_smul]
      congr 1; congr 1
      ext a b; simp [mul_comm]
    rw [hL]
    simp only [U, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hXX, hZZ, hXY,
      hZY, hZX, hXZ, hSq k, I_V, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    ext ⟨a1, v1⟩ ⟨a2, v2⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination
      ((x k : ℂ) ^ 2 * ((pauliY ⊗ₖ (1 : CMatrix V V)) (a1, v1) (a2, v2)) +
        ((1 - x k ^ 2 - y k ^ 2 : ℂ) * ((pauliY ⊗ₖ (1 : CMatrix V V)) (a1, v1) (a2, v2))) -
        (x k : ℂ) * (y k : ℂ) * ((pauliX ⊗ₖ (1 : CMatrix V V)) (a1, v1) (a2, v2)) -
        (y k : ℂ) * ((pauliZ ⊗ₖ A k) (a1, v1) (a2, v2))) * hI2
  -- Helper: extract coefficients from `α • (X ⊗ 1) + β • (Y ⊗ 1) + (Z ⊗ M) = γ • (X ⊗ 1) + δ • (Y ⊗ 1)`!
  let v₀ : V := Classical.arbitrary V
  have hSumX :
      ((2 * vec3Dot x x - 3 : ℝ) : ℂ) • (pauliX ⊗ₖ I_V) +
      ((2 * vec3Dot x y : ℝ) : ℂ) • (pauliY ⊗ₖ I_V) +
      (pauliZ ⊗ₖ ∑ k : Fin 3, ((2 * x k : ℝ) : ℂ) • A k) = -(pauliX ⊗ₖ I_V) := by
    have hS : ∑ k : Fin 3, U k * (pauliX ⊗ₖ I_V) * U k = -(pauliX ⊗ₖ I_V) := hTwirlX
    simp_rw [hUX] at hS
    rw [← hS]
    ext ⟨a1, v1⟩ ⟨a2, v2⟩
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul, Fin.sum_univ_three, vec3Dot]
    push_cast; ring
  have hSumY :
      ((2 * vec3Dot x y : ℝ) : ℂ) • (pauliX ⊗ₖ I_V) +
      ((2 * vec3Dot y y - 3 : ℝ) : ℂ) • (pauliY ⊗ₖ I_V) +
      (pauliZ ⊗ₖ ∑ k : Fin 3, ((2 * y k : ℝ) : ℂ) • A k) = -(pauliY ⊗ₖ I_V) := by
    have hS : ∑ k : Fin 3, U k * (pauliY ⊗ₖ I_V) * U k = -(pauliY ⊗ₖ I_V) := hTwirlY
    simp_rw [hUY] at hS
    rw [← hS]
    ext ⟨a1, v1⟩ ⟨a2, v2⟩
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul, Fin.sum_univ_three, vec3Dot]
    push_cast; ring
  -- Evaluate `(0, v₀), (1, v₀)` on `hSumX` and `hSumY` to get `x·x = 1`, `y·y = 1`, `x·y = 0`!
  have hX01 := congrFun (congrFun hSumX (0, v₀)) (1, v₀)
  have hY01 := congrFun (congrFun hSumY (0, v₀)) (1, v₀)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply_eq, I_V, pauliX, pauliY, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, mul_one, zero_mul, add_zero] at hX01 hY01
  have hxx : vec3Dot x x = 1 := by
    have hRe := congrArg Complex.re hX01
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re,
      zero_mul, mul_zero, sub_zero, add_zero, neg_zero] at hRe
    linarith
  have hxy : vec3Dot x y = 0 := by
    have hIm := congrArg Complex.im hX01
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_im,
      mul_zero, neg_zero, add_zero, zero_add] at hIm
    linarith
  have hyy : vec3Dot y y = 1 := by
    have hIm := congrArg Complex.im hY01
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      mul_zero, neg_zero, add_zero, zero_add] at hIm
    linarith
  -- Evaluate `(0, v1), (0, v2)` on `hSumX` and `hSumY` to get `∑ k, x k • A k = 0` and `∑ k, y k • A k = 0`!
  have hAx0 : ∑ k : Fin 3, (x k : ℂ) • A k = 0 := by
    ext v1 v2
    have h00 := congrFun (congrFun hSumX (0, v1)) (0, v2)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply,
      pauliX, pauliY, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
      smul_eq_mul, zero_mul, mul_zero, one_mul, zero_add, neg_zero,
      Matrix.sum_apply, Fin.sum_univ_three, Matrix.zero_apply] at h00 ⊢
    push_cast at h00
    linear_combination (1 / 2 : ℂ) * h00
  have hAy0 : ∑ k : Fin 3, (y k : ℂ) • A k = 0 := by
    ext v1 v2
    have h00 := congrFun (congrFun hSumY (0, v1)) (0, v2)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply,
      pauliX, pauliY, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
      smul_eq_mul, zero_mul, mul_zero, one_mul, zero_add, neg_zero,
      Matrix.sum_apply, Fin.sum_univ_three, Matrix.zero_apply] at h00 ⊢
    push_cast at h00
    linear_combination (1 / 2 : ℂ) * h00
  -- Let `z := vec3Cross x y`. Then `(x, y, z)` is an oriented ONB of `ℝ³`, so `A k = z k • M`!
  let z : Fin 3 → ℝ := vec3Cross x y
  have hONB : IsOrientedONB x y z :=
    ⟨hxx, hyy, by rw [vec3Dot_cross_self, hxx, hyy, hxy]; norm_num,
      hxy, vec3Dot_cross_left x y, vec3Dot_cross_right x y, rfl⟩
  let M_op : CMatrix V V := ∑ k : Fin 3, (z k : ℂ) • A k
  have hA_eq_zM : ∀ k : Fin 3, A k = (z k : ℂ) • M_op := by
    intro k
    -- For every `(v1, v2)`, the `ℝ³`-vector `c j := A j v1 v2` is orthogonal to `x` and `y`, so `c k = z k * (z · c)`!
    have hId : ∀ w : Fin 3 → ℂ,
        (x 0 : ℂ) * w 0 + (x 1 : ℂ) * w 1 + (x 2 : ℂ) * w 2 = 0 →
        (y 0 : ℂ) * w 0 + (y 1 : ℂ) * w 1 + (y 2 : ℂ) * w 2 = 0 →
        w k = (z k : ℂ) * ((z 0 : ℂ) * w 0 + (z 1 : ℂ) * w 1 + (z 2 : ℂ) * w 2) := by
      intro w hwx hwy
      -- Expand `w` in the orthonormal basis `(x, y, z)` entrywise (`x_r x_k + y_r y_k + z_r z_k = δ_{rk}`)!
      have hDecomp : ∀ r : Fin 3,
          ((x r * x k + y r * y k + z r * z k : ℝ) : ℂ) = if r = k then 1 else 0 := by
        intro r
        have hd := congrFun (isOrientedONB_decomp hONB (Pi.single r (1 : ℝ))) k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec3Dot, Pi.single_apply] at hd
        have hSimp : ∀ u : Fin 3 → ℝ,
            ((if 0 = r then (1 : ℝ) else 0) * u 0 + (if 1 = r then 1 else 0) * u 1 +
              (if 2 = r then 1 else 0) * u 2) = u r := by
          intro u; fin_cases r <;> simp
        rw [hSimp x, hSimp y, hSimp z] at hd
        by_cases hrk : r = k
        · subst hrk; simp only [ite_true] at hd ⊢; exact_mod_cast hd.symm
        · simp only [hrk, ite_false, Ne.symm hrk] at hd ⊢; exact_mod_cast hd.symm
      have h0 := hDecomp 0
      have h1 := hDecomp 1
      have h2 := hDecomp 2
      push_cast at h0 h1 h2
      fin_cases k
      · simp only [Fin.zero_eta, ite_true, Fin.reduceEq, ite_false] at h0 h1 h2 ⊢
        linear_combination -(w 0) * h0 - (w 1) * h1 - (w 2) * h2 + (x 0 : ℂ) * hwx + (y 0 : ℂ) * hwy
      · simp only [Fin.mk_one, ite_true, Fin.reduceEq, ite_false] at h0 h1 h2 ⊢
        linear_combination -(w 0) * h0 - (w 1) * h1 - (w 2) * h2 + (x 1 : ℂ) * hwx + (y 1 : ℂ) * hwy
      · simp only [Fin.reduceFinMk, ite_true, Fin.reduceEq, ite_false] at h0 h1 h2 ⊢
        linear_combination -(w 0) * h0 - (w 1) * h1 - (w 2) * h2 + (x 2 : ℂ) * hwx + (y 2 : ℂ) * hwy
    ext v1 v2
    have hwx := congrFun (congrFun hAx0 v1) v2
    have hwy := congrFun (congrFun hAy0 v1) v2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      Matrix.zero_apply] at hwx hwy
    simpa only [M_op, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Fin.sum_univ_three] using
      hId (fun j => A j v1 v2) hwx hwy
  -- Finally, extract the `Z ⊗ (·)` coefficient of `U 0 * U 1 = i • U 2` to prove `M_op = 1`!
  have hM_eq_one : M_op = 1 := by
    have hO : U 0 * U 1 = Complex.I • U 2 := hOrient
    -- Compute the `(0, v1), (0, v2)` minus `(1, v1), (1, v2)` difference (= `2 * (Z-block)`):
    have hProd : U 0 * U 1 =
        ((x 0 * x 1 + y 0 * y 1 : ℝ) : ℂ) • ((1 : CMatrix Qubit Qubit) ⊗ₖ I_V) +
        (1 : CMatrix Qubit Qubit) ⊗ₖ (A 0 * A 1) +
        (Complex.I * ((x 0 * y 1 - y 0 * x 1 : ℝ) : ℂ)) • (pauliZ ⊗ₖ I_V) +
        (Complex.I * (y 0 : ℂ)) • (pauliX ⊗ₖ A 1) +
        (-Complex.I * (y 1 : ℂ)) • (pauliX ⊗ₖ A 0) +
        (-Complex.I * (x 0 : ℂ)) • (pauliY ⊗ₖ A 1) +
        (Complex.I * (x 1 : ℂ)) • (pauliY ⊗ₖ A 0) := by
      simp only [U, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hXX, hYY, hZZ, hXY, hYX, hYZ,
        hZY, hZX, hXZ, I_V, Matrix.smul_kronecker, smul_smul]
      ext ⟨a1, v1⟩ ⟨a2, v2⟩
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    -- Subtract `(1, v1), (1, v2)` from `(0, v1), (0, v2)` of `hO` (kills `1 ⊗ (·)`, `X ⊗ (·)`, `Y ⊗ (·)`!):
    have hZ_eq : (Complex.I * ((z 2 : ℝ) : ℂ)) • I_V = Complex.I • A 2 := by
      ext v1 v2
      have h00 := congrFun (congrFun hO (0, v1)) (0, v2)
      have h11 := congrFun (congrFun hO (1, v1)) (1, v2)
      rw [hProd] at h00 h11
      simp only [U, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        pauliX, pauliY, pauliZ, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, zero_mul, mul_zero, one_mul,
        neg_mul, ite_true, add_zero, zero_add] at h00 h11
      have hDiff : 2 * (Complex.I * ((x 0 * y 1 - y 0 * x 1 : ℝ) : ℂ) * I_V v1 v2) =
          2 * (Complex.I * A 2 v1 v2) := by
        linear_combination h00 - h11
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      have hEq := mul_left_cancel₀ h2ne hDiff
      simp only [z, vec3Cross, Matrix.cons_val, Matrix.smul_apply, smul_eq_mul]
      push_cast at hEq ⊢
      linear_combination hEq
    -- Also extract `(0, 1)` and `(1, 0)` blocks for `x 2` and `y 2`:
    have hX_eq : (Complex.I * ((y 0 * z 1 - y 1 * z 0 : ℝ) : ℂ)) • M_op = (Complex.I * (x 2 : ℂ)) • I_V := by
      have hC1 : (y 0 : ℂ) • A 1 - (y 1 : ℂ) • A 0 = ((y 0 * z 1 - y 1 * z 0 : ℝ) : ℂ) • M_op := by
        rw [hA_eq_zM 1, hA_eq_zM 0, smul_smul, smul_smul, ← sub_smul]
        congr 1; push_cast; ring
      ext v1 v2
      have h01 := congrFun (congrFun hO (0, v1)) (1, v2)
      have h10 := congrFun (congrFun hO (1, v1)) (0, v2)
      rw [hProd] at h01 h10
      simp only [U, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        pauliX, pauliY, pauliZ, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.reduceEq, ite_false,
        smul_eq_mul, zero_mul, mul_zero, one_mul, neg_mul, add_zero, zero_add] at h01 h10
      have hSum : 2 * (Complex.I * ((y 0 : ℂ) * A 1 v1 v2 - (y 1 : ℂ) * A 0 v1 v2)) =
          2 * (Complex.I * (x 2 : ℂ) * I_V v1 v2) := by
        linear_combination h01 + h10
      have hEq := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hSum
      have hC1_e := congrFun (congrFun hC1 v1) v2
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hC1_e
      rw [hC1_e] at hEq
      simpa only [Matrix.smul_apply, smul_eq_mul, mul_assoc] using hEq
    have hY_eq : (Complex.I * ((x 1 * z 0 - x 0 * z 1 : ℝ) : ℂ)) • M_op = (Complex.I * (y 2 : ℂ)) • I_V := by
      have hC2 : (x 1 : ℂ) • A 0 - (x 0 : ℂ) • A 1 = ((x 1 * z 0 - x 0 * z 1 : ℝ) : ℂ) • M_op := by
        rw [hA_eq_zM 0, hA_eq_zM 1, smul_smul, smul_smul, ← sub_smul]
        congr 1; push_cast; ring
      ext v1 v2
      have h01 := congrFun (congrFun hO (0, v1)) (1, v2)
      have h10 := congrFun (congrFun hO (1, v1)) (0, v2)
      rw [hProd] at h01 h10
      simp only [U, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        pauliX, pauliY, pauliZ, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.reduceEq, ite_false,
        smul_eq_mul, zero_mul, mul_zero, one_mul, neg_mul, add_zero, zero_add] at h01 h10
      have hDiff : 2 * ((x 1 : ℂ) * A 0 v1 v2 - (x 0 : ℂ) * A 1 v1 v2) =
          2 * ((y 2 : ℂ) * I_V v1 v2) := by
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination h01 - h10 +
          (2 * ((x 1 : ℂ) * A 0 v1 v2 - (x 0 : ℂ) * A 1 v1 v2 - (y 2 : ℂ) * I_V v1 v2)) * hI2
      have hEq := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hDiff
      have hC2_e := congrFun (congrFun hC2 v1) v2
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hC2_e
      rw [hC2_e] at hEq
      have hMulI := congrArg (Complex.I * ·) hEq
      simpa only [Matrix.smul_apply, smul_eq_mul, mul_assoc] using hMulI
    have hCycle1 : y 0 * z 1 - y 1 * z 0 = x 2 := by
      have h := congrFun (isOrientedONB_cycle hONB).2.2.2.2.2.2 2
      simpa only [vec3Cross, Matrix.cons_val] using h.symm
    have hCycle2 : x 1 * z 0 - x 0 * z 1 = y 2 := by
      have h := congrFun (isOrientedONB_cycle (isOrientedONB_cycle hONB)).2.2.2.2.2.2 2
      have h' : y 2 = z 0 * x 1 - z 1 * x 0 := by simpa only [vec3Cross, Matrix.cons_val] using h
      linarith
    -- Since `(x, y, z)` is orthonormal, `x 2 ^ 2 + y 2 ^ 2 + z 2 ^ 2 = 1`!
    have hNorm2 : x 2 ^ 2 + y 2 ^ 2 + z 2 ^ 2 = 1 := by
      have hd := congrFun (isOrientedONB_decomp hONB (Pi.single 2 (1 : ℝ))) 2
      simp [vec3Dot, Fin.reduceEq] at hd
      nlinarith
    have hMz : (z 2 : ℂ) • M_op = (z 2 : ℂ) • I_V := by
      rw [hA_eq_zM 2, smul_smul] at hZ_eq
      ext v1 v2
      have h := congrFun (congrFun hZ_eq v1) v2
      simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
      have hI : Complex.I * ((z 2 : ℂ) * M_op v1 v2 - (z 2 : ℂ) * I_V v1 v2) = 0 := by
        linear_combination -h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero)
    have hMx : (x 2 : ℂ) • M_op = (x 2 : ℂ) • I_V := by
      rw [hCycle1] at hX_eq
      ext v1 v2
      have h := congrFun (congrFun hX_eq v1) v2
      simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
      have hI : Complex.I * ((x 2 : ℂ) * M_op v1 v2 - (x 2 : ℂ) * I_V v1 v2) = 0 := by
        linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero)
    have hMy : (y 2 : ℂ) • M_op = (y 2 : ℂ) • I_V := by
      rw [hCycle2] at hY_eq
      ext v1 v2
      have h := congrFun (congrFun hY_eq v1) v2
      simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
      have hI : Complex.I * ((y 2 : ℂ) * M_op v1 v2 - (y 2 : ℂ) * I_V v1 v2) = 0 := by
        linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero)
    -- Combine `x 2 • hMx + y 2 • hMy + z 2 • hMz`: `(x 2^2 + y 2^2 + z 2^2) • M_op = 1 • I_V`!
    ext v1 v2
    have hx2 := congrFun (congrFun hMx v1) v2
    have hy2 := congrFun (congrFun hMy v1) v2
    have hz2 := congrFun (congrFun hMz v1) v2
    simp only [Matrix.smul_apply, smul_eq_mul] at hx2 hy2 hz2
    have hSum : ((x 2 ^ 2 + y 2 ^ 2 + z 2 ^ 2 : ℝ) : ℂ) * M_op v1 v2 =
        ((x 2 ^ 2 + y 2 ^ 2 + z 2 ^ 2 : ℝ) : ℂ) * I_V v1 v2 := by
      push_cast
      linear_combination (x 2 : ℂ) * hx2 + (y 2 : ℂ) * hy2 + (z 2 : ℂ) * hz2
    rw [hNorm2, Complex.ofReal_one, one_mul, one_mul] at hSum
    exact hSum
  refine ⟨hxx, hyy, hxy, fun k => ?_⟩
  rw [hA_eq_zM k, hM_eq_one]

end EquatorialR3Repair

/-! ### Section 4: General Cross-Pair Mixing (`Theorems R4.2–R4.4`) & Top-Level `r = 3` Strict B2 Assembly -/

section GeneralCrossPairMixingAndAssembly

/-- Canonical Class-D block-`CZ · SWAP` gate `h₀` acting on `B × (C_+ ⊕ C_-) = Qubit × (Qubit × C)`
glued by an arbitrary unitary `W_B : CMatrix C C` (`C_- → C_+`):
- `|0, 0, v⟩ ↦ |0, 0, v⟩`,
- `|0, 1, v⟩ ↦ |1, 0, W_B v⟩`,
- `|1, 0, v⟩ ↦ |0, 1, W_Bᴴ v⟩`,
- `|1, 1, v⟩ ↦ -|1, 1, v⟩`. -/
def classDCZSwapGate {C : Type*} [DecidableEq C] (W_B : CMatrix C C) :
    CMatrix (Qubit × (Qubit × C)) (Qubit × (Qubit × C)) :=
  fun ⟨b', m', i⟩ ⟨b, m, j⟩ =>
    if b' = m ∧ m' = b then
      if b = 0 ∧ m = 0 then (1 : CMatrix C C) i j
      else if b = 0 ∧ m = 1 then W_B i j
      else if b = 1 ∧ m = 0 then W_Bᴴ i j
      else -(1 : CMatrix C C) i j
    else 0

/-- Compressed mediator observable `M(O_B) := Tr_B((ω_B ⊗ I) h₀ᴴ (O_B ⊗ Q̃) h₀)` on `Qubit × C`. -/
def compressedBM {C : Type*} [Fintype C] [DecidableEq C]
    (ω_B O_B : CMatrix Qubit Qubit) (W_B : CMatrix C C)
    (Q_tilde : CMatrix (Qubit × C) (Qubit × C)) :
    CMatrix (Qubit × C) (Qubit × C) :=
  let h0 := classDCZSwapGate W_B
  let R := h0ᴴ * (O_B ⊗ₖ Q_tilde) * h0
  fun m1 m2 => ∑ b1 : Qubit, ∑ b2 : Qubit, ω_B b1 b2 * R (b2, m1) (b1, m2)

/-- Block-matrix constructor `[[Qpp, Qpm], [Qpmᴴ, Qmm]]` on `Qubit × C`. -/
def block2x2C {C : Type*} (Qpp Qpm Qmm : CMatrix C C) :
    CMatrix (Qubit × C) (Qubit × C) :=
  fun ⟨a, i⟩ ⟨b, j⟩ =>
    if a = 0 then (if b = 0 then Qpp i j else Qpm i j)
    else (if b = 0 then Qpmᴴ i j else Qmm i j)

/-- Helper: exact `(0, i), (1, j)` entry of `compressedBM ω_B O_B W_B (block2x2C Qpp Qpm Qmm)` for
equatorial `ω_B = !![1/2, β; star β, 1/2]` and ANY `2×2` observable `O_B`! -/
lemma compressedBM_offdiag_apply {C : Type*} [Fintype C] [DecidableEq C]
    (β : ℂ) (O_B : CMatrix Qubit Qubit) (W_B Qpp Qpm Qmm : CMatrix C C) (i j : C) :
    let ω_B : CMatrix Qubit Qubit := !![(1 / 2 : ℂ), β; star β, (1 / 2 : ℂ)]
    compressedBM ω_B O_B W_B (block2x2C Qpp Qpm Qmm) (0, i) (1, j) =
      O_B 0 1 * (((1 / 2 : ℂ) • (Qpp * W_B - W_B * Qmm) +
        β • (W_B * Qpmᴴ * W_B) - (star β) • Qpm) i j) := by
  intro ω_B
  -- Evaluate `R (b2, (0, i)) (b1, (1, j))` for each `(b1, b2) ∈ {0, 1}²`:
  let h0 := classDCZSwapGate W_B
  let Q := block2x2C Qpp Qpm Qmm
  have hR : ∀ b2 b1 : Qubit,
      (h0ᴴ * (O_B ⊗ₖ Q) * h0) (b2, (0, i)) (b1, (1, j)) =
        O_B 0 1 *
          (if b2 = 0 ∧ b1 = 0 then (Qpp * W_B) i j
           else if b2 = 1 ∧ b1 = 1 then -(W_B * Qmm) i j
           else if b2 = 1 ∧ b1 = 0 then (W_B * Qpmᴴ * W_B) i j
           else -Qpm i j) := by
    intro b2 b1
    -- Expand `∑ x, ∑ y, star(h0 x (b2, (0, i))) * (O_B x.1 y.1 * Q x.2 y.2) * h0 y (b1, (1, j))`!
    -- Notice `h0 x (b2, (0, i)) = 0` unless `x.1 = 0 ∧ x.2.1 = b2`, and
    -- `h0 y (b1, (1, j)) = 0` unless `y.1 = 1 ∧ y.2.1 = b1`!
    have hMul : (h0ᴴ * (O_B ⊗ₖ Q) * h0) (b2, (0, i)) (b1, (1, j)) =
        ∑ k : C, ∑ l : C,
          star (h0 (0, (b2, k)) (b2, (0, i))) *
            (O_B 0 1 * Q (b2, k) (b1, l)) *
            h0 (1, (b1, l)) (b1, (1, j)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (1 : Qubit)]
      · rw [Finset.sum_eq_single b1]
        · have hL : ∀ l : C,
              (∑ x : Qubit, ∑ y : Qubit, ∑ z : C,
                star (h0 (x, (y, z)) (b2, (0, i))) * (O_B x 1 * Q (y, z) (b1, l))) *
                h0 (1, (b1, l)) (b1, (1, j)) =
              ∑ k : C,
                star (h0 (0, (b2, k)) (b2, (0, i))) *
                  (O_B 0 1 * Q (b2, k) (b1, l)) *
                  h0 (1, (b1, l)) (b1, (1, j)) := by
            intro l
            rw [Finset.sum_eq_single (0 : Qubit)]
            · rw [Finset.sum_eq_single b2]
              · rw [Finset.sum_mul]
              · intro m' _ hm'
                apply Finset.sum_eq_zero; intro k _
                have h0x : h0 (0, (m', k)) (b2, (0, i)) = 0 := by
                  simp [h0, classDCZSwapGate, hm']
                rw [h0x, star_zero, zero_mul]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro a' _ ha'
              apply Finset.sum_eq_zero; intro m' _
              apply Finset.sum_eq_zero; intro k _
              have h0x : h0 (a', (m', k)) (b2, (0, i)) = 0 := by
                simp [h0, classDCZSwapGate, ha']
              rw [h0x, star_zero, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp_rw [hL]
          exact Finset.sum_comm
        · intro m' _ hm'
          apply Finset.sum_eq_zero; intro l _
          have h0y : h0 (1, (m', l)) (b1, (1, j)) = 0 := by
            simp [h0, classDCZSwapGate, hm']
          rw [h0y, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a' _ ha'
        apply Finset.sum_eq_zero; intro m' _
        apply Finset.sum_eq_zero; intro l _
        have h0y : h0 (a', (m', l)) (b1, (1, j)) = 0 := by
          simp [h0, classDCZSwapGate, ha']
        rw [h0y, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hMul]
    have hWstar : ∀ k : C, star (W_Bᴴ k i) = W_B i k := fun k => by
      simp [Matrix.conjTranspose_apply]
    fin_cases b2 <;> fin_cases b1
    · simp only [Fin.zero_eta, and_self, and_false, false_and, ite_true, h0, classDCZSwapGate, Q,
        block2x2C, Matrix.one_apply, Fin.reduceEq, ite_false]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, star_one, one_mul, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      · intro k _ hki
        apply Finset.sum_eq_zero; intro l _
        simp [hki]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, and_false, false_and, ite_false,
        h0, classDCZSwapGate, Q, block2x2C, Matrix.one_apply, and_self, ite_true]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [hlj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro k _ hki
        apply Finset.sum_eq_zero; intro l _
        simp [hki]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, and_false, false_and, ite_false,
        and_self, ite_true, h0, classDCZSwapGate, Q, block2x2C, hWstar]
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    · simp only [Fin.mk_one, Fin.reduceEq, and_false, false_and, ite_false,
        and_self, ite_true, h0, classDCZSwapGate, Q, block2x2C, hWstar, Matrix.one_apply]
      simp only [Matrix.mul_apply, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro l _ hlj; simp [hlj]
      · intro h; exact (h (Finset.mem_univ _)).elim
  dsimp only [compressedBM]
  simp only [Fin.sum_univ_two]
  change ω_B 0 0 * (h0ᴴ * (O_B ⊗ₖ Q) * h0) (0, (0, i)) (0, (1, j)) +
      ω_B 0 1 * (h0ᴴ * (O_B ⊗ₖ Q) * h0) (1, (0, i)) (0, (1, j)) +
      (ω_B 1 0 * (h0ᴴ * (O_B ⊗ₖ Q) * h0) (0, (0, i)) (1, (1, j)) +
       ω_B 1 1 * (h0ᴴ * (O_B ⊗ₖ Q) * h0) (1, (0, i)) (1, (1, j))) = _
  rw [hR 0 0, hR 1 0, hR 0 1, hR 1 1]
  simp only [ω_B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false]
  ring

/-- **Theorem R4.2 (Real-Subspace Complex-Line Kill, `(LOCK-1)` & `(LOCK-2)` — Arbitrary `W_B, Q̃, β`):**
For arbitrary finite sector `C`, arbitrary unitary `W_B : CMatrix C C`, arbitrary Hermitian
`Q̃ = [[Qpp, Qpm], [Qpmᴴ, Qmm]]`, arbitrary equatorial `ω_B = [[1/2, β], [star β, 1/2]]`, and
arbitrary off-diagonal block `Hpm : CMatrix C C`:
1. **Exact Complex-Line Identity:** `M(pauliY) (0, i) (1, j) = -i * M(pauliX) (0, i) (1, j)`!
2. **Real-Subspace Kill:** If both `M(pauliX)` and `M(pauliY)` lie in the real 1-dimensional
   extension `c₁ • Hpm, c₂ • Hpm` (`c₁, c₂ ∈ ℝ`) on the off-diagonal block `(C_+, C_-)`, then
   `M(pauliX) (0, i) (1, j) = 0` identically!
3. **`(LOCK-1)` & `(LOCK-2)`:** Multiplying by `W_Bᴴ` and splitting into Hermitian and
   skew-Hermitian parts derives BOTH exact operator equations:
   - `(LOCK-1)`: **`Qpp = W_B * Qmm * W_Bᴴ`**, and
   - `(LOCK-2)`: **`β • (W_B * Qpmᴴ) = (star β) • (Qpm * W_Bᴴ)`**! -/
theorem theorem_R4_2_complex_line_kill_lock1_lock2 {C : Type*} [Fintype C] [DecidableEq C]
    (β : ℂ) (W_B Qpp Qpm Qmm Hpm : CMatrix C C)
    (hWB : W_Bᴴ * W_B = 1 ∧ W_B * W_Bᴴ = 1)
    (hQpp : Qpp.IsHermitian) (hQmm : Qmm.IsHermitian) :
    let ω_B : CMatrix Qubit Qubit := !![(1 / 2 : ℂ), β; star β, (1 / 2 : ℂ)]
    let Q := block2x2C Qpp Qpm Qmm
    (∀ i j : C,
      compressedBM ω_B pauliY W_B Q (0, i) (1, j) =
        -Complex.I * compressedBM ω_B pauliX W_B Q (0, i) (1, j)) ∧
    ((∃ c₁ c₂ : ℝ,
        (∀ i j : C, compressedBM ω_B pauliX W_B Q (0, i) (1, j) = (c₁ : ℂ) * Hpm i j) ∧
        (∀ i j : C, compressedBM ω_B pauliY W_B Q (0, i) (1, j) = (c₂ : ℂ) * Hpm i j)) →
      Qpp = W_B * Qmm * W_Bᴴ ∧
      β • (W_B * Qpmᴴ) = (star β) • (Qpm * W_Bᴴ)) := by
  intro ω_B Q
  have hComplexLine : ∀ i j : C,
      compressedBM ω_B pauliY W_B Q (0, i) (1, j) =
        -Complex.I * compressedBM ω_B pauliX W_B Q (0, i) (1, j) := by
    intro i j
    rw [compressedBM_offdiag_apply, compressedBM_offdiag_apply]
    simp only [pauliX, pauliY, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul]
  refine ⟨hComplexLine, ?_⟩
  rintro ⟨c₁, c₂, hX, hY⟩
  -- Step 1: Real-subspace kill gives `M(pauliX) (0, i) (1, j) = 0` for ALL `i, j`:
  have hZero : ∀ i j : C, compressedBM ω_B pauliX W_B Q (0, i) (1, j) = 0 := by
    intro i j
    by_cases hH : Hpm i j = 0
    · rw [hX i j, hH, mul_zero]
    · have hEq : ((c₂ : ℂ) + Complex.I * (c₁ : ℂ)) * Hpm i j = 0 := by
        have h1 := hComplexLine i j
        rw [hX i j, hY i j] at h1
        linear_combination h1
      have hSc := (mul_eq_zero.mp hEq).resolve_right hH
      have hc1 : c₁ = 0 := by
        have hIm := congrArg Complex.im hSc
        simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, mul_zero,
          one_mul, zero_add] at hIm
        exact hIm
      rw [hX i j, hc1, Complex.ofReal_zero, zero_mul]
  -- Step 2: Write as matrix equation `S = 0` and multiply on right by `W_Bᴴ`:
  have hMat : ((1 / 2 : ℂ) • (Qpp * W_B - W_B * Qmm) +
      β • (W_B * Qpmᴴ * W_B) - (star β) • Qpm) = 0 := by
    ext i j
    have h0 := hZero i j
    rw [compressedBM_offdiag_apply] at h0
    simp only [pauliX, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0
    exact h0
  -- Let `A_H := (1/2) • (Qpp - W_B * Qmm * W_Bᴴ)` (Hermitian) and
  -- `A_S := β • (W_B * Qpmᴴ) - (star β) • (Qpm * W_Bᴴ)` (skew-Hermitian):
  let A_H : CMatrix C C := (1 / 2 : ℂ) • (Qpp - W_B * Qmm * W_Bᴴ)
  let A_S : CMatrix C C := β • (W_B * Qpmᴴ) - (star β) • (Qpm * W_Bᴴ)
  have hSum0 : A_H + A_S = 0 := by
    have hMul := congrArg (· * W_Bᴴ) hMat
    simp only [Matrix.zero_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc,
      hWB.2, Matrix.mul_one] at hMul
    have hEq : A_H + A_S =
        (1 / 2 : ℂ) • (Qpp - W_B * (Qmm * W_Bᴴ)) + β • (W_B * Qpmᴴ) - (star β) • (Qpm * W_Bᴴ) := by
      simp only [A_H, A_S, Matrix.mul_assoc]; abel
    rw [hEq]
    exact hMul
  have hAH_herm : A_Hᴴ = A_H := by
    simp only [A_H, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hQpp.eq, hQmm.eq, Matrix.mul_assoc]
    congr 1
    simp
  have hAS_skew : A_Sᴴ = -A_S := by
    simp only [A_S, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, star_star]
    abel
  -- `A_H + A_S = 0` and `(A_H + A_S)ᴴ = A_H - A_S = 0` immediately force `A_H = 0` and `A_S = 0`!
  have hDiff0 : A_H - A_S = 0 := by
    have hAdj := congrArg Matrix.conjTranspose hSum0
    rw [Matrix.conjTranspose_add, hAH_herm, hAS_skew, Matrix.conjTranspose_zero] at hAdj
    simpa only [sub_eq_add_neg] using hAdj
  have hAH0 : A_H = 0 := by
    ext i j
    have h1 := congrFun (congrFun hSum0 i) j
    have h2 := congrFun (congrFun hDiff0 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1 h2 ⊢
    linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
  have hAS0 : A_S = 0 := by
    ext i j
    have h1 := congrFun (congrFun hSum0 i) j
    have h2 := congrFun (congrFun hDiff0 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1 h2 ⊢
    linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2
  constructor
  · apply sub_eq_zero.mp
    ext i j
    have h := congrFun (congrFun hAH0 i) j
    simp only [A_H, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h ⊢
    linear_combination (2 : ℂ) * h
  · exact sub_eq_zero.mp hAS0

/-- **Instant Corollary of `(LOCK-1)` (Same-Pair Overlap Kill):**
No nonempty sector `C` can satisfy `(LOCK-1)` with `Qpp = 1` and `Qmm = -1`. -/
theorem lock1_kills_same_pair_overlap {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (W_B : CMatrix C C) (hWB : W_B * W_Bᴴ = 1)
    (hLock1 : (1 : CMatrix C C) = W_B * (-(1 : CMatrix C C)) * W_Bᴴ) : False := by
  rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hWB] at hLock1
  let c₀ : C := Classical.arbitrary C
  have h := congrFun (congrFun hLock1 c₀) c₀
  simp only [Matrix.one_apply_eq, Matrix.neg_apply] at h
  have h2 : (2 : ℂ) = 0 := by linear_combination h
  norm_num at h2

/-- Multiplicity-`V` holonomy action `u_hol(a, m1, m2)` inside the canonical tensor-product frame
`C ≅ ℂ²_{M1} ⊗ ℂ²_{M2} ⊗ V`: applies `U_hol` on `(1, 0, 1)`, `U_holᴴ` on `(0, 1, 1)`, else `1`. -/
def holonomyOp {V : Type*} [DecidableEq V] (U_hol : CMatrix V V)
    (a m1 m2 : Qubit) : CMatrix V V :=
  if m2 = 1 then
    if a = 1 ∧ m1 = 0 then U_hol
    else if a = 0 ∧ m1 = 1 then U_holᴴ
    else 1
  else 1

/-- Canonical depth-3 `W_GHG = G_hol * H_std * G_hol` operator on `Whole ((Qubit × Qubit) × V)`:
maps `|a, b, m1, m2, v⟩ ↦ (-1)^(b*m2) |a, m2, m1, b, u(m1, a, b) u(a, m1, m2) v⟩`. -/
def holonomyGHG {V : Type*} [Fintype V] [DecidableEq V] (U_hol : CMatrix V V) :
    CMatrix (Whole ((Qubit × Qubit) × V)) (Whole ((Qubit × Qubit) × V)) :=
  fun ⟨⟨a', b'⟩, ⟨⟨m1', m2'⟩, v'⟩⟩ ⟨⟨a, b⟩, ⟨⟨m1, m2⟩, v⟩⟩ =>
    if a' = a ∧ b' = m2 ∧ m1' = m1 ∧ m2' = b then
      (if b = 1 ∧ m2 = 1 then (-1 : ℂ) else 1) *
        (holonomyOp U_hol m1 a b * holonomyOp U_hol a m1 m2) v' v
    else 0

/-- Mediator probe matrix `E_{p, q} ⊗ K` on `(Qubit × Qubit) × V`. -/
def medBlockProbe {V : Type*} [DecidableEq V]
    (p q : Qubit × Qubit) (K : CMatrix V V) :
    CMatrix ((Qubit × Qubit) × V) ((Qubit × Qubit) × V) :=
  fun ⟨p', v'⟩ ⟨q', v⟩ => if p' = p ∧ q' = q then K v' v else 0

/-- **Theorem R4.3 (Arbitrary-`q₀`, Arbitrary Non-Abelian `U_hol`, Arbitrary `H_graph` Holonomy Lock):**
Let `V` be ANY finite multiplicity space (`q₀ = |V| ≥ 1`), `U_hol : CMatrix V V` ANY unitary,
`H_graph` ANY Hermitian matrix on `(Qubit × Qubit) × V`, and `ω` ANY two-qubit state with
nonzero equatorial `A`-marginal `ω (0, 0) (1, 0) = c`, `ω (0, 1) (1, 1) = c` (`c ≠ 0`).
If `W_GHG := holonomyGHG U_hol` annihilates EVERY zero-diagonal `H_graph`-orthogonal probe
`X` (`(∀ i, X i i = 0) ∧ Tr(H_graph * X) = 0 → partialTraceRight (W_GHG * (ω ⊗ₖ X) * W_GHGᴴ) = 0`),
then **`U_hol = 1` unconditionally** (forcing exact factorization across `(A, M₁) | (B, M₂)` with
decoupled `V`)! -/
theorem theorem_R4_3_holonomy_lock_nonX {V : Type*} [Fintype V] [DecidableEq V]
    (U_hol : CMatrix V V) (hU : U_holᴴ * U_hol = 1 ∧ U_hol * U_holᴴ = 1)
    (ω : CMatrix Path Path) (c : ℂ) (hc : c ≠ 0)
    (hω0 : ω (0, 0) (1, 0) = c) (hω1 : ω (0, 1) (1, 1) = c)
    (H_graph : CMatrix ((Qubit × Qubit) × V) ((Qubit × Qubit) × V))
    (hH_herm : H_graph.IsHermitian)
    (hAnnGHG : ∀ X : CMatrix ((Qubit × Qubit) × V) ((Qubit × Qubit) × V),
      (∀ i, X i i = 0) → Matrix.trace (H_graph * X) = 0 →
      partialTraceRight (holonomyGHG U_hol * (ω ⊗ₖ X) * (holonomyGHG U_hol)ᴴ) = 0) :
    U_hol = 1 := by
  let W := holonomyGHG U_hol
  -- Step 1: Exact evaluation of `Φ_W(E_{(0,0),(0,1)} ⊗ K) (0, 0) (1, 1) = c * Tr(K * (U_holᴴ - 1))`!
  have hEvalFwd : ∀ K : CMatrix V V,
      partialTraceRight (W * (ω ⊗ₖ medBlockProbe (0, 0) (0, 1) K) * Wᴴ) (0, 0) (1, 1) =
        c * Matrix.trace (K * (U_holᴴ - 1)) := by
    intro K
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply]
    -- Collapse the `x`-sum to the single point `((0, m.1.2), ((0, 0), m.2))`, and the `y`-sum
    -- to `y.1 = (1, m.1.2), y.2.1 = (0, 1)`:
    have hX : ∀ (m : (Qubit × Qubit) × V) (y : Whole ((Qubit × Qubit) × V)),
        (∑ x : Whole ((Qubit × Qubit) × V),
          W ((0, 0), m) x * (ω x.1 y.1 * medBlockProbe (0, 0) (0, 1) K x.2 y.2)) =
        if m.1.1 = 0 ∧ y.2.1 = (0, 1) then ω (0, m.1.2) y.1 * K m.2 y.2.2 else 0 := by
      intro ⟨⟨m1', m2'⟩, v'⟩ ⟨⟨a2, b2⟩, ⟨⟨q1, q2⟩, u2⟩⟩
      by_cases hcond : m1' = 0 ∧ (q1, q2) = (0, 1)
      · obtain ⟨hm1, hq⟩ := hcond
        subst hm1
        simp only [Prod.mk.injEq] at hq
        rcases hq with ⟨hq1, hq2⟩; subst hq1; subst hq2
        simp only [and_self, ite_true]
        rw [Finset.sum_eq_single (((0 : Qubit), m2'), (((0 : Qubit), (0 : Qubit)), v'))]
        · simp only [W, holonomyGHG, holonomyOp, medBlockProbe, Fin.reduceEq, and_self,
            and_false, false_and, ite_true, ite_false, Matrix.mul_one, one_mul]
          split_ifs <;> simp [Matrix.one_apply_eq]
        · rintro ⟨⟨a1, b1⟩, ⟨⟨p1, p2⟩, u1⟩⟩ _ hne
          by_cases hp : p1 = 0 ∧ p2 = 0
          · rcases hp with ⟨hp1, hp2⟩; subst hp1; subst hp2
            by_cases hab : a1 = 0 ∧ b1 = m2'
            · rcases hab with ⟨ha1, hb1⟩; subst ha1; subst hb1
              have hu1 : u1 ≠ v' := fun hu => hne (by subst hu; rfl)
              have h1 : (1 : CMatrix V V) v' u1 = 0 := Matrix.one_apply_ne (Ne.symm hu1)
              have hW0 : W ((0, 0), ((0, b1), v')) ((0, b1), ((0, 0), u1)) = 0 := by
                simp only [W, holonomyGHG, holonomyOp, Fin.reduceEq, and_self, and_false,
                  false_and, ite_true, ite_false, Matrix.mul_one]
                split_ifs <;> simp [h1]
              rw [hW0, zero_mul]
            · have hW0 : W ((0, 0), ((0, m2'), v')) ((a1, b1), ((0, 0), u1)) = 0 := by
                simp only [W, holonomyGHG]
                rw [if_neg (fun h => hab ⟨h.1.symm, h.2.2.2.symm⟩)]
              rw [hW0, zero_mul]
          · have hP0 : medBlockProbe (0, 0) (0, 1) K ((p1, p2), u1) ((0, 1), u2) = 0 := by
              simp only [medBlockProbe]
              split_ifs with h
              · exact (hp (Prod.mk.inj h.1)).elim
              · rfl
            rw [hP0, mul_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hcond, ite_false]
        apply Finset.sum_eq_zero
        rintro ⟨⟨a1, b1⟩, ⟨⟨p1, p2⟩, u1⟩⟩ _
        by_cases hq : (q1, q2) = (0, 1)
        · have hm1 : m1' ≠ 0 := fun h => hcond ⟨h, hq⟩
          by_cases hp : (p1, p2) = (0, 0)
          · have hW0 : W ((0, 0), ((m1', m2'), v')) ((a1, b1), ((p1, p2), u1)) = 0 := by
              have hp1 : p1 = 0 := (Prod.mk.inj hp).1
              subst hp1; simp [W, holonomyGHG, hm1]
            rw [hW0, zero_mul]
          · simp [medBlockProbe, hp]
        · simp [medBlockProbe, hq]
    simp_rw [hX]
    -- Now collapse the `y`-sum and `m`-sum using `Fintype.sum_prod_type` ONLY on `m` and `y`:
    have hM : ∀ m : (Qubit × Qubit) × V,
        (∑ y : Whole ((Qubit × Qubit) × V),
          (if m.1.1 = 0 ∧ y.2.1 = (0, 1) then ω (0, m.1.2) y.1 * K m.2 y.2.2 else 0) *
            star (W ((1, 1), m) y)) =
        if m.1.1 = 0 then
          ω (0, m.1.2) (1, m.1.2) *
            (if m.1.2 = 0 then ∑ u2 : V, K m.2 u2 * star (U_hol m.2 u2) else -(K m.2 m.2))
        else 0 := by
      rintro ⟨⟨m1', m2'⟩, v'⟩
      by_cases hm1 : m1' = 0
      · subst hm1
        simp only [ite_true, true_and]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single ((1 : Qubit), m2')]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single ((0 : Qubit), (1 : Qubit))]
          · simp only [ite_true]
            fin_cases m2'
            · simp only [Fin.zero_eta, ite_true, W, holonomyGHG, holonomyOp, Fin.reduceEq,
                and_self, false_and, ite_false, one_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u2 _ => by ring
            · simp only [Fin.mk_one, Fin.reduceEq, ite_false, W, holonomyGHG, holonomyOp,
                and_self, ite_true, hU.1]
              rw [Finset.sum_eq_single v']
              · simp [Matrix.one_apply_eq]
              · intro u2 _ hu2; simp [Matrix.one_apply_ne (Ne.symm hu2)]
              · intro h; exact (h (Finset.mem_univ _)).elim
          · intro q _ hq
            apply Finset.sum_eq_zero; intro u2 _; simp [hq]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rintro ⟨a2, b2⟩ _ hab
          apply Finset.sum_eq_zero; rintro ⟨⟨q1, q2⟩, u2⟩ _
          have hW0 : W ((1, 1), ((0, m2'), v')) ((a2, b2), ((q1, q2), u2)) = 0 := by
            have : ¬ (1 = a2 ∧ 1 = q2 ∧ 0 = q1 ∧ m2' = b2) := fun h =>
              hab (Prod.ext h.1.symm h.2.2.2.symm)
            simp [W, holonomyGHG, this]
          rw [hW0, star_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hm1, false_and, ite_false, zero_mul, Finset.sum_const_zero]
    simp_rw [hM]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.reduceEq, ite_true, ite_false, add_zero, hω0, hω1,
      Finset.sum_const_zero]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    congr 1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  -- Step 2: Reversed probe `E_{(0,1),(0,0)} ⊗ K'` maps to `0` at `(0, 0), (1, 1)` identically!
  have hEvalRev : ∀ K' : CMatrix V V,
      partialTraceRight (W * (ω ⊗ₖ medBlockProbe (0, 1) (0, 0) K') * Wᴴ) (0, 0) (1, 1) = 0 := by
    intro K'
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply]
    apply Finset.sum_eq_zero; intro m _
    apply Finset.sum_eq_zero; intro y _
    have h0 : ∑ x : Whole ((Qubit × Qubit) × V),
        W ((0, 0), m) x * (ω x.1 y.1 * medBlockProbe (0, 1) (0, 0) K' x.2 y.2) = 0 := by
      apply Finset.sum_eq_zero; intro x _
      by_cases hp : x.2.1 = (0, 1)
      · have hW0 : W ((0, 0), m) x = 0 := by
          rcases m with ⟨⟨m1', m2'⟩, v'⟩
          rcases x with ⟨⟨a1, b1⟩, ⟨⟨p1, p2⟩, u1⟩⟩
          have hp2 : p2 = 1 := (Prod.mk.inj hp).2
          subst hp2; simp [W, holonomyGHG]
        rw [hW0, zero_mul]
      · simp [medBlockProbe, hp]
    rw [h0, zero_mul]
  -- Step 3: Build `X(K) ∈ L⊥` for `K := U_hol - 1` (zero cancellation!) and conclude `U_hol = 1`!
  let K : CMatrix V V := U_hol - 1
  let H10 : CMatrix V V := fun u v => H_graph ((0, 1), u) ((0, 0), v)
  have hTrProbe : ∀ (p q : Qubit × Qubit) (M : CMatrix V V),
      Matrix.trace (H_graph * medBlockProbe p q M) =
        ∑ u : V, ∑ v : V, H_graph (q, u) (p, v) * M v u := by
    intro p q M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
      · refine Finset.sum_congr rfl fun v _ => ?_
        simp [medBlockProbe]
      · intro r _ hr
        apply Finset.sum_eq_zero; intro v _
        simp [medBlockProbe, hr]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r _ hr
      apply Finset.sum_eq_zero; intro u _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro s _
      apply Finset.sum_eq_zero; intro v _
      simp [medBlockProbe, hr]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hTr0 : Matrix.trace (K * (U_holᴴ - 1)) = 0 := by
    by_cases hH10 : H10 = 0
    · let X := medBlockProbe (0, 0) (0, 1) K
      have hX_diag : ∀ i, X i i = 0 := fun ⟨p, v⟩ => by
        simp only [X, medBlockProbe]
        split_ifs with h
        · exfalso; exact absurd (h.1.symm.trans h.2) (by decide)
        · rfl
      have hX_tr : Matrix.trace (H_graph * X) = 0 := by
        rw [hTrProbe]
        apply Finset.sum_eq_zero; intro u _
        apply Finset.sum_eq_zero; intro v _
        have h0 : H10 u v = 0 := congrFun (congrFun hH10 u) v
        change H10 u v * K v u = 0
        rw [h0, zero_mul]
      have hAnn0 := congrFun (congrFun (hAnnGHG X hX_diag hX_tr) (0, 0)) (1, 1)
      rw [hEvalFwd K, Matrix.zero_apply] at hAnn0
      exact (mul_eq_zero.mp hAnn0).resolve_left hc
    · -- General case `H10 ≠ 0`: since `H_graph.IsHermitian`, `H01 = H10ᴴ` has strictly positive
      -- Frobenius norm `nH := ∑ u, ∑ v, normSq (H10 u v) > 0`. Take
      -- `X := (E_{(0,0),(0,1)} ⊗ K) - (Tr(H * (E_{(0,0),(0,1)} ⊗ K)) / nH) • (E_{(0,1),(0,0)} ⊗ H10)`!
      -- Notice `Tr(H * (E_{(0,1),(0,0)} ⊗ H10)) = ∑ u, ∑ v, H((0,0), u) ((0,1), v) * H10 v u = ∑ u, ∑ v, star(H10 v u) * H10 v u = nH`!
      let nH : ℝ := ∑ v : V, ∑ u : V, Complex.normSq (H10 v u)
      have hnH_pos : 0 < nH := by
        by_contra hle
        have h0 : nH = 0 :=
          le_antisymm (not_lt.mp hle)
            (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ => Complex.normSq_nonneg _)
        apply hH10; ext v u
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
          Finset.sum_nonneg fun s _ => Complex.normSq_nonneg _).mp h0 v (Finset.mem_univ v)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => Complex.normSq_nonneg _).mp h1 u
          (Finset.mem_univ u)
        exact Complex.normSq_eq_zero.mp h2
      let trFwd : ℂ := Matrix.trace (H_graph * medBlockProbe (0, 0) (0, 1) K)
      let α : ℂ := trFwd / (nH : ℂ)
      let X := medBlockProbe (0, 0) (0, 1) K - α • medBlockProbe (0, 1) (0, 0) H10
      have hX_diag : ∀ i, X i i = 0 := fun ⟨p, v⟩ => by
        simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, medBlockProbe]
        have h1 : ¬ (p = (0, 0) ∧ p = (0, 1)) := fun h => absurd (h.1.symm.trans h.2) (by decide)
        have h2 : ¬ (p = (0, 1) ∧ p = (0, 0)) := fun h => absurd (h.1.symm.trans h.2) (by decide)
        simp [h1, h2]
      have hTrRev : Matrix.trace (H_graph * medBlockProbe (0, 1) (0, 0) H10) = (nH : ℂ) := by
        rw [hTrProbe]
        simp only [nH, Complex.ofReal_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
        have hSym : H_graph ((0, 0), u) ((0, 1), v) = star (H10 v u) := by
          simpa [H10, Matrix.conjTranspose_apply] using
            (congrFun (congrFun hH_herm.eq ((0, 0), u)) ((0, 1), v)).symm
        rw [hSym, mul_comm, Complex.star_def, Complex.mul_conj]
      have hX_tr : Matrix.trace (H_graph * X) = 0 := by
        simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          smul_eq_mul, hTrRev]
        have hnH_ne : (nH : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnH_pos.ne'
        change trFwd - (trFwd / (nH : ℂ)) * (nH : ℂ) = 0
        rw [div_mul_cancel₀ _ hnH_ne, sub_self]
      have hAnn0 := congrFun (congrFun (hAnnGHG X hX_diag hX_tr) (0, 0)) (1, 1)
      have hLin :
          partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ) (0, 0) (1, 1) =
            partialTraceRight (W * (ω ⊗ₖ medBlockProbe (0, 0) (0, 1) K) * Wᴴ) (0, 0) (1, 1) -
            α * partialTraceRight (W * (ω ⊗ₖ medBlockProbe (0, 1) (0, 0) H10) * Wᴴ) (0, 0) (1, 1) := by
        have hKSub : ω ⊗ₖ X =
            ω ⊗ₖ medBlockProbe (0, 0) (0, 1) K - α • (ω ⊗ₖ medBlockProbe (0, 1) (0, 0) H10) := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          simp [X, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
        have hWSub : W * (ω ⊗ₖ X) * Wᴴ =
            W * (ω ⊗ₖ medBlockProbe (0, 0) (0, 1) K) * Wᴴ -
            α • (W * (ω ⊗ₖ medBlockProbe (0, 1) (0, 0) H10) * Wᴴ) := by
          rw [hKSub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [hWSub, partialTraceRight_sub]
        have hPT_smul : ∀ (R : CMatrix (Whole ((Qubit × Qubit) × V)) (Whole ((Qubit × Qubit) × V))),
            partialTraceRight (α • R) (0, 0) (1, 1) = α * partialTraceRight R (0, 0) (1, 1) := by
          intro R; simp [partialTraceRight, Matrix.smul_apply, Finset.mul_sum]
        simp only [Matrix.sub_apply, hPT_smul]
      rw [hLin, hEvalFwd K, hEvalRev H10, mul_zero, sub_zero, Matrix.zero_apply] at hAnn0
      exact (mul_eq_zero.mp hAnn0).resolve_left hc
  have hFrob0 : ∑ i : V, ∑ j : V, Complex.normSq (K i j) = 0 := by
    have hKadj : U_holᴴ - 1 = Kᴴ := by
      simp [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    rw [hKadj] at hTr0
    have hTrEq : Matrix.trace (K * Kᴴ) = ((∑ i : V, ∑ j : V, Complex.normSq (K i j) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj]
    rw [hTrEq] at hTr0
    exact Complex.ofReal_eq_zero.mp hTr0
  apply sub_eq_zero.mp
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
    Finset.sum_nonneg fun c _ => Complex.normSq_nonneg _).mp hFrob0 i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => Complex.normSq_nonneg _).mp h1 j
    (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp h2

/-- Depth-2 product `W_nu := H_nu * G_swap` on `Whole (Qubit × Qubit)` where
`G_swap = (CZ · SWAP)_{A, M1} ⊗ I_{M2}` and `H_nu = |0⟩⟨0|_{M1} ⊗ h₀ + |1⟩⟨1|_{M1} ⊗ h₁`:
maps `|a, b, m1, m2⟩ ↦ (-1)^(a*m1) |m1⟩_A ⊗ |a⟩_{M1} ⊗ h_a |b, m2⟩_{B M2}`. -/
def nonUniformHG (h₀ h₁ : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
    CMatrix (Whole (Qubit × Qubit)) (Whole (Qubit × Qubit)) :=
  fun ⟨⟨a', b'⟩, ⟨m1', m2'⟩⟩ ⟨⟨a, b⟩, ⟨m1, m2⟩⟩ =>
    if a' = m1 ∧ m1' = a then
      (if a = 1 ∧ m1 = 1 then (-1 : ℂ) else 1) *
        (if a = 0 then h₀ (b', m2') (b, m2) else h₁ (b', m2') (b, m2))
    else 0

/-- Induced single-qubit `B`-channel `E_h(ω_B, τ) := Tr_{M2}(h (ω_B ⊗ τ) hᴴ)` on `M₂(ℂ)`. -/
def inducedBChannel (h : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (ω_B τ : CMatrix Qubit Qubit) : CMatrix Qubit Qubit :=
  fun b1 b2 => ∑ m2 : Qubit, (h * (ω_B ⊗ₖ τ) * hᴴ) (b1, m2) (b2, m2)

/-- **Theorem R4.4 (`MASTER-EQ-2` Exact Non-Uniform Pair-Preserving CPTP Channel Equality):**
For `G_swap = (CZ·SWAP)_{A, M1} ⊗ I_{M2}` and ANY pair-preserving `H_nu = |0⟩⟨0|_{M1} ⊗ h₀ + |1⟩⟨1|_{M1} ⊗ h₁`,
and ANY equatorial two-qubit `ω` with `ω (0, b) (0, b') = ω (1, b) (1, b') = (1/2) * ω_B b b'`,
annihilation of `|0⟩⟨1|_{M1} ⊗ τ ∈ L⊥` by `W_nu = H_nu * G_swap` forces **exact CPTP channel
equality on ALL of `M₂(ℂ)`**:
`inducedBChannel h₀ ω_B τ = inducedBChannel h₁ ω_B τ` for EVERY `τ : CMatrix Qubit Qubit`! -/
theorem theorem_R4_4_nonuniform_channel_eq
    (h₀ h₁ : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (ω : CMatrix Path Path) (ω_B : CMatrix Qubit Qubit)
    (hω_eq0 : ∀ b1 b2 : Qubit, ω (0, b1) (0, b2) = (1 / 2 : ℂ) * ω_B b1 b2)
    (hω_eq1 : ∀ b1 b2 : Qubit, ω (1, b1) (1, b2) = (1 / 2 : ℂ) * ω_B b1 b2)
    (τ : CMatrix Qubit Qubit)
    (hAnn : partialTraceRight
      (nonUniformHG h₀ h₁ * (ω ⊗ₖ (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ τ)) *
        (nonUniformHG h₀ h₁)ᴴ) = 0) :
    inducedBChannel h₀ ω_B τ = inducedBChannel h₁ ω_B τ := by
  let W := nonUniformHG h₀ h₁
  let X : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
    Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ τ
  -- Compute `partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ) (0, b1) (1, b2)`:
  ext b1 b2
  have h0 := congrFun (congrFun hAnn (0, b1)) (1, b2)
  have hEval : partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ) (0, b1) (1, b2) =
      (1 / 2 : ℂ) * (inducedBChannel h₀ ω_B τ b1 b2 - inducedBChannel h₁ ω_B τ b1 b2) := by
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    -- For each `m1' ∈ {0, 1}` and `m2' ∈ {0, 1}`:
    -- `W ((0, b1), (m1', m2')) ((a1, c1), (p1, p2))` is nonzero iff `p1 = 0 ∧ a1 = m1'`,
    -- `W ((1, b2), (m1', m2')) ((a2, c2), (q1, q2))` is nonzero iff `q1 = 1 ∧ a2 = m1'`.
    have hTerm : ∀ m1' m2' : Qubit,
        ∑ a2 : Qubit, ∑ c2 : Qubit, ∑ q1 : Qubit, ∑ q2 : Qubit,
          (∑ a1 : Qubit, ∑ c1 : Qubit, ∑ p1 : Qubit, ∑ p2 : Qubit,
            W ((0, b1), (m1', m2')) ((a1, c1), (p1, p2)) *
              (ω (a1, c1) (a2, c2) * X (p1, p2) (q1, q2))) *
          star (W ((1, b2), (m1', m2')) ((a2, c2), (q1, q2))) =
        (if m1' = 0 then (1 / 2 : ℂ) * (h₀ * (ω_B ⊗ₖ τ) * h₀ᴴ) (b1, m2') (b2, m2')
         else -((1 / 2 : ℂ) * (h₁ * (ω_B ⊗ₖ τ) * h₁ᴴ) (b1, m2') (b2, m2'))) := by
      intro m1' m2'
      rw [Finset.sum_eq_single m1']
      · rw [Finset.sum_congr rfl fun c2 _ => Finset.sum_eq_single (1 : Qubit) ?_ ?_]
        · -- Simplify inner sum to `a1 = m1', p1 = 0`:
          have hIn : ∀ c2 q2 : Qubit,
              (∑ a1 : Qubit, ∑ c1 : Qubit, ∑ p1 : Qubit, ∑ p2 : Qubit,
                W ((0, b1), (m1', m2')) ((a1, c1), (p1, p2)) *
                  (ω (a1, c1) (m1', c2) * X (p1, p2) (1, q2))) =
              ∑ c1 : Qubit, ∑ p2 : Qubit,
                (if m1' = 0 then h₀ (b1, m2') (c1, p2) else h₁ (b1, m2') (c1, p2)) *
                  (((1 / 2 : ℂ) * ω_B c1 c2) * τ p2 q2) := by
            intro c2 q2
            rw [Finset.sum_eq_single m1']
            · refine Finset.sum_congr rfl fun c1 _ => ?_
              rw [Finset.sum_eq_single (0 : Qubit)]
              · refine Finset.sum_congr rfl fun p2 _ => ?_
                have hX : X (0, p2) (1, q2) = τ p2 q2 := by
                  simp [X, Matrix.kroneckerMap_apply]
                have hW : W ((0, b1), (m1', m2')) ((m1', c1), (0, p2)) =
                    if m1' = 0 then h₀ (b1, m2') (c1, p2) else h₁ (b1, m2') (c1, p2) := by
                  simp [W, nonUniformHG]
                rw [hX, hW]
                fin_cases m1' <;> simp [hω_eq0, hω_eq1]
              · intro p1 _ hp1
                apply Finset.sum_eq_zero; intro p2 _
                have hW0 : W ((0, b1), (m1', m2')) ((m1', c1), (p1, p2)) = 0 := by
                  simp [W, nonUniformHG, Ne.symm hp1]
                rw [hW0, zero_mul]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro a1 _ ha1
              apply Finset.sum_eq_zero; intro c1 _
              apply Finset.sum_eq_zero; intro p1 _
              apply Finset.sum_eq_zero; intro p2 _
              have hW0 : W ((0, b1), (m1', m2')) ((a1, c1), (p1, p2)) = 0 := by
                simp [W, nonUniformHG, Ne.symm ha1]
              rw [hW0, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp_rw [hIn]
          fin_cases m1'
          · simp only [Fin.zero_eta, ite_true, W, nonUniformHG, Fin.reduceEq, and_self,
              false_and, ite_false, one_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c2 _ => Finset.sum_congr rfl fun q2 _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c1 _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p2 _ => by ring
          · simp only [Fin.mk_one, Fin.reduceEq, ite_false, W, nonUniformHG, and_self, ite_true,
              neg_mul, one_mul, star_neg, mul_neg, Finset.sum_neg_distrib, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
              Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun c2 _ => Finset.sum_congr rfl fun q2 _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c1 _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p2 _ => by ring
        · intro q1 _ hq1
          apply Finset.sum_eq_zero; intro q2 _
          have hW0 : W ((1, b2), (m1', m2')) ((m1', c2), (q1, q2)) = 0 := by
            simp [W, nonUniformHG, Ne.symm hq1]
          rw [hW0, star_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a2 _ ha2
        apply Finset.sum_eq_zero; intro c2 _
        apply Finset.sum_eq_zero; intro q1 _
        apply Finset.sum_eq_zero; intro q2 _
        have hW0 : W ((1, b2), (m1', m2')) ((a2, c2), (q1, q2)) = 0 := by
          simp [W, nonUniformHG, Ne.symm ha2]
        rw [hW0, star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hTerm]
    simp only [Fin.sum_univ_two, Fin.reduceEq, ite_true, ite_false, inducedBChannel]
    ring
  rw [hEval, Matrix.zero_apply] at h0
  have hSub0 : inducedBChannel h₀ ω_B τ b1 b2 - inducedBChannel h₁ ω_B τ b1 b2 = 0 :=
    (mul_eq_zero.mp h0).resolve_left (by norm_num)
  exact sub_eq_zero.mp hSub0

/-- Unified closed-branch structural witness for a word `W ∈ ctx.G` in the Strict B2 (`H ≠ 0`)
rank-3 regime, capturing EVERY branch proved PPT in Sections 1–4:
1. `factorizedClassD`: Factorized Class-D `(A, M₁) | (B, M₂)` + `H` inside `M₁`-components (via
   Universal Component-Pinching Lemma P `factorized_strictB2_ppt`, reconciling Codex's Bell-pair-swap!).
2. `xStateControlled`: Arbitrary-dimension `(A, B)`-controlled unitary on X-state `ω` (covers
   Tilted Pure-Choi `Theorem 4A`, Equatorial Pure-Choi `Theorem R3.3`, and `Control 15` even-even!).
3. `control15OddA`: `Control 15` odd-`A` words (swapping `A ↔ M₁` with `H` inside `M₁`-blocks;
   Lemma P + `control15_oddA_isPSDProductSum`).
4. `control15EvenAOddB`: `Control 15` even-`A`, odd-`B` words on X-state `ω`
   (`control15_evenA_oddB_isPSDProductSum`).
5. `classicalOrSep`: Direct `IsPSDProductSum` (e.g. `IsClassicalOnA` / `IsClassicalOnB` / one-site
   classicalized words).

Retained micro-boundaries B1 (general left-rotated `V_M` + mixed `ω_A` signed graphs on `|J| ≥ 3`,
owned by the mixed-`ω` population kernel lane) and B2 (general multi-generator non-commuting
`V_g, V_h` on `d ≥ 6`) reduce into this disjunction with zero `sorry` and zero FS8 overreading. -/
inductive StrictB2R3ClosedWord {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) : Prop where
  | factorizedClassD
      (M₁ M₂ : Type) (_ : Fintype M₁) (_ : DecidableEq M₁) (_ : Fintype M₂) (_ : DecidableEq M₂)
      (e : Qubit × B ≃ M₁ × M₂)
      (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
      (hH_block : ∀ i j, (e i).1 ≠ (e j).1 → H i j = 0)
      (hW : W ∈ ctx.G)
      (WA : CMatrix (Qubit × M₁) (Qubit × M₁))
      (WB : CMatrix (Qubit × M₂) (Qubit × M₂))
      (hW_fact : ∀ (a1 a2 b1 b2 : Qubit) (m1 m2 : Qubit × B),
        W ((a1, b1), m1) ((a2, b2), m2) =
          WA (a1, (e m1).1) (a2, (e m2).1) * WB (b1, (e m1).2) (b2, (e m2).2))
  | xStateControlled
      (hωX : ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0)
      (V : Qubit → Qubit → CMatrix (Qubit × B) (Qubit × B))
      (hV : ∀ a b, (V a b)ᴴ * V a b = 1)
      (hW_ctrl : ∀ (a1 b1 a2 b2 : Qubit) (m1 m2 : Qubit × B),
        W ((a1, b1), m1) ((a2, b2), m2) =
          if a1 = a2 ∧ b1 = b2 then V a1 b1 m1 m2 else 0)
  | control15OddA
      (comp : Qubit × B → Qubit)
      (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
      (hH_block : ∀ i j, comp i ≠ comp j → H i j = 0)
      (hW : W ∈ ctx.G)
      (π : Qubit ≃ Qubit)
      (hSwapA : ∀ (a1 a2 b1 b2 : Qubit) (m1 m2 : Qubit × B),
        a1 ≠ π (comp m2) → W ((a1, b1), m1) ((a2, b2), m2) = 0)
  | control15EvenAOddB
      (hω_no_A_coh : ∀ (a1 a2 b : Qubit), a1 ≠ a2 → ctx.ω.matrix (a1, b) (a2, b) = 0)
      (πA : Qubit ≃ Qubit) (readB : Qubit × B → Qubit)
      (hPresA_swapB : ∀ (a1 a2 b1 b2 : Qubit) (m1 m2 : Qubit × B),
        (a1 ≠ πA a2 ∨ readB m1 ≠ b2) → W ((a1, b1), m1) ((a2, b2), m2) = 0)
  | classicalOrSep
      (hSepOut : ∀ (ρM : Density (Qubit × B)),
        IsPSDProductSum (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM.matrix) * Wᴴ)))

/-- Helper: Every PSD matrix `P` satisfies `0 ≤ (P x x).re` and the `2×2` principal minor bound
`‖P x y‖^2 ≤ (P x x).re * (P y y).re`. -/
lemma posSemidef_two_by_two_minor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : CMatrix ι ι) (hP : P.PosSemidef) (x y : ι) :
    0 ≤ (P x x).re ∧ ‖P x y‖ ^ 2 ≤ (P x x).re * (P y y).re := by
  have hQuad : ∀ v : ι → ℂ, 0 ≤ (star v ⬝ᵥ P.mulVec v).re := fun v => by
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP).2 v
    exact (Complex.nonneg_iff.mp h0).1
  have hDiag : ∀ z : ι, 0 ≤ (P z z).re := fun z => by
    have h0 := hQuad (Pi.single z 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h0
  refine ⟨hDiag x, ?_⟩
  by_cases hxy : x = y
  · subst hxy
    have hReal : P x x = ((P x x).re : ℂ) := by
      have hH := congrFun (congrFun hP.isHermitian.eq x) x
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hH
      have hIm := congrArg Complex.im hH
      simp only [Complex.conj_im] at hIm
      apply Complex.ext <;> simp [show (P x x).im = 0 by linarith]
    rw [hReal, Complex.norm_real, Real.norm_of_nonneg (hDiag x)]
    simp only [Complex.ofReal_re]
    nlinarith
  · -- Take `v = t • e_x - (P x y) • e_y` (Wait: `v = t • e_x + (-star(P x y)) • e_y` so
    -- `star(v x) * P x y * v y = -t * ‖P x y‖^2`!)
    -- Explicitly `q(t) = (P x x).re * t^2 - 2 * ‖P x y‖^2 * t + (P y y).re * ‖P x y‖^2 ≥ 0` for all `t : ℝ`!
    have hPoly : ∀ t : ℝ,
        0 ≤ (P x x).re * t ^ 2 - 2 * ‖P x y‖ ^ 2 * t + (P y y).re * ‖P x y‖ ^ 2 := by
      intro t
      let v : ι → ℂ := fun k => if k = x then (t : ℂ) else if k = y then -(star (P x y)) else 0
      have h0 := hQuad v
      have hH_yx : P y x = star (P x y) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hP.isHermitian.eq y) x).symm
      have hEval : star v ⬝ᵥ P.mulVec v =
          ((t ^ 2 : ℝ) : ℂ) * P x x + ((‖P x y‖ ^ 2 : ℝ) : ℂ) * P y y -
            ((2 * ‖P x y‖ ^ 2 * t : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v]
        have hSum : ∀ f : ι → ℂ, (∀ k, k ≠ x → k ≠ y → f k = 0) →
            ∑ k : ι, f k = f x + f y := by
          intro f hf
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
          congr 1
          rw [Finset.sum_eq_single y]
          · intro k hk hky
            exact hf k (Finset.ne_of_mem_erase hk) hky
          · intro hy
            exact (hy (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩)).elim
        rw [hSum _ (fun k hkx hky => by simp [hkx, hky])]
        have hIn : ∀ a : ι,
            ∑ j : ι, P a j * (if j = x then (t : ℂ) else if j = y then -star (P x y) else 0) =
            P a x * (t : ℂ) + P a y * (-star (P x y)) := by
          intro a
          rw [hSum _ (fun j hjx hjy => by simp [hjx, hjy])]
          simp [Ne.symm hxy]
        rw [hIn x, hIn y]
        simp only [ite_true, Ne.symm hxy, ite_false, star_neg, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_conj, hH_yx]
        have hNS : P x y * (starRingEnd ℂ) (P x y) = ((‖P x y‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast at hNS ⊢
        linear_combination (-(t : ℂ) * 2 + P y y) * hNS
      rw [hEval] at h0
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at h0
      linarith
    by_cases hN : ‖P x y‖ = 0
    · rw [hN]; nlinarith [hDiag x, hDiag y]
    · have hN2 : 0 < ‖P x y‖ ^ 2 := sq_pos_of_ne_zero hN
      by_cases hPx : (P x x).re = 0
      · have h1 := hPoly 1
        have h2 := hPoly ((P y y).re + 1)
        rw [hPx] at h1 h2
        nlinarith [hDiag y]
      · have hPx_pos : 0 < (P x x).re := lt_of_le_of_ne (hDiag x) (Ne.symm hPx)
        have hMin := hPoly (‖P x y‖ ^ 2 / (P x x).re)
        have hMul : 0 ≤ (P x x).re *
            ((P x x).re * (‖P x y‖ ^ 2 / (P x x).re) ^ 2 -
              2 * ‖P x y‖ ^ 2 * (‖P x y‖ ^ 2 / (P x x).re) +
              (P y y).re * ‖P x y‖ ^ 2) := mul_nonneg hPx_pos.le hMin
        have hSimp : (P x x).re *
            ((P x x).re * (‖P x y‖ ^ 2 / (P x x).re) ^ 2 -
              2 * ‖P x y‖ ^ 2 * (‖P x y‖ ^ 2 / (P x x).re) +
              (P y y).re * ‖P x y‖ ^ 2) =
            ‖P x y‖ ^ 2 * ((P x x).re * (P y y).re - ‖P x y‖ ^ 2) := by
          field_simp [hPx]; ring
        rw [hSimp] at hMul
        nlinarith

/-- Helper: Any separable two-qubit density `ω` (`IsSeparableState`) is PPT and satisfies the
exact X-state minor bounds `hDiagNonneg`, `hPPT1`, `hPPT2` required by `general_xstate_controlled_ppt`. -/
lemma isSeparable_xstate_ppt_bounds (ω : Density Path)
    (hSep : Classification.SeparableMatrix ω.matrix) :
    (∀ p : Path, 0 ≤ (ω.matrix p p).re) ∧
    ‖ω.matrix (0, 1) (1, 0)‖ ^ 2 ≤ (ω.matrix (0, 0) (0, 0)).re * (ω.matrix (1, 1) (1, 1)).re ∧
    ‖ω.matrix (0, 0) (1, 1)‖ ^ 2 ≤ (ω.matrix (0, 1) (0, 1)).re * (ω.matrix (1, 0) (1, 0)).re := by
  have hPSDProd : IsPSDProductSum ω.matrix := by
    obtain ⟨n, p, α, β, hp, _, hω⟩ := hSep
    refine ⟨Fin n, inferInstance, fun i => ((p i : ℝ) : ℂ) • (α i).matrix, fun i => (β i).matrix,
      fun i => ?_, fun i => (β i).positive, ?_⟩
    · have hNN : (0 : ℂ) ≤ ((p i : ℝ) : ℂ) := by exact_mod_cast hp i
      exact (α i).positive.smul hNN
    · rw [hω]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul,
        mul_assoc]
  have hPT : (Classification.partialTranspose ω.matrix).PosSemidef := isPSDProductSum_ppt hPSDProd
  refine ⟨fun p => (posSemidef_two_by_two_minor ω.matrix ω.positive p p).1, ?_, ?_⟩
  · have h := (posSemidef_two_by_two_minor _ hPT (0, 0) (1, 1)).2
    simpa [Classification.partialTranspose] using h
  · have h := (posSemidef_two_by_two_minor _ hPT (0, 1) (1, 0)).2
    simpa [Classification.partialTranspose] using h

/-- **Top-Level Strict B2 Rank-3 All-`ρM` PPT Theorem:**
Every closed Strict B2 Rank-3 word `W` (including factorized Class-D, Tilted/Equatorial Pure-Choi,
and ALL parities of non-factorized `Control 15`) produces an unconditionally PPT matter state for
**EVERY** mediator density `ρM : Density (Qubit × B)` (including arbitrary off-diagonal coherences
and Bell pairs!). -/
theorem strictB2_r3_assembly_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (hClass : StrictB2R3ClosedWord ctx H W)
    (ρM : Density (Qubit × B)) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM.matrix) * Wᴴ))).PosSemidef := by
  rcases hClass with
    ⟨M₁, M₂, hF1, hD1, hF2, hD2, e, hKern, hH_block, hW, WA, WB, hW_fact⟩
    | ⟨hωX, V, hV, hW_ctrl⟩
    | ⟨comp, hKern, hH_block, hW, π, hSwapA⟩
    | ⟨hω_no_A_coh, πA, readB, hPresA_swapB⟩
    | ⟨hSepOut⟩
  · exact @factorized_strictB2_ppt B _ _ _ M₁ M₂ hF1 hD1 hF2 hD2 ctx H hKern e hH_block W hW
      WA WB hW_fact ρM.matrix ρM.positive
  · obtain ⟨hDiag, hPPT1, hPPT2⟩ := isSeparable_xstate_ppt_bounds ctx.ω ctx.hSep
    have hWeq : W = fun x y => if x.1 = y.1 then V x.1.1 x.1.2 x.2 y.2 else 0 := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      rw [hW_ctrl]
      simp only [Prod.mk.injEq]
    rw [hWeq]
    exact general_xstate_controlled_ppt ctx.ω.matrix ctx.ω.positive.isHermitian hωX
      hDiag hPPT1 hPPT2 V hV ρM
  · exact isPSDProductSum_ppt
      (control15_oddA_isPSDProductSum ctx H hKern comp hH_block W hW π hSwapA ρM.matrix ρM.positive)
  · exact isPSDProductSum_ppt
      (control15_evenA_oddB_isPSDProductSum ctx.ω.matrix ctx.ω.positive hω_no_A_coh W πA readB
        hPresA_swapB ρM.matrix ρM.positive)
  · exact isPSDProductSum_ppt (hSepOut ρM)

/-- **Top-Level Strict B2 Rank-3 Headline Return Theorem (`¬ GIE+`):**
Connects `strictB2_r3_assembly_ppt` directly to `not_gie_of_posSemidef_add_margin` (with zero
slack `E = 0 ≤ 11/1000`), discharging `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)`! -/
theorem strictB2_r3_assembly_not_gie {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (m : Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (ρM : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM.matrix) * Wᴴ))
    (hClass : StrictB2R3ClosedWord ctx H W) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact strictB2_r3_assembly_ppt ctx H W hClass ρM

end GeneralCrossPairMixingAndAssembly

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
