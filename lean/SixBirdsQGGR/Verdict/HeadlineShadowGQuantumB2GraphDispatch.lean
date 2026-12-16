import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2SignedC4

/-! Literal `QuantumContext B` → Strict-B2 Graph / Component / Signed-`C_4` Dispatch Layer.

Bridges a literal `ctx : QuantumContext B` with Strict-B2 off-diagonal Hermitian `H ≠ 0`
(from `quantum_shadow_dichotomy`) directly into `HeadlineShadowGQuantumB2R12ClockedGraphs`,
`HeadlineShadowGQuantumB2R12GraphsExt`, `HeadlineShadowGQuantumB2FinalBridges`,
`HeadlineShadowGQuantumB2SignedC4`, and `HeadlineShadowGQuantumB2R3` (`B2R3` Boundary B1):

1. **Section 1 (`StrictB2ConnectedComponents`):** Finite graph connected-component decomposition
   of arbitrary Hermitian off-diagonal `H : CMatrix M M` into `GraphComp H hH`, proving
   `H_eq_zero_across_comp`, `restrictH_isConnectedGraph`, `comp_card_trichotomy` (`1 / 2 / ≥ 3`),
   `H_comp_global_dichotomy`, and direct `strictB2_componentPinch_eq` wiring.
2. **Section 2 (`LiteralAnnihilationToStrictB2L`):** Direct 15-line algebraic dual extraction
   `mem_L_complex_of_ann_kern` & `mem_L_real_of_herm_ann_kern`, yielding `compressedEffect_in_L_real`,
   `localA_matter_weighted_gram_in_L`, `localA_adj_matter_weighted_gram_in_L`, exact reduced
   `A`-marginal population identity `compressedEffect_localLiftA_eq`, plus pure-`A` and
   mixed-diagonal-`A` specializations.
3. **Section 3 (`UnitarySchurSquareAndComponentKills`):** Boundary-free `[0, 1]` square
   Unitary-Schur commutation (`unitary_schur_diag_commute_closed01`, `polar_unitary_of_gram_diag`,
   `unitary_schur_square_commute_of_normal`), 2×2 Hermitian Gram rotation
   (`localA_pure_canonical_rotation`), end-to-end pure-slice connected `|J| ≥ 3` diagonal-Gram
   collapse (`ctx_pure_slice_connected_ge3_gram_diag`), end-to-end mixed-`ω` `max(r_+, r_-) ≥ 3`
   kill (`ctx_mixed_diagA_rank_ge3_kill`), and direct `B2R3` Boundary B1 dispatch.
4. **Section 4 (`SignedC4GaugeAndGroupLiftDispatch`):** Gauge-equivalent signed-`C_4` extraction
   of `MAT(g^2)`, `MAT((g^2)ᴴ)`, `POP(g)`, `POP(gᴴ)` directly from `ctx : QuantumContext B`,
   group-closure `g_A * k_A` active-times-`PreservesZ` lift
   (`siteA_all_sectorMonomial_or_all_preservesZ`, `siteB_all_sectorMonomial_or_all_preservesZ`),
   and end-to-end two-site closure `ctx_signedC4_twoSite_not_gie`.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12GraphsExt
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FinalBridges
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2SignedC4
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ### Section 1: Connected-Component Decomposition of Arbitrary Hermitian Off-Diagonal `H` -/

section StrictB2ConnectedComponents

variable {M : Type*}

/-- Adjacency relation of the off-diagonal support graph of `H : CMatrix M M`. -/
def graphAdj (H : CMatrix M M) (u v : M) : Prop :=
  u ≠ v ∧ H u v ≠ 0

theorem graphAdj_symm (H : CMatrix M M) (hH : H.IsHermitian) {u v : M}
    (h : graphAdj H u v) : graphAdj H v u := by
  refine ⟨h.1.symm, fun h0 => h.2 ?_⟩
  have hEq : star (H v u) = H u v := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq u) v
  rw [← hEq, h0, star_zero]

/-- Reachability (connected-component equivalence relation) on the support graph of `H`. -/
def graphReach (H : CMatrix M M) (u v : M) : Prop :=
  Relation.ReflTransGen (graphAdj H) u v

theorem graphReach_equiv (H : CMatrix M M) (hH : H.IsHermitian) :
    Equivalence (graphReach H) where
  refl _ := Relation.ReflTransGen.refl
  symm {x y} hxy := by
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.head (graphAdj_symm H hH hstep) ih
  trans hxy hyz := Relation.ReflTransGen.trans hxy hyz

/-- Setoid of connected components of a Hermitian matrix `H`. -/
def graphSetoid (H : CMatrix M M) (hH : H.IsHermitian) : Setoid M :=
  ⟨graphReach H, graphReach_equiv H hH⟩

/-- Quotient type of connected components of `H`. -/
def GraphComp (H : CMatrix M M) (hH : H.IsHermitian) : Type _ :=
  Quotient (graphSetoid H hH)

noncomputable instance [Fintype M] (H : CMatrix M M) (hH : H.IsHermitian) :
    Fintype (GraphComp H hH) :=
  letI : Setoid M := graphSetoid H hH
  Quotient.fintype (graphSetoid H hH)

/-- Canonical component projection `compOf H hH : M → GraphComp H hH`. -/
def compOf (H : CMatrix M M) (hH : H.IsHermitian) (i : M) : GraphComp H hH :=
  Quotient.mk (graphSetoid H hH) i

theorem compOf_eq_iff (H : CMatrix M M) (hH : H.IsHermitian) (i j : M) :
    compOf H hH i = compOf H hH j ↔ graphReach H i j :=
  Quotient.eq (r := graphSetoid H hH)

/-- Finite vertex set of a connected component `c : GraphComp H hH`. -/
def compSet [Fintype M] (H : CMatrix M M) (hH : H.IsHermitian) (c : GraphComp H hH) : Finset M :=
  Finset.univ.filter (fun i => compOf H hH i = c)

theorem compOf_surjective (H : CMatrix M M) (hH : H.IsHermitian) :
    Function.Surjective (compOf H hH) :=
  Quotient.mk_surjective

theorem compSet_nonempty [Fintype M] (H : CMatrix M M) (hH : H.IsHermitian) (c : GraphComp H hH) :
    (compSet H hH c).Nonempty := by
  obtain ⟨i, rfl⟩ := compOf_surjective H hH c
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

/-- **Exact Block-Diagonality Across Components:** `H` vanishes identically between distinct
connected components (`compOf H hH i ≠ compOf H hH j → H i j = 0`). -/
theorem H_eq_zero_across_comp (H : CMatrix M M) (hH : H.IsHermitian)
    {i j : M} (hne : compOf H hH i ≠ compOf H hH j) :
    H i j = 0 := by
  by_contra hHij
  have hij : i ≠ j := fun h => hne (congrArg (compOf H hH) h)
  exact hne ((compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, hHij⟩))

/-- Restriction of a matrix `A : CMatrix M M` to the fiber subtype `{i : M // compOf H hH i = c}`. -/
def restrictToComp (H : CMatrix M M) (hH : H.IsHermitian) (c : GraphComp H hH)
    (A : CMatrix M M) :
    CMatrix {i : M // compOf H hH i = c} {i : M // compOf H hH i = c} :=
  fun i j => A i.1 j.1

/-- Restriction of `H` itself to a connected component `c`. -/
abbrev restrictH (H : CMatrix M M) (hH : H.IsHermitian) (c : GraphComp H hH) :
    CMatrix {i : M // compOf H hH i = c} {i : M // compOf H hH i = c} :=
  restrictToComp H hH c H

theorem restrictToComp_isHermitian (H : CMatrix M M) (hH : H.IsHermitian) (c : GraphComp H hH)
    (A : CMatrix M M) (hA : A.IsHermitian) :
    (restrictToComp H hH c A).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simpa [restrictToComp, Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i.1) j.1

theorem restrictH_isHermitian (H : CMatrix M M) (hH : H.IsHermitian) (c : GraphComp H hH) :
    (restrictH H hH c).IsHermitian :=
  restrictToComp_isHermitian H hH c H hH

theorem restrictH_diag_zero (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (c : GraphComp H hH) (i : {i : M // compOf H hH i = c}) :
    restrictH H hH c i i = 0 :=
  hDiag i.1

/-- **Connectedness of Every Component Restriction (`IsConnectedGraph (restrictH H hH c)`):**
Directly satisfies the `IsConnectedGraph` hypothesis of `ClockedGraphs`, `GraphsExt`, and `FinalBridges`. -/
theorem restrictH_isConnectedGraph (H : CMatrix M M) (hH : H.IsHermitian) (c : GraphComp H hH) :
    IsConnectedGraph (restrictH H hH c) := by
  intro ⟨u, hu⟩ ⟨v, hv⟩
  have hReach : graphReach H u v := (compOf_eq_iff H hH u v).mp (hu.trans hv.symm)
  have hLift : ∀ {x y : M}, graphReach H x y →
      ∀ (hx : compOf H hH x = c) (hy : compOf H hH y = c),
      Relation.ReflTransGen (fun a b : {i : M // compOf H hH i = c} =>
        a ≠ b ∧ restrictH H hH c a b ≠ 0) ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hxy
    induction hxy with
    | refl =>
      intro hx hy
      exact Relation.ReflTransGen.refl
    | tail hxz hzy ih =>
      intro hx hy
      have hz : compOf H hH _ = c :=
        ((compOf_eq_iff H hH _ _).mpr hxz).symm.trans hx
      refine Relation.ReflTransGen.tail (ih hx hz) ?_
      refine ⟨fun hEq => hzy.1 (congrArg Subtype.val hEq), hzy.2⟩
  exact hLift hReach hu hv

/-- Any connected component of size `≥ 2` has a nonzero off-diagonal entry in `restrictH H hH c`. -/
theorem restrictH_exists_offdiag_ne_zero [Fintype M] (H : CMatrix M M) (hH : H.IsHermitian)
    (c : GraphComp H hH) (hCard : 2 ≤ Fintype.card {i : M // compOf H hH i = c}) :
    ∃ i j : {i : M // compOf H hH i = c}, i ≠ j ∧ restrictH H hH c i j ≠ 0 := by
  have hNontriv : Nontrivial {i : M // compOf H hH i = c} :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne {i : M // compOf H hH i = c}
  have hPath := restrictH_isConnectedGraph H hH c a b
  cases hPath with
  | refl => exact (hab rfl).elim
  | @tail mid _ _ hstep => exact ⟨mid, b, hstep.1, hstep.2⟩

/-- Exact trichotomy on the vertex count of any connected component: isolated (`1`), pair (`2`),
or connected `|J| ≥ 3`. -/
theorem comp_card_trichotomy [Fintype M] (H : CMatrix M M) (hH : H.IsHermitian) (c : GraphComp H hH) :
    Fintype.card {i : M // compOf H hH i = c} = 1 ∨
    Fintype.card {i : M // compOf H hH i = c} = 2 ∨
    3 ≤ Fintype.card {i : M // compOf H hH i = c} := by
  obtain ⟨i, hi⟩ := compSet_nonempty H hH c
  have hPos : 0 < Fintype.card {x : M // compOf H hH x = c} :=
    Fintype.card_pos_iff.mpr ⟨⟨i, (Finset.mem_filter.mp hi).2⟩⟩
  omega

/-- If `H` is nonzero off-diagonal Hermitian, at least one component has size `≥ 2`. -/
theorem exists_nonisolated_comp_of_H_ne_zero [Fintype M] (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0) :
    ∃ c : GraphComp H hH, 2 ≤ Fintype.card {i : M // compOf H hH i = c} := by
  have hPair : ∃ i j : M, i ≠ j ∧ H i j ≠ 0 := by
    by_contra h; push_neg at h
    apply hNe; ext i j
    by_cases hij : i = j
    · subst hij; exact hDiag i
    · exact h i j hij
  obtain ⟨i, j, hij, hHij⟩ := hPair
  refine ⟨compOf H hH i, ?_⟩
  have hjc : compOf H hH j = compOf H hH i :=
    ((compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, hHij⟩)).symm
  have hNontriv : Nontrivial {x : M // compOf H hH x = compOf H hH i} :=
    ⟨⟨⟨i, rfl⟩, ⟨j, hjc⟩, fun hEq => hij (congrArg Subtype.val hEq)⟩⟩
  have hGt := Fintype.one_lt_card_iff_nontrivial.mpr hNontriv
  omega

/-- **Global Component Dichotomy for Strict-B2 `H ≠ 0`:**
Either every component has size `≤ 2` (pure isolated vertices + disjoint 2-vertex pairs, routing
directly to `PairsD2` / `B2R3` / `B2R4`), OR there exists a connected component of size `≥ 3`. -/
theorem H_comp_global_dichotomy [Fintype M] (H : CMatrix M M) (hH : H.IsHermitian) :
    (∀ c : GraphComp H hH, Fintype.card {i : M // compOf H hH i = c} ≤ 2) ∨
    (∃ c : GraphComp H hH, 3 ≤ Fintype.card {i : M // compOf H hH i = c}) := by
  by_cases h : ∃ c : GraphComp H hH, 3 ≤ Fintype.card {i : M // compOf H hH i = c}
  · exact Or.inr h
  · left; intro c; push_neg at h; specialize h c; omega

/-- **Direct `QuantumContext B` Component-Pinching Wiring:**
For any Strict-B2 `H` from `quantum_shadow_dichotomy`, `compOf H hH` automatically satisfies
the block-diagonality hypothesis of `partialTraceRight_eq_sum_componentPinch`, reducing every
`W ∈ ctx.G` output marginal to the sum over `GraphComp H hH` component blocks! -/
theorem strictB2_componentPinch_eq {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) :
    partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ) =
      ∑ r : GraphComp H hH,
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) r ρM) * Wᴴ) :=
  partialTraceRight_eq_sum_componentPinch ctx H hKern (compOf H hH)
    (fun _ _ hne => H_eq_zero_across_comp H hH hne) W hW ρM

end StrictB2ConnectedComponents

/-! ### Section 2: Literal `ctx.hAnn` → Exact Membership in `InStrictB2L` / `InStrictB2LReal` -/

section LiteralAnnihilationToStrictB2L

/-- Complex Strict-B2 shadow space `L_ℂ(H) := D_M(ℂ) ⊕ ℂ H`. -/
def InStrictB2L {M : Type*} [DecidableEq M] (H A : CMatrix M M) : Prop :=
  ∃ (d : M → ℂ) (c : ℂ), A = Matrix.diagonal d + c • H

/-- Real Strict-B2 shadow space `L_ℝ(H) := D_M(ℝ) ⊕ ℝ H`. -/
def InStrictB2LReal {M : Type*} [DecidableEq M] (H A : CMatrix M M) : Prop :=
  ∃ (d : M → ℝ) (c : ℝ), A = Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • H

theorem inStrictB2L_zero {M : Type*} [DecidableEq M] (H : CMatrix M M) :
    InStrictB2L H 0 :=
  ⟨0, 0, by simp⟩

theorem inStrictB2L_add {M : Type*} [DecidableEq M] {H A B : CMatrix M M}
    (hA : InStrictB2L H A) (hB : InStrictB2L H B) : InStrictB2L H (A + B) := by
  rcases hA with ⟨d1, c1, rfl⟩
  rcases hB with ⟨d2, c2, rfl⟩
  refine ⟨d1 + d2, c1 + c2, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Pi.add_apply, smul_eq_mul]
  by_cases h : i = j <;> simp [h] <;> ring

theorem inStrictB2L_smul {M : Type*} [DecidableEq M] {H A : CMatrix M M} (z : ℂ)
    (hA : InStrictB2L H A) : InStrictB2L H (z • A) := by
  rcases hA with ⟨d, c, rfl⟩
  refine ⟨fun i => z * d i, z * c, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : i = j <;> simp [h] <;> ring

theorem inStrictB2L_conjTranspose {M : Type*} [DecidableEq M] {H A : CMatrix M M}
    (hH : H.IsHermitian) (hA : InStrictB2L H A) : InStrictB2L H Aᴴ := by
  rcases hA with ⟨d, c, rfl⟩
  refine ⟨fun i => star (d i), star c, ?_⟩
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq]
  congr 1
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h; simp [h, hji]

theorem inStrictB2L_restrictToComp {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (c : GraphComp H hH)
    {A : CMatrix M M} (hA : InStrictB2L H A) :
    InStrictB2L (restrictH H hH c) (restrictToComp H hH c A) := by
  rcases hA with ⟨d, α, rfl⟩
  refine ⟨fun i => d i.1, α, ?_⟩
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [restrictToComp, restrictH, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    smul_eq_mul, Subtype.mk.injEq]

theorem inStrictB2LReal_restrictToComp {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (c : GraphComp H hH)
    {A : CMatrix M M} (hA : InStrictB2LReal H A) :
    InStrictB2LReal (restrictH H hH c) (restrictToComp H hH c A) := by
  rcases hA with ⟨d, α, rfl⟩
  refine ⟨fun i => d i.1, α, ?_⟩
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [restrictToComp, restrictH, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    smul_eq_mul, Subtype.mk.injEq]

/-- Helper: `Tr(A * matUnit i j) = A j i`. -/
theorem trace_mul_matUnit {M : Type*} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (i j : M) :
    Matrix.trace (A * matUnit i j) = A j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · intro r _ hrj
    apply Finset.sum_eq_zero; intro k _; simp [hrj]
  · intro h; exact (h (Finset.mem_univ j)).elim

/-- **15-Line Elementary Algebraic Dual Extraction (`mem_L_complex_of_ann_kern`):**
For ANY off-diagonal nonzero `H : CMatrix M M` and ANY complex matrix `A : CMatrix M M`,
if `Tr(A * X) = 0` for every zero-diagonal `X` with `Tr(H * X) = 0`, then `InStrictB2L H A`! -/
theorem mem_L_complex_of_ann_kern {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (A : CMatrix M M)
    (hAnn : ∀ X : CMatrix M M, (∀ i, X i i = 0) → Matrix.trace (H * X) = 0 →
      Matrix.trace (A * X) = 0) :
    InStrictB2L H A := by
  have hPair : ∃ j0 i0 : M, i0 ≠ j0 ∧ H j0 i0 ≠ 0 := by
    by_contra h; push_neg at h
    apply hNe; ext j i
    by_cases hji : i = j
    · subst hji; exact hDiag i
    · exact h j i hji
  obtain ⟨j0, i0, hi0j0, hHj0i0⟩ := hPair
  refine ⟨fun i => A i i, A j0 i0 / H j0 i0, ?_⟩
  ext j i
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji; simp [hDiag j]
  · simp only [hji, ↓reduceIte, zero_add]
    let X : CMatrix M M := H j0 i0 • matUnit i j - H j i • matUnit i0 j0
    have hXdiag : ∀ k, X k k = 0 := by
      intro k
      simp only [X, Matrix.sub_apply, Matrix.smul_apply, matUnit, smul_eq_mul]
      have h1 : ¬ (k = i ∧ k = j) := fun ⟨hki, hkj⟩ => hji (hkj.symm.trans hki)
      have h2 : ¬ (k = i0 ∧ k = j0) := fun ⟨hki, hkj⟩ => hi0j0 (hki.symm.trans hkj)
      simp [h1, h2]
    have hTrH : Matrix.trace (H * X) = 0 := by
      simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        trace_mul_matUnit, smul_eq_mul]
      ring
    have hTrA := hAnn X hXdiag hTrH
    simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      trace_mul_matUnit, smul_eq_mul] at hTrA
    have hEq : H j0 i0 * A j i = H j i * A j0 i0 := sub_eq_zero.mp hTrA
    field_simp [hHj0i0]
    linear_combination hEq

/-- **Hermitian Realification (`mem_L_real_of_herm_ann_kern`):**
Any Hermitian matrix in `InStrictB2L H` (for Hermitian off-diagonal nonzero `H`) lies in
`InStrictB2LReal H` (both diagonal entries and `H`-coefficient are real)! -/
theorem mem_L_real_of_herm_ann_kern {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (A : CMatrix M M) (hA : A.IsHermitian) (hL : InStrictB2L H A) :
    InStrictB2LReal H A := by
  rcases hL with ⟨d, c, hEq⟩
  have hdReal : ∀ i, (d i).im = 0 := by
    intro i
    have h1 : star (A i i) = A i i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) i
    have hAii : A i i = d i := by
      have := congrFun (congrFun hEq i) i
      simpa [hDiag i] using this
    rw [hAii] at h1
    have him := congrArg Complex.im h1
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hPair : ∃ i0 j0 : M, i0 ≠ j0 ∧ H i0 j0 ≠ 0 := by
    by_contra h; push_neg at h
    apply hNe; ext i j
    by_cases hij : i = j
    · subst hij; exact hDiag i
    · exact h i j hij
  obtain ⟨i0, j0, hij0, hHi0j0⟩ := hPair
  have hcReal : c.im = 0 := by
    have hA1 : A i0 j0 = c * H i0 j0 := by
      have := congrFun (congrFun hEq i0) j0; simpa [hij0] using this
    have hA2 : A j0 i0 = c * H j0 i0 := by
      have := congrFun (congrFun hEq j0) i0; simpa [Ne.symm hij0] using this
    have hAsym : star (A j0 i0) = A i0 j0 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i0) j0
    have hHsym : star (H j0 i0) = H i0 j0 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i0) j0
    rw [hA1, hA2, star_mul', hHsym] at hAsym
    have hsc : star c = c := mul_right_cancel₀ hHi0j0 (by linear_combination hAsym)
    have him := congrArg Complex.im hsc
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  refine ⟨fun i => (d i).re, c.re, ?_⟩
  rw [hEq]
  have hdC : ∀ i, ((d i).re : ℂ) = d i := fun i => Complex.ext (by simp) (by simp [hdReal i])
  have hcC : (c.re : ℂ) = c := Complex.ext (by simp) (by simp [hcReal])
  simp_rw [hdC, hcC]

/-- **Literal `ctx.hAnn` → Population Effects Lie in `InStrictB2LReal H`:**
For EVERY `W ∈ ctx.G` and EVERY mediator outcome `k : Qubit × B`, `compressedEffect ctx.ω.matrix W k`
lies in `InStrictB2LReal H`! -/
theorem compressedEffect_in_L_real {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (k : Qubit × B) :
    InStrictB2LReal H (compressedEffect ctx.ω.matrix W k) := by
  have hL := mem_L_complex_of_ann_kern H hDiag hNe (compressedEffect ctx.ω.matrix W k)
    (fun X hXd hTrH => (ctx.hAnn W hW X ((hKern X).mpr ⟨hXd, hTrH⟩)).2 k)
  exact mem_L_real_of_herm_ann_kern H hH hDiag hNe _
    (compressedEffect_isHermitian _ ctx.ω.positive.isHermitian W k) hL

/-- Mediator block `(a', a)` of a local `Qubit × M` operator `g`. -/
def gBlk {M : Type*} (g : CMatrix (Qubit × M) (Qubit × M)) (a' a : Qubit) : CMatrix M M :=
  fun m' m => g (a', m') (a, m)

theorem localLiftA_apply {M : Type*} [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (a' b' a b : Qubit) (m' m : M) :
    localLiftA g ((a', b'), m') ((a, b), m) = if b' = b then g (a', m') (a, m) else 0 := by
  simp [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem localLiftB_apply {M : Type*} [DecidableEq M]
    (h : CMatrix (Qubit × M) (Qubit × M)) (a' b' a b : Qubit) (m' m : M) :
    localLiftB h ((a', b'), m') ((a, b), m) = if a' = a then h (b', m') (b, m) else 0 := by
  simp [localLiftB, bgLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem localLiftA_conjTranspose {M : Type*} [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) :
    (localLiftA g)ᴴ = localLiftA gᴴ := by
  ext ⟨⟨a', b'⟩, m'⟩ ⟨⟨a, b⟩, m⟩
  simp only [Matrix.conjTranspose_apply, localLiftA_apply]
  by_cases hb : b' = b
  · subst hb; simp
  · simp [hb, Ne.symm hb]

theorem localLiftA_mul {M : Type*} [Fintype M] [DecidableEq M]
    (g₁ g₂ : CMatrix (Qubit × M) (Qubit × M)) :
    localLiftA g₁ * localLiftA g₂ = localLiftA (g₁ * g₂) := by
  ext ⟨⟨a', b'⟩, m'⟩ ⟨⟨a, b⟩, m⟩
  simp only [Matrix.mul_apply, localLiftA_apply, Fintype.sum_prod_type]
  by_cases hb : b' = b
  · subst hb
    simp only [↓reduceIte]
    have hEq : ∑ x : Qubit, ∑ y : Qubit, ∑ z : M,
        (if b' = y then g₁ (a', m') (x, z) else 0) * (if y = b' then g₂ (x, z) (a, m) else 0) =
        ∑ x : Qubit, ∑ z : M, g₁ (a', m') (x, z) * g₂ (x, z) (a, m) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single b']
      · simp
      · intro y _ hyb; simp [Ne.symm hyb]
      · intro h; exact (h (Finset.mem_univ b')).elim
    exact hEq
  · simp only [hb, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : b' = y
    · subst h1; simp [hb]
    · simp [h1]

theorem localLiftB_conjTranspose {M : Type*} [DecidableEq M]
    (h : CMatrix (Qubit × M) (Qubit × M)) :
    (localLiftB h)ᴴ = localLiftB hᴴ := by
  ext ⟨⟨a', b'⟩, m'⟩ ⟨⟨a, b⟩, m⟩
  simp only [Matrix.conjTranspose_apply, localLiftB_apply]
  by_cases ha : a' = a
  · subst ha; simp
  · simp [ha, Ne.symm ha]

theorem localLiftB_mul {M : Type*} [Fintype M] [DecidableEq M]
    (h₁ h₂ : CMatrix (Qubit × M) (Qubit × M)) :
    localLiftB h₁ * localLiftB h₂ = localLiftB (h₁ * h₂) := by
  ext ⟨⟨a', b'⟩, m'⟩ ⟨⟨a, b⟩, m⟩
  simp only [Matrix.mul_apply, localLiftB_apply, Fintype.sum_prod_type]
  by_cases ha : a' = a
  · subst ha
    simp only [↓reduceIte]
    refine Finset.sum_eq_single a' ?_ (fun h => (h (Finset.mem_univ a')).elim) |>.trans ?_
    · intro x _ hxa; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z _
      simp [Ne.symm hxa]
    · simp
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : a' = x
    · subst h1; simp [ha]
    · simp [h1]

theorem localLiftA_unitary_left {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M))
    (hU : (localLiftA g)ᴴ * localLiftA g = 1) :
    gᴴ * g = 1 := by
  rw [localLiftA_conjTranspose, localLiftA_mul] at hU
  ext ⟨a', m'⟩ ⟨a, m⟩
  have h := congrFun (congrFun hU ((a', 0), m')) ((a, 0), m)
  simpa [localLiftA_apply, Matrix.one_apply] using h

theorem localLiftA_unitary_right {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M))
    (hU : localLiftA g * (localLiftA g)ᴴ = 1) :
    g * gᴴ = 1 := by
  rw [localLiftA_conjTranspose, localLiftA_mul] at hU
  ext ⟨a', m'⟩ ⟨a, m⟩
  have h := congrFun (congrFun hU ((a', 0), m')) ((a, 0), m)
  simpa [localLiftA_apply, Matrix.one_apply] using h

theorem gBlk_col_gram_sum {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hUl : gᴴ * g = 1) (a1 a2 : Qubit) :
    ∑ a' : Qubit, (gBlk g a' a1)ᴴ * gBlk g a' a2 =
      if a1 = a2 then (1 : CMatrix M M) else 0 := by
  ext m1 m2
  have h := congrFun (congrFun hUl (a1, m1)) (a2, m2)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, gBlk]
  rw [h]
  by_cases ha : a1 = a2 <;> simp [ha, Matrix.one_apply]

/-- Exact entry formula for `partialTraceRight (localLiftA g * (ω ⊗ₖ X) * (localLiftA g)ᴴ)`:
equals `Tr(M_ω(g; a1', a2', b1', b2') * X)`! -/
theorem partialTraceRight_localLiftA_entry {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (g : CMatrix (Qubit × M) (Qubit × M)) (X : CMatrix M M)
    (a1' b1' a2' b2' : Qubit) :
    partialTraceRight (localLiftA g * (ω ⊗ₖ X) * (localLiftA g)ᴴ) (a1', b1') (a2', b2') =
      Matrix.trace
        ((∑ a1 : Qubit, ∑ a2 : Qubit,
          ω (a1, b1') (a2, b2') • ((gBlk g a2' a2)ᴴ * gBlk g a1' a1)) * X) := by
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, localLiftA_apply, Fintype.sum_prod_type]
  -- Simplify the `b`-sums on both left and right via `b1' = b1` and `b2' = b2`:
  have hLHS :
      (∑ m' : M, ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ m2 : M,
        (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ m1 : M,
          (if b1' = b1 then g (a1', m') (a1, m1) else 0) * (ω (a1, b1) (a2, b2) * X m1 m2)) *
        star (if b2' = b2 then g (a2', m') (a2, m2) else 0)) =
      ∑ m' : M, ∑ a2 : Qubit, ∑ m2 : M, ∑ a1 : Qubit, ∑ m1 : M,
        ω (a1, b1') (a2, b2') * star (g (a2', m') (a2, m2)) * g (a1', m') (a1, m1) * X m1 m2 := by
    refine Finset.sum_congr rfl fun m' _ => ?_
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_eq_single b2']
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun m2 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_eq_single b1']
      · simp only [↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m1 _ => by ring
      · intro b1 _ hb1; simp [Ne.symm hb1]
      · intro h; exact (h (Finset.mem_univ b1')).elim
    · intro b2 _ hb2; apply Finset.sum_eq_zero; intro m2 _; simp [Ne.symm hb2]
    · intro h; exact (h (Finset.mem_univ b2')).elim
  rw [hLHS]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, gBlk]
  -- Expand RHS into a 5-fold sum over `(m2, m1, a1, a2, m')` and reorder sums cleanly:
  have hRHS :
      (∑ m2 : M, ∑ m1 : M,
        (∑ a1 : Qubit, ∑ a2 : Qubit,
          ω (a1, b1') (a2, b2') * ∑ m' : M, star (g (a2', m') (a2, m2)) * g (a1', m') (a1, m1)) * X m1 m2) =
      ∑ m' : M, ∑ a2 : Qubit, ∑ m2 : M, ∑ a1 : Qubit, ∑ m1 : M,
        ω (a1, b1') (a2, b2') * star (g (a2', m') (a2, m2)) * g (a1', m') (a1, m1) * X m1 m2 := by
    calc (∑ m2 : M, ∑ m1 : M,
          (∑ a1 : Qubit, ∑ a2 : Qubit,
            ω (a1, b1') (a2, b2') * ∑ m' : M, star (g (a2', m') (a2, m2)) * g (a1', m') (a1, m1)) * X m1 m2)
        = ∑ m2 : M, ∑ m1 : M, ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ m' : M,
            ω (a1, b1') (a2, b2') * star (g (a2', m') (a2, m2)) * g (a1', m') (a1, m1) * X m1 m2 := by
          refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun m1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m' _ => by ring
      _ = ∑ m' : M, ∑ a2 : Qubit, ∑ m2 : M, ∑ a1 : Qubit, ∑ m1 : M,
            ω (a1, b1') (a2, b2') * star (g (a2', m') (a2, m2)) * g (a1', m') (a1, m1) * X m1 m2 := by
          -- Move `m'` outward, then `a2` outward:
          conv_lhs =>
            arg 2; ext m2; arg 2; ext m1; arg 2; ext a1
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext m2; arg 2; ext m1
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext m2
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m' _ => ?_
          conv_lhs =>
            arg 2; ext m2; arg 2; ext m1
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext m2
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          refine Finset.sum_congr rfl fun m2 _ => ?_
          rw [Finset.sum_comm]
  rw [hRHS]

/-- **Literal `ctx.hAnn` → Matter-Weighted Gram Operators Lie in `InStrictB2L H`:**
For EVERY local `A`-gate `g` with `localLiftA g ∈ ctx.G` and EVERY `(a1', a2', b1', b2')`,
the `ω`-weighted Gram operator `∑_{a1, a2} ω_{(a1, b1'), (a2, b2')} g_{a2', a2}ᴴ g_{a1', a1}`
lies in `InStrictB2L H`! -/
theorem localA_matter_weighted_gram_in_L {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (a1' a2' b1' b2' : Qubit) :
    InStrictB2L H
      (∑ a1 : Qubit, ∑ a2 : Qubit,
        ctx.ω.matrix (a1, b1') (a2, b2') • ((gBlk g a2' a2)ᴴ * gBlk g a1' a1)) := by
  apply mem_L_complex_of_ann_kern H hDiag hNe
  intro X hXd hTrH
  have hAnn := (ctx.hAnn (localLiftA g) hg X ((hKern X).mpr ⟨hXd, hTrH⟩)).1
  have hEnt := congrFun (congrFun hAnn (a1', b1')) (a2', b2')
  rw [partialTraceRight_localLiftA_entry] at hEnt
  simpa using hEnt

/-- Adjoint companion (`gᴴ`) extracted directly via `ctx.hG_adj`. -/
theorem localA_adj_matter_weighted_gram_in_L {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (a1' a2' b1' b2' : Qubit) :
    InStrictB2L H
      (∑ a1 : Qubit, ∑ a2 : Qubit,
        ctx.ω.matrix (a1, b1') (a2, b2') • ((gBlk gᴴ a2' a2)ᴴ * gBlk gᴴ a1' a1)) := by
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  exact localA_matter_weighted_gram_in_L ctx H hDiag hNe hKern gᴴ hgAdj a1' a2' b1' b2'

/-- Reduced `A`-qubit marginal `ω_A(a1, a2) = ∑_b ω((a1, b), (a2, b))`. -/
def matterMarginalA (ω : CMatrix Path Path) : CMatrix Qubit Qubit :=
  fun a1 a2 => ∑ b : Qubit, ω (a1, b) (a2, b)

/-- **Exact Reduced `A`-Marginal Identity for `compressedEffect ω (localLiftA g) k`:**
Population effects of ANY local `A`-gate depend on `ω` ONLY through its 2×2 reduced `A`-marginal
`matterMarginalA ω`! -/
theorem compressedEffect_localLiftA_eq {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (g : CMatrix (Qubit × M) (Qubit × M)) (k : M) :
    compressedEffect ω (localLiftA g) k =
      ∑ a1 : Qubit, ∑ a2 : Qubit,
        matterMarginalA ω a1 a2 •
          ∑ a' : Qubit, ketBra (fun m => star (gBlk g a' a2 k m)) (fun m => star (gBlk g a' a1 k m)) := by
  ext m1 m2
  simp only [compressedEffect, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply,
    localLiftA_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, star_star, gBlk,
    matterMarginalA, smul_eq_mul, Fintype.sum_prod_type]
  -- Evaluate LHS cleanly by collapsing the `Matrix.single k k 1` and `Matrix.one_apply` deltas:
  have hStep1 : ∀ b1 a2 b2 : Qubit, ∀ a1 : Qubit,
      (∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : M,
        (∑ a3 : Qubit, ∑ b3 : Qubit, ∑ m3 : M,
          star (if b3 = b2 then g (a3, m3) (a2, m1) else 0) *
            ((if (a3, b3) = (a', b') then (1 : ℂ) else 0) *
              (if k = m3 ∧ k = m' then (1 : ℂ) else 0))) *
        (if b' = b1 then g (a', m') (a1, m2) else 0)) =
      if b1 = b2 then ∑ a' : Qubit, star (g (a', k) (a2, m1)) * g (a', k) (a1, m2) else 0 := by
    intro b1 a2 b2 a1
    have hInner : ∀ a' b' : Qubit, ∀ m' : M,
        (∑ a3 : Qubit, ∑ b3 : Qubit, ∑ m3 : M,
          star (if b3 = b2 then g (a3, m3) (a2, m1) else 0) *
            ((if (a3, b3) = (a', b') then (1 : ℂ) else 0) *
              (if k = m3 ∧ k = m' then (1 : ℂ) else 0))) =
        if k = m' then (if b' = b2 then star (g (a', k) (a2, m1)) else 0) else 0 := by
      intro a' b' m'
      by_cases hmk : k = m'
      · subst hmk
        rw [Finset.sum_eq_single a']
        · rw [Finset.sum_eq_single b']
          · rw [Finset.sum_eq_single k]
            · by_cases hb : b' = b2 <;> simp [hb]
            · intro m3 _ hm3; simp [Ne.symm hm3]
            · intro h; exact (h (Finset.mem_univ k)).elim
          · intro b3 _ hb3; apply Finset.sum_eq_zero; intro m3 _; simp [hb3]
          · intro h; exact (h (Finset.mem_univ b')).elim
        · intro a3 _ ha3; apply Finset.sum_eq_zero; intro b3 _; apply Finset.sum_eq_zero; intro m3 _
          simp [ha3]
        · intro h; exact (h (Finset.mem_univ a')).elim
      · simp only [hmk, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    simp_rw [hInner]
    have hStep2 : ∀ a' : Qubit,
        (∑ b' : Qubit, ∑ m' : M,
          (if k = m' then if b' = b2 then star (g (a', k) (a2, m1)) else 0 else 0) *
            if b' = b1 then g (a', m') (a1, m2) else 0) =
        if b1 = b2 then star (g (a', k) (a2, m1)) * g (a', k) (a1, m2) else 0 := by
      intro a'
      rw [Finset.sum_eq_single b1]
      · rw [Finset.sum_eq_single k]
        · by_cases hb : b1 = b2 <;> simp [hb]
        · intro m' _ hm'; simp [Ne.symm hm']
        · intro h; exact (h (Finset.mem_univ k)).elim
      · intro b' _ hb'; apply Finset.sum_eq_zero; intro m' _; simp [hb']
      · intro h; exact (h (Finset.mem_univ b1)).elim
    simp_rw [hStep2]
    by_cases hb : b1 = b2 <;> simp [hb]
  simp_rw [hStep1]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.sum_eq_single b1]
  · simp
  · intro b2 _ hb2; simp [Ne.symm hb2]
  · intro h; exact (h (Finset.mem_univ b1)).elim

/-- **Pure-`A` Input Specialization (`localA_pure_gram_and_pop_in_L`):**
When `ω = |ψ⟩⟨ψ| ⊗ τ` (`‖ψ‖² = 1`, `Tr(τ) = 1`), setting `A_{a'} := ∑_a ψ a • gBlk g a' a`,
we extract directly from `ctx.hAnn`:
1. `A₀ᴴ * A₀ + A₁ᴴ * A₁ = 1`,
2. `∀ a1' a2', InStrictB2L H (A_{a2'}ᴴ * A_{a1'})`,
3. `∀ k, compressedEffect ctx.ω.matrix (localLiftA g) k = ketBra (star (A₀ k ·)) (star (A₀ k ·)) + ketBra (star (A₁ k ·)) (star (A₁ k ·))`
   and this lies in `InStrictB2LReal H`! -/
theorem localA_pure_gram_and_pop_in_L {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (ψ : Qubit → ℂ) (hψ : ∑ a : Qubit, star (ψ a) * ψ a = 1)
    (τ : CMatrix Qubit Qubit) (hτTr : Matrix.trace τ = 1)
    (hω : ∀ a1 b1 a2 b2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) = ψ a1 * star (ψ a2) * τ b1 b2)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    let A : Qubit → CMatrix (Qubit × B) (Qubit × B) :=
      fun a' => ∑ a : Qubit, ψ a • gBlk g a' a
    (A 0)ᴴ * A 0 + (A 1)ᴴ * A 1 = 1 ∧
    (∀ a1' a2' : Qubit, InStrictB2L H ((A a2')ᴴ * A a1')) ∧
    (∀ k : Qubit × B,
      compressedEffect ctx.ω.matrix (localLiftA g) k =
        ketBra (fun m => star (A 0 k m)) (fun m => star (A 0 k m)) +
        ketBra (fun m => star (A 1 k m)) (fun m => star (A 1 k m))) ∧
    (∀ k : Qubit × B, InStrictB2LReal H (compressedEffect ctx.ω.matrix (localLiftA g) k)) := by
  intro A
  have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  -- (1) `A 0ᴴ * A 0 + A 1ᴴ * A 1 = 1`
  have hSum1 : (A 0)ᴴ * A 0 + (A 1)ᴴ * A 1 = 1 := by
    have hExpand : ∀ a' : Qubit, (A a')ᴴ * A a' =
        ∑ a1 : Qubit, ∑ a2 : Qubit, (star (ψ a1) * ψ a2) • ((gBlk g a' a1)ᴴ * gBlk g a' a2) := by
      intro a'
      simp only [A, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
        Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a2 _ => by rw [smul_smul]; congr 1; ring
    calc (A 0)ᴴ * A 0 + (A 1)ᴴ * A 1
        = ∑ a' : Qubit, (A a')ᴴ * A a' := by rw [Fin.sum_univ_two]
      _ = ∑ a' : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit,
            (star (ψ a1) * ψ a2) • ((gBlk g a' a1)ᴴ * gBlk g a' a2) := by
          simp_rw [hExpand]
      _ = ∑ a1 : Qubit, ∑ a2 : Qubit,
            (star (ψ a1) * ψ a2) • ∑ a' : Qubit, (gBlk g a' a1)ᴴ * gBlk g a' a2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.smul_sum]
      _ = ∑ a1 : Qubit, (star (ψ a1) * ψ a1) • (1 : CMatrix (Qubit × B) (Qubit × B)) := by
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.sum_eq_single a1]
          · rw [gBlk_col_gram_sum g hgl a1 a1]; simp
          · intro a2 _ ha2; rw [gBlk_col_gram_sum g hgl a1 a2]; simp [Ne.symm ha2]
          · intro h; exact (h (Finset.mem_univ a1)).elim
      _ = (∑ a1 : Qubit, star (ψ a1) * ψ a1) • (1 : CMatrix (Qubit × B) (Qubit × B)) := by
          rw [← Finset.sum_smul]
      _ = 1 := by rw [hψ, one_smul]
  -- (2) `∀ a1' a2', InStrictB2L H ((A a2')ᴴ * A a1')` using `∃ b, τ b b ≠ 0` from `Tr(τ) = 1`:
  have hτ_ne : ∃ b : Qubit, τ b b ≠ 0 := by
    by_contra h; push_neg at h
    have h0 : Matrix.trace τ = 0 := Finset.sum_eq_zero fun b _ => h b
    rw [hτTr] at h0; exact one_ne_zero h0
  obtain ⟨b0, hb0⟩ := hτ_ne
  have hGramL : ∀ a1' a2' : Qubit, InStrictB2L H ((A a2')ᴴ * A a1') := by
    intro a1' a2'
    have hW := localA_matter_weighted_gram_in_L ctx H hDiag hNe hKern g hg a1' a2' b0 b0
    have hEq : (∑ a1 : Qubit, ∑ a2 : Qubit,
          ctx.ω.matrix (a1, b0) (a2, b0) • ((gBlk g a2' a2)ᴴ * gBlk g a1' a1)) =
        τ b0 b0 • ((A a2')ᴴ * A a1') := by
      simp only [A, hω, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
        Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      refine Finset.sum_congr rfl fun a2 _ => by rw [smul_smul, smul_smul]; congr 1; ring
    rw [hEq] at hW
    have hScaled := inStrictB2L_smul (τ b0 b0)⁻¹ hW
    rwa [smul_smul, inv_mul_cancel₀ hb0, one_smul] at hScaled
  -- (3) Exact population identity:
  have hPopEq : ∀ k : Qubit × B,
      compressedEffect ctx.ω.matrix (localLiftA g) k =
        ketBra (fun m => star (A 0 k m)) (fun m => star (A 0 k m)) +
        ketBra (fun m => star (A 1 k m)) (fun m => star (A 1 k m)) := by
    intro k
    rw [compressedEffect_localLiftA_eq]
    have hMarg : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 = ψ a1 * star (ψ a2) := by
      intro a1 a2
      simp only [matterMarginalA, hω, ← Finset.mul_sum]
      have hTr : ∑ b : Qubit, τ b b = 1 := by simpa [Matrix.trace, Matrix.diag_apply] using hτTr
      rw [hTr, mul_one]
    ext m1 m2
    simp only [hMarg, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, ketBra,
      Matrix.vecMulVec_apply, Pi.star_apply, star_star, smul_eq_mul, A, gBlk,
      Fin.sum_univ_two, star_add, star_mul']
    ring
  exact ⟨hSum1, hGramL, hPopEq, fun k => compressedEffect_in_L_real ctx H hH hDiag hNe hKern _ hg k⟩

/-- **Mixed Diagonal-`A` Input Specialization (`localA_mixed_diagA_pop_in_L_real`):**
When `matterMarginalA ctx.ω.matrix = Matrix.diagonal ![p0, p1]`, EVERY compressed population
`compressedEffect ctx.ω.matrix (localLiftA g) k` splits cleanly into the convex combination
of the two pure-`A` slices `a = 0` and `a = 1`, lying in `InStrictB2LReal H`! -/
theorem localA_mixed_diagA_pop_in_L_real {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (p0 p1 : ℝ)
    (hMarg : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (k : Qubit × B) :
    compressedEffect ctx.ω.matrix (localLiftA g) k =
      (p0 : ℂ) •
        (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
         ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
      (p1 : ℂ) •
        (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
         ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) ∧
    InStrictB2LReal H (compressedEffect ctx.ω.matrix (localLiftA g) k) := by
  refine ⟨?_, compressedEffect_in_L_real ctx H hH hDiag hNe hKern _ hg k⟩
  rw [compressedEffect_localLiftA_eq]
  simp only [Fin.sum_univ_two, hMarg]
  simp only [↓reduceIte, zero_ne_one, one_ne_zero, zero_smul, add_zero, zero_add]

end LiteralAnnihilationToStrictB2L

/-! ### Section 3: Boundary-Free Square Unitary-Schur & End-to-End Component Kills from `QuantumContext B` -/

section UnitarySchurSquareAndComponentKills

/-- **Boundary-Free Unitary-Schur Commutation (`[0, 1]` Closed Interval):**
Generalizes `unitary_schur_diag_commute` to ALL `m : M → ℝ` with `0 ≤ m i ≤ 1` (including
boundary eigenvalues `0` and `1`!). If `U` is unitary and `C i j = √(m i) U i j √(1 - m j)` is
normal (`C * Cᴴ = Cᴴ * C`), then `∀ i j, m i ≠ m j → U i j = 0`! -/
theorem unitary_schur_diag_commute_closed01 {M : Type*} [Fintype M] [DecidableEq M]
    (m : M → ℝ) (hm : ∀ i, 0 ≤ m i ∧ m i ≤ 1)
    (U : CMatrix M M) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hNorm :
      let C : CMatrix M M := fun i j =>
        ((Real.sqrt (m i) : ℝ) : ℂ) * U i j * ((Real.sqrt (1 - m j) : ℝ) : ℂ)
      C * Cᴴ = Cᴴ * C) :
    ∀ i j : M, m i ≠ m j → U i j = 0 := by
  have hDiagEq : ∀ a : M,
      ∑ b : M, m a * (1 - m b) * ‖U a b‖ ^ 2 =
      ∑ b : M, (1 - m a) * m b * ‖U b a‖ ^ 2 := by
    intro a
    have h1 := congrArg Complex.re (congrFun (congrFun hNorm a) a)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] at h1
    have hL : ∀ b : M,
        (((Real.sqrt (m a) : ℝ) : ℂ) * U a b * ((Real.sqrt (1 - m b) : ℝ) : ℂ) *
          star (((Real.sqrt (m a) : ℝ) : ℂ) * U a b * ((Real.sqrt (1 - m b) : ℝ) : ℂ))).re =
        m a * (1 - m b) * ‖U a b‖ ^ 2 := by
      intro b
      have hma : 0 ≤ m a := (hm a).1
      have hmb : 0 ≤ 1 - m b := by linarith [(hm b).2]
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      have hEq : ((Real.sqrt (m a) : ℂ) * U a b * (Real.sqrt (1 - m b) : ℂ)) *
          ((Real.sqrt (1 - m b) : ℂ) * ((starRingEnd ℂ) (U a b) * (Real.sqrt (m a) : ℂ))) =
          ((Real.sqrt (m a) * Real.sqrt (m a) : ℝ) : ℂ) *
          ((Real.sqrt (1 - m b) * Real.sqrt (1 - m b) : ℝ) : ℂ) *
          (U a b * (starRingEnd ℂ) (U a b)) := by push_cast; ring
      rw [hEq, Real.mul_self_sqrt hma, Real.mul_self_sqrt hmb, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      norm_cast
    have hR : ∀ b : M,
        (star (((Real.sqrt (m b) : ℝ) : ℂ) * U b a * ((Real.sqrt (1 - m a) : ℝ) : ℂ)) *
          (((Real.sqrt (m b) : ℝ) : ℂ) * U b a * ((Real.sqrt (1 - m a) : ℝ) : ℂ))).re =
        (1 - m a) * m b * ‖U b a‖ ^ 2 := by
      intro b
      have hmb : 0 ≤ m b := (hm b).1
      have hma : 0 ≤ 1 - m a := by linarith [(hm a).2]
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      have hEq : ((Real.sqrt (1 - m a) : ℂ) * ((starRingEnd ℂ) (U b a) * (Real.sqrt (m b) : ℂ))) *
          ((Real.sqrt (m b) : ℂ) * U b a * (Real.sqrt (1 - m a) : ℂ)) =
          ((Real.sqrt (1 - m a) * Real.sqrt (1 - m a) : ℝ) : ℂ) *
          ((Real.sqrt (m b) * Real.sqrt (m b) : ℝ) : ℂ) *
          (U b a * (starRingEnd ℂ) (U b a)) := by push_cast; ring
      rw [hEq, Real.mul_self_sqrt hma, Real.mul_self_sqrt hmb, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      norm_cast
    rw [Finset.sum_congr rfl fun b _ => hL b, Finset.sum_congr rfl fun b _ => hR b] at h1
    exact h1
  -- Case 1: `m a0 = 0 < m b0`
  have hZeroCase : ∀ a0 b0 : M, m a0 = 0 → 0 < m b0 → U a0 b0 = 0 ∧ U b0 a0 = 0 := by
    let S0 : Finset M := Finset.univ.filter (fun x => m x = 0)
    have hColZero : ∀ x ∈ S0, ∀ y ∈ S0ᶜ, U y x = 0 := by
      intro x hx y hy
      have hmx : m x = 0 := (Finset.mem_filter.mp hx).2
      have hmy_ne : m y ≠ 0 := by
        simpa [S0] using hy
      have hmy_pos : 0 < m y := lt_of_le_of_ne (hm y).1 (Ne.symm hmy_ne)
      have hEq := hDiagEq x
      simp only [hmx, zero_mul, sub_zero, one_mul, Finset.sum_const_zero] at hEq
      have hTerm := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        mul_nonneg (hm b).1 (sq_nonneg _))).mp hEq.symm y (Finset.mem_univ y)
      have hNorm0 : ‖U y x‖ ^ 2 = 0 := (mul_eq_zero.mp hTerm).resolve_left hmy_pos.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hNorm0)
    have hCross := unitary_cross_boundary_normSq_eq U hUl hUr S0
    have hR0 : ∑ a ∈ S0, ∑ b ∈ S0ᶜ, ‖U b a‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by rw [hColZero a ha b hb]; simp
    rw [hR0] at hCross
    intro a0 b0 ha0 hb0
    have ha0S : a0 ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ a0, ha0⟩
    have hb0Sc : b0 ∈ S0ᶜ := by simp [S0, hb0.ne']
    have hRow0 : ‖U a0 b0‖ ^ 2 = 0 := by
      have hOut := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _)).mp hCross a0 ha0S
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp hOut b0 hb0Sc
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hRow0), hColZero a0 ha0S b0 hb0Sc⟩
  -- Case 2: `0 < m a0 < m b0 ≤ 1`
  have hPosCase : ∀ a0 b0 : M, 0 < m a0 → m a0 < m b0 → U a0 b0 = 0 ∧ U b0 a0 = 0 := by
    intro a0 b0 ha0_pos hlt
    let c : ℝ := m a0
    let S : Finset M := Finset.univ.filter (fun x => m x ≤ c)
    have ha0S : a0 ∈ S := by simp [S, c]
    have hb0Sc : b0 ∈ Sᶜ := by simp [S, c]; linarith
    have hc0 : 0 < c := ha0_pos
    have hc1 : c < 1 := lt_of_lt_of_le hlt (hm b0).2
    have hSumS : ∑ a ∈ S, ∑ b : M, m a * (1 - m b) * ‖U a b‖ ^ 2 =
        ∑ a ∈ S, ∑ b : M, (1 - m a) * m b * ‖U b a‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ => hDiagEq a
    have hSpL : ∑ a ∈ S, ∑ b : M, m a * (1 - m b) * ‖U a b‖ ^ 2 =
        (∑ a ∈ S, ∑ b ∈ S, m a * (1 - m b) * ‖U a b‖ ^ 2) +
        ∑ a ∈ S, ∑ b ∈ Sᶜ, m a * (1 - m b) * ‖U a b‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => (Finset.sum_add_sum_compl S _).symm
    have hSpR : ∑ a ∈ S, ∑ b : M, (1 - m a) * m b * ‖U b a‖ ^ 2 =
        (∑ a ∈ S, ∑ b ∈ S, (1 - m a) * m b * ‖U b a‖ ^ 2) +
        ∑ a ∈ S, ∑ b ∈ Sᶜ, (1 - m a) * m b * ‖U b a‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => (Finset.sum_add_sum_compl S _).symm
    have hDiagCancel : ∑ a ∈ S, ∑ b ∈ S, m a * (1 - m b) * ‖U a b‖ ^ 2 =
        ∑ a ∈ S, ∑ b ∈ S, (1 - m a) * m b * ‖U b a‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hBdyEq : ∑ a ∈ S, ∑ b ∈ Sᶜ, m a * (1 - m b) * ‖U a b‖ ^ 2 =
        ∑ a ∈ S, ∑ b ∈ Sᶜ, (1 - m a) * m b * ‖U b a‖ ^ 2 := by
      linarith [hSumS, hSpL, hSpR, hDiagCancel]
    have hCross := unitary_cross_boundary_normSq_eq U hUl hUr S
    have hZeroSum : ∑ a ∈ S, ∑ b ∈ Sᶜ,
        (((1 - m a) * m b - c * (1 - c)) * ‖U b a‖ ^ 2 +
         (c * (1 - c) - m a * (1 - m b)) * ‖U a b‖ ^ 2) = 0 := by
      have hExpand :
          ∑ a ∈ S, ∑ b ∈ Sᶜ,
            (((1 - m a) * m b - c * (1 - c)) * ‖U b a‖ ^ 2 +
             (c * (1 - c) - m a * (1 - m b)) * ‖U a b‖ ^ 2) =
          (∑ a ∈ S, ∑ b ∈ Sᶜ, (1 - m a) * m b * ‖U b a‖ ^ 2) -
          c * (1 - c) * (∑ a ∈ S, ∑ b ∈ Sᶜ, ‖U b a‖ ^ 2) +
          c * (1 - c) * (∑ a ∈ S, ∑ b ∈ Sᶜ, ‖U a b‖ ^ 2) -
          (∑ a ∈ S, ∑ b ∈ Sᶜ, m a * (1 - m b) * ‖U a b‖ ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hExpand, hBdyEq, hCross]; ring
    have hNonneg : ∀ a ∈ S, ∀ b ∈ Sᶜ,
        0 ≤ ((1 - m a) * m b - c * (1 - c)) * ‖U b a‖ ^ 2 +
            (c * (1 - c) - m a * (1 - m b)) * ‖U a b‖ ^ 2 := by
      intro a ha b hb
      have hma : m a ≤ c := (Finset.mem_filter.mp ha).2
      have hmb : c < m b := by
        have hnot : ¬ (m b ≤ c) := by
          simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact hb
        linarith
      have hc1_nn : 0 ≤ (1 - m a) * m b - c * (1 - c) := by
        have hId : (1 - m a) * m b - c * (1 - c) = (1 - m a) * (m b - c) + c * (c - m a) := by ring
        rw [hId]; nlinarith [(hm a).2]
      have hc2_nn : 0 ≤ c * (1 - c) - m a * (1 - m b) := by
        have hId : c * (1 - c) - m a * (1 - m b) = (c - m a) * (1 - c) + m a * (m b - c) := by ring
        rw [hId]; nlinarith [(hm a).1]
      positivity
    have hTerm0 : ((1 - m a0) * m b0 - c * (1 - c)) * ‖U b0 a0‖ ^ 2 +
        (c * (1 - c) - m a0 * (1 - m b0)) * ‖U a0 b0‖ ^ 2 = 0 := by
      have hOut := (Finset.sum_eq_zero_iff_of_nonneg (fun a ha =>
        Finset.sum_nonneg fun b hb => hNonneg a ha b hb)).mp hZeroSum a0 ha0S
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b hb => hNonneg a0 ha0S b hb)).mp hOut b0 hb0Sc
    have hCoeff1 : 0 < (1 - m a0) * m b0 - c * (1 - c) := by
      have hId : (1 - m a0) * m b0 - c * (1 - c) = (1 - c) * (m b0 - c) := by simp [c]; ring
      rw [hId]; exact mul_pos (by linarith) (by linarith)
    have hCoeff2 : 0 < c * (1 - c) - m a0 * (1 - m b0) := by
      have hId : c * (1 - c) - m a0 * (1 - m b0) = c * (m b0 - c) := by simp [c]; ring
      rw [hId]; exact mul_pos hc0 (by linarith)
    have hNorm1 : ‖U b0 a0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖U a0 b0‖, sq_nonneg ‖U b0 a0‖]
    have hNorm2 : ‖U a0 b0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖U a0 b0‖, sq_nonneg ‖U b0 a0‖]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hNorm2), norm_eq_zero.mp (sq_eq_zero_iff.mp hNorm1)⟩
  have hLt : ∀ a0 b0 : M, m a0 < m b0 → U a0 b0 = 0 ∧ U b0 a0 = 0 := by
    intro a0 b0 hlt
    by_cases h0 : m a0 = 0
    · exact hZeroCase a0 b0 h0 (by linarith)
    · exact hPosCase a0 b0 (lt_of_le_of_ne (hm a0).1 (Ne.symm h0)) hlt
  intro i j hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact (hLt i j h1).1
  · exact (hLt j i h2).2

/-- **Square Polar Unitary Factorization (`polar_unitary_of_gram_diag`):**
For any square `A : CMatrix M M` with diagonal Gram matrix `Aᴴ * A = diagonal (fun i => (m i : ℂ))`
(`0 ≤ m i`), there exists a **square unitary** `U : CMatrix M M` (`Uᴴ * U = 1 ∧ U * Uᴴ = 1`)
such that `A = U * Matrix.diagonal (fun i => ((Real.sqrt (m i) : ℝ) : ℂ))`! -/
theorem polar_unitary_of_gram_diag {M : Type*} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (m : M → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hGram : Aᴴ * A = Matrix.diagonal (fun i => (m i : ℂ))) :
    ∃ U : CMatrix M M,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * Matrix.diagonal (fun i => ((Real.sqrt (m i) : ℝ) : ℂ)) := by
  let s : Set M := {i | m i ≠ 0}
  let v : M → EuclideanSpace ℂ M := fun i =>
    WithLp.toLp 2 (fun r => (((Real.sqrt (m i))⁻¹ : ℝ) : ℂ) * A r i)
  have hOrth : Orthonormal ℂ (s.restrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hmi_pos : 0 < m i := lt_of_le_of_ne (hm i) (Ne.symm hi)
    have hmj_pos : 0 < m j := lt_of_le_of_ne (hm j) (Ne.symm hj)
    have hInner : @inner ℂ _ _ (v i) (v j) =
        (((Real.sqrt (m i))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (m j))⁻¹ : ℝ) : ℂ) * (Aᴴ * A) i j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, v, Matrix.mul_apply,
        Matrix.conjTranspose_apply, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    change @inner ℂ _ _ (v i) (v j) = _
    rw [hInner, hGram, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsq : Real.sqrt (m i) ≠ 0 := (Real.sqrt_pos.mpr hmi_pos).ne'
      have hR : (Real.sqrt (m i))⁻¹ * (Real.sqrt (m i))⁻¹ * m i = 1 := by
        field_simp [hsq]; exact (Real.sq_sqrt (hm i)).symm
      exact_mod_cast hR
    · have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
      simp [hij, hne]
  have hDim : Module.finrank ℂ (EuclideanSpace ℂ M) = Fintype.card M := finrank_euclideanSpace
  obtain ⟨b, hb⟩ := hOrth.exists_orthonormalBasis_extension_of_card_eq hDim
  let U : CMatrix M M := fun r i => (b i).ofLp r
  have hUl : Uᴴ * U = 1 := by
    ext i j
    have hbo := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hbo
    simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply, mul_comm] using hbo
  have hUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hUl
  refine ⟨U, hUl, hUr, ?_⟩
  ext r i
  simp only [Matrix.mul_diagonal]
  by_cases hi : m i = 0
  · have hCol0 : ∑ k : M, ‖A k i‖ ^ 2 = 0 := by
      have h := congrArg Complex.re (congrFun (congrFun hGram i) i)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
        Complex.re_sum, Complex.ofReal_re] at h
      have hTerm : ∀ k : M, (star (A k i) * A k i).re = ‖A k i‖ ^ 2 := by
        intro k
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp_rw [hTerm] at h
      rw [h, hi]
    have hAr0 : A r i = 0 := by
      have hTerm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖A k i‖)).mp hCol0 r
        (Finset.mem_univ r)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hTerm)
    simp [hi, hAr0]
  · have hbi : b i = v i := hb i hi
    have hUri : U r i = (((Real.sqrt (m i))⁻¹ : ℝ) : ℂ) * A r i := by
      change (b i).ofLp r = _
      rw [hbi]
    rw [hUri]
    have hsq : (Real.sqrt (m i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne (hm i) (Ne.symm hi))).ne'
    have hInv : (((Real.sqrt (m i))⁻¹ : ℝ) : ℂ) * (Real.sqrt (m i) : ℂ) = 1 := by
      rw [Complex.ofReal_inv, inv_mul_cancel₀ hsq]
    symm
    calc (((Real.sqrt (m i))⁻¹ : ℝ) : ℂ) * A r i * (Real.sqrt (m i) : ℂ)
        = ((((Real.sqrt (m i))⁻¹ : ℝ) : ℂ) * (Real.sqrt (m i) : ℂ)) * A r i := by ring
      _ = A r i := by rw [hInv, one_mul]

/-- **Boundary-Free Square Unitary-Schur Theorem (`unitary_schur_square_commute_of_normal`):**
For ANY two square matrices `A₀, A₁ : CMatrix M M` satisfying `A₀ᴴ * A₀ + A₁ᴴ * A₁ = 1`,
let `G := A₀ᴴ * A₀` and `C := A₀ᴴ * A₁`. If `C` is normal (`C * Cᴴ = Cᴴ * C`), then
**WITHOUT ANY INTERIOR EIGENVALUE ASSUMPTION**:
`C * G = G * C` AND `Cᴴ * C = G * (1 - G)`! -/
theorem unitary_schur_square_commute_of_normal {M : Type*} [Fintype M] [DecidableEq M]
    (A0 A1 : CMatrix M M) (hSum : A0ᴴ * A0 + A1ᴴ * A1 = 1)
    (hNorm : (A0ᴴ * A1) * (A0ᴴ * A1)ᴴ = (A0ᴴ * A1)ᴴ * (A0ᴴ * A1)) :
    let G := A0ᴴ * A0
    let C := A0ᴴ * A1
    C * G = G * C ∧ Cᴴ * C = G * (1 - G) := by
  intro G C
  have hG_psd : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A0
  have hG_herm : G.IsHermitian := hG_psd.isHermitian
  have h1mG_eq : 1 - G = A1ᴴ * A1 := (eq_sub_of_add_eq' hSum).symm
  have h1mG_psd : (1 - G).PosSemidef := by
    rw [h1mG_eq]; exact Matrix.posSemidef_conjTranspose_mul_self A1
  let Q : CMatrix M M := (hG_herm.eigenvectorUnitary : CMatrix M M)
  have hQl : Qᴴ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hG_herm.eigenvectorUnitary
  have hQr : Q * Qᴴ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hG_herm.eigenvectorUnitary
  let m : M → ℝ := hG_herm.eigenvalues
  have hSpec : G = Q * Matrix.diagonal (fun i => (m i : ℂ)) * Qᴴ := by
    simpa only [Q, m, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hG_herm.spectral_theorem
  have hm : ∀ i, 0 ≤ m i ∧ m i ≤ 1 := by
    intro i
    have h0 : 0 ≤ m i := hG_psd.eigenvalues_nonneg i
    have h1 : 0 ≤ 1 - m i := by
      have hQuad : 0 ≤ star (fun r => Q r i) ⬝ᵥ (1 - G).mulVec (fun r => Q r i) :=
        h1mG_psd.dotProduct_mulVec_nonneg (fun r => Q r i)
      have hVal : star (fun r => Q r i) ⬝ᵥ (1 - G).mulVec (fun r => Q r i) = ((1 - m i : ℝ) : ℂ) := by
        have hEq : (1 - G) * Q = Q * Matrix.diagonal (fun j => ((1 - m j : ℝ) : ℂ)) := by
          calc (1 - G) * Q = Q - G * Q := by rw [Matrix.sub_mul, Matrix.one_mul]
            _ = Q - Q * Matrix.diagonal (fun j => (m j : ℂ)) := by
                rw [hSpec, Matrix.mul_assoc, Matrix.mul_assoc, hQl, Matrix.mul_one]
            _ = Q * (1 - Matrix.diagonal (fun j => (m j : ℂ))) := by
                rw [Matrix.mul_sub, Matrix.mul_one]
            _ = Q * Matrix.diagonal (fun j => ((1 - m j : ℝ) : ℂ)) := by
                congr 1; ext a b; by_cases hab : a = b <;> simp [hab]
        have hMV : (1 - G).mulVec (fun r => Q r i) = ((1 - m i : ℝ) : ℂ) • (fun r => Q r i) := by
          ext r
          have hr := congrFun (congrFun hEq r) i
          rw [Matrix.mul_diagonal] at hr
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
            smul_eq_mul, mul_comm] using hr
        rw [hMV, dotProduct_smul, smul_eq_mul]
        have hNormQ : star (fun r => Q r i) ⬝ᵥ (fun r => Q r i) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using
            congrFun (congrFun hQl i) i
        rw [hNormQ, mul_one]
      rw [hVal] at hQuad
      exact_mod_cast hQuad
    exact ⟨h0, by linarith⟩
  have hA0Q_gram : (A0 * Q)ᴴ * (A0 * Q) = Matrix.diagonal (fun i => (m i : ℂ)) := by
    calc (A0 * Q)ᴴ * (A0 * Q) = Qᴴ * G * Q := by
          rw [Matrix.conjTranspose_mul]; simp only [G, Matrix.mul_assoc]
      _ = Qᴴ * (Q * Matrix.diagonal (fun i => (m i : ℂ)) * Qᴴ) * Q := by rw [hSpec]
      _ = (Qᴴ * Q) * Matrix.diagonal (fun i => (m i : ℂ)) * (Qᴴ * Q) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (m i : ℂ)) := by rw [hQl, Matrix.one_mul, Matrix.mul_one]
  have hA1Q_gram : (A1 * Q)ᴴ * (A1 * Q) = Matrix.diagonal (fun i => ((1 - m i : ℝ) : ℂ)) := by
    calc (A1 * Q)ᴴ * (A1 * Q) = Qᴴ * (1 - G) * Q := by
          rw [Matrix.conjTranspose_mul, h1mG_eq]; simp only [Matrix.mul_assoc]
      _ = Qᴴ * Q - Qᴴ * G * Q := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = 1 - Matrix.diagonal (fun i => (m i : ℂ)) := by
          rw [hQl]
          have h1 : Qᴴ * G * Q = Matrix.diagonal (fun i => (m i : ℂ)) := by
            simpa [Matrix.conjTranspose_mul, G, Matrix.mul_assoc] using hA0Q_gram
          rw [h1]
      _ = Matrix.diagonal (fun i => ((1 - m i : ℝ) : ℂ)) := by
          ext i j; by_cases h : i = j <;> simp [h]
  obtain ⟨U0, hU0l, hU0r, hA0Q⟩ := polar_unitary_of_gram_diag (A0 * Q) m (fun i => (hm i).1) hA0Q_gram
  obtain ⟨U1, hU1l, hU1r, hA1Q⟩ :=
    polar_unitary_of_gram_diag (A1 * Q) (fun i => 1 - m i) (fun i => by linarith [(hm i).2]) hA1Q_gram
  let U : CMatrix M M := U0ᴴ * U1
  have hUl : Uᴴ * U = 1 := by
    calc (U0ᴴ * U1)ᴴ * (U0ᴴ * U1) = U1ᴴ * (U0 * U0ᴴ) * U1 := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU0r, Matrix.mul_one, hU1l]
  have hUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hUl
  let D1 : CMatrix M M := Matrix.diagonal (fun i => ((Real.sqrt (m i) : ℝ) : ℂ))
  let D2 : CMatrix M M := Matrix.diagonal (fun i => ((Real.sqrt (1 - m i) : ℝ) : ℂ))
  let C' : CMatrix M M := fun i j => ((Real.sqrt (m i) : ℝ) : ℂ) * U i j * ((Real.sqrt (1 - m j) : ℝ) : ℂ)
  have hC'_eq : C' = D1 * U * D2 := by
    ext i j; simp [C', D1, D2, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hC_conj : Qᴴ * C * Q = C' := by
    have hD1H : D1ᴴ = D1 := by
      ext i j; simp only [D1, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    calc Qᴴ * C * Q = (A0 * Q)ᴴ * (A1 * Q) := by
          rw [Matrix.conjTranspose_mul]; simp only [C, Matrix.mul_assoc]
      _ = (U0 * D1)ᴴ * (U1 * D2) := by rw [hA0Q, hA1Q]
      _ = D1 * U * D2 := by
          rw [Matrix.conjTranspose_mul, hD1H]; simp only [U, Matrix.mul_assoc]
      _ = C' := hC'_eq.symm
  have hC'_norm : C' * C'ᴴ = C'ᴴ * C' := by
    have hL : C' * C'ᴴ = Qᴴ * (C * Cᴴ) * Q := by
      rw [← hC_conj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      calc _ = Qᴴ * C * (Q * Qᴴ) * Cᴴ * Q := by simp only [Matrix.mul_assoc]
        _ = Qᴴ * (C * Cᴴ) * Q := by rw [hQr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hR : C'ᴴ * C' = Qᴴ * (Cᴴ * C) * Q := by
      rw [← hC_conj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      calc _ = Qᴴ * Cᴴ * (Q * Qᴴ) * C * Q := by simp only [Matrix.mul_assoc]
        _ = Qᴴ * (Cᴴ * C) * Q := by rw [hQr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hL, hR, hNorm]
  have hU_dec : ∀ i j : M, m i ≠ m j → U i j = 0 :=
    unitary_schur_diag_commute_closed01 m hm U hUl hUr hC'_norm
  let D : CMatrix M M := Matrix.diagonal (fun i => (m i : ℂ))
  have hUD : U * D = D * U := by
    ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : m i = m j
    · rw [h]; ring
    · rw [hU_dec i j h]; simp
  have hUD1 : U * D1 = D1 * U := by
    ext i j
    simp only [D1, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : m i = m j
    · rw [h]; ring
    · rw [hU_dec i j h]; simp
  have hC_eq : C = Q * C' * Qᴴ := by
    calc C = (Q * Qᴴ) * C * (Q * Qᴴ) := by rw [hQr, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᴴ * C * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * C' * Qᴴ := by rw [hC_conj]
  have hC'D : C' * D = D * C' := by
    rw [hC'_eq]
    have hD1D : D1 * D = D * D1 := by
      ext i j; simp only [D1, D, Matrix.diagonal_mul_diagonal]; by_cases h : i = j <;> simp [h, mul_comm]
    have hD2D : D2 * D = D * D2 := by
      ext i j; simp only [D2, D, Matrix.diagonal_mul_diagonal]; by_cases h : i = j <;> simp [h, mul_comm]
    calc D1 * U * D2 * D = D1 * U * (D2 * D) := by simp only [Matrix.mul_assoc]
      _ = D1 * (U * D) * D2 := by rw [hD2D]; simp only [Matrix.mul_assoc]
      _ = (D1 * D) * U * D2 := by rw [hUD]; simp only [Matrix.mul_assoc]
      _ = D * (D1 * U * D2) := by rw [hD1D]; simp only [Matrix.mul_assoc]
  have hCM : C * G = G * C := by
    rw [hC_eq, hSpec]
    calc Q * C' * Qᴴ * (Q * D * Qᴴ) = Q * C' * (Qᴴ * Q) * D * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * (C' * D) * Qᴴ := by rw [hQl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * (D * C') * Qᴴ := by rw [hC'D]
      _ = Q * D * (Qᴴ * Q) * C' * Qᴴ := by rw [hQl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * D * Qᴴ * (Q * C' * Qᴴ) := by simp only [Matrix.mul_assoc]
  have hD1_sq : D1 * D1 = D := by
    ext i j; simp only [D1, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, ← Complex.ofReal_mul, Real.mul_self_sqrt (hm i).1]
    · simp [h]
  have hD2_sq : D2 * D2 = 1 - D := by
    ext i j; simp only [D2, D, Matrix.diagonal_mul_diagonal, Matrix.sub_apply, Matrix.one_apply,
      Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [(hm i).2] : 0 ≤ 1 - m i)]
      push_cast; ring
    · simp [h]
  have hD1H : D1ᴴ = D1 := by
    ext i j; simp only [D1, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hD2H : D2ᴴ = D2 := by
    ext i j; simp only [D2, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hC'HC' : C'ᴴ * C' = D * (1 - D) := by
    rw [hC'_eq]
    have hD2D : D2 * D = D * D2 := by
      ext i j; simp only [D2, D, Matrix.diagonal_mul_diagonal]; by_cases h : i = j <;> simp [h, mul_comm]
    calc (D1 * U * D2)ᴴ * (D1 * U * D2)
        = D2 * (Uᴴ * (D1 * D1) * U) * D2 := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD1H, hD2H]
          simp only [Matrix.mul_assoc]
      _ = D2 * (Uᴴ * (D * U)) * D2 := by rw [hD1_sq]; simp only [Matrix.mul_assoc]
      _ = D2 * ((Uᴴ * U) * D) * D2 := by rw [← hUD]; simp only [Matrix.mul_assoc]
      _ = (D2 * D) * D2 := by rw [hUl, Matrix.one_mul]
      _ = D * (D2 * D2) := by rw [hD2D]; simp only [Matrix.mul_assoc]
      _ = D * (1 - D) := by rw [hD2_sq]
  have hCC : Cᴴ * C = G * (1 - G) := by
    have h1mSpec : 1 - G = Q * (1 - D) * Qᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQr, hSpec]
    rw [hC_eq, h1mSpec, hSpec]
    calc (Q * C' * Qᴴ)ᴴ * (Q * C' * Qᴴ)
        = Q * C'ᴴ * (Qᴴ * Q) * C' * Qᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = Q * (C'ᴴ * C') * Qᴴ := by rw [hQl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * (D * (1 - D)) * Qᴴ := by rw [hC'HC']
      _ = Q * D * (Qᴴ * Q) * (1 - D) * Qᴴ := by rw [hQl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * D * Qᴴ * (Q * (1 - D) * Qᴴ) := by simp only [Matrix.mul_assoc]
  exact ⟨hCM, hCC⟩

/-- **Pure-`A` Canonical 2×2 Qubit Rotation (`localA_pure_canonical_rotation`):**
Given `A₀, A₁ : CMatrix M M` with `A₀ᴴ A₀ + A₁ᴴ A₁ = 1` and all four Gram blocks in `InStrictB2L H`
(`H` Hermitian off-diagonal nonzero), diagonalizing the 2×2 Hermitian `H`-coefficient matrix `Γ`
produces rotated blocks `(A', C') = (A₀, A₁) * u` (`u ∈ U(2)`) such that:
1. `(A')ᴴ * A' + (C')ᴴ * C' = 1`,
2. `(A')ᴴ * A' = Matrix.diagonal (fun i => (Δ i : ℂ)) + (γ : ℂ) • H` (`Δ : M → ℝ`, `γ : ℝ`),
3. `(A')ᴴ * C' = Matrix.diagonal d_C` (**PURELY DIAGONAL**, hence automatically normal!),
4. `∀ k, ketBra (star (A' k ·)) + ketBra (star (C' k ·)) = ketBra (star (A₀ k ·)) + ketBra (star (A₁ k ·))`,
5. Moreover, if `γ = 0`, then ALL FOUR original Gram blocks `A_rᴴ * A_s` have ZERO `H`-component
   (i.e. `Γ = 0` so `∀ r s, ∀ i j, i ≠ j → (A_rᴴ * A_s) i j = 0`)! -/
theorem localA_pure_canonical_rotation {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (A : Qubit → CMatrix M M)
    (hSum : (A 0)ᴴ * A 0 + (A 1)ᴴ * A 1 = 1)
    (hGramL : ∀ r s : Qubit, InStrictB2L H ((A r)ᴴ * A s)) :
    ∃ (u : CMatrix Qubit Qubit) (Δ : M → ℝ) (γ : ℝ) (dC : M → ℂ),
      uᴴ * u = 1 ∧ u * uᴴ = 1 ∧
      let A' : CMatrix M M := u 0 0 • A 0 + u 1 0 • A 1
      let C' : CMatrix M M := u 0 1 • A 0 + u 1 1 • A 1
      A'ᴴ * A' + C'ᴴ * C' = 1 ∧
      A'ᴴ * A' = Matrix.diagonal (fun i => (Δ i : ℂ)) + (γ : ℂ) • H ∧
      A'ᴴ * C' = Matrix.diagonal dC ∧
      (∀ k : M,
        ketBra (fun m => star (A' k m)) (fun m => star (A' k m)) +
        ketBra (fun m => star (C' k m)) (fun m => star (C' k m)) =
        ketBra (fun m => star (A 0 k m)) (fun m => star (A 0 k m)) +
        ketBra (fun m => star (A 1 k m)) (fun m => star (A 1 k m))) ∧
      (γ = 0 → ∀ r s : Qubit, ∀ i j : M, i ≠ j → ((A r)ᴴ * A s) i j = 0) := by
  -- Extract the unique `(d_{rs}, Γ_{rs})` decomposition `(A r)ᴴ * A s = diagonal (d r s) + Γ r s • H`:
  have hPair : ∃ i0 j0 : M, i0 ≠ j0 ∧ H i0 j0 ≠ 0 := by
    by_contra h; push_neg at h
    apply hNe; ext i j
    by_cases hij : i = j
    · subst hij; exact hDiag i
    · exact h i j hij
  obtain ⟨i0, j0, hij0, hHi0j0⟩ := hPair
  choose d Γ hDecomp using hGramL
  have hΓ_herm : (Matrix.of Γ).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext r s
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    have h1 := congrFun (congrFun (hDecomp r s) i0) j0
    have h2 := congrFun (congrFun (hDecomp s r) j0) i0
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, hij0,
      Ne.symm hij0, ↓reduceIte, zero_add] at h1 h2
    have hAsym : star (((A s)ᴴ * A r) j0 i0) = ((A r)ᴴ * A s) i0 j0 := by
      have hCT : ((A s)ᴴ * A r)ᴴ = (A r)ᴴ * A s := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hCT i0) j0
    have hHsym : star (H j0 i0) = H i0 j0 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i0) j0
    rw [h1, h2, star_mul', hHsym] at hAsym
    exact mul_right_cancel₀ hHi0j0 (by linear_combination hAsym)
  have hΓ_trace0 : Γ 0 0 + Γ 1 1 = 0 := by
    have h := congrFun (congrFun hSum i0) j0
    rw [hDecomp 0 0, hDecomp 1 1] at h
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
      hij0, ↓reduceIte, zero_add, smul_eq_mul] at h
    have hFact : (Γ 0 0 + Γ 1 1) * H i0 j0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp hFact).resolve_right hHi0j0
  let u : CMatrix Qubit Qubit := (hΓ_herm.eigenvectorUnitary : CMatrix Qubit Qubit)
  have hul : uᴴ * u = 1 := by
    simpa [u, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hΓ_herm.eigenvectorUnitary
  have hur : u * uᴴ = 1 := by
    simpa [u, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hΓ_herm.eigenvectorUnitary
  have hDiagΓ : uᴴ * Matrix.of Γ * u = Matrix.diagonal (fun a => (hΓ_herm.eigenvalues a : ℂ)) := by
    have hSpec : Matrix.of Γ = u * Matrix.diagonal (fun a => (hΓ_herm.eigenvalues a : ℂ)) * uᴴ := by
      simpa only [u, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hΓ_herm.spectral_theorem
    calc uᴴ * Matrix.of Γ * u
        = (uᴴ * u) * Matrix.diagonal (fun a => (hΓ_herm.eigenvalues a : ℂ)) * (uᴴ * u) := by
          conv_lhs => rw [hSpec]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a => (hΓ_herm.eigenvalues a : ℂ)) := by rw [hul, Matrix.one_mul, Matrix.mul_one]
  let A' : CMatrix M M := u 0 0 • A 0 + u 1 0 • A 1
  let C' : CMatrix M M := u 0 1 • A 0 + u 1 1 • A 1
  let B' : Qubit → CMatrix M M := fun a => ∑ r : Qubit, u r a • A r
  have hB0 : B' 0 = A' := by simp [B', A', Fin.sum_univ_two]
  have hB1 : B' 1 = C' := by simp [B', C', Fin.sum_univ_two]
  have hB_gram : ∀ a b : Qubit,
      (B' a)ᴴ * B' b =
        Matrix.diagonal (fun i => ∑ r : Qubit, ∑ s : Qubit, star (u r a) * u s b * d r s i) +
        (uᴴ * Matrix.of Γ * u) a b • H := by
    intro a b
    have hExp : (B' a)ᴴ * B' b =
        ∑ r : Qubit, ∑ s : Qubit, (star (u r a) * u s b) • ((A r)ᴴ * A s) := by
      simp only [B', Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
        Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => by rw [smul_smul]; congr 1; ring
    rw [hExp]
    ext i j
    simp only [hDecomp, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      smul_eq_mul]
    have hSumH : (∑ r : Qubit, ∑ s : Qubit, star (u r a) * u s b * (Γ r s * H i j)) =
        (∑ s : Qubit, (∑ r : Qubit, star (u r a) * Γ r s) * u s b) * H i j := by
      rw [Finset.sum_mul]
      conv_rhs => arg 2; ext s; rw [Finset.sum_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, hDiag i, mul_zero, add_zero]
    · simp only [hij, ↓reduceIte, zero_add]
      exact hSumH
  have hSum' : A'ᴴ * A' + C'ᴴ * C' = 1 := by
    calc A'ᴴ * A' + C'ᴴ * C' = ∑ a : Qubit, (B' a)ᴴ * B' a := by rw [Fin.sum_univ_two, hB0, hB1]
      _ = ∑ a : Qubit, ∑ r : Qubit, ∑ s : Qubit, (star (u r a) * u s a) • ((A r)ᴴ * A s) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [B', Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
            Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ => by rw [smul_smul]; congr 1; ring
      _ = ∑ r : Qubit, ∑ s : Qubit, (∑ a : Qubit, u s a * star (u r a)) • ((A r)ᴴ * A s) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun a _ => by congr 1; ring
      _ = ∑ r : Qubit, (A r)ᴴ * A r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single r]
          · have hrr : ∑ a : Qubit, u r a * star (u r a) = 1 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
                congrFun (congrFun hur r) r
            rw [hrr, one_smul]
          · intro s _ hsr
            have hsr0 : ∑ a : Qubit, u s a * star (u r a) = 0 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hsr] using
                congrFun (congrFun hur s) r
            rw [hsr0, zero_smul]
          · intro h; exact (h (Finset.mem_univ r)).elim
      _ = 1 := by rw [Fin.sum_univ_two]; exact hSum
  have hA'A'L : InStrictB2LReal H (A'ᴴ * A') := by
    have hL : InStrictB2L H (A'ᴴ * A') := by
      rw [← hB0, hB_gram 0 0]; exact ⟨_, _, rfl⟩
    exact mem_L_real_of_herm_ann_kern H hH hDiag hNe _ (Matrix.posSemidef_conjTranspose_mul_self A').isHermitian hL
  rcases hA'A'L with ⟨Δ, γ, hA'A'⟩
  have hγ_eq : (γ : ℂ) = (hΓ_herm.eigenvalues 0 : ℂ) := by
    have h1 := congrFun (congrFun hA'A' i0) j0
    have h2 := congrFun (congrFun (hB_gram 0 0) i0) j0
    rw [hB0, hDiagΓ] at h2
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, hij0,
      ↓reduceIte, zero_add] at h1 h2
    exact mul_right_cancel₀ hHi0j0 (h1.symm.trans h2)
  have hA'C' : A'ᴴ * C' = Matrix.diagonal (fun i => ∑ r : Qubit, ∑ s : Qubit, star (u r 0) * u s 1 * d r s i) := by
    rw [← hB0, ← hB1, hB_gram 0 1, hDiagΓ]
    simp only [Matrix.diagonal_apply, zero_ne_one, ↓reduceIte, zero_smul, add_zero]
  have hPopInv : ∀ k : M,
      ketBra (fun m => star (A' k m)) (fun m => star (A' k m)) +
      ketBra (fun m => star (C' k m)) (fun m => star (C' k m)) =
      ketBra (fun m => star (A 0 k m)) (fun m => star (A 0 k m)) +
      ketBra (fun m => star (A 1 k m)) (fun m => star (A 1 k m)) := by
    intro k
    ext m1 m2
    have h00 : u 0 0 * star (u 0 0) + u 0 1 * star (u 0 1) = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
        congrFun (congrFun hur 0) 0
    have h11 : u 1 0 * star (u 1 0) + u 1 1 * star (u 1 1) = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
        congrFun (congrFun hur 1) 1
    have h01 : u 0 0 * star (u 1 0) + u 0 1 * star (u 1 1) = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
        congrFun (congrFun hur 0) 1
    have h10 : u 1 0 * star (u 0 0) + u 1 1 * star (u 0 1) = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
        congrFun (congrFun hur 1) 0
    simp only [Matrix.add_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, star_star, A', C',
      Matrix.smul_apply, smul_eq_mul, star_add, star_mul']
    calc (star (u 0 0) * star (A 0 k m1) + star (u 1 0) * star (A 1 k m1)) *
            (u 0 0 * A 0 k m2 + u 1 0 * A 1 k m2) +
          (star (u 0 1) * star (A 0 k m1) + star (u 1 1) * star (A 1 k m1)) *
            (u 0 1 * A 0 k m2 + u 1 1 * A 1 k m2)
        = (u 0 0 * star (u 0 0) + u 0 1 * star (u 0 1)) * (star (A 0 k m1) * A 0 k m2) +
          (u 1 1 * star (u 1 1) + u 1 0 * star (u 1 0)) * (star (A 1 k m1) * A 1 k m2) +
          (u 1 0 * star (u 0 0) + u 1 1 * star (u 0 1)) * (star (A 0 k m1) * A 1 k m2) +
          (u 0 0 * star (u 1 0) + u 0 1 * star (u 1 1)) * (star (A 1 k m1) * A 0 k m2) := by ring
      _ = star (A 0 k m1) * A 0 k m2 + star (A 1 k m1) * A 1 k m2 := by
          rw [h00, show u 1 1 * star (u 1 1) + u 1 0 * star (u 1 0) = 1 by linear_combination h11,
            h10, h01]; ring
  have hγ0_kills : γ = 0 → ∀ r s : Qubit, ∀ i j : M, i ≠ j → ((A r)ᴴ * A s) i j = 0 := by
    intro hγ0 r s i j hij
    have hEig0 : (hΓ_herm.eigenvalues 0 : ℂ) = 0 := by rw [← hγ_eq, hγ0]; simp
    have hEigSum : (hΓ_herm.eigenvalues 0 : ℂ) + (hΓ_herm.eigenvalues 1 : ℂ) = 0 := by
      have hTr1 : Matrix.trace (uᴴ * Matrix.of Γ * u) = Matrix.trace (Matrix.of Γ) := by
        rw [Matrix.trace_mul_cycle, hur, Matrix.one_mul]
      rw [hDiagΓ] at hTr1
      simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, hΓ_trace0] using hTr1
    have hEig1 : (hΓ_herm.eigenvalues 1 : ℂ) = 0 := by linear_combination hEigSum - hEig0
    have hΓ0 : Matrix.of Γ = 0 := by
      have hSpec : Matrix.of Γ = u * Matrix.diagonal (fun a => (hΓ_herm.eigenvalues a : ℂ)) * uᴴ := by
        simpa only [u, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hΓ_herm.spectral_theorem
      have hD0 : Matrix.diagonal (fun a : Qubit => (hΓ_herm.eigenvalues a : ℂ)) = 0 := by
        ext a b
        by_cases hab : a = b
        · subst hab; fin_cases a <;> simp [hEig0, hEig1]
        · simp [hab]
      rw [hSpec, hD0, Matrix.mul_zero, Matrix.zero_mul]
    have hΓrs : Γ r s = 0 := congrFun (congrFun hΓ0 r) s
    rw [hDecomp r s]
    simp [hij, hΓrs]
  exact ⟨u, Δ, γ, _, hul, hur, hSum', hA'A', hA'C', hPopInv, hγ0_kills⟩

/-- **END-TO-END ONE-SHOT THEOREM 1 (`ctx_pure_slice_connected_ge3_gram_diag`):**
Directly from a **literal `ctx : QuantumContext B`** with Strict-B2 `H` having AT LEAST ONE
connected component `c : GraphComp H hH` of size `≥ 3`, and pure-`A` input `ω = |ψ⟩⟨ψ| ⊗ τ`:
For EVERY local `A`-gate `g` with `localLiftA g ∈ ctx.G`, ALL FOUR pure-slice Gram blocks
`(A r)ᴴ * A s` (`A a' := ∑ a, ψ a • gBlk g a' a`) are **PURELY DIAGONAL ON ALL OF `Qubit × B`**!
Chains: `localA_pure_gram_and_pop_in_L` → `localA_pure_canonical_rotation` →
`unitary_schur_square_commute_of_normal` → `strictB2_diagonal_normal_scalar_on_connected` →
`strictB2_two_eigenvalue_involution` → `pure_slice_two_projector_of_strictB2` →
`population_kernel_kill_ge3_fullM`! -/
theorem ctx_pure_slice_connected_ge3_gram_diag {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c : GraphComp H hH) (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = c})
    (ψ : Qubit → ℂ) (hψ : ∑ a : Qubit, star (ψ a) * ψ a = 1)
    (τ : CMatrix Qubit Qubit) (hτTr : Matrix.trace τ = 1)
    (hω : ∀ a1 b1 a2 b2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) = ψ a1 * star (ψ a2) * τ b1 b2)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    let A : Qubit → CMatrix (Qubit × B) (Qubit × B) :=
      fun a' => ∑ a : Qubit, ψ a • gBlk g a' a
    ∀ r s : Qubit, ∀ i j : Qubit × B, i ≠ j → ((A r)ᴴ * A s) i j = 0 := by
  intro A
  obtain ⟨hSum, hGramL, hPopEq, hPopL⟩ :=
    localA_pure_gram_and_pop_in_L ctx H hH hDiag hNe hKern ψ hψ τ hτTr hω g hg
  obtain ⟨u, Δ, γ, dC, _, _, hSum', hA'A', hA'C', hPopInv, hγ0_kills⟩ :=
    localA_pure_canonical_rotation H hH hDiag hNe A hSum (fun r s => hGramL s r)
  apply hγ0_kills
  by_contra hγ_ne
  let A' : CMatrix (Qubit × B) (Qubit × B) := u 0 0 • A 0 + u 1 0 • A 1
  let C' : CMatrix (Qubit × B) (Qubit × B) := u 0 1 • A 0 + u 1 1 • A 1
  let M' : CMatrix (Qubit × B) (Qubit × B) := A'ᴴ * A'
  let D_C : CMatrix (Qubit × B) (Qubit × B) := A'ᴴ * C'
  have hM'_eq : M' = Matrix.diagonal (fun i => (Δ i : ℂ)) + (γ : ℂ) • H := hA'A'
  have hDC_eq : D_C = Matrix.diagonal dC := hA'C'
  have hDC_norm : D_C * D_Cᴴ = D_Cᴴ * D_C := by
    rw [hDC_eq]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp [mul_comm]
    · simp [Ne.symm h]
  obtain ⟨hComm_all, hQuad_all⟩ := unitary_schur_square_commute_of_normal A' C' hSum' hDC_norm
  -- Restrict everything to the connected component `J := {i // compOf H hH i = c}`:
  let J := {i : Qubit × B // compOf H hH i = c}
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by change 0 < Fintype.card {i : Qubit × B // compOf H hH i = c}; omega)
  let HJ : CMatrix J J := restrictH H hH c
  have hHJ_conn : IsConnectedGraph HJ := restrictH_isConnectedGraph H hH c
  have hHJ_herm : HJ.IsHermitian := restrictH_isHermitian H hH c
  obtain ⟨j1, j2, hj12, hHJ_ne⟩ := restrictH_exists_offdiag_ne_zero H hH c (by omega)
  let MJ : CMatrix J J := restrictToComp H hH c M'
  have hMJ_eq : MJ = Matrix.diagonal (fun i : J => (Δ i.1 : ℂ)) + (γ : ℂ) • HJ := by
    ext i j
    simp only [MJ, HJ, restrictToComp, restrictH, hM'_eq, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Subtype.coe_inj]
  have hMJ_herm : MJ.IsHermitian :=
    restrictToComp_isHermitian H hH c M' (Matrix.posSemidef_conjTranspose_mul_self A').isHermitian
  have hCommJ : Matrix.diagonal (fun i : J => dC i.1) *
      (Matrix.diagonal (fun i : J => (Δ i.1 : ℂ)) + (γ : ℂ) • HJ) =
      (Matrix.diagonal (fun i : J => (Δ i.1 : ℂ)) + (γ : ℂ) • HJ) *
      Matrix.diagonal (fun i : J => dC i.1) := by
    ext i j
    have h := congrFun (congrFun hComm_all i.1) j.1
    change (D_C * M') i.1 j.1 = (M' * D_C) i.1 j.1 at h
    rw [hDC_eq, hM'_eq] at h
    simpa [HJ, restrictH, restrictToComp, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.diagonal_apply, Subtype.coe_inj] using h
  obtain ⟨c0, hc0⟩ := strictB2_diagonal_normal_scalar_on_connected HJ hHJ_conn
    (fun i => (Δ i.1 : ℂ)) (γ : ℂ) (Complex.ofReal_ne_zero.mpr hγ_ne) (fun i => dC i.1) hCommJ
  -- Extract `MJ * (1 - MJ) = (‖c0‖^2 : ℂ) • 1` from `hQuad_all` (since `M'` is block-diagonal across `compOf`!):
  have hM'_block : ∀ x y : Qubit × B, compOf H hH x ≠ compOf H hH y → M' x y = 0 := by
    intro x y hne
    have hxy : x ≠ y := fun h => hne (congrArg (compOf H hH) h)
    rw [hM'_eq]
    simp [hxy, H_eq_zero_across_comp H hH hne]
  have hQuadJ : MJ * (1 - MJ) = ((‖c0‖ ^ 2 : ℝ) : ℂ) • (1 : CMatrix J J) := by
    ext i j
    have h := congrFun (congrFun hQuad_all i.1) j.1
    change (D_Cᴴ * D_C) i.1 j.1 = (M' * (1 - M')) i.1 j.1 at h
    -- LHS `(D_Cᴴ * D_C) i.1 j.1`
    have hL : (D_Cᴴ * D_C) i.1 j.1 = if i = j then ((‖c0‖ ^ 2 : ℝ) : ℂ) else 0 := by
      rw [hDC_eq]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i.1]
        · simp only [↓reduceIte, hc0 i]
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro k _ hki; simp [hki]
        · intro h0; exact (h0 (Finset.mem_univ i.1)).elim
      · have hij' : i.1 ≠ j.1 := fun h0 => hij (Subtype.ext h0)
        simp only [hij, ↓reduceIte]
        apply Finset.sum_eq_zero; intro k _
        by_cases hki : k = i.1
        · subst hki; simp [hij']
        · simp [hki]
    -- RHS `(M' * (1 - M')) i.1 j.1 = (MJ * (1 - MJ)) i j`
    have hR : (M' * (1 - M')) i.1 j.1 = (MJ * (1 - MJ)) i j := by
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, MJ, restrictToComp]
      have hSub : ∑ k : Qubit × B, M' i.1 k * ((if k = j.1 then (1 : ℂ) else 0) - M' k j.1) =
          ∑ k ∈ Finset.univ.filter (fun x => compOf H hH x = c),
            M' i.1 k * ((if k = j.1 then (1 : ℂ) else 0) - M' k j.1) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k _ hk
        have hkc : compOf H hH k ≠ c := by simpa using hk
        have hM0 : M' i.1 k = 0 := hM'_block i.1 k (by rw [i.2]; exact hkc.symm)
        rw [hM0, zero_mul]
      rw [hSub]
      symm
      calc ∑ x : J, M' i.1 x.1 * ((if x = j then (1 : ℂ) else 0) - M' x.1 j.1)
          = ∑ x : J, M' i.1 x.1 * ((if x.1 = j.1 then (1 : ℂ) else 0) - M' x.1 j.1) := by
            refine Finset.sum_congr rfl fun x _ => by simp only [Subtype.coe_inj]
        _ = ∑ k ∈ Finset.univ.filter (fun x => compOf H hH x = c),
              M' i.1 k * ((if k = j.1 then (1 : ℂ) else 0) - M' k j.1) := by
            exact (Finset.sum_subtype (p := fun x => compOf H hH x = c)
              (Finset.univ.filter (fun x => compOf H hH x = c))
              (fun x => by simp) (fun k => M' i.1 k * ((if k = j.1 then (1 : ℂ) else 0) - M' k j.1))).symm
    rw [hL, hR] at h
    simpa [Matrix.smul_apply, Matrix.one_apply] using h.symm
  -- Prove `‖c0‖ < 1/2` (otherwise `MJ = (1/2) • 1`, contradicting `γ ≠ 0` and `HJ j1 j2 ≠ 0`):
  have hc0_lt : ‖c0‖ < 1 / 2 := by
    by_contra hge; push_neg at hge
    have hSq : (MJ - ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix J J)) *
        (MJ - ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix J J)) =
        ((1 / 4 - ‖c0‖ ^ 2 : ℝ) : ℂ) • (1 : CMatrix J J) := by
      have hM2 : MJ * MJ = MJ - ((‖c0‖ ^ 2 : ℝ) : ℂ) • 1 := by
        have h1 : MJ - MJ * MJ = ((‖c0‖ ^ 2 : ℝ) : ℂ) • 1 := by
          simpa [Matrix.mul_sub, Matrix.mul_one] using hQuadJ
        calc MJ * MJ = MJ - (MJ - MJ * MJ) := by abel
          _ = MJ - ((‖c0‖ ^ 2 : ℝ) : ℂ) • 1 := by rw [h1]
      calc (MJ - ((1 / 2 : ℝ) : ℂ) • 1) * (MJ - ((1 / 2 : ℝ) : ℂ) • 1)
          = MJ * MJ - ((1 / 2 : ℝ) : ℂ) • MJ - ((1 / 2 : ℝ) : ℂ) • MJ +
              (((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) • 1 := by
            ext a b; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
              smul_eq_mul]; ring
        _ = ((1 / 4 - ‖c0‖ ^ 2 : ℝ) : ℂ) • 1 := by
            rw [hM2]; ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
              smul_eq_mul]; push_cast; ring
    have hDiag0 := congrArg Complex.re (congrFun (congrFun hSq j1) j1)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.ofReal_re, Complex.re_sum] at hDiag0
    have hSelf : ∀ k : J,
        ((MJ - ((1 / 2 : ℝ) : ℂ) • 1) j1 k * (MJ - ((1 / 2 : ℝ) : ℂ) • 1) k j1).re =
        ‖(MJ - ((1 / 2 : ℝ) : ℂ) • 1) j1 k‖ ^ 2 := by
      intro k
      have hHerm : (MJ - ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix J J)).IsHermitian := by
        rw [Matrix.IsHermitian]
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          hMJ_herm.eq]
        have h1 : star (((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by simp
        rw [h1]
      have hSym : (MJ - ((1 / 2 : ℝ) : ℂ) • 1) k j1 = star ((MJ - ((1 / 2 : ℝ) : ℂ) • 1) j1 k) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHerm.eq k) j1).symm
      rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hSelf] at hDiag0
    have hTermLe : ‖(MJ - ((1 / 2 : ℝ) : ℂ) • 1) j1 j2‖ ^ 2 ≤ 1 / 4 - ‖c0‖ ^ 2 := by
      rw [← hDiag0]
      exact Finset.single_le_sum (f := fun k : J => ‖(MJ - ((1 / 2 : ℝ) : ℂ) • 1) j1 k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j2)
    have hLe0 : 1 / 4 - ‖c0‖ ^ 2 ≤ 0 := by nlinarith
    have hZero : (MJ - ((1 / 2 : ℝ) : ℂ) • 1) j1 j2 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (le_trans hTermLe hLe0) (sq_nonneg _)))
    rw [hMJ_eq] at hZero
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, hj12, ↓reduceIte, zero_add, sub_zero, smul_eq_mul, mul_zero] at hZero
    exact (mul_eq_zero.mp hZero).elim (Complex.ofReal_ne_zero.mpr hγ_ne) hHJ_ne
  have hr_lt : ‖c0‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg c0]
  obtain ⟨hρ_pos, hG_herm, hG_sq⟩ := strictB2_two_eigenvalue_involution MJ hMJ_herm (‖c0‖ ^ 2) hr_lt hQuadJ
  let ρ : ℝ := Real.sqrt (1 / 4 - ‖c0‖ ^ 2)
  let Gtilde : CMatrix J J := ((ρ⁻¹ : ℝ) : ℂ) • (MJ - ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix J J))
  have hCircle : ρ ^ 2 + ‖c0‖ ^ 2 = 1 / 4 := by
    have h1 : ρ ^ 2 = 1 / 4 - ‖c0‖ ^ 2 := Real.sq_sqrt (by linarith)
    linarith
  have hMJ_from_G : MJ = ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix J J) + (ρ : ℂ) • Gtilde := by
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
    ext i j
    simp only [Gtilde, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ_pos.ne', Complex.ofReal_one, one_mul]
    ring
  -- Column-restrict `A'` and `C'` to `CMatrix (Qubit × B) J`:
  let AJ : CMatrix (Qubit × B) J := fun k j => A' k j.1
  let CJ : CMatrix (Qubit × B) J := fun k j => C' k j.1
  have hAAJ : AJᴴ * AJ = MJ := by
    ext i j; simp [AJ, MJ, restrictToComp, M', Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hCCJ : CJᴴ * CJ = 1 - MJ := by
    have hC'C' : C'ᴴ * C' = 1 - M' := eq_sub_of_add_eq' hSum'
    ext i j
    have h := congrFun (congrFun hC'C' i.1) j.1
    simpa [CJ, MJ, restrictToComp, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Matrix.one_apply, Subtype.coe_inj] using h
  have hACJ : AJᴴ * CJ = c0 • (1 : CMatrix J J) := by
    ext i j
    have h := congrFun (congrFun hA'C' i.1) j.1
    simp only [AJ, CJ, Matrix.mul_apply, Matrix.conjTranspose_apply]
    change (A'ᴴ * C') i.1 j.1 = _
    rw [h]
    by_cases hij : i = j
    · subst hij; simp [hc0 i]
    · have hij' : i.1 ≠ j.1 := fun h0 => hij (Subtype.ext h0)
      simp [hij, hij']
  obtain ⟨V, hV_iso, _, hTwoSlice⟩ := pure_slice_two_projector_of_strictB2 AJ CJ MJ Gtilde ρ hρ_pos
    c0 hc0_lt hCircle hG_herm hG_sq hMJ_from_G hAAJ hCCJ hACJ
  -- Express `Gtilde = δ⁻¹ • (HJ + diagonal Δ')` and every `D_k(g)|_J` in `diagonal d_k + c_k • Gtilde`:
  let δ : ℂ := ((ρ / γ : ℝ) : ℂ)
  have hδ : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hρ_pos.ne' hγ_ne)
  let Δ' : J → ℂ := fun i => (((Δ i.1 - 1 / 2) / γ : ℝ) : ℂ)
  have hG_eq : Gtilde = δ⁻¹ • (HJ + Matrix.diagonal Δ') := by
    ext i j
    simp only [Gtilde, hMJ_eq, δ, Δ', Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_ne
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, HJ, restrictH, restrictToComp, hDiag i.1, mul_zero, add_zero, zero_add]
      push_cast; field_simp [hγc, hρc]
    · simp only [hij, ↓reduceIte, zero_add, add_zero, sub_zero, mul_zero]
      push_cast; field_simp [hγc, hρc]
  have hG_off : ∃ i j : J, i ≠ j ∧ Gtilde i j ≠ 0 := by
    refine ⟨j1, j2, hj12, ?_⟩
    rw [hG_eq]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, hj12, ↓reduceIte,
      add_zero, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hδ) hHJ_ne
  -- Convert `hPopL k` into `d_k : J → ℝ` and `c_k : ℝ` with `D_k(g)|_J = diagonal d_k + c_k • Gtilde`:
  have hPopG : ∀ k : Qubit × B, ∃ (dk : J → ℝ) (ck : ℝ),
      let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
      let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
      twoSliceBlock (Pp.mulVec (Vᴴ.mulVec (coordVec k)))
        (Pm.mulVec (Vᴴ.mulVec (coordVec k))) (((2 * ‖c0‖ : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (dk i : ℂ)) + (ck : ℂ) • Gtilde := by
    intro k
    obtain ⟨dM, cM, hDM⟩ := hPopL k
    refine ⟨fun i => dM i.1 - cM * ((Δ i.1 - 1 / 2) / γ), cM * (ρ / γ), ?_⟩
    dsimp only
    have hw_eq : (fun j : J => star (V k j)) = Vᴴ.mulVec (coordVec k) := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, coordVec]
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk; simp [hrk]
      · intro h0; exact (h0 (Finset.mem_univ k)).elim
    rw [← hw_eq, ← hTwoSlice k]
    ext i j
    have h1 := congrFun (congrFun (hPopEq k) i.1) j.1
    have h2 := congrFun (congrFun (hPopInv k) i.1) j.1
    rw [hDM] at h1
    have hLHS : (ketBra (fun j => star (AJ k j)) (fun j => star (AJ k j)) +
        ketBra (fun j => star (CJ k j)) (fun j => star (CJ k j))) i j =
        (Matrix.diagonal (fun x => (dM x : ℂ)) + (cM : ℂ) • H) i.1 j.1 := by
      calc _ = (ketBra (fun m => star (A' k m)) (fun m => star (A' k m)) +
                ketBra (fun m => star (C' k m)) (fun m => star (C' k m))) i.1 j.1 := rfl
        _ = (ketBra (fun m => star (A 0 k m)) (fun m => star (A 0 k m)) +
             ketBra (fun m => star (A 1 k m)) (fun m => star (A 1 k m))) i.1 j.1 := h2
        _ = (Matrix.diagonal (fun x => (dM x : ℂ)) + (cM : ℂ) • H) i.1 j.1 := h1.symm
    rw [hLHS, hG_eq]
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, δ, Δ',
      HJ, restrictH, restrictToComp]
    have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_ne
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, hDiag i.1, mul_zero, add_zero, zero_add]
      push_cast; field_simp [hγc, hρc]; ring
    · have hij' : i.1 ≠ j.1 := fun h0 => hij (Subtype.ext h0)
      simp only [hij, hij', ↓reduceIte, zero_add, add_zero]
      push_cast; field_simp [hγc, hρc]
  choose dk ck hPopAll using hPopG
  have hγ_lt1 : ‖(((2 * ‖c0‖ : ℝ) : ℂ))‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  exact population_kernel_kill_ge3_fullM HJ hHJ_conn hCard Δ' δ hδ Gtilde hG_eq hG_herm hG_sq
    hG_off V hV_iso (((2 * ‖c0‖ : ℝ) : ℂ)) hγ_lt1 dk ck hPopAll

/-- **END-TO-END MIXED-`ω` `max(r_+, r_-) ≥ 3` KILL DIRECTLY FROM `QuantumContext B`:**
For any `ctx : QuantumContext B` with Strict-B2 `H`, diagonal-`A` marginal `ω_A = diag(p0, p1)`
(`p0, p1 > 0, p0 + p1 = 1`), any connected component `c` whose involution `Gtilde = δ⁻¹ • (H|_J + diag Δ')`
satisfies `3 ≤ finrank (eigSubmodule Gtilde 1) ∨ 3 ≤ finrank (eigSubmodule Gtilde (-1))`
(covering `K_4` and ALL `|J| ≥ 5`!), and any local `A`-gate `g` with `localLiftA g ∈ ctx.G` whose
two `a = 0, 1` slices admit two-projector Gram factorizations on `Gtilde`: **`False`**! -/
theorem ctx_mixed_diagA_rank_ge3_kill {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c : GraphComp H hH)
    (Δ' : {i : Qubit × B // compOf H hH i = c} → ℝ) (δ : ℝ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix {i : Qubit × B // compOf H hH i = c} {i : Qubit × B // compOf H hH i = c})
    (hG_eq : Gtilde = ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun i => (Δ' i : ℂ))))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hG_off : ∃ i j, i ≠ j ∧ Gtilde i j ≠ 0)
    (hMaxRank : 3 ≤ Module.finrank ℂ (eigSubmodule Gtilde 1) ∨
      3 ≤ Module.finrank ℂ (eigSubmodule Gtilde (-1)))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMarg : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (ρ0 ρ1 : ℝ) (hρ0 : 0 < ρ0) (hρ1 : 0 < ρ1)
    (c0 c1 : ℂ) (hc0 : ‖c0‖ < 1 / 2) (hc1 : ‖c1‖ < 1 / 2)
    (hCirc0 : ρ0 ^ 2 + ‖c0‖ ^ 2 = 1 / 4) (hCirc1 : ρ1 ^ 2 + ‖c1‖ ^ 2 = 1 / 4)
    (hM0 : restrictToComp H hH c ((gBlk g 0 0)ᴴ * gBlk g 0 0) =
      ((1 / 2 : ℝ) : ℂ) • 1 + (ρ0 : ℂ) • Gtilde)
    (hC0 : restrictToComp H hH c ((gBlk g 0 0)ᴴ * gBlk g 1 0) = c0 • 1)
    (hM1 : restrictToComp H hH c ((gBlk g 0 1)ᴴ * gBlk g 0 1) =
      ((1 / 2 : ℝ) : ℂ) • 1 + (ρ1 : ℂ) • Gtilde)
    (hC1 : restrictToComp H hH c ((gBlk g 0 1)ᴴ * gBlk g 1 1) = c1 • 1) :
    False := by
  let J := {i : Qubit × B // compOf H hH i = c}
  let HJ := restrictH H hH c
  have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  let A0J : CMatrix (Qubit × B) J := fun k j => gBlk g 0 0 k j.1
  let C0J : CMatrix (Qubit × B) J := fun k j => gBlk g 1 0 k j.1
  let A1J : CMatrix (Qubit × B) J := fun k j => gBlk g 0 1 k j.1
  let C1J : CMatrix (Qubit × B) J := fun k j => gBlk g 1 1 k j.1
  have hSum0 : (gBlk g 0 0)ᴴ * gBlk g 0 0 + (gBlk g 1 0)ᴴ * gBlk g 1 0 = 1 := by
    simpa [Fin.sum_univ_two] using gBlk_col_gram_sum g hgl 0 0
  have hSum1 : (gBlk g 0 1)ᴴ * gBlk g 0 1 + (gBlk g 1 1)ᴴ * gBlk g 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using gBlk_col_gram_sum g hgl 1 1
  have hA0_gram : A0Jᴴ * A0J = ((1 / 2 : ℝ) : ℂ) • 1 + (ρ0 : ℂ) • Gtilde := by
    rw [← hM0]; ext i j; rfl
  have hC0_gram : C0Jᴴ * C0J = 1 - (((1 / 2 : ℝ) : ℂ) • 1 + (ρ0 : ℂ) • Gtilde) := by
    rw [← hM0]
    have hEq := eq_sub_of_add_eq' hSum0
    ext i j
    have h := congrFun (congrFun hEq i.1) j.1
    simpa [C0J, restrictToComp, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Matrix.one_apply, Subtype.coe_inj] using h
  have hAC0_gram : A0Jᴴ * C0J = c0 • 1 := by rw [← hC0]; ext i j; rfl
  have hA1_gram : A1Jᴴ * A1J = ((1 / 2 : ℝ) : ℂ) • 1 + (ρ1 : ℂ) • Gtilde := by
    rw [← hM1]; ext i j; rfl
  have hC1_gram : C1Jᴴ * C1J = 1 - (((1 / 2 : ℝ) : ℂ) • 1 + (ρ1 : ℂ) • Gtilde) := by
    rw [← hM1]
    have hEq := eq_sub_of_add_eq' hSum1
    ext i j
    have h := congrFun (congrFun hEq i.1) j.1
    simpa [C1J, restrictToComp, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Matrix.one_apply, Subtype.coe_inj] using h
  have hAC1_gram : A1Jᴴ * C1J = c1 • 1 := by rw [← hC1]; ext i j; rfl
  obtain ⟨V0, hV0_iso, _, hTS0⟩ := pure_slice_two_projector_of_strictB2 A0J C0J
    (((1 / 2 : ℝ) : ℂ) • 1 + (ρ0 : ℂ) • Gtilde) Gtilde ρ0 hρ0 c0 hc0 hCirc0 hG_herm hG_sq rfl
    hA0_gram hC0_gram hAC0_gram
  obtain ⟨V1, hV1_iso, _, hTS1⟩ := pure_slice_two_projector_of_strictB2 A1J C1J
    (((1 / 2 : ℝ) : ℂ) • 1 + (ρ1 : ℂ) • Gtilde) Gtilde ρ1 hρ1 c1 hc1 hCirc1 hG_herm hG_sq rfl
    hA1_gram hC1_gram hAC1_gram
  have hPopG : ∀ k : Qubit × B, ∃ (dk : J → ℝ) (ck : ℝ),
      let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
      let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
      (p0 : ℂ) • twoSliceBlock (Pp.mulVec (V0ᴴ.mulVec (coordVec k)))
          (Pm.mulVec (V0ᴴ.mulVec (coordVec k))) (((2 * ‖c0‖ : ℝ) : ℂ)) +
      (p1 : ℂ) • twoSliceBlock (Pp.mulVec (V1ᴴ.mulVec (coordVec k)))
          (Pm.mulVec (V1ᴴ.mulVec (coordVec k))) (((2 * ‖c1‖ : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (dk i : ℂ)) + (ck : ℂ) • Gtilde := by
    intro k
    obtain ⟨hPopEq, dM, cM, hDM⟩ :=
      localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern p0 p1 hMarg g hg k
    refine ⟨fun i => dM i.1 - cM * Δ' i, cM * δ, ?_⟩
    dsimp only
    have hw0 : (fun j : J => star (V0 k j)) = V0ᴴ.mulVec (coordVec k) := by
      ext j; simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, coordVec]
      rw [Finset.sum_eq_single k]; · simp
      · intro r _ hrk; simp [hrk]
      · intro h0; exact (h0 (Finset.mem_univ k)).elim
    have hw1 : (fun j : J => star (V1 k j)) = V1ᴴ.mulVec (coordVec k) := by
      ext j; simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, coordVec]
      rw [Finset.sum_eq_single k]; · simp
      · intro r _ hrk; simp [hrk]
      · intro h0; exact (h0 (Finset.mem_univ k)).elim
    rw [← hw0, ← hw1, ← hTS0 k, ← hTS1 k]
    ext i j
    have h1 := congrFun (congrFun hPopEq i.1) j.1
    rw [hDM] at h1
    have hLHS : ((p0 : ℂ) • (ketBra (fun j => star (A0J k j)) (fun j => star (A0J k j)) +
          ketBra (fun j => star (C0J k j)) (fun j => star (C0J k j))) +
        (p1 : ℂ) • (ketBra (fun j => star (A1J k j)) (fun j => star (A1J k j)) +
          ketBra (fun j => star (C1J k j)) (fun j => star (C1J k j)))) i j =
        (Matrix.diagonal (fun x => (dM x : ℂ)) + (cM : ℂ) • H) i.1 j.1 := h1.symm
    rw [hLHS, hG_eq]
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      restrictH, restrictToComp]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, hDiag i.1, mul_zero, add_zero, zero_add]
      push_cast; field_simp [hδc]; ring
    · have hij' : i.1 ≠ j.1 := fun h0 => hij (Subtype.ext h0)
      simp only [hij, hij', ↓reduceIte, zero_add, add_zero]
      push_cast; field_simp [hδc]
  choose dk ck hPopAll using hPopG
  have hγ0 : ‖(((2 * ‖c0‖ : ℝ) : ℂ))‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have hγ1 : ‖(((2 * ‖c1‖ : ℝ) : ℂ))‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  exact mixed_population_kernel_kill_rank_ge3_fullM HJ (restrictH_isConnectedGraph H hH c)
    (fun i => (Δ' i : ℂ)) (δ : ℂ) (Complex.ofReal_ne_zero.mpr hδ) Gtilde hG_eq hG_herm hG_sq
    hG_off p0 p1 hp0 hp1 hpSum V0 V1 hV0_iso hV1_iso
    (((2 * ‖c0‖ : ℝ) : ℂ)) (((2 * ‖c1‖ : ℝ) : ℂ)) hγ0 hγ1 dk ck hPopAll hMaxRank

/-- **Direct `QuantumContext B` → `B2R3` Boundary B1 Mixed-`ω` Dispatch:** -/
theorem ctx_r3_boundaryB1_mixed_kill {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (_F : R3BlockFamily (Qubit × B) H (-1))
    (c : GraphComp H hH)
    (Δ' : {i : Qubit × B // compOf H hH i = c} → ℝ) (δ : ℝ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix {i : Qubit × B // compOf H hH i = c} {i : Qubit × B // compOf H hH i = c})
    (hG_eq : Gtilde = ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun i => (Δ' i : ℂ))))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hG_off : ∃ i j, i ≠ j ∧ Gtilde i j ≠ 0)
    (hMaxRank : 3 ≤ Module.finrank ℂ (eigSubmodule Gtilde 1) ∨
      3 ≤ Module.finrank ℂ (eigSubmodule Gtilde (-1)))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMarg : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (ρ0 ρ1 : ℝ) (hρ0 : 0 < ρ0) (hρ1 : 0 < ρ1)
    (c0 c1 : ℂ) (hc0 : ‖c0‖ < 1 / 2) (hc1 : ‖c1‖ < 1 / 2)
    (hCirc0 : ρ0 ^ 2 + ‖c0‖ ^ 2 = 1 / 4) (hCirc1 : ρ1 ^ 2 + ‖c1‖ ^ 2 = 1 / 4)
    (hM0 : restrictToComp H hH c ((gBlk g 0 0)ᴴ * gBlk g 0 0) =
      ((1 / 2 : ℝ) : ℂ) • 1 + (ρ0 : ℂ) • Gtilde)
    (hC0 : restrictToComp H hH c ((gBlk g 0 0)ᴴ * gBlk g 1 0) = c0 • 1)
    (hM1 : restrictToComp H hH c ((gBlk g 0 1)ᴴ * gBlk g 0 1) =
      ((1 / 2 : ℝ) : ℂ) • 1 + (ρ1 : ℂ) • Gtilde)
    (hC1 : restrictToComp H hH c ((gBlk g 0 1)ᴴ * gBlk g 1 1) = c1 • 1) :
    False :=
  ctx_mixed_diagA_rank_ge3_kill ctx H hH hDiag hNe hKern c Δ' δ hδ Gtilde hG_eq hG_herm hG_sq
    hG_off hMaxRank p0 p1 hp0 hp1 hpSum hMarg g hg ρ0 ρ1 hρ0 hρ1 c0 c1 hc0 hc1 hCirc0 hCirc1
    hM0 hC0 hM1 hC1

end UnitarySchurSquareAndComponentKills

/-! ### Section 4: General Weighted Signed-`C_4` (Arbitrary `(cs, sn) ∈ S¹`), Bipartite Classification, Non-Bipartite Odd-Cycle Kill, & `g_A * k_A` Group Lift -/

section WeightedSignedC4AndGroupLiftDispatch

private def cInvSqrt2 : ℂ := (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)

private lemma cInvSqrt2_star : star cInvSqrt2 = cInvSqrt2 := by
  simp [cInvSqrt2]

private lemma cInvSqrt2_sq : cInvSqrt2 * cInvSqrt2 = (1 / 2 : ℂ) := by
  simp only [cInvSqrt2, ← Complex.ofReal_mul]
  have h : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [h]; norm_num

private lemma cInvSqrt2_pow2 : cInvSqrt2 ^ 2 = (1 / 2 : ℂ) := by
  rw [sq, cInvSqrt2_sq]

/-- **General Weighted Signed-`C_4` Hamiltonian (`cs² + sn² = 1, cs ≠ 0, sn ≠ 0`):**
In bipartite ordering `(0, 1 | 2, 3)`, `H_{cs, sn} = [[0, R], [Rᵀ, 0]]` with
`R = [[cs, sn], [-sn, cs]] ∈ SO(2)` (covering unequal edge weights such as `cs = 3/5, sn = 4/5`!). -/
def weightedSignedC4H (cs sn : ℝ) : CMatrix (Fin 4) (Fin 4) :=
  fun i j => match i.1, j.1 with
    | 0, 2 => (cs : ℂ) | 0, 3 => (sn : ℂ)
    | 1, 2 => -(sn : ℂ) | 1, 3 => (cs : ℂ)
    | 2, 0 => (cs : ℂ) | 2, 1 => -(sn : ℂ)
    | 3, 0 => (sn : ℂ) | 3, 1 => (cs : ℂ)
    | _, _ => 0

/-- Bipartite diagonal sign involution `Z_bip = diag(1, 1, -1, -1)` in `(0, 1 | 2, 3)` ordering. -/
def weightedSignedC4Zbip : CMatrix (Fin 4) (Fin 4) :=
  Matrix.diagonal ![1, 1, -1, -1]

/-- Real orthogonal diagonalizer `Q_{cs, sn} = (1/√2) [[I, I], [Rᵀ, -Rᵀ]]` of `weightedSignedC4H cs sn`. -/
def weightedSignedC4Q (cs sn : ℝ) : CMatrix (Fin 4) (Fin 4) :=
  cInvSqrt2 • (fun i j : Fin 4 => match i.1, j.1 with
    | 0, 0 => 1 | 0, 2 => 1
    | 1, 1 => 1 | 1, 3 => 1
    | 2, 0 => (cs : ℂ) | 2, 1 => -(sn : ℂ) | 2, 2 => -(cs : ℂ) | 2, 3 => (sn : ℂ)
    | 3, 0 => (sn : ℂ) | 3, 1 => (cs : ℂ) | 3, 2 => -(sn : ℂ) | 3, 3 => -(cs : ℂ)
    | _, _ => 0 : CMatrix (Fin 4) (Fin 4))

/-- Spectral projectors `P_0 = (1/2)(1 + H_{cs, sn})`, `P_1 = (1/2)(1 - H_{cs, sn})`. -/
def weightedSignedC4P (cs sn : ℝ) (s : Qubit) : CMatrix (Fin 4) (Fin 4) :=
  if s = 0 then ((1 / 2 : ℝ) : ℂ) • (1 + weightedSignedC4H cs sn)
  else ((1 / 2 : ℝ) : ℂ) • (1 - weightedSignedC4H cs sn)

/-- Shadow subspace `L_{cs, sn} := D_4(ℂ) ⊕ ℂ H_{cs, sn}`. -/
def InWeightedSignedC4L (cs sn : ℝ) (M : CMatrix (Fin 4) (Fin 4)) : Prop :=
  ∃ (d : Fin 4 → ℂ) (c : ℂ), M = Matrix.diagonal d + c • weightedSignedC4H cs sn

theorem weightedSignedC4H_herm (cs sn : ℝ) : (weightedSignedC4H cs sn).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weightedSignedC4H, Matrix.conjTranspose_apply]

theorem weightedSignedC4H_sq (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) :
    weightedSignedC4H cs sn * weightedSignedC4H cs sn = 1 := by
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp [weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
    try linear_combination hcsC
    try ring)

theorem weightedSignedC4P_herm (cs sn : ℝ) (s : Qubit) :
    (weightedSignedC4P cs sn s).IsHermitian := by
  rw [Matrix.IsHermitian]
  fin_cases s <;>
    simp [weightedSignedC4P, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_sub, (weightedSignedC4H_herm cs sn).eq]

theorem weightedSignedC4P_idem (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (s : Qubit) :
    weightedSignedC4P cs sn s * weightedSignedC4P cs sn s = weightedSignedC4P cs sn s := by
  have hsq := weightedSignedC4H_sq cs sn hcs
  fin_cases s
  · change (((1 / 2 : ℝ) : ℂ) • (1 + weightedSignedC4H cs sn)) *
        (((1 / 2 : ℝ) : ℂ) • (1 + weightedSignedC4H cs sn)) =
        ((1 / 2 : ℝ) : ℂ) • (1 + weightedSignedC4H cs sn)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, hsq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  · change (((1 / 2 : ℝ) : ℂ) • (1 - weightedSignedC4H cs sn)) *
        (((1 / 2 : ℝ) : ℂ) • (1 - weightedSignedC4H cs sn)) =
        ((1 / 2 : ℝ) : ℂ) • (1 - weightedSignedC4H cs sn)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hsq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring

theorem weightedSignedC4P_orth (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (s t : Qubit) (hst : s ≠ t) :
    weightedSignedC4P cs sn s * weightedSignedC4P cs sn t = 0 := by
  have hsq := weightedSignedC4H_sq cs sn hcs
  fin_cases s <;> fin_cases t
  · exact (hst rfl).elim
  · change (((1 / 2 : ℝ) : ℂ) • (1 + weightedSignedC4H cs sn)) *
        (((1 / 2 : ℝ) : ℂ) • (1 - weightedSignedC4H cs sn)) = 0
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hsq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  · change (((1 / 2 : ℝ) : ℂ) • (1 - weightedSignedC4H cs sn)) *
        (((1 / 2 : ℝ) : ℂ) • (1 + weightedSignedC4H cs sn)) = 0
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, hsq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  · exact (hst rfl).elim

theorem weightedSignedC4P_sum (cs sn : ℝ) :
    weightedSignedC4P cs sn 0 + weightedSignedC4P cs sn 1 = 1 := by
  ext i j
  simp only [weightedSignedC4P, ↓reduceIte, one_ne_zero, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  push_cast; ring

theorem weightedSignedC4Q_unitary_left (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) :
    (weightedSignedC4Q cs sn)ᴴ * weightedSignedC4Q cs sn = 1 := by
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp [weightedSignedC4Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      cInvSqrt2_star]
    try ring_nf
    try simp only [cInvSqrt2_pow2]
    try linear_combination (1 / 2 : ℂ) * hcsC
    try linear_combination -(1 / 2 : ℂ) * hcsC)

theorem weightedSignedC4Q_unitary_right (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) :
    weightedSignedC4Q cs sn * (weightedSignedC4Q cs sn)ᴴ = 1 :=
  mul_eq_one_comm.mp (weightedSignedC4Q_unitary_left cs sn hcs)

theorem weightedSignedC4Q_diag_H (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) :
    (weightedSignedC4Q cs sn)ᴴ * weightedSignedC4H cs sn * weightedSignedC4Q cs sn =
      block4C 1 0 0 (-1) := by
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp [weightedSignedC4Q, weightedSignedC4H, block4C, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, cInvSqrt2_star]
    try ring_nf
    try simp only [cInvSqrt2_pow2]
    try linear_combination hcsC
    try linear_combination -hcsC)

theorem weightedSignedC4Q_diag_Zbip (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) :
    (weightedSignedC4Q cs sn)ᴴ * weightedSignedC4Zbip * weightedSignedC4Q cs sn =
      block4C 0 1 1 0 := by
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp [weightedSignedC4Q, weightedSignedC4Zbip, block4C, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_four, cInvSqrt2_star]
    try ring_nf
    try simp only [cInvSqrt2_pow2]
    try linear_combination (1 / 2 : ℂ) * hcsC
    try linear_combination -(1 / 2 : ℂ) * hcsC)

/-- **Weighted Lemma D (`Q`-Basis Block Symmetry for Arbitrary `(cs, sn)`):**
For EVERY `M ∈ InWeightedSignedC4L cs sn`, `Qᴴ * M * Q` has symmetric `(+,+)`, `(-,-)`, and
`(+,-) = (-,+)` blocks (independent of edge weight ratio `cs / sn`!). -/
theorem weightedSignedC4_Q_basis_blocks_symmetric (cs sn : ℝ) (_hcs : cs ^ 2 + sn ^ 2 = 1)
    (M : CMatrix (Fin 4) (Fin 4)) (hL : InWeightedSignedC4L cs sn M) :
    let MQ := (weightedSignedC4Q cs sn)ᴴ * M * weightedSignedC4Q cs sn
    MQ 0 1 = MQ 1 0 ∧ MQ 2 3 = MQ 3 2 ∧ MQ 0 3 = MQ 1 2 ∧ MQ 2 1 = MQ 3 0 ∧
    MQ 0 2 = MQ 2 0 ∧ MQ 1 3 = MQ 3 1 ∧ MQ 0 3 = MQ 3 0 ∧ MQ 1 2 = MQ 2 1 := by
  rcases hL with ⟨d, c, rfl⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [weightedSignedC4Q, weightedSignedC4H, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, cInvSqrt2_star]; ring)

/-- **Weighted Lemma B (`Q`-Basis Anticommutant in `L_{cs, sn}` for Arbitrary `cs ≠ 0, sn ≠ 0`):**
If `Q * block4C 0 X Y 0 * Qᴴ ∈ InWeightedSignedC4L cs sn`, then `∃ lam, X = lam • 1 ∧ Y = lam • 1`!
(Holds identically for ALL unequal edge weights, including `cs = 3/5, sn = 4/5`!) -/
theorem weightedSignedC4_lemmaB_blk (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1)
    (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (X Y : CMatrix Qubit Qubit)
    (hL : InWeightedSignedC4L cs sn
      (weightedSignedC4Q cs sn * block4C 0 X Y 0 * (weightedSignedC4Q cs sn)ᴴ)) :
    ∃ lam : ℂ, X = lam • (1 : CMatrix Qubit Qubit) ∧ Y = lam • (1 : CMatrix Qubit Qubit) := by
  rcases hL with ⟨d, c, hEq⟩
  have hQeq : block4C 0 X Y 0 =
      (weightedSignedC4Q cs sn)ᴴ * (Matrix.diagonal d + c • weightedSignedC4H cs sn) *
        weightedSignedC4Q cs sn := by
    rw [← hEq]
    calc block4C 0 X Y 0
        = ((weightedSignedC4Q cs sn)ᴴ * weightedSignedC4Q cs sn) * block4C 0 X Y 0 *
            ((weightedSignedC4Q cs sn)ᴴ * weightedSignedC4Q cs sn) := by
          rw [weightedSignedC4Q_unitary_left cs sn hcs, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have h00 := congrFun (congrFun hQeq 0) 0
  have h11 := congrFun (congrFun hQeq 1) 1
  have h01 := congrFun (congrFun hQeq 0) 1
  have h22 := congrFun (congrFun hQeq 2) 2
  have h33 := congrFun (congrFun hQeq 3) 3
  simp [weightedSignedC4Q, weightedSignedC4H, block4C, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_four, cInvSqrt2_star] at h00 h11 h01 h22 h33
  ring_nf at h00 h11 h01 h22 h33
  simp only [cInvSqrt2_pow2] at h00 h11 h01 h22 h33
  -- From `h01`: `(1/2) * cs * sn * (d 3 - d 2) = 0`, so `d 2 = d 3`!
  have hd23 : d 2 = d 3 := by
    have h1 : (cs : ℂ) * (sn : ℂ) * (d 3 - d 2) = 0 := by linear_combination -2 * h01
    have hcsn : (cs : ℂ) * (sn : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hcs_ne) (Complex.ofReal_ne_zero.mpr hsn_ne)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hcsn)).symm
  -- From `h00 - h22`: `c = 0`, and `h00 + h22` gives `d 0 = -d 3`, `h11 + h33` gives `d 1 = -d 3`!
  have hc0 : c = 0 := by
    linear_combination (h22 - h00) / 2 - c * hcsC
  have hd0 : d 0 = -d 3 := by
    rw [hd23, hc0] at h00
    linear_combination -2 * h00 - d 3 * hcsC
  have hd1 : d 1 = -d 3 := by
    rw [hd23, hc0] at h11
    linear_combination -2 * h11 - d 3 * hcsC
  have hDiagEq : Matrix.diagonal d + c • weightedSignedC4H cs sn = (-d 3) • weightedSignedC4Zbip := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weightedSignedC4Zbip, hc0, hd0, hd1, hd23]
  rw [hDiagEq, Matrix.mul_smul, Matrix.smul_mul, weightedSignedC4Q_diag_Zbip cs sn hcs,
    block4C_smul] at hQeq
  refine ⟨-d 3, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j
    · simpa [block4C] using congrFun (congrFun hQeq 0) 2
    · simpa [block4C] using congrFun (congrFun hQeq 0) 3
    · simpa [block4C] using congrFun (congrFun hQeq 1) 2
    · simpa [block4C] using congrFun (congrFun hQeq 1) 3
  · ext i j; fin_cases i <;> fin_cases j
    · simpa [block4C] using congrFun (congrFun hQeq 2) 0
    · simpa [block4C] using congrFun (congrFun hQeq 2) 1
    · simpa [block4C] using congrFun (congrFun hQeq 3) 0
    · simpa [block4C] using congrFun (congrFun hQeq 3) 1

/-- **Weighted 3-Vector Real Quadratic Rigidity (`weighted_real_3vec_quad_zero_unitary_forces_Y2`):**
For ANY `cs ≠ 0, sn ≠ 0`, any Hermitian unitary `Q = U₂ᴴ Y₂ U₂` whose quadratic form vanishes on
just the 3 real vectors `(1, 0), (0, 1), (cs, -sn)` MUST satisfy `U₂ᴴ Y₂ U₂ = ± Y₂`! -/
theorem weighted_real_3vec_quad_zero_unitary_forces_Y2 (cs sn : ℝ) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (U2 : CMatrix Qubit Qubit) (hUl : U2ᴴ * U2 = 1) (hUr : U2 * U2ᴴ = 1)
    (h10 : (U2ᴴ * yGate2 * U2) 0 0 = 0)
    (h01 : (U2ᴴ * yGate2 * U2) 1 1 = 0)
    (h2 : ((cs : ℂ) * (cs : ℂ)) * (U2ᴴ * yGate2 * U2) 0 0 -
          ((cs : ℂ) * (sn : ℂ)) * ((U2ᴴ * yGate2 * U2) 0 1 + (U2ᴴ * yGate2 * U2) 1 0) +
          ((sn : ℂ) * (sn : ℂ)) * (U2ᴴ * yGate2 * U2) 1 1 = 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ U2ᴴ * yGate2 * U2 = (s : ℂ) • yGate2 := by
  let Q := U2ᴴ * yGate2 * U2
  have hSkew : Q 0 1 + Q 1 0 = 0 := by
    have h1 : -((cs : ℂ) * (sn : ℂ)) * (Q 0 1 + Q 1 0) = 0 := by
      change -((cs : ℂ) * (sn : ℂ)) * ((U2ᴴ * yGate2 * U2) 0 1 + (U2ᴴ * yGate2 * U2) 1 0) = 0
      linear_combination h2 - ((cs : ℂ) * (cs : ℂ)) * h10 - ((sn : ℂ) * (sn : ℂ)) * h01
    have hcsn : -((cs : ℂ) * (sn : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hcs_ne) (Complex.ofReal_ne_zero.mpr hsn_ne))
    exact (mul_eq_zero.mp h1).resolve_left hcsn
  have hQ_eq : Q = (Complex.I * Q 0 1) • yGate2 := by
    apply real_4vec_quad_zero_forces_skew Q h10 h01
    · linear_combination h10 + h01 + hSkew
    · linear_combination h10 + h01 - hSkew
  let lam : ℂ := Complex.I * Q 0 1
  have hQ_sq : Q * Q = 1 := by
    calc Q * Q = U2ᴴ * yGate2 * (U2 * U2ᴴ) * yGate2 * U2 := by simp only [Q, Matrix.mul_assoc]
      _ = U2ᴴ * (yGate2 * yGate2) * U2 := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [yGate2_sq, Matrix.mul_one, hUl]
  have hLam_sq : lam * lam = 1 := by
    have h := congrFun (congrFun hQ_sq 0) 0
    rw [hQ_eq] at h
    simp only [Matrix.smul_mul, Matrix.mul_smul, yGate2_sq, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    exact h
  have hLam_pm : lam = 1 ∨ lam = -1 := by
    have hF : (lam - 1) * (lam + 1) = 0 := by linear_combination hLam_sq
    rcases mul_eq_zero.mp hF with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  rcases hLam_pm with h1 | h1
  · exact ⟨1, Or.inl rfl, by simpa [lam, h1] using hQ_eq⟩
  · exact ⟨-1, Or.inr rfl, by simpa [lam, h1] using hQ_eq⟩

/-- **Weighted Structure II Bipartite 4-Equation Kill (Arbitrary `cs ≠ 0, sn ≠ 0, cs² + sn² = 1`):**
Generalizes `signedC4_structII_bipartite_4eq_false` to arbitrary weighted signed-`C_4` `H_{cs, sn}`
via the exact algebraic identity `L₁ L₂ - R₁ R₂ = 2 * cs * sn * (c * star d + star c * d) = 0`! -/
theorem weightedSignedC4_structII_bipartite_4eq_false
    (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (a b c d lp lm : ℂ)
    (hu_r1 : a * star a + b * star b = 1)
    (_hu_r2 : c * star c + d * star d = 1)
    (hu_c1 : a * star a + c * star c = 1)
    (hu_c2 : b * star b + d * star d = 1)
    (hu_orth : a * star b + c * star d = 0)
    (hlp : lp * star lp = 1) (hlm : lm * star lm = 1)
    (heq1 : a * star c + lp * (star a * c) = 0)
    (heq2 : (a * star d + b * star c) + lp * (star a * d + star b * c) = 0)
    (heq3 : a * star d + star lp * (b * star c) = 0)
    (heq4 : ((cs : ℂ) * c + (sn : ℂ) * d) * (-(sn : ℂ) * star a + (cs : ℂ) * star b) +
      star lm * ((-(sn : ℂ) * c + (cs : ℂ) * d) * ((cs : ℂ) * star a + (sn : ℂ) * star b)) = 0) :
    False := by
  have hcsC : (cs : ℂ) * (cs : ℂ) + (sn : ℂ) * (sn : ℂ) = 1 := by
    have h : cs * cs + sn * sn = 1 := by nlinarith
    exact_mod_cast h
  have hEq3_sq : (a * star a) * (d * star d) = (b * star b) * (c * star c) := by
    have h1 : a * star d = -(star lp * (b * star c)) := by linear_combination heq3
    have hProd : (a * star d) * star (a * star d) =
        (-(star lp * (b * star c))) * star (-(star lp * (b * star c))) := by rw [h1]
    simp only [star_neg, star_mul, star_star] at hProd
    calc (a * star a) * (d * star d)
        = (a * star d) * (d * star a) := by ring
      _ = (-(star lp * (b * star c))) * -(c * star b * lp) := hProd
      _ = (lp * star lp) * ((b * star b) * (c * star c)) := by ring
      _ = (b * star b) * (c * star c) := by rw [hlp, one_mul]
  have hNormHalf : a * star a = 1 / 2 ∧ b * star b = 1 / 2 ∧
      c * star c = 1 / 2 ∧ d * star d = 1 / 2 := by
    have ha_eq_d : a * star a = d * star d := by linear_combination hu_r1 - hu_c2
    have hb_eq_c : b * star b = c * star c := by linear_combination hu_r1 - hu_c1
    have hDiff : (a * star a - b * star b) * (a * star a + b * star b) = 0 := by
      rw [ha_eq_d, hb_eq_c] at hEq3_sq
      linear_combination hEq3_sq + (a * star a + d * star d) * ha_eq_d - (b * star b + c * star c) * hb_eq_c
    rw [hu_r1, mul_one] at hDiff
    refine ⟨by linear_combination (hu_r1 + hDiff) / 2,
            by linear_combination (hu_r1 - hDiff) / 2,
            by linear_combination (hu_r1 - hDiff) / 2 - hb_eq_c,
            by linear_combination (hu_r1 + hDiff) / 2 - ha_eq_d⟩
  have hOrth_conj : star a * b + star c * d = 0 := by
    have h := congrArg star hu_orth
    simp only [star_add, star_mul, star_star, star_zero] at h
    linear_combination h
  have hSumZero : c * star d + star c * d = 0 := by
    let lhs := ((cs : ℂ) * c + (sn : ℂ) * d) * (-(sn : ℂ) * star a + (cs : ℂ) * star b)
    let rhs := -(star lm * ((-(sn : ℂ) * c + (cs : ℂ) * d) * ((cs : ℂ) * star a + (sn : ℂ) * star b)))
    have h1 : lhs = rhs := by linear_combination heq4
    have hProd : lhs * star lhs = rhs * star rhs := by rw [h1]
    simp only [lhs, rhs, star_neg, star_mul, star_add, Complex.star_def, Complex.conj_conj,
      Complex.conj_ofReal] at hProd
    let s0 : ℂ := c * star d + star c * d
    have hL1 : ((cs : ℂ) * c + (sn : ℂ) * d) * ((cs : ℂ) * star c + (sn : ℂ) * star d) =
        1 / 2 + (cs : ℂ) * (sn : ℂ) * s0 := by
      linear_combination (cs : ℂ) * (cs : ℂ) * hNormHalf.2.2.1 + (sn : ℂ) * (sn : ℂ) * hNormHalf.2.2.2 +
        (1 / 2 : ℂ) * hcsC
    have hL2 : (-(sn : ℂ) * star a + (cs : ℂ) * star b) * (-(sn : ℂ) * a + (cs : ℂ) * b) =
        1 / 2 + (cs : ℂ) * (sn : ℂ) * s0 := by
      linear_combination (sn : ℂ) * (sn : ℂ) * hNormHalf.1 + (cs : ℂ) * (cs : ℂ) * hNormHalf.2.1 -
        (cs : ℂ) * (sn : ℂ) * hu_orth - (cs : ℂ) * (sn : ℂ) * hOrth_conj + (1 / 2 : ℂ) * hcsC
    have hR1 : (-(sn : ℂ) * c + (cs : ℂ) * d) * (-(sn : ℂ) * star c + (cs : ℂ) * star d) =
        1 / 2 - (cs : ℂ) * (sn : ℂ) * s0 := by
      linear_combination (sn : ℂ) * (sn : ℂ) * hNormHalf.2.2.1 + (cs : ℂ) * (cs : ℂ) * hNormHalf.2.2.2 +
        (1 / 2 : ℂ) * hcsC
    have hR2 : ((cs : ℂ) * star a + (sn : ℂ) * star b) * ((cs : ℂ) * a + (sn : ℂ) * b) =
        1 / 2 - (cs : ℂ) * (sn : ℂ) * s0 := by
      linear_combination (cs : ℂ) * (cs : ℂ) * hNormHalf.1 + (sn : ℂ) * (sn : ℂ) * hNormHalf.2.1 +
        (cs : ℂ) * (sn : ℂ) * hu_orth + (cs : ℂ) * (sn : ℂ) * hOrth_conj + (1 / 2 : ℂ) * hcsC
    have hL_fac : ((cs : ℂ) * c + (sn : ℂ) * d) * (-(sn : ℂ) * (starRingEnd ℂ) a + (cs : ℂ) * (starRingEnd ℂ) b) *
        ((-(sn : ℂ) * a + (cs : ℂ) * b) * ((starRingEnd ℂ) c * (cs : ℂ) + (starRingEnd ℂ) d * (sn : ℂ))) =
        (1 / 2 + (cs : ℂ) * (sn : ℂ) * s0) * (1 / 2 + (cs : ℂ) * (sn : ℂ) * s0) := by
      calc _ = (((cs : ℂ) * c + (sn : ℂ) * d) * ((cs : ℂ) * star c + (sn : ℂ) * star d)) *
              ((-(sn : ℂ) * star a + (cs : ℂ) * star b) * (-(sn : ℂ) * a + (cs : ℂ) * b)) := by
            simp only [Complex.star_def]; ring
        _ = (1 / 2 + (cs : ℂ) * (sn : ℂ) * s0) * (1 / 2 + (cs : ℂ) * (sn : ℂ) * s0) := by
            rw [hL1, hL2]
    have hR_fac : -((starRingEnd ℂ) lm * ((-(sn : ℂ) * c + (cs : ℂ) * d) * ((cs : ℂ) * (starRingEnd ℂ) a + (sn : ℂ) * (starRingEnd ℂ) b))) *
        -(((cs : ℂ) * a + (sn : ℂ) * b) * ((starRingEnd ℂ) c * -(sn : ℂ) + (starRingEnd ℂ) d * (cs : ℂ)) * lm) =
        (1 / 2 - (cs : ℂ) * (sn : ℂ) * s0) * (1 / 2 - (cs : ℂ) * (sn : ℂ) * s0) := by
      calc _ = (lm * star lm) *
              (((-(sn : ℂ) * c + (cs : ℂ) * d) * (-(sn : ℂ) * star c + (cs : ℂ) * star d)) *
               (((cs : ℂ) * star a + (sn : ℂ) * star b) * ((cs : ℂ) * a + (sn : ℂ) * b))) := by
            simp only [Complex.star_def]; ring
        _ = (1 / 2 - (cs : ℂ) * (sn : ℂ) * s0) * (1 / 2 - (cs : ℂ) * (sn : ℂ) * s0) := by
            rw [hlm, one_mul, hR1, hR2]
    have hEqProd : (1 / 2 + (cs : ℂ) * (sn : ℂ) * s0) * (1 / 2 + (cs : ℂ) * (sn : ℂ) * s0) =
        (1 / 2 - (cs : ℂ) * (sn : ℂ) * s0) * (1 / 2 - (cs : ℂ) * (sn : ℂ) * s0) := by
      rw [← hL_fac, ← hR_fac]
      linear_combination hProd
    have hScaled : (2 * (cs : ℂ) * (sn : ℂ)) * s0 = 0 := by linear_combination hEqProd
    have hPref : (2 : ℂ) * (cs : ℂ) * (sn : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hcs_ne))
        (Complex.ofReal_ne_zero.mpr hsn_ne)
    exact (mul_eq_zero.mp hScaled).resolve_left hPref
  have hDiffZero : c * star d - star c * d = 0 := by
    have hComb : (a * star d + b * star c) * (star a * c) -
        (star a * d + star b * c) * (a * star c) = 0 := by
      linear_combination (star a * c) * heq2 - (star a * d + star b * c) * heq1
    linear_combination hComb
      - (c * star d - star c * d) * hNormHalf.1
      - (star a * b - a * star b) * hNormHalf.2.2.1
      - (1 / 2 : ℂ) * hOrth_conj + (1 / 2 : ℂ) * hu_orth
  have hcd0 : c * star d = 0 := by linear_combination (hSumZero + hDiffZero) / 2
  have hProd0 : (c * star c) * (d * star d) = 0 := by
    calc (c * star c) * (d * star d) = (c * star d) * (star c * d) := by ring
      _ = 0 := by rw [hcd0, zero_mul]
  rw [hNormHalf.2.2.1, hNormHalf.2.2.2] at hProd0
  norm_num at hProd0

/-- **Weighted Lemma A (Commutant in `L_{cs, sn}`):**
Any `M ∈ InWeightedSignedC4L cs sn` commuting with `weightedSignedC4H cs sn` (for `cs ≠ 0, sn ≠ 0`)
is a linear combination `α • P_0 + β • P_1`! -/
theorem weightedSignedC4_commutant_in_L (cs sn : ℝ) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (M : CMatrix (Fin 4) (Fin 4)) (hL : InWeightedSignedC4L cs sn M)
    (hComm : M * weightedSignedC4H cs sn = weightedSignedC4H cs sn * M) :
    ∃ α β : ℂ, M = α • weightedSignedC4P cs sn 0 + β • weightedSignedC4P cs sn 1 := by
  rcases hL with ⟨d, c, rfl⟩
  have hD : Matrix.diagonal d * weightedSignedC4H cs sn =
      weightedSignedC4H cs sn * Matrix.diagonal d := by
    have h1 := hComm
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul] at h1
    exact add_right_cancel h1
  have hcsC : (cs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcs_ne
  have hsnC : (sn : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsn_ne
  have hd02 : d 0 = d 2 := by
    have h := congrFun (congrFun hD 0) 2
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, weightedSignedC4H] at h
    exact mul_right_cancel₀ hcsC (by linear_combination h)
  have hd03 : d 0 = d 3 := by
    have h := congrFun (congrFun hD 0) 3
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, weightedSignedC4H] at h
    exact mul_right_cancel₀ hsnC (by linear_combination h)
  have hd13 : d 1 = d 3 := by
    have h := congrFun (congrFun hD 1) 3
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, weightedSignedC4H] at h
    exact mul_right_cancel₀ hcsC (by linear_combination h)
  refine ⟨d 0 + c, d 0 - c, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [weightedSignedC4P, weightedSignedC4H, ← hd02, ← hd03, hd13]; try ring)

/-- **Weighted Structure II Adjacent-Partition Kill (`{0,2}|{1,3}` and `{0,3}|{1,2}`):**
For arbitrary `cs ≠ 0, sn ≠ 0` (`cs² + sn² = 1`), BOTH adjacent 2+2 partitions of `weightedSignedC4H cs sn`
are killed unconditionally by `MAT(g^2)`! Together with `weightedSignedC4_structII_bipartite_4eq_false`
(killing `{0,1}|{2,3}`), ALL THREE 2+2 Structure II partitions are unconditionally killed for every `(cs, sn)`! -/
theorem weightedSignedC4_structII_adjacent_false (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1)
    (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (V0 : CMatrix (Fin 4) (Fin 4)) (_hV0_l : V0ᴴ * V0 = 1) (_hV0_r : V0 * V0ᴴ = 1)
    (inKp : Fin 4 → Bool)
    (hAdj : (inKp 0 = true ∧ inKp 2 = true) ∨ (inKp 0 = true ∧ inKp 3 = true))
    (hProj : V0 * weightedSignedC4P cs sn 0 * V0ᴴ =
      Matrix.diagonal (fun i => if inKp i then (1 : ℂ) else 0))
    (hL : InWeightedSignedC4L cs sn
      (weightedSignedC4P cs sn 0 * (V0ᴴ * weightedSignedC4H cs sn * V0) * weightedSignedC4P cs sn 0 -
       weightedSignedC4P cs sn 1 * (V0ᴴ * weightedSignedC4H cs sn * V0) * weightedSignedC4P cs sn 1)) :
    False := by
  let MV := V0ᴴ * weightedSignedC4H cs sn * V0
  let X := weightedSignedC4P cs sn 0 * MV * weightedSignedC4P cs sn 0 -
      weightedSignedC4P cs sn 1 * MV * weightedSignedC4P cs sn 1
  have hPH0 : weightedSignedC4P cs sn 0 * weightedSignedC4H cs sn = weightedSignedC4P cs sn 0 := by
    have hsq := weightedSignedC4H_sq cs sn hcs
    simp only [weightedSignedC4P, ↓reduceIte, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hsq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hHP0 : weightedSignedC4H cs sn * weightedSignedC4P cs sn 0 = weightedSignedC4P cs sn 0 := by
    have hsq := weightedSignedC4H_sq cs sn hcs
    simp only [weightedSignedC4P, ↓reduceIte, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hsq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hPH1 : weightedSignedC4P cs sn 1 * weightedSignedC4H cs sn = -weightedSignedC4P cs sn 1 := by
    have hsq := weightedSignedC4H_sq cs sn hcs
    simp only [weightedSignedC4P, one_ne_zero, ↓reduceIte, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hsq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hHP1 : weightedSignedC4H cs sn * weightedSignedC4P cs sn 1 = -weightedSignedC4P cs sn 1 := by
    have hsq := weightedSignedC4H_sq cs sn hcs
    simp only [weightedSignedC4P, one_ne_zero, ↓reduceIte, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hsq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hComm : X * weightedSignedC4H cs sn = weightedSignedC4H cs sn * X := by
    simp only [X, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hPH0, hPH1]
    have hL1 : weightedSignedC4H cs sn * (weightedSignedC4P cs sn 0 * (MV * weightedSignedC4P cs sn 0)) =
        weightedSignedC4P cs sn 0 * (MV * weightedSignedC4P cs sn 0) := by
      rw [← Matrix.mul_assoc, hHP0]
    have hL2 : weightedSignedC4H cs sn * (weightedSignedC4P cs sn 1 * (MV * weightedSignedC4P cs sn 1)) =
        -(weightedSignedC4P cs sn 1 * (MV * weightedSignedC4P cs sn 1)) := by
      rw [← Matrix.mul_assoc, hHP1, Matrix.neg_mul]
    rw [hL1, hL2, Matrix.mul_neg, Matrix.mul_neg]
  obtain ⟨α, β, hX_eq⟩ := weightedSignedC4_commutant_in_L cs sn hcs_ne hsn_ne X hL hComm
  have hP0MV : weightedSignedC4P cs sn 0 * MV * weightedSignedC4P cs sn 0 =
      α • weightedSignedC4P cs sn 0 := by
    have h1 := congrArg (fun Y => weightedSignedC4P cs sn 0 * Y * weightedSignedC4P cs sn 0) hX_eq
    dsimp only at h1
    have hL1 : weightedSignedC4P cs sn 0 * X * weightedSignedC4P cs sn 0 =
        weightedSignedC4P cs sn 0 * MV * weightedSignedC4P cs sn 0 := by
      simp only [X, Matrix.mul_sub, Matrix.sub_mul]
      calc weightedSignedC4P cs sn 0 * (weightedSignedC4P cs sn 0 * MV * weightedSignedC4P cs sn 0) * weightedSignedC4P cs sn 0 -
            weightedSignedC4P cs sn 0 * (weightedSignedC4P cs sn 1 * MV * weightedSignedC4P cs sn 1) * weightedSignedC4P cs sn 0
          = (weightedSignedC4P cs sn 0 * weightedSignedC4P cs sn 0) * MV *
              (weightedSignedC4P cs sn 0 * weightedSignedC4P cs sn 0) -
            (weightedSignedC4P cs sn 0 * weightedSignedC4P cs sn 1) * MV *
              (weightedSignedC4P cs sn 1 * weightedSignedC4P cs sn 0) := by simp only [Matrix.mul_assoc]
        _ = weightedSignedC4P cs sn 0 * MV * weightedSignedC4P cs sn 0 := by
            rw [weightedSignedC4P_idem cs sn hcs 0, weightedSignedC4P_orth cs sn hcs 0 1 (by decide),
              Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    have hR1 : weightedSignedC4P cs sn 0 *
        (α • weightedSignedC4P cs sn 0 + β • weightedSignedC4P cs sn 1) * weightedSignedC4P cs sn 0 =
        α • weightedSignedC4P cs sn 0 := by
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
        weightedSignedC4P_idem cs sn hcs 0, weightedSignedC4P_orth cs sn hcs 0 1 (by decide),
        smul_zero, add_zero]
    rw [hL1, hR1] at h1
    exact h1
  let PiK := Matrix.diagonal (fun i => if inKp i then (1 : ℂ) else 0)
  have hPiH : PiK * weightedSignedC4H cs sn * PiK = α • PiK := by
    have h1 := congrArg (fun Y => V0 * Y * V0ᴴ) hP0MV
    dsimp only at h1
    have hLHS : V0 * (weightedSignedC4P cs sn 0 * MV * weightedSignedC4P cs sn 0) * V0ᴴ =
        PiK * weightedSignedC4H cs sn * PiK := by
      calc V0 * (weightedSignedC4P cs sn 0 * (V0ᴴ * weightedSignedC4H cs sn * V0) * weightedSignedC4P cs sn 0) * V0ᴴ
          = (V0 * weightedSignedC4P cs sn 0 * V0ᴴ) * weightedSignedC4H cs sn *
              (V0 * weightedSignedC4P cs sn 0 * V0ᴴ) := by simp only [Matrix.mul_assoc]
        _ = PiK * weightedSignedC4H cs sn * PiK := by rw [hProj]
    have hRHS : V0 * (α • weightedSignedC4P cs sn 0) * V0ᴴ = α • PiK := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hProj]
    rw [hLHS, hRHS] at h1
    exact h1
  have hZero : ∀ p q : Fin 4, inKp p = true → inKp q = true → weightedSignedC4H cs sn p q = 0 := by
    intro p q hp hq
    have hDiag0 : weightedSignedC4H cs sn p p = 0 := by fin_cases p <;> simp [weightedSignedC4H]
    have hα : α = 0 := by
      have h := congrFun (congrFun hPiH p) p
      simp only [PiK, Matrix.diagonal_mul, Matrix.mul_diagonal, hp, ↓reduceIte, one_mul, mul_one,
        hDiag0, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul] at h
      exact h.symm
    have hPQ := congrFun (congrFun hPiH p) q
    simp only [PiK, Matrix.diagonal_mul, Matrix.mul_diagonal, hp, hq, ↓reduceIte, one_mul, mul_one,
      hα, zero_smul, Matrix.zero_apply] at hPQ
    exact hPQ
  rcases hAdj with ⟨h0, h2⟩ | ⟨h0, h3⟩
  · have h := hZero 0 2 h0 h2
    simp only [weightedSignedC4H] at h
    exact Complex.ofReal_ne_zero.mpr hcs_ne h
  · have h := hZero 0 3 h0 h3
    simp only [weightedSignedC4H] at h
    exact Complex.ofReal_ne_zero.mpr hsn_ne h

/-- **Weighted Tilted Kill for Arbitrary `(cs, sn) ∈ S¹` (`cs ≠ 0, sn ≠ 0` — Covering `U = (1/5)[[3,4],[-4,3]]`!):**
Reduces ANY weighted signed-`C_4` Tilted gate (`diag` OR `anti`) in 10 lines to
`signedC4_tilted_mat_sq_and_adj_sq_false` via Weighted Lemma B (`block4C 0 (lam • 1) (lam • 1) 0`
lies in `InSignedC4L`!) + Weighted Lemma D (symmetric blocks + skew `yGate2` blocks force
`B00 * B01ᴴ = 0`, which trivially lies in `InSignedC4L`!)! -/
theorem weightedSignedC4_tilted_mat_sq_and_adj_sq_false
    (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (ct st sp sm : ℝ) (hctst : ct ^ 2 + st ^ 2 = 1) (hct : ct ≠ 0) (hst : st ≠ 0)
    (hsp : sp = 1 ∨ sp = -1) (hsm : sm = 1 ∨ sm = -1)
    (Up Um : CMatrix Qubit Qubit)
    (hUpl : Upᴴ * Up = 1) (hUpr : Up * Upᴴ = 1)
    (hUml : Umᴴ * Um = 1) (hUmr : Um * Umᴴ = 1)
    (hUpY : Upᴴ * yGate2 * Up = (sp : ℂ) • yGate2)
    (hUmY : Umᴴ * yGate2 * Um = (sm : ℂ) • yGate2)
    (gp gm z : ℂ) (hgp : gp * star gp = 1) (hgm : gm * star gm = 1) (hz : z * star z = 1)
    (isDiag : Bool) :
    let V0U := block4C ((ct : ℂ) • Up) ((-(st : ℂ)) • Um) ((st : ℂ) • Up) ((ct : ℂ) • Um)
    let W2 := ((sp : ℂ) * gp) • yGate2
    let W1 := ((sm : ℂ) * gm) • yGate2
    let A00 := if isDiag then V0U * block4C 1 0 0 0 else V0U * block4C 0 0 0 1
    let A01 := if isDiag then V0U * block4C 0 0 0 W1 else V0U * block4C W2 0 0 0
    let A10 := if isDiag then z • (V0U * block4C 0 0 0 1) else z • (V0U * block4C 1 0 0 0)
    let A11 := if isDiag then z • (V0U * block4C W2 0 0 0) else z • (V0U * block4C 0 0 0 W1)
    let B00 := A00 * A00 + A01 * A10
    let B01 := A00 * A01 + A01 * A11
    let B10 := A10 * A00 + A11 * A10
    InWeightedSignedC4L cs sn (weightedSignedC4Q cs sn * (B00ᴴ * B10) * (weightedSignedC4Q cs sn)ᴴ) →
    InWeightedSignedC4L cs sn (weightedSignedC4Q cs sn * (B00 * B01ᴴ) * (weightedSignedC4Q cs sn)ᴴ) →
    False := by
  dsimp only; intro hM1 hM2
  -- Helper: if `block4C 0 X Y 0` is in weighted `L`, then it is ALSO in unweighted `InSignedC4L`!
  have hTransferM1 : ∀ X Y : CMatrix Qubit Qubit,
      InWeightedSignedC4L cs sn (weightedSignedC4Q cs sn * block4C 0 X Y 0 * (weightedSignedC4Q cs sn)ᴴ) →
      InSignedC4L (signedC4U * block4C 0 X Y 0 * signedC4Uᴴ) ∧
      ∃ lam : ℂ, X = lam • (1 : CMatrix Qubit Qubit) ∧ Y = lam • (1 : CMatrix Qubit Qubit) := by
    intro X Y hL
    obtain ⟨lam, hX, hY⟩ := weightedSignedC4_lemmaB_blk cs sn hcs hcs_ne hsn_ne X Y hL
    refine ⟨?_, lam, hX, hY⟩
    rw [hX, hY]
    have hEq : signedC4U * block4C 0 (lam • (1 : CMatrix Qubit Qubit)) (lam • 1) 0 * signedC4Uᴴ =
        lam • signedC4Zbip := by
      have h1 : block4C 0 (lam • (1 : CMatrix Qubit Qubit)) (lam • 1) 0 =
          lam • (signedC4Uᴴ * signedC4Zbip * signedC4U) := by
        rw [signedC4U_diag_Zbip, block4C_smul]; simp
      rw [h1, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc signedC4U * (signedC4Uᴴ * signedC4Zbip * signedC4U) * signedC4Uᴴ
          = (signedC4U * signedC4Uᴴ) * signedC4Zbip * (signedC4U * signedC4Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = signedC4Zbip := by rw [signedC4U_unitary_right, Matrix.one_mul, Matrix.mul_one]
    rw [hEq]
    exact ⟨fun i => lam * ![1, -1, 1, -1] i, 0, by
      ext i j; fin_cases i <;> fin_cases j <;> simp [signedC4Zbip]⟩
  -- Helper: if `M2` has all 4 blocks as scalar multiples of `yGate2` and lies in weighted `L`, then `M2 = 0`!
  have hSkewZero : ∀ a b c d : ℂ,
      InWeightedSignedC4L cs sn
        (weightedSignedC4Q cs sn * block4C (a • yGate2) (b • yGate2) (c • yGate2) (d • yGate2) *
          (weightedSignedC4Q cs sn)ᴴ) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro a b c d hL
    have hSym := weightedSignedC4_Q_basis_blocks_symmetric cs sn hcs _ hL
    have hConj : (weightedSignedC4Q cs sn)ᴴ *
        (weightedSignedC4Q cs sn * block4C (a • yGate2) (b • yGate2) (c • yGate2) (d • yGate2) *
          (weightedSignedC4Q cs sn)ᴴ) * weightedSignedC4Q cs sn =
        block4C (a • yGate2) (b • yGate2) (c • yGate2) (d • yGate2) := by
      calc _ = ((weightedSignedC4Q cs sn)ᴴ * weightedSignedC4Q cs sn) *
                block4C (a • yGate2) (b • yGate2) (c • yGate2) (d • yGate2) *
                ((weightedSignedC4Q cs sn)ᴴ * weightedSignedC4Q cs sn) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [weightedSignedC4Q_unitary_left cs sn hcs, Matrix.one_mul, Matrix.mul_one]
    rw [hConj] at hSym
    have ha : a = 0 := by
      have h := hSym.1; simp [block4C, yGate2] at h
      have : (2 : ℂ) * Complex.I * a = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have hd : d = 0 := by
      have h := hSym.2.1; simp [block4C, yGate2] at h
      have : (2 : ℂ) * Complex.I * d = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    have hbc1 : b = -b := by
      have h := hSym.2.2.1; simp [block4C, yGate2] at h
      have : Complex.I * (b + b) = 0 := by linear_combination -h
      have hbb : b + b = 0 := (mul_eq_zero.mp this).resolve_left Complex.I_ne_zero
      linear_combination hbb
    have hb : b = 0 := by linear_combination hbc1 / 2
    have hcc1 : c = -c := by
      have h := hSym.2.2.2.1; simp [block4C, yGate2] at h
      have : Complex.I * (c + c) = 0 := by linear_combination -h
      have hcc : c + c = 0 := (mul_eq_zero.mp this).resolve_left Complex.I_ne_zero
      linear_combination hcc
    have hc : c = 0 := by linear_combination hcc1 / 2
    exact ⟨ha, hb, hc, hd⟩
  -- Shared unitary helpers (`V0Uᴴ * V0U = 1`, `Up * Y₂ * Upᴴ = sp • Y₂`, `Um * Y₂ * Umᴴ = sm • Y₂`):
  have hcs_ctst : (ct : ℂ) * (ct : ℂ) + (st : ℂ) * (st : ℂ) = 1 := by
    have h : ct * ct + st * st = 1 := by nlinarith
    exact_mod_cast h
  have hUpYUpH : Up * yGate2 * Upᴴ = (sp : ℂ) • yGate2 := by
    have hsp_sq : (sp : ℂ) * (sp : ℂ) = 1 := by rcases hsp with rfl | rfl <;> norm_num
    calc Up * yGate2 * Upᴴ = (sp : ℂ) • (Up * ((sp : ℂ) • yGate2) * Upᴴ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsp_sq, one_smul]
      _ = (sp : ℂ) • (Up * (Upᴴ * yGate2 * Up) * Upᴴ) := by rw [hUpY]
      _ = (sp : ℂ) • ((Up * Upᴴ) * yGate2 * (Up * Upᴴ)) := by simp only [Matrix.mul_assoc]
      _ = (sp : ℂ) • yGate2 := by rw [hUpr, Matrix.one_mul, Matrix.mul_one]
  have hUmYUmH : Um * yGate2 * Umᴴ = (sm : ℂ) • yGate2 := by
    have hsm_sq : (sm : ℂ) * (sm : ℂ) = 1 := by rcases hsm with rfl | rfl <;> norm_num
    calc Um * yGate2 * Umᴴ = (sm : ℂ) • (Um * ((sm : ℂ) • yGate2) * Umᴴ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsm_sq, one_smul]
      _ = (sm : ℂ) • (Um * (Umᴴ * yGate2 * Um) * Umᴴ) := by rw [hUmY]
      _ = (sm : ℂ) • ((Um * Umᴴ) * yGate2 * (Um * Umᴴ)) := by simp only [Matrix.mul_assoc]
      _ = (sm : ℂ) • yGate2 := by rw [hUmr, Matrix.one_mul, Matrix.mul_one]
  let V0U := block4C ((ct : ℂ) • Up) ((-(st : ℂ)) • Um) ((st : ℂ) • Up) ((ct : ℂ) • Um)
  have hV0U_l : V0Uᴴ * V0U = 1 := by
    simp only [V0U, block4C_conjTranspose, block4C_mul, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, map_neg, Matrix.smul_mul, Matrix.mul_smul, hUpl, hUml, smul_smul]
    rw [← block4C_one]
    congr 1
    · ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination hcs_ctst * (1 : CMatrix Qubit Qubit) i j
    · ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
    · ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
    · ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination hcs_ctst * (1 : CMatrix Qubit Qubit) i j
  have hsp_ne : (sp : ℂ) ≠ 0 := by rcases hsp with rfl | rfl <;> norm_num
  have hsm_ne : (sm : ℂ) ≠ 0 := by rcases hsm with rfl | rfl <;> norm_num
  have hgp_ne : gp ≠ 0 := fun h0 => by rw [h0, zero_mul] at hgp; exact zero_ne_one hgp
  have hgm_ne : gm ≠ 0 := fun h0 => by rw [h0, zero_mul] at hgm; exact zero_ne_one hgm
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0, zero_mul] at hz; exact zero_ne_one hz
  have hctst_ne : (ct : ℂ) * (st : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hct) (Complex.ofReal_ne_zero.mpr hst)
  have hScalarExt : ∀ (α lam : ℂ), α ≠ 0 → α • (Upᴴ * yGate2 * Um) = lam • (1 : CMatrix Qubit Qubit) →
      Um = (lam / α) • (yGate2 * Up) := by
    intro α lam hα h
    have h1 : Upᴴ * yGate2 * Um = (lam / α) • (1 : CMatrix Qubit Qubit) := by
      have h2 := congrArg (fun M => α⁻¹ • M) h
      simp only [smul_smul, inv_mul_cancel₀ hα, one_smul] at h2
      simpa [div_eq_inv_mul] using h2
    calc Um = (yGate2 * yGate2) * Um := by rw [yGate2_sq, Matrix.one_mul]
      _ = yGate2 * (Up * Upᴴ) * yGate2 * Um := by rw [hUpr, Matrix.mul_one]
      _ = (yGate2 * Up) * (Upᴴ * yGate2 * Um) := by simp only [Matrix.mul_assoc]
      _ = (yGate2 * Up) * ((lam / α) • 1) := by rw [h1]
      _ = (lam / α) • (yGate2 * Up) := by rw [Matrix.mul_smul, Matrix.mul_one]
  -- Dispatch `isDiag = true` vs `false` directly into `signedC4_tilted_mat_sq_and_adj_sq_false`!
  cases isDiag
  · -- `isDiag = false` (anti):
    simp only [Bool.false_eq_true, ↓reduceIte] at hM1 hM2
    let W2 := ((sp : ℂ) * gp) • yGate2
    let W1 := ((sm : ℂ) * gm) • yGate2
    let B00' := block4C ((z * (ct : ℂ)) • (W2 * Up)) 0 0 ((ct : ℂ) • Um)
    let B10' := block4C 0 ((z * (-(st : ℂ))) • Um) ((z * z * (st : ℂ)) • (W1 * Up)) 0
    let B01' := block4C 0 ((z * (-(st : ℂ))) • (W2 * Um * W1)) ((st : ℂ) • (Up * W2)) 0
    have hB00_eq : (V0U * block4C 0 0 0 1) * (V0U * block4C 0 0 0 1) +
        (V0U * block4C W2 0 0 0) * (z • (V0U * block4C 1 0 0 0)) = V0U * B00' := by
      rw [Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_smul V0U, ← Matrix.mul_add]
      congr 1
      simp only [V0U, B00', block4C_mul, block4C_smul, block4C_add, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.mul_smul, smul_smul, smul_zero]
    have hB10_eq : (z • (V0U * block4C 1 0 0 0)) * (V0U * block4C 0 0 0 1) +
        (z • (V0U * block4C 0 0 0 W1)) * (z • (V0U * block4C 1 0 0 0)) = V0U * B10' := by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_smul V0U, ← Matrix.mul_smul V0U, ← Matrix.mul_smul V0U, ← Matrix.mul_add]
      congr 1
      simp only [V0U, B10', block4C_mul, block4C_smul, block4C_add, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.mul_smul, smul_smul, smul_zero]
      congr 1; congr 1; ring
    have hB01_eq : (V0U * block4C 0 0 0 1) * (V0U * block4C W2 0 0 0) +
        (V0U * block4C W2 0 0 0) * (z • (V0U * block4C 0 0 0 W1)) = V0U * B01' := by
      rw [Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_smul V0U, ← Matrix.mul_add]
      congr 1
      simp only [V0U, B01', block4C_mul, block4C_smul, block4C_add, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.one_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, smul_zero, Matrix.mul_assoc]
    have hM1_eq : (V0U * B00')ᴴ * (V0U * B10') =
        block4C 0 ((-(ct : ℂ) * (st : ℂ) * (sp : ℂ) * star gp) • (Upᴴ * yGate2 * Um))
                  (((ct : ℂ) * (st : ℂ) * z * z * (sm : ℂ) * gm) • (Umᴴ * yGate2 * Up)) 0 := by
      calc (V0U * B00')ᴴ * (V0U * B10') = B00'ᴴ * (V0Uᴴ * V0U) * B10' := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = B00'ᴴ * B10' := by rw [hV0U_l, Matrix.mul_one]
        _ = _ := by
          simp only [B00', B10', W2, W1, block4C_conjTranspose, block4C_mul, Matrix.conjTranspose_zero,
            Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, yGate2_herm, Complex.star_def,
            Complex.conj_ofReal, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero, Matrix.mul_assoc]
          congr 1
          · congr 1
            calc z * -(st : ℂ) * (starRingEnd ℂ) (z * (ct : ℂ) * ((sp : ℂ) * gp))
                = (z * star z) * (-(ct : ℂ) * (st : ℂ) * (sp : ℂ) * star gp) := by
                  simp only [map_mul, Complex.conj_ofReal, Complex.star_def]; ring
              _ = -(ct : ℂ) * (st : ℂ) * (sp : ℂ) * star gp := by rw [hz, one_mul]
          · congr 1; ring
    have hM1_w : InWeightedSignedC4L cs sn
        (weightedSignedC4Q cs sn *
          block4C 0 ((-(ct : ℂ) * (st : ℂ) * (sp : ℂ) * star gp) • (Upᴴ * yGate2 * Um))
            (((ct : ℂ) * (st : ℂ) * z * z * (sm : ℂ) * gm) • (Umᴴ * yGate2 * Up)) 0 *
          (weightedSignedC4Q cs sn)ᴴ) := by
      rw [← hM1_eq, ← hB00_eq, ← hB10_eq]; exact hM1
    obtain ⟨hM1_unw, lam, hX, _⟩ := hTransferM1 _ _ hM1_w
    have hα1_ne : -(ct : ℂ) * (st : ℂ) * (sp : ℂ) * star gp ≠ 0 := by
      have h1 : -(ct : ℂ) * (st : ℂ) ≠ 0 := by rw [neg_mul]; exact neg_ne_zero.mpr hctst_ne
      exact mul_ne_zero (mul_ne_zero h1 hsp_ne) (star_ne_zero.mpr hgp_ne)
    let c1 : ℂ := lam / (-(ct : ℂ) * (st : ℂ) * (sp : ℂ) * star gp)
    have hUm1 : Um = c1 • (yGate2 * Up) := hScalarExt _ lam hα1_ne hX
    have hUmUpH : Um * Upᴴ = c1 • yGate2 := by
      rw [hUm1, Matrix.smul_mul, Matrix.mul_assoc, hUpr, Matrix.mul_one]
    have hUpUmH : Up * Umᴴ = star c1 • yGate2 := by
      rw [hUm1, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, yGate2_herm, Matrix.mul_smul,
        ← Matrix.mul_assoc, hUpr, Matrix.one_mul]
    have hB00B01H : ∃ rC sC : ℂ, B00' * B01'ᴴ = block4C 0 (rC • (1 : CMatrix Qubit Qubit)) (sC • 1) 0 := by
      have hMat1 : yGate2 * Up * (yGate2 * Upᴴ) = (sp : ℂ) • (1 : CMatrix Qubit Qubit) := by
        calc yGate2 * Up * (yGate2 * Upᴴ) = yGate2 * (Up * yGate2 * Upᴴ) := by simp only [Matrix.mul_assoc]
          _ = yGate2 * ((sp : ℂ) • yGate2) := by rw [hUpYUpH]
          _ = (sp : ℂ) • 1 := by rw [Matrix.mul_smul, yGate2_sq]
      have hMat2 : Um * (yGate2 * (Umᴴ * yGate2)) = (sm : ℂ) • (1 : CMatrix Qubit Qubit) := by
        calc Um * (yGate2 * (Umᴴ * yGate2)) = (Um * yGate2 * Umᴴ) * yGate2 := by simp only [Matrix.mul_assoc]
          _ = ((sm : ℂ) • yGate2) * yGate2 := by rw [hUmYUmH]
          _ = (sm : ℂ) • 1 := by rw [Matrix.smul_mul, yGate2_sq]
      simp only [B00', B01', W2, W1, block4C_conjTranspose, block4C_mul, Matrix.conjTranspose_zero,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, yGate2_herm, Complex.star_def,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero, hMat1, hMat2]
      exact ⟨_, _, rfl⟩
    obtain ⟨rC, sC, hBB⟩ := hB00B01H
    have hM2_skew : ∃ a b c d : ℂ,
        (V0U * B00') * (V0U * B01')ᴴ = block4C (a • yGate2) (b • yGate2) (c • yGate2) (d • yGate2) := by
      have hMul : (V0U * B00') * (V0U * B01')ᴴ = V0U * (B00' * B01'ᴴ) * V0Uᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [hMul, hBB]
      simp only [V0U, block4C_conjTranspose, block4C_mul, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, map_neg, Matrix.mul_zero, add_zero, zero_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, hUmUpH, hUpUmH, ← add_smul]
      exact ⟨_, _, _, _, rfl⟩
    obtain ⟨a, b, c, d, hM2_eq⟩ := hM2_skew
    have hM2_w : InWeightedSignedC4L cs sn
        (weightedSignedC4Q cs sn * block4C (a • yGate2) (b • yGate2) (c • yGate2) (d • yGate2) *
          (weightedSignedC4Q cs sn)ᴴ) := by
      rw [← hM2_eq, ← hB00_eq, ← hB01_eq]; exact hM2
    obtain ⟨ha, hb, hc, hd⟩ := hSkewZero a b c d hM2_w
    have hM2_zero : (V0U * B00') * (V0U * B01')ᴴ = 0 := by
      rw [hM2_eq, ha, hb, hc, hd, zero_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [block4C]
    apply signedC4_tilted_anti_false ct st sp sm hctst hct hst hsp hsm Up Um hUpl hUpr hUml hUmr
      hUpY hUmY gp gm z hgp hgm hz
    · rw [hB00_eq, hB10_eq, hM1_eq]; exact hM1_unw
    · rw [hB00_eq, hB01_eq, hM2_zero, Matrix.mul_zero, Matrix.zero_mul]
      exact ⟨0, 0, by simp⟩
  · -- `isDiag = true` (diag):
    simp only [↓reduceIte] at hM1 hM2
    let W2 := ((sp : ℂ) * gp) • yGate2
    let W1 := ((sm : ℂ) * gm) • yGate2
    let B00' := block4C ((ct : ℂ) • Up) 0 0 ((z * (ct : ℂ)) • (W1 * Um))
    let B10' := block4C 0 ((z * z * (-(st : ℂ))) • (W2 * Um)) ((z * (st : ℂ)) • Up) 0
    let B01' := block4C 0 ((-(st : ℂ)) • (Um * W1)) ((z * (st : ℂ)) • (W1 * Up * W2)) 0
    have hB00_eq : (V0U * block4C 1 0 0 0) * (V0U * block4C 1 0 0 0) +
        (V0U * block4C 0 0 0 W1) * (z • (V0U * block4C 0 0 0 1)) = V0U * B00' := by
      rw [Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_smul V0U, ← Matrix.mul_add]
      congr 1
      simp only [V0U, B00', block4C_mul, block4C_smul, block4C_add, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.mul_smul, smul_smul, smul_zero]
    have hB10_eq : (z • (V0U * block4C 0 0 0 1)) * (V0U * block4C 1 0 0 0) +
        (z • (V0U * block4C W2 0 0 0)) * (z • (V0U * block4C 0 0 0 1)) = V0U * B10' := by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_smul V0U, ← Matrix.mul_smul V0U, ← Matrix.mul_smul V0U, ← Matrix.mul_add]
      congr 1
      simp only [V0U, B10', block4C_mul, block4C_smul, block4C_add, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.mul_smul, smul_smul, smul_zero]
      congr 1; congr 1; ring
    have hB01_eq : (V0U * block4C 1 0 0 0) * (V0U * block4C 0 0 0 W1) +
        (V0U * block4C 0 0 0 W1) * (z • (V0U * block4C W2 0 0 0)) = V0U * B01' := by
      rw [Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_smul V0U, ← Matrix.mul_add]
      congr 1
      simp only [V0U, B01', block4C_mul, block4C_smul, block4C_add, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.one_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, smul_zero, Matrix.mul_assoc]
    have hM1_eq : (V0U * B00')ᴴ * (V0U * B10') =
        block4C 0 ((-(ct : ℂ) * (st : ℂ) * z * z * (sp : ℂ) * gp) • (Upᴴ * yGate2 * Um))
                  (((ct : ℂ) * (st : ℂ) * (sm : ℂ) * star gm) • (Umᴴ * yGate2 * Up)) 0 := by
      calc (V0U * B00')ᴴ * (V0U * B10') = B00'ᴴ * (V0Uᴴ * V0U) * B10' := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = B00'ᴴ * B10' := by rw [hV0U_l, Matrix.mul_one]
        _ = _ := by
          simp only [B00', B10', W2, W1, block4C_conjTranspose, block4C_mul, Matrix.conjTranspose_zero,
            Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, yGate2_herm, Complex.star_def,
            Complex.conj_ofReal, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero, Matrix.mul_assoc]
          congr 1
          · congr 1; ring
          · congr 1
            calc z * (st : ℂ) * (starRingEnd ℂ) (z * (ct : ℂ) * ((sm : ℂ) * gm))
                = (z * star z) * ((ct : ℂ) * (st : ℂ) * (sm : ℂ) * star gm) := by
                  simp only [map_mul, Complex.conj_ofReal, Complex.star_def]; ring
              _ = (ct : ℂ) * (st : ℂ) * (sm : ℂ) * star gm := by rw [hz, one_mul]
    have hM1_w : InWeightedSignedC4L cs sn
        (weightedSignedC4Q cs sn *
          block4C 0 ((-(ct : ℂ) * (st : ℂ) * z * z * (sp : ℂ) * gp) • (Upᴴ * yGate2 * Um))
            (((ct : ℂ) * (st : ℂ) * (sm : ℂ) * star gm) • (Umᴴ * yGate2 * Up)) 0 *
          (weightedSignedC4Q cs sn)ᴴ) := by
      rw [← hM1_eq, ← hB00_eq, ← hB10_eq]; exact hM1
    obtain ⟨hM1_unw, lam, hX, _⟩ := hTransferM1 _ _ hM1_w
    have hα1_ne : -(ct : ℂ) * (st : ℂ) * z * z * (sp : ℂ) * gp ≠ 0 := by
      have h1 : -(ct : ℂ) * (st : ℂ) ≠ 0 := by rw [neg_mul]; exact neg_ne_zero.mpr hctst_ne
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 hz_ne) hz_ne) hsp_ne) hgp_ne
    let c1 : ℂ := lam / (-(ct : ℂ) * (st : ℂ) * z * z * (sp : ℂ) * gp)
    have hUm1 : Um = c1 • (yGate2 * Up) := hScalarExt _ lam hα1_ne hX
    have hUmUpH : Um * Upᴴ = c1 • yGate2 := by
      rw [hUm1, Matrix.smul_mul, Matrix.mul_assoc, hUpr, Matrix.mul_one]
    have hUpUmH : Up * Umᴴ = star c1 • yGate2 := by
      rw [hUm1, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, yGate2_herm, Matrix.mul_smul,
        ← Matrix.mul_assoc, hUpr, Matrix.one_mul]
    have hB00B01H : ∃ rC sC : ℂ, B00' * B01'ᴴ = block4C 0 (rC • (1 : CMatrix Qubit Qubit)) (sC • 1) 0 := by
      have hMat1 : Up * (yGate2 * (Upᴴ * yGate2)) = (sp : ℂ) • (1 : CMatrix Qubit Qubit) := by
        calc Up * (yGate2 * (Upᴴ * yGate2)) = (Up * yGate2 * Upᴴ) * yGate2 := by simp only [Matrix.mul_assoc]
          _ = ((sp : ℂ) • yGate2) * yGate2 := by rw [hUpYUpH]
          _ = (sp : ℂ) • 1 := by rw [Matrix.smul_mul, yGate2_sq]
      have hMat2 : yGate2 * Um * (yGate2 * Umᴴ) = (sm : ℂ) • (1 : CMatrix Qubit Qubit) := by
        calc yGate2 * Um * (yGate2 * Umᴴ) = yGate2 * (Um * yGate2 * Umᴴ) := by simp only [Matrix.mul_assoc]
          _ = yGate2 * ((sm : ℂ) • yGate2) := by rw [hUmYUmH]
          _ = (sm : ℂ) • 1 := by rw [Matrix.mul_smul, yGate2_sq]
      simp only [B00', B01', W2, W1, block4C_conjTranspose, block4C_mul, Matrix.conjTranspose_zero,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, yGate2_herm, Complex.star_def,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero, hMat1, hMat2]
      exact ⟨_, _, rfl⟩
    obtain ⟨rC, sC, hBB⟩ := hB00B01H
    have hM2_skew : ∃ a b c d : ℂ,
        (V0U * B00') * (V0U * B01')ᴴ = block4C (a • yGate2) (b • yGate2) (c • yGate2) (d • yGate2) := by
      have hMul : (V0U * B00') * (V0U * B01')ᴴ = V0U * (B00' * B01'ᴴ) * V0Uᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [hMul, hBB]
      simp only [V0U, block4C_conjTranspose, block4C_mul, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, map_neg, Matrix.mul_zero, add_zero, zero_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, hUmUpH, hUpUmH, ← add_smul]
      exact ⟨_, _, _, _, rfl⟩
    obtain ⟨a, b, c, d, hM2_eq⟩ := hM2_skew
    have hM2_w : InWeightedSignedC4L cs sn
        (weightedSignedC4Q cs sn * block4C (a • yGate2) (b • yGate2) (c • yGate2) (d • yGate2) *
          (weightedSignedC4Q cs sn)ᴴ) := by
      rw [← hM2_eq, ← hB00_eq, ← hB01_eq]; exact hM2
    obtain ⟨ha, hb, hc, hd⟩ := hSkewZero a b c d hM2_w
    have hM2_zero : (V0U * B00') * (V0U * B01')ᴴ = 0 := by
      rw [hM2_eq, ha, hb, hc, hd, zero_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [block4C]
    apply signedC4_tilted_diag_false ct st sp sm hctst hct hst hsp hsm Up Um hUpl hUpr hUml hUmr
      hUpY hUmY gp gm z hgp hgm hz
    · rw [hB00_eq, hB10_eq, hM1_eq]; exact hM1_unw
    · rw [hB00_eq, hB01_eq, hM2_zero, Matrix.mul_zero, Matrix.zero_mul]
      exact ⟨0, 0, by simp⟩

/-- **Non-Bipartite Odd-Cycle Anticommutant Vanishing (`nonbipartite_connected_involution_anticommutant_zero`):**
On ANY connected Hermitian off-diagonal involution `H` containing a triangle `a - b - c - a`
(covering tetrahedral `K_4` and every non-bipartite 4-vertex `(2, 2)` disphenoid!), the
anticommutant of `H` in `InStrictB2L H` is `{0}`! -/
theorem nonbipartite_connected_involution_anticommutant_zero {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hConn : IsConnectedGraph H)
    (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (X : CMatrix M M) (hL : InStrictB2L H X) (hAnti : X * H + H * X = 0) :
    X = 0 := by
  rcases hL with ⟨d, α, rfl⟩
  have hAnti' : (Matrix.diagonal d * H + H * Matrix.diagonal d) + (2 * α) • (1 : CMatrix M M) = 0 := by
    have h1 : (Matrix.diagonal d + α • H) * H + H * (Matrix.diagonal d + α • H) =
        (Matrix.diagonal d * H + H * Matrix.diagonal d) + (2 * α) • (1 : CMatrix M M) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hSq]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rwa [h1] at hAnti
  have hα0 : α = 0 := by
    have h := congrFun (congrFun hAnti' a) a
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.zero_apply, hDiag a, mul_zero, zero_mul, add_zero, zero_add,
      smul_eq_mul, mul_one] at h
    linear_combination h / 2
  have hEdge : ∀ u v : M, H u v ≠ 0 → d u + d v = 0 := by
    intro u v huv
    have hne : u ≠ v := fun hEq => by subst hEq; exact huv (hDiag u)
    have h := congrFun (congrFun hAnti' u) v
    simp only [hα0, mul_zero, zero_smul, add_zero, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.zero_apply] at h
    have hFact : (d u + d v) * H u v = 0 := by linear_combination h
    exact (mul_eq_zero.mp hFact).resolve_right huv
  have hda : d a = 0 := by
    have h1 := hEdge a b hab
    have h2 := hEdge b c hbc
    have h3 := hEdge c a hca
    linear_combination (h1 - h2 + h3) / 2
  have hAll0 : ∀ v : M, d v = 0 := by
    intro v
    have hPath := hConn a v
    induction hPath with
    | refl => exact hda
    | tail _ hstep ih =>
      have h1 := hEdge _ _ hstep.2
      linear_combination h1 - ih
  ext i j
  simp [Matrix.diagonal_apply, hAll0, hα0]

/-- **General Weighted Signed-`C_4` Gauge Equivalence (`WeightedSignedC4Gauge`):**
Generalizes `SignedC4Gauge` to ANY `(cs, sn : ℝ)` with `cs² + sn² = 1, cs ≠ 0, sn ≠ 0`
(including unequal edge weights like Codex's `cs = 3/5, sn = 4/5`!). -/
structure WeightedSignedC4Gauge (M : Type*) [Fintype M] [DecidableEq M] (H : CMatrix M M) where
  e : Fin 4 ≃ M
  φ : Fin 4 → ℂ
  hφ : ∀ i : Fin 4, φ i * star (φ i) = 1
  cs : ℝ
  sn : ℝ
  hcs : cs ^ 2 + sn ^ 2 = 1
  hcs_ne : cs ≠ 0
  hsn_ne : sn ≠ 0
  α : ℝ
  hα : α ≠ 0
  hEq : (Matrix.diagonal φ)ᴴ * H.submatrix e e * Matrix.diagonal φ =
    (α : ℂ) • weightedSignedC4H cs sn

/-- **Constructive Classification Theorem (`bipartite_connected_c4_involution_to_weightedGauge`):**
EVERY bipartite connected-`C_4` zero-diagonal Hermitian involution `H : CMatrix M M`
(`Hᴴ = H`, `H^2 = 1`, `e : Fin 4 ≃ M`, bipartite across `{0,1}|{2,3}`, all 4 cross-edges nonzero)
constructively admits a `WeightedSignedC4Gauge M H` with `cs > 0, sn > 0, α = 1`! -/
theorem bipartite_connected_c4_involution_to_weightedGauge {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hSq : H * H = 1)
    (e : Fin 4 ≃ M)
    (hBipA : H (e 0) (e 0) = 0 ∧ H (e 0) (e 1) = 0 ∧ H (e 1) (e 0) = 0 ∧ H (e 1) (e 1) = 0)
    (hBipB : H (e 2) (e 2) = 0 ∧ H (e 2) (e 3) = 0 ∧ H (e 3) (e 2) = 0 ∧ H (e 3) (e 3) = 0)
    (h02 : H (e 0) (e 2) ≠ 0) (h03 : H (e 0) (e 3) ≠ 0)
    (_h12 : H (e 1) (e 2) ≠ 0) (h13 : H (e 1) (e 3) ≠ 0) :
    Nonempty (WeightedSignedC4Gauge M H) := by
  let He : CMatrix (Fin 4) (Fin 4) := H.submatrix e e
  have hHe_herm : He.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    simpa [He, Matrix.conjTranspose_apply, Matrix.submatrix_apply] using
      congrFun (congrFun hH.eq (e i)) (e j)
  have hHe_sq : He * He = 1 := by
    have h1 : He * He = (H * H).submatrix e e := Matrix.submatrix_mul_equiv H H e e e
    rw [h1, hSq]; ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply]
  let c : ℝ := ‖He 0 2‖
  let s : ℝ := ‖He 0 3‖
  have hc_pos : 0 < c := norm_pos_iff.mpr h02
  have hs_pos : 0 < s := norm_pos_iff.mpr h03
  have h13_pos : 0 < ‖He 1 3‖ := norm_pos_iff.mpr h13
  -- `c^2 + s^2 = 1` from `(He^2) 0 0 = 1`:
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    have h := congrArg Complex.re (congrFun (congrFun hHe_sq 0) 0)
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_four, Complex.one_re,
      Complex.add_re] at h
    have hSym : ∀ j : Fin 4, He j 0 = star (He 0 j) := fun j => by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHe_herm.eq j) 0).symm
    have hTerm : ∀ j : Fin 4, (He 0 j * He j 0).re = ‖He 0 j‖ ^ 2 := fun j => by
      rw [hSym j, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hTerm] at h
    have h00 : He 0 0 = 0 := hBipA.1
    have h01 : He 0 1 = 0 := hBipA.2.1
    simp [h00, h01] at h
    exact h
  -- Define unit diagonal phase gauge `φ : Fin 4 → ℂ`:
  let φ2 : ℂ := (c : ℂ) / He 0 2
  let φ3 : ℂ := (s : ℂ) / He 0 3
  let φ1 : ℂ := He 1 3 * φ3 / (‖He 1 3‖ : ℂ)
  let φ : Fin 4 → ℂ := ![1, φ1, φ2, φ3]
  have hUnitDiv : ∀ (z : ℂ), z ≠ 0 → ((‖z‖ : ℂ) / z) * star ((‖z‖ : ℂ) / z) = 1 := by
    intro z hz
    have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
    simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm]
    have hDen : z * (starRingEnd ℂ) z = (‖z‖ : ℂ) * (‖z‖ : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [hDen, div_self (mul_ne_zero hnz hnz)]
  have hφ2 : φ2 * star φ2 = 1 := hUnitDiv (He 0 2) h02
  have hφ3 : φ3 * star φ3 = 1 := hUnitDiv (He 0 3) h03
  have hφ1 : φ1 * star φ1 = 1 := by
    have hnz : (‖He 1 3‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h13_pos.ne'
    simp only [φ1, star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm]
    have hNum : He 1 3 * φ3 * ((starRingEnd ℂ) (He 1 3) * (starRingEnd ℂ) φ3) =
        (φ3 * star φ3) * (He 1 3 * (starRingEnd ℂ) (He 1 3)) := by
      simp only [Complex.star_def]; ring
    rw [hNum, hφ3, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hEq : (((‖He 1 3‖ ^ 2 : ℝ) : ℂ)) = (‖He 1 3‖ : ℂ) * (‖He 1 3‖ : ℂ) := by push_cast; ring
    rw [hEq, div_self (mul_ne_zero hnz hnz)]
  have hφ : ∀ i : Fin 4, φ i * star (φ i) = 1 := by
    intro i; fin_cases i
    · simp [φ]
    · exact hφ1
    · exact hφ2
    · exact hφ3
  -- Compute `Ht := Φᴴ * He * Φ`:
  let Ht : CMatrix (Fin 4) (Fin 4) := (Matrix.diagonal φ)ᴴ * He * Matrix.diagonal φ
  have hHt_apply : ∀ i j : Fin 4, Ht i j = star (φ i) * He i j * φ j := by
    intro i j
    have hD : (Matrix.diagonal φ)ᴴ = Matrix.diagonal (fun k => star (φ k)) := by
      ext a b; by_cases h : a = b <;> simp [h, Ne.symm, Matrix.conjTranspose_apply]
    simp only [Ht, hD, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hHt_herm : Ht.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Ht, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hHe_herm.eq,
      Matrix.mul_assoc]
  have hΦl : (Matrix.diagonal φ)ᴴ * Matrix.diagonal φ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; rw [Finset.sum_eq_single i]; · simp; rw [mul_comm]; exact hφ i
      · intro k _ hki; simp [hki]
      · intro h0; exact (h0 (Finset.mem_univ i)).elim
    · simp only [h, ↓reduceIte]; apply Finset.sum_eq_zero; intro k _
      by_cases hki : k = i; · subst hki; simp [h]
      · simp [hki]
  have hΦr : Matrix.diagonal φ * (Matrix.diagonal φ)ᴴ = 1 := mul_eq_one_comm.mp hΦl
  have hHt_sq : Ht * Ht = 1 := by
    calc Ht * Ht = (Matrix.diagonal φ)ᴴ * He * (Matrix.diagonal φ * (Matrix.diagonal φ)ᴴ) *
            He * Matrix.diagonal φ := by simp only [Ht, Matrix.mul_assoc]
      _ = (Matrix.diagonal φ)ᴴ * (He * He) * Matrix.diagonal φ := by
          rw [hΦr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hHe_sq, Matrix.mul_one, hΦl]
  have hHt02 : Ht 0 2 = (c : ℂ) := by
    rw [hHt_apply]; simp only [φ, Matrix.cons_val_zero, Matrix.cons_val, star_one, one_mul, φ2]
    exact mul_div_cancel₀ (c : ℂ) h02
  have hHt03 : Ht 0 3 = (s : ℂ) := by
    rw [hHt_apply]; simp only [φ, Matrix.cons_val_zero, Matrix.cons_val, star_one, one_mul, φ3]
    exact mul_div_cancel₀ (s : ℂ) h03
  have hHt13 : Ht 1 3 = (‖He 1 3‖ : ℂ) := by
    rw [hHt_apply]
    simp only [φ, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, φ1]
    have hnz : (‖He 1 3‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h13_pos.ne'
    simp only [star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal]
    calc (starRingEnd ℂ) (He 1 3) * (starRingEnd ℂ) φ3 / (‖He 1 3‖ : ℂ) * He 1 3 * φ3
        = (φ3 * star φ3) * (He 1 3 * (starRingEnd ℂ) (He 1 3)) / (‖He 1 3‖ : ℂ) := by
          simp only [Complex.star_def]; ring
      _ = (‖He 1 3‖ : ℂ) := by
          rw [hφ3, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hEq : (((‖He 1 3‖ ^ 2 : ℝ) : ℂ)) = (‖He 1 3‖ : ℂ) * (‖He 1 3‖ : ℂ) := by push_cast; ring
          rw [hEq, mul_div_cancel_right₀ _ hnz]
  have hHt_sym : ∀ i j : Fin 4, Ht j i = star (Ht i j) := fun i j => by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHt_herm.eq j) i).symm
  -- From `(Ht^2) 0 1 = 0`: `c * star (Ht 1 2) + s * ‖He 1 3‖ = 0`:
  have hOrth01 : (c : ℂ) * star (Ht 1 2) + (s : ℂ) * (‖He 1 3‖ : ℂ) = 0 := by
    have h := congrFun (congrFun hHt_sq 0) 1
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, zero_ne_one, ↓reduceIte] at h
    have h00 : Ht 0 0 = 0 := by rw [hHt_apply, show He 0 0 = 0 from hBipA.1]; simp
    have h01 : Ht 0 1 = 0 := by rw [hHt_apply, show He 0 1 = 0 from hBipA.2.1]; simp
    rw [h00, h01, hHt02, hHt03, hHt_sym 1 2, hHt_sym 1 3, hHt13] at h
    simpa [Complex.star_def, Complex.conj_ofReal] using h
  -- From `(Ht^2) 1 1 = 1` and `hOrth01`: `‖He 1 3‖ = c` and `Ht 1 2 = -s`!
  have h13_eq_c : ‖He 1 3‖ = c := by
    have h11 := congrArg Complex.re (congrFun (congrFun hHt_sq 1) 1)
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_four, Complex.one_re,
      Complex.add_re] at h11
    have hTerm : ∀ j : Fin 4, (Ht 1 j * Ht j 1).re = ‖Ht 1 j‖ ^ 2 := fun j => by
      rw [hHt_sym 1 j, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hTerm] at h11
    have h10 : Ht 1 0 = 0 := by rw [hHt_apply, show He 1 0 = 0 from hBipA.2.2.1]; simp
    have h11z : Ht 1 1 = 0 := by rw [hHt_apply, show He 1 1 = 0 from hBipA.2.2.2]; simp
    rw [h10, h11z, hHt13, Complex.norm_real, Real.norm_of_nonneg h13_pos.le] at h11
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h11
    have h12_eq : Ht 1 2 = -((s : ℂ) * (‖He 1 3‖ : ℂ) / (c : ℂ)) := by
      have hC := congrArg star hOrth01
      simp only [star_add, star_mul', star_zero, Complex.star_def, Complex.conj_conj,
        Complex.conj_ofReal] at hC
      have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      field_simp [hcc]
      linear_combination hC
    have h12_norm : ‖Ht 1 2‖ ^ 2 = (s * ‖He 1 3‖ / c) ^ 2 := by
      rw [h12_eq, norm_neg, show (s : ℂ) * (‖He 1 3‖ : ℂ) / (c : ℂ) = ((s * ‖He 1 3‖ / c : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h12_norm] at h11
    have hSqEq : ‖He 1 3‖ ^ 2 = c ^ 2 := by
      have h1 : (s ^ 2 + c ^ 2) * ‖He 1 3‖ ^ 2 = c ^ 2 := by
        have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
        field_simp [hc_pos.ne'] at h11
        nlinarith
      nlinarith [hcs_sq]
    nlinarith [hc_pos, h13_pos]
  have hHt12 : Ht 1 2 = -(s : ℂ) := by
    have hC := congrArg star hOrth01
    simp only [star_add, star_mul', star_zero, Complex.star_def, Complex.conj_conj,
      Complex.conj_ofReal, h13_eq_c] at hC
    have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have h1 : (c : ℂ) * (Ht 1 2 + (s : ℂ)) = 0 := by linear_combination hC
    linear_combination (mul_eq_zero.mp h1).resolve_left hcc
  have hHt13' : Ht 1 3 = (c : ℂ) := by rw [hHt13, h13_eq_c]
  refine ⟨⟨e, φ, hφ, c, s, hcs_sq, hc_pos.ne', hs_pos.ne', 1, one_ne_zero, ?_⟩⟩
  rw [Complex.ofReal_one, one_smul]
  change Ht = weightedSignedC4H c s
  ext i j
  fin_cases i <;> fin_cases j
  · simp [weightedSignedC4H, hHt_apply, show He 0 0 = 0 from hBipA.1]
  · simp [weightedSignedC4H, hHt_apply, show He 0 1 = 0 from hBipA.2.1]
  · simp [weightedSignedC4H, hHt02]
  · simp [weightedSignedC4H, hHt03]
  · simp [weightedSignedC4H, hHt_apply, show He 1 0 = 0 from hBipA.2.2.1]
  · simp [weightedSignedC4H, hHt_apply, show He 1 1 = 0 from hBipA.2.2.2]
  · simp [weightedSignedC4H, hHt12]
  · simp [weightedSignedC4H, hHt13']
  · change Ht 2 0 = _; rw [hHt_sym 0 2, hHt02]; simp [weightedSignedC4H]
  · change Ht 2 1 = _; rw [hHt_sym 1 2, hHt12]; simp [weightedSignedC4H]
  · simp [weightedSignedC4H, hHt_apply, show He 2 2 = 0 from hBipB.1]
  · simp [weightedSignedC4H, hHt_apply, show He 2 3 = 0 from hBipB.2.1]
  · change Ht 3 0 = _; rw [hHt_sym 0 3, hHt03]; simp [weightedSignedC4H]
  · change Ht 3 1 = _; rw [hHt_sym 1 3, hHt13']; simp [weightedSignedC4H]
  · simp [weightedSignedC4H, hHt_apply, show He 3 2 = 0 from hBipB.2.2.1]
  · simp [weightedSignedC4H, hHt_apply, show He 3 3 = 0 from hBipB.2.2.2]

/-- Conjugation of an `M × M` matrix into the canonical weighted signed-`C_4` gauge. -/
def WeightedSignedC4Gauge.toCanon {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (A : CMatrix M M) : CMatrix (Fin 4) (Fin 4) :=
  (Matrix.diagonal G.φ)ᴴ * A.submatrix G.e G.e * Matrix.diagonal G.φ

/-- Conjugation of a local `Qubit × M` gate into the canonical weighted signed-`C_4` gauge. -/
def WeightedSignedC4Gauge.toCanonLocal {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (g : CMatrix (Qubit × M) (Qubit × M)) :
    CMatrix (Qubit × Fin 4) (Qubit × Fin 4) :=
  fun ⟨a', i'⟩ ⟨a, i⟩ => star (G.φ i') * g (a', G.e i') (a, G.e i) * G.φ i

/-- Spectral sector projectors transported back to `M` under `G : WeightedSignedC4Gauge M H`. -/
def WeightedSignedC4Gauge.sectorP {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (s : Qubit) : CMatrix M M :=
  (Matrix.diagonal G.φ * weightedSignedC4P G.cs G.sn s * (Matrix.diagonal G.φ)ᴴ).submatrix
    G.e.symm G.e.symm

theorem WeightedSignedC4Gauge.toCanon_apply {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (A : CMatrix M M) (i j : Fin 4) :
    G.toCanon A i j = star (G.φ i) * A (G.e i) (G.e j) * G.φ j := by
  have hD : (Matrix.diagonal G.φ)ᴴ = Matrix.diagonal (fun k => star (G.φ k)) := by
    ext a b; by_cases h : a = b <;> simp [h, Ne.symm, Matrix.conjTranspose_apply]
  simp only [WeightedSignedC4Gauge.toCanon, hD, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.submatrix_apply]

theorem WeightedSignedC4Gauge.diag_unitary_left {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) :
    (Matrix.diagonal G.φ)ᴴ * Matrix.diagonal G.φ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; rw [mul_comm]; exact G.hφ i
    · intro k _ hki; simp [hki]
    · intro h0; exact (h0 (Finset.mem_univ i)).elim
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero; intro k _
    by_cases hki : k = i
    · subst hki; simp [h]
    · simp [hki]

theorem WeightedSignedC4Gauge.diag_unitary_right {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) :
    Matrix.diagonal G.φ * (Matrix.diagonal G.φ)ᴴ = 1 :=
  mul_eq_one_comm.mp G.diag_unitary_left

theorem WeightedSignedC4Gauge.toCanon_add {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (A B : CMatrix M M) :
    G.toCanon (A + B) = G.toCanon A + G.toCanon B := by
  ext i j; simp only [WeightedSignedC4Gauge.toCanon_apply, Matrix.add_apply]; ring

theorem WeightedSignedC4Gauge.toCanon_smul {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (c : ℂ) (A : CMatrix M M) :
    G.toCanon (c • A) = c • G.toCanon A := by
  ext i j; simp only [WeightedSignedC4Gauge.toCanon_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem WeightedSignedC4Gauge.toCanon_mul {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (A B : CMatrix M M) :
    G.toCanon (A * B) = G.toCanon A * G.toCanon B := by
  simp only [WeightedSignedC4Gauge.toCanon, ← Matrix.submatrix_mul_equiv A B G.e G.e G.e]
  calc (Matrix.diagonal G.φ)ᴴ * (A.submatrix G.e G.e * B.submatrix G.e G.e) * Matrix.diagonal G.φ
      = (Matrix.diagonal G.φ)ᴴ * A.submatrix G.e G.e * (Matrix.diagonal G.φ * (Matrix.diagonal G.φ)ᴴ) *
          B.submatrix G.e G.e * Matrix.diagonal G.φ := by
        rw [G.diag_unitary_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem WeightedSignedC4Gauge.toCanon_conjTranspose {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (A : CMatrix M M) :
    G.toCanon Aᴴ = (G.toCanon A)ᴴ := by
  ext i j
  simp only [WeightedSignedC4Gauge.toCanon_apply, Matrix.conjTranspose_apply, star_mul', star_star]
  ring

theorem WeightedSignedC4Gauge.gBlk_toCanonLocal {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (g : CMatrix (Qubit × M) (Qubit × M)) (a' a : Qubit) :
    gBlk (G.toCanonLocal g) a' a = G.toCanon (gBlk g a' a) := by
  ext i' i
  rw [WeightedSignedC4Gauge.toCanon_apply]
  rfl

theorem WeightedSignedC4Gauge.toCanonLocal_mul {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (g₁ g₂ : CMatrix (Qubit × M) (Qubit × M)) :
    G.toCanonLocal (g₁ * g₂) = G.toCanonLocal g₁ * G.toCanonLocal g₂ := by
  ext ⟨a', i'⟩ ⟨a, i⟩
  simp only [WeightedSignedC4Gauge.toCanonLocal, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp G.e]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc star (G.φ i') * (g₁ (a', G.e i') (b, G.e k) * g₂ (b, G.e k) (a, G.e i)) * G.φ i
      = (star (G.φ i') * g₁ (a', G.e i') (b, G.e k)) * (G.φ k * star (G.φ k)) *
          (g₂ (b, G.e k) (a, G.e i) * G.φ i) := by rw [G.hφ k]; ring
    _ = star (G.φ i') * g₁ (a', G.e i') (b, G.e k) * G.φ k *
          (star (G.φ k) * g₂ (b, G.e k) (a, G.e i) * G.φ i) := by ring

theorem WeightedSignedC4Gauge.toCanonLocal_conjTranspose {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (g : CMatrix (Qubit × M) (Qubit × M)) :
    G.toCanonLocal gᴴ = (G.toCanonLocal g)ᴴ := by
  ext ⟨a', i'⟩ ⟨a, i⟩
  simp only [WeightedSignedC4Gauge.toCanonLocal, Matrix.conjTranspose_apply, star_mul', star_star]
  ring

/-- **Exact Gauge Equivalence of `InStrictB2L H` and `InWeightedSignedC4L G.cs G.sn`:** -/
theorem WeightedSignedC4Gauge.inStrictB2L_iff {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (A : CMatrix M M) :
    InStrictB2L H A ↔ InWeightedSignedC4L G.cs G.sn (G.toCanon A) := by
  constructor
  · rintro ⟨d, c, rfl⟩
    refine ⟨fun i => d (G.e i), c * (G.α : ℂ), ?_⟩
    rw [G.toCanon_add, G.toCanon_smul]
    congr 1
    · ext i j
      rw [G.toCanon_apply]
      simp only [Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        calc star (G.φ i) * d (G.e i) * G.φ i = (G.φ i * star (G.φ i)) * d (G.e i) := by ring
          _ = d (G.e i) := by rw [G.hφ i, one_mul]
      · have hij' : G.e i ≠ G.e j := fun h0 => hij (G.e.injective h0)
        simp [hij, hij']
    · change c • ((Matrix.diagonal G.φ)ᴴ * H.submatrix G.e G.e * Matrix.diagonal G.φ) = _
      rw [G.hEq, smul_smul]
  · rintro ⟨d, c, hCan⟩
    refine ⟨fun m => d (G.e.symm m), c / (G.α : ℂ), ?_⟩
    have hαc : (G.α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr G.hα
    ext m1 m2
    have hA := congrFun (congrFun hCan (G.e.symm m1)) (G.e.symm m2)
    have hH' := congrFun (congrFun G.hEq (G.e.symm m1)) (G.e.symm m2)
    change G.toCanon H (G.e.symm m1) (G.e.symm m2) = _ at hH'
    rw [G.toCanon_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hA hH'
    have hMult : ∀ z : ℂ, G.φ (G.e.symm m1) * (star (G.φ (G.e.symm m1)) * z * G.φ (G.e.symm m2)) *
        star (G.φ (G.e.symm m2)) = z := by
      intro z
      calc _ = (G.φ (G.e.symm m1) * star (G.φ (G.e.symm m1))) * z *
              (G.φ (G.e.symm m2) * star (G.φ (G.e.symm m2))) := by ring
        _ = z := by rw [G.hφ, G.hφ, one_mul, mul_one]
    have hA_eq := congrArg (fun x => G.φ (G.e.symm m1) * x * star (G.φ (G.e.symm m2))) hA
    have hH_eq := congrArg (fun x => G.φ (G.e.symm m1) * x * star (G.φ (G.e.symm m2))) hH'
    dsimp only at hA_eq hH_eq
    rw [hMult (A m1 m2)] at hA_eq
    rw [hMult (H m1 m2)] at hH_eq
    rw [hA_eq]
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul] at hA_eq hH_eq ⊢
    by_cases hm : m1 = m2
    · subst hm
      simp only [↓reduceIte]
      have h1 : G.φ (G.e.symm m1) * (d (G.e.symm m1) + c * weightedSignedC4H G.cs G.sn (G.e.symm m1) (G.e.symm m1)) *
            star (G.φ (G.e.symm m1)) =
          (G.φ (G.e.symm m1) * star (G.φ (G.e.symm m1))) * d (G.e.symm m1) +
          (c / (G.α : ℂ)) * (G.φ (G.e.symm m1) * ((G.α : ℂ) * weightedSignedC4H G.cs G.sn (G.e.symm m1) (G.e.symm m1)) *
            star (G.φ (G.e.symm m1))) := by
        field_simp [hαc]
      rw [h1, G.hφ, one_mul, ← hH_eq]
    · have hm' : G.e.symm m1 ≠ G.e.symm m2 := fun h0 => hm (G.e.symm.injective h0)
      simp only [hm, hm', ↓reduceIte, zero_add]
      have h1 : G.φ (G.e.symm m1) * (c * weightedSignedC4H G.cs G.sn (G.e.symm m1) (G.e.symm m2)) *
            star (G.φ (G.e.symm m2)) =
          (c / (G.α : ℂ)) * (G.φ (G.e.symm m1) * ((G.α : ℂ) * weightedSignedC4H G.cs G.sn (G.e.symm m1) (G.e.symm m2)) *
            star (G.φ (G.e.symm m2))) := by
        field_simp [hαc]
      rw [h1, ← hH_eq]

theorem WeightedSignedC4Gauge.sectorP_herm {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (s : Qubit) : (G.sectorP s).IsHermitian := by
  rw [Matrix.IsHermitian]
  simp only [WeightedSignedC4Gauge.sectorP, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (weightedSignedC4P_herm G.cs G.sn s).eq, Matrix.mul_assoc]

theorem WeightedSignedC4Gauge.sectorP_idem {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (s : Qubit) : G.sectorP s * G.sectorP s = G.sectorP s := by
  simp only [WeightedSignedC4Gauge.sectorP, Matrix.submatrix_mul_equiv]
  congr 1
  calc Matrix.diagonal G.φ * weightedSignedC4P G.cs G.sn s * (Matrix.diagonal G.φ)ᴴ *
        (Matrix.diagonal G.φ * weightedSignedC4P G.cs G.sn s * (Matrix.diagonal G.φ)ᴴ)
      = Matrix.diagonal G.φ * weightedSignedC4P G.cs G.sn s *
          ((Matrix.diagonal G.φ)ᴴ * Matrix.diagonal G.φ) *
          weightedSignedC4P G.cs G.sn s * (Matrix.diagonal G.φ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal G.φ * (weightedSignedC4P G.cs G.sn s * weightedSignedC4P G.cs G.sn s) *
          (Matrix.diagonal G.φ)ᴴ := by
        rw [G.diag_unitary_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal G.φ * weightedSignedC4P G.cs G.sn s * (Matrix.diagonal G.φ)ᴴ := by
        rw [weightedSignedC4P_idem G.cs G.sn G.hcs s]

theorem WeightedSignedC4Gauge.sectorP_orth {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (s t : Qubit) (hst : s ≠ t) : G.sectorP s * G.sectorP t = 0 := by
  simp only [WeightedSignedC4Gauge.sectorP, Matrix.submatrix_mul_equiv]
  have h0 : Matrix.diagonal G.φ * weightedSignedC4P G.cs G.sn s * (Matrix.diagonal G.φ)ᴴ *
      (Matrix.diagonal G.φ * weightedSignedC4P G.cs G.sn t * (Matrix.diagonal G.φ)ᴴ) = 0 := by
    calc _ = Matrix.diagonal G.φ * weightedSignedC4P G.cs G.sn s *
              ((Matrix.diagonal G.φ)ᴴ * Matrix.diagonal G.φ) *
              weightedSignedC4P G.cs G.sn t * (Matrix.diagonal G.φ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal G.φ * (weightedSignedC4P G.cs G.sn s * weightedSignedC4P G.cs G.sn t) *
            (Matrix.diagonal G.φ)ᴴ := by
          rw [G.diag_unitary_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [weightedSignedC4P_orth G.cs G.sn G.hcs s t hst, Matrix.mul_zero, Matrix.zero_mul]
  rw [h0]; rfl

theorem WeightedSignedC4Gauge.sectorP_sum {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) : G.sectorP 0 + G.sectorP 1 = 1 := by
  have h1 : Matrix.diagonal G.φ * weightedSignedC4P G.cs G.sn 0 * (Matrix.diagonal G.φ)ᴴ +
      Matrix.diagonal G.φ * weightedSignedC4P G.cs G.sn 1 * (Matrix.diagonal G.φ)ᴴ = 1 := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, weightedSignedC4P_sum G.cs G.sn, Matrix.mul_one,
      G.diag_unitary_right]
  ext m1 m2
  have h := congrFun (congrFun h1 (G.e.symm m1)) (G.e.symm m2)
  simpa [WeightedSignedC4Gauge.sectorP, Matrix.add_apply, Matrix.submatrix_apply, Matrix.one_apply,
    Equiv.symm_apply_eq] using h

/-- **Direct Weighted Signed-`C_4` `MAT(g^2)`, `MAT((g^2)ᴴ)`, `POP(g)`, `POP(gᴴ)` Extraction from `ctx : QuantumContext B`:** -/
theorem ctx_weightedSignedC4_gauge_localA_sq_and_adj_in_L
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (G : WeightedSignedC4Gauge (Qubit × B) H)
    (b0 : Qubit) (w0 : ℂ) (hw0 : w0 ≠ 0)
    (hω_b0 : ∀ a1 a2 : Qubit, ctx.ω.matrix (a1, b0) (a2, b0) = if a1 = a2 then w0 else 0)
    (hMarg : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 = if a1 = a2 then ((1 / 2 : ℝ) : ℂ) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    let gC := G.toCanonLocal g
    let g2C := gC * gC
    InWeightedSignedC4L G.cs G.sn ((gBlk g2C 0 0)ᴴ * gBlk g2C 1 0 + (gBlk g2C 0 1)ᴴ * gBlk g2C 1 1) ∧
    InWeightedSignedC4L G.cs G.sn (gBlk g2C 0 0 * (gBlk g2C 0 1)ᴴ + gBlk g2C 1 0 * (gBlk g2C 1 1)ᴴ) ∧
    (∀ k : Fin 4, InWeightedSignedC4L G.cs G.sn
      (ketBra (fun i => star (gBlk gC 0 0 k i)) (fun i => star (gBlk gC 0 0 k i)) +
       ketBra (fun i => star (gBlk gC 1 0 k i)) (fun i => star (gBlk gC 1 0 k i)) +
       ketBra (fun i => star (gBlk gC 0 1 k i)) (fun i => star (gBlk gC 0 1 k i)) +
       ketBra (fun i => star (gBlk gC 1 1 k i)) (fun i => star (gBlk gC 1 1 k i)))) ∧
    (∀ k : Fin 4, InWeightedSignedC4L G.cs G.sn
      (ketBra (fun i => star (gBlk gCᴴ 0 0 k i)) (fun i => star (gBlk gCᴴ 0 0 k i)) +
       ketBra (fun i => star (gBlk gCᴴ 1 0 k i)) (fun i => star (gBlk gCᴴ 1 0 k i)) +
       ketBra (fun i => star (gBlk gCᴴ 0 1 k i)) (fun i => star (gBlk gCᴴ 0 1 k i)) +
       ketBra (fun i => star (gBlk gCᴴ 1 1 k i)) (fun i => star (gBlk gCᴴ 1 1 k i)))) := by
  intro gC g2C
  have hg2 : localLiftA (g * g) ∈ ctx.G := by
    rw [← localLiftA_mul]; exact ctx.hG_mul _ hg _ hg
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hMatOf : ∀ (u : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftA u ∈ ctx.G →
      InWeightedSignedC4L G.cs G.sn
        ((gBlk (G.toCanonLocal u) 0 0)ᴴ * gBlk (G.toCanonLocal u) 1 0 +
         (gBlk (G.toCanonLocal u) 0 1)ᴴ * gBlk (G.toCanonLocal u) 1 1) := by
    intro u hu
    have hW := localA_matter_weighted_gram_in_L ctx H hDiag hNe hKern u hu 1 0 b0 b0
    simp only [Fin.sum_univ_two, hω_b0, ↓reduceIte, zero_ne_one, one_ne_zero, zero_smul,
      add_zero, zero_add, ← smul_add] at hW
    have hL := inStrictB2L_smul w0⁻¹ hW
    rw [smul_smul, inv_mul_cancel₀ hw0, one_smul] at hL
    rw [G.inStrictB2L_iff] at hL
    have hEq : G.toCanon ((gBlk u 0 0)ᴴ * gBlk u 1 0 + (gBlk u 0 1)ᴴ * gBlk u 1 1) =
        (gBlk (G.toCanonLocal u) 0 0)ᴴ * gBlk (G.toCanonLocal u) 1 0 +
        (gBlk (G.toCanonLocal u) 0 1)ᴴ * gBlk (G.toCanonLocal u) 1 1 := by
      rw [G.toCanon_add, G.toCanon_mul, G.toCanon_mul, G.toCanon_conjTranspose,
        G.toCanon_conjTranspose]
      simp only [WeightedSignedC4Gauge.gBlk_toCanonLocal]
    rwa [hEq] at hL
  have hPopOf : ∀ (u : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftA u ∈ ctx.G → ∀ k : Fin 4,
      InWeightedSignedC4L G.cs G.sn
        (ketBra (fun i => star (gBlk (G.toCanonLocal u) 0 0 k i)) (fun i => star (gBlk (G.toCanonLocal u) 0 0 k i)) +
         ketBra (fun i => star (gBlk (G.toCanonLocal u) 1 0 k i)) (fun i => star (gBlk (G.toCanonLocal u) 1 0 k i)) +
         ketBra (fun i => star (gBlk (G.toCanonLocal u) 0 1 k i)) (fun i => star (gBlk (G.toCanonLocal u) 0 1 k i)) +
         ketBra (fun i => star (gBlk (G.toCanonLocal u) 1 1 k i)) (fun i => star (gBlk (G.toCanonLocal u) 1 1 k i))) := by
    intro u hu k
    have hMarg' : ∀ a1 a2 : Qubit,
        matterMarginalA ctx.ω.matrix a1 a2 =
          if a1 = a2 then (if a1 = 0 then ((1 / 2 : ℝ) : ℂ) else ((1 / 2 : ℝ) : ℂ)) else 0 := by
      intro a1 a2; rw [hMarg a1 a2]; by_cases h : a1 = a2 <;> simp [h]
    obtain ⟨hPopEq, dM, cM, hDM⟩ :=
      localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern (1 / 2) (1 / 2) hMarg' u hu (G.e k)
    have hL : InStrictB2L H (compressedEffect ctx.ω.matrix (localLiftA u) (G.e k)) :=
      ⟨fun i => (dM i : ℂ), (cM : ℂ), hDM⟩
    have hL2 := inStrictB2L_smul (2 : ℂ) hL
    rw [G.inStrictB2L_iff] at hL2
    have hKB : ∀ a' a : Qubit,
        G.toCanon (ketBra (fun m => star (gBlk u a' a (G.e k) m)) (fun m => star (gBlk u a' a (G.e k) m))) =
        ketBra (fun i => star (gBlk (G.toCanonLocal u) a' a k i))
               (fun i => star (gBlk (G.toCanonLocal u) a' a k i)) := by
      intro a' a
      ext i j
      rw [G.toCanon_apply]
      simp only [WeightedSignedC4Gauge.toCanonLocal, gBlk, ketBra, Matrix.vecMulVec_apply,
        Pi.star_apply, star_star, star_mul']
      linear_combination -(star (G.φ i) * star (u (a', G.e k) (a, G.e i)) * u (a', G.e k) (a, G.e j) * G.φ j) * G.hφ k
    have hEq2 : G.toCanon ((2 : ℂ) • compressedEffect ctx.ω.matrix (localLiftA u) (G.e k)) =
        ketBra (fun i => star (gBlk (G.toCanonLocal u) 0 0 k i)) (fun i => star (gBlk (G.toCanonLocal u) 0 0 k i)) +
        ketBra (fun i => star (gBlk (G.toCanonLocal u) 1 0 k i)) (fun i => star (gBlk (G.toCanonLocal u) 1 0 k i)) +
        ketBra (fun i => star (gBlk (G.toCanonLocal u) 0 1 k i)) (fun i => star (gBlk (G.toCanonLocal u) 0 1 k i)) +
        ketBra (fun i => star (gBlk (G.toCanonLocal u) 1 1 k i)) (fun i => star (gBlk (G.toCanonLocal u) 1 1 k i)) := by
      rw [hPopEq]
      have hTwo : (2 : ℂ) • (((1 / 2 : ℝ) : ℂ) •
            (ketBra (fun m => star (gBlk u 0 0 (G.e k) m)) (fun m => star (gBlk u 0 0 (G.e k) m)) +
             ketBra (fun m => star (gBlk u 1 0 (G.e k) m)) (fun m => star (gBlk u 1 0 (G.e k) m))) +
          ((1 / 2 : ℝ) : ℂ) •
            (ketBra (fun m => star (gBlk u 0 1 (G.e k) m)) (fun m => star (gBlk u 0 1 (G.e k) m)) +
             ketBra (fun m => star (gBlk u 1 1 (G.e k) m)) (fun m => star (gBlk u 1 1 (G.e k) m)))) =
          ketBra (fun m => star (gBlk u 0 0 (G.e k) m)) (fun m => star (gBlk u 0 0 (G.e k) m)) +
          ketBra (fun m => star (gBlk u 1 0 (G.e k) m)) (fun m => star (gBlk u 1 0 (G.e k) m)) +
          ketBra (fun m => star (gBlk u 0 1 (G.e k) m)) (fun m => star (gBlk u 0 1 (G.e k) m)) +
          ketBra (fun m => star (gBlk u 1 1 (G.e k) m)) (fun m => star (gBlk u 1 1 (G.e k) m)) := by
        ext r s
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        push_cast; ring
      rw [hTwo, G.toCanon_add, G.toCanon_add, G.toCanon_add, hKB 0 0, hKB 1 0, hKB 0 1, hKB 1 1]
    rwa [hEq2] at hL2
  refine ⟨?_, ?_, hPopOf g hg, ?_⟩
  · have h1 := hMatOf (g * g) hg2
    rwa [G.toCanonLocal_mul] at h1
  · have hg2Adj : localLiftA (g * g)ᴴ ∈ ctx.G := by
      rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hg2
    have h2 := hMatOf (g * g)ᴴ hg2Adj
    rw [G.toCanonLocal_conjTranspose, G.toCanonLocal_mul] at h2
    have hBlkAdj : ∀ a' a : Qubit, gBlk g2Cᴴ a' a = (gBlk g2C a a')ᴴ := by
      intro a' a; ext i j; rfl
    have h2' : InWeightedSignedC4L G.cs G.sn
        ((gBlk g2Cᴴ 0 0)ᴴ * gBlk g2Cᴴ 1 0 + (gBlk g2Cᴴ 0 1)ᴴ * gBlk g2Cᴴ 1 1) := h2
    simpa only [hBlkAdj, Matrix.conjTranspose_conjTranspose] using h2'
  · intro k
    have h4 := hPopOf gᴴ hgAdj k
    rwa [G.toCanonLocal_conjTranspose] at h4

/-- Sector-monomial gate with bijective qubit permutations `πA, πB : Qubit → Equiv.Perm Qubit`
(automatic for every monomial `U_A` in Structure I!). Closed under `1`, `*`, AND `ᴴ`! -/
def IsSectorMonomialABPerm {M : Type} [Fintype M] [DecidableEq M]
    (P : Qubit → CMatrix M M) (W : CMatrix (Whole M) (Whole M)) : Prop :=
  ∃ (πA πB : Qubit → Equiv.Perm Qubit) (σ : Qubit ≃ Qubit)
    (V : Qubit → Qubit → Qubit → CMatrix M M),
    ∀ (a' b' : Qubit) (m' : M) (a b : Qubit) (m : M),
      W ((a', b'), m') ((a, b), m) =
        ∑ s : Qubit,
          if a' = πA s a ∧ b' = πB s b then (P (σ s) * V a b s * P s) m' m else 0

theorem IsSectorMonomialABPerm.toAB {M : Type} [Fintype M] [DecidableEq M]
    {P : Qubit → CMatrix M M} {W : CMatrix (Whole M) (Whole M)}
    (h : IsSectorMonomialABPerm P W) : IsSectorMonomialAB P W := by
  rcases h with ⟨πA, πB, σ, V, hW⟩
  exact ⟨fun a s => πA s a, fun b s => πB s b, σ, V, hW⟩

theorem isSectorMonomialABPerm_conjTranspose {M : Type} [Fintype M] [DecidableEq M]
    (P : Qubit → CMatrix M M) (hHerm : ∀ s, (P s).IsHermitian)
    {W : CMatrix (Whole M) (Whole M)} (hW : IsSectorMonomialABPerm P W) :
    IsSectorMonomialABPerm P Wᴴ := by
  rcases hW with ⟨πA, πB, σ, V, hW⟩
  refine ⟨fun t => (πA (σ.symm t)).symm, fun t => (πB (σ.symm t)).symm, σ.symm,
    fun a b t => (V ((πA (σ.symm t)).symm a) ((πB (σ.symm t)).symm b) (σ.symm t))ᴴ, ?_⟩
  intro a' b' m' a b m
  simp only [Matrix.conjTranspose_apply, hW a b m a' b' m', star_sum]
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hIff : (a = πA (σ.symm t) a' ∧ b = πB (σ.symm t) b') ↔
      (a' = (πA (σ.symm t)).symm a ∧ b' = (πB (σ.symm t)).symm b) := by
    constructor
    · rintro ⟨ha, hb⟩; exact ⟨by rw [ha, Equiv.symm_apply_apply], by rw [hb, Equiv.symm_apply_apply]⟩
    · rintro ⟨ha, hb⟩; exact ⟨by rw [ha, Equiv.apply_symm_apply], by rw [hb, Equiv.apply_symm_apply]⟩
  by_cases hcond : a' = (πA (σ.symm t)).symm a ∧ b' = (πB (σ.symm t)).symm b
  · have hcond' : a = πA (σ.symm t) a' ∧ b = πB (σ.symm t) b' := hIff.mpr hcond
    rw [if_pos hcond', if_pos hcond, Equiv.apply_symm_apply]
    have hCT : (P (σ.symm t) * (V a' b' (σ.symm t))ᴴ * P t) m' m =
        star ((P t * V a' b' (σ.symm t) * P (σ.symm t)) m m') := by
      have hM : (P t * V a' b' (σ.symm t) * P (σ.symm t))ᴴ =
          P (σ.symm t) * (V a' b' (σ.symm t))ᴴ * P t := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hHerm t).eq, (hHerm (σ.symm t)).eq,
          Matrix.mul_assoc]
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM m') m).symm
    rw [← hcond.1, ← hcond.2]
    exact hCT.symm
  · have hcond' : ¬ (a = πA (σ.symm t) a' ∧ b = πB (σ.symm t) b') := fun h0 => hcond (hIff.mp h0)
    rw [if_neg hcond', if_neg hcond, star_zero]

/-- `PreservesZOnA` is closed under conjugate transpose (3-line proof since `π : Qubit ≃ Qubit`!). -/
theorem preservesZOnA_conjTranspose {M : Type*}
    (k : CMatrix (Qubit × M) (Qubit × M)) (hPres : PreservesZOnA k) : PreservesZOnA kᴴ := by
  rcases hPres with ⟨π, hπ⟩
  refine ⟨π.symm, fun a1 a2 m1 m2 hne => ?_⟩
  simp only [Matrix.conjTranspose_apply]
  have hne' : a2 ≠ π a1 := fun h0 => hne (by rw [h0, Equiv.symm_apply_apply])
  rw [hπ a2 a1 m2 m1 hne', star_zero]

/-- `PreservesZOnA` is closed under multiplication. -/
theorem preservesZOnA_mul {M : Type*} [Fintype M] [DecidableEq M]
    (g k : CMatrix (Qubit × M) (Qubit × M))
    (hg : PreservesZOnA g) (hk : PreservesZOnA k) :
    PreservesZOnA (g * k) := by
  rcases hg with ⟨πg, hπg⟩
  rcases hk with ⟨πk, hπk⟩
  refine ⟨πk.trans πg, fun a1 a2 m1 m2 hne => ?_⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
  by_cases hb : b = πk a2
  · subst hb
    rw [hπg a1 (πk a2) m1 m (by simpa [Equiv.trans_apply] using hne), zero_mul]
  · rw [hπk b a2 m m2 hb, mul_zero]

/-- **10-Line `g_A * k_A` Active-Times-`PreservesZ` Group Lift (`siteA_all_sectorMonomial_or_all_preservesZ`):**
For ANY orthogonal complete projector family `P : Qubit → CMatrix (Qubit × B) (Qubit × B)`
(covering EVERY weighted signed-`C_4` `G.sectorP` AND `K_3`!) and ANY `ctx : QuantumContext B`:
if every non-`PreservesZOnA` local `A`-gate in `ctx.G` is `IsSectorMonomialABPerm P`, then EITHER
every local `A`-gate in `ctx.G` satisfies `PreservesZOnA`, OR every local `A`-gate in `ctx.G`
(active AND `PreservesZOnA` alike!) satisfies `IsSectorMonomialAB P`! -/
theorem siteA_all_sectorMonomial_or_all_preservesZ
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (P : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hHerm : ∀ s, (P s).IsHermitian)
    (hOrth : ∀ s t : Qubit, s ≠ t → P s * P t = 0)
    (hActive : ∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      localLiftA g ∈ ctx.G → ¬ PreservesZOnA g → IsSectorMonomialABPerm P (localLiftA g)) :
    (∀ g, localLiftA g ∈ ctx.G → PreservesZOnA g) ∨
    (∀ g, localLiftA g ∈ ctx.G → IsSectorMonomialAB P (localLiftA g)) := by
  by_cases hAllPres : ∀ g, localLiftA g ∈ ctx.G → PreservesZOnA g
  · exact Or.inl hAllPres
  · right
    push_neg at hAllPres
    obtain ⟨g0, hg0_mem, hg0_notPres⟩ := hAllPres
    have hg0_perm : IsSectorMonomialABPerm P (localLiftA g0) := hActive g0 hg0_mem hg0_notPres
    have hg0_adj_ab : IsSectorMonomialAB P (localLiftA g0)ᴴ :=
      (isSectorMonomialABPerm_conjTranspose P hHerm hg0_perm).toAB
    intro k hk_mem
    by_cases hk_pres : PreservesZOnA k
    · have hgk_mem : localLiftA (g0 * k) ∈ ctx.G := by
        rw [← localLiftA_mul]; exact ctx.hG_mul _ hg0_mem _ hk_mem
      have hgk_notPres : ¬ PreservesZOnA (g0 * k) := by
        intro hgk_pres
        have hk_unit : kᴴ * k = 1 := localLiftA_unitary_left k (ctx.hG_unit _ hk_mem).1
        have hk_unit_r : k * kᴴ = 1 := mul_eq_one_comm.mp hk_unit
        have hk_adj_pres : PreservesZOnA kᴴ := preservesZOnA_conjTranspose k hk_pres
        have hg0_pres : PreservesZOnA g0 := by
          have hEq : (g0 * k) * kᴴ = g0 := by rw [Matrix.mul_assoc, hk_unit_r, Matrix.mul_one]
          rw [← hEq]
          exact preservesZOnA_mul (g0 * k) kᴴ hgk_pres hk_adj_pres
        exact hg0_notPres hg0_pres
      have hgk_ab : IsSectorMonomialAB P (localLiftA (g0 * k)) :=
        (hActive (g0 * k) hgk_mem hgk_notPres).toAB
      have hMul : (localLiftA g0)ᴴ * localLiftA (g0 * k) = localLiftA k := by
        rw [← localLiftA_mul, ← Matrix.mul_assoc, (ctx.hG_unit _ hg0_mem).1, Matrix.one_mul]
      rw [← hMul]
      exact isSectorMonomialAB_mul P hOrth _ _ hg0_adj_ab hgk_ab
    · exact (hActive k hk_mem hk_pres).toAB

/-- Symmetric `g_B * k_B` active-times-`PreservesZ` group lift on site `B`. -/
theorem siteB_all_sectorMonomial_or_all_preservesZ
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (P : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hHerm : ∀ s, (P s).IsHermitian)
    (hOrth : ∀ s t : Qubit, s ≠ t → P s * P t = 0)
    (hActive : ∀ h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      localLiftB h ∈ ctx.G → ¬ PreservesZOnA h → IsSectorMonomialABPerm P (localLiftB h)) :
    (∀ h, localLiftB h ∈ ctx.G → PreservesZOnA h) ∨
    (∀ h, localLiftB h ∈ ctx.G → IsSectorMonomialAB P (localLiftB h)) := by
  by_cases hAllPres : ∀ h, localLiftB h ∈ ctx.G → PreservesZOnA h
  · exact Or.inl hAllPres
  · right
    push_neg at hAllPres
    obtain ⟨h0, hh0_mem, hh0_notPres⟩ := hAllPres
    have hh0_perm : IsSectorMonomialABPerm P (localLiftB h0) := hActive h0 hh0_mem hh0_notPres
    have hh0_adj_ab : IsSectorMonomialAB P (localLiftB h0)ᴴ :=
      (isSectorMonomialABPerm_conjTranspose P hHerm hh0_perm).toAB
    intro k hk_mem
    by_cases hk_pres : PreservesZOnA k
    · have hhk_mem : localLiftB (h0 * k) ∈ ctx.G := by
        rw [← localLiftB_mul]; exact ctx.hG_mul _ hh0_mem _ hk_mem
      have hhk_notPres : ¬ PreservesZOnA (h0 * k) := by
        intro hhk_pres
        have hk_unit : kᴴ * k = 1 := by
          have hu := (ctx.hG_unit _ hk_mem).1
          rw [localLiftB_conjTranspose, localLiftB_mul] at hu
          ext ⟨b', m'⟩ ⟨b, m⟩
          simpa [localLiftB_apply, Matrix.one_apply] using
            congrFun (congrFun hu ((0, b'), m')) ((0, b), m)
        have hk_unit_r : k * kᴴ = 1 := mul_eq_one_comm.mp hk_unit
        have hk_adj_pres : PreservesZOnA kᴴ := preservesZOnA_conjTranspose k hk_pres
        have hh0_pres : PreservesZOnA h0 := by
          have hEq : (h0 * k) * kᴴ = h0 := by rw [Matrix.mul_assoc, hk_unit_r, Matrix.mul_one]
          rw [← hEq]
          exact preservesZOnA_mul (h0 * k) kᴴ hhk_pres hk_adj_pres
        exact hh0_notPres hh0_pres
      have hhk_ab : IsSectorMonomialAB P (localLiftB (h0 * k)) :=
        (hActive (h0 * k) hhk_mem hhk_notPres).toAB
      have hMul : (localLiftB h0)ᴴ * localLiftB (h0 * k) = localLiftB k := by
        rw [← localLiftB_mul, ← Matrix.mul_assoc, (ctx.hG_unit _ hh0_mem).1, Matrix.one_mul]
      rw [← hMul]
      exact isSectorMonomialAB_mul P hOrth _ _ hh0_adj_ab hhk_ab
    · exact (hActive k hk_mem hk_pres).toAB

/-- Helper: `localCircuit word = (word.reverse.map LocalLetter.toMatrix).prod`. -/
theorem localCircuit_eq_reverse_prod {B : Type} [Fintype B] [DecidableEq B]
    (word : List (LocalLetter B)) :
    localCircuit word = (word.reverse.map LocalLetter.toMatrix).prod := by
  induction word with
  | nil => rfl
  | cons l tl ih =>
    simp only [localCircuit, ih, List.reverse_cons, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton]

/-- **LITERAL `(ctx, word, hMem, ρM, hρM)` WEIGHTED SIGNED-`C_4` ARBITRARY-DEPTH PPT CLOSURE:**
Works directly against the literal `QuantumContext B` + `word : List (LocalLetter B)` +
`hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G` + `ρM.PosSemidef` signature for ANY `WeightedSignedC4Gauge`
(covering BOTH equal-weight signed `C_4` AND unequal-weight signed `C_4` like `U = (1/5)[[3,4],[-4,3]]`!). -/
theorem ctx_weightedSignedC4_twoSite_ppt
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (G : WeightedSignedC4Gauge (Qubit × B) H)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hActiveA : ∀ g, localLiftA g ∈ ctx.G → ¬ PreservesZOnA g →
      IsSectorMonomialABPerm G.sectorP (localLiftA g))
    (hActiveB : ∀ h, localLiftB h ∈ ctx.G → ¬ PreservesZOnA h →
      IsSectorMonomialABPerm G.sectorP (localLiftB h)) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hA := siteA_all_sectorMonomial_or_all_preservesZ ctx G.sectorP
    G.sectorP_herm G.sectorP_orth hActiveA
  have hB := siteB_all_sectorMonomial_or_all_preservesZ ctx G.sectorP
    G.sectorP_herm G.sectorP_orth hActiveB
  rcases hA with hAllPresA | hAllMonoA
  · have hωZA : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0 := by
      intro a1 a2 b1 b2 ha
      rw [hω, Matrix.diagonal_apply]
      have hne : (a1, b1) ≠ (a2, b2) := fun h => ha (congrArg Prod.fst h)
      simp [hne]
    exact oneSite_Z_invariance_ppt ctx.ω.matrix ctx.ω.positive hωZA word
      (fun g hg => hAllPresA g (hMem (.siteA g) hg)) ρM hρM
  · rcases hB with hAllPresB | hAllMonoB
    · have hωZB : ∀ a1 a2 b1 b2 : Qubit, b1 ≠ b2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0 := by
        intro a1 a2 b1 b2 hb
        rw [hω, Matrix.diagonal_apply]
        have hne : (a1, b1) ≠ (a2, b2) := fun h => hb (congrArg Prod.snd h)
        simp [hne]
      exact signedC4_interleaved_structI_II_oneSite_arbitrary_depth_ppt
        ctx.ω.matrix ctx.ω.positive hωZB word
        (fun h hh => hAllPresB h (hMem (.siteB h) hh)) ρM hρM
    · have hEvery : ∀ W ∈ word.reverse.map LocalLetter.toMatrix,
          IsSectorMonomialAB G.sectorP W := by
        intro W hW
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hW
        have hl' : l ∈ word := List.mem_reverse.mp hl
        cases l with
        | siteA g => exact hAllMonoA g (hMem (.siteA g) hl')
        | siteB h => exact hAllMonoB h (hMem (.siteB h) hl')
      have hProdMono : IsSectorMonomialAB G.sectorP (localCircuit word) := by
        rw [localCircuit_eq_reverse_prod]
        exact isSectorMonomialAB_list_prod G.sectorP G.sectorP_idem G.sectorP_orth G.sectorP_sum
          _ hEvery
      rw [hω]
      exact signedC4_all_structI_arbitrary_depth_ppt G.sectorP G.sectorP_herm G.sectorP_orth
        (localCircuit word) hProdMono w hw ρM hρM

/-- **Direct `not_gie` Return of `ctx_weightedSignedC4_twoSite_ppt`:** -/
theorem ctx_weightedSignedC4_twoSite_not_gie
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (m : Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (G : WeightedSignedC4Gauge (Qubit × B) H)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρM) * ctx.Tᴴ))
    (hActiveA : ∀ g, localLiftA g ∈ ctx.G → ¬ PreservesZOnA g →
      IsSectorMonomialABPerm G.sectorP (localLiftA g))
    (hActiveB : ∀ h, localLiftB h ∈ ctx.G → ¬ PreservesZOnA h →
      IsSectorMonomialABPerm G.sectorP (localLiftB h)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, ← hT]
  exact ctx_weightedSignedC4_twoSite_ppt ctx H G w hw hω word hMem ρM hρM hActiveA hActiveB

end WeightedSignedC4AndGroupLiftDispatch

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch
