import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1

/-!
# Headline `.quantum` Branch — Rank `r = 2` & `r = 1` Diagonal B1 Closure & Top-Level Assembly

This module completes the Diagonal B1 (`IsDiagonalB1 ctx`) and Order-Preserving `.quantum`
closure (importing `HeadlineShadowGQuantumContext` and `HeadlineShadowGQuantumB1`):

- **Section 1:** Universal 3-line `theorem_2F_product_states` (orthogonal row spaces imply product
  states with orthonormal mediator factors) and its immediate corollaries:
  - `oneSite_pure_slice_product` (unified `Theorem 2E` & `Theorem 5B.1` product-state rigidity);
  - `r1_pure_diagonal_b1_ppt` (100% of pure `r = 1` across arbitrary finite `B` and arbitrary depth).
- **Section 2:** Universal `r = 2` canonical local-unitary normal form (`Type-I` vs `Type-II`,
  `r2_sliceA_normal_form`, `r2_canonical_pure_product`).
- **Section 3:** Rank `r = 2` Diagonal B1 closure (`quantum_diagonal_b1_r2_ppt`).
- **Section 4:** Rank `r = 1` Diagonal B1 closure (`quantum_diagonal_b1_r1_ppt`).
- **Section 5:** Top-level exports `quantum_diagonal_b1_ppt` and `quantum_orderPreserving_ppt`.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1R12

open SixBirdsQGGR.Verdict.FrozenCarrier
open SixBirdsQGGR.Verdict.Semantics
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ### Section 1: Universal 3-Line Orthogonal-Row-Space Product Theorem (`Theorem 2F`) -/

section Theorem2F

/-- Standard Hermitian inner product on `M → ℂ` (linear in the right argument, conjugate-linear in
the left): `vecIP u v = ∑ m, star (u m) * v m`. -/
def vecIP {M : Type*} [Fintype M] (u v : M → ℂ) : ℂ :=
  ∑ m : M, star (u m) * v m

theorem vecIP_self_eq_sum_norm_sq {M : Type*} [Fintype M] (u : M → ℂ) :
    vecIP u u = ((∑ m : M, ‖u m‖ ^ 2 : ℝ) : ℂ) := by
  simp only [vecIP, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem vecIP_self_re_nonneg {M : Type*} [Fintype M] (u : M → ℂ) :
    0 ≤ (vecIP u u).re := by
  rw [vecIP_self_eq_sum_norm_sq, Complex.ofReal_re]
  exact Finset.sum_nonneg fun m _ => sq_nonneg _

theorem vecIP_self_eq_zero_iff {M : Type*} [Fintype M] (u : M → ℂ) :
    vecIP u u = 0 ↔ u = 0 := by
  rw [vecIP_self_eq_sum_norm_sq, Complex.ofReal_eq_zero]
  constructor
  · intro h
    ext m
    have h0 : ‖u m‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (‖u k‖))).mp h m (Finset.mem_univ m)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro h; subst h; simp

theorem vecIP_smul_right {M : Type*} [Fintype M] (c : ℂ) (u v : M → ℂ) :
    vecIP u (c • v) = c * vecIP u v := by
  simp only [vecIP, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

theorem vecIP_smul_left {M : Type*} [Fintype M] (c : ℂ) (u v : M → ℂ) :
    vecIP (c • u) v = star c * vecIP u v := by
  simp only [vecIP, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

theorem vecIP_add_right {M : Type*} [Fintype M] (u v w : M → ℂ) :
    vecIP u (v + w) = vecIP u v + vecIP u w := by
  simp only [vecIP, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem vecIP_add_left {M : Type*} [Fintype M] (u v w : M → ℂ) :
    vecIP (u + v) w = vecIP u w + vecIP v w := by
  simp only [vecIP, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

theorem vecIP_conj_symm {M : Type*} [Fintype M] (u v : M → ℂ) :
    star (vecIP u v) = vecIP v u := by
  simp only [vecIP, star_sum, star_mul', star_star, mul_comm]

theorem vecIP_zero_right {M : Type*} [Fintype M] (u : M → ℂ) : vecIP u 0 = 0 := by
  simp [vecIP]

/-- Orthogonal complement of a vector `x : M → ℂ` as a `Submodule ℂ (M → ℂ)`. -/
def vecOrthSubmodule {M : Type*} [Fintype M] (x : M → ℂ) : Submodule ℂ (M → ℂ) where
  carrier := { y | vecIP x y = 0 }
  add_mem' := fun ha hb => by change vecIP x (_ + _) = 0; rw [vecIP_add_right, ha, hb, add_zero]
  zero_mem' := vecIP_zero_right x
  smul_mem' := fun c _ ha => by change vecIP x (c • _) = 0; rw [vecIP_smul_right, ha, mul_zero]

/-- For a pairwise orthogonal family of submodules of `M → ℂ`, `finrank` is additive over any
`Finset`. -/
theorem finrank_biSup_eq_sum_of_pairwise_vecIP_zero {ι M : Type*} [Fintype M] [DecidableEq ι]
    (R : ι → Submodule ℂ (M → ℂ))
    (hOrth : ∀ i j, i ≠ j → ∀ x ∈ R i, ∀ y ∈ R j, vecIP x y = 0)
    (s : Finset ι) :
    Module.finrank ℂ (⨆ i ∈ s, R i : Submodule ℂ (M → ℂ)) = ∑ i ∈ s, Module.finrank ℂ (R i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hSup : (⨆ i ∈ insert a s, R i : Submodule ℂ (M → ℂ)) = R a ⊔ (⨆ i ∈ s, R i) := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [hSup]
    have hInf : R a ⊓ (⨆ i ∈ s, R i) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x ⟨hxa, hxs⟩
      have hle : (⨆ i ∈ s, R i) ≤ vecOrthSubmodule x := by
        refine iSup₂_le fun i hi => ?_
        intro y hy
        have hai : a ≠ i := fun h => ha (h ▸ hi)
        exact hOrth a i hai x hxa y hy
      have hxx : vecIP x x = 0 := hle hxs
      exact (vecIP_self_eq_zero_iff x).mp hxx
    have hDim := Submodule.finrank_sup_add_finrank_inf_eq (R a) (⨆ i ∈ s, R i)
    rw [hInf, finrank_bot, add_zero] at hDim
    rw [hDim, ih]

/-- **Theorem 2F (3-Line Universal Orthogonal-Row-Space Product Theorem — Arbitrary Finite `D, M`):**
Let `Φ : M → D × M → ℂ` be `|M|` nonzero vectors satisfying `Tr_M(|Φ i⟩⟨Φ j|) = 0` for all `i ≠ j`
(i.e. `∑ m : M, Φ i (d1, m) * star (Φ j (d2, m)) = 0`). Then EVERY `Φ i` is a product state
`Φ i (d, m) = α i d * v i m` with `{v i}` an orthonormal basis of `M → ℂ`! -/
theorem theorem_2F_product_states {D M : Type*} [Fintype D] [Fintype M] [DecidableEq M]
    (Φ : M → D × M → ℂ)
    (hNz : ∀ i : M, Φ i ≠ 0)
    (hTr : ∀ i j : M, i ≠ j → ∀ d1 d2 : D,
      ∑ m : M, Φ i (d1, m) * star (Φ j (d2, m)) = 0) :
    ∃ (α : M → D → ℂ) (v : M → M → ℂ),
      (∀ i j : M, vecIP (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i : M, ∀ d : D, ∀ m : M, Φ i (d, m) = α i d * v i m) := by
  -- Row space `R i` = span of `{fun m => Φ i (d, m) | d : D}` in `M → ℂ`
  let rowVec : M → D → (M → ℂ) := fun i d m => Φ i (d, m)
  let R : M → Submodule ℂ (M → ℂ) := fun i => Submodule.span ℂ (Set.range (rowVec i))
  have hOrth : ∀ i j : M, i ≠ j → ∀ x ∈ R i, ∀ y ∈ R j, vecIP x y = 0 := by
    intro i j hij x hx y hy
    have hGen : ∀ d1 d2 : D, vecIP (rowVec i d1) (rowVec j d2) = 0 := by
      intro d1 d2
      have h0 := hTr j i (Ne.symm hij) d2 d1
      simpa [vecIP, rowVec, mul_comm] using h0
    have hLeft : ∀ d1 : D, ∀ z ∈ R j, vecIP (rowVec i d1) z = 0 := by
      intro d1
      have hle : R j ≤ vecOrthSubmodule (rowVec i d1) := by
        rw [Submodule.span_le]
        rintro _ ⟨d2, rfl⟩
        exact hGen d1 d2
      exact fun z hz => hle hz
    have hRight : R i ≤ vecOrthSubmodule y := by
      rw [Submodule.span_le]
      rintro _ ⟨d1, rfl⟩
      change vecIP y (rowVec i d1) = 0
      rw [← vecIP_conj_symm, hLeft d1 y hy, star_zero]
    have h0 : vecIP y x = 0 := hRight hx
    rw [← vecIP_conj_symm, h0, star_zero]
  have hPos : ∀ i : M, 1 ≤ Module.finrank ℂ (R i) := by
    intro i
    have hEx : ∃ d : D, rowVec i d ≠ 0 := by
      by_contra hAll; push_neg at hAll
      apply hNz i
      ext ⟨d, m⟩
      exact congrFun (hAll d) m
    obtain ⟨d, hd⟩ := hEx
    have hMem : rowVec i d ∈ R i := Submodule.subset_span ⟨d, rfl⟩
    have hpos : 0 < Module.finrank ℂ (R i) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨rowVec i d, hMem⟩, fun h => hd (congrArg Subtype.val h)⟩
    omega
  have hSumLe : ∑ i : M, Module.finrank ℂ (R i) ≤ Fintype.card M := by
    rw [← finrank_biSup_eq_sum_of_pairwise_vecIP_zero R hOrth Finset.univ]
    calc Module.finrank ℂ (⨆ i ∈ Finset.univ, R i : Submodule ℂ (M → ℂ))
        ≤ Module.finrank ℂ (M → ℂ) := Submodule.finrank_le _
      _ = Fintype.card M := Module.finrank_pi ℂ
  have hDim1 : ∀ i : M, Module.finrank ℂ (R i) = 1 := by
    intro i
    by_contra hne
    have hge2 : 2 ≤ Module.finrank ℂ (R i) := by have := hPos i; omega
    have hSumGe : Fintype.card M + 1 ≤ ∑ j : M, Module.finrank ℂ (R j) := by
      have hSplit : ∑ j : M, Module.finrank ℂ (R j) =
          Module.finrank ℂ (R i) + ∑ j ∈ Finset.univ.erase i, Module.finrank ℂ (R j) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have hRest : (Finset.univ.erase i).card ≤ ∑ j ∈ Finset.univ.erase i, Module.finrank ℂ (R j) := by
        simpa using Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hPos j)
      have hCard : (Finset.univ.erase i).card + 1 = Fintype.card M := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        have : 0 < Fintype.card M := Fintype.card_pos_iff.mpr ⟨i⟩
        omega
      omega
    omega
  -- Pick a unit generator `v i ∈ R i` for each `i`
  have hGen1 : ∀ i : M, ∃ u : M → ℂ, u ∈ R i ∧ vecIP u u = 1 ∧
      ∀ w ∈ R i, ∃ c : ℂ, w = c • u := by
    intro i
    have hpos : 0 < Module.finrank ℂ (R i) := by rw [hDim1 i]; omega
    obtain ⟨⟨u0, hu0⟩, hu0ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hu0_nz : u0 ≠ 0 := fun h => hu0ne (Subtype.ext h)
    have hNormPos : 0 < (vecIP u0 u0).re := by
      have hle := vecIP_self_re_nonneg u0
      have hne0 : vecIP u0 u0 ≠ 0 := mt (vecIP_self_eq_zero_iff u0).mp hu0_nz
      rw [vecIP_self_eq_sum_norm_sq] at hne0 ⊢
      rw [Complex.ofReal_re]
      have hneR : (∑ m : M, ‖u0 m‖ ^ 2 : ℝ) ≠ 0 := by
        intro h; apply hne0; rw [h]; simp
      exact lt_of_le_of_ne (Finset.sum_nonneg fun m _ => sq_nonneg _) (Ne.symm hneR)
    let r : ℝ := Real.sqrt (vecIP u0 u0).re
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hNormPos
    let u : M → ℂ := ((r⁻¹ : ℝ) : ℂ) • u0
    have hu_mem : u ∈ R i := (R i).smul_mem _ hu0
    have hu_unit : vecIP u u = 1 := by
      simp only [u, vecIP_smul_left, vecIP_smul_right, Complex.star_def, Complex.conj_ofReal]
      have hEqRe : vecIP u0 u0 = ((vecIP u0 u0).re : ℂ) := by
        rw [vecIP_self_eq_sum_norm_sq, Complex.ofReal_re]
      rw [hEqRe]
      have hSq : r * r = (vecIP u0 u0).re := Real.mul_self_sqrt hNormPos.le
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hR1 : r⁻¹ * r⁻¹ * (vecIP u0 u0).re = 1 := by
        rw [← hSq]; field_simp [hr_pos.ne']
      rw [hR1]; simp
    have hu_nz : (⟨u, hu_mem⟩ : R i) ≠ 0 := by
      intro h
      have h0 : u = 0 := congrArg Subtype.val h
      rw [h0, vecIP_zero_right] at hu_unit
      exact zero_ne_one hu_unit
    have hSpan : Submodule.span ℂ ({u} : Set (M → ℂ)) = R i := by
      have hle : Submodule.span ℂ ({u} : Set (M → ℂ)) ≤ R i :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
      have hFin : Module.finrank ℂ (Submodule.span ℂ ({u} : Set (M → ℂ))) = 1 :=
        finrank_span_singleton (fun h => hu_nz (Subtype.ext h))
      exact Submodule.eq_of_le_of_finrank_eq hle (hFin.trans (hDim1 i).symm)
    refine ⟨u, hu_mem, hu_unit, fun w hw => ?_⟩
    rw [← hSpan, Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    exact ⟨c, rfl⟩
  choose v hv_mem hv_unit hv_span using hGen1
  have hAlpha : ∀ i : M, ∀ d : D, ∃ c : ℂ, rowVec i d = c • v i := fun i d =>
    hv_span i (rowVec i d) (Submodule.subset_span ⟨d, rfl⟩)
  choose α hα using hAlpha
  refine ⟨α, v, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst hij; simp [hv_unit i]
    · simp [hij, hOrth i j hij (v i) (hv_mem i) (v j) (hv_mem j)]
  · intro i d m
    simpa [rowVec, Pi.smul_apply, smul_eq_mul] using congrFun (hα i d) m

/-- **Unified One-Site Pure-Slice Product Theorem (`Theorem 2E` & `Theorem 5B.1`):**
For ANY unitary `g` on `Qubit × M` and ANY nonzero vector `ψ : Qubit → ℂ` whose pure projector
`P_ψ = vecMulVec ψ (star ψ)` satisfies `partialTraceRight (g * (P_ψ ⊗ matUnit i j) * gᴴ) = 0`
for all `i ≠ j`, every state `g (|ψ, i⟩)` is a product state `|α i⟩_A ⊗ |v i⟩_M` with `{v i}`
an orthonormal basis of `M → ℂ`! -/
theorem oneSite_pure_slice_product {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : gᴴ * g = 1)
    (ψ : Qubit → ℂ) (hψ : ψ ≠ 0)
    (hAnn : ∀ i j : M, i ≠ j →
      partialTraceRight (g * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ matUnit i j) * gᴴ) = 0) :
    ∃ (α : M → Qubit → ℂ) (v : M → M → ℂ),
      (∀ i j : M, vecIP (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i : M, ∀ a : Qubit, ∀ m : M,
        (∑ c : Qubit, g (a, m) (c, i) * ψ c) = α i a * v i m) := by
  let Φ : M → Qubit × M → ℂ := fun i x => ∑ c : Qubit, g x (c, i) * ψ c
  have hNz : ∀ i : M, Φ i ≠ 0 := by
    intro i h0
    let e : Qubit × M → ℂ := fun x => if x.2 = i then ψ x.1 else 0
    have hge : g.mulVec e = 0 := by
      ext x
      have hx := congrFun h0 x
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, e, Φ, Pi.zero_apply] at hx ⊢
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · simpa using hx
      · intro m _ hm; apply Finset.sum_eq_zero; intro c _; simp [hm]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have he0 : e = 0 := by
      have h1 := congrArg gᴴ.mulVec hge
      rw [Matrix.mulVec_mulVec, hg, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    apply hψ
    ext c
    simpa [e] using congrFun he0 (c, i)
  have hTr : ∀ i j : M, i ≠ j → ∀ a1 a2 : Qubit,
      ∑ m : M, Φ i (a1, m) * star (Φ j (a2, m)) = 0 := by
    intro i j hij a1 a2
    have hE := congrFun (congrFun (hAnn i j hij) a1) a2
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, matUnit, Matrix.zero_apply] at hE
    rw [← hE]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j]
    · simp only [Φ, star_sum, star_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl fun c2 _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
      · simp only [and_self, ite_true, mul_one, Finset.sum_mul, Pi.star_apply]
        refine Finset.sum_congr rfl fun c1 _ => by ring
      · intro m1 _ hm1; apply Finset.sum_eq_zero; intro c1 _; simp [hm1]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro m2 _ hm2
      apply Finset.sum_eq_zero; intro c2 _
      simp [hm2]
    · intro h; exact (h (Finset.mem_univ j)).elim
  exact theorem_2F_product_states Φ hNz hTr

/-- **Corollary 2F.1 (100% Complete Pure `r = 1` Diagonal B1 Closure — Arbitrary Finite `B`, Arbitrary Depth):**
Whenever `ctx.ω.matrix = vecMulVec ψA (star ψA) ⊗ₖ vecMulVec ψB (star ψB)` is ANY pure product state
and `IsDiagonalB1 ctx`, every word `localCircuit word` produces a pure product output on every
basis input `|i⟩⟨i|`, hence is unconditionally separable and PPT on every PSD mediator density `ρM`! -/
theorem r1_pure_diagonal_b1_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (ψA ψB : Qubit → ℂ) (hψA : ψA ≠ 0) (hψB : ψB ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec ψA (star ψA) ⊗ₖ Matrix.vecMulVec ψB (star ψB))
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B)) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))).PosSemidef := by
  -- Induction on word length: for every `i`, `W (|ψA, ψB, i⟩) = |α i⟩_A ⊗ |β i⟩_B ⊗ |v i⟩_M`
  have hProd : ∀ w : List (LocalLetter B), (∀ l ∈ w, l.toMatrix ∈ ctx.G) →
      ∃ (α β : (Qubit × B) → Qubit → ℂ) (v : (Qubit × B) → (Qubit × B) → ℂ),
        ∀ (i m : Qubit × B) (a b : Qubit),
          (∑ p : Path, localCircuit w ((a, b), m) (p, i) * (ψA p.1 * ψB p.2)) =
            α i a * β i b * v i m := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨fun _ => ψA, fun _ => ψB, fun i m => if m = i then 1 else 0, ?_⟩
      intro i m a b
      simp only [localCircuit, Matrix.one_apply]
      by_cases hm : m = i
      · subst hm
        rw [Finset.sum_eq_single (a, b)]
        · simp
        · intro p _ hp; simp [Ne.symm hp]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hm, ite_false, mul_zero]
        exact Finset.sum_eq_zero fun p _ => by simp [Prod.ext_iff, hm]
    | append_singleton pre l ih =>
      intro hW
      have hPreW : ∀ x ∈ pre, x.toMatrix ∈ ctx.G := fun x hx => hW x (List.mem_append_left _ hx)
      obtain ⟨α0, β0, v0, hPre⟩ := ih hPreW
      let W' := localCircuit (pre ++ [l])
      have hW'_mem : W' ∈ ctx.G := localCircuit_mem_G ctx (pre ++ [l]) hW
      have hW'_unit : W'ᴴ * W' = 1 := (ctx.hG_unit W' hW'_mem).1
      -- Apply Theorem 2F (`D = Path`) directly to `Φ i (p, m) = (W' (|ψA, ψB, i⟩)) (p, m)`!
      let Φ : (Qubit × B) → Path × (Qubit × B) → ℂ := fun i x =>
        ∑ p : Path, W' x (p, i) * (ψA p.1 * ψB p.2)
      have hNz : ∀ i : Qubit × B, Φ i ≠ 0 := by
        intro i h0
        let e : Whole (Qubit × B) → ℂ := fun x => if x.2 = i then ψA x.1.1 * ψB x.1.2 else 0
        have hWe : W'.mulVec e = 0 := by
          ext x
          have hx := congrFun h0 x
          simp only [Matrix.mulVec, dotProduct, e, Φ, Pi.zero_apply] at hx ⊢
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
          · simpa using hx
          · intro m _ hm; apply Finset.sum_eq_zero; intro p _; simp [hm]
          · intro h; exact (h (Finset.mem_univ i)).elim
        have he0 : e = 0 := by
          have h1 := congrArg W'ᴴ.mulVec hWe
          rw [Matrix.mulVec_mulVec, hW'_unit, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          exact h1
        obtain ⟨a0, ha0⟩ : ∃ a0, ψA a0 ≠ 0 := by
          by_contra h; push_neg at h; exact hψA (funext h)
        obtain ⟨b0, hb0⟩ : ∃ b0, ψB b0 ≠ 0 := by
          by_contra h; push_neg at h; exact hψB (funext h)
        have := congrFun he0 ((a0, b0), i)
        simp only [e, ite_true, Pi.zero_apply, mul_eq_zero] at this
        exact this.elim ha0 hb0
      have hTr : ∀ i j : Qubit × B, i ≠ j → ∀ p1 p2 : Path,
          ∑ m : Qubit × B, Φ i (p1, m) * star (Φ j (p2, m)) = 0 := by
        intro i j hij p1 p2
        have hE := congrFun (congrFun (b1_annihilates_matter ctx hB1 W' hW'_mem i j hij) p1) p2
        simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, hω, Matrix.vecMulVec_apply, matUnit, Matrix.zero_apply] at hE
        rw [← hE]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j]
        · simp only [Φ, star_sum, star_mul', Finset.mul_sum]
          refine Finset.sum_congr rfl fun q2 _ => ?_
          conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i
            (fun m1 _ hm1 => Finset.sum_eq_zero fun q1 _ => by simp [hm1])
            (fun h => (h (Finset.mem_univ i)).elim)]
          simp only [and_self, ite_true, mul_one, Finset.sum_mul, Pi.star_apply]
          refine Finset.sum_congr rfl fun q1 _ => by ring
        · intro m2 _ hm2
          apply Finset.sum_eq_zero; intro q2 _
          simp [hm2]
        · intro h; exact (h (Finset.mem_univ j)).elim
      obtain ⟨Ψ, v', hv'_on, hΦ_eq⟩ := theorem_2F_product_states Φ hNz hTr
      have hW'_eq : W' = l.toMatrix * localCircuit pre := by
        simp only [W', localCircuit_append, localCircuit, Matrix.one_mul]
      -- Now split on `l = siteA g` vs `l = siteB h`: one tensor factor stays fixed, forcing the other to factor!
      cases l with
      | siteA g =>
        -- `Φ i ((a, b), m) = χ i (a, m) * β0 i b`, AND `Φ i ((a, b), m) = Ψ i (a, b) * v' i m`!
        let χ : (Qubit × B) → Qubit × (Qubit × B) → ℂ := fun i x =>
          ∑ a1 : Qubit, ∑ m1 : Qubit × B, g x (a1, m1) * (α0 i a1 * v0 i m1)
        have hFactorA : ∀ i m a b, Φ i ((a, b), m) = χ i (a, m) * β0 i b := by
          intro i m a b
          simp only [Φ, hW'_eq, LocalLetter.toMatrix, Matrix.mul_apply]
          trans ∑ a1 : Qubit, ∑ m1 : Qubit × B,
              g (a, m) (a1, m1) * (∑ p : Path, localCircuit pre ((a1, b), m1) (p, i) * (ψA p.1 * ψB p.2))
          · trans ∑ y : Whole (Qubit × B), localLiftA g ((a, b), m) y *
                (∑ p : Path, localCircuit pre y (p, i) * (ψA p.1 * ψB p.2))
            · simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p _ => by ring
            · rw [Fintype.sum_prod_type, Finset.sum_comm]
              trans ∑ m1 : Qubit × B, ∑ a1 : Qubit,
                  g (a, m) (a1, m1) * (∑ p : Path, localCircuit pre ((a1, b), m1) (p, i) * (ψA p.1 * ψB p.2))
              · refine Finset.sum_congr rfl fun m1 _ => ?_
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun a1 _ => ?_
                rw [Finset.sum_eq_single b]
                · simp [localLiftA_apply]
                · intro b1 _ hb1; simp [localLiftA_apply, Ne.symm hb1]
                · intro h; exact (h (Finset.mem_univ b)).elim
              · exact Finset.sum_comm
          · simp_rw [hPre]
            simp only [χ, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun m1 _ => by ring
        -- Extract `α' i a := ∑ m, star (v' i m) * χ i (a, m)`: then `Φ i ((a, b), m) = α' i a * β0 i b * v' i m`!
        let α' : (Qubit × B) → Qubit → ℂ := fun i a => ∑ m : Qubit × B, star (v' i m) * χ i (a, m)
        refine ⟨α', β0, v', ?_⟩
        intro i m a b
        -- Since `Φ i ≠ 0`, pick `b0` with `β0 i b0 ≠ 0`: Wait, we don't even need `b0`!
        -- `Ψ i (a, b) = ∑ m', star (v' i m') * Φ i ((a, b), m') = ∑ m', star (v' i m') * χ i (a, m') * β0 i b = α' i a * β0 i b`!
        have hΨ_eq : Ψ i (a, b) = α' i a * β0 i b := by
          have h1 : ∑ m' : Qubit × B, star (v' i m') * Φ i ((a, b), m') = Ψ i (a, b) := by
            have hSub : ∀ m', star (v' i m') * Φ i ((a, b), m') = Ψ i (a, b) * (star (v' i m') * v' i m') := by
              intro m'; rw [hΦ_eq i (a, b) m']; ring
            simp_rw [hSub, ← Finset.mul_sum]
            have hu : (∑ m' : Qubit × B, star (v' i m') * v' i m') = 1 := by
              simpa [vecIP] using hv'_on i i
            rw [hu, mul_one]
          rw [← h1]
          simp only [hFactorA, α', Finset.sum_mul]
          refine Finset.sum_congr rfl fun m' _ => by ring
        change Φ i ((a, b), m) = α' i a * β0 i b * v' i m
        rw [hΦ_eq i (a, b) m, hΨ_eq]
      | siteB h =>
        let χ : (Qubit × B) → Qubit × (Qubit × B) → ℂ := fun i x =>
          ∑ b1 : Qubit, ∑ m1 : Qubit × B, h x (b1, m1) * (β0 i b1 * v0 i m1)
        have hFactorB : ∀ i m a b, Φ i ((a, b), m) = α0 i a * χ i (b, m) := by
          intro i m a b
          simp only [Φ, hW'_eq, LocalLetter.toMatrix, Matrix.mul_apply]
          trans ∑ b1 : Qubit, ∑ m1 : Qubit × B,
              h (b, m) (b1, m1) * (∑ p : Path, localCircuit pre ((a, b1), m1) (p, i) * (ψA p.1 * ψB p.2))
          · trans ∑ y : Whole (Qubit × B), localLiftB h ((a, b), m) y *
                (∑ p : Path, localCircuit pre y (p, i) * (ψA p.1 * ψB p.2))
            · simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p _ => by ring
            · rw [Fintype.sum_prod_type, Finset.sum_comm]
              trans ∑ m1 : Qubit × B, ∑ b1 : Qubit,
                  h (b, m) (b1, m1) * (∑ p : Path, localCircuit pre ((a, b1), m1) (p, i) * (ψA p.1 * ψB p.2))
              · refine Finset.sum_congr rfl fun m1 _ => ?_
                rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
                · refine Finset.sum_congr rfl fun b1 _ => by simp [localLiftB_apply]
                · intro a1 _ ha1; apply Finset.sum_eq_zero; intro b1 _; simp [localLiftB_apply, Ne.symm ha1]
                · intro h'; exact (h' (Finset.mem_univ a)).elim
              · exact Finset.sum_comm
          · simp_rw [hPre]
            simp only [χ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun m1 _ => by ring
        let β' : (Qubit × B) → Qubit → ℂ := fun i b => ∑ m : Qubit × B, star (v' i m) * χ i (b, m)
        refine ⟨α0, β', v', ?_⟩
        intro i m a b
        have hΨ_eq : Ψ i (a, b) = α0 i a * β' i b := by
          have h1 : ∑ m' : Qubit × B, star (v' i m') * Φ i ((a, b), m') = Ψ i (a, b) := by
            have hSub : ∀ m', star (v' i m') * Φ i ((a, b), m') = Ψ i (a, b) * (star (v' i m') * v' i m') := by
              intro m'; rw [hΦ_eq i (a, b) m']; ring
            simp_rw [hSub, ← Finset.mul_sum]
            have hu : (∑ m' : Qubit × B, star (v' i m') * v' i m') = 1 := by
              simpa [vecIP] using hv'_on i i
            rw [hu, mul_one]
          rw [← h1]
          simp only [hFactorB, β', Finset.mul_sum]
          refine Finset.sum_congr rfl fun m' _ => by ring
        change Φ i ((a, b), m) = α0 i a * β' i b * v' i m
        rw [hΦ_eq i (a, b) m, hΨ_eq]
  -- Now finish via `b1_output_eq_diag_sum` and `isPSDProductSum_ppt`!
  obtain ⟨α, β, v, hEq⟩ := hProd word hWord
  rw [b1_output_eq_diag_sum ctx hB1 (localCircuit word) (localCircuit_mem_G ctx word hWord) ρM.matrix ρM.positive]
  have hEachSep : ∀ i : Qubit × B,
      IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit i i) * (localCircuit word)ᴴ)) := by
    intro i
    have hMatEq :
        partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit i i) * (localCircuit word)ᴴ) =
        (vecIP (v i) (v i)).re • (Matrix.vecMulVec (α i) (star (α i)) ⊗ₖ Matrix.vecMulVec (β i) (star (β i))) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, hω, Matrix.vecMulVec_apply, matUnit, Matrix.smul_apply,
        Complex.real_smul, Pi.star_apply]
      have hTerm : ∀ m : Qubit × B,
          (∑ x : Whole (Qubit × B),
            (∑ y : Whole (Qubit × B),
              localCircuit word ((a1, b1), m) y *
                (ψA y.1.1 * star (ψA x.1.1) * (ψB y.1.2 * star (ψB x.1.2)) *
                  if y.2 = i ∧ x.2 = i then 1 else 0)) *
            star (localCircuit word ((a2, b2), m) x)) =
          (α i a1 * β i b1 * v i m) * star (α i a2 * β i b2 * v i m) := by
        intro m
        rw [← hEq i m a1 b1, ← hEq i m a2 b2]
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
        · simp only [star_sum, star_mul', Finset.mul_sum]
          refine Finset.sum_congr rfl fun p2 _ => ?_
          conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i
            (fun m1 _ hm1 => Finset.sum_eq_zero fun p1 _ => by simp [hm1])
            (fun h => (h (Finset.mem_univ i)).elim)]
          simp only [and_self, ite_true, mul_one, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p1 _ => by ring
        · intro m2 _ hm2
          apply Finset.sum_eq_zero; intro p2 _
          rw [Finset.sum_eq_zero (fun y _ => by simp [hm2]), zero_mul]
        · intro h; exact (h (Finset.mem_univ i)).elim
      simp_rw [hTerm]
      have hReal : ((vecIP (v i) (v i)).re : ℂ) = ∑ m : Qubit × B, v i m * star (v i m) := by
        rw [vecIP_self_eq_sum_norm_sq, Complex.ofReal_re, ← vecIP_self_eq_sum_norm_sq]
        simp only [vecIP, mul_comm]
      rw [hReal, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by simp only [star_mul']; ring
    rw [hMatEq]
    have hVecPSD : ∀ u : Qubit → ℂ, (Matrix.vecMulVec u (star u)).PosSemidef := fun u => by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by rw [Matrix.IsHermitian]; ext r s; simp [Matrix.vecMulVec_apply, mul_comm], fun x => ?_⟩
      have hQ : star x ⬝ᵥ (Matrix.vecMulVec u (star u)).mulVec x =
          star (∑ r : Qubit, star (u r) * x r) * (∑ r : Qubit, star (u r) * x r) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          Fin.sum_univ_two, star_add, star_mul', star_star]
        ring
      rw [hQ, mul_comm, Complex.star_def, Complex.mul_conj, Complex.nonneg_iff]
      exact ⟨by simp [Complex.normSq_nonneg], by simp⟩
    exact isPSDProductSum_smul (vecIP_self_re_nonneg (v i))
      (isPSDProductSum_single (hVecPSD (α i)) (hVecPSD (β i)))
  exact isPSDProductSum_ppt (Finset.sum_induction _ IsPSDProductSum
    (fun _ _ ha hb => isPSDProductSum_add ha hb) isPSDProductSum_zero fun i _ =>
    isPSDProductSum_smul (Complex.nonneg_iff.mp (ρM.positive.diag_nonneg (i := i))).1 (hEachSep i))

end Theorem2F

/-! ### Section 2: Universal `r = 2` Canonical Local-Unitary Normal Form (`Type-I` vs `Type-II`) -/

section Rank2CanonicalForm

private def qPauliX : CMatrix Qubit Qubit := !![0, 1; 1, 0]
private def qPauliZ : CMatrix Qubit Qubit := !![1, 0; 0, -1]
private def qHad : CMatrix Qubit Qubit :=
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  !![s, s; s, -s]

private theorem qHad_inv_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp

private theorem qHad_unitary : qHadᴴ * qHad = 1 ∧ qHad * qHadᴴ = 1 := by
  have h1 : qHadᴴ * qHad = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [qHad, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination 2 * qHad_inv_sq
    · linear_combination 2 * qHad_inv_sq
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

private theorem qHad_mul_pauliZ_mul_qHadH : qHad * qPauliZ * qHadᴴ = qPauliX := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [qHad, qPauliZ, qPauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · linear_combination 2 * qHad_inv_sq
  · linear_combination 2 * qHad_inv_sq

private theorem qHadH_mul_pauliX_mul_qHad : qHadᴴ * qPauliX * qHad = qPauliZ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [qHad, qPauliZ, qPauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · linear_combination 2 * qHad_inv_sq
  · linear_combination -2 * qHad_inv_sq

private theorem qHad_ux_conj_M1 (y z α : ℝ) (hα_pos : 0 < α) (hα_sq : α ^ 2 = y ^ 2 + z ^ 2)
    (M1 : CMatrix Qubit Qubit)
    (h00 : M1 0 0 = 1 + (z : ℂ)) (h11 : M1 1 1 = 1 - (z : ℂ))
    (h01 : M1 0 1 = -(y : ℂ) * Complex.I) (h10 : M1 1 0 = (y : ℂ) * Complex.I) :
    let ζ : ℂ := ((z : ℂ) + (y : ℂ) * Complex.I) / (α : ℂ)
    let UX : CMatrix Qubit Qubit := qHad * Matrix.diagonal ![1, ζ] * qHadᴴ
    UXᴴ * UX = 1 ∧ UX * UXᴴ = 1 ∧
    UX * qPauliX * UXᴴ = qPauliX ∧
    UX * M1 * UXᴴ = (1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ := by
  intro ζ UX
  have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← sq, qHad_inv_sq]
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hsqC : (z : ℂ) ^ 2 + (y : ℂ) ^ 2 = (α : ℂ) ^ 2 := by
    have := congrArg (fun t : ℝ => (t : ℂ)) hα_sq
    push_cast at this; linear_combination -this
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hζ_norm : star ζ * ζ = 1 := by
    simp only [ζ, Complex.star_def, map_div₀, map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]
    field_simp [hαC]
    linear_combination -(y : ℂ) ^ 2 * hI2 + hsqC
  have hζ_r : ζ * star ζ = 1 := by rw [mul_comm]; exact hζ_norm
  let Dζ : CMatrix Qubit Qubit := Matrix.diagonal ![1, ζ]
  have hDζ_l : Dζᴴ * Dζ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Dζ, Matrix.mul_apply, Fin.sum_univ_two]
    exact hζ_norm
  have hUX_l : UXᴴ * UX = 1 := by
    simp only [UX, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc qHadᴴ qHad, qHad_unitary.1, Matrix.one_mul,
      ← Matrix.mul_assoc Dζᴴ Dζ, hDζ_l, Matrix.one_mul, qHad_unitary.2]
  have hUX_r : UX * UXᴴ = 1 := mul_eq_one_comm.mp hUX_l
  have hUX_X : UX * qPauliX * UXᴴ = qPauliX := by
    have h2 : Dζ * qPauliZ * Dζᴴ = qPauliZ := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Dζ, qPauliZ, Matrix.mul_apply, Fin.sum_univ_two]
      exact hζ_r
    calc UX * qPauliX * UXᴴ
        = qHad * (Dζ * (qHadᴴ * qPauliX * qHad) * Dζᴴ) * qHadᴴ := by
          simp only [UX, Dζ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = qHad * (Dζ * qPauliZ * Dζᴴ) * qHadᴴ := by rw [qHadH_mul_pauliX_mul_qHad]
      _ = qHad * qPauliZ * qHadᴴ := by rw [h2]
      _ = qPauliX := qHad_mul_pauliZ_mul_qHadH
  have hHM1H : qHadᴴ * M1 * qHad =
      !![1, (z : ℂ) + (y : ℂ) * Complex.I; (z : ℂ) - (y : ℂ) * Complex.I, 1] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [qHad, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00, h11, h01, h10]
    · linear_combination 2 * hinv
    · linear_combination 2 * ((z : ℂ) + (y : ℂ) * Complex.I) * hinv
    · linear_combination 2 * ((z : ℂ) - (y : ℂ) * Complex.I) * hinv
    · linear_combination 2 * hinv
  have hZeta1 : ((z : ℂ) + (y : ℂ) * Complex.I) * star ζ = (α : ℂ) := by
    simp only [ζ, Complex.star_def, map_div₀, map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]
    field_simp [hαC]
    linear_combination -(y : ℂ) ^ 2 * hI2 + hsqC
  have hZeta2 : ζ * ((z : ℂ) - (y : ℂ) * Complex.I) = (α : ℂ) := by
    simp only [ζ]
    field_simp [hαC]
    linear_combination -(y : ℂ) ^ 2 * hI2 + hsqC
  have hDM1D : Dζ * (qHadᴴ * M1 * qHad) * Dζᴴ = !![1, (α : ℂ); (α : ℂ), 1] := by
    rw [hHM1H]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Dζ, Matrix.mul_apply, Fin.sum_univ_two]
    · exact hZeta1
    · exact hZeta2
    · exact hζ_r
  have hUX_M1 : UX * M1 * UXᴴ = (1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ := by
    calc UX * M1 * UXᴴ
        = qHad * (Dζ * (qHadᴴ * M1 * qHad) * Dζᴴ) * qHadᴴ := by
          simp only [UX, Dζ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = qHad * !![1, (α : ℂ); (α : ℂ), 1] * qHadᴴ := by rw [hDM1D]
      _ = (1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ := by
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [qHad, qPauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
          · linear_combination 2 * (1 + (α : ℂ)) * hinv
          · ring
          · ring
          · linear_combination 2 * (1 - (α : ℂ)) * hinv
  exact ⟨hUX_l, hUX_r, hUX_X, hUX_M1⟩

/-- `sliceA` commutes with conjugate-transpose whenever `ω` is Hermitian. -/
theorem sliceA_conjTranspose (ω : CMatrix Path Path) (hω : ω.IsHermitian)
    (O : CMatrix Qubit Qubit) :
    (sliceA ω O)ᴴ = sliceA ω Oᴴ := by
  ext a1 a2
  simp only [Matrix.conjTranspose_apply, sliceA, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
  have hω_eq : star (ω (a2, b2) (a1, b1)) = ω (a1, b1) (a2, b2) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hω.eq (a1, b1)) (a2, b2)
  rw [hω_eq, mul_comm]

theorem sliceSubspaceA_conjTranspose (ω : Density Path) {X : CMatrix Qubit Qubit}
    (hX : X ∈ sliceSubspaceA ω.matrix) : Xᴴ ∈ sliceSubspaceA ω.matrix := by
  obtain ⟨O, rfl⟩ := hX
  exact ⟨Oᴴ, (sliceA_conjTranspose ω.matrix ω.positive.isHermitian O).symm⟩

/-- Every `2`-dimensional `sliceSubspaceA ω.matrix` contains a nonzero traceless Hermitian matrix. -/
theorem exists_traceless_hermitian_of_finrank_eq_two (ω : Density Path)
    (hr2 : Module.finrank ℂ (sliceSubspaceA ω.matrix) = 2) :
    ∃ H : CMatrix Qubit Qubit,
      H ∈ sliceSubspaceA ω.matrix ∧ H.IsHermitian ∧ Matrix.trace H = 0 ∧ H ≠ 0 := by
  let R : CMatrix Qubit Qubit := reducedA ω.matrix
  have hR_mem : R ∈ sliceSubspaceA ω.matrix := reducedA_mem_sliceSubspaceA ω.matrix
  have hR_herm : R.IsHermitian := (reducedA_posSemidef ω).isHermitian
  have hR_tr : Matrix.trace R = 1 := trace_reducedA ω
  have hR_nz : R ≠ 0 := by
    intro h0; rw [h0, Matrix.trace_zero] at hR_tr; exact zero_ne_one hR_tr
  -- Pick `X ∈ sliceSubspaceA ω.matrix` outside `span {R}`
  have hNotLe : ¬ (sliceSubspaceA ω.matrix ≤ Submodule.span ℂ ({R} : Set (CMatrix Qubit Qubit))) := by
    intro hle
    have h1 : Module.finrank ℂ (sliceSubspaceA ω.matrix) ≤
        Module.finrank ℂ (Submodule.span ℂ ({R} : Set (CMatrix Qubit Qubit))) :=
      Submodule.finrank_mono hle
    rw [hr2, finrank_span_singleton hR_nz] at h1
    omega
  obtain ⟨X, hX_mem, hX_nmem⟩ := SetLike.not_le_iff_exists.mp hNotLe
  -- Decompose `X = H1 + I • H2` with `H1, H2` Hermitian in `sliceSubspaceA ω.matrix`
  let H1 : CMatrix Qubit Qubit := ((2 : ℂ)⁻¹) • (X + Xᴴ)
  let H2 : CMatrix Qubit Qubit := (-(Complex.I / 2)) • (X - Xᴴ)
  have hX_adj : Xᴴ ∈ sliceSubspaceA ω.matrix := sliceSubspaceA_conjTranspose ω hX_mem
  have hH1_mem : H1 ∈ sliceSubspaceA ω.matrix :=
    (sliceSubspaceA ω.matrix).smul_mem _ ((sliceSubspaceA ω.matrix).add_mem hX_mem hX_adj)
  have hH2_mem : H2 ∈ sliceSubspaceA ω.matrix :=
    (sliceSubspaceA ω.matrix).smul_mem _ ((sliceSubspaceA ω.matrix).sub_mem hX_mem hX_adj)
  have hH1_herm : H1.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [H1, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [h2]
  have hH2_herm : H2.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [H2, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_mul', star_sub, Complex.star_def, map_neg, map_div₀, Complex.conj_I, map_ofNat,
      Complex.conj_conj]
    ring
  have hX_eq : X = H1 + Complex.I • H2 := by
    ext a b
    simp only [H1, H2, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (X a b - Xᴴ a b) / 2 * hI2
  have hExK : ∃ K : CMatrix Qubit Qubit,
      K ∈ sliceSubspaceA ω.matrix ∧ K.IsHermitian ∧
      K ∉ Submodule.span ℂ ({R} : Set (CMatrix Qubit Qubit)) := by
    by_cases h1 : H1 ∈ Submodule.span ℂ ({R} : Set (CMatrix Qubit Qubit))
    · refine ⟨H2, hH2_mem, hH2_herm, fun h2 => hX_nmem ?_⟩
      rw [hX_eq]
      exact Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2)
    · exact ⟨H1, hH1_mem, hH1_herm, h1⟩
  obtain ⟨K, hK_mem, hK_herm, hK_nmem⟩ := hExK
  let H : CMatrix Qubit Qubit := K - (Matrix.trace K) • R
  have hTrReal : star (Matrix.trace K) = Matrix.trace K := by
    rw [← Matrix.trace_conjTranspose, hK_herm.eq]
  refine ⟨H, (sliceSubspaceA ω.matrix).sub_mem hK_mem ((sliceSubspaceA ω.matrix).smul_mem _ hR_mem),
    ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian]
    simp only [H, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hK_herm.eq, hR_herm.eq, hTrReal]
  · simp only [H, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hR_tr, mul_one, sub_self]
  · intro h0
    apply hK_nmem
    have hK_eq : K = Matrix.trace K • R := sub_eq_zero.mp h0
    rw [hK_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Helper: `sliceSubspaceA` under `(UA ⊗ₖ 1)` conjugation equals the image under `X ↦ UA * X * UAᴴ`. -/
theorem mem_sliceSubspaceA_conjA_iff (ω : CMatrix Path Path)
    (UA : CMatrix Qubit Qubit) (hUA1 : UAᴴ * UA = 1) (hUA2 : UA * UAᴴ = 1)
    (Y : CMatrix Qubit Qubit) :
    Y ∈ sliceSubspaceA ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (UA ⊗ₖ 1)ᴴ) ↔
    UAᴴ * Y * UA ∈ sliceSubspaceA ω := by
  have hSlice : ∀ O : CMatrix Qubit Qubit,
      sliceA ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (UA ⊗ₖ 1)ᴴ) O =
      UA * sliceA ω O * UAᴴ := by
    intro O
    have h := sliceA_conj_local ω UA (1 : CMatrix Qubit Qubit) O
    simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using h
  constructor
  · rintro ⟨O, hO⟩
    refine ⟨O, ?_⟩
    change sliceA ω O = UAᴴ * Y * UA
    change sliceA ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (UA ⊗ₖ 1)ᴴ) O = Y at hO
    rw [hSlice] at hO
    rw [← hO]
    calc sliceA ω O = (UAᴴ * UA) * sliceA ω O * (UAᴴ * UA) := by rw [hUA1, Matrix.one_mul, Matrix.mul_one]
      _ = UAᴴ * (UA * sliceA ω O * UAᴴ) * UA := by simp only [Matrix.mul_assoc]
  · rintro ⟨O, hO⟩
    refine ⟨O, ?_⟩
    change sliceA ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (UA ⊗ₖ 1)ᴴ) O = Y
    change sliceA ω O = UAᴴ * Y * UA at hO
    rw [hSlice, hO]
    calc UA * (UAᴴ * Y * UA) * UAᴴ = (UA * UAᴴ) * Y * (UA * UAᴴ) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hUA2, Matrix.one_mul, Matrix.mul_one]

/-- Helper: if `Y ∈ sliceSubspaceA ω` has `Y 0 1 = 0 ∧ Y 1 0 = 0` for all `Y`, then `ω` is `Z_A`-diagonal. -/
theorem omega_zA_diag_of_sliceSubspaceA_diag (ω : CMatrix Path Path)
    (hDiag : ∀ Y ∈ sliceSubspaceA ω, Y 0 1 = 0 ∧ Y 1 0 = 0) :
    ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ω (a1, b1) (a2, b2) = 0 := by
  intro a1 a2 b1 b2 ha
  have hMem : sliceA ω (matUnit b2 b1) ∈ sliceSubspaceA ω := ⟨matUnit b2 b1, rfl⟩
  have hEval : ∀ r s : Qubit, sliceA ω (matUnit b2 b1) r s = ω (r, b1) (s, b2) := by
    intro r s
    simp only [sliceA, matUnit]
    rw [Finset.sum_eq_single b1]
    · rw [Finset.sum_eq_single b2]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ b2)).elim
    · intro k _ hk; apply Finset.sum_eq_zero; intro k2 _; simp [hk]
    · intro h; exact (h (Finset.mem_univ b1)).elim
  have h0 := hDiag _ hMem
  fin_cases a1 <;> fin_cases a2
  · exact (ha rfl).elim
  · change ω (0, b1) (1, b2) = 0; rw [← hEval 0 1]; exact h0.1
  · change ω (1, b1) (0, b2) = 0; rw [← hEval 1 0]; exact h0.2
  · exact (ha rfl).elim

private theorem span_pauliX_IZ_eq_span_psi (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let c : ℂ := ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)
    let s : ℂ := ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)
    let ψ0 : Qubit → ℂ := ![c, s]
    let ψ1 : Qubit → ℂ := ![c, -s]
    Submodule.span ℂ {qPauliX, (1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ} =
      Submodule.span ℂ {Matrix.vecMulVec ψ0 (star ψ0), Matrix.vecMulVec ψ1 (star ψ1)} := by
  intro c s ψ0 ψ1
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  have hc2 : c * c = (((1 + α) / 2 : ℝ) : ℂ) := by
    simp only [c, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 + α) / 2)]
  have hs2 : s * s = (((1 - α) / 2 : ℝ) : ℂ) := by
    simp only [s, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 - α) / 2)]
  have hsc : star c = c := by simp [c]
  have hss : star s = s := by simp [s]
  have hP0_eq : Matrix.vecMulVec ψ0 (star ψ0) =
      ((2 : ℂ)⁻¹) • ((1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ) + (c * s) • qPauliX := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [ψ0, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, qPauliZ, qPauliX, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.of_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, hsc, hss, hc2, hs2]
    · push_cast; ring
    · simp
    · simp [mul_comm]
    · push_cast; ring
  have hP1_eq : Matrix.vecMulVec ψ1 (star ψ1) =
      ((2 : ℂ)⁻¹) • ((1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ) - (c * s) • qPauliX := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [ψ1, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, qPauliZ, qPauliX, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.of_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        star_neg, hsc, hss, mul_neg, neg_mul, neg_neg, hc2, hs2]
    · push_cast; ring
    · simp
    · simp [mul_comm]
    · push_cast; ring
  apply le_antisymm
  · rw [Submodule.span_le]; rintro Y (rfl | rfl)
    · have hX : qPauliX = (2 * c * s)⁻¹ • (Matrix.vecMulVec ψ0 (star ψ0) - Matrix.vecMulVec ψ1 (star ψ1)) := by
        rw [hP0_eq, hP1_eq]
        ext a b; fin_cases a <;> fin_cases b <;> simp [qPauliX, qPauliZ]
        · field_simp [hc_ne, hs_ne]; norm_num
        · field_simp [hc_ne, hs_ne]; norm_num
      rw [hX]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inr rfl)))
    · have hIZ : (1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ =
          Matrix.vecMulVec ψ0 (star ψ0) + Matrix.vecMulVec ψ1 (star ψ1) := by
        rw [hP0_eq, hP1_eq]
        ext a b; fin_cases a <;> fin_cases b <;> simp [qPauliX, qPauliZ] <;> ring
      rw [hIZ]
      exact Submodule.add_mem _
        (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inr rfl))
  · rw [Submodule.span_le]; rintro Y (rfl | rfl)
    · rw [hP0_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
    · rw [hP1_eq]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))

/-- **Theorem 7A Part 1 (Universal `r = 2` Canonical Local-Unitary Normal Form on `A`):**
Every `ω : Density Path` with `Module.finrank ℂ (sliceSubspaceA ω.matrix) = 2` can be rotated by
a single local unitary `UA` on `A` into either:
1. **Type-I:** `sliceSubspaceA ω' = span {matUnit 0 0, matUnit 1 1}` (with `ω'` `Z_A`-diagonal), OR
2. **Type-II:** `sliceSubspaceA ω' = span {|ψ0⟩⟨ψ0|, |ψ1⟩⟨ψ1|}` for `ψ0 = ![c, s]`, `ψ1 = ![c, -s]`
   with `c = √((1+α)/2)`, `s = √((1-α)/2)`, `0 < α < 1` (and `⟨ψ0 | ψ1⟩ = α`). -/
theorem r2_sliceA_normal_form (ω : Density Path)
    (hr2 : Module.finrank ℂ (sliceSubspaceA ω.matrix) = 2) :
    ∃ (UA : CMatrix Qubit Qubit),
      UAᴴ * UA = 1 ∧ UA * UAᴴ = 1 ∧
      let ω' := (UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix * (UA ⊗ₖ 1)ᴴ
      (sliceSubspaceA ω' = Submodule.span ℂ {matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1} ∧
        (∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ω' (a1, b1) (a2, b2) = 0)) ∨
      (∃ α : ℝ, 0 < α ∧ α < 1 ∧
        let c : ℂ := ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)
        let s : ℂ := ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)
        let ψ0 : Qubit → ℂ := ![c, s]
        let ψ1 : Qubit → ℂ := ![c, -s]
        sliceSubspaceA ω' =
          Submodule.span ℂ {Matrix.vecMulVec ψ0 (star ψ0), Matrix.vecMulVec ψ1 (star ψ1)} ∧
        (∀ Y ∈ sliceSubspaceA ω', Y 0 1 = Y 1 0 ∧
          ((1 - α : ℝ) : ℂ) * Y 0 0 = ((1 + α : ℝ) : ℂ) * Y 1 1)) := by
  obtain ⟨H, hH_mem, hH_herm, hH_tr, hH_nz⟩ := exists_traceless_hermitian_of_finrank_eq_two ω hr2
  -- Spectral diagonalization of `H`: `U1ᴴ * H * U1 = diagonal (d 0, d 1)` with `d 1 = -d 0`, `d 0 ≠ 0`
  let U1 : CMatrix Qubit Qubit := (hH_herm.eigenvectorUnitary : CMatrix Qubit Qubit)
  have hU1_l : U1ᴴ * U1 = 1 := by
    simpa [U1, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH_herm.eigenvectorUnitary
  have hU1_r : U1 * U1ᴴ = 1 := mul_eq_one_comm.mp hU1_l
  let d : Qubit → ℝ := hH_herm.eigenvalues
  have hSpec : H = U1 * Matrix.diagonal (fun i => (d i : ℂ)) * U1ᴴ := by
    simpa only [U1, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH_herm.spectral_theorem
  have hDiagEq : U1ᴴ * H * U1 = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [hSpec]
    calc U1ᴴ * (U1 * Matrix.diagonal (fun i => (d i : ℂ)) * U1ᴴ) * U1
        = (U1ᴴ * U1) * Matrix.diagonal (fun i => (d i : ℂ)) * (U1ᴴ * U1) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (d i : ℂ)) := by rw [hU1_l, Matrix.one_mul, Matrix.mul_one]
  have hd_sum : d 0 + d 1 = 0 := by
    have htr := hH_herm.trace_eq_sum_eigenvalues
    rw [hH_tr, Fin.sum_univ_two] at htr
    have hre := congrArg Complex.re htr
    simpa [d] using hre.symm
  have hd0_ne : d 0 ≠ 0 := by
    intro h0
    have hd1 : d 1 = 0 := by linarith
    have hD0 : Matrix.diagonal (fun i : Qubit => (d i : ℂ)) = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [h0, hd1]
    rw [hD0, Matrix.mul_zero, Matrix.zero_mul] at hSpec
    exact hH_nz hSpec
  have hZ_eq : U1ᴴ * H * U1 = (d 0 : ℂ) • qPauliZ := by
    rw [hDiagEq]
    have hd1 : d 1 = -d 0 := by linarith
    ext a b
    fin_cases a <;> fin_cases b <;> simp [qPauliZ, hd1]
  -- Split on `1 ∈ sliceSubspaceA ω.matrix` (Type-I) vs `1 ∉ sliceSubspaceA ω.matrix` (Type-II)!
  by_cases hOne : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA ω.matrix
  · -- **Branch 1 (Type-I):** `UA = U1ᴴ` makes `1, qPauliZ ∈ sliceSubspaceA ω'`!
    refine ⟨U1ᴴ, by rw [Matrix.conjTranspose_conjTranspose]; exact hU1_r,
      by rw [Matrix.conjTranspose_conjTranspose]; exact hU1_l, Or.inl ?_⟩
    let ω' := (U1ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix * (U1ᴴ ⊗ₖ 1)ᴴ
    have hU1h_l : (U1ᴴ)ᴴ * U1ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hU1_r
    have hU1h_r : U1ᴴ * (U1ᴴ)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hU1_l
    have h1_mem : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA ω' := by
      rw [mem_sliceSubspaceA_conjA_iff ω.matrix U1ᴴ hU1h_l hU1h_r]
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_one, hU1_r] using hOne
    have hZ_mem : qPauliZ ∈ sliceSubspaceA ω' := by
      have hMul : (d 0 : ℂ) • qPauliZ ∈ sliceSubspaceA ω' := by
        rw [mem_sliceSubspaceA_conjA_iff ω.matrix U1ᴴ hU1h_l hU1h_r, ← hZ_eq]
        have hBack : (U1ᴴ)ᴴ * (U1ᴴ * H * U1) * U1ᴴ = H := by
          rw [Matrix.conjTranspose_conjTranspose]
          calc U1 * (U1ᴴ * H * U1) * U1ᴴ = (U1 * U1ᴴ) * H * (U1 * U1ᴴ) := by simp only [Matrix.mul_assoc]
            _ = H := by rw [hU1_r, Matrix.one_mul, Matrix.mul_one]
        rwa [hBack]
      have hd0C : (d 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0_ne
      have hInv := (sliceSubspaceA ω').smul_mem (d 0 : ℂ)⁻¹ hMul
      rwa [smul_smul, inv_mul_cancel₀ hd0C, one_smul] at hInv
    have hE00 : matUnit (0 : Qubit) 0 ∈ sliceSubspaceA ω' := by
      have hEq : matUnit (0 : Qubit) 0 = ((2 : ℂ)⁻¹) • ((1 : CMatrix Qubit Qubit) + qPauliZ) := by
        ext a b; fin_cases a <;> fin_cases b <;> (simp [matUnit, qPauliZ]; try norm_num)
      rw [hEq]
      exact (sliceSubspaceA ω').smul_mem _ ((sliceSubspaceA ω').add_mem h1_mem hZ_mem)
    have hE11 : matUnit (1 : Qubit) 1 ∈ sliceSubspaceA ω' := by
      have hEq : matUnit (1 : Qubit) 1 = ((2 : ℂ)⁻¹) • ((1 : CMatrix Qubit Qubit) - qPauliZ) := by
        ext a b; fin_cases a <;> fin_cases b <;> (simp [matUnit, qPauliZ]; try norm_num)
      rw [hEq]
      exact (sliceSubspaceA ω').smul_mem _ ((sliceSubspaceA ω').sub_mem h1_mem hZ_mem)
    have hSpanLe : Submodule.span ℂ {matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1} ≤ sliceSubspaceA ω' := by
      rw [Submodule.span_le]
      intro Y hY
      rcases hY with rfl | rfl
      · exact hE00
      · exact hE11
    have hLI : LinearIndependent ℂ ![matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h00 := congrFun (congrFun hg 0) 0
      have h11 := congrFun (congrFun hg 1) 1
      simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, matUnit, smul_eq_mul] at h00 h11
      fin_cases i
      · simpa using h00
      · simpa using h11
    have hSpanDim : Module.finrank ℂ (Submodule.span ℂ {matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1}) = 2 := by
      have hSet : ({matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1} : Set (CMatrix Qubit Qubit)) =
          Set.range ![matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1] := by
        ext x; simp [or_comm]
      rw [hSet, finrank_span_eq_card hLI]
      simp
    have hDim' : Module.finrank ℂ (sliceSubspaceA ω') = 2 := by
      rw [finrank_sliceSubspaceA_conjLocal ω.matrix U1ᴴ 1 hU1h_l hU1h_r
        (by simp) (by simp), hr2]
    have hSpanEq : sliceSubspaceA ω' = Submodule.span ℂ {matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1} :=
      (Submodule.eq_of_le_of_finrank_eq hSpanLe (hSpanDim.trans hDim'.symm)).symm
    refine ⟨hSpanEq, omega_zA_diag_of_sliceSubspaceA_diag ω' ?_⟩
    intro Y hY
    rw [hSpanEq, Submodule.mem_span_pair] at hY
    obtain ⟨c0, c1, rfl⟩ := hY
    simp [matUnit]
  · -- **Branch 2 (Type-II):** `1 ∉ sliceSubspaceA ω.matrix`.
    let V1 : CMatrix Qubit Qubit := qHad * U1ᴴ
    have hV1_l : V1ᴴ * V1 = 1 := by
      simp only [V1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc qHadᴴ qHad, qHad_unitary.1, Matrix.one_mul, hU1_r]
    have hV1_r : V1 * V1ᴴ = 1 := mul_eq_one_comm.mp hV1_l
    let ω1D : Density Path := ω.encode (V1 ⊗ₖ 1) (by
      change (V1 ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ * (V1 ⊗ₖ 1) = 1
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hV1_l, Matrix.mul_one, Matrix.one_kronecker_one])
    let ω1 : CMatrix Path Path := ω1D.matrix
    have hω1_eq : ω1 = (V1 ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix * (V1 ⊗ₖ 1)ᴴ := by
      simp only [ω1, ω1D, Density.encode]
    have hX_mem1 : qPauliX ∈ sliceSubspaceA ω1 := by
      have hH_X : V1 * H * V1ᴴ = (d 0 : ℂ) • qPauliX := by
        calc V1 * H * V1ᴴ = qHad * (U1ᴴ * H * U1) * qHadᴴ := by
              simp only [V1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = qHad * ((d 0 : ℂ) • qPauliZ) * qHadᴴ := by rw [hZ_eq]
          _ = (d 0 : ℂ) • (qHad * qPauliZ * qHadᴴ) := by simp
          _ = (d 0 : ℂ) • qPauliX := by rw [qHad_mul_pauliZ_mul_qHadH]
      have hMul : (d 0 : ℂ) • qPauliX ∈ sliceSubspaceA ω1 := by
        rw [hω1_eq, mem_sliceSubspaceA_conjA_iff ω.matrix V1 hV1_l hV1_r, ← hH_X]
        have hBack : V1ᴴ * (V1 * H * V1ᴴ) * V1 = H := by
          calc V1ᴴ * (V1 * H * V1ᴴ) * V1 = (V1ᴴ * V1) * H * (V1ᴴ * V1) := by simp only [Matrix.mul_assoc]
            _ = H := by rw [hV1_l, Matrix.one_mul, Matrix.mul_one]
        rwa [hBack]
      have hd0C : (d 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0_ne
      have hInv := (sliceSubspaceA ω1).smul_mem (d 0 : ℂ)⁻¹ hMul
      rwa [smul_smul, inv_mul_cancel₀ hd0C, one_smul] at hInv
    let R1 : CMatrix Qubit Qubit := reducedA ω1
    have hR1_mem : R1 ∈ sliceSubspaceA ω1 := reducedA_mem_sliceSubspaceA ω1
    have hR1_psd : R1.PosSemidef := reducedA_posSemidef ω1D
    have hR1_tr : Matrix.trace R1 = 1 := trace_reducedA ω1D
    let z : ℝ := (R1 0 0).re - (R1 1 1).re
    let x : ℝ := 2 * (R1 0 1).re
    let y : ℝ := -2 * (R1 0 1).im
    have hR1_00 : R1 0 0 = (((1 + z) / 2 : ℝ) : ℂ) := by
      have hTrRe : (R1 0 0).re + (R1 1 1).re = 1 := by
        have h := congrArg Complex.re hR1_tr
        simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using h
      apply Complex.ext
      · simp [z]; linarith
      · exact (Complex.nonneg_iff.mp (hR1_psd.diag_nonneg (i := 0))).2.symm
    have hR1_11 : R1 1 1 = (((1 - z) / 2 : ℝ) : ℂ) := by
      have hTrRe : (R1 0 0).re + (R1 1 1).re = 1 := by
        have h := congrArg Complex.re hR1_tr
        simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using h
      apply Complex.ext
      · simp [z]; linarith
      · exact (Complex.nonneg_iff.mp (hR1_psd.diag_nonneg (i := 1))).2.symm
    have hR1_01 : R1 0 1 = ((x / 2 : ℝ) : ℂ) - ((y / 2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> (simp [x, y]; try ring)
    have hR1_10 : R1 1 0 = ((x / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I := by
      have hH := congrFun (congrFun hR1_psd.isHermitian.eq 1) 0
      simp only [Matrix.conjTranspose_apply] at hH
      rw [← hH, hR1_01]
      apply Complex.ext <;> simp
    let M1 : CMatrix Qubit Qubit := (2 : ℂ) • R1 - (x : ℂ) • qPauliX
    have hM1_mem : M1 ∈ sliceSubspaceA ω1 :=
      (sliceSubspaceA ω1).sub_mem ((sliceSubspaceA ω1).smul_mem _ hR1_mem)
        ((sliceSubspaceA ω1).smul_mem _ hX_mem1)
    have hM1_entries : M1 0 0 = 1 + (z : ℂ) ∧ M1 1 1 = 1 - (z : ℂ) ∧
        M1 0 1 = -(y : ℂ) * Complex.I ∧ M1 1 0 = (y : ℂ) * Complex.I := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [M1, qPauliX, hR1_00, hR1_11, hR1_01, hR1_10] <;> ring
    have hyz_pos : 0 < y ^ 2 + z ^ 2 := by
      by_contra hle
      have h0 : y ^ 2 + z ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      have hy0 : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
      have hz0 : z = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
      have hM1_one : M1 = 1 := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [hM1_entries.1, hM1_entries.2.1, hM1_entries.2.2.1, hM1_entries.2.2.2, hy0, hz0]
      have hOne1 : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA ω1 := hM1_one ▸ hM1_mem
      rw [hω1_eq, mem_sliceSubspaceA_conjA_iff ω.matrix V1 hV1_l hV1_r, Matrix.mul_one, hV1_l] at hOne1
      exact hOne hOne1
    let α : ℝ := Real.sqrt (y ^ 2 + z ^ 2)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr hyz_pos
    have hα_sq : α ^ 2 = y ^ 2 + z ^ 2 := Real.sq_sqrt hyz_pos.le
    let ζ : ℂ := ((z : ℂ) + (y : ℂ) * Complex.I) / (α : ℂ)
    let UX : CMatrix Qubit Qubit := qHad * Matrix.diagonal ![1, ζ] * qHadᴴ
    have hUX_all := qHad_ux_conj_M1 y z α hα_pos hα_sq M1
      hM1_entries.1 hM1_entries.2.1 hM1_entries.2.2.1 hM1_entries.2.2.2
    have hUX_l : UXᴴ * UX = 1 := hUX_all.1
    have hUX_r : UX * UXᴴ = 1 := hUX_all.2.1
    have hUX_X : UX * qPauliX * UXᴴ = qPauliX := hUX_all.2.2.1
    have hUX_M1 : UX * M1 * UXᴴ = (1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ := hUX_all.2.2.2
    let UA : CMatrix Qubit Qubit := UX * V1
    have hUA_l : UAᴴ * UA = 1 := by
      simp only [UA, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc UXᴴ UX, hUX_l, Matrix.one_mul, hV1_l]
    have hUA_r : UA * UAᴴ = 1 := mul_eq_one_comm.mp hUA_l
    let ω'D : Density Path := ω.encode (UA ⊗ₖ 1) (by
      change (UA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ * (UA ⊗ₖ 1) = 1
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hUA_l, Matrix.mul_one, Matrix.one_kronecker_one])
    let ω' : CMatrix Path Path := ω'D.matrix
    have hω'_raw : ω' = (UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω.matrix * (UA ⊗ₖ 1)ᴴ := by
      simp only [ω', ω'D, Density.encode]
    have hω'_eq : ω' = (UX ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω1 * (UX ⊗ₖ 1)ᴴ := by
      rw [hω'_raw, hω1_eq]
      have hK : UA ⊗ₖ (1 : CMatrix Qubit Qubit) =
          (UX ⊗ₖ (1 : CMatrix Qubit Qubit)) * (V1 ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
        simp only [UA, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [hK, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hX_mem' : qPauliX ∈ sliceSubspaceA ω' := by
      rw [hω'_eq, mem_sliceSubspaceA_conjA_iff ω1 UX hUX_l hUX_r]
      have hEq : UXᴴ * qPauliX * UX = qPauliX := by
        conv_lhs => rw [← hUX_X]
        calc UXᴴ * (UX * qPauliX * UXᴴ) * UX = (UXᴴ * UX) * qPauliX * (UXᴴ * UX) := by simp only [Matrix.mul_assoc]
          _ = qPauliX := by rw [hUX_l, Matrix.one_mul, Matrix.mul_one]
      rw [hEq]; exact hX_mem1
    have hIZ_mem' : (1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ ∈ sliceSubspaceA ω' := by
      rw [hω'_eq, mem_sliceSubspaceA_conjA_iff ω1 UX hUX_l hUX_r, ← hUX_M1]
      have hEq : UXᴴ * (UX * M1 * UXᴴ) * UX = M1 := by
        calc UXᴴ * (UX * M1 * UXᴴ) * UX = (UXᴴ * UX) * M1 * (UXᴴ * UX) := by simp only [Matrix.mul_assoc]
          _ = M1 := by rw [hUX_l, Matrix.one_mul, Matrix.mul_one]
      rw [hEq]; exact hM1_mem
    have hDim' : Module.finrank ℂ (sliceSubspaceA ω') = 2 := by
      rw [hω'_raw, finrank_sliceSubspaceA_conjLocal ω.matrix UA 1 hUA_l hUA_r (by simp) (by simp), hr2]
    have hSpanXZ : sliceSubspaceA ω' =
        Submodule.span ℂ {qPauliX, (1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ} := by
      have hle : Submodule.span ℂ {qPauliX, (1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ} ≤ sliceSubspaceA ω' := by
        rw [Submodule.span_le]; rintro Y (rfl | rfl)
        · exact hX_mem'
        · exact hIZ_mem'
      have hLI : LinearIndependent ℂ ![qPauliX, (1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h01 := congrFun (congrFun hg 0) 1
        have h00 := congrFun (congrFun hg 0) 0
        simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, qPauliX, qPauliZ, smul_eq_mul] at h01 h00
        have hg0 : g 0 = 0 := by simpa using h01
        have h1α : (1 : ℂ) + (α : ℂ) ≠ 0 := by
          intro h; have hre := congrArg Complex.re h; simp at hre; linarith
        have hg1 : g 1 = 0 := by
          rw [hg0] at h00
          have hmul : g 1 * (1 + (α : ℂ)) = 0 := by simpa using h00
          exact (mul_eq_zero.mp hmul).resolve_right h1α
        fin_cases i <;> assumption
      have hSet : ({qPauliX, (1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ} : Set (CMatrix Qubit Qubit)) =
          Set.range ![qPauliX, (1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ] := by
        ext Y; simp [or_comm]
      have hFin : Module.finrank ℂ (Submodule.span ℂ {qPauliX, (1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ}) = 2 := by
        rw [hSet, finrank_span_eq_card hLI]; simp
      exact (Submodule.eq_of_le_of_finrank_eq hle (hFin.trans hDim'.symm)).symm
    -- Show `α < 1` from `reducedA_pos_diag_of_finrank_gt_one ω'D`!
    have hα_lt1 : α < 1 := by
      have hR'_mem : reducedA ω' ∈ sliceSubspaceA ω' := reducedA_mem_sliceSubspaceA ω'
      rw [hSpanXZ, Submodule.mem_span_pair] at hR'_mem
      obtain ⟨cX, cI, hR'_eq⟩ := hR'_mem
      have hTr : Matrix.trace (reducedA ω') = 1 := trace_reducedA ω'D
      have hTr2 : Matrix.trace (cX • qPauliX + cI • ((1 : CMatrix Qubit Qubit) + (α : ℂ) • qPauliZ)) = 2 * cI := by
        simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, qPauliX, qPauliZ]; ring
      rw [← hR'_eq, hTr2] at hTr
      have hcI : cI = (2 : ℂ)⁻¹ := by
        apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
        rw [hTr]; norm_num
      have h11 : (reducedA ω' 1 1).re = (1 - α) / 2 := by
        rw [← hR'_eq, hcI]
        simp [qPauliX, qPauliZ]; ring
      have hpos11 : 0 < (reducedA ω' 1 1).re :=
        reducedA_pos_diag_of_finrank_gt_one ω'D (by rw [show ω'D.matrix = ω' from rfl, hDim']; omega) 1
      linarith
    -- Now express `span {qPauliX, 1 + α • qPauliZ}` as `span {|ψ0⟩⟨ψ0|, |ψ1⟩⟨ψ1|}`!
    refine ⟨UA, hUA_l, hUA_r, Or.inr ⟨α, hα_pos, hα_lt1, ?_, ?_⟩⟩
    · rw [← hω'_raw, hSpanXZ]
      exact span_pauliX_IZ_eq_span_psi α hα_pos hα_lt1
    · rw [← hω'_raw]
      intro Y hY
      rw [hSpanXZ, Submodule.mem_span_pair] at hY
      obtain ⟨cX, cI, rfl⟩ := hY
      constructor
      · simp [qPauliX, qPauliZ]
      · simp [qPauliX, qPauliZ]; ring

end Rank2CanonicalForm

/-! ### Section 3: Rank `r = 2` Type-I One-Site Classification & Type-(I, I) Closure -/

section Rank2TypeI

/-- **Universal Twisted-`X_A`-Free Partial-Transpose Lemma:**
For ANY PSD `ρ : CMatrix Path Path` and ANY unit complex `η : ℂ` (`star η * η = 1`) such that
`∀ b1 b2 : Qubit, ρ (0, b1) (1, b2) = -η * ρ (1, b1) (0, b2)`, we have
`ρ^{Γ_A} = (diag(1, -η) ⊗ₖ 1) * ρ * (diag(1, -η) ⊗ₖ 1)ᴴ ⪰ 0`, hence
`(Classification.partialTranspose ρ).PosSemidef`! -/
theorem posSemidef_partialTranspose_of_offdiag_phase (ρ : CMatrix Path Path) (hρ : ρ.PosSemidef)
    (η : ℂ) (hη : star η * η = 1)
    (hOff : ∀ b1 b2 : Qubit, ρ (0, b1) (1, b2) = -η * ρ (1, b1) (0, b2)) :
    (Classification.partialTranspose ρ).PosSemidef := by
  let U : CMatrix Qubit Qubit := Matrix.diagonal ![1, -η]
  let ρA : CMatrix Path Path := fun p q => ρ (q.1, p.2) (p.1, q.2)
  have hEqA : ρA = (U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ρ * (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have hRHS : (((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ρ * (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) :
        CMatrix Path Path) (a1, b1) (a2, b2) =
        U a1 a1 * ρ (a1, b1) (a2, b2) * star (U a2 a2) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, U]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a2]
      · rw [Finset.sum_eq_single b2]
        · simp only [ite_true, mul_one]
          rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_eq_single a1]
          · rw [Finset.sum_mul, Finset.sum_eq_single b1]
            · simp
            · intro b' _ hb'; simp [Ne.symm hb']
            · intro h; exact (h (Finset.mem_univ b1)).elim
          · intro a' _ ha'
            rw [Finset.sum_mul]
            apply Finset.sum_eq_zero; intro b' _
            simp [Ne.symm ha']
          · intro h; exact (h (Finset.mem_univ a1)).elim
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact (h (Finset.mem_univ b2)).elim
      · intro a' _ ha'
        apply Finset.sum_eq_zero; intro b' _
        simp [Matrix.diagonal_apply, Ne.symm ha']
      · intro h; exact (h (Finset.mem_univ a2)).elim
    rw [hRHS]
    have hη_r : η * star η = 1 := by rw [mul_comm]; exact hη
    fin_cases a1 <;> fin_cases a2
    · simp [ρA, U]
    · change ρ (1, b1) (0, b2) = U 0 0 * ρ (0, b1) (1, b2) * star (U 1 1)
      simp only [U, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        star_neg, hOff b1 b2]
      calc ρ (1, b1) (0, b2) = (η * star η) * ρ (1, b1) (0, b2) := by rw [hη_r, one_mul]
        _ = -η * ρ (1, b1) (0, b2) * -star η := by ring
    · change ρ (0, b1) (1, b2) = U 1 1 * ρ (1, b1) (0, b2) * star (U 0 0)
      simp [U, hOff b1 b2]
    · change ρ (1, b1) (1, b2) = U 1 1 * ρ (1, b1) (1, b2) * star (U 1 1)
      simp only [U, Matrix.diagonal_apply_eq, Matrix.cons_val_one]
      calc ρ (1, b1) (1, b2) = (η * star η) * ρ (1, b1) (1, b2) := by rw [hη_r, one_mul]
        _ = -η * ρ (1, b1) (1, b2) * -star η := by ring
  have hρA_psd : ρA.PosSemidef := by
    rw [hEqA]
    exact hρ.mul_mul_conjTranspose_same (U ⊗ₖ 1)
  have hPT : Classification.partialTranspose ρ = ρAᵀ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    rfl
  rw [hPT, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hH := congrFun (congrFun hρA_psd.1 q) p
    simpa [Matrix.conjTranspose_apply] using hH
  · intro x
    have hEq : star x ⬝ᵥ (ρAᵀ *ᵥ x) = star (star x) ⬝ᵥ (ρA *ᵥ star x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hEq]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρA_psd).2 (star x)

/-- `Z_A`-preserving column of a one-site gate `g`: maps `|0, i⟩` into `|c0⟩ ⊗ M` and `|1, i⟩` into
`|c1⟩ ⊗ M` with `c0 ≠ c1`. -/
def IsTypeZCol {M : Type*} [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (i : M) : Prop :=
  ∃ c0 c1 : Qubit, c0 ≠ c1 ∧
    (∀ c m, g (c, m) (0, i) ≠ 0 → c = c0) ∧
    (∀ c m, g (c, m) (1, i) ≠ 0 → c = c1)

/-- `1 × 1` monomial column of a one-site gate `g`: maps `ℂ^2 ⊗ |i⟩` unitarily onto `ℂ^2 ⊗ |m'⟩`. -/
def IsMonomialCol {M : Type*} [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (i : M) : Prop :=
  ∃ (m' : M) (W : CMatrix Qubit Qubit),
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
    ∀ a c m, g (c, m) (a, i) = if m = m' then W c a else 0

/-- Exact `2 × 2` pair column of a Type-I gate `g` on `ωA = diag(p, 1 - p)`:
pairs `i` with a unique `j ≠ i` and maps `{i, j} → {k0, k1}` (`k0 ≠ k1`) as an exact `g(lam)` block
with `(2 * p - 1) * (2 * lam ^ 2 - 1) = 0`, equal `1/2` weights on `k0, k1`, and opposite `±` signs
on `i` vs `j` and `k0` vs `k1`. -/
def IsPairCol {M : Type*} [DecidableEq M] (p : ℝ)
    (g : CMatrix (Qubit × M) (Qubit × M)) (i : M) : Prop :=
  ∃ (j k0 k1 : M) (lam mu : ℝ) (r : ℂ),
    j ≠ i ∧ k0 ≠ k1 ∧ 0 < lam ∧ lam < 1 ∧ 0 < mu ∧ lam ^ 2 + mu ^ 2 = 1 ∧
    (2 * p - 1) * (2 * lam ^ 2 - 1) = 0 ∧
    ‖r‖ = mu / lam ∧
    -- Support of columns `i, j` and rows `k0, k1`:
    (∀ a c m, g (c, m) (a, i) ≠ 0 → m = k0 ∨ m = k1) ∧
    (∀ a c m, g (c, m) (a, j) ≠ 0 → m = k0 ∨ m = k1) ∧
    (∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = i ∨ i' = j) ∧
    (∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = i ∨ i' = j) ∧
    -- Exact `g (0, k) (0, i)` norms (`lam / √2` on `k0, k1`):
    ‖g (0, k0) (0, i)‖ ^ 2 = lam ^ 2 / 2 ∧
    ‖g (0, k1) (0, i)‖ ^ 2 = lam ^ 2 / 2 ∧
    ‖g (0, k0) (0, j)‖ ^ 2 = lam ^ 2 / 2 ∧
    ‖g (0, k1) (0, j)‖ ^ 2 = lam ^ 2 / 2 ∧
    -- Exact proportionality ratios on `(i, j)` and `(k0, k1)`:
    (∀ k, g (1, k) (0, i) = r * g (0, k) (0, i)) ∧
    (∀ k, g (1, k) (0, j) = -r * g (0, k) (0, j)) ∧
    (∃ s0 : ℂ, ‖s0‖ = mu / lam ∧
      g (0, k0) (1, i) = s0 * g (0, k0) (0, i) ∧
      g (0, k1) (1, i) = -s0 * g (0, k1) (0, i) ∧
      g (0, k0) (1, j) = s0 * g (0, k0) (0, j) ∧
      g (0, k1) (1, j) = -s0 * g (0, k1) (0, j)) ∧
    (∀ k, g (1, k) (1, i) = (((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * g (0, k) (1, i)) ∧
    (∀ k, g (1, k) (1, j) = (-(((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r)) * g (0, k) (1, j))

/-- **3-Line Algebraic Pop-Balance Rigidity Lemma:**
Used symmetrically by both the row and column population-annihilation laws in
`r2_typeI_gate_classification`. -/
private lemma pop_balance_rigidity (p lam mu : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hlam : 0 < lam) (hmu : 0 < mu) (hsq : lam ^ 2 + mu ^ 2 = 1)
    (w : ℂ) (hw : ‖w‖ = (mu / lam) ^ 2)
    (hEq : (p : ℂ) * (1 + w) + ((1 - p : ℝ) : ℂ) * ((((mu / lam) ^ 2 : ℝ) : ℂ) +
      (((lam / mu) ^ 2 : ℝ) : ℂ) * w) = 0) :
    (2 * p - 1) * (2 * lam ^ 2 - 1) = 0 ∧ w = -(((mu / lam) ^ 2 : ℝ) : ℂ) := by
  let z : ℂ := (((lam / mu) ^ 2 : ℝ) : ℂ) * w
  have hz_norm : ‖z‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hw]
    field_simp [hlam.ne', hmu.ne']
  have h1p : 0 < 1 - p := by linarith
  let A : ℝ := p * lam ^ 2 + (1 - p) * mu ^ 2
  let B : ℝ := p * mu ^ 2 + (1 - p) * lam ^ 2
  have hA_pos : 0 < A := add_pos (mul_pos hp0 (sq_pos_of_pos hlam)) (mul_pos h1p (sq_pos_of_pos hmu))
  have hB_pos : 0 < B := add_pos (mul_pos hp0 (sq_pos_of_pos hmu)) (mul_pos h1p (sq_pos_of_pos hlam))
  have hR1 : lam ^ 2 * (mu / lam) ^ 2 = mu ^ 2 := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hlam.ne')]
  have hR2 : (lam / mu) ^ 2 * (mu / lam) ^ 2 = 1 := by field_simp [hlam.ne', hmu.ne']
  have hC1 : ((lam ^ 2 : ℝ) : ℂ) * (((mu / lam) ^ 2 : ℝ) : ℂ) = ((mu ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hR1]
  have hC2 : (((lam / mu) ^ 2 : ℝ) : ℂ) * (((mu / lam) ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hR2, Complex.ofReal_one]
  have hw_eq : w = (((mu / lam) ^ 2 : ℝ) : ℂ) * z := by
    dsimp only [z]
    rw [← mul_assoc, mul_comm ((((mu / lam) ^ 2 : ℝ) : ℂ)), hC2, one_mul]
  have hABz : (A : ℂ) + (B : ℂ) * z = 0 := by
    have hMul : ((lam ^ 2 : ℝ) : ℂ) * ((p : ℂ) * (1 + w) +
        ((1 - p : ℝ) : ℂ) * ((((mu / lam) ^ 2 : ℝ) : ℂ) + (((lam / mu) ^ 2 : ℝ) : ℂ) * w)) = 0 := by
      rw [hEq, mul_zero]
    rw [hw_eq] at hMul
    rw [← hMul]
    dsimp only [A, B]
    have hStep : ((lam ^ 2 : ℝ) : ℂ) * ((p : ℂ) * (1 + (((mu / lam) ^ 2 : ℝ) : ℂ) * z) +
        ((1 - p : ℝ) : ℂ) * ((((mu / lam) ^ 2 : ℝ) : ℂ) +
          (((lam / mu) ^ 2 : ℝ) : ℂ) * ((((mu / lam) ^ 2 : ℝ) : ℂ) * z))) =
        (p : ℂ) * ((lam ^ 2 : ℝ) : ℂ) +
        (p : ℂ) * (((lam ^ 2 : ℝ) : ℂ) * (((mu / lam) ^ 2 : ℝ) : ℂ)) * z +
        ((1 - p : ℝ) : ℂ) * (((lam ^ 2 : ℝ) : ℂ) * (((mu / lam) ^ 2 : ℝ) : ℂ)) +
        ((1 - p : ℝ) : ℂ) * ((lam ^ 2 : ℝ) : ℂ) *
          ((((lam / mu) ^ 2 : ℝ) : ℂ) * (((mu / lam) ^ 2 : ℝ) : ℂ)) * z := by
      ring
    rw [hStep, hC1, hC2]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  have hBz_eq : (B : ℂ) * z = -(A : ℂ) := eq_neg_of_add_eq_zero_right hABz
  have hA_eq_B : A = B := by
    have hn := congrArg norm hBz_eq
    rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hB_pos.le, Real.norm_of_nonneg hA_pos.le, hz_norm, mul_one] at hn
    exact hn.symm
  have hProd0 : (2 * p - 1) * (2 * lam ^ 2 - 1) = 0 := by
    have hmu2 : mu ^ 2 = 1 - lam ^ 2 := by linarith
    have hSub : A - B = (2 * p - 1) * (2 * lam ^ 2 - 1) := by
      dsimp only [A, B]; rw [hmu2]; ring
    linarith
  have hz_neg1 : z = -1 := by
    rw [← hA_eq_B] at hBz_eq
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hA_pos.ne')
    rw [hBz_eq]; ring
  exact ⟨hProd0, by rw [hw_eq, hz_neg1, mul_neg, mul_one]⟩

set_option maxHeartbeats 800000 in
/-- **Complete Arbitrary-`n` Type-I One-Site Gate Classification (`r2_typeI_gate_classification`):**
Every unitary `g` on `Qubit × M` such that BOTH `g` and `gᴴ` satisfy Type-I matter annihilation
(`matUnit 0 0` and `matUnit 1 1`) AND literal population annihilation on `ωA = diag(p, 1 - p)`
(`0 < p < 1`) partitions `M` into three column classes:
`IsTypeZCol g i ∨ IsMonomialCol g i ∨ IsPairCol p g i`! -/
theorem r2_typeI_gate_classification {M : Type*} [Fintype M] [DecidableEq M]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg1 : gᴴ * g = 1) (hg2 : g * gᴴ = 1)
    (hMat : ∀ a : Qubit, ∀ i j : M, i ≠ j →
      partialTraceRight (g * (matUnit a a ⊗ₖ matUnit i j) * gᴴ) = 0)
    (hMatAdj : ∀ a : Qubit, ∀ i j : M, i ≠ j →
      partialTraceRight (gᴴ * (matUnit a a ⊗ₖ matUnit i j) * g) = 0)
    (hPop : ∀ i j k : M, i ≠ j →
      partialTraceLeftQ (g * (Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] ⊗ₖ matUnit i j) * gᴴ) k k = 0)
    (hPopAdj : ∀ i j k : M, i ≠ j →
      partialTraceLeftQ (gᴴ * (Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] ⊗ₖ matUnit i j) * g) k k = 0) :
    ∀ i : M, IsTypeZCol g i ∨ IsMonomialCol g i ∨ IsPairCol p g i := by
  -- Step 1: Extract product-state factorizations for `g` and `gᴴ` at `|0⟩` and `|1⟩`!
  have hE0 : Matrix.vecMulVec (![1, 0] : Qubit → ℂ) (star ![1, 0]) = matUnit (0 : Qubit) 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.vecMulVec_apply, matUnit]
  have hE1 : Matrix.vecMulVec (![0, 1] : Qubit → ℂ) (star ![0, 1]) = matUnit (1 : Qubit) 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.vecMulVec_apply, matUnit]
  have h0nz : (![1, 0] : Qubit → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have h1nz : (![0, 1] : Qubit → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  obtain ⟨α0, v0, hv0_on, hg_col0⟩ := oneSite_pure_slice_product g hg1 ![1, 0] h0nz
    (fun i j hij => by rw [hE0]; exact hMat 0 i j hij)
  obtain ⟨α1, v1, hv1_on, hg_col1⟩ := oneSite_pure_slice_product g hg1 ![0, 1] h1nz
    (fun i j hij => by rw [hE1]; exact hMat 1 i j hij)
  have hgAdj1 : (gᴴ)ᴴ * gᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hg2
  obtain ⟨β0, w0, hw0_on, hg_row0⟩ := oneSite_pure_slice_product gᴴ hgAdj1 ![1, 0] h0nz
    (fun i j hij => by rw [hE0, Matrix.conjTranspose_conjTranspose]; exact hMatAdj 0 i j hij)
  obtain ⟨β1, w1, hw1_on, hg_row1⟩ := oneSite_pure_slice_product gᴴ hgAdj1 ![0, 1] h1nz
    (fun i j hij => by rw [hE1, Matrix.conjTranspose_conjTranspose]; exact hMatAdj 1 i j hij)
  -- Simplify column/row entry formulas:
  have hC0 : ∀ i c m, g (c, m) (0, i) = α0 i c * v0 i m := fun i c m => by
    simpa [Fin.sum_univ_two] using hg_col0 i c m
  have hC1 : ∀ i c m, g (c, m) (1, i) = α1 i c * v1 i m := fun i c m => by
    simpa [Fin.sum_univ_two] using hg_col1 i c m
  have hR0 : ∀ k a i, g (0, k) (a, i) = star (β0 k a) * star (w0 k i) := fun k a i => by
    have h := hg_row0 k a i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero, Matrix.conjTranspose_apply] at h
    have hs := congrArg star h
    simpa [star_mul', star_star] using hs
  have hR1 : ∀ k a i, g (1, k) (a, i) = star (β1 k a) * star (w1 k i) := fun k a i => by
    have h := hg_row1 k a i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      zero_add, Matrix.conjTranspose_apply] at h
    have hs := congrArg star h
    simpa [star_mul', star_star] using hs
  -- Helper: norm-squared identities for `α0, α1, β0, β1` and orthonormal row sums of `w0, w1`!
  have hStarMul : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hα0_norm : ∀ i : M, ‖α0 i 0‖ ^ 2 + ‖α0 i 1‖ ^ 2 = 1 := by
    intro i
    have h1 := congrFun (congrFun hg1 (0, i)) (0, i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fintype.sum_prod_type, Fin.sum_univ_two, hC0, star_mul'] at h1
    have hS : ∀ c : Qubit, ∑ m : M, star (α0 i c) * star (v0 i m) * (α0 i c * v0 i m) =
        ((‖α0 i c‖ ^ 2 : ℝ) : ℂ) := by
      intro c
      have hFact : ∀ m : M, star (α0 i c) * star (v0 i m) * (α0 i c * v0 i m) =
          (star (α0 i c) * α0 i c) * (star (v0 i m) * v0 i m) := fun m => by ring
      simp_rw [hFact, ← Finset.mul_sum]
      have hv : (∑ m : M, star (v0 i m) * v0 i m) = 1 := by simpa [vecIP] using hv0_on i i
      rw [hv, mul_one, hStarMul]
    rw [hS 0, hS 1] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hα1_norm : ∀ i : M, ‖α1 i 0‖ ^ 2 + ‖α1 i 1‖ ^ 2 = 1 := by
    intro i
    have h1 := congrFun (congrFun hg1 (1, i)) (1, i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fintype.sum_prod_type, Fin.sum_univ_two, hC1, star_mul'] at h1
    have hS : ∀ c : Qubit, ∑ m : M, star (α1 i c) * star (v1 i m) * (α1 i c * v1 i m) =
        ((‖α1 i c‖ ^ 2 : ℝ) : ℂ) := by
      intro c
      have hFact : ∀ m : M, star (α1 i c) * star (v1 i m) * (α1 i c * v1 i m) =
          (star (α1 i c) * α1 i c) * (star (v1 i m) * v1 i m) := fun m => by ring
      simp_rw [hFact, ← Finset.mul_sum]
      have hv : (∑ m : M, star (v1 i m) * v1 i m) = 1 := by simpa [vecIP] using hv1_on i i
      rw [hv, mul_one, hStarMul]
    rw [hS 0, hS 1] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hβ0_norm : ∀ k : M, ‖β0 k 0‖ ^ 2 + ‖β0 k 1‖ ^ 2 = 1 := by
    intro k
    have h1 := congrFun (congrFun hg2 (0, k)) (0, k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fintype.sum_prod_type, Fin.sum_univ_two, hR0, star_mul', star_star] at h1
    have hS : ∀ a : Qubit, ∑ i : M, star (β0 k a) * star (w0 k i) * (β0 k a * w0 k i) =
        ((‖β0 k a‖ ^ 2 : ℝ) : ℂ) := by
      intro a
      have hFact : ∀ i : M, star (β0 k a) * star (w0 k i) * (β0 k a * w0 k i) =
          (star (β0 k a) * β0 k a) * (star (w0 k i) * w0 k i) := fun i => by ring
      simp_rw [hFact, ← Finset.mul_sum]
      have hw : (∑ i : M, star (w0 k i) * w0 k i) = 1 := by simpa [vecIP] using hw0_on k k
      rw [hw, mul_one, hStarMul]
    rw [hS 0, hS 1] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hβ1_norm : ∀ k : M, ‖β1 k 0‖ ^ 2 + ‖β1 k 1‖ ^ 2 = 1 := by
    intro k
    have h1 := congrFun (congrFun hg2 (1, k)) (1, k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fintype.sum_prod_type, Fin.sum_univ_two, hR1, star_mul', star_star] at h1
    have hS : ∀ a : Qubit, ∑ i : M, star (β1 k a) * star (w1 k i) * (β1 k a * w1 k i) =
        ((‖β1 k a‖ ^ 2 : ℝ) : ℂ) := by
      intro a
      have hFact : ∀ i : M, star (β1 k a) * star (w1 k i) * (β1 k a * w1 k i) =
          (star (β1 k a) * β1 k a) * (star (w1 k i) * w1 k i) := fun i => by ring
      simp_rw [hFact, ← Finset.mul_sum]
      have hw : (∑ i : M, star (w1 k i) * w1 k i) = 1 := by simpa [vecIP] using hw1_on k k
      rw [hw, mul_one, hStarMul]
    rw [hS 0, hS 1] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  -- Orthonormal basis transpose: `∑ k, ‖w0 k i‖^2 = 1` and `∑ k, ‖w1 k i‖^2 = 1`!
  have hON_col_sum : ∀ (u : M → M → ℂ), (∀ a b, vecIP (u a) (u b) = if a = b then 1 else 0) →
      ∀ i : M, ∑ k : M, ‖u k i‖ ^ 2 = 1 := by
    intro u hu i
    let U : CMatrix M M := fun k j => u k j
    have hUUh : U * Uᴴ = 1 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U]
      have h := congrArg star (hu a b)
      simp only [vecIP, star_sum, star_mul', star_star] at h
      by_cases hab : a = b
      · subst hab; simpa [mul_comm] using h
      · simpa [hab, mul_comm] using h
    have hUhU : Uᴴ * U = 1 := mul_eq_one_comm.mp hUUh
    have h1 := congrArg Complex.re (congrFun (congrFun hUhU i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum, U] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hStarMul, Complex.ofReal_re]
  have hw0_col : ∀ i : M, ∑ k : M, ‖w0 k i‖ ^ 2 = 1 := hON_col_sum w0 hw0_on
  have hw1_col : ∀ i : M, ∑ k : M, ‖w1 k i‖ ^ 2 = 1 := hON_col_sum w1 hw1_on
  -- Singular-value matching for `g00`: `g (0, k) (0, i) ≠ 0 → ‖β0 k 0‖ = ‖α0 i 0‖`!
  have hSV00 : ∀ k i : M, g (0, k) (0, i) ≠ 0 → ‖β0 k 0‖ = ‖α0 i 0‖ := by
    intro k i hne
    let g00 : CMatrix M M := fun m j => g (0, m) (0, j)
    have hL : ∀ m j : M, (g00ᴴ * g00) m j = if m = j then ((‖α0 m 0‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro m j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, g00, hC0, star_mul']
      have hFact : ∀ r : M, star (α0 m 0) * star (v0 m r) * (α0 j 0 * v0 j r) =
          (star (α0 m 0) * α0 j 0) * (star (v0 m r) * v0 j r) := fun r => by ring
      simp_rw [hFact, ← Finset.mul_sum]
      change (star (α0 m 0) * α0 j 0) * vecIP (v0 m) (v0 j) = _
      rw [hv0_on m j]
      by_cases hmj : m = j
      · subst hmj; rw [if_pos rfl, mul_one, if_pos rfl, hStarMul]
      · simp [hmj]
    have hR : ∀ m j : M, (g00 * g00ᴴ) m j = if m = j then ((‖β0 m 0‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro m j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, g00, hR0, star_mul', star_star]
      have hFact : ∀ r : M, star (β0 m 0) * star (w0 m r) * (β0 j 0 * w0 j r) =
          (star (β0 m 0) * β0 j 0) * (star (w0 m r) * w0 j r) := fun r => by ring
      simp_rw [hFact, ← Finset.mul_sum]
      change (star (β0 m 0) * β0 j 0) * vecIP (w0 m) (w0 j) = _
      rw [hw0_on m j]
      by_cases hmj : m = j
      · subst hmj; rw [if_pos rfl, mul_one, if_pos rfl, hStarMul]
      · simp [hmj]
    have hAssoc := congrFun (congrFun (Matrix.mul_assoc g00 g00ᴴ g00) k) i
    have hLHS : ((g00 * g00ᴴ) * g00) k i = ((‖β0 k 0‖ ^ 2 : ℝ) : ℂ) * g00 k i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · rw [hR k k, if_pos rfl]
      · intro r _ hr; rw [hR k r, if_neg (Ne.symm hr), zero_mul]
      · intro h; exact (h (Finset.mem_univ k)).elim
    have hRHS : (g00 * (g00ᴴ * g00)) k i = g00 k i * ((‖α0 i 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hL i i, if_pos rfl]
      · intro r _ hr; rw [hL r i, if_neg hr, mul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hLHS, hRHS, mul_comm (g00 k i)] at hAssoc
    have hSq : ((‖β0 k 0‖ ^ 2 : ℝ) : ℂ) = ((‖α0 i 0‖ ^ 2 : ℝ) : ℂ) :=
      mul_right_cancel₀ hne hAssoc
    have hSqR : ‖β0 k 0‖ ^ 2 = ‖α0 i 0‖ ^ 2 := Complex.ofReal_injective hSq
    nlinarith [norm_nonneg (β0 k 0), norm_nonneg (α0 i 0)]
  -- Singular-value matching for `g10`: `g (1, k) (0, i) ≠ 0 → ‖β1 k 0‖ = ‖α0 i 1‖`!
  have hSV10 : ∀ k i : M, g (1, k) (0, i) ≠ 0 → ‖β1 k 0‖ = ‖α0 i 1‖ := by
    intro k i hne
    let g10 : CMatrix M M := fun m j => g (1, m) (0, j)
    have hL : ∀ m j : M, (g10ᴴ * g10) m j = if m = j then ((‖α0 m 1‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro m j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, g10, hC0, star_mul']
      have hFact : ∀ r : M, star (α0 m 1) * star (v0 m r) * (α0 j 1 * v0 j r) =
          (star (α0 m 1) * α0 j 1) * (star (v0 m r) * v0 j r) := fun r => by ring
      simp_rw [hFact, ← Finset.mul_sum]
      change (star (α0 m 1) * α0 j 1) * vecIP (v0 m) (v0 j) = _
      rw [hv0_on m j]
      by_cases hmj : m = j
      · subst hmj; rw [if_pos rfl, mul_one, if_pos rfl, hStarMul]
      · simp [hmj]
    have hR : ∀ m j : M, (g10 * g10ᴴ) m j = if m = j then ((‖β1 m 0‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro m j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, g10, hR1, star_mul', star_star]
      have hFact : ∀ r : M, star (β1 m 0) * star (w1 m r) * (β1 j 0 * w1 j r) =
          (star (β1 m 0) * β1 j 0) * (star (w1 m r) * w1 j r) := fun r => by ring
      simp_rw [hFact, ← Finset.mul_sum]
      change (star (β1 m 0) * β1 j 0) * vecIP (w1 m) (w1 j) = _
      rw [hw1_on m j]
      by_cases hmj : m = j
      · subst hmj; rw [if_pos rfl, mul_one, if_pos rfl, hStarMul]
      · simp [hmj]
    have hAssoc := congrFun (congrFun (Matrix.mul_assoc g10 g10ᴴ g10) k) i
    have hLHS : ((g10 * g10ᴴ) * g10) k i = ((‖β1 k 0‖ ^ 2 : ℝ) : ℂ) * g10 k i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · rw [hR k k, if_pos rfl]
      · intro r _ hr; rw [hR k r, if_neg (Ne.symm hr), zero_mul]
      · intro h; exact (h (Finset.mem_univ k)).elim
    have hRHS : (g10 * (g10ᴴ * g10)) k i = g10 k i * ((‖α0 i 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hL i i, if_pos rfl]
      · intro r _ hr; rw [hL r i, if_neg hr, mul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hLHS, hRHS, mul_comm (g10 k i)] at hAssoc
    have hSq : ((‖β1 k 0‖ ^ 2 : ℝ) : ℂ) = ((‖α0 i 1‖ ^ 2 : ℝ) : ℂ) :=
      mul_right_cancel₀ hne hAssoc
    have hSqR : ‖β1 k 0‖ ^ 2 = ‖α0 i 1‖ ^ 2 := Complex.ofReal_injective hSq
    nlinarith [norm_nonneg (β1 k 0), norm_nonneg (α0 i 1)]
  -- Helper: evaluate literal population annihilation `hPop` explicitly in terms of `g (c, k) (a, i)`!
  have hPopEval : ∀ i j k : M, i ≠ j →
      (p : ℂ) * (g (0, k) (0, i) * star (g (0, k) (0, j)) + g (1, k) (0, i) * star (g (1, k) (0, j))) +
      ((1 - p : ℝ) : ℂ) * (g (0, k) (1, i) * star (g (0, k) (1, j)) + g (1, k) (1, i) * star (g (1, k) (1, j))) = 0 := by
    intro i j k hij
    have h0 := hPop i j k hij
    rw [← h0]
    simp only [partialTraceLeftQ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, matUnit, Fin.sum_univ_two]
    have hSlice : ∀ c : Qubit,
        (∑ x : Qubit × M, (∑ y : Qubit × M, g (c, k) y *
          (Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] y.1 x.1 * if y.2 = i ∧ x.2 = j then 1 else 0)) *
          star (g (c, k) x)) =
        (p : ℂ) * (g (c, k) (0, i) * star (g (c, k) (0, j))) +
        ((1 - p : ℝ) : ℂ) * (g (c, k) (1, i) * star (g (c, k) (1, j))) := by
      intro c
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j]
      · rw [Fin.sum_univ_two]
        have hIn : ∀ a : Qubit,
            (∑ y : Qubit × M, g (c, k) y *
              (Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] y.1 a * if y.2 = i ∧ j = j then 1 else 0)) =
            g (c, k) (a, i) * (![(p : ℂ), ((1 - p : ℝ) : ℂ)] a) := by
          intro a
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single a]
            · simp
            · intro a' _ ha'; simp [ha']
            · intro h; exact (h (Finset.mem_univ a)).elim
          · intro m _ hm; apply Finset.sum_eq_zero; intro a' _; simp [hm]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hIn 0, hIn 1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · intro m _ hm
        apply Finset.sum_eq_zero; intro a _
        rw [Finset.sum_eq_zero (fun y _ => by simp [hm]), zero_mul]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hSlice 0, hSlice 1]; ring
  -- Helper: evaluate `hPopAdj` explicitly!
  have hPopAdjEval : ∀ k1 k2 i : M, k1 ≠ k2 →
      (p : ℂ) * (star (g (0, k1) (0, i)) * g (0, k2) (0, i) + star (g (0, k1) (1, i)) * g (0, k2) (1, i)) +
      ((1 - p : ℝ) : ℂ) * (star (g (1, k1) (0, i)) * g (1, k2) (0, i) + star (g (1, k1) (1, i)) * g (1, k2) (1, i)) = 0 := by
    intro k1 k2 i hk
    have h0 := hPopAdj k1 k2 i hk
    rw [← h0]
    simp only [partialTraceLeftQ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, matUnit, Fin.sum_univ_two]
    have hSlice : ∀ a : Qubit,
        (∑ x : Qubit × M, (∑ y : Qubit × M, star (g y (a, i)) *
          (Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] y.1 x.1 * if y.2 = k1 ∧ x.2 = k2 then 1 else 0)) *
          g x (a, i)) =
        (p : ℂ) * (star (g (0, k1) (a, i)) * g (0, k2) (a, i)) +
        ((1 - p : ℝ) : ℂ) * (star (g (1, k1) (a, i)) * g (1, k2) (a, i)) := by
      intro a
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k2]
      · rw [Fin.sum_univ_two]
        have hIn : ∀ c : Qubit,
            (∑ y : Qubit × M, star (g y (a, i)) *
              (Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] y.1 c * if y.2 = k1 ∧ k2 = k2 then 1 else 0)) =
            star (g (c, k1) (a, i)) * (![(p : ℂ), ((1 - p : ℝ) : ℂ)] c) := by
          intro c
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k1]
          · rw [Finset.sum_eq_single c]
            · simp
            · intro c' _ hc'; simp [hc']
            · intro h; exact (h (Finset.mem_univ c)).elim
          · intro m _ hm; apply Finset.sum_eq_zero; intro c' _; simp [hm]
          · intro h; exact (h (Finset.mem_univ k1)).elim
        rw [hIn 0, hIn 1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · intro m _ hm
        apply Finset.sum_eq_zero; intro c _
        rw [Finset.sum_eq_zero (fun y _ => by simp [hm]), zero_mul]
      · intro h; exact (h (Finset.mem_univ k2)).elim
    rw [hSlice 0, hSlice 1]; ring
  -- Now classify each column `i : M`!
  intro i
  by_cases hLam1 : ‖α0 i 0‖ = 1
  · -- **Case 1a (`‖α0 i 0‖ = 1`):** `IsTypeZCol g i` with `c0 = 0, c1 = 1`!
    left
    refine ⟨0, 1, by decide, ?_, ?_⟩
    · intro c m hne
      have hα01 : α0 i 1 = 0 := by
        have h := hα0_norm i; rw [hLam1] at h
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      fin_cases c
      · rfl
      · exfalso; apply hne; change g (1, m) (0, i) = 0; rw [hC0, hα01, zero_mul]
    · intro c m hne
      fin_cases c
      · exfalso; apply hne
        -- Show `g (0, m) (1, i) = 0` for all `m`!
        change g (0, m) (1, i) = 0
        rw [hR0]
        by_cases hwm : w0 m i = 0
        · simp [hwm]
        · -- Every `m` with `w0 m i ≠ 0` must have `‖β0 m 0‖ = 1`, hence `β0 m 1 = 0`!
          have hSum1 : ∑ k : M, ‖g (0, k) (0, i)‖ ^ 2 = 1 := by
            have h1 : ∑ k : M, ‖g (0, k) (0, i)‖ ^ 2 = ‖α0 i 0‖ ^ 2 * ∑ k : M, ‖v0 i k‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [hC0, norm_mul, mul_pow]
            have hv1 : ∑ k : M, ‖v0 i k‖ ^ 2 = 1 := by
              have h := congrArg Complex.re (hv0_on i i)
              rw [if_pos rfl, vecIP_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
              exact h
            rw [h1, hLam1, hv1]; norm_num
          have hSumW : ∑ k : M, (1 - ‖β0 k 0‖ ^ 2) * ‖w0 k i‖ ^ 2 = 0 := by
            have hSub : ∑ k : M, (1 - ‖β0 k 0‖ ^ 2) * ‖w0 k i‖ ^ 2 =
                (∑ k : M, ‖w0 k i‖ ^ 2) - ∑ k : M, ‖g (0, k) (0, i)‖ ^ 2 := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => by
                rw [hR0, norm_mul, norm_star, norm_star, mul_pow]; ring
            rw [hSub, hw0_col i, hSum1, sub_self]
          have hTerm0 : (1 - ‖β0 m 0‖ ^ 2) * ‖w0 m i‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
              mul_nonneg (by linarith [hβ0_norm k, sq_nonneg ‖β0 k 1‖]) (sq_nonneg _)).mp
              hSumW m (Finset.mem_univ m)
          have hwm_pos : ‖w0 m i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hwm)
          have hβm : ‖β0 m 0‖ ^ 2 = 1 := by
            have h := (mul_eq_zero.mp hTerm0).resolve_right hwm_pos; linarith
          have hβm1 : β0 m 1 = 0 := by
            have h := hβ0_norm m
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
          simp [hβm1]
      · rfl
  · by_cases hLam0 : ‖α0 i 0‖ = 0
    · -- **Case 1b (`‖α0 i 0‖ = 0`, so `‖α0 i 1‖ = 1`):** `IsTypeZCol g i` with `c0 = 1, c1 = 0`!
      left
      have hMu1 : ‖α0 i 1‖ = 1 := by
        have h := hα0_norm i; rw [hLam0] at h
        nlinarith [norm_nonneg (α0 i 1)]
      refine ⟨1, 0, by decide, ?_, ?_⟩
      · intro c m hne
        have hα00 : α0 i 0 = 0 := norm_eq_zero.mp hLam0
        fin_cases c
        · exfalso; apply hne; change g (0, m) (0, i) = 0; rw [hC0, hα00, zero_mul]
        · rfl
      · intro c m hne
        fin_cases c
        · rfl
        · exfalso; apply hne
          change g (1, m) (1, i) = 0
          rw [hR1]
          by_cases hwm : w1 m i = 0
          · simp [hwm]
          · have hSum1 : ∑ k : M, ‖g (1, k) (0, i)‖ ^ 2 = 1 := by
              have h1 : ∑ k : M, ‖g (1, k) (0, i)‖ ^ 2 = ‖α0 i 1‖ ^ 2 * ∑ k : M, ‖v0 i k‖ ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [hC0, norm_mul, mul_pow]
              have hv1 : ∑ k : M, ‖v0 i k‖ ^ 2 = 1 := by
                have h := congrArg Complex.re (hv0_on i i)
                rw [if_pos rfl, vecIP_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
                exact h
              rw [h1, hMu1, hv1]; norm_num
            have hSumW : ∑ k : M, (1 - ‖β1 k 0‖ ^ 2) * ‖w1 k i‖ ^ 2 = 0 := by
              have hSub : ∑ k : M, (1 - ‖β1 k 0‖ ^ 2) * ‖w1 k i‖ ^ 2 =
                  (∑ k : M, ‖w1 k i‖ ^ 2) - ∑ k : M, ‖g (1, k) (0, i)‖ ^ 2 := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ => by
                  rw [hR1, norm_mul, norm_star, norm_star, mul_pow]; ring
              rw [hSub, hw1_col i, hSum1, sub_self]
            have hTerm0 : (1 - ‖β1 m 0‖ ^ 2) * ‖w1 m i‖ ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
                mul_nonneg (by linarith [hβ1_norm k, sq_nonneg ‖β1 k 1‖]) (sq_nonneg _)).mp
                hSumW m (Finset.mem_univ m)
            have hwm_pos : ‖w1 m i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hwm)
            have hβm : ‖β1 m 0‖ ^ 2 = 1 := by
              have h := (mul_eq_zero.mp hTerm0).resolve_right hwm_pos; linarith
            have hβm1 : β1 m 1 = 0 := by
              have h := hβ1_norm m
              exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
            simp [hβm1]
    · -- **Case 2 (`0 < ‖α0 i 0‖ < 1`):** `IsMonomialCol g i ∨ IsPairCol p g i`!
      right
      let lam : ℝ := ‖α0 i 0‖
      let mu : ℝ := ‖α0 i 1‖
      have hlam_pos : 0 < lam := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hLam0)
      have hlam_lt1 : lam < 1 := by
        have h := hα0_norm i
        have hle : lam ≤ 1 := by nlinarith [norm_nonneg (α0 i 0), sq_nonneg ‖α0 i 1‖]
        exact lt_of_le_of_ne hle hLam1
      have hlam_mu_sq : lam ^ 2 + mu ^ 2 = 1 := hα0_norm i
      have hmu_pos : 0 < mu := by nlinarith [norm_nonneg (α0 i 1)]
      have hα00_ne : α0 i 0 ≠ 0 := norm_ne_zero_iff.mp hlam_pos.ne'
      have hα01_ne : α0 i 1 ≠ 0 := norm_ne_zero_iff.mp hmu_pos.ne'
      -- Key support equivalence for ANY `j` with `‖α0 j 0‖ = lam`: `w0 k j ≠ 0 ↔ v0 j k ≠ 0` and `w1 k j ≠ 0 ↔ v0 j k ≠ 0`!
      have hSuppEq : ∀ j : M, ‖α0 j 0‖ = lam →
          (∀ k : M, ‖w0 k j‖ = ‖v0 j k‖) ∧ (∀ k : M, ‖w1 k j‖ = ‖v0 j k‖) ∧
          (∀ k : M, g (0, k) (0, j) ≠ 0 ↔ v0 j k ≠ 0) ∧
          (∀ k : M, g (1, k) (0, j) ≠ 0 ↔ v0 j k ≠ 0) ∧
          (∀ k : M, g (0, k) (1, j) ≠ 0 ↔ v0 j k ≠ 0) ∧
          (∀ k : M, g (1, k) (1, j) ≠ 0 ↔ v0 j k ≠ 0) := by
        intro j hjlam
        have hjmu : ‖α0 j 1‖ = mu := by
          have h := hα0_norm j; rw [hjlam] at h
          nlinarith [norm_nonneg (α0 j 1)]
        have hj00 : α0 j 0 ≠ 0 := norm_ne_zero_iff.mp (hjlam ▸ hlam_pos).ne'
        have hj01 : α0 j 1 ≠ 0 := norm_ne_zero_iff.mp (hjmu ▸ hmu_pos).ne'
        have h00_iff : ∀ k, g (0, k) (0, j) ≠ 0 ↔ v0 j k ≠ 0 := fun k => by
          rw [hC0]; exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero hj00 h⟩
        have h10_iff : ∀ k, g (1, k) (0, j) ≠ 0 ↔ v0 j k ≠ 0 := fun k => by
          rw [hC0]; exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero hj01 h⟩
        have hw0_eq : ∀ k, ‖w0 k j‖ = ‖v0 j k‖ := by
          -- First: if `v0 j k ≠ 0`, `‖β0 k 0‖ = lam`, so `lam * ‖w0 k j‖ = lam * ‖v0 j k‖`!
          have hNzEq : ∀ k, v0 j k ≠ 0 → ‖w0 k j‖ = ‖v0 j k‖ := by
            intro k hvk
            have hgk : g (0, k) (0, j) ≠ 0 := (h00_iff k).mpr hvk
            have hβk : ‖β0 k 0‖ = lam := (hSV00 k j hgk).trans hjlam
            have hEq : ‖β0 k 0‖ * ‖w0 k j‖ = ‖α0 j 0‖ * ‖v0 j k‖ := by
              have h := congrArg norm ((hR0 k 0 j).symm.trans (hC0 j 0 k))
              simpa [norm_mul, norm_star] using h
            rw [hβk, hjlam] at hEq
            exact mul_left_cancel₀ hlam_pos.ne' hEq
          -- Sum `‖w0 k j‖^2` over `v0 j k ≠ 0` already equals `∑ ‖v0 j k‖^2 = 1 = ∑ ‖w0 k j‖^2`!
          have hZero : ∀ k, v0 j k = 0 → w0 k j = 0 := by
            have hv1 : ∑ k : M, ‖v0 j k‖ ^ 2 = 1 := by
              have h := congrArg Complex.re (hv0_on j j)
              rw [if_pos rfl, vecIP_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
              exact h
            have hDiff : ∑ k : M, (if v0 j k = 0 then ‖w0 k j‖ ^ 2 else 0) = 0 := by
              have hSplit : ∑ k : M, ‖w0 k j‖ ^ 2 =
                  (∑ k : M, if v0 j k = 0 then ‖w0 k j‖ ^ 2 else 0) +
                  (∑ k : M, if v0 j k = 0 then 0 else ‖v0 j k‖ ^ 2) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases hk : v0 j k = 0
                · simp [hk]
                · simp [hk, hNzEq k hk]
              have hVeq : (∑ k : M, if v0 j k = 0 then (0 : ℝ) else ‖v0 j k‖ ^ 2) = ∑ k : M, ‖v0 j k‖ ^ 2 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases hk : v0 j k = 0 <;> simp [hk]
              rw [hw0_col j, hVeq, hv1] at hSplit
              linarith
            intro k hk
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => by
              split_ifs <;> positivity).mp hDiff k (Finset.mem_univ k)
            rw [if_pos hk] at h0
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
          intro k
          by_cases hk : v0 j k = 0
          · rw [hk, hZero k hk]
          · exact hNzEq k hk
        have hw1_eq : ∀ k, ‖w1 k j‖ = ‖v0 j k‖ := by
          have hNzEq : ∀ k, v0 j k ≠ 0 → ‖w1 k j‖ = ‖v0 j k‖ := by
            intro k hvk
            have hgk : g (1, k) (0, j) ≠ 0 := (h10_iff k).mpr hvk
            have hβk : ‖β1 k 0‖ = mu := (hSV10 k j hgk).trans hjmu
            have hEq : ‖β1 k 0‖ * ‖w1 k j‖ = ‖α0 j 1‖ * ‖v0 j k‖ := by
              have h := congrArg norm ((hR1 k 0 j).symm.trans (hC0 j 1 k))
              simpa [norm_mul, norm_star] using h
            rw [hβk, hjmu] at hEq
            exact mul_left_cancel₀ hmu_pos.ne' hEq
          have hZero : ∀ k, v0 j k = 0 → w1 k j = 0 := by
            have hv1 : ∑ k : M, ‖v0 j k‖ ^ 2 = 1 := by
              have h := congrArg Complex.re (hv0_on j j)
              rw [if_pos rfl, vecIP_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
              exact h
            have hDiff : ∑ k : M, (if v0 j k = 0 then ‖w1 k j‖ ^ 2 else 0) = 0 := by
              have hSplit : ∑ k : M, ‖w1 k j‖ ^ 2 =
                  (∑ k : M, if v0 j k = 0 then ‖w1 k j‖ ^ 2 else 0) +
                  (∑ k : M, if v0 j k = 0 then 0 else ‖v0 j k‖ ^ 2) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases hk : v0 j k = 0
                · simp [hk]
                · simp [hk, hNzEq k hk]
              have hVeq : (∑ k : M, if v0 j k = 0 then (0 : ℝ) else ‖v0 j k‖ ^ 2) = ∑ k : M, ‖v0 j k‖ ^ 2 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases hk : v0 j k = 0 <;> simp [hk]
              rw [hw1_col j, hVeq, hv1] at hSplit
              linarith
            intro k hk
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => by
              split_ifs <;> positivity).mp hDiff k (Finset.mem_univ k)
            rw [if_pos hk] at h0
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
          intro k
          by_cases hk : v0 j k = 0
          · rw [hk, hZero k hk]
          · exact hNzEq k hk
        refine ⟨hw0_eq, hw1_eq, h00_iff, h10_iff, ?_, ?_⟩
        · intro k
          rw [hR0]
          constructor
          · intro h hv0; apply h
            have hwk : w0 k j = 0 := norm_eq_zero.mp (by rw [hw0_eq k, hv0, norm_zero])
            simp [hwk]
          · intro hvk
            have hβk : ‖β0 k 0‖ = lam := (hSV00 k j ((h00_iff k).mpr hvk)).trans hjlam
            have hβk1 : ‖β0 k 1‖ = mu := by have h := hβ0_norm k; rw [hβk] at h; nlinarith [norm_nonneg (β0 k 1)]
            exact mul_ne_zero (star_ne_zero.mpr (norm_ne_zero_iff.mp (hβk1 ▸ hmu_pos).ne'))
              (star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hw0_eq k]; exact norm_ne_zero_iff.mpr hvk)))
        · intro k
          rw [hR1]
          constructor
          · intro h hv0; apply h
            have hwk : w1 k j = 0 := norm_eq_zero.mp (by rw [hw1_eq k, hv0, norm_zero])
            simp [hwk]
          · intro hvk
            have hβk : ‖β1 k 0‖ = mu := (hSV10 k j ((h10_iff k).mpr hvk)).trans hjmu
            have hβk1 : ‖β1 k 1‖ = lam := by have h := hβ1_norm k; rw [hβk] at h; nlinarith [norm_nonneg (β1 k 1)]
            exact mul_ne_zero (star_ne_zero.mpr (norm_ne_zero_iff.mp (hβk1 ▸ hlam_pos).ne'))
              (star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hw1_eq k]; exact norm_ne_zero_iff.mpr hvk)))
      -- Key 3-line Pop-Annihilation Row Law: whenever `i1 ≠ i2` share a `k` with `v0 i1 k ≠ 0, v0 i2 k ≠ 0`
      -- (and `‖α0 i1 0‖ = lam`), we get `(2*p - 1)*(2*lam^2 - 1) = 0` AND `α0 i2 1 / α0 i2 0 = -(α0 i1 1 / α0 i1 0)`!
      have hRowLaw : ∀ i1 i2 k : M, i1 ≠ i2 → ‖α0 i1 0‖ = lam → v0 i1 k ≠ 0 → v0 i2 k ≠ 0 →
          ‖α0 i2 0‖ = lam ∧ (2 * p - 1) * (2 * lam ^ 2 - 1) = 0 ∧
          α0 i2 1 / α0 i2 0 = -(α0 i1 1 / α0 i1 0) := by
        intro i1 i2 k hne hi1lam hv1 hv2
        have h100 : g (0, k) (0, i1) ≠ 0 := ((hSuppEq i1 hi1lam).2.2.1 k).mpr hv1
        have hβk0 : ‖β0 k 0‖ = lam := (hSV00 k i1 h100).trans hi1lam
        have hβk1 : ‖β0 k 1‖ = mu := by
          have h := hβ0_norm k; rw [hβk0] at h
          have hsq : ‖β0 k 1‖ ^ 2 = mu ^ 2 := by linarith [hlam_mu_sq]
          exact (sq_eq_sq₀ (norm_nonneg _) hmu_pos.le).mp hsq
        have hi1mu : ‖α0 i1 1‖ = mu := by
          have h := hα0_norm i1; rw [hi1lam] at h
          have hsq : ‖α0 i1 1‖ ^ 2 = mu ^ 2 := by linarith [hlam_mu_sq]
          exact (sq_eq_sq₀ (norm_nonneg _) hmu_pos.le).mp hsq
        have h110 : g (1, k) (0, i1) ≠ 0 := ((hSuppEq i1 hi1lam).2.2.2.1 k).mpr hv1
        have hβ1k0 : ‖β1 k 0‖ = mu := (hSV10 k i1 h110).trans hi1mu
        have h200 : g (0, k) (0, i2) ≠ 0 := by
          by_contra hz
          rw [hC0] at hz
          have hα20 : α0 i2 0 = 0 := (mul_eq_zero.mp hz).resolve_right hv2
          have hα21 : ‖α0 i2 1‖ = 1 := by
            have h := hα0_norm i2; rw [hα20, norm_zero] at h
            have hsq : ‖α0 i2 1‖ ^ 2 = 1 ^ 2 := by linarith
            exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
          have h210 : g (1, k) (0, i2) ≠ 0 := by
            rw [hC0]; exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [hα21]; norm_num)) hv2
          have hβ1_b : ‖β1 k 0‖ = 1 := (hSV10 k i2 h210).trans hα21
          have hmu1 : mu = 1 := hβ1k0.symm.trans hβ1_b
          have hlam0 : lam ^ 2 = 0 := by nlinarith [hlam_mu_sq, hmu1]
          exact hlam_pos.ne' (sq_eq_zero_iff.mp hlam0)
        have hi2lam : ‖α0 i2 0‖ = lam := (hSV00 k i2 h200).symm.trans hβk0
        have hi2mu : ‖α0 i2 1‖ = mu := by
          have h := hα0_norm i2; rw [hi2lam] at h
          have hsq : ‖α0 i2 1‖ ^ 2 = mu ^ 2 := by linarith [hlam_mu_sq]
          exact (sq_eq_sq₀ (norm_nonneg _) hmu_pos.le).mp hsq
        have hβ1k1 : ‖β1 k 1‖ = lam := by
          have h := hβ1_norm k; rw [hβ1k0] at h
          have hsq : ‖β1 k 1‖ ^ 2 = lam ^ 2 := by linarith [hlam_mu_sq]
          exact (sq_eq_sq₀ (norm_nonneg _) hlam_pos.le).mp hsq
        -- Express all four entries at `(k, i1)` and `(k, i2)` as multiples of `g (0, k) (0, i1)` and `g (0, k) (0, i2)`!
        let r1 : ℂ := α0 i1 1 / α0 i1 0
        let r2 : ℂ := α0 i2 1 / α0 i2 0
        let s0 : ℂ := star (β0 k 1) / star (β0 k 0)
        let t0 : ℂ := star (β1 k 1) / star (β1 k 0)
        have hα10_ne : α0 i1 0 ≠ 0 := norm_ne_zero_iff.mp (hi1lam ▸ hlam_pos).ne'
        have hα20_ne : α0 i2 0 ≠ 0 := norm_ne_zero_iff.mp (hi2lam ▸ hlam_pos).ne'
        have hβ00_ne : star (β0 k 0) ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp (hβk0 ▸ hlam_pos).ne')
        have hβ10_ne : star (β1 k 0) ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp (hβ1k0 ▸ hmu_pos).ne')
        have hr1_norm : ‖r1‖ = mu / lam := by simp [r1, hi1lam, hi1mu]
        have hr2_norm : ‖r2‖ = mu / lam := by simp [r2, hi2lam, hi2mu]
        have hs0_sq : s0 * star s0 = (((mu / lam) ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, hStarMul]; simp [s0, hβk0, hβk1]
        have ht0_sq : t0 * star t0 = (((lam / mu) ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, hStarMul]; simp [t0, hβ1k0, hβ1k1]
        have hg10_1 : g (1, k) (0, i1) = r1 * g (0, k) (0, i1) := by
          rw [hC0, hC0]; dsimp only [r1]
          rw [← mul_assoc, div_mul_cancel₀ _ hα10_ne]
        have hg10_2 : g (1, k) (0, i2) = r2 * g (0, k) (0, i2) := by
          rw [hC0, hC0]; dsimp only [r2]
          rw [← mul_assoc, div_mul_cancel₀ _ hα20_ne]
        have hg01_1 : g (0, k) (1, i1) = s0 * g (0, k) (0, i1) := by
          rw [hR0, hR0]; dsimp only [s0]
          rw [← mul_assoc, div_mul_cancel₀ _ hβ00_ne]
        have hg01_2 : g (0, k) (1, i2) = s0 * g (0, k) (0, i2) := by
          rw [hR0, hR0]; dsimp only [s0]
          rw [← mul_assoc, div_mul_cancel₀ _ hβ00_ne]
        have hg11_1 : g (1, k) (1, i1) = t0 * r1 * g (0, k) (0, i1) := by
          rw [mul_assoc, ← hg10_1, hR1, hR1]; dsimp only [t0]
          rw [← mul_assoc, div_mul_cancel₀ _ hβ10_ne]
        have hg11_2 : g (1, k) (1, i2) = t0 * r2 * g (0, k) (0, i2) := by
          rw [mul_assoc, ← hg10_2, hR1, hR1]; dsimp only [t0]
          rw [← mul_assoc, div_mul_cancel₀ _ hβ10_ne]
        -- Plug into `hPopEval i1 i2 k hne` and cancel `g (0, k) (0, i1) * star (g (0, k) (0, i2)) ≠ 0`!
        have hPop0 := hPopEval i1 i2 k hne
        rw [hg10_1, hg10_2, hg01_1, hg01_2, hg11_1, hg11_2] at hPop0
        have hFact :
            ((p : ℂ) * (1 + r1 * star r2) +
              ((1 - p : ℝ) : ℂ) * (s0 * star s0 + (t0 * star t0) * (r1 * star r2))) *
            (g (0, k) (0, i1) * star (g (0, k) (0, i2))) = 0 := by
          rw [← hPop0]
          simp only [star_mul']
          ring
        have hCoeff0 : (p : ℂ) * (1 + r1 * star r2) +
            ((1 - p : ℝ) : ℂ) * ((((mu / lam) ^ 2 : ℝ) : ℂ) +
              (((lam / mu) ^ 2 : ℝ) : ℂ) * (r1 * star r2)) = 0 := by
          rw [← hs0_sq, ← ht0_sq]
          exact (mul_eq_zero.mp hFact).resolve_right (mul_ne_zero h100 (star_ne_zero.mpr h200))
        have hr12_norm : ‖r1 * star r2‖ = (mu / lam) ^ 2 := by
          rw [norm_mul, norm_star, hr1_norm, hr2_norm, sq]
        obtain ⟨hProd0, hr12⟩ := pop_balance_rigidity p lam mu hp0 hp1 hlam_pos hmu_pos hlam_mu_sq
          (r1 * star r2) hr12_norm hCoeff0
        have hr2_eq : r2 = -r1 := by
          have hr1_star : star r1 * r1 = (((mu / lam) ^ 2 : ℝ) : ℂ) := by
            rw [hStarMul, hr1_norm]
          have hsr2 : star r2 = -star r1 := by
            have hr1_ne : r1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hr1_norm]; exact div_ne_zero hmu_pos.ne' hlam_pos.ne')
            apply mul_left_cancel₀ hr1_ne
            rw [hr12, mul_neg, mul_comm r1 (star r1), hr1_star]
          have h := congrArg star hsr2
          simpa using h
        exact ⟨hi2lam, hProd0, hr2_eq⟩
      -- Symmetric 3-line Pop-Annihilation Column Law (from `hPopAdjEval`!):
      -- whenever `k1 ≠ k2` share an `i0` with `‖α0 i0 0‖ = lam` and `v0 i0 k1 ≠ 0, v0 i0 k2 ≠ 0`:
      -- `(2*p - 1)*(2*lam^2 - 1) = 0` AND `star (β0 k2 1) / star (β0 k2 0) = -(star (β0 k1 1) / star (β0 k1 0))`!
      have hColLaw : ∀ i0 k1 k2 : M, k1 ≠ k2 → ‖α0 i0 0‖ = lam → v0 i0 k1 ≠ 0 → v0 i0 k2 ≠ 0 →
          (2 * p - 1) * (2 * lam ^ 2 - 1) = 0 ∧
          star (β0 k2 1) / star (β0 k2 0) = -(star (β0 k1 1) / star (β0 k1 0)) := by
        intro i0 k1 k2 hk hi0lam hv1 hv2
        have h100 : g (0, k1) (0, i0) ≠ 0 := ((hSuppEq i0 hi0lam).2.2.1 k1).mpr hv1
        have h200 : g (0, k2) (0, i0) ≠ 0 := ((hSuppEq i0 hi0lam).2.2.1 k2).mpr hv2
        have h110 : g (1, k1) (0, i0) ≠ 0 := ((hSuppEq i0 hi0lam).2.2.2.1 k1).mpr hv1
        have h210 : g (1, k2) (0, i0) ≠ 0 := ((hSuppEq i0 hi0lam).2.2.2.1 k2).mpr hv2
        have hi0mu : ‖α0 i0 1‖ = mu := by
          have h := hα0_norm i0; rw [hi0lam] at h
          exact (sq_eq_sq₀ (norm_nonneg _) hmu_pos.le).mp (by linarith [hlam_mu_sq])
        have hβ01 : ‖β0 k1 0‖ = lam := (hSV00 k1 i0 h100).trans hi0lam
        have hβ02 : ‖β0 k2 0‖ = lam := (hSV00 k2 i0 h200).trans hi0lam
        have hβ01' : ‖β0 k1 1‖ = mu := by
          have h := hβ0_norm k1; rw [hβ01] at h
          exact (sq_eq_sq₀ (norm_nonneg _) hmu_pos.le).mp (by linarith [hlam_mu_sq])
        have hβ02' : ‖β0 k2 1‖ = mu := by
          have h := hβ0_norm k2; rw [hβ02] at h
          exact (sq_eq_sq₀ (norm_nonneg _) hmu_pos.le).mp (by linarith [hlam_mu_sq])
        have hβ11 : ‖β1 k1 0‖ = mu := (hSV10 k1 i0 h110).trans hi0mu
        have hβ12 : ‖β1 k2 0‖ = mu := (hSV10 k2 i0 h210).trans hi0mu
        let s1 : ℂ := star (β0 k1 1) / star (β0 k1 0)
        let s2 : ℂ := star (β0 k2 1) / star (β0 k2 0)
        let r0 : ℂ := α0 i0 1 / α0 i0 0
        have hα0_ne : α0 i0 0 ≠ 0 := norm_ne_zero_iff.mp (hi0lam ▸ hlam_pos).ne'
        have hβ01_ne : star (β0 k1 0) ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp (hβ01 ▸ hlam_pos).ne')
        have hβ02_ne : star (β0 k2 0) ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp (hβ02 ▸ hlam_pos).ne')
        -- Also express `g (1, k) (1, i0) = u0 * g (0, k) (1, i0)` where `u0 = α1 i0 1 / α1 i0 0`!
        have hα10_norm : ‖α1 i0 0‖ = mu := by
          have hSum : ∑ k : M, ‖g (0, k) (1, i0)‖ ^ 2 = mu ^ 2 := by
            have h1 : ∑ k : M, ‖g (0, k) (1, i0)‖ ^ 2 = ∑ k : M, mu ^ 2 * ‖v0 i0 k‖ ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hvk : v0 i0 k = 0
              · have hz : g (0, k) (1, i0) = 0 := not_not.mp (mt ((hSuppEq i0 hi0lam).2.2.2.2.1 k).mp (not_not.mpr hvk))
                simp [hz, hvk]
              · have hβk : ‖β0 k 0‖ = lam := (hSV00 k i0 (((hSuppEq i0 hi0lam).2.2.1 k).mpr hvk)).trans hi0lam
                have hβk1 : ‖β0 k 1‖ = mu := by
                  have h := hβ0_norm k; rw [hβk] at h
                  exact (sq_eq_sq₀ (norm_nonneg _) hmu_pos.le).mp (by linarith [hlam_mu_sq])
                rw [hR0, norm_mul, norm_star, norm_star, mul_pow, hβk1, (hSuppEq i0 hi0lam).1 k]
            rw [h1, ← Finset.mul_sum]
            have hv : ∑ k : M, ‖v0 i0 k‖ ^ 2 = 1 := by
              have h := congrArg Complex.re (hv0_on i0 i0)
              rw [if_pos rfl, vecIP_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
              exact h
            rw [hv, mul_one]
          have hSum2 : ∑ k : M, ‖g (0, k) (1, i0)‖ ^ 2 = ‖α1 i0 0‖ ^ 2 := by
            have h1 : ∑ k : M, ‖g (0, k) (1, i0)‖ ^ 2 = ‖α1 i0 0‖ ^ 2 * ∑ k : M, ‖v1 i0 k‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [hC1, norm_mul, mul_pow]
            have hv : ∑ k : M, ‖v1 i0 k‖ ^ 2 = 1 := by
              have h := congrArg Complex.re (hv1_on i0 i0)
              rw [if_pos rfl, vecIP_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
              exact h
            rw [h1, hv, mul_one]
          rw [hSum2] at hSum
          exact (sq_eq_sq₀ (norm_nonneg _) hmu_pos.le).mp hSum
        have hα11_norm : ‖α1 i0 1‖ = lam := by
          have h := hα1_norm i0; rw [hα10_norm] at h
          exact (sq_eq_sq₀ (norm_nonneg _) hlam_pos.le).mp (by linarith [hlam_mu_sq])
        let u0 : ℂ := α1 i0 1 / α1 i0 0
        have hα10_ne : α1 i0 0 ≠ 0 := norm_ne_zero_iff.mp (hα10_norm ▸ hmu_pos).ne'
        have hr0_sq : star r0 * r0 = (((mu / lam) ^ 2 : ℝ) : ℂ) := by
          rw [hStarMul]; simp [r0, hi0lam, hi0mu]
        have hu0_sq : star u0 * u0 = (((lam / mu) ^ 2 : ℝ) : ℂ) := by
          rw [hStarMul]; simp [u0, hα10_norm, hα11_norm]
        have hs1_norm : ‖s1‖ = mu / lam := by simp [s1, hβ01, hβ01']
        have hs2_norm : ‖s2‖ = mu / lam := by simp [s2, hβ02, hβ02']
        have hg10_1 : g (1, k1) (0, i0) = r0 * g (0, k1) (0, i0) := by
          rw [hC0, hC0]; dsimp only [r0]; rw [← mul_assoc, div_mul_cancel₀ _ hα0_ne]
        have hg10_2 : g (1, k2) (0, i0) = r0 * g (0, k2) (0, i0) := by
          rw [hC0, hC0]; dsimp only [r0]; rw [← mul_assoc, div_mul_cancel₀ _ hα0_ne]
        have hg01_1 : g (0, k1) (1, i0) = s1 * g (0, k1) (0, i0) := by
          rw [hR0, hR0]; dsimp only [s1]; rw [← mul_assoc, div_mul_cancel₀ _ hβ01_ne]
        have hg01_2 : g (0, k2) (1, i0) = s2 * g (0, k2) (0, i0) := by
          rw [hR0, hR0]; dsimp only [s2]; rw [← mul_assoc, div_mul_cancel₀ _ hβ02_ne]
        have hg11_1 : g (1, k1) (1, i0) = u0 * s1 * g (0, k1) (0, i0) := by
          rw [mul_assoc, ← hg01_1, hC1, hC1]; dsimp only [u0]; rw [← mul_assoc, div_mul_cancel₀ _ hα10_ne]
        have hg11_2 : g (1, k2) (1, i0) = u0 * s2 * g (0, k2) (0, i0) := by
          rw [mul_assoc, ← hg01_2, hC1, hC1]; dsimp only [u0]; rw [← mul_assoc, div_mul_cancel₀ _ hα10_ne]
        have hPop0 := hPopAdjEval k1 k2 i0 hk
        rw [hg10_1, hg10_2, hg01_1, hg01_2, hg11_1, hg11_2] at hPop0
        have hFact :
            ((p : ℂ) * (1 + star s1 * s2) +
              ((1 - p : ℝ) : ℂ) * (star r0 * r0 + (star u0 * u0) * (star s1 * s2))) *
            (star (g (0, k1) (0, i0)) * g (0, k2) (0, i0)) = 0 := by
          rw [← hPop0]
          simp only [star_mul']
          ring
        have hCoeff0 : (p : ℂ) * (1 + star s1 * s2) +
            ((1 - p : ℝ) : ℂ) * ((((mu / lam) ^ 2 : ℝ) : ℂ) +
              (((lam / mu) ^ 2 : ℝ) : ℂ) * (star s1 * s2)) = 0 := by
          rw [← hr0_sq, ← hu0_sq]
          exact (mul_eq_zero.mp hFact).resolve_right (mul_ne_zero (star_ne_zero.mpr h100) h200)
        have hs12_norm : ‖star s1 * s2‖ = (mu / lam) ^ 2 := by
          rw [norm_mul, norm_star, hs1_norm, hs2_norm, sq]
        obtain ⟨hProd0, hs12⟩ := pop_balance_rigidity p lam mu hp0 hp1 hlam_pos hmu_pos hlam_mu_sq
          (star s1 * s2) hs12_norm hCoeff0
        have hs2_eq : s2 = -s1 := by
          have hs1_star : star s1 * s1 = (((mu / lam) ^ 2 : ℝ) : ℂ) := by
            rw [hStarMul, hs1_norm]
          have hss1_ne : star s1 ≠ 0 :=
            star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hs1_norm]; exact div_ne_zero hmu_pos.ne' hlam_pos.ne'))
          apply mul_left_cancel₀ hss1_ne
          rw [hs12, mul_neg, hs1_star]
        exact ⟨hProd0, hs2_eq⟩
      -- Pick a `k0` with `v0 i k0 ≠ 0` (exists since `vecIP (v0 i) (v0 i) = 1`)!
      have hExK0 : ∃ k0 : M, v0 i k0 ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h1 := hv0_on i i
        rw [if_pos rfl] at h1
        have h0 : vecIP (v0 i) (v0 i) = 0 := by
          simp [vecIP, hAll]
        rw [h0] at h1; exact zero_ne_one h1
      obtain ⟨k0, hk0⟩ := hExK0
      -- Split on whether `v0 i` has ANY second nonzero entry `k1 ≠ k0`!
      by_cases hExK1 : ∃ k1 : M, k1 ≠ k0 ∧ v0 i k1 ≠ 0
      · -- **Subcase 2b (`|supp(v0 i)| ≥ 2`):** Exact `2 × 2` pair `IsPairCol p g i`!
        right
        obtain ⟨k1, hk1_ne, hk1⟩ := hExK1
        obtain ⟨hProd0, hs1_eq⟩ := hColLaw i k0 k1 (Ne.symm hk1_ne) rfl hk0 hk1
        -- No third `k2 ∉ {k0, k1}` can have `v0 i k2 ≠ 0`!
        have hSuppI : ∀ k : M, v0 i k ≠ 0 → k = k0 ∨ k = k1 := by
          intro k hvk
          by_contra hnot; push_neg at hnot
          have h1 := (hColLaw i k0 k (Ne.symm hnot.1) rfl hk0 hvk).2
          have h2 := (hColLaw i k1 k (Ne.symm hnot.2) rfl hk1 hvk).2
          rw [hs1_eq, neg_neg] at h2
          have hEq := h1.symm.trans h2
          have hs0_ne : star (β0 k0 1) / star (β0 k0 0) ≠ 0 := by
            have h100 : g (0, k0) (0, i) ≠ 0 := ((hSuppEq i rfl).2.2.1 k0).mpr hk0
            have hβ0 : ‖β0 k0 0‖ = lam := hSV00 k0 i h100
            have hβ1 : ‖β0 k0 1‖ = mu := by
              have h := hβ0_norm k0; rw [hβ0] at h
              exact (sq_eq_sq₀ (norm_nonneg _) hmu_pos.le).mp (by linarith [hlam_mu_sq])
            exact div_ne_zero (star_ne_zero.mpr (norm_ne_zero_iff.mp (hβ1 ▸ hmu_pos).ne'))
              (star_ne_zero.mpr (norm_ne_zero_iff.mp (hβ0 ▸ hlam_pos).ne'))
          apply hs0_ne
          have h2s : (2 : ℂ) * (star (β0 k0 1) / star (β0 k0 0)) = 0 := by linear_combination -hEq
          exact (mul_eq_zero.mp h2s).resolve_left two_ne_zero
        -- Since `‖v0 i k0‖^2 + ‖v0 i k1‖^2 = 1` and `v0 i k1 ≠ 0`, `‖w0 k0 i‖ = ‖v0 i k0‖ < 1`,
        -- so `w0 k0` MUST have a second nonzero entry `j ≠ i`!
        have hExJ : ∃ j : M, j ≠ i ∧ w0 k0 j ≠ 0 := by
          by_contra hAll; push_neg at hAll
          have hw1 : ‖w0 k0 i‖ ^ 2 = 1 := by
            have h := congrArg Complex.re (hw0_on k0 k0)
            rw [if_pos rfl, vecIP_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
            rw [Finset.sum_eq_single i] at h
            · exact h
            · intro j _ hj; simp [hAll j hj]
            · intro h'; exact (h' (Finset.mem_univ i)).elim
          have hv1 : ‖v0 i k0‖ ^ 2 + ‖v0 i k1‖ ^ 2 = 1 := by
            have h := congrArg Complex.re (hv0_on i i)
            rw [if_pos rfl, vecIP_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
            have hS : ∑ k : M, ‖v0 i k‖ ^ 2 = ‖v0 i k0‖ ^ 2 + ‖v0 i k1‖ ^ 2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk1_ne, Finset.mem_univ k1⟩)]
              have hZ : ∑ k ∈ (Finset.univ.erase k0).erase k1, ‖v0 i k‖ ^ 2 = 0 := by
                apply Finset.sum_eq_zero; intro k hk
                have hk0' : k ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                have hk1' : k ≠ k1 := (Finset.mem_erase.mp hk).1
                have hv0 : v0 i k = 0 := by
                  by_contra hne; exact (hSuppI k hne).elim hk0' hk1'
                simp [hv0]
              rw [hZ, add_zero]
            linarith
          rw [(hSuppEq i rfl).1 k0] at hw1
          have hk1_sq : ‖v0 i k1‖ ^ 2 = 0 := by linarith
          exact hk1 (norm_eq_zero.mp (sq_eq_zero_iff.mp hk1_sq))
        obtain ⟨j, hj_ne, hwj⟩ := hExJ
        -- Show `v0 j k0 ≠ 0`, `‖α0 j 0‖ = lam`, `v0 j k1 ≠ 0`, and exact supports!
        have hj_vk0 : v0 j k0 ≠ 0 := by
          have h100 : g (0, k0) (0, i) ≠ 0 := ((hSuppEq i rfl).2.2.1 k0).mpr hk0
          have hβk0 : ‖β0 k0 0‖ = lam := hSV00 k0 i h100
          have hj00 : g (0, k0) (0, j) ≠ 0 := by
            rw [hR0]; exact mul_ne_zero (star_ne_zero.mpr (norm_ne_zero_iff.mp (hβk0 ▸ hlam_pos).ne'))
              (star_ne_zero.mpr hwj)
          rw [hC0] at hj00; exact right_ne_zero_of_mul hj00
        obtain ⟨hj_lam, _, hrj_eq⟩ := hRowLaw i j k0 (Ne.symm hj_ne) rfl hk0 hj_vk0
        -- Orthogonality `vecIP (v0 i) (v0 j) = 0` forces `v0 j k1 ≠ 0`!
        have hj_vk1 : v0 j k1 ≠ 0 := by
          intro hz
          have hOrth := hv0_on i j
          rw [if_neg (Ne.symm hj_ne)] at hOrth
          have hSum : vecIP (v0 i) (v0 j) = star (v0 i k0) * v0 j k0 := by
            dsimp only [vecIP]
            rw [Finset.sum_eq_single k0]
            · intro k _ hk
              by_cases hvk : v0 i k = 0
              · simp [hvk]
              · have hk1' : k = k1 := (hSuppI k hvk).resolve_left hk
                subst hk1'; simp [hz]
            · intro h'; exact (h' (Finset.mem_univ k0)).elim
          rw [hSum] at hOrth
          exact (mul_eq_zero.mp hOrth).elim (star_ne_zero.mpr hk0) hj_vk0
        -- No third column `i' ∉ {i, j}` can have `v0 i' k0 ≠ 0` or `v0 i' k1 ≠ 0`!
        have hRowK0 : ∀ i' : M, v0 i' k0 ≠ 0 → i' = i ∨ i' = j := by
          intro i' hvi'
          by_contra hnot; push_neg at hnot
          have h1 := (hRowLaw i i' k0 (Ne.symm hnot.1) rfl hk0 hvi').2.2
          have h2 := (hRowLaw j i' k0 (Ne.symm hnot.2) hj_lam hj_vk0 hvi').2.2
          rw [hrj_eq, neg_neg] at h2
          have hEq := h1.symm.trans h2
          have hr_ne : α0 i 1 / α0 i 0 ≠ 0 := div_ne_zero hα01_ne hα00_ne
          apply hr_ne
          have h2r : (2 : ℂ) * (α0 i 1 / α0 i 0) = 0 := by linear_combination -hEq
          exact (mul_eq_zero.mp h2r).resolve_left two_ne_zero
        have hRowK1 : ∀ i' : M, v0 i' k1 ≠ 0 → i' = i ∨ i' = j := by
          intro i' hvi'
          by_contra hnot; push_neg at hnot
          have h1 := (hRowLaw i i' k1 (Ne.symm hnot.1) rfl hk1 hvi').2.2
          have h2 := (hRowLaw j i' k1 (Ne.symm hnot.2) hj_lam hj_vk1 hvi').2.2
          rw [hrj_eq, neg_neg] at h2
          have hEq := h1.symm.trans h2
          have hr_ne : α0 i 1 / α0 i 0 ≠ 0 := div_ne_zero hα01_ne hα00_ne
          apply hr_ne
          have h2r : (2 : ℂ) * (α0 i 1 / α0 i 0) = 0 := by linear_combination -hEq
          exact (mul_eq_zero.mp h2r).resolve_left two_ne_zero
        have hSuppJ : ∀ k : M, v0 j k ≠ 0 → k = k0 ∨ k = k1 := by
          intro k hvk
          by_contra hnot; push_neg at hnot
          have h1 := (hColLaw j k0 k (Ne.symm hnot.1) hj_lam hj_vk0 hvk).2
          have h2 := (hColLaw j k1 k (Ne.symm hnot.2) hj_lam hj_vk1 hvk).2
          rw [hs1_eq, neg_neg] at h2
          have hEq := h1.symm.trans h2
          have hs0_ne : star (β0 k0 1) / star (β0 k0 0) ≠ 0 := by
            have h100 : g (0, k0) (0, i) ≠ 0 := ((hSuppEq i rfl).2.2.1 k0).mpr hk0
            have hβ0 : ‖β0 k0 0‖ = lam := hSV00 k0 i h100
            have hβ1 : ‖β0 k0 1‖ = mu := by
              have h := hβ0_norm k0; rw [hβ0] at h
              exact (sq_eq_sq₀ (norm_nonneg _) hmu_pos.le).mp (by linarith [hlam_mu_sq])
            exact div_ne_zero (star_ne_zero.mpr (norm_ne_zero_iff.mp (hβ1 ▸ hmu_pos).ne'))
              (star_ne_zero.mpr (norm_ne_zero_iff.mp (hβ0 ▸ hlam_pos).ne'))
          apply hs0_ne
          have h2s : (2 : ℂ) * (star (β0 k0 1) / star (β0 k0 0)) = 0 := by linear_combination -hEq
          exact (mul_eq_zero.mp h2s).resolve_left two_ne_zero
        -- Now prove `s0 = |r|^2 * t0` from `⟨g(0, i) | g(1, j)⟩ = 0` and `|v0 i k0|^2 = 1/2` from `⟨g(0, i) | g(1, i)⟩ = 0`!
        let r : ℂ := α0 i 1 / α0 i 0
        let s0 : ℂ := star (β0 k0 1) / star (β0 k0 0)
        have hβk0_0 : ‖β0 k0 0‖ = lam := hSV00 k0 i (((hSuppEq i rfl).2.2.1 k0).mpr hk0)
        have hβk0_1 : ‖β0 k0 1‖ = mu := by
          have h := hβ0_norm k0; rw [hβk0_0] at h
          exact (sq_eq_sq₀ (norm_nonneg _) hmu_pos.le).mp (by linarith [hlam_mu_sq])
        have hβk1_0 : ‖β0 k1 0‖ = lam := hSV00 k1 i (((hSuppEq i rfl).2.2.1 k1).mpr hk1)
        have hβk1_1 : ‖β0 k1 1‖ = mu := by
          have h := hβ0_norm k1; rw [hβk1_0] at h
          exact (sq_eq_sq₀ (norm_nonneg _) hmu_pos.le).mp (by linarith [hlam_mu_sq])
        have hβk0_ne : star (β0 k0 0) ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp (hβk0_0 ▸ hlam_pos).ne')
        have hβk1_ne : star (β0 k1 0) ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp (hβk1_0 ▸ hlam_pos).ne')
        have hαj0_ne : α0 j 0 ≠ 0 := norm_ne_zero_iff.mp (hj_lam ▸ hlam_pos).ne'
        have hr_norm : ‖r‖ = mu / lam := by simp [r, lam, mu]
        have hs0_norm : ‖s0‖ = mu / lam := by simp [s0, hβk0_0, hβk0_1]
        have hs0_ne : s0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hs0_norm]; exact div_ne_zero hmu_pos.ne' hlam_pos.ne')
        have h10_i : ∀ k, g (1, k) (0, i) = r * g (0, k) (0, i) := fun k => by
          rw [hC0, hC0]; dsimp only [r]; rw [← mul_assoc, div_mul_cancel₀ _ hα00_ne]
        have h10_j : ∀ k, g (1, k) (0, j) = -r * g (0, k) (0, j) := fun k => by
          rw [hC0, hC0]; dsimp only [r]; rw [← hrj_eq, ← mul_assoc, div_mul_cancel₀ _ hαj0_ne]
        have h01_k0_i : g (0, k0) (1, i) = s0 * g (0, k0) (0, i) := by
          rw [hR0, hR0]; dsimp only [s0]; rw [← mul_assoc, div_mul_cancel₀ _ hβk0_ne]
        have h01_k1_i : g (0, k1) (1, i) = -s0 * g (0, k1) (0, i) := by
          rw [hR0, hR0]; dsimp only [s0]; rw [← hs1_eq, ← mul_assoc, div_mul_cancel₀ _ hβk1_ne]
        have h01_k0_j : g (0, k0) (1, j) = s0 * g (0, k0) (0, j) := by
          rw [hR0, hR0]; dsimp only [s0]; rw [← mul_assoc, div_mul_cancel₀ _ hβk0_ne]
        have h01_k1_j : g (0, k1) (1, j) = -s0 * g (0, k1) (0, j) := by
          rw [hR0, hR0]; dsimp only [s0]; rw [← hs1_eq, ← mul_assoc, div_mul_cancel₀ _ hβk1_ne]
        -- Also express `g (1, k) (1, i) = ui * g (0, k) (1, i)` and `g (1, k) (1, j) = uj * g (0, k) (1, j)`!
        have hα1_i0_ne : α1 i 0 ≠ 0 := by
          intro hz
          have h0 : g (0, k0) (1, i) = 0 := by rw [hC1, hz, zero_mul]
          exact ((hSuppEq i rfl).2.2.2.2.1 k0).mpr hk0 h0
        have hα1_j0_ne : α1 j 0 ≠ 0 := by
          intro hz
          have h0 : g (0, k0) (1, j) = 0 := by rw [hC1, hz, zero_mul]
          exact ((hSuppEq j hj_lam).2.2.2.2.1 k0).mpr hj_vk0 h0
        let ui : ℂ := α1 i 1 / α1 i 0
        let uj : ℂ := α1 j 1 / α1 j 0
        have h11_i : ∀ k, g (1, k) (1, i) = ui * g (0, k) (1, i) := fun k => by
          rw [hC1, hC1]; dsimp only [ui]; rw [← mul_assoc, div_mul_cancel₀ _ hα1_i0_ne]
        have h11_j : ∀ k, g (1, k) (1, j) = uj * g (0, k) (1, j) := fun k => by
          rw [hC1, hC1]; dsimp only [uj]; rw [← mul_assoc, div_mul_cancel₀ _ hα1_j0_ne]
        -- Compute `⟨g(0, i) | g(1, j)⟩ = 0` and `⟨g(0, j) | g(1, i)⟩ = 0`!
        have hOrth_ij_00 : star (g (0, k0) (0, i)) * g (0, k0) (0, j) +
            star (g (0, k1) (0, i)) * g (0, k1) (0, j) = 0 := by
          have h := hv0_on i j
          rw [if_neg (Ne.symm hj_ne)] at h
          have hSum : vecIP (v0 i) (v0 j) = star (v0 i k0) * v0 j k0 + star (v0 i k1) * v0 j k1 := by
            dsimp only [vecIP]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk1_ne, Finset.mem_univ k1⟩)]
            have hZ : ∑ k ∈ (Finset.univ.erase k0).erase k1, star (v0 i k) * v0 j k = 0 := by
              apply Finset.sum_eq_zero; intro k hk
              have hvk : v0 i k = 0 := by
                by_contra hne
                exact (hSuppI k hne).elim (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                  (Finset.mem_erase.mp hk).1
              simp [hvk]
            rw [hZ, add_zero]
          rw [hSum] at h
          simp only [hC0, star_mul']
          calc star (α0 i 0) * star (v0 i k0) * (α0 j 0 * v0 j k0) +
                star (α0 i 0) * star (v0 i k1) * (α0 j 0 * v0 j k1)
              = star (α0 i 0) * α0 j 0 * (star (v0 i k0) * v0 j k0 + star (v0 i k1) * v0 j k1) := by ring
            _ = 0 := by rw [h, mul_zero]
        have hProd_k0_ne : star (g (0, k0) (0, i)) * g (0, k0) (0, j) ≠ 0 :=
          mul_ne_zero (star_ne_zero.mpr (((hSuppEq i rfl).2.2.1 k0).mpr hk0))
            (((hSuppEq j hj_lam).2.2.1 k0).mpr hj_vk0)
        have huj_eq : uj = -(((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) := by
          have hG01 := congrFun (congrFun hg1 (0, i)) (1, j)
          have hne01 : ((0 : Qubit), i) ≠ (1, j) := by intro h; exact zero_ne_one (congrArg Prod.fst h)
          rw [Matrix.one_apply_ne hne01, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at hG01
          have hS : ∀ c : Qubit, ∑ m : M, gᴴ (0, i) (c, m) * g (c, m) (1, j) =
              star (g (c, k0) (0, i)) * g (c, k0) (1, j) + star (g (c, k1) (0, i)) * g (c, k1) (1, j) := by
            intro c
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk1_ne, Finset.mem_univ k1⟩)]
            have hZ : ∑ m ∈ (Finset.univ.erase k0).erase k1, gᴴ (0, i) (c, m) * g (c, m) (1, j) = 0 := by
              apply Finset.sum_eq_zero; intro m hm
              have hvm : v0 i m = 0 := by
                by_contra hne
                exact (hSuppI m hne).elim (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
                  (Finset.mem_erase.mp hm).1
              simp [Matrix.conjTranspose_apply, hC0, hvm]
            rw [hZ, add_zero]; rfl
          rw [hS 0, hS 1, h10_i k0, h10_i k1, h11_j k0, h11_j k1, h01_k0_j, h01_k1_j] at hG01
          have hElim : star (g (0, k1) (0, i)) * g (0, k1) (0, j) =
              -(star (g (0, k0) (0, i)) * g (0, k0) (0, j)) :=
            eq_neg_of_add_eq_zero_right hOrth_ij_00
          have hEq0 : (2 : ℂ) * s0 * (1 + star r * uj) *
              (star (g (0, k0) (0, i)) * g (0, k0) (0, j)) = 0 := by
            rw [← hG01]
            simp only [star_mul']
            linear_combination s0 * (1 + star r * uj) * hOrth_ij_00
          have h1ruj : 1 + star r * uj = 0 := by
            have h1 := (mul_eq_zero.mp hEq0).resolve_right hProd_k0_ne
            have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hs0_ne)
            exact h2
          have hsr_r : r * star r = (((mu / lam) ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, hStarMul, hr_norm]
          have hmul : r + (((mu / lam) ^ 2 : ℝ) : ℂ) * uj = 0 := by
            have h0 : r * (1 + star r * uj) = 0 := by rw [h1ruj, mul_zero]
            rw [mul_add, mul_one, ← mul_assoc, hsr_r] at h0; exact h0
          have h1 : (lam / mu) ^ 2 * (mu / lam) ^ 2 = 1 := by field_simp [hlam_pos.ne', hmu_pos.ne']
          have hmul2 : (((lam / mu) ^ 2 : ℝ) : ℂ) * r + uj = 0 := by
            have h0 : (((lam / mu) ^ 2 : ℝ) : ℂ) * (r + (((mu / lam) ^ 2 : ℝ) : ℂ) * uj) = 0 := by
              rw [hmul, mul_zero]
            rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, h1, Complex.ofReal_one, one_mul] at h0
            exact h0
          have hEq : uj = -((((lam / mu) ^ 2 : ℝ) : ℂ) * r) := eq_neg_of_add_eq_zero_right hmul2
          rw [hEq, div_pow]
        have hui_eq : ui = (((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) := by
          have hG01 := congrFun (congrFun hg1 (0, j)) (1, i)
          have hne01 : ((0 : Qubit), j) ≠ (1, i) := by intro h; exact zero_ne_one (congrArg Prod.fst h)
          rw [Matrix.one_apply_ne hne01, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at hG01
          have hS : ∀ c : Qubit, ∑ m : M, gᴴ (0, j) (c, m) * g (c, m) (1, i) =
              star (g (c, k0) (0, j)) * g (c, k0) (1, i) + star (g (c, k1) (0, j)) * g (c, k1) (1, i) := by
            intro c
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk1_ne, Finset.mem_univ k1⟩)]
            have hZ : ∑ m ∈ (Finset.univ.erase k0).erase k1, gᴴ (0, j) (c, m) * g (c, m) (1, i) = 0 := by
              apply Finset.sum_eq_zero; intro m hm
              have hvm : v0 j m = 0 := by
                by_contra hne
                exact (hSuppJ m hne).elim (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
                  (Finset.mem_erase.mp hm).1
              simp [Matrix.conjTranspose_apply, hC0, hvm]
            rw [hZ, add_zero]; rfl
          have hOrth_ji : star (g (0, k0) (0, j)) * g (0, k0) (0, i) +
              star (g (0, k1) (0, j)) * g (0, k1) (0, i) = 0 := by
            have h := congrArg star hOrth_ij_00
            simpa [star_add, star_mul', star_star, mul_comm] using h
          have hProd_ji_ne : star (g (0, k0) (0, j)) * g (0, k0) (0, i) ≠ 0 :=
            mul_ne_zero (star_ne_zero.mpr (((hSuppEq j hj_lam).2.2.1 k0).mpr hj_vk0))
              (((hSuppEq i rfl).2.2.1 k0).mpr hk0)
          rw [hS 0, hS 1, h10_j k0, h10_j k1, h11_i k0, h11_i k1, h01_k0_i, h01_k1_i] at hG01
          have hEq0 : (2 : ℂ) * s0 * (1 - star r * ui) *
              (star (g (0, k0) (0, j)) * g (0, k0) (0, i)) = 0 := by
            rw [← hG01]
            simp only [star_mul', star_neg]
            linear_combination s0 * (1 - star r * ui) * hOrth_ji
          have h1rui : 1 - star r * ui = 0 := by
            have h1 := (mul_eq_zero.mp hEq0).resolve_right hProd_ji_ne
            exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hs0_ne)
          have hsr_r : r * star r = (((mu / lam) ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, hStarMul, hr_norm]
          have hmul : r - (((mu / lam) ^ 2 : ℝ) : ℂ) * ui = 0 := by
            have h0 : r * (1 - star r * ui) = 0 := by rw [h1rui, mul_zero]
            rw [mul_sub, mul_one, ← mul_assoc, hsr_r] at h0; exact h0
          have h1 : (lam / mu) ^ 2 * (mu / lam) ^ 2 = 1 := by field_simp [hlam_pos.ne', hmu_pos.ne']
          have hmul2 : (((lam / mu) ^ 2 : ℝ) : ℂ) * r - ui = 0 := by
            have h0 : (((lam / mu) ^ 2 : ℝ) : ℂ) * (r - (((mu / lam) ^ 2 : ℝ) : ℂ) * ui) = 0 := by
              rw [hmul, mul_zero]
            rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, h1, Complex.ofReal_one, one_mul] at h0
            exact h0
          have hEq : ui = (((lam / mu) ^ 2 : ℝ) : ℂ) * r := (sub_eq_zero.mp hmul2).symm
          rw [hEq, div_pow]
        -- Now `⟨g(0, i) | g(1, i)⟩ = 0` immediately forces `‖g (0, k0) (0, i)‖^2 = ‖g (0, k1) (0, i)‖^2 = lam^2 / 2`!
        have hNormI : ‖g (0, k0) (0, i)‖ ^ 2 = lam ^ 2 / 2 ∧ ‖g (0, k1) (0, i)‖ ^ 2 = lam ^ 2 / 2 := by
          have hG01 := congrFun (congrFun hg1 (0, i)) (1, i)
          have hne01 : ((0 : Qubit), i) ≠ (1, i) := by intro h; exact zero_ne_one (congrArg Prod.fst h)
          rw [Matrix.one_apply_ne hne01, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at hG01
          have hS : ∀ c : Qubit, ∑ m : M, gᴴ (0, i) (c, m) * g (c, m) (1, i) =
              star (g (c, k0) (0, i)) * g (c, k0) (1, i) + star (g (c, k1) (0, i)) * g (c, k1) (1, i) := by
            intro c
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk1_ne, Finset.mem_univ k1⟩)]
            have hZ : ∑ m ∈ (Finset.univ.erase k0).erase k1, gᴴ (0, i) (c, m) * g (c, m) (1, i) = 0 := by
              apply Finset.sum_eq_zero; intro m hm
              have hvm : v0 i m = 0 := by
                by_contra hne
                exact (hSuppI m hne).elim (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
                  (Finset.mem_erase.mp hm).1
              simp [Matrix.conjTranspose_apply, hC0, hvm]
            rw [hZ, add_zero]; rfl
          rw [hS 0, hS 1, h10_i k0, h10_i k1, h11_i k0, h11_i k1, h01_k0_i, h01_k1_i, hui_eq] at hG01
          have hsr_r : star r * r = (((mu / lam) ^ 2 : ℝ) : ℂ) := by rw [hStarMul, hr_norm]
          have hru : star r * ((((lam ^ 2 / mu ^ 2 : ℝ) : ℂ)) * r) = 1 := by
            rw [← mul_assoc, mul_comm (star r), mul_assoc, hsr_r, ← Complex.ofReal_mul]
            have h1 : lam ^ 2 / mu ^ 2 * (mu / lam) ^ 2 = 1 := by field_simp [hlam_pos.ne', hmu_pos.ne']
            rw [h1]; simp
          have hDiff0 : (2 : ℂ) * s0 * (((‖g (0, k0) (0, i)‖ ^ 2 : ℝ) : ℂ) - ((‖g (0, k1) (0, i)‖ ^ 2 : ℝ) : ℂ)) = 0 := by
            rw [← hG01, ← hStarMul (g (0, k0) (0, i)), ← hStarMul (g (0, k1) (0, i))]
            simp only [star_mul']
            linear_combination
              -s0 * (star (g (0, k0) (0, i)) * g (0, k0) (0, i) - star (g (0, k1) (0, i)) * g (0, k1) (0, i)) * hru
          have hEqC : ((‖g (0, k0) (0, i)‖ ^ 2 : ℝ) : ℂ) = ((‖g (0, k1) (0, i)‖ ^ 2 : ℝ) : ℂ) :=
            sub_eq_zero.mp ((mul_eq_zero.mp hDiff0).resolve_left (mul_ne_zero two_ne_zero hs0_ne))
          have hEqR : ‖g (0, k0) (0, i)‖ ^ 2 = ‖g (0, k1) (0, i)‖ ^ 2 := Complex.ofReal_injective hEqC
          have hSum : ‖g (0, k0) (0, i)‖ ^ 2 + ‖g (0, k1) (0, i)‖ ^ 2 = lam ^ 2 := by
            have hv1 : ‖v0 i k0‖ ^ 2 + ‖v0 i k1‖ ^ 2 = 1 := by
              have h := congrArg Complex.re (hv0_on i i)
              rw [if_pos rfl, vecIP_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk1_ne, Finset.mem_univ k1⟩)] at h
              have hZ : ∑ m ∈ (Finset.univ.erase k0).erase k1, ‖v0 i m‖ ^ 2 = 0 := by
                apply Finset.sum_eq_zero; intro m hm
                have hvm : v0 i m = 0 := by
                  by_contra hne
                  exact (hSuppI m hne).elim (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
                    (Finset.mem_erase.mp hm).1
                simp [hvm]
              rw [hZ, add_zero] at h; exact h
            rw [hC0, hC0, norm_mul, norm_mul, mul_pow, mul_pow]
            change lam ^ 2 * ‖v0 i k0‖ ^ 2 + lam ^ 2 * ‖v0 i k1‖ ^ 2 = lam ^ 2
            rw [← mul_add, hv1, mul_one]
          exact ⟨by linarith, by linarith⟩
        have hNormJ : ‖g (0, k0) (0, j)‖ ^ 2 = lam ^ 2 / 2 ∧ ‖g (0, k1) (0, j)‖ ^ 2 = lam ^ 2 / 2 := by
          have hSumK0 : ‖g (0, k0) (0, i)‖ ^ 2 + ‖g (0, k0) (0, j)‖ ^ 2 = lam ^ 2 := by
            have hw1 : ‖w0 k0 i‖ ^ 2 + ‖w0 k0 j‖ ^ 2 = 1 := by
              have h := congrArg Complex.re (hw0_on k0 k0)
              rw [if_pos rfl, vecIP_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)] at h
              have hZ : ∑ m ∈ (Finset.univ.erase i).erase j, ‖w0 k0 m‖ ^ 2 = 0 := by
                apply Finset.sum_eq_zero; intro m hm
                have hwm : w0 k0 m = 0 := by
                  by_contra hne
                  have hgm : g (0, k0) (0, m) ≠ 0 := by
                    rw [hR0]; exact mul_ne_zero hβk0_ne (star_ne_zero.mpr hne)
                  have hvm : v0 m k0 ≠ 0 := by rw [hC0] at hgm; exact right_ne_zero_of_mul hgm
                  exact (hRowK0 m hvm).elim (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
                    (Finset.mem_erase.mp hm).1
                simp [hwm]
              rw [hZ, add_zero] at h; exact h
            simp only [hR0, norm_mul, norm_star, mul_pow, hβk0_0]
            rw [← mul_add, hw1, mul_one]
          have hSumJ : ‖g (0, k0) (0, j)‖ ^ 2 + ‖g (0, k1) (0, j)‖ ^ 2 = lam ^ 2 := by
            have hv1 : ‖v0 j k0‖ ^ 2 + ‖v0 j k1‖ ^ 2 = 1 := by
              have h := congrArg Complex.re (hv0_on j j)
              rw [if_pos rfl, vecIP_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk1_ne, Finset.mem_univ k1⟩)] at h
              have hZ : ∑ m ∈ (Finset.univ.erase k0).erase k1, ‖v0 j m‖ ^ 2 = 0 := by
                apply Finset.sum_eq_zero; intro m hm
                have hvm : v0 j m = 0 := by
                  by_contra hne
                  exact (hSuppJ m hne).elim (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
                    (Finset.mem_erase.mp hm).1
                simp [hvm]
              rw [hZ, add_zero] at h; exact h
            rw [hC0, hC0, norm_mul, norm_mul, mul_pow, mul_pow, hj_lam, ← mul_add, hv1, mul_one]
          exact ⟨by linarith [hNormI.1], by linarith [hNormI.1]⟩
        -- Row support helper for `k0` and `k1`:
        have hRowSuppK0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = i ∨ i' = j := by
          intro a c i' hne
          have hβ10 : ‖β1 k0 0‖ = mu := hSV10 k0 i (((hSuppEq i rfl).2.2.2.1 k0).mpr hk0)
          -- `w0 k0` and `w1 k0` are both supported on `{i, j}` because `‖w0 k0 i‖^2 + ‖w0 k0 j‖^2 = 1`
          -- and `‖w1 k0 i‖^2 + ‖w1 k0 j‖^2 = 1`!
          have hw0_supp : ∀ m, w0 k0 m ≠ 0 → m = i ∨ m = j := by
            intro m hwm
            have hgm : g (0, k0) (0, m) ≠ 0 := by rw [hR0]; exact mul_ne_zero hβk0_ne (star_ne_zero.mpr hwm)
            rw [hC0] at hgm; exact hRowK0 m (right_ne_zero_of_mul hgm)
          have hw1_supp : ∀ m, w1 k0 m ≠ 0 → m = i ∨ m = j := by
            intro m hwm
            have h1k0_i : ‖w1 k0 i‖ ^ 2 = 1 / 2 := by
              rw [(hSuppEq i rfl).2.1 k0]
              have h := hNormI.1; rw [hC0, norm_mul, mul_pow] at h
              change lam ^ 2 * ‖v0 i k0‖ ^ 2 = lam ^ 2 / 2 at h
              have h2 : lam ^ 2 * (‖v0 i k0‖ ^ 2 - 1 / 2) = 0 := by linarith
              linarith [(mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hlam_pos.ne')]
            have h1k0_j : ‖w1 k0 j‖ ^ 2 = 1 / 2 := by
              rw [(hSuppEq j hj_lam).2.1 k0]
              have h := hNormJ.1; rw [hC0, norm_mul, mul_pow, hj_lam] at h
              have h2 : lam ^ 2 * (‖v0 j k0‖ ^ 2 - 1 / 2) = 0 := by linarith
              linarith [(mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hlam_pos.ne')]
            by_contra hnot; push_neg at hnot
            have hSum1 : ∑ x : M, ‖w1 k0 x‖ ^ 2 = 1 := by
              have h := congrArg Complex.re (hw1_on k0 k0)
              rw [if_pos rfl, vecIP_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
              exact h
            have hGe : ‖w1 k0 i‖ ^ 2 + ‖w1 k0 j‖ ^ 2 + ‖w1 k0 m‖ ^ 2 ≤ ∑ x : M, ‖w1 k0 x‖ ^ 2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ m⟩⟩)]
              have hnn : 0 ≤ ∑ x ∈ ((Finset.univ.erase i).erase j).erase m, ‖w1 k0 x‖ ^ 2 :=
                Finset.sum_nonneg fun _ _ => sq_nonneg _
              linarith
            have hpos : 0 < ‖w1 k0 m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwm)
            linarith
          fin_cases c
          · change g (0, k0) (a, i') ≠ 0 at hne
            rw [hR0] at hne; exact hw0_supp i' (star_ne_zero.mp (right_ne_zero_of_mul hne))
          · change g (1, k0) (a, i') ≠ 0 at hne
            rw [hR1] at hne; exact hw1_supp i' (star_ne_zero.mp (right_ne_zero_of_mul hne))
        have hRowSuppK1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = i ∨ i' = j := by
          intro a c i' hne
          have hw0_supp : ∀ m, w0 k1 m ≠ 0 → m = i ∨ m = j := by
            intro m hwm
            have hgm : g (0, k1) (0, m) ≠ 0 := by rw [hR0]; exact mul_ne_zero hβk1_ne (star_ne_zero.mpr hwm)
            rw [hC0] at hgm; exact hRowK1 m (right_ne_zero_of_mul hgm)
          have hw1_supp : ∀ m, w1 k1 m ≠ 0 → m = i ∨ m = j := by
            intro m hwm
            have h1k1_i : ‖w1 k1 i‖ ^ 2 = 1 / 2 := by
              rw [(hSuppEq i rfl).2.1 k1]
              have h := hNormI.2; rw [hC0, norm_mul, mul_pow] at h
              change lam ^ 2 * ‖v0 i k1‖ ^ 2 = lam ^ 2 / 2 at h
              have h2 : lam ^ 2 * (‖v0 i k1‖ ^ 2 - 1 / 2) = 0 := by linarith
              linarith [(mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hlam_pos.ne')]
            have h1k1_j : ‖w1 k1 j‖ ^ 2 = 1 / 2 := by
              rw [(hSuppEq j hj_lam).2.1 k1]
              have h := hNormJ.2; rw [hC0, norm_mul, mul_pow, hj_lam] at h
              have h2 : lam ^ 2 * (‖v0 j k1‖ ^ 2 - 1 / 2) = 0 := by linarith
              linarith [(mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hlam_pos.ne')]
            by_contra hnot; push_neg at hnot
            have hSum1 : ∑ x : M, ‖w1 k1 x‖ ^ 2 = 1 := by
              have h := congrArg Complex.re (hw1_on k1 k1)
              rw [if_pos rfl, vecIP_self_eq_sum_norm_sq, Complex.ofReal_re, Complex.one_re] at h
              exact h
            have hGe : ‖w1 k1 i‖ ^ 2 + ‖w1 k1 j‖ ^ 2 + ‖w1 k1 m‖ ^ 2 ≤ ∑ x : M, ‖w1 k1 x‖ ^ 2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ m⟩⟩)]
              have hnn : 0 ≤ ∑ x ∈ ((Finset.univ.erase i).erase j).erase m, ‖w1 k1 x‖ ^ 2 :=
                Finset.sum_nonneg fun _ _ => sq_nonneg _
              linarith
            have hpos : 0 < ‖w1 k1 m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwm)
            linarith
          fin_cases c
          · change g (0, k1) (a, i') ≠ 0 at hne
            rw [hR0] at hne; exact hw0_supp i' (star_ne_zero.mp (right_ne_zero_of_mul hne))
          · change g (1, k1) (a, i') ≠ 0 at hne
            rw [hR1] at hne; exact hw1_supp i' (star_ne_zero.mp (right_ne_zero_of_mul hne))
        refine ⟨j, k0, k1, lam, mu, r, hj_ne, Ne.symm hk1_ne, hlam_pos, hlam_lt1, hmu_pos,
          hlam_mu_sq, hProd0, hr_norm, ?_, ?_, hRowSuppK0, hRowSuppK1,
          hNormI.1, hNormI.2, hNormJ.1, hNormJ.2,
          h10_i, h10_j, ⟨s0, hs0_norm, h01_k0_i, h01_k1_i, h01_k0_j, h01_k1_j⟩,
          fun k => by rw [h11_i k, hui_eq], fun k => by rw [h11_j k, huj_eq]⟩
        · intro a c m hne
          fin_cases a <;> fin_cases c
          · exact hSuppI m (((hSuppEq i rfl).2.2.1 m).mp hne)
          · exact hSuppI m (((hSuppEq i rfl).2.2.2.1 m).mp hne)
          · exact hSuppI m (((hSuppEq i rfl).2.2.2.2.1 m).mp hne)
          · exact hSuppI m (((hSuppEq i rfl).2.2.2.2.2 m).mp hne)
        · intro a c m hne
          fin_cases a <;> fin_cases c
          · exact hSuppJ m (((hSuppEq j hj_lam).2.2.1 m).mp hne)
          · exact hSuppJ m (((hSuppEq j hj_lam).2.2.2.1 m).mp hne)
          · exact hSuppJ m (((hSuppEq j hj_lam).2.2.2.2.1 m).mp hne)
          · exact hSuppJ m (((hSuppEq j hj_lam).2.2.2.2.2 m).mp hne)
      · -- **Subcase 2a (`|supp(v0 i)| = 1`, only `k0`):** `IsMonomialCol g i`!
        left
        push_neg at hExK1
        let W : CMatrix Qubit Qubit := fun c a => g (c, k0) (a, i)
        have hColZero : ∀ a c m, m ≠ k0 → g (c, m) (a, i) = 0 := by
          intro a c m hm
          have hvm : v0 i m = 0 := hExK1 m hm
          fin_cases a <;> fin_cases c
          · exact not_not.mp (mt ((hSuppEq i rfl).2.2.1 m).mp (not_not.mpr hvm))
          · exact not_not.mp (mt ((hSuppEq i rfl).2.2.2.1 m).mp (not_not.mpr hvm))
          · exact not_not.mp (mt ((hSuppEq i rfl).2.2.2.2.1 m).mp (not_not.mpr hvm))
          · exact not_not.mp (mt ((hSuppEq i rfl).2.2.2.2.2 m).mp (not_not.mpr hvm))
        have hW1 : Wᴴ * W = 1 := by
          ext a1 a2
          have h1 := congrFun (congrFun hg1 (a1, i)) (a2, i)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
            Fintype.sum_prod_type] at h1 ⊢
          have hEq : (∑ c : Qubit, ∑ m : M, star (g (c, m) (a1, i)) * g (c, m) (a2, i)) =
              ∑ c : Qubit, star (W c a1) * W c a2 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single k0]
            · intro m _ hm; rw [hColZero a1 c m hm]; simp
            · intro h'; exact (h' (Finset.mem_univ k0)).elim
          rw [← hEq, h1]
          by_cases ha : a1 = a2
          · subst ha; simp
          · simp [ha]
        refine ⟨k0, W, hW1, mul_eq_one_comm.mp hW1, ?_⟩
        intro a c m
        by_cases hm : m = k0
        · subst hm; simp [W]
        · simp [hm, hColZero a c m hm]

/-! #### Section 3B: Type-(I, I) Arbitrary-Depth PPT Closure -/

/-- Undirected support-graph reachability from `m0` using letters occurring in `word`. -/
inductive ReachWord {B : Type} [Fintype B] [DecidableEq B]
    (word : List (LocalLetter B)) (m0 : Qubit × B) : Qubit × B → Prop where
  | base : ReachWord word m0 m0
  | stepA {m m' : Qubit × B} {g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))} :
      ReachWord word m0 m → LocalLetter.siteA g ∈ word →
      (∃ a c : Qubit, g (c, m') (a, m) ≠ 0 ∨ g (a, m) (c, m') ≠ 0) →
      ReachWord word m0 m'
  | stepB {m m' : Qubit × B} {h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))} :
      ReachWord word m0 m → LocalLetter.siteB h ∈ word →
      (∃ b c : Qubit, h (c, m') (b, m) ≠ 0 ∨ h (b, m) (c, m') ≠ 0) →
      ReachWord word m0 m'

theorem reachWord_trans {B : Type} [Fintype B] [DecidableEq B]
    {word : List (LocalLetter B)} {m0 m1 m2 : Qubit × B}
    (h1 : ReachWord word m0 m1) (h2 : ReachWord word m1 m2) :
    ReachWord word m0 m2 := by
  induction h2 with
  | base => exact h1
  | stepA _ hg hnz ih => exact ReachWord.stepA ih hg hnz
  | stepB _ hh hnz ih => exact ReachWord.stepB ih hh hnz

theorem reachWord_symm {B : Type} [Fintype B] [DecidableEq B]
    {word : List (LocalLetter B)} {m0 m1 : Qubit × B}
    (h : ReachWord word m0 m1) : ReachWord word m1 m0 := by
  induction h with
  | base => exact ReachWord.base
  | @stepA m m' g _ hg hnz ih =>
    have hStep : ReachWord word m' m :=
      ReachWord.stepA ReachWord.base hg (by
        rcases hnz with ⟨a, c, h1 | h2⟩
        · exact ⟨c, a, Or.inr h1⟩
        · exact ⟨c, a, Or.inl h2⟩)
    exact reachWord_trans hStep ih
  | @stepB m m' h _ hh hnz ih =>
    have hStep : ReachWord word m' m :=
      ReachWord.stepB ReachWord.base hh (by
        rcases hnz with ⟨b, c, h1 | h2⟩
        · exact ⟨c, b, Or.inr h1⟩
        · exact ⟨c, b, Or.inl h2⟩)
    exact reachWord_trans hStep ih

/-- Any `IsDiagonalB1` `QuantumContext` in Type-I canonical form on `A` gives the complete
three-way column classification `IsTypeZCol g i ∨ IsMonomialCol g i ∨ IsPairCol p g i` for EVERY
one-site `A`-unitary `g` with `localLiftA g ∈ ctx.G`. -/
theorem r2_typeI_gate_of_mem_G {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hSliceA : sliceSubspaceA ctx.ω.matrix =
      Submodule.span ℂ ({matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1} : Set (CMatrix Qubit Qubit)))
    (hωZ : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    let p : ℝ := (reducedA ctx.ω.matrix 0 0).re
    0 < p ∧ p < 1 ∧
    (∀ i : Qubit × B, IsTypeZCol g i ∨ IsMonomialCol g i ∨ IsPairCol p g i) := by
  have hUnit := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have hAdjMem : localLiftA gᴴ ∈ ctx.G := by
    rw [HeadlineShadowGQuantumB1.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hB1g := oneSiteA_b1_of_slice ctx hB1 g hg
  have hB1gAdj := oneSiteA_b1_of_slice ctx hB1 gᴴ hAdjMem
  -- `reducedA ctx.ω.matrix` is diagonal `diag(p, 1 - p)` with `0 < p < 1`!
  have hRedDiag : ∀ a1 a2 : Qubit, a1 ≠ a2 → reducedA ctx.ω.matrix a1 a2 = 0 := by
    intro a1 a2 ha
    simp only [reducedA]
    exact Finset.sum_eq_zero fun b _ => hωZ a1 a2 b b ha
  have hRedHerm : (reducedA ctx.ω.matrix).IsHermitian := (reducedA_posSemidef ctx.ω).1
  have hRedTr : reducedA ctx.ω.matrix 0 0 + reducedA ctx.ω.matrix 1 1 = 1 := by
    have htr := ctx.ω.trace_one
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two] at htr
    simpa [reducedA, Fin.sum_univ_two] using htr
  have hIm0 : (reducedA ctx.ω.matrix 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hRedHerm.eq 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have hIm1 : (reducedA ctx.ω.matrix 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hRedHerm.eq 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  let p : ℝ := (reducedA ctx.ω.matrix 0 0).re
  have h00_eq : reducedA ctx.ω.matrix 0 0 = (p : ℂ) := Complex.ext rfl (by simp [hIm0])
  have h11_re : (reducedA ctx.ω.matrix 1 1).re = 1 - p := by
    have h := congrArg Complex.re hRedTr
    simp only [Complex.add_re, Complex.one_re] at h; linarith
  have h11_eq : reducedA ctx.ω.matrix 1 1 = ((1 - p : ℝ) : ℂ) :=
    Complex.ext h11_re (by simp [hIm1])
  have hRedEq : reducedA ctx.ω.matrix = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] := by
    ext a b
    fin_cases a <;> fin_cases b
    · simp [h00_eq]
    · simp [hRedDiag 0 1 (by decide)]
    · simp [hRedDiag 1 0 (by decide)]
    · simp [h11_eq]
  have hRank2 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 2 := by
    rw [hSliceA]
    have hLI : LinearIndependent ℂ (![matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1] :
        Fin 2 → CMatrix Qubit Qubit) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := congrFun (congrFun hc 0) 0
      have h1 := congrFun (congrFun hc 1) 1
      simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, matUnit, smul_eq_mul] at h0 h1
      intro k; fin_cases k
      · simpa using h0
      · simpa using h1
    have hEqSpan : Submodule.span ℂ ({matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1} :
        Set (CMatrix Qubit Qubit)) =
        Submodule.span ℂ (Set.range (![matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1] :
          Fin 2 → CMatrix Qubit Qubit)) := by
      congr 1; ext x; simp [or_comm]
    rw [hEqSpan, finrank_span_eq_card hLI, Fintype.card_fin]
  have hPosDiag := reducedA_pos_diag_of_finrank_gt_one ctx.ω (by omega)
  have hp0 : 0 < p := hPosDiag 0
  have hp1 : p < 1 := by have h := hPosDiag 1; linarith [h11_re]
  have hMemE : ∀ a : Qubit, matUnit a a ∈ sliceSubspaceA ctx.ω.matrix := by
    intro a; rw [hSliceA]
    fin_cases a
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine ⟨hp0, hp1, ?_⟩
  exact r2_typeI_gate_classification p hp0 hp1 g hUnit.2 hUnit.1
    (fun a i j hij => hB1g.1 _ (hMemE a) i j hij)
    (fun a i j hij => by
      simpa [Matrix.conjTranspose_conjTranspose] using hB1gAdj.1 _ (hMemE a) i j hij)
    (fun i j k hij => by rw [← hRedEq]; exact hB1g.2 i j k hij)
    (fun i j k hij => by
      rw [← hRedEq]
      simpa [Matrix.conjTranspose_conjTranspose] using hB1gAdj.2 i j k hij)

/-- Every `IsPairCol p g i` column is strictly non-monomial (`¬ IsMonomialCol g i`) and
strictly non-`TypeZ` (`¬ IsTypeZCol g i`). -/
theorem isPairCol_not_monomial_not_typeZ {M : Type*} [DecidableEq M] {p : ℝ}
    {g : CMatrix (Qubit × M) (Qubit × M)} {i : M} (hp : IsPairCol p g i) :
    ¬ IsMonomialCol g i ∧ ¬ IsTypeZCol g i := by
  rcases hp with ⟨j, k0, k1, lam, mu, r, _, hk01, hlam0, _, hmu0, _, _, hr_norm,
    _, _, _, _, hk0_sq, hk1_sq, _, _, h10_i, _, _, _, _⟩
  have hg00_k0 : g (0, k0) (0, i) ≠ 0 := by
    intro hz; rw [hz, norm_zero, zero_pow two_ne_zero] at hk0_sq
    linarith [sq_pos_of_pos hlam0]
  have hg00_k1 : g (0, k1) (0, i) ≠ 0 := by
    intro hz; rw [hz, norm_zero, zero_pow two_ne_zero] at hk1_sq
    linarith [sq_pos_of_pos hlam0]
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr_norm]; exact div_ne_zero hmu0.ne' hlam0.ne')
  have hg10_k0 : g (1, k0) (0, i) ≠ 0 := by rw [h10_i k0]; exact mul_ne_zero hr_ne hg00_k0
  constructor
  · rintro ⟨m', W, _, _, hW⟩
    have h0 : k0 = m' := by
      by_contra hne; exact hg00_k0 (by rw [hW 0 0 k0, if_neg hne])
    have h1 : k1 = m' := by
      by_contra hne; exact hg00_k1 (by rw [hW 0 0 k1, if_neg hne])
    exact hk01 (h0.trans h1.symm)
  · rintro ⟨c0, _, _, h0, _⟩
    have hc0 : (0 : Qubit) = c0 := h0 0 k0 hg00_k0
    have hc1 : (1 : Qubit) = c0 := h0 1 k0 hg10_k0
    exact zero_ne_one (hc0.trans hc1.symm)

/-- Basis-monomial `TypeZ` column: maps `|0, i⟩` to a single basis state `|c0, m0⟩` and `|1, i⟩`
to a single basis state `|c1, m1⟩` (`c0 ≠ c1`). Includes `CNOT`, `CZ`, `g_cx`, `I ⊗ X`, etc.,
and creates ZERO mediator coherence from `Z`-diagonal inputs! -/
def IsBasisMonoCol {M : Type*} [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (i : M) : Prop :=
  ∃ (c0 c1 : Qubit) (m0 m1 : M) (φ0 φ1 : ℂ),
    c0 ≠ c1 ∧ star φ0 * φ0 = 1 ∧ star φ1 * φ1 = 1 ∧
    (∀ c m, g (c, m) (0, i) = if c = c0 ∧ m = m0 then φ0 else 0) ∧
    (∀ c m, g (c, m) (1, i) = if c = c1 ∧ m = m1 then φ1 else 0)

/-- Any `IsPSDProductSum` is preserved when summing over a finite index `M` of `M`-diagonal blocks
of a `Whole M` matrix. -/
theorem partialTraceRight_posSemidef_ppt_of_diag_blocks {M : Type*} [Fintype M] [DecidableEq M]
    (R : CMatrix (Whole M) (Whole M))
    (hBlocks : ∀ m : M, (Classification.partialTranspose (fun p q : Path => R (p, m) (q, m))).PosSemidef) :
    (Classification.partialTranspose (partialTraceRight R)).PosSemidef := by
  have hEq : Classification.partialTranspose (partialTraceRight R) =
      ∑ m : M, Classification.partialTranspose (fun p q : Path => R (p, m) (q, m)) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, partialTraceRight, Matrix.sum_apply]
  rw [hEq]
  exact Finset.sum_induction (fun m => Classification.partialTranspose (fun p q : Path => R (p, m) (q, m)))
    Matrix.PosSemidef (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun m _ => hBlocks m)

/-- Any pure-on-`A` state `(vecMulVec α (star α)) ⊗ ρBM` (in `Whole M` index order) has separable
(hence PPT) `partialTraceRight`. -/
theorem pureOnA_partialTraceRight_ppt {M : Type*} [Fintype M] [DecidableEq M]
    (α : Qubit → ℂ) (ρBM : CMatrix (Qubit × M) (Qubit × M)) (hρBM : ρBM.PosSemidef) :
    let R : CMatrix (Whole M) (Whole M) :=
      fun ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩ => α a1 * star (α a2) * ρBM (b1, m1) (b2, m2)
    (Classification.partialTranspose (partialTraceRight R)).PosSemidef := by
  intro R
  let σA : CMatrix Qubit Qubit := Matrix.vecMulVec α (star α)
  let τB : CMatrix Qubit Qubit := fun b1 b2 => ∑ m : M, ρBM (b1, m) (b2, m)
  have hσA : σA.PosSemidef := Matrix.posSemidef_vecMulVec_self_star α
  have hτB : τB.PosSemidef := by
    have hEq : τB = ∑ m : M, (fun b1 b2 => ρBM (b1, m) (b2, m)) := by
      ext b1 b2; simp [τB]
    rw [hEq]
    exact Finset.sum_induction (fun m => (fun b1 b2 => ρBM (b1, m) (b2, m)))
      Matrix.PosSemidef (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun m _ =>
        hρBM.submatrix (fun b => (b, m)))
  have hTrEq : partialTraceRight R = σA ⊗ₖ τB := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [partialTraceRight, R, Matrix.kroneckerMap_apply, σA, τB, Matrix.vecMulVec_apply,
      Pi.star_apply, Finset.mul_sum]
  rw [hTrEq]
  exact isPSDProductSum_ppt (isPSDProductSum_single hσA hτB)

/-- Any `AM`-vs-`B` separable state `R = ∑_r ρAM_r ⊗ τB_r` (in `Whole M` index order) has separable
(hence PPT) `partialTraceRight`. -/
theorem sepAM_B_partialTraceRight_ppt {M : Type*} [Fintype M] [DecidableEq M]
    (R : CMatrix (Whole M) (Whole M))
    (hSep : ∃ (k : ℕ) (ρAM : Fin k → CMatrix (Qubit × M) (Qubit × M)) (τB : Fin k → CMatrix Qubit Qubit),
      (∀ r, (ρAM r).PosSemidef) ∧ (∀ r, (τB r).PosSemidef) ∧
      ∀ a1 b1 m1 a2 b2 m2, R ((a1, b1), m1) ((a2, b2), m2) =
        ∑ r : Fin k, ρAM r (a1, m1) (a2, m2) * τB r b1 b2) :
    (Classification.partialTranspose (partialTraceRight R)).PosSemidef := by
  rcases hSep with ⟨k, ρAM, τB, hρ, hτ, hEq⟩
  let σA : Fin k → CMatrix Qubit Qubit := fun r a1 a2 => ∑ m : M, ρAM r (a1, m) (a2, m)
  have hσ : ∀ r, (σA r).PosSemidef := fun r => by
    have hS : σA r = ∑ m : M, (ρAM r).submatrix (fun a => (a, m)) (fun a => (a, m)) := by
      ext a1 a2; simp [σA, Matrix.sum_apply, Matrix.submatrix_apply]
    rw [hS]
    exact Finset.sum_induction (fun m => (ρAM r).submatrix (fun a => (a, m)) (fun a => (a, m)))
      Matrix.PosSemidef (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun m _ => (hρ r).submatrix _)
  have hTrEq : partialTraceRight R = ∑ r : Fin k, σA r ⊗ₖ τB r := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [partialTraceRight, hEq, Matrix.sum_apply, Matrix.kroneckerMap_apply, σA, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hTrEq]
  have hPTeq : Classification.partialTranspose (∑ r : Fin k, σA r ⊗ₖ τB r) =
      ∑ r : Fin k, Classification.partialTranspose (σA r ⊗ₖ τB r) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Classification.partialTranspose, Matrix.sum_apply]
  rw [hPTeq]
  exact Finset.sum_induction (fun r => Classification.partialTranspose (σA r ⊗ₖ τB r))
    Matrix.PosSemidef (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun r _ =>
      isPSDProductSum_ppt (isPSDProductSum_single (hσ r) (hτ r)))

/-- Product column of a one-site gate `g`: `g (c, m) (a, i) = W c a * v m` for a `2×2` unitary `W`
and a unit vector `v : M → ℂ`. Generalizes `IsMonomialCol` to include pure-mediator superpositions
such as `I_A ⊗ H_M` (which create ZERO `A ↔ M` correlation!). -/
def IsProdCol {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (i : M) : Prop :=
  ∃ (W : CMatrix Qubit Qubit) (v : M → ℂ),
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ (∑ m : M, star (v m) * v m = 1) ∧
    ∀ a c m, g (c, m) (a, i) = W c a * v m

theorem isMonomialCol_implies_isProdCol {M : Type*} [Fintype M] [DecidableEq M]
    {g : CMatrix (Qubit × M) (Qubit × M)} {i : M} (h : IsMonomialCol g i) :
    IsProdCol g i := by
  rcases h with ⟨m', W, hW1, hW2, hEq⟩
  refine ⟨W, fun m => if m = m' then 1 else 0, hW1, hW2, ?_, ?_⟩
  · simp [Finset.sum_ite_eq']
  · intro a c m; rw [hEq]; by_cases hm : m = m' <;> simp [hm]

/-- Diagonal extraction for Type-(I, I) `r = 2` states: `ω` is diagonal in the computational basis
with real nonnegative weights `w a b`, `∑ w = 1`, and non-product condition `w 0 0 * w 1 1 ≠ w 0 1 * w 1 0`. -/
theorem r2_typeI_omega_diag_nondeg {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hSliceA : sliceSubspaceA ctx.ω.matrix =
      Submodule.span ℂ ({matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1} : Set (CMatrix Qubit Qubit)))
    (hωZ_A : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0)
    (hωZ_B : ∀ a1 a2 b1 b2 : Qubit, b1 ≠ b2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0) :
    ∃ w : Qubit → Qubit → ℝ,
      (∀ a b, 0 ≤ w a b) ∧
      (w 0 0 + w 0 1 + w 1 0 + w 1 1 = 1) ∧
      (w 0 0 * w 1 1 ≠ w 0 1 * w 1 0) ∧
      (∀ a1 b1 a2 b2, ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 ∧ b1 = b2 then (w a1 b1 : ℂ) else 0) := by
  let w : Qubit → Qubit → ℝ := fun a b => (ctx.ω.matrix (a, b) (a, b)).re
  have hHerm : ctx.ω.matrix.IsHermitian := ctx.ω.positive.1
  have hIm : ∀ a b, (ctx.ω.matrix (a, b) (a, b)).im = 0 := fun a b => by
    have h := congrArg Complex.im (congrFun (congrFun hHerm.eq (a, b)) (a, b))
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have hDiagEq : ∀ a1 b1 a2 b2, ctx.ω.matrix (a1, b1) (a2, b2) =
      if a1 = a2 ∧ b1 = b2 then (w a1 b1 : ℂ) else 0 := by
    intro a1 b1 a2 b2
    by_cases ha : a1 = a2
    · subst ha
      by_cases hb : b1 = b2
      · subst hb; rw [if_pos ⟨rfl, rfl⟩]; exact Complex.ext rfl (by simp [hIm])
      · rw [if_neg (fun h => hb h.2)]; exact hωZ_B a1 a1 b1 b2 hb
    · rw [if_neg (fun h => ha h.1)]; exact hωZ_A a1 a2 b1 b2 ha
  have hNonneg : ∀ a b, 0 ≤ w a b := fun a b => by
    let e : Path → ℂ := Pi.single (a, b) (1 : ℂ)
    have hQuad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ctx.ω.positive).2 e
    have hVal : star e ⬝ᵥ (ctx.ω.matrix *ᵥ e) = (w a b : ℂ) := by
      have hS : star e = e := by
        ext x; by_cases hx : x = (a, b) <;> simp [e, hx]
      rw [hS]
      simp only [e, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact Complex.ext rfl (by simp [hIm])
    rw [hVal] at hQuad
    exact (Complex.nonneg_iff.mp hQuad).1
  have hSum : w 0 0 + w 0 1 + w 1 0 + w 1 1 = 1 := by
    have htr := congrArg Complex.re ctx.ω.trace_one
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.add_re,
      Complex.one_re] at htr
    dsimp only [w]; linarith
  -- Non-degeneracy `w 0 0 * w 1 1 ≠ w 0 1 * w 1 0` from `finrank (sliceSubspaceA ω) = 2`!
  have hDet : w 0 0 * w 1 1 ≠ w 0 1 * w 1 0 := by
    intro hEq
    let v0 : CMatrix Qubit Qubit := Matrix.diagonal ![(w 0 0 : ℂ), (w 1 0 : ℂ)]
    let v1 : CMatrix Qubit Qubit := Matrix.diagonal ![(w 0 1 : ℂ), (w 1 1 : ℂ)]
    have hSub : sliceSubspaceA ctx.ω.matrix ≤
        Submodule.span ℂ ({v0, v1} : Set (CMatrix Qubit Qubit)) := by
      rintro _ ⟨O, rfl⟩
      have hEqO : sliceALinear ctx.ω.matrix O = O 0 0 • v0 + O 1 1 • v1 := by
        ext a1 a2
        fin_cases a1 <;> fin_cases a2 <;>
          simp [sliceALinear, sliceA, v0, v1, hDiagEq, Fin.sum_univ_two, mul_comm]
      rw [hEqO]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hSpan1 : ∃ u : CMatrix Qubit Qubit,
        Submodule.span ℂ ({v0, v1} : Set (CMatrix Qubit Qubit)) ≤ Submodule.span ℂ ({u} : Set (CMatrix Qubit Qubit)) := by
      by_cases h00 : w 0 0 = 0
      · by_cases h10 : w 1 0 = 0
        · refine ⟨v1, ?_⟩
          rw [Submodule.span_le]; rintro x (rfl | rfl)
          · have : v0 = 0 := by ext a b; fin_cases a <;> fin_cases b <;> simp [v0, h00, h10]
            rw [this]; exact Submodule.zero_mem _
          · exact Submodule.subset_span rfl
        · have h01 : w 0 1 = 0 := by
            have : w 0 1 * w 1 0 = 0 := by rw [← hEq, h00, zero_mul]
            exact (mul_eq_zero.mp this).resolve_right h10
          refine ⟨matUnit (1 : Qubit) 1, ?_⟩
          rw [Submodule.span_le]; rintro x (rfl | rfl)
          · change v0 ∈ Submodule.span ℂ ({matUnit (1 : Qubit) 1} : Set (CMatrix Qubit Qubit))
            rw [Submodule.mem_span_singleton]; refine ⟨(w 1 0 : ℂ), ?_⟩
            ext a b; fin_cases a <;> fin_cases b <;> simp [v0, matUnit, h00]
          · change v1 ∈ Submodule.span ℂ ({matUnit (1 : Qubit) 1} : Set (CMatrix Qubit Qubit))
            rw [Submodule.mem_span_singleton]; refine ⟨(w 1 1 : ℂ), ?_⟩
            ext a b; fin_cases a <;> fin_cases b <;> simp [v1, matUnit, h01]
      · refine ⟨v0, ?_⟩
        rw [Submodule.span_le]; rintro x (rfl | rfl)
        · exact Submodule.subset_span rfl
        · change v1 ∈ Submodule.span ℂ ({v0} : Set (CMatrix Qubit Qubit))
          rw [Submodule.mem_span_singleton]
          refine ⟨((w 0 1 / w 0 0 : ℝ) : ℂ), ?_⟩
          ext a b; fin_cases a <;> fin_cases b <;> simp [v0, v1]
          · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h00)
          · rw [← Complex.ofReal_div, ← Complex.ofReal_mul]
            congr 1
            have : w 0 1 / w 0 0 * w 1 0 = (w 0 1 * w 1 0) / w 0 0 := by ring
            rw [this, ← hEq, mul_div_cancel_left₀ _ h00]
    rcases hSpan1 with ⟨u, hu⟩
    have hLe : sliceSubspaceA ctx.ω.matrix ≤ Submodule.span ℂ ({u} : Set (CMatrix Qubit Qubit)) :=
      le_trans hSub hu
    have hFinLe : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) ≤ 1 := by
      calc Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix)
          ≤ Module.finrank ℂ (Submodule.span ℂ ({u} : Set (CMatrix Qubit Qubit))) := Submodule.finrank_mono hLe
        _ ≤ 1 := by
            by_cases hu0 : u = 0
            · subst hu0; rw [Submodule.span_zero_singleton]; simp
            · rw [finrank_span_singleton hu0]
    have hRank2 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 2 := by
      rw [hSliceA]
      have hLI : LinearIndependent ℂ (![matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1] :
          Fin 2 → CMatrix Qubit Qubit) := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have h0 := congrFun (congrFun hc 0) 0; have h1 := congrFun (congrFun hc 1) 1
        simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, matUnit, smul_eq_mul] at h0 h1
        intro k; fin_cases k
        · simpa using h0
        · simpa using h1
      have hEqSpan : Submodule.span ℂ ({matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1} :
          Set (CMatrix Qubit Qubit)) =
          Submodule.span ℂ (Set.range (![matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1] :
            Fin 2 → CMatrix Qubit Qubit)) := by
        congr 1; ext x; simp [or_comm]
      rw [hEqSpan, finrank_span_eq_card hLI, Fintype.card_fin]
    omega
  exact ⟨w, hNonneg, hSum, hDet, hDiagEq⟩

/-- **Uniform-`c0` `TypeZ` on `A` PPT Theorem (`r2_typeI_constTypeZA_ppt`):**
If every `A`-letter `g` occurring in `word` has a uniform output assignment `c0 ≠ c1` across all
mediators reachable from `m0` (`∀ i ∈ ReachWord word m0, g (c, m) (0, i) ≠ 0 → c = c0` and
`g (c, m) (1, i) ≠ 0 → c = c1`), then the evolved state stays strictly `Z_A`-diagonal on `Whole M`,
hence `partialTraceRight` is `Z_A`-diagonal (classical-quantum), hence PPT! -/
theorem r2_typeI_constTypeZA_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hωZ_A : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0)
    (word : List (LocalLetter B)) (m0 : Qubit × B)
    (hConstA : ∀ g, LocalLetter.siteA g ∈ word →
      ∃ c0 c1 : Qubit, c0 ≠ c1 ∧
        ∀ i, ReachWord word m0 i →
          (∀ c m, g (c, m) (0, i) ≠ 0 → c = c0) ∧
          (∀ c m, g (c, m) (1, i) ≠ 0 → c = c1)) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ))).PosSemidef := by
  -- Prove by induction on prefixes of `word` (generalized to any subword `sub` whose letters are in `word`)
  -- that `W = localCircuit sub` satisfies:
  -- 1. Support of `W * (ω ⊗ |m0⟩⟨m0|) * Wᴴ` stays in `ReachWord word m0`, AND
  -- 2. `W * (ω ⊗ |m0⟩⟨m0|) * Wᴴ` is `Z_A`-diagonal (`a1 ≠ a2 → entry = 0`)!
  have hStep : ∀ (sub : List (LocalLetter B)), (∀ l ∈ sub, l ∈ word) →
      let R := localCircuit sub * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit sub)ᴴ
      (∀ p1 p2 m1 m2, R (p1, m1) (p2, m2) ≠ 0 → ReachWord word m0 m1 ∧ ReachWord word m0 m2) ∧
      (∀ a1 b1 m1 a2 b2 m2, a1 ≠ a2 → R ((a1, b1), m1) ((a2, b2), m2) = 0) := by
    have hCircConcat : ∀ (rest : List (LocalLetter B)) (l : LocalLetter B),
        localCircuit (rest ++ [l]) = l.toMatrix * localCircuit rest := by
      intro rest l
      induction rest with
      | nil => simp [localCircuit]
      | cons a s ih => simp [localCircuit, ih, Matrix.mul_assoc]
    intro sub hSub
    induction sub using List.reverseRecOn with
    | nil =>
      simp only [localCircuit, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
        Matrix.kroneckerMap_apply, matUnit]
      refine ⟨fun p1 p2 m1 m2 hnz => ?_, fun a1 b1 m1 a2 b2 m2 ha => ?_⟩
      · have hm : m1 = m0 ∧ m2 = m0 := by by_contra h; exact hnz (by simp [h])
        exact ⟨hm.1 ▸ ReachWord.base, hm.2 ▸ ReachWord.base⟩
      · simp [hωZ_A a1 a2 b1 b2 ha]
    | append_singleton rest l ih =>
      have hRest := ih (fun x hx => hSub x (List.mem_append_left _ hx))
      have hl_mem : l ∈ word := hSub l (List.mem_append_right _ (List.mem_singleton_self l))
      let R := localCircuit rest * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit rest)ᴴ
      have hMulEq : localCircuit (rest ++ [l]) * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit (rest ++ [l]))ᴴ =
          l.toMatrix * R * l.toMatrixᴴ := by
        rw [hCircConcat]
        simp only [Matrix.conjTranspose_mul, R, Matrix.mul_assoc]
      rw [hMulEq]
      cases l with
      | siteA g =>
        obtain ⟨c0, c1, hc01, hgC⟩ := hConstA g hl_mem
        have hEntry : ∀ a1 b1 m1 a2 b2 m2,
            (localLiftA g * R * (localLiftA g)ᴴ) ((a1, b1), m1) ((a2, b2), m2) =
            ∑ x : Qubit × (Qubit × B), ∑ y : Qubit × (Qubit × B),
              g (a1, m1) x * R ((x.1, b1), x.2) ((y.1, b2), y.2) * star (g (a2, m2) y) := by
          intro a1 b1 m1 a2 b2 m2
          have hLHS : (localLiftA g * R * (localLiftA g)ᴴ) ((a1, b1), m1) ((a2, b2), m2) =
              ∑ y : Whole (Qubit × B), (∑ x : Whole (Qubit × B),
                localLiftA g ((a1, b1), m1) x * R x y) * star (localLiftA g ((a2, b2), m2) y) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [hLHS]
          trans (∑ y : Qubit × (Qubit × B), ∑ x : Qubit × (Qubit × B),
              g (a1, m1) x * R ((x.1, b1), x.2) ((y.1, b2), y.2) * star (g (a2, m2) y))
          · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y1 _ => ?_
            rw [Finset.sum_eq_single b2]
            · refine Finset.sum_congr rfl fun y2 _ => ?_
              rw [localLiftA_apply, if_pos rfl, one_mul, ← Finset.sum_mul]
              congr 1
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [Finset.sum_eq_single b1]
              · refine Finset.sum_congr rfl fun x2 _ => by rw [localLiftA_apply, if_pos rfl, one_mul]
              · intro bx _ hbx; apply Finset.sum_eq_zero; intro x2 _
                rw [localLiftA_apply, if_neg (Ne.symm hbx), zero_mul, zero_mul]
              · intro h; exact (h (Finset.mem_univ b1)).elim
            · intro by_ _ hby; apply Finset.sum_eq_zero; intro y2 _
              rw [localLiftA_apply, if_neg (Ne.symm hby), zero_mul, star_zero, mul_zero]
            · intro h; exact (h (Finset.mem_univ b2)).elim
          · exact Finset.sum_comm
        constructor
        · intro ⟨a1, b1⟩ ⟨a2, b2⟩ m1 m2 hnz
          change (localLiftA g * R * (localLiftA g)ᴴ) ((a1, b1), m1) ((a2, b2), m2) ≠ 0 at hnz
          rw [hEntry] at hnz
          obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          obtain ⟨y, _, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
          have h1 : g (a1, m1) x ≠ 0 := fun h => hxy (by simp [h])
          have hRnz : R ((x.1, b1), x.2) ((y.1, b2), y.2) ≠ 0 := fun h => hxy (by simp [h])
          have h2 : g (a2, m2) y ≠ 0 := fun h => hxy (by simp [h])
          have hReach := hRest.1 _ _ _ _ hRnz
          exact ⟨ReachWord.stepA hReach.1 hl_mem ⟨x.1, a1, Or.inl h1⟩,
                 ReachWord.stepA hReach.2 hl_mem ⟨y.1, a2, Or.inl h2⟩⟩
        · intro a1 b1 m1 a2 b2 m2 ha
          change (localLiftA g * R * (localLiftA g)ᴴ) ((a1, b1), m1) ((a2, b2), m2) = 0
          rw [hEntry]
          apply Finset.sum_eq_zero; intro x _
          apply Finset.sum_eq_zero; intro y _
          by_cases hR0 : R ((x.1, b1), x.2) ((y.1, b2), y.2) = 0
          · simp [hR0]
          · have hReach := hRest.1 _ _ _ _ hR0
            have hxy1 : x.1 = y.1 := by
              by_contra hne; exact hR0 (hRest.2 x.1 b1 x.2 y.1 b2 y.2 hne)
            by_cases h1 : g (a1, m1) x = 0
            · simp [h1]
            · by_cases h2 : g (a2, m2) y = 0
              · simp [h2]
              · exfalso
                have hx1 := hgC x.2 hReach.1
                have hy1 := hgC y.2 hReach.2
                have hx_cases : x.1 = 0 ∨ x.1 = 1 := by
                  have := x.1.isLt; rcases x.1 with ⟨v, hv⟩; interval_cases v <;> [left; right] <;> rfl
                rcases hx_cases with hx0 | hx1_eq
                · have hy0 : y.1 = 0 := hxy1.symm.trans hx0
                  have h1' : g (a1, m1) (0, x.2) ≠ 0 := by rwa [← hx0]
                  have h2' : g (a2, m2) (0, y.2) ≠ 0 := by rwa [← hy0]
                  exact ha ((hx1.1 a1 m1 h1').trans (hy1.1 a2 m2 h2').symm)
                · have hy1' : y.1 = 1 := hxy1.symm.trans hx1_eq
                  have h1' : g (a1, m1) (1, x.2) ≠ 0 := by rwa [← hx1_eq]
                  have h2' : g (a2, m2) (1, y.2) ≠ 0 := by rwa [← hy1']
                  exact ha ((hx1.2 a1 m1 h1').trans (hy1.2 a2 m2 h2').symm)
      | siteB h =>
        have hEntry : ∀ a1 b1 m1 a2 b2 m2,
            (localLiftB h * R * (localLiftB h)ᴴ) ((a1, b1), m1) ((a2, b2), m2) =
            ∑ x : Qubit × (Qubit × B), ∑ y : Qubit × (Qubit × B),
              h (b1, m1) x * R ((a1, x.1), x.2) ((a2, y.1), y.2) * star (h (b2, m2) y) := by
          intro a1 b1 m1 a2 b2 m2
          have hLHS : (localLiftB h * R * (localLiftB h)ᴴ) ((a1, b1), m1) ((a2, b2), m2) =
              ∑ y : Whole (Qubit × B), (∑ x : Whole (Qubit × B),
                localLiftB h ((a1, b1), m1) x * R x y) * star (localLiftB h ((a2, b2), m2) y) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [hLHS]
          trans (∑ y : Qubit × (Qubit × B), ∑ x : Qubit × (Qubit × B),
              h (b1, m1) x * R ((a1, x.1), x.2) ((a2, y.1), y.2) * star (h (b2, m2) y))
          · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a2]
            · refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
              rw [localLiftB_apply, if_pos rfl, one_mul, ← Finset.sum_mul]
              congr 1
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a1]
              · refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by
                  rw [localLiftB_apply, if_pos rfl, one_mul]
              · intro ax _ hax; apply Finset.sum_eq_zero; intro x1 _; apply Finset.sum_eq_zero; intro x2 _
                rw [localLiftB_apply, if_neg (Ne.symm hax), zero_mul, zero_mul]
              · intro h0; exact (h0 (Finset.mem_univ a1)).elim
            · intro ay _ hay; apply Finset.sum_eq_zero; intro y1 _; apply Finset.sum_eq_zero; intro y2 _
              rw [localLiftB_apply, if_neg (Ne.symm hay), zero_mul, star_zero, mul_zero]
            · intro h0; exact (h0 (Finset.mem_univ a2)).elim
          · exact Finset.sum_comm
        constructor
        · intro ⟨a1, b1⟩ ⟨a2, b2⟩ m1 m2 hnz
          change (localLiftB h * R * (localLiftB h)ᴴ) ((a1, b1), m1) ((a2, b2), m2) ≠ 0 at hnz
          rw [hEntry] at hnz
          obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          obtain ⟨y, _, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
          have h1 : h (b1, m1) x ≠ 0 := fun h0 => hxy (by simp [h0])
          have hRnz : R ((a1, x.1), x.2) ((a2, y.1), y.2) ≠ 0 := fun h0 => hxy (by simp [h0])
          have h2 : h (b2, m2) y ≠ 0 := fun h0 => hxy (by simp [h0])
          have hReach := hRest.1 _ _ _ _ hRnz
          exact ⟨ReachWord.stepB hReach.1 hl_mem ⟨x.1, b1, Or.inl h1⟩,
                 ReachWord.stepB hReach.2 hl_mem ⟨y.1, b2, Or.inl h2⟩⟩
        · intro a1 b1 m1 a2 b2 m2 ha
          change (localLiftB h * R * (localLiftB h)ᴴ) ((a1, b1), m1) ((a2, b2), m2) = 0
          rw [hEntry]
          apply Finset.sum_eq_zero; intro x _
          apply Finset.sum_eq_zero; intro y _
          dsimp only [R]
          rw [hRest.2 a1 x.1 x.2 a2 y.1 y.2 ha, mul_zero, zero_mul]
  have hFinal := (hStep word (fun _ h => h)).2
  have hPSD : (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ)).PosSemidef := by
    have hMatUnitPSD : (matUnit m0 m0 : CMatrix (Qubit × B) (Qubit × B)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by rw [Matrix.IsHermitian]; ext r s; by_cases h1 : r = m0 <;> by_cases h2 : s = m0 <;> simp [matUnit, h1, h2],
        fun x => ?_⟩
      have hEq : star x ⬝ᵥ (matUnit m0 m0).mulVec x = star (x m0) * x m0 := by
        simp only [dotProduct, Matrix.mulVec, matUnit, Pi.star_apply]
        rw [Finset.sum_eq_single m0]
        · simp [Finset.sum_ite_eq']
        · intro m _ hm; simp [hm]
        · intro h; exact (h (Finset.mem_univ m0)).elim
      rw [hEq, mul_comm, Complex.star_def, Complex.mul_conj, Complex.nonneg_iff]
      exact ⟨by simp [Complex.normSq_nonneg], by simp⟩
    have hMatPSD : (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ).PosSemidef :=
      (ctx.ω.positive.kronecker hMatUnitPSD).mul_mul_conjTranspose_same _
    exact partialTraceRight_posSemidef hMatPSD
  apply posSemidef_partialTranspose_of_offdiag_phase _ hPSD (1 : ℂ) (by simp)
  intro b1 b2
  simp only [partialTraceRight]
  have hL : ∑ m : Qubit × B, (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ)
      ((0, b1), m) ((1, b2), m) = 0 :=
    Finset.sum_eq_zero fun m _ => hFinal 0 b1 m 1 b2 m (by decide)
  have hR : ∑ m : Qubit × B, (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ)
      ((1, b1), m) ((0, b2), m) = 0 :=
    Finset.sum_eq_zero fun m _ => hFinal 1 b1 m 0 b2 m (by decide)
  rw [hL, hR]; ring

/-- **Theorem 7B.1 (Arbitrary-`n` One-Site Group Dichotomy):**
If `g_sp` (`localLiftA g_sp ∈ ctx.G`) is a true `A`-splitting `IsTypeZCol` at `m` (`¬ IsProdCol g_sp m`)
and `g_p` (`localLiftA g_p ∈ ctx.G`) is `IsMonomialCol` mapping `i ↦ m` with unitary `W`, then
`IsZMonomial2x2 W` (so `g_p` CANNOT be `¬ IsTypeZCol` at `i`!). -/
theorem r2_typeI_no_trueSplit_and_nonTypeZ {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hSliceA : sliceSubspaceA ctx.ω.matrix =
      Submodule.span ℂ ({matUnit (0 : Qubit) 0, matUnit (1 : Qubit) 1} : Set (CMatrix Qubit Qubit)))
    (g_sp g_p : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hsp : localLiftA g_sp ∈ ctx.G) (hp : localLiftA g_p ∈ ctx.G)
    (i m : Qubit × B) (W : CMatrix Qubit Qubit)
    (hW1 : Wᴴ * W = 1) (_hW2 : W * Wᴴ = 1)
    (hgp : ∀ a c k, g_p (c, k) (a, i) = if k = m then W c a else 0)
    (hZsp : IsTypeZCol g_sp m) (hNotProd : ¬ IsProdCol g_sp m) :
    IsZMonomial2x2 W := by
  rcases hZsp with ⟨c0, c1, hc01, h0, h1⟩
  have hgsp_u := localLiftA_unitary g_sp (ctx.hG_unit _ hsp).1
  -- Extract unit vectors `v0, v1 : (Qubit × B) → ℂ` for `g_sp` on `(0, m)` and `(1, m)`.
  let v0 : (Qubit × B) → ℂ := fun k => g_sp (c0, k) (0, m)
  let v1 : (Qubit × B) → ℂ := fun k => g_sp (c1, k) (1, m)
  have hv0_norm : ∑ k : Qubit × B, star (v0 k) * v0 k = 1 := by
    have h := congrFun (congrFun hgsp_u.2 (0, m)) (0, m)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_prod_type, Finset.sum_eq_single c0] at h
    · simpa [Matrix.conjTranspose_apply, v0] using h
    · intro c _ hc; apply Finset.sum_eq_zero; intro k _
      have hz : g_sp (c, k) (0, m) = 0 := by by_contra hne; exact hc (h0 c k hne)
      rw [Matrix.conjTranspose_apply, hz, star_zero, zero_mul]
    · intro h0'; exact (h0' (Finset.mem_univ c0)).elim
  have hv1_norm : ∑ k : Qubit × B, star (v1 k) * v1 k = 1 := by
    have h := congrFun (congrFun hgsp_u.2 (1, m)) (1, m)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_prod_type, Finset.sum_eq_single c1] at h
    · simpa [Matrix.conjTranspose_apply, v1] using h
    · intro c _ hc; apply Finset.sum_eq_zero; intro k _
      have hz : g_sp (c, k) (1, m) = 0 := by by_contra hne; exact hc (h1 c k hne)
      rw [Matrix.conjTranspose_apply, hz, star_zero, zero_mul]
    · intro h0'; exact (h0' (Finset.mem_univ c1)).elim
  -- Because `¬ IsProdCol g_sp m`, `v0` and `v1` are NOT proportional (`∃ k1 k2, v0 k1 * v1 k2 ≠ v0 k2 * v1 k1`)!
  have hNotProp : ∃ k1 k2 : Qubit × B, v0 k1 * v1 k2 ≠ v0 k2 * v1 k1 := by
    by_contra hAll; push_neg at hAll
    obtain ⟨k0, _, hk0⟩ : ∃ k0 ∈ (Finset.univ : Finset (Qubit × B)), star (v0 k0) * v0 k0 ≠ 0 := by
      apply Finset.exists_ne_zero_of_sum_ne_zero; rw [hv0_norm]; exact one_ne_zero
    have hv0_k0 : v0 k0 ≠ 0 := fun hz => hk0 (by simp [hz])
    let φ : ℂ := v1 k0 / v0 k0
    have hv1_eq : ∀ k, v1 k = φ * v0 k := fun k => by
      have h := hAll k0 k
      dsimp only [φ]
      rw [div_mul_eq_mul_div, eq_div_iff hv0_k0]
      linear_combination h
    have hφ_norm : star φ * φ = 1 := by
      have h := hv1_norm
      simp_rw [hv1_eq, star_mul'] at h
      have hFac : ∑ k : Qubit × B, star φ * star (v0 k) * (φ * v0 k) =
          (star φ * φ) * ∑ k : Qubit × B, star (v0 k) * v0 k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hFac, hv0_norm, mul_one] at h; exact h
    let U : CMatrix Qubit Qubit := fun c a =>
      if a = 0 then (if c = c0 then 1 else 0) else (if c = c1 then φ else 0)
    have hU1 : Uᴴ * U = 1 := by
      ext a b
      have hEq : (Uᴴ * U) a b =
          star (U 0 a) * U 0 b + star (U 1 a) * U 1 b := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      rw [hEq]
      fin_cases a <;> fin_cases b
      · change star (if (0 : Qubit) = c0 then (1 : ℂ) else 0) * (if (0 : Qubit) = c0 then 1 else 0) +
            star (if (1 : Qubit) = c0 then (1 : ℂ) else 0) * (if (1 : Qubit) = c0 then 1 else 0) = 1
        fin_cases c0 <;> simp
      · change star (if (0 : Qubit) = c0 then (1 : ℂ) else 0) * (if (0 : Qubit) = c1 then φ else 0) +
            star (if (1 : Qubit) = c0 then (1 : ℂ) else 0) * (if (1 : Qubit) = c1 then φ else 0) = 0
        have hc01' : c0 ≠ c1 := hc01
        fin_cases c0 <;> fin_cases c1 <;> simp at hc01' ⊢
      · change star (if (0 : Qubit) = c1 then φ else 0) * (if (0 : Qubit) = c0 then (1 : ℂ) else 0) +
            star (if (1 : Qubit) = c1 then φ else 0) * (if (1 : Qubit) = c0 then (1 : ℂ) else 0) = 0
        have hc01' : c0 ≠ c1 := hc01
        fin_cases c0 <;> fin_cases c1 <;> simp at hc01' ⊢
      · change star (if (0 : Qubit) = c1 then φ else 0) * (if (0 : Qubit) = c1 then φ else 0) +
            star (if (1 : Qubit) = c1 then φ else 0) * (if (1 : Qubit) = c1 then φ else 0) = 1
        fin_cases c1 <;> simpa using hφ_norm
    apply hNotProd
    refine ⟨U, v0, hU1, mul_eq_one_comm.mp hU1, hv0_norm, fun a c k => ?_⟩
    fin_cases a
    · by_cases hc : c = c0
      · subst hc; simp [U, v0]
      · have hz : g_sp (c, k) (0, m) = 0 := by by_contra hne; exact hc (h0 c k hne)
        simp [U, hc, hz]
    · by_cases hc : c = c1
      · subst hc; simp [U, hv1_eq k, v1]
      · have hz : g_sp (c, k) (1, m) = 0 := by by_contra hne; exact hc (h1 c k hne)
        simp [U, hc, hz]
  -- Apply `oneSite_pure_slice_product` to `g_prod := g_sp * g_p` (`localLiftA g_prod ∈ ctx.G`) on `matUnit 0 0`!
  let g_prod := g_sp * g_p
  have hgprod_mem : localLiftA g_prod ∈ ctx.G := by
    rw [HeadlineShadowGQuantumB1.localLiftA_mul]; exact ctx.hG_mul _ hsp _ hp
  have hB1p := oneSiteA_b1_of_slice ctx hB1 g_prod hgprod_mem
  have hE0_mem : matUnit (0 : Qubit) 0 ∈ sliceSubspaceA ctx.ω.matrix := by
    rw [hSliceA]; exact Submodule.subset_span (Set.mem_insert _ _)
  have hVecEq : Matrix.vecMulVec (fun k : Qubit => if k = 0 then (1 : ℂ) else 0)
      (star (fun k : Qubit => if k = 0 then (1 : ℂ) else 0)) = matUnit (0 : Qubit) 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.vecMulVec_apply, matUnit]
  obtain ⟨α, v, _hOrtho, hFact⟩ := oneSite_pure_slice_product g_prod
    (localLiftA_unitary g_prod (ctx.hG_unit _ hgprod_mem).1).2
    (fun k => if k = 0 then 1 else 0)
    (fun h => by have := congrFun h 0; simp at this)
    (fun i' j' hij' => by
      rw [hVecEq]
      exact hB1p.1 (matUnit (0 : Qubit) 0) hE0_mem i' j' hij')
  -- Compute `(g_prod (c, k) (0, i))` explicitly for `c = c0` and `c = c1`!
  have hGP_c0 : ∀ k, g_prod (c0, k) (0, i) = W 0 0 * v0 k := fun k => by
    dsimp only [g_prod]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hgp]
    rw [Finset.sum_eq_single m]
    · rw [Fin.sum_univ_two]
      have hz : g_sp (c0, k) (1, m) = 0 := by by_contra hne; exact hc01 (h1 c0 k hne)
      simp [v0, hz, mul_comm]
    · intro x _ hx; apply Finset.sum_eq_zero; intro a _; simp [hx]
    · intro h0'; exact (h0' (Finset.mem_univ m)).elim
  have hGP_c1 : ∀ k, g_prod (c1, k) (0, i) = W 1 0 * v1 k := fun k => by
    dsimp only [g_prod]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hgp]
    rw [Finset.sum_eq_single m]
    · rw [Fin.sum_univ_two]
      have hz : g_sp (c1, k) (0, m) = 0 := by by_contra hne; exact hc01.symm (h0 c1 k hne)
      simp [v1, hz, mul_comm]
    · intro x _ hx; apply Finset.sum_eq_zero; intro a _; simp [hx]
    · intro h0'; exact (h0' (Finset.mem_univ m)).elim
  -- Rank-1 cross-multiplication identity `(g_prod (c0, k1) (0, i)) * (g_prod (c1, k2) (0, i)) = (k1 ↔ k2)`!
  obtain ⟨k1, k2, hk12⟩ := hNotProp
  have hCross : (W 0 0 * W 1 0) * (v0 k1 * v1 k2 - v0 k2 * v1 k1) = 0 := by
    have hE := fun c k => hFact i c k
    have hEq0 : g_prod (c0, k1) (0, i) * g_prod (c1, k2) (0, i) =
        g_prod (c0, k2) (0, i) * g_prod (c1, k1) (0, i) := by
      have h1' : ∑ a : Qubit, g_prod (c0, k1) (a, i) * (if a = 0 then (1 : ℂ) else 0) = α i c0 * v i k1 := hE c0 k1
      have h2' : ∑ a : Qubit, g_prod (c1, k2) (a, i) * (if a = 0 then (1 : ℂ) else 0) = α i c1 * v i k2 := hE c1 k2
      have h3' : ∑ a : Qubit, g_prod (c0, k2) (a, i) * (if a = 0 then (1 : ℂ) else 0) = α i c0 * v i k2 := hE c0 k2
      have h4' : ∑ a : Qubit, g_prod (c1, k1) (a, i) * (if a = 0 then (1 : ℂ) else 0) = α i c1 * v i k1 := hE c1 k1
      simp only [Fin.sum_univ_two, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false,
        mul_one, mul_zero, add_zero] at h1' h2' h3' h4'
      rw [h1', h2', h3', h4']; ring
    rw [hGP_c0 k1, hGP_c1 k2, hGP_c0 k2, hGP_c1 k1] at hEq0
    linear_combination hEq0
  have hW_prod0 : W 0 0 * W 1 0 = 0 :=
    (mul_eq_zero.mp hCross).resolve_right (sub_ne_zero.mpr hk12)
  rcases mul_eq_zero.mp hW_prod0 with h00 | h10
  · -- `W 0 0 = 0`, so `W` is anti-diagonal (`W 0 0 = 0 ∧ W 1 1 = 0`)!
    have h10_ne : W 1 0 ≠ 0 := by
      intro hz
      have h := congrFun (congrFun hW1 0) 0
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00, hz] at h
    have h11 : W 1 1 = 0 := by
      have h := congrFun (congrFun hW1 0) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne (by decide : (0 : Qubit) ≠ 1),
        Fin.sum_univ_two, h00, star_zero, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left (star_ne_zero.mpr h10_ne)
    exact Or.inr ⟨h00, h11⟩
  · -- `W 1 0 = 0`, so `W` is diagonal (`W 0 1 = 0 ∧ W 1 0 = 0`)!
    have h00_ne : W 0 0 ≠ 0 := by
      intro hz
      have h := congrFun (congrFun hW1 0) 0
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hz, h10] at h
    have h01 : W 0 1 = 0 := by
      have h := congrFun (congrFun hW1 0) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne (by decide : (0 : Qubit) ≠ 1),
        Fin.sum_univ_two, h10, star_zero, zero_mul, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (star_ne_zero.mpr h00_ne)
    exact Or.inl ⟨h01, h10⟩

end Rank2TypeI


section Rank2TypeIContinued

private theorem posSemidef_transpose_r2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) (hA : A.PosSemidef) : Aᵀ.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian]; ext i j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congrFun (congrFun hA.1.eq j) i
  · have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (star x)
    have hEq : star x ⬝ᵥ Aᵀ.mulVec x = star (star x) ⬝ᵥ A.mulVec (star x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rwa [hEq]

/-- Swap a `LocalLetter B` between sites `A` and `B`. -/
def swapLocalLetter {B : Type} [Fintype B] [DecidableEq B] : LocalLetter B → LocalLetter B
  | LocalLetter.siteA g => LocalLetter.siteB g
  | LocalLetter.siteB h => LocalLetter.siteA h

theorem swapWholeMatrix_localCircuit {B : Type} [Fintype B] [DecidableEq B]
    (word : List (LocalLetter B)) :
    swapWholeMatrix (localCircuit word) = localCircuit (word.map swapLocalLetter) := by
  induction word with
  | nil => simp [localCircuit, swapWholeMatrix_one]
  | cons l rest ih =>
    simp only [localCircuit, List.map_cons, swapWholeMatrix_mul, ih]
    congr 1
    cases l with
    | siteA g => exact swapWholeMatrix_localLiftA g
    | siteB h => exact swapWholeMatrix_localLiftB h

theorem reachWord_swap_iff {B : Type} [Fintype B] [DecidableEq B]
    (word : List (LocalLetter B)) (m0 m : Qubit × B) :
    ReachWord (word.map swapLocalLetter) m0 m ↔ ReachWord word m0 m := by
  constructor
  · intro h
    induction h with
    | base => exact ReachWord.base
    | stepA _ hmem hex ih =>
      obtain ⟨l, hl, heq⟩ := List.mem_map.mp hmem
      cases l with
      | siteA g => simp [swapLocalLetter] at heq
      | siteB h =>
        simp [swapLocalLetter] at heq; subst heq
        exact ReachWord.stepB ih hl hex
    | stepB _ hmem hex ih =>
      obtain ⟨l, hl, heq⟩ := List.mem_map.mp hmem
      cases l with
      | siteA g =>
        simp [swapLocalLetter] at heq; subst heq
        exact ReachWord.stepA ih hl hex
      | siteB h => simp [swapLocalLetter] at heq
  · intro h
    induction h with
    | base => exact ReachWord.base
    | stepA _ hmem hex ih =>
      exact ReachWord.stepB ih (List.mem_map.mpr ⟨_, hmem, rfl⟩) hex
    | stepB _ hmem hex ih =>
      exact ReachWord.stepA ih (List.mem_map.mpr ⟨_, hmem, rfl⟩) hex

/-- **Uniform-`c0` `TypeZ` on `B` PPT Theorem (`r2_typeI_constTypeZB_ppt`):**
Exact `ctx.swap` mirror of `r2_typeI_constTypeZA_ppt`. -/
theorem r2_typeI_constTypeZB_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hωZ_B : ∀ a1 a2 b1 b2 : Qubit, b1 ≠ b2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0)
    (word : List (LocalLetter B)) (m0 : Qubit × B)
    (hConstB : ∀ h, LocalLetter.siteB h ∈ word →
      ∃ c0 c1 : Qubit, c0 ≠ c1 ∧
        ∀ i, ReachWord word m0 i →
          (∀ c m, h (c, m) (0, i) ≠ 0 → c = c0) ∧
          (∀ c m, h (c, m) (1, i) ≠ 0 → c = c1)) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ))).PosSemidef := by
  let wordS := word.map swapLocalLetter
  have hωZ_As : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.swap.ω.matrix (a1, b1) (a2, b2) = 0 := by
    intro a1 a2 b1 b2 ha
    exact hωZ_B b1 b2 a1 a2 ha
  have hConstAs : ∀ g, LocalLetter.siteA g ∈ wordS →
      ∃ c0 c1 : Qubit, c0 ≠ c1 ∧
        ∀ i, ReachWord wordS m0 i →
          (∀ c m, g (c, m) (0, i) ≠ 0 → c = c0) ∧
          (∀ c m, g (c, m) (1, i) ≠ 0 → c = c1) := by
    intro g hg
    obtain ⟨l, hl, heq⟩ := List.mem_map.mp hg
    cases l with
    | siteA _ => simp [swapLocalLetter] at heq
    | siteB h =>
      simp [swapLocalLetter] at heq; subst heq
      obtain ⟨c0, c1, hc01, hC⟩ := hConstB h hl
      exact ⟨c0, c1, hc01, fun i hi => hC i ((reachWord_swap_iff word m0 i).mp hi)⟩
  have hPTs := r2_typeI_constTypeZA_ppt ctx.swap hωZ_As wordS m0 hConstAs
  have hSwapOut : partialTraceRight (localCircuit wordS * (ctx.swap.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit wordS)ᴴ) =
      swapPathMatrix (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ)) := by
    have hW : localCircuit wordS = swapWholeMatrix (localCircuit word) := (swapWholeMatrix_localCircuit word).symm
    have hKr : ctx.swap.ω.matrix ⊗ₖ matUnit m0 m0 = swapWholeMatrix (ctx.ω.matrix ⊗ₖ matUnit m0 m0) := rfl
    rw [hW, hKr, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
  have hRel : Classification.partialTranspose
        (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ)) =
      (swapPathMatrix (Classification.partialTranspose
        (partialTraceRight (localCircuit wordS * (ctx.swap.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit wordS)ᴴ))))ᵀ := by
    rw [hSwapOut]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, swapPathMatrix, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [hRel]
  exact posSemidef_transpose_r2 _ (hPTs.submatrix (Equiv.prodComm Qubit Qubit))

/-- **Universal Mediator-Local-Basis-`Z_B`-Diagonal PPT Theorem (`r2_typeI_medLocalZB_ppt`):**
If `R` is PSD on `Whole M` and for EVERY mediator `m` there exists a `2 × 2` unitary `U_m` on `B`
such that `(I_A ⊗ U_mᴴ) R_{m, m} (I_A ⊗ U_m)` is `Z_B`-diagonal, then `partialTraceRight R` is PPT! -/
theorem r2_typeI_medLocalZB_ppt {M : Type*} [Fintype M] [DecidableEq M]
    (R : CMatrix (Whole M) (Whole M)) (hR : R.PosSemidef)
    (hLocalZB : ∀ m : M, ∃ U : CMatrix Qubit Qubit, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ a1 a2 b1 b2 : Qubit, b1 ≠ b2 →
        (((1 : CMatrix Qubit Qubit) ⊗ₖ Uᴴ) * (Matrix.of (fun p1 p2 => R (p1, m) (p2, m))) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ U)) (a1, b1) (a2, b2) = 0) :
    (Classification.partialTranspose (partialTraceRight R)).PosSemidef := by
  have hDiag : ∀ m : M, (Classification.partialTranspose (fun p1 p2 => R (p1, m) (p2, m))).PosSemidef := by
    intro m
    let Rm : CMatrix Path Path := Matrix.of (fun p1 p2 => R (p1, m) (p2, m))
    have hRm_psd : Rm.PosSemidef := hR.submatrix (fun p => (p, m))
    obtain ⟨U, hU1, hU2, hDiagZ⟩ := hLocalZB m
    let V : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ U
    have hV_adj : Vᴴ = (1 : CMatrix Qubit Qubit) ⊗ₖ Uᴴ := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      by_cases ha : a1 = a2 <;>
        simp [V, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, ha, eq_comm]
    have hV1 : Vᴴ * V = 1 := by
      rw [hV_adj, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU1, Matrix.one_kronecker_one]
    have hV2 : V * Vᴴ = 1 := by
      rw [hV_adj, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU2, Matrix.one_kronecker_one]
    let Sm : CMatrix Path Path := Vᴴ * Rm * V
    have hSm_psd : Sm.PosSemidef := by
      have h := hRm_psd.mul_mul_conjTranspose_same Vᴴ
      simpa [Sm, Matrix.conjTranspose_conjTranspose] using h
    have hSm_pt : Classification.partialTranspose Sm = Sm := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Classification.partialTranspose]
      by_cases hb : b1 = b2
      · subst hb; rfl
      · have h1 := hDiagZ a1 a2 b2 b1 (Ne.symm hb)
        have h2 := hDiagZ a1 a2 b1 b2 hb
        simpa [Sm, V, hV_adj, Rm] using h1.trans h2.symm
    have hRm_eq : Rm = V * Sm * Vᴴ := by
      calc Rm = (V * Vᴴ) * Rm * (V * Vᴴ) := by rw [hV2, Matrix.one_mul, Matrix.mul_one]
        _ = V * Sm * Vᴴ := by simp only [Sm, Matrix.mul_assoc]
    let Uc : CMatrix Qubit Qubit := fun b1 b2 => star (U b1 b2)
    let Vc : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ Uc
    have hPT_eq : Classification.partialTranspose Rm = Vc * Classification.partialTranspose Sm * Vcᴴ := by
      rw [hRm_eq]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Classification.partialTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        V, Vc, Uc, Matrix.kroneckerMap_apply, Matrix.one_apply]
      have hEval : ∀ (M0 : CMatrix Path Path) (W0 : CMatrix Qubit Qubit) (c1 d1 c2 d2 : Qubit),
          (∑ y : Path, (∑ x : Path, (if c1 = x.1 then (1 : ℂ) else 0) * W0 d1 x.2 * M0 x y) *
            star ((if c2 = y.1 then (1 : ℂ) else 0) * W0 d2 y.2)) =
          ∑ y2 : Qubit, ∑ x2 : Qubit, W0 d1 x2 * M0 (c1, x2) (c2, y2) * star (W0 d2 y2) := by
        intro M0 W0 c1 d1 c2 d2
        rw [Fintype.sum_prod_type, Finset.sum_eq_single c2]
        · refine Finset.sum_congr rfl fun y2 _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single c1]
          · simp only [ite_true, one_mul, Finset.sum_mul]
          · intro ax _ hax; apply Finset.sum_eq_zero; intro x2 _; simp [Ne.symm hax]
          · intro h; exact (h (Finset.mem_univ c1)).elim
        · intro ay _ hay; apply Finset.sum_eq_zero; intro y2 _; simp [Ne.symm hay]
        · intro h; exact (h (Finset.mem_univ c2)).elim
      have hL := hEval Sm U a1 b2 a2 b1
      have hR := hEval (Classification.partialTranspose Sm) (fun r s => star (U r s)) a1 b1 a2 b2
      change (∑ y : Path, (∑ x : Path, (if a1 = x.1 then (1 : ℂ) else 0) * U b2 x.2 * Sm x y) *
            star ((if a2 = y.1 then (1 : ℂ) else 0) * U b1 y.2)) =
          (∑ y : Path, (∑ x : Path, (if a1 = x.1 then (1 : ℂ) else 0) * star (U b1 x.2) *
            Classification.partialTranspose Sm x y) *
            star ((if a2 = y.1 then (1 : ℂ) else 0) * star (U b2 y.2)))
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun x2 _ => by
        simp only [Classification.partialTranspose, star_star]; ring
    change (Classification.partialTranspose Rm).PosSemidef
    rw [hPT_eq, hSm_pt]
    exact hSm_psd.mul_mul_conjTranspose_same Vc
  exact partialTraceRight_posSemidef_ppt_of_diag_blocks R hDiag

/-- **Universal Mediator-Local-Basis-`Z_A`-Diagonal PPT Theorem (`r2_typeI_medLocalZA_ppt`):**
Exact `A ↔ B` mirror of `r2_typeI_medLocalZB_ppt`. -/
theorem r2_typeI_medLocalZA_ppt {M : Type*} [Fintype M] [DecidableEq M]
    (R : CMatrix (Whole M) (Whole M)) (hR : R.PosSemidef)
    (hLocalZA : ∀ m : M, ∃ U : CMatrix Qubit Qubit, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 →
        ((Uᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * (Matrix.of (fun p1 p2 => R (p1, m) (p2, m))) *
          (U ⊗ₖ (1 : CMatrix Qubit Qubit))) (a1, b1) (a2, b2) = 0) :
    (Classification.partialTranspose (partialTraceRight R)).PosSemidef := by
  let Rs : CMatrix (Whole M) (Whole M) := swapWholeMatrix R
  have hRs_psd : Rs.PosSemidef := hR.submatrix (swapWholeEquiv M)
  have hLocalZBs : ∀ m : M, ∃ U : CMatrix Qubit Qubit, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ a1 a2 b1 b2 : Qubit, b1 ≠ b2 →
        (((1 : CMatrix Qubit Qubit) ⊗ₖ Uᴴ) * (Matrix.of (fun p1 p2 => Rs (p1, m) (p2, m))) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ U)) (a1, b1) (a2, b2) = 0 := by
    intro m
    obtain ⟨U, hU1, hU2, hDiag⟩ := hLocalZA m
    refine ⟨U, hU1, hU2, fun a1 a2 b1 b2 hb => ?_⟩
    have h := hDiag b1 b2 a1 a2 hb
    rw [← h]
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Rs, swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp (Equiv.prodComm Qubit Qubit)]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    · rw [← Equiv.sum_comp (Equiv.prodComm Qubit Qubit)]
      refine Finset.sum_congr rfl fun x _ => by simp [mul_comm]
    · simp [mul_comm]
  have hPTs := r2_typeI_medLocalZB_ppt Rs hRs_psd hLocalZBs
  have hRel : Classification.partialTranspose (partialTraceRight R) =
      (swapPathMatrix (Classification.partialTranspose (partialTraceRight Rs)))ᵀ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, partialTraceRight, swapPathMatrix, Rs, swapWholeMatrix,
      swapWholeEquiv, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [hRel]
  exact posSemidef_transpose_r2 _ (hPTs.submatrix (Equiv.prodComm Qubit Qubit))

/-- **Computational-Basis Monomial Circuit PPT Theorem (`r2_typeI_basisMono_circuit_ppt`):**
If every `A`-letter and every `B`-letter in `word` is `IsBasisMonoCol` on `ReachWord word m0`
(even with non-uniform `c0`!), then `localCircuit word * (ω ⊗ |m0⟩⟨m0|) * (localCircuit word)ᴴ`
is strictly diagonal on `Whole M`, hence `partialTraceRight` is diagonal and PPT! -/
theorem r2_typeI_basisMono_circuit_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hωZ_A : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0)
    (hωZ_B : ∀ a1 a2 b1 b2 : Qubit, b1 ≠ b2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0)
    (word : List (LocalLetter B)) (m0 : Qubit × B)
    (hMonoA : ∀ g, LocalLetter.siteA g ∈ word → ∀ i, ReachWord word m0 i → IsBasisMonoCol g i)
    (hMonoB : ∀ h, LocalLetter.siteB h ∈ word → ∀ i, ReachWord word m0 i → IsBasisMonoCol h i) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ))).PosSemidef := by
  have hCircConcat : ∀ (rest : List (LocalLetter B)) (l : LocalLetter B),
      localCircuit (rest ++ [l]) = l.toMatrix * localCircuit rest := by
    intro rest l
    induction rest with
    | nil => simp [localCircuit]
    | cons a s ih => simp [localCircuit, ih, Matrix.mul_assoc]
  have hStep : ∀ (sub : List (LocalLetter B)), (∀ l ∈ sub, l ∈ word) →
      let R := localCircuit sub * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit sub)ᴴ
      (∀ p1 p2 m1 m2, R (p1, m1) (p2, m2) ≠ 0 → ReachWord word m0 m1 ∧ ReachWord word m0 m2) ∧
      (∀ q1 q2 : Whole (Qubit × B), q1 ≠ q2 → R q1 q2 = 0) := by
    intro sub hSub
    induction sub using List.reverseRecOn with
    | nil =>
      simp only [localCircuit, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
        Matrix.kroneckerMap_apply, matUnit]
      refine ⟨fun p1 p2 m1 m2 hnz => ?_, fun ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩ hne => ?_⟩
      · have hm : m1 = m0 ∧ m2 = m0 := by by_contra h; exact hnz (by simp [h])
        exact ⟨hm.1 ▸ ReachWord.base, hm.2 ▸ ReachWord.base⟩
      · by_cases hm : m1 = m0 ∧ m2 = m0
        · rcases hm with ⟨rfl, rfl⟩
          by_cases ha : a1 = a2
          · subst ha
            have hb : b1 ≠ b2 := fun hb => hne (by subst hb; rfl)
            simp [hωZ_B a1 a1 b1 b2 hb]
          · simp [hωZ_A a1 a2 b1 b2 ha]
        · simp [hm]
    | append_singleton rest l ih =>
      have hRest := ih (fun x hx => hSub x (List.mem_append_left _ hx))
      have hl_mem : l ∈ word := hSub l (List.mem_append_right _ (List.mem_singleton_self l))
      let R := localCircuit rest * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit rest)ᴴ
      have hMulEq : localCircuit (rest ++ [l]) * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit (rest ++ [l]))ᴴ =
          l.toMatrix * R * l.toMatrixᴴ := by
        rw [hCircConcat]; simp only [Matrix.conjTranspose_mul, R, Matrix.mul_assoc]
      rw [hMulEq]
      have hDiagMul : ∀ (L : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (q1 q2 : Whole (Qubit × B)),
          (L * R * Lᴴ) q1 q2 = ∑ x : Whole (Qubit × B), L q1 x * R x x * star (L q2 x) := by
        intro L q1 q2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · intro y _ hy; rw [show R y x = 0 from hRest.2 y x hy, mul_zero]
        · intro h; exact (h (Finset.mem_univ x)).elim
      constructor
      · intro ⟨a1, b1⟩ ⟨a2, b2⟩ m1 m2 hnz
        rw [hDiagMul] at hnz
        obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        have h1 : l.toMatrix ((a1, b1), m1) x ≠ 0 := fun h => hx (by simp [h])
        have hRx : R x x ≠ 0 := fun h => hx (by simp [h])
        have h2 : l.toMatrix ((a2, b2), m2) x ≠ 0 := fun h => hx (by simp [h])
        have hReach := (hRest.1 x.1 x.1 x.2 x.2 hRx).1
        cases l with
        | siteA g =>
          have h1' : g (a1, m1) (x.1.1, x.2) ≠ 0 := by
            intro hz; apply h1
            change localLiftA g ((a1, b1), m1) ((x.1.1, x.1.2), x.2) = 0
            rw [localLiftA_apply, hz, mul_zero]
          have h2' : g (a2, m2) (x.1.1, x.2) ≠ 0 := by
            intro hz; apply h2
            change localLiftA g ((a2, b2), m2) ((x.1.1, x.1.2), x.2) = 0
            rw [localLiftA_apply, hz, mul_zero]
          exact ⟨ReachWord.stepA hReach hl_mem ⟨x.1.1, a1, Or.inl h1'⟩,
                 ReachWord.stepA hReach hl_mem ⟨x.1.1, a2, Or.inl h2'⟩⟩
        | siteB h =>
          have h1' : h (b1, m1) (x.1.2, x.2) ≠ 0 := by
            intro hz; apply h1
            change localLiftB h ((a1, b1), m1) ((x.1.1, x.1.2), x.2) = 0
            rw [localLiftB_apply, hz, mul_zero]
          have h2' : h (b2, m2) (x.1.2, x.2) ≠ 0 := by
            intro hz; apply h2
            change localLiftB h ((a2, b2), m2) ((x.1.1, x.1.2), x.2) = 0
            rw [localLiftB_apply, hz, mul_zero]
          exact ⟨ReachWord.stepB hReach hl_mem ⟨x.1.2, b1, Or.inl h1'⟩,
                 ReachWord.stepB hReach hl_mem ⟨x.1.2, b2, Or.inl h2'⟩⟩
      · intro ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩ hne
        rw [hDiagMul]
        apply Finset.sum_eq_zero; intro x _
        by_cases hRx : R x x = 0
        · simp [hRx]
        · have hReach := (hRest.1 x.1 x.1 x.2 x.2 hRx).1
          by_cases h1 : l.toMatrix ((a1, b1), m1) x = 0
          · simp [h1]
          · by_cases h2 : l.toMatrix ((a2, b2), m2) x = 0
            · simp [h2]
            · exfalso
              cases l with
              | siteA g =>
                have hb1 : b1 = x.1.2 := by
                  by_contra hb; apply h1
                  change localLiftA g ((a1, b1), m1) ((x.1.1, x.1.2), x.2) = 0
                  rw [localLiftA_apply, if_neg hb, zero_mul]
                have hb2 : b2 = x.1.2 := by
                  by_contra hb; apply h2
                  change localLiftA g ((a2, b2), m2) ((x.1.1, x.1.2), x.2) = 0
                  rw [localLiftA_apply, if_neg hb, zero_mul]
                have h1' : g (a1, m1) (x.1.1, x.2) ≠ 0 := by
                  intro hz; apply h1
                  change localLiftA g ((a1, b1), m1) ((x.1.1, x.1.2), x.2) = 0
                  rw [localLiftA_apply, hz, mul_zero]
                have h2' : g (a2, m2) (x.1.1, x.2) ≠ 0 := by
                  intro hz; apply h2
                  change localLiftA g ((a2, b2), m2) ((x.1.1, x.1.2), x.2) = 0
                  rw [localLiftA_apply, hz, mul_zero]
                obtain ⟨c0, c1, k0, k1, φ0, φ1, _, _, _, h0, h1g⟩ := hMonoA g hl_mem x.2 hReach
                have hx_cases : x.1.1 = 0 ∨ x.1.1 = 1 := by
                  rcases x.1.1 with ⟨v, hv⟩; interval_cases v <;> [left; right] <;> rfl
                rcases hx_cases with hx0 | hx1
                · rw [hx0] at h1' h2'
                  have p1 : a1 = c0 ∧ m1 = k0 := by by_contra h; exact h1' (by rw [h0, if_neg h])
                  have p2 : a2 = c0 ∧ m2 = k0 := by by_contra h; exact h2' (by rw [h0, if_neg h])
                  exact hne (Prod.ext (Prod.ext (p1.1.trans p2.1.symm) (hb1.trans hb2.symm)) (p1.2.trans p2.2.symm))
                · rw [hx1] at h1' h2'
                  have p1 : a1 = c1 ∧ m1 = k1 := by by_contra h; exact h1' (by rw [h1g, if_neg h])
                  have p2 : a2 = c1 ∧ m2 = k1 := by by_contra h; exact h2' (by rw [h1g, if_neg h])
                  exact hne (Prod.ext (Prod.ext (p1.1.trans p2.1.symm) (hb1.trans hb2.symm)) (p1.2.trans p2.2.symm))
              | siteB h =>
                have ha1 : a1 = x.1.1 := by
                  by_contra ha; apply h1
                  change localLiftB h ((a1, b1), m1) ((x.1.1, x.1.2), x.2) = 0
                  rw [localLiftB_apply, if_neg ha, zero_mul]
                have ha2 : a2 = x.1.1 := by
                  by_contra ha; apply h2
                  change localLiftB h ((a2, b2), m2) ((x.1.1, x.1.2), x.2) = 0
                  rw [localLiftB_apply, if_neg ha, zero_mul]
                have h1' : h (b1, m1) (x.1.2, x.2) ≠ 0 := by
                  intro hz; apply h1
                  change localLiftB h ((a1, b1), m1) ((x.1.1, x.1.2), x.2) = 0
                  rw [localLiftB_apply, hz, mul_zero]
                have h2' : h (b2, m2) (x.1.2, x.2) ≠ 0 := by
                  intro hz; apply h2
                  change localLiftB h ((a2, b2), m2) ((x.1.1, x.1.2), x.2) = 0
                  rw [localLiftB_apply, hz, mul_zero]
                obtain ⟨c0, c1, k0, k1, φ0, φ1, _, _, _, h0, h1h⟩ := hMonoB h hl_mem x.2 hReach
                have hx_cases : x.1.2 = 0 ∨ x.1.2 = 1 := by
                  rcases x.1.2 with ⟨v, hv⟩; interval_cases v <;> [left; right] <;> rfl
                rcases hx_cases with hx0 | hx1
                · rw [hx0] at h1' h2'
                  have p1 : b1 = c0 ∧ m1 = k0 := by by_contra hc; exact h1' (by rw [h0, if_neg hc])
                  have p2 : b2 = c0 ∧ m2 = k0 := by by_contra hc; exact h2' (by rw [h0, if_neg hc])
                  exact hne (Prod.ext (Prod.ext (ha1.trans ha2.symm) (p1.1.trans p2.1.symm)) (p1.2.trans p2.2.symm))
                · rw [hx1] at h1' h2'
                  have p1 : b1 = c1 ∧ m1 = k1 := by by_contra hc; exact h1' (by rw [h1h, if_neg hc])
                  have p2 : b2 = c1 ∧ m2 = k1 := by by_contra hc; exact h2' (by rw [h1h, if_neg hc])
                  exact hne (Prod.ext (Prod.ext (ha1.trans ha2.symm) (p1.1.trans p2.1.symm)) (p1.2.trans p2.2.symm))
  have hFinal := (hStep word (fun _ h => h)).2
  have hMatUnitPSD : (matUnit m0 m0 : CMatrix (Qubit × B) (Qubit × B)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian]; ext r s; by_cases h1 : r = m0 <;> by_cases h2 : s = m0 <;> simp [matUnit, h1, h2],
      fun x => ?_⟩
    have hEq : star x ⬝ᵥ (matUnit m0 m0).mulVec x = star (x m0) * x m0 := by
      simp only [dotProduct, Matrix.mulVec, matUnit, Pi.star_apply]
      rw [Finset.sum_eq_single m0]
      · simp [Finset.sum_ite_eq']
      · intro m _ hm; simp [hm]
      · intro h; exact (h (Finset.mem_univ m0)).elim
    rw [hEq, mul_comm, Complex.star_def, Complex.mul_conj, Complex.nonneg_iff]
    exact ⟨by simp [Complex.normSq_nonneg], by simp⟩
  have hR_psd : (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ).PosSemidef :=
    (ctx.ω.positive.kronecker hMatUnitPSD).mul_mul_conjTranspose_same _
  apply r2_typeI_medLocalZB_ppt _ hR_psd
  intro m
  refine ⟨1, by simp, by simp, fun a1 a2 b1 b2 hb => ?_⟩
  have hId : ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)ᴴ) *
      (Matrix.of (fun p1 p2 => (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ) (p1, m) (p2, m))) *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) =
      Matrix.of (fun p1 p2 => (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ) (p1, m) (p2, m)) := by
    rw [Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  rw [hId]
  exact hFinal ((a1, b1), m) ((a2, b2), m) (fun h => hb (congrArg (fun q => q.1.2) h))

/-- **Universal `IsProdCol ↔ IsMonomialCol` Rigidity (`r2_typeI_prodCol_iff_mono`):**
Under Diagonal B1 literal population annihilation (`gᴴ`), EVERY `IsProdCol g i` of ANY one-site gate
`localLiftA g ∈ ctx.G` (when `reducedA ω` is diagonal `diag(p, 1 - p)`) is `IsMonomialCol g i`!
Hence ZERO non-monomial `IsProdCol` (such as `I_A ⊗ H_M`) can exist! -/
theorem r2_typeI_prodCol_iff_mono {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (p : ℝ) (hRedA : reducedA ctx.ω.matrix = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)])
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (i : Qubit × B) :
    IsProdCol g i ↔ IsMonomialCol g i := by
  refine ⟨fun hProd => ?_, isMonomialCol_implies_isProdCol⟩
  rcases hProd with ⟨U, v, hU1, hU2, hv_norm, hgv⟩
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [HeadlineShadowGQuantumB1.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hPopAdj := (oneSiteA_b1_of_slice ctx hB1 gᴴ hgAdj).2
  have hv_single : ∀ k1 k2 : Qubit × B, k1 ≠ k2 → v k1 = 0 ∨ v k2 = 0 := by
    intro k1 k2 hk12
    have hPop := hPopAdj k1 k2 i hk12
    rw [hRedA] at hPop
    have hVal : partialTraceLeftQ (gᴴ * (Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] ⊗ₖ matUnit k1 k2) * (gᴴ)ᴴ) i i =
        (star (v k1) * v k2) * ((p : ℂ) * (star (U 0 0) * U 0 0 + star (U 0 1) * U 0 1) +
          ((1 - p : ℝ) : ℂ) * (star (U 1 0) * U 1 0 + star (U 1 1) * U 1 1)) := by
      simp only [partialTraceLeftQ, Matrix.conjTranspose_conjTranspose, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit, Matrix.diagonal_apply]
      have hTerm : ∀ a : Qubit,
          (∑ x : Qubit × (Qubit × B), (∑ y : Qubit × (Qubit × B),
            star (g y (a, i)) * ((if y.1 = x.1 then (![(p : ℂ), ((1 - p : ℝ) : ℂ)] y.1) else 0) *
              (if y.2 = k1 ∧ x.2 = k2 then 1 else 0))) * g x (a, i)) =
          (star (v k1) * v k2) * ((p : ℂ) * (star (U 0 a) * U 0 a) +
            ((1 - p : ℝ) : ℂ) * (star (U 1 a) * U 1 a)) := by
        intro a
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k2]
        · rw [Fin.sum_univ_two]
          have hSub : ∀ c : Qubit,
              (∑ y : Qubit × (Qubit × B), star (g y (a, i)) *
                ((if y.1 = c then (![(p : ℂ), ((1 - p : ℝ) : ℂ)] y.1) else 0) *
                  (if y.2 = k1 ∧ k2 = k2 then 1 else 0))) =
              star (U c a * v k1) * (![(p : ℂ), ((1 - p : ℝ) : ℂ)] c) := by
            intro c
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k1]
            · rw [Finset.sum_eq_single c]
              · simp [hgv]
              · intro c' _ hc'; simp [hc']
              · intro h; exact (h (Finset.mem_univ c)).elim
            · intro mx _ hmx; apply Finset.sum_eq_zero; intro c' _; simp [hmx]
            · intro h; exact (h (Finset.mem_univ k1)).elim
          change (∑ y : Qubit × (Qubit × B), star (g y (a, i)) *
              ((if y.1 = 0 then (![(p : ℂ), ((1 - p : ℝ) : ℂ)] y.1) else 0) *
                (if y.2 = k1 ∧ k2 = k2 then 1 else 0))) * g (0, k2) (a, i) +
            (∑ y : Qubit × (Qubit × B), star (g y (a, i)) *
              ((if y.1 = 1 then (![(p : ℂ), ((1 - p : ℝ) : ℂ)] y.1) else 0) *
                (if y.2 = k1 ∧ k2 = k2 then 1 else 0))) * g (1, k2) (a, i) = _
          rw [hSub 0, hSub 1, hgv a 0 k2, hgv a 1 k2]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_mul']
          ring
        · intro mx _ hmx; apply Finset.sum_eq_zero; intro c _
          have h0' : (∑ y : Qubit × (Qubit × B), star (g y (a, i)) *
              ((if y.1 = c then (![(p : ℂ), ((1 - p : ℝ) : ℂ)] y.1) else 0) *
                (if y.2 = k1 ∧ mx = k2 then 1 else 0))) = 0 :=
            Finset.sum_eq_zero fun y _ => by simp [hmx]
          rw [h0', zero_mul]
        · intro h; exact (h (Finset.mem_univ k2)).elim
      rw [Fin.sum_univ_two, hTerm 0, hTerm 1]
      ring
    rw [hVal] at hPop
    have hRow0 : star (U 0 0) * U 0 0 + star (U 0 1) * U 0 1 = 1 := by
      have h := congrFun (congrFun hU2 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h
      linear_combination h
    have hRow1 : star (U 1 0) * U 1 0 + star (U 1 1) * U 1 1 = 1 := by
      have h := congrFun (congrFun hU2 1) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h
      linear_combination h
    rw [hRow0, hRow1, mul_one, mul_one] at hPop
    have hSum1 : (p : ℂ) + ((1 - p : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add]; simp
    rw [hSum1, mul_one] at hPop
    rcases mul_eq_zero.mp hPop with h1' | h2'
    · exact Or.inl (star_eq_zero.mp h1')
    · exact Or.inr h2'
  obtain ⟨m', _, hm'⟩ : ∃ m' ∈ (Finset.univ : Finset (Qubit × B)), star (v m') * v m' ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero; rw [hv_norm]; exact one_ne_zero
  have hvm'_ne : v m' ≠ 0 := fun hz => hm' (by simp [hz])
  have hZero : ∀ k, k ≠ m' → v k = 0 := fun k hk => (hv_single k m' hk).resolve_right hvm'_ne
  have hvm'_norm : star (v m') * v m' = 1 := by
    rw [← hv_norm, Finset.sum_eq_single m']
    · intro k _ hk; simp [hZero k hk]
    · intro h; exact (h (Finset.mem_univ m')).elim
  let W : CMatrix Qubit Qubit := (v m') • U
  have hW1 : Wᴴ * W = 1 := by
    have hMul : Wᴴ * W = (star (v m') * v m') • (Uᴴ * U) := by
      simp only [W, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    rw [hMul, hvm'_norm, one_smul, hU1]
  refine ⟨m', W, hW1, mul_eq_one_comm.mp hW1, fun a c m => ?_⟩
  rw [hgv]
  by_cases hm : m = m'
  · subst hm; simp [W, mul_comm]
  · simp [hm, hZero m hm]

/-- **`IsBasisMonoCol` on `A` + `IsMonomialCol` on `B` PPT Theorem (`r2_typeI_basisMonoA_monoB_ppt`):**
Requires NO uniform `c0` on `A` and allows arbitrary `2 × 2` unitaries `U_B` on `B`!
Maintains `M`-diagonality (`m1 ≠ m2 → R = 0`) AND `Z_A`-diagonality (`a1 ≠ a2 → R = 0`). -/
theorem r2_typeI_basisMonoA_monoB_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hωZ_A : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0)
    (word : List (LocalLetter B)) (m0 : Qubit × B)
    (hMonoA : ∀ g, LocalLetter.siteA g ∈ word → ∀ i, ReachWord word m0 i → IsBasisMonoCol g i)
    (hMonoB : ∀ h, LocalLetter.siteB h ∈ word → ∀ i, ReachWord word m0 i → IsMonomialCol h i) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ))).PosSemidef := by
  have hCircConcat : ∀ (rest : List (LocalLetter B)) (l : LocalLetter B),
      localCircuit (rest ++ [l]) = l.toMatrix * localCircuit rest := by
    intro rest l
    induction rest with
    | nil => simp [localCircuit]
    | cons a s ih => simp [localCircuit, ih, Matrix.mul_assoc]
  have hStep : ∀ (sub : List (LocalLetter B)), (∀ l ∈ sub, l ∈ word) →
      let R := localCircuit sub * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit sub)ᴴ
      (∀ p1 p2 m1 m2, R (p1, m1) (p2, m2) ≠ 0 → ReachWord word m0 m1 ∧ ReachWord word m0 m2) ∧
      (∀ a1 b1 m1 a2 b2 m2, (m1 ≠ m2 ∨ a1 ≠ a2) → R ((a1, b1), m1) ((a2, b2), m2) = 0) := by
    intro sub hSub
    induction sub using List.reverseRecOn with
    | nil =>
      simp only [localCircuit, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
        Matrix.kroneckerMap_apply, matUnit]
      refine ⟨fun p1 p2 m1 m2 hnz => ?_, fun a1 b1 m1 a2 b2 m2 hor => ?_⟩
      · have hm : m1 = m0 ∧ m2 = m0 := by by_contra h; exact hnz (by simp [h])
        exact ⟨hm.1 ▸ ReachWord.base, hm.2 ▸ ReachWord.base⟩
      · rcases hor with hm | ha
        · by_cases h1 : m1 = m0 ∧ m2 = m0
          · exact absurd (h1.1.trans h1.2.symm) hm
          · simp [h1]
        · simp [hωZ_A a1 a2 b1 b2 ha]
    | append_singleton rest l ih =>
      have hRest := ih (fun x hx => hSub x (List.mem_append_left _ hx))
      have hl_mem : l ∈ word := hSub l (List.mem_append_right _ (List.mem_singleton_self l))
      let R := localCircuit rest * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit rest)ᴴ
      have hMulEq : localCircuit (rest ++ [l]) * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit (rest ++ [l]))ᴴ =
          l.toMatrix * R * l.toMatrixᴴ := by
        rw [hCircConcat]; simp only [Matrix.conjTranspose_mul, R, Matrix.mul_assoc]
      rw [hMulEq]
      -- Since `R` is `(A, M)`-diagonal (`m1 ≠ m2 ∨ a1 ≠ a2 → R = 0`), simplify `(L * R * Lᴴ)`!
      cases l with
      | siteA g =>
        have hEntry : ∀ a1 b1 m1 a2 b2 m2,
            (localLiftA g * R * (localLiftA g)ᴴ) ((a1, b1), m1) ((a2, b2), m2) =
            ∑ x : Qubit × (Qubit × B), g (a1, m1) x * R ((x.1, b1), x.2) ((x.1, b2), x.2) * star (g (a2, m2) x) := by
          intro a1 b1 m1 a2 b2 m2
          have hLHS : (localLiftA g * R * (localLiftA g)ᴴ) ((a1, b1), m1) ((a2, b2), m2) =
              ∑ y : Whole (Qubit × B), (∑ x : Whole (Qubit × B),
                localLiftA g ((a1, b1), m1) x * R x y) * star (localLiftA g ((a2, b2), m2) y) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [hLHS, Fintype.sum_prod_type, Fintype.sum_prod_type]
          trans (∑ y1 : Qubit, ∑ y2 : Qubit × B,
              g (a1, m1) (y1, y2) * R ((y1, b1), y2) ((y1, b2), y2) * star (g (a2, m2) (y1, y2)))
          · refine Finset.sum_congr rfl fun y1 _ => ?_
            rw [Finset.sum_eq_single b2]
            · refine Finset.sum_congr rfl fun y2 _ => ?_
              rw [localLiftA_apply, if_pos rfl, one_mul]
              congr 1
              rw [Finset.sum_eq_single ((y1, b1), y2)]
              · rw [localLiftA_apply, if_pos rfl, one_mul]
              · intro x _ hx
                by_cases hxb : x.1.2 = b1
                · have hne : x.2 ≠ y2 ∨ x.1.1 ≠ y1 := by
                    by_contra h; push_neg at h
                    exact hx (Prod.ext (Prod.ext h.2 hxb) h.1)
                  have hR0 : R x ((y1, b2), y2) = 0 := by
                    change R ((x.1.1, x.1.2), x.2) ((y1, b2), y2) = 0
                    exact hRest.2 x.1.1 x.1.2 x.2 y1 b2 y2 hne
                  rw [hR0, mul_zero]
                · rw [localLiftA_apply, if_neg (Ne.symm hxb), zero_mul, zero_mul]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro by_ _ hby; apply Finset.sum_eq_zero; intro y2 _
              rw [localLiftA_apply, if_neg (Ne.symm hby), zero_mul, star_zero, mul_zero]
            · intro h; exact (h (Finset.mem_univ b2)).elim
          · rw [Fintype.sum_prod_type]
        constructor
        · intro ⟨a1, b1⟩ ⟨a2, b2⟩ m1 m2 hnz
          change (localLiftA g * R * (localLiftA g)ᴴ) ((a1, b1), m1) ((a2, b2), m2) ≠ 0 at hnz
          rw [hEntry] at hnz
          obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          have h1 : g (a1, m1) x ≠ 0 := fun h => hx (by simp [h])
          have hRnz : R ((x.1, b1), x.2) ((x.1, b2), x.2) ≠ 0 := fun h => hx (by simp [h])
          have h2 : g (a2, m2) x ≠ 0 := fun h => hx (by simp [h])
          have hReach := (hRest.1 _ _ _ _ hRnz).1
          exact ⟨ReachWord.stepA hReach hl_mem ⟨x.1, a1, Or.inl h1⟩,
                 ReachWord.stepA hReach hl_mem ⟨x.1, a2, Or.inl h2⟩⟩
        · intro a1 b1 m1 a2 b2 m2 hor
          change (localLiftA g * R * (localLiftA g)ᴴ) ((a1, b1), m1) ((a2, b2), m2) = 0
          rw [hEntry]
          apply Finset.sum_eq_zero; intro x _
          by_cases hR0 : R ((x.1, b1), x.2) ((x.1, b2), x.2) = 0
          · simp [hR0]
          · have hReach := (hRest.1 _ _ _ _ hR0).1
            by_cases h1 : g (a1, m1) x = 0
            · simp [h1]
            · by_cases h2 : g (a2, m2) x = 0
              · simp [h2]
              · exfalso
                obtain ⟨c0, c1, k0, k1, φ0, φ1, _, _, _, h0g, h1g⟩ := hMonoA g hl_mem x.2 hReach
                have hx_cases : x.1 = 0 ∨ x.1 = 1 := by
                  rcases x.1 with ⟨v, hv⟩; interval_cases v <;> [left; right] <;> rfl
                rcases hx_cases with hx0 | hx1
                · have h1' : g (a1, m1) (0, x.2) ≠ 0 := by rwa [← hx0]
                  have h2' : g (a2, m2) (0, x.2) ≠ 0 := by rwa [← hx0]
                  have p1 : a1 = c0 ∧ m1 = k0 := by by_contra h; exact h1' (by rw [h0g, if_neg h])
                  have p2 : a2 = c0 ∧ m2 = k0 := by by_contra h; exact h2' (by rw [h0g, if_neg h])
                  rcases hor with hm | ha
                  · exact hm (p1.2.trans p2.2.symm)
                  · exact ha (p1.1.trans p2.1.symm)
                · have h1' : g (a1, m1) (1, x.2) ≠ 0 := by rwa [← hx1]
                  have h2' : g (a2, m2) (1, x.2) ≠ 0 := by rwa [← hx1]
                  have p1 : a1 = c1 ∧ m1 = k1 := by by_contra h; exact h1' (by rw [h1g, if_neg h])
                  have p2 : a2 = c1 ∧ m2 = k1 := by by_contra h; exact h2' (by rw [h1g, if_neg h])
                  rcases hor with hm | ha
                  · exact hm (p1.2.trans p2.2.symm)
                  · exact ha (p1.1.trans p2.1.symm)
      | siteB h =>
        have hEntry : ∀ a1 b1 m1 a2 b2 m2,
            (localLiftB h * R * (localLiftB h)ᴴ) ((a1, b1), m1) ((a2, b2), m2) =
            ∑ m : Qubit × B, ∑ x1 : Qubit, ∑ y1 : Qubit,
              h (b1, m1) (x1, m) * R ((a1, x1), m) ((a2, y1), m) * star (h (b2, m2) (y1, m)) := by
          intro a1 b1 m1 a2 b2 m2
          have hLHS : (localLiftB h * R * (localLiftB h)ᴴ) ((a1, b1), m1) ((a2, b2), m2) =
              ∑ y : Whole (Qubit × B), (∑ x : Whole (Qubit × B),
                localLiftB h ((a1, b1), m1) x * R x y) * star (localLiftB h ((a2, b2), m2) y) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [hLHS, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a2]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            trans (∑ y1 : Qubit, ∑ x1 : Qubit,
                h (b1, m1) (x1, m) * R ((a1, x1), m) ((a2, y1), m) * star (h (b2, m2) (y1, m)))
            · refine Finset.sum_congr rfl fun y1 _ => ?_
              rw [localLiftB_apply, if_pos rfl, one_mul, ← Finset.sum_mul]
              congr 1
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a1]
              · rw [Finset.sum_comm, Finset.sum_eq_single m]
                · refine Finset.sum_congr rfl fun x1 _ => by rw [localLiftB_apply, if_pos rfl, one_mul]
                · intro mx _ hmx; apply Finset.sum_eq_zero; intro x1 _
                  have hR0 : R ((a1, x1), mx) ((a2, y1), m) = 0 := hRest.2 a1 x1 mx a2 y1 m (Or.inl hmx)
                  rw [hR0, mul_zero]
                · intro h0; exact (h0 (Finset.mem_univ m)).elim
              · intro ax _ hax; apply Finset.sum_eq_zero; intro x1 _; apply Finset.sum_eq_zero; intro mx _
                rw [localLiftB_apply, if_neg (Ne.symm hax), zero_mul, zero_mul]
              · intro h0; exact (h0 (Finset.mem_univ a1)).elim
            · exact Finset.sum_comm
          · intro ay _ hay; apply Finset.sum_eq_zero; intro y1 _; apply Finset.sum_eq_zero; intro m _
            rw [localLiftB_apply, if_neg (Ne.symm hay), zero_mul, star_zero, mul_zero]
          · intro h0; exact (h0 (Finset.mem_univ a2)).elim
        constructor
        · intro ⟨a1, b1⟩ ⟨a2, b2⟩ m1 m2 hnz
          change (localLiftB h * R * (localLiftB h)ᴴ) ((a1, b1), m1) ((a2, b2), m2) ≠ 0 at hnz
          rw [hEntry] at hnz
          obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          obtain ⟨x1, _, hx1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
          obtain ⟨y1, _, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx1
          have h1 : h (b1, m1) (x1, m) ≠ 0 := fun h0 => hxy (by simp [h0])
          have hRnz : R ((a1, x1), m) ((a2, y1), m) ≠ 0 := fun h0 => hxy (by simp [h0])
          have h2 : h (b2, m2) (y1, m) ≠ 0 := fun h0 => hxy (by simp [h0])
          have hReach := (hRest.1 _ _ _ _ hRnz).1
          exact ⟨ReachWord.stepB hReach hl_mem ⟨x1, b1, Or.inl h1⟩,
                 ReachWord.stepB hReach hl_mem ⟨y1, b2, Or.inl h2⟩⟩
        · intro a1 b1 m1 a2 b2 m2 hor
          change (localLiftB h * R * (localLiftB h)ᴴ) ((a1, b1), m1) ((a2, b2), m2) = 0
          rw [hEntry]
          apply Finset.sum_eq_zero; intro m _
          apply Finset.sum_eq_zero; intro x1 _
          apply Finset.sum_eq_zero; intro y1 _
          rcases hor with hm | ha
          · by_cases hR0 : R ((a1, x1), m) ((a2, y1), m) = 0
            · simp [hR0]
            · have hReach := (hRest.1 _ _ _ _ hR0).1
              obtain ⟨m', W, _, _, hhCol⟩ := hMonoB h hl_mem m hReach
              by_cases h1 : m1 = m'
              · have h2 : m2 ≠ m' := fun h2 => hm (h1.trans h2.symm)
                rw [hhCol y1 b2 m2, if_neg h2, star_zero, mul_zero]
              · rw [hhCol x1 b1 m1, if_neg h1, zero_mul, zero_mul]
          · dsimp only [R]
            rw [hRest.2 a1 x1 m a2 y1 m (Or.inr ha), mul_zero, zero_mul]
  have hFinal := (hStep word (fun _ h => h)).2
  have hMatUnitPSD : (matUnit m0 m0 : CMatrix (Qubit × B) (Qubit × B)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian]; ext r s; by_cases h1 : r = m0 <;> by_cases h2 : s = m0 <;> simp [matUnit, h1, h2],
      fun x => ?_⟩
    have hEq : star x ⬝ᵥ (matUnit m0 m0).mulVec x = star (x m0) * x m0 := by
      simp only [dotProduct, Matrix.mulVec, matUnit, Pi.star_apply]
      rw [Finset.sum_eq_single m0]
      · simp [Finset.sum_ite_eq']
      · intro m _ hm; simp [hm]
      · intro h; exact (h (Finset.mem_univ m0)).elim
    rw [hEq, mul_comm, Complex.star_def, Complex.mul_conj, Complex.nonneg_iff]
    exact ⟨by simp [Complex.normSq_nonneg], by simp⟩
  have hR_psd : (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ).PosSemidef :=
    (ctx.ω.positive.kronecker hMatUnitPSD).mul_mul_conjTranspose_same _
  apply r2_typeI_medLocalZA_ppt _ hR_psd
  intro m
  refine ⟨1, by simp, by simp, fun a1 a2 b1 b2 ha => ?_⟩
  have hId : ((1 : CMatrix Qubit Qubit)ᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) *
      (Matrix.of (fun p1 p2 => (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ) (p1, m) (p2, m))) *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) =
      Matrix.of (fun p1 p2 => (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ) (p1, m) (p2, m)) := by
    rw [Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  rw [hId]
  exact hFinal a1 b1 m a2 b2 m (Or.inr ha)

/-- **`IsMonomialCol` on `A` + `IsBasisMonoCol` on `B` PPT Theorem (`r2_typeI_monoA_basisMonoB_ppt`):**
Exact `ctx.swap` mirror of `r2_typeI_basisMonoA_monoB_ppt`. -/
theorem r2_typeI_monoA_basisMonoB_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hωZ_B : ∀ a1 a2 b1 b2 : Qubit, b1 ≠ b2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0)
    (word : List (LocalLetter B)) (m0 : Qubit × B)
    (hMonoA : ∀ g, LocalLetter.siteA g ∈ word → ∀ i, ReachWord word m0 i → IsMonomialCol g i)
    (hMonoB : ∀ h, LocalLetter.siteB h ∈ word → ∀ i, ReachWord word m0 i → IsBasisMonoCol h i) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ))).PosSemidef := by
  let wordS := word.map swapLocalLetter
  have hωZ_As : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.swap.ω.matrix (a1, b1) (a2, b2) = 0 :=
    fun a1 a2 b1 b2 ha => hωZ_B b1 b2 a1 a2 ha
  have hMonoAs : ∀ g, LocalLetter.siteA g ∈ wordS → ∀ i, ReachWord wordS m0 i → IsBasisMonoCol g i := by
    intro g hg i hi
    obtain ⟨l, hl, heq⟩ := List.mem_map.mp hg
    cases l with
    | siteA _ => simp [swapLocalLetter] at heq
    | siteB h => simp [swapLocalLetter] at heq; subst heq; exact hMonoB h hl i ((reachWord_swap_iff word m0 i).mp hi)
  have hMonoBs : ∀ h, LocalLetter.siteB h ∈ wordS → ∀ i, ReachWord wordS m0 i → IsMonomialCol h i := by
    intro h hh i hi
    obtain ⟨l, hl, heq⟩ := List.mem_map.mp hh
    cases l with
    | siteA g => simp [swapLocalLetter] at heq; subst heq; exact hMonoA g hl i ((reachWord_swap_iff word m0 i).mp hi)
    | siteB _ => simp [swapLocalLetter] at heq
  have hPTs := r2_typeI_basisMonoA_monoB_ppt ctx.swap hωZ_As wordS m0 hMonoAs hMonoBs
  have hSwapOut : partialTraceRight (localCircuit wordS * (ctx.swap.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit wordS)ᴴ) =
      swapPathMatrix (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ)) := by
    have hW : localCircuit wordS = swapWholeMatrix (localCircuit word) := (swapWholeMatrix_localCircuit word).symm
    have hKr : ctx.swap.ω.matrix ⊗ₖ matUnit m0 m0 = swapWholeMatrix (ctx.ω.matrix ⊗ₖ matUnit m0 m0) := rfl
    rw [hW, hKr, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
  have hRel : Classification.partialTranspose
        (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ)) =
      (swapPathMatrix (Classification.partialTranspose
        (partialTraceRight (localCircuit wordS * (ctx.swap.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit wordS)ᴴ))))ᵀ := by
    rw [hSwapOut]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, swapPathMatrix, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [hRel]
  exact posSemidef_transpose_r2 _ (hPTs.submatrix (Equiv.prodComm Qubit Qubit))

/-- **Exact `IsTypeZCol` Support `≤ 2` Classification (`r2_typeI_typeZCol_dichotomy`):**
Under Diagonal B1 literal population annihilation (`gᴴ`), EVERY `IsTypeZCol g i` (`0 < p < 1`)
is EITHER `IsBasisMonoCol g i` (`|supp(v0)| = |supp(v1)| = 1`) OR a strict 2-mediator `TypeZ` split
(`∃ c0 c1 k1 k2, c0 ≠ c1 ∧ k1 ≠ k2 ∧ supp(v0) = supp(v1) = {k1, k2}`)! -/
theorem r2_typeI_typeZCol_dichotomy {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hRedA : reducedA ctx.ω.matrix = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)])
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (i : Qubit × B) (hZ : IsTypeZCol g i) :
    IsBasisMonoCol g i ∨
    ∃ (c0 c1 : Qubit) (k1 k2 : Qubit × B),
      c0 ≠ c1 ∧ k1 ≠ k2 ∧
      g (c0, k1) (0, i) ≠ 0 ∧ g (c0, k2) (0, i) ≠ 0 ∧
      g (c1, k1) (1, i) ≠ 0 ∧ g (c1, k2) (1, i) ≠ 0 ∧
      (∀ c m, g (c, m) (0, i) ≠ 0 → c = c0 ∧ (m = k1 ∨ m = k2)) ∧
      (∀ c m, g (c, m) (1, i) ≠ 0 → c = c1 ∧ (m = k1 ∨ m = k2)) := by
  rcases hZ with ⟨c0, c1, hc01, h0, h1⟩
  have hgU := localLiftA_unitary g (ctx.hG_unit _ hg).1
  let v0 : (Qubit × B) → ℂ := fun k => g (c0, k) (0, i)
  let v1 : (Qubit × B) → ℂ := fun k => g (c1, k) (1, i)
  have hv0_norm : ∑ k : Qubit × B, star (v0 k) * v0 k = 1 := by
    have h := congrFun (congrFun hgU.2 (0, i)) (0, i)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_prod_type, Finset.sum_eq_single c0] at h
    · simpa [Matrix.conjTranspose_apply, v0] using h
    · intro c _ hc; apply Finset.sum_eq_zero; intro k _
      have hz : g (c, k) (0, i) = 0 := by by_contra hne; exact hc (h0 c k hne)
      rw [Matrix.conjTranspose_apply, hz, star_zero, zero_mul]
    · intro h0'; exact (h0' (Finset.mem_univ c0)).elim
  have hv1_norm : ∑ k : Qubit × B, star (v1 k) * v1 k = 1 := by
    have h := congrFun (congrFun hgU.2 (1, i)) (1, i)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_prod_type, Finset.sum_eq_single c1] at h
    · simpa [Matrix.conjTranspose_apply, v1] using h
    · intro c _ hc; apply Finset.sum_eq_zero; intro k _
      have hz : g (c, k) (1, i) = 0 := by by_contra hne; exact hc (h1 c k hne)
      rw [Matrix.conjTranspose_apply, hz, star_zero, zero_mul]
    · intro h0'; exact (h0' (Finset.mem_univ c1)).elim
  -- Population annihilation of `gᴴ` on any `k1 ≠ k2`: `p_{c0} * star (v0 k1) * v0 k2 + p_{c1} * star (v1 k1) * v1 k2 = 0`!
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [HeadlineShadowGQuantumB1.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hPopAdj := (oneSiteA_b1_of_slice ctx hB1 gᴴ hgAdj).2
  let pc : Qubit → ℝ := fun c => if c = 0 then p else 1 - p
  have hpc_pos : ∀ c, 0 < pc c := fun c => by
    fin_cases c
    · simp [pc, hp0]
    · simp [pc]; linarith
  have hPopEq : ∀ k1 k2 : Qubit × B, k1 ≠ k2 →
      (pc c0 : ℂ) * (star (v0 k1) * v0 k2) + (pc c1 : ℂ) * (star (v1 k1) * v1 k2) = 0 := by
    intro k1 k2 hk12
    have hPop := hPopAdj k1 k2 i hk12
    rw [hRedA] at hPop
    have hVal : partialTraceLeftQ (gᴴ * (Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] ⊗ₖ matUnit k1 k2) * (gᴴ)ᴴ) i i =
        (pc c0 : ℂ) * (star (v0 k1) * v0 k2) + (pc c1 : ℂ) * (star (v1 k1) * v1 k2) := by
      simp only [partialTraceLeftQ, Matrix.conjTranspose_conjTranspose, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, matUnit, Matrix.diagonal_apply]
      rw [Fin.sum_univ_two]
      have hTerm : ∀ (a ca : Qubit) (va : (Qubit × B) → ℂ),
          (∀ c m, g (c, m) (a, i) ≠ 0 → c = ca) → (∀ k, g (ca, k) (a, i) = va k) →
          (∑ x : Qubit × (Qubit × B), (∑ y : Qubit × (Qubit × B),
            star (g y (a, i)) * ((if y.1 = x.1 then (![(p : ℂ), ((1 - p : ℝ) : ℂ)] y.1) else 0) *
              (if y.2 = k1 ∧ x.2 = k2 then 1 else 0))) * g x (a, i)) =
          (pc ca : ℂ) * (star (va k1) * va k2) := by
        intro a ca va ha hveq
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k2]
        · rw [Finset.sum_eq_single ca]
          · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k1]
            · rw [Finset.sum_eq_single ca]
              · have hD : ![(p : ℂ), ((1 - p : ℝ) : ℂ)] ca = (pc ca : ℂ) := by
                  fin_cases ca <;> simp [pc]
                simp only [ite_true, and_self, mul_one, hveq, hD]
                ring
              · intro c _ hc; simp [hc]
              · intro h; exact (h (Finset.mem_univ ca)).elim
            · intro mx _ hmx; apply Finset.sum_eq_zero; intro c _; simp [hmx]
            · intro h; exact (h (Finset.mem_univ k1)).elim
          · intro c _ hc
            have hz : g (c, k2) (a, i) = 0 := by by_contra hne; exact hc (ha c k2 hne)
            rw [hz, mul_zero]
          · intro h; exact (h (Finset.mem_univ ca)).elim
        · intro mx _ hmx; apply Finset.sum_eq_zero; intro c _
          have h0' : (∑ y : Qubit × (Qubit × B), star (g y (a, i)) *
              ((if y.1 = c then (![(p : ℂ), ((1 - p : ℝ) : ℂ)] y.1) else 0) *
                (if y.2 = k1 ∧ mx = k2 then 1 else 0))) = 0 :=
            Finset.sum_eq_zero fun y _ => by simp [hmx]
          rw [h0', zero_mul]
        · intro h; exact (h (Finset.mem_univ k2)).elim
      rw [hTerm 0 c0 v0 h0 (fun _ => rfl), hTerm 1 c1 v1 h1 (fun _ => rfl)]
    rwa [hVal] at hPop
  -- Split on whether `v0` has 1 nonzero entry or `≥ 2` nonzero entries!
  obtain ⟨k1, _, hk1⟩ : ∃ k1 ∈ (Finset.univ : Finset (Qubit × B)), star (v0 k1) * v0 k1 ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero; rw [hv0_norm]; exact one_ne_zero
  have hv0_k1 : v0 k1 ≠ 0 := fun hz => hk1 (by simp [hz])
  by_cases h2 : ∃ k2 : Qubit × B, k2 ≠ k1 ∧ v0 k2 ≠ 0
  · -- `|supp(v0)| ≥ 2`: prove `|supp(v0)| = |supp(v1)| = 2`!
    obtain ⟨k2, hk21, hv0_k2⟩ := h2
    have hEq12 := hPopEq k1 k2 hk21.symm
    have hv1_12 : star (v1 k1) * v1 k2 ≠ 0 := by
      intro hz
      rw [hz, mul_zero, add_zero] at hEq12
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hpc_pos c0).ne')
        (mul_ne_zero (star_ne_zero.mpr hv0_k1) hv0_k2) hEq12
    have hv1_k1 : v1 k1 ≠ 0 := fun hz => hv1_12 (by simp [hz])
    have hv1_k2 : v1 k2 ≠ 0 := fun hz => hv1_12 (by simp [hz])
    -- No third `k3 ∉ {k1, k2}` can have `v0 k3 ≠ 0` or `v1 k3 ≠ 0`!
    have hNo3 : ∀ k3 : Qubit × B, k3 ≠ k1 → k3 ≠ k2 → v0 k3 = 0 ∧ v1 k3 = 0 := by
      intro k3 hk31 hk32
      have h13 := hPopEq k1 k3 hk31.symm
      have h23 := hPopEq k2 k3 hk32.symm
      by_cases hv0_3 : v0 k3 = 0
      · refine ⟨hv0_3, ?_⟩
        rw [hv0_3, mul_zero, mul_zero, zero_add] at h13
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h13).resolve_left (Complex.ofReal_ne_zero.mpr (hpc_pos c1).ne'))).resolve_left
          (star_ne_zero.mpr hv1_k1)
      · exfalso
        -- Multiply the 3 equations: `(pc c1 / pc c0)^3` gives positive real = negative real!
        have h31 := hPopEq k3 k1 hk31
        have hRel12 : (pc c1 : ℂ) * (star (v1 k1) * v1 k2) = -((pc c0 : ℂ) * (star (v0 k1) * v0 k2)) :=
          eq_neg_of_add_eq_zero_right hEq12
        have hRel23 : (pc c1 : ℂ) * (star (v1 k2) * v1 k3) = -((pc c0 : ℂ) * (star (v0 k2) * v0 k3)) :=
          eq_neg_of_add_eq_zero_right h23
        have hRel31 : (pc c1 : ℂ) * (star (v1 k3) * v1 k1) = -((pc c0 : ℂ) * (star (v0 k3) * v0 k1)) :=
          eq_neg_of_add_eq_zero_right h31
        have hProd : ((pc c1 : ℂ) ^ 3) * ((star (v1 k1) * v1 k1) * (star (v1 k2) * v1 k2) * (star (v1 k3) * v1 k3)) =
            -(((pc c0 : ℂ) ^ 3) * ((star (v0 k1) * v0 k1) * (star (v0 k2) * v0 k2) * (star (v0 k3) * v0 k3))) := by
          have hM := congrArg₂ (· * ·) (congrArg₂ (· * ·) hRel12 hRel23) hRel31
          linear_combination hM
        have hv1_3 : v1 k3 ≠ 0 := by
          intro hz; rw [hz, mul_zero, mul_zero, add_zero] at h13
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hpc_pos c0).ne')
            (mul_ne_zero (star_ne_zero.mpr hv0_k1) hv0_3) h13
        have hPos : ∀ z : ℂ, z ≠ 0 → 0 < (star z * z).re := fun z hz => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
          exact Complex.normSq_pos.mpr hz
        have hStarMul : ∀ z : ℂ, star z * z = ((star z * z).re : ℂ) := fun z => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        have hReEq := congrArg Complex.re hProd
        have hReL : (((pc c1 : ℂ) ^ 3) * ((star (v1 k1) * v1 k1) * (star (v1 k2) * v1 k2) * (star (v1 k3) * v1 k3))).re =
            (pc c1) ^ 3 * ((star (v1 k1) * v1 k1).re * (star (v1 k2) * v1 k2).re * (star (v1 k3) * v1 k3).re) := by
          conv_lhs => rw [hStarMul (v1 k1), hStarMul (v1 k2), hStarMul (v1 k3), ← Complex.ofReal_pow,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          exact Complex.ofReal_re _
        have hReR : (-(((pc c0 : ℂ) ^ 3) * ((star (v0 k1) * v0 k1) * (star (v0 k2) * v0 k2) * (star (v0 k3) * v0 k3)))).re =
            -((pc c0) ^ 3 * ((star (v0 k1) * v0 k1).re * (star (v0 k2) * v0 k2).re * (star (v0 k3) * v0 k3).re)) := by
          conv_lhs => rw [hStarMul (v0 k1), hStarMul (v0 k2), hStarMul (v0 k3), ← Complex.ofReal_pow,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
          exact Complex.ofReal_re _
        rw [hReL, hReR] at hReEq
        have hLpos : 0 < (pc c1) ^ 3 * ((star (v1 k1) * v1 k1).re * (star (v1 k2) * v1 k2).re * (star (v1 k3) * v1 k3).re) :=
          mul_pos (pow_pos (hpc_pos c1) 3) (mul_pos (mul_pos (hPos _ hv1_k1) (hPos _ hv1_k2)) (hPos _ hv1_3))
        have hRpos : 0 < (pc c0) ^ 3 * ((star (v0 k1) * v0 k1).re * (star (v0 k2) * v0 k2).re * (star (v0 k3) * v0 k3).re) :=
          mul_pos (pow_pos (hpc_pos c0) 3) (mul_pos (mul_pos (hPos _ hv0_k1) (hPos _ hv0_k2)) (hPos _ hv0_3))
        linarith
    right
    refine ⟨c0, c1, k1, k2, hc01, hk21.symm, hv0_k1, hv0_k2, hv1_k1, hv1_k2, fun c m hnz => ?_, fun c m hnz => ?_⟩
    · have hc : c = c0 := h0 c m hnz; subst hc
      refine ⟨rfl, ?_⟩
      by_contra hne; push_neg at hne
      exact hnz (hNo3 m hne.1 hne.2).1
    · have hc : c = c1 := h1 c m hnz; subst hc
      refine ⟨rfl, ?_⟩
      by_contra hne; push_neg at hne
      exact hnz (hNo3 m hne.1 hne.2).2
  · -- `|supp(v0)| = 1` (`v0` supported only at `k1`): prove `|supp(v1)| = 1` too (`IsBasisMonoCol`)!
    push_neg at h2
    obtain ⟨m1, _, hm1⟩ : ∃ m1 ∈ (Finset.univ : Finset (Qubit × B)), star (v1 m1) * v1 m1 ≠ 0 := by
      apply Finset.exists_ne_zero_of_sum_ne_zero; rw [hv1_norm]; exact one_ne_zero
    have hv1_m1 : v1 m1 ≠ 0 := fun hz => hm1 (by simp [hz])
    have hv1_single : ∀ k, k ≠ m1 → v1 k = 0 := by
      intro k hkm
      have hPop := hPopEq m1 k hkm.symm
      have hv0_prod : star (v0 m1) * v0 k = 0 := by
        by_cases hm : m1 = k1
        · subst hm; rw [h2 k hkm, mul_zero]
        · rw [h2 m1 hm, star_zero, zero_mul]
      rw [hv0_prod, mul_zero, zero_add] at hPop
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hPop).resolve_left (Complex.ofReal_ne_zero.mpr (hpc_pos c1).ne'))).resolve_left
        (star_ne_zero.mpr hv1_m1)
    have hφ0 : star (v0 k1) * v0 k1 = 1 := by
      rw [← hv0_norm, Finset.sum_eq_single k1]
      · intro k _ hk; simp [h2 k hk]
      · intro h; exact (h (Finset.mem_univ k1)).elim
    have hφ1 : star (v1 m1) * v1 m1 = 1 := by
      rw [← hv1_norm, Finset.sum_eq_single m1]
      · intro k _ hk; simp [hv1_single k hk]
      · intro h; exact (h (Finset.mem_univ m1)).elim
    left
    refine ⟨c0, c1, k1, m1, v0 k1, v1 m1, hc01, hφ0, hφ1, fun c m => ?_, fun c m => ?_⟩
    · by_cases hcm : c = c0 ∧ m = k1
      · rcases hcm with ⟨rfl, rfl⟩; simp [v0]
      · rw [if_neg hcm]
        by_cases hc : c = c0
        · subst hc; exact h2 m (fun hm => hcm ⟨rfl, hm⟩)
        · by_contra hnz; exact hc (h0 c m hnz)
    · by_cases hcm : c = c1 ∧ m = m1
      · rcases hcm with ⟨rfl, rfl⟩; simp [v1]
      · rw [if_neg hcm]
        by_cases hc : c = c1
        · subst hc; exact hv1_single m (fun hm => hcm ⟨rfl, hm⟩)
        · by_contra hnz; exact hc (h1 c m hnz)

/-- **`IsMonomialCol` on `A` + `IsMonomialCol` on `B` PPT Theorem (`r2_typeI_monoA_monoB_ppt`):**
If every `A`-letter and every `B`-letter in `word` is `IsMonomialCol` on `ReachWord word m0`,
then `localCircuit word * (ω ⊗ |m0⟩⟨m0|) * (localCircuit word)ᴴ` is supported on a single mediator
`m_f` with `(UA ⊗ₖ UB) * ω * (UA ⊗ₖ UB)ᴴ`, hence `partialTraceRight` is local-unitary conjugate
of diagonal `ω` and unconditionally PPT! -/
theorem r2_typeI_monoA_monoB_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hωZ_A : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0)
    (word : List (LocalLetter B)) (m0 : Qubit × B)
    (hMonoA : ∀ g, LocalLetter.siteA g ∈ word → ∀ i, ReachWord word m0 i → IsMonomialCol g i)
    (hMonoB : ∀ h, LocalLetter.siteB h ∈ word → ∀ i, ReachWord word m0 i → IsMonomialCol h i) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ))).PosSemidef := by
  have hCircConcat : ∀ (rest : List (LocalLetter B)) (l : LocalLetter B),
      localCircuit (rest ++ [l]) = l.toMatrix * localCircuit rest := by
    intro rest l
    induction rest with
    | nil => simp [localCircuit]
    | cons a s ih => simp [localCircuit, ih, Matrix.mul_assoc]
  have hStep : ∀ pref : List (LocalLetter B), (∀ l ∈ pref, l ∈ word) →
      ∃ (mf : Qubit × B) (UA UB : CMatrix Qubit Qubit),
        ReachWord word m0 mf ∧ UAᴴ * UA = 1 ∧ UA * UAᴴ = 1 ∧ UBᴴ * UB = 1 ∧ UB * UBᴴ = 1 ∧
        localCircuit pref * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit pref)ᴴ =
          ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) ⊗ₖ matUnit mf mf := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨m0, 1, 1, ReachWord.base, by simp, by simp, by simp, by simp, ?_⟩
      simp [localCircuit]
    | append_singleton rest l ih =>
      intro hSub
      have hl_mem : l ∈ word := hSub l (List.mem_append_right _ (List.mem_singleton_self l))
      obtain ⟨mf, UA, UB, hmf, hUA1, hUA2, hUB1, hUB2, hEq⟩ :=
        ih fun x hx => hSub x (List.mem_append_left _ hx)
      have hMulEq : localCircuit (rest ++ [l]) * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit (rest ++ [l]))ᴴ =
          l.toMatrix * (localCircuit rest * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit rest)ᴴ) * l.toMatrixᴴ := by
        rw [hCircConcat]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hMulEq, hEq]
      cases l with
      | siteA g =>
        obtain ⟨mf', W, hW1, hW2, hgm⟩ := hMonoA g hl_mem mf hmf
        have hmf' : ReachWord word m0 mf' := by
          have hnz : ∃ a c, g (c, mf') (a, mf) ≠ 0 := by
            have h0 := congrFun (congrFun hW1 0) 0
            rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h0
            by_cases h00 : W 0 0 = 0
            · have h10 : W 1 0 ≠ 0 := by intro hz; simp [h00, hz] at h0
              exact ⟨0, 1, by rw [hgm 0 1 mf', if_pos rfl]; exact h10⟩
            · exact ⟨0, 0, by rw [hgm 0 0 mf', if_pos rfl]; exact h00⟩
          obtain ⟨a, c, hne⟩ := hnz
          exact ReachWord.stepA hmf hl_mem ⟨a, c, Or.inl hne⟩
        refine ⟨mf', W * UA, UB, hmf', ?_, ?_, hUB1, hUB2, ?_⟩
        · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hW1,
            Matrix.one_mul, hUA1]
        · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UA UAᴴ, hUA2,
            Matrix.one_mul, hW2]
        · let M0 : CMatrix Path Path := (UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ
          have hM1 : ((W * UA) ⊗ₖ UB) * ctx.ω.matrix * ((W * UA) ⊗ₖ UB)ᴴ =
              (W ⊗ₖ (1 : CMatrix Qubit Qubit)) * M0 * (W ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
            have hK : (W * UA) ⊗ₖ UB = (W ⊗ₖ (1 : CMatrix Qubit Qubit)) * (UA ⊗ₖ UB) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
            rw [hK, Matrix.conjTranspose_mul]; simp only [M0, Matrix.mul_assoc]
          rw [hM1]
          change (localLiftA g) * (M0 ⊗ₖ matUnit mf mf) * (localLiftA g)ᴴ = _
          ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
          have hLHS : ((localLiftA g) * (M0 ⊗ₖ matUnit mf mf) * (localLiftA g)ᴴ) ((a1, b1), m1) ((a2, b2), m2) =
              (if m1 = mf' ∧ m2 = mf' then
                ∑ y1 : Qubit, (∑ x1 : Qubit, W a1 x1 * M0 (x1, b1) (y1, b2)) * star (W a2 y1)
              else 0) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single mf]
            · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b2]
              · have hStep2 : ∀ y1 : Qubit,
                    (∑ x : Whole (Qubit × B), localLiftA g ((a1, b1), m1) x * (M0 ⊗ₖ matUnit mf mf) x ((y1, b2), mf)) =
                    ∑ x1 : Qubit, (if m1 = mf' then W a1 x1 else 0) * M0 (x1, b1) (y1, b2) := by
                  intro y1
                  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single mf]
                  · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b1]
                    · refine Finset.sum_congr rfl fun x1 _ => ?_
                      rw [localLiftA_apply, if_pos rfl, one_mul, Matrix.kroneckerMap_apply, matUnit,
                        if_pos ⟨rfl, rfl⟩, mul_one, hgm x1 a1 m1]
                    · intro bx _ hbx; apply Finset.sum_eq_zero; intro x1 _
                      rw [localLiftA_apply, if_neg (Ne.symm hbx), zero_mul, zero_mul]
                    · intro h; exact (h (Finset.mem_univ b1)).elim
                  · intro mx _ hmx; apply Finset.sum_eq_zero; intro p _
                    simp [Matrix.kroneckerMap_apply, matUnit, hmx]
                  · intro h; exact (h (Finset.mem_univ mf)).elim
                simp only [hStep2, localLiftA_apply, ite_true, one_mul, hgm]
                by_cases h1 : m1 = mf' <;> by_cases h2 : m2 = mf' <;> simp [h1, h2]
              · intro by' _ hby; apply Finset.sum_eq_zero; intro y1 _
                rw [localLiftA_apply, if_neg (Ne.symm hby), zero_mul, star_zero, mul_zero]
              · intro h; exact (h (Finset.mem_univ b2)).elim
            · intro my _ hmy; apply Finset.sum_eq_zero; intro p _
              have h0' : (∑ x : Whole (Qubit × B), localLiftA g ((a1, b1), m1) x * (M0 ⊗ₖ matUnit mf mf) x (p, my)) = 0 :=
                Finset.sum_eq_zero fun x _ => by simp [Matrix.kroneckerMap_apply, matUnit, hmy]
              rw [h0', zero_mul]
            · intro h; exact (h (Finset.mem_univ mf)).elim
          rw [hLHS, Matrix.kroneckerMap_apply, matUnit]
          by_cases hm : m1 = mf' ∧ m2 = mf'
          · rw [if_pos hm, if_pos hm, mul_one]
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
            symm
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b2]
            · refine Finset.sum_congr rfl fun y1 _ => ?_
              simp only [ite_true, mul_one]
              congr 1
              rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b1]
              · refine Finset.sum_congr rfl fun x1 _ => by simp
              · intro bx _ hbx; apply Finset.sum_eq_zero; intro x1 _; simp [Ne.symm hbx]
              · intro h; exact (h (Finset.mem_univ b1)).elim
            · intro by' _ hby; apply Finset.sum_eq_zero; intro y1 _; simp [Ne.symm hby]
            · intro h; exact (h (Finset.mem_univ b2)).elim
          · rw [if_neg hm, if_neg hm, mul_zero]
      | siteB h =>
        obtain ⟨mf', W, hW1, hW2, hhm⟩ := hMonoB h hl_mem mf hmf
        have hmf' : ReachWord word m0 mf' := by
          have hnz : ∃ b c, h (c, mf') (b, mf) ≠ 0 := by
            have h0 := congrFun (congrFun hW1 0) 0
            rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h0
            by_cases h00 : W 0 0 = 0
            · have h10 : W 1 0 ≠ 0 := by intro hz; simp [h00, hz] at h0
              exact ⟨0, 1, by rw [hhm 0 1 mf', if_pos rfl]; exact h10⟩
            · exact ⟨0, 0, by rw [hhm 0 0 mf', if_pos rfl]; exact h00⟩
          obtain ⟨b, c, hne⟩ := hnz
          exact ReachWord.stepB hmf hl_mem ⟨b, c, Or.inl hne⟩
        refine ⟨mf', UA, W * UB, hmf', hUA1, hUA2, ?_, ?_, ?_⟩
        · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hW1,
            Matrix.one_mul, hUB1]
        · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UB UBᴴ, hUB2,
            Matrix.one_mul, hW2]
        · let M0 : CMatrix Path Path := (UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ
          have hM1 : (UA ⊗ₖ (W * UB)) * ctx.ω.matrix * (UA ⊗ₖ (W * UB))ᴴ =
              ((1 : CMatrix Qubit Qubit) ⊗ₖ W) * M0 * ((1 : CMatrix Qubit Qubit) ⊗ₖ W)ᴴ := by
            have hK : UA ⊗ₖ (W * UB) = ((1 : CMatrix Qubit Qubit) ⊗ₖ W) * (UA ⊗ₖ UB) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
            rw [hK, Matrix.conjTranspose_mul]; simp only [M0, Matrix.mul_assoc]
          rw [hM1]
          change (localLiftB h) * (M0 ⊗ₖ matUnit mf mf) * (localLiftB h)ᴴ = _
          ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
          have hLHS : ((localLiftB h) * (M0 ⊗ₖ matUnit mf mf) * (localLiftB h)ᴴ) ((a1, b1), m1) ((a2, b2), m2) =
              (if m1 = mf' ∧ m2 = mf' then
                ∑ y2 : Qubit, (∑ x2 : Qubit, W b1 x2 * M0 (a1, x2) (a2, y2)) * star (W b2 y2)
              else 0) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single mf]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single a2]
              · have hStep2 : ∀ y2 : Qubit,
                    (∑ x : Whole (Qubit × B), localLiftB h ((a1, b1), m1) x * (M0 ⊗ₖ matUnit mf mf) x ((a2, y2), mf)) =
                    ∑ x2 : Qubit, (if m1 = mf' then W b1 x2 else 0) * M0 (a1, x2) (a2, y2) := by
                  intro y2
                  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single mf]
                  · rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
                    · refine Finset.sum_congr rfl fun x2 _ => ?_
                      rw [localLiftB_apply, if_pos rfl, one_mul, Matrix.kroneckerMap_apply, matUnit,
                        if_pos ⟨rfl, rfl⟩, mul_one, hhm x2 b1 m1]
                    · intro ax _ hax; apply Finset.sum_eq_zero; intro x2 _
                      rw [localLiftB_apply, if_neg (Ne.symm hax), zero_mul, zero_mul]
                    · intro h; exact (h (Finset.mem_univ a1)).elim
                  · intro mx _ hmx; apply Finset.sum_eq_zero; intro p _
                    simp [Matrix.kroneckerMap_apply, matUnit, hmx]
                  · intro h; exact (h (Finset.mem_univ mf)).elim
                simp only [hStep2, localLiftB_apply, ite_true, one_mul, hhm]
                by_cases h1 : m1 = mf' <;> by_cases h2 : m2 = mf' <;> simp [h1, h2]
              · intro ay _ hay; apply Finset.sum_eq_zero; intro y2 _
                rw [localLiftB_apply, if_neg (Ne.symm hay), zero_mul, star_zero, mul_zero]
              · intro h; exact (h (Finset.mem_univ a2)).elim
            · intro my _ hmy; apply Finset.sum_eq_zero; intro p _
              have h0' : (∑ x : Whole (Qubit × B), localLiftB h ((a1, b1), m1) x * (M0 ⊗ₖ matUnit mf mf) x (p, my)) = 0 :=
                Finset.sum_eq_zero fun x _ => by simp [Matrix.kroneckerMap_apply, matUnit, hmy]
              rw [h0', zero_mul]
            · intro h; exact (h (Finset.mem_univ mf)).elim
          rw [hLHS, Matrix.kroneckerMap_apply, matUnit]
          by_cases hm : m1 = mf' ∧ m2 = mf'
          · rw [if_pos hm, if_pos hm, mul_one]
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
            symm
            rw [Fintype.sum_prod_type, Finset.sum_eq_single a2]
            · refine Finset.sum_congr rfl fun y2 _ => ?_
              simp only [ite_true, one_mul]
              congr 1
              rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
              · refine Finset.sum_congr rfl fun x2 _ => by simp
              · intro ax _ hax; apply Finset.sum_eq_zero; intro x2 _; simp [Ne.symm hax]
              · intro h; exact (h (Finset.mem_univ a1)).elim
            · intro ay _ hay; apply Finset.sum_eq_zero; intro y2 _; simp [Ne.symm hay]
            · intro h; exact (h (Finset.mem_univ a2)).elim
          · rw [if_neg hm, if_neg hm, mul_zero]
  obtain ⟨mf, UA, UB, _, hUA1, hUA2, hUB1, hUB2, hEq⟩ := hStep word (fun _ h => h)
  have hMatUnitPSD : (matUnit m0 m0 : CMatrix (Qubit × B) (Qubit × B)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian]; ext r s; by_cases h1 : r = m0 <;> by_cases h2 : s = m0 <;> simp [matUnit, h1, h2],
      fun x => ?_⟩
    have hEq' : star x ⬝ᵥ (matUnit m0 m0).mulVec x = star (x m0) * x m0 := by
      simp only [dotProduct, Matrix.mulVec, matUnit, Pi.star_apply]
      rw [Finset.sum_eq_single m0]
      · simp [Finset.sum_ite_eq']
      · intro m _ hm; simp [hm]
      · intro h; exact (h (Finset.mem_univ m0)).elim
    rw [hEq', mul_comm, Complex.star_def, Complex.mul_conj, Complex.nonneg_iff]
    exact ⟨by simp [Complex.normSq_nonneg], by simp⟩
  have hR_psd : (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ).PosSemidef :=
    (ctx.ω.positive.kronecker hMatUnitPSD).mul_mul_conjTranspose_same _
  apply r2_typeI_medLocalZA_ppt _ hR_psd
  intro m
  by_cases hm : m = mf
  · subst hm
    refine ⟨UA, hUA1, hUA2, fun a1 a2 b1 b2 ha => ?_⟩
    have hBlock : Matrix.of (fun p1 p2 =>
        (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ) (p1, m) (p2, m)) =
        (UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ := by
      rw [hEq]; ext p1 p2; simp [Matrix.kroneckerMap_apply, matUnit]
    rw [hBlock]
    have hConj : (UAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) *
        (UA ⊗ₖ (1 : CMatrix Qubit Qubit)) =
        ((1 : CMatrix Qubit Qubit) ⊗ₖ UB) * ctx.ω.matrix * ((1 : CMatrix Qubit Qubit) ⊗ₖ UB)ᴴ := by
      have hL : (UAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * (UA ⊗ₖ UB) = (1 : CMatrix Qubit Qubit) ⊗ₖ UB := by
        rw [← Matrix.mul_kronecker_mul, hUA1, Matrix.one_mul]
      have hR : (UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ (1 : CMatrix Qubit Qubit)) = ((1 : CMatrix Qubit Qubit) ⊗ₖ UB)ᴴ := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, hUA1, Matrix.mul_one]
      calc (UAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) *
            (UA ⊗ₖ (1 : CMatrix Qubit Qubit))
          = ((UAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * (UA ⊗ₖ UB)) * ctx.ω.matrix *
              ((UA ⊗ₖ UB)ᴴ * (UA ⊗ₖ (1 : CMatrix Qubit Qubit))) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hL, hR]
    rw [hConj]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    apply Finset.sum_eq_zero; intro y _
    by_cases hay : a2 = y.1
    · have hIn : (∑ x : Path, (if a1 = x.1 then (1 : ℂ) else 0) * UB b1 x.2 * ctx.ω.matrix x (y.1, y.2)) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        by_cases hax : a1 = x.1
        · rw [hωZ_A x.1 y.1 x.2 y.2 (by rw [← hax, ← hay]; exact ha), mul_zero]
        · simp [hax]
      rw [hIn, zero_mul]
    · simp [hay]
  · refine ⟨1, by simp, by simp, fun a1 a2 b1 b2 _ => ?_⟩
    have hBlock : Matrix.of (fun p1 p2 =>
        (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ) (p1, m) (p2, m)) = 0 := by
      rw [hEq]; ext p1 p2; simp [Matrix.kroneckerMap_apply, matUnit, hm]
    rw [hBlock, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]

/-- **8-Line Diagonal-Conjugation Rigidity (`isDiag2x2_of_conj_diag_eq`):**
If `U0, U1` are `2 × 2` unitaries conjugating a non-scalar diagonal matrix `diag(d0, d1)`
(`d0 ≠ d1`) identically, then `U0ᴴ * U1` is strictly diagonal (`V 0 1 = 0 ∧ V 1 0 = 0`). -/
lemma isDiag2x2_of_conj_diag_eq (U0 U1 : CMatrix Qubit Qubit)
    (hU0_l : U0ᴴ * U0 = 1) (hU1_r : U1 * U1ᴴ = 1)
    (d0 d1 : ℂ) (hd : d0 ≠ d1)
    (hConj : U0 * Matrix.diagonal ![d0, d1] * U0ᴴ = U1 * Matrix.diagonal ![d0, d1] * U1ᴴ) :
    (U0ᴴ * U1) 0 1 = 0 ∧ (U0ᴴ * U1) 1 0 = 0 := by
  let D : CMatrix Qubit Qubit := Matrix.diagonal ![d0, d1]
  have hComm : D * (U0ᴴ * U1) = (U0ᴴ * U1) * D := by
    calc D * (U0ᴴ * U1)
        = (U0ᴴ * U0) * D * (U0ᴴ * U1) := by rw [hU0_l, Matrix.one_mul]
      _ = U0ᴴ * (U0 * D * U0ᴴ) * U1 := by simp only [Matrix.mul_assoc]
      _ = U0ᴴ * (U1 * D * U1ᴴ) * U1 := by rw [hConj]
      _ = (U0ᴴ * U1) * D * (U1ᴴ * U1) := by simp only [Matrix.mul_assoc]
      _ = (U0ᴴ * U1) * D := by rw [mul_eq_one_comm.mp hU1_r, Matrix.mul_one]
  dsimp only [D] at hComm
  constructor
  · have h01 := congrFun (congrFun hComm 0) 1
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h01
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    have hDiff : (d0 - d1) * (U0ᴴ * U1) 0 1 = 0 := by linear_combination h01
    exact (mul_eq_zero.mp hDiff).resolve_left (sub_ne_zero.mpr hd)
  · have h10 := congrFun (congrFun hComm 1) 0
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h10
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h10
    have hDiff : (d1 - d0) * (U0ᴴ * U1) 1 0 = 0 := by linear_combination h10
    exact (mul_eq_zero.mp hDiff).resolve_left (sub_ne_zero.mpr hd.symm)

/-- **Unified Pair-vs-Monomial `Z_B`-Diagonal Relation (`r2_typeI_pair_B_diag_rel`):**
If `g` (`localLiftA g ∈ ctx.G`) is `IsPairCol pA g i0` on `{i0, j0} ↦ {k0, k1}` (parameter `lam`)
and `h` (`localLiftB h ∈ ctx.G`) is `IsMonomialCol` on `k0` (`U0`) and `k1` (`U1`), then whenever
`lam ^ 2 ≠ 1 / 2 ∨ pB ≠ 1 / 2`, `U0ᴴ * U1` is strictly diagonal in `Z_B`! -/
theorem r2_typeI_pair_B_diag_rel {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (w00 w01 w10 w11 : ℝ)
    (hωDiag : ∀ a1 a2 b1 b2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) =
      if a1 = a2 ∧ b1 = b2 then
        (if a1 = 0 then (if b1 = 0 then (w00 : ℂ) else (w01 : ℂ))
         else (if b1 = 0 then (w10 : ℂ) else (w11 : ℂ)))
      else 0)
    (hDet : w00 * w11 ≠ w01 * w10)
    (hpB0 : 0 < w00 + w10)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (i0 j0 k0 k1 : Qubit × B) (lam mu : ℝ) (r s0 : ℂ)
    (hij : j0 ≠ i0) (hk01 : k0 ≠ k1)
    (hlam0 : 0 < lam) (hmu0 : 0 < mu) (hsq : lam ^ 2 + mu ^ 2 = 1)
    (hr_norm : ‖r‖ = mu / lam) (hs0_norm : ‖s0‖ = mu / lam)
    (hSuppi : ∀ a c m, g (c, m) (a, i0) ≠ 0 → m = k0 ∨ m = k1)
    (hSuppj : ∀ a c m, g (c, m) (a, j0) ≠ 0 → m = k0 ∨ m = k1)
    (hN00i : ‖g (0, k0) (0, i0)‖ ^ 2 = lam ^ 2 / 2)
    (hN00j : ‖g (0, k0) (0, j0)‖ ^ 2 = lam ^ 2 / 2)
    (hR10i : ∀ k, g (1, k) (0, i0) = r * g (0, k) (0, i0))
    (_hR10j : ∀ k, g (1, k) (0, j0) = -r * g (0, k) (0, j0))
    (hS0i : g (0, k0) (1, i0) = s0 * g (0, k0) (0, i0))
    (hS1i : g (0, k1) (1, i0) = -s0 * g (0, k1) (0, i0))
    (hS0j : g (0, k0) (1, j0) = s0 * g (0, k0) (0, j0))
    (hS1j : g (0, k1) (1, j0) = -s0 * g (0, k1) (0, j0))
    (hR11i : ∀ k, g (1, k) (1, i0) = (((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * g (0, k) (1, i0))
    (_hR11j : ∀ k, g (1, k) (1, j0) = (-(((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r)) * g (0, k) (1, j0))
    (m0' m1' : Qubit × B) (U0 U1 : CMatrix Qubit Qubit)
    (hU0_l : U0ᴴ * U0 = 1) (hU0_r : U0 * U0ᴴ = 1)
    (hU1_l : U1ᴴ * U1 = 1) (hU1_r : U1 * U1ᴴ = 1)
    (hhk0 : ∀ b c m, h (c, m) (b, k0) = if m = m0' then U0 c b else 0)
    (hhk1 : ∀ b c m, h (c, m) (b, k1) = if m = m1' then U1 c b else 0)
    (hCond : lam ^ 2 ≠ 1 / 2 ∨ w00 + w10 ≠ 1 / 2) :
    (U0ᴴ * U1) 0 1 = 0 ∧ (U0ᴴ * U1) 1 0 = 0 := by
  -- Step 1: `m0' ≠ m1'` by unitarity of `h` on `(0, k0)` and `(0, k1)`.
  have hm01' : m0' ≠ m1' := by
    intro heq; subst heq
    have hhU := localLiftA_unitary h (by
      have hU := (ctx.hG_unit _ hh).1
      rw [← swapWholeMatrix_involutive ((localLiftA h)ᴴ * localLiftA h),
        swapWholeMatrix_mul, swapWholeMatrix_conjTranspose]
      have hSwapL : swapWholeMatrix (localLiftA h) = localLiftB h := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        by_cases ha : a1 = a2 <;>
          simp [swapWholeMatrix, swapWholeEquiv, localLiftA_apply, localLiftB_apply, ha]
      rw [hSwapL, hU, swapWholeMatrix_one])
    -- Columns `(0, k0)` and `(1, k0)` span `ℂ² ⊗ |m0'⟩`, orthogonal to `(0, k1)`!
    have h0 : (hᴴ * h) (0, k0) (0, k1) = 0 := by
      rw [hhU.2, Matrix.one_apply_ne (by simp [hk01])]
    have h1 : (hᴴ * h) (1, k0) (0, k1) = 0 := by
      rw [hhU.2, Matrix.one_apply_ne (by simp [hk01])]
    have hC : ∀ a : Qubit, (hᴴ * h) (a, k0) (0, k1) = (U0ᴴ * U1) a 0 := fun a => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m0']
      · simp_rw [hhk0, hhk1, ite_true]
      · intro m _ hm; apply Finset.sum_eq_zero; intro c _; rw [hhk0, if_neg hm, star_zero, zero_mul]
      · intro h0'; exact (h0' (Finset.mem_univ m0')).elim
    rw [hC 0] at h0; rw [hC 1] at h1
    have hNorm : ((U0ᴴ * U1)ᴴ * (U0ᴴ * U1)) 0 0 = 1 := by
      have hV : (U0ᴴ * U1)ᴴ * (U0ᴴ * U1) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc U0 U0ᴴ, hU0_r, Matrix.one_mul, hU1_l]
      rw [hV, Matrix.one_apply_eq]
    have hN : star ((U0ᴴ * U1) 0 0) * (U0ᴴ * U1) 0 0 +
        star ((U0ᴴ * U1) 1 0) * (U0ᴴ * U1) 1 0 = 1 := by
      rw [← hNorm]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]
    rw [h0, h1] at hN; norm_num at hN
  -- Step 2: `q0 := g (0, k0) (0, i0) * star (g (0, k0) (0, j0)) ≠ 0`, and `q1 = -q0` by `g` matter B1 on `(i0, j0)`.
  let q0 : ℂ := g (0, k0) (0, i0) * star (g (0, k0) (0, j0))
  let q1 : ℂ := g (0, k1) (0, i0) * star (g (0, k1) (0, j0))
  have hq0_ne : q0 ≠ 0 := by
    have h1 : g (0, k0) (0, i0) ≠ 0 := by
      intro hz; rw [hz, norm_zero, zero_pow (by norm_num)] at hN00i; nlinarith [sq_pos_of_pos hlam0]
    have h2 : g (0, k0) (0, j0) ≠ 0 := by
      intro hz; rw [hz, norm_zero, zero_pow (by norm_num)] at hN00j; nlinarith [sq_pos_of_pos hlam0]
    exact mul_ne_zero h1 (star_ne_zero.mpr h2)
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr_norm]; exact div_ne_zero hmu0.ne' hlam0.ne')
  have hs0_sq : s0 * star s0 = (((mu ^ 2 / lam ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hs0_norm, div_pow]
  have hFac1 : (((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * (s0 * star s0) = r := by
    rw [hs0_sq]
    have hR : (lam ^ 2 / mu ^ 2 : ℝ) * (mu ^ 2 / lam ^ 2) = 1 := by field_simp [hlam0.ne', hmu0.ne']
    have hC : ((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * ((mu ^ 2 / lam ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hR, Complex.ofReal_one]
    calc (((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * ((mu ^ 2 / lam ^ 2 : ℝ) : ℂ)
        = (((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * ((mu ^ 2 / lam ^ 2 : ℝ) : ℂ)) * r := by ring
      _ = r := by rw [hC, one_mul]
  -- Evaluate the `(c1, c2)_A` × `(b1, b2)_B` block of `localLiftA g * (ω ⊗ E_{i0, j0}) * (localLiftA g)ᴴ` at `k`.
  let R0 := localLiftA g * (ctx.ω.matrix ⊗ₖ matUnit i0 j0) * (localLiftA g)ᴴ
  have hR0_entry : ∀ c1 c2 b1 b2 : Qubit, ∀ m1 m2 : Qubit × B,
      R0 ((c1, b1), m1) ((c2, b2), m2) =
      if b1 = b2 then
        (if b1 = 0 then (w00 : ℂ) else (w01 : ℂ)) * g (c1, m1) (0, i0) * star (g (c2, m2) (0, j0)) +
        (if b1 = 0 then (w10 : ℂ) else (w11 : ℂ)) * g (c1, m1) (1, i0) * star (g (c2, m2) (1, j0))
      else 0 := by
    intro c1 c2 b1 b2 m1 m2
    dsimp only [R0]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j0]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b2]
      · have hStep : ∀ a2 : Qubit,
            (∑ x : Whole (Qubit × B), localLiftA g ((c1, b1), m1) x *
              (ctx.ω.matrix ⊗ₖ matUnit i0 j0) x ((a2, b2), j0)) =
            if b1 = b2 then
              g (c1, m1) (a2, i0) * ctx.ω.matrix (a2, b1) (a2, b1)
            else 0 := by
          intro a2
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i0]
          · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b1]
            · rw [Finset.sum_eq_single a2]
              · rw [localLiftA_apply, if_pos rfl, one_mul, Matrix.kroneckerMap_apply, matUnit,
                  if_pos ⟨rfl, rfl⟩, mul_one, hωDiag a2 a2 b1 b2]
                by_cases hb : b1 = b2
                · subst hb; simp [hωDiag]
                · simp [hb]
              · intro ax _ hax
                rw [Matrix.kroneckerMap_apply, hωDiag ax a2 b1 b2, if_neg (fun h' => hax h'.1),
                  zero_mul, mul_zero]
              · intro h'; exact (h' (Finset.mem_univ a2)).elim
            · intro bx _ hbx; apply Finset.sum_eq_zero; intro ax _
              rw [localLiftA_apply, if_neg (Ne.symm hbx), zero_mul, zero_mul]
            · intro h'; exact (h' (Finset.mem_univ b1)).elim
          · intro mx _ hmx; apply Finset.sum_eq_zero; intro p _
            simp [Matrix.kroneckerMap_apply, matUnit, hmx]
          · intro h'; exact (h' (Finset.mem_univ i0)).elim
        simp only [hStep, localLiftA_apply, ite_true, one_mul, Fin.sum_univ_two]
        by_cases hb : b1 = b2
        · subst hb
          simp only [ite_true, hωDiag, and_self]
          by_cases hb0 : b1 = 0
          · subst hb0; simp; ring
          · have hb1 : b1 = 1 := by fin_cases b1 <;> [exact (hb0 rfl).elim; rfl]
            subst hb1; simp; ring
        · simp only [hb, ite_false, zero_mul, add_zero]
      · intro by' _ hby; apply Finset.sum_eq_zero; intro ay _
        rw [localLiftA_apply, if_neg (Ne.symm hby), zero_mul, star_zero, mul_zero]
      · intro h'; exact (h' (Finset.mem_univ b2)).elim
    · intro my _ hmy; apply Finset.sum_eq_zero; intro p _
      have h0' : (∑ x : Whole (Qubit × B), localLiftA g ((c1, b1), m1) x *
          (ctx.ω.matrix ⊗ₖ matUnit i0 j0) x (p, my)) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [Matrix.kroneckerMap_apply, matUnit, hmy]
      rw [h0', zero_mul]
    · intro h'; exact (h' (Finset.mem_univ j0)).elim
  -- From `g` matter B1 on `(i0, j0)` at `((1, 0), (0, 0))`: `r * (w00 + w10) * (q0 + q1) = 0`, so `q1 = -q0`!
  have hq1_eq : q1 = -q0 := by
    have hMatG := congrFun (congrFun (b1_annihilates_matter ctx hB1 (localLiftA g) hg i0 j0 hij.symm) (1, 0)) (0, 0)
    simp only [partialTraceRight, Matrix.zero_apply] at hMatG
    change ∑ k : Qubit × B, R0 ((1, 0), k) ((0, 0), k) = 0 at hMatG
    have hSum2 : ∑ k : Qubit × B, R0 ((1, 0), k) ((0, 0), k) =
        R0 ((1, 0), k0) ((0, 0), k0) + R0 ((1, 0), k1) ((0, 0), k1) := by
      have hSupp : ∀ k : Qubit × B, k ≠ k0 → k ≠ k1 → R0 ((1, 0), k) ((0, 0), k) = 0 := by
        intro k hk0 hk1
        rw [hR0_entry, if_pos rfl]
        have hz0 : g (1, k) (0, i0) = 0 := by by_contra hne; rcases hSuppi 0 1 k hne with rfl | rfl <;> contradiction
        have hz1 : g (1, k) (1, i0) = 0 := by by_contra hne; rcases hSuppi 1 1 k hne with rfl | rfl <;> contradiction
        simp [hz0, hz1]
      rw [← Finset.sum_subset (Finset.subset_univ ({k0, k1} : Finset (Qubit × B)))]
      · rw [Finset.sum_pair hk01]
      · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hSupp k hk.1 hk.2
    rw [hSum2] at hMatG
    have hTk0 : R0 ((1, 0), k0) ((0, 0), k0) = r * ((w00 + w10 : ℝ) : ℂ) * q0 := by
      rw [hR0_entry, if_pos rfl, if_pos rfl, hR10i k0, hR11i k0, hS0i, hS0j]
      simp only [star_mul', Complex.ofReal_add]
      calc (w00 : ℂ) * (r * g (0, k0) (0, i0)) * star (g (0, k0) (0, j0)) +
            (w10 : ℂ) * ((((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * (s0 * g (0, k0) (0, i0))) *
              (star s0 * star (g (0, k0) (0, j0)))
          = (w00 : ℂ) * r * q0 +
            (w10 : ℂ) * ((((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * (s0 * star s0)) * q0 := by dsimp only [q0]; ring
        _ = r * ((w00 : ℂ) + (w10 : ℂ)) * q0 := by rw [hFac1]; ring
    have hTk1 : R0 ((1, 0), k1) ((0, 0), k1) = r * ((w00 + w10 : ℝ) : ℂ) * q1 := by
      rw [hR0_entry, if_pos rfl, if_pos rfl, hR10i k1, hR11i k1, hS1i, hS1j]
      simp only [star_mul', star_neg, Complex.ofReal_add]
      calc (w00 : ℂ) * (r * g (0, k1) (0, i0)) * star (g (0, k1) (0, j0)) +
            (w10 : ℂ) * ((((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * (-s0 * g (0, k1) (0, i0))) *
              (-star s0 * star (g (0, k1) (0, j0)))
          = (w00 : ℂ) * r * q1 +
            (w10 : ℂ) * ((((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * (s0 * star s0)) * q1 := by dsimp only [q1]; ring
        _ = r * ((w00 : ℂ) + (w10 : ℂ)) * q1 := by rw [hFac1]; ring
    rw [hTk0, hTk1] at hMatG
    have hProd : (r * ((w00 + w10 : ℝ) : ℂ)) * (q0 + q1) = 0 := by linear_combination hMatG
    have hSum0 : q0 + q1 = 0 :=
      (mul_eq_zero.mp hProd).resolve_left (mul_ne_zero hr_ne (Complex.ofReal_ne_zero.mpr hpB0.ne'))
    exact eq_neg_of_add_eq_zero_right hSum0
  -- Step 3: Apply `b1_annihilates_matter` to `W := localLiftB h * localLiftA g ∈ ctx.G` on `(i0, j0)`!
  have hW_mem : localLiftB h * localLiftA g ∈ ctx.G := ctx.hG_mul _ hh _ hg
  have hMatHG := b1_annihilates_matter ctx hB1 (localLiftB h * localLiftA g) hW_mem i0 j0 hij.symm
  -- Express `partialTraceRight (localLiftB h * R0 * (localLiftB h)ᴴ) (c1, b1) (c2, b2)` cleanly using `m0' ≠ m1'`!
  have hHG_eval : ∀ c1 c2 b1 b2 : Qubit,
      (U0 * Matrix.diagonal ![R0 ((c1, 0), k0) ((c2, 0), k0), R0 ((c1, 1), k0) ((c2, 1), k0)] * U0ᴴ +
       U1 * Matrix.diagonal ![R0 ((c1, 0), k1) ((c2, 0), k1), R0 ((c1, 1), k1) ((c2, 1), k1)] * U1ᴴ) b1 b2 = 0 := by
    intro c1 c2 b1 b2
    have h0 := congrFun (congrFun hMatHG (c1, b1)) (c2, b2)
    have hAssoc : localLiftB h * localLiftA g * (ctx.ω.matrix ⊗ₖ matUnit i0 j0) *
        (localLiftB h * localLiftA g)ᴴ = localLiftB h * R0 * (localLiftB h)ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [R0, Matrix.mul_assoc]
    rw [hAssoc] at h0
    simp only [partialTraceRight, Matrix.zero_apply] at h0
    have hR0_supp : ∀ m1 m2 : Qubit × B, ∀ x1 x2 : Qubit,
        (m1 ≠ k0 ∧ m1 ≠ k1) ∨ (m2 ≠ k0 ∧ m2 ≠ k1) → R0 ((c1, x1), m1) ((c2, x2), m2) = 0 := by
      intro m1 m2 x1 x2 hOut
      rw [hR0_entry]
      by_cases hb : x1 = x2
      · rw [if_pos hb]
        rcases hOut with ⟨hm10, hm11⟩ | ⟨hm20, hm21⟩
        · have hz0 : g (c1, m1) (0, i0) = 0 := by by_contra hne; rcases hSuppi 0 c1 m1 hne with rfl | rfl <;> contradiction
          have hz1 : g (c1, m1) (1, i0) = 0 := by by_contra hne; rcases hSuppi 1 c1 m1 hne with rfl | rfl <;> contradiction
          simp [hz0, hz1]
        · have hz0 : g (c2, m2) (0, j0) = 0 := by by_contra hne; rcases hSuppj 0 c2 m2 hne with rfl | rfl <;> contradiction
          have hz1 : g (c2, m2) (1, j0) = 0 := by by_contra hne; rcases hSuppj 1 c2 m2 hne with rfl | rfl <;> contradiction
          simp [hz0, hz1]
      · rw [if_neg hb]
    have hTerm : ∀ m : Qubit × B,
        (localLiftB h * R0 * (localLiftB h)ᴴ) ((c1, b1), m) ((c2, b2), m) =
        (if m = m0' then
          (U0 * Matrix.diagonal ![R0 ((c1, 0), k0) ((c2, 0), k0), R0 ((c1, 1), k0) ((c2, 1), k0)] * U0ᴴ) b1 b2
        else 0) +
        (if m = m1' then
          (U1 * Matrix.diagonal ![R0 ((c1, 0), k1) ((c2, 0), k1), R0 ((c1, 1), k1) ((c2, 1), k1)] * U1ᴴ) b1 b2
        else 0) := by
      intro m
      have hExpand : (localLiftB h * R0 * (localLiftB h)ᴴ) ((c1, b1), m) ((c2, b2), m) =
          ∑ y : Qubit × (Qubit × B), ∑ x : Qubit × (Qubit × B),
            h (b1, m) x * R0 ((c1, x.1), x.2) ((c2, y.1), y.2) * star (h (b2, m) y) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single c2]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
          rw [localLiftB_apply, if_pos rfl, one_mul, Finset.sum_mul]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single c1]
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by
              rw [localLiftB_apply, if_pos rfl, one_mul]
          · intro ax _ hax; apply Finset.sum_eq_zero; intro x1 _; apply Finset.sum_eq_zero; intro x2 _
            rw [localLiftB_apply, if_neg (Ne.symm hax), zero_mul, zero_mul, zero_mul]
          · intro h'; exact (h' (Finset.mem_univ c1)).elim
        · intro ay _ hay; apply Finset.sum_eq_zero; intro y1 _; apply Finset.sum_eq_zero; intro y2 _
          rw [localLiftB_apply, if_neg (Ne.symm hay), zero_mul, star_zero, mul_zero]
        · intro h'; exact (h' (Finset.mem_univ c2)).elim
      rw [hExpand]
      have hRestr : ∀ y : Qubit × (Qubit × B),
          (∑ x : Qubit × (Qubit × B), h (b1, m) x * R0 ((c1, x.1), x.2) ((c2, y.1), y.2) * star (h (b2, m) y)) =
          (if y.2 = k0 ∨ y.2 = k1 then
            (∑ x1 : Qubit, h (b1, m) (x1, k0) * R0 ((c1, x1), k0) ((c2, y.1), y.2) * star (h (b2, m) y)) +
            (∑ x1 : Qubit, h (b1, m) (x1, k1) * R0 ((c1, x1), k1) ((c2, y.1), y.2) * star (h (b2, m) y))
          else 0) := by
        intro y
        by_cases hy : y.2 = k0 ∨ y.2 = k1
        · rw [if_pos hy, Fintype.sum_prod_type, Finset.sum_comm,
            ← Finset.sum_subset (Finset.subset_univ ({k0, k1} : Finset (Qubit × B))), Finset.sum_pair hk01]
          intro mx _ hmx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmx
          apply Finset.sum_eq_zero; intro x1 _
          rw [hR0_supp mx y.2 x1 y.1 (Or.inl hmx), mul_zero, zero_mul]
        · rw [if_neg hy]
          push_neg at hy
          apply Finset.sum_eq_zero; intro x _
          rw [hR0_supp x.2 y.2 x.1 y.1 (Or.inr hy), mul_zero, zero_mul]
      simp_rw [hRestr]
      rw [Fintype.sum_prod_type, Finset.sum_comm,
        ← Finset.sum_subset (Finset.subset_univ ({k0, k1} : Finset (Qubit × B))), Finset.sum_pair hk01]
      · simp only [true_or, or_true, ite_true]
        simp_rw [hhk0, hhk1]
        by_cases hm0 : m = m0'
        · rw [hm0, if_pos rfl, if_neg hm01', add_zero]
          simp only [ite_true, hm01', ite_false, zero_mul, star_zero, mul_zero, Finset.sum_const_zero, add_zero]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, show (0 : Qubit) ≠ 1 by decide,
            show (1 : Qubit) ≠ 0 by decide, ite_true, ite_false, mul_zero, add_zero, zero_add]
          have h01 : R0 ((c1, 0), k0) ((c2, 1), k0) = 0 := by rw [hR0_entry]; simp
          have h10 : R0 ((c1, 1), k0) ((c2, 0), k0) = 0 := by rw [hR0_entry]; simp
          rw [h01, h10]; ring
        · by_cases hm1 : m = m1'
          · rw [hm1, if_neg hm01'.symm, if_pos rfl, zero_add]
            simp only [hm01'.symm, ite_false, ite_true, zero_mul, star_zero, mul_zero, Finset.sum_const_zero, zero_add]
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, show (0 : Qubit) ≠ 1 by decide,
              show (1 : Qubit) ≠ 0 by decide, ite_true, ite_false, mul_zero, add_zero, zero_add]
            have h01 : R0 ((c1, 0), k1) ((c2, 1), k1) = 0 := by rw [hR0_entry]; simp
            have h10 : R0 ((c1, 1), k1) ((c2, 0), k1) = 0 := by rw [hR0_entry]; simp
            rw [h01, h10]; ring
          · simp [hm0, hm1]
      · intro my _ hmy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmy
        apply Finset.sum_eq_zero; intro y1 _
        rw [if_neg (by rintro (rfl | rfl) <;> [exact hmy.1 rfl; exact hmy.2 rfl])]
    simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
    exact h0
  -- Step 4: Extract the two diagonal-conjugation equations from `(c1, c2) = (1, 0)` and `(0, 0)`!
  have hConj1 : U0 * Matrix.diagonal ![(w00 + w10 : ℂ), (w01 + w11 : ℂ)] * U0ᴴ =
      U1 * Matrix.diagonal ![(w00 + w10 : ℂ), (w01 + w11 : ℂ)] * U1ᴴ := by
    ext b1 b2
    have hE := hHG_eval 1 0 b1 b2
    have hD0 : Matrix.diagonal ![R0 ((1, 0), k0) ((0, 0), k0), R0 ((1, 1), k0) ((0, 1), k0)] =
        (r * q0) • Matrix.diagonal ![(w00 + w10 : ℂ), (w01 + w11 : ℂ)] := by
      ext r1 r2
      fin_cases r1 <;> fin_cases r2
      · change R0 ((1, 0), k0) ((0, 0), k0) = (r * q0) * ((w00 : ℂ) + (w10 : ℂ))
        rw [hR0_entry, if_pos rfl, if_pos rfl, hR10i k0, hR11i k0, hS0i, hS0j]
        simp only [star_mul']
        calc (w00 : ℂ) * (r * g (0, k0) (0, i0)) * star (g (0, k0) (0, j0)) +
              (w10 : ℂ) * ((((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * (s0 * g (0, k0) (0, i0))) *
                (star s0 * star (g (0, k0) (0, j0)))
            = (w00 : ℂ) * r * q0 +
              (w10 : ℂ) * ((((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * (s0 * star s0)) * q0 := by dsimp only [q0]; ring
          _ = r * q0 * ((w00 : ℂ) + (w10 : ℂ)) := by rw [hFac1]; ring
      · simp
      · simp
      · change R0 ((1, 1), k0) ((0, 1), k0) = (r * q0) * ((w01 : ℂ) + (w11 : ℂ))
        rw [hR0_entry, if_pos rfl, if_neg (by decide : (1 : Qubit) ≠ 0), hR10i k0, hR11i k0, hS0i, hS0j]
        simp only [star_mul']
        calc (w01 : ℂ) * (r * g (0, k0) (0, i0)) * star (g (0, k0) (0, j0)) +
              (w11 : ℂ) * ((((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * (s0 * g (0, k0) (0, i0))) *
                (star s0 * star (g (0, k0) (0, j0)))
            = (w01 : ℂ) * r * q0 +
              (w11 : ℂ) * ((((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * (s0 * star s0)) * q0 := by dsimp only [q0]; ring
          _ = r * q0 * ((w01 : ℂ) + (w11 : ℂ)) := by rw [hFac1]; ring
    have hD1 : Matrix.diagonal ![R0 ((1, 0), k1) ((0, 0), k1), R0 ((1, 1), k1) ((0, 1), k1)] =
        (-(r * q0)) • Matrix.diagonal ![(w00 + w10 : ℂ), (w01 + w11 : ℂ)] := by
      ext r1 r2
      fin_cases r1 <;> fin_cases r2
      · change R0 ((1, 0), k1) ((0, 0), k1) = (-(r * q0)) * ((w00 : ℂ) + (w10 : ℂ))
        rw [hR0_entry, if_pos rfl, if_pos rfl, hR10i k1, hR11i k1, hS1i, hS1j]
        simp only [star_mul', star_neg]
        calc (w00 : ℂ) * (r * g (0, k1) (0, i0)) * star (g (0, k1) (0, j0)) +
              (w10 : ℂ) * ((((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * (-s0 * g (0, k1) (0, i0))) *
                (-star s0 * star (g (0, k1) (0, j0)))
            = (w00 : ℂ) * r * q1 +
              (w10 : ℂ) * ((((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * (s0 * star s0)) * q1 := by dsimp only [q1]; ring
          _ = -(r * q0) * ((w00 : ℂ) + (w10 : ℂ)) := by rw [hFac1, hq1_eq]; ring
      · simp
      · simp
      · change R0 ((1, 1), k1) ((0, 1), k1) = (-(r * q0)) * ((w01 : ℂ) + (w11 : ℂ))
        rw [hR0_entry, if_pos rfl, if_neg (by decide : (1 : Qubit) ≠ 0), hR10i k1, hR11i k1, hS1i, hS1j]
        simp only [star_mul', star_neg]
        calc (w01 : ℂ) * (r * g (0, k1) (0, i0)) * star (g (0, k1) (0, j0)) +
              (w11 : ℂ) * ((((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * (-s0 * g (0, k1) (0, i0))) *
                (-star s0 * star (g (0, k1) (0, j0)))
            = (w01 : ℂ) * r * q1 +
              (w11 : ℂ) * ((((lam ^ 2 / mu ^ 2 : ℝ) : ℂ) * r) * (s0 * star s0)) * q1 := by dsimp only [q1]; ring
          _ = -(r * q0) * ((w01 : ℂ) + (w11 : ℂ)) := by rw [hFac1, hq1_eq]; ring
    rw [hD0, hD1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul] at hE
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hE
    have hDiff : (r * q0) * ((U0 * Matrix.diagonal ![(w00 + w10 : ℂ), (w01 + w11 : ℂ)] * U0ᴴ) b1 b2 -
        (U1 * Matrix.diagonal ![(w00 + w10 : ℂ), (w01 + w11 : ℂ)] * U1ᴴ) b1 b2) = 0 := by
      linear_combination hE
    exact sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left (mul_ne_zero hr_ne hq0_ne))
  -- Now split on `w00 + w10 ≠ w01 + w11` vs `lam ^ 2 ≠ 1 / 2`!
  by_cases hpB_ne : (w00 + w10 : ℂ) ≠ (w01 + w11 : ℂ)
  · exact isDiag2x2_of_conj_diag_eq U0 U1 hU0_l hU1_r _ _ hpB_ne hConj1
  · push_neg at hpB_ne
    have hTr : w00 + w01 + w10 + w11 = 1 := by
      have h1 := ctx.ω.trace_one
      have hSum : Matrix.trace ctx.ω.matrix = (w00 : ℂ) + (w01 : ℂ) + (w10 : ℂ) + (w11 : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hωDiag]
        norm_num; ring
      rw [hSum] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
      linarith
    have hpB_eq : w00 + w10 = 1 / 2 := by
      have hre := congrArg Complex.re hpB_ne
      simp only [Complex.add_re, Complex.ofReal_re] at hre
      linarith
    have hlam_ne : lam ^ 2 ≠ 1 / 2 := hCond.resolve_right (by intro h'; exact h' hpB_eq)
    let α : ℝ := mu ^ 2 / lam ^ 2
    have hConj0 : U0 * Matrix.diagonal ![(w00 : ℂ) + (α : ℂ) * (w10 : ℂ), (w01 : ℂ) + (α : ℂ) * (w11 : ℂ)] * U0ᴴ =
        U1 * Matrix.diagonal ![(w00 : ℂ) + (α : ℂ) * (w10 : ℂ), (w01 : ℂ) + (α : ℂ) * (w11 : ℂ)] * U1ᴴ := by
      ext b1 b2
      have hE := hHG_eval 0 0 b1 b2
      have hD0 : Matrix.diagonal ![R0 ((0, 0), k0) ((0, 0), k0), R0 ((0, 1), k0) ((0, 1), k0)] =
          q0 • Matrix.diagonal ![(w00 : ℂ) + (α : ℂ) * (w10 : ℂ), (w01 : ℂ) + (α : ℂ) * (w11 : ℂ)] := by
        ext r1 r2
        fin_cases r1 <;> fin_cases r2
        · change R0 ((0, 0), k0) ((0, 0), k0) = q0 * ((w00 : ℂ) + (α : ℂ) * (w10 : ℂ))
          rw [hR0_entry, if_pos rfl, if_pos rfl, hS0i, hS0j]
          simp only [star_mul']
          calc (w00 : ℂ) * g (0, k0) (0, i0) * star (g (0, k0) (0, j0)) +
                (w10 : ℂ) * (s0 * g (0, k0) (0, i0)) * (star s0 * star (g (0, k0) (0, j0)))
              = q0 * ((w00 : ℂ) + (s0 * star s0) * (w10 : ℂ)) := by dsimp only [q0]; ring
            _ = q0 * ((w00 : ℂ) + (α : ℂ) * (w10 : ℂ)) := by rw [hs0_sq]
        · simp
        · simp
        · change R0 ((0, 1), k0) ((0, 1), k0) = q0 * ((w01 : ℂ) + (α : ℂ) * (w11 : ℂ))
          rw [hR0_entry, if_pos rfl, if_neg (by decide : (1 : Qubit) ≠ 0), hS0i, hS0j]
          simp only [star_mul']
          calc (w01 : ℂ) * g (0, k0) (0, i0) * star (g (0, k0) (0, j0)) +
                (w11 : ℂ) * (s0 * g (0, k0) (0, i0)) * (star s0 * star (g (0, k0) (0, j0)))
              = q0 * ((w01 : ℂ) + (s0 * star s0) * (w11 : ℂ)) := by dsimp only [q0]; ring
            _ = q0 * ((w01 : ℂ) + (α : ℂ) * (w11 : ℂ)) := by rw [hs0_sq]
      have hD1 : Matrix.diagonal ![R0 ((0, 0), k1) ((0, 0), k1), R0 ((0, 1), k1) ((0, 1), k1)] =
          (-q0) • Matrix.diagonal ![(w00 : ℂ) + (α : ℂ) * (w10 : ℂ), (w01 : ℂ) + (α : ℂ) * (w11 : ℂ)] := by
        ext r1 r2
        fin_cases r1 <;> fin_cases r2
        · change R0 ((0, 0), k1) ((0, 0), k1) = (-q0) * ((w00 : ℂ) + (α : ℂ) * (w10 : ℂ))
          rw [hR0_entry, if_pos rfl, if_pos rfl, hS1i, hS1j]
          simp only [star_mul', star_neg]
          calc (w00 : ℂ) * g (0, k1) (0, i0) * star (g (0, k1) (0, j0)) +
                (w10 : ℂ) * (-s0 * g (0, k1) (0, i0)) * (-star s0 * star (g (0, k1) (0, j0)))
              = q1 * ((w00 : ℂ) + (s0 * star s0) * (w10 : ℂ)) := by dsimp only [q1]; ring
            _ = (-q0) * ((w00 : ℂ) + (α : ℂ) * (w10 : ℂ)) := by rw [hs0_sq, hq1_eq]
        · simp
        · simp
        · change R0 ((0, 1), k1) ((0, 1), k1) = (-q0) * ((w01 : ℂ) + (α : ℂ) * (w11 : ℂ))
          rw [hR0_entry, if_pos rfl, if_neg (by decide : (1 : Qubit) ≠ 0), hS1i, hS1j]
          simp only [star_mul', star_neg]
          calc (w01 : ℂ) * g (0, k1) (0, i0) * star (g (0, k1) (0, j0)) +
                (w11 : ℂ) * (-s0 * g (0, k1) (0, i0)) * (-star s0 * star (g (0, k1) (0, j0)))
              = q1 * ((w01 : ℂ) + (s0 * star s0) * (w11 : ℂ)) := by dsimp only [q1]; ring
            _ = (-q0) * ((w01 : ℂ) + (α : ℂ) * (w11 : ℂ)) := by rw [hs0_sq, hq1_eq]
      rw [hD0, hD1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul] at hE
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hE
      have hDiff : q0 * ((U0 * Matrix.diagonal ![(w00 : ℂ) + (α : ℂ) * (w10 : ℂ), (w01 : ℂ) + (α : ℂ) * (w11 : ℂ)] * U0ᴴ) b1 b2 -
          (U1 * Matrix.diagonal ![(w00 : ℂ) + (α : ℂ) * (w10 : ℂ), (w01 : ℂ) + (α : ℂ) * (w11 : ℂ)] * U1ᴴ) b1 b2) = 0 := by
        linear_combination hE
      exact sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left hq0_ne)
    have hDiffNe : (w00 : ℂ) + (α : ℂ) * (w10 : ℂ) ≠ (w01 : ℂ) + (α : ℂ) * (w11 : ℂ) := by
      intro hEq
      have hRe := congrArg Complex.re hEq
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hRe
      have hα_ne1 : α ≠ 1 := by
        intro h1; dsimp only [α] at h1
        have hEqSq : mu ^ 2 = lam ^ 2 := (div_eq_one_iff_eq (pow_ne_zero 2 hlam0.ne')).mp h1
        exact hlam_ne (by linarith [hsq, hEqSq])
      have hw01_eq : w01 + w11 = 1 / 2 := by linarith
      have hw10_eq : (α - 1) * (w10 - w11) = 0 := by nlinarith
      have hw1011 : w10 = w11 := sub_eq_zero.mp ((mul_eq_zero.mp hw10_eq).resolve_left (sub_ne_zero.mpr hα_ne1))
      have hw0001 : w00 = w01 := by linarith
      apply hDet; rw [hw0001, hw1011]
    exact isDiag2x2_of_conj_diag_eq U0 U1 hU0_l hU1_r _ _ hDiffNe hConj0

end Rank2TypeIContinued


section Rank2TypeII

/-- **Universal `≤ 2` Row-Support Unitary Block Lemma (`unitary_row_supp_le_two_block`):**
If `{v i}` is an orthonormal basis of `ℂ^M` (`∑ k, star (v i k) * v j k = δ_{i,j}`) such that
every row `k` has at most 2 nonzero entries, then EVERY column `v i` has EITHER:
1. `|supp(v i)| = 1` (`∃ k0, ∀ k, v i k ≠ 0 → k = k0`), OR
2. an exact isolated `2 × 2` unitary block (`∃ j k0 k1, j ≠ i ∧ k0 ≠ k1 ∧
   v i k0 ≠ 0 ∧ v i k1 ≠ 0 ∧ v j k0 ≠ 0 ∧ v j k1 ≠ 0 ∧
   (∀ k, v i k ≠ 0 → k = k0 ∨ k = k1) ∧ (∀ k, v j k ≠ 0 → k = k0 ∨ k = k1) ∧
   (∀ l, v l k0 ≠ 0 → l = i ∨ l = j) ∧ (∀ l, v l k1 ≠ 0 → l = i ∨ l = j)`). -/
lemma unitary_row_supp_le_two_block {M : Type*} [Fintype M] [DecidableEq M]
    (v : M → M → ℂ)
    (hCol : ∀ i j : M, ∑ k : M, star (v i k) * v j k = if i = j then 1 else 0)
    (hRowLe2 : ∀ k i1 i2 i3 : M, i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
      v i1 k ≠ 0 → v i2 k ≠ 0 → v i3 k = 0)
    (i : M) :
    (∃ k0 : M, v i k0 ≠ 0 ∧ ∀ k : M, v i k ≠ 0 → k = k0) ∨
    (∃ j k0 k1 : M, j ≠ i ∧ k0 ≠ k1 ∧
      v i k0 ≠ 0 ∧ v i k1 ≠ 0 ∧ v j k0 ≠ 0 ∧ v j k1 ≠ 0 ∧
      (∀ k : M, v i k ≠ 0 → k = k0 ∨ k = k1) ∧
      (∀ k : M, v j k ≠ 0 → k = k0 ∨ k = k1) ∧
      (∀ l : M, v l k0 ≠ 0 → l = i ∨ l = j) ∧
      (∀ l : M, v l k1 ≠ 0 → l = i ∨ l = j)) := by
  -- Extract row orthonormality from `Vᴴ * V = 1 → V * Vᴴ = 1` where `V k i = v i k`.
  let V : CMatrix M M := fun k j => v j k
  have hVhV : Vᴴ * V = 1 := by
    ext i1 i2; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, V]
    exact hCol i1 i2
  have hVVh : V * Vᴴ = 1 := mul_eq_one_comm.mp hVhV
  have hRowNorm : ∀ k : M, ∑ l : M, ‖v l k‖ ^ 2 = 1 := fun k => by
    have h := congrArg Complex.re (congrFun (congrFun hVVh k) k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, V, Complex.one_re] at h
    rw [← h, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hColNorm : ∀ j : M, ∑ k : M, ‖v j k‖ ^ 2 = 1 := fun j => by
    have h := congrArg Complex.re (hCol j j)
    rw [if_pos rfl, Complex.one_re] at h
    rw [← h, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  -- Pick `k0` with `v i k0 ≠ 0`.
  obtain ⟨k0, _, hk0⟩ : ∃ k0 ∈ (Finset.univ : Finset M), ‖v i k0‖ ^ 2 ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero; rw [hColNorm i]; exact one_ne_zero
  have hvik0 : v i k0 ≠ 0 := fun hz => hk0 (by simp [hz])
  by_cases hSingle : ∀ k : M, v i k ≠ 0 → k = k0
  · exact Or.inl ⟨k0, hvik0, hSingle⟩
  · push_neg at hSingle
    obtain ⟨k1', hvik1', hk1'ne⟩ := hSingle
    -- Since `v i` has at least two nonzero entries (`k0, k1'`), `‖v i k0‖^2 < 1`, so some `j ≠ i` has `v j k0 ≠ 0`.
    have hNormLt1 : ‖v i k0‖ ^ 2 < 1 := by
      have h1 := hColNorm i
      have hSub : ‖v i k0‖ ^ 2 + ‖v i k1'‖ ^ 2 ≤ ∑ k : M, ‖v i k‖ ^ 2 := by
        rw [← Finset.sum_pair (f := fun k => ‖v i k‖ ^ 2) hk1'ne.symm]
        exact Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
      have hPos : 0 < ‖v i k1'‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvik1')
      linarith
    have hExJ : ∃ j : M, j ≠ i ∧ v j k0 ≠ 0 := by
      by_contra hNo; push_neg at hNo
      have hRow := hRowNorm k0
      rw [Finset.sum_eq_single i] at hRow
      · linarith
      · intro l _ hli; simp [hNo l hli]
      · intro h0; exact (h0 (Finset.mem_univ i)).elim
    obtain ⟨j, hji, hvjk0⟩ := hExJ
    -- By orthogonality `⟨v i | v j⟩ = 0` and `star (v i k0) * v j k0 ≠ 0`, some `k1 ≠ k0` has `v i k1 ≠ 0 ∧ v j k1 ≠ 0`.
    have hExK1 : ∃ k1 : M, k1 ≠ k0 ∧ v i k1 ≠ 0 ∧ v j k1 ≠ 0 := by
      by_contra hNo; push_neg at hNo
      have hOrtho := hCol i j
      rw [if_neg hji.symm, Finset.sum_eq_single k0] at hOrtho
      · exact mul_ne_zero (star_ne_zero.mpr hvik0) hvjk0 hOrtho
      · intro k _ hkne
        by_cases hvi : v i k = 0
        · simp [hvi]
        · rw [hNo k hkne hvi, mul_zero]
      · intro h0; exact (h0 (Finset.mem_univ k0)).elim
    obtain ⟨k1, hk10, hvik1, hvjk1⟩ := hExK1
    -- Both row `k0` and row `k1` are supported strictly inside `{i, j}` by `hRowLe2`!
    have hRow0 : ∀ l : M, v l k0 ≠ 0 → l = i ∨ l = j := by
      intro l hl; by_contra hne; push_neg at hne
      exact hl (hRowLe2 k0 i j l hji.symm hne.1.symm hne.2.symm hvik0 hvjk0)
    have hRow1 : ∀ l : M, v l k1 ≠ 0 → l = i ∨ l = j := by
      intro l hl; by_contra hne; push_neg at hne
      exact hl (hRowLe2 k1 i j l hji.symm hne.1.symm hne.2.symm hvik1 hvjk1)
    have hSumR0 : ‖v i k0‖ ^ 2 + ‖v j k0‖ ^ 2 = 1 := by
      have h := hRowNorm k0
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset M)), Finset.sum_pair hji.symm] at h
      · exact h
      · intro l _ hl; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have hz : v l k0 = 0 := by by_contra hne; rcases hRow0 l hne with rfl | rfl <;> [exact hl.1 rfl; exact hl.2 rfl]
        simp [hz]
    have hSumR1 : ‖v i k1‖ ^ 2 + ‖v j k1‖ ^ 2 = 1 := by
      have h := hRowNorm k1
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset M)), Finset.sum_pair hji.symm] at h
      · exact h
      · intro l _ hl; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have hz : v l k1 = 0 := by by_contra hne; rcases hRow1 l hne with rfl | rfl <;> [exact hl.1 rfl; exact hl.2 rfl]
        simp [hz]
    have hCi_le : ‖v i k0‖ ^ 2 + ‖v i k1‖ ^ 2 ≤ 1 := by
      rw [← hColNorm i, ← Finset.sum_pair (f := fun k => ‖v i k‖ ^ 2) hk10.symm]
      exact Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
    have hCj_le : ‖v j k0‖ ^ 2 + ‖v j k1‖ ^ 2 ≤ 1 := by
      rw [← hColNorm j, ← Finset.sum_pair (f := fun k => ‖v j k‖ ^ 2) hk10.symm]
      exact Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
    have hCi_eq : ‖v i k0‖ ^ 2 + ‖v i k1‖ ^ 2 = 1 := by linarith
    have hCj_eq : ‖v j k0‖ ^ 2 + ‖v j k1‖ ^ 2 = 1 := by linarith
    have hColI : ∀ k : M, v i k ≠ 0 → k = k0 ∨ k = k1 := by
      intro k hk; by_contra hne; push_neg at hne
      have h3 : ‖v i k0‖ ^ 2 + ‖v i k1‖ ^ 2 + ‖v i k‖ ^ 2 ≤ 1 := by
        rw [← hColNorm i]
        have hSub : ∑ x ∈ ({k0, k1, k} : Finset M), ‖v i x‖ ^ 2 ≤ ∑ x : M, ‖v i x‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
        have hEval : ∑ x ∈ ({k0, k1, k} : Finset M), ‖v i x‖ ^ 2 = ‖v i k0‖ ^ 2 + ‖v i k1‖ ^ 2 + ‖v i k‖ ^ 2 := by
          rw [Finset.sum_insert (by simp [hk10.symm, hne.1.symm]), Finset.sum_pair hne.2.symm]; ring
        linarith
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hk)]
    have hColJ : ∀ k : M, v j k ≠ 0 → k = k0 ∨ k = k1 := by
      intro k hk; by_contra hne; push_neg at hne
      have h3 : ‖v j k0‖ ^ 2 + ‖v j k1‖ ^ 2 + ‖v j k‖ ^ 2 ≤ 1 := by
        rw [← hColNorm j]
        have hSub : ∑ x ∈ ({k0, k1, k} : Finset M), ‖v j x‖ ^ 2 ≤ ∑ x : M, ‖v j x‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
        have hEval : ∑ x ∈ ({k0, k1, k} : Finset M), ‖v j x‖ ^ 2 = ‖v j k0‖ ^ 2 + ‖v j k1‖ ^ 2 + ‖v j k‖ ^ 2 := by
          rw [Finset.sum_insert (by simp [hk10.symm, hne.1.symm]), Finset.sum_pair hne.2.symm]; ring
        linarith
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hk)]
    exact Or.inr ⟨j, k0, k1, hji, hk10.symm, hvik0, hvik1, hvjk0, hvjk1, hColI, hColJ, hRow0, hRow1⟩

/-- **Positive Decomposition of `reducedA ω` in Type-II Normal Form (`r2_typeII_reducedA_pos_decomp`):**
When `Module.finrank ℂ (sliceSubspaceA ω.matrix) = 2` and `sliceSubspaceA ω.matrix = span {|ψ0⟩⟨ψ0|, |ψ1⟩⟨ψ1|}`
with `ψ0 = ![c, s]`, `ψ1 = ![c, -s]`, `0 < α < 1`, there exist strictly positive `t0, t1 : ℝ`
(`0 < t0`, `0 < t1`, `t0 + t1 = 1`) such that `reducedA ω.matrix = t0 • |ψ0⟩⟨ψ0| + t1 • |ψ1⟩⟨ψ1|`. -/
theorem r2_typeII_reducedA_pos_decomp (ω : Density Path)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hSpan : sliceSubspaceA ω.matrix =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)]))}) :
    let c : ℂ := ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)
    let s : ℂ := ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)
    let ψ0 : Qubit → ℂ := ![c, s]
    let ψ1 : Qubit → ℂ := ![c, -s]
    ∃ t0 t1 : ℝ, 0 < t0 ∧ 0 < t1 ∧ t0 + t1 = 1 ∧
      reducedA ω.matrix = (t0 : ℂ) • Matrix.vecMulVec ψ0 (star ψ0) +
        (t1 : ℂ) • Matrix.vecMulVec ψ1 (star ψ1) := by
  intro c s ψ0 ψ1
  have hRedMem : reducedA ω.matrix ∈ sliceSubspaceA ω.matrix := reducedA_mem_sliceSubspaceA ω.matrix
  rw [hSpan, Submodule.mem_span_pair] at hRedMem
  obtain ⟨z0, z1, hEq⟩ := hRedMem
  change z0 • Matrix.vecMulVec ψ0 (star ψ0) + z1 • Matrix.vecMulVec ψ1 (star ψ1) = reducedA ω.matrix at hEq
  have hc_pos : 0 < Real.sqrt ((1 + α) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hs_pos : 0 < Real.sqrt ((1 - α) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hc2 : c * c = (((1 + α) / 2 : ℝ) : ℂ) := by
    simp only [c, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 + α) / 2)]
  have hs2 : s * s = (((1 - α) / 2 : ℝ) : ℂ) := by
    simp only [s, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 - α) / 2)]
  -- Check that `reducedA ω.matrix` is strictly positive definite on every nonzero vector `u : Qubit → ℂ`!
  have hRedPosDef : ∀ u : Qubit → ℂ, u ≠ 0 → 0 < (star u ⬝ᵥ (reducedA ω.matrix).mulVec u).re ∧
      (star u ⬝ᵥ (reducedA ω.matrix).mulVec u).im = 0 := by
    intro u hu
    have hVal : ∀ b : Qubit,
        let w : Path → ℂ := fun p => if p.2 = b then u p.1 else 0
        0 ≤ (star w ⬝ᵥ ω.matrix.mulVec w).re ∧ (star w ⬝ᵥ ω.matrix.mulVec w).im = 0 := by
      intro b w
      have h0 := Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp ω.positive).2 w)
      exact ⟨h0.1, h0.2.symm⟩
    have hSumEq : star u ⬝ᵥ (reducedA ω.matrix).mulVec u =
        ∑ b : Qubit,
          let w : Path → ℂ := fun p => if p.2 = b then u p.1 else 0
          star w ⬝ᵥ ω.matrix.mulVec w := by
      simp only [dotProduct, Matrix.mulVec, reducedA, Pi.star_apply]
      trans (∑ b : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, star (u a1) * (ω.matrix (a1, b) (a2, b) * u a2))
      · trans (∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b : Qubit, star (u a1) * (ω.matrix (a1, b) (a2, b) * u a2))
        · refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a2 _ => by simp only [Finset.sum_mul, Finset.mul_sum]
        · rw [Finset.sum_comm]
          trans (∑ a2 : Qubit, ∑ b : Qubit, ∑ a1 : Qubit, star (u a1) * (ω.matrix (a1, b) (a2, b) * u a2))
          · refine Finset.sum_congr rfl fun a2 _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun b _ => ?_
        symm
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
        · refine Finset.sum_congr rfl fun a1 _ => ?_
          simp only [ite_true]
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a2 _ => by simp
          · intro b2 _ hb2; apply Finset.sum_eq_zero; intro a2 _; simp [hb2]
          · intro h0; exact (h0 (Finset.mem_univ b)).elim
        · intro b1 _ hb1; apply Finset.sum_eq_zero; intro a1 _; simp [hb1]
        · intro h0; exact (h0 (Finset.mem_univ b)).elim
    have hIm : (star u ⬝ᵥ (reducedA ω.matrix).mulVec u).im = 0 := by
      rw [hSumEq, Complex.im_sum]
      exact Finset.sum_eq_zero fun b _ => (hVal b).2
    have hReGe : 0 ≤ (star u ⬝ᵥ (reducedA ω.matrix).mulVec u).re := by
      rw [hSumEq, Complex.re_sum]
      exact Finset.sum_nonneg fun b _ => (hVal b).1
    refine ⟨lt_of_le_of_ne hReGe (fun hZero => ?_), hIm⟩
    -- If `re = 0`, then for both `b`, `wᴴ ω w = 0`, so `ω *ᵥ w = 0`, forcing `sliceA ω O *ᵥ u = 0` for all `O`!
    have hBothZero : ∀ b : Qubit,
        let w : Path → ℂ := fun p => if p.2 = b then u p.1 else 0
        ω.matrix.mulVec w = 0 := by
      intro b w
      have hRe0 : (star w ⬝ᵥ ω.matrix.mulVec w).re = 0 := by
        have hSumRe : ∑ b' : Qubit,
            (let wb : Path → ℂ := fun p => if p.2 = b' then u p.1 else 0
             star wb ⬝ᵥ ω.matrix.mulVec wb).re = 0 := by
          rw [← Complex.re_sum, ← hSumEq, ← hZero]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => (hVal b').1).mp hSumRe b (Finset.mem_univ b)
      have hDot0 : star w ⬝ᵥ ω.matrix.mulVec w = 0 := Complex.ext hRe0 (hVal b).2
      -- Standard PSD kernel lemma: `wᴴ M w = 0 → M *ᵥ w = 0`.
      have hHerm := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ω.positive).1
      have hNonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ω.positive).2
      have hCross : ∀ y : Path → ℂ, (star y ⬝ᵥ ω.matrix.mulVec w).re = 0 := by
        intro y
        let z : ℂ := star y ⬝ᵥ ω.matrix.mulVec w
        have hSym : star w ⬝ᵥ ω.matrix.mulVec y = star z := by
          have h1 : star (star y ⬝ᵥ ω.matrix.mulVec w) = star (ω.matrix.mulVec w) ⬝ᵥ y := by
            simp only [dotProduct, star_sum, star_mul', star_star, mul_comm, Pi.star_apply]
          rw [show star z = star (ω.matrix.mulVec w) ⬝ᵥ y from h1]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hpq : star (ω.matrix p q) = ω.matrix q p := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm.eq q) p
          rw [hpq]; ring
        have hQuad : ∀ t : ℝ, 0 ≤ 2 * t * z.re + t ^ 2 * (star y ⬝ᵥ ω.matrix.mulVec y).re := by
          intro t
          let v' : Path → ℂ := w + (t : ℂ) • y
          have hv' := (Complex.nonneg_iff.mp (hNonneg v')).1
          have hExp : star v' ⬝ᵥ ω.matrix.mulVec v' =
              star w ⬝ᵥ ω.matrix.mulVec w + (t : ℂ) * (star w ⬝ᵥ ω.matrix.mulVec y + star y ⬝ᵥ ω.matrix.mulVec w) +
              ((t ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ ω.matrix.mulVec y) := by
            simp only [v', Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul,
              dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
            have hst : star (t : ℂ) = (t : ℂ) := by simp
            rw [hst, Complex.ofReal_pow]; ring
          rw [hExp, hDot0, zero_add, hSym] at hv'
          have hRe : ((t : ℂ) * (star z + z) + ((t ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ ω.matrix.mulVec y)).re =
              2 * t * z.re + t ^ 2 * (star y ⬝ᵥ ω.matrix.mulVec y).re := by
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.star_def, Complex.conj_re]
            ring
          linarith
        by_contra hne
        let a : ℝ := (star y ⬝ᵥ ω.matrix.mulVec y).re
        have ha : 0 ≤ a := (Complex.nonneg_iff.mp (hNonneg y)).1
        have hPick := hQuad (-z.re / (a + 1))
        have hPos : 0 < a + 1 := by linarith
        have hNeg : 2 * (-z.re / (a + 1)) * z.re + (-z.re / (a + 1)) ^ 2 * a < 0 := by
          have h1 : 2 * (-z.re / (a + 1)) * z.re + (-z.re / (a + 1)) ^ 2 * a =
              -(z.re ^ 2 * (a + 2)) / (a + 1) ^ 2 := by field_simp [hPos.ne']; ring
          rw [h1]
          exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero hne]) (sq_pos_of_pos hPos)
        linarith
      ext p
      let ep : Path → ℂ := Pi.single (M := fun _ => ℂ) p (1 : ℂ)
      have hRe0 := hCross ep
      have hIm0 := hCross (Complex.I • ep)
      have hEval1 : star ep ⬝ᵥ ω.matrix.mulVec w = (ω.matrix.mulVec w) p := by
        simp [ep, dotProduct, Pi.single_apply]
      have hEvalI : star (Complex.I • ep) ⬝ᵥ ω.matrix.mulVec w =
          (-Complex.I) * (ω.matrix.mulVec w) p := by
        rw [star_smul, smul_dotProduct, hEval1]; simp
      rw [hEval1] at hRe0
      rw [hEvalI] at hIm0
      have hImEq : ((ω.matrix.mulVec w) p).im = 0 := by
        simpa [Complex.mul_re] using hIm0
      exact Complex.ext hRe0 hImEq
    -- Therefore EVERY `Y ∈ sliceSubspaceA ω.matrix` satisfies `Y.mulVec u = 0`!
    have hAnnSlice : ∀ Y ∈ sliceSubspaceA ω.matrix, Y.mulVec u = 0 := by
      rintro _ ⟨O, rfl⟩
      ext a1
      simp only [Matrix.mulVec, dotProduct, sliceALinear, LinearMap.coe_mk, AddHom.coe_mk, sliceA,
        Pi.zero_apply]
      trans (∑ b2 : Qubit, ∑ b1 : Qubit, O b2 b1 *
          (ω.matrix.mulVec (fun p => if p.2 = b2 then u p.1 else 0)) (a1, b1))
      · trans (∑ a2 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
            ω.matrix (a1, b1) (a2, b2) * O b2 b1 * u a2)
        · refine Finset.sum_congr rfl fun a2 _ => by simp only [Finset.sum_mul]
        · rw [Finset.sum_comm]
          trans (∑ b1 : Qubit, ∑ b2 : Qubit, ∑ a2 : Qubit,
              ω.matrix (a1, b1) (a2, b2) * O b2 b1 * u a2)
          · refine Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b1 _ => ?_
            simp only [Matrix.mulVec, dotProduct]
            symm
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b2]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a2 _ => by simp [mul_comm, mul_left_comm]
            · intro b' _ hb'; apply Finset.sum_eq_zero; intro a2 _; simp [hb']
            · intro h0; exact (h0 (Finset.mem_univ b2)).elim
      · exact Finset.sum_eq_zero fun b2 _ => Finset.sum_eq_zero fun b1 _ => by
          rw [hBothZero b2]; simp
    have hP0_mem : Matrix.vecMulVec ψ0 (star ψ0) ∈ sliceSubspaceA ω.matrix := by
      rw [hSpan]; exact Submodule.subset_span (Or.inl rfl)
    have hP1_mem : Matrix.vecMulVec ψ1 (star ψ1) ∈ sliceSubspaceA ω.matrix := by
      rw [hSpan]; exact Submodule.subset_span (Or.inr rfl)
    have hU0 := congrFun (hAnnSlice _ hP0_mem) 0
    have hU1 := congrFun (hAnnSlice _ hP1_mem) 0
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two,
      ψ0, ψ1, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, star_neg] at hU0 hU1
    have hsc : star c = c := by simp [c]
    have hss : star s = s := by simp [s]
    rw [hsc, hss] at hU0 hU1
    have hAdd : (2 * c * c) * u 0 = 0 := by linear_combination hU0 + hU1
    have hSub : (2 * c * s) * u 1 = 0 := by linear_combination hU0 - hU1
    have hu0 : u 0 = 0 := (mul_eq_zero.mp hAdd).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hc_ne) hc_ne)
    have hu1 : u 1 = 0 := (mul_eq_zero.mp hSub).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hc_ne) hs_ne)
    apply hu; ext a; fin_cases a <;> assumption
  -- Test `hRedPosDef` on `u0 := ![s, c]` (`⊥ ψ1`) and `u1 := ![s, -c]` (`⊥ ψ0`)!
  let u0 : Qubit → ℂ := ![s, c]
  let u1 : Qubit → ℂ := ![s, -c]
  have hu0_ne : u0 ≠ 0 := fun h => hc_ne (by simpa [u0] using congrFun h 1)
  have hu1_ne : u1 ≠ 0 := fun h => hs_ne (by simpa [u1] using congrFun h 0)
  have hsc : star c = c := by simp [c]
  have hss : star s = s := by simp [s]
  have hEval0 : star u0 ⬝ᵥ (reducedA ω.matrix).mulVec u0 = z0 * ((2 * c * s) * (2 * c * s)) := by
    rw [← hEq]
    simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, Fin.sum_univ_two, u0, ψ0, ψ1, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_neg, hsc, hss]
    ring
  have hEval1 : star u1 ⬝ᵥ (reducedA ω.matrix).mulVec u1 = z1 * ((2 * c * s) * (2 * c * s)) := by
    rw [← hEq]
    simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, Fin.sum_univ_two, u1, ψ0, ψ1, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_neg, hsc, hss]
    ring
  have hK_eq : (2 * c * s) * (2 * c * s) = ((1 - α ^ 2 : ℝ) : ℂ) := by
    calc (2 * c * s) * (2 * c * s) = 4 * (c * c) * (s * s) := by ring
      _ = 4 * (((1 + α) / 2 : ℝ) : ℂ) * (((1 - α) / 2 : ℝ) : ℂ) := by rw [hc2, hs2]
      _ = ((1 - α ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hK_pos : 0 < 1 - α ^ 2 := by nlinarith
  have hz0_real : z0 = (z0.re : ℂ) ∧ 0 < z0.re := by
    have hp := hRedPosDef u0 hu0_ne
    rw [hEval0, hK_eq] at hp
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, zero_add] at hp
    have him0 : z0.im = 0 := (mul_eq_zero.mp hp.2).resolve_right hK_pos.ne'
    have hre0 : 0 < z0.re := by nlinarith
    exact ⟨Complex.ext rfl (by simp [him0]), hre0⟩
  have hz1_real : z1 = (z1.re : ℂ) ∧ 0 < z1.re := by
    have hp := hRedPosDef u1 hu1_ne
    rw [hEval1, hK_eq] at hp
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, zero_add] at hp
    have him1 : z1.im = 0 := (mul_eq_zero.mp hp.2).resolve_right hK_pos.ne'
    have hre1 : 0 < z1.re := by nlinarith
    exact ⟨Complex.ext rfl (by simp [him1]), hre1⟩
  have hTr1 : z0.re + z1.re = 1 := by
    have hTr := trace_reducedA ω
    rw [← hEq] at hTr
    have hTrVal : Matrix.trace (z0 • Matrix.vecMulVec ψ0 (star ψ0) + z1 • Matrix.vecMulVec ψ1 (star ψ1)) =
        z0 + z1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, Fin.sum_univ_two, ψ0, ψ1, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_neg, hsc, hss]
      have h1 : c * c + s * s = 1 := by rw [hc2, hs2]; push_cast; ring
      linear_combination (z0 + z1) * h1
    rw [hTrVal] at hTr
    have hre := congrArg Complex.re hTr
    simpa using hre
  refine ⟨z0.re, z1.re, hz0_real.2, hz1_real.2, hTr1, ?_⟩
  rw [← hEq, ← hz0_real.1, ← hz1_real.1]

/-- The `Y`-eigenbasis `|±i⟩` on a qubit: `uY 0 = (1, i)/√2`, `uY 1 = (1, -i)/√2`. -/
def uY (s : Qubit) : Qubit → ℂ :=
  ![((1 / Real.sqrt 2 : ℝ) : ℂ),
    if s = 0 then Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)]

lemma vecIP_uY (s t : Qubit) : vecIP (uY s) (uY t) = if s = t then 1 else 0 := by
  have h2 : (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hR]; push_cast; ring
  have hCase : ∀ x : Qubit, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hCase s with rfl | rfl <;> rcases hCase t with rfl | rfl
  · simp only [vecIP, Fin.sum_univ_two, uY, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
      Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    calc (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) +
          (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ))) * (Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ)))
        = (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (1 - Complex.I * Complex.I) := by ring
      _ = 1 := by rw [h2, Complex.I_mul_I]; ring
  · simp only [vecIP, Fin.sum_univ_two, uY, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
      show (1 : Qubit) ≠ 0 by decide, show (0 : Qubit) ≠ 1 by decide, ite_false,
      Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    calc (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) +
          (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ))) * (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ)))
        = (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (1 + Complex.I * Complex.I) := by ring
      _ = 0 := by rw [Complex.I_mul_I]; ring
  · simp only [vecIP, Fin.sum_univ_two, uY, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
      show (1 : Qubit) ≠ 0 by decide, ite_false,
      Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    calc (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) +
          (-(-Complex.I) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) * (Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ)))
        = (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (1 + Complex.I * Complex.I) := by ring
      _ = 0 := by rw [Complex.I_mul_I]; ring
  · simp only [vecIP, Fin.sum_univ_two, uY, Matrix.cons_val_zero, Matrix.cons_val_one,
      show (1 : Qubit) ≠ 0 by decide, ite_false, ite_true,
      Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    calc (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) +
          (-(-Complex.I) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) * (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ)))
        = (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (1 - Complex.I * Complex.I) := by ring
      _ = 1 := by rw [h2, Complex.I_mul_I]; ring

/-- Exact closed-form `2 × 2` pair column of a Type-II one-site gate `g`:
swaps `Y`-basis `{|uY tA⟩, |uY (1 - tA)⟩}` on the qubit with `{k0, k1}` on `M`, sending
column `i` to `|uY sA⟩` and column `j` to `|uY (1 - sA)⟩` with unit phases `z00, z10, z01, z11`
satisfying `z00 * star z01 + z10 * star z11 = 0`. -/
def IsTypeIIPairCol {M : Type*} [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (i : M) : Prop :=
  ∃ (j k0 k1 : M) (sA tA : Qubit) (z00 z10 z01 z11 : ℂ),
    j ≠ i ∧ k0 ≠ k1 ∧
    ‖z00‖ = 1 ∧ ‖z10‖ = 1 ∧ ‖z01‖ = 1 ∧ ‖z11‖ = 1 ∧
    z00 * star z01 + z10 * star z11 = 0 ∧
    (∀ a c m, g (c, m) (a, i) =
      uY sA c * (if m = k0 then z00 * star (uY tA a)
                 else if m = k1 then z10 * star (uY (1 - tA) a) else 0)) ∧
    (∀ a c m, g (c, m) (a, j) =
      uY (1 - sA) c * (if m = k0 then z01 * star (uY tA a)
                       else if m = k1 then z11 * star (uY (1 - tA) a) else 0)) ∧
    (∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = i ∨ i' = j) ∧
    (∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = i ∨ i' = j)

/-- **Adjoint-B1 `M`-Diagonal Transfer (`r2_typeII_m_diag_of_adj_b1`):**
If `g` is unitary on `Qubit × M`, `g (|ψ0⟩ ⊗ |r⟩) = |aVec r⟩ ⊗ |vVec r⟩`,
`g (|ψ1⟩ ⊗ |r⟩) = |gVec r⟩ ⊗ |wVec r⟩` with orthonormal bases `{vVec r}` and `{wVec r}`, and
`partialTraceRight (gᴴ * (X ⊗ E_{k, l}) * g) = 0` for all `k ≠ l`, then for EVERY `r, k : M`:
`M_v(X)`, `M_w(X)`, `M_{vw}(X)` are `M`-diagonal, giving scalar eigenvalues `A_X k, B_X k, D_X k`
satisfying `A_X k * vVec r k = ⟨aVec r | X | aVec r⟩ * vVec r k`,
`B_X k * wVec r k = ⟨gVec r | X | gVec r⟩ * wVec r k`,
`D_X k * wVec r k = ⟨gVec r | X | aVec r⟩ * vVec r k`, and
`star (D_X k) * vVec r k = star ⟨gVec r | X | aVec r⟩ * wVec r k`! -/
lemma r2_typeII_m_diag_of_adj_b1 {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M))
    (ψ0 ψ1 : Qubit → ℂ)
    (aVec gVec : M → Qubit → ℂ) (vVec wVec : M → M → ℂ)
    (hv_on : ∀ i j : M, vecIP (vVec i) (vVec j) = if i = j then 1 else 0)
    (hw_on : ∀ i j : M, vecIP (wVec i) (wVec j) = if i = j then 1 else 0)
    (hg0 : ∀ r c k, ∑ a : Qubit, g (c, k) (a, r) * ψ0 a = aVec r c * vVec r k)
    (hg1 : ∀ r c k, ∑ a : Qubit, g (c, k) (a, r) * ψ1 a = gVec r c * wVec r k)
    (X : CMatrix Qubit Qubit)
    (hAdjX : ∀ k l : M, k ≠ l → partialTraceRight (gᴴ * (X ⊗ₖ matUnit k l) * g) = 0) :
    ∃ (AX BX DX : M → ℂ),
      (∀ r k, AX k * vVec r k = (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec r c1) * X c1 c2 * aVec r c2) * vVec r k) ∧
      (∀ r k, BX k * wVec r k = (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * gVec r c2) * wVec r k) ∧
      (∀ r k, DX k * wVec r k = (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * aVec r c2) * vVec r k) ∧
      (∀ r k, star (DX k) * vVec r k =
        star (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * aVec r c2) * wVec r k) := by
  -- Universal trace-orthogonality identity: for ANY `u, v : Qubit → ℂ` and `k ≠ l`,
  -- `∑ r, (∑ c1 c2, star (g_v r c1) * X c1 c2 * g_u r c2) * (v_u r l * star (v_v r k)) = 0`!
  have hMdiag : ∀ (u1 u2 : Qubit → ℂ) (f1 f2 : M → Qubit → ℂ) (m1 m2 : M → M → ℂ),
      (∀ r c k, ∑ a : Qubit, g (c, k) (a, r) * u1 a = f1 r c * m1 r k) →
      (∀ r c k, ∑ a : Qubit, g (c, k) (a, r) * u2 a = f2 r c * m2 r k) →
      ∀ l k : M, l ≠ k →
        ∑ r : M, (∑ c1 : Qubit, ∑ c2 : Qubit, star (f2 r c1) * X c1 c2 * f1 r c2) *
          (m1 r l * star (m2 r k)) = 0 := by
    intro u1 u2 f1 f2 m1 m2 hf1 hf2 l k hlk
    -- Evaluate `∑ a1 a2, star (u2 a1) * (partialTraceRight (gᴴ * (X ⊗ₖ matUnit k l) * g) a1 a2) * u1 a2 = 0`!
    have h0 : ∑ a1 : Qubit, ∑ a2 : Qubit, star (u2 a1) *
        partialTraceRight (gᴴ * (X ⊗ₖ matUnit k l) * g) a1 a2 * u1 a2 = 0 := by
      rw [hAdjX k l hlk.symm]; simp
    rw [← h0]
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, matUnit]
    have hInner : ∀ r : M,
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (f2 r c1) * X c1 c2 * f1 r c2) * (m1 r l * star (m2 r k)) =
        ∑ a1 : Qubit, ∑ a2 : Qubit, star (u2 a1) *
          (∑ x : Qubit × M,
            (∑ y : Qubit × M, star (g y (a1, r)) * (X y.1 x.1 * if y.2 = k ∧ x.2 = l then 1 else 0)) *
              g x (a2, r)) * u1 a2 := by
      intro r
      have hLHS : (∑ c1 : Qubit, ∑ c2 : Qubit, star (f2 r c1) * X c1 c2 * f1 r c2) *
          (m1 r l * star (m2 r k)) =
          ∑ c1 : Qubit, ∑ c2 : Qubit,
            star (f2 r c1 * m2 r k) * X c1 c2 * (f1 r c2 * m1 r l) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c1 _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c2 _ => ?_
        rw [star_mul']; ring
      rw [hLHS]
      have hSub : ∀ c1 c2 : Qubit,
          star (f2 r c1 * m2 r k) * X c1 c2 * (f1 r c2 * m1 r l) =
          ∑ a1 : Qubit, ∑ a2 : Qubit,
            star (u2 a1) * (star (g (c1, k) (a1, r)) * X c1 c2 * g (c2, l) (a2, r)) * u1 a2 := by
        intro c1 c2
        rw [← hf1 r c2 l, ← hf2 r c1 k, star_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [star_mul']; ring
      simp_rw [hSub]
      trans (∑ a1 : Qubit, ∑ a2 : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit,
          star (u2 a1) * (star (g (c1, k) (a1, r)) * X c1 c2 * g (c2, l) (a2, r)) * u1 a2)
      · rw [Finset.sum_comm]
        trans (∑ c2 : Qubit, ∑ a1 : Qubit, ∑ c1 : Qubit, ∑ a2 : Qubit,
            star (u2 a1) * (star (g (c1, k) (a1, r)) * X c1 c2 * g (c2, l) (a2, r)) * u1 a2)
        · refine Finset.sum_congr rfl fun c2 _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          trans (∑ c2 : Qubit, ∑ a2 : Qubit, ∑ c1 : Qubit,
              star (u2 a1) * (star (g (c1, k) (a1, r)) * X c1 c2 * g (c2, l) (a2, r)) * u1 a2)
          · refine Finset.sum_congr rfl fun c2 _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a2 _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
        symm
        rw [Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single l]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c1 _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k]
          · rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c2 _ => by simp [mul_assoc]
          · intro ky _ hky; apply Finset.sum_eq_zero; intro c2 _; simp [hky]
          · intro h; exact (h (Finset.mem_univ k)).elim
        · intro lx _ hlx; apply Finset.sum_eq_zero; intro c2 _
          have hZ : ∑ y : Qubit × M, star (g y (a1, r)) * (X y.1 c2 * if y.2 = k ∧ lx = l then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun y _ => by simp [hlx]
          rw [hZ, zero_mul, mul_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ l)).elim
    simp_rw [hInner]
    rw [Finset.sum_comm]
    trans (∑ a1 : Qubit, ∑ a2 : Qubit, ∑ r : M,
        star (u2 a1) * (∑ x : Qubit × M,
          (∑ y : Qubit × M, star (g y (a1, r)) * (X y.1 x.1 * if y.2 = k ∧ x.2 = l then 1 else 0)) *
            g x (a2, r)) * u1 a2)
    · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
  -- Define the diagonal entries `AX k, BX k, DX k` of `M_v(X), M_w(X), M_{vw}(X)`!
  let AX : M → ℂ := fun k =>
    ∑ r : M, (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec r c1) * X c1 c2 * aVec r c2) * (vVec r k * star (vVec r k))
  let BX : M → ℂ := fun k =>
    ∑ r : M, (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * gVec r c2) * (wVec r k * star (wVec r k))
  let DX : M → ℂ := fun k =>
    ∑ r : M, (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * aVec r c2) * (vVec r k * star (wVec r k))
  refine ⟨AX, BX, DX, ?_, ?_, ?_, ?_⟩
  · intro r k
    have hSum : ∑ l : M, (∑ s : M, (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec s c1) * X c1 c2 * aVec s c2) *
        (vVec s k * star (vVec s l))) * vVec r l = AX k * vVec r k := by
      rw [Finset.sum_eq_single k]
      · intro l _ hlk; rw [hMdiag ψ0 ψ0 aVec aVec vVec vVec hg0 hg0 k l hlk.symm, zero_mul]
      · intro h; exact (h (Finset.mem_univ k)).elim
    rw [← hSum]
    trans (∑ s : M, ∑ l : M,
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec s c1) * X c1 c2 * aVec s c2) *
          (vVec s k * star (vVec s l)) * vVec r l)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
    rw [Finset.sum_eq_single r]
    · have hFac : ∑ l : M,
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec r c1) * X c1 c2 * aVec r c2) *
            (vVec r k * star (vVec r l)) * vVec r l =
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec r c1) * X c1 c2 * aVec r c2) * vVec r k *
            vecIP (vVec r) (vVec r) := by
        rw [vecIP, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hFac, hv_on r r, if_pos rfl, mul_one]
    · intro s _ hsr
      have hFac : ∑ l : M,
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec s c1) * X c1 c2 * aVec s c2) *
            (vVec s k * star (vVec s l)) * vVec r l =
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec s c1) * X c1 c2 * aVec s c2) * vVec s k *
            vecIP (vVec s) (vVec r) := by
        rw [vecIP, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hFac, hv_on s r, if_neg hsr, mul_zero]
    · intro h; exact (h (Finset.mem_univ r)).elim
  · intro r k
    have hSum : ∑ l : M, (∑ s : M, (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec s c1) * X c1 c2 * gVec s c2) *
        (wVec s k * star (wVec s l))) * wVec r l = BX k * wVec r k := by
      rw [Finset.sum_eq_single k]
      · intro l _ hlk; rw [hMdiag ψ1 ψ1 gVec gVec wVec wVec hg1 hg1 k l hlk.symm, zero_mul]
      · intro h; exact (h (Finset.mem_univ k)).elim
    rw [← hSum]
    trans (∑ s : M, ∑ l : M,
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec s c1) * X c1 c2 * gVec s c2) *
          (wVec s k * star (wVec s l)) * wVec r l)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
    rw [Finset.sum_eq_single r]
    · have hFac : ∑ l : M,
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * gVec r c2) *
            (wVec r k * star (wVec r l)) * wVec r l =
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * gVec r c2) * wVec r k *
            vecIP (wVec r) (wVec r) := by
        rw [vecIP, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hFac, hw_on r r, if_pos rfl, mul_one]
    · intro s _ hsr
      have hFac : ∑ l : M,
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec s c1) * X c1 c2 * gVec s c2) *
            (wVec s k * star (wVec s l)) * wVec r l =
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec s c1) * X c1 c2 * gVec s c2) * wVec s k *
            vecIP (wVec s) (wVec r) := by
        rw [vecIP, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hFac, hw_on s r, if_neg hsr, mul_zero]
    · intro h; exact (h (Finset.mem_univ r)).elim
  · intro r k
    have hSum : ∑ l : M, (∑ s : M, (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec s c1) * X c1 c2 * aVec s c2) *
        (vVec s k * star (wVec s l))) * wVec r l = DX k * wVec r k := by
      rw [Finset.sum_eq_single k]
      · intro l _ hlk; rw [hMdiag ψ0 ψ1 aVec gVec vVec wVec hg0 hg1 k l hlk.symm, zero_mul]
      · intro h; exact (h (Finset.mem_univ k)).elim
    rw [← hSum]
    trans (∑ s : M, ∑ l : M,
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec s c1) * X c1 c2 * aVec s c2) *
          (vVec s k * star (wVec s l)) * wVec r l)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
    rw [Finset.sum_eq_single r]
    · have hFac : ∑ l : M,
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * aVec r c2) *
            (vVec r k * star (wVec r l)) * wVec r l =
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * aVec r c2) * vVec r k *
            vecIP (wVec r) (wVec r) := by
        rw [vecIP, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hFac, hw_on r r, if_pos rfl, mul_one]
    · intro s _ hsr
      have hFac : ∑ l : M,
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec s c1) * X c1 c2 * aVec s c2) *
            (vVec s k * star (wVec s l)) * wVec r l =
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec s c1) * X c1 c2 * aVec s c2) * vVec s k *
            vecIP (wVec s) (wVec r) := by
        rw [vecIP, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hFac, hw_on s r, if_neg hsr, mul_zero]
    · intro h; exact (h (Finset.mem_univ r)).elim
  · intro r k
    have hSum : ∑ l : M, star (∑ s : M, (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec s c1) * X c1 c2 * aVec s c2) *
        (vVec s l * star (wVec s k))) * vVec r l = star (DX k) * vVec r k := by
      rw [Finset.sum_eq_single k]
      · intro l _ hlk; rw [hMdiag ψ0 ψ1 aVec gVec vVec wVec hg0 hg1 l k hlk, star_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ k)).elim
    rw [← hSum]
    trans (∑ s : M, ∑ l : M,
        star ((∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec s c1) * X c1 c2 * aVec s c2) *
          (vVec s l * star (wVec s k))) * vVec r l)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by rw [star_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single r]
    · have hFac : ∑ l : M,
          star ((∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * aVec r c2) *
            (vVec r l * star (wVec r k))) * vVec r l =
          star (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * aVec r c2) * wVec r k *
            vecIP (vVec r) (vVec r) := by
        rw [vecIP, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by simp only [star_mul', star_star]; ring
      rw [hFac, hv_on r r, if_pos rfl, mul_one]
    · intro s _ hsr
      have hFac : ∑ l : M,
          star ((∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec s c1) * X c1 c2 * aVec s c2) *
            (vVec s l * star (wVec s k))) * vVec r l =
          star (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec s c1) * X c1 c2 * aVec s c2) * wVec s k *
            vecIP (vVec s) (vVec r) := by
        rw [vecIP, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by simp only [star_mul', star_star]; ring
      rw [hFac, hv_on s r, if_neg hsr, mul_zero]
    · intro h; exact (h (Finset.mem_univ r)).elim

set_option maxHeartbeats 400000 in
/-- **Pure `ℂ²` Bloch-Coordinate `uY` Rigidity Lemma (`r2_typeII_offdiag_is_uY`):**
Given unit vectors `ai, gi, aj, gj : Qubit → ℂ` satisfying:
- `vecIP ai gj = 0`, `vecIP ai gi ≠ 0`, `vecIP aj gj ≠ 0`,
- equal expectations on `X_Z := I + α Z` and `X_X := !![(0 : ℂ), 1; 1, 0]` for `(ai, aj)` and `(gi, gj)`,
- equal cross-product `d_Z(ai, gi) * star (d_X(ai, gi)) = d_Z(aj, gj) * star (d_X(aj, gj))`,
- and the literal-population equation `t0 * ‖d_Z(ai, gi)‖^2 * vecIP aj ai + t1 * vecIP gj gi * d_Z(ai, gi) * star (d_Z(aj, gj)) = 0`
with `0 < α < 1`, `0 < t0`, `0 < t1`, ALL FOUR vectors are scalar multiples of `uY s` / `uY (1 - s)`! -/
lemma r2_typeII_offdiag_is_uY (α t0 t1 : ℝ) (hα0 : 0 < α) (ht1 : 0 < t1)
    (ai gi aj gj : Qubit → ℂ)
    (hai : vecIP ai ai = 1) (hgi : vecIP gi gi = 1)
    (haj : vecIP aj aj = 1) (hgj : vecIP gj gj = 1)
    (hOrth : vecIP ai gj = 0)
    (hNe_i : vecIP ai gi ≠ 0) (hNe_j : vecIP aj gj ≠ 0)
    (hXZ : (∑ c1 : Qubit, ∑ c2 : Qubit, star (ai c1) * (Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)]) c1 c2 * ai c2) =
      (∑ c1 : Qubit, ∑ c2 : Qubit, star (aj c1) * (Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)]) c1 c2 * aj c2))
    (hXX : (∑ c1 : Qubit, ∑ c2 : Qubit, star (ai c1) * !![(0 : ℂ), 1; 1, 0] c1 c2 * ai c2) =
      (∑ c1 : Qubit, ∑ c2 : Qubit, star (aj c1) * !![(0 : ℂ), 1; 1, 0] c1 c2 * aj c2))
    (hGZ : (∑ c1 : Qubit, ∑ c2 : Qubit, star (gi c1) * (Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)]) c1 c2 * gi c2) =
      (∑ c1 : Qubit, ∑ c2 : Qubit, star (gj c1) * (Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)]) c1 c2 * gj c2))
    (hGX : (∑ c1 : Qubit, ∑ c2 : Qubit, star (gi c1) * !![(0 : ℂ), 1; 1, 0] c1 c2 * gi c2) =
      (∑ c1 : Qubit, ∑ c2 : Qubit, star (gj c1) * !![(0 : ℂ), 1; 1, 0] c1 c2 * gj c2))
    (hCross :
      (∑ c1 : Qubit, ∑ c2 : Qubit, star (gi c1) * (Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)]) c1 c2 * ai c2) *
      star (∑ c1 : Qubit, ∑ c2 : Qubit, star (gi c1) * !![(0 : ℂ), 1; 1, 0] c1 c2 * ai c2) =
      (∑ c1 : Qubit, ∑ c2 : Qubit, star (gj c1) * (Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)]) c1 c2 * aj c2) *
      star (∑ c1 : Qubit, ∑ c2 : Qubit, star (gj c1) * !![(0 : ℂ), 1; 1, 0] c1 c2 * aj c2))
    (hPopEq :
      let diZ := ∑ c1 : Qubit, ∑ c2 : Qubit, star (gi c1) * (Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)]) c1 c2 * ai c2
      let djZ := ∑ c1 : Qubit, ∑ c2 : Qubit, star (gj c1) * (Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)]) c1 c2 * aj c2
      (t0 : ℂ) * (diZ * star diZ) * vecIP aj ai + (t1 : ℂ) * vecIP gj gi * diZ * star djZ = 0) :
    ∃ (s : Qubit) (ζa ζg ζaj ζgj : ℂ),
      ‖ζa‖ = 1 ∧ ‖ζg‖ = 1 ∧ ‖ζaj‖ = 1 ∧ ‖ζgj‖ = 1 ∧
      ai = ζa • uY s ∧ gi = ζg • uY s ∧ aj = ζaj • uY (1 - s) ∧ gj = ζgj • uY (1 - s) := by
  -- Define Bloch coordinates `(x, y, z)` for any qubit vector `u`.
  let bx : (Qubit → ℂ) → ℝ := fun u => 2 * (star (u 0) * u 1).re
  let by_ : (Qubit → ℂ) → ℝ := fun u => 2 * (star (u 0) * u 1).im
  let bz : (Qubit → ℂ) → ℝ := fun u => (star (u 0) * u 0).re - (star (u 1) * u 1).re
  -- Helper 1: unit norm `vecIP u u = 1` gives `‖u 0‖^2 + ‖u 1‖^2 = 1` and `bx^2 + by_^2 + bz^2 = 1`.
  have hUnitSum : ∀ u : Qubit → ℂ, vecIP u u = 1 →
      (u 0).re ^ 2 + (u 0).im ^ 2 + ((u 1).re ^ 2 + (u 1).im ^ 2) = 1 := fun u hu => by
    have hre := congrArg Complex.re hu
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
    linarith
  have hBlochNorm : ∀ u : Qubit → ℂ, vecIP u u = 1 → bx u ^ 2 + by_ u ^ 2 + bz u ^ 2 = 1 := fun u hu => by
    have hS := hUnitSum u hu
    simp only [bx, by_, bz, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg ((u 0).re ^ 2 + (u 0).im ^ 2 + (u 1).re ^ 2 + (u 1).im ^ 2 - 1)]
  -- Helper 2: `vecIP u v = 0` for unit vectors forces `bx u = -bx v ∧ by_ u = -by_ v ∧ bz u = -bz v`.
  have hBlochDot : ∀ u v : Qubit → ℂ, vecIP u u = 1 → vecIP v v = 1 →
      4 * ((vecIP u v).re ^ 2 + (vecIP u v).im ^ 2) =
      2 + 2 * (bx u * bx v + by_ u * by_ v + bz u * bz v) := fun u v hu hv => by
    have hSu := hUnitSum u hu
    have hSv := hUnitSum v hv
    simp only [vecIP, Fin.sum_univ_two, bx, by_, bz, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linear_combination
      2 * ((v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2) * hSu + 2 * hSv
  have hOrthBloch : bx gj = -bx ai ∧ by_ gj = -by_ ai ∧ bz gj = -bz ai := by
    have hDot := hBlochDot ai gj hai hgj
    rw [hOrth, Complex.zero_re, Complex.zero_im] at hDot
    have hNa := hBlochNorm ai hai
    have hNg := hBlochNorm gj hgj
    have hSq : (bx gj + bx ai) ^ 2 + (by_ gj + by_ ai) ^ 2 + (bz gj + bz ai) ^ 2 = 0 := by linarith
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (bx gj + bx ai), sq_nonneg (by_ gj + by_ ai), sq_nonneg (bz gj + bz ai)]
  -- Helper 3: extract `bx`, `bz` equalities from `hXZ, hXX, hGZ, hGX`.
  have hEvalZ : ∀ u : Qubit → ℂ, vecIP u u = 1 →
      (∑ c1 : Qubit, ∑ c2 : Qubit, star (u c1) * (Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)]) c1 c2 * u c2).re =
      1 + α * bz u := fun u hu => by
    have hS := hUnitSum u hu
    simp only [Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_true, ite_false,
      mul_zero, zero_mul, add_zero, zero_add, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, bz]
    linear_combination hS
  have hEvalX : ∀ u : Qubit → ℂ,
      (∑ c1 : Qubit, ∑ c2 : Qubit, star (u c1) * !![(0 : ℂ), 1; 1, 0] c1 c2 * u c2).re = bx u := fun u => by
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_mul, mul_one, add_zero, zero_add,
      Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, bx]
    ring
  have hbx_aj : bx aj = bx ai := by
    have h := congrArg Complex.re hXX; rw [hEvalX, hEvalX] at h; exact h.symm
  have hbz_aj : bz aj = bz ai := by
    have h := congrArg Complex.re hXZ; rw [hEvalZ ai hai, hEvalZ aj haj] at h
    exact (mul_left_cancel₀ hα0.ne' (by linarith only [h])).symm
  have hbx_gi : bx gi = -bx ai := by
    have h := congrArg Complex.re hGX; rw [hEvalX, hEvalX] at h; linarith only [h, hOrthBloch.1]
  have hbz_gi : bz gi = -bz ai := by
    have h := congrArg Complex.re hGZ; rw [hEvalZ gi hgi, hEvalZ gj hgj] at h
    have h1 : bz gi = bz gj := mul_left_cancel₀ hα0.ne' (by linarith only [h])
    linarith only [h1, hOrthBloch.2.2]
  -- Deduce `by_ gi = by_ ai` (with `by_ ai ≠ 0`) and `by_ aj = -by_ ai` from `hNe_i`, `hNe_j`!
  have hby_gi_sq : by_ gi ^ 2 = by_ ai ^ 2 := by
    have h1 := hBlochNorm ai hai
    have h2 := hBlochNorm gi hgi
    rw [hbx_gi, hbz_gi] at h2; linear_combination h2 - h1
  have hby_aj_sq : by_ aj ^ 2 = by_ ai ^ 2 := by
    have h1 := hBlochNorm ai hai
    have h2 := hBlochNorm aj haj
    rw [hbx_aj, hbz_aj] at h2; linear_combination h2 - h1
  have hby_gi : by_ gi = by_ ai := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hby_gi_sq with hEq | hNeg
    · exact hEq
    · exfalso
      have hDot := hBlochDot ai gi hai hgi
      rw [hbx_gi, hNeg, hbz_gi] at hDot
      have h1 := hBlochNorm ai hai
      have hZero : (vecIP ai gi).re ^ 2 + (vecIP ai gi).im ^ 2 = 0 := by linear_combination (hDot - 2 * h1) / 4
      have hre : (vecIP ai gi).re = 0 := by nlinarith only [hZero, sq_nonneg (vecIP ai gi).re, sq_nonneg (vecIP ai gi).im]
      have him : (vecIP ai gi).im = 0 := by nlinarith only [hZero, sq_nonneg (vecIP ai gi).re, sq_nonneg (vecIP ai gi).im]
      exact hNe_i (Complex.ext hre him)
  have hby_aj : by_ aj = -by_ ai := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hby_aj_sq with hEq | hNeg
    · exfalso
      have hDot := hBlochDot aj gj haj hgj
      rw [hbx_aj, hEq, hbz_aj, hOrthBloch.1, hOrthBloch.2.1, hOrthBloch.2.2] at hDot
      have h1 := hBlochNorm ai hai
      have hZero : (vecIP aj gj).re ^ 2 + (vecIP aj gj).im ^ 2 = 0 := by linear_combination (hDot - 2 * h1) / 4
      have hre : (vecIP aj gj).re = 0 := by nlinarith only [hZero, sq_nonneg (vecIP aj gj).re, sq_nonneg (vecIP aj gj).im]
      have him : (vecIP aj gj).im = 0 := by nlinarith only [hZero, sq_nonneg (vecIP aj gj).re, sq_nonneg (vecIP aj gj).im]
      exact hNe_j (Complex.ext hre him)
    · exact hNeg
  have hby_ne : by_ ai ≠ 0 := by
    intro hz
    have hDot := hBlochDot ai gi hai hgi
    rw [hbx_gi, hby_gi, hbz_gi, hz] at hDot
    have h1 := hBlochNorm ai hai
    rw [hz] at h1
    have hZero : (vecIP ai gi).re ^ 2 + (vecIP ai gi).im ^ 2 = 0 := by linear_combination (hDot - 2 * h1) / 4
    have hre : (vecIP ai gi).re = 0 := by nlinarith only [hZero, sq_nonneg (vecIP ai gi).re, sq_nonneg (vecIP ai gi).im]
    have him : (vecIP ai gi).im = 0 := by nlinarith only [hZero, sq_nonneg (vecIP ai gi).re, sq_nonneg (vecIP ai gi).im]
    exact hNe_i (Complex.ext hre him)
  -- Step 2: Imaginary part of `hCross` gives `2 * by_ ai * bz ai = 0`, hence `bz ai = 0`!
  have hImCross : ∀ u v : Qubit → ℂ, vecIP u u = 1 → vecIP v v = 1 →
      ((∑ c1 : Qubit, ∑ c2 : Qubit, star (v c1) * (Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)]) c1 c2 * u c2) *
       star (∑ c1 : Qubit, ∑ c2 : Qubit, star (v c1) * !![(0 : ℂ), 1; 1, 0] c1 c2 * u c2)).im =
      (-α * by_ u + α * by_ v - by_ u * bz v + by_ v * bz u) / 2 := fun u v hu hv => by
    have hSu := hUnitSum u hu
    have hSv := hUnitSum v hv
    simp only [Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Matrix.cons_val',
      show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_true, ite_false,
      mul_zero, zero_mul, mul_one, add_zero, zero_add,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, by_, bz]
    linear_combination
      -(α * ((u 0).re * (u 1).im - (u 0).im * (u 1).re)) * hSv +
      (α * ((v 0).re * (v 1).im - (v 0).im * (v 1).re)) * hSu
  have hbz_zero : bz ai = 0 := by
    have hIm := congrArg Complex.im hCross
    rw [hImCross ai gi hai hgi, hImCross aj gj haj hgj,
      hby_gi, hbz_gi, hby_aj, hbz_aj, hOrthBloch.2.1, hOrthBloch.2.2] at hIm
    have h2 : by_ ai * bz ai = 0 := by linarith only [hIm]
    exact (mul_eq_zero.mp h2).resolve_left hby_ne
  -- Step 3: Since `bz = 0` for all 4 vectors, each has `‖u 0‖^2 = 1/2` and `u 1 = (bx u + I * by_ u) * u 0`!
  let x : ℝ := bx ai
  let y : ℝ := by_ ai
  have hxy1 : x ^ 2 + y ^ 2 = 1 := by
    have h1 := hBlochNorm ai hai; rw [hbz_zero] at h1; linarith only [h1]
  have hEquator : ∀ u : Qubit → ℂ, vecIP u u = 1 → bz u = 0 →
      star (u 0) * u 0 = (1 / 2 : ℂ) ∧ u 0 ≠ 0 ∧ u 1 = ((bx u : ℂ) + Complex.I * (by_ u : ℂ)) * u 0 := by
    intro u hu hzu
    have hS := hUnitSum u hu
    have hNorm0 : (u 0).re ^ 2 + (u 0).im ^ 2 = 1 / 2 := by
      simp only [bz, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hzu
      linarith only [hS, hzu]
    have hst0 : star (u 0) * u 0 = (1 / 2 : ℂ) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.div_ofNat, Complex.one_re]
        linarith only [hNorm0]
      · simp [Complex.mul_im]; ring
    have hu0_ne : u 0 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hst0; norm_num at hst0
    have hProd : star (u 0) * u 1 = (((bx u : ℂ) + Complex.I * (by_ u : ℂ)) / 2) := by
      apply Complex.ext
      · simp [bx]
      · simp [by_]
    have hu1 : u 1 = ((bx u : ℂ) + Complex.I * (by_ u : ℂ)) * u 0 := by
      apply mul_left_cancel₀ (star_ne_zero.mpr hu0_ne)
      calc star (u 0) * u 1 = ((bx u : ℂ) + Complex.I * (by_ u : ℂ)) * (1 / 2 : ℂ) := by rw [hProd]; ring
        _ = ((bx u : ℂ) + Complex.I * (by_ u : ℂ)) * (star (u 0) * u 0) := by rw [hst0]
        _ = star (u 0) * (((bx u : ℂ) + Complex.I * (by_ u : ℂ)) * u 0) := by ring
    exact ⟨hst0, hu0_ne, hu1⟩
  obtain ⟨hai0s, hai0_ne, hai1⟩ := hEquator ai hai hbz_zero
  obtain ⟨hgi0s, hgi0_ne, hgi1⟩ := hEquator gi hgi (by linarith [hbz_gi, hbz_zero])
  obtain ⟨haj0s, haj0_ne, haj1⟩ := hEquator aj haj (by linarith [hbz_aj, hbz_zero])
  obtain ⟨hgj0s, hgj0_ne, hgj1⟩ := hEquator gj hgj (by linarith [hOrthBloch.2.2, hbz_zero])
  rw [hbx_gi, hby_gi] at hgi1
  rw [hbx_aj, hby_aj] at haj1
  rw [hOrthBloch.1, hOrthBloch.2.1] at hgj1
  -- Step 4: Substitute the 4 equatorial forms into `hPopEq` and read off `x = 0`!
  let w : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
  let wb : ℂ := (x : ℂ) - Complex.I * (y : ℂ)
  have hwwb : w * wb = 1 := by
    have hC : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) = 1 := by exact_mod_cast hxy1
    dsimp only [w, wb]
    calc ((x : ℂ) + Complex.I * (y : ℂ)) * ((x : ℂ) - Complex.I * (y : ℂ))
        = (x : ℂ) ^ 2 - (Complex.I * Complex.I) * (y : ℂ) ^ 2 := by ring
      _ = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring
      _ = 1 := hC
  have hsw : star w = wb := by simp [w, wb]; ring
  have hswb : star wb = w := by simp [w, wb]
  have hIP_a : vecIP aj ai = 2 * (star (aj 0) * ai 0) * ((x : ℂ) * w) := by
    have hC : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) = 1 := by exact_mod_cast hxy1
    simp only [vecIP, Fin.sum_univ_two, hai1, haj1, Complex.star_def, map_mul, map_add,
      Complex.ofReal_neg, map_neg, Complex.conj_ofReal, Complex.conj_I]
    change (starRingEnd ℂ) (aj 0) * ai 0 +
        (((x : ℂ) + -Complex.I * -(y : ℂ)) * (starRingEnd ℂ) (aj 0)) * (((x : ℂ) + Complex.I * (y : ℂ)) * ai 0) =
      2 * ((starRingEnd ℂ) (aj 0) * ai 0) * ((x : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)))
    linear_combination -((starRingEnd ℂ) (aj 0) * ai 0) * hC +
      ((starRingEnd ℂ) (aj 0) * ai 0) * (y : ℂ) ^ 2 * Complex.I_sq
  have hIP_g : vecIP gj gi = 2 * (star (gj 0) * gi 0) * ((x : ℂ) * wb) := by
    have hC : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) = 1 := by exact_mod_cast hxy1
    simp only [vecIP, Fin.sum_univ_two, hgi1, hgj1, Complex.star_def, map_mul, map_add,
      Complex.ofReal_neg, map_neg, Complex.conj_ofReal, Complex.conj_I]
    change (starRingEnd ℂ) (gj 0) * gi 0 +
        ((-(x : ℂ) + -Complex.I * -(y : ℂ)) * (starRingEnd ℂ) (gj 0)) * ((-(x : ℂ) + Complex.I * (y : ℂ)) * gi 0) =
      2 * ((starRingEnd ℂ) (gj 0) * gi 0) * ((x : ℂ) * ((x : ℂ) - Complex.I * (y : ℂ)))
    linear_combination -((starRingEnd ℂ) (gj 0) * gi 0) * hC +
      ((starRingEnd ℂ) (gj 0) * gi 0) * (y : ℂ) ^ 2 * Complex.I_sq
  let diZ : ℂ := ∑ c1 : Qubit, ∑ c2 : Qubit, star (gi c1) * (Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)]) c1 c2 * ai c2
  let djZ : ℂ := ∑ c1 : Qubit, ∑ c2 : Qubit, star (gj c1) * (Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)]) c1 c2 * aj c2
  have hdiZ_eq : diZ = 2 * (star (gi 0) * ai 0) * w * ((α : ℂ) * (x : ℂ) - Complex.I * (y : ℂ)) := by
    have hC : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) = 1 := by exact_mod_cast hxy1
    simp only [diZ, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_true, ite_false,
      mul_zero, zero_mul, add_zero, zero_add, hai1, hgi1, Complex.star_def, map_mul, map_add,
      Complex.ofReal_neg, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_one]
    change (starRingEnd ℂ) (gi 0) * (1 + (α : ℂ)) * ai 0 +
        ((-(x : ℂ) + -Complex.I * (y : ℂ)) * (starRingEnd ℂ) (gi 0)) * (1 - (α : ℂ)) *
          (((x : ℂ) + Complex.I * (y : ℂ)) * ai 0) =
      2 * ((starRingEnd ℂ) (gi 0) * ai 0) * ((x : ℂ) + Complex.I * (y : ℂ)) * ((α : ℂ) * (x : ℂ) - Complex.I * (y : ℂ))
    linear_combination -((starRingEnd ℂ) (gi 0) * ai 0) * (1 + (α : ℂ)) * hC +
      ((starRingEnd ℂ) (gi 0) * ai 0) * (1 + (α : ℂ)) * (y : ℂ) ^ 2 * Complex.I_sq
  have hdjZ_eq : djZ = 2 * (star (gj 0) * aj 0) * wb * ((α : ℂ) * (x : ℂ) + Complex.I * (y : ℂ)) := by
    have hC : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) = 1 := by exact_mod_cast hxy1
    simp only [djZ, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_true, ite_false,
      mul_zero, zero_mul, add_zero, zero_add, haj1, hgj1, Complex.star_def, map_mul, map_add,
      Complex.ofReal_neg, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_one]
    change (starRingEnd ℂ) (gj 0) * (1 + (α : ℂ)) * aj 0 +
        ((-(x : ℂ) + -Complex.I * -(y : ℂ)) * (starRingEnd ℂ) (gj 0)) * (1 - (α : ℂ)) *
          (((x : ℂ) + Complex.I * -(y : ℂ)) * aj 0) =
      2 * ((starRingEnd ℂ) (gj 0) * aj 0) * ((x : ℂ) - Complex.I * (y : ℂ)) * ((α : ℂ) * (x : ℂ) + Complex.I * (y : ℂ))
    linear_combination -((starRingEnd ℂ) (gj 0) * aj 0) * (1 + (α : ℂ)) * hC +
      ((starRingEnd ℂ) (gj 0) * aj 0) * (1 + (α : ℂ)) * (y : ℂ) ^ 2 * Complex.I_sq
  have hdiZ_sq : diZ * star diZ = (α : ℂ) ^ 2 * (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
    rw [hdiZ_eq]
    have hsw' : (starRingEnd ℂ) w = wb := hsw
    have hgi_ai : ((starRingEnd ℂ) (gi 0) * ai 0) * (gi 0 * (starRingEnd ℂ) (ai 0)) = (1 / 4 : ℂ) := by
      have h1 : (starRingEnd ℂ) (gi 0) * gi 0 = (1 / 2 : ℂ) := hgi0s
      have h2 : (starRingEnd ℂ) (ai 0) * ai 0 = (1 / 2 : ℂ) := hai0s
      calc ((starRingEnd ℂ) (gi 0) * ai 0) * (gi 0 * (starRingEnd ℂ) (ai 0))
          = ((starRingEnd ℂ) (gi 0) * gi 0) * ((starRingEnd ℂ) (ai 0) * ai 0) := by ring
        _ = (1 / 2 : ℂ) * (1 / 2 : ℂ) := by rw [h1, h2]
        _ = (1 / 4 : ℂ) := by norm_num
    simp only [Complex.star_def, map_mul, map_sub, Complex.conj_conj, hsw', Complex.conj_ofReal,
      Complex.conj_I, map_ofNat]
    calc 2 * ((starRingEnd ℂ) (gi 0) * ai 0) * w * ((α : ℂ) * (x : ℂ) - Complex.I * (y : ℂ)) *
          (2 * (gi 0 * (starRingEnd ℂ) (ai 0)) * wb * ((α : ℂ) * (x : ℂ) - -Complex.I * (y : ℂ)))
        = 4 * (((starRingEnd ℂ) (gi 0) * ai 0) * (gi 0 * (starRingEnd ℂ) (ai 0))) * (w * wb) *
          (((α : ℂ) * (x : ℂ)) ^ 2 - (Complex.I * Complex.I) * (y : ℂ) ^ 2) := by ring
      _ = (α : ℂ) ^ 2 * (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by rw [hgi_ai, hwwb, Complex.I_mul_I]; ring
  have hPopFac : 2 * (star (aj 0) * ai 0) * ((x : ℂ) * w) *
      ((t0 : ℂ) * ((α : ℂ) ^ 2 * (x : ℂ) ^ 2 + (y : ℂ) ^ 2) +
       (t1 : ℂ) * ((α : ℂ) * (x : ℂ) - Complex.I * (y : ℂ)) ^ 2) = 0 := by
    have hTerm2 : (t1 : ℂ) * vecIP gj gi * diZ * star djZ =
        2 * (star (aj 0) * ai 0) * ((x : ℂ) * w) *
          ((t1 : ℂ) * ((α : ℂ) * (x : ℂ) - Complex.I * (y : ℂ)) ^ 2) := by
      rw [hIP_g, hdiZ_eq, hdjZ_eq]
      have hswb' : (starRingEnd ℂ) wb = w := hswb
      have hProd0 : ((starRingEnd ℂ) (gj 0) * gi 0) * ((starRingEnd ℂ) (gi 0) * ai 0) *
          (gj 0 * (starRingEnd ℂ) (aj 0)) = (1 / 4 : ℂ) * ((starRingEnd ℂ) (aj 0) * ai 0) := by
        have h1 : (starRingEnd ℂ) (gj 0) * gj 0 = (1 / 2 : ℂ) := hgj0s
        have h2 : (starRingEnd ℂ) (gi 0) * gi 0 = (1 / 2 : ℂ) := hgi0s
        calc ((starRingEnd ℂ) (gj 0) * gi 0) * ((starRingEnd ℂ) (gi 0) * ai 0) * (gj 0 * (starRingEnd ℂ) (aj 0))
            = ((starRingEnd ℂ) (gj 0) * gj 0) * ((starRingEnd ℂ) (gi 0) * gi 0) * ((starRingEnd ℂ) (aj 0) * ai 0) := by ring
          _ = (1 / 2 : ℂ) * (1 / 2 : ℂ) * ((starRingEnd ℂ) (aj 0) * ai 0) := by rw [h1, h2]
          _ = (1 / 4 : ℂ) * ((starRingEnd ℂ) (aj 0) * ai 0) := by ring
      simp only [Complex.star_def, map_mul, map_add, Complex.conj_conj, hswb', Complex.conj_ofReal,
        Complex.conj_I, map_ofNat]
      calc (t1 : ℂ) * (2 * ((starRingEnd ℂ) (gj 0) * gi 0) * ((x : ℂ) * wb)) *
            (2 * ((starRingEnd ℂ) (gi 0) * ai 0) * w * ((α : ℂ) * (x : ℂ) - Complex.I * (y : ℂ))) *
            (2 * (gj 0 * (starRingEnd ℂ) (aj 0)) * w * ((α : ℂ) * (x : ℂ) + -Complex.I * (y : ℂ)))
          = 8 * (((starRingEnd ℂ) (gj 0) * gi 0) * ((starRingEnd ℂ) (gi 0) * ai 0) *
              (gj 0 * (starRingEnd ℂ) (aj 0))) * (w * wb) *
            ((x : ℂ) * w) * ((t1 : ℂ) * ((α : ℂ) * (x : ℂ) - Complex.I * (y : ℂ)) ^ 2) := by ring
        _ = 2 * ((starRingEnd ℂ) (aj 0) * ai 0) * ((x : ℂ) * w) *
            ((t1 : ℂ) * ((α : ℂ) * (x : ℂ) - Complex.I * (y : ℂ)) ^ 2) := by rw [hProd0, hwwb]; ring
    have h0 : (t0 : ℂ) * (diZ * star diZ) * vecIP aj ai + (t1 : ℂ) * vecIP gj gi * diZ * star djZ = 0 := hPopEq
    rw [hdiZ_sq, hIP_a, hTerm2] at h0
    linear_combination h0
  -- Cancel `2 * (star (aj 0) * ai 0) * w ≠ 0` and take `.im` of the remaining bracket to get `x = 0`!
  have hw_ne : w ≠ 0 := fun hz => by rw [hz, zero_mul] at hwwb; exact zero_ne_one hwwb
  have hFacNe : 2 * (star (aj 0) * ai 0) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero (star_ne_zero.mpr haj0_ne) hai0_ne)
  have hx_zero : x = 0 := by
    have h1 := (mul_eq_zero.mp hPopFac)
    rcases h1 with hL | hR
    · have hxw : (x : ℂ) * w = 0 := (mul_eq_zero.mp hL).resolve_left hFacNe
      have hxc : (x : ℂ) = 0 := (mul_eq_zero.mp hxw).resolve_right hw_ne
      exact Complex.ofReal_eq_zero.mp hxc
    · have hIm := congrArg Complex.im hR
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im, sq, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, add_zero, zero_add, one_mul, zero_sub, sub_zero] at hIm
      have hProd : t1 * α * x * y = 0 := by linarith only [hIm]
      have htx : (t1 * α * x) = 0 := (mul_eq_zero.mp hProd).resolve_right hby_ne
      exact (mul_eq_zero.mp htx).resolve_left (mul_ne_zero ht1.ne' hα0.ne')
  -- Step 5: `x = 0` and `x^2 + y^2 = 1` gives `y = 1 ∨ y = -1`, so all 4 vectors are `ζ • uY s`!
  have hy_pm : y = 1 ∨ y = -1 := by
    rw [hx_zero] at hxy1
    exact sq_eq_one_iff.mp (by linarith only [hxy1])
  have hMk : ∀ (u : Qubit → ℂ) (s0 : Qubit),
      star (u 0) * u 0 = (1 / 2 : ℂ) →
      u 1 = (if s0 = 0 then Complex.I else -Complex.I) * u 0 →
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ u = ζ • uY s0 := fun u s0 hu0s hu1 => by
    let ζ : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) * u 0
    have hNorm : ‖ζ‖ = 1 := by
      have h2 : ‖u 0‖ ^ 2 = 1 / 2 := by
        have hre := congrArg Complex.re hu0s
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
        simpa using hre
      have hsq : ‖ζ‖ ^ 2 = 1 := by
        simp only [ζ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h2]
        norm_num
      nlinarith only [hsq, norm_nonneg ζ]
    refine ⟨ζ, hNorm, ?_⟩
    ext c
    have hSqrt : ((Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num)), Complex.ofReal_one]
    have hC2 : ∀ c : Qubit, c = 0 ∨ c = 1 := fun c => by fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hC2 c with rfl | rfl
    · simp only [Pi.smul_apply, smul_eq_mul, uY, Matrix.cons_val_zero, ζ]
      calc u 0 = 1 * u 0 := (one_mul _).symm
        _ = ((Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) * u 0 := by rw [hSqrt]
        _ = ((Real.sqrt 2 : ℝ) : ℂ) * u 0 * (((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
    · simp only [Pi.smul_apply, smul_eq_mul, uY, Matrix.cons_val_one, ζ]
      split_ifs at hu1 ⊢ <;> rw [hu1]
      · calc Complex.I * u 0 = Complex.I * (1 * u 0) := by ring
          _ = Complex.I * (((Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) * u 0) := by rw [hSqrt]
          _ = ((Real.sqrt 2 : ℝ) : ℂ) * u 0 * (Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ))) := by ring
      · calc -Complex.I * u 0 = -Complex.I * (1 * u 0) := by ring
          _ = -Complex.I * (((Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) * u 0) := by rw [hSqrt]
          _ = ((Real.sqrt 2 : ℝ) : ℂ) * u 0 * (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ))) := by ring
  rcases hy_pm with hy1 | hy1
  · have hx' : bx ai = 0 := hx_zero
    have hy' : by_ ai = 1 := hy1
    obtain ⟨ζa, hζa, haEq⟩ := hMk ai 0 hai0s (by rw [hai1, hx', hy']; simp)
    obtain ⟨ζg, hζg, hgEq⟩ := hMk gi 0 hgi0s (by rw [hgi1, hx', hy']; simp)
    obtain ⟨ζaj, hζaj, hajEq⟩ := hMk aj 1 haj0s (by rw [haj1, hx', hy']; simp)
    obtain ⟨ζgj, hζgj, hgjEq⟩ := hMk gj 1 hgj0s (by rw [hgj1, hx', hy']; simp)
    exact ⟨0, ζa, ζg, ζaj, ζgj, hζa, hζg, hζaj, hζgj, haEq, hgEq, hajEq, hgjEq⟩
  · have hx' : bx ai = 0 := hx_zero
    have hy' : by_ ai = -1 := hy1
    obtain ⟨ζa, hζa, haEq⟩ := hMk ai 1 hai0s (by rw [hai1, hx', hy']; simp)
    obtain ⟨ζg, hζg, hgEq⟩ := hMk gi 1 hgi0s (by rw [hgi1, hx', hy']; simp)
    obtain ⟨ζaj, hζaj, hajEq⟩ := hMk aj 0 haj0s (by rw [haj1, hx', hy']; simp)
    obtain ⟨ζgj, hζgj, hgjEq⟩ := hMk gj 0 hgj0s (by rw [hgj1, hx', hy']; simp)
    exact ⟨1, ζa, ζg, ζaj, ζgj, hζa, hζg, hζaj, hζgj, haEq, hgEq, hajEq, hgjEq⟩

/-- **Helper: `2×2` unitary commuting with `diag(1+α, 1-α)` and `!![0, 1; 1, 0]` is scalar.** -/
private lemma isScalar_of_comm_Z_X (α : ℝ) (hα0 : 0 < α) (U : CMatrix Qubit Qubit)
    (hZ : U * Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)] =
          Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)] * U)
    (hX : U * !![(0 : ℂ), 1; 1, 0] = !![(0 : ℂ), 1; 1, 0] * U) :
    U = U 0 0 • (1 : CMatrix Qubit Qubit) := by
  have h01 := congrFun (congrFun hZ 0) 1
  have h10 := congrFun (congrFun hZ 1) 0
  have hX01 := congrFun (congrFun hX 0) 1
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val',
    show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_true, ite_false,
    mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at h01 h10 hX01
  have h2α : ((2 * α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hU01 : U 0 1 = 0 := by
    have h : ((2 * α : ℝ) : ℂ) * U 0 1 = 0 := by
      push_cast at h01 ⊢; linear_combination -h01
    exact (mul_eq_zero.mp h).resolve_left h2α
  have hU10 : U 1 0 = 0 := by
    have h : ((2 * α : ℝ) : ℂ) * U 1 0 = 0 := by
      push_cast at h10 ⊢; linear_combination h10
    exact (mul_eq_zero.mp h).resolve_left h2α
  ext a b; fin_cases a <;> fin_cases b <;> simp [hU01, hU10, hX01]

set_option maxHeartbeats 800000 in
/-- **Core One-Sided Type-II Column Dichotomy (`r2_typeII_col_uY_or_mono`):**
Every column `i` of a Type-II B1 unitary `g` is EITHER `IsMonomialCol g i` OR an exact
`2×2` isolated block `{i, j} ↔ {k0, k1}` mapping `ℂ² ⊗ |i⟩ → |uY sA⟩ ⊗ {k0, k1}` and
`ℂ² ⊗ |j⟩ → |uY (1 - sA)⟩ ⊗ {k0, k1}` via `2×2` unitaries `Ui, Uj`! -/
lemma r2_typeII_col_uY_or_mono {M : Type*} [Fintype M] [DecidableEq M]
    (α t0 t1 : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (_ht0 : 0 < t0) (ht1 : 0 < t1) (htSum : t0 + t1 = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg1 : gᴴ * g = 1) (_hg2 : g * gᴴ = 1)
    (hMat :
      let c : ℂ := ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)
      let s : ℂ := ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)
      let ψ0 : Qubit → ℂ := ![c, s]
      let ψ1 : Qubit → ℂ := ![c, -s]
      (∀ i j : M, i ≠ j → partialTraceRight (g * (Matrix.vecMulVec ψ0 (star ψ0) ⊗ₖ matUnit i j) * gᴴ) = 0) ∧
      (∀ i j : M, i ≠ j → partialTraceRight (g * (Matrix.vecMulVec ψ1 (star ψ1) ⊗ₖ matUnit i j) * gᴴ) = 0))
    (hMatAdj :
      let c : ℂ := ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)
      let s : ℂ := ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)
      let ψ0 : Qubit → ℂ := ![c, s]
      let ψ1 : Qubit → ℂ := ![c, -s]
      (∀ k l : M, k ≠ l → partialTraceRight (gᴴ * (Matrix.vecMulVec ψ0 (star ψ0) ⊗ₖ matUnit k l) * g) = 0) ∧
      (∀ k l : M, k ≠ l → partialTraceRight (gᴴ * (Matrix.vecMulVec ψ1 (star ψ1) ⊗ₖ matUnit k l) * g) = 0))
    (hPop :
      let c : ℂ := ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)
      let s : ℂ := ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)
      let ψ0 : Qubit → ℂ := ![c, s]
      let ψ1 : Qubit → ℂ := ![c, -s]
      let redA := (t0 : ℂ) • Matrix.vecMulVec ψ0 (star ψ0) + (t1 : ℂ) • Matrix.vecMulVec ψ1 (star ψ1)
      ∀ i j k : M, i ≠ j → partialTraceLeftQ (g * (redA ⊗ₖ matUnit i j) * gᴴ) k k = 0) :
    ∀ i : M, IsMonomialCol g i ∨
      ∃ (j k0 k1 : M) (sA : Qubit) (Ui Uj : CMatrix Qubit Qubit),
        j ≠ i ∧ k0 ≠ k1 ∧
        Uiᴴ * Ui = 1 ∧ Ui * Uiᴴ = 1 ∧ Ujᴴ * Uj = 1 ∧ Uj * Ujᴴ = 1 ∧
        (∀ a c m, g (c, m) (a, i) = uY sA c * (if m = k0 then Ui 0 a else if m = k1 then Ui 1 a else 0)) ∧
        (∀ a c m, g (c, m) (a, j) = uY (1 - sA) c * (if m = k0 then Uj 0 a else if m = k1 then Uj 1 a else 0)) ∧
        (∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = i ∨ i' = j) ∧
        (∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = i ∨ i' = j) := by
  let c : ℂ := ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)
  let s : ℂ := ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)
  let ψ0 : Qubit → ℂ := ![c, s]
  let ψ1 : Qubit → ℂ := ![c, -s]
  let X0 : CMatrix Qubit Qubit := Matrix.vecMulVec ψ0 (star ψ0)
  let X1 : CMatrix Qubit Qubit := Matrix.vecMulVec ψ1 (star ψ1)
  let XZ : CMatrix Qubit Qubit := Matrix.diagonal ![((1 + α : ℝ) : ℂ), ((1 - α : ℝ) : ℂ)]
  let XX : CMatrix Qubit Qubit := !![(0 : ℂ), 1; 1, 0]
  have hc_pos : 0 < Real.sqrt ((1 + α) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hs_pos : 0 < Real.sqrt ((1 - α) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hsc : star c = c := by simp [c]
  have hss : star s = s := by simp [s]
  have hc2 : c * c = (((1 + α) / 2 : ℝ) : ℂ) := by
    simp only [c, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 + α) / 2)]
  have hs2 : s * s = (((1 - α) / 2 : ℝ) : ℂ) := by
    simp only [s, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 - α) / 2)]
  have hψ0_nz : ψ0 ≠ 0 := fun h => hc_ne (by simpa [ψ0] using congrFun h 0)
  have hψ1_nz : ψ1 ≠ 0 := fun h => hc_ne (by simpa [ψ1] using congrFun h 0)
  have hψ0_norm : vecIP ψ0 ψ0 = 1 := by
    simp only [vecIP, Fin.sum_univ_two, ψ0, Matrix.cons_val_zero, Matrix.cons_val_one, hsc, hss]
    rw [hc2, hs2]; push_cast; ring
  have hψ1_norm : vecIP ψ1 ψ1 = 1 := by
    simp only [vecIP, Fin.sum_univ_two, ψ1, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, hsc, hss]
    calc c * c + -s * -s = c * c + s * s := by ring
      _ = 1 := by rw [hc2, hs2]; push_cast; ring
  have hψ01_ip : vecIP ψ0 ψ1 = (α : ℂ) := by
    simp only [vecIP, Fin.sum_univ_two, ψ0, ψ1, Matrix.cons_val_zero, Matrix.cons_val_one, hsc, hss]
    calc c * c + s * -s = c * c - s * s := by ring
      _ = (α : ℂ) := by rw [hc2, hs2]; push_cast; ring
  -- Express `XZ = X0 + X1` and `XX = (1/(2*c*s)) • (X0 - X1)`.
  have hQ2 : ∀ q : Qubit, q = 0 ∨ q = 1 := fun q => by fin_cases q <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hXZ_eq : XZ = X0 + X1 := by
    ext a b; rcases hQ2 a with rfl | rfl <;> rcases hQ2 b with rfl | rfl
    · simp only [XZ, X0, X1, Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, ψ0, ψ1, Matrix.cons_val_zero, hsc]
      rw [hc2]; push_cast; ring
    · simp [XZ, X0, X1, ψ0, ψ1, hss]
    · simp [XZ, X0, X1, ψ0, ψ1, hsc]
    · simp only [XZ, X0, X1, Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, ψ0, ψ1, Matrix.cons_val_one, Matrix.cons_val_zero, star_neg, hss]
      calc ((1 - α : ℝ) : ℂ) = 2 * (((1 - α) / 2 : ℝ) : ℂ) := by push_cast; ring
        _ = 2 * (s * s) := by rw [hs2]
        _ = s * s + -s * -s := by ring
  have h2cs_ne : (2 * c * s : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc_ne) hs_ne
  have hXX_eq : XX = (2 * c * s)⁻¹ • (X0 - X1) := by
    ext a b; rcases hQ2 a with rfl | rfl <;> rcases hQ2 b with rfl | rfl
    · simp [XX, X0, X1, ψ0, ψ1, hsc]
    · simp only [XX, X0, X1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, ψ0, ψ1, star_neg, hss, smul_eq_mul]
      field_simp [h2cs_ne]; ring
    · simp only [XX, X0, X1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, ψ0, ψ1, hsc, smul_eq_mul]
      field_simp [h2cs_ne]; ring
    · simp only [XX, X0, X1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, ψ0, ψ1, star_neg, hss, smul_eq_mul]
      ring
  -- Step 1: Product-state factorizations for `g` at `ψ0` and `ψ1` via `oneSite_pure_slice_product`.
  obtain ⟨aVec, vVec, hv_on, hg0⟩ := oneSite_pure_slice_product g hg1 ψ0 hψ0_nz hMat.1
  obtain ⟨gVec, wVec, hw_on, hg1'⟩ := oneSite_pure_slice_product g hg1 ψ1 hψ1_nz hMat.2
  -- Inner-product preservation for `g`:
  have hGip : ∀ (u1 u2 : Qubit → ℂ) (f1 f2 : M → Qubit → ℂ) (m1 m2 : M → M → ℂ),
      (∀ r c k, ∑ a : Qubit, g (c, k) (a, r) * u1 a = f1 r c * m1 r k) →
      (∀ r c k, ∑ a : Qubit, g (c, k) (a, r) * u2 a = f2 r c * m2 r k) →
      ∀ r t : M, vecIP (f1 r) (f2 t) * vecIP (m1 r) (m2 t) = if r = t then vecIP u1 u2 else 0 := by
    intro u1 u2 f1 f2 m1 m2 hf1 hf2 r t
    have hLHS : vecIP (f1 r) (f2 t) * vecIP (m1 r) (m2 t) =
        ∑ c : Qubit, ∑ k : M, star (f1 r c * m1 r k) * (f2 t c * m2 t k) := by
      simp only [vecIP, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [star_mul']; ring
    rw [hLHS]
    have hSub : ∀ c k, star (f1 r c * m1 r k) * (f2 t c * m2 t k) =
        ∑ a1 : Qubit, ∑ a2 : Qubit, star (u1 a1) * (star (g (c, k) (a1, r)) * g (c, k) (a2, t)) * u2 a2 := by
      intro c k
      rw [← hf1 r c k, ← hf2 t c k, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a2 _ => by rw [star_mul']; ring
    simp_rw [hSub]
    -- Swap sums so `(c, k)` is innermost and apply `hg1 : gᴴ * g = 1`!
    trans (∑ a1 : Qubit, ∑ a2 : Qubit, star (u1 a1) *
        ((gᴴ * g) (a1, r) (a2, t)) * u2 a2)
    · trans (∑ c : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ k : M,
          star (u1 a1) * (star (g (c, k) (a1, r)) * g (c, k) (a2, t)) * u2 a2)
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        trans (∑ a1 : Qubit, ∑ a2 : Qubit, ∑ c : Qubit, ∑ k : M,
            star (u1 a1) * (star (g (c, k) (a1, r)) * g (c, k) (a2, t)) * u2 a2)
        · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by simp [Matrix.conjTranspose_apply]
    · rw [hg1]
      by_cases hrt : r = t
      · subst hrt; rw [if_pos rfl, vecIP]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_eq_single a1]
        · simp
        · intro a2 _ ha2; simp [ha2.symm]
        · intro h; exact (h (Finset.mem_univ a1)).elim
      · rw [if_neg hrt]
        exact Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun a2 _ => by simp [hrt]
  have ha_norm : ∀ r : M, vecIP (aVec r) (aVec r) = 1 := fun r => by
    have h := hGip ψ0 ψ0 aVec aVec vVec vVec hg0 hg0 r r
    rw [if_pos rfl, hv_on r r, if_pos rfl, mul_one, hψ0_norm] at h; exact h
  have hg_norm : ∀ r : M, vecIP (gVec r) (gVec r) = 1 := fun r => by
    have h := hGip ψ1 ψ1 gVec gVec wVec wVec hg1' hg1' r r
    rw [if_pos rfl, hw_on r r, if_pos rfl, mul_one, hψ1_norm] at h; exact h
  let V : CMatrix M M := fun r t => vecIP (vVec r) (wVec t)
  have hV_unit_l : Vᴴ * V = 1 := by
    ext r t
    let Wmat : CMatrix M M := fun k j => wVec j k
    let Vmat : CMatrix M M := fun k j => vVec j k
    have hW : Wmatᴴ * Wmat = 1 := by
      ext i1 i2; simp only [Wmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]; exact hw_on i1 i2
    have hV : Vmatᴴ * Vmat = 1 := by
      ext i1 i2; simp only [Vmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]; exact hv_on i1 i2
    have hVVh := mul_eq_one_comm.mp hV
    have hEq : V = Vmatᴴ * Wmat := by
      ext i1 i2; simp [V, Vmat, Wmat, vecIP, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hEq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hAssoc : Wmatᴴ * Vmat * (Vmatᴴ * Wmat) = 1 := by
      calc Wmatᴴ * Vmat * (Vmatᴴ * Wmat) = Wmatᴴ * (Vmat * Vmatᴴ) * Wmat := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hVVh, Matrix.mul_one, hW]
    exact congrFun (congrFun hAssoc r) t
  have hV_unit_r : V * Vᴴ = 1 := mul_eq_one_comm.mp hV_unit_l
  have hAG_V : ∀ r t : M, vecIP (aVec r) (gVec t) * V r t = if r = t then (α : ℂ) else 0 := fun r t => by
    have h := hGip ψ0 ψ1 aVec gVec vVec wVec hg0 hg1' r t
    rw [hψ01_ip] at h; exact h
  have hVrr_ne : ∀ r : M, V r r ≠ 0 := fun r hz => by
    have h := hAG_V r r; rw [if_pos rfl, hz, mul_zero] at h
    exact Complex.ofReal_ne_zero.mpr hα0.ne' h.symm
  have hAGrr_ne : ∀ r : M, vecIP (aVec r) (gVec r) ≠ 0 := fun r hz => by
    have h := hAG_V r r; rw [if_pos rfl, hz, zero_mul] at h
    exact Complex.ofReal_ne_zero.mpr hα0.ne' h.symm
  -- Step 2: Apply `r2_typeII_m_diag_of_adj_b1` to `X0, X1, XZ, XX`!
  have hAdjLinear : ∀ (a b : ℂ) (k l : M), k ≠ l →
      partialTraceRight (gᴴ * ((a • X0 + b • X1) ⊗ₖ matUnit k l) * g) = 0 := by
    intro a b k l hkl
    have hKron : (a • X0 + b • X1) ⊗ₖ matUnit k l =
        a • (X0 ⊗ₖ matUnit k l) + b • (X1 ⊗ₖ matUnit k l) := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
    have hExp : gᴴ * ((a • X0 + b • X1) ⊗ₖ matUnit k l) * g =
        a • (gᴴ * (X0 ⊗ₖ matUnit k l) * g) + b • (gᴴ * (X1 ⊗ₖ matUnit k l) * g) := by
      rw [hKron, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    ext q1 q2
    rw [hExp]
    simp only [partialTraceRight, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.zero_apply]
    have h0 := congrFun (congrFun (hMatAdj.1 k l hkl) q1) q2
    have h1 := congrFun (congrFun (hMatAdj.2 k l hkl) q1) q2
    simp only [partialTraceRight, Matrix.zero_apply] at h0 h1
    rw [h0, h1]; ring
  have hAdjXZ : ∀ k l : M, k ≠ l → partialTraceRight (gᴴ * (XZ ⊗ₖ matUnit k l) * g) = 0 := fun k l hkl => by
    rw [hXZ_eq, show X0 + X1 = (1 : ℂ) • X0 + (1 : ℂ) • X1 by simp]; exact hAdjLinear 1 1 k l hkl
  have hAdjXX : ∀ k l : M, k ≠ l → partialTraceRight (gᴴ * (XX ⊗ₖ matUnit k l) * g) = 0 := fun k l hkl => by
    rw [hXX_eq, show (2 * c * s)⁻¹ • (X0 - X1) = (2 * c * s)⁻¹ • X0 + (-(2 * c * s)⁻¹) • X1 by
      ext p q; simp; ring]
    exact hAdjLinear _ _ k l hkl
  obtain ⟨_, _, D0, _, _, hD0, hD0s⟩ :=
    r2_typeII_m_diag_of_adj_b1 g ψ0 ψ1 aVec gVec vVec wVec hv_on hw_on hg0 hg1' X0 hMatAdj.1
  obtain ⟨_, _, D1, _, _, hD1, hD1s⟩ :=
    r2_typeII_m_diag_of_adj_b1 g ψ0 ψ1 aVec gVec vVec wVec hv_on hw_on hg0 hg1' X1 hMatAdj.2
  obtain ⟨AZ, BZ, DZ, hAZ, hBZ, hDZ, hDZs⟩ :=
    r2_typeII_m_diag_of_adj_b1 g ψ0 ψ1 aVec gVec vVec wVec hv_on hw_on hg0 hg1' XZ hAdjXZ
  obtain ⟨AX, BX, DX, hAX, hBX, hDX, hDXs⟩ :=
    r2_typeII_m_diag_of_adj_b1 g ψ0 ψ1 aVec gVec vVec wVec hv_on hw_on hg0 hg1' XX hAdjXX
  -- Helper: expand `hPop i j k` into `t0 * vecIP (aVec j) (aVec i) * vVec i k * star (vVec j k) + t1 * vecIP (gVec j) (gVec i) * wVec i k * star (wVec j k) = 0`!
  have hPopExp : ∀ i j k : M, i ≠ j →
      (t0 : ℂ) * vecIP (aVec j) (aVec i) * (vVec i k * star (vVec j k)) +
      (t1 : ℂ) * vecIP (gVec j) (gVec i) * (wVec i k * star (wVec j k)) = 0 := by
    intro i j k hij
    have h0 := hPop i j k hij
    rw [← h0]
    simp only [partialTraceLeftQ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, matUnit, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    have hTerm : ∀ (u : Qubit → ℂ) (f : M → Qubit → ℂ) (m : M → M → ℂ),
        (∀ r c l, ∑ a : Qubit, g (c, l) (a, r) * u a = f r c * m r l) →
        vecIP (f j) (f i) * (m i k * star (m j k)) =
        ∑ q : Qubit, ∑ x : Qubit × M,
          (∑ y : Qubit × M, g (q, k) y * (u y.1 * star (u x.1) * if y.2 = i ∧ x.2 = j then 1 else 0)) *
            star (g (q, k) x) := by
      intro u f m hf
      have hL : vecIP (f j) (f i) * (m i k * star (m j k)) =
          ∑ q : Qubit, (f i q * m i k) * star (f j q * m j k) := by
        rw [vecIP, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by rw [star_mul']; ring
      rw [hL]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← hf i q k, ← hf j q k, star_sum, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
        · rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a1 _ => by simp only [ite_true, and_self, mul_one, star_mul']; ring
        · intro mx _ hmx; apply Finset.sum_eq_zero; intro a1 _; simp [hmx]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · intro mx _ hmx; apply Finset.sum_eq_zero; intro a2 _
        have hZ : ∑ y : Qubit × M, g (q, k) y * (u y.1 * star (u a2) * if y.2 = i ∧ mx = j then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [hmx]
        rw [hZ, zero_mul]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [mul_assoc (t0 : ℂ), mul_assoc (t1 : ℂ), hTerm ψ0 aVec vVec hg0, hTerm ψ1 gVec wVec hg1',
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← add_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun y _ => by ring
  -- Step 3: For ANY off-diagonal-`V` column `r` (`‖V r r‖ < 1`), either `d_r(X0) ≠ 0` or `d_r(X1) ≠ 0`!
  have hOffdiag_d_ne : ∀ r : M, (∃ t : M, t ≠ r ∧ (V r t ≠ 0 ∨ V t r ≠ 0)) →
      (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X0 c1 c2 * aVec r c2) ≠ 0 ∨
      (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X1 c1 c2 * aVec r c2) ≠ 0 := by
    intro r ⟨t, htr, hVne⟩
    have hVlt : ‖V r r‖ ^ 2 < 1 := by
      rcases hVne with h1 | h2
      · have hRow := congrArg Complex.re (congrFun (congrFun hV_unit_r r) r)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re] at hRow
        have hSum : ∑ j : M, ‖V r j‖ ^ 2 = 1 := by
          rw [← hRow, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have hLe : ‖V r r‖ ^ 2 + ‖V r t‖ ^ 2 ≤ 1 := by
          rw [← hSum, ← Finset.sum_pair (f := fun j => ‖V r j‖ ^ 2) htr.symm]
          exact Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
        nlinarith [sq_pos_of_pos (norm_pos_iff.mpr h1)]
      · have hCol := congrArg Complex.re (congrFun (congrFun hV_unit_l r) r)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re] at hCol
        have hSum : ∑ j : M, ‖V j r‖ ^ 2 = 1 := by
          rw [← hCol, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have hLe : ‖V r r‖ ^ 2 + ‖V t r‖ ^ 2 ≤ 1 := by
          rw [← hSum, ← Finset.sum_pair (f := fun j => ‖V j r‖ ^ 2) htr.symm]
          exact Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
        nlinarith [sq_pos_of_pos (norm_pos_iff.mpr h2)]
    have hAG_gt : α < ‖vecIP (aVec r) (gVec r)‖ := by
      have h := congrArg norm (hAG_V r r)
      rw [if_pos rfl, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le] at h
      have hVlt1 : ‖V r r‖ < 1 := by nlinarith [norm_nonneg (V r r)]
      have hVpos : 0 < ‖V r r‖ := norm_pos_iff.mpr (hVrr_ne r)
      nlinarith
    by_contra hBoth; push_neg at hBoth
    have hFac : ∀ (ψ : Qubit → ℂ),
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * Matrix.vecMulVec ψ (star ψ) c1 c2 * aVec r c2) =
        vecIP (gVec r) ψ * vecIP ψ (aVec r) := fun ψ => by
      simp only [vecIP, Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c2 _ => by ring
    rw [hFac ψ0] at hBoth; rw [hFac ψ1] at hBoth
    -- Helper: any unit `u ⊥ ψ0` has `u ∝ ![s, -c]`, any unit `u ⊥ ψ1` has `u ∝ ![s, c]`, and `vecIP ![s, -c] ![s, c] = -α`.
    have hNotBoth0 : ∀ u : Qubit → ℂ, vecIP u u = 1 → ¬(vecIP ψ0 u = 0 ∧ vecIP ψ1 u = 0) := by
      intro u hu ⟨h0, h1⟩
      simp only [vecIP, Fin.sum_univ_two, ψ0, ψ1, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, hsc, hss] at h0 h1
      have hu0 : u 0 = 0 := (mul_eq_zero.mp (show (2 * c) * u 0 = 0 by linear_combination h0 + h1)).resolve_left
        (mul_ne_zero two_ne_zero hc_ne)
      have hu1 : u 1 = 0 := (mul_eq_zero.mp (show (2 * s) * u 1 = 0 by linear_combination h0 - h1)).resolve_left
        (mul_ne_zero two_ne_zero hs_ne)
      rw [vecIP, Fin.sum_univ_two, hu0, hu1] at hu; simp at hu
    have hNotBoth0' : ∀ u : Qubit → ℂ, vecIP u u = 1 → ¬(vecIP u ψ0 = 0 ∧ vecIP u ψ1 = 0) := by
      intro u hu ⟨h0, h1⟩
      exact hNotBoth0 u hu ⟨by rw [← vecIP_conj_symm, h0, star_zero], by rw [← vecIP_conj_symm, h1, star_zero]⟩
    have hOrthPair : ∀ (u v : Qubit → ℂ), vecIP u u = 1 → vecIP v v = 1 →
        ((vecIP ψ0 u = 0 ∧ vecIP ψ1 v = 0) ∨ (vecIP ψ1 u = 0 ∧ vecIP ψ0 v = 0)) →
        ‖vecIP u v‖ = α := by
      intro u v hu hv hCase
      have hRel : ∀ (w : Qubit → ℂ) (sgn : ℂ), sgn * sgn = 1 → star sgn = sgn →
          vecIP w w = 1 → c * w 0 + sgn * s * w 1 = 0 →
          w 0 = (-sgn * s / c) * w 1 ∧ ‖w 1‖ ^ 2 = (1 + α) / 2 := by
        intro w sgn hsgn2 hsgnS hw hEq
        have hw0 : w 0 = (-sgn * s / c) * w 1 := by
          apply mul_left_cancel₀ hc_ne
          have h1 : c * ((-sgn * s / c) * w 1) = -sgn * s * w 1 := by field_simp [hc_ne]
          rw [h1]; linear_combination hEq
        have hN : star (w 1) * w 1 * (s * s / (c * c) + 1) = 1 := by
          rw [vecIP, Fin.sum_univ_two, hw0] at hw
          have hst : star (-sgn * s / c) = -sgn * s / c := by
            simp only [star_div₀, star_mul', star_neg, hsgnS, hss, hsc]
          rw [star_mul', hst] at hw
          have h1 : (-sgn * s / c) * (-sgn * s / c) = s * s / (c * c) := by
            calc (-sgn * s / c) * (-sgn * s / c) = (sgn * sgn) * (s * s / (c * c)) := by ring
              _ = s * s / (c * c) := by rw [hsgn2, one_mul]
          calc star (w 1) * w 1 * (s * s / (c * c) + 1)
              = (-sgn * s / c) * (-sgn * s / c) * (star (w 1) * w 1) + star (w 1) * w 1 := by rw [h1]; ring
            _ = 1 := by linear_combination hw
        have hFrac : s * s / (c * c) + 1 = (2 / (1 + α) : ℝ) := by
          rw [hc2, hs2]; push_cast
          have h1a : ((1 + α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
          field_simp [h1a]; ring
        rw [hFrac] at hN
        have hre := congrArg Complex.re hN
        rw [mul_comm (star (w 1)), Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul,
          Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] at hre
        have h1a : 1 + α ≠ 0 := by linarith
        exact ⟨hw0, by field_simp [h1a] at hre ⊢; linarith⟩
      rcases hCase with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
      · simp only [vecIP, Fin.sum_univ_two, ψ0, ψ1, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, hsc, hss] at hu0 hv1
        obtain ⟨hu0e, hu1n⟩ := hRel u 1 (by ring) (by simp) hu (by linear_combination hu0)
        obtain ⟨hv0e, hv1n⟩ := hRel v (-1) (by ring) (by simp) hv (by linear_combination hv1)
        have hIP : vecIP u v = (star (u 1) * v 1) * (((2 * α / (1 + α) : ℝ) : ℂ)) := by
          rw [vecIP, Fin.sum_univ_two, hu0e, hv0e]
          have hst : star (-(1 : ℂ) * s / c) = -(1 : ℂ) * s / c := by
            simp only [star_div₀, star_mul', star_neg, star_one, hss, hsc]
          rw [star_mul', hst]
          have h1 : (-(1 : ℂ) * s / c) * (-(-1 : ℂ) * s / c) + 1 = ((2 * α / (1 + α) : ℝ) : ℂ) := by
            have h1a : ((1 + α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
            calc (-(1 : ℂ) * s / c) * (-(-1 : ℂ) * s / c) + 1 = 1 - (s * s) / (c * c) := by field_simp [hc_ne]; ring
              _ = 1 - (((1 - α) / 2 : ℝ) : ℂ) / (((1 + α) / 2 : ℝ) : ℂ) := by rw [hc2, hs2]
              _ = ((2 * α / (1 + α) : ℝ) : ℂ) := by push_cast; field_simp [h1a]; ring
          calc (-(1 : ℂ) * s / c) * star (u 1) * (-(-1 : ℂ) * s / c * v 1) + star (u 1) * v 1
              = (star (u 1) * v 1) * ((-(1 : ℂ) * s / c) * (-(-1 : ℂ) * s / c) + 1) := by ring
            _ = _ := by rw [h1]
        rw [hIP, norm_mul, norm_mul, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
        have hu1r : ‖u 1‖ = Real.sqrt ((1 + α) / 2) := by
          rw [← Real.sqrt_sq (norm_nonneg (u 1)), hu1n]
        have hv1r : ‖v 1‖ = Real.sqrt ((1 + α) / 2) := by
          rw [← Real.sqrt_sq (norm_nonneg (v 1)), hv1n]
        rw [hu1r, hv1r, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 + α) / 2)]
        have h1a : 1 + α ≠ 0 := by linarith
        field_simp [h1a]
      · simp only [vecIP, Fin.sum_univ_two, ψ0, ψ1, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, hsc, hss] at hu1 hv0
        obtain ⟨hu0e, hu1n⟩ := hRel u (-1) (by ring) (by simp) hu (by linear_combination hu1)
        obtain ⟨hv0e, hv1n⟩ := hRel v 1 (by ring) (by simp) hv (by linear_combination hv0)
        have hIP : vecIP u v = (star (u 1) * v 1) * (((2 * α / (1 + α) : ℝ) : ℂ)) := by
          rw [vecIP, Fin.sum_univ_two, hu0e, hv0e]
          have hst : star (-(-1 : ℂ) * s / c) = -(-1 : ℂ) * s / c := by
            simp only [star_div₀, star_mul', star_neg, star_one, hss, hsc]
          rw [star_mul', hst]
          have h1 : (-(-1 : ℂ) * s / c) * (-(1 : ℂ) * s / c) + 1 = ((2 * α / (1 + α) : ℝ) : ℂ) := by
            have h1a : ((1 + α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
            calc (-(-1 : ℂ) * s / c) * (-(1 : ℂ) * s / c) + 1 = 1 - (s * s) / (c * c) := by field_simp [hc_ne]; ring
              _ = 1 - (((1 - α) / 2 : ℝ) : ℂ) / (((1 + α) / 2 : ℝ) : ℂ) := by rw [hc2, hs2]
              _ = ((2 * α / (1 + α) : ℝ) : ℂ) := by push_cast; field_simp [h1a]; ring
          calc (-(-1 : ℂ) * s / c) * star (u 1) * (-(1 : ℂ) * s / c * v 1) + star (u 1) * v 1
              = (star (u 1) * v 1) * ((-(-1 : ℂ) * s / c) * (-(1 : ℂ) * s / c) + 1) := by ring
            _ = _ := by rw [h1]
        rw [hIP, norm_mul, norm_mul, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
        have hu1r : ‖u 1‖ = Real.sqrt ((1 + α) / 2) := by
          rw [← Real.sqrt_sq (norm_nonneg (u 1)), hu1n]
        have hv1r : ‖v 1‖ = Real.sqrt ((1 + α) / 2) := by
          rw [← Real.sqrt_sq (norm_nonneg (v 1)), hv1n]
        rw [hu1r, hv1r, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 + α) / 2)]
        have h1a : 1 + α ≠ 0 := by linarith
        field_simp [h1a]
    rcases mul_eq_zero.mp hBoth.1 with h0L | h0R <;> rcases mul_eq_zero.mp hBoth.2 with h1L | h1R
    · exact hNotBoth0' (gVec r) (hg_norm r) ⟨h0L, h1L⟩
    · have hEq := hOrthPair (aVec r) (gVec r) (ha_norm r) (hg_norm r)
        (Or.inr ⟨h1R, by rw [← vecIP_conj_symm, h0L, star_zero]⟩)
      linarith
    · have hEq := hOrthPair (aVec r) (gVec r) (ha_norm r) (hg_norm r)
        (Or.inl ⟨h0R, by rw [← vecIP_conj_symm, h1L, star_zero]⟩)
      linarith
    · exact hNotBoth0 (aVec r) (ha_norm r) ⟨h0R, h1R⟩
  -- Step 4: For ANY `i ≠ j` with `V i j ≠ 0`, `aVec i, gVec i ∝ uY s` and `aVec j, gVec j ∝ uY (1 - s)`!
  have hOffdiag_pair : ∀ i j : M, i ≠ j → V i j ≠ 0 →
      ∃ (s : Qubit) (ζa ζg ζaj ζgj : ℂ),
        ‖ζa‖ = 1 ∧ ‖ζg‖ = 1 ∧ ‖ζaj‖ = 1 ∧ ‖ζgj‖ = 1 ∧
        aVec i = ζa • uY s ∧ gVec i = ζg • uY s ∧
        aVec j = ζaj • uY (1 - s) ∧ gVec j = ζgj • uY (1 - s) := by
    intro i j hij hVij
    have hOrth : vecIP (aVec i) (gVec j) = 0 := by
      have h := hAG_V i j; rw [if_neg hij] at h; exact (mul_eq_zero.mp h).resolve_right hVij
    obtain ⟨k, _, hTermNe⟩ : ∃ k ∈ (Finset.univ : Finset M), star (vVec i k) * wVec j k ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero hVij
    have hvik : vVec i k ≠ 0 := fun hz => hTermNe (by simp [hz])
    have hwjk : wVec j k ≠ 0 := fun hz => hTermNe (by simp [hz])
    have hwik : wVec i k ≠ 0 := by
      rcases hOffdiag_d_ne i ⟨j, hij.symm, Or.inl hVij⟩ with hd0 | hd1
      · have h := hD0 i k
        intro hz; rw [hz, mul_zero] at h
        exact mul_ne_zero hd0 hvik h.symm
      · have h := hD1 i k
        intro hz; rw [hz, mul_zero] at h
        exact mul_ne_zero hd1 hvik h.symm
    have hvjk : vVec j k ≠ 0 := by
      rcases hOffdiag_d_ne j ⟨i, hij, Or.inr hVij⟩ with hd0 | hd1
      · have h := hD0s j k
        intro hz; rw [hz, mul_zero] at h
        exact mul_ne_zero (star_ne_zero.mpr hd0) hwjk h.symm
      · have h := hD1s j k
        intro hz; rw [hz, mul_zero] at h
        exact mul_ne_zero (star_ne_zero.mpr hd1) hwjk h.symm
    have hXZeq : (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec i c1) * XZ c1 c2 * aVec i c2) =
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec j c1) * XZ c1 c2 * aVec j c2) := by
      have h1 := mul_right_cancel₀ hvik (hAZ i k)
      have h2 := mul_right_cancel₀ hvjk (hAZ j k)
      rw [← h1, h2]
    have hXXeq : (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec i c1) * XX c1 c2 * aVec i c2) =
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec j c1) * XX c1 c2 * aVec j c2) := by
      have h1 := mul_right_cancel₀ hvik (hAX i k)
      have h2 := mul_right_cancel₀ hvjk (hAX j k)
      rw [← h1, h2]
    have hGZeq : (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec i c1) * XZ c1 c2 * gVec i c2) =
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec j c1) * XZ c1 c2 * gVec j c2) := by
      have h1 := mul_right_cancel₀ hwik (hBZ i k)
      have h2 := mul_right_cancel₀ hwjk (hBZ j k)
      rw [← h1, h2]
    have hGXeq : (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec i c1) * XX c1 c2 * gVec i c2) =
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec j c1) * XX c1 c2 * gVec j c2) := by
      have h1 := mul_right_cancel₀ hwik (hBX i k)
      have h2 := mul_right_cancel₀ hwjk (hBX j k)
      rw [← h1, h2]
    have hCrossEq :
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec i c1) * XZ c1 c2 * aVec i c2) *
          star (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec i c1) * XX c1 c2 * aVec i c2) =
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec j c1) * XZ c1 c2 * aVec j c2) *
          star (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec j c1) * XX c1 c2 * aVec j c2) := by
      have hProd : ∀ r : M, vVec r k ≠ 0 → wVec r k ≠ 0 →
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * XZ c1 c2 * aVec r c2) *
            star (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * XX c1 c2 * aVec r c2) =
          DZ k * star (DX k) := by
        intro r hvr hwr
        apply mul_right_cancel₀ (mul_ne_zero hvr hwr)
        calc _ = ((∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * XZ c1 c2 * aVec r c2) * vVec r k) *
              (star (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * XX c1 c2 * aVec r c2) * wVec r k) := by ring
          _ = (DZ k * wVec r k) * (star (DX k) * vVec r k) := by rw [← hDZ r k, ← hDXs r k]
          _ = DZ k * star (DX k) * (vVec r k * wVec r k) := by ring
      rw [hProd i hvik hwik, hProd j hvjk hwjk]
    have hPopEq :
        let diZ := ∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec i c1) * XZ c1 c2 * aVec i c2
        let djZ := ∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec j c1) * XZ c1 c2 * aVec j c2
        (t0 : ℂ) * (diZ * star diZ) * vecIP (aVec j) (aVec i) +
        (t1 : ℂ) * vecIP (gVec j) (gVec i) * diZ * star djZ = 0 := by
      intro diZ djZ
      have hDsq : diZ * star diZ = DZ k * star (DZ k) := by
        apply mul_right_cancel₀ (mul_ne_zero hvik hwik)
        calc diZ * star diZ * (vVec i k * wVec i k) = (diZ * vVec i k) * (star diZ * wVec i k) := by ring
          _ = (DZ k * wVec i k) * (star (DZ k) * vVec i k) := by rw [← hDZ i k, ← hDZs i k]
          _ = DZ k * star (DZ k) * (vVec i k * wVec i k) := by ring
      have hWprod : DZ k * star (DZ k) * (wVec i k * star (wVec j k)) =
          diZ * star djZ * (vVec i k * star (vVec j k)) := by
        calc DZ k * star (DZ k) * (wVec i k * star (wVec j k))
            = (DZ k * wVec i k) * star (DZ k * wVec j k) := by rw [star_mul']; ring
          _ = (diZ * vVec i k) * star (djZ * vVec j k) := by rw [hDZ i k, hDZ j k]
          _ = diZ * star djZ * (vVec i k * star (vVec j k)) := by rw [star_mul']; ring
      have hP := hPopExp i j k hij
      have hMul : (DZ k * star (DZ k)) *
          ((t0 : ℂ) * vecIP (aVec j) (aVec i) * (vVec i k * star (vVec j k)) +
           (t1 : ℂ) * vecIP (gVec j) (gVec i) * (wVec i k * star (wVec j k))) = 0 := by
        rw [hP, mul_zero]
      have hRearr : ((t0 : ℂ) * (diZ * star diZ) * vecIP (aVec j) (aVec i) +
          (t1 : ℂ) * vecIP (gVec j) (gVec i) * diZ * star djZ) * (vVec i k * star (vVec j k)) = 0 := by
        rw [← hMul, hDsq]
        calc _ = (DZ k * star (DZ k)) * ((t0 : ℂ) * vecIP (aVec j) (aVec i) * (vVec i k * star (vVec j k))) +
              (t1 : ℂ) * vecIP (gVec j) (gVec i) * (diZ * star djZ * (vVec i k * star (vVec j k))) := by ring
          _ = (DZ k * star (DZ k)) * ((t0 : ℂ) * vecIP (aVec j) (aVec i) * (vVec i k * star (vVec j k))) +
              (t1 : ℂ) * vecIP (gVec j) (gVec i) * (DZ k * star (DZ k) * (wVec i k * star (wVec j k))) := by
                rw [hWprod]
          _ = _ := by ring
      exact (mul_eq_zero.mp hRearr).resolve_right (mul_ne_zero hvik (star_ne_zero.mpr hvjk))
    exact r2_typeII_offdiag_is_uY α t0 t1 hα0 ht1 (aVec i) (gVec i) (aVec j) (gVec j)
      (ha_norm i) (hg_norm i) (ha_norm j) (hg_norm j) hOrth (hAGrr_ne i) (hAGrr_ne j)
      hXZeq hXXeq hGZeq hGXeq hCrossEq hPopEq
  -- Convenience wrapper: every off-diagonal-`V` column `r` has `aVec r, gVec r ∝ uY s_r`!
  have hOffdiag_uY : ∀ r : M, (∃ t : M, t ≠ r ∧ (V r t ≠ 0 ∨ V t r ≠ 0)) →
      ∃ (sr : Qubit) (ζa ζg : ℂ), ‖ζa‖ = 1 ∧ ‖ζg‖ = 1 ∧ aVec r = ζa • uY sr ∧ gVec r = ζg • uY sr := by
    intro r ⟨t, htr, hVne⟩
    rcases hVne with h1 | h2
    · obtain ⟨s0, ζa, ζg, _, _, h1, h2, _, _, ha, hg, _, _⟩ := hOffdiag_pair r t htr.symm h1
      exact ⟨s0, ζa, ζg, h1, h2, ha, hg⟩
    · obtain ⟨s0, _, _, ζaj, ζgj, _, _, h3, h4, _, _, ha, hg⟩ := hOffdiag_pair t r htr h2
      exact ⟨1 - s0, ζaj, ζgj, h3, h4, ha, hg⟩
  -- Helper: `g` on any vector `u` given `aVec, gVec, vVec, wVec` when `vVec r = wVec r` up to phase (`V` diagonal at `r`):
  have hDiagV_W : ∀ r : M, (∀ t : M, t ≠ r → V r t = 0 ∧ V t r = 0) →
      ∃ (μ : ℂ) (W : CMatrix Qubit Qubit), ‖μ‖ = 1 ∧ wVec r = μ • vVec r ∧
        Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
        (∀ a c k, g (c, k) (a, r) = W c a * vVec r k) ∧
        W.mulVec ψ0 = aVec r ∧ W.mulVec ψ1 = μ • gVec r := by
    intro r hDiag
    have hVnorm : ‖V r r‖ = 1 := by
      have hRow := congrArg Complex.re (congrFun (congrFun hV_unit_r r) r)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re] at hRow
      rw [Finset.sum_eq_single r] at hRow
      · rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hRow
        nlinarith [norm_nonneg (V r r)]
      · intro t _ htr; simp [(hDiag t htr).1]
      · intro h; exact (h (Finset.mem_univ r)).elim
    have hwEq : wVec r = V r r • vVec r := by
      have hDiff : vecIP (wVec r - V r r • vVec r) (wVec r - V r r • vVec r) = 0 := by
        have hSt : star (V r r) * V r r = 1 := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hVnorm]; norm_num
        simp only [sub_eq_add_neg, ← neg_smul, vecIP_add_left, vecIP_add_right, vecIP_smul_left,
          vecIP_smul_right, star_neg, hw_on r r, hv_on r r, ite_true]
        have hvw : vecIP (vVec r) (wVec r) = V r r := rfl
        have hwv : vecIP (wVec r) (vVec r) = star (V r r) := by rw [← vecIP_conj_symm]
        rw [hvw, hwv]
        calc 1 + -star (V r r) * V r r + -V r r * (star (V r r) + -star (V r r) * 1)
            = 1 - star (V r r) * V r r := by ring
          _ = 0 := by rw [hSt, sub_self]
      exact sub_eq_zero.mp ((vecIP_self_eq_zero_iff _).mp hDiff)
    -- Construct `W` from `W |0⟩ = (aVec r + μ • gVec r)/(2 c)` and `W |1⟩ = (aVec r - μ • gVec r)/(2 s)`!
    let μ : ℂ := V r r
    let W : CMatrix Qubit Qubit := fun q a =>
      if a = 0 then (aVec r q + μ * gVec r q) / (2 * c)
      else (aVec r q - μ * gVec r q) / (2 * s)
    have hgW : ∀ a q k, g (q, k) (a, r) = W q a * vVec r k := by
      intro a q k
      have h0 := hg0 r q k
      have h1 := hg1' r q k
      simp only [Fin.sum_univ_two, ψ0, ψ1, Matrix.cons_val_zero, Matrix.cons_val_one, hwEq,
        Pi.smul_apply, smul_eq_mul] at h0 h1
      have ha2 : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases ha2 with rfl | rfl
      · simp only [W, ite_true]
        apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hc_ne)
        have hLHS : 2 * c * g (q, k) (0, r) = (aVec r q + μ * gVec r q) * vVec r k := by
          linear_combination h0 + h1
        rw [hLHS]; field_simp [hc_ne]
      · simp only [W, show (1 : Qubit) ≠ 0 by decide, ite_false]
        apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs_ne)
        have hLHS : 2 * s * g (q, k) (1, r) = (aVec r q - μ * gVec r q) * vVec r k := by
          linear_combination h0 - h1
        rw [hLHS]; field_simp [hs_ne]
    have hWhW : Wᴴ * W = 1 := by
      ext a1 a2
      have h1 := congrFun (congrFun hg1 (a1, r)) (a2, r)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] at h1 ⊢
      have hEq : ∑ q : Qubit, ∑ k : M, star (g (q, k) (a1, r)) * g (q, k) (a2, r) =
          (∑ q : Qubit, star (W q a1) * W q a2) * vecIP (vVec r) (vVec r) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [vecIP, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [hgW a1 q k, hgW a2 q k, star_mul']; ring
      rw [hEq, hv_on r r, if_pos rfl, mul_one] at h1
      simpa using h1
    have hW0 : W.mulVec ψ0 = aVec r := by
      ext q; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ψ0, Matrix.cons_val_zero,
        Matrix.cons_val_one, W, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]
      field_simp [hc_ne, hs_ne]; ring
    have hW1 : W.mulVec ψ1 = μ • gVec r := by
      ext q; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ψ1, Matrix.cons_val_zero,
        Matrix.cons_val_one, W, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, Pi.smul_apply, smul_eq_mul]
      field_simp [hc_ne, hs_ne]; ring
    exact ⟨μ, W, hVnorm, hwEq, hWhW, mul_eq_one_comm.mp hWhW, hgW, hW0, hW1⟩
  -- Step 5: No diagonal-`V` column `i` can share a row `k` with ANY other column `j ≠ i`!
  have hDiagV_disjoint : ∀ i j k : M, i ≠ j → (∀ t : M, t ≠ i → V i t = 0 ∧ V t i = 0) →
      vVec i k ≠ 0 → vVec j k = 0 := by
    intro i j k hij hDiagI hvik
    by_contra hvjk
    obtain ⟨μi, Wi, hμi, hwiEq, hWi_l, hWi_r, _, hWi0, hWi1⟩ := hDiagV_W i hDiagI
    have hwik : wVec i k ≠ 0 := by
      rw [hwiEq, Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero (fun hz => by rw [hz, norm_zero] at hμi; norm_num at hμi) hvik
    by_cases hDiagJ : ∀ t : M, t ≠ j → V j t = 0 ∧ V t j = 0
    · -- Both `i` and `j` are diagonal-`V`! `Wiᴴ X Wi = Wjᴴ X Wj` for `X ∈ {XZ, XX}` → `Wj = η • Wi` → contradicts `hPopExp`!
      obtain ⟨μj, Wj, hμj, hwjEq, hWj_l, hWj_r, _, hWj0, hWj1⟩ := hDiagV_W j hDiagJ
      have hwjk : wVec j k ≠ 0 := by
        rw [hwjEq, Pi.smul_apply, smul_eq_mul]
        exact mul_ne_zero (fun hz => by rw [hz, norm_zero] at hμj; norm_num at hμj) hvjk
      have hMatEq : ∀ (X : CMatrix Qubit Qubit) (A B D : M → ℂ),
          (∀ r m, A m * vVec r m = (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec r c1) * X c1 c2 * aVec r c2) * vVec r m) →
          (∀ r m, B m * wVec r m = (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * gVec r c2) * wVec r m) →
          (∀ r m, D m * wVec r m = (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * aVec r c2) * vVec r m) →
          X = Xᴴ →
          Wiᴴ * X * Wi = Wjᴴ * X * Wj := by
        intro X A B D hA hB hD hXherm
        let Mi : CMatrix Qubit Qubit := Wiᴴ * X * Wi
        let Mj : CMatrix Qubit Qubit := Wjᴴ * X * Wj
        have hEval : ∀ (W : CMatrix Qubit Qubit) (u1 u2 : Qubit → ℂ),
            star u1 ⬝ᵥ (Wᴴ * X * W).mulVec u2 =
            ∑ c1 : Qubit, ∑ c2 : Qubit, star ((W.mulVec u1) c1) * X c1 c2 * (W.mulVec u2) c2 := fun W u1 u2 => by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Pi.star_apply, Fin.sum_univ_two, star_add, star_mul']
          ring
        have h00 : star ψ0 ⬝ᵥ Mi.mulVec ψ0 = star ψ0 ⬝ᵥ Mj.mulVec ψ0 := by
          rw [hEval Wi ψ0 ψ0, hEval Wj ψ0 ψ0, hWi0, hWj0]
          rw [← mul_right_cancel₀ hvik (hA i k), mul_right_cancel₀ hvjk (hA j k)]
        have h11 : star ψ1 ⬝ᵥ Mi.mulVec ψ1 = star ψ1 ⬝ᵥ Mj.mulVec ψ1 := by
          rw [hEval Wi ψ1 ψ1, hEval Wj ψ1 ψ1, hWi1, hWj1]
          have hScal : ∀ (μ : ℂ) (u : Qubit → ℂ), ‖μ‖ = 1 →
              (∑ c1 : Qubit, ∑ c2 : Qubit, star ((μ • u) c1) * X c1 c2 * (μ • u) c2) =
              ∑ c1 : Qubit, ∑ c2 : Qubit, star (u c1) * X c1 c2 * u c2 := fun μ u hμ => by
            have h1 : star μ * μ = 1 := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
            refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul, star_mul']
            calc star μ * star (u c1) * X c1 c2 * (μ * u c2) = (star μ * μ) * (star (u c1) * X c1 c2 * u c2) := by ring
              _ = _ := by rw [h1, one_mul]
          rw [hScal μi (gVec i) hμi, hScal μj (gVec j) hμj]
          rw [← mul_right_cancel₀ hwik (hB i k), mul_right_cancel₀ hwjk (hB j k)]
        have h10 : star ψ1 ⬝ᵥ Mi.mulVec ψ0 = star ψ1 ⬝ᵥ Mj.mulVec ψ0 := by
          rw [hEval Wi ψ1 ψ0, hEval Wj ψ1 ψ0, hWi0, hWi1, hWj0, hWj1]
          have hStep : ∀ (r : M) (μ : ℂ), ‖μ‖ = 1 → wVec r = μ • vVec r → vVec r k ≠ 0 →
              (∑ c1 : Qubit, ∑ c2 : Qubit, star ((μ • gVec r) c1) * X c1 c2 * aVec r c2) = D k := by
            intro r μ hμ hwr hvr
            have h1 : star μ * μ = 1 := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
            have hDr := hD r k
            rw [hwr, Pi.smul_apply, smul_eq_mul] at hDr
            have hEq : D k * μ = ∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * aVec r c2 :=
              mul_right_cancel₀ hvr (by linear_combination hDr)
            trans (star μ * (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * X c1 c2 * aVec r c2))
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c1 _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c2 _ => by
                simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring
            · rw [← hEq]; calc star μ * (D k * μ) = (star μ * μ) * D k := by ring
                _ = D k := by rw [h1, one_mul]
          rw [hStep i μi hμi hwiEq hvik, hStep j μj hμj hwjEq hvjk]
        have h01 : star ψ0 ⬝ᵥ Mi.mulVec ψ1 = star ψ0 ⬝ᵥ Mj.mulVec ψ1 := by
          have hHerm : ∀ (W : CMatrix Qubit Qubit), (Wᴴ * X * W)ᴴ = Wᴴ * X * W := fun W => by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← hXherm]
          have hFlip : ∀ (N : CMatrix Qubit Qubit), Nᴴ = N →
              star ψ0 ⬝ᵥ N.mulVec ψ1 = star (star ψ1 ⬝ᵥ N.mulVec ψ0) := fun N hN => by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul', star_star]
            have hNij : ∀ a b : Qubit, star (N a b) = N b a := fun a b => by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hN b) a
            rw [hNij 0 0, hNij 0 1, hNij 1 0, hNij 1 1]; ring
          rw [hFlip Mi (hHerm Wi), hFlip Mj (hHerm Wj), h10]
        -- Since `{ψ0, ψ1}` is a basis (`ψ0 = ![c, s], ψ1 = ![c, -s]`), `Mi = Mj`!
        let Δ : CMatrix Qubit Qubit := Mi - Mj
        have hΔ00 : star ψ0 ⬝ᵥ Δ.mulVec ψ0 = 0 := by
          simp only [Δ, Matrix.sub_mulVec, dotProduct_sub, h00, sub_self]
        have hΔ11 : star ψ1 ⬝ᵥ Δ.mulVec ψ1 = 0 := by
          simp only [Δ, Matrix.sub_mulVec, dotProduct_sub, h11, sub_self]
        have hΔ10 : star ψ1 ⬝ᵥ Δ.mulVec ψ0 = 0 := by
          simp only [Δ, Matrix.sub_mulVec, dotProduct_sub, h10, sub_self]
        have hΔ01 : star ψ0 ⬝ᵥ Δ.mulVec ψ1 = 0 := by
          simp only [Δ, Matrix.sub_mulVec, dotProduct_sub, h01, sub_self]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, ψ0, ψ1,
          Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, hsc, hss] at hΔ00 hΔ11 hΔ10 hΔ01
        have h00z : Δ 0 0 = 0 := (mul_eq_zero.mp (show (4 * c * c) * Δ 0 0 = 0 by
          linear_combination hΔ00 + hΔ11 + hΔ10 + hΔ01)).resolve_left
          (mul_ne_zero (mul_ne_zero (by norm_num) hc_ne) hc_ne)
        have h11z : Δ 1 1 = 0 := (mul_eq_zero.mp (show (4 * s * s) * Δ 1 1 = 0 by
          linear_combination hΔ00 + hΔ11 - hΔ10 - hΔ01)).resolve_left
          (mul_ne_zero (mul_ne_zero (by norm_num) hs_ne) hs_ne)
        have h01z : Δ 0 1 = 0 := (mul_eq_zero.mp (show (4 * c * s) * Δ 0 1 = 0 by
          linear_combination hΔ00 - hΔ11 + hΔ10 - hΔ01)).resolve_left
          (mul_ne_zero (mul_ne_zero (by norm_num) hc_ne) hs_ne)
        have h10z : Δ 1 0 = 0 := (mul_eq_zero.mp (show (4 * c * s) * Δ 1 0 = 0 by
          linear_combination hΔ00 - hΔ11 - hΔ10 + hΔ01)).resolve_left
          (mul_ne_zero (mul_ne_zero (by norm_num) hc_ne) hs_ne)
        ext a b; apply sub_eq_zero.mp
        fin_cases a <;> fin_cases b <;> assumption
      have hXZh : XZ = XZᴴ := by ext a b; fin_cases a <;> fin_cases b <;> simp [XZ]
      have hXXh : XX = XXᴴ := by ext a b; fin_cases a <;> fin_cases b <;> simp [XX]
      have hCommZ : (Wj * Wiᴴ) * XZ = XZ * (Wj * Wiᴴ) := by
        have hE := hMatEq XZ AZ BZ DZ hAZ hBZ hDZ hXZh
        calc (Wj * Wiᴴ) * XZ = Wj * (Wiᴴ * XZ * Wi) * Wiᴴ := by
              simp only [Matrix.mul_assoc]; rw [hWi_r, Matrix.mul_one]
          _ = Wj * (Wjᴴ * XZ * Wj) * Wiᴴ := by rw [hE]
          _ = XZ * (Wj * Wiᴴ) := by simp only [← Matrix.mul_assoc, hWj_r, Matrix.one_mul]
      have hCommX : (Wj * Wiᴴ) * XX = XX * (Wj * Wiᴴ) := by
        have hE := hMatEq XX AX BX DX hAX hBX hDX hXXh
        calc (Wj * Wiᴴ) * XX = Wj * (Wiᴴ * XX * Wi) * Wiᴴ := by
              simp only [Matrix.mul_assoc]; rw [hWi_r, Matrix.mul_one]
          _ = Wj * (Wjᴴ * XX * Wj) * Wiᴴ := by rw [hE]
          _ = XX * (Wj * Wiᴴ) := by simp only [← Matrix.mul_assoc, hWj_r, Matrix.one_mul]
      have hScal := isScalar_of_comm_Z_X α hα0 (Wj * Wiᴴ) hCommZ hCommX
      let η : ℂ := (Wj * Wiᴴ) 0 0
      have hWjEq : Wj = η • Wi := by
        calc Wj = (Wj * Wiᴴ) * Wi := by rw [Matrix.mul_assoc, hWi_l, Matrix.mul_one]
          _ = (η • (1 : CMatrix Qubit Qubit)) * Wi := by rw [hScal]
          _ = η • Wi := by rw [Matrix.smul_mul, Matrix.one_mul]
      have hη_ne : η ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hWjEq
        have h1 := hWj_l; rw [hWjEq, Matrix.mul_zero] at h1
        exact zero_ne_one (congrFun (congrFun h1 0) 0)
      -- Now evaluate `hPopExp i j k hij` → `star η * (t0 + t1) * vVec i k * star (vVec j k) = 0`, contradiction!
      have hPop0 := hPopExp i j k hij
      have hIP_a : vecIP (aVec j) (aVec i) = star η := by
        rw [← hWi0, ← hWj0, hWjEq, Matrix.smul_mulVec, vecIP_smul_left]
        have hUnit : vecIP (Wi.mulVec ψ0) (Wi.mulVec ψ0) = 1 := by rw [hWi0]; exact ha_norm i
        rw [hUnit, mul_one]
      have hIP_g : vecIP (gVec j) (gVec i) * (μi * star μj) = star η := by
        have h1 : vecIP (μj • gVec j) (μi • gVec i) = star η := by
          rw [← hWi1, ← hWj1, hWjEq, Matrix.smul_mulVec, vecIP_smul_left]
          have hUnit : vecIP (Wi.mulVec ψ1) (Wi.mulVec ψ1) = 1 := by
            rw [hWi1, vecIP_smul_left, vecIP_smul_right, hg_norm i, mul_one]
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμi]; norm_num
          rw [hUnit, mul_one]
        rw [vecIP_smul_left, vecIP_smul_right] at h1
        linear_combination h1
      rw [hwiEq, hwjEq] at hPop0
      simp only [Pi.smul_apply, smul_eq_mul, star_mul'] at hPop0
      have hColl : star η * ((t0 : ℂ) + (t1 : ℂ)) * (vVec i k * star (vVec j k)) = 0 := by
        rw [← hPop0, hIP_a]
        calc star η * ((t0 : ℂ) + (t1 : ℂ)) * (vVec i k * star (vVec j k))
            = (t0 : ℂ) * star η * (vVec i k * star (vVec j k)) +
              (t1 : ℂ) * (vecIP (gVec j) (gVec i) * (μi * star μj)) * (vVec i k * star (vVec j k)) := by
                rw [hIP_g]; ring
          _ = _ := by ring
      have hSum1 : (t0 : ℂ) + (t1 : ℂ) = 1 := by exact_mod_cast htSum
      rw [hSum1, mul_one] at hColl
      exact mul_ne_zero (star_ne_zero.mpr hη_ne) (mul_ne_zero hvik (star_ne_zero.mpr hvjk)) hColl
    · -- `j` is off-diagonal-`V`! Then `aVec j, gVec j ∝ uY s_j` → `aVec i, gVec i ∝ uY ±` → contradicts `‖vecIP (aVec i) (gVec i)‖ = α`!
      push_neg at hDiagJ
      obtain ⟨t, htj, hVtne⟩ := hDiagJ
      have hOffJ : ∃ t' : M, t' ≠ j ∧ (V j t' ≠ 0 ∨ V t' j ≠ 0) := by
        by_cases h1 : V j t ≠ 0
        · exact ⟨t, htj, Or.inl h1⟩
        · exact ⟨t, htj, Or.inr (hVtne (not_not.mp h1))⟩
      obtain ⟨sj, ζaj, ζgj, hζaj, hζgj, hajEq, hgjEq⟩ := hOffdiag_uY j hOffJ
      have hwjk : wVec j k ≠ 0 := by
        rcases hOffdiag_d_ne j hOffJ with hd0 | hd1
        · have h := hD0 j k; intro hz; rw [hz, mul_zero] at h; exact mul_ne_zero hd0 hvjk h.symm
        · have h := hD1 j k; intro hz; rw [hz, mul_zero] at h; exact mul_ne_zero hd1 hvjk h.symm
      -- Compute `⟨uY sj | XZ | uY sj⟩ = 1` and `⟨uY sj | XX | uY sj⟩ = 0`!
      have huYZ : (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY sj c1) * XZ c1 c2 * uY sj c2) = 1 := by
        have h2 : (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul]
          have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
            rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          rw [hR]; push_cast; ring
        have hS2 : sj = 0 ∨ sj = 1 := by fin_cases sj <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hS2 with rfl | rfl
        · simp only [Fin.sum_univ_two, XZ, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            uY, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal,
            Complex.conj_I, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
          calc (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (1 + (α : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) +
                (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ))) * (1 - (α : ℂ)) * (Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ)))
              = ((((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) *
                  ((1 + (α : ℂ)) - (Complex.I * Complex.I) * (1 - (α : ℂ))) := by ring
            _ = 1 := by rw [h2, Complex.I_mul_I]; ring
        · simp only [Fin.sum_univ_two, XZ, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            uY, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add, Complex.star_def, map_mul, map_neg,
            Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
          calc (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (1 + (α : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) +
                (-(-Complex.I) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) * (1 - (α : ℂ)) * (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ)))
              = ((((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) *
                  ((1 + (α : ℂ)) - (Complex.I * Complex.I) * (1 - (α : ℂ))) := by ring
            _ = 1 := by rw [h2, Complex.I_mul_I]; ring
      have huYX : (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY sj c1) * XX c1 c2 * uY sj c2) = 0 := by
        have hS2 : sj = 0 ∨ sj = 1 := by fin_cases sj <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hS2 with rfl | rfl <;>
        · simp only [Fin.sum_univ_two, XX, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, uY, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false,
            mul_zero, zero_mul, mul_one, add_zero, zero_add, Complex.star_def, map_mul, map_neg,
            Complex.conj_ofReal, Complex.conj_I]
          ring
      have hScalQuad : ∀ (X : CMatrix Qubit Qubit) (ζ : ℂ) (u : Qubit → ℂ), ‖ζ‖ = 1 →
          (∑ c1 : Qubit, ∑ c2 : Qubit, star ((ζ • u) c1) * X c1 c2 * (ζ • u) c2) =
          ∑ c1 : Qubit, ∑ c2 : Qubit, star (u c1) * X c1 c2 * u c2 := fun X ζ u hζ => by
        have h1 : star ζ * ζ = 1 := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num
        refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, star_mul']
        calc star ζ * star (u c1) * X c1 c2 * (ζ * u c2) = (star ζ * ζ) * (star (u c1) * X c1 c2 * u c2) := by ring
          _ = _ := by rw [h1, one_mul]
      have ha_Z : (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec i c1) * XZ c1 c2 * aVec i c2) = 1 := by
        rw [← mul_right_cancel₀ hvik (hAZ i k), mul_right_cancel₀ hvjk (hAZ j k), hajEq,
          hScalQuad XZ ζaj (uY sj) hζaj, huYZ]
      have ha_X : (∑ c1 : Qubit, ∑ c2 : Qubit, star (aVec i c1) * XX c1 c2 * aVec i c2) = 0 := by
        rw [← mul_right_cancel₀ hvik (hAX i k), mul_right_cancel₀ hvjk (hAX j k), hajEq,
          hScalQuad XX ζaj (uY sj) hζaj, huYX]
      have hg_Z : (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec i c1) * XZ c1 c2 * gVec i c2) = 1 := by
        rw [← mul_right_cancel₀ hwik (hBZ i k), mul_right_cancel₀ hwjk (hBZ j k), hgjEq,
          hScalQuad XZ ζgj (uY sj) hζgj, huYZ]
      have hg_X : (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec i c1) * XX c1 c2 * gVec i c2) = 0 := by
        rw [← mul_right_cancel₀ hwik (hBX i k), mul_right_cancel₀ hwjk (hBX j k), hgjEq,
          hScalQuad XX ζgj (uY sj) hζgj, huYX]
      -- Any unit vector `u` with `⟨u|XZ|u⟩ = 1` and `⟨u|XX|u⟩ = 0` has `u 1 = ± I * u 0` and `star (u 0) * u 0 = 1/2`!
      have hIsUY : ∀ u : Qubit → ℂ, vecIP u u = 1 →
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (u c1) * XZ c1 c2 * u c2) = 1 →
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (u c1) * XX c1 c2 * u c2) = 0 →
          star (u 0) * u 0 = (1 / 2 : ℂ) ∧ (u 1 = Complex.I * u 0 ∨ u 1 = -Complex.I * u 0) := by
        intro u hu hZ hX
        have hS : (u 0).re ^ 2 + (u 0).im ^ 2 + ((u 1).re ^ 2 + (u 1).im ^ 2) = 1 := by
          have h := congrArg Complex.re hu
          simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.mul_re, Complex.star_def,
            Complex.conj_re, Complex.conj_im, Complex.one_re] at h; linarith
        have hZre := congrArg Complex.re hZ
        simp only [Fin.sum_univ_two, XZ, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_true, ite_false,
          mul_zero, zero_mul, add_zero, zero_add, Complex.add_re, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.one_re] at hZre
        have hEqN : (u 0).re ^ 2 + (u 0).im ^ 2 = (u 1).re ^ 2 + (u 1).im ^ 2 := by
          have hDiff : α * (((u 0).re ^ 2 + (u 0).im ^ 2) - ((u 1).re ^ 2 + (u 1).im ^ 2)) = 0 := by
            linear_combination hZre - hS
          exact sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left hα0.ne')
        have hN0 : (u 0).re ^ 2 + (u 0).im ^ 2 = 1 / 2 := by linarith
        have hst0 : star (u 0) * u 0 = (1 / 2 : ℂ) := by
          apply Complex.ext
          · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
              Complex.div_ofNat, Complex.one_re]; linarith
          · simp [Complex.mul_im]; ring
        have hu0_ne : u 0 ≠ 0 := fun hz => by rw [hz, mul_zero] at hst0; norm_num at hst0
        have hXre := congrArg Complex.re hX
        simp only [Fin.sum_univ_two, XX, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, zero_mul, mul_one, add_zero, zero_add, Complex.add_re,
          Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.zero_re] at hXre
        have hR : (star (u 0) * u 1).re = 0 := by
          simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; linarith
        have hI2 : (star (u 0) * u 1).im ^ 2 = (1 / 2) ^ 2 := by
          have h1 : (star (u 0) * u 1).re ^ 2 + (star (u 0) * u 1).im ^ 2 =
              ((u 0).re ^ 2 + (u 0).im ^ 2) * ((u 1).re ^ 2 + (u 1).im ^ 2) := by
            simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
          rw [hR, hN0, ← hEqN, hN0] at h1; linarith
        have hIpm : (star (u 0) * u 1).im = 1 / 2 ∨ (star (u 0) * u 1).im = -(1 / 2) :=
          sq_eq_sq_iff_eq_or_eq_neg.mp hI2
        refine ⟨hst0, ?_⟩
        rcases hIpm with hP | hM
        · left
          apply mul_left_cancel₀ (star_ne_zero.mpr hu0_ne)
          have hEqC : star (u 0) * u 1 = Complex.I * (1 / 2 : ℂ) :=
            Complex.ext (by rw [hR]; simp) (by rw [hP]; simp)
          rw [hEqC, ← hst0]; ring
        · right
          apply mul_left_cancel₀ (star_ne_zero.mpr hu0_ne)
          have hEqC : star (u 0) * u 1 = -Complex.I * (1 / 2 : ℂ) :=
            Complex.ext (by rw [hR]; simp) (by rw [hM]; simp)
          rw [hEqC, ← hst0]; ring
      obtain ⟨ha0s, ha1pm⟩ := hIsUY (aVec i) (ha_norm i) ha_Z ha_X
      obtain ⟨hg0s, hg1pm⟩ := hIsUY (gVec i) (hg_norm i) hg_Z hg_X
      -- Now `‖vecIP (aVec i) (gVec i)‖` is either `1` or `0`, contradicting `‖vecIP (aVec i) (gVec i)‖ = α ∈ (0, 1)`!
      have hAGn : ‖vecIP (aVec i) (gVec i)‖ = α := by
        have h := congrArg norm (hAG_V i i)
        rw [if_pos rfl, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le] at h
        have hV1 : ‖V i i‖ = 1 := by
          have hRow := congrArg Complex.re (congrFun (congrFun hV_unit_r i) i)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re] at hRow
          rw [Finset.sum_eq_single i] at hRow
          · rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hRow
            nlinarith [norm_nonneg (V i i)]
          · intro t _ hti; simp [(hDiagI t hti).1]
          · intro h0; exact (h0 (Finset.mem_univ i)).elim
        rw [hV1, mul_one] at h; exact h
      have hProd : ‖star (aVec i 0) * gVec i 0‖ = 1 / 2 := by
        have h1 : ‖aVec i 0‖ ^ 2 = 1 / 2 := by
          have h := congrArg Complex.re ha0s
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
          simpa using h
        have h2 : ‖gVec i 0‖ ^ 2 = 1 / 2 := by
          have h := congrArg Complex.re hg0s
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
          simpa using h
        rw [norm_mul, norm_star]
        have hSq : (‖aVec i 0‖ * ‖gVec i 0‖) ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [mul_pow, h1, h2]; norm_num
        nlinarith only [hSq, mul_nonneg (norm_nonneg (aVec i 0)) (norm_nonneg (gVec i 0))]
      rcases ha1pm with haP | haM <;> rcases hg1pm with hgP | hgM
      · have hEq : vecIP (aVec i) (gVec i) = 2 * (star (aVec i 0) * gVec i 0) := by
          simp only [vecIP, Fin.sum_univ_two, haP, hgP, Complex.star_def, map_mul, Complex.conj_I]
          calc (starRingEnd ℂ) (aVec i 0) * gVec i 0 + (-Complex.I * (starRingEnd ℂ) (aVec i 0)) * (Complex.I * gVec i 0)
              = (starRingEnd ℂ) (aVec i 0) * gVec i 0 * (1 - Complex.I * Complex.I) := by ring
            _ = 2 * ((starRingEnd ℂ) (aVec i 0) * gVec i 0) := by rw [Complex.I_mul_I]; ring
        rw [hEq, norm_mul, Complex.norm_ofNat, hProd] at hAGn; linarith
      · have hEq : vecIP (aVec i) (gVec i) = 0 := by
          simp only [vecIP, Fin.sum_univ_two, haP, hgM, Complex.star_def, map_mul, Complex.conj_I]
          calc (starRingEnd ℂ) (aVec i 0) * gVec i 0 + (-Complex.I * (starRingEnd ℂ) (aVec i 0)) * (-Complex.I * gVec i 0)
              = (starRingEnd ℂ) (aVec i 0) * gVec i 0 * (1 + Complex.I * Complex.I) := by ring
            _ = 0 := by rw [Complex.I_mul_I]; ring
        rw [hEq, norm_zero] at hAGn; linarith
      · have hEq : vecIP (aVec i) (gVec i) = 0 := by
          simp only [vecIP, Fin.sum_univ_two, haM, hgP, Complex.star_def, map_mul, map_neg, Complex.conj_I]
          calc (starRingEnd ℂ) (aVec i 0) * gVec i 0 + (-(-Complex.I) * (starRingEnd ℂ) (aVec i 0)) * (Complex.I * gVec i 0)
              = (starRingEnd ℂ) (aVec i 0) * gVec i 0 * (1 + Complex.I * Complex.I) := by ring
            _ = 0 := by rw [Complex.I_mul_I]; ring
        rw [hEq, norm_zero] at hAGn; linarith
      · have hEq : vecIP (aVec i) (gVec i) = 2 * (star (aVec i 0) * gVec i 0) := by
          simp only [vecIP, Fin.sum_univ_two, haM, hgM, Complex.star_def, map_mul, map_neg, Complex.conj_I]
          calc (starRingEnd ℂ) (aVec i 0) * gVec i 0 + (-(-Complex.I) * (starRingEnd ℂ) (aVec i 0)) * (-Complex.I * gVec i 0)
              = (starRingEnd ℂ) (aVec i 0) * gVec i 0 * (1 - Complex.I * Complex.I) := by ring
            _ = 2 * ((starRingEnd ℂ) (aVec i 0) * gVec i 0) := by rw [Complex.I_mul_I]; ring
        rw [hEq, norm_mul, Complex.norm_ofNat, hProd] at hAGn; linarith
  -- Step 6: No two off-diagonal-`V` columns with the SAME `s : Qubit` can share a row `k`!
  have hSameS_disjoint : ∀ i j k : M, i ≠ j → ∀ (s0 : Qubit) (ζai ζgi ζaj ζgj : ℂ),
      ‖ζai‖ = 1 → ‖ζgi‖ = 1 → ‖ζaj‖ = 1 → ‖ζgj‖ = 1 →
      aVec i = ζai • uY s0 → gVec i = ζgi • uY s0 →
      aVec j = ζaj • uY s0 → gVec j = ζgj • uY s0 →
      vVec i k ≠ 0 → vVec j k = 0 := by
    intro i j k hij s0 ζai ζgi ζaj ζgj h1 h2 h3 h4 hai hgi haj hgj hvik
    by_contra hvjk
    -- Compute `d_r(XZ) = star ζgr * ζar` (unit norm!) so `DZ k * wVec r k = (star ζgr * ζar) * vVec r k`!
    have hdZ_eq : ∀ (r : M) (ζa ζg : ℂ), aVec r = ζa • uY s0 → gVec r = ζg • uY s0 →
        (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * XZ c1 c2 * aVec r c2) = star ζg * ζa := by
      intro r ζa ζg har hgr
      have huYZ : (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s0 c1) * XZ c1 c2 * uY s0 c2) = 1 := by
        have h2' : (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul]
          have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
            rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          rw [hR]; push_cast; ring
        have hS2 : s0 = 0 ∨ s0 = 1 := by fin_cases s0 <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hS2 with rfl | rfl
        · simp only [Fin.sum_univ_two, XZ, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            uY, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal,
            Complex.conj_I, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
          calc (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (1 + (α : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) +
                (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ))) * (1 - (α : ℂ)) * (Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ)))
              = ((((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) *
                  ((1 + (α : ℂ)) - (Complex.I * Complex.I) * (1 - (α : ℂ))) := by ring
            _ = 1 := by rw [h2', Complex.I_mul_I]; ring
        · simp only [Fin.sum_univ_two, XZ, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            uY, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add, Complex.star_def, map_mul, map_neg,
            Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
          calc (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (1 + (α : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) +
                (-(-Complex.I) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) * (1 - (α : ℂ)) * (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ)))
              = ((((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) *
                  ((1 + (α : ℂ)) - (Complex.I * Complex.I) * (1 - (α : ℂ))) := by ring
            _ = 1 := by rw [h2', Complex.I_mul_I]; ring
      rw [har, hgr, ← mul_one (star ζg * ζa), ← huYZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c2 _ => by
        simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring
    have hDZi := hDZ i k; rw [hdZ_eq i ζai ζgi hai hgi] at hDZi
    have hDZj := hDZ j k; rw [hdZ_eq j ζaj ζgj haj hgj] at hDZj
    have hDsq : DZ k * star (DZ k) = 1 := by
      have hUnit : ∀ z : ℂ, ‖z‖ = 1 → star z * z = 1 := fun z hz => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
      have hwi_ne : wVec i k ≠ 0 := fun hz => by
        rw [hz, mul_zero] at hDZi
        have hnz : star ζgi * ζai ≠ 0 := mul_ne_zero (star_ne_zero.mpr fun h => by rw [h, norm_zero] at h2; norm_num at h2)
          (fun h => by rw [h, norm_zero] at h1; norm_num at h1)
        exact mul_ne_zero hnz hvik hDZi.symm
      apply mul_right_cancel₀ (mul_ne_zero hvik hwi_ne)
      have hDZis := hDZs i k; rw [hdZ_eq i ζai ζgi hai hgi] at hDZis
      calc DZ k * star (DZ k) * (vVec i k * wVec i k) = (DZ k * wVec i k) * (star (DZ k) * vVec i k) := by ring
        _ = (star ζgi * ζai * vVec i k) * (star (star ζgi * ζai) * wVec i k) := by rw [hDZi, hDZis]
        _ = (star ζgi * ζgi) * (star ζai * ζai) * (vVec i k * wVec i k) := by rw [star_mul', star_star]; ring
        _ = 1 * (vVec i k * wVec i k) := by rw [hUnit ζgi h2, hUnit ζai h1, one_mul]
    have hP := hPopExp i j k hij
    have hMul : (DZ k * star (DZ k)) *
        ((t0 : ℂ) * vecIP (aVec j) (aVec i) * (vVec i k * star (vVec j k)) +
         (t1 : ℂ) * vecIP (gVec j) (gVec i) * (wVec i k * star (wVec j k))) = 0 := by rw [hP, mul_zero]
    rw [hai, haj, hgi, hgj, vecIP_smul_left, vecIP_smul_right, vecIP_smul_left, vecIP_smul_right,
      vecIP_uY s0 s0, if_pos rfl, mul_one, mul_one] at hMul
    have hWprod : DZ k * star (DZ k) * (wVec i k * star (wVec j k)) =
        (star ζgi * ζai) * star (star ζgj * ζaj) * (vVec i k * star (vVec j k)) := by
      calc DZ k * star (DZ k) * (wVec i k * star (wVec j k))
          = (DZ k * wVec i k) * star (DZ k * wVec j k) := by rw [star_mul']; ring
        _ = (star ζgi * ζai * vVec i k) * star (star ζgj * ζaj * vVec j k) := by rw [hDZi, hDZj]
        _ = _ := by rw [star_mul']; ring
    have hUnit : ∀ z : ℂ, ‖z‖ = 1 → star z * z = 1 := fun z hz => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
    have hColl : (star ζaj * ζai) * ((t0 : ℂ) + (t1 : ℂ)) * (vVec i k * star (vVec j k)) = 0 := by
      rw [← hMul]
      calc (star ζaj * ζai) * ((t0 : ℂ) + (t1 : ℂ)) * (vVec i k * star (vVec j k))
          = (DZ k * star (DZ k)) * ((t0 : ℂ) * (star ζaj * ζai) * (vVec i k * star (vVec j k))) +
            (t1 : ℂ) * (star ζgj * ζgi) * (DZ k * star (DZ k) * (wVec i k * star (wVec j k))) := by
              rw [hWprod, hDsq, one_mul, star_mul', star_star]
              have hgi1 := hUnit ζgi h2; have hgj1 := hUnit ζgj h4
              calc (star ζaj * ζai) * ((t0 : ℂ) + (t1 : ℂ)) * (vVec i k * star (vVec j k))
                  = (t0 : ℂ) * (star ζaj * ζai) * (vVec i k * star (vVec j k)) +
                    (t1 : ℂ) * (star ζgj * ζgj) * (star ζgi * ζgi) * (star ζaj * ζai) * (vVec i k * star (vVec j k)) := by
                      rw [hgi1, hgj1]; ring
                _ = _ := by ring
        _ = _ := by ring
    have hSum1 : (t0 : ℂ) + (t1 : ℂ) = 1 := by exact_mod_cast htSum
    rw [hSum1, mul_one] at hColl
    have hnz : star ζaj * ζai ≠ 0 := mul_ne_zero
      (star_ne_zero.mpr fun h => by rw [h, norm_zero] at h3; norm_num at h3)
      (fun h => by rw [h, norm_zero] at h1; norm_num at h1)
    exact mul_ne_zero hnz (mul_ne_zero hvik (star_ne_zero.mpr hvjk)) hColl
  -- Step 7: `hRowLe2` for `{vVec r}` + `unitary_row_supp_le_two_block`!
  have hRowLe2 : ∀ k i1 i2 i3 : M, i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
      vVec i1 k ≠ 0 → vVec i2 k ≠ 0 → vVec i3 k = 0 := by
    intro k i1 i2 i3 h12 h13 h23 hv1 hv2
    by_contra hv3
    have hOff : ∀ r : M, vVec r k ≠ 0 → (∃ r' : M, r' ≠ r ∧ vVec r' k ≠ 0) →
        ∃ (sr : Qubit) (ζa ζg : ℂ), ‖ζa‖ = 1 ∧ ‖ζg‖ = 1 ∧ aVec r = ζa • uY sr ∧ gVec r = ζg • uY sr := by
      intro r hvr ⟨r', hr'r, hvr'⟩
      have hNotDiag : ¬(∀ t : M, t ≠ r → V r t = 0 ∧ V t r = 0) :=
        fun hD => hvr' (hDiagV_disjoint r r' k hr'r.symm hD hvr)
      push_neg at hNotDiag
      obtain ⟨t, htr, hVt⟩ := hNotDiag
      refine hOffdiag_uY r ⟨t, htr, ?_⟩
      by_cases h1 : V r t ≠ 0
      · exact Or.inl h1
      · exact Or.inr (hVt (not_not.mp h1))
    obtain ⟨s1, ζa1, ζg1, ha1, hg1, hA1, hG1⟩ := hOff i1 hv1 ⟨i2, h12.symm, hv2⟩
    obtain ⟨s2, ζa2, ζg2, ha2, hg2, hA2, hG2⟩ := hOff i2 hv2 ⟨i1, h12, hv1⟩
    obtain ⟨s3, ζa3, ζg3, ha3, hg3, hA3, hG3⟩ := hOff i3 hv3 ⟨i1, h13, hv1⟩
    have hS2 : ∀ s : Qubit, s = 0 ∨ s = 1 := fun s => by fin_cases s <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hS2 s1 with rfl | rfl <;> rcases hS2 s2 with rfl | rfl <;> rcases hS2 s3 with rfl | rfl
    · exact hv2 (hSameS_disjoint i1 i2 k h12 0 ζa1 ζg1 ζa2 ζg2 ha1 hg1 ha2 hg2 hA1 hG1 hA2 hG2 hv1)
    · exact hv2 (hSameS_disjoint i1 i2 k h12 0 ζa1 ζg1 ζa2 ζg2 ha1 hg1 ha2 hg2 hA1 hG1 hA2 hG2 hv1)
    · exact hv3 (hSameS_disjoint i1 i3 k h13 0 ζa1 ζg1 ζa3 ζg3 ha1 hg1 ha3 hg3 hA1 hG1 hA3 hG3 hv1)
    · exact hv3 (hSameS_disjoint i2 i3 k h23 1 ζa2 ζg2 ζa3 ζg3 ha2 hg2 ha3 hg3 hA2 hG2 hA3 hG3 hv2)
    · exact hv3 (hSameS_disjoint i2 i3 k h23 0 ζa2 ζg2 ζa3 ζg3 ha2 hg2 ha3 hg3 hA2 hG2 hA3 hG3 hv2)
    · exact hv3 (hSameS_disjoint i1 i3 k h13 1 ζa1 ζg1 ζa3 ζg3 ha1 hg1 ha3 hg3 hA1 hG1 hA3 hG3 hv1)
    · exact hv2 (hSameS_disjoint i1 i2 k h12 1 ζa1 ζg1 ζa2 ζg2 ha1 hg1 ha2 hg2 hA1 hG1 hA2 hG2 hv1)
    · exact hv2 (hSameS_disjoint i1 i2 k h12 1 ζa1 ζg1 ζa2 ζg2 ha1 hg1 ha2 hg2 hA1 hG1 hA2 hG2 hv1)
  -- Final dispatch on column `i`:
  intro i
  rcases unitary_row_supp_le_two_block vVec hv_on hRowLe2 i with ⟨k0, hvik0, hSingle⟩ |
      ⟨j, k0, k1, hji, hk01, hvik0, hvik1, hvjk0, hvjk1, hColI, hColJ, hRow0, hRow1⟩
  · -- Single-entry `vVec i` MUST be diagonal-`V`, hence `IsMonomialCol g i`!
    have hDiagI : ∀ t : M, t ≠ i → V i t = 0 ∧ V t i = 0 := by
      intro t hti
      have hNorm1 : ‖vVec i k0‖ ^ 2 = 1 := by
        have h := congrArg Complex.re (hv_on i i)
        rw [if_pos rfl, Complex.one_re, vecIP, Finset.sum_eq_single k0] at h
        · rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
          exact h
        · intro k _ hk; have hz : vVec i k = 0 := by by_contra hne; exact hk (hSingle k hne)
          simp [hz]
        · intro h0; exact (h0 (Finset.mem_univ k0)).elim
      have hRow0 : ∀ r : M, r ≠ i → vVec r k0 = 0 := by
        intro r hri
        let Mv : CMatrix M M := fun k l => vVec l k
        have hMhM : Mvᴴ * Mv = 1 := by
          ext a b; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Mv]; exact hv_on a b
        have hMMh := mul_eq_one_comm.mp hMhM
        have hRow := congrArg Complex.re (congrFun (congrFun hMMh k0) k0)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Mv, Complex.one_re] at hRow
        have hSum : ∑ l : M, ‖vVec l k0‖ ^ 2 = 1 := by
          rw [← hRow, Complex.re_sum]
          refine Finset.sum_congr rfl fun l _ => by
            rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have hLe : ‖vVec i k0‖ ^ 2 + ‖vVec r k0‖ ^ 2 ≤ 1 := by
          rw [← hSum, ← Finset.sum_pair (f := fun l => ‖vVec l k0‖ ^ 2) hri.symm]
          exact Finset.sum_le_univ_sum_of_nonneg fun l => sq_nonneg _
        have hz : ‖vVec r k0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖vVec r k0‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
      constructor
      · by_contra hVit
        have hwtk0 : wVec t k0 ≠ 0 := by
          intro hz
          apply hVit; dsimp only [V, vecIP]
          rw [Finset.sum_eq_single k0]
          · simp [hz]
          · intro k _ hk; have h0 : vVec i k = 0 := by by_contra hne; exact hk (hSingle k hne)
            simp [h0]
          · intro h0; exact (h0 (Finset.mem_univ k0)).elim
        -- Since `V i t ≠ 0`, by `hOffdiag_d_ne t`, `vVec t k0 ≠ 0`, contradicting `hRow0 t hti`!
        rcases hOffdiag_d_ne t ⟨i, hti.symm, Or.inr hVit⟩ with hd0 | hd1
        · have h := hD0s t k0; rw [hRow0 t hti, mul_zero] at h
          exact mul_ne_zero (star_ne_zero.mpr hd0) hwtk0 h.symm
        · have h := hD1s t k0; rw [hRow0 t hti, mul_zero] at h
          exact mul_ne_zero (star_ne_zero.mpr hd1) hwtk0 h.symm
      · by_contra hVti
        -- Since `V t i ≠ 0`, `∃ k` with `vVec t k ≠ 0 ∧ wVec i k ≠ 0`, and `hOffdiag_d_ne i` gives `vVec i k ≠ 0` so `k = k0`, contradicting `hRow0 t hti`!
        obtain ⟨k, _, hTerm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hVti
        have hvtk : vVec t k ≠ 0 := fun hz => hTerm (by simp [hz])
        have hwik : wVec i k ≠ 0 := fun hz => hTerm (by simp [hz])
        have hvik : vVec i k ≠ 0 := by
          rcases hOffdiag_d_ne i ⟨t, hti, Or.inr hVti⟩ with hd0 | hd1
          · have h := hD0s i k; intro hz; rw [hz, mul_zero] at h
            exact mul_ne_zero (star_ne_zero.mpr hd0) hwik h.symm
          · have h := hD1s i k; intro hz; rw [hz, mul_zero] at h
            exact mul_ne_zero (star_ne_zero.mpr hd1) hwik h.symm
        rw [hSingle k hvik] at hvtk
        exact hvtk (hRow0 t hti)
    obtain ⟨_, W, _, _, hWl, hWr, hgW, _, _⟩ := hDiagV_W i hDiagI
    have hNorm1 : ‖vVec i k0‖ = 1 := by
      have h := congrArg Complex.re (hv_on i i)
      rw [if_pos rfl, Complex.one_re, vecIP, Finset.sum_eq_single k0] at h
      · rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
        nlinarith [norm_nonneg (vVec i k0)]
      · intro k _ hk; have hz : vVec i k = 0 := by by_contra hne; exact hk (hSingle k hne)
        simp [hz]
      · intro h0; exact (h0 (Finset.mem_univ k0)).elim
    let W' : CMatrix Qubit Qubit := vVec i k0 • W
    have hStv : star (vVec i k0) * vVec i k0 = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hNorm1]; norm_num
    refine Or.inl ⟨k0, W', ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hStv, one_smul, hWl]
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, hStv, one_smul, hWr]
    · intro a q m
      rw [hgW a q m]
      by_cases hm : m = k0
      · subst hm; simp [W']; ring
      · have hz : vVec i m = 0 := by by_contra hne; exact hm (hSingle m hne)
        simp [hm, hz]
  · -- Isolated `2 × 2` block `{i, j} ↔ {k0, k1}`! Both `i` and `j` are off-diagonal-`V` with opposite `s`!
    have hOffI : ∃ t : M, t ≠ i ∧ (V i t ≠ 0 ∨ V t i ≠ 0) := by
      have hND : ¬(∀ t : M, t ≠ i → V i t = 0 ∧ V t i = 0) :=
        fun hD => hvjk0 (hDiagV_disjoint i j k0 hji.symm hD hvik0)
      push_neg at hND; obtain ⟨t, hti, hVt⟩ := hND
      by_cases h1 : V i t ≠ 0
      · exact ⟨t, hti, Or.inl h1⟩
      · exact ⟨t, hti, Or.inr (hVt (not_not.mp h1))⟩
    have hOffJ : ∃ t : M, t ≠ j ∧ (V j t ≠ 0 ∨ V t j ≠ 0) := by
      have hND : ¬(∀ t : M, t ≠ j → V j t = 0 ∧ V t j = 0) :=
        fun hD => hvik0 (hDiagV_disjoint j i k0 hji hD hvjk0)
      push_neg at hND; obtain ⟨t, htj, hVt⟩ := hND
      by_cases h1 : V j t ≠ 0
      · exact ⟨t, htj, Or.inl h1⟩
      · exact ⟨t, htj, Or.inr (hVt (not_not.mp h1))⟩
    obtain ⟨si, ζai, ζgi, hζai, hζgi, haiEq, hgiEq⟩ := hOffdiag_uY i hOffI
    obtain ⟨sj, ζaj, ζgj, hζaj, hζgj, hajEq, hgjEq⟩ := hOffdiag_uY j hOffJ
    have hsj_eq : sj = 1 - si := by
      have hne : sj ≠ si := by
        intro hEq; subst hEq
        exact hvjk0 (hSameS_disjoint i j k0 hji.symm sj ζai ζgi ζaj ζgj hζai hζgi hζaj hζgj haiEq hgiEq hajEq hgjEq hvik0)
      fin_cases si <;> fin_cases sj <;> first | exact (hne rfl).elim | decide
    subst hsj_eq
    -- Extract `2×2` unitaries `Ui, Uj` from `g (q, k) (a, r)` for `r ∈ {i, j}`!
    have hMkU : ∀ (r : M) (sr : Qubit) (ζa ζg : ℂ),
        aVec r = ζa • uY sr → gVec r = ζg • uY sr →
        (∀ k : M, vVec r k ≠ 0 → k = k0 ∨ k = k1) →
        ∃ U : CMatrix Qubit Qubit, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
          ∀ a q m, g (q, m) (a, r) = uY sr q * (if m = k0 then U 0 a else if m = k1 then U 1 a else 0) := by
      intro r sr ζa ζg har hgr hSuppV
      -- Note `wVec r` is ALSO supported strictly on `{k0, k1}` (since `DZ m * wVec r m = (star ζg * ζa) * vVec r m` and `wVec r` has norm 1)!
      have hSuppW : ∀ k : M, wVec r k ≠ 0 → k = k0 ∨ k = k1 := by
        intro k hwk
        -- Use `hD0s` / `hD1s`? Even simpler: `DZ k * wVec r k = (star ζg * ζa) * vVec r k` and `star (DZ k) * vVec r k = star (star ζg * ζa) * wVec r k`!
        have hdZ_ne : (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * XZ c1 c2 * aVec r c2) ≠ 0 := by
          have hVal : (∑ c1 : Qubit, ∑ c2 : Qubit, star (gVec r c1) * XZ c1 c2 * aVec r c2) = star ζg * ζa := by
            have huYZ : (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY sr c1) * XZ c1 c2 * uY sr c2) = 1 := by
              have h2' : (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
                rw [← Complex.ofReal_mul]
                have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
                  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
                rw [hR]; push_cast; ring
              have hS2 : sr = 0 ∨ sr = 1 := by fin_cases sr <;> [exact Or.inl rfl; exact Or.inr rfl]
              rcases hS2 with rfl | rfl
              · simp only [Fin.sum_univ_two, XZ, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  uY, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_true, ite_false,
                  mul_zero, zero_mul, add_zero, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal,
                  Complex.conj_I, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
                calc (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (1 + (α : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) +
                      (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ))) * (1 - (α : ℂ)) * (Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ)))
                    = ((((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) *
                        ((1 + (α : ℂ)) - (Complex.I * Complex.I) * (1 - (α : ℂ))) := by ring
                  _ = 1 := by rw [h2', Complex.I_mul_I]; ring
              · simp only [Fin.sum_univ_two, XZ, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  uY, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_true, ite_false,
                  mul_zero, zero_mul, add_zero, zero_add, Complex.star_def, map_mul, map_neg,
                  Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
                calc (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (1 + (α : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) +
                      (-(-Complex.I) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) * (1 - (α : ℂ)) * (-Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ)))
                    = ((((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) *
                        ((1 + (α : ℂ)) - (Complex.I * Complex.I) * (1 - (α : ℂ))) := by ring
                  _ = 1 := by rw [h2', Complex.I_mul_I]; ring
            rw [har, hgr, ← mul_one (star ζg * ζa), ← huYZ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c2 _ => by
              simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring
          rw [hVal]
          have hza : ζa ≠ 0 := fun hz => by
            have h := ha_norm r; rw [har, hz, zero_smul, vecIP_zero_right] at h; exact zero_ne_one h
          have hzg : ζg ≠ 0 := fun hz => by
            have h := hg_norm r; rw [hgr, hz, zero_smul, vecIP_zero_right] at h; exact zero_ne_one h
          exact mul_ne_zero (star_ne_zero.mpr hzg) hza
        have hvrk : vVec r k ≠ 0 := by
          have h := hDZs r k; intro hz; rw [hz, mul_zero] at h
          exact mul_ne_zero (star_ne_zero.mpr hdZ_ne) hwk h.symm
        exact hSuppV k hvrk
      let U : CMatrix Qubit Qubit := fun b a =>
        let mk := if b = 0 then k0 else k1
        if a = 0 then (ζa * vVec r mk + ζg * wVec r mk) / (2 * c)
        else (ζa * vVec r mk - ζg * wVec r mk) / (2 * s)
      have hgU : ∀ a q m, g (q, m) (a, r) = uY sr q * (if m = k0 then U 0 a else if m = k1 then U 1 a else 0) := by
        intro a q m
        have h0 := hg0 r q m
        have h1 := hg1' r q m
        simp only [Fin.sum_univ_two, ψ0, ψ1, Matrix.cons_val_zero, Matrix.cons_val_one, har, hgr,
          Pi.smul_apply, smul_eq_mul] at h0 h1
        have hVal : g (q, m) (a, r) = uY sr q *
            (if a = 0 then (ζa * vVec r m + ζg * wVec r m) / (2 * c)
             else (ζa * vVec r m - ζg * wVec r m) / (2 * s)) := by
          have ha2 : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
          rcases ha2 with rfl | rfl
          · simp only [ite_true]
            apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hc_ne)
            have hL : 2 * c * g (q, m) (0, r) = uY sr q * (ζa * vVec r m + ζg * wVec r m) := by
              linear_combination h0 + h1
            rw [hL]; field_simp [hc_ne]
          · simp only [show (1 : Qubit) ≠ 0 by decide, ite_false]
            apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hs_ne)
            have hL : 2 * s * g (q, m) (1, r) = uY sr q * (ζa * vVec r m - ζg * wVec r m) := by
              linear_combination h0 - h1
            rw [hL]; field_simp [hs_ne]
        rw [hVal]; congr 1
        by_cases hm0 : m = k0
        · subst hm0; simp [U]
        · by_cases hm1 : m = k1
          · subst hm1; simp [U, hm0]
          · have hv0 : vVec r m = 0 := by by_contra hne; rcases hSuppV m hne with rfl | rfl <;> [exact hm0 rfl; exact hm1 rfl]
            have hw0 : wVec r m = 0 := by by_contra hne; rcases hSuppW m hne with rfl | rfl <;> [exact hm0 rfl; exact hm1 rfl]
            simp [hm0, hm1, hv0, hw0]
      have hUhU : Uᴴ * U = 1 := by
        ext a1 a2
        have h1 := congrFun (congrFun hg1 (a1, r)) (a2, r)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] at h1 ⊢
        have hEq : ∑ q : Qubit, ∑ m : M, star (g (q, m) (a1, r)) * g (q, m) (a2, r) =
            vecIP (uY sr) (uY sr) * (star (U 0 a1) * U 0 a2 + star (U 1 a1) * U 1 a2) := by
          simp_rw [hgU]
          rw [vecIP, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_subset (Finset.subset_univ ({k0, k1} : Finset M)), Finset.sum_pair hk01]
          · simp only [ite_true, hk01.symm, ite_false, star_mul']; ring
          · intro m _ hm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            simp [hm.1, hm.2]
        rw [hEq, vecIP_uY sr sr, if_pos rfl, one_mul] at h1
        simpa [Fin.sum_univ_two] using h1
      exact ⟨U, hUhU, mul_eq_one_comm.mp hUhU, hgU⟩
    obtain ⟨Ui, hUi_l, hUi_r, hgiU⟩ := hMkU i si ζai ζgi haiEq hgiEq hColI
    obtain ⟨Uj, hUj_l, hUj_r, hgjU⟩ := hMkU j (1 - si) ζaj ζgj hajEq hgjEq hColJ
    have hRowSupp : ∀ k ∈ ({k0, k1} : Finset M), ∀ a q i', g (q, k) (a, i') ≠ 0 → i' = i ∨ i' = j := by
      intro k hk a q i' hne
      by_contra hnot; push_neg at hnot
      -- If `vVec i' k = 0`, then `i'` is either diag-`V` (so `wVec i' k = 0` too) or offdiag-`V` (so `wVec i' k = 0` too)!
      have hvi' : vVec i' k = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        by_contra hv; rcases hk with rfl | rfl
        · rcases hRow0 i' hv with rfl | rfl <;> [exact hnot.1 rfl; exact hnot.2 rfl]
        · rcases hRow1 i' hv with rfl | rfl <;> [exact hnot.1 rfl; exact hnot.2 rfl]
      have hwi' : wVec i' k = 0 := by
        by_cases hD : ∀ t : M, t ≠ i' → V i' t = 0 ∧ V t i' = 0
        · obtain ⟨_, _, _, hweq, _, _, _, _, _⟩ := hDiagV_W i' hD
          rw [hweq, Pi.smul_apply, smul_eq_mul, hvi', mul_zero]
        · push_neg at hD; obtain ⟨t, hti', hVt⟩ := hD
          have hOff : ∃ t' : M, t' ≠ i' ∧ (V i' t' ≠ 0 ∨ V t' i' ≠ 0) := by
            by_cases h1 : V i' t ≠ 0; exact ⟨t, hti', Or.inl h1⟩; exact ⟨t, hti', Or.inr (hVt (not_not.mp h1))⟩
          rcases hOffdiag_d_ne i' hOff with hd0 | hd1
          · have h := hD0s i' k; rw [hvi', mul_zero] at h
            exact (mul_eq_zero.mp h.symm).resolve_left (star_ne_zero.mpr hd0)
          · have h := hD1s i' k; rw [hvi', mul_zero] at h
            exact (mul_eq_zero.mp h.symm).resolve_left (star_ne_zero.mpr hd1)
      have h0 := hg0 i' q k; rw [hvi', mul_zero] at h0
      have h1 := hg1' i' q k; rw [hwi', mul_zero] at h1
      simp only [Fin.sum_univ_two, ψ0, ψ1, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have ha2 : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases ha2 with rfl | rfl
      · exact hne ((mul_eq_zero.mp (show (2 * c) * g (q, k) (0, i') = 0 by linear_combination h0 + h1)).resolve_left
          (mul_ne_zero two_ne_zero hc_ne))
      · exact hne ((mul_eq_zero.mp (show (2 * s) * g (q, k) (1, i') = 0 by linear_combination h0 - h1)).resolve_left
          (mul_ne_zero two_ne_zero hs_ne))
    exact Or.inr ⟨j, k0, k1, si, Ui, Uj, hji, hk01, hUi_l, hUi_r, hUj_l, hUj_r, hgiU, hgjU,
      hRowSupp k0 (by simp), hRowSupp k1 (by simp)⟩

/-- **Full Rank-2 Type-II One-Site Gate Classification (`r2_typeII_gate_classification`):**
Applying `r2_typeII_col_uY_or_mono` to BOTH `g` and `gᴴ` forces EVERY column `i` of a Type-II
diagonal-B1 one-site gate `g` to be EITHER `IsMonomialCol g i` OR `IsTypeIIPairCol g i` (exact
closed-form `Y`-basis swap with unit phases `z00 * star z01 + z10 * star z11 = 0`)! -/
theorem r2_typeII_gate_classification {M : Type*} [Fintype M] [DecidableEq M]
    (α t0 t1 : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 < t0) (ht1 : 0 < t1) (htSum : t0 + t1 = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg1 : gᴴ * g = 1) (hg2 : g * gᴴ = 1)
    (hMat :
      let c : ℂ := ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)
      let s : ℂ := ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)
      let ψ0 : Qubit → ℂ := ![c, s]
      let ψ1 : Qubit → ℂ := ![c, -s]
      (∀ i j : M, i ≠ j → partialTraceRight (g * (Matrix.vecMulVec ψ0 (star ψ0) ⊗ₖ matUnit i j) * gᴴ) = 0) ∧
      (∀ i j : M, i ≠ j → partialTraceRight (g * (Matrix.vecMulVec ψ1 (star ψ1) ⊗ₖ matUnit i j) * gᴴ) = 0))
    (hMatAdj :
      let c : ℂ := ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)
      let s : ℂ := ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)
      let ψ0 : Qubit → ℂ := ![c, s]
      let ψ1 : Qubit → ℂ := ![c, -s]
      (∀ k l : M, k ≠ l → partialTraceRight (gᴴ * (Matrix.vecMulVec ψ0 (star ψ0) ⊗ₖ matUnit k l) * g) = 0) ∧
      (∀ k l : M, k ≠ l → partialTraceRight (gᴴ * (Matrix.vecMulVec ψ1 (star ψ1) ⊗ₖ matUnit k l) * g) = 0))
    (hPop :
      let c : ℂ := ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)
      let s : ℂ := ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)
      let ψ0 : Qubit → ℂ := ![c, s]
      let ψ1 : Qubit → ℂ := ![c, -s]
      let redA := (t0 : ℂ) • Matrix.vecMulVec ψ0 (star ψ0) + (t1 : ℂ) • Matrix.vecMulVec ψ1 (star ψ1)
      ∀ i j k : M, i ≠ j → partialTraceLeftQ (g * (redA ⊗ₖ matUnit i j) * gᴴ) k k = 0)
    (hPopAdj :
      let c : ℂ := ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)
      let s : ℂ := ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)
      let ψ0 : Qubit → ℂ := ![c, s]
      let ψ1 : Qubit → ℂ := ![c, -s]
      let redA := (t0 : ℂ) • Matrix.vecMulVec ψ0 (star ψ0) + (t1 : ℂ) • Matrix.vecMulVec ψ1 (star ψ1)
      ∀ k l i : M, k ≠ l → partialTraceLeftQ (gᴴ * (redA ⊗ₖ matUnit k l) * g) i i = 0) :
    ∀ i : M, IsMonomialCol g i ∨ IsTypeIIPairCol g i := by
  intro i
  have hFg := r2_typeII_col_uY_or_mono α t0 t1 hα0 hα1 ht0 ht1 htSum g hg1 hg2 hMat hMatAdj hPop i
  rcases hFg with hMono | ⟨j, k0, k1, sA, Ui, Uj, hji, hk01, hUi_l, hUi_r, hUj_l, hUj_r,
      hgiU, hgjU, hRow0, hRow1⟩
  · exact Or.inl hMono
  have hFgAdj := r2_typeII_col_uY_or_mono α t0 t1 hα0 hα1 ht0 ht1 htSum gᴴ
    (by simpa [Matrix.conjTranspose_conjTranspose] using hg2)
    (by simpa [Matrix.conjTranspose_conjTranspose] using hg1)
    (by simpa [Matrix.conjTranspose_conjTranspose] using hMatAdj)
    (by simpa [Matrix.conjTranspose_conjTranspose] using hMat)
    (by simpa [Matrix.conjTranspose_conjTranspose] using hPopAdj) k0
  have huY0_ne : ∀ q : Qubit, uY q 0 ≠ 0 := fun q => by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    fin_cases q <;> simp [uY, hs2]
  have hRowNe : ∀ (U : CMatrix Qubit Qubit), U * Uᴴ = 1 → ∀ r : Qubit, ∃ a : Qubit, U r a ≠ 0 := by
    intro U hU r
    by_contra hAll; push_neg at hAll
    have h := congrFun (congrFun hU r) r
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two, hAll, zero_mul, add_zero] at h
    exact zero_ne_one h
  obtain ⟨ai0, hai0⟩ := hRowNe Ui hUi_r 0
  obtain ⟨ai1, hai1⟩ := hRowNe Ui hUi_r 1
  obtain ⟨aj0, haj0⟩ := hRowNe Uj hUj_r 0
  have hgi0_ne : g (0, k0) (ai0, i) ≠ 0 := by rw [hgiU, if_pos rfl]; exact mul_ne_zero (huY0_ne sA) hai0
  have hgi1_ne : g (0, k1) (ai1, i) ≠ 0 := by rw [hgiU, if_neg hk01.symm, if_pos rfl]; exact mul_ne_zero (huY0_ne sA) hai1
  have hgj0_ne : g (0, k0) (aj0, j) ≠ 0 := by rw [hgjU, if_pos rfl]; exact mul_ne_zero (huY0_ne (1 - sA)) haj0
  rcases hFgAdj with ⟨m', W, _, _, hW⟩ | ⟨k0', m0, m1, tA, Vk0, Vk0', hk0'0, hm01, hVk0_l, hVk0_r,
      hVk0'_l, hVk0'_r, hgk0V, hgk0'V, hAdjRow0, hAdjRow1⟩
  · -- Contradiction: column `k0` of `gᴴ` hits both `i` and `j` (`j ≠ i`)!
    have h1 : i = m' := by
      by_contra hne
      have h := hW 0 ai0 i; rw [if_neg hne, Matrix.conjTranspose_apply] at h
      exact hgi0_ne (star_eq_zero.mp h)
    have h2 : j = m' := by
      by_contra hne
      have h := hW 0 aj0 j; rw [if_neg hne, Matrix.conjTranspose_apply] at h
      exact hgj0_ne (star_eq_zero.mp h)
    exact False.elim (hji (h2.trans h1.symm))
  -- Match supports: `{m0, m1} = {i, j}` and `k0' = k1`!
  have hi_mem : i = m0 ∨ i = m1 := by
    by_contra hnot; push_neg at hnot
    have h := hgk0V 0 ai0 i; rw [if_neg hnot.1, if_neg hnot.2, mul_zero, Matrix.conjTranspose_apply] at h
    exact hgi0_ne (star_eq_zero.mp h)
  have hj_mem : j = m0 ∨ j = m1 := by
    by_contra hnot; push_neg at hnot
    have h := hgk0V 0 aj0 j; rw [if_neg hnot.1, if_neg hnot.2, mul_zero, Matrix.conjTranspose_apply] at h
    exact hgj0_ne (star_eq_zero.mp h)
  have hk1_eq : k0' = k1 := by
    have hk1_mem : k1 = k0 ∨ k1 = k0' := by
      rcases hi_mem with rfl | rfl
      · exact hAdjRow0 0 ai1 k1 (by rw [Matrix.conjTranspose_apply]; exact star_ne_zero.mpr hgi1_ne)
      · exact hAdjRow1 0 ai1 k1 (by rw [Matrix.conjTranspose_apply]; exact star_ne_zero.mpr hgi1_ne)
    exact (hk1_mem.resolve_left hk01.symm).symm
  subst hk1_eq
  -- Extract `z00, z10, z01, z11` from matching `g (0, k) (a, r) = star (gᴴ (a, r) (0, k))`!
  let vK0 : M → ℂ := fun r => if r = m0 then Vk0 0 0 else if r = m1 then Vk0 1 0 else 0
  let vK1 : M → ℂ := fun r => if r = m0 then Vk0' 0 0 else if r = m1 then Vk0' 1 0 else 0
  let z00 : ℂ := star (vK0 i) / uY sA 0
  let z10 : ℂ := star (vK1 i) / uY sA 0
  let z01 : ℂ := star (vK0 j) / uY (1 - sA) 0
  let z11 : ℂ := star (vK1 j) / uY (1 - sA) 0
  have hUi0 : ∀ a : Qubit, Ui 0 a = z00 * star (uY tA a) := fun a => by
    have h1 := hgiU a 0 k0; rw [if_pos rfl] at h1
    have h2 := congrArg star (hgk0V 0 a i)
    simp only [Matrix.conjTranspose_apply, star_star, star_mul'] at h2
    have hEq : uY sA 0 * Ui 0 a = star (vK0 i) * star (uY tA a) := by
      rw [← h1, h2]; dsimp only [vK0]; ring
    apply mul_left_cancel₀ (huY0_ne sA)
    rw [hEq]; dsimp only [z00]; field_simp [huY0_ne sA]
  have hUi1 : ∀ a : Qubit, Ui 1 a = z10 * star (uY (1 - tA) a) := fun a => by
    have h1 := hgiU a 0 k0'; rw [if_neg hk0'0, if_pos rfl] at h1
    have h2 := congrArg star (hgk0'V 0 a i)
    simp only [Matrix.conjTranspose_apply, star_star, star_mul'] at h2
    have hEq : uY sA 0 * Ui 1 a = star (vK1 i) * star (uY (1 - tA) a) := by
      rw [← h1, h2]; dsimp only [vK1]; ring
    apply mul_left_cancel₀ (huY0_ne sA)
    rw [hEq]; dsimp only [z10]; field_simp [huY0_ne sA]
  have hUj0 : ∀ a : Qubit, Uj 0 a = z01 * star (uY tA a) := fun a => by
    have h1 := hgjU a 0 k0; rw [if_pos rfl] at h1
    have h2 := congrArg star (hgk0V 0 a j)
    simp only [Matrix.conjTranspose_apply, star_star, star_mul'] at h2
    have hEq : uY (1 - sA) 0 * Uj 0 a = star (vK0 j) * star (uY tA a) := by
      rw [← h1, h2]; dsimp only [vK0]; ring
    apply mul_left_cancel₀ (huY0_ne (1 - sA))
    rw [hEq]; dsimp only [z01]; field_simp [huY0_ne (1 - sA)]
  have hUj1 : ∀ a : Qubit, Uj 1 a = z11 * star (uY (1 - tA) a) := fun a => by
    have h1 := hgjU a 0 k0'; rw [if_neg hk0'0, if_pos rfl] at h1
    have h2 := congrArg star (hgk0'V 0 a j)
    simp only [Matrix.conjTranspose_apply, star_star, star_mul'] at h2
    have hEq : uY (1 - sA) 0 * Uj 1 a = star (vK1 j) * star (uY (1 - tA) a) := by
      rw [← h1, h2]; dsimp only [vK1]; ring
    apply mul_left_cancel₀ (huY0_ne (1 - sA))
    rw [hEq]; dsimp only [z11]; field_simp [huY0_ne (1 - sA)]
  have hNormZ : ∀ (U : CMatrix Qubit Qubit) (r q : Qubit) (z : ℂ),
      U * Uᴴ = 1 → (∀ a, U r a = z * star (uY q a)) → ‖z‖ = 1 := by
    intro U r q z hU hEq
    have h := congrFun (congrFun hU r) r
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, hEq, star_mul', star_star] at h
    have hSum : ∑ a : Qubit, z * star (uY q a) * (star z * uY q a) = (z * star z) * vecIP (uY q) (uY q) := by
      rw [vecIP, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hSum, vecIP_uY q q, if_pos rfl, mul_one] at h
    have hre := congrArg Complex.re h
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] at hre
    nlinarith [norm_nonneg z]
  have hz00 : ‖z00‖ = 1 := hNormZ Ui 0 tA z00 hUi_r hUi0
  have hz10 : ‖z10‖ = 1 := hNormZ Ui 1 (1 - tA) z10 hUi_r hUi1
  have hz01 : ‖z01‖ = 1 := hNormZ Uj 0 tA z01 hUj_r hUj0
  have hz11 : ‖z11‖ = 1 := hNormZ Uj 1 (1 - tA) z11 hUj_r hUj1
  have hgiZ : ∀ a c m, g (c, m) (a, i) =
      uY sA c * (if m = k0 then z00 * star (uY tA a)
                 else if m = k0' then z10 * star (uY (1 - tA) a) else 0) := by
    intro a c m; rw [hgiU a c m, hUi0 a, hUi1 a]
  have hgjZ : ∀ a c m, g (c, m) (a, j) =
      uY (1 - sA) c * (if m = k0 then z01 * star (uY tA a)
                       else if m = k0' then z11 * star (uY (1 - tA) a) else 0) := by
    intro a c m; rw [hgjU a c m, hUj0 a, hUj1 a]
  -- Extract `z00 * star z01 + z10 * star z11 = 0` from `hMat.1 i j hji.symm` at `(0, 0)`!
  have hOrthZ : z00 * star z01 + z10 * star z11 = 0 := by
    let c : ℂ := ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)
    let s : ℂ := ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)
    let ψ0 : Qubit → ℂ := ![c, s]
    have h0 := congrFun (congrFun (hMat.1 i j hji.symm) 0) 0
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, matUnit, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.zero_apply] at h0
    have hCollapse : ∑ m : M, ∑ x : Qubit × M,
        (∑ y : Qubit × M, g (0, m) y * (ψ0 y.1 * star (ψ0 x.1) * if y.2 = i ∧ x.2 = j then 1 else 0)) *
        star (g (0, m) x) =
        uY sA 0 * star (uY (1 - sA) 0) *
          (z00 * star z01 * (vecIP (uY tA) ψ0 * star (vecIP (uY tA) ψ0)) +
           z10 * star z11 * (vecIP (uY (1 - tA)) ψ0 * star (vecIP (uY (1 - tA)) ψ0))) := by
      have hInner : ∀ m : M, ∑ x : Qubit × M,
          (∑ y : Qubit × M, g (0, m) y * (ψ0 y.1 * star (ψ0 x.1) * if y.2 = i ∧ x.2 = j then 1 else 0)) *
          star (g (0, m) x) =
          (∑ a1 : Qubit, g (0, m) (a1, i) * ψ0 a1) * star (∑ a2 : Qubit, g (0, m) (a2, j) * ψ0 a2) := by
        intro m
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j]
        · rw [star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
          · rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a1 _ => by simp only [ite_true, and_self, mul_one, star_mul']; ring
          · intro mx _ hmx; apply Finset.sum_eq_zero; intro a1 _; simp [hmx]
          · intro h; exact (h (Finset.mem_univ i)).elim
        · intro mx _ hmx; apply Finset.sum_eq_zero; intro a2 _
          have hZ : ∑ y : Qubit × M, g (0, m) y * (ψ0 y.1 * star (ψ0 a2) * if y.2 = i ∧ mx = j then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun y _ => by simp [hmx]
          rw [hZ, zero_mul]
        · intro h; exact (h (Finset.mem_univ j)).elim
      simp_rw [hInner]
      rw [← Finset.sum_subset (Finset.subset_univ ({k0, k0'} : Finset M)), Finset.sum_pair hk0'0.symm]
      · simp only [hgiZ, hgjZ, ite_true, hk0'0, ite_false, vecIP]
        have hFac : ∀ (u w : Qubit → ℂ) (q : Qubit) (z : ℂ),
            ∑ a : Qubit, uY q 0 * (z * star (u a)) * w a = uY q 0 * z * ∑ a : Qubit, star (u a) * w a := by
          intro u w q z; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hFac, hFac, hFac, hFac, star_mul', star_mul', star_mul', star_mul']; ring
      · intro m _ hm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [hgiZ, hgjZ, hm.1, hm.2]
    rw [hCollapse] at h0
    -- Compute `vecIP (uY q) ψ0 * star (vecIP (uY q) ψ0) = 1 / 2` for BOTH `q = 0, 1`!
    have hHalf : ∀ q : Qubit, vecIP (uY q) ψ0 * star (vecIP (uY q) ψ0) = (1 / 2 : ℂ) := by
      intro q
      have hsc : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
      have hss : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
      have hc2s2 : c * c + s * s = 1 := by
        have hc2 : c * c = (((1 + α) / 2 : ℝ) : ℂ) := by
          simp only [c, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 + α) / 2)]
        have hs2 : s * s = (((1 - α) / 2 : ℝ) : ℂ) := by
          simp only [s, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 - α) / 2)]
        rw [hc2, hs2]; push_cast; ring
      have h2 : (((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
        rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; ring
      have hQ2 : q = 0 ∨ q = 1 := by fin_cases q <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hQ2 with rfl | rfl
      · simp only [vecIP, Fin.sum_univ_two, uY, ψ0, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
          Complex.star_def, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, hsc, hss]
        trans ((((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) *
            (c * c - Complex.I * Complex.I * (s * s))
        · ring
        · rw [h2, Complex.I_mul_I]; linear_combination (1 / 2 : ℂ) * hc2s2
      · simp only [vecIP, Fin.sum_univ_two, uY, ψ0, Matrix.cons_val_zero, Matrix.cons_val_one,
          show (1 : Qubit) ≠ 0 by decide, ite_false, Complex.star_def, map_add, map_mul, map_neg,
          Complex.conj_ofReal, Complex.conj_I, hsc, hss]
        trans ((((1 / Real.sqrt 2 : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) : ℂ))) *
            (c * c - Complex.I * Complex.I * (s * s))
        · ring
        · rw [h2, Complex.I_mul_I]; linear_combination (1 / 2 : ℂ) * hc2s2
    rw [hHalf tA, hHalf (1 - tA)] at h0
    have hPre : uY sA 0 * star (uY (1 - sA) 0) * (1 / 2 : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (huY0_ne sA) (star_ne_zero.mpr (huY0_ne (1 - sA)))) (by norm_num)
    exact (mul_eq_zero.mp (show uY sA 0 * star (uY (1 - sA) 0) * (1 / 2 : ℂ) *
      (z00 * star z01 + z10 * star z11) = 0 by linear_combination h0)).resolve_left hPre
  exact Or.inr ⟨j, k0, k0', sA, tA, z00, z10, z01, z11, hji, hk0'0.symm, hz00, hz10, hz01, hz11,
    hOrthZ, hgiZ, hgjZ, hRow0, hRow1⟩

/-- **Type-II One-Site Gate Membership Classification (`r2_typeII_gate_of_mem_G`):**
In any Rank-2 Type-II diagonal-B1 `QuantumContext B`, every one-site `A`-gate `g` with
`localLiftA g ∈ ctx.G` satisfies `IsMonomialCol g i ∨ IsTypeIIPairCol g i` for every `i : Qubit × B`. -/
theorem r2_typeII_gate_of_mem_G {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hSliceA : sliceSubspaceA ctx.ω.matrix =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)]))})
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    ∀ i : Qubit × B, IsMonomialCol g i ∨ IsTypeIIPairCol g i := by
  have hUnit := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have hAdjMem : localLiftA gᴴ ∈ ctx.G := by
    rw [HeadlineShadowGQuantumB1.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hB1g := oneSiteA_b1_of_slice ctx hB1 g hg
  have hB1gAdj := oneSiteA_b1_of_slice ctx hB1 gᴴ hAdjMem
  obtain ⟨t0, t1, ht0, ht1, htSum, hRedEq⟩ := r2_typeII_reducedA_pos_decomp ctx.ω α hα0 hα1 hSliceA
  have hMem0 : Matrix.vecMulVec (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])
      (star (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])) ∈
      sliceSubspaceA ctx.ω.matrix := by
    rw [hSliceA]; exact Submodule.subset_span (Set.mem_insert _ _)
  have hMem1 : Matrix.vecMulVec (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])
      (star (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])) ∈
      sliceSubspaceA ctx.ω.matrix := by
    rw [hSliceA]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact r2_typeII_gate_classification α t0 t1 hα0 hα1 ht0 ht1 htSum g hUnit.2 hUnit.1
    ⟨fun i j hij => hB1g.1 _ hMem0 i j hij, fun i j hij => hB1g.1 _ hMem1 i j hij⟩
    ⟨fun k l hkl => by simpa [Matrix.conjTranspose_conjTranspose] using hB1gAdj.1 _ hMem0 k l hkl,
     fun k l hkl => by simpa [Matrix.conjTranspose_conjTranspose] using hB1gAdj.1 _ hMem1 k l hkl⟩
    (fun i j k hij => by rw [← hRedEq]; exact hB1g.2 i j k hij)
    (fun k l i hkl => by
      rw [← hRedEq]
      simpa [Matrix.conjTranspose_conjTranspose] using hB1gAdj.2 k l i hkl)

end Rank2TypeII

/-! ## Section 4B: Rank-1 Product Factorization, Local Diagonalization, and Biased `hTO` Rigidity -/

section Rank1MixedPrep

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Rank-1 Product Factorization (`r1_omega_eq_kronecker`):**
If `ω : Density Path` has `finrank ℂ (sliceSubspaceA ω.matrix) = 1`, then
`ω.matrix = reducedA ω.matrix ⊗ₖ reducedB ω.matrix`. -/
theorem r1_omega_eq_kronecker (ω : Density Path)
    (hr1 : Module.finrank ℂ (sliceSubspaceA ω.matrix) = 1) :
    ω.matrix = reducedA ω.matrix ⊗ₖ reducedB ω.matrix := by
  have hRedA_mem : reducedA ω.matrix ∈ sliceSubspaceA ω.matrix := by
    refine ⟨1, ?_⟩
    ext a1 a2
    simp only [sliceALinear, LinearMap.coe_mk, AddHom.coe_mk, sliceA, reducedA, Matrix.one_apply]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_eq_single b1]
    · simp
    · intro b2 _ hb2; simp [hb2]
    · intro h; exact (h (Finset.mem_univ b1)).elim
  have hRedA_ne : reducedA ω.matrix ≠ 0 := by
    intro h0
    have htr := trace_reducedA ω
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  have hSpan_eq : Submodule.span ℂ ({reducedA ω.matrix} : Set (CMatrix Qubit Qubit)) =
      sliceSubspaceA ω.matrix := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]; intro Y hY; rcases Set.mem_singleton_iff.mp hY with rfl; exact hRedA_mem
    · rw [finrank_span_singleton hRedA_ne, hr1]
  have hEvery : ∀ O : CMatrix Qubit Qubit,
      sliceA ω.matrix O = Matrix.trace (O * reducedB ω.matrix) • reducedA ω.matrix := by
    intro O
    have hMem : sliceA ω.matrix O ∈ Submodule.span ℂ ({reducedA ω.matrix} : Set (CMatrix Qubit Qubit)) := by
      rw [hSpan_eq]; exact ⟨O, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hMem
    have hTrL : Matrix.trace (sliceA ω.matrix O) = Matrix.trace (O * reducedB ω.matrix) := by
      simp only [Matrix.trace, Matrix.diag_apply, sliceA, Matrix.mul_apply, reducedB]
      trans (∑ b1 : Qubit, ∑ b2 : Qubit, ∑ a : Qubit, O b2 b1 * ω.matrix (a, b1) (a, b2))
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b1 _ => by
          rw [Finset.mul_sum]
    have hTrR : Matrix.trace (c • reducedA ω.matrix) = c := by
      rw [Matrix.trace_smul, trace_reducedA ω, smul_eq_mul, mul_one]
    have hc_eq : c = Matrix.trace (O * reducedB ω.matrix) := by
      rw [← hTrR, hc, hTrL]
    rw [← hc, hc_eq]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have h1 := congrFun (congrFun (hEvery (matUnit b2 b1)) a1) a2
  have hL : sliceA ω.matrix (matUnit b2 b1) a1 a2 = ω.matrix (a1, b1) (a2, b2) := by
    simp only [sliceA, matUnit]
    rw [Finset.sum_eq_single b1]
    · rw [Finset.sum_eq_single b2]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ b2)).elim
    · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [hx]
    · intro h; exact (h (Finset.mem_univ b1)).elim
  have hTr : Matrix.trace (matUnit b2 b1 * reducedB ω.matrix) = reducedB ω.matrix b1 b2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit]
    rw [Finset.sum_eq_single b2]
    · rw [Finset.sum_eq_single b1]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ b1)).elim
    · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [hx]
    · intro h; exact (h (Finset.mem_univ b2)).elim
  rw [hL, hTr, Matrix.smul_apply, smul_eq_mul, mul_comm] at h1
  simpa [Matrix.kroneckerMap_apply] using h1

/-- `reducedA ω.matrix` is positive semidefinite for any `ω : Density Path`. -/
theorem reducedA_posSemidef (ω : Density Path) : (reducedA ω.matrix).PosSemidef := by
  have hEq : reducedA ω.matrix =
      ω.matrix.submatrix (fun a => (a, (0 : Qubit))) (fun a => (a, (0 : Qubit))) +
      ω.matrix.submatrix (fun a => (a, (1 : Qubit))) (fun a => (a, (1 : Qubit))) := by
    ext a1 a2; simp [reducedA, Fin.sum_univ_two, Matrix.submatrix_apply]
  rw [hEq]
  exact (ω.positive.submatrix _).add (ω.positive.submatrix _)

/-- `reducedB ω.matrix` is positive semidefinite for any `ω : Density Path`. -/
theorem reducedB_posSemidef (ω : Density Path) : (reducedB ω.matrix).PosSemidef := by
  have hEq : reducedB ω.matrix =
      ω.matrix.submatrix (fun b => ((0 : Qubit), b)) (fun b => ((0 : Qubit), b)) +
      ω.matrix.submatrix (fun b => ((1 : Qubit), b)) (fun b => ((1 : Qubit), b)) := by
    ext b1 b2; simp [reducedB, Fin.sum_univ_two, Matrix.submatrix_apply]
  rw [hEq]
  exact (ω.positive.submatrix _).add (ω.positive.submatrix _)

/-- Trace of `reducedB ω.matrix` is `1`. -/
theorem trace_reducedB (ω : Density Path) : Matrix.trace (reducedB ω.matrix) = 1 := by
  have h := ω.trace_one
  simp only [Matrix.trace, Matrix.diag_apply, reducedB] at h ⊢
  rw [Fintype.sum_prod_type, Finset.sum_comm] at h
  exact h

/-- Spectral diagonalization of a `2 × 2` PSD trace-1 matrix `ρ` to `diag(p, 1 - p)` with `0 ≤ p ≤ 1`. -/
theorem diag_qubit_density (ρ : CMatrix Qubit Qubit) (hPSD : ρ.PosSemidef)
    (hTr : Matrix.trace ρ = 1) :
    ∃ (U : CMatrix Qubit Qubit) (p : ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ 0 ≤ p ∧ p ≤ 1 ∧
      U * ρ * Uᴴ = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] := by
  have hH : ρ.IsHermitian := hPSD.isHermitian
  let V : CMatrix Qubit Qubit := (hH.eigenvectorUnitary : CMatrix Qubit Qubit)
  have hV_l : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hV_r : V * Vᴴ = 1 := mul_eq_one_comm.mp hV_l
  let d : Qubit → ℝ := hH.eigenvalues
  have hSpec : ρ = V * Matrix.diagonal (fun i => (d i : ℂ)) * Vᴴ := by
    simpa only [V, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hDiag : Vᴴ * ρ * V = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [hSpec]
    calc Vᴴ * (V * Matrix.diagonal (fun i => (d i : ℂ)) * Vᴴ) * V
        = (Vᴴ * V) * Matrix.diagonal (fun i => (d i : ℂ)) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (d i : ℂ)) := by rw [hV_l, Matrix.one_mul, Matrix.mul_one]
  have hd_nn : ∀ i : Qubit, 0 ≤ d i := hPSD.eigenvalues_nonneg
  have hd_sum : d 0 + d 1 = 1 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [hTr, Fin.sum_univ_two] at ht
    have hre := congrArg Complex.re ht
    simpa [d] using hre.symm
  refine ⟨Vᴴ, d 0, by rw [Matrix.conjTranspose_conjTranspose]; exact hV_r,
    by rw [Matrix.conjTranspose_conjTranspose]; exact hV_l, hd_nn 0, by linarith [hd_nn 1], ?_⟩
  rw [Matrix.conjTranspose_conjTranspose, hDiag]
  ext a b
  have hd1 : d 1 = 1 - d 0 := by linarith
  fin_cases a <;> fin_cases b <;> simp [hd1]

/-- **Unitary `2 × 2` Eigenbasis Lemma:** Any `2 × 2` unitary matrix `W` has an orthonormal
eigenbasis `{u 0, u 1}` with `W.mulVec (u i) = μ i • u i`. -/
theorem unitary_2x2_eigenbasis (W : CMatrix Qubit Qubit)
    (hW1 : Wᴴ * W = 1) :
    ∃ (u : Qubit → Qubit → ℂ) (μ : Qubit → ℂ),
      (∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) = 1) ∧
      (∀ i : Qubit, W.mulVec (u i) = μ i • u i) := by
  have hExEig : ∃ (μ0 : ℂ) (v0 : Qubit → ℂ), v0 ≠ 0 ∧ W.mulVec v0 = μ0 • v0 := by
    let p : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (W 0 0 + W 1 1) * Polynomial.X +
      Polynomial.C (W 0 0 * W 1 1 - W 0 1 * W 1 0)
    have hDeg : p.degree ≠ 0 := by
      have h2 : (Polynomial.C (W 0 0 + W 1 1) * Polynomial.X -
          Polynomial.C (W 0 0 * W 1 1 - W 0 1 * W 1 0)).degree < (Polynomial.X ^ 2 : Polynomial ℂ).degree := by
        rw [Polynomial.degree_X_pow]
        calc (Polynomial.C (W 0 0 + W 1 1) * Polynomial.X -
              Polynomial.C (W 0 0 * W 1 1 - W 0 1 * W 1 0)).degree
            ≤ max (Polynomial.C (W 0 0 + W 1 1) * Polynomial.X).degree
                (Polynomial.C (W 0 0 * W 1 1 - W 0 1 * W 1 0)).degree := Polynomial.degree_sub_le _ _
          _ < 2 := max_lt
              (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide))
              (lt_of_le_of_lt Polynomial.degree_C_le (by decide))
      have hpEq : p = Polynomial.X ^ 2 - (Polynomial.C (W 0 0 + W 1 1) * Polynomial.X -
          Polynomial.C (W 0 0 * W 1 1 - W 0 1 * W 1 0)) := by ring
      rw [hpEq, Polynomial.degree_sub_eq_left_of_degree_lt h2, Polynomial.degree_X_pow]
      decide
    obtain ⟨μ0, hRoot⟩ := IsAlgClosed.exists_root p hDeg
    have hDet0 : (W 0 0 - μ0) * (W 1 1 - μ0) - W 0 1 * W 1 0 = 0 := by
      have hev : Polynomial.eval μ0 p = 0 := hRoot
      simp only [p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hev
      linear_combination hev
    by_cases h01 : W 0 1 ≠ 0
    · refine ⟨μ0, ![W 0 1, μ0 - W 0 0], fun h => h01 (by simpa using congrFun h 0), ?_⟩
      ext r; match r with
      | 0 => simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      | 1 => simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination -hDet0
    · push_neg at h01
      by_cases h10 : W 1 0 ≠ 0
      · refine ⟨μ0, ![μ0 - W 1 1, W 1 0], fun h => h10 (by simpa using congrFun h 1), ?_⟩
        rw [h01] at hDet0
        ext r; match r with
        | 0 => simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, h01]; linear_combination -hDet0
        | 1 => simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · push_neg at h10
        refine ⟨W 0 0, ![(1 : ℂ), (0 : ℂ)], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0), ?_⟩
        ext r; match r with
        | 0 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
        | 1 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]
  obtain ⟨μ0, v0, hv0_ne, hv0_eig⟩ := hExEig
  let nsq : ℝ := Complex.normSq (v0 0) + Complex.normSq (v0 1)
  have hnsq_pos : 0 < nsq := by
    by_contra hle; push_neg at hle
    have h0 : Complex.normSq (v0 0) = 0 := by linarith [Complex.normSq_nonneg (v0 0), Complex.normSq_nonneg (v0 1)]
    have h1 : Complex.normSq (v0 1) = 0 := by linarith [Complex.normSq_nonneg (v0 0), Complex.normSq_nonneg (v0 1)]
    exact hv0_ne (funext fun r => by match r with | 0 => exact Complex.normSq_eq_zero.mp h0 | 1 => exact Complex.normSq_eq_zero.mp h1)
  let s : ℝ := Real.sqrt nsq
  let u0 : Qubit → ℂ := fun r => (s : ℂ)⁻¹ * v0 r
  let u1 : Qubit → ℂ := ![-star (u0 1), star (u0 0)]
  have hu0_norm : star (u0 0) * u0 0 + star (u0 1) * u0 1 = 1 := by
    have hTerm : ∀ r : Qubit, star (u0 r) * u0 r = ((Complex.normSq (v0 r) / nsq : ℝ) : ℂ) := fun r => by
      dsimp only [u0]
      rw [star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have h1 : (s : ℂ)⁻¹ * (starRingEnd ℂ) (v0 r) * ((s : ℂ)⁻¹ * v0 r) =
          (((s ^ 2 : ℝ) : ℂ)⁻¹) * (v0 r * (starRingEnd ℂ) (v0 r)) := by push_cast; ring
      rw [h1, Real.sq_sqrt hnsq_pos.le, Complex.mul_conj]
      push_cast; ring
    rw [hTerm 0, hTerm 1]
    have : Complex.normSq (v0 0) / nsq + Complex.normSq (v0 1) / nsq = 1 := by
      rw [← add_div, div_self hnsq_pos.ne']
    exact_mod_cast this
  have hu0_eig : W.mulVec u0 = μ0 • u0 := by
    have hEq : u0 = (s : ℂ)⁻¹ • v0 := rfl
    rw [hEq, Matrix.mulVec_smul, hv0_eig, smul_comm]
  have hOrth : star u0 ⬝ᵥ (W.mulVec u1) = 0 := by
    have hAdj : star (W.mulVec u0) ⬝ᵥ (W.mulVec u1) = star u0 ⬝ᵥ u1 := by
      calc star (W.mulVec u0) ⬝ᵥ (W.mulVec u1)
          = (star u0 ᵥ* Wᴴ) ⬝ᵥ (W *ᵥ u1) := by
            congr 1; ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
        _ = star u0 ⬝ᵥ ((Wᴴ * W) *ᵥ u1) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
        _ = star u0 ⬝ᵥ u1 := by rw [hW1, Matrix.one_mulVec]
    have hu01 : star u0 ⬝ᵥ u1 = 0 := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, u1, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hu01, hu0_eig] at hAdj
    have hL : star (μ0 • u0) ⬝ᵥ (W.mulVec u1) = star μ0 * (star u0 ⬝ᵥ (W.mulVec u1)) := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']; ring
    rw [hL] at hAdj
    have hμ0_ne : μ0 ≠ 0 := by
      intro h0
      have hNormW : star (W.mulVec u0) ⬝ᵥ (W.mulVec u0) = star u0 ⬝ᵥ u0 := by
        calc star (W.mulVec u0) ⬝ᵥ (W.mulVec u0)
            = (star u0 ᵥ* Wᴴ) ⬝ᵥ (W *ᵥ u0) := by
              congr 1; ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
          _ = star u0 ⬝ᵥ ((Wᴴ * W) *ᵥ u0) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
          _ = star u0 ⬝ᵥ u0 := by rw [hW1, Matrix.one_mulVec]
      rw [hu0_eig, h0, zero_smul, star_zero, zero_dotProduct] at hNormW
      have hu0_1 : star u0 ⬝ᵥ u0 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hu0_norm
      rw [hu0_1] at hNormW
      exact zero_ne_one hNormW
    exact (mul_eq_zero.mp hAdj).resolve_left (star_ne_zero.mpr hμ0_ne)
  have hRes : (Matrix.vecMulVec u0 (star u0) + Matrix.vecMulVec u1 (star u1)) = 1 := by
    ext r c; match r, c with
    | 0, 0 =>
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, u1, Matrix.cons_val_zero,
        Matrix.one_apply, ite_true, star_neg, star_star]
      linear_combination hu0_norm
    | 0, 1 =>
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, u1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, show (0 : Qubit) ≠ 1 by decide, ite_false, star_star]
      ring
    | 1, 0 =>
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, u1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, show (1 : Qubit) ≠ 0 by decide, ite_false, star_neg, star_star]
      ring
    | 1, 1 =>
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, u1, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.one_apply, ite_true, star_star]
      linear_combination hu0_norm
  let μ1 : ℂ := star u1 ⬝ᵥ (W.mulVec u1)
  have hu1_eig : W.mulVec u1 = μ1 • u1 := by
    let w := W.mulVec u1
    have hw_eq : w = (star u0 ⬝ᵥ w) • u0 + (star u1 ⬝ᵥ w) • u1 := by
      have h1 : w = (1 : CMatrix Qubit Qubit).mulVec w := (Matrix.one_mulVec w).symm
      rw [← hRes] at h1
      ext r
      have hr := congrFun h1 r
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.vecMulVec_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Pi.star_apply] at hr ⊢
      linear_combination hr
    rw [hOrth, zero_smul, zero_add] at hw_eq
    exact hw_eq
  refine ⟨![u0, u1], ![μ0, μ1], ?_, ?_⟩
  · rw [Fin.sum_univ_two]; exact hRes
  · intro i; match i with
    | 0 => simpa using hu0_eig
    | 1 => simpa using hu1_eig

/-- **Rank-1 Biased Marginal Theorem (`r1_not_half_of_hTO`):**
In ANY `QuantumContext B` with `ω = diag(pA, 1 - pA) ⊗ₖ ωB` (`ωB` PSD), `ctx.hTO_not_same_ray_A`
forbids `pA = 1 / 2` (maximally mixed `A`-marginal)! -/
theorem r1_not_half_of_hTO (ctx : QuantumContext B)
    (pA : ℝ) (ωB : CMatrix Qubit Qubit) (hωB : ωB.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.diagonal ![(pA : ℂ), ((1 - pA : ℝ) : ℂ)] ⊗ₖ ωB) :
    pA ≠ 1 / 2 := by
  intro hp
  have hHalf : Matrix.diagonal ![(pA : ℂ), ((1 - pA : ℝ) : ℂ)] = ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix Qubit Qubit) := by
    ext a b; match a, b with
    | 0, 0 => simp [hp]
    | 0, 1 => simp
    | 1, 0 => simp
    | 1, 1 => simp [hp]; norm_num
  let W : CMatrix Qubit Qubit := (ctx.LA 1)ᴴ * ctx.LA 0
  have hW1 : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (ctx.LA 1), (ctx.hLA_unit 1).2, Matrix.one_mul, (ctx.hLA_unit 0).1]
  obtain ⟨u, μ, hSumU, hEig⟩ := unitary_2x2_eigenbasis W hW1
  apply ctx.hTO_not_same_ray_A u (fun _ => ((1 / 2 : ℝ) : ℂ) • ωB)
  · intro _
    have hnn : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by rw [Complex.nonneg_iff]; exact ⟨by norm_num, by simp⟩
    exact hωB.smul hnn
  · rw [hω, hHalf, ← hSumU]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.add_apply]
    ring
  · intro i
    refine ⟨μ i, ?_⟩
    have h1 := congrArg (ctx.LA 1).mulVec (hEig i)
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.one_mul,
      Matrix.mulVec_smul] at h1
    exact h1

/-- **Rank-1 Biased Non-Commutation Theorem (`r1_exists_noncomm_LA`):**
When `ω = diag(pA, 1 - pA) ⊗ₖ ωB` with `0 < pA < 1` and `ωB` PSD:
(1) `LA c` is non-scalar for BOTH `c : Qubit`;
(2) AT LEAST ONE `c : Qubit` has `LA c` NOT commuting with `diag(pA, 1 - pA)`! -/
theorem r1_exists_noncomm_LA (ctx : QuantumContext B)
    (pA : ℝ) (hp0 : 0 < pA) (hp1 : pA < 1)
    (ωB : CMatrix Qubit Qubit) (hωB : ωB.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.diagonal ![(pA : ℂ), ((1 - pA : ℝ) : ℂ)] ⊗ₖ ωB) :
    (∀ (c : Qubit) (μ : ℂ), ctx.LA c ≠ μ • (1 : CMatrix Qubit Qubit)) ∧
    (∃ c : Qubit, ctx.LA c 0 1 ≠ 0 ∨ ctx.LA c 1 0 ≠ 0) := by
  constructor
  · intro c μ hEq
    obtain ⟨UA, hUA1, hUA2, hSim⟩ := ctx.hLA_sim
    have hBoth : ctx.LA 0 = μ • (1 : CMatrix Qubit Qubit) ∧ ctx.LA 1 = μ • (1 : CMatrix Qubit Qubit) := by
      match c with
      | 0 =>
        refine ⟨hEq, ?_⟩
        rw [hSim, hEq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUA2]
      | 1 =>
        refine ⟨?_, hEq⟩
        have h0 : ctx.LA 0 = UAᴴ * ctx.LA 1 * UA := by
          rw [hSim]
          calc ctx.LA 0 = (UAᴴ * UA) * ctx.LA 0 * (UAᴴ * UA) := by rw [hUA1, Matrix.one_mul, Matrix.mul_one]
            _ = UAᴴ * (UA * ctx.LA 0 * UAᴴ) * UA := by simp only [Matrix.mul_assoc]
        rw [h0, hEq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUA1]
    exact ctx.hTO_not_prop.1 1 (by rw [hBoth.1, hBoth.2, one_smul])
  · by_contra hAllDiag; push_neg at hAllDiag
    let eB : Qubit → Qubit → ℂ := fun i r => if r = i then 1 else 0
    apply ctx.hTO_not_same_ray_A eB
      (fun i => (if i = 0 then (pA : ℂ) else ((1 - pA : ℝ) : ℂ)) • ωB)
    · intro i; match i with
      | 0 =>
        have hnn : (0 : ℂ) ≤ (pA : ℂ) := by rw [Complex.nonneg_iff]; exact ⟨hp0.le, by simp⟩
        simpa using hωB.smul hnn
      | 1 =>
        have hnn : (0 : ℂ) ≤ ((1 - pA : ℝ) : ℂ) := by
          rw [Complex.nonneg_iff]; exact ⟨by simp; linarith, by simp⟩
        simpa using hωB.smul hnn
    · rw [hω]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      match a1, a2 with
      | 0, 0 => simp [eB, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
      | 0, 1 => simp [eB, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
      | 1, 0 => simp [eB, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
      | 1, 1 => simp [eB, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    · intro i
      have hMul : ∀ c : Qubit, (ctx.LA c).mulVec (eB i) = (ctx.LA c i i) • eB i := by
        intro c; ext r
        simp only [Matrix.mulVec, dotProduct, eB, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
        match i, r with
        | 0, 0 => simp
        | 0, 1 => simp [(hAllDiag c).2]
        | 1, 0 => simp [(hAllDiag c).1]
        | 1, 1 => simp
      have hNz : ctx.LA 1 i i ≠ 0 := by
        intro hz
        have h1 := congrFun (congrFun (ctx.hLA_unit 1).1 i) i
        rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
        match i with
        | 0 => simp [Matrix.conjTranspose_apply, hz, (hAllDiag 1).2] at h1
        | 1 => simp [Matrix.conjTranspose_apply, hz, (hAllDiag 1).1] at h1
      refine ⟨ctx.LA 0 i i * (ctx.LA 1 i i)⁻¹, ?_⟩
      rw [hMul 0, hMul 1, smul_smul, mul_assoc, inv_mul_cancel₀ hNz, mul_one]

end Rank1MixedPrep


/-! ### Section 3C: Universal `r = 2` PPT Primitives (`Control 9` & `Control 8` Exact Identities) -/

section Rank2PPTPrimitives

/-- Local unitary conjugation preserves PPT (`(partialTranspose ρ).PosSemidef`). -/
theorem posSemidef_partialTranspose_conjLocal (ρ : CMatrix Path Path)
    (UA UB : CMatrix Qubit Qubit)
    (hPT : (Classification.partialTranspose ρ).PosSemidef) :
    (Classification.partialTranspose ((UA ⊗ₖ UB) * ρ * (UA ⊗ₖ UB)ᴴ)).PosSemidef := by
  let V : CMatrix Path Path := UA ⊗ₖ UB.map star
  have hEq : Classification.partialTranspose ((UA ⊗ₖ UB) * ρ * (UA ⊗ₖ UB)ᴴ) =
      V * Classification.partialTranspose ρ * Vᴴ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Classification.partialTranspose, V, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.map_apply, star_mul', star_star,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  rw [hEq]
  exact hPT.mul_mul_conjTranspose_same V

/-- `D` is diagonal in the orthonormal basis `V` (i.e. `Vᴴ * D * V` has zero off-diagonal entries). -/
def IsDiagInBasis (V D : CMatrix Qubit Qubit) : Prop :=
  (Vᴴ * D * V) 0 1 = 0 ∧ (Vᴴ * D * V) 1 0 = 0

/-- `U` is `Y`-basis monomial: sends `|uY 0⟩, |uY 1⟩` to scalar multiples of `|uY c0⟩, |uY (1-c0)⟩`. -/
def IsYMonomial2x2 (U : CMatrix Qubit Qubit) : Prop :=
  ∃ (c0 : Qubit) (z0 z1 : ℂ),
    ‖z0‖ = 1 ∧ ‖z1‖ = 1 ∧
    (∀ a, (U.mulVec (uY 0)) a = z0 * uY c0 a) ∧
    (∀ a, (U.mulVec (uY 1)) a = z1 * uY (1 - c0) a)

/-- Real orthogonal `V` (`∀ i j, (V i j).im = 0`) satisfies `Vᵀ = Vᴴ`. -/
lemma real_orth_transpose_eq_conjTranspose (V : CMatrix Qubit Qubit)
    (hReal : ∀ i j, (V i j).im = 0) : Vᵀ = Vᴴ := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, Complex.star_def]
  exact (Complex.conj_eq_iff_im.mpr (hReal j i)).symm

/-- Any matrix `D` diagonal in a real orthogonal basis `V` is symmetric (`Dᵀ = D`). -/
lemma transpose_eq_self_of_isDiagInBasis_real (V D : CMatrix Qubit Qubit)
    (hReal : ∀ i j, (V i j).im = 0) (hV2 : V * Vᴴ = 1)
    (hDiag : IsDiagInBasis V D) : Dᵀ = D := by
  let M := Vᴴ * D * V
  have hMT : Mᵀ = M := by
    ext i j; fin_cases i <;> fin_cases j
    · rfl
    · change (Vᴴ * D * V) 1 0 = (Vᴴ * D * V) 0 1; rw [hDiag.1, hDiag.2]
    · change (Vᴴ * D * V) 0 1 = (Vᴴ * D * V) 1 0; rw [hDiag.1, hDiag.2]
    · rfl
  have hD : D = V * M * Vᴴ := by
    simp only [M]
    calc D = 1 * D * 1 := by simp
      _ = (V * Vᴴ) * D * (V * Vᴴ) := by rw [hV2]
      _ = V * (Vᴴ * D * V) * Vᴴ := by simp only [Matrix.mul_assoc]
  have hVT : Vᵀ = Vᴴ := real_orth_transpose_eq_conjTranspose V hReal
  have hVHT : (Vᴴ)ᵀ = V := by
    rw [← hVT, Matrix.transpose_transpose]
  calc Dᵀ = (V * M * Vᴴ)ᵀ := by rw [hD]
    _ = (Vᴴ)ᵀ * Mᵀ * Vᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = V * M * Vᴴ := by rw [hVHT, hVT, hMT]
    _ = D := hD.symm

/-- Any two matrices diagonal in the same orthonormal basis `V` commute. -/
lemma isDiagInBasis_comm (V D1 D2 : CMatrix Qubit Qubit)
    (hV2 : V * Vᴴ = 1)
    (h1 : IsDiagInBasis V D1) (h2 : IsDiagInBasis V D2) :
    D1 * D2 = D2 * D1 := by
  have hM : ∀ D, IsDiagInBasis V D → Vᴴ * D * V = Matrix.diagonal ![(Vᴴ * D * V) 0 0, (Vᴴ * D * V) 1 1] := by
    intro D hD; ext i j; fin_cases i <;> fin_cases j
    · simp
    · simpa using hD.1
    · simpa using hD.2
    · simp
  have hCommM : (Vᴴ * D1 * V) * (Vᴴ * D2 * V) = (Vᴴ * D2 * V) * (Vᴴ * D1 * V) := by
    rw [hM D1 h1, hM D2 h2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> simp [mul_comm]
  calc D1 * D2 = (V * Vᴴ) * D1 * (V * Vᴴ) * D2 * (V * Vᴴ) := by rw [hV2]; simp
    _ = V * ((Vᴴ * D1 * V) * (Vᴴ * D2 * V)) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * ((Vᴴ * D2 * V) * (Vᴴ * D1 * V)) * Vᴴ := by rw [hCommM]
    _ = (V * Vᴴ) * D2 * (V * Vᴴ) * D1 * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
    _ = D2 * D1 := by rw [hV2]; simp

lemma isDiagInBasis_conjTranspose (V D : CMatrix Qubit Qubit)
    (hD : IsDiagInBasis V D) : IsDiagInBasis V Dᴴ := by
  have hEq : Vᴴ * Dᴴ * V = (Vᴴ * D * V)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  constructor <;> rw [hEq, Matrix.conjTranspose_apply]
  · rw [hD.2, star_zero]
  · rw [hD.1, star_zero]

lemma isDiagInBasis_mul (V D1 D2 : CMatrix Qubit Qubit)
    (hV2 : V * Vᴴ = 1) (h1 : IsDiagInBasis V D1) (h2 : IsDiagInBasis V D2) :
    IsDiagInBasis V (D1 * D2) := by
  have hEq : Vᴴ * (D1 * D2) * V = (Vᴴ * D1 * V) * (Vᴴ * D2 * V) := by
    calc Vᴴ * (D1 * D2) * V = Vᴴ * D1 * 1 * D2 * V := by simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = Vᴴ * D1 * (V * Vᴴ) * D2 * V := by rw [hV2]
      _ = (Vᴴ * D1 * V) * (Vᴴ * D2 * V) := by simp only [Matrix.mul_assoc]
  constructor <;> rw [hEq, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [h1.1, h2.1]; simp
  · rw [h1.2, h2.2]; simp

/-- Unitary `U0, U1` conjugating `D * ω_B` to the same matrix (where `Vᴴ * ω_B * V = diag(d0, d1)`
with `0 < d0, 0 < d1, d0 ≠ d1` and `D` unitary `IsDiagInBasis V`) forces `IsDiagInBasis V (U0ᴴ * U1)`! -/
lemma isDiagInBasis_of_conj_mul_eq (V ωB D U0 U1 : CMatrix Qubit Qubit)
    (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1)
    (d0 d1 : ℝ) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd01 : d0 ≠ d1)
    (hωB : Vᴴ * ωB * V = Matrix.diagonal ![(d0 : ℂ), (d1 : ℂ)])
    (hD1 : Dᴴ * D = 1) (hDDiag : IsDiagInBasis V D)
    (hU0_1 : U0ᴴ * U0 = 1) (hU1_1 : U1ᴴ * U1 = 1)
    (hEq : U0 * (D * ωB) * U0ᴴ = U1 * (D * ωB) * U1ᴴ) :
    IsDiagInBasis V (U0ᴴ * U1) := by
  let e0 : ℂ := (Vᴴ * D * V) 0 0
  let e1 : ℂ := (Vᴴ * D * V) 1 1
  have hMD : Vᴴ * D * V = Matrix.diagonal ![e0, e1] := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [e0]
    · simpa using hDDiag.1
    · simpa using hDDiag.2
    · simp [e1]
  have hMDu : (Vᴴ * D * V)ᴴ * (Vᴴ * D * V) = 1 := by
    calc (Vᴴ * D * V)ᴴ * (Vᴴ * D * V)
        = Vᴴ * Dᴴ * (V * Vᴴ) * D * V := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Vᴴ * (Dᴴ * D) * V := by rw [hV2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD1, Matrix.mul_one, hV1]
  have he0_norm : ‖e0‖ = 1 := by
    have h0 := congrFun (congrFun hMDu 0) 0
    rw [hMD, Matrix.mul_apply, Fin.sum_univ_two] at h0
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply_eq,
      Matrix.cons_val_zero] at h0
    simp at h0
    have hsq : ‖e0‖ ^ 2 = 1 := by
      have hr := congrArg Complex.re h0
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, Complex.one_re] at hr
      exact hr
    nlinarith [norm_nonneg e0]
  have he1_norm : ‖e1‖ = 1 := by
    have h1 := congrFun (congrFun hMDu 1) 1
    rw [hMD, Matrix.mul_apply, Fin.sum_univ_two] at h1
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply_eq,
      Matrix.cons_val_one] at h1
    simp at h1
    have hsq : ‖e1‖ ^ 2 = 1 := by
      have hr := congrArg Complex.re h1
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, Complex.one_re] at hr
      exact hr
    nlinarith [norm_nonneg e1]
  have hNe : e0 * (d0 : ℂ) ≠ e1 * (d1 : ℂ) := by
    intro h
    have hn := congrArg (fun z : ℂ => ‖z‖) h
    simp only [norm_mul, he0_norm, he1_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd0, abs_of_pos hd1] at hn
    exact hd01 hn
  have hV_DωB : Vᴴ * (D * ωB) * V = Matrix.diagonal ![e0 * (d0 : ℂ), e1 * (d1 : ℂ)] := by
    calc Vᴴ * (D * ωB) * V = (Vᴴ * D * V) * (Vᴴ * ωB * V) := by
          calc Vᴴ * (D * ωB) * V = Vᴴ * D * (V * Vᴴ) * ωB * V := by rw [hV2]; simp only [Matrix.mul_assoc, Matrix.mul_one]
            _ = (Vᴴ * D * V) * (Vᴴ * ωB * V) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ![e0, e1] * Matrix.diagonal ![(d0 : ℂ), (d1 : ℂ)] := by rw [hMD, hωB]
      _ = Matrix.diagonal ![e0 * (d0 : ℂ), e1 * (d1 : ℂ)] := by
          rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
  have hComm : (Vᴴ * (U0ᴴ * U1) * V) * Matrix.diagonal ![e0 * (d0 : ℂ), e1 * (d1 : ℂ)] =
      Matrix.diagonal ![e0 * (d0 : ℂ), e1 * (d1 : ℂ)] * (Vᴴ * (U0ᴴ * U1) * V) := by
    rw [← hV_DωB]
    have hComm0 : (U0ᴴ * U1) * (D * ωB) = (D * ωB) * (U0ᴴ * U1) := by
      calc (U0ᴴ * U1) * (D * ωB) = U0ᴴ * (U1 * (D * ωB) * (U1ᴴ * U1)) := by rw [hU1_1]; simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = U0ᴴ * ((U1 * (D * ωB) * U1ᴴ) * U1) := by simp only [Matrix.mul_assoc]
        _ = U0ᴴ * ((U0 * (D * ωB) * U0ᴴ) * U1) := by rw [hEq]
        _ = (U0ᴴ * U0) * (D * ωB) * (U0ᴴ * U1) := by simp only [Matrix.mul_assoc]
        _ = (D * ωB) * (U0ᴴ * U1) := by rw [hU0_1, Matrix.one_mul]
    calc (Vᴴ * (U0ᴴ * U1) * V) * (Vᴴ * (D * ωB) * V)
        = Vᴴ * ((U0ᴴ * U1) * (V * Vᴴ) * (D * ωB)) * V := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * ((U0ᴴ * U1) * (D * ωB)) * V := by rw [hV2, Matrix.mul_one]
      _ = Vᴴ * ((D * ωB) * (U0ᴴ * U1)) * V := by rw [hComm0]
      _ = Vᴴ * ((D * ωB) * (V * Vᴴ) * (U0ᴴ * U1)) * V := by rw [hV2, Matrix.mul_one]
      _ = (Vᴴ * (D * ωB) * V) * (Vᴴ * (U0ᴴ * U1) * V) := by simp only [Matrix.mul_assoc]
  constructor
  · have h01 := congrFun (congrFun hComm 0) 1
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h01
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    have hDiff : (e0 * (d0 : ℂ) - e1 * (d1 : ℂ)) * (Vᴴ * (U0ᴴ * U1) * V) 0 1 = 0 := by
      linear_combination -h01
    exact (mul_eq_zero.mp hDiff).resolve_left (sub_ne_zero.mpr hNe)
  · have h10 := congrFun (congrFun hComm 1) 0
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h10
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h10
    have hDiff : (e1 * (d1 : ℂ) - e0 * (d0 : ℂ)) * (Vᴴ * (U0ᴴ * U1) * V) 1 0 = 0 := by
      linear_combination -h10
    exact (mul_eq_zero.mp hDiff).resolve_left (sub_ne_zero.mpr hNe.symm)

/-- **4-Line Universal `Control 9` Exact Partial-Transpose Commutation (`r2_ctrlY_diagB_ppt`):**
If `ω` is PSD with `ω^{Γ_B} = ω` and `⟨uY 0 | ω | uY 0⟩ = ⟨uY 1 | ω | uY 1⟩ = (1/2) ω_B`, and `D0, D1`
are unitary and diagonal in a real orthogonal eigenbasis `V_B` of `ω_B`, then for EVERY unitary
`UA, UB`, `((UA ⊗ UB) Q ω Qᴴ (UA ⊗ UB)ᴴ)^{Γ_B} ≥ 0` where `Q = |uY 0⟩⟨uY 0| ⊗ D0 + |uY 1⟩⟨uY 1| ⊗ D1`! -/
theorem r2_ctrlY_diagB_ppt (ω : CMatrix Path Path) (hωPSD : ω.PosSemidef)
    (hωPT : Classification.partialTranspose ω = ω)
    (hωDiagY : ∀ s : Qubit, ∀ b1 b2 : Qubit,
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) * ω (a1, b1) (a2, b2) * uY s a2 =
        (2 : ℂ)⁻¹ * reducedB ω b1 b2)
    (VB : CMatrix Qubit Qubit) (hVBReal : ∀ i j, (VB i j).im = 0)
    (hVB2 : VB * VBᴴ = 1)
    (hωBDiag : IsDiagInBasis VB (reducedB ω))
    (UA UB D0 D1 : CMatrix Qubit Qubit)
    (hD0u : D0ᴴ * D0 = 1) (hD0d : IsDiagInBasis VB D0)
    (hD1u : D1ᴴ * D1 = 1) (hD1d : IsDiagInBasis VB D1) :
    let Q : CMatrix Path Path :=
      Matrix.vecMulVec (uY 0) (star (uY 0)) ⊗ₖ D0 +
      Matrix.vecMulVec (uY 1) (star (uY 1)) ⊗ₖ D1
    (Classification.partialTranspose ((UA ⊗ₖ UB) * Q * ω * Qᴴ * (UA ⊗ₖ UB)ᴴ)).PosSemidef := by
  intro Q
  have hAssoc : (UA ⊗ₖ UB) * Q * ω * Qᴴ * (UA ⊗ₖ UB)ᴴ =
      (UA ⊗ₖ UB) * (Q * ω * Qᴴ) * (UA ⊗ₖ UB)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hAssoc]
  apply posSemidef_partialTranspose_conjLocal
  let P0 : CMatrix Qubit Qubit := Matrix.vecMulVec (uY 0) (star (uY 0))
  let P1 : CMatrix Qubit Qubit := Matrix.vecMulVec (uY 1) (star (uY 1))
  let R : CMatrix Path Path := P0 ⊗ₖ D1ᴴ + P1 ⊗ₖ D0ᴴ
  have hD0T : D0ᵀ = D0 := transpose_eq_self_of_isDiagInBasis_real VB D0 hVBReal hVB2 hD0d
  have hD1T : D1ᵀ = D1 := transpose_eq_self_of_isDiagInBasis_real VB D1 hVBReal hVB2 hD1d
  have hD0HT : (D0ᴴ)ᵀ = D0ᴴ :=
    transpose_eq_self_of_isDiagInBasis_real VB D0ᴴ hVBReal hVB2 (isDiagInBasis_conjTranspose VB D0 hD0d)
  have hD1HT : (D1ᴴ)ᵀ = D1ᴴ :=
    transpose_eq_self_of_isDiagInBasis_real VB D1ᴴ hVBReal hVB2 (isDiagInBasis_conjTranspose VB D1 hD1d)
  have hPTBlock : ∀ (r s : Qubit) (M1 M2 : CMatrix Qubit Qubit),
      M1ᵀ = M1 → M2ᵀ = M2 →
      Classification.partialTranspose
        ((Matrix.vecMulVec (uY r) (star (uY r)) ⊗ₖ M1) * ω *
          (Matrix.vecMulVec (uY s) (star (uY s)) ⊗ₖ M2)) =
      (Matrix.vecMulVec (uY r) (star (uY r)) ⊗ₖ M2) * ω *
        (Matrix.vecMulVec (uY s) (star (uY s)) ⊗ₖ M1) := by
    intro r s M1 M2 hM1T hM2T
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have hM1e : ∀ x y, M1 x y = M1 y x := fun x y => by
      have := congrFun (congrFun hM1T y) x; simpa using this
    have hM2e : ∀ x y, M2 x y = M2 y x := fun x y => by
      have := congrFun (congrFun hM2T y) x; simpa using this
    have hωe : ∀ x1 y1 x2 y2, ω (x1, y1) (x2, y2) = ω (x1, y2) (x2, y1) := fun x1 y1 x2 y2 => by
      have := congrFun (congrFun hωPT (x1, y2)) (x2, y1); simpa [Classification.partialTranspose] using this
    simp only [Classification.partialTranspose, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [hM1e b2 0, hM1e b2 1, hM2e 0 b1, hM2e 1 b1,
        hωe 0 0 0 1, hωe 0 0 1 1, hωe 1 0 0 1, hωe 1 0 1 1,
        hωe 0 1 0 0, hωe 0 1 1 0, hωe 1 1 0 0, hωe 1 1 1 0]
    ring
  have hDiagInv : ∀ (s : Qubit) (D : CMatrix Qubit Qubit),
      D * Dᴴ = 1 → IsDiagInBasis VB D →
      (Matrix.vecMulVec (uY s) (star (uY s)) ⊗ₖ D) * ω *
        (Matrix.vecMulVec (uY s) (star (uY s)) ⊗ₖ Dᴴ) =
      Matrix.vecMulVec (uY s) (star (uY s)) ⊗ₖ ((2 : ℂ)⁻¹ • reducedB ω) := by
    intro s D hDr hDd
    have hComm : D * reducedB ω * Dᴴ = reducedB ω := by
      rw [isDiagInBasis_comm VB D (reducedB ω) hVB2 hDd hωBDiag,
        Matrix.mul_assoc, hDr, Matrix.mul_one]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have hLHS : ((Matrix.vecMulVec (uY s) (star (uY s)) ⊗ₖ D) * ω *
        (Matrix.vecMulVec (uY s) (star (uY s)) ⊗ₖ Dᴴ)) (a1, b1) (a2, b2) =
        uY s a1 * star (uY s a2) *
          (∑ b3 : Qubit, ∑ b4 : Qubit,
            D b1 b3 * (∑ a3 : Qubit, ∑ a4 : Qubit, star (uY s a3) * ω (a3, b3) (a4, b4) * uY s a4) *
            Dᴴ b4 b2) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    rw [hLHS]
    simp only [hωDiagY s, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hRHS : (∑ b3 : Qubit, ∑ b4 : Qubit, D b1 b3 * ((2 : ℂ)⁻¹ * reducedB ω b3 b4) * Dᴴ b4 b2) =
        (2 : ℂ)⁻¹ * (D * reducedB ω * Dᴴ) b1 b2 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [hRHS, hComm]
  have hP0H : P0ᴴ = P0 := by
    ext a b; simp [P0, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hP1H : P1ᴴ = P1 := by
    ext a b; simp [P1, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hQH : Qᴴ = P0 ⊗ₖ D0ᴴ + P1 ⊗ₖ D1ᴴ := by
    simp only [Q, P0, P1, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, hP0H, hP1H]
  have hRH : Rᴴ = P0 ⊗ₖ D1 + P1 ⊗ₖ D0 := by
    simp only [R, P0, P1, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, hP0H, hP1H,
      Matrix.conjTranspose_conjTranspose]
  have hPT_add : ∀ X Y : CMatrix Path Path,
      Classification.partialTranspose (X + Y) =
      Classification.partialTranspose X + Classification.partialTranspose Y := by
    intro X Y; ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Classification.partialTranspose]
  have hEqPT : Classification.partialTranspose (Q * ω * Qᴴ) = R * ω * Rᴴ := by
    rw [hQH, hRH]
    simp only [Q, R, P0, P1, Matrix.add_mul, Matrix.mul_add, hPT_add]
    rw [hPTBlock 0 0 D0 D0ᴴ hD0T hD0HT, hPTBlock 0 1 D0 D1ᴴ hD0T hD1HT,
        hPTBlock 1 0 D1 D0ᴴ hD1T hD0HT, hPTBlock 1 1 D1 D1ᴴ hD1T hD1HT]
    have h00_L := hDiagInv 0 D0ᴴ (by simpa using hD0u) (isDiagInBasis_conjTranspose VB D0 hD0d)
    have h00_R := hDiagInv 0 D1ᴴ (by simpa using hD1u) (isDiagInBasis_conjTranspose VB D1 hD1d)
    have h11_L := hDiagInv 1 D1ᴴ (by simpa using hD1u) (isDiagInBasis_conjTranspose VB D1 hD1d)
    have h11_R := hDiagInv 1 D0ᴴ (by simpa using hD0u) (isDiagInBasis_conjTranspose VB D0 hD0d)
    simp only [Matrix.conjTranspose_conjTranspose] at h00_L h00_R h11_L h11_R
    rw [h00_L, h00_R, h11_L, h11_R]
  rw [hEqPT]
  exact hωPSD.mul_mul_conjTranspose_same R

/-- **5-Line Universal `Control 8` Exact Partial-Transpose Identity (`r2_ctrlEq_maxMixB_ppt`):**
If `ω` is PSD and `Z_A`-diagonal with `reducedB ω = (1/2) • 1`, then for ANY unit phase `ζ`
(`‖ζ‖ = 1`), ANY unitary `UA`, and ANY unitaries `W0, W1`, the state `(UA ⊗ 1) Q ω Qᴴ (UA ⊗ 1)ᴴ`
with `Q = |u0⟩⟨u0| ⊗ W0 + |u1⟩⟨u1| ⊗ W1` (`u0 = (1, ζ)/√2`, `u1 = (1, -ζ)/√2`) is PPT! -/
theorem r2_ctrlEq_maxMixB_ppt (ω : CMatrix Path Path) (hωPSD : ω.PosSemidef)
    (hωZ : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ω (a1, b1) (a2, b2) = 0)
    (hωB : reducedB ω = ((2 : ℂ)⁻¹) • (1 : CMatrix Qubit Qubit))
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (UA W0 W1 : CMatrix Qubit Qubit)
    (hW0 : W0 * W0ᴴ = 1) (hW1 : W1 * W1ᴴ = 1) :
    let r2inv : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let u0 : Qubit → ℂ := ![r2inv, ζ * r2inv]
    let u1 : Qubit → ℂ := ![r2inv, -ζ * r2inv]
    let Q : CMatrix Path Path :=
      Matrix.vecMulVec u0 (star u0) ⊗ₖ W0 + Matrix.vecMulVec u1 (star u1) ⊗ₖ W1
    (Classification.partialTranspose ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * Q * ω * Qᴴ *
      (UA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ)).PosSemidef := by
  intro r2inv u0 u1 Q
  let Dζ : CMatrix Qubit Qubit := Matrix.diagonal ![1, ζ]
  let H : CMatrix Qubit Qubit := !![r2inv, r2inv; r2inv, -r2inv]
  have hζ_mul : ζ * star ζ = 1 := by
    rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hζ]
    simp
  have hζ_mul' : star ζ * ζ = 1 := by rw [mul_comm, hζ_mul]
  have hr2_sq : r2inv * r2inv = (2 : ℂ)⁻¹ := by
    simp only [r2inv, ← mul_inv]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hr2_star : star r2inv = r2inv := by simp [r2inv]
  let E0 : CMatrix Qubit Qubit := matUnit 0 0
  let E1 : CMatrix Qubit Qubit := matUnit 1 1
  let Q0 : CMatrix Path Path := (E0 * H * Dζᴴ) ⊗ₖ W0 + (E1 * H * Dζᴴ) ⊗ₖ W1
  have hQ_eq : Q = ((Dζ * H) ⊗ₖ (1 : CMatrix Qubit Qubit)) * Q0 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [Q, Q0, E0, E1, H, Dζ, u0, u1, matUnit, Matrix.mul_apply,
        Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, hr2_star] <;> ring
  have hAssoc : (UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * Q * ω * Qᴴ * (UA ⊗ₖ 1)ᴴ =
      ((UA * (Dζ * H)) ⊗ₖ (1 : CMatrix Qubit Qubit)) * (Q0 * ω * Q0ᴴ) *
      ((UA * (Dζ * H)) ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
    rw [hQ_eq]
    have hK : (UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * ((Dζ * H) ⊗ₖ (1 : CMatrix Qubit Qubit)) =
        (UA * (Dζ * H)) ⊗ₖ (1 : CMatrix Qubit Qubit) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hK2 : ((Dζ * H) ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ * (UA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ =
        ((UA * (Dζ * H)) ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
      rw [← Matrix.conjTranspose_mul, hK]
    calc (UA ⊗ₖ 1) * (((Dζ * H) ⊗ₖ 1) * Q0) * ω * (((Dζ * H) ⊗ₖ 1) * Q0)ᴴ * (UA ⊗ₖ 1)ᴴ
        = ((UA ⊗ₖ 1) * ((Dζ * H) ⊗ₖ 1)) * (Q0 * ω * Q0ᴴ) * (((Dζ * H) ⊗ₖ 1)ᴴ * (UA ⊗ₖ 1)ᴴ) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ((UA * (Dζ * H)) ⊗ₖ 1) * (Q0 * ω * Q0ᴴ) * ((UA * (Dζ * H)) ⊗ₖ 1)ᴴ := by
            rw [hK, hK2]
  rw [hAssoc]
  apply posSemidef_partialTranspose_conjLocal
  let M : CMatrix Path Path := Q0 * ω * Q0ᴴ
  have hMPSD : M.PosSemidef := hωPSD.mul_mul_conjTranspose_same Q0
  have hM_diag : ∀ c b1 b2 : Qubit,
      M (c, b1) (c, b2) = (4 : ℂ)⁻¹ * (1 : CMatrix Qubit Qubit) b1 b2 := by
    intro c b1 b2
    have hQ0e : ∀ x a b : Qubit,
        Q0 (c, x) (a, b) = (H c a * star (Dζ a a)) * (if c = 0 then W0 x b else W1 x b) := by
      intro x a b
      fin_cases c <;> fin_cases a <;>
        simp [Q0, E0, E1, H, Dζ, matUnit, Matrix.mul_apply, Matrix.kroneckerMap_apply,
          Fin.sum_univ_two]
    let Wc : CMatrix Qubit Qubit := if c = 0 then W0 else W1
    have hWcU : Wc * Wcᴴ = 1 := by
      fin_cases c
      · simpa [Wc] using hW0
      · simpa [Wc] using hW1
    have hFactor : ∀ a : Qubit,
        (H c a * star (Dζ a a)) * star (H c a * star (Dζ a a)) = (2 : ℂ)⁻¹ := by
      intro a
      fin_cases c <;> fin_cases a
      · simp [H, Dζ, hr2_star]; exact hr2_sq
      · simp [H, Dζ, hr2_star]
        calc r2inv * star ζ * (r2inv * ζ) = (r2inv * r2inv) * (star ζ * ζ) := by ring
          _ = (2 : ℂ)⁻¹ * 1 := by rw [hr2_sq, hζ_mul']
          _ = (2 : ℂ)⁻¹ := mul_one _
      · simp [H, Dζ, hr2_star]; exact hr2_sq
      · simp [H, Dζ, hr2_star]
        calc r2inv * star ζ * (r2inv * ζ) = (r2inv * r2inv) * (star ζ * ζ) := by ring
          _ = (2 : ℂ)⁻¹ * 1 := by rw [hr2_sq, hζ_mul']
          _ = (2 : ℂ)⁻¹ := mul_one _
    have hStep : M (c, b1) (c, b2) =
        (2 : ℂ)⁻¹ * ∑ b3 : Qubit, ∑ b4 : Qubit, Wc b1 b3 * reducedB ω b3 b4 * star (Wc b2 b4) := by
      have h01 := hωZ 0 1
      have h10 := hωZ 1 0
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, hQ0e, reducedB]
      have h01' : ∀ x y, ω (0, x) (1, y) = 0 := fun x y => h01 x y (by decide)
      have h10' : ∀ x y, ω (1, x) (0, y) = 0 := fun x y => h10 x y (by decide)
      simp only [h01', h10', mul_zero, zero_add, add_zero, star_mul']
      have hf0 := hFactor 0
      have hf1 := hFactor 1
      simp only [star_mul'] at hf0 hf1
      have hWc_eq : ∀ x y, (if c = 0 then W0 x y else W1 x y) = Wc x y := fun x y => by
        fin_cases c <;> simp [Wc]
      simp only [hWc_eq]
      linear_combination
        (Wc b1 0 * star (Wc b2 0) * ω (0, 0) (0, 0) + Wc b1 1 * star (Wc b2 0) * ω (0, 1) (0, 0) +
         Wc b1 0 * star (Wc b2 1) * ω (0, 0) (0, 1) + Wc b1 1 * star (Wc b2 1) * ω (0, 1) (0, 1)) * hf0 +
        (Wc b1 0 * star (Wc b2 0) * ω (1, 0) (1, 0) + Wc b1 1 * star (Wc b2 0) * ω (1, 1) (1, 0) +
         Wc b1 0 * star (Wc b2 1) * ω (1, 0) (1, 1) + Wc b1 1 * star (Wc b2 1) * ω (1, 1) (1, 1)) * hf1
    rw [hStep, hωB]
    have hW : ∑ b3 : Qubit, ∑ b4 : Qubit,
        Wc b1 b3 * ((2 : ℂ)⁻¹ • (1 : CMatrix Qubit Qubit)) b3 b4 * star (Wc b2 b4) =
        (2 : ℂ)⁻¹ * (Wc * Wcᴴ) b1 b2 := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two]
      simp; ring
    rw [hW, hWcU]
    ring
  let XA : CMatrix Qubit Qubit := !![0, 1; 1, 0]
  let MA : CMatrix Path Path := (XA ⊗ₖ (1 : CMatrix Qubit Qubit)) * M * (XA ⊗ₖ 1)ᴴ
  have hMA_psd : MA.PosSemidef := hMPSD.mul_mul_conjTranspose_same (XA ⊗ₖ 1)
  have hPT_eq_MAT : Classification.partialTranspose M = MAᵀ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Classification.partialTranspose, Matrix.transpose_apply, MA, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, XA,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [hM_diag 0, hM_diag 1]
  rw [hPT_eq_MAT]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have hH := congrFun (congrFun hMA_psd.1.eq j) i
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at hH ⊢
    exact hH
  · have hNonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMA_psd).2 (star x)
    have hEq : star x ⬝ᵥ MAᵀ *ᵥ x = star (star x) ⬝ᵥ MA *ᵥ star x := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    rw [hEq]; exact hNonneg

/-- Generalized `monoA_monoB_ppt` for ANY `ctx` whose initial `ω` is PPT (works for Type-(I,I),
Type-(I,II), and Type-(II,II) simultaneously!). -/
theorem r2_monoA_monoB_ppt_of_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hωPT : (Classification.partialTranspose ctx.ω.matrix).PosSemidef)
    (word : List (LocalLetter B)) (m0 : Qubit × B)
    (hMonoA : ∀ g, LocalLetter.siteA g ∈ word → ∀ i, ReachWord word m0 i → IsMonomialCol g i)
    (hMonoB : ∀ h, LocalLetter.siteB h ∈ word → ∀ i, ReachWord word m0 i → IsMonomialCol h i) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ))).PosSemidef := by
  have hCircConcat : ∀ (rest : List (LocalLetter B)) (l : LocalLetter B),
      localCircuit (rest ++ [l]) = l.toMatrix * localCircuit rest := by
    intro rest l
    induction rest with
    | nil => simp [localCircuit]
    | cons a s ih => simp [localCircuit, ih, Matrix.mul_assoc]
  have hStep : ∀ pref : List (LocalLetter B), (∀ l ∈ pref, l ∈ word) →
      ∃ (mf : Qubit × B) (UA UB : CMatrix Qubit Qubit),
        ReachWord word m0 mf ∧ UAᴴ * UA = 1 ∧ UA * UAᴴ = 1 ∧ UBᴴ * UB = 1 ∧ UB * UBᴴ = 1 ∧
        localCircuit pref * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit pref)ᴴ =
          ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) ⊗ₖ matUnit mf mf := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil =>
      intro _
      exact ⟨m0, 1, 1, ReachWord.base, by simp, by simp, by simp, by simp, by simp [localCircuit]⟩
    | append_singleton rest l ih =>
      intro hSub
      have hl_mem : l ∈ word := hSub l (List.mem_append_right _ (List.mem_singleton_self l))
      obtain ⟨mf, UA, UB, hmf, hUA1, hUA2, hUB1, hUB2, hEq⟩ :=
        ih fun x hx => hSub x (List.mem_append_left _ hx)
      have hMulEq : localCircuit (rest ++ [l]) * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit (rest ++ [l]))ᴴ =
          l.toMatrix * (localCircuit rest * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit rest)ᴴ) * l.toMatrixᴴ := by
        rw [hCircConcat]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hMulEq, hEq]
      cases l with
      | siteA g =>
        obtain ⟨mf', W, hW1, hW2, hgm⟩ := hMonoA g hl_mem mf hmf
        have hmf' : ReachWord word m0 mf' := by
          have hnz : ∃ a c, g (c, mf') (a, mf) ≠ 0 := by
            have h0 := congrFun (congrFun hW1 0) 0
            rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h0
            by_cases h00 : W 0 0 = 0
            · have h10 : W 1 0 ≠ 0 := by intro hz; simp [h00, hz] at h0
              exact ⟨0, 1, by rw [hgm 0 1 mf', if_pos rfl]; exact h10⟩
            · exact ⟨0, 0, by rw [hgm 0 0 mf', if_pos rfl]; exact h00⟩
          obtain ⟨a, c, hne⟩ := hnz
          exact ReachWord.stepA hmf hl_mem ⟨a, c, Or.inl hne⟩
        refine ⟨mf', W * UA, UB, hmf', ?_, ?_, hUB1, hUB2, ?_⟩
        · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hW1,
            Matrix.one_mul, hUA1]
        · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UA UAᴴ, hUA2,
            Matrix.one_mul, hW2]
        · let M0 : CMatrix Path Path := (UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ
          have hM1 : ((W * UA) ⊗ₖ UB) * ctx.ω.matrix * ((W * UA) ⊗ₖ UB)ᴴ =
              (W ⊗ₖ (1 : CMatrix Qubit Qubit)) * M0 * (W ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
            have hK : (W * UA) ⊗ₖ UB = (W ⊗ₖ (1 : CMatrix Qubit Qubit)) * (UA ⊗ₖ UB) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
            rw [hK, Matrix.conjTranspose_mul]; simp only [M0, Matrix.mul_assoc]
          rw [hM1]
          change localLiftA g * (M0 ⊗ₖ matUnit mf mf) * (localLiftA g)ᴴ = _
          ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
            matUnit, Matrix.one_apply]
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single mf]
          · have hIn : ∀ y : Path,
                (∑ x : Whole (Qubit × B),
                  localLiftA g ((a1, b1), m1) x * (M0 x.1 y * if x.2 = mf ∧ mf = mf then 1 else 0)) =
                ∑ x1 : Qubit, (if m1 = mf' then W a1 x1 else 0) * M0 (x1, b1) y := by
              intro y
              rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single mf]
              · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b1]
                · apply Finset.sum_congr rfl; intro x1 _
                  simp [localLiftA_apply, hgm x1 a1 m1]
                · intro b _ hb; apply Finset.sum_eq_zero; intro x1 _; simp [localLiftA_apply, hb.symm]
                · intro h; exact (h (Finset.mem_univ b1)).elim
              · intro m _ hm; apply Finset.sum_eq_zero; intro x _; simp [hm]
              · intro h; exact (h (Finset.mem_univ mf)).elim
            simp only [and_true] at hIn ⊢
            simp_rw [hIn]
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b2]
            · by_cases hm1 : m1 = mf' <;> by_cases hm2 : m2 = mf'
              · subst hm1; subst hm2
                simp only [localLiftA_apply, hgm, if_true, and_self, mul_one,
                  Fintype.sum_prod_type, Fin.sum_univ_two]
                fin_cases b1 <;> fin_cases b2 <;> simp
              · simp [localLiftA_apply, hgm, hm1, hm2]
              · simp [localLiftA_apply, hgm, hm1, hm2]
              · simp [localLiftA_apply, hgm, hm1, hm2]
            · intro b _ hb; apply Finset.sum_eq_zero; intro y1 _; simp [localLiftA_apply, hb.symm]
            · intro h; exact (h (Finset.mem_univ b2)).elim
          · intro m _ hm; apply Finset.sum_eq_zero; intro y _
            simp [hm]
          · intro h; exact (h (Finset.mem_univ mf)).elim
      | siteB h =>
        obtain ⟨mf', W, hW1, hW2, hhm⟩ := hMonoB h hl_mem mf hmf
        have hmf' : ReachWord word m0 mf' := by
          have hnz : ∃ b c, h (c, mf') (b, mf) ≠ 0 := by
            have h0 := congrFun (congrFun hW1 0) 0
            rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h0
            by_cases h00 : W 0 0 = 0
            · have h10 : W 1 0 ≠ 0 := by intro hz; simp [h00, hz] at h0
              exact ⟨0, 1, by rw [hhm 0 1 mf', if_pos rfl]; exact h10⟩
            · exact ⟨0, 0, by rw [hhm 0 0 mf', if_pos rfl]; exact h00⟩
          obtain ⟨b, c, hne⟩ := hnz
          exact ReachWord.stepB hmf hl_mem ⟨b, c, Or.inl hne⟩
        refine ⟨mf', UA, W * UB, hmf', hUA1, hUA2, ?_, ?_, ?_⟩
        · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hW1,
            Matrix.one_mul, hUB1]
        · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UB UBᴴ, hUB2,
            Matrix.one_mul, hW2]
        · let M0 : CMatrix Path Path := (UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ
          have hM1 : (UA ⊗ₖ (W * UB)) * ctx.ω.matrix * (UA ⊗ₖ (W * UB))ᴴ =
              ((1 : CMatrix Qubit Qubit) ⊗ₖ W) * M0 * ((1 : CMatrix Qubit Qubit) ⊗ₖ W)ᴴ := by
            have hK : UA ⊗ₖ (W * UB) = ((1 : CMatrix Qubit Qubit) ⊗ₖ W) * (UA ⊗ₖ UB) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
            rw [hK, Matrix.conjTranspose_mul]; simp only [M0, Matrix.mul_assoc]
          rw [hM1]
          change localLiftB h * (M0 ⊗ₖ matUnit mf mf) * (localLiftB h)ᴴ = _
          ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
            matUnit, Matrix.one_apply]
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single mf]
          · have hIn : ∀ y : Path,
                (∑ x : Whole (Qubit × B),
                  localLiftB h ((a1, b1), m1) x * (M0 x.1 y * if x.2 = mf ∧ mf = mf then 1 else 0)) =
                ∑ x2 : Qubit, (if m1 = mf' then W b1 x2 else 0) * M0 (a1, x2) y := by
              intro y
              rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single mf]
              · rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
                · apply Finset.sum_congr rfl; intro x2 _
                  simp [localLiftB_apply, hhm x2 b1 m1]
                · intro a _ ha; apply Finset.sum_eq_zero; intro x2 _; simp [localLiftB_apply, ha.symm]
                · intro h; exact (h (Finset.mem_univ a1)).elim
              · intro m _ hm; apply Finset.sum_eq_zero; intro x _; simp [hm]
              · intro h; exact (h (Finset.mem_univ mf)).elim
            simp only [and_true] at hIn ⊢
            simp_rw [hIn]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single a2]
            · by_cases hm1 : m1 = mf' <;> by_cases hm2 : m2 = mf'
              · subst hm1; subst hm2
                simp only [localLiftB_apply, hhm, if_true, and_self, mul_one,
                  Fintype.sum_prod_type, Fin.sum_univ_two]
                fin_cases a1 <;> fin_cases a2 <;> simp
              · simp [localLiftB_apply, hhm, hm1, hm2]
              · simp [localLiftB_apply, hhm, hm1, hm2]
              · simp [localLiftB_apply, hhm, hm1, hm2]
            · intro a _ ha; apply Finset.sum_eq_zero; intro y2 _; simp [localLiftB_apply, ha.symm]
            · intro h; exact (h (Finset.mem_univ a2)).elim
          · intro m _ hm; apply Finset.sum_eq_zero; intro y _
            simp [hm]
          · intro h; exact (h (Finset.mem_univ mf)).elim
  obtain ⟨mf, UA, UB, _, _, _, _, _, hEq⟩ := hStep word (fun _ hl => hl)
  rw [hEq]
  have hPTM : partialTraceRight (((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) ⊗ₖ matUnit mf mf) =
      (UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ := by
    ext p1 p2
    simp only [partialTraceRight, Matrix.kroneckerMap_apply, matUnit]
    rw [Finset.sum_eq_single mf]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact (h (Finset.mem_univ mf)).elim
  rw [hPTM]
  exact posSemidef_partialTranspose_conjLocal ctx.ω.matrix UA UB hωPT

/-- Standalone fast real-orthogonal spectral diagonalization of `!![(1+α)/2, b; b, (1-α)/2]`. -/
private lemma real_symm_2x2_orth_diag (α b : ℝ) (hα0 : 0 < α) (hBound : α ^ 2 + (2 * b) ^ 2 < 1) :
    ∃ (V : CMatrix Qubit Qubit) (d0 d1 : ℝ),
      (∀ i j, (V i j).im = 0) ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      0 < d0 ∧ 0 < d1 ∧ d0 ≠ d1 ∧
      Vᴴ * !![(((1 + α) / 2 : ℝ) : ℂ), (b : ℂ); (b : ℂ), (((1 - α) / 2 : ℝ) : ℂ)] * V =
        Matrix.diagonal ![(d0 : ℂ), (d1 : ℂ)] := by
  let r : ℝ := Real.sqrt (α ^ 2 + (2 * b) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 = α ^ 2 + (2 * b) ^ 2 := Real.sq_sqrt (by positivity)
  have hr_ge : α ≤ r := by nlinarith [hr_sq, sq_nonneg (2 * b), hr_pos, hα0]
  have hr_lt_one : r < 1 := by nlinarith [hr_sq, hBound, hr_pos]
  let u : ℝ := Real.sqrt ((r + α) / (2 * r))
  let v_abs : ℝ := Real.sqrt ((r - α) / (2 * r))
  let v : ℝ := if 0 ≤ b then v_abs else -v_abs
  have hu2 : u ^ 2 = (r + α) / (2 * r) := Real.sq_sqrt (by positivity)
  have hv_abs2 : v_abs ^ 2 = (r - α) / (2 * r) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  have hv2 : v ^ 2 = (r - α) / (2 * r) := by
    by_cases hb : 0 ≤ b <;> simp [v, hb, hv_abs2]
  have huv_sum : u ^ 2 + v ^ 2 = 1 := by
    rw [hu2, hv2]
    have h2r : (2 * r : ℝ) ≠ 0 := by positivity
    rw [← add_div, show r + α + (r - α) = 2 * r by ring, div_self h2r]
  have huv_diff : u ^ 2 - v ^ 2 = α / r := by
    rw [hu2, hv2]
    rw [← sub_div, show r + α - (r - α) = 2 * α by ring, mul_div_mul_left α r (by norm_num)]
  have huv_prod : u * v = b / r := by
    have hprod_sq : (u * v_abs) ^ 2 = (b / r) ^ 2 := by
      have h1 : (u * v_abs) ^ 2 = u ^ 2 * v_abs ^ 2 := by ring
      rw [h1, hu2, hv_abs2]
      have hnum : (r + α) * (r - α) = 4 * b ^ 2 := by nlinarith [hr_sq]
      rw [div_mul_div_comm, hnum]
      have hden : 2 * r * (2 * r) = 4 * r ^ 2 := by ring
      rw [hden, mul_div_mul_left _ _ (by norm_num), div_pow]
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hva_nn : 0 ≤ v_abs := Real.sqrt_nonneg _
    by_cases hb : 0 ≤ b
    · have hprod : u * v_abs = b / r :=
        (sq_eq_sq₀ (mul_nonneg hu_nn hva_nn) (div_nonneg hb hr_pos.le)).mp hprod_sq
      simp only [v, hb, if_true]; exact hprod
    · push_neg at hb
      have hprod : u * v_abs = -b / r :=
        (sq_eq_sq₀ (mul_nonneg hu_nn hva_nn) (div_nonneg (by linarith) hr_pos.le)).mp
          (by rw [hprod_sq]; ring)
      simp only [v, show ¬ (0 ≤ b) by linarith, if_false]
      rw [mul_neg, hprod, neg_div, neg_neg]
  let V : CMatrix Qubit Qubit := !![(u : ℂ), (-v : ℂ); (v : ℂ), (u : ℂ)]
  let d0 : ℝ := (1 + r) / 2
  let d1 : ℝ := (1 - r) / 2
  refine ⟨V, d0, d1, ?_, ?_, ?_, by simp only [d0]; linarith, by simp only [d1]; linarith,
      by simp only [d0, d1]; linarith, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [V]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · exact_mod_cast (by linarith [huv_sum] : u * u + v * v = 1)
    · ring
    · ring
    · exact_mod_cast (by linarith [huv_sum] : v * v + u * u = 1)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · exact_mod_cast (by linarith [huv_sum] : u * u + v * v = 1)
    · ring
    · ring
    · exact_mod_cast (by linarith [huv_sum] : v * v + u * u = 1)
  · have h1 : r * (u ^ 2 - v ^ 2) = α := by rw [huv_diff]; exact mul_div_cancel₀ α hr_ne
    have h2 : r * (u * v) = b := by rw [huv_prod]; exact mul_div_cancel₀ b hr_ne
    have h00_r : r * ((u * ((1 + α) / 2) + v * b) * u + (u * b + v * ((1 - α) / 2)) * v) = r * d0 := by
      simp only [d0]; linear_combination (r / 2) * huv_sum + (α / 2) * h1 + (2 * b) * h2 - (1 / 2) * hr_sq
    have h11_r : r * ((-v * ((1 + α) / 2) + u * b) * (-v) + (-v * b + u * ((1 - α) / 2)) * u) = r * d1 := by
      simp only [d1]; linear_combination (r / 2) * huv_sum - (α / 2) * h1 - (2 * b) * h2 + (1 / 2) * hr_sq
    have h01_r : r * ((u * ((1 + α) / 2) + v * b) * (-v) + (u * b + v * ((1 - α) / 2)) * u) = 0 := by
      linear_combination -α * h2 + b * h1
    have h00 : (u * ((1 + α) / 2) + v * b) * u + (u * b + v * ((1 - α) / 2)) * v = d0 :=
      mul_left_cancel₀ hr_ne h00_r
    have h11 : (-v * ((1 + α) / 2) + u * b) * (-v) + (-v * b + u * ((1 - α) / 2)) * u = d1 :=
      mul_left_cancel₀ hr_ne h11_r
    have h01 : (u * ((1 + α) / 2) + v * b) * (-v) + (u * b + v * ((1 - α) / 2)) * u = 0 :=
      mul_left_cancel₀ hr_ne (by linarith [h01_r])
    have hc00 := congrArg (fun x : ℝ => (x : ℂ)) h00
    have hc11 := congrArg (fun x : ℝ => (x : ℂ)) h11
    have hc01 := congrArg (fun x : ℝ => (x : ℂ)) h01
    push_cast at hc00 hc11 hc01
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination hc00
    · linear_combination hc01
    · linear_combination hc01
    · linear_combination hc11

/-- **Real Orthogonal Spectral Diagonalization of Type-II Reduced Density (`r2_typeII_real_orth_eigenbasis`):**
Every Type-II `reducedA ω` (`0 < α < 1`, `sliceSubspaceA ω = span{|ψ0⟩⟨ψ0|, |ψ1⟩⟨ψ1|}`) is real
symmetric with strictly distinct positive eigenvalues `0 < d0, 0 < d1, d0 ≠ d1`, diagonalized by
an explicit real orthogonal `2 × 2` rotation `V` (`∀ i j, (V i j).im = 0`, `Vᴴ * V = 1`, `V * Vᴴ = 1`). -/
theorem r2_typeII_real_orth_eigenbasis (ω : Density Path)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hSliceA : sliceSubspaceA ω.matrix =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)]))}) :
    ∃ (V : CMatrix Qubit Qubit) (d0 d1 : ℝ),
      (∀ i j, (V i j).im = 0) ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      0 < d0 ∧ 0 < d1 ∧ d0 ≠ d1 ∧
      Vᴴ * reducedA ω.matrix * V = Matrix.diagonal ![(d0 : ℂ), (d1 : ℂ)] := by
  obtain ⟨t0, t1, ht0, ht1, htSum, hRedEq⟩ := r2_typeII_reducedA_pos_decomp ω α hα0 hα1 hSliceA
  set c : ℝ := Real.sqrt ((1 + α) / 2)
  set s : ℝ := Real.sqrt ((1 - α) / 2)
  have hc2 : c ^ 2 = (1 + α) / 2 := Real.sq_sqrt (by linarith)
  have hs2 : s ^ 2 = (1 - α) / 2 := Real.sq_sqrt (by linarith)
  set b : ℝ := (t0 - t1) * (c * s)
  have hRedReal : reducedA ω.matrix =
      !![(((1 + α) / 2 : ℝ) : ℂ), (b : ℂ); (b : ℂ), (((1 - α) / 2 : ℝ) : ℂ)] := by
    rw [hRedEq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · have h1 : (t0 : ℂ) * ((c : ℂ) * (c : ℂ)) + (t1 : ℂ) * ((c : ℂ) * (c : ℂ)) =
          (((t0 + t1) * c ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, htSum, one_mul, hc2]; push_cast; ring
    · rw [show b = (t0 - t1) * (c * s) from rfl]; push_cast; ring
    · rw [show b = (t0 - t1) * (c * s) from rfl]; push_cast; ring
    · have h1 : (t0 : ℂ) * ((s : ℂ) * (s : ℂ)) + (t1 : ℂ) * ((s : ℂ) * (s : ℂ)) =
          (((t0 + t1) * s ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, htSum, one_mul, hs2]; push_cast; ring
  have hBound : α ^ 2 + (2 * b) ^ 2 < 1 := by
    have hcs2 : (c * s) ^ 2 = (1 - α ^ 2) / 4 := by
      have : (c * s) ^ 2 = c ^ 2 * s ^ 2 := by ring
      rw [this, hc2, hs2]; ring
    have h4b2 : (2 * b) ^ 2 = (t0 - t1) ^ 2 * (1 - α ^ 2) := by
      have : (2 * b) ^ 2 = 4 * (t0 - t1) ^ 2 * (c * s) ^ 2 := by ring
      rw [this, hcs2]; ring
    have ht_lt : (t0 - t1) ^ 2 < 1 := by nlinarith [ht0, ht1, htSum]
    have h1a : 0 < 1 - α ^ 2 := by nlinarith [hα0, hα1]
    rw [h4b2]; nlinarith
  rw [hRedReal]
  exact real_symm_2x2_orth_diag α b hα0 hBound

end Rank2PPTPrimitives

/-! ### Section 3D: Type-(II, II) Core Algebra (`Y`-Monomial Rigidity & Golden Determinant Gap) -/

section Rank2TypeIICore

lemma isYMonomial2x2_one : IsYMonomial2x2 (1 : CMatrix Qubit Qubit) := by
  refine ⟨0, 1, 1, by simp, by simp, ?_, ?_⟩ <;> intro a <;> simp

lemma isYMonomial2x2_mul {U V : CMatrix Qubit Qubit}
    (hU : IsYMonomial2x2 U) (hV : IsYMonomial2x2 V) : IsYMonomial2x2 (U * V) := by
  obtain ⟨cU, zU0, zU1, hzU0, hzU1, hU0, hU1⟩ := hU
  obtain ⟨cV, zV0, zV1, hzV0, hzV1, hV0, hV1⟩ := hV
  have hUV : ∀ s : Qubit, ∀ (c : Qubit) (z : ℂ),
      (∀ a, (V.mulVec (uY s)) a = z * uY c a) →
      ∀ a, ((U * V).mulVec (uY s)) a =
        (z * (if c = 0 then zU0 else zU1)) * uY (if c = 0 then cU else 1 - cU) a := by
    intro s c z hVs a
    rw [← Matrix.mulVec_mulVec]
    have hVeq : V.mulVec (uY s) = z • uY c := funext fun x => hVs x
    rw [hVeq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases c
    · simp [hU0 a]; ring
    · simp [hU1 a]; ring
  fin_cases cV
  · refine ⟨cU, zV0 * zU0, zV1 * zU1, by simp [hzV0, hzU0], by simp [hzV1, hzU1], ?_, ?_⟩
    · intro a; simpa using hUV 0 0 zV0 hV0 a
    · intro a; simpa using hUV 1 1 zV1 hV1 a
  · refine ⟨1 - cU, zV0 * zU1, zV1 * zU0, by simp [hzV0, hzU1], by simp [hzV1, hzU0], ?_, ?_⟩
    · intro a; simpa using hUV 0 1 zV0 hV0 a
    · intro a; simpa using hUV 1 0 zV1 hV1 a

lemma isYMonomial2x2_conjTranspose {U : CMatrix Qubit Qubit}
    (hU1 : Uᴴ * U = 1) (hU : IsYMonomial2x2 U) : IsYMonomial2x2 Uᴴ := by
  obtain ⟨c0, z0, z1, hz0, hz1, h0, h1⟩ := hU
  have hz0_mul : star z0 * z0 = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz0]; simp
  have hz1_mul : star z1 * z1 = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz1]; simp
  have hInv : ∀ (s c : Qubit) (z : ℂ), star z * z = 1 →
      (∀ a, (U.mulVec (uY s)) a = z * uY c a) →
      ∀ a, (Uᴴ.mulVec (uY c)) a = star z * uY s a := by
    intro s c z hz hUs a
    have hEq : Uᴴ.mulVec (U.mulVec (uY s)) = uY s := by
      rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
    have hEq' : z • Uᴴ.mulVec (uY c) = uY s := by
      have hV : U.mulVec (uY s) = z • uY c := funext hUs
      rw [← Matrix.mulVec_smul, ← hV]; exact hEq
    have ha := congrFun hEq' a
    simp only [Pi.smul_apply, smul_eq_mul] at ha
    calc Uᴴ.mulVec (uY c) a = (star z * z) * Uᴴ.mulVec (uY c) a := by rw [hz, one_mul]
      _ = star z * (z * Uᴴ.mulVec (uY c) a) := by ring
      _ = star z * uY s a := by rw [ha]
  fin_cases c0
  · refine ⟨0, star z0, star z1, by simp [hz0], by simp [hz1],
      hInv 0 0 z0 hz0_mul h0, hInv 1 1 z1 hz1_mul h1⟩
  · refine ⟨1, star z1, star z0, by simp [hz1], by simp [hz0],
      hInv 1 0 z1 hz1_mul h1, hInv 0 1 z0 hz0_mul h0⟩

/-- **3-Line Symmetric + `Y`-Diagonal = Scalar (`isScalar_of_transpose_eq_self_and_yDiag`):**
If `Dᵀ = D` and `D` fixes `|uY 0⟩` (`D |uY 0⟩ = z0 |uY 0⟩`, `D |uY 1⟩ = z1 |uY 1⟩`), then `z0 = z1`
and `D = z0 • 1`! -/
lemma isScalar_of_transpose_eq_self_and_yDiag (D : CMatrix Qubit Qubit)
    (hDT : Dᵀ = D) (z0 z1 : ℂ)
    (h0 : ∀ a, (D.mulVec (uY 0)) a = z0 * uY 0 a)
    (h1 : ∀ a, (D.mulVec (uY 1)) a = z1 * uY 1 a) :
    z0 = z1 ∧ D = z0 • (1 : CMatrix Qubit Qubit) := by
  have hD01 : D 0 1 = D 1 0 := by
    have := congrFun (congrFun hDT 1) 0; simpa using this
  have hStar : ∀ a, star (uY 0 a) = uY 1 a := by
    intro a; fin_cases a <;> simp [uY]
  have hz0_eq : z0 = ∑ a : Qubit, ∑ b : Qubit, star (uY 0 a) * D a b * uY 0 b := by
    have hv := vecIP_uY 0 0
    simp only [if_true, vecIP] at hv
    calc z0 = z0 * ∑ a : Qubit, star (uY 0 a) * uY 0 a := by rw [hv, mul_one]
      _ = ∑ a : Qubit, star (uY 0 a) * (z0 * uY 0 a) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      _ = ∑ a : Qubit, star (uY 0 a) * (D.mulVec (uY 0)) a := by simp only [h0]
      _ = ∑ a : Qubit, ∑ b : Qubit, star (uY 0 a) * D a b * uY 0 b := by
            apply Finset.sum_congr rfl; intro a _
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _; ring
  have hz1_eq : z1 = ∑ a : Qubit, ∑ b : Qubit, star (uY 1 a) * D a b * uY 1 b := by
    have hv := vecIP_uY 1 1
    simp only [if_true, vecIP] at hv
    calc z1 = z1 * ∑ a : Qubit, star (uY 1 a) * uY 1 a := by rw [hv, mul_one]
      _ = ∑ a : Qubit, star (uY 1 a) * (z1 * uY 1 a) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      _ = ∑ a : Qubit, star (uY 1 a) * (D.mulVec (uY 1)) a := by simp only [h1]
      _ = ∑ a : Qubit, ∑ b : Qubit, star (uY 1 a) * D a b * uY 1 b := by
            apply Finset.sum_congr rfl; intro a _
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _; ring
  have hz_eq : z0 = z1 := by
    rw [hz0_eq, hz1_eq]
    simp only [Fin.sum_univ_two, hD01, ← hStar, star_star]
    ring
  refine ⟨hz_eq, ?_⟩
  subst hz_eq
  ext a b
  have hr2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
    exact_mod_cast hpos.ne'
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  fin_cases a <;> fin_cases b
  · have h10 := h0 0; have h11 := h1 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, uY] at h10 h11
    have hAdd : (D 0 0 + D 0 0) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
        (z0 + z0) * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      push_cast; linear_combination h10 + h11
    have h2 := mul_right_cancel₀ hr2 hAdd
    simp; linear_combination (2 : ℂ)⁻¹ * h2
  · have h10 := h0 0; have h11 := h1 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, uY] at h10 h11
    have hSub : (D 0 1 + D 0 1) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = 0 := by
      push_cast; linear_combination h10 - h11
    have h2 : D 0 1 + D 0 1 = 0 := (mul_eq_zero.mp hSub).resolve_right (mul_ne_zero hi hr2)
    simp; linear_combination (2 : ℂ)⁻¹ * h2
  · have h10 := h0 1; have h11 := h1 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, uY] at h10 h11
    have hAdd : (D 1 0 + D 1 0) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination h10 + h11
    have h2 : D 1 0 + D 1 0 = 0 := (mul_eq_zero.mp hAdd).resolve_right hr2
    simp; linear_combination (2 : ℂ)⁻¹ * h2
  · have h10 := h0 1; have h11 := h1 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, uY] at h10 h11
    have hSub : (D 1 1 + D 1 1) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
        (z0 + z0) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by
      push_cast; linear_combination h10 - h11
    have h2 := mul_right_cancel₀ (mul_ne_zero hi hr2) hSub
    simp; linear_combination (2 : ℂ)⁻¹ * h2

/-- **4-Line `Y`-Monomiality from Equal `Y`-Diagonals on Type-II (`isYMonomial2x2_of_eq_Y_diag`):**
If `U` is unitary and `⟨uY 0 | U Y Uᴴ | uY 0⟩ = ⟨uY 1 | U Y Uᴴ | uY 1⟩` for BOTH generators
`I + α Z` and `X` of a Type-II slice subspace (`0 < α < 1`), then `IsYMonomial2x2 U`! -/
lemma isYMonomial2x2_of_eq_Y_diag (U : CMatrix Qubit Qubit)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hEq0 :
      let c : ℂ := ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)
      let s : ℂ := ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)
      let P0 := Matrix.vecMulVec ![c, s] (star ![c, s])
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 0 a1) * (U * P0 * Uᴴ) a1 a2 * uY 0 a2 =
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 1 a1) * (U * P0 * Uᴴ) a1 a2 * uY 1 a2)
    (hEq1 :
      let c : ℂ := ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)
      let s : ℂ := ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)
      let P1 := Matrix.vecMulVec ![c, -s] (star ![c, -s])
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 0 a1) * (U * P1 * Uᴴ) a1 a2 * uY 0 a2 =
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 1 a1) * (U * P1 * Uᴴ) a1 a2 * uY 1 a2) :
    IsYMonomial2x2 U := by
  let Ym : CMatrix Qubit Qubit := !![0, -Complex.I; Complex.I, 0]
  let A : CMatrix Qubit Qubit := Uᴴ * Ym * U
  have hDiff_eq : ∀ P : CMatrix Qubit Qubit,
      (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 0 a1) * (U * P * Uᴴ) a1 a2 * uY 0 a2) -
      (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 1 a1) * (U * P * Uᴴ) a1 a2 * uY 1 a2) =
      A 0 0 * P 0 0 + A 0 1 * P 1 0 + A 1 0 * P 0 1 + A 1 1 * P 1 1 := by
    intro P
    have hr2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hTr : ∀ M : CMatrix Qubit Qubit,
        (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 0 a1) * M a1 a2 * uY 0 a2) -
        (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 1 a1) * M a1 a2 * uY 1 a2) =
        Ym 0 0 * M 0 0 + Ym 0 1 * M 1 0 + Ym 1 0 * M 0 1 + Ym 1 1 * M 1 1 := by
      intro M
      simp [uY, Ym, Fin.sum_univ_two]
      linear_combination (2 * Complex.I * M 0 1 - 2 * Complex.I * M 1 0) * hr2
    rw [hTr (U * P * Uᴴ)]
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    ring
  set c : ℝ := Real.sqrt ((1 + α) / 2)
  set s : ℝ := Real.sqrt ((1 - α) / 2)
  have hc2 : c ^ 2 = (1 + α) / 2 := Real.sq_sqrt (by linarith)
  have hs2 : s ^ 2 = (1 - α) / 2 := Real.sq_sqrt (by linarith)
  have hcs_pos : 0 < c * s := mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  have h0 := hDiff_eq (Matrix.vecMulVec ![(c : ℂ), (s : ℂ)] (star ![(c : ℂ), (s : ℂ)]))
  have h1 := hDiff_eq (Matrix.vecMulVec ![(c : ℂ), -(s : ℂ)] (star ![(c : ℂ), -(s : ℂ)]))
  rw [sub_eq_zero.mpr hEq0] at h0
  rw [sub_eq_zero.mpr hEq1] at h1
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, map_neg, Complex.conj_ofReal] at h0 h1
  have hTrA : A 0 0 + A 1 1 = 0 := by
    have htr : Matrix.trace A = Matrix.trace Ym := by
      simp only [A]
      rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
    have hYmTr : Matrix.trace Ym = 0 := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Ym]
    rw [hYmTr] at htr
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
  have hA00 : A 0 0 = 0 := by
    have hSum : (2 * ((c ^ 2 : ℝ) : ℂ)) * A 0 0 + (2 * ((s ^ 2 : ℝ) : ℂ)) * A 1 1 = 0 := by
      push_cast; linear_combination -(h0 + h1)
    rw [hc2, hs2] at hSum
    have hαA : (2 * (α : ℂ)) * A 0 0 = 0 := by
      push_cast at hSum
      linear_combination hSum - (1 - (α : ℂ)) * hTrA
    exact (mul_eq_zero.mp hαA).resolve_left (mul_ne_zero two_ne_zero (by exact_mod_cast hα0.ne'))
  have hA11 : A 1 1 = 0 := by linear_combination hTrA - hA00
  have hA_off : A 0 1 + A 1 0 = 0 := by
    have hSub : (2 * ((c * s : ℝ) : ℂ)) * (A 0 1 + A 1 0) = 0 := by
      push_cast; linear_combination -(h0 - h1)
    exact (mul_eq_zero.mp hSub).resolve_left (mul_ne_zero two_ne_zero (by exact_mod_cast hcs_pos.ne'))
  have hAsq : A * A = 1 := by
    have hYsq : Ym * Ym = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Ym, Matrix.mul_apply, Fin.sum_univ_two]
    calc A * A = Uᴴ * Ym * (U * Uᴴ) * Ym * U := by simp only [A, Matrix.mul_assoc]
      _ = Uᴴ * (Ym * Ym) * U := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hYsq, Matrix.mul_one, hU1]
  have hA01_sq : (A 0 1) ^ 2 = -1 := by
    have h00 := congrFun (congrFun hAsq 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two, hA00] at h00
    linear_combination -h00 + A 0 1 * hA_off
  have hPM : A 0 1 = -Complex.I ∨ A 0 1 = Complex.I := by
    have hfac : (A 0 1 + Complex.I) * (A 0 1 - Complex.I) = 0 := by
      linear_combination hA01_sq - Complex.I_sq
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  have hUA : U * A = Ym * U := by
    calc U * A = (U * Uᴴ) * Ym * U := by simp only [A, Matrix.mul_assoc]
      _ = Ym * U := by rw [hU2, Matrix.one_mul]
  have hYm_eig0 : Ym.mulVec (uY 0) = uY 0 := by
    ext a; fin_cases a <;>
      simp [Ym, uY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← mul_assoc, Complex.I_mul_I]; ring
  have hYm_eig1 : Ym.mulVec (uY 1) = -(uY 1) := by
    ext a; fin_cases a <;>
      simp [Ym, uY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← mul_assoc, Complex.I_mul_I]; ring
  have hEigVec : ∀ (v : Qubit → ℂ) (s : Qubit),
      vecIP v v = 1 →
      Ym.mulVec v = (if s = 0 then (1 : ℂ) else -1) • v →
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ a, v a = z * uY s a := by
    intro v s hvn hve
    let z : ℂ := vecIP (uY s) v
    have hRel : v 1 = (if s = 0 then Complex.I else -Complex.I) * v 0 := by
      have h0' := congrFun hve 0
      simp only [Ym, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, zero_mul,
        zero_add, neg_mul] at h0'
      fin_cases s
      · simp at h0' ⊢
        calc v 1 = Complex.I * (-(Complex.I * v 1)) := by
              rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; simp
          _ = Complex.I * v 0 := by rw [h0']
      · simp at h0' ⊢
        calc v 1 = Complex.I * (-(Complex.I * v 1)) := by
              rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; simp
          _ = Complex.I * (-v 0) := by rw [h0']
          _ = -(Complex.I * v 0) := by ring
    have hr2_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hva : ∀ a, v a = z * uY s a := by
      have hz_form : z = (2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) * v 0 := by
        simp only [z, vecIP, Fin.sum_univ_two, hRel]
        fin_cases s <;>
          simp [uY, star_mul', Complex.conj_I] <;>
          linear_combination -v 0 * ((Real.sqrt 2 : ℂ)⁻¹) * Complex.I_sq
      intro a
      fin_cases s <;> fin_cases a <;> simp [hz_form, uY, hRel]
      · linear_combination -2 * v 0 * hr2_sq
      · linear_combination -2 * Complex.I * v 0 * hr2_sq
      · linear_combination -2 * v 0 * hr2_sq
      · linear_combination -2 * Complex.I * v 0 * hr2_sq
    refine ⟨z, ?_, hva⟩
    have h1' : vecIP v v = (star z * z) * vecIP (uY s) (uY s) := by
      simp only [vecIP, hva, star_mul', Fin.sum_univ_two]; ring
    rw [hvn, vecIP_uY, if_pos rfl, mul_one] at h1'
    have hr := congrArg Complex.re h1'.symm
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, Complex.one_re] at hr
    nlinarith [norm_nonneg z]
  have hUnorm : ∀ s : Qubit, vecIP (U.mulVec (uY s)) (U.mulVec (uY s)) = 1 := by
    intro s
    have hEq : vecIP (U.mulVec (uY s)) (U.mulVec (uY s)) = vecIP (uY s) ((Uᴴ * U).mulVec (uY s)) := by
      simp only [vecIP, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, star_add, star_mul']
      ring
    rw [hEq, hU1, Matrix.one_mulVec, vecIP_uY, if_pos rfl]
  rcases hPM with hAeq | hAeq
  · have hA_eq : A = Ym := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [hA00, Ym]
      · simp [hAeq, Ym]
      · simp [Ym]; linear_combination hA_off - hAeq
      · simp [hA11, Ym]
    have hE0 : Ym.mulVec (U.mulVec (uY 0)) = (1 : ℂ) • U.mulVec (uY 0) := by
      rw [Matrix.mulVec_mulVec, ← hUA, hA_eq, ← Matrix.mulVec_mulVec, hYm_eig0, one_smul]
    have hE1 : Ym.mulVec (U.mulVec (uY 1)) = (-1 : ℂ) • U.mulVec (uY 1) := by
      rw [Matrix.mulVec_mulVec, ← hUA, hA_eq, ← Matrix.mulVec_mulVec, hYm_eig1,
        Matrix.mulVec_neg, neg_one_smul]
    obtain ⟨z0, hz0, h0'⟩ := hEigVec (U.mulVec (uY 0)) 0 (hUnorm 0) (by simpa using hE0)
    obtain ⟨z1, hz1, h1'⟩ := hEigVec (U.mulVec (uY 1)) 1 (hUnorm 1) (by simpa using hE1)
    exact ⟨0, z0, z1, hz0, hz1, h0', h1'⟩
  · have hA_eq : A = -Ym := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [hA00, Ym]
      · simp [hAeq, Ym]
      · simp [Ym]; linear_combination hA_off - hAeq
      · simp [hA11, Ym]
    have hE0 : Ym.mulVec (U.mulVec (uY 0)) = (-1 : ℂ) • U.mulVec (uY 0) := by
      rw [Matrix.mulVec_mulVec, ← hUA, hA_eq, Matrix.mul_neg, Matrix.neg_mulVec,
        ← Matrix.mulVec_mulVec, hYm_eig0, neg_one_smul]
    have hE1 : Ym.mulVec (U.mulVec (uY 1)) = (1 : ℂ) • U.mulVec (uY 1) := by
      rw [Matrix.mulVec_mulVec, ← hUA, hA_eq, Matrix.mul_neg, Matrix.neg_mulVec,
        ← Matrix.mulVec_mulVec, hYm_eig1, Matrix.mulVec_neg, neg_neg, one_smul]
    obtain ⟨z0, hz0, h0'⟩ := hEigVec (U.mulVec (uY 0)) 1 (hUnorm 0) (by simpa using hE0)
    obtain ⟨z1, hz1, h1'⟩ := hEigVec (U.mulVec (uY 1)) 0 (hUnorm 1) (by simpa using hE1)
    exact ⟨1, z0, z1, hz0, hz1, h0', h1'⟩

/-- **Type-(II, II) Structural Identities & Golden Determinant Norm Gap:**
For ANY Type-(II, II) density `ω` (`0 < αA, αB < 1`, `finrank (sliceSubspaceA ω) = 2`):
1. `ω^{Γ_B} = ω`,
2. `⟨uY s | ω | uY s⟩_B = (1/2) reducedB ω` and `⟨uY s | ω | uY s⟩_A = (1/2) reducedA ω`,
3. `‖⟨uY 1, uY 0 | ω | uY 0, uY 1⟩‖ ≠ ‖⟨uY 0, uY 0 | ω | uY 1, uY 1⟩‖`! -/
theorem typeII_typeII_omega_props (ω : Density Path)
    (αA αB : ℝ) (hαA0 : 0 < αA) (_hαA1 : αA < 1) (hαB0 : 0 < αB) (_hαB1 : αB < 1)
    (_hSliceA : sliceSubspaceA ω.matrix =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)]))})
    (hSymA : ∀ Y ∈ sliceSubspaceA ω.matrix, Y 0 1 = Y 1 0 ∧
      ((1 - αA : ℝ) : ℂ) * Y 0 0 = ((1 + αA : ℝ) : ℂ) * Y 1 1)
    (_hSliceB : sliceSubspaceA (swapPathMatrix ω.matrix) =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + αB) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αB) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αB) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αB) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + αB) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αB) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αB) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αB) / 2) : ℝ) : ℂ)]))})
    (hSymB : ∀ Y ∈ sliceSubspaceA (swapPathMatrix ω.matrix), Y 0 1 = Y 1 0 ∧
      ((1 - αB : ℝ) : ℂ) * Y 0 0 = ((1 + αB : ℝ) : ℂ) * Y 1 1)
    (hr2 : Module.finrank ℂ (sliceSubspaceA ω.matrix) = 2) :
    Classification.partialTranspose ω.matrix = ω.matrix ∧
    (∀ s b1 b2 : Qubit,
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) * ω.matrix (a1, b1) (a2, b2) * uY s a2 =
        (2 : ℂ)⁻¹ * reducedB ω.matrix b1 b2) ∧
    (∀ s a1 a2 : Qubit,
      ∑ b1 : Qubit, ∑ b2 : Qubit, star (uY s b1) * ω.matrix (a1, b1) (a2, b2) * uY s b2 =
        (2 : ℂ)⁻¹ * reducedA ω.matrix a1 a2) ∧
    (‖∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
        star (uY 1 a1) * star (uY 0 b1) * ω.matrix (a1, b1) (a2, b2) * uY 0 a2 * uY 1 b2‖ ≠
     ‖∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
        star (uY 0 a1) * star (uY 0 b1) * ω.matrix (a1, b1) (a2, b2) * uY 1 a2 * uY 1 b2‖) := by
  have hA_sym : ∀ b1 b2 : Qubit, ω.matrix (0, b1) (1, b2) = ω.matrix (1, b1) (0, b2) := by
    intro b1 b2
    have hMem : sliceA ω.matrix (matUnit b2 b1) ∈ sliceSubspaceA ω.matrix := ⟨matUnit b2 b1, rfl⟩
    have hEq := (hSymA _ hMem).1
    have hEval : ∀ a1 a2, sliceA ω.matrix (matUnit b2 b1) a1 a2 = ω.matrix (a1, b1) (a2, b2) := by
      intro a1 a2
      simp only [sliceA, matUnit, Fin.sum_univ_two]
      fin_cases b1 <;> fin_cases b2 <;> simp
    rwa [hEval 0 1, hEval 1 0] at hEq
  have hB_sym : ∀ a1 a2 : Qubit, ω.matrix (a1, 0) (a2, 1) = ω.matrix (a1, 1) (a2, 0) := by
    intro a1 a2
    have hMem : sliceA (swapPathMatrix ω.matrix) (matUnit a2 a1) ∈
        sliceSubspaceA (swapPathMatrix ω.matrix) := ⟨matUnit a2 a1, rfl⟩
    have hEq := (hSymB _ hMem).1
    have hEval : ∀ b1 b2, sliceA (swapPathMatrix ω.matrix) (matUnit a2 a1) b1 b2 =
        ω.matrix (a1, b1) (a2, b2) := by
      intro b1 b2
      simp only [sliceA, swapPathMatrix, matUnit, Matrix.submatrix_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Fin.sum_univ_two]
      fin_cases a1 <;> fin_cases a2 <;> simp
    rwa [hEval 0 1, hEval 1 0] at hEq
  have hPT : Classification.partialTranspose ω.matrix = ω.matrix := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Classification.partialTranspose]
    fin_cases b1 <;> fin_cases b2
    · rfl
    · exact (hB_sym a1 a2).symm
    · exact hB_sym a1 a2
    · rfl
  have hr2_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hDiagA : ∀ s b1 b2 : Qubit,
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) * ω.matrix (a1, b1) (a2, b2) * uY s a2 =
        (2 : ℂ)⁻¹ * reducedB ω.matrix b1 b2 := by
    intro s b1 b2
    fin_cases s <;> simp [uY, reducedB, Fin.sum_univ_two, hA_sym b1 b2]
    · linear_combination (ω.matrix (0, b1) (0, b2) + ω.matrix (1, b1) (1, b2)) * hr2_sq -
        ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * ω.matrix (1, b1) (1, b2) * Complex.I_sq
    · linear_combination (ω.matrix (0, b1) (0, b2) + ω.matrix (1, b1) (1, b2)) * hr2_sq -
        ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * ω.matrix (1, b1) (1, b2) * Complex.I_sq
  have hDiagB : ∀ s a1 a2 : Qubit,
      ∑ b1 : Qubit, ∑ b2 : Qubit, star (uY s b1) * ω.matrix (a1, b1) (a2, b2) * uY s b2 =
        (2 : ℂ)⁻¹ * reducedA ω.matrix a1 a2 := by
    intro s a1 a2
    fin_cases s <;> simp [uY, reducedA, Fin.sum_univ_two, hB_sym a1 a2]
    · linear_combination (ω.matrix (a1, 0) (a2, 0) + ω.matrix (a1, 1) (a2, 1)) * hr2_sq -
        ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * ω.matrix (a1, 1) (a2, 1) * Complex.I_sq
    · linear_combination (ω.matrix (a1, 0) (a2, 0) + ω.matrix (a1, 1) (a2, 1)) * hr2_sq -
        ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * ω.matrix (a1, 1) (a2, 1) * Complex.I_sq
  refine ⟨hPT, hDiagA, hDiagB, ?_⟩
  have hReal : ∀ a1 b1 a2 b2 : Qubit, (ω.matrix (a1, b1) (a2, b2)).im = 0 := by
    intro a1 b1 a2 b2
    have hHerm := congrFun (congrFun ω.positive.1.eq (a1, b1)) (a2, b2)
    have hSym : ω.matrix (a2, b2) (a1, b1) = ω.matrix (a1, b1) (a2, b2) := by
      have h1 : ω.matrix (a2, b2) (a1, b1) = ω.matrix (a1, b2) (a2, b1) := by
        fin_cases a1 <;> fin_cases a2
        · rfl
        · exact (hA_sym b2 b1).symm
        · exact hA_sym b2 b1
        · rfl
      have h2 : ω.matrix (a1, b2) (a2, b1) = ω.matrix (a1, b1) (a2, b2) := by
        fin_cases b1 <;> fin_cases b2
        · rfl
        · exact (hB_sym a1 a2).symm
        · exact hB_sym a1 a2
        · rfl
      exact h1.trans h2
    simp only [Matrix.conjTranspose_apply, Complex.star_def, hSym] at hHerm
    have him := congrArg Complex.im hHerm
    simp only [Complex.conj_im] at him
    linarith
  obtain ⟨w, hw⟩ : ∃ w : Path → Path → ℝ, ∀ p q, ω.matrix p q = (w p q : ℂ) :=
    ⟨fun p q => (ω.matrix p q).re, fun p q => Complex.ext rfl (by simp [hReal p.1 p.2 q.1 q.2])⟩
  have hRatA : ∀ b1 b2 : Qubit,
      ((1 - αA : ℝ) : ℂ) * ω.matrix (0, b1) (0, b2) = ((1 + αA : ℝ) : ℂ) * ω.matrix (1, b1) (1, b2) := by
    intro b1 b2
    have hMem : sliceA ω.matrix (matUnit b2 b1) ∈ sliceSubspaceA ω.matrix := ⟨matUnit b2 b1, rfl⟩
    have hEq := (hSymA _ hMem).2
    have hEval : ∀ a1 a2, sliceA ω.matrix (matUnit b2 b1) a1 a2 = ω.matrix (a1, b1) (a2, b2) := by
      intro a1 a2; simp only [sliceA, matUnit, Fin.sum_univ_two]; fin_cases b1 <;> fin_cases b2 <;> simp
    rwa [hEval 0 0, hEval 1 1] at hEq
  have hRatB : ∀ a1 a2 : Qubit,
      ((1 - αB : ℝ) : ℂ) * ω.matrix (a1, 0) (a2, 0) = ((1 + αB : ℝ) : ℂ) * ω.matrix (a1, 1) (a2, 1) := by
    intro a1 a2
    have hMem : sliceA (swapPathMatrix ω.matrix) (matUnit a2 a1) ∈
        sliceSubspaceA (swapPathMatrix ω.matrix) := ⟨matUnit a2 a1, rfl⟩
    have hEq := (hSymB _ hMem).2
    have hEval : ∀ b1 b2, sliceA (swapPathMatrix ω.matrix) (matUnit a2 a1) b1 b2 =
        ω.matrix (a1, b1) (a2, b2) := by
      intro b1 b2
      simp only [sliceA, swapPathMatrix, matUnit, Matrix.submatrix_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Fin.sum_univ_two]
      fin_cases a1 <;> fin_cases a2 <;> simp
    rwa [hEval 0 0, hEval 1 1] at hEq
  have hTr1 : w (0, 0) (0, 0) + w (0, 1) (0, 1) + w (1, 0) (1, 0) + w (1, 1) (1, 1) = 1 := by
    have h := congrArg Complex.re ω.trace_one
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, hw,
      Complex.add_re, Complex.ofReal_re, Complex.one_re] at h
    linarith [h]
  have hRA : ∀ b1 b2, (1 - αA) * w (0, b1) (0, b2) = (1 + αA) * w (1, b1) (1, b2) := fun b1 b2 => by
    have h := hRatA b1 b2; simp only [hw] at h; exact_mod_cast h
  have hRB : ∀ a1 a2, (1 - αB) * w (a1, 0) (a2, 0) = (1 + αB) * w (a1, 1) (a2, 1) := fun a1 a2 => by
    have h := hRatB a1 a2; simp only [hw] at h; exact_mod_cast h
  have h00_00 : w (0, 0) (0, 0) = (1 + αA) * (1 + αB) / 4 := by
    have h1 := hRA 0 0; have h2 := hRA 1 1; have h3 := hRB 0 0
    have hSumA : 2 * (w (0, 0) (0, 0) + w (0, 1) (0, 1)) = 1 + αA := by
      linear_combination (1 + αA) * hTr1 + h1 + h2
    linear_combination ((1 + αB) / 4) * hSumA + (1 / 2) * h3
  have h01_01 : w (0, 1) (0, 1) = (1 + αA) * (1 - αB) / 4 := by
    have h1 := hRA 0 0; have h2 := hRA 1 1
    have hSumA : 2 * (w (0, 0) (0, 0) + w (0, 1) (0, 1)) = 1 + αA := by
      linear_combination (1 + αA) * hTr1 + h1 + h2
    linear_combination (1 / 2) * hSumA - h00_00
  have h10_10 : w (1, 0) (1, 0) = (1 - αA) * (1 + αB) / 4 := by
    have h1 := hRA 0 0
    have h1pos : 1 + αA ≠ 0 := by linarith
    have : (1 + αA) * w (1, 0) (1, 0) = (1 + αA) * ((1 - αA) * (1 + αB) / 4) := by
      linear_combination -h1 + (1 - αA) * h00_00
    exact mul_left_cancel₀ h1pos this
  have h11_11 : w (1, 1) (1, 1) = (1 - αA) * (1 - αB) / 4 := by
    linear_combination hTr1 - h00_00 - h01_01 - h10_10
  set xA : ℝ := w (0, 0) (1, 0) + w (0, 1) (1, 1)
  set xB : ℝ := w (0, 0) (0, 1) + w (1, 0) (1, 1)
  set xAB : ℝ := w (0, 0) (1, 1)
  have h00_10 : w (0, 0) (1, 0) = (1 + αB) * xA / 2 := by
    have h := hRB 0 1; linear_combination (1 / 2) * h
  have h01_11 : w (0, 1) (1, 1) = (1 - αB) * xA / 2 := by
    have h := hRB 0 1; linear_combination -(1 / 2) * h
  have h00_01 : w (0, 0) (0, 1) = (1 + αA) * xB / 2 := by
    have h := hRA 0 1; linear_combination (1 / 2) * h
  have h10_11 : w (1, 0) (1, 1) = (1 - αA) * xB / 2 := by
    have h := hRA 0 1; linear_combination -(1 / 2) * h
  have hA_sym_r : ∀ b1 b2, w (0, b1) (1, b2) = w (1, b1) (0, b2) := fun b1 b2 => by
    have h := hA_sym b1 b2; simp only [hw] at h; exact_mod_cast h
  have hB_sym_r : ∀ a1 a2, w (a1, 0) (a2, 1) = w (a1, 1) (a2, 0) := fun a1 a2 => by
    have h := hB_sym a1 a2; simp only [hw] at h; exact_mod_cast h
  have h10_00 : w (1, 0) (0, 0) = (1 + αB) * xA / 2 := by rw [← hA_sym_r 0 0, h00_10]
  have h11_01 : w (1, 1) (0, 1) = (1 - αB) * xA / 2 := by rw [← hA_sym_r 1 1, h01_11]
  have h01_00 : w (0, 1) (0, 0) = (1 + αA) * xB / 2 := by rw [← hB_sym_r 0 0, h00_01]
  have h11_10 : w (1, 1) (1, 0) = (1 - αA) * xB / 2 := by rw [← hB_sym_r 1 1, h10_11]
  have h01_10 : w (0, 1) (1, 0) = xAB := by rw [← hB_sym_r 0 1]
  have h10_01 : w (1, 0) (0, 1) = xAB := by rw [← hA_sym_r 0 1]
  have h11_00 : w (1, 1) (0, 0) = xAB := by rw [← hA_sym_r 1 0, ← hB_sym_r 0 1]
  have hDet : xAB ≠ xA * xB := by
    intro hEq
    have hProd : ω.matrix = reducedA ω.matrix ⊗ₖ reducedB ω.matrix := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.kroneckerMap_apply, reducedA, reducedB, Fin.sum_univ_two, hw]
      norm_cast
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp only [Fin.zero_eta, Fin.mk_one] <;>
        (try rw [h00_00]) <;> (try rw [h01_01]) <;> (try rw [h10_10]) <;> (try rw [h11_11]) <;>
        (try rw [h00_10]) <;> (try rw [h01_11]) <;> (try rw [h00_01]) <;> (try rw [h10_11]) <;>
        (try rw [h10_00]) <;> (try rw [h11_01]) <;> (try rw [h01_00]) <;> (try rw [h11_10]) <;>
        (try rw [h01_10]) <;> (try rw [h10_01]) <;> (try rw [h11_00]) <;>
        (try rw [show w (0, 0) (1, 1) = xAB from rfl]) <;>
        (try rw [hEq]) <;>
        ring
    have hLe1 : Module.finrank ℂ (sliceSubspaceA ω.matrix) ≤ 1 := by
      have hSub : sliceSubspaceA ω.matrix ≤ Submodule.span ℂ ({reducedA ω.matrix} : Set (CMatrix Qubit Qubit)) := by
        rintro _ ⟨O, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨∑ b1 : Qubit, ∑ b2 : Qubit, reducedB ω.matrix b1 b2 * O b2 b1, ?_⟩
        ext a1 a2
        simp only [sliceALinear, LinearMap.coe_mk, AddHom.coe_mk, sliceA]
        conv_rhs => rw [hProd]
        simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
        ring
      calc Module.finrank ℂ (sliceSubspaceA ω.matrix)
          ≤ Module.finrank ℂ (Submodule.span ℂ ({reducedA ω.matrix} : Set (CMatrix Qubit Qubit))) :=
            Submodule.finrank_mono hSub
        _ ≤ 1 := by
            have hCard : Fintype.card ({reducedA ω.matrix} : Set (CMatrix Qubit Qubit)) = 1 := by simp
            simpa [hCard] using finrank_span_le_card ({reducedA ω.matrix} : Set (CMatrix Qubit Qubit))
    omega
  set zM : ℂ := ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
      star (uY 1 a1) * star (uY 0 b1) * ω.matrix (a1, b1) (a2, b2) * uY 0 a2 * uY 1 b2
  set zP : ℂ := ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
      star (uY 0 a1) * star (uY 0 b1) * ω.matrix (a1, b1) (a2, b2) * uY 1 a2 * uY 1 b2
  have hinv_r : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    rw [inv_eq_one_div, div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num),
      one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsr4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hzM_eq : zM = (((αA * αB / 4 + xAB : ℝ) : ℂ) +
      ((-(αA * xB / 2) + αB * xA / 2 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [zM, Fin.sum_univ_two, hw,
        h00_00, h01_01, h10_10, h11_11, h00_10, h01_11, h00_01, h10_11,
        h10_00, h11_01, h01_00, h11_10, h01_10, h10_01, h11_00,
        show w (0, 0) (1, 1) = xAB from rfl, uY]
      simp [Complex.add_re, Complex.mul_re, Complex.mul_im, hinv_r]
      linear_combination (αA * αB / 16 + xAB / 4) * hsr4
    · simp only [zM, Fin.sum_univ_two, hw,
        h00_00, h01_01, h10_10, h11_11, h00_10, h01_11, h00_01, h10_11,
        h10_00, h11_01, h01_00, h11_10, h01_10, h10_01, h11_00,
        show w (0, 0) (1, 1) = xAB from rfl, uY]
      simp [Complex.add_im, Complex.mul_re, Complex.mul_im, hinv_r]
      linear_combination (-αA * xB / 8 + αB * xA / 8) * hsr4
  have hzP_eq : zP = (((αA * αB / 4 - xAB : ℝ) : ℂ) +
      ((-(αA * xB / 2) - αB * xA / 2 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [zP, Fin.sum_univ_two, hw,
        h00_00, h01_01, h10_10, h11_11, h00_10, h01_11, h00_01, h10_11,
        h10_00, h11_01, h01_00, h11_10, h01_10, h10_01, h11_00,
        show w (0, 0) (1, 1) = xAB from rfl, uY]
      simp [Complex.add_re, Complex.mul_re, Complex.mul_im, hinv_r]
      linear_combination (αA * αB / 16 - xAB / 4) * hsr4
    · simp only [zP, Fin.sum_univ_two, hw,
        h00_00, h01_01, h10_10, h11_11, h00_10, h01_11, h00_01, h10_11,
        h10_00, h11_01, h01_00, h11_10, h01_10, h10_01, h11_00,
        show w (0, 0) (1, 1) = xAB from rfl, uY]
      simp [Complex.add_im, Complex.mul_re, Complex.mul_im, hinv_r]
      linear_combination (-αA * xB / 8 - αB * xA / 8) * hsr4
  intro hNormEq
  have hSqEq : ‖zM‖ ^ 2 = ‖zP‖ ^ 2 := by rw [hNormEq]
  have hNS : ∀ a b : ℝ, ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [hzM_eq, hzP_eq, hNS, hNS] at hSqEq
  have hDiff : αA * αB * (xAB - xA * xB) = 0 := by linarith [hSqEq]
  have hABpos : αA * αB ≠ 0 := (mul_pos hαA0 hαB0).ne'
  have hx : xAB - xA * xB = 0 := (mul_eq_zero.mp hDiff).resolve_left hABpos
  exact hDet (sub_eq_zero.mp hx)

end Rank2TypeIICore

/-! ### Section 3E: Type-(II, II) Gate Structural Helpers & `¬hasB` / `¬hasA` Closure -/

section Rank2TypeIIHelpers

lemma unit_phase_star_mul_self {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  simp

lemma unit_phase_mul_star_self {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm]; exact unit_phase_star_mul_self hz

lemma unit_phase_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h; rw [h, norm_zero] at hz; norm_num at hz

/-- From unit-norm `z00, z10, z01, z11` with `z00 * star z01 + z10 * star z11 = 0`,
also `star z00 * z10 + star z01 * z11 = 0`! -/
lemma phase_orth_dual {z00 z10 z01 z11 : ℂ}
    (h00 : ‖z00‖ = 1) (h11 : ‖z11‖ = 1)
    (hOrth : z00 * star z01 + z10 * star z11 = 0) :
    star z00 * z10 + star z01 * z11 = 0 := by
  have h1 : (star z00 * z11) * (z00 * star z01 + z10 * star z11) = 0 := by rw [hOrth, mul_zero]
  have hs00 := unit_phase_star_mul_self h00
  have hs11 := unit_phase_mul_star_self h11
  have h2 : (star z00 * z11) * (z00 * star z01 + z10 * star z11) =
      star z01 * z11 + star z00 * z10 := by
    calc (star z00 * z11) * (z00 * star z01 + z10 * star z11)
        = (star z00 * z00) * (star z01 * z11) + (z11 * star z11) * (star z00 * z10) := by ring
      _ = star z01 * z11 + star z00 * z10 := by rw [hs00, hs11, one_mul, one_mul]
  linear_combination h1 - h2

lemma uY_ne_zero (s a : Qubit) : uY s a ≠ 0 := by
  fin_cases s <;> fin_cases a <;> simp [uY, Complex.I_ne_zero]

lemma isTypeIIPairCol_partner {M : Type*} [DecidableEq M]
    {g : CMatrix (Qubit × M) (Qubit × M)} {i j k0 k1 : M} {sA tA : Qubit} {z00 z10 z01 z11 : ℂ}
    (hji : j ≠ i) (hk : k0 ≠ k1)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hOrth : z00 * star z01 + z10 * star z11 = 0)
    (hgi : ∀ a c m, g (c, m) (a, i) =
      uY sA c * (if m = k0 then z00 * star (uY tA a)
                 else if m = k1 then z10 * star (uY (1 - tA) a) else 0))
    (hgj : ∀ a c m, g (c, m) (a, j) =
      uY (1 - sA) c * (if m = k0 then z01 * star (uY tA a)
                       else if m = k1 then z11 * star (uY (1 - tA) a) else 0))
    (hR0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = i ∨ i' = j)
    (hR1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = i ∨ i' = j) :
    IsTypeIIPairCol g j := by
  have hs : 1 - (1 - sA) = sA := by fin_cases sA <;> decide
  refine ⟨i, k0, k1, 1 - sA, tA, z01, z11, z00, z10, hji.symm, hk, hz01, hz11, hz00, hz10, ?_,
    hgj, ?_, fun a c i' h => (hR0 a c i' h).symm, fun a c i' h => (hR1 a c i' h).symm⟩
  · have h := congrArg star hOrth
    simp only [star_add, star_mul', star_star, star_zero] at h
    linear_combination h
  · intro a c m; rw [hs]; exact hgi a c m

lemma isTypeIIPairCol_conjTranspose {M : Type*} [DecidableEq M]
    {g : CMatrix (Qubit × M) (Qubit × M)} {i j k0 k1 : M} {sA tA : Qubit} {z00 z10 z01 z11 : ℂ}
    (hji : j ≠ i) (hk : k0 ≠ k1)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hOrth : z00 * star z01 + z10 * star z11 = 0)
    (hgi : ∀ a c m, g (c, m) (a, i) =
      uY sA c * (if m = k0 then z00 * star (uY tA a)
                 else if m = k1 then z10 * star (uY (1 - tA) a) else 0))
    (hgj : ∀ a c m, g (c, m) (a, j) =
      uY (1 - sA) c * (if m = k0 then z01 * star (uY tA a)
                       else if m = k1 then z11 * star (uY (1 - tA) a) else 0))
    (hR0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = i ∨ i' = j)
    (hR1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = i ∨ i' = j) :
    IsTypeIIPairCol gᴴ k0 ∧ IsTypeIIPairCol gᴴ k1 := by
  have hDual := phase_orth_dual hz00 hz11 hOrth
  have hgH0 : ∀ c a m, gᴴ (a, m) (c, k0) =
      uY tA a * (if m = i then star z00 * star (uY sA c)
                 else if m = j then star z01 * star (uY (1 - sA) c) else 0) := by
    intro c a m
    rw [Matrix.conjTranspose_apply]
    by_cases hmi : m = i
    · subst hmi; rw [if_pos rfl, hgi a c k0, if_pos rfl]; simp [star_mul']; ring
    · rw [if_neg hmi]
      by_cases hmj : m = j
      · subst hmj; rw [if_pos rfl, hgj a c k0, if_pos rfl]; simp [star_mul']; ring
      · rw [if_neg hmj, mul_zero]
        by_contra hne
        have hnz : g (c, k0) (a, m) ≠ 0 := fun hz => hne (by simp [hz])
        rcases hR0 a c m hnz with rfl | rfl
        · exact hmi rfl
        · exact hmj rfl
  have hgH1 : ∀ c a m, gᴴ (a, m) (c, k1) =
      uY (1 - tA) a * (if m = i then star z10 * star (uY sA c)
                       else if m = j then star z11 * star (uY (1 - sA) c) else 0) := by
    intro c a m
    rw [Matrix.conjTranspose_apply]
    by_cases hmi : m = i
    · subst hmi; rw [if_pos rfl, hgi a c k1, if_neg hk.symm, if_pos rfl]; simp [star_mul']; ring
    · rw [if_neg hmi]
      by_cases hmj : m = j
      · subst hmj; rw [if_pos rfl, hgj a c k1, if_neg hk.symm, if_pos rfl]; simp [star_mul']; ring
      · rw [if_neg hmj, mul_zero]
        by_contra hne
        have hnz : g (c, k1) (a, m) ≠ 0 := fun hz => hne (by simp [hz])
        rcases hR1 a c m hnz with rfl | rfl
        · exact hmi rfl
        · exact hmj rfl
  have hRi : ∀ c a k', gᴴ (a, i) (c, k') ≠ 0 → k' = k0 ∨ k' = k1 := by
    intro c a k' hne
    rw [Matrix.conjTranspose_apply, hgi a c k'] at hne
    by_cases h0 : k' = k0
    · exact Or.inl h0
    · by_cases h1 : k' = k1
      · exact Or.inr h1
      · exfalso; simp [h0, h1] at hne
  have hRj : ∀ c a k', gᴴ (a, j) (c, k') ≠ 0 → k' = k0 ∨ k' = k1 := by
    intro c a k' hne
    rw [Matrix.conjTranspose_apply, hgj a c k'] at hne
    by_cases h0 : k' = k0
    · exact Or.inl h0
    · by_cases h1 : k' = k1
      · exact Or.inr h1
      · exfalso; simp [h0, h1] at hne
  have h0 : IsTypeIIPairCol gᴴ k0 :=
    ⟨k1, i, j, tA, sA, star z00, star z01, star z10, star z11, hk.symm, hji.symm,
      by simp [hz00], by simp [hz01], by simp [hz10], by simp [hz11],
      by simpa [star_star] using hDual, hgH0, hgH1, hRi, hRj⟩
  exact ⟨h0, isTypeIIPairCol_partner hk.symm hji.symm (by simp [hz00]) (by simp [hz01])
    (by simp [hz10]) (by simp [hz11]) (by simpa [star_star] using hDual) hgH0 hgH1 hRi hRj⟩

lemma isMonomialCol_conjTranspose {M : Type*} [Fintype M] [DecidableEq M]
    {g : CMatrix (Qubit × M) (Qubit × M)} (hg2 : g * gᴴ = 1)
    {i m' : M} {U : CMatrix Qubit Qubit}
    (hU2 : U * Uᴴ = 1)
    (hCol : ∀ a c m, g (c, m) (a, i) = if m = m' then U c a else 0) :
    ∀ a c m, gᴴ (c, m) (a, m') = if m = i then Uᴴ c a else 0 := by
  intro a c m
  by_cases hmi : m = i
  · subst hmi; rw [if_pos rfl, Matrix.conjTranspose_apply, hCol c a m', if_pos rfl,
      Matrix.conjTranspose_apply]
  · rw [if_neg hmi, Matrix.conjTranspose_apply]
    have hSum : ∑ k : Qubit, g (a, m') (k, i) * star (g (a, m') (k, i)) = 1 := by
      have h := congrFun (congrFun hU2 a) a
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
      simpa [hCol] using h
    have hRow := congrFun (congrFun hg2 (a, m')) (a, m')
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fintype.sum_prod_type] at hRow
    rw [Finset.sum_comm] at hRow
    have hRe := congrArg Complex.re hRow
    have hSumRe := congrArg Complex.re hSum
    simp only [Complex.re_sum, Complex.one_re] at hRe hSumRe
    have hNonneg : ∀ m'' : M, 0 ≤ ∑ k : Qubit, (g (a, m') (k, m'') * star (g (a, m') (k, m''))).re := by
      intro m''
      apply Finset.sum_nonneg
      intro k _
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have hSplit : (∑ k : Qubit, (g (a, m') (k, i) * star (g (a, m') (k, i))).re) +
        (∑ k : Qubit, (g (a, m') (k, m) * star (g (a, m') (k, m))).re) ≤ 1 := by
      rw [← hRe]
      have hPair := Finset.sum_pair (f := fun m'' : M => ∑ k : Qubit, (g (a, m') (k, m'') * star (g (a, m') (k, m''))).re) (Ne.symm hmi)
      rw [← hPair]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hNonneg x)
    have hEq0 : ∑ k : Qubit, (g (a, m') (k, m) * star (g (a, m') (k, m))).re = 0 := by
      have h0 := hNonneg m
      linarith [hSumRe, hSplit]
    have hTerm : (g (a, m') (c, m) * star (g (a, m') (c, m))).re = 0 := by
      have hle : (g (a, m') (c, m) * star (g (a, m') (c, m))).re ≤
          ∑ k : Qubit, (g (a, m') (k, m) * star (g (a, m') (k, m))).re :=
        Finset.single_le_sum (f := fun k : Qubit => (g (a, m') (k, m) * star (g (a, m') (k, m))).re)
          (fun k _ => by dsimp only; rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _)
          (Finset.mem_univ c)
      have hge : 0 ≤ (g (a, m') (c, m) * star (g (a, m') (c, m))).re := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
      linarith
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hTerm
    simp [hTerm]

/-- **3-Line Scalar Rigidity from Equal `uY`-Offdiagonal Conjugation:**
If two unitaries `U, Uy` satisfy `U |uY s⟩⟨uY (1-s)| Uᴴ = Uy |uY s⟩⟨uY (1-s)| Uyᴴ`,
then `∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Uy = ζ • U`! -/
lemma unitary_eq_scalar_of_conj_uY_offdiag {U Uy : CMatrix Qubit Qubit}
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (hUy1 : Uyᴴ * Uy = 1) (hUy2 : Uy * Uyᴴ = 1)
    (s : Qubit)
    (hEq : U * Matrix.vecMulVec (uY s) (star (uY (1 - s))) * Uᴴ =
           Uy * Matrix.vecMulVec (uY s) (star (uY (1 - s))) * Uyᴴ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Uy = ζ • U := by
  let M : CMatrix Qubit Qubit := Uyᴴ * U
  have hM1 : Mᴴ * M = 1 := by
    calc Mᴴ * M = Uᴴ * (Uy * Uyᴴ) * U := by simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hUy2, Matrix.mul_one, hU1]
  have hM2 : M * Mᴴ = 1 := by
    calc M * Mᴴ = Uyᴴ * (U * Uᴴ) * Uy := by simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hU2, Matrix.mul_one, hUy1]
  let P : CMatrix Qubit Qubit := Matrix.vecMulVec (uY s) (star (uY (1 - s)))
  have hComm : M * P = P * M := by
    calc M * P = Uyᴴ * (U * P * Uᴴ) * U := by
          simp only [M, Matrix.mul_assoc]; rw [hU1, Matrix.mul_one]
      _ = Uyᴴ * (Uy * P * Uyᴴ) * U := by rw [hEq]
      _ = (Uyᴴ * Uy) * P * (Uyᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = P * M := by rw [hUy1, Matrix.one_mul]
  have hP_mul : ∀ v : Qubit → ℂ, P.mulVec v = vecIP (uY (1 - s)) v • uY s := by
    intro v; ext a
    simp only [P, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
      Pi.smul_apply, smul_eq_mul, vecIP, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  have h1s_ne : (1 - s) ≠ s := by fin_cases s <;> decide
  have hMP_s : M.mulVec (uY s) = vecIP (uY (1 - s)) (M.mulVec (uY (1 - s))) • uY s := by
    have h := congrArg (fun X => X.mulVec (uY (1 - s))) hComm
    simp only [← Matrix.mulVec_mulVec, hP_mul, vecIP_uY, ite_true, one_smul] at h
    exact h
  let η : ℂ := vecIP (uY (1 - s)) (M.mulVec (uY (1 - s)))
  have hMs : M.mulVec (uY s) = η • uY s := hMP_s
  have hM_norm : ∀ v : Qubit → ℂ, vecIP (M.mulVec v) (M.mulVec v) = vecIP v v := by
    intro v
    have h1 : vecIP (M.mulVec v) (M.mulVec v) = vecIP v ((Mᴴ * M).mulVec v) := by
      simp only [vecIP, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, star_add, star_mul']; ring
    rw [h1, hM1, Matrix.one_mulVec]
  have hη_norm : ‖η‖ = 1 := by
    have h := hM_norm (uY s)
    rw [hMs] at h
    have h1 : vecIP (η • uY s) (η • uY s) = (star η * η) * vecIP (uY s) (uY s) := by
      simp only [vecIP, Pi.smul_apply, smul_eq_mul, star_mul', Fin.sum_univ_two]; ring
    rw [h1, vecIP_uY, if_pos rfl, mul_one] at h
    have hr := congrArg Complex.re h
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, Complex.one_re] at hr
    nlinarith [norm_nonneg η]
  have hM_orth : vecIP (uY s) (M.mulVec (uY (1 - s))) = 0 := by
    have h1 : vecIP (M.mulVec (uY s)) (M.mulVec (uY (1 - s))) = vecIP (uY s) (uY (1 - s)) := by
      have h2 : vecIP (M.mulVec (uY s)) (M.mulVec (uY (1 - s))) =
          vecIP (uY s) ((Mᴴ * M).mulVec (uY (1 - s))) := by
        simp only [vecIP, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, star_add, star_mul']; ring
      rw [h2, hM1, Matrix.one_mulVec]
    rw [hMs, vecIP_uY, if_neg h1s_ne.symm] at h1
    have h3 : vecIP (η • uY s) (M.mulVec (uY (1 - s))) =
        star η * vecIP (uY s) (M.mulVec (uY (1 - s))) := by
      simp only [vecIP, Pi.smul_apply, smul_eq_mul, star_mul', Fin.sum_univ_two]; ring
    rw [h3] at h1
    exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (unit_phase_ne_zero hη_norm))
  have hM1s : M.mulVec (uY (1 - s)) = η • uY (1 - s) := by
    -- Expand `M.mulVec (uY (1 - s))` in the orthonormal basis `{uY s, uY (1 - s)}`!
    have hExp : ∀ v : Qubit → ℂ, v = vecIP (uY s) v • uY s + vecIP (uY (1 - s)) v • uY (1 - s) := by
      intro v; ext a
      have hr2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      fin_cases s <;> fin_cases a <;> simp [vecIP, uY, Fin.sum_univ_two]
      · linear_combination -2 * v 0 * hr2
      · linear_combination -2 * v 1 * hr2 + 2 * v 1 * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * Complex.I_sq
      · linear_combination -2 * v 0 * hr2
      · linear_combination -2 * v 1 * hr2 + 2 * v 1 * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * Complex.I_sq
    rw [hExp (M.mulVec (uY (1 - s))), hM_orth, zero_smul, zero_add]
  have hM_scal : M = η • (1 : CMatrix Qubit Qubit) := by
    have hVec : ∀ v : Qubit → ℂ, M.mulVec v = (η • (1 : CMatrix Qubit Qubit)).mulVec v := by
      intro v
      have hExp : v = vecIP (uY s) v • uY s + vecIP (uY (1 - s)) v • uY (1 - s) := by
        ext a
        have hr2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        fin_cases s <;> fin_cases a <;> simp [vecIP, uY, Fin.sum_univ_two]
        · linear_combination -2 * v 0 * hr2
        · linear_combination -2 * v 1 * hr2 + 2 * v 1 * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * Complex.I_sq
        · linear_combination -2 * v 0 * hr2
        · linear_combination -2 * v 1 * hr2 + 2 * v 1 * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * Complex.I_sq
      conv_lhs => rw [hExp]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMs, hM1s]
      ext a
      have hEa := congrFun hExp a
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hEa ⊢
      rw [hEa]; ring
    ext a b
    have h := congrFun (hVec (fun x => if x = b then 1 else 0)) a
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.sum_univ_two] at h ⊢
    fin_cases b <;> simpa [Matrix.one_apply] using h
  refine ⟨star η, by simp [hη_norm], ?_⟩
  have h1 : Uy = U * Mᴴ := by
    calc Uy = Uy * (M * Mᴴ) := by rw [hM2, Matrix.mul_one]
      _ = (Uy * Uyᴴ) * U * Mᴴ := by simp only [M, Matrix.mul_assoc]
      _ = U * Mᴴ := by rw [hUy2, Matrix.one_mul]
  rw [h1, hM_scal, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul,
    Matrix.mul_one]

/-- **Pure-2A Block Witness (`Pure2A W x`):**
`W` maps a 2-column block `{r0, r1}` onto a 2-row block `{x, y}` (`x ≠ y`, `r0 ≠ r1`)
with pure `Y`-output `|uY sA⟩` (from `r0`) and `|uY (1-sA)⟩` (from `r1`), and unitaries `UBx, UBy` on `B`. -/
def Pure2A {M : Type*} [DecidableEq M]
    (W : CMatrix (Whole M) (Whole M)) (x : M) : Prop :=
  ∃ (y r0 r1 : M) (sA tA : Qubit) (UBx UBy : CMatrix Qubit Qubit) (z00 z10 z01 z11 : ℂ),
    y ≠ x ∧ r0 ≠ r1 ∧
    ‖z00‖ = 1 ∧ ‖z10‖ = 1 ∧ ‖z01‖ = 1 ∧ ‖z11‖ = 1 ∧
    z00 * star z01 + z10 * star z11 = 0 ∧
    UBxᴴ * UBx = 1 ∧ UBx * UBxᴴ = 1 ∧ UByᴴ * UBy = 1 ∧ UBy * UByᴴ = 1 ∧
    (∀ a b c d m, W ((c, d), m) ((a, b), r0) =
      uY sA c * (if m = x then z00 * star (uY tA a) * UBx d b
                 else if m = y then z10 * star (uY (1 - tA) a) * UBy d b else 0)) ∧
    (∀ a b c d m, W ((c, d), m) ((a, b), r1) =
      uY (1 - sA) c * (if m = x then z01 * star (uY tA a) * UBx d b
                       else if m = y then z11 * star (uY (1 - tA) a) * UBy d b else 0)) ∧
    (∀ a b c d r, W ((c, d), x) ((a, b), r) ≠ 0 → r = r0 ∨ r = r1) ∧
    (∀ a b c d r, W ((c, d), y) ((a, b), r) ≠ 0 → r = r0 ∨ r = r1)

/-- Base case: `IsTypeIIPairCol g x` gives `Pure2A (localLiftA gᴴ) x` (with `UBx = UBy = 1`)! -/
lemma pure2A_of_isTypeIIPairCol_adj {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))} {x : Qubit × B}
    (hPair : IsTypeIIPairCol g x) :
    Pure2A (localLiftA gᴴ) x := by
  obtain ⟨y, k0, k1, sA, tA, z00, z10, z01, z11, hyx, hk, hz00, hz10, hz01, hz11,
    hOrth, hgx, hgy, hR0, hR1⟩ := hPair
  have hDual := phase_orth_dual hz00 hz11 hOrth
  refine ⟨y, k0, k1, tA, sA, 1, 1, star z00, star z01, star z10, star z11,
    hyx, hk, by simp [hz00], by simp [hz01], by simp [hz10], by simp [hz11],
    by simpa [star_star] using hDual, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro a b c d m
    rw [localLiftA_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
    by_cases hbd : d = b
    · subst hbd; simp only [ite_true, mul_one]
      by_cases hmx : m = x
      · subst hmx; rw [if_pos rfl, hgx c a k0, if_pos rfl]; simp [star_mul']; ring
      · rw [if_neg hmx]
        by_cases hmy : m = y
        · subst hmy; rw [if_pos rfl, hgy c a k0, if_pos rfl]; simp [star_mul']; ring
        · rw [if_neg hmy, mul_zero]
          by_contra hne
          have hnz : g (a, k0) (c, m) ≠ 0 := fun hz => hne (by rw [hz, star_zero, mul_zero])
          rcases hR0 c a m hnz with rfl | rfl
          · exact hmx rfl
          · exact hmy rfl
    · simp [hbd]
  · intro a b c d m
    rw [localLiftA_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
    by_cases hbd : d = b
    · subst hbd; simp only [ite_true, mul_one]
      by_cases hmx : m = x
      · subst hmx; rw [if_pos rfl, hgx c a k1, if_neg hk.symm, if_pos rfl]; simp [star_mul']; ring
      · rw [if_neg hmx]
        by_cases hmy : m = y
        · subst hmy; rw [if_pos rfl, hgy c a k1, if_neg hk.symm, if_pos rfl]; simp [star_mul']; ring
        · rw [if_neg hmy, mul_zero]
          by_contra hne
          have hnz : g (a, k1) (c, m) ≠ 0 := fun hz => hne (by rw [hz, star_zero, mul_zero])
          rcases hR1 c a m hnz with rfl | rfl
          · exact hmx rfl
          · exact hmy rfl
    · simp [hbd]
  · intro a b c d r hne
    rw [localLiftA_apply] at hne
    simp only [Matrix.conjTranspose_apply] at hne
    split_ifs at hne with hbd
    · rw [hgx c a r] at hne
      by_cases h0' : r = k0
      · exact Or.inl h0'
      · by_cases h1' : r = k1
        · exact Or.inr h1'
        · exfalso; simp [h0', h1'] at hne
    · exact (hne (zero_mul _)).elim
  · intro a b c d r hne
    rw [localLiftA_apply] at hne
    simp only [Matrix.conjTranspose_apply] at hne
    split_ifs at hne with hbd
    · rw [hgy c a r] at hne
      by_cases h0' : r = k0
      · exact Or.inl h0'
      · by_cases h1' : r = k1
        · exact Or.inr h1'
        · exfalso; simp [h0', h1'] at hne
    · exact (hne (zero_mul _)).elim

/-- Base case (forward): `IsTypeIIPairCol g x` with outputs `k0, k1` gives `Pure2A (localLiftA g) k0`
AND `Pure2A (localLiftA g) k1`! -/
lemma pure2A_of_isTypeIIPairCol_outputs {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))} {x : Qubit × B}
    (hPair : IsTypeIIPairCol g x) :
    ∀ k : Qubit × B, (∃ a c : Qubit, g (c, k) (a, x) ≠ 0) → Pure2A (localLiftA g) k := by
  obtain ⟨y, k0, k1, sA, tA, z00, z10, z01, z11, hyx, hk, hz00, hz10, hz01, hz11,
    hOrth, hgx, hgy, hR0, hR1⟩ := hPair
  intro k ⟨a, c, hne⟩
  have hk01 : k = k0 ∨ k = k1 := by
    rw [hgx a c k] at hne
    by_cases h0 : k = k0
    · exact Or.inl h0
    · by_cases h1 : k = k1
      · exact Or.inr h1
      · exfalso; simp [h0, h1] at hne
  have hAdj := isTypeIIPairCol_conjTranspose hyx hk hz00 hz10 hz01 hz11 hOrth hgx hgy hR0 hR1
  have hG : localLiftA g = localLiftA (gᴴ)ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
  rw [hG]
  rcases hk01 with rfl | rfl
  · exact pure2A_of_isTypeIIPairCol_adj hAdj.1
  · exact pure2A_of_isTypeIIPairCol_adj hAdj.2

/-- Helper: `Pure2A` is symmetric in `(x, y)` (swapping `x ↔ y` and `tA ↔ 1 - tA`). -/
lemma pure2A_symm {M : Type*} [DecidableEq M]
    {W : CMatrix (Whole M) (Whole M)} {x y r0 r1 : M} {sA tA : Qubit}
    {UBx UBy : CMatrix Qubit Qubit} {z00 z10 z01 z11 : ℂ}
    (hyx : y ≠ x) (hr01 : r0 ≠ r1)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hOrth : z00 * star z01 + z10 * star z11 = 0)
    (hUBx1 : UBxᴴ * UBx = 1) (hUBx2 : UBx * UBxᴴ = 1)
    (hUBy1 : UByᴴ * UBy = 1) (hUBy2 : UBy * UByᴴ = 1)
    (hW0 : ∀ a b c d m, W ((c, d), m) ((a, b), r0) =
      uY sA c * (if m = x then z00 * star (uY tA a) * UBx d b
                 else if m = y then z10 * star (uY (1 - tA) a) * UBy d b else 0))
    (hW1 : ∀ a b c d m, W ((c, d), m) ((a, b), r1) =
      uY (1 - sA) c * (if m = x then z01 * star (uY tA a) * UBx d b
                       else if m = y then z11 * star (uY (1 - tA) a) * UBy d b else 0))
    (hRx : ∀ a b c d r, W ((c, d), x) ((a, b), r) ≠ 0 → r = r0 ∨ r = r1)
    (hRy : ∀ a b c d r, W ((c, d), y) ((a, b), r) ≠ 0 → r = r0 ∨ r = r1) :
    Pure2A W y := by
  have ht : 1 - (1 - tA) = tA := by fin_cases tA <;> decide
  refine ⟨x, r0, r1, sA, 1 - tA, UBy, UBx, z10, z00, z11, z01,
    hyx.symm, hr01, hz10, hz00, hz11, hz01, by linear_combination hOrth,
    hUBy1, hUBy2, hUBx1, hUBx2, ?_, ?_, hRy, hRx⟩
  · intro a b c d m
    rw [hW0 a b c d m, ht]
    by_cases hmy : m = y
    · subst hmy; rw [if_neg hyx, if_pos rfl, if_pos rfl]
    · by_cases hmx : m = x
      · subst hmx; rw [if_pos rfl, if_neg hyx.symm, if_pos rfl]
      · rw [if_neg hmx, if_neg hmy, if_neg hmy, if_neg hmx]
  · intro a b c d m
    rw [hW1 a b c d m, ht]
    by_cases hmy : m = y
    · subst hmy; rw [if_neg hyx, if_pos rfl, if_pos rfl]
    · by_cases hmx : m = x
      · subst hmx; rw [if_pos rfl, if_neg hyx.symm, if_pos rfl]
      · rw [if_neg hmx, if_neg hmy, if_neg hmy, if_neg hmx]

/-- **Helper (`pure2A_b_diag_rel`):**
For any `W ∈ ctx.G` with `Pure2A W x` in a Type-(II, II) `QuantumContext`,
`UBx * reducedB ω * UBxᴴ = UBy * reducedB ω * UByᴴ`! -/
lemma pure2A_b_conj_eq {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hDiagA : ∀ s b1 b2 : Qubit,
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY s a2 =
        (2 : ℂ)⁻¹ * reducedB ctx.ω.matrix b1 b2)
    {W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))} (hW : W ∈ ctx.G)
    {x y r0 r1 : Qubit × B} {sA tA : Qubit}
    {UBx UBy : CMatrix Qubit Qubit} {z00 z10 z01 z11 : ℂ}
    (hyx : y ≠ x) (hr01 : r0 ≠ r1)
    (hz00 : ‖z00‖ = 1) (hz01 : ‖z01‖ = 1)
    (hOrth : z00 * star z01 + z10 * star z11 = 0)
    (hW0 : ∀ a b c d m, W ((c, d), m) ((a, b), r0) =
      uY sA c * (if m = x then z00 * star (uY tA a) * UBx d b
                 else if m = y then z10 * star (uY (1 - tA) a) * UBy d b else 0))
    (hW1 : ∀ a b c d m, W ((c, d), m) ((a, b), r1) =
      uY (1 - sA) c * (if m = x then z01 * star (uY tA a) * UBx d b
                       else if m = y then z11 * star (uY (1 - tA) a) * UBy d b else 0)) :
    UBx * reducedB ctx.ω.matrix * UBxᴴ = UBy * reducedB ctx.ω.matrix * UByᴴ := by
  have hAnn := b1_annihilates_matter ctx hB1 W hW r0 r1 hr01
  ext d1 d2
  have h0 := congrFun (congrFun hAnn (0, d1)) (0, d2)
  simp only [partialTraceRight, Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, matUnit] at h0
  have hInner : ∀ m : Qubit × B,
      ∑ p2 : Whole (Qubit × B),
        (∑ p1 : Whole (Qubit × B),
          W ((0, d1), m) p1 * (ctx.ω.matrix p1.1 p2.1 * if p1.2 = r0 ∧ p2.2 = r1 then 1 else 0)) *
        star (W ((0, d2), m) p2) =
      ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
        W ((0, d1), m) ((a1, b1), r0) * ctx.ω.matrix (a1, b1) (a2, b2) * star (W ((0, d2), m) ((a2, b2), r1)) := by
    intro m
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r1]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r0]
      · rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b1 _ => by simp only [ite_true, and_self, mul_one]
      · intro r _ hr; apply Finset.sum_eq_zero; intro q _; simp [hr]
      · intro h; exact (h (Finset.mem_univ r0)).elim
    · intro r _ hr; apply Finset.sum_eq_zero; intro q _
      have hZ : ∑ p1 : Whole (Qubit × B),
          W ((0, d1), m) p1 * (ctx.ω.matrix p1.1 q * if p1.2 = r0 ∧ r = r1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun p1 _ => by simp [hr]
      rw [hZ, zero_mul]
    · intro h; exact (h (Finset.mem_univ r1)).elim
  simp_rw [hInner] at h0
  rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Qubit × B))),
    Finset.sum_pair hyx.symm] at h0
  · have hTerm : ∀ (m : Qubit × B) (t : Qubit) (U : CMatrix Qubit Qubit) (z0 z1 : ℂ),
        (∀ a b d, W ((0, d), m) ((a, b), r0) = uY sA 0 * (z0 * star (uY t a) * U d b)) →
        (∀ a b d, W ((0, d), m) ((a, b), r1) = uY (1 - sA) 0 * (z1 * star (uY t a) * U d b)) →
        (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
          W ((0, d1), m) ((a1, b1), r0) * ctx.ω.matrix (a1, b1) (a2, b2) *
            star (W ((0, d2), m) ((a2, b2), r1))) =
        (uY sA 0 * star (uY (1 - sA) 0) * (z0 * star z1) * (2 : ℂ)⁻¹) *
          (U * reducedB ctx.ω.matrix * Uᴴ) d1 d2 := by
      intro m t U z0 z1 h0m h1m
      simp_rw [h0m, h1m]
      have hReord : (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
          uY sA 0 * (z0 * star (uY t a1) * U d1 b1) * ctx.ω.matrix (a1, b1) (a2, b2) *
            star (uY (1 - sA) 0 * (z1 * star (uY t a2) * U d2 b2))) =
          (uY sA 0 * star (uY (1 - sA) 0) * (z0 * star z1)) *
          ∑ b1 : Qubit, ∑ b2 : Qubit, U d1 b1 *
            (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY t a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY t a2) *
            star (U d2 b2) := by
        simp only [Fin.sum_univ_two, star_mul', star_star]; ring
      rw [hReord]
      simp_rw [hDiagA t]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      ring
    have hX := hTerm x tA UBx z00 z01
      (fun a b d => by rw [hW0 a b 0 d x, if_pos rfl])
      (fun a b d => by rw [hW1 a b 0 d x, if_pos rfl])
    have hY := hTerm y (1 - tA) UBy z10 z11
      (fun a b d => by rw [hW0 a b 0 d y, if_neg hyx, if_pos rfl])
      (fun a b d => by rw [hW1 a b 0 d y, if_neg hyx, if_pos rfl])
    rw [hX, hY] at h0
    have hz10_eq : z10 * star z11 = -(z00 * star z01) := by linear_combination hOrth
    rw [hz10_eq] at h0
    have hFac : (uY sA 0 * star (uY (1 - sA) 0) * (z00 * star z01) * (2 : ℂ)⁻¹) *
        ((UBx * reducedB ctx.ω.matrix * UBxᴴ) d1 d2 -
         (UBy * reducedB ctx.ω.matrix * UByᴴ) d1 d2) = 0 := by
      linear_combination h0
    have hPre : uY sA 0 * star (uY (1 - sA) 0) * (z00 * star z01) * (2 : ℂ)⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (uY_ne_zero sA 0)
        (star_ne_zero.mpr (uY_ne_zero (1 - sA) 0)))
        (mul_ne_zero (unit_phase_ne_zero hz00) (star_ne_zero.mpr (unit_phase_ne_zero hz01))))
        (by norm_num)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left hPre)
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    apply Finset.sum_eq_zero; intro a2 _
    apply Finset.sum_eq_zero; intro b2 _
    apply Finset.sum_eq_zero; intro a1 _
    apply Finset.sum_eq_zero; intro b1 _
    rw [hW0 a1 b1 0 d1 m, if_neg hm.1, if_neg hm.2]; simp

set_option maxHeartbeats 600000 in
/-- **Keystone `Pure2A` Monomial-`A` Step (`pure2A_step_monoA_yMonomial`):**
In a Type-(II, II) `QuantumContext`, if `W ∈ ctx.G` satisfies `Pure2A W x` and `g` (`localLiftA g ∈ ctx.G`)
is `IsMonomialCol g x` with output `x'` and unitary `U`, then:
1. `IsYMonomial2x2 U`, AND
2. `Pure2A (localLiftA g * W) x'`! -/
theorem pure2A_step_monoA_yMonomial {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (αA : ℝ) (hαA0 : 0 < αA) (hαA1 : αA < 1)
    (hSliceA : sliceSubspaceA ctx.ω.matrix =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)]))})
    (hDiagA : ∀ s b1 b2 : Qubit,
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY s a2 =
        (2 : ℂ)⁻¹ * reducedB ctx.ω.matrix b1 b2)
    {W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))} (hW : W ∈ ctx.G)
    {x x' : Qubit × B} (hPure : Pure2A W x)
    {g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))} (hg : localLiftA g ∈ ctx.G)
    {U : CMatrix Qubit Qubit} (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hColX : ∀ a c m, g (c, m) (a, x) = if m = x' then U c a else 0) :
    IsYMonomial2x2 U ∧ Pure2A (localLiftA g * W) x' := by
  obtain ⟨y, r0, r1, sA, tA, UBx, UBy, z00, z10, z01, z11, hyx, hr01,
    hz00, hz10, hz01, hz11, hOrth, hUBx1, hUBx2, hUBy1, hUBy2, hW0, hW1, hRx, hRy⟩ := hPure
  have hgUnit := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have hgAdjX := isMonomialCol_conjTranspose hgUnit.1 hU2 hColX
  -- Helper: `(localLiftA g * W) ((c, d), m) ((a, b), r)` for `r = r0, r1`
  have hGW0 : ∀ a b c d m, (localLiftA g * W) ((c, d), m) ((a, b), r0) =
      (if m = x' then z00 * star (uY tA a) * (U.mulVec (uY sA) c) * UBx d b else 0) +
      z10 * star (uY (1 - tA) a) * (∑ a' : Qubit, g (c, m) (a', y) * uY sA a') * UBy d b := by
    intro a b c d m
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Qubit × B))),
      Finset.sum_pair hyx.symm]
    · simp only [Fintype.sum_prod_type]
      have hTermX : ∑ a' : Qubit, ∑ b' : Qubit,
          localLiftA g ((c, d), m) ((a', b'), x) * W ((a', b'), x) ((a, b), r0) =
          if m = x' then z00 * star (uY tA a) * (U.mulVec (uY sA) c) * UBx d b else 0 := by
        simp only [localLiftA_apply, hW0, hColX]
        by_cases hmx' : m = x'
        · subst hmx'; simp only [ite_true, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          fin_cases d <;> simp <;> ring
        · simp [hmx']
      have hTermY : ∑ a' : Qubit, ∑ b' : Qubit,
          localLiftA g ((c, d), m) ((a', b'), y) * W ((a', b'), y) ((a, b), r0) =
          z10 * star (uY (1 - tA) a) * (∑ a' : Qubit, g (c, m) (a', y) * uY sA a') * UBy d b := by
        simp only [localLiftA_apply, hW0, if_neg hyx, Fin.sum_univ_two]
        fin_cases d <;> simp <;> ring
      rw [hTermX, hTermY]
    · intro m' _ hm'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
      apply Finset.sum_eq_zero; intro q _
      rcases q with ⟨a', b'⟩
      rw [hW0 a b a' b' m', if_neg hm'.1, if_neg hm'.2]; simp
  have hGW1 : ∀ a b c d m, (localLiftA g * W) ((c, d), m) ((a, b), r1) =
      (if m = x' then z01 * star (uY tA a) * (U.mulVec (uY (1 - sA)) c) * UBx d b else 0) +
      z11 * star (uY (1 - tA) a) * (∑ a' : Qubit, g (c, m) (a', y) * uY (1 - sA) a') * UBy d b := by
    intro a b c d m
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Qubit × B))),
      Finset.sum_pair hyx.symm]
    · simp only [Fintype.sum_prod_type]
      have hTermX : ∑ a' : Qubit, ∑ b' : Qubit,
          localLiftA g ((c, d), m) ((a', b'), x) * W ((a', b'), x) ((a, b), r1) =
          if m = x' then z01 * star (uY tA a) * (U.mulVec (uY (1 - sA)) c) * UBx d b else 0 := by
        simp only [localLiftA_apply, hW1, hColX]
        by_cases hmx' : m = x'
        · subst hmx'; simp only [ite_true, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          fin_cases d <;> simp <;> ring
        · simp [hmx']
      have hTermY : ∑ a' : Qubit, ∑ b' : Qubit,
          localLiftA g ((c, d), m) ((a', b'), y) * W ((a', b'), y) ((a, b), r1) =
          z11 * star (uY (1 - tA) a) * (∑ a' : Qubit, g (c, m) (a', y) * uY (1 - sA) a') * UBy d b := by
        simp only [localLiftA_apply, hW1, if_neg hyx, Fin.sum_univ_two]
        fin_cases d <;> simp <;> ring
      rw [hTermX, hTermY]
    · intro m' _ hm'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
      apply Finset.sum_eq_zero; intro q _
      rcases q with ⟨a', b'⟩
      rw [hW1 a b a' b' m', if_neg hm'.1, if_neg hm'.2]; simp
  have hg_y_x' : ∀ a c, g (c, x') (a, y) = 0 := by
    intro a c
    have h := hgAdjX c a y
    rw [if_neg hyx, Matrix.conjTranspose_apply] at h
    simpa using congrArg star h
  have hW1Mem : localLiftA g * W ∈ ctx.G := ctx.hG_mul _ hg _ hW
  -- Helper: `Tr_B (UB * reducedB ω * UBᴴ) = 1` for any unitary `UB`
  have hTrB : ∀ UB : CMatrix Qubit Qubit, UBᴴ * UB = 1 →
      ∑ d : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
        UB d b1 * reducedB ctx.ω.matrix b1 b2 * star (UB d b2) = 1 := by
    intro UB hUB1
    have hEq : (∑ d : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
        UB d b1 * reducedB ctx.ω.matrix b1 b2 * star (UB d b2)) =
        ∑ b1 : Qubit, ∑ b2 : Qubit, (UBᴴ * UB) b2 b1 * reducedB ctx.ω.matrix b1 b2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
    rw [hEq, hUB1]
    have hTr := trace_reducedB ctx.ω
    simpa [Matrix.trace, Matrix.diag, Matrix.one_apply, Fin.sum_univ_two] using hTr
  -- Step 1: Rule out `IsTypeIIPairCol g y` and extract `IsMonomialCol g y`!
  have hGyMono : IsMonomialCol g y := by
    rcases r2_typeII_gate_of_mem_G ctx hB1 αA hαA0 hαA1 hSliceA g hg y with hM | hP
    · exact hM
    · exfalso
      obtain ⟨y2, k0, k1, sA', tA', w00, w10, w01, w11, _, hk01, _, _, _, _, _,
        hgy, _, _, _⟩ := hP
      have hAnn := b1_annihilates_matter ctx hB1 _ hW1Mem r0 r1 hr01
      -- For every `m`, compute the `y`-factor `∑ a', g (c, m) (a', y) * uY sA a'` vs `1 - sA`: their product is ALWAYS 0!
      have hYKill : ∀ m c1 c2,
          (∑ a' : Qubit, g (c1, m) (a', y) * uY sA a') *
          star (∑ a' : Qubit, g (c2, m) (a', y) * uY (1 - sA) a') = 0 := by
        intro m c1 c2
        have hS1 : (∑ a' : Qubit, g (c1, m) (a', y) * uY sA a') =
            uY sA' c1 * (if m = k0 then w00 * vecIP (uY tA') (uY sA)
                         else if m = k1 then w10 * vecIP (uY (1 - tA')) (uY sA) else 0) := by
          simp_rw [hgy]
          by_cases hm0 : m = k0
          · subst hm0; simp [vecIP, Fin.sum_univ_two]; ring
          · by_cases hm1 : m = k1
            · subst hm1; simp [hm0, vecIP, Fin.sum_univ_two]; ring
            · simp [hm0, hm1]
        have hS2 : (∑ a' : Qubit, g (c2, m) (a', y) * uY (1 - sA) a') =
            uY sA' c2 * (if m = k0 then w00 * vecIP (uY tA') (uY (1 - sA))
                         else if m = k1 then w10 * vecIP (uY (1 - tA')) (uY (1 - sA)) else 0) := by
          simp_rw [hgy]
          by_cases hm0 : m = k0
          · subst hm0; simp [vecIP, Fin.sum_univ_two]; ring
          · by_cases hm1 : m = k1
            · subst hm1; simp [hm0, vecIP, Fin.sum_univ_two]; ring
            · simp [hm0, hm1]
        rw [hS1, hS2]
        by_cases hm0 : m = k0
        · subst hm0; simp only [ite_true, star_mul']
          fin_cases tA' <;> fin_cases sA <;> simp [vecIP_uY]
        · by_cases hm1 : m = k1
          · subst hm1; simp only [if_neg hm0, ite_true, star_mul']
            fin_cases tA' <;> fin_cases sA <;> simp [vecIP_uY]
          · simp [hm0, hm1]
      -- Now evaluate `∑ d, partialTraceRight (...) (c1, d) (c2, d) = 0`!
      have hMA : ∀ c1 c2 : Qubit,
          z00 * star z01 * (2 : ℂ)⁻¹ * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2) = 0 := by
        intro c1 c2
        have hSum : ∑ d : Qubit, partialTraceRight ((localLiftA g * W) * (ctx.ω.matrix ⊗ₖ matUnit r0 r1) *
            (localLiftA g * W)ᴴ) (c1, d) (c2, d) = 0 := by
          rw [hAnn]; simp
        have hRow : ∀ m d,
            ∑ p2 : Whole (Qubit × B),
              (∑ p1 : Whole (Qubit × B),
                (localLiftA g * W) ((c1, d), m) p1 *
                  (ctx.ω.matrix ⊗ₖ matUnit r0 r1) p1 p2) *
              star ((localLiftA g * W) ((c2, d), m) p2) =
            (if m = x' then
              z00 * star z01 * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2) *
                (2 : ℂ)⁻¹ * (∑ b1 : Qubit, ∑ b2 : Qubit, UBx d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBx d b2))
             else 0) := by
          intro m d
          have hRed : ∑ p2 : Whole (Qubit × B),
              (∑ p1 : Whole (Qubit × B),
                (localLiftA g * W) ((c1, d), m) p1 *
                  (ctx.ω.matrix ⊗ₖ matUnit r0 r1) p1 p2) *
              star ((localLiftA g * W) ((c2, d), m) p2) =
              ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
                (localLiftA g * W) ((c1, d), m) ((a1, b1), r0) * ctx.ω.matrix (a1, b1) (a2, b2) *
                  star ((localLiftA g * W) ((c2, d), m) ((a2, b2), r1)) := by
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r1]
            · rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
              rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r0]
              · rw [Fintype.sum_prod_type, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a1 _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b1 _ => by
                  simp only [Matrix.kroneckerMap_apply, matUnit, ite_true, and_self, mul_one]
              · intro r _ hr; apply Finset.sum_eq_zero; intro q _
                simp [Matrix.kroneckerMap_apply, matUnit, hr]
              · intro h; exact (h (Finset.mem_univ r0)).elim
            · intro r _ hr; apply Finset.sum_eq_zero; intro q _
              have hZ : ∑ p1 : Whole (Qubit × B),
                  (localLiftA g * W) ((c1, d), m) p1 *
                    (ctx.ω.matrix ⊗ₖ matUnit r0 r1) p1 (q, r) = 0 :=
                Finset.sum_eq_zero fun p1 _ => by
                  rcases p1 with ⟨q1, r1'⟩
                  simp [Matrix.kroneckerMap_apply, matUnit, hr]
              rw [hZ, zero_mul]
            · intro h; exact (h (Finset.mem_univ r1)).elim
          rw [hRed]
          simp_rw [hGW0, hGW1]
          by_cases hmx' : m = x'
          · subst hmx'
            simp only [ite_true, hg_y_x', zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
            have hReord : (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
                z00 * star (uY tA a1) * (U.mulVec (uY sA) c1) * UBx d b1 * ctx.ω.matrix (a1, b1) (a2, b2) *
                  star (z01 * star (uY tA a2) * (U.mulVec (uY (1 - sA)) c2) * UBx d b2)) =
                z00 * star z01 * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2) *
                ∑ b1 : Qubit, ∑ b2 : Qubit, UBx d b1 *
                  (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY tA a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY tA a2) *
                  star (UBx d b2) := by
              simp only [Fin.sum_univ_two, star_mul', star_star]; ring
            rw [hReord]; simp_rw [hDiagA tA]; simp only [Fin.sum_univ_two]; ring
          · simp only [if_neg hmx', zero_add]
            have hK := hYKill m c1 c2
            have hReord : (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
                z10 * star (uY (1 - tA) a1) * (∑ a' : Qubit, g (c1, m) (a', y) * uY sA a') * UBy d b1 *
                  ctx.ω.matrix (a1, b1) (a2, b2) *
                  star (z11 * star (uY (1 - tA) a2) * (∑ a' : Qubit, g (c2, m) (a', y) * uY (1 - sA) a') * UBy d b2)) =
                ((∑ a' : Qubit, g (c1, m) (a', y) * uY sA a') *
                  star (∑ a' : Qubit, g (c2, m) (a', y) * uY (1 - sA) a')) *
                (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
                  z10 * star z11 * star (uY (1 - tA) a1) * uY (1 - tA) a2 * UBy d b1 *
                    ctx.ω.matrix (a1, b1) (a2, b2) * star (UBy d b2)) := by
              simp only [Fin.sum_univ_two, star_mul', star_star]; ring
            rw [hReord, hK, zero_mul]
        have hSum' : ∑ d : Qubit, ∑ m : Qubit × B,
            (if m = x' then
              z00 * star z01 * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2) *
                (2 : ℂ)⁻¹ * (∑ b1 : Qubit, ∑ b2 : Qubit, UBx d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBx d b2))
             else 0) = 0 := by
          calc _ = ∑ d : Qubit, partialTraceRight ((localLiftA g * W) * (ctx.ω.matrix ⊗ₖ matUnit r0 r1) *
                (localLiftA g * W)ᴴ) (c1, d) (c2, d) := by
                refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
                simpa only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply] using (hRow m d).symm
            _ = 0 := hSum
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hSum'
        have hFac : (∑ d : Qubit,
            z00 * star z01 * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2) * (2 : ℂ)⁻¹ *
              ∑ b1 : Qubit, ∑ b2 : Qubit, UBx d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBx d b2)) =
            (z00 * star z01 * (2 : ℂ)⁻¹ * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2)) *
            (∑ d : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit, UBx d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBx d b2)) := by
          simp only [Fin.sum_univ_two]; ring
        rw [hFac, hTrB UBx hUBx1, mul_one] at hSum'
        exact hSum'
      have hContra : z00 * star z01 * (2 : ℂ)⁻¹ = 0 := by
        have h0 : ∑ c1 : Qubit, ∑ c2 : Qubit,
            star (U.mulVec (uY sA) c1) *
            (z00 * star z01 * (2 : ℂ)⁻¹ * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2)) *
            U.mulVec (uY (1 - sA)) c2 = 0 := by
          simp only [hMA, mul_zero, zero_mul, Finset.sum_const_zero]
        have hUnorm : ∀ s : Qubit, vecIP (U.mulVec (uY s)) (U.mulVec (uY s)) = 1 := fun s => by
          have hEq : vecIP (U.mulVec (uY s)) (U.mulVec (uY s)) = vecIP (uY s) ((Uᴴ * U).mulVec (uY s)) := by
            simp only [vecIP, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fin.sum_univ_two, star_add, star_mul']; ring
          rw [hEq, hU1, Matrix.one_mulVec, vecIP_uY, if_pos rfl]
        have hEq : (∑ c1 : Qubit, ∑ c2 : Qubit,
            star (U.mulVec (uY sA) c1) *
            (z00 * star z01 * (2 : ℂ)⁻¹ * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2)) *
            U.mulVec (uY (1 - sA)) c2) =
            (z00 * star z01 * (2 : ℂ)⁻¹) * vecIP (U.mulVec (uY sA)) (U.mulVec (uY sA)) *
              vecIP (U.mulVec (uY (1 - sA))) (U.mulVec (uY (1 - sA))) := by
          simp only [vecIP, Fin.sum_univ_two]; ring
        rw [hEq, hUnorm sA, hUnorm (1 - sA), mul_one, mul_one] at h0
        exact h0
      exact mul_ne_zero (mul_ne_zero (unit_phase_ne_zero hz00)
        (star_ne_zero.mpr (unit_phase_ne_zero hz01))) (by norm_num) hContra
  -- Step 2: From `IsMonomialCol g y` (with `y'`, `Uy`), prove `y' ≠ x'` and `Uy = ζ • U`!
  obtain ⟨y', Uy, hUy1, hUy2, hColY⟩ := hGyMono
  have hy'x' : y' ≠ x' := by
    intro heq
    have h0 := hColY 0 0 x'
    have h1 := hColY 1 0 x'
    rw [if_pos heq.symm, hg_y_x'] at h0 h1
    have hU00 := congrFun (congrFun hUy2 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two, ← h0, ← h1] at hU00
    norm_num at hU00
  have hConjEq : U * Matrix.vecMulVec (uY sA) (star (uY (1 - sA))) * Uᴴ =
      Uy * Matrix.vecMulVec (uY sA) (star (uY (1 - sA))) * Uyᴴ := by
    have hAnn := b1_annihilates_matter ctx hB1 _ hW1Mem r0 r1 hr01
    ext c1 c2
    have hSum : ∑ d : Qubit, partialTraceRight ((localLiftA g * W) * (ctx.ω.matrix ⊗ₖ matUnit r0 r1) *
        (localLiftA g * W)ᴴ) (c1, d) (c2, d) = 0 := by
      rw [hAnn]; simp
    have hRow : ∀ m d,
        ∑ p2 : Whole (Qubit × B),
          (∑ p1 : Whole (Qubit × B),
            (localLiftA g * W) ((c1, d), m) p1 *
              (ctx.ω.matrix ⊗ₖ matUnit r0 r1) p1 p2) *
          star ((localLiftA g * W) ((c2, d), m) p2) =
        (if m = x' then
          z00 * star z01 * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2) *
            (2 : ℂ)⁻¹ * (∑ b1 : Qubit, ∑ b2 : Qubit, UBx d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBx d b2))
         else if m = y' then
          z10 * star z11 * (Uy.mulVec (uY sA) c1) * star (Uy.mulVec (uY (1 - sA)) c2) *
            (2 : ℂ)⁻¹ * (∑ b1 : Qubit, ∑ b2 : Qubit, UBy d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBy d b2))
         else 0) := by
      intro m d
      have hRed : ∑ p2 : Whole (Qubit × B),
          (∑ p1 : Whole (Qubit × B),
            (localLiftA g * W) ((c1, d), m) p1 *
              (ctx.ω.matrix ⊗ₖ matUnit r0 r1) p1 p2) *
          star ((localLiftA g * W) ((c2, d), m) p2) =
          ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
            (localLiftA g * W) ((c1, d), m) ((a1, b1), r0) * ctx.ω.matrix (a1, b1) (a2, b2) *
              star ((localLiftA g * W) ((c2, d), m) ((a2, b2), r1)) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r1]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r0]
          · rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b1 _ => by
              simp only [Matrix.kroneckerMap_apply, matUnit, ite_true, and_self, mul_one]
          · intro r _ hr; apply Finset.sum_eq_zero; intro q _
            simp [Matrix.kroneckerMap_apply, matUnit, hr]
          · intro h; exact (h (Finset.mem_univ r0)).elim
        · intro r _ hr; apply Finset.sum_eq_zero; intro q _
          have hZ : ∑ p1 : Whole (Qubit × B),
              (localLiftA g * W) ((c1, d), m) p1 *
                (ctx.ω.matrix ⊗ₖ matUnit r0 r1) p1 (q, r) = 0 :=
            Finset.sum_eq_zero fun p1 _ => by
              rcases p1 with ⟨q1, r1'⟩
              simp [Matrix.kroneckerMap_apply, matUnit, hr]
          rw [hZ, zero_mul]
        · intro h; exact (h (Finset.mem_univ r1)).elim
      rw [hRed]; simp_rw [hGW0, hGW1, hColY]
      by_cases hmx' : m = x'
      · subst hmx'
        simp only [ite_true, if_neg hy'x'.symm, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
        have hReord : (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
            z00 * star (uY tA a1) * (U.mulVec (uY sA) c1) * UBx d b1 * ctx.ω.matrix (a1, b1) (a2, b2) *
              star (z01 * star (uY tA a2) * (U.mulVec (uY (1 - sA)) c2) * UBx d b2)) =
            z00 * star z01 * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2) *
            ∑ b1 : Qubit, ∑ b2 : Qubit, UBx d b1 *
              (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY tA a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY tA a2) *
              star (UBx d b2) := by
          simp only [Fin.sum_univ_two, star_mul', star_star]; ring
        rw [hReord]; simp_rw [hDiagA tA]; simp only [Fin.sum_univ_two]; ring
      · simp only [if_neg hmx', zero_add]
        by_cases hmy' : m = y'
        · subst hmy'
          simp only [ite_true]
          have hReord : (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
              z10 * star (uY (1 - tA) a1) * (∑ a' : Qubit, Uy c1 a' * uY sA a') * UBy d b1 *
                ctx.ω.matrix (a1, b1) (a2, b2) *
                star (z11 * star (uY (1 - tA) a2) * (∑ a' : Qubit, Uy c2 a' * uY (1 - sA) a') * UBy d b2)) =
              z10 * star z11 * (Uy.mulVec (uY sA) c1) * star (Uy.mulVec (uY (1 - sA)) c2) *
              ∑ b1 : Qubit, ∑ b2 : Qubit, UBy d b1 *
                (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - tA) a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY (1 - tA) a2) *
                star (UBy d b2) := by
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_mul', star_star]; ring
          rw [hReord]; simp_rw [hDiagA (1 - tA)]; simp only [Fin.sum_univ_two]; ring
        · simp [hmy']
    have hSum' : ∑ d : Qubit, ∑ m : Qubit × B,
        (if m = x' then
          z00 * star z01 * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2) *
            (2 : ℂ)⁻¹ * (∑ b1 : Qubit, ∑ b2 : Qubit, UBx d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBx d b2))
         else if m = y' then
          z10 * star z11 * (Uy.mulVec (uY sA) c1) * star (Uy.mulVec (uY (1 - sA)) c2) *
            (2 : ℂ)⁻¹ * (∑ b1 : Qubit, ∑ b2 : Qubit, UBy d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBy d b2))
         else 0) = 0 := by
      calc _ = ∑ d : Qubit, partialTraceRight ((localLiftA g * W) * (ctx.ω.matrix ⊗ₖ matUnit r0 r1) *
            (localLiftA g * W)ᴴ) (c1, d) (c2, d) := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
            simpa only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply] using (hRow m d).symm
        _ = 0 := hSum
    have hCollapse : ∀ d : Qubit,
        (∑ m : Qubit × B, if m = x' then
          z00 * star z01 * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2) *
            (2 : ℂ)⁻¹ * (∑ b1 : Qubit, ∑ b2 : Qubit, UBx d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBx d b2))
         else if m = y' then
          z10 * star z11 * (Uy.mulVec (uY sA) c1) * star (Uy.mulVec (uY (1 - sA)) c2) *
            (2 : ℂ)⁻¹ * (∑ b1 : Qubit, ∑ b2 : Qubit, UBy d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBy d b2))
         else 0) =
        z00 * star z01 * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2) *
          (2 : ℂ)⁻¹ * (∑ b1 : Qubit, ∑ b2 : Qubit, UBx d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBx d b2)) +
        z10 * star z11 * (Uy.mulVec (uY sA) c1) * star (Uy.mulVec (uY (1 - sA)) c2) *
          (2 : ℂ)⁻¹ * (∑ b1 : Qubit, ∑ b2 : Qubit, UBy d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBy d b2)) := by
      intro d
      rw [← Finset.sum_subset (Finset.subset_univ ({x', y'} : Finset (Qubit × B))),
        Finset.sum_pair hy'x'.symm]
      · simp [hy'x']
      · intro m _ hm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm; simp [hm.1, hm.2]
    simp_rw [hCollapse] at hSum'
    rw [Finset.sum_add_distrib] at hSum'
    have hF1 : (∑ d : Qubit, z00 * star z01 * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2) *
        (2 : ℂ)⁻¹ * ∑ b1 : Qubit, ∑ b2 : Qubit, UBx d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBx d b2)) =
        (z00 * star z01 * (2 : ℂ)⁻¹ * (U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2)) *
        (∑ d : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit, UBx d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBx d b2)) := by
      simp only [Fin.sum_univ_two]; ring
    have hF2 : (∑ d : Qubit, z10 * star z11 * (Uy.mulVec (uY sA) c1) * star (Uy.mulVec (uY (1 - sA)) c2) *
        (2 : ℂ)⁻¹ * ∑ b1 : Qubit, ∑ b2 : Qubit, UBy d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBy d b2)) =
        (z10 * star z11 * (2 : ℂ)⁻¹ * (Uy.mulVec (uY sA) c1) * star (Uy.mulVec (uY (1 - sA)) c2)) *
        (∑ d : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit, UBy d b1 * reducedB ctx.ω.matrix b1 b2 * star (UBy d b2)) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hF1, hF2, hTrB UBx hUBx1, hTrB UBy hUBy1, mul_one, mul_one] at hSum'
    have hz10_eq : z10 * star z11 = -(z00 * star z01) := by linear_combination hOrth
    rw [hz10_eq] at hSum'
    have hDiff : (z00 * star z01 * (2 : ℂ)⁻¹) *
        ((U.mulVec (uY sA) c1) * star (U.mulVec (uY (1 - sA)) c2) -
         (Uy.mulVec (uY sA) c1) * star (Uy.mulVec (uY (1 - sA)) c2)) = 0 := by
      linear_combination hSum'
    have hPre : z00 * star z01 * (2 : ℂ)⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (unit_phase_ne_zero hz00)
        (star_ne_zero.mpr (unit_phase_ne_zero hz01))) (by norm_num)
    have hEqEntry := sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left hPre)
    have hLHS : (U * Matrix.vecMulVec (uY sA) (star (uY (1 - sA))) * Uᴴ) c1 c2 =
        U.mulVec (uY sA) c1 * star (U.mulVec (uY (1 - sA)) c2) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
    have hRHS : (Uy * Matrix.vecMulVec (uY sA) (star (uY (1 - sA))) * Uyᴴ) c1 c2 =
        Uy.mulVec (uY sA) c1 * star (Uy.mulVec (uY (1 - sA)) c2) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
    rw [hLHS, hRHS]; exact hEqEntry
  obtain ⟨ζ, hζ, hUy_eq⟩ := unitary_eq_scalar_of_conj_uY_offdiag hU1 hU2 hUy1 hUy2 sA hConjEq
  -- Step 3: From `(localLiftA g * W)ᴴ` on `E_{x', y'}`, prove `IsYMonomial2x2 Uᴴ` (hence `IsYMonomial2x2 U`)!
  have hW1AdjMem : (localLiftA g * W)ᴴ ∈ ctx.G := ctx.hG_adj _ hW1Mem
  have hAnnAdj := b1_annihilates_matter ctx hB1 _ hW1AdjMem x' y' hy'x'.symm
  simp only [Matrix.conjTranspose_conjTranspose] at hAnnAdj
  have hgAdjY := isMonomialCol_conjTranspose hgUnit.1 hUy2 hColY
  have hAdjX' : ∀ a b c d r, (localLiftA g * W)ᴴ ((c, d), r) ((a, b), x') =
      if r = r0 then star z00 * uY tA c * UBxᴴ d b * (∑ a' : Qubit, star (uY sA a') * Uᴴ a' a)
      else if r = r1 then star z01 * uY tA c * UBxᴴ d b * (∑ a' : Qubit, star (uY (1 - sA) a') * Uᴴ a' a)
      else 0 := by
    intro a b c d r
    rw [Matrix.conjTranspose_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    have hSingle : ∀ m', m' ≠ x →
        ∑ q : Path, localLiftA g ((a, b), x') (q, m') * W (q, m') ((c, d), r) = 0 := by
      intro m' hm'
      apply Finset.sum_eq_zero; intro ⟨a', b'⟩ _
      have h0 : g (a, x') (a', m') = 0 := by
        have h := hgAdjX a a' m'; rw [if_neg hm', Matrix.conjTranspose_apply] at h
        simpa using congrArg star h
      rw [localLiftA_apply, h0]; simp
    rw [Finset.sum_eq_single x]
    · simp only [Fintype.sum_prod_type, localLiftA_apply, hColX, ite_true]
      by_cases hr0 : r = r0
      · subst hr0; simp only [ite_true, hW0, Fin.sum_univ_two, star_add, star_mul', star_star,
          Matrix.conjTranspose_apply]
        fin_cases b <;> simp <;> ring
      · rw [if_neg hr0]
        by_cases hr1 : r = r1
        · subst hr1; simp only [ite_true, hW1, Fin.sum_univ_two, star_add, star_mul', star_star,
            Matrix.conjTranspose_apply]
          fin_cases b <;> simp <;> ring
        · rw [if_neg hr1]
          have hWzero : ∀ a' b', W ((a', b'), x) ((c, d), r) = 0 := by
            intro a' b'; by_contra hne
            rcases hRx c d a' b' r hne with rfl | rfl
            · exact hr0 rfl
            · exact hr1 rfl
          simp [hWzero]
    · intro m' _ hm'; exact hSingle m' hm'
    · intro h; exact (h (Finset.mem_univ x)).elim
  have hAdjY' : ∀ a b c d r, (localLiftA g * W)ᴴ ((c, d), r) ((a, b), y') =
      if r = r0 then star ζ * star z10 * uY (1 - tA) c * UByᴴ d b * (∑ a' : Qubit, star (uY sA a') * Uᴴ a' a)
      else if r = r1 then star ζ * star z11 * uY (1 - tA) c * UByᴴ d b * (∑ a' : Qubit, star (uY (1 - sA) a') * Uᴴ a' a)
      else 0 := by
    intro a b c d r
    rw [Matrix.conjTranspose_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    have hSingle : ∀ m', m' ≠ y →
        ∑ q : Path, localLiftA g ((a, b), y') (q, m') * W (q, m') ((c, d), r) = 0 := by
      intro m' hm'
      apply Finset.sum_eq_zero; intro ⟨a', b'⟩ _
      have h0 : g (a, y') (a', m') = 0 := by
        have h := hgAdjY a a' m'; rw [if_neg hm', Matrix.conjTranspose_apply] at h
        simpa using congrArg star h
      rw [localLiftA_apply, h0]; simp
    rw [Finset.sum_eq_single y]
    · simp only [Fintype.sum_prod_type, localLiftA_apply, hColY, ite_true, hUy_eq, Matrix.smul_apply, smul_eq_mul]
      by_cases hr0 : r = r0
      · subst hr0; simp only [ite_true, hW0, if_neg hyx, Fin.sum_univ_two, star_add, star_mul', star_star,
          Matrix.conjTranspose_apply]
        fin_cases b <;> simp <;> ring
      · rw [if_neg hr0]
        by_cases hr1 : r = r1
        · subst hr1; simp only [ite_true, hW1, if_neg hyx, Fin.sum_univ_two, star_add, star_mul', star_star,
            Matrix.conjTranspose_apply]
          fin_cases b <;> simp <;> ring
        · rw [if_neg hr1]
          have hWzero : ∀ a' b', W ((a', b'), y) ((c, d), r) = 0 := by
            intro a' b'; by_contra hne
            rcases hRy c d a' b' r hne with rfl | rfl
            · exact hr0 rfl
            · exact hr1 rfl
          simp [hWzero]
    · intro m' _ hm'; exact hSingle m' hm'
    · intro h; exact (h (Finset.mem_univ y)).elim
  -- Extract equal `Y`-diagonals for `Uᴴ * sliceA ω O * U` for EVERY `O`!
  have hYDiagEq : ∀ O : CMatrix Qubit Qubit,
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 0 a1) * (Uᴴ * sliceA ctx.ω.matrix O * U) a1 a2 * uY 0 a2 =
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 1 a1) * (Uᴴ * sliceA ctx.ω.matrix O * U) a1 a2 * uY 1 a2 := by
    intro O
    -- Compute `∑ d1 d2, (UBx * O * UByᴴ) d2 d1 * partialTraceRight (...) ((0, d1), (0, d2)) = 0`!
    let O' : CMatrix Qubit Qubit := UByᴴ * O * UBx
    have hZero : ∑ d1 : Qubit, ∑ d2 : Qubit, O' d2 d1 *
        partialTraceRight ((localLiftA g * W)ᴴ * (ctx.ω.matrix ⊗ₖ matUnit x' y') * (localLiftA g * W))
          (0, d1) (0, d2) = 0 := by
      rw [hAnnAdj]; simp
    have hEntry : ∀ d1 d2 : Qubit,
        partialTraceRight ((localLiftA g * W)ᴴ * (ctx.ω.matrix ⊗ₖ matUnit x' y') * (localLiftA g * W))
          (0, d1) (0, d2) =
        uY tA 0 * star (uY (1 - tA) 0) * ζ * (star z00 * z10) *
          ∑ b1 : Qubit, ∑ b2 : Qubit, UBxᴴ d1 b1 * star (UByᴴ d2 b2) *
            ((∑ a1 : Qubit, ∑ a2 : Qubit, star (uY sA a1) *
                (∑ x1 : Qubit, ∑ x2 : Qubit, Uᴴ a1 x1 * ctx.ω.matrix (x1, b1) (x2, b2) * U x2 a2) * uY sA a2) -
             (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - sA) a1) *
                (∑ x1 : Qubit, ∑ x2 : Qubit, Uᴴ a1 x1 * ctx.ω.matrix (x1, b1) (x2, b2) * U x2 a2) * uY (1 - sA) a2)) := by
      intro d1 d2
      simp only [partialTraceRight, Matrix.mul_apply]
      have hInner : ∀ r : Qubit × B,
          ∑ p2 : Whole (Qubit × B),
            (∑ p1 : Whole (Qubit × B),
              (localLiftA g * W)ᴴ ((0, d1), r) p1 *
                (ctx.ω.matrix ⊗ₖ matUnit x' y') p1 p2) *
            (localLiftA g * W) p2 ((0, d2), r) =
          ∑ x2 : Qubit, ∑ b2 : Qubit, ∑ x1 : Qubit, ∑ b1 : Qubit,
            (localLiftA g * W)ᴴ ((0, d1), r) ((x1, b1), x') * ctx.ω.matrix (x1, b1) (x2, b2) *
              star ((localLiftA g * W)ᴴ ((0, d2), r) ((x2, b2), y')) := by
        intro r
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y']
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun b2 _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x']
          · rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b1 _ => by
              simp only [Matrix.kroneckerMap_apply, matUnit, ite_true, and_self, mul_one,
                Matrix.conjTranspose_apply, star_star]
          · intro r' _ hr'; apply Finset.sum_eq_zero; intro q _
            simp [Matrix.kroneckerMap_apply, matUnit, hr']
          · intro h; exact (h (Finset.mem_univ x')).elim
        · intro r' _ hr'; apply Finset.sum_eq_zero; intro q _
          have hZ : ∑ p1 : Whole (Qubit × B),
              (localLiftA g * W)ᴴ ((0, d1), r) p1 *
                (ctx.ω.matrix ⊗ₖ matUnit x' y') p1 (q, r') = 0 :=
            Finset.sum_eq_zero fun p1 _ => by
              rcases p1 with ⟨q1, r1'⟩
              simp [Matrix.kroneckerMap_apply, matUnit, hr']
          rw [hZ, zero_mul]
        · intro h; exact (h (Finset.mem_univ y')).elim
      have hSwapSum : (∑ r : Qubit × B,
          ∑ p2 : Whole (Qubit × B),
            (∑ p1 : Whole (Qubit × B),
              (localLiftA g * W)ᴴ ((0, d1), r) p1 *
                (ctx.ω.matrix ⊗ₖ matUnit x' y') p1 p2) *
            (localLiftA g * W) p2 ((0, d2), r)) =
          ∑ r : Qubit × B,
            ∑ x2 : Qubit, ∑ b2 : Qubit, ∑ x1 : Qubit, ∑ b1 : Qubit,
              (localLiftA g * W)ᴴ ((0, d1), r) ((x1, b1), x') * ctx.ω.matrix (x1, b1) (x2, b2) *
                star ((localLiftA g * W)ᴴ ((0, d2), r) ((x2, b2), y')) :=
        Finset.sum_congr rfl fun r _ => hInner r
      change (∑ r : Qubit × B,
          ∑ p2 : Whole (Qubit × B),
            (∑ p1 : Whole (Qubit × B),
              (localLiftA g * W)ᴴ ((0, d1), r) p1 *
                (ctx.ω.matrix ⊗ₖ matUnit x' y') p1 p2) *
            (localLiftA g * W) p2 ((0, d2), r)) = _
      rw [hSwapSum]
      rw [← Finset.sum_subset (Finset.subset_univ ({r0, r1} : Finset (Qubit × B))),
        Finset.sum_pair hr01]
      · simp_rw [hAdjX', hAdjY']
        simp only [ite_true, if_neg hr01.symm]
        have hDual := phase_orth_dual hz00 hz11 hOrth
        have hRel : star z01 * z11 = -(star z00 * z10) := by linear_combination hDual
        have hUconj : ∀ a x : Qubit, star (Uᴴ a x) = U x a := fun a x => by
          simp [Matrix.conjTranspose_apply]
        have hR0 : (∑ x2 : Qubit, ∑ b2 : Qubit, ∑ x1 : Qubit, ∑ b1 : Qubit,
            star z00 * uY tA 0 * UBxᴴ d1 b1 * (∑ a' : Qubit, star (uY sA a') * Uᴴ a' x1) *
              ctx.ω.matrix (x1, b1) (x2, b2) *
              star (star ζ * star z10 * uY (1 - tA) 0 * UByᴴ d2 b2 * (∑ a' : Qubit, star (uY sA a') * Uᴴ a' x2))) =
            uY tA 0 * star (uY (1 - tA) 0) * ζ * (star z00 * z10) *
              ∑ b1 : Qubit, ∑ b2 : Qubit, UBxᴴ d1 b1 * star (UByᴴ d2 b2) *
                (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY sA a1) *
                  (∑ x1 : Qubit, ∑ x2 : Qubit, Uᴴ a1 x1 * ctx.ω.matrix (x1, b1) (x2, b2) * U x2 a2) * uY sA a2) := by
          simp only [Fin.sum_univ_two, star_add, star_mul', star_star, hUconj]; ring
        have hR1 : (∑ x2 : Qubit, ∑ b2 : Qubit, ∑ x1 : Qubit, ∑ b1 : Qubit,
            star z01 * uY tA 0 * UBxᴴ d1 b1 * (∑ a' : Qubit, star (uY (1 - sA) a') * Uᴴ a' x1) *
              ctx.ω.matrix (x1, b1) (x2, b2) *
              star (star ζ * star z11 * uY (1 - tA) 0 * UByᴴ d2 b2 * (∑ a' : Qubit, star (uY (1 - sA) a') * Uᴴ a' x2))) =
            uY tA 0 * star (uY (1 - tA) 0) * ζ * (star z01 * z11) *
              ∑ b1 : Qubit, ∑ b2 : Qubit, UBxᴴ d1 b1 * star (UByᴴ d2 b2) *
                (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - sA) a1) *
                  (∑ x1 : Qubit, ∑ x2 : Qubit, Uᴴ a1 x1 * ctx.ω.matrix (x1, b1) (x2, b2) * U x2 a2) * uY (1 - sA) a2) := by
          simp only [Fin.sum_univ_two, star_add, star_mul', star_star, hUconj]; ring
        rw [hR0, hR1, hRel]
        simp only [Fin.sum_univ_two]; ring
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        apply Finset.sum_eq_zero; intro x2 _
        apply Finset.sum_eq_zero; intro b2 _
        apply Finset.sum_eq_zero; intro x1 _
        apply Finset.sum_eq_zero; intro b1 _
        rw [hAdjX' x1 b1 0 d1 r, if_neg hr.1, if_neg hr.2]; simp
    simp_rw [hEntry] at hZero
    have hUnitB : ∀ b1 b2 : Qubit,
        ∑ d1 : Qubit, ∑ d2 : Qubit, O' d2 d1 * (UBxᴴ d1 b1 * star (UByᴴ d2 b2)) = O b2 b1 := by
      intro b1 b2
      have hEq : (UBy * O' * UBxᴴ) b2 b1 = O b2 b1 := by
        have hM : UBy * O' * UBxᴴ = O := by
          calc UBy * O' * UBxᴴ = (UBy * UByᴴ) * O * (UBx * UBxᴴ) := by simp only [O', Matrix.mul_assoc]
            _ = O := by rw [hUBy2, hUBx2, Matrix.one_mul, Matrix.mul_one]
        rw [hM]
      rw [← hEq]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_star]; ring
    have hReord : (∑ d1 : Qubit, ∑ d2 : Qubit, O' d2 d1 *
        (uY tA 0 * star (uY (1 - tA) 0) * ζ * (star z00 * z10) *
          ∑ b1 : Qubit, ∑ b2 : Qubit, UBxᴴ d1 b1 * star (UByᴴ d2 b2) *
            ((∑ a1 : Qubit, ∑ a2 : Qubit, star (uY sA a1) *
                (∑ x1 : Qubit, ∑ x2 : Qubit, Uᴴ a1 x1 * ctx.ω.matrix (x1, b1) (x2, b2) * U x2 a2) * uY sA a2) -
             (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - sA) a1) *
                (∑ x1 : Qubit, ∑ x2 : Qubit, Uᴴ a1 x1 * ctx.ω.matrix (x1, b1) (x2, b2) * U x2 a2) * uY (1 - sA) a2)))) =
        (uY tA 0 * star (uY (1 - tA) 0) * ζ * (star z00 * z10)) *
        ∑ b1 : Qubit, ∑ b2 : Qubit, (∑ d1 : Qubit, ∑ d2 : Qubit, O' d2 d1 * (UBxᴴ d1 b1 * star (UByᴴ d2 b2))) *
          ((∑ a1 : Qubit, ∑ a2 : Qubit, star (uY sA a1) *
              (∑ x1 : Qubit, ∑ x2 : Qubit, Uᴴ a1 x1 * ctx.ω.matrix (x1, b1) (x2, b2) * U x2 a2) * uY sA a2) -
           (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - sA) a1) *
              (∑ x1 : Qubit, ∑ x2 : Qubit, Uᴴ a1 x1 * ctx.ω.matrix (x1, b1) (x2, b2) * U x2 a2) * uY (1 - sA) a2)) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hReord] at hZero
    simp_rw [hUnitB] at hZero
    have hPre : uY tA 0 * star (uY (1 - tA) 0) * ζ * (star z00 * z10) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (uY_ne_zero tA 0)
        (star_ne_zero.mpr (uY_ne_zero (1 - tA) 0))) (unit_phase_ne_zero hζ))
        (mul_ne_zero (star_ne_zero.mpr (unit_phase_ne_zero hz00)) (unit_phase_ne_zero hz10))
    have hDiff0 := (mul_eq_zero.mp hZero).resolve_left hPre
    have hSliceEq : ∀ s : Qubit,
        (∑ b1 : Qubit, ∑ b2 : Qubit, O b2 b1 *
          ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) *
            (∑ x1 : Qubit, ∑ x2 : Qubit, Uᴴ a1 x1 * ctx.ω.matrix (x1, b1) (x2, b2) * U x2 a2) * uY s a2) =
        ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) * (Uᴴ * sliceA ctx.ω.matrix O * U) a1 a2 * uY s a2 := by
      intro s
      simp only [sliceA, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hSplit : (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY sA a1) * (Uᴴ * sliceA ctx.ω.matrix O * U) a1 a2 * uY sA a2) -
        (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - sA) a1) * (Uᴴ * sliceA ctx.ω.matrix O * U) a1 a2 * uY (1 - sA) a2) = 0 := by
      rw [← hSliceEq sA, ← hSliceEq (1 - sA)]
      simp only [mul_sub, Finset.sum_sub_distrib] at hDiff0
      exact hDiff0
    have hEq := sub_eq_zero.mp hSplit
    have hsA01 : sA = 0 ∨ sA = 1 :=
      Fin.cases (Or.inl rfl) (fun i => Or.inr (congrArg Fin.succ (Subsingleton.elim i 0))) sA
    rcases hsA01 with rfl | rfl
    · have h10 : (1 : Qubit) - 0 = 1 := by decide
      rw [h10] at hEq; exact hEq
    · have h11 : (1 : Qubit) - 1 = 0 := by decide
      rw [h11] at hEq; exact hEq.symm
  have hMem0 : Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
      (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])) ∈
      sliceSubspaceA ctx.ω.matrix := by
    rw [hSliceA]; exact Submodule.subset_span (Set.mem_insert _ _)
  have hMem1 : Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
      (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])) ∈
      sliceSubspaceA ctx.ω.matrix := by
    rw [hSliceA]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨O0, hO0⟩ := hMem0
  obtain ⟨O1, hO1⟩ := hMem1
  change sliceA ctx.ω.matrix O0 = _ at hO0
  change sliceA ctx.ω.matrix O1 = _ at hO1
  have hUAdjYM : IsYMonomial2x2 Uᴴ :=
    isYMonomial2x2_of_eq_Y_diag Uᴴ (by simpa using hU2) (by simpa using hU1) αA hαA0 hαA1
      (by simpa [hO0] using hYDiagEq O0) (by simpa [hO1] using hYDiagEq O1)
  have hUYM : IsYMonomial2x2 U := by
    simpa [Matrix.conjTranspose_conjTranspose] using
      isYMonomial2x2_conjTranspose (by simpa using hU2) hUAdjYM
  refine ⟨hUYM, ?_⟩
  -- Step 4: Assemble `Pure2A (localLiftA g * W) x'` from `IsYMonomial2x2 U` and `Uy = ζ • U`!
  obtain ⟨c0, η0, η1, hη0, hη1, hU0, hU1'⟩ := hUYM
  let sA' : Qubit := if sA = 0 then c0 else 1 - c0
  let ηA : ℂ := if sA = 0 then η0 else η1
  let ηB : ℂ := if sA = 0 then η1 else η0
  have hηA : ‖ηA‖ = 1 := by fin_cases sA <;> simpa [ηA]
  have hηB : ‖ηB‖ = 1 := by fin_cases sA <;> simpa [ηB]
  have hUsA : ∀ c, U.mulVec (uY sA) c = ηA * uY sA' c := by
    intro c; fin_cases sA <;> simp [sA', ηA, hU0 c, hU1' c]
  have hU1sA : ∀ c, U.mulVec (uY (1 - sA)) c = ηB * uY (1 - sA') c := by
    intro c; fin_cases sA <;> simp [sA', ηB, hU0 c, hU1' c]
  refine ⟨y', r0, r1, sA', tA, UBx, UBy, ηA * z00, ζ * ηA * z10, ηB * z01, ζ * ηB * z11,
    hy'x', hr01, by simp [hηA, hz00], by simp [hζ, hηA, hz10], by simp [hηB, hz01],
    by simp [hζ, hηB, hz11], ?_, hUBx1, hUBx2, hUBy1, hUBy2, ?_, ?_, ?_, ?_⟩
  · have hζ1 := unit_phase_mul_star_self hζ
    calc ηA * z00 * star (ηB * z01) + ζ * ηA * z10 * star (ζ * ηB * z11)
        = (ηA * star ηB) * (z00 * star z01 + (ζ * star ζ) * (z10 * star z11)) := by
            simp only [star_mul']; ring
      _ = 0 := by rw [hζ1, one_mul, hOrth, mul_zero]
  · intro a b c d m
    rw [hGW0 a b c d m]
    have hYsum : ∑ a' : Qubit, g (c, m) (a', y) * uY sA a' =
        if m = y' then ζ * ηA * uY sA' c else 0 := by
      simp_rw [hColY]
      by_cases hmy' : m = y'
      · subst hmy'; simp only [ite_true, hUy_eq, Matrix.smul_apply, smul_eq_mul]
        have h1 : ∑ a' : Qubit, ζ * U c a' * uY sA a' = ζ * U.mulVec (uY sA) c := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        rw [h1, hUsA c]; ring
      · simp [hmy']
    rw [hYsum]
    by_cases hmx' : m = x'
    · subst hmx'; rw [if_pos rfl, if_neg hy'x'.symm, if_pos rfl, hUsA c]; ring
    · rw [if_neg hmx', if_neg hmx', zero_add]
      by_cases hmy' : m = y'
      · subst hmy'; rw [if_pos rfl, if_pos rfl]; ring
      · rw [if_neg hmy', if_neg hmy']; ring
  · intro a b c d m
    rw [hGW1 a b c d m]
    have hYsum : ∑ a' : Qubit, g (c, m) (a', y) * uY (1 - sA) a' =
        if m = y' then ζ * ηB * uY (1 - sA') c else 0 := by
      simp_rw [hColY]
      by_cases hmy' : m = y'
      · subst hmy'; simp only [ite_true, hUy_eq, Matrix.smul_apply, smul_eq_mul]
        have h1 : ∑ a' : Qubit, ζ * U c a' * uY (1 - sA) a' = ζ * U.mulVec (uY (1 - sA)) c := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        rw [h1, hU1sA c]; ring
      · simp [hmy']
    rw [hYsum]
    by_cases hmx' : m = x'
    · subst hmx'; rw [if_pos rfl, if_neg hy'x'.symm, if_pos rfl, hU1sA c]; ring
    · rw [if_neg hmx', if_neg hmx', zero_add]
      by_cases hmy' : m = y'
      · subst hmy'; rw [if_pos rfl, if_pos rfl]; ring
      · rw [if_neg hmy', if_neg hmy']; ring
  · intro a b c d r hne
    have h1 : (localLiftA g * W)ᴴ ((a, b), r) ((c, d), x') ≠ 0 := by
      intro hz; apply hne
      have := congrArg star hz
      simpa [Matrix.conjTranspose_apply] using this
    rw [hAdjX' c d a b r] at h1
    by_cases hr0 : r = r0
    · exact Or.inl hr0
    · by_cases hr1 : r = r1
      · exact Or.inr hr1
      · exfalso; simp [hr0, hr1] at h1
  · intro a b c d r hne
    have h1 : (localLiftA g * W)ᴴ ((a, b), r) ((c, d), y') ≠ 0 := by
      intro hz; apply hne
      have := congrArg star hz
      simpa [Matrix.conjTranspose_apply] using this
    rw [hAdjY' c d a b r] at h1
    by_cases hr0 : r = r0
    · exact Or.inl hr0
    · by_cases hr1 : r = r1
      · exact Or.inr hr1
      · exfalso; simp [hr0, hr1] at h1

/-- **`Pure2A` Monomial-`B` Step (`pure2A_step_monoB`):**
If `W ∈ ctx.G` satisfies `Pure2A W x` (on `{x, y}`), and `h` (`localLiftB h ∈ ctx.G`) is
`IsMonomialCol h x` (sending `x ↦ x'`, unitary `Vx`) AND `IsMonomialCol h y` (sending `y ↦ y'`, unitary `Vy`),
then `Pure2A (localLiftB h * W) x'`! -/
lemma pure2A_step_monoB {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))}
    {x y r0 r1 x' y' : Qubit × B} {sA tA : Qubit}
    {UBx UBy Vx Vy : CMatrix Qubit Qubit} {z00 z10 z01 z11 : ℂ}
    (hyx : y ≠ x) (hr01 : r0 ≠ r1)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hOrth : z00 * star z01 + z10 * star z11 = 0)
    (hUBx1 : UBxᴴ * UBx = 1) (hUBx2 : UBx * UBxᴴ = 1)
    (hUBy1 : UByᴴ * UBy = 1) (hUBy2 : UBy * UByᴴ = 1)
    (hW0 : ∀ a b c d m, W ((c, d), m) ((a, b), r0) =
      uY sA c * (if m = x then z00 * star (uY tA a) * UBx d b
                 else if m = y then z10 * star (uY (1 - tA) a) * UBy d b else 0))
    (hW1 : ∀ a b c d m, W ((c, d), m) ((a, b), r1) =
      uY (1 - sA) c * (if m = x then z01 * star (uY tA a) * UBx d b
                       else if m = y then z11 * star (uY (1 - tA) a) * UBy d b else 0))
    (hRx : ∀ a b c d r, W ((c, d), x) ((a, b), r) ≠ 0 → r = r0 ∨ r = r1)
    (hRy : ∀ a b c d r, W ((c, d), y) ((a, b), r) ≠ 0 → r = r0 ∨ r = r1)
    {h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))} (hh2 : h * hᴴ = 1)
    (hVx1 : Vxᴴ * Vx = 1) (hVx2 : Vx * Vxᴴ = 1)
    (hVy1 : Vyᴴ * Vy = 1) (hVy2 : Vy * Vyᴴ = 1)
    (hColX : ∀ b d m, h (d, m) (b, x) = if m = x' then Vx d b else 0)
    (hColY : ∀ b d m, h (d, m) (b, y) = if m = y' then Vy d b else 0) :
    Pure2A (localLiftB h * W) x' := by
  have hhAdjX := isMonomialCol_conjTranspose hh2 hVx2 hColX
  have hhAdjY := isMonomialCol_conjTranspose hh2 hVy2 hColY
  have hy'x' : y' ≠ x' := by
    intro heq
    have h0 : h (0, x') (0, y) = 0 := by
      have h' := hhAdjX 0 0 y; rw [if_neg hyx, Matrix.conjTranspose_apply] at h'
      simpa using congrArg star h'
    have h1 : h (0, x') (1, y) = 0 := by
      have h' := hhAdjX 0 1 y; rw [if_neg hyx, Matrix.conjTranspose_apply] at h'
      simpa using congrArg star h'
    rw [hColY 0 0 x', if_pos heq.symm] at h0
    rw [hColY 1 0 x', if_pos heq.symm] at h1
    have hV00 := congrFun (congrFun hVy2 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two, h0, h1] at hV00
    norm_num at hV00
  refine ⟨y', r0, r1, sA, tA, Vx * UBx, Vy * UBy, z00, z10, z01, z11,
    hy'x', hr01, hz00, hz10, hz01, hz11, hOrth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (Vx * UBx)ᴴ * (Vx * UBx) = UBxᴴ * (Vxᴴ * Vx) * UBx := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hVx1, Matrix.mul_one, hUBx1]
  · calc (Vx * UBx) * (Vx * UBx)ᴴ = Vx * (UBx * UBxᴴ) * Vxᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUBx2, Matrix.mul_one, hVx2]
  · calc (Vy * UBy)ᴴ * (Vy * UBy) = UByᴴ * (Vyᴴ * Vy) * UBy := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hVy1, Matrix.mul_one, hUBy1]
  · calc (Vy * UBy) * (Vy * UBy)ᴴ = Vy * (UBy * UByᴴ) * Vyᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUBy2, Matrix.mul_one, hVy2]
  · intro a b c d m
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Qubit × B))),
      Finset.sum_pair hyx.symm]
    · simp only [Fintype.sum_prod_type, localLiftB_apply, hW0, if_neg hyx, hColX, hColY]
      by_cases hmx' : m = x'
      · subst hmx'; simp only [ite_true, if_neg hy'x'.symm, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases c <;> simp <;> ring
      · rw [if_neg hmx']
        by_cases hmy' : m = y'
        · subst hmy'; simp only [ite_true, if_neg hmx', Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases c <;> simp <;> ring
        · simp [hmx', hmy']
    · intro m' _ hm'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
      apply Finset.sum_eq_zero; intro ⟨a', b'⟩ _
      rw [hW0 a b a' b' m', if_neg hm'.1, if_neg hm'.2]; simp
  · intro a b c d m
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (Qubit × B))),
      Finset.sum_pair hyx.symm]
    · simp only [Fintype.sum_prod_type, localLiftB_apply, hW1, if_neg hyx, hColX, hColY]
      by_cases hmx' : m = x'
      · subst hmx'; simp only [ite_true, if_neg hy'x'.symm, Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases c <;> simp <;> ring
      · rw [if_neg hmx']
        by_cases hmy' : m = y'
        · subst hmy'; simp only [ite_true, if_neg hmx', Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases c <;> simp <;> ring
        · simp [hmx', hmy']
    · intro m' _ hm'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm'
      apply Finset.sum_eq_zero; intro ⟨a', b'⟩ _
      rw [hW1 a b a' b' m', if_neg hm'.1, if_neg hm'.2]; simp
  · intro a b c d r hne
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm] at hne
    have hSingle : ∀ m', m' ≠ x →
        ∑ q : Path, localLiftB h ((c, d), x') (q, m') * W (q, m') ((a, b), r) = 0 := by
      intro m' hm'
      apply Finset.sum_eq_zero; intro ⟨a', b'⟩ _
      have h0 : h (d, x') (b', m') = 0 := by
        have h' := hhAdjX d b' m'; rw [if_neg hm', Matrix.conjTranspose_apply] at h'
        simpa using congrArg star h'
      rw [localLiftB_apply, h0]; simp
    rw [Finset.sum_eq_single x (fun m' _ hm' => hSingle m' hm') (fun h' => (h' (Finset.mem_univ x)).elim)] at hne
    obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hRx a b q.1 q.2 r (right_ne_zero_of_mul hq)
  · intro a b c d r hne
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm] at hne
    have hSingle : ∀ m', m' ≠ y →
        ∑ q : Path, localLiftB h ((c, d), y') (q, m') * W (q, m') ((a, b), r) = 0 := by
      intro m' hm'
      apply Finset.sum_eq_zero; intro ⟨a', b'⟩ _
      have h0 : h (d, y') (b', m') = 0 := by
        have h' := hhAdjY d b' m'; rw [if_neg hm', Matrix.conjTranspose_apply] at h'
        simpa using congrArg star h'
      rw [localLiftB_apply, h0]; simp
    rw [Finset.sum_eq_single y (fun m' _ hm' => hSingle m' hm') (fun h' => (h' (Finset.mem_univ y)).elim)] at hne
    obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hRy a b q.1 q.2 r (right_ne_zero_of_mul hq)

/-- Subgroup of `ctx.G` generated by letters of `word` and their adjoints, preserving `ReachWord`. -/
inductive InWordGroup {B : Type} [Fintype B] [DecidableEq B] (word : List (LocalLetter B)) :
    CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) → Prop where
  | one : InWordGroup word 1
  | letterA {g} : LocalLetter.siteA g ∈ word → InWordGroup word (localLiftA g)
  | letterB {h} : LocalLetter.siteB h ∈ word → InWordGroup word (localLiftB h)
  | mul {W1 W2} : InWordGroup word W1 → InWordGroup word W2 → InWordGroup word (W1 * W2)
  | adj {W} : InWordGroup word W → InWordGroup word Wᴴ

lemma inWordGroup_mem_G {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) {word : List (LocalLetter B)}
    (hWord : ∀ l ∈ word, LocalLetter.toMatrix l ∈ ctx.G)
    {W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))} (hW : InWordGroup word W) :
    W ∈ ctx.G := by
  induction hW with
  | one => exact ctx.hG_one
  | letterA hg => exact hWord _ hg
  | letterB hh => exact hWord _ hh
  | mul _ _ ih1 ih2 => exact ctx.hG_mul _ ih1 _ ih2
  | adj _ ih => exact ctx.hG_adj _ ih

lemma inWordGroup_reachWord {B : Type} [Fintype B] [DecidableEq B]
    {word : List (LocalLetter B)}
    {W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))} (hW : InWordGroup word W) :
    ∀ {m1 m2 : Qubit × B} {q1 q2 : Path}, W (q2, m2) (q1, m1) ≠ 0 → ReachWord word m1 m2 := by
  induction hW with
  | one =>
    intro m1 m2 q1 q2 hne
    have hm : m1 = m2 := by
      by_contra h
      have h0 : (1 : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (q2, m2) (q1, m1) = 0 := by
        rw [Matrix.one_apply_ne (fun heq => h (Prod.mk.inj heq).2.symm)]
      exact hne h0
    subst hm; exact ReachWord.base
  | letterA hg =>
    intro m1 m2 ⟨a1, b1⟩ ⟨a2, b2⟩ hne
    rw [localLiftA_apply] at hne
    split_ifs at hne with hb
    · exact ReachWord.stepA ReachWord.base hg ⟨a1, a2, Or.inl (by simpa using hne)⟩
    · exact (hne (zero_mul _)).elim
  | letterB hh =>
    intro m1 m2 ⟨a1, b1⟩ ⟨a2, b2⟩ hne
    rw [localLiftB_apply] at hne
    split_ifs at hne with ha
    · exact ReachWord.stepB ReachWord.base hh ⟨b1, b2, Or.inl (by simpa using hne)⟩
    · exact (hne (zero_mul _)).elim
  | mul _ _ ih1 ih2 =>
    intro m1 m2 q1 q2 hne
    rw [Matrix.mul_apply] at hne
    obtain ⟨⟨qm, mm⟩, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact reachWord_trans (ih2 (right_ne_zero_of_mul hterm)) (ih1 (left_ne_zero_of_mul hterm))
  | adj _ ih =>
    intro m1 m2 q1 q2 hne
    rw [Matrix.conjTranspose_apply] at hne
    exact reachWord_symm (ih (fun hz => hne (by rw [hz, star_zero])))

lemma pure2A_partner_reach {B : Type} [Fintype B] [DecidableEq B]
    {word : List (LocalLetter B)}
    {W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))} (hW : InWordGroup word W)
    {x y r0 : Qubit × B} {sA tA : Qubit}
    {UBx UBy : CMatrix Qubit Qubit} {z00 z10 : ℂ}
    (hyx : y ≠ x) (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1)
    (hUBx2 : UBx * UBxᴴ = 1) (hUBy2 : UBy * UByᴴ = 1)
    (hW0 : ∀ a b c d m, W ((c, d), m) ((a, b), r0) =
      uY sA c * (if m = x then z00 * star (uY tA a) * UBx d b
                 else if m = y then z10 * star (uY (1 - tA) a) * UBy d b else 0)) :
    ReachWord word x y := by
  have hExU : ∀ U : CMatrix Qubit Qubit, U * Uᴴ = 1 → ∃ d b : Qubit, U d b ≠ 0 := by
    intro U hU
    by_contra hall; push_neg at hall
    have h0 := congrFun (congrFun hU 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, hall] at h0
    norm_num at h0
  obtain ⟨dx, bx, hbx⟩ := hExU UBx hUBx2
  obtain ⟨dy, by_, hby⟩ := hExU UBy hUBy2
  have hRx : ReachWord word r0 x := by
    apply inWordGroup_reachWord hW (q1 := (0, bx)) (q2 := (0, dx))
    rw [hW0 0 bx 0 dx x, if_pos rfl]
    exact mul_ne_zero (uY_ne_zero sA 0)
      (mul_ne_zero (mul_ne_zero (unit_phase_ne_zero hz00) (star_ne_zero.mpr (uY_ne_zero tA 0))) hbx)
  have hRy : ReachWord word r0 y := by
    apply inWordGroup_reachWord hW (q1 := (0, by_)) (q2 := (0, dy))
    rw [hW0 0 by_ 0 dy y, if_neg hyx, if_pos rfl]
    exact mul_ne_zero (uY_ne_zero sA 0)
      (mul_ne_zero (mul_ne_zero (unit_phase_ne_zero hz10) (star_ne_zero.mpr (uY_ne_zero (1 - tA) 0))) hby)
  exact reachWord_trans (reachWord_symm hRx) hRy

/-- **`¬hasB` Orbit `Y`-Monomiality (`r2_typeII_noB_orbit_YMonomial`):**
In a Type-(II, II) `QuantumContext`, if `word` has NO `IsTypeIIPairCol` `B`-letter on `S = ReachWord word m0`
and HAS an `IsTypeIIPairCol` `A`-letter `g0` at `x0 ∈ S`, then EVERY `IsMonomialCol` `A`-letter in `word`
on `S` satisfies `IsYMonomial2x2 U`! -/
theorem r2_typeII_noB_orbit_YMonomial {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (αA : ℝ) (hαA0 : 0 < αA) (hαA1 : αA < 1)
    (hSliceA : sliceSubspaceA ctx.ω.matrix =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)]))})
    (hDiagA : ∀ s b1 b2 : Qubit,
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY s a2 =
        (2 : ℂ)⁻¹ * reducedB ctx.ω.matrix b1 b2)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, LocalLetter.toMatrix l ∈ ctx.G)
    (m0 : Qubit × B)
    (hNoB : ∀ h, LocalLetter.siteB h ∈ word → ∀ m, ReachWord word m0 m → IsMonomialCol h m)
    {g0 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))} {x0 : Qubit × B}
    (hg0 : LocalLetter.siteA g0 ∈ word) (hx0 : ReachWord word m0 x0)
    (hPair0 : IsTypeIIPairCol g0 x0) :
    (∀ m, ReachWord word m0 m → ∃ W, InWordGroup word W ∧ Pure2A W m) ∧
    (∀ g, LocalLetter.siteA g ∈ word → ∀ m, ReachWord word m0 m →
      ∀ m' U, Uᴴ * U = 1 → U * Uᴴ = 1 →
      (∀ a c m1, g (c, m1) (a, m) = if m1 = m' then U c a else 0) →
      IsYMonomial2x2 U) := by
  have hPureAll : ∀ m, ReachWord word m0 m → ∃ W, InWordGroup word W ∧ Pure2A W m := by
    intro m hm
    have hReach : ReachWord word x0 m := reachWord_trans (reachWord_symm hx0) hm
    clear hm
    induction hReach with
    | base =>
      have hIn : InWordGroup word (localLiftA g0ᴴ) := by
        rw [HeadlineShadowGQuantumB1.localLiftA_conjTranspose]
        exact InWordGroup.adj (InWordGroup.letterA hg0)
      exact ⟨localLiftA g0ᴴ, hIn, pure2A_of_isTypeIIPairCol_adj hPair0⟩
    | @stepA m1 m2 g hR1 hg hEdge ih =>
      obtain ⟨W, hWIn, hPure⟩ := ih
      have hW : W ∈ ctx.G := inWordGroup_mem_G ctx hWord hWIn
      have hgG : localLiftA g ∈ ctx.G := hWord _ hg
      have hgHG : localLiftA gᴴ ∈ ctx.G := by
        rw [HeadlineShadowGQuantumB1.localLiftA_conjTranspose]; exact ctx.hG_adj _ hgG
      have hgHIn : InWordGroup word (localLiftA gᴴ) := by
        rw [HeadlineShadowGQuantumB1.localLiftA_conjTranspose]
        exact InWordGroup.adj (InWordGroup.letterA hg)
      rcases hEdge with ⟨a, c, hFwd | hBwd⟩
      · rcases r2_typeII_gate_of_mem_G ctx hB1 αA hαA0 hαA1 hSliceA g hgG m1 with hMono | hPair
        · obtain ⟨m1', U, hU1, hU2, hCol⟩ := hMono
          have hm2 : m2 = m1' := by
            by_contra hne; rw [hCol a c m2, if_neg hne] at hFwd; exact hFwd rfl
          subst hm2
          exact ⟨localLiftA g * W, InWordGroup.mul (InWordGroup.letterA hg) hWIn,
            (pure2A_step_monoA_yMonomial ctx hB1 αA hαA0 hαA1 hSliceA hDiagA hW hPure hgG hU1 hU2 hCol).2⟩
        · exact ⟨localLiftA g, InWordGroup.letterA hg, pure2A_of_isTypeIIPairCol_outputs hPair m2 ⟨a, c, hFwd⟩⟩
      · have hFwdH : gᴴ (c, m2) (a, m1) ≠ 0 := by
          rw [Matrix.conjTranspose_apply]; exact star_ne_zero.mpr hBwd
        rcases r2_typeII_gate_of_mem_G ctx hB1 αA hαA0 hαA1 hSliceA gᴴ hgHG m1 with hMono | hPair
        · obtain ⟨m1', U, hU1, hU2, hCol⟩ := hMono
          have hm2 : m2 = m1' := by
            by_contra hne; rw [hCol a c m2, if_neg hne] at hFwdH; exact hFwdH rfl
          subst hm2
          exact ⟨localLiftA gᴴ * W, InWordGroup.mul hgHIn hWIn,
            (pure2A_step_monoA_yMonomial ctx hB1 αA hαA0 hαA1 hSliceA hDiagA hW hPure hgHG hU1 hU2 hCol).2⟩
        · exact ⟨localLiftA gᴴ, hgHIn, pure2A_of_isTypeIIPairCol_outputs hPair m2 ⟨a, c, hFwdH⟩⟩
    | @stepB m1 m2 h hR1 hh hEdge ih =>
      obtain ⟨W, hWIn, hPure⟩ := ih
      have hhG : localLiftB h ∈ ctx.G := hWord _ hh
      have hhUnit := localLiftB_unitary h (ctx.hG_unit _ hhG).1
      have hm1S : ReachWord word m0 m1 := reachWord_trans hx0 hR1
      obtain ⟨y, r0, r1, sA, tA, UBx, UBy, z00, z10, z01, z11, hyx, hr01,
        hz00, hz10, hz01, hz11, hOrth, hUBx1, hUBx2, hUBy1, hUBy2, hW0, hW1, hRx, hRy⟩ := hPure
      have hyS : ReachWord word m0 y :=
        reachWord_trans hm1S (pure2A_partner_reach hWIn hyx hz00 hz10 hUBx2 hUBy2 hW0)
      rcases hEdge with ⟨b, d, hFwd | hBwd⟩
      · obtain ⟨m1', Vx, hVx1, hVx2, hColX⟩ := hNoB h hh m1 hm1S
        obtain ⟨y', Vy, hVy1, hVy2, hColY⟩ := hNoB h hh y hyS
        have hm2 : m2 = m1' := by
          by_contra hne; rw [hColX b d m2, if_neg hne] at hFwd; exact hFwd rfl
        subst hm2
        exact ⟨localLiftB h * W, InWordGroup.mul (InWordGroup.letterB hh) hWIn,
          pure2A_step_monoB hyx hr01 hz00 hz10 hz01 hz11 hOrth hUBx1 hUBx2 hUBy1 hUBy2
            hW0 hW1 hRx hRy hhUnit.2 hVx1 hVx2 hVy1 hVy2 hColX hColY⟩
      · -- Backward step `h (b, m1) (d, m2) ≠ 0`: since `m2 ∈ S`, `h` is `IsMonomialCol` at `m2` (sending `m2 ↦ m1`),
        -- so `hᴴ` is `IsMonomialCol` at `m1` (sending `m1 ↦ m2`) AND at `y` (from preimage of `y` in `S`)!
        have hm2S : ReachWord word m0 m2 := ReachWord.stepB hm1S hh ⟨b, d, Or.inr hBwd⟩
        obtain ⟨m2', Vx, hVx1, hVx2, hColX⟩ := hNoB h hh m2 hm2S
        have hm1_eq : m1 = m2' := by
          by_contra hne; rw [hColX d b m1, if_neg hne] at hBwd; exact hBwd rfl
        subst hm1_eq
        have hColXH := isMonomialCol_conjTranspose hhUnit.2 hVx2 hColX
        -- Find the preimage `y_pre` of `y` under `h` (using `h * hᴴ = 1` at `(0, y)`):
        have hPreY : ∃ y_pre : Qubit × B, ∃ b0 : Qubit, h (0, y) (b0, y_pre) ≠ 0 := by
          by_contra hall; push_neg at hall
          have h0 := congrFun (congrFun hhUnit.2 (0, y)) (0, y)
          rw [Matrix.mul_apply, Fintype.sum_prod_type] at h0
          simp only [Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h0
          have hZ : ∑ x : Qubit, ∑ y_pre : Qubit × B, h (0, y) (x, y_pre) * star (h (0, y) (x, y_pre)) = 0 := by
            apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y_pre _
            rw [hall y_pre x]; simp
          rw [hZ] at h0; norm_num at h0
        obtain ⟨y_pre, b0, hby_pre⟩ := hPreY
        have hy_preS : ReachWord word m0 y_pre := ReachWord.stepB hyS hh ⟨0, b0, Or.inr hby_pre⟩
        obtain ⟨y_img, Vy, hVy1, hVy2, hColY⟩ := hNoB h hh y_pre hy_preS
        have hy_eq : y = y_img := by
          by_contra hne; rw [hColY b0 0 y, if_neg hne] at hby_pre; exact hby_pre rfl
        subst hy_eq
        have hColYH := isMonomialCol_conjTranspose hhUnit.2 hVy2 hColY
        have hhHIn : InWordGroup word (localLiftB hᴴ) := by
          rw [HeadlineShadowGQuantumB1.localLiftB_conjTranspose]
          exact InWordGroup.adj (InWordGroup.letterB hh)
        exact ⟨localLiftB hᴴ * W, InWordGroup.mul hhHIn hWIn,
          pure2A_step_monoB hyx hr01 hz00 hz10 hz01 hz11 hOrth hUBx1 hUBx2 hUBy1 hUBy2
            hW0 hW1 hRx hRy (by simpa using hhUnit.1) (by simpa using hVx2) (by simpa using hVx1)
            (by simpa using hVy2) (by simpa using hVy1) hColXH hColYH⟩
  refine ⟨hPureAll, ?_⟩
  intro g hg m hm m' U hU1 hU2 hCol
  obtain ⟨W, hWIn, hPure⟩ := hPureAll m hm
  exact (pure2A_step_monoA_yMonomial ctx hB1 αA hαA0 hαA1 hSliceA hDiagA
    (inWordGroup_mem_G ctx hWord hWIn) hPure (hWord _ hg) hU1 hU2 hCol).1

end Rank2TypeIIHelpers

/-! ### Section 3F: Complete `¬hasB` and `¬hasA` Type-(II, II) PPT Closure -/

section Rank2TypeIINoB

private lemma qubit_eq_one_sub_of_ne {a b : Qubit} (h : a ≠ b) : a = 1 - b := by
  fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | decide

private lemma qubit_eq_or_one_sub (a b : Qubit) : a = b ∨ a = 1 - b := by
  fin_cases a <;> fin_cases b <;> first | exact Or.inl rfl | exact Or.inr (by decide)

private lemma posSemidef_transpose_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι ι) (hM : M.PosSemidef) : Mᵀ.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have hH := congrFun (congrFun hM.1.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hH
  · have hEq : star x ⬝ᵥ Mᵀ.mulVec x = star (star x) ⬝ᵥ M.mulVec (star x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hEq]
    exact hM.2 (star x)

/-- Any `M ∈ sliceSubspaceA ω` for a Type-II `ω` (`0 < α < 1`) is symmetric and satisfies
`(1 - α) * M 0 0 = (1 + α) * M 1 1`. -/
lemma r2_typeII_sym_of_sliceA (ω : CMatrix Path Path) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hSliceA : sliceSubspaceA ω =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)]))}) :
    ∀ Y ∈ sliceSubspaceA ω, Y 0 1 = Y 1 0 ∧
      ((1 - α : ℝ) : ℂ) * Y 0 0 = ((1 + α : ℝ) : ℂ) * Y 1 1 := by
  intro Y hY
  rw [hSliceA] at hY
  refine Submodule.span_induction (p := fun Y _ => Y 0 1 = Y 1 0 ∧
      ((1 - α : ℝ) : ℂ) * Y 0 0 = ((1 + α : ℝ) : ℂ) * Y 1 1) ?_ ?_ ?_ ?_ hY
  · intro X hX
    have hc2 : (((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ) * ((Real.sqrt ((1 + α) / 2) : ℝ) : ℂ)) =
        (((1 + α) / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    have hs2 : (((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ) * ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ)) =
        (((1 - α) / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    rcases hX with rfl | rfl
    · constructor
      · simp [Matrix.vecMulVec_apply]; ring
      · simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.star_def, Complex.conj_ofReal]
        rw [hc2, hs2]; push_cast; ring
    · constructor
      · simp [Matrix.vecMulVec_apply]; ring
      · simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.star_def, map_neg, Complex.conj_ofReal, mul_neg, neg_mul, neg_neg]
        rw [hc2, hs2]; push_cast; ring
  · simp
  · intro X Y _ _ ⟨hX1, hX2⟩ ⟨hY1, hY2⟩
    exact ⟨by simp [hX1, hY1], by simp only [Matrix.add_apply]; linear_combination hX2 + hY2⟩
  · intro c X _ ⟨hX1, hX2⟩
    exact ⟨by simp [hX1], by simp only [Matrix.smul_apply, smul_eq_mul]; linear_combination c * hX2⟩

/-- For any Type-II `ω` (`0 < αA < 1`), EVERY `Y_A`-matrix block
`Ω_{s1, s2} (b1, b2) := ∑ a1 a2, star (uY s1 a1) * ω (a1, b1) (a2, b2) * uY s2 a2`
has NONZERO trace (`∑ b, Ω_{s1, s2} b b ≠ 0`), hence for any unitaries `U1, U2` on `B`,
`U1 * Ω_{s1, s2} * U2ᴴ ≠ 0`! -/
lemma r2_typeII_y_block_trace_ne_zero (ω : Density Path)
    (αA : ℝ) (hαA0 : 0 < αA) (hαA1 : αA < 1)
    (hSliceA : sliceSubspaceA ω.matrix =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)]))})
    (hDiagA : ∀ s b1 b2 : Qubit,
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) * ω.matrix (a1, b1) (a2, b2) * uY s a2 =
        (2 : ℂ)⁻¹ * reducedB ω.matrix b1 b2)
    (s1 s2 : Qubit) :
    (∑ b : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit,
      star (uY s1 a1) * ω.matrix (a1, b) (a2, b) * uY s2 a2) ≠ 0 := by
  by_cases hs : s1 = s2
  · subst hs
    simp_rw [hDiagA s1]
    rw [← Finset.mul_sum]
    have hTrB : ∑ b : Qubit, reducedB ω.matrix b b = 1 := by
      have h := ω.trace_one
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, reducedB] at h ⊢
      rw [Finset.sum_comm]; exact h
    rw [hTrB, mul_one]; norm_num
  · have hSym := r2_typeII_sym_of_sliceA ω.matrix αA hαA0 hαA1 hSliceA
    have hMemRed : reducedA ω.matrix ∈ sliceSubspaceA ω.matrix := by
      refine ⟨1, ?_⟩
      ext a1 a2
      simp only [sliceALinear, LinearMap.coe_mk, AddHom.coe_mk, sliceA, reducedA, Matrix.one_apply,
        Fin.sum_univ_two]
      simp
    have hRedSym := (hSym _ hMemRed).1
    have hRedRatio := (hSym _ hMemRed).2
    have hRedTr : reducedA ω.matrix 0 0 + reducedA ω.matrix 1 1 = 1 := by
      have h := ω.trace_one
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, reducedA, Fin.sum_univ_two] at h ⊢
      exact h
    have hRedDiff : reducedA ω.matrix 0 0 - reducedA ω.matrix 1 1 = (αA : ℂ) := by
      have h1 : ((1 - αA : ℝ) : ℂ) * reducedA ω.matrix 0 0 - ((1 + αA : ℝ) : ℂ) * reducedA ω.matrix 1 1 = 0 :=
        sub_eq_zero.mpr hRedRatio
      push_cast at h1
      linear_combination h1 + (αA : ℂ) * hRedTr
    have hRedHerm : reducedA ω.matrix 1 0 = star (reducedA ω.matrix 0 1) := by
      have hH := ω.positive.1.eq
      have h0 := congrFun (congrFun hH (0, 0)) (1, 0)
      have h1 := congrFun (congrFun hH (0, 1)) (1, 1)
      simp only [Matrix.conjTranspose_apply] at h0 h1
      simp only [reducedA, Fin.sum_univ_two, star_add]
      rw [← h0, ← h1, star_star, star_star]
    have hOffIm : (reducedA ω.matrix 0 1 + reducedA ω.matrix 1 0).im = 0 := by
      rw [hRedHerm, Complex.star_def, Complex.add_im, Complex.conj_im]; ring
    have hEqSum : (∑ b : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit,
        star (uY s1 a1) * ω.matrix (a1, b) (a2, b) * uY s2 a2) =
        ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s1 a1) * reducedA ω.matrix a1 a2 * uY s2 a2 := by
      simp only [reducedA, Fin.sum_univ_two]; ring
    rw [hEqSum]
    have hinv_r : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (2 : ℝ)⁻¹ := by
      rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    intro hZ
    have hRe := congrArg Complex.re hZ
    rw [Complex.zero_re] at hRe
    have hRePos : (∑ a1 : Qubit, ∑ a2 : Qubit,
        star (uY s1 a1) * reducedA ω.matrix a1 a2 * uY s2 a2).re = αA / 2 := by
      have h01_re : (reducedA ω.matrix 0 0 - reducedA ω.matrix 1 1).re = αA := by
        rw [hRedDiff, Complex.ofReal_re]
      have hu00 : uY 0 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl
      have hu01 : uY 0 1 = Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl
      have hu10 : uY 1 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl
      have hu11 : uY 1 1 = -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl
      rcases (Fin.cases (Or.inl rfl) (fun i => Or.inr (congrArg Fin.succ (Subsingleton.elim i 0))) s1 : s1 = 0 ∨ s1 = 1) with rfl | rfl <;>
      rcases (Fin.cases (Or.inl rfl) (fun i => Or.inr (congrArg Fin.succ (Subsingleton.elim i 0))) s2 : s2 = 0 ∨ s2 = 1) with rfl | rfl
      · exact (hs rfl).elim
      · simp only [Fin.sum_univ_two, hu00, hu01, hu10, hu11, Complex.star_def, map_mul,
          Complex.conj_ofReal, Complex.conj_I]
        simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.neg_re, Complex.neg_im, Complex.add_im] at h01_re hOffIm ⊢
        linear_combination (1 / 2) * h01_re + ((reducedA ω.matrix 0 0).re - (reducedA ω.matrix 1 1).re) * hinv_r
          + ((reducedA ω.matrix 0 1).im + (reducedA ω.matrix 1 0).im) * hinv_r + (1 / 2) * hOffIm
      · simp only [Fin.sum_univ_two, hu00, hu01, hu10, hu11, Complex.star_def, map_mul,
          map_neg, Complex.conj_ofReal, Complex.conj_I]
        simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.neg_re, Complex.neg_im, Complex.add_im] at h01_re hOffIm ⊢
        linear_combination (1 / 2) * h01_re + ((reducedA ω.matrix 0 0).re - (reducedA ω.matrix 1 1).re) * hinv_r
          - ((reducedA ω.matrix 0 1).im + (reducedA ω.matrix 1 0).im) * hinv_r - (1 / 2) * hOffIm
      · exact (hs rfl).elim
    linarith [hRe, hRePos, hαA0]

lemma r2_typeII_unitary_conj_yBlock_ne_zero (ω : Density Path)
    (αA : ℝ) (hαA0 : 0 < αA) (hαA1 : αA < 1)
    (hSliceA : sliceSubspaceA ω.matrix =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)]))})
    (hDiagA : ∀ s b1 b2 : Qubit,
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) * ω.matrix (a1, b1) (a2, b2) * uY s a2 =
        (2 : ℂ)⁻¹ * reducedB ω.matrix b1 b2)
    (U1 U2 : CMatrix Qubit Qubit) (hU1 : U1ᴴ * U1 = 1) (hU2 : U2ᴴ * U2 = 1)
    (s1 s2 : Qubit) :
    ∃ d1 d2 : Qubit,
      (∑ b1 : Qubit, ∑ b2 : Qubit,
        U1 d1 b1 * (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s1 a1) * ω.matrix (a1, b1) (a2, b2) * uY s2 a2) *
          star (U2 d2 b2)) ≠ 0 := by
  let Ω : CMatrix Qubit Qubit := fun b1 b2 =>
    ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s1 a1) * ω.matrix (a1, b1) (a2, b2) * uY s2 a2
  by_contra hall; push_neg at hall
  have hM : U1 * Ω * U2ᴴ = 0 := by
    ext d1 d2
    have hEq : (U1 * Ω * U2ᴴ) d1 d2 =
        ∑ b1 : Qubit, ∑ b2 : Qubit, U1 d1 b1 * Ω b1 b2 * star (U2 d2 b2) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
    rw [hEq, Matrix.zero_apply]; exact hall d1 d2
  have hΩ0 : Ω = 0 := by
    calc Ω = (U1ᴴ * U1) * Ω * (U2ᴴ * U2) := by rw [hU1, hU2]; simp
      _ = U1ᴴ * (U1 * Ω * U2ᴴ) * U2 := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hM]; simp
  have hTr0 : ∑ b : Qubit, Ω b b = 0 := by rw [hΩ0]; simp
  exact r2_typeII_y_block_trace_ne_zero ω αA hαA0 hαA1 hSliceA hDiagA s1 s2 hTr0

/-- **Universal `Y_A`-Monomial Word Operator Invariant (`IsYMonomialWordOp`):**
On the connected component `S`, `W` acts monomial-ly in the `|uY 0⟩, |uY 1⟩` basis on `A × S` with
`2 × 2` unitaries `BOut 0 r, BOut 1 r` on `B` satisfying `IsDiagInBasis VB ((BOut 0 r)ᴴ * BOut 1 r)`. -/
def IsYMonomialWordOp {B : Type} [Fintype B] [DecidableEq B]
    (VB : CMatrix Qubit Qubit) (S : Qubit × B → Prop)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) : Prop :=
  ∃ (sOut : Qubit → Qubit × B → Qubit)
    (xOut : Qubit → Qubit × B → Qubit × B)
    (BOut : Qubit → Qubit × B → CMatrix Qubit Qubit),
    (∀ a r, S r → S (xOut a r)) ∧
    (∀ a r, S r → (BOut a r)ᴴ * BOut a r = 1 ∧ BOut a r * (BOut a r)ᴴ = 1) ∧
    (∀ a b c d r m, S r →
      W ((c, d), m) ((a, b), r) =
        (if m = xOut 0 r then uY (sOut 0 r) c * star (uY 0 a) * BOut 0 r d b else 0) +
        (if m = xOut 1 r then uY (sOut 1 r) c * star (uY 1 a) * BOut 1 r d b else 0)) ∧
    (∀ r, S r → IsDiagInBasis VB ((BOut 0 r)ᴴ * BOut 1 r))

lemma uY_completeness (a c : Qubit) :
    uY 0 c * star (uY 0 a) + uY 1 c * star (uY 1 a) = if c = a then 1 else 0 := by
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, one_div, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hu00 : uY 0 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl
  have hu01 : uY 0 1 = Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl
  have hu10 : uY 1 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl
  have hu11 : uY 1 1 = -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl
  rcases (Fin.cases (Or.inl rfl) (fun i => Or.inr (congrArg Fin.succ (Subsingleton.elim i 0))) a : a = 0 ∨ a = 1) with rfl | rfl <;>
  rcases (Fin.cases (Or.inl rfl) (fun i => Or.inr (congrArg Fin.succ (Subsingleton.elim i 0))) c : c = 0 ∨ c = 1) with rfl | rfl
  · simp only [hu00, hu10, Complex.star_def, Complex.conj_ofReal, ite_true]
    linear_combination 2 * hsq
  · simp only [hu00, hu01, hu10, hu11, Complex.star_def, Complex.conj_ofReal,
      show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
  · simp only [hu00, hu01, hu10, hu11, Complex.star_def, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I, show (0 : Qubit) ≠ 1 by decide, ite_false]; ring
  · simp only [hu01, hu11, Complex.star_def, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I, ite_true]
    linear_combination -2 * Complex.I ^ 2 * hsq - Complex.I_sq

lemma isDiagInBasis_one (V : CMatrix Qubit Qubit) (hV1 : Vᴴ * V = 1) :
    IsDiagInBasis V (1 : CMatrix Qubit Qubit) := by
  constructor <;> simp [hV1]

lemma isDiagInBasis_smul (V D : CMatrix Qubit Qubit) (z : ℂ) (hD : IsDiagInBasis V D) :
    IsDiagInBasis V (z • D) := by
  constructor
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hD.1, mul_zero]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hD.2, mul_zero]

lemma isYMonomialWordOp_one {B : Type} [Fintype B] [DecidableEq B]
    (VB : CMatrix Qubit Qubit) (hVB1 : VBᴴ * VB = 1) (S : Qubit × B → Prop) :
    IsYMonomialWordOp VB S (1 : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) := by
  refine ⟨fun a _ => a, fun _ r => r, fun _ _ => 1,
    fun _ _ hr => hr, fun _ _ _ => ⟨by simp, by simp⟩, ?_,
    fun _ _ => by simpa using isDiagInBasis_one VB hVB1⟩
  intro a b c d r m _
  by_cases hmr : m = r
  · subst hmr
    simp only [ite_true, Matrix.one_apply, Prod.mk.injEq, and_true]
    have hFac : uY 0 c * star (uY 0 a) * (if d = b then (1 : ℂ) else 0) +
        uY 1 c * star (uY 1 a) * (if d = b then (1 : ℂ) else 0) =
        (uY 0 c * star (uY 0 a) + uY 1 c * star (uY 1 a)) * (if d = b then (1 : ℂ) else 0) := by ring
    rw [hFac, uY_completeness]
    by_cases hca : c = a <;> by_cases hdb : d = b <;> simp [hca, hdb]
  · simp only [if_neg hmr, add_zero]
    rw [Matrix.one_apply_ne (fun h => hmr (Prod.mk.inj h).2)]

lemma isYMonomialWordOp_stepA {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (αA : ℝ) (hαA0 : 0 < αA) (hαA1 : αA < 1)
    (hSliceA : sliceSubspaceA ctx.ω.matrix =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)]))})
    (VB : CMatrix Qubit Qubit)
    (word : List (LocalLetter B)) (m0 : Qubit × B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgMem : LocalLetter.siteA g ∈ word) (hgG : localLiftA g ∈ ctx.G)
    (hMonoYM : ∀ m, ReachWord word m0 m → ∀ m' U, Uᴴ * U = 1 → U * Uᴴ = 1 →
      (∀ a c m1, g (c, m1) (a, m) = if m1 = m' then U c a else 0) → IsYMonomial2x2 U)
    {W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))}
    (hW : IsYMonomialWordOp VB (fun m => ReachWord word m0 m) W) :
    IsYMonomialWordOp VB (fun m => ReachWord word m0 m) (localLiftA g * W) := by
  obtain ⟨sOut, xOut, BOut, hS, hBU, hW_eq, hBDiag⟩ := hW
  -- Single-branch action of `g` on `|uY s, m⟩` for any `m ∈ S`:
  have hgAct : ∀ (s : Qubit) (m : Qubit × B), ReachWord word m0 m →
      ∃ (s' : Qubit) (m' : Qubit × B) (ζ : ℂ),
        ReachWord word m0 m' ∧ ‖ζ‖ = 1 ∧
        ∀ c m1, (∑ a' : Qubit, g (c, m1) (a', m) * uY s a') = if m1 = m' then ζ * uY s' c else 0 := by
    intro s m hm
    rcases r2_typeII_gate_of_mem_G ctx hB1 αA hαA0 hαA1 hSliceA g hgG m with hMono | hPair
    · obtain ⟨m', U, hU1, hU2, hCol⟩ := hMono
      obtain ⟨c0, z0, z1, hz0, hz1, hU0, hU1'⟩ := hMonoYM m hm m' U hU1 hU2 hCol
      have hm' : ReachWord word m0 m' := by
        have hEx : ∃ a c : Qubit, U c a ≠ 0 := by
          by_contra hall; push_neg at hall
          have h0 := congrFun (congrFun hU2 0) 0
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, hall] at h0
          norm_num at h0
        obtain ⟨a, c, hac⟩ := hEx
        exact ReachWord.stepA hm hgMem ⟨a, c, Or.inl (by rw [hCol, if_pos rfl]; exact hac)⟩
      rcases (Fin.cases (Or.inl rfl) (fun i => Or.inr (congrArg Fin.succ (Subsingleton.elim i 0))) s : s = 0 ∨ s = 1) with rfl | rfl
      · refine ⟨c0, m', z0, hm', hz0, fun c m1 => ?_⟩
        by_cases hm1 : m1 = m'
        · subst hm1; simp only [ite_true, hCol]; exact hU0 c
        · simp [hCol, hm1]
      · refine ⟨1 - c0, m', z1, hm', hz1, fun c m1 => ?_⟩
        by_cases hm1 : m1 = m'
        · subst hm1; simp only [ite_true, hCol]; exact hU1' c
        · simp [hCol, hm1]
    · obtain ⟨j, k0, k1, sG, tG, z00, z10, z01, z11, _, hk01, hz00, hz10, _, _, _, hgi, _, _, _⟩ := hPair
      have hk0S : ReachWord word m0 k0 :=
        ReachWord.stepA hm hgMem ⟨0, 0, Or.inl (by
          rw [hgi 0 0 k0, if_pos rfl]
          exact mul_ne_zero (uY_ne_zero sG 0) (mul_ne_zero (unit_phase_ne_zero hz00)
            (star_ne_zero.mpr (uY_ne_zero tG 0))))⟩
      have hk1S : ReachWord word m0 k1 :=
        ReachWord.stepA hm hgMem ⟨0, 0, Or.inl (by
          rw [hgi 0 0 k1, if_neg hk01.symm, if_pos rfl]
          exact mul_ne_zero (uY_ne_zero sG 0) (mul_ne_zero (unit_phase_ne_zero hz10)
            (star_ne_zero.mpr (uY_ne_zero (1 - tG) 0))))⟩
      by_cases hst : s = tG
      · subst hst
        refine ⟨sG, k0, z00, hk0S, hz00, fun c m1 => ?_⟩
        simp_rw [hgi]
        by_cases hm1 : m1 = k0
        · subst hm1; simp only [ite_true]
          have hE : (∑ a' : Qubit, uY sG c * (z00 * star (uY s a')) * uY s a') =
              z00 * uY sG c * vecIP (uY s) (uY s) := by
            simp only [vecIP, Fin.sum_univ_two]; ring
          rw [hE, vecIP_uY, if_pos rfl, mul_one]
        · rw [if_neg hm1]
          by_cases hm1' : m1 = k1
          · subst hm1'; simp only [if_neg hm1, ite_true]
            have hE : (∑ a' : Qubit, uY sG c * (z10 * star (uY (1 - s) a')) * uY s a') =
                z10 * uY sG c * vecIP (uY (1 - s)) (uY s) := by
              simp only [vecIP, Fin.sum_univ_two]; ring
            have hne : (1 : Qubit) - s ≠ s := by fin_cases s <;> decide
            rw [hE, vecIP_uY, if_neg hne, mul_zero]
          · simp only [if_neg hm1, if_neg hm1', mul_zero, zero_mul, Finset.sum_const_zero]
      · have hs_eq : s = 1 - tG := qubit_eq_one_sub_of_ne hst
        subst hs_eq
        refine ⟨sG, k1, z10, hk1S, hz10, fun c m1 => ?_⟩
        simp_rw [hgi]
        by_cases hm1 : m1 = k1
        · subst hm1; simp only [ite_true, if_neg hk01.symm]
          have hE : (∑ a' : Qubit, uY sG c * (z10 * star (uY (1 - tG) a')) * uY (1 - tG) a') =
              z10 * uY sG c * vecIP (uY (1 - tG)) (uY (1 - tG)) := by
            simp only [vecIP, Fin.sum_univ_two]; ring
          rw [hE, vecIP_uY, if_pos rfl, mul_one]
        · rw [if_neg hm1]
          by_cases hm1' : m1 = k0
          · subst hm1'; simp only [ite_true]
            have hE : (∑ a' : Qubit, uY sG c * (z00 * star (uY tG a')) * uY (1 - tG) a') =
                z00 * uY sG c * vecIP (uY tG) (uY (1 - tG)) := by
              simp only [vecIP, Fin.sum_univ_two]; ring
            have hne : tG ≠ (1 : Qubit) - tG := by fin_cases tG <;> decide
            rw [hE, vecIP_uY, if_neg hne, mul_zero]
          · simp only [if_neg hm1, if_neg hm1', mul_zero, zero_mul, Finset.sum_const_zero]
  choose sF mF ζF hS' hζ' hAct using fun (s : Qubit) (m : Qubit × B) (hm : ReachWord word m0 m) => hgAct s m hm
  let sOut' : Qubit → Qubit × B → Qubit := fun a r =>
    if hr : ReachWord word m0 r then sF (sOut a r) (xOut a r) (hS a r hr) else 0
  let xOut' : Qubit → Qubit × B → Qubit × B := fun a r =>
    if hr : ReachWord word m0 r then mF (sOut a r) (xOut a r) (hS a r hr) else r
  let ζOut' : Qubit → Qubit × B → ℂ := fun a r =>
    if hr : ReachWord word m0 r then ζF (sOut a r) (xOut a r) (hS a r hr) else 1
  let BOut' : Qubit → Qubit × B → CMatrix Qubit Qubit := fun a r => ζOut' a r • BOut a r
  refine ⟨sOut', xOut', BOut', ?_, ?_, ?_, ?_⟩
  · intro a r hr; simp only [xOut', dif_pos hr]; exact hS' _ _ _
  · intro a r hr
    have hζ1 : ‖ζOut' a r‖ = 1 := by simp only [ζOut', dif_pos hr]; exact hζ' _ _ _
    have hU := hBU a r hr
    constructor
    · ext i j
      have h1 := congrFun (congrFun hU.1 i) j
      simp only [BOut', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        star_mul'] at h1 ⊢
      calc ∑ x : Qubit, star (ζOut' a r) * star (BOut a r x i) * (ζOut' a r * BOut a r x j)
          = (star (ζOut' a r) * ζOut' a r) * ∑ x : Qubit, star (BOut a r x i) * BOut a r x j := by
              simp only [Fin.sum_univ_two]; ring
        _ = (1 : CMatrix Qubit Qubit) i j := by rw [unit_phase_star_mul_self hζ1, one_mul, h1]
    · ext i j
      have h2 := congrFun (congrFun hU.2 i) j
      simp only [BOut', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        star_mul'] at h2 ⊢
      calc ∑ x : Qubit, ζOut' a r * BOut a r i x * (star (ζOut' a r) * star (BOut a r j x))
          = (ζOut' a r * star (ζOut' a r)) * ∑ x : Qubit, BOut a r i x * star (BOut a r j x) := by
              simp only [Fin.sum_univ_two]; ring
        _ = (1 : CMatrix Qubit Qubit) i j := by rw [unit_phase_mul_star_self hζ1, one_mul, h2]
  · intro a b c d r m hr
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    have hCol : ∀ m' : Qubit × B,
        ∑ q : Path, localLiftA g ((c, d), m) (q, m') * W (q, m') ((a, b), r) =
          (if m' = xOut 0 r then (∑ a' : Qubit, g (c, m) (a', xOut 0 r) * uY (sOut 0 r) a') *
            star (uY 0 a) * BOut 0 r d b else 0) +
          (if m' = xOut 1 r then (∑ a' : Qubit, g (c, m) (a', xOut 1 r) * uY (sOut 1 r) a') *
            star (uY 1 a) * BOut 1 r d b else 0) := by
      intro m'
      rw [Fintype.sum_prod_type]
      simp_rw [localLiftA_apply, hW_eq a b _ _ r m' hr]
      by_cases h0 : m' = xOut 0 r <;> by_cases h1 : m' = xOut 1 r
      · subst h0; simp only [ite_true, h1, Fin.sum_univ_two]
        fin_cases d <;> simp <;> ring
      · subst h0; simp only [ite_true, if_neg h1, add_zero, Fin.sum_univ_two]
        fin_cases d <;> simp <;> ring
      · subst h1; simp only [ite_true, if_neg h0, zero_add, Fin.sum_univ_two]
        fin_cases d <;> simp <;> ring
      · simp [h0, h1]
    simp_rw [hCol]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hAct (sOut 0 r) (xOut 0 r) (hS 0 r hr) c m,
        hAct (sOut 1 r) (xOut 1 r) (hS 1 r hr) c m]
    simp only [sOut', xOut', BOut', ζOut', dif_pos hr, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · intro r hr
    have hEq : (BOut' 0 r)ᴴ * BOut' 1 r = (star (ζOut' 0 r) * ζOut' 1 r) • ((BOut 0 r)ᴴ * BOut 1 r) := by
      ext i j
      simp only [BOut', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        star_mul', Fin.sum_univ_two]
      ring
    rw [hEq]
    exact isDiagInBasis_smul VB _ _ (hBDiag r hr)

set_option maxHeartbeats 600000 in
lemma isYMonomialWordOp_stepB {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (αA : ℝ) (hαA0 : 0 < αA) (hαA1 : αA < 1)
    (hSliceA : sliceSubspaceA ctx.ω.matrix =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)]))})
    (hDiagA : ∀ s b1 b2 : Qubit,
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY s a2 =
        (2 : ℂ)⁻¹ * reducedB ctx.ω.matrix b1 b2)
    (VB : CMatrix Qubit Qubit) (hVB1 : VBᴴ * VB = 1) (hVB2 : VB * VBᴴ = 1)
    (dB0 dB1 : ℝ) (hdB0 : 0 < dB0) (hdB1 : 0 < dB1) (hdB01 : dB0 ≠ dB1)
    (hωBDiag : VBᴴ * reducedB ctx.ω.matrix * VB = Matrix.diagonal ![(dB0 : ℂ), (dB1 : ℂ)])
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G) (m0 : Qubit × B)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hhMem : LocalLetter.siteB h ∈ word) (hhG : localLiftB h ∈ ctx.G)
    (hMonoB : ∀ m, ReachWord word m0 m → IsMonomialCol h m)
    {W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))}
    (hWIn : InWordGroup word W)
    (hW : IsYMonomialWordOp VB (fun m => ReachWord word m0 m) W) :
    IsYMonomialWordOp VB (fun m => ReachWord word m0 m) (localLiftB h * W) := by
  obtain ⟨sOut, xOut, BOut, hS, hBU, hW_eq, hBDiag⟩ := hW
  have hWG : W ∈ ctx.G := inWordGroup_mem_G ctx hWord hWIn
  have hWUnit := ctx.hG_unit _ hWG
  have hW'G : localLiftB h * W ∈ ctx.G := ctx.hG_mul _ hhG _ hWG
  have hhUnit := localLiftB_unitary h (ctx.hG_unit _ hhG).1
  choose σh Vh hVh1 hVh2 hColH using fun (m : Qubit × B) (hm : ReachWord word m0 m) => hMonoB m hm
  have hσS : ∀ m (hm : ReachWord word m0 m), ReachWord word m0 (σh m hm) := by
    intro m hm
    have hEx : ∃ b d : Qubit, Vh m hm d b ≠ 0 := by
      by_contra hall; push_neg at hall
      have h0 := congrFun (congrFun (hVh2 m hm) 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, hall] at h0
      norm_num at h0
    obtain ⟨b, d, hbd⟩ := hEx
    exact ReachWord.stepB hm hhMem ⟨b, d, Or.inl (by rw [hColH m hm, if_pos rfl]; exact hbd)⟩
  have hσInj : ∀ m1 (hm1 : ReachWord word m0 m1) m2 (hm2 : ReachWord word m0 m2),
      σh m1 hm1 = σh m2 hm2 → m1 = m2 := by
    intro m1 hm1 m2 hm2 heq
    by_contra hne
    have h0 := congrFun (congrFun hhUnit.1 (0, m1)) (0, m2)
    have h0' : (hᴴ * h) (0, m1) (0, m2) = 0 := by
      rw [h0]; exact Matrix.one_apply_ne (fun hp => hne (Prod.mk.inj hp).2)
    have hRHS : (hᴴ * h) (0, m1) (0, m2) = ((Vh m1 hm1)ᴴ * Vh m2 hm2) 0 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (σh m1 hm1)]
      · simp only [Matrix.conjTranspose_apply, hColH m1 hm1, hColH m2 hm2, heq, ite_true,
          Matrix.mul_apply]
      · intro m' _ hm'
        apply Finset.sum_eq_zero; intro d _
        simp [Matrix.conjTranspose_apply, hColH m1 hm1, hm']
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    -- Actually take ANY `(b1, b2)` where `((Vh m1)ᴴ * Vh m2) b1 b2 ≠ 0`:
    have hEx : ∃ b1 b2 : Qubit, ((Vh m1 hm1)ᴴ * Vh m2 hm2) b1 b2 ≠ 0 := by
      by_contra hall; push_neg at hall
      have hM : (Vh m1 hm1)ᴴ * Vh m2 hm2 = 0 := by ext i j; exact hall i j
      have hV2 : Vh m2 hm2 = 0 := by
        calc Vh m2 hm2 = (Vh m1 hm1 * (Vh m1 hm1)ᴴ) * Vh m2 hm2 := by rw [hVh2 m1 hm1, Matrix.one_mul]
          _ = Vh m1 hm1 * ((Vh m1 hm1)ᴴ * Vh m2 hm2) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hM, Matrix.mul_zero]
      have h1 := congrFun (congrFun (hVh2 m2 hm2) 0) 0
      rw [hV2] at h1; simp at h1
    obtain ⟨b1, b2, hb12⟩ := hEx
    have h1 := congrFun (congrFun hhUnit.1 (b1, m1)) (b2, m2)
    have h1' : (hᴴ * h) (b1, m1) (b2, m2) = 0 := by
      rw [h1]; exact Matrix.one_apply_ne (fun hp => hne (Prod.mk.inj hp).2)
    have hRHS' : (hᴴ * h) (b1, m1) (b2, m2) = ((Vh m1 hm1)ᴴ * Vh m2 hm2) b1 b2 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (σh m1 hm1)]
      · simp only [Matrix.conjTranspose_apply, hColH m1 hm1, hColH m2 hm2, heq, ite_true,
          Matrix.mul_apply]
      · intro m' _ hm'
        apply Finset.sum_eq_zero; intro d _
        simp [Matrix.conjTranspose_apply, hColH m1 hm1, hm']
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    exact hb12 (hRHS'.symm.trans h1')
  let xOut' : Qubit → Qubit × B → Qubit × B := fun a r =>
    if hr : ReachWord word m0 r then σh (xOut a r) (hS a r hr) else r
  let BOut' : Qubit → Qubit × B → CMatrix Qubit Qubit := fun a r =>
    if hr : ReachWord word m0 r then Vh (xOut a r) (hS a r hr) * BOut a r else 1
  have hS' : ∀ a r, ReachWord word m0 r → ReachWord word m0 (xOut' a r) := by
    intro a r hr; simp only [xOut', dif_pos hr]; exact hσS _ _
  have hBU' : ∀ a r, ReachWord word m0 r → (BOut' a r)ᴴ * BOut' a r = 1 ∧ BOut' a r * (BOut' a r)ᴴ = 1 := by
    intro a r hr
    simp only [BOut', dif_pos hr]
    set V := Vh (xOut a r) (hS a r hr)
    have hV1 : Vᴴ * V = 1 := hVh1 (xOut a r) (hS a r hr)
    have hV2 : V * Vᴴ = 1 := hVh2 (xOut a r) (hS a r hr)
    have hB := hBU a r hr
    constructor
    · calc (V * BOut a r)ᴴ * (V * BOut a r)
          = (BOut a r)ᴴ * (Vᴴ * V) * BOut a r := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hV1, Matrix.mul_one, hB.1]
    · calc (V * BOut a r) * (V * BOut a r)ᴴ
          = V * (BOut a r * (BOut a r)ᴴ) * Vᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hB.2, Matrix.mul_one, hV2]
  have hW'_eq : ∀ a b c d r m, ReachWord word m0 r →
      (localLiftB h * W) ((c, d), m) ((a, b), r) =
        (if m = xOut' 0 r then uY (sOut 0 r) c * star (uY 0 a) * BOut' 0 r d b else 0) +
        (if m = xOut' 1 r then uY (sOut 1 r) c * star (uY 1 a) * BOut' 1 r d b else 0) := by
    intro a b c d r m hr
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    have hCol : ∀ m' : Qubit × B,
        ∑ q : Path, localLiftB h ((c, d), m) (q, m') * W (q, m') ((a, b), r) =
          (if m' = xOut 0 r then (if m = xOut' 0 r then uY (sOut 0 r) c * star (uY 0 a) * BOut' 0 r d b else 0) else 0) +
          (if m' = xOut 1 r then (if m = xOut' 1 r then uY (sOut 1 r) c * star (uY 1 a) * BOut' 1 r d b else 0) else 0) := by
      intro m'
      rw [Fintype.sum_prod_type]
      simp_rw [localLiftB_apply, hW_eq a b _ _ r m' hr]
      by_cases h0 : m' = xOut 0 r <;> by_cases h1 : m' = xOut 1 r
      · subst h0; simp only [ite_true, h1, Fin.sum_univ_two]
        have hVeq : Vh (xOut 0 r) (hS 0 r hr) = Vh (xOut 1 r) (hS 1 r hr) := by congr 1
        simp_rw [hColH (xOut 1 r) (hS 1 r hr)]
        simp only [xOut', BOut', dif_pos hr, Matrix.mul_apply, Fin.sum_univ_two, h1, hVeq]
        by_cases hm : m = σh (xOut 1 r) (hS 1 r hr) <;> fin_cases c <;> simp [hm] <;> ring
      · subst h0; simp only [ite_true, if_neg h1, add_zero, Fin.sum_univ_two]
        simp_rw [hColH (xOut 0 r) (hS 0 r hr)]
        simp only [xOut', BOut', dif_pos hr, Matrix.mul_apply, Fin.sum_univ_two]
        by_cases hm : m = σh (xOut 0 r) (hS 0 r hr) <;> fin_cases c <;> simp [hm] <;> ring
      · subst h1; simp only [ite_true, if_neg h0, zero_add, Fin.sum_univ_two]
        simp_rw [hColH (xOut 1 r) (hS 1 r hr)]
        simp only [xOut', BOut', dif_pos hr, Matrix.mul_apply, Fin.sum_univ_two]
        by_cases hm : m = σh (xOut 1 r) (hS 1 r hr) <;> fin_cases c <;> simp [hm] <;> ring
      · simp [h0, h1]
    simp_rw [hCol]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- Bijectivity of `f : Qubit × {r // ReachWord word m0 r} → Qubit × {r // ReachWord word m0 r}`!
  let SubS := {r : Qubit × B // ReachWord word m0 r}
  let f : Qubit × SubS → Qubit × SubS := fun p => (sOut p.1 p.2.1, ⟨xOut p.1 p.2.1, hS p.1 p.2.1 p.2.2⟩)
  have hfInj : Function.Injective f := by
    intro ⟨a1, ⟨r1, hr1⟩⟩ ⟨a2, ⟨r2, hr2⟩⟩ heq
    have hsEq : sOut a1 r1 = sOut a2 r2 := (Prod.mk.inj heq).1
    have hxEq : xOut a1 r1 = xOut a2 r2 := congrArg Subtype.val (Prod.mk.inj heq).2
    by_contra hne
    have hExB : ∃ b1 b2 : Qubit, ((BOut a1 r1)ᴴ * BOut a2 r2) b1 b2 ≠ 0 := by
      by_contra hall; push_neg at hall
      have hM : (BOut a1 r1)ᴴ * BOut a2 r2 = 0 := by ext i j; exact hall i j
      have hZ : BOut a2 r2 = 0 := by
        calc BOut a2 r2 = (BOut a1 r1 * (BOut a1 r1)ᴴ) * BOut a2 r2 := by rw [(hBU a1 r1 hr1).2, Matrix.one_mul]
          _ = BOut a1 r1 * ((BOut a1 r1)ᴴ * BOut a2 r2) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hM, Matrix.mul_zero]
      have h1 := congrFun (congrFun (hBU a2 r2 hr2).2 0) 0
      rw [hZ] at h1; simp at h1
    obtain ⟨b1, b2, hb12⟩ := hExB
    -- Compute `∑ c d m, star (W_a1) * W_a2` where `W_a = ∑ a', W (·, m) ((a', b), r) * uY a a'`:
    have hWvec : ∀ a b r (hr : ReachWord word m0 r) c d m,
        (∑ a' : Qubit, W ((c, d), m) ((a', b), r) * uY a a') =
          if m = xOut a r then uY (sOut a r) c * BOut a r d b else 0 := by
      intro a b r hr c d m
      simp_rw [hW_eq _ b c d r m hr]
      have hS0 : (∑ a' : Qubit, (if m = xOut 0 r then uY (sOut 0 r) c * star (uY 0 a') * BOut 0 r d b else 0) * uY a a') =
          if m = xOut 0 r then uY (sOut 0 r) c * BOut 0 r d b * vecIP (uY 0) (uY a) else 0 := by
        by_cases hm : m = xOut 0 r
        · simp only [if_pos hm, vecIP, Fin.sum_univ_two]; ring
        · simp [hm]
      have hS1 : (∑ a' : Qubit, (if m = xOut 1 r then uY (sOut 1 r) c * star (uY 1 a') * BOut 1 r d b else 0) * uY a a') =
          if m = xOut 1 r then uY (sOut 1 r) c * BOut 1 r d b * vecIP (uY 1) (uY a) else 0 := by
        by_cases hm : m = xOut 1 r
        · simp only [if_pos hm, vecIP, Fin.sum_univ_two]; ring
        · simp [hm]
      simp_rw [add_mul, Finset.sum_add_distrib, hS0, hS1, vecIP_uY]
      rcases (Fin.cases (Or.inl rfl) (fun i => Or.inr (congrArg Fin.succ (Subsingleton.elim i 0))) a : a = 0 ∨ a = 1) with rfl | rfl <;>
        simp
    have hIP_zero : ∑ m : Qubit × B, ∑ c : Qubit, ∑ d : Qubit,
        star (∑ a' : Qubit, W ((c, d), m) ((a', b1), r1) * uY a1 a') *
        (∑ a' : Qubit, W ((c, d), m) ((a', b2), r2) * uY a2 a') = 0 := by
      have hExpand : (∑ m : Qubit × B, ∑ c : Qubit, ∑ d : Qubit,
          star (∑ a' : Qubit, W ((c, d), m) ((a', b1), r1) * uY a1 a') *
          (∑ a' : Qubit, W ((c, d), m) ((a', b2), r2) * uY a2 a')) =
          ∑ a1' : Qubit, ∑ a2' : Qubit, star (uY a1 a1') * uY a2 a2' *
            (Wᴴ * W) ((a1', b1), r1) ((a2', b2), r2) := by
        have h1 : ∀ a1' a2' : Qubit, (Wᴴ * W) ((a1', b1), r1) ((a2', b2), r2) =
            ∑ m : Qubit × B, ∑ c : Qubit, ∑ d : Qubit,
              star (W ((c, d), m) ((a1', b1), r1)) * W ((c, d), m) ((a2', b2), r2) := by
          intro a1' a2'
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Fintype.sum_prod_type]
          simp only [Matrix.conjTranspose_apply]
        simp_rw [h1]
        have hPull : (∑ a1' : Qubit, ∑ a2' : Qubit,
            star (uY a1 a1') * uY a2 a2' * ∑ m : Qubit × B, ∑ c : Qubit, ∑ d : Qubit,
              star (W ((c, d), m) ((a1', b1), r1)) * W ((c, d), m) ((a2', b2), r2)) =
            ∑ m : Qubit × B, ∑ a1' : Qubit, ∑ a2' : Qubit,
              star (uY a1 a1') * uY a2 a2' * ∑ c : Qubit, ∑ d : Qubit,
                star (W ((c, d), m) ((a1', b1), r1)) * W ((c, d), m) ((a2', b2), r2) := by
          calc _ = ∑ a1' : Qubit, ∑ a2' : Qubit, ∑ m : Qubit × B,
                star (uY a1 a1') * uY a2 a2' * ∑ c : Qubit, ∑ d : Qubit,
                  star (W ((c, d), m) ((a1', b1), r1)) * W ((c, d), m) ((a2', b2), r2) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
            _ = ∑ a1' : Qubit, ∑ m : Qubit × B, ∑ a2' : Qubit,
                star (uY a1 a1') * uY a2 a2' * ∑ c : Qubit, ∑ d : Qubit,
                  star (W ((c, d), m) ((a1', b1), r1)) * W ((c, d), m) ((a2', b2), r2) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [hPull]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Fin.sum_univ_two, star_add, star_mul']; ring
      rw [hExpand, hWUnit.1]
      by_cases hr12 : r1 = r2
      · subst hr12
        have ha12 : a1 ≠ a2 := fun h => hne (by subst h; rfl)
        have hDiag : ∀ a1' a2' : Qubit,
            star (uY a1 a1') * uY a2 a2' * (1 : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) ((a1', b1), r1) ((a2', b2), r1) =
            if a1' = a2' ∧ b1 = b2 then star (uY a1 a1') * uY a2 a1' else 0 := by
          intro a1' a2'
          by_cases h1 : a1' = a2' <;> by_cases h2 : b1 = b2 <;> simp [Matrix.one_apply, h1, h2]
        simp_rw [hDiag]
        by_cases hb : b1 = b2
        · subst hb; simp only [and_true, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          exact (vecIP_uY a1 a2).trans (if_neg ha12)
        · simp [hb]
      · apply Finset.sum_eq_zero; intro a1' _; apply Finset.sum_eq_zero; intro a2' _
        rw [Matrix.one_apply_ne (fun h => hr12 (Prod.mk.inj h).2), mul_zero]
    simp_rw [hWvec a1 b1 r1 hr1, hWvec a2 b2 r2 hr2] at hIP_zero
    rw [Finset.sum_eq_single (xOut a1 r1)] at hIP_zero
    · simp only [ite_true, hxEq] at hIP_zero
      have hFact : (∑ c : Qubit, ∑ d : Qubit,
          star (uY (sOut a1 r1) c * BOut a1 r1 d b1) * (uY (sOut a2 r2) c * BOut a2 r2 d b2)) =
          vecIP (uY (sOut a1 r1)) (uY (sOut a2 r2)) * ((BOut a1 r1)ᴴ * BOut a2 r2) b1 b2 := by
        simp only [vecIP, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul']
        ring
      rw [hFact, hsEq, vecIP_uY, if_pos rfl, one_mul] at hIP_zero
      exact hb12 hIP_zero
    · intro m _ hm; simp [hm]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hfSurj : Function.Surjective f := Finite.surjective_of_injective hfInj
  -- Prove `IsDiagInBasis VB ((BOut' 0 r)ᴴ * BOut' 1 r)` for EVERY `r ∈ S`!
  refine ⟨sOut, xOut', BOut', hS', hBU', hW'_eq, ?_⟩
  intro r hr
  by_cases hxy : xOut 0 r = xOut 1 r
  · -- Case 1: `xOut 0 r = xOut 1 r` ⇒ `Vh` cancels!
    have hEq : (BOut' 0 r)ᴴ * BOut' 1 r = (BOut 0 r)ᴴ * BOut 1 r := by
      simp only [BOut', dif_pos hr]
      have hVeq : Vh (xOut 0 r) (hS 0 r hr) = Vh (xOut 1 r) (hS 1 r hr) := by
        congr 1
      rw [hVeq]
      calc (Vh (xOut 1 r) (hS 1 r hr) * BOut 0 r)ᴴ * (Vh (xOut 1 r) (hS 1 r hr) * BOut 1 r)
          = (BOut 0 r)ᴴ * ((Vh (xOut 1 r) (hS 1 r hr))ᴴ * Vh (xOut 1 r) (hS 1 r hr)) * BOut 1 r := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (BOut 0 r)ᴴ * BOut 1 r := by rw [hVh1, Matrix.mul_one]
    rw [hEq]; exact hBDiag r hr
  · -- Case 2: `x := xOut 0 r ≠ xOut 1 r =: y`!
    set x := xOut 0 r
    set y := xOut 1 r
    obtain ⟨⟨a', ⟨r', hr'⟩⟩, hf_eq⟩ := hfSurj (1 - sOut 0 r, ⟨x, hS 0 r hr⟩)
    have hsa' : sOut a' r' = 1 - sOut 0 r := (Prod.mk.inj hf_eq).1
    have hxa' : xOut a' r' = x := congrArg Subtype.val (Prod.mk.inj hf_eq).2
    have hr'ne : r' ≠ r := by
      intro heq; subst heq
      rcases (Fin.cases (Or.inl rfl) (fun i => Or.inr (congrArg Fin.succ (Subsingleton.elim i 0))) a' : a' = 0 ∨ a' = 1) with rfl | rfl
      · have : sOut 0 r' ≠ 1 - sOut 0 r' := by generalize sOut 0 r' = s; fin_cases s <;> decide
        exact this hsa'
      · exact hxy hxa'.symm
    have hx_ne_z : xOut (1 - a') r' ≠ x := by
      intro hzx
      have hs_ne : sOut (1 - a') r' ≠ sOut a' r' := by
        intro hse
        have hInj := hfInj (a₁ := (1 - a', ⟨r', hr'⟩)) (a₂ := (a', ⟨r', hr'⟩))
          (Prod.ext hse (Subtype.ext (hzx.trans hxa'.symm)))
        have : (1 : Qubit) - a' ≠ a' := by fin_cases a' <;> decide
        exact this (Prod.mk.inj hInj).1
      have hs_eq : sOut (1 - a') r' = sOut 0 r := by
        rw [hsa'] at hs_ne
        have h1 := qubit_eq_one_sub_of_ne hs_ne
        have hinv : (1 : Qubit) - (1 - sOut 0 r) = sOut 0 r := by
          generalize sOut 0 r = s0; fin_cases s0 <;> decide
        exact h1.trans hinv
      have hInj := hfInj (a₁ := (1 - a', ⟨r', hr'⟩)) (a₂ := (0, ⟨r, hr⟩))
        (Prod.ext hs_eq (Subtype.ext hzx))
      exact hr'ne (congrArg Subtype.val (Prod.mk.inj hInj).2)
    -- Substep A: `xOut (1 - a') r' = y` (via `b1_annihilates_matter W r r'`)!
    have hzy : xOut (1 - a') r' = y := by
      by_contra hne_y
      have hAnn := b1_annihilates_matter ctx hB1 W hWG r r' hr'ne.symm
      obtain ⟨d1, d2, hd12⟩ := r2_typeII_unitary_conj_yBlock_ne_zero ctx.ω αA hαA0 hαA1 hSliceA hDiagA
        (BOut 0 r) (BOut a' r') (hBU 0 r hr).1 (hBU a' r' hr').1 0 a'
      have hZ : ∑ c1 : Qubit, ∑ c2 : Qubit,
          star (uY (sOut 0 r) c1) *
            partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit r r') * Wᴴ) (c1, d1) (c2, d2) *
            uY (1 - sOut 0 r) c2 = 0 := by
        rw [hAnn]; simp
      have hEntry : ∀ c1 c2 : Qubit,
          partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit r r') * Wᴴ) (c1, d1) (c2, d2) =
          uY (sOut 0 r) c1 * star (uY (1 - sOut 0 r) c2) *
            ∑ b1 : Qubit, ∑ b2 : Qubit, BOut 0 r d1 b1 *
              (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 0 a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY a' a2) *
              star (BOut a' r' d2 b2) := by
        intro c1 c2
        have hRed : ∀ m : Qubit × B,
            (W * (ctx.ω.matrix ⊗ₖ matUnit r r') * Wᴴ) ((c1, d1), m) ((c2, d2), m) =
            ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
              W ((c1, d1), m) ((a1, b1), r) * ctx.ω.matrix (a1, b1) (a2, b2) *
                star (W ((c2, d2), m) ((a2, b2), r')) := by
          intro m
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r']
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r]
            · rw [Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b1 _ => by
                simp only [Matrix.kroneckerMap_apply, matUnit, ite_true, and_self, mul_one,
                  Matrix.conjTranspose_apply]
            · intro r1 _ hr1; apply Finset.sum_eq_zero; intro q _
              simp [Matrix.kroneckerMap_apply, matUnit, hr1]
            · intro h'; exact (h' (Finset.mem_univ r)).elim
          · intro r2 _ hr2; apply Finset.sum_eq_zero; intro q _
            have h0 : (W * (ctx.ω.matrix ⊗ₖ matUnit r r')) ((c1, d1), m) (q, r2) = 0 := by
              rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro ⟨q1, r1⟩ _
              simp [Matrix.kroneckerMap_apply, matUnit, hr2]
            rw [h0, zero_mul]
          · intro h'; exact (h' (Finset.mem_univ r')).elim
        change ∑ m : Qubit × B, (W * (ctx.ω.matrix ⊗ₖ matUnit r r') * Wᴴ) ((c1, d1), m) ((c2, d2), m) = _
        simp_rw [hRed]
        rw [Finset.sum_eq_single x]
        · simp_rw [hW_eq _ _ c1 d1 r x hr, hW_eq _ _ c2 d2 r' x hr']
          have hx0 : x = xOut 0 r := rfl
          have hx1 : x ≠ xOut 1 r := hxy
          have ha'cases : a' = 0 ∨ a' = 1 :=
            Fin.cases (Or.inl rfl) (fun i => Or.inr (congrArg Fin.succ (Subsingleton.elim i 0))) a'
          rcases ha'cases with ha0 | ha1
          · subst ha0
            have h10 : (1 : Qubit) - 0 = 1 := by decide
            rw [h10] at hx_ne_z
            simp only [if_pos hx0, if_neg hx1, if_pos hxa'.symm, if_neg (Ne.symm hx_ne_z), add_zero, hsa']
            simp only [Fin.sum_univ_two, star_mul', star_star]; ring
          · subst ha1
            have h11 : (1 : Qubit) - 1 = 0 := by decide
            rw [h11] at hx_ne_z
            simp only [if_pos hx0, if_neg hx1, if_pos hxa'.symm, if_neg (Ne.symm hx_ne_z), add_zero, zero_add, hsa']
            simp only [Fin.sum_univ_two, star_mul', star_star]; ring
        · intro m _ hmx
          apply Finset.sum_eq_zero; intro a2 _; apply Finset.sum_eq_zero; intro b2 _
          apply Finset.sum_eq_zero; intro a1 _; apply Finset.sum_eq_zero; intro b1 _
          rw [hW_eq a1 b1 c1 d1 r m hr, hW_eq a2 b2 c2 d2 r' m hr']
          by_cases hmy : m = y
          · subst hmy
            have h0 : y ≠ xOut a' r' := by rw [hxa']; exact Ne.symm hxy
            have h1 : y ≠ xOut (1 - a') r' := Ne.symm hne_y
            have ha'cases : a' = 0 ∨ a' = 1 :=
              Fin.cases (Or.inl rfl) (fun i => Or.inr (congrArg Fin.succ (Subsingleton.elim i 0))) a'
            rcases ha'cases with rfl | rfl
            · have h10 : (1 : Qubit) - 0 = 1 := by decide
              rw [h10] at h1; simp [h0, h1]
            · have h11 : (1 : Qubit) - 1 = 0 := by decide
              rw [h11] at h1; simp [h0, h1]
          · have hmx0 : m ≠ xOut 0 r := hmx
            have hmy1 : m ≠ xOut 1 r := hmy
            simp [hmx0, hmy1]
        · intro h'; exact (h' (Finset.mem_univ x)).elim
      simp_rw [hEntry] at hZ
      have hFact : (∑ c1 : Qubit, ∑ c2 : Qubit,
          star (uY (sOut 0 r) c1) * (uY (sOut 0 r) c1 * star (uY (1 - sOut 0 r) c2) *
            ∑ b1 : Qubit, ∑ b2 : Qubit, BOut 0 r d1 b1 *
              (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 0 a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY a' a2) *
              star (BOut a' r' d2 b2)) * uY (1 - sOut 0 r) c2) =
          vecIP (uY (sOut 0 r)) (uY (sOut 0 r)) * vecIP (uY (1 - sOut 0 r)) (uY (1 - sOut 0 r)) *
          (∑ b1 : Qubit, ∑ b2 : Qubit, BOut 0 r d1 b1 *
            (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 0 a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY a' a2) *
            star (BOut a' r' d2 b2)) := by
        simp only [vecIP, Fin.sum_univ_two]; ring
      rw [hFact, vecIP_uY, vecIP_uY, if_pos rfl, if_pos rfl, one_mul, one_mul] at hZ
      exact hd12 hZ
    -- Substep B: `a' = 0` (via `b1_annihilates_matter Wᴴ x y`)!
    have ha'0 : a' = 0 := by
      rcases (Fin.cases (Or.inl rfl) (fun i => Or.inr (congrArg Fin.succ (Subsingleton.elim i 0))) a' : a' = 0 ∨ a' = 1) with rfl | rfl
      · rfl
      · exfalso
        have h11 : (1 : Qubit) - 1 = 0 := by decide
        rw [h11] at hzy
        have hWAdjG : Wᴴ ∈ ctx.G := ctx.hG_adj _ hWG
        have hAnnAdj := b1_annihilates_matter ctx hB1 Wᴴ hWAdjG x y hxy
        simp only [Matrix.conjTranspose_conjTranspose] at hAnnAdj
        -- Only `r` and `r'` have nonzero `W ((·), x) ((·), r1)`:
        have hSuppX : ∀ a b c d r1, W ((a, b), x) ((c, d), r1) ≠ 0 → r1 = r ∨ r1 = r' := by
          intro a b c d r1 hne
          have hr1S : ReachWord word m0 r1 :=
            reachWord_trans (hS 0 r hr) (reachWord_symm (inWordGroup_reachWord hWIn hne))
          rw [hW_eq c d a b r1 x hr1S] at hne
          have hOr : x = xOut 0 r1 ∨ x = xOut 1 r1 := by
            by_contra hno; push_neg at hno
            rw [if_neg hno.1, if_neg hno.2, add_zero] at hne; exact hne rfl
          rcases hOr with hx0 | hx1
          · have hs01 : sOut 0 r1 = sOut 0 r ∨ sOut 0 r1 = 1 - sOut 0 r := by
              generalize sOut 0 r = s0; generalize sOut 0 r1 = s1; fin_cases s0 <;> fin_cases s1 <;> simp
            rcases hs01 with hs0 | hs1
            · left; exact congrArg Subtype.val (Prod.mk.inj (hfInj (a₁ := (0, ⟨r1, hr1S⟩)) (a₂ := (0, ⟨r, hr⟩))
                (Prod.ext hs0 (Subtype.ext hx0.symm)))).2
            · right; exact congrArg Subtype.val (Prod.mk.inj (hfInj (a₁ := (0, ⟨r1, hr1S⟩)) (a₂ := (1, ⟨r', hr'⟩))
                (Prod.ext (hs1.trans hsa'.symm) (Subtype.ext (hx0.symm.trans hxa'.symm))))).2
          · have hs01 : sOut 1 r1 = sOut 0 r ∨ sOut 1 r1 = 1 - sOut 0 r := by
              generalize sOut 0 r = s0; generalize sOut 1 r1 = s1; fin_cases s0 <;> fin_cases s1 <;> simp
            rcases hs01 with hs0 | hs1
            · left; exact congrArg Subtype.val (Prod.mk.inj (hfInj (a₁ := (1, ⟨r1, hr1S⟩)) (a₂ := (0, ⟨r, hr⟩))
                (Prod.ext hs0 (Subtype.ext hx1.symm)))).2
            · right; exact congrArg Subtype.val (Prod.mk.inj (hfInj (a₁ := (1, ⟨r1, hr1S⟩)) (a₂ := (1, ⟨r', hr'⟩))
                (Prod.ext (hs1.trans hsa'.symm) (Subtype.ext (hx1.symm.trans hxa'.symm))))).2
        obtain ⟨d1, d2, hd12⟩ := r2_typeII_unitary_conj_yBlock_ne_zero ctx.ω αA hαA0 hαA1 hSliceA hDiagA
          (BOut 0 r)ᴴ (BOut 1 r)ᴴ (by simpa using (hBU 0 r hr).2) (by simpa using (hBU 1 r hr).2) (sOut 0 r) (sOut 1 r)
        have hZ : ∑ c1 : Qubit, ∑ c2 : Qubit,
            star (uY 0 c1) *
              partialTraceRight (Wᴴ * (ctx.ω.matrix ⊗ₖ matUnit x y) * W) (c1, d1) (c2, d2) *
              uY 1 c2 = 0 := by
          rw [hAnnAdj]; simp
        have hTerm : ∀ c1 c2 r1,
            (Wᴴ * (ctx.ω.matrix ⊗ₖ matUnit x y) * W) ((c1, d1), r1) ((c2, d2), r1) =
            ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
              star (W ((a1, b1), x) ((c1, d1), r1)) * ctx.ω.matrix (a1, b1) (a2, b2) *
                W ((a2, b2), y) ((c2, d2), r1) := by
          intro c1 c2 r1
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x]
            · rw [Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b1 _ => by
                simp only [Matrix.kroneckerMap_apply, matUnit, ite_true, and_self, mul_one,
                  Matrix.conjTranspose_apply]
            · intro m1 _ hm1; apply Finset.sum_eq_zero; intro q _
              simp [Matrix.kroneckerMap_apply, matUnit, hm1]
            · intro h'; exact (h' (Finset.mem_univ x)).elim
          · intro m2 _ hm2; apply Finset.sum_eq_zero; intro q _
            have h0 : (Wᴴ * (ctx.ω.matrix ⊗ₖ matUnit x y)) ((c1, d1), r1) (q, m2) = 0 := by
              rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro ⟨q1, m1⟩ _
              simp [Matrix.kroneckerMap_apply, matUnit, hm2]
            rw [h0, zero_mul]
          · intro h'; exact (h' (Finset.mem_univ y)).elim
        have hCollapse : ∀ c1 c2 : Qubit,
            partialTraceRight (Wᴴ * (ctx.ω.matrix ⊗ₖ matUnit x y) * W) (c1, d1) (c2, d2) =
            (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
              star (W ((a1, b1), x) ((c1, d1), r)) * ctx.ω.matrix (a1, b1) (a2, b2) *
                W ((a2, b2), y) ((c2, d2), r)) +
            (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
              star (W ((a1, b1), x) ((c1, d1), r')) * ctx.ω.matrix (a1, b1) (a2, b2) *
                W ((a2, b2), y) ((c2, d2), r')) := by
          intro c1 c2
          change ∑ r1 : Qubit × B, (Wᴴ * (ctx.ω.matrix ⊗ₖ matUnit x y) * W) ((c1, d1), r1) ((c2, d2), r1) = _
          simp_rw [hTerm c1 c2]
          rw [← Finset.sum_subset (Finset.subset_univ ({r, r'} : Finset (Qubit × B))),
            Finset.sum_pair hr'ne.symm]
          intro r1 _ hr1
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr1
          apply Finset.sum_eq_zero; intro a2 _; apply Finset.sum_eq_zero; intro b2 _
          apply Finset.sum_eq_zero; intro a1 _; apply Finset.sum_eq_zero; intro b1 _
          have hw0 : W ((a1, b1), x) ((c1, d1), r1) = 0 := by
            by_contra hne
            rcases hSuppX a1 b1 c1 d1 r1 hne with rfl | rfl
            · exact hr1.1 rfl
            · exact hr1.2 rfl
          rw [hw0]; simp
        simp_rw [hCollapse] at hZ
        have hKillR' : ∑ c1 : Qubit, ∑ c2 : Qubit,
            star (uY 0 c1) * (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
              star (W ((a1, b1), x) ((c1, d1), r')) * ctx.ω.matrix (a1, b1) (a2, b2) *
                W ((a2, b2), y) ((c2, d2), r')) * uY 1 c2 = 0 := by
          simp_rw [hW_eq _ d1 _ _ r' x hr', hW_eq _ d2 _ _ r' y hr']
          have hxy' : x ≠ y := hxy
          simp only [hxa', hzy, ite_true, if_neg hxy', if_neg (Ne.symm hxy'), zero_add, add_zero,
            star_mul', star_star]
          have hFact : (∑ c1 : Qubit, ∑ c2 : Qubit,
              star (uY 0 c1) * (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
                star (uY (sOut 1 r') a1) * uY 1 c1 * star (BOut 1 r' b1 d1) *
                  ctx.ω.matrix (a1, b1) (a2, b2) * (uY (sOut 0 r') a2 * star (uY 0 c2) * BOut 0 r' b2 d2)) *
                uY 1 c2) =
              vecIP (uY 0) (uY 1) * vecIP (uY 0) (uY 1) *
              (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
                star (uY (sOut 1 r') a1) * star (BOut 1 r' b1 d1) * ctx.ω.matrix (a1, b1) (a2, b2) *
                  uY (sOut 0 r') a2 * BOut 0 r' b2 d2) := by
            simp only [vecIP, Fin.sum_univ_two]; ring
          rw [hFact, vecIP_uY, if_neg (by decide : (0 : Qubit) ≠ 1), zero_mul, zero_mul]
        have hKeepR : ∑ c1 : Qubit, ∑ c2 : Qubit,
            star (uY 0 c1) * (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
              star (W ((a1, b1), x) ((c1, d1), r)) * ctx.ω.matrix (a1, b1) (a2, b2) *
                W ((a2, b2), y) ((c2, d2), r)) * uY 1 c2 =
            ∑ b1 : Qubit, ∑ b2 : Qubit, (BOut 0 r)ᴴ d1 b1 *
              (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (sOut 0 r) a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY (sOut 1 r) a2) *
              star ((BOut 1 r)ᴴ d2 b2) := by
          simp_rw [hW_eq _ d1 _ _ r x hr, hW_eq _ d2 _ _ r y hr]
          have hx0 : x = xOut 0 r := rfl
          have hy1 : y = xOut 1 r := rfl
          have hx1 : x ≠ xOut 1 r := hxy
          have hy0 : y ≠ xOut 0 r := Ne.symm hxy
          simp only [if_pos hx0, if_pos hy1, if_neg hx1, if_neg hy0, zero_add, add_zero, star_mul', star_star]
          have hFact : (∑ c1 : Qubit, ∑ c2 : Qubit,
              star (uY 0 c1) * (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
                star (uY (sOut 0 r) a1) * uY 0 c1 * star (BOut 0 r b1 d1) *
                  ctx.ω.matrix (a1, b1) (a2, b2) * (uY (sOut 1 r) a2 * star (uY 1 c2) * BOut 1 r b2 d2)) *
                uY 1 c2) =
              vecIP (uY 0) (uY 0) * vecIP (uY 1) (uY 1) *
              (∑ b1 : Qubit, ∑ b2 : Qubit, (BOut 0 r)ᴴ d1 b1 *
                (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (sOut 0 r) a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY (sOut 1 r) a2) *
                star ((BOut 1 r)ᴴ d2 b2)) := by
            simp only [vecIP, Matrix.conjTranspose_apply, star_star, Fin.sum_univ_two]; ring
          rw [hFact, vecIP_uY, vecIP_uY, if_pos rfl, if_pos rfl, one_mul, one_mul]
        have hSplit : (∑ c1 : Qubit, ∑ c2 : Qubit,
            star (uY 0 c1) * ((∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
              star (W ((a1, b1), x) ((c1, d1), r)) * ctx.ω.matrix (a1, b1) (a2, b2) *
                W ((a2, b2), y) ((c2, d2), r)) +
            (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
              star (W ((a1, b1), x) ((c1, d1), r')) * ctx.ω.matrix (a1, b1) (a2, b2) *
                W ((a2, b2), y) ((c2, d2), r'))) * uY 1 c2) =
            (∑ c1 : Qubit, ∑ c2 : Qubit,
              star (uY 0 c1) * (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
                star (W ((a1, b1), x) ((c1, d1), r)) * ctx.ω.matrix (a1, b1) (a2, b2) *
                  W ((a2, b2), y) ((c2, d2), r)) * uY 1 c2) +
            (∑ c1 : Qubit, ∑ c2 : Qubit,
              star (uY 0 c1) * (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
                star (W ((a1, b1), x) ((c1, d1), r')) * ctx.ω.matrix (a1, b1) (a2, b2) *
                  W ((a2, b2), y) ((c2, d2), r')) * uY 1 c2) := by
          simp only [mul_add, add_mul, Finset.sum_add_distrib]
        rw [hSplit, hKillR', add_zero, hKeepR] at hZ
        exact hd12 hZ
    -- Substep C: `a' = 0`, `xOut 0 r' = x`, `xOut 1 r' = y` ⇒ `B1` of `W' = localLiftB h * W` on `E_{r, r'}`!
    subst ha'0
    have h10 : (1 : Qubit) - 0 = 1 := by decide
    rw [h10] at hzy
    have hs1_ne : sOut 1 r' ≠ sOut 1 r := by
      intro heq
      have hInj := hfInj (a₁ := (1, ⟨r', hr'⟩)) (a₂ := (1, ⟨r, hr⟩))
        (Prod.ext heq (Subtype.ext hzy))
      exact hr'ne (congrArg Subtype.val (Prod.mk.inj hInj).2)
    have hs1_eq : sOut 1 r' = 1 - sOut 1 r := qubit_eq_one_sub_of_ne hs1_ne
    have hxy' : xOut' 0 r ≠ xOut' 1 r := by
      intro heq
      simp only [xOut', dif_pos hr] at heq
      exact hxy (hσInj _ _ _ _ heq)
    have hx'0r' : xOut' 0 r' = xOut' 0 r := by
      simp only [xOut', dif_pos hr, dif_pos hr']; congr 1
    have hx'1r' : xOut' 1 r' = xOut' 1 r := by
      simp only [xOut', dif_pos hr, dif_pos hr']; congr 1
    have hAnn' := b1_annihilates_matter ctx hB1 _ hW'G r r' hr'ne.symm
    have hEntry' : ∀ c1 c2 d1 d2 : Qubit,
        partialTraceRight ((localLiftB h * W) * (ctx.ω.matrix ⊗ₖ matUnit r r') * (localLiftB h * W)ᴴ) (c1, d1) (c2, d2) =
        uY (sOut 0 r) c1 * star (uY (1 - sOut 0 r) c2) * (2 : ℂ)⁻¹ *
          (BOut' 0 r * reducedB ctx.ω.matrix * (BOut' 0 r')ᴴ) d1 d2 +
        uY (sOut 1 r) c1 * star (uY (1 - sOut 1 r) c2) * (2 : ℂ)⁻¹ *
          (BOut' 1 r * reducedB ctx.ω.matrix * (BOut' 1 r')ᴴ) d1 d2 := by
      intro c1 c2 d1 d2
      have hRed : ∀ m : Qubit × B,
          ((localLiftB h * W) * (ctx.ω.matrix ⊗ₖ matUnit r r') * (localLiftB h * W)ᴴ) ((c1, d1), m) ((c2, d2), m) =
          ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
            (localLiftB h * W) ((c1, d1), m) ((a1, b1), r) * ctx.ω.matrix (a1, b1) (a2, b2) *
              star ((localLiftB h * W) ((c2, d2), m) ((a2, b2), r')) := by
        intro m
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r']
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r]
          · rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b1 _ => by
              simp only [Matrix.kroneckerMap_apply, matUnit, ite_true, and_self, mul_one,
                Matrix.conjTranspose_apply]
          · intro r1 _ hr1; apply Finset.sum_eq_zero; intro q _
            simp [Matrix.kroneckerMap_apply, matUnit, hr1]
          · intro h'; exact (h' (Finset.mem_univ r)).elim
        · intro r2 _ hr2; apply Finset.sum_eq_zero; intro q _
          have h0 : ((localLiftB h * W) * (ctx.ω.matrix ⊗ₖ matUnit r r')) ((c1, d1), m) (q, r2) = 0 := by
            rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro ⟨q1, r1⟩ _
            simp [Matrix.kroneckerMap_apply, matUnit, hr2]
          rw [h0, zero_mul]
        · intro h'; exact (h' (Finset.mem_univ r')).elim
      change ∑ m : Qubit × B, ((localLiftB h * W) * (ctx.ω.matrix ⊗ₖ matUnit r r') * (localLiftB h * W)ᴴ) ((c1, d1), m) ((c2, d2), m) = _
      simp_rw [hRed]
      rw [← Finset.sum_subset (Finset.subset_univ ({xOut' 0 r, xOut' 1 r} : Finset (Qubit × B))),
        Finset.sum_pair hxy']
      · simp_rw [hW'_eq _ _ c1 d1 r _ hr, hW'_eq _ _ c2 d2 r' _ hr']
        simp only [hx'0r', hx'1r', ite_true, if_neg hxy', if_neg hxy'.symm, add_zero, zero_add,
          hsa', hs1_eq]
        have hT0 : (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
            uY (sOut 0 r) c1 * star (uY 0 a1) * BOut' 0 r d1 b1 * ctx.ω.matrix (a1, b1) (a2, b2) *
              star (uY (1 - sOut 0 r) c2 * star (uY 0 a2) * BOut' 0 r' d2 b2)) =
            uY (sOut 0 r) c1 * star (uY (1 - sOut 0 r) c2) * (2 : ℂ)⁻¹ *
              (BOut' 0 r * reducedB ctx.ω.matrix * (BOut' 0 r')ᴴ) d1 d2 := by
          have hReord : (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
              uY (sOut 0 r) c1 * star (uY 0 a1) * BOut' 0 r d1 b1 * ctx.ω.matrix (a1, b1) (a2, b2) *
                star (uY (1 - sOut 0 r) c2 * star (uY 0 a2) * BOut' 0 r' d2 b2)) =
              uY (sOut 0 r) c1 * star (uY (1 - sOut 0 r) c2) *
              ∑ b1 : Qubit, ∑ b2 : Qubit, BOut' 0 r d1 b1 *
                (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 0 a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY 0 a2) *
                star (BOut' 0 r' d2 b2) := by
            simp only [Fin.sum_univ_two, star_mul', star_star]; ring
          rw [hReord]; simp_rw [hDiagA 0]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
        have hT1 : (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
            uY (sOut 1 r) c1 * star (uY 1 a1) * BOut' 1 r d1 b1 * ctx.ω.matrix (a1, b1) (a2, b2) *
              star (uY (1 - sOut 1 r) c2 * star (uY 1 a2) * BOut' 1 r' d2 b2)) =
            uY (sOut 1 r) c1 * star (uY (1 - sOut 1 r) c2) * (2 : ℂ)⁻¹ *
              (BOut' 1 r * reducedB ctx.ω.matrix * (BOut' 1 r')ᴴ) d1 d2 := by
          have hReord : (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
              uY (sOut 1 r) c1 * star (uY 1 a1) * BOut' 1 r d1 b1 * ctx.ω.matrix (a1, b1) (a2, b2) *
                star (uY (1 - sOut 1 r) c2 * star (uY 1 a2) * BOut' 1 r' d2 b2)) =
              uY (sOut 1 r) c1 * star (uY (1 - sOut 1 r) c2) *
              ∑ b1 : Qubit, ∑ b2 : Qubit, BOut' 1 r d1 b1 *
                (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY 1 a1) * ctx.ω.matrix (a1, b1) (a2, b2) * uY 1 a2) *
                star (BOut' 1 r' d2 b2) := by
            simp only [Fin.sum_univ_two, star_mul', star_star]; ring
          rw [hReord]; simp_rw [hDiagA 1]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
        rw [hT0, hT1]
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        apply Finset.sum_eq_zero; intro a2 _; apply Finset.sum_eq_zero; intro b2 _
        apply Finset.sum_eq_zero; intro a1 _; apply Finset.sum_eq_zero; intro b1 _
        rw [hW'_eq a1 b1 c1 d1 r m hr, if_neg hm.1, if_neg hm.2]; simp
    -- Sandwich `hAnn'` with `⟨uY (sOut 0 r) | · | uY (1 - sOut 0 r)⟩`!
    have hSand : ∀ d1 d2 : Qubit,
        (2 : ℂ)⁻¹ * (BOut' 0 r * reducedB ctx.ω.matrix * (BOut' 0 r')ᴴ) d1 d2 +
        (if sOut 1 r = sOut 0 r then (2 : ℂ)⁻¹ * (BOut' 1 r * reducedB ctx.ω.matrix * (BOut' 1 r')ᴴ) d1 d2 else 0) = 0 := by
      intro d1 d2
      have hZ : ∑ c1 : Qubit, ∑ c2 : Qubit,
          star (uY (sOut 0 r) c1) *
            partialTraceRight ((localLiftB h * W) * (ctx.ω.matrix ⊗ₖ matUnit r r') * (localLiftB h * W)ᴴ) (c1, d1) (c2, d2) *
            uY (1 - sOut 0 r) c2 = 0 := by
        rw [hAnn']; simp
      simp_rw [hEntry'] at hZ
      have hFact : (∑ c1 : Qubit, ∑ c2 : Qubit,
          star (uY (sOut 0 r) c1) *
            (uY (sOut 0 r) c1 * star (uY (1 - sOut 0 r) c2) * (2 : ℂ)⁻¹ *
              (BOut' 0 r * reducedB ctx.ω.matrix * (BOut' 0 r')ᴴ) d1 d2 +
             uY (sOut 1 r) c1 * star (uY (1 - sOut 1 r) c2) * (2 : ℂ)⁻¹ *
              (BOut' 1 r * reducedB ctx.ω.matrix * (BOut' 1 r')ᴴ) d1 d2) *
            uY (1 - sOut 0 r) c2) =
          vecIP (uY (sOut 0 r)) (uY (sOut 0 r)) * vecIP (uY (1 - sOut 0 r)) (uY (1 - sOut 0 r)) *
            ((2 : ℂ)⁻¹ * (BOut' 0 r * reducedB ctx.ω.matrix * (BOut' 0 r')ᴴ) d1 d2) +
          vecIP (uY (sOut 0 r)) (uY (sOut 1 r)) * vecIP (uY (1 - sOut 1 r)) (uY (1 - sOut 0 r)) *
            ((2 : ℂ)⁻¹ * (BOut' 1 r * reducedB ctx.ω.matrix * (BOut' 1 r')ᴴ) d1 d2) := by
        simp only [vecIP, Fin.sum_univ_two]; ring
      rw [hFact, vecIP_uY, vecIP_uY, vecIP_uY, vecIP_uY, if_pos rfl, if_pos rfl, one_mul, one_mul] at hZ
      by_cases hs : sOut 1 r = sOut 0 r
      · simp only [hs, ite_true, one_mul] at hZ ⊢; exact hZ
      · have hs' : sOut 0 r ≠ sOut 1 r := Ne.symm hs
        simp only [if_neg hs, if_neg hs', zero_mul] at hZ ⊢; exact hZ
    have hsEq : sOut 1 r = sOut 0 r := by
      by_contra hne
      have hM0 : BOut' 0 r * reducedB ctx.ω.matrix * (BOut' 0 r')ᴴ = 0 := by
        ext d1 d2
        have h := hSand d1 d2
        rw [if_neg hne, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      have hωB0 : reducedB ctx.ω.matrix = 0 := by
        calc reducedB ctx.ω.matrix
            = ((BOut' 0 r)ᴴ * BOut' 0 r) * reducedB ctx.ω.matrix * ((BOut' 0 r')ᴴ * BOut' 0 r') := by
                rw [(hBU' 0 r hr).1, (hBU' 0 r' hr').1]; simp
          _ = (BOut' 0 r)ᴴ * (BOut' 0 r * reducedB ctx.ω.matrix * (BOut' 0 r')ᴴ) * BOut' 0 r' := by
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hM0]; simp
      have hTrB : ∑ b : Qubit, reducedB ctx.ω.matrix b b = 1 := by
        have h := ctx.ω.trace_one
        simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, reducedB] at h ⊢
        rw [Finset.sum_comm]; exact h
      rw [hωB0] at hTrB; simp at hTrB
    have hNeg : BOut' 0 r * reducedB ctx.ω.matrix * (BOut' 0 r')ᴴ =
        -(BOut' 1 r * reducedB ctx.ω.matrix * (BOut' 1 r')ᴴ) := by
      ext d1 d2
      have h := hSand d1 d2
      rw [if_pos hsEq] at h
      simp only [Matrix.neg_apply]
      have h2 : (2 : ℂ)⁻¹ * ((BOut' 0 r * reducedB ctx.ω.matrix * (BOut' 0 r')ᴴ) d1 d2 +
          (BOut' 1 r * reducedB ctx.ω.matrix * (BOut' 1 r')ᴴ) d1 d2) = 0 := by linear_combination h
      have hsum := (mul_eq_zero.mp h2).resolve_left (by norm_num)
      linear_combination hsum
    have hωBH : (reducedB ctx.ω.matrix)ᴴ = reducedB ctx.ω.matrix := by
      ext b1 b2
      have hH := ctx.ω.positive.1.eq
      have h0 := congrFun (congrFun hH (0, b2)) (0, b1)
      have h1 := congrFun (congrFun hH (1, b2)) (1, b1)
      simp only [Matrix.conjTranspose_apply] at h0 h1 ⊢
      simp only [reducedB, Fin.sum_univ_two, star_add]
      rw [← h0, ← h1, star_star, star_star]
    have hSqEq : BOut' 0 r * (reducedB ctx.ω.matrix * reducedB ctx.ω.matrix) * (BOut' 0 r)ᴴ =
        BOut' 1 r * (reducedB ctx.ω.matrix * reducedB ctx.ω.matrix) * (BOut' 1 r)ᴴ := by
      have h1 := congrArg (fun M : CMatrix Qubit Qubit => M * Mᴴ) hNeg
      simp only [Matrix.conjTranspose_neg, neg_mul, mul_neg, neg_neg] at h1
      have hSimp : ∀ (U V : CMatrix Qubit Qubit), Vᴴ * V = 1 →
          (U * reducedB ctx.ω.matrix * Vᴴ) * (U * reducedB ctx.ω.matrix * Vᴴ)ᴴ =
          U * (reducedB ctx.ω.matrix * reducedB ctx.ω.matrix) * Uᴴ := by
        intro U V hV
        calc (U * reducedB ctx.ω.matrix * Vᴴ) * (U * reducedB ctx.ω.matrix * Vᴴ)ᴴ
            = U * reducedB ctx.ω.matrix * (Vᴴ * V) * (reducedB ctx.ω.matrix)ᴴ * Uᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = U * (reducedB ctx.ω.matrix * reducedB ctx.ω.matrix) * Uᴴ := by
                rw [hV, hωBH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hSimp (BOut' 0 r) (BOut' 0 r') (hBU' 0 r' hr').1,
          hSimp (BOut' 1 r) (BOut' 1 r') (hBU' 1 r' hr').1] at h1
      exact h1
    have hωB2Diag : VBᴴ * (reducedB ctx.ω.matrix * reducedB ctx.ω.matrix) * VB =
        Matrix.diagonal ![((dB0 ^ 2 : ℝ) : ℂ), ((dB1 ^ 2 : ℝ) : ℂ)] := by
      calc VBᴴ * (reducedB ctx.ω.matrix * reducedB ctx.ω.matrix) * VB
          = (VBᴴ * reducedB ctx.ω.matrix * VB) * (VBᴴ * reducedB ctx.ω.matrix * VB) := by
              calc VBᴴ * (reducedB ctx.ω.matrix * reducedB ctx.ω.matrix) * VB
                  = VBᴴ * reducedB ctx.ω.matrix * (VB * VBᴴ) * reducedB ctx.ω.matrix * VB := by
                      rw [hVB2]; simp only [Matrix.mul_assoc, Matrix.mul_one]
                _ = (VBᴴ * reducedB ctx.ω.matrix * VB) * (VBᴴ * reducedB ctx.ω.matrix * VB) := by
                      simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal ![(dB0 : ℂ), (dB1 : ℂ)] * Matrix.diagonal ![(dB0 : ℂ), (dB1 : ℂ)] := by rw [hωBDiag]
        _ = Matrix.diagonal ![((dB0 ^ 2 : ℝ) : ℂ), ((dB1 ^ 2 : ℝ) : ℂ)] := by
              rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp [sq]
    have hdB2_ne : dB0 ^ 2 ≠ dB1 ^ 2 := by
      intro heq
      have h0 : (dB0 - dB1) * (dB0 + dB1) = 0 := by nlinarith
      rcases mul_eq_zero.mp h0 with hsub | hadd
      · exact hdB01 (sub_eq_zero.mp hsub)
      · linarith
    exact isDiagInBasis_of_conj_mul_eq VB (reducedB ctx.ω.matrix * reducedB ctx.ω.matrix) 1
      (BOut' 0 r) (BOut' 1 r) hVB1 hVB2 (dB0 ^ 2) (dB1 ^ 2) (sq_pos_of_pos hdB0) (sq_pos_of_pos hdB1)
      hdB2_ne hωB2Diag (by simp) (isDiagInBasis_one VB hVB1) (hBU' 0 r hr).1 (hBU' 1 r hr).1
      (by simpa using hSqEq)

/-- **PPT Return for `IsYMonomialWordOp` (`isYMonomialWordOp_ppt`):**
Every `W` satisfying `IsYMonomialWordOp VB S W` (with `Wᴴ * W = 1`) maps `ω ⊗ |m0⟩⟨m0|` to a PPT state!
- If `xOut 0 m0 ≠ xOut 1 m0`: sum of two product PSD states `|uY s0⟩⟨uY s0| ⊗ σ0 + |uY s1⟩⟨uY s1| ⊗ σ1`!
- If `xOut 0 m0 = xOut 1 m0`: `r2_ctrlY_diagB_ppt`! -/
theorem isYMonomialWordOp_ppt {B : Type} [Fintype B] [DecidableEq B]
    (ω : Density Path)
    (hωPT : Classification.partialTranspose ω.matrix = ω.matrix)
    (hDiagA : ∀ s b1 b2 : Qubit,
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) * ω.matrix (a1, b1) (a2, b2) * uY s a2 =
        (2 : ℂ)⁻¹ * reducedB ω.matrix b1 b2)
    (VB : CMatrix Qubit Qubit) (hVBReal : ∀ i j, (VB i j).im = 0)
    (hVB1 : VBᴴ * VB = 1) (hVB2 : VB * VBᴴ = 1)
    (hωBDiag : IsDiagInBasis VB (reducedB ω.matrix))
    (S : Qubit × B → Prop) (m0 : Qubit × B) (hm0 : S m0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (hW1 : Wᴴ * W = 1)
    (hW : IsYMonomialWordOp VB S W) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ω.matrix ⊗ₖ matUnit m0 m0) * Wᴴ))).PosSemidef := by
  obtain ⟨sOut, xOut, BOut, _, hBU, hW_eq, hBDiag⟩ := hW
  have hRed : ∀ c1 d1 c2 d2 m,
      (W * (ω.matrix ⊗ₖ matUnit m0 m0) * Wᴴ) ((c1, d1), m) ((c2, d2), m) =
      ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
        W ((c1, d1), m) ((a1, b1), m0) * ω.matrix (a1, b1) (a2, b2) *
          star (W ((c2, d2), m) ((a2, b2), m0)) := by
    intro c1 d1 c2 d2 m
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m0]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m0]
      · rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b1 _ => by
          simp only [Matrix.kroneckerMap_apply, matUnit, ite_true, and_self, mul_one,
            Matrix.conjTranspose_apply]
      · intro r1 _ hr1; apply Finset.sum_eq_zero; intro q _
        simp [Matrix.kroneckerMap_apply, matUnit, hr1]
      · intro h'; exact (h' (Finset.mem_univ m0)).elim
    · intro r2 _ hr2; apply Finset.sum_eq_zero; intro q _
      have h0 : (W * (ω.matrix ⊗ₖ matUnit m0 m0)) ((c1, d1), m) (q, r2) = 0 := by
        rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro ⟨q1, r1⟩ _
        simp [Matrix.kroneckerMap_apply, matUnit, hr2]
      rw [h0, zero_mul]
    · intro h'; exact (h' (Finset.mem_univ m0)).elim
  by_cases hx01 : xOut 0 m0 = xOut 1 m0
  · -- Case 1: `xOut 0 m0 = xOut 1 m0` ⇒ `sOut 1 m0 = 1 - sOut 0 m0` ⇒ `r2_ctrlY_diagB_ppt`!
    have hs01 : sOut 1 m0 ≠ sOut 0 m0 := by
      intro hse
      have hExB : ∃ b1 b2 : Qubit, ((BOut 0 m0)ᴴ * BOut 1 m0) b1 b2 ≠ 0 := by
        by_contra hall; push_neg at hall
        have hM : (BOut 0 m0)ᴴ * BOut 1 m0 = 0 := by ext i j; exact hall i j
        have hZ : BOut 1 m0 = 0 := by
          calc BOut 1 m0 = (BOut 0 m0 * (BOut 0 m0)ᴴ) * BOut 1 m0 := by rw [(hBU 0 m0 hm0).2, Matrix.one_mul]
            _ = BOut 0 m0 * ((BOut 0 m0)ᴴ * BOut 1 m0) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hM, Matrix.mul_zero]
        have h1 := congrFun (congrFun (hBU 1 m0 hm0).2 0) 0
        rw [hZ] at h1; simp at h1
      obtain ⟨b1, b2, hb12⟩ := hExB
      have hIP : ∑ a1' : Qubit, ∑ a2' : Qubit, star (uY 0 a1') * uY 1 a2' *
          (Wᴴ * W) ((a1', b1), m0) ((a2', b2), m0) = 0 := by
        rw [hW1]
        have hD : ∀ a1' a2' : Qubit,
            star (uY 0 a1') * uY 1 a2' * (1 : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) ((a1', b1), m0) ((a2', b2), m0) =
            if a1' = a2' ∧ b1 = b2 then star (uY 0 a1') * uY 1 a1' else 0 := by
          intro a1' a2'; by_cases h1 : a1' = a2' <;> by_cases h2 : b1 = b2 <;> simp [Matrix.one_apply, h1, h2]
        simp_rw [hD]
        by_cases hb : b1 = b2
        · subst hb; simp only [and_true, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          exact (vecIP_uY 0 1).trans (if_neg (by decide))
        · simp [hb]
      have hLHS : ∑ a1' : Qubit, ∑ a2' : Qubit, star (uY 0 a1') * uY 1 a2' *
          (Wᴴ * W) ((a1', b1), m0) ((a2', b2), m0) =
          ((BOut 0 m0)ᴴ * BOut 1 m0) b1 b2 := by
        have h1 : ∀ a1' a2' : Qubit, (Wᴴ * W) ((a1', b1), m0) ((a2', b2), m0) =
            ∑ c : Qubit, ∑ d : Qubit,
              star (W ((c, d), xOut 0 m0) ((a1', b1), m0)) * W ((c, d), xOut 0 m0) ((a2', b2), m0) := by
          intro a1' a2'
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (xOut 0 m0)]
          · rw [Fintype.sum_prod_type]; simp only [Matrix.conjTranspose_apply]
          · intro m _ hm
            apply Finset.sum_eq_zero; intro ⟨c, d⟩ _
            rw [Matrix.conjTranspose_apply, hW_eq a1' b1 c d m0 m hm0, if_neg hm, ← hx01, if_neg hm]; simp
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        simp_rw [h1, hW_eq _ _ _ _ m0 (xOut 0 m0) hm0, ← hx01, ite_true, hse]
        have hReord : (∑ a1' : Qubit, ∑ a2' : Qubit, star (uY 0 a1') * uY 1 a2' *
            ∑ c : Qubit, ∑ d : Qubit,
              star (uY (sOut 0 m0) c * star (uY 0 a1') * BOut 0 m0 d b1 + uY (sOut 0 m0) c * star (uY 1 a1') * BOut 1 m0 d b1) *
              (uY (sOut 0 m0) c * star (uY 0 a2') * BOut 0 m0 d b2 + uY (sOut 0 m0) c * star (uY 1 a2') * BOut 1 m0 d b2)) =
            vecIP (uY (sOut 0 m0)) (uY (sOut 0 m0)) *
              ((vecIP (uY 0) (uY 0) * vecIP (uY 0) (uY 1)) * ((BOut 0 m0)ᴴ * BOut 0 m0) b1 b2 +
               (vecIP (uY 0) (uY 0) * vecIP (uY 1) (uY 1)) * ((BOut 0 m0)ᴴ * BOut 1 m0) b1 b2 +
               (vecIP (uY 0) (uY 1) * vecIP (uY 0) (uY 1)) * ((BOut 1 m0)ᴴ * BOut 0 m0) b1 b2 +
               (vecIP (uY 0) (uY 1) * vecIP (uY 1) (uY 1)) * ((BOut 1 m0)ᴴ * BOut 1 m0) b1 b2) := by
          simp only [vecIP, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            star_add, star_mul', star_star]; ring
        rw [hReord, vecIP_uY, vecIP_uY, vecIP_uY, vecIP_uY, if_pos rfl, if_pos rfl, if_pos rfl,
          if_neg (by decide : (0 : Qubit) ≠ 1)]
        ring
      exact hb12 (hLHS.symm.trans hIP)
    have hs1_eq : sOut 1 m0 = 1 - sOut 0 m0 := qubit_eq_one_sub_of_ne hs01
    let UA : CMatrix Qubit Qubit :=
      Matrix.vecMulVec (uY (sOut 0 m0)) (star (uY 0)) +
      Matrix.vecMulVec (uY (1 - sOut 0 m0)) (star (uY 1))
    let D1 : CMatrix Qubit Qubit := (BOut 0 m0)ᴴ * BOut 1 m0
    let Q : CMatrix Path Path :=
      Matrix.vecMulVec (uY 0) (star (uY 0)) ⊗ₖ (1 : CMatrix Qubit Qubit) +
      Matrix.vecMulVec (uY 1) (star (uY 1)) ⊗ₖ D1
    have hD1u : D1ᴴ * D1 = 1 := by
      calc D1ᴴ * D1 = (BOut 1 m0)ᴴ * (BOut 0 m0 * (BOut 0 m0)ᴴ) * BOut 1 m0 := by
              simp only [D1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [(hBU 0 m0 hm0).2, Matrix.mul_one, (hBU 1 m0 hm0).1]
    have hOutEq : partialTraceRight (W * (ω.matrix ⊗ₖ matUnit m0 m0) * Wᴴ) =
        (UA ⊗ₖ BOut 0 m0) * Q * ω.matrix * Qᴴ * (UA ⊗ₖ BOut 0 m0)ᴴ := by
      have hAction : ∀ c d a b : Qubit,
          ((UA ⊗ₖ BOut 0 m0) * Q) (c, d) (a, b) = W ((c, d), xOut 0 m0) ((a, b), m0) := by
        intro c d a b
        rw [hW_eq a b c d m0 (xOut 0 m0) hm0, ← hx01]
        simp only [ite_true, hs1_eq]
        have hB1eq : (BOut 0 m0 * D1) d b = BOut 1 m0 d b := by
          have hM : BOut 0 m0 * D1 = BOut 1 m0 := by
            calc BOut 0 m0 * D1 = (BOut 0 m0 * (BOut 0 m0)ᴴ) * BOut 1 m0 := by simp only [D1, Matrix.mul_assoc]
              _ = BOut 1 m0 := by rw [(hBU 0 m0 hm0).2, Matrix.one_mul]
          rw [hM]
        rw [← hB1eq]
        have hReord : ((UA ⊗ₖ BOut 0 m0) * Q) (c, d) (a, b) =
            (uY (sOut 0 m0) c * vecIP (uY 0) (uY 0) + uY (1 - sOut 0 m0) c * vecIP (uY 1) (uY 0)) *
              star (uY 0 a) * (BOut 0 m0 * 1) d b +
            (uY (sOut 0 m0) c * vecIP (uY 0) (uY 1) + uY (1 - sOut 0 m0) c * vecIP (uY 1) (uY 1)) *
              star (uY 1 a) * (BOut 0 m0 * D1) d b := by
          simp only [UA, Q, vecIP, Matrix.mul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
            Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
        rw [hReord, vecIP_uY, vecIP_uY, vecIP_uY, vecIP_uY, if_pos rfl, if_pos rfl,
          if_neg (by decide : (0 : Qubit) ≠ 1), if_neg (by decide : (1 : Qubit) ≠ 0), Matrix.mul_one]
        ring
      ext ⟨c1, d1⟩ ⟨c2, d2⟩
      change ∑ m : Qubit × B, (W * (ω.matrix ⊗ₖ matUnit m0 m0) * Wᴴ) ((c1, d1), m) ((c2, d2), m) = _
      simp_rw [hRed]
      rw [Finset.sum_eq_single (xOut 0 m0)]
      · simp_rw [← hAction]
        have hR : ((UA ⊗ₖ BOut 0 m0) * Q * ω.matrix * Qᴴ * (UA ⊗ₖ BOut 0 m0)ᴴ) (c1, d1) (c2, d2) =
            (((UA ⊗ₖ BOut 0 m0) * Q) * ω.matrix * ((UA ⊗ₖ BOut 0 m0) * Q)ᴴ) (c1, d1) (c2, d2) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hR]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
        ring
      · intro m _ hm
        apply Finset.sum_eq_zero; intro a2 _; apply Finset.sum_eq_zero; intro b2 _
        apply Finset.sum_eq_zero; intro a1 _; apply Finset.sum_eq_zero; intro b1 _
        rw [hW_eq a1 b1 c1 d1 m0 m hm0, if_neg hm, ← hx01, if_neg hm]; simp
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [hOutEq]
    exact r2_ctrlY_diagB_ppt ω.matrix ω.positive hωPT hDiagA VB hVBReal hVB2 hωBDiag
      UA (BOut 0 m0) 1 D1 (by simp) (isDiagInBasis_one VB hVB1) hD1u (hBDiag m0 hm0)
  · -- Case 2: `xOut 0 m0 ≠ xOut 1 m0` ⇒ sum of two product PSD states!
    have hOutEq : partialTraceRight (W * (ω.matrix ⊗ₖ matUnit m0 m0) * Wᴴ) =
        Matrix.vecMulVec (uY (sOut 0 m0)) (star (uY (sOut 0 m0))) ⊗ₖ
          ((2 : ℂ)⁻¹ • (BOut 0 m0 * reducedB ω.matrix * (BOut 0 m0)ᴴ)) +
        Matrix.vecMulVec (uY (sOut 1 m0)) (star (uY (sOut 1 m0))) ⊗ₖ
          ((2 : ℂ)⁻¹ • (BOut 1 m0 * reducedB ω.matrix * (BOut 1 m0)ᴴ)) := by
      ext ⟨c1, d1⟩ ⟨c2, d2⟩
      change ∑ m : Qubit × B, (W * (ω.matrix ⊗ₖ matUnit m0 m0) * Wᴴ) ((c1, d1), m) ((c2, d2), m) = _
      simp_rw [hRed]
      rw [← Finset.sum_subset (Finset.subset_univ ({xOut 0 m0, xOut 1 m0} : Finset (Qubit × B))),
        Finset.sum_pair hx01]
      · simp_rw [hW_eq _ _ c1 d1 m0 _ hm0, hW_eq _ _ c2 d2 m0 _ hm0]
        simp only [ite_true, if_neg hx01, if_neg (Ne.symm hx01), add_zero, zero_add]
        have hTerm : ∀ s : Qubit,
            (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
              uY (sOut s m0) c1 * star (uY s a1) * BOut s m0 d1 b1 * ω.matrix (a1, b1) (a2, b2) *
                star (uY (sOut s m0) c2 * star (uY s a2) * BOut s m0 d2 b2)) =
            uY (sOut s m0) c1 * star (uY (sOut s m0) c2) *
              ((2 : ℂ)⁻¹ * (BOut s m0 * reducedB ω.matrix * (BOut s m0)ᴴ) d1 d2) := by
          intro s
          have hReord : (∑ a2 : Qubit, ∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
              uY (sOut s m0) c1 * star (uY s a1) * BOut s m0 d1 b1 * ω.matrix (a1, b1) (a2, b2) *
                star (uY (sOut s m0) c2 * star (uY s a2) * BOut s m0 d2 b2)) =
              uY (sOut s m0) c1 * star (uY (sOut s m0) c2) *
              ∑ b1 : Qubit, ∑ b2 : Qubit, BOut s m0 d1 b1 *
                (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s a1) * ω.matrix (a1, b1) (a2, b2) * uY s a2) *
                star (BOut s m0 d2 b2) := by
            simp only [Fin.sum_univ_two, star_mul', star_star]; ring
          rw [hReord]; simp_rw [hDiagA s]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
        rw [hTerm 0, hTerm 1]
        simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
          Matrix.smul_apply, smul_eq_mul]
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        apply Finset.sum_eq_zero; intro a2 _; apply Finset.sum_eq_zero; intro b2 _
        apply Finset.sum_eq_zero; intro a1 _; apply Finset.sum_eq_zero; intro b1 _
        rw [hW_eq a1 b1 c1 d1 m0 m hm0, if_neg hm.1, if_neg hm.2]; simp
    have hProdPPT : ∀ (s : Qubit) (U : CMatrix Qubit Qubit),
        (Classification.partialTranspose (Matrix.vecMulVec (uY s) (star (uY s)) ⊗ₖ
          ((2 : ℂ)⁻¹ • (U * reducedB ω.matrix * Uᴴ)))).PosSemidef := by
      intro s U
      let Q : CMatrix Qubit Qubit := (2 : ℂ)⁻¹ • (U * reducedB ω.matrix * Uᴴ)
      have hωB_psd : (reducedB ω.matrix).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun x => ?_⟩
        · ext b1 b2
          have hH := ω.positive.1.eq
          have h0 := congrFun (congrFun hH (0, b2)) (0, b1)
          have h1 := congrFun (congrFun hH (1, b2)) (1, b1)
          simp only [Matrix.conjTranspose_apply, reducedB, Fin.sum_univ_two, star_add] at h0 h1 ⊢
          rw [← h0, ← h1, star_star, star_star]
        · have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ω.positive).2 (fun p => if p.1 = 0 then x p.2 else 0)
          have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ω.positive).2 (fun p => if p.1 = 1 then x p.2 else 0)
          have hEq : star x ⬝ᵥ (reducedB ω.matrix).mulVec x =
              star (fun p : Path => if p.1 = 0 then x p.2 else 0) ⬝ᵥ ω.matrix.mulVec (fun p => if p.1 = 0 then x p.2 else 0) +
              star (fun p : Path => if p.1 = 1 then x p.2 else 0) ⬝ᵥ ω.matrix.mulVec (fun p => if p.1 = 1 then x p.2 else 0) := by
            simp only [dotProduct, Matrix.mulVec, reducedB, Pi.star_apply, Fintype.sum_prod_type,
              Fin.sum_univ_two, ite_true, ite_false, show (0 : Qubit) ≠ 1 by decide,
              show (1 : Qubit) ≠ 0 by decide, star_zero, mul_zero, zero_mul, add_zero, zero_add]
            ring
          rw [hEq]; exact add_nonneg h0 h1
      have hQ_psd : Q.PosSemidef := by
        have h1 : (U * reducedB ω.matrix * Uᴴ).PosSemidef := hωB_psd.mul_mul_conjTranspose_same U
        rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h1 ⊢
        refine ⟨?_, fun x => ?_⟩
        · ext i j
          have hH := congrFun (congrFun h1.1.eq i) j
          simp only [Q, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul'] at hH ⊢
          have h2s : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
          rw [h2s, hH]
        · have hEq : star x ⬝ᵥ Q.mulVec x = (2 : ℂ)⁻¹ * (star x ⬝ᵥ (U * reducedB ω.matrix * Uᴴ).mulVec x) := by
            simp only [Q, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
          rw [hEq]
          exact mul_nonneg (by rw [Complex.nonneg_iff]; constructor <;> norm_num) (h1.2 x)
      have hQT_psd : Qᵀ.PosSemidef := posSemidef_transpose_local Q hQ_psd
      have hPT : Classification.partialTranspose (Matrix.vecMulVec (uY s) (star (uY s)) ⊗ₖ Q) =
          Matrix.vecMulVec (uY s) (star (uY s)) ⊗ₖ Qᵀ := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
      rw [hPT, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext ⟨a1, b1⟩ ⟨a2, b2⟩
        have hH := congrFun (congrFun hQT_psd.1.eq b1) b2
        simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, star_mul', star_star] at hH ⊢
        rw [hH]; ring
      · let y : Qubit → ℂ := fun d => ∑ c : Qubit, star (uY s c) * x (c, d)
        have hEq : star x ⬝ᵥ (Matrix.vecMulVec (uY s) (star (uY s)) ⊗ₖ Qᵀ).mulVec x =
            star y ⬝ᵥ Qᵀ.mulVec y := by
          simp only [y, dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
            Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul', star_star]
          ring
        rw [hEq]
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQT_psd).2 y
    rw [hOutEq]
    have hPT_add : ∀ X Y : CMatrix Path Path,
        Classification.partialTranspose (X + Y) =
        Classification.partialTranspose X + Classification.partialTranspose Y := by
      intro X Y; ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Classification.partialTranspose]
    rw [hPT_add]
    exact (hProdPPT (sOut 0 m0) (BOut 0 m0)).add (hProdPPT (sOut 1 m0) (BOut 1 m0))

/-- **Complete `¬hasB` Type-(II, II) PPT Theorem (`r2_typeII_noB_ppt`):**
In ANY Type-(II, II) `QuantumContext` (`0 < αA, αB < 1`, `finrank (sliceSubspaceA ω) = 2`),
for EVERY `word` whose `B`-letters on `S = ReachWord word m0` are all `IsMonomialCol`,
`localCircuit word * (ω ⊗ |m0⟩⟨m0|) * (localCircuit word)ᴴ` traced over `M` is PPT! -/
theorem r2_typeII_noB_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (αA αB : ℝ) (hαA0 : 0 < αA) (hαA1 : αA < 1) (hαB0 : 0 < αB) (hαB1 : αB < 1)
    (hSliceA : sliceSubspaceA ctx.ω.matrix =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)]))})
    (hSliceB : sliceSubspaceA (swapPathMatrix ctx.ω.matrix) =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + αB) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αB) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αB) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αB) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + αB) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αB) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αB) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αB) / 2) : ℝ) : ℂ)]))})
    (hr2 : Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 2)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (m0 : Qubit × B)
    (hNoB : ∀ h, LocalLetter.siteB h ∈ word → ∀ m, ReachWord word m0 m → IsMonomialCol h m) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ))).PosSemidef := by
  have hSymA := r2_typeII_sym_of_sliceA ctx.ω.matrix αA hαA0 hαA1 hSliceA
  have hSymB := r2_typeII_sym_of_sliceA (swapPathMatrix ctx.ω.matrix) αB hαB0 hαB1 hSliceB
  obtain ⟨hωPT, hDiagA, _, _⟩ :=
    typeII_typeII_omega_props ctx.ω αA αB hαA0 hαA1 hαB0 hαB1 hSliceA hSymA hSliceB hSymB hr2
  by_cases hHasA : ∃ g, LocalLetter.siteA g ∈ word ∧ ∃ x0, ReachWord word m0 x0 ∧ IsTypeIIPairCol g x0
  · obtain ⟨g0, hg0, x0, hx0, hPair0⟩ := hHasA
    have hOrbYM := (r2_typeII_noB_orbit_YMonomial ctx hB1 αA hαA0 hαA1 hSliceA hDiagA
      word hWord m0 hNoB hg0 hx0 hPair0).2
    obtain ⟨VB, dB0, dB1, hVBReal, hVB1, hVB2, hdB0, hdB1, hdB01, hωBDiag⟩ :=
      r2_typeII_real_orth_eigenbasis ctx.swap.ω αB hαB0 hαB1 hSliceB
    have hRedBSwap : reducedA ctx.swap.ω.matrix = reducedB ctx.ω.matrix := by
      ext b1 b2; simp [reducedA, reducedB, QuantumContext.swap, Density.reindex]
    rw [hRedBSwap] at hωBDiag
    have hωBIsDiag : IsDiagInBasis VB (reducedB ctx.ω.matrix) := by
      constructor <;> rw [hωBDiag] <;> simp
    -- Induct on prefixes `pref` of `word`!
    have hPref : ∀ (pref : List (LocalLetter B)), (∀ l ∈ pref, l ∈ word) →
        InWordGroup word (localCircuit pref) ∧
        IsYMonomialWordOp VB (fun m => ReachWord word m0 m) (localCircuit pref) := by
      intro pref hSub
      induction pref using List.reverseRecOn with
      | nil =>
        exact ⟨InWordGroup.one, isYMonomialWordOp_one VB hVB1 _⟩
      | append_singleton rest l ih =>
        obtain ⟨hInRest, hYMRest⟩ := ih (fun x hx => hSub x (List.mem_append_left _ hx))
        have hlMem : l ∈ word := hSub l (List.mem_append_right _ (List.mem_singleton_self l))
        have hCat : localCircuit (rest ++ [l]) = l.toMatrix * localCircuit rest := by
          clear hSub ih hInRest hYMRest hlMem
          induction rest with
          | nil => simp [localCircuit]
          | cons a s ih2 => simp [localCircuit, ih2, Matrix.mul_assoc]
        rw [hCat]
        cases l with
        | siteA g =>
          exact ⟨InWordGroup.mul (InWordGroup.letterA hlMem) hInRest,
            isYMonomialWordOp_stepA ctx hB1 αA hαA0 hαA1 hSliceA VB word m0 g hlMem (hWord _ hlMem)
              (fun m hm m' U hU1 hU2 hCol => hOrbYM g hlMem m hm m' U hU1 hU2 hCol) hYMRest⟩
        | siteB h =>
          exact ⟨InWordGroup.mul (InWordGroup.letterB hlMem) hInRest,
            isYMonomialWordOp_stepB ctx hB1 αA hαA0 hαA1 hSliceA hDiagA VB hVB1 hVB2
              dB0 dB1 hdB0 hdB1 hdB01 hωBDiag word hWord m0 h hlMem (hWord _ hlMem)
              (hNoB h hlMem) hInRest hYMRest⟩
    obtain ⟨hInW, hYMW⟩ := hPref word (fun _ h => h)
    exact isYMonomialWordOp_ppt ctx.ω hωPT hDiagA VB hVBReal hVB1 hVB2 hωBIsDiag
      _ m0 ReachWord.base (localCircuit word) (ctx.hG_unit _ (inWordGroup_mem_G ctx hWord hInW)).1 hYMW
  · -- No `IsTypeIIPairCol` `A`-letter on `S` ⇒ every `A`-letter on `S` is `IsMonomialCol`!
    push_neg at hHasA
    have hMonoA : ∀ g, LocalLetter.siteA g ∈ word → ∀ m, ReachWord word m0 m → IsMonomialCol g m := by
      intro g hg m hm
      rcases r2_typeII_gate_of_mem_G ctx hB1 αA hαA0 hαA1 hSliceA g (hWord _ hg) m with hM | hP
      · exact hM
      · exact (hHasA g hg m hm hP).elim
    exact r2_monoA_monoB_ppt_of_ppt ctx (by rw [hωPT]; exact ctx.ω.positive) word m0 hMonoA hNoB

/-- **Complete `¬hasA` Type-(II, II) PPT Theorem (`r2_typeII_noA_ppt`):**
Exact `ctx.swap` symmetry corollary of `r2_typeII_noB_ppt`! -/
theorem r2_typeII_noA_ppt {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (αA αB : ℝ) (hαA0 : 0 < αA) (hαA1 : αA < 1) (hαB0 : 0 < αB) (hαB1 : αB < 1)
    (hSliceA : sliceSubspaceA ctx.ω.matrix =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αA) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αA) / 2) : ℝ) : ℂ)]))})
    (hSliceB : sliceSubspaceA (swapPathMatrix ctx.ω.matrix) =
      Submodule.span ℂ {
        Matrix.vecMulVec (![((Real.sqrt ((1 + αB) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αB) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αB) / 2) : ℝ) : ℂ), ((Real.sqrt ((1 - αB) / 2) : ℝ) : ℂ)])),
        Matrix.vecMulVec (![((Real.sqrt ((1 + αB) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αB) / 2) : ℝ) : ℂ)])
          (star (![((Real.sqrt ((1 + αB) / 2) : ℝ) : ℂ), -((Real.sqrt ((1 - αB) / 2) : ℝ) : ℂ)]))})
    (hr2B : Module.finrank ℂ (sliceSubspaceA (swapPathMatrix ctx.ω.matrix)) = 2)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (m0 : Qubit × B)
    (hNoA : ∀ g, LocalLetter.siteA g ∈ word → ∀ m, ReachWord word m0 m → IsMonomialCol g m) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ))).PosSemidef := by
  let wordS := word.map swapLocalLetter
  have hB1S : IsDiagonalB1 ctx.swap := isDiagonalB1_swap ctx hB1
  have hWordS : ∀ l ∈ wordS, l.toMatrix ∈ ctx.swap.G := by
    intro l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    change swapWholeMatrix (swapLocalLetter l0).toMatrix ∈ ctx.G
    have hEq : swapWholeMatrix (swapLocalLetter l0).toMatrix = l0.toMatrix := by
      cases l0 with
      | siteA g =>
        ext ⟨⟨a, b⟩, m⟩ ⟨⟨c, d⟩, m'⟩
        simp [swapLocalLetter, LocalLetter.toMatrix, localLiftA_apply, localLiftB_apply, swapWholeMatrix, swapWholeEquiv]
      | siteB h =>
        ext ⟨⟨a, b⟩, m⟩ ⟨⟨c, d⟩, m'⟩
        simp [swapLocalLetter, LocalLetter.toMatrix, localLiftA_apply, localLiftB_apply, swapWholeMatrix, swapWholeEquiv]
    rw [hEq]; exact hWord _ hl0
  have hNoBS : ∀ h, LocalLetter.siteB h ∈ wordS → ∀ m, ReachWord wordS m0 m → IsMonomialCol h m := by
    intro h hh m hm
    obtain ⟨l0, hl0, heq⟩ := List.mem_map.mp hh
    cases l0 with
    | siteA g =>
      simp only [swapLocalLetter, LocalLetter.siteB.injEq] at heq; subst heq
      exact hNoA g hl0 m ((reachWord_swap_iff word m0 m).mp hm)
    | siteB _ => simp [swapLocalLetter] at heq
  have hSliceBS : sliceSubspaceA (swapPathMatrix ctx.swap.ω.matrix) = sliceSubspaceA ctx.ω.matrix := by
    have hEq : swapPathMatrix ctx.swap.ω.matrix = ctx.ω.matrix := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [QuantumContext.swap, swapPathMatrix, Density.reindex]
    rw [hEq]
  have hPTs := r2_typeII_noB_ppt ctx.swap hB1S αB αA hαB0 hαB1 hαA0 hαA1 hSliceB
    (by rw [hSliceBS]; exact hSliceA) hr2B wordS hWordS m0 hNoBS
  have hSwapOut : partialTraceRight (localCircuit wordS * (ctx.swap.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit wordS)ᴴ) =
      swapPathMatrix (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ)) := by
    have hW : localCircuit wordS = swapWholeMatrix (localCircuit word) := (swapWholeMatrix_localCircuit word).symm
    have hKr : ctx.swap.ω.matrix ⊗ₖ matUnit m0 m0 = swapWholeMatrix (ctx.ω.matrix ⊗ₖ matUnit m0 m0) := rfl
    rw [hW, hKr, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
  have hRel : Classification.partialTranspose
        (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit word)ᴴ)) =
      (swapPathMatrix (Classification.partialTranspose
        (partialTraceRight (localCircuit wordS * (ctx.swap.ω.matrix ⊗ₖ matUnit m0 m0) * (localCircuit wordS)ᴴ))))ᵀ := by
    rw [hSwapOut]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, swapPathMatrix, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [hRel]
  exact posSemidef_transpose_local _ (hPTs.submatrix (Equiv.prodComm Qubit Qubit))

end Rank2TypeIINoB

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1R12
