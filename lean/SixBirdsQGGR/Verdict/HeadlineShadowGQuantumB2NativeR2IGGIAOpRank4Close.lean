import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIAOpRank2CellPartition
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossOpRank4Close

/-!
# Whole-Cell Zero-Callback Closure of `IGGI_A_C1_OPRANK4_V2`
(`V2.V.ROWS.Q.2.IGGI_A`, Frozen 2-Cell Partition `IGGI_A_OPRANK_2CELL_V2`)

Strictly additive child module importing frozen
`HeadlineShadowGQuantumB2NativeR2IGGIAOpRank2CellPartition.lean` and frozen
`HeadlineShadowGQuantumB2NativeR2NoCrossOpRank4Close.lean` with ZERO edits to any frozen
upstream file and strictly standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.

## Proof Architecture (Zero Unpaid Callbacks, Cross-Order `H` Admitted)
Reuses `#246`'s `hNoCross`-free `r_op = 4` structural engine (Theorem A, Theorem C, and
Subbranch B2 single-edge basis lock `O = singleEdgeBasisO u v w₀` → universal PPT) and
replaces the single no-cross barrier `exists_noncommuting_compressedEffect_of_noCross_H` by
three direct `hNoCross`-free algebraic barriers:
1. **`false_of_preservesDiag` (`PreservesDiag ctx.T ⇒ False`):**
   Every `compressedEffect ω T r` is purely diagonal and `orderProj c` is purely diagonal,
   so `H` (zero-diagonal) lies in `InQuantumShadowKernel ω T`, forcing `(H * H).trace = 0`,
   contradicting `H ≠ 0`.
2. **`false_of_preservesHBlocks_deg1_not_singleEdge` (`¬ IsSingleEdge H ∧ Deg1(H) ∧ PreservesHBlocks H T ⇒ False`):**
   Exhibits two disjoint edges `{u₁, v₁}` and `{u₂, v₂}` of `H`; the zero-diagonal kernel
   witness `X := H u₂ v₂ • E_{v₁,u₁} - H u₁ v₁ • E_{v₂,u₂} ∈ InQuantumShadowKernel ω T`
   combined with single-block support of every `compressedEffect ω T r` forces
   `compressedEffect ω T r u₁ v₁ = 0` for all `r`, placing `E_{v₁,u₁}` in the kernel and
   forcing `H u₁ v₁ = 0`.
3. **`iggi_a_branchB1_cross_false` (`IsSingleEdge H`, cross-order `u.1 ≠ v.1`, no inactive→`{u,v}` mixing ⇒ `False`):**
   Unitarity + `hNoInactToUV` makes `T` block-diagonal on `{u,v} ⊕ Inact`, killing
   `compressedEffect ω T r u v` for all `r ∉ {u,v}`. Then `∑ r, eff_r = 1` gives
   `eff_u[u,v] + eff_v[u,v] = 0`, while the Path partial trace of `hCmpFull`
   (`reachedOrderReflection ctx * (ω ⊗ 1) = (Ktilde * ω) ⊗ diag(f)`) gives
   `±(eff_u[u,v] - eff_v[u,v]) = (Ktilde * ω).trace * (diag f)[u,v] = 0`.
   Hence `eff_r[u,v] = 0` for all `r`, placing `E_{v,u}` in the kernel and forcing `H u v = 0`.
   (When `u.1 = v.1`, `hNoCross` holds automatically and `#246`'s `branchB1_false` gives `False`.)
4. **Subbranch B2 (`IsSingleEdge H` + some letter maps inactive `a₀ ∉ {u,v}` into `{u,v}` ⇒ `IsPPT`):**
   Direct Mode C transfer of `#246`'s `siteA_isBusMonomialInBasis_O` + `siteB_isBusMonomialInBasis_O`
   + `ppt_of_isBusMonomialInBasis` (zero `hNoCross`) closes `hC1` via `not_gie_of_ppt m`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2IGGIACell1SignedClose
open HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close
open NoCrossOpRank4Close

namespace IGGIAOpRank4Close

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev BusLabel (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (BusLabel B) (BusLabel B)
private abbrev Gate (B : Type) := CMatrix (Whole (BusLabel B)) (Whole (BusLabel B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × BusLabel B) (Qubit × BusLabel B)

section CrossOrderBarriers

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private lemma trace_mul_single (M : BusMat B) (a b : BusLabel B) :
    (M * Matrix.single a b (1 : ℂ)).trace = M b a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [Ne.symm hka]
    · intro hm; exact (hm (Finset.mem_univ a)).elim
  · intro i _ hib
    exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hib]
  · intro hm; exact (hm (Finset.mem_univ b)).elim

private lemma sum_compressedEffect_eq_one (ctx : QuantumContext B) :
    ∑ r : BusLabel B, compressedEffect ctx.ω.matrix ctx.T r = 1 := by
  have hTU := ctx.hG_unit ctx.T ctx.hT_mem
  ext j i
  simp only [Matrix.sum_apply, compressedEffect, Matrix.one_apply]
  have hSumM : ∀ p q : Path,
      ∑ r : BusLabel B, (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i) =
      if q = p ∧ j = i then 1 else 0 := fun p q => by
    rw [← Matrix.sum_apply]
    have hMat : ∑ r : BusLabel B, ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T = 1 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hI : ∑ r : BusLabel B, ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) = 1 := by
        ext ⟨x₁, l₁⟩ ⟨x₂, l₂⟩
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single,
          Matrix.of_apply, Prod.mk.injEq]
        rw [Finset.sum_eq_single l₁]
        · by_cases hx : x₁ = x₂ <;> by_cases hl : l₁ = l₂ <;> simp [hx, hl]
        · intro r _ hr; simp [hr]
        · intro hm; exact (hm (Finset.mem_univ l₁)).elim
      rw [hI, Matrix.mul_one, hTU.1]
    rw [hMat]; simp [Matrix.one_apply]
  have hSwap : ∑ r : BusLabel B, ∑ p : Path, ∑ q : Path,
      ctx.ω.matrix p q * (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i) =
      ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
        (∑ r : BusLabel B, (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i)) := by
    trans ∑ p : Path, ∑ r : BusLabel B, ∑ q : Path,
        ctx.ω.matrix p q * (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i)
    · rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => by rw [← Finset.mul_sum]
  rw [hSwap]
  simp_rw [hSumM]
  by_cases hji : j = i
  · subst hji; simp only [and_true, ↓reduceIte]
    have hTr : ∑ p : Path, ctx.ω.matrix p p = 1 := ctx.ω.trace_one
    trans ∑ p : Path, ctx.ω.matrix p p
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp]
      · intro hm; exact (hm (Finset.mem_univ p)).elim
    · exact hTr
  · simp [hji]

/-- **Barrier 1 (`PreservesDiag ctx.T ⇒ False`, zero `hNoCross`):**
If `PreservesDiag ctx.T`, then every `compressedEffect ω T r` is purely diagonal, so `H` itself
lies in `InQuantumShadowKernel ω T`, forcing `(H * H).trace = 0`, contradicting `H ≠ 0`. -/
lemma false_of_preservesDiag (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hDiag : PreservesDiag ctx.T) : False := by
  have hOff0 : ∀ r j i : BusLabel B, j ≠ i → compressedEffect ctx.ω.matrix ctx.T r j i = 0 := by
    intro r j i hji
    simp only [compressedEffect]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    have h0 : (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i) = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single, Matrix.of_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hkr : r = k
      · subst hkr
        simp only [and_true]
        have hS : (∑ x : Path, ∑ l : BusLabel B,
            star (ctx.T (x, l) (q, j)) * ((if x = y then (1 : ℂ) else 0) * (if r = l then 1 else 0))) =
            star (ctx.T (y, r) (q, j)) := by
          rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single r]
            · simp
            · intro l _ hl; simp [Ne.symm hl]
            · intro hm; exact (hm (Finset.mem_univ r)).elim
          · intro x _ hx; refine Finset.sum_eq_zero fun l _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ y)).elim
        rw [hS]
        by_cases ht1 : ctx.T (y, r) (q, j) = 0
        · simp [ht1]
        · by_cases ht2 : ctx.T (y, r) (p, i) = 0
          · simp [ht2]
          · exact (hji (hDiag y q r j i ht1 y p ht2)).elim
      · have hS0 : (∑ x : Path, ∑ l : BusLabel B,
            star (ctx.T (x, l) (q, j)) * ((if x = y then (1 : ℂ) else 0) * (if r = l ∧ r = k then 1 else 0))) = 0 :=
          Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun l _ => by simp [hkr]
        rw [hS0, zero_mul]
    rw [h0, mul_zero]
  have hHinK : InQuantumShadowKernel ctx.ω.matrix ctx.T H := by
    refine ⟨fun r => ?_, fun c => ?_⟩
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [hd j]
      · intro i _ hij; simp [hOff0 r j i (Ne.symm hij)]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    · rw [trace_orderProj_mul]
      exact Finset.sum_eq_zero fun s _ => hd (c, s)
  have hHH : (H * H).trace = 0 := ((hKern H).mp hHinK).2
  exact trace_sq_ne_zero_of_herm_ne_zero H hH hne hHH

/-- **Barrier 2 (`¬ IsSingleEdge H ∧ Deg1(H) ∧ PreservesHBlocks H T ⇒ False`, zero `hNoCross`):**
Exhibits two disjoint edges `{u₁, v₁}` and `{u₂, v₂}` of `H`. The zero-diagonal kernel witness
`X := H u₂ v₂ • E_{v₁,u₁} - H u₁ v₁ • E_{v₂,u₂}` has `(H * X).trace = 0`, while every
`compressedEffect ω T r` is supported in a single `H`-block, forcing `compressedEffect ω T r u₁ v₁ = 0`
for all `r`, hence `E_{v₁,u₁} ∈ InQuantumShadowKernel ω T`, contradicting `H u₁ v₁ ≠ 0`. -/
lemma false_of_preservesHBlocks_deg1_not_singleEdge (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNotSE : ¬ IsSingleEdge H)
    (hActiveDeg1 : ∀ x y z : BusLabel B, H x y ≠ 0 → H x z ≠ 0 → y = z)
    (hBlocks : PreservesHBlocks H ctx.T) : False := by
  have hTU := ctx.hG_unit ctx.T ctx.hT_mem
  have hAdj_symm : ∀ x y : BusLabel B, H x y ≠ 0 → H y x ≠ 0 := fun x y hxy => by
    have hS : H y x = star (H x y) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq y) x).symm
    rw [hS]; exact star_ne_zero.mpr hxy
  have hSame_symm : ∀ x y, SameHBlock H x y → SameHBlock H y x := by
    intro x y h; rcases h with rfl | hHxy
    · exact Or.inl rfl
    · exact Or.inr (hAdj_symm x y hHxy)
  have hSame_trans : ∀ x y z, SameHBlock H x y → SameHBlock H y z → SameHBlock H x z := by
    intro x y z h1 h2
    rcases h1 with rfl | h1; · exact h2
    rcases h2 with rfl | h2; · exact Or.inr h1
    exact Or.inl (hActiveDeg1 y x z (hAdj_symm x y h1) h2)
  -- Pick two distinct edges `(u₁, v₁)` and `(u₂, v₂)` of `H`:
  have hEx1 : ∃ u₁ v₁ : BusLabel B, H u₁ v₁ ≠ 0 := by
    by_contra hall; push_neg at hall
    apply hne; ext i j; exact hall i j
  obtain ⟨u₁, v₁, hH1⟩ := hEx1
  have huv1 : u₁ ≠ v₁ := by rintro rfl; exact hH1 (hd u₁)
  have hEx2 : ∃ u₂ v₂ : BusLabel B, H u₂ v₂ ≠ 0 ∧ ¬ ((u₂ = u₁ ∧ v₂ = v₁) ∨ (u₂ = v₁ ∧ v₂ = u₁)) := by
    by_contra hall; push_neg at hall
    exact hNotSE ⟨u₁, v₁, huv1, hall⟩
  obtain ⟨u₂, v₂, hH2, hNotEq12⟩ := hEx2
  have huv2 : u₂ ≠ v₂ := by rintro rfl; exact hH2 (hd u₂)
  have hDisj : ¬ SameHBlock H u₁ u₂ := by
    intro hS
    rcases hS with rfl | hH12
    · exact hNotEq12 (Or.inl ⟨rfl, hActiveDeg1 u₁ v₂ v₁ hH2 hH1⟩)
    · have hu2v1 : u₂ = v₁ := hActiveDeg1 u₁ u₂ v₁ hH12 hH1
      subst hu2v1
      have hv2u1 : v₂ = u₁ := hActiveDeg1 u₂ v₂ u₁ hH2 (hAdj_symm u₁ u₂ hH1)
      exact hNotEq12 (Or.inr ⟨rfl, hv2u1⟩)
  -- Every row `r` of `ctx.T` has a representative column `colRep r` so `compressedEffect r` is supported in one `H`-block:
  have hExCol : ∀ r : BusLabel B, ∃ i : BusLabel B, ∃ x y : Path, ctx.T (x, r) (y, i) ≠ 0 := fun r => by
    by_contra h; push_neg at h
    have h1 := congrFun (congrFun hTU.2 ((0, 0), r)) ((0, 0), r)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)] at h1
    have h0 : ∑ y : Path, ∑ i : BusLabel B, ctx.T ((0, 0), r) (y, i) * star (ctx.T ((0, 0), r) (y, i)) = 0 :=
      Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun i _ => by simp [h i (0, 0) y]
    rw [h0] at h1; exact zero_ne_one h1
  let colRep : BusLabel B → BusLabel B := fun r => Classical.choose (hExCol r)
  have hRowSupp : ∀ (r i : BusLabel B) (x y : Path), ctx.T (x, r) (y, i) ≠ 0 → SameHBlock H i (colRep r) := by
    intro r i x y hne0
    obtain ⟨x₀, y₀, h0⟩ := Classical.choose_spec (hExCol r)
    exact hBlocks x y r r i (colRep r) (Or.inl rfl) hne0 x₀ y₀ h0
  have hM_supp : ∀ (r j i : BusLabel B),
      ¬ (SameHBlock H j (colRep r) ∧ SameHBlock H i (colRep r)) →
      compressedEffect ctx.ω.matrix ctx.T r j i = 0 := by
    intro r j i hNot
    simp only [compressedEffect]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    have h0 : (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i) = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single, Matrix.of_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hkr : r = k
      · subst hkr
        simp only [and_true]
        have hS : (∑ x : Path, ∑ l : BusLabel B,
            star (ctx.T (x, l) (q, j)) * ((if x = y then (1 : ℂ) else 0) * (if r = l then 1 else 0))) =
            star (ctx.T (y, r) (q, j)) := by
          rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single r]
            · simp
            · intro l _ hl; simp [Ne.symm hl]
            · intro hm; exact (hm (Finset.mem_univ r)).elim
          · intro x _ hx; refine Finset.sum_eq_zero fun l _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ y)).elim
        rw [hS]
        by_cases ht1 : ctx.T (y, r) (q, j) = 0
        · simp [ht1]
        · by_cases ht2 : ctx.T (y, r) (p, i) = 0
          · simp [ht2]
          · exact (hNot ⟨hRowSupp r j y q ht1, hRowSupp r i y p ht2⟩).elim
      · have hS0 : (∑ x : Path, ∑ l : BusLabel B,
            star (ctx.T (x, l) (q, j)) * ((if x = y then (1 : ℂ) else 0) * (if r = l ∧ r = k then 1 else 0))) = 0 :=
          Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun l _ => by simp [hkr]
        rw [hS0, zero_mul]
    rw [h0, mul_zero]
  -- Kernel witness `X := H u₂ v₂ • E_{v₁,u₁} - H u₁ v₁ • E_{v₂,u₂}`:
  let X : BusMat B := H u₂ v₂ • Matrix.single v₁ u₁ (1 : ℂ) - H u₁ v₁ • Matrix.single v₂ u₂ (1 : ℂ)
  have hXd : ∀ i : BusLabel B, X i i = 0 := fun i => by
    simp only [X, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    have h1 : ¬ (v₁ = i ∧ u₁ = i) := fun ⟨ha, hb⟩ => huv1 (hb.trans ha.symm)
    have h2 : ¬ (v₂ = i ∧ u₂ = i) := fun ⟨ha, hb⟩ => huv2 (hb.trans ha.symm)
    simp [h1, h2]
  have hHX : (H * X).trace = 0 := by
    simp only [X, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
      trace_mul_single, smul_eq_mul]
    ring
  have hXinK : InQuantumShadowKernel ctx.ω.matrix ctx.T X := (hKern X).mpr ⟨hXd, hHX⟩
  -- For EVERY `r`, `compressedEffect ω T r u₁ v₁ = 0`:
  have hEff0 : ∀ r : BusLabel B, compressedEffect ctx.ω.matrix ctx.T r u₁ v₁ = 0 := by
    intro r
    by_cases h1 : SameHBlock H u₁ (colRep r)
    · have h2 : ¬ SameHBlock H u₂ (colRep r) := fun h2 =>
        hDisj (hSame_trans u₁ (colRep r) u₂ h1 (hSame_symm u₂ (colRep r) h2))
      have hEff2 : compressedEffect ctx.ω.matrix ctx.T r u₂ v₂ = 0 :=
        hM_supp r u₂ v₂ fun ⟨ha, _⟩ => h2 ha
      have hTr0 : (compressedEffect ctx.ω.matrix ctx.T r * X).trace = 0 := hXinK.1 r
      simp only [X, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
        trace_mul_single, smul_eq_mul, hEff2, mul_zero, sub_zero] at hTr0
      exact (mul_eq_zero.mp hTr0).resolve_left hH2
    · exact hM_supp r u₁ v₁ fun ⟨ha, _⟩ => h1 ha
  -- Hence `Matrix.single v₁ u₁ 1 ∈ InQuantumShadowKernel ω T`, contradicting `H u₁ v₁ ≠ 0`!
  have hE1K : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single v₁ u₁ (1 : ℂ)) := by
    refine ⟨fun r => ?_, fun c => ?_⟩
    · rw [trace_mul_single]; exact hEff0 r
    · rw [trace_orderProj_mul]
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [Matrix.single_apply]
      have h1 : ¬ (v₁ = (c, s) ∧ u₁ = (c, s)) := fun ⟨ha, hb⟩ => huv1 (hb.trans ha.symm)
      simp [h1]
  have hH1_0 : (H * Matrix.single v₁ u₁ (1 : ℂ)).trace = 0 := ((hKern _).mp hE1K).2
  rw [trace_mul_single] at hH1_0
  exact hH1 hH1_0

/-- **Branch A Complete (`¬ IsSingleEdge H ⇒ False` on `IGGI_A_C1_OPRANK4_V2`, zero `hNoCross`):**
Identical `r_op = 4` dichotomy to `#246`'s `branchA_false`, with Barriers 1 and 2 replacing
`exists_noncommuting_compressedEffect_of_noCross_H`. -/
theorem iggi_a_branchA_false (ctx : QuantumContext B)
    (hR4A : HasRawSliceRank4A ctx.ω.matrix) (hR4B : HasRawSliceRank4B ctx.ω.matrix)
    (wordLetters : List (LocalLetter B))
    (hLettersMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G ∧ l.toMatrixᴴ ∈ ctx.G)
    (hCirc : localCircuit wordLetters = ctx.T)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNotSE : ¬ IsSingleEdge H) : False := by
  have hFullA := hasFullAliceSliceSpan_of_rawSliceRank4A hR4A
  have hFullB := hasFullBobSliceSpan_of_rawSliceRank4B hR4B
  have hFullSw := ctx_swap_fullAliceSpan ctx hFullB
  have hKernSw := ctx_swap_kern ctx H hKern
  have hPD_swap : ∀ U : Gate B, PreservesDiag (swapWholeMatrix U) → PreservesDiag U := by
    intro U hPD ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ r i₁ i₂ h1 ⟨a₃, b₃⟩ ⟨a₄, b₄⟩ h2
    exact hPD (b₁, a₁) (b₂, a₂) r i₁ i₂ h1 (b₃, a₃) (b₄, a₄) h2
  have hPB_swap : ∀ U : Gate B, PreservesHBlocks H (swapWholeMatrix U) → PreservesHBlocks H U := by
    intro U hPB ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ r₁ r₂ i₁ i₂ hSr h1 ⟨a₃, b₃⟩ ⟨a₄, b₄⟩ h2
    exact hPB (b₁, a₁) (b₂, a₂) r₁ r₂ i₁ i₂ hSr h1 (b₃, a₃) (b₄, a₄) h2
  have hSwapLiftB : ∀ h : SiteGate B, localLiftB h = swapWholeMatrix (localLiftA h) := fun h => by
    ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
    simp [swapWholeMatrix, swapWholeEquiv, HeadlineShadowGQFTExclusion.localLiftA_apply,
      HeadlineShadowGQFTExclusion.localLiftB_apply]
  have hSwapProd : ∀ h : SiteGate B,
      (∀ r : BusLabel B, ∃ (π_r : BusLabel B) (A_r C_r : QMat),
        (A_rᴴ * A_r = 1 ∧ A_r * A_rᴴ = 1) ∧ (C_rᴴ * C_r = 1 ∧ C_r * C_rᴴ = 1) ∧
        ∀ (a₁ b₁ a₂ b₂ : Qubit) (i : BusLabel B),
          localLiftA h ((a₁, b₁), r) ((a₂, b₂), i) = if i = π_r then A_r a₁ a₂ * C_r b₁ b₂ else 0) →
      (∀ r : BusLabel B, ∃ (π_r : BusLabel B) (A_r C_r : QMat),
        (A_rᴴ * A_r = 1 ∧ A_r * A_rᴴ = 1) ∧ (C_rᴴ * C_r = 1 ∧ C_r * C_rᴴ = 1) ∧
        ∀ (a₁ b₁ a₂ b₂ : Qubit) (i : BusLabel B),
          localLiftB h ((a₁, b₁), r) ((a₂, b₂), i) = if i = π_r then A_r a₁ a₂ * C_r b₁ b₂ else 0) := by
    intro h hP r
    obtain ⟨π_r, A_r, C_r, hAU, hCU, hEq⟩ := hP r
    refine ⟨π_r, C_r, A_r, hCU, hAU, fun a₁ b₁ a₂ b₂ i => ?_⟩
    rw [hSwapLiftB h]
    change localLiftA h ((b₁, a₁), r) ((b₂, a₂), i) = _
    rw [hEq b₁ a₁ b₂ a₂ i]; by_cases hi : i = π_r <;> simp [hi, mul_comm]
  have hCircDiag : ∀ w : List (LocalLetter B), (∀ l ∈ w, PreservesDiag l.toMatrix) → PreservesDiag (localCircuit w) := by
    intro w; induction w with
    | nil => intro _; exact preservesDiag_one
    | cons l tl ih =>
      intro hAll
      have h1 : localCircuit (l :: tl) = localCircuit tl * l.toMatrix := rfl
      rw [h1]
      exact preservesDiag_mul (ih fun x hx => hAll x (List.mem_cons_of_mem _ hx))
        (hAll l List.mem_cons_self)
  have hCircBlocks : ∀ w : List (LocalLetter B),
      (∀ l ∈ w, PreservesHBlocks H l.toMatrix) → PreservesHBlocks H (localCircuit w) := by
    intro w; induction w with
    | nil => intro _; exact preservesHBlocks_one H
    | cons l tl ih =>
      intro hAll
      have h1 : localCircuit (l :: tl) = localCircuit tl * l.toMatrix := rfl
      rw [h1]
      exact preservesHBlocks_mul (ih fun x hx => hAll x (List.mem_cons_of_mem _ hx))
        (hAll l List.mem_cons_self)
  by_cases hExCne : ∃ l ∈ wordLetters,
      (∃ g : SiteGate B, l = .siteA g ∧ ∃ E₀ : QMat, alphaOff H gᴴ E₀ ≠ 0) ∨
      (∃ h : SiteGate B, l = .siteB h ∧ ∃ E₀ : QMat, alphaOff H hᴴ E₀ ≠ 0)
  · rcases hExCne with ⟨l₀, hl₀Mem, ⟨g₀, rfl, hCne₀⟩ | ⟨h₀, rfl, hCne₀⟩⟩
    · have hg₀H : localLiftA g₀ᴴ ∈ ctx.G := by
        simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] using (hLettersMem _ hl₀Mem).2
      obtain ⟨hDeg1, _, _⟩ := popA_diag_and_blocks_of_C_ne_zero ctx hFullA H hH hd hne hKern hNotSE g₀ᴴ hg₀H hCne₀
      have hAllBlocks : ∀ l ∈ wordLetters, PreservesHBlocks H l.toMatrix := by
        intro l hl
        cases l with
        | siteA g =>
          have hg : localLiftA g ∈ ctx.G := (hLettersMem _ hl).1
          have hgH : localLiftA gᴴ ∈ ctx.G := by
            simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] using (hLettersMem _ hl).2
          by_cases hCg : ∃ E₀ : QMat, alphaOff H g E₀ ≠ 0
          · exact (popA_diag_and_blocks_of_C_ne_zero ctx hFullA H hH hd hne hKern hNotSE g hg hCg).2.1
          · push_neg at hCg
            have hCgH : ∀ E₀ : QMat, alphaOff H gᴴ E₀ = 0 := by
              by_contra h; push_neg at h
              obtain ⟨_, _, hE⟩ := popA_diag_and_blocks_of_C_ne_zero ctx hFullA H hH hd hne hKern hNotSE gᴴ hgH h
              rw [Matrix.conjTranspose_conjTranspose] at hE
              obtain ⟨E₀, hE₀⟩ := hE; exact hE₀ (hCg E₀)
            have hP := (preservesDiag_and_prod_of_C_zero_adj ctx hFullA H hH hd hne hKern hNotSE g hg hgH hCgH).2
            exact monomial_preservesHBlocks_of_exists_C_ne_zero ctx hFullA H hH hd hne hKern g₀ᴴ hg₀H hCne₀
              (localLiftA g) hg (ctx.hG_unit _ hg) hP
        | siteB h =>
          have hh : localLiftB h ∈ ctx.G := (hLettersMem _ hl).1
          have hhH : localLiftB hᴴ ∈ ctx.G := by
            simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose] using (hLettersMem _ hl).2
          have hhSw : localLiftA h ∈ ctx.swap.G := ctx_swap_liftA_mem ctx h hh
          have hhHSw : localLiftA hᴴ ∈ ctx.swap.G := ctx_swap_liftA_mem ctx hᴴ hhH
          by_cases hCh : ∃ E₀ : QMat, alphaOff H h E₀ ≠ 0
          · have hPB := (popA_diag_and_blocks_of_C_ne_zero ctx.swap hFullSw H hH hd hne hKernSw hNotSE h hhSw hCh).2.1
            rw [LocalLetter.toMatrix, hSwapLiftB h]
            exact hPB_swap (swapWholeMatrix (localLiftA h)) (by
              have hInv : swapWholeMatrix (swapWholeMatrix (localLiftA h)) = localLiftA h := by
                ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩; rfl
              rw [hInv]; exact hPB)
          · push_neg at hCh
            have hChH : ∀ E₀ : QMat, alphaOff H hᴴ E₀ = 0 := by
              by_contra h'; push_neg at h'
              obtain ⟨_, _, hE⟩ := popA_diag_and_blocks_of_C_ne_zero ctx.swap hFullSw H hH hd hne hKernSw hNotSE hᴴ hhHSw h'
              rw [Matrix.conjTranspose_conjTranspose] at hE
              obtain ⟨E₀, hE₀⟩ := hE; exact hE₀ (hCh E₀)
            have hP := (preservesDiag_and_prod_of_C_zero_adj ctx.swap hFullSw H hH hd hne hKernSw hNotSE h hhSw hhHSw hChH).2
            exact monomial_preservesHBlocks_of_exists_C_ne_zero ctx hFullA H hH hd hne hKern g₀ᴴ hg₀H hCne₀
              (localLiftB h) hh (ctx.hG_unit _ hh) (hSwapProd h hP)
      have hTBlocks : PreservesHBlocks H ctx.T := hCirc ▸ hCircBlocks wordLetters hAllBlocks
      exact false_of_preservesHBlocks_deg1_not_singleEdge ctx H hH hd hne hKern hNotSE hDeg1 hTBlocks
    · have hh₀H : localLiftB h₀ᴴ ∈ ctx.G := by
        simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose] using (hLettersMem _ hl₀Mem).2
      have hh₀HSw : localLiftA h₀ᴴ ∈ ctx.swap.G := ctx_swap_liftA_mem ctx h₀ᴴ hh₀H
      obtain ⟨hDeg1, _, _⟩ := popA_diag_and_blocks_of_C_ne_zero ctx.swap hFullSw H hH hd hne hKernSw hNotSE h₀ᴴ hh₀HSw hCne₀
      have hAllBlocks : ∀ l ∈ wordLetters, PreservesHBlocks H l.toMatrix := by
        intro l hl
        cases l with
        | siteA g =>
          have hg : localLiftA g ∈ ctx.G := (hLettersMem _ hl).1
          have hgH : localLiftA gᴴ ∈ ctx.G := by
            simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] using (hLettersMem _ hl).2
          by_cases hCg : ∃ E₀ : QMat, alphaOff H g E₀ ≠ 0
          · exact (popA_diag_and_blocks_of_C_ne_zero ctx hFullA H hH hd hne hKern hNotSE g hg hCg).2.1
          · push_neg at hCg
            have hCgH : ∀ E₀ : QMat, alphaOff H gᴴ E₀ = 0 := by
              by_contra h'; push_neg at h'
              obtain ⟨_, _, hE⟩ := popA_diag_and_blocks_of_C_ne_zero ctx hFullA H hH hd hne hKern hNotSE gᴴ hgH h'
              rw [Matrix.conjTranspose_conjTranspose] at hE
              obtain ⟨E₀, hE₀⟩ := hE; exact hE₀ (hCg E₀)
            have hP := (preservesDiag_and_prod_of_C_zero_adj ctx hFullA H hH hd hne hKern hNotSE g hg hgH hCgH).2
            have hgSw : localLiftB g ∈ ctx.swap.G := by
              change swapWholeMatrix (localLiftB g) ∈ ctx.G
              have hEq : swapWholeMatrix (localLiftB g) = localLiftA g := by
                ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
                simp [swapWholeMatrix, swapWholeEquiv, HeadlineShadowGQFTExclusion.localLiftA_apply,
                  HeadlineShadowGQFTExclusion.localLiftB_apply]
              rw [hEq]; exact hg
            have hPB := monomial_preservesHBlocks_of_exists_C_ne_zero ctx.swap hFullSw H hH hd hne hKernSw h₀ᴴ hh₀HSw hCne₀
              (localLiftB g) hgSw (ctx.swap.hG_unit _ hgSw) (hSwapProd g hP)
            exact hPB_swap (localLiftA g) (by rw [← hSwapLiftB g]; exact hPB)
        | siteB h =>
          have hh : localLiftB h ∈ ctx.G := (hLettersMem _ hl).1
          have hhH : localLiftB hᴴ ∈ ctx.G := by
            simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose] using (hLettersMem _ hl).2
          have hhSw : localLiftA h ∈ ctx.swap.G := ctx_swap_liftA_mem ctx h hh
          have hhHSw : localLiftA hᴴ ∈ ctx.swap.G := ctx_swap_liftA_mem ctx hᴴ hhH
          by_cases hCh : ∃ E₀ : QMat, alphaOff H h E₀ ≠ 0
          · have hPB := (popA_diag_and_blocks_of_C_ne_zero ctx.swap hFullSw H hH hd hne hKernSw hNotSE h hhSw hCh).2.1
            rw [LocalLetter.toMatrix, hSwapLiftB h]
            exact hPB_swap (swapWholeMatrix (localLiftA h)) (by
              have hInv : swapWholeMatrix (swapWholeMatrix (localLiftA h)) = localLiftA h := by
                ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩; rfl
              rw [hInv]; exact hPB)
          · push_neg at hCh
            have hChH : ∀ E₀ : QMat, alphaOff H hᴴ E₀ = 0 := by
              by_contra h'; push_neg at h'
              obtain ⟨_, _, hE⟩ := popA_diag_and_blocks_of_C_ne_zero ctx.swap hFullSw H hH hd hne hKernSw hNotSE hᴴ hhHSw h'
              rw [Matrix.conjTranspose_conjTranspose] at hE
              obtain ⟨E₀, hE₀⟩ := hE; exact hE₀ (hCh E₀)
            have hP := (preservesDiag_and_prod_of_C_zero_adj ctx.swap hFullSw H hH hd hne hKernSw hNotSE h hhSw hhHSw hChH).2
            have hPB := monomial_preservesHBlocks_of_exists_C_ne_zero ctx.swap hFullSw H hH hd hne hKernSw h₀ᴴ hh₀HSw hCne₀
              (localLiftA h) hhSw (ctx.swap.hG_unit _ hhSw) hP
            rw [LocalLetter.toMatrix, hSwapLiftB h]
            exact hPB_swap (swapWholeMatrix (localLiftA h)) (by
              have hInv : swapWholeMatrix (swapWholeMatrix (localLiftA h)) = localLiftA h := by
                ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩; rfl
              rw [hInv]; exact hPB)
      have hTBlocks : PreservesHBlocks H ctx.T := hCirc ▸ hCircBlocks wordLetters hAllBlocks
      exact false_of_preservesHBlocks_deg1_not_singleEdge ctx H hH hd hne hKern hNotSE hDeg1 hTBlocks
  · push_neg at hExCne
    have hAllDiag : ∀ l ∈ wordLetters, PreservesDiag l.toMatrix := by
      intro l hl
      cases l with
      | siteA g =>
        have hg : localLiftA g ∈ ctx.G := (hLettersMem _ hl).1
        have hgH : localLiftA gᴴ ∈ ctx.G := by
          simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] using (hLettersMem _ hl).2
        have hC0 : ∀ E₀ : QMat, alphaOff H gᴴ E₀ = 0 := (hExCne (.siteA g) hl).1 g rfl
        exact (preservesDiag_and_prod_of_C_zero_adj ctx hFullA H hH hd hne hKern hNotSE g hg hgH hC0).1
      | siteB h =>
        have hh : localLiftB h ∈ ctx.G := (hLettersMem _ hl).1
        have hhH : localLiftB hᴴ ∈ ctx.G := by
          simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose] using (hLettersMem _ hl).2
        have hhSw : localLiftA h ∈ ctx.swap.G := ctx_swap_liftA_mem ctx h hh
        have hhHSw : localLiftA hᴴ ∈ ctx.swap.G := ctx_swap_liftA_mem ctx hᴴ hhH
        have hC0 : ∀ E₀ : QMat, alphaOff H hᴴ E₀ = 0 := (hExCne (.siteB h) hl).2 h rfl
        have hPD := (preservesDiag_and_prod_of_C_zero_adj ctx.swap hFullSw H hH hd hne hKernSw hNotSE h hhSw hhHSw hC0).1
        rw [LocalLetter.toMatrix, hSwapLiftB h]
        exact hPD_swap (swapWholeMatrix (localLiftA h)) (by
          have hInv : swapWholeMatrix (swapWholeMatrix (localLiftA h)) = localLiftA h := by
            ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩; rfl
          rw [hInv]; exact hPD)
    have hTDiag : PreservesDiag ctx.T := hCirc ▸ hCircDiag wordLetters hAllDiag
    exact false_of_preservesDiag ctx H hH hd hne hKern hTDiag

omit [Nonempty B] in
/-- Unitary block-diagonality on `{u, v} ⊕ Inact`: if a unitary gate `W` maps no inactive `a ∉ {u,v}`
into `{u,v}`, then `W` also maps no `{u,v}` into any inactive `r ∉ {u,v}`. -/
private lemma unitary_blockDiag_uv (W : Gate B) (hWU : Wᴴ * W = 1 ∧ W * Wᴴ = 1)
    (u v : BusLabel B) (huv : u ≠ v)
    (hNoInactToUV : ∀ (x y : Path) (r a : BusLabel B),
      (r = u ∨ r = v) → a ≠ u → a ≠ v → W (x, r) (y, a) = 0) :
    ∀ (x y : Path) (r a : BusLabel B),
      r ≠ u → r ≠ v → (a = u ∨ a = v) → W (x, r) (y, a) = 0 := by
  let S : Finset (BusLabel B) := {u, v}
  have hRowSum : ∑ r ∈ S, ∑ x : Path, ∑ y : Path, ∑ a ∈ S, Complex.normSq (W (x, r) (y, a)) = 8 := by
    have hR : ∀ r ∈ S, ∑ x : Path, ∑ y : Path, ∑ a ∈ S, Complex.normSq (W (x, r) (y, a)) = 4 := by
      intro r hr
      have hr' : r = u ∨ r = v := by simpa [S] using hr
      have hx1 : ∀ x : Path, ∑ y : Path, ∑ a ∈ S, Complex.normSq (W (x, r) (y, a)) = 1 := fun x => by
        have h1 := congrFun (congrFun hWU.2 (x, r)) (x, r)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)] at h1
        have hRe := congrArg Complex.re h1
        have hT : ∀ (y : Path) (a : BusLabel B),
            (W (x, r) (y, a) * star (W (x, r) (y, a))).re = Complex.normSq (W (x, r) (y, a)) :=
          fun y a => by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        have hTot : ∑ y : Path, ∑ a : BusLabel B, Complex.normSq (W (x, r) (y, a)) = 1 := by
          simpa [Complex.re_sum, hT] using hRe
        rw [← hTot]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_subset (Finset.subset_univ S)]
        intro a _ ha
        have ⟨hau, hav⟩ : a ≠ u ∧ a ≠ v := by simpa [S] using ha
        simp [hNoInactToUV x y r a hr' hau hav]
      simp_rw [hx1, Finset.sum_const, Finset.card_univ]
      norm_num
    rw [Finset.sum_congr rfl hR, Finset.sum_const, Finset.card_pair huv]
    norm_num
  have hColSum : ∑ a ∈ S, ∑ y : Path, ∑ x : Path, ∑ r : BusLabel B, Complex.normSq (W (x, r) (y, a)) = 8 := by
    have hC : ∀ a ∈ S, ∑ y : Path, ∑ x : Path, ∑ r : BusLabel B, Complex.normSq (W (x, r) (y, a)) = 4 := by
      intro a _
      have hy1 : ∀ y : Path, ∑ x : Path, ∑ r : BusLabel B, Complex.normSq (W (x, r) (y, a)) = 1 := fun y => by
        have h1 := congrFun (congrFun hWU.1 (y, a)) (y, a)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)] at h1
        have hRe := congrArg Complex.re h1
        have hT : ∀ (x : Path) (r : BusLabel B),
            (star (W (x, r) (y, a)) * W (x, r) (y, a)).re = Complex.normSq (W (x, r) (y, a)) :=
          fun x r => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        simpa [Complex.re_sum, hT] using hRe
      simp_rw [hy1, Finset.sum_const, Finset.card_univ]
      norm_num
    rw [Finset.sum_congr rfl hC, Finset.sum_const, Finset.card_pair huv]
    norm_num
  have hSwap : ∑ r ∈ S, ∑ x : Path, ∑ y : Path, ∑ a ∈ S, Complex.normSq (W (x, r) (y, a)) =
      ∑ a ∈ S, ∑ y : Path, ∑ x : Path, ∑ r ∈ S, Complex.normSq (W (x, r) (y, a)) := by
    trans ∑ r ∈ S, ∑ a ∈ S, ∑ x : Path, ∑ y : Path, Complex.normSq (W (x, r) (y, a))
    · refine Finset.sum_congr rfl fun r _ => ?_
      trans ∑ x : Path, ∑ a ∈ S, ∑ y : Path, Complex.normSq (W (x, r) (y, a))
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      trans ∑ y : Path, ∑ r ∈ S, ∑ x : Path, Complex.normSq (W (x, r) (y, a))
      · trans ∑ r ∈ S, ∑ y : Path, ∑ x : Path, Complex.normSq (W (x, r) (y, a))
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        · rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have hSplit : ∑ a ∈ S, ∑ y : Path, ∑ x : Path, ∑ r : BusLabel B, Complex.normSq (W (x, r) (y, a)) =
      (∑ a ∈ S, ∑ y : Path, ∑ x : Path, ∑ r ∈ S, Complex.normSq (W (x, r) (y, a))) +
      (∑ a ∈ S, ∑ y : Path, ∑ x : Path, ∑ r ∈ Finset.univ \ S, Complex.normSq (W (x, r) (y, a))) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have hZero : ∑ a ∈ S, ∑ y : Path, ∑ x : Path, ∑ r ∈ Finset.univ \ S, Complex.normSq (W (x, r) (y, a)) = 0 := by
    linarith
  intro x y r a hru hrv ha
  have haS : a ∈ S := by simpa [S] using ha
  have hrS : r ∈ Finset.univ \ S := by simp [S, hru, hrv]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => Finset.sum_nonneg fun y' _ =>
    Finset.sum_nonneg fun x' _ => Finset.sum_nonneg fun r' _ => Complex.normSq_nonneg _).mp hZero a haS
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => Finset.sum_nonneg fun x' _ =>
    Finset.sum_nonneg fun r' _ => Complex.normSq_nonneg _).mp h1 y (Finset.mem_univ y)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => Finset.sum_nonneg fun r' _ =>
    Complex.normSq_nonneg _).mp h2 x (Finset.mem_univ x)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => Complex.normSq_nonneg _).mp h3 r hrS
  exact Complex.normSq_eq_zero.mp h4

/-- **Barrier 3 (Subbranch B1-Cross: `IsSingleEdge H` with cross-order `u.1 ≠ v.1` and no inactive→`{u,v}` mixing ⇒ `False`):**
Uses `hCmpFull`'s Path partial trace to get `eff_u[u,v] - eff_v[u,v] = 0`, together with
`sum_compressedEffect_eq_one` (`eff_u[u,v] + eff_v[u,v] = 0`) and `eff_r[u,v] = 0` for `r ∉ {u,v}`,
forcing `E_{v,u} ∈ InQuantumShadowKernel ω T` and contradicting `H u v ≠ 0`. -/
lemma iggi_a_branchB1_cross_false (ctx : QuantumContext B)
    (wordLetters : List (LocalLetter B))
    (hLettersMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G ∧ l.toMatrixᴴ ∈ ctx.G)
    (hCirc : localCircuit wordLetters = ctx.T)
    (H : BusMat B) (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (Ktilde : Matter) (f : BusLabel B → ℂ)
    (hCmpFull : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (u v : BusLabel B) (huv : u ≠ v) (hHuv : H u v ≠ 0) (hCross : u.1 ≠ v.1)
    (hNoInactToUV : ∀ l ∈ wordLetters, ∀ (x y : Path) (r a : BusLabel B),
      (r = u ∨ r = v) → a ≠ u → a ≠ v → l.toMatrix (x, r) (y, a) = 0) : False := by
  -- Every letter in `wordLetters` maps `{u, v}` into `{u, v}`:
  have hLetterUV : ∀ l ∈ wordLetters, ∀ (x y : Path) (r a : BusLabel B),
      r ≠ u → r ≠ v → (a = u ∨ a = v) → l.toMatrix (x, r) (y, a) = 0 := fun l hl =>
    unitary_blockDiag_uv l.toMatrix (ctx.hG_unit _ (hLettersMem l hl).1) u v huv (hNoInactToUV l hl)
  -- By induction on `wordLetters`, `ctx.T` also maps `{u, v}` into `{u, v}`:
  have hCircUV : ∀ w : List (LocalLetter B),
      (∀ l ∈ w, ∀ (x y : Path) (r a : BusLabel B),
        r ≠ u → r ≠ v → (a = u ∨ a = v) → l.toMatrix (x, r) (y, a) = 0) →
      ∀ (x y : Path) (r a : BusLabel B),
        r ≠ u → r ≠ v → (a = u ∨ a = v) → localCircuit w (x, r) (y, a) = 0 := by
    intro w; induction w with
    | nil =>
      intro _ x y r a hru hrv ha
      have hra : r ≠ a := by rcases ha with rfl | rfl <;> assumption
      simp [localCircuit, hra]
    | cons l tl ih =>
      intro hAll x y r a hru hrv ha
      have h1 : localCircuit (l :: tl) = localCircuit tl * l.toMatrix := rfl
      rw [h1, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = u ∨ k = v
      · rw [ih (fun l' hl' => hAll l' (List.mem_cons_of_mem _ hl')) x z r k hru hrv hk, zero_mul]
      · push_neg at hk
        rw [hAll l List.mem_cons_self z y k a hk.1 hk.2 ha, mul_zero]
  have hT_UV : ∀ (x y : Path) (r a : BusLabel B),
      r ≠ u → r ≠ v → (a = u ∨ a = v) → ctx.T (x, r) (y, a) = 0 :=
    hCirc ▸ hCircUV wordLetters hLetterUV
  -- Hence for every `r ∉ {u, v}`, `compressedEffect ctx.ω.matrix ctx.T r u v = 0`:
  have hEffOut : ∀ r : BusLabel B, r ≠ u → r ≠ v →
      compressedEffect ctx.ω.matrix ctx.T r u v = 0 := by
    intro r hru hrv
    simp only [compressedEffect]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    have h0 : (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, u) (p, v) = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single, Matrix.of_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hkr : r = k
      · subst hkr
        rw [hT_UV y p r v hru hrv (Or.inr rfl), mul_zero]
      · have hS0 : (∑ x : Path, ∑ l : BusLabel B,
            star (ctx.T (x, l) (q, u)) * ((if x = y then (1 : ℂ) else 0) * (if r = l ∧ r = k then 1 else 0))) = 0 :=
          Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun l _ => by simp [hkr]
        rw [hS0, zero_mul]
    rw [h0, mul_zero]
  -- Equation 1: `eff_u u v + eff_v u v = 0` (from `sum_compressedEffect_eq_one` at `(u, v)`):
  have hSum0 : ∑ r : BusLabel B, compressedEffect ctx.ω.matrix ctx.T r u v = 0 := by
    have h1 := congrFun (congrFun (sum_compressedEffect_eq_one ctx) u) v
    simpa [Matrix.sum_apply, Matrix.one_apply, huv] using h1
  have hAdd0 : compressedEffect ctx.ω.matrix ctx.T u u v + compressedEffect ctx.ω.matrix ctx.T v u v = 0 := by
    have hP : ∑ r ∈ ({u, v} : Finset (BusLabel B)), compressedEffect ctx.ω.matrix ctx.T r u v =
        compressedEffect ctx.ω.matrix ctx.T u u v + compressedEffect ctx.ω.matrix ctx.T v u v :=
      Finset.sum_pair huv
    rw [← hP, ← hSum0]
    refine Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B))) fun r _ hr => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact hEffOut r hr.1 hr.2
  -- Equation 2: Path partial trace of `hCmpFull` at `(u, v)` gives `∑ r, orderSign r * eff_r u v = 0`:
  have hOrdSum0 : ∑ r : BusLabel B,
      (if r.1 = 0 then (1 : ℂ) else -1) * compressedEffect ctx.ω.matrix ctx.T r u v = 0 := by
    have hPtrRHS : ∑ q : Path, (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) (q, u) (q, v) = 0 := by
      rw [hCmpFull]
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [Matrix.kroneckerMap_apply, huv]
    have hPtrLHS : ∑ q : Path, (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) (q, u) (q, v) =
        ∑ r : BusLabel B, (if r.1 = 0 then (1 : ℂ) else -1) * compressedEffect ctx.ω.matrix ctx.T r u v := by
      have hStep1 : ∀ q : Path,
          (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) (q, u) (q, v) =
          ∑ p : Path, ctx.ω.matrix p q * reachedOrderReflection ctx (q, u) (p, v) := fun q => by
        rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single v]
        · simp [Matrix.kroneckerMap_apply, mul_comm]
        · intro k _ hkv; simp [Matrix.kroneckerMap_apply, hkv]
        · intro hm; exact (hm (Finset.mem_univ v)).elim
      simp_rw [hStep1]
      have hDecomp : outputOrderSign (M := BusLabel B) Prod.fst =
          ∑ r : BusLabel B, (if r.1 = 0 then (1 : ℂ) else -1) •
            ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) := by
        ext ⟨x₁, l₁⟩ ⟨x₂, l₂⟩
        simp only [outputOrderSign, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul, Prod.mk.injEq]
        rw [Finset.sum_eq_single l₁]
        · by_cases hx : x₁ = x₂ <;> by_cases hl : l₁ = l₂ <;> simp [hx, hl]
        · intro r _ hr; simp [hr]
        · intro hm; exact (hm (Finset.mem_univ l₁)).elim
      have hReflDecomp : reachedOrderReflection ctx =
          ∑ r : BusLabel B, (if r.1 = 0 then (1 : ℂ) else -1) •
            (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) := by
        unfold reachedOrderReflection
        rw [hDecomp, Matrix.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
      simp_rw [hReflDecomp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      trans ∑ p : Path, ∑ q : Path, ∑ r : BusLabel B,
          ctx.ω.matrix p q * ((if r.1 = 0 then (1 : ℂ) else -1) *
            (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, u) (p, v))
      · rw [Finset.sum_comm]
      · trans ∑ r : BusLabel B, ∑ p : Path, ∑ q : Path,
            ctx.ω.matrix p q * ((if r.1 = 0 then (1 : ℂ) else -1) *
              (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, u) (p, v))
        · trans ∑ p : Path, ∑ r : BusLabel B, ∑ q : Path,
              ctx.ω.matrix p q * ((if r.1 = 0 then (1 : ℂ) else -1) *
                (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, u) (p, v))
          · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
          · rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl fun r _ => ?_
          simp only [compressedEffect, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    exact hPtrLHS.symm.trans hPtrRHS
  have hSigned0 : (if u.1 = 0 then (1 : ℂ) else -1) * compressedEffect ctx.ω.matrix ctx.T u u v +
      (if v.1 = 0 then (1 : ℂ) else -1) * compressedEffect ctx.ω.matrix ctx.T v u v = 0 := by
    have hP : ∑ r ∈ ({u, v} : Finset (BusLabel B)),
        (if r.1 = 0 then (1 : ℂ) else -1) * compressedEffect ctx.ω.matrix ctx.T r u v =
        (if u.1 = 0 then (1 : ℂ) else -1) * compressedEffect ctx.ω.matrix ctx.T u u v +
        (if v.1 = 0 then (1 : ℂ) else -1) * compressedEffect ctx.ω.matrix ctx.T v u v :=
      Finset.sum_pair huv
    rw [← hP, ← hOrdSum0]
    refine Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B))) fun r _ hr => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rw [hEffOut r hr.1 hr.2, mul_zero]
  have hSub0 : compressedEffect ctx.ω.matrix ctx.T u u v - compressedEffect ctx.ω.matrix ctx.T v u v = 0 := by
    have hQ : ∀ c : Qubit, c = 0 ∨ c = 1 := fun c => by fin_cases c <;> simp
    rcases hQ u.1 with hu0 | hu1 <;> rcases hQ v.1 with hv0 | hv1
    · exact (hCross (hu0.trans hv0.symm)).elim
    · rw [hu0, hv1] at hSigned0
      have h10 : (1 : Qubit) ≠ 0 := by decide
      simp only [↓reduceIte, h10, one_mul, neg_one_mul] at hSigned0
      linear_combination hSigned0
    · rw [hu1, hv0] at hSigned0
      have h10 : (1 : Qubit) ≠ 0 := by decide
      simp only [↓reduceIte, h10, one_mul, neg_one_mul] at hSigned0
      linear_combination -hSigned0
    · exact (hCross (hu1.trans hv1.symm)).elim
  have hEffU : compressedEffect ctx.ω.matrix ctx.T u u v = 0 := by
    have h2 : (2 : ℂ) * compressedEffect ctx.ω.matrix ctx.T u u v = 0 := by linear_combination hAdd0 + hSub0
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hEffV : compressedEffect ctx.ω.matrix ctx.T v u v = 0 := by
    linear_combination hAdd0 - hEffU
  have hEffAll : ∀ r : BusLabel B, compressedEffect ctx.ω.matrix ctx.T r u v = 0 := by
    intro r
    by_cases hru : r = u
    · subst hru; exact hEffU
    · by_cases hrv : r = v
      · subst hrv; exact hEffV
      · exact hEffOut r hru hrv
  -- Therefore `Matrix.single v u 1 ∈ InQuantumShadowKernel ω T`, contradicting `H u v ≠ 0`!
  have hEvuK : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single v u (1 : ℂ)) := by
    refine ⟨fun r => ?_, fun c => ?_⟩
    · rw [trace_mul_single]; exact hEffAll r
    · rw [trace_orderProj_mul]
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [Matrix.single_apply]
      have h1 : ¬ (v = (c, s) ∧ u = (c, s)) := fun ⟨ha, hb⟩ => huv (hb.trans ha.symm)
      simp [h1]
  have hHuv0 : (H * Matrix.single v u (1 : ℂ)).trace = 0 := ((hKern _).mp hEvuK).2
  rw [trace_mul_single] at hHuv0
  exact hHuv hHuv0

/-- **Branch B Complete (`IsSingleEdge H ⇒ IsPPT` on `IGGI_A_C1_OPRANK4_V2`, cross-order `H` admitted):**
Transfers `#246`'s `hNoCross`-free Subbranch B2 basis lock (`O = singleEdgeBasisO u v w₀` → universal PPT)
and discharges Subbranch B1 via `#246`'s `branchB1_false` (when `u.1 = v.1`) or Barrier 3
`iggi_a_branchB1_cross_false` (when `u.1 ≠ v.1`). -/
theorem iggi_a_branchB_ppt (ctx : QuantumContext B)
    (hR4A : HasRawSliceRank4A ctx.ω.matrix) (hR4B : HasRawSliceRank4B ctx.ω.matrix)
    (wordLetters : List (LocalLetter B))
    (hLettersMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G ∧ l.toMatrixᴴ ∈ ctx.G)
    (hCirc : localCircuit wordLetters = ctx.T)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (Ktilde : Matter) (f : BusLabel B → ℂ)
    (hCmpFull : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hSE_ex : IsSingleEdge H) (ρ : Density (BusLabel B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  have hFullA := hasFullAliceSliceSpan_of_rawSliceRank4A hR4A
  have hFullB := hasFullBobSliceSpan_of_rawSliceRank4B hR4B
  obtain ⟨u, v, huv, hSE⟩ := hSE_ex
  have hHuv : H u v ≠ 0 := by
    by_contra h0
    have hHvu : H v u = 0 := by
      have hS : H v u = star (H u v) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq v) u).symm
      rw [hS, h0, star_zero]
    apply hne; ext i j
    by_contra hne0
    rcases hSE i j hne0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne0 h0
    · exact hne0 hHvu
  -- Helper: given a `.siteA` anchor `g₀` mapping inactive `a₀ ∉ {u, v}` into `{u, v}`, prove PPT directly!
  have hAnchorA : ∀ (ctx' : QuantumContext B),
      HasFullAliceSliceSpan ctx'.ω.matrix → HasFullBobSliceSpan ctx'.ω.matrix →
      ∀ (wl : List (LocalLetter B)),
        (∀ l ∈ wl, l.toMatrix ∈ ctx'.G ∧ l.toMatrixᴴ ∈ ctx'.G) →
        localCircuit wl = ctx'.T →
        (∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔ (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        ∀ (g₀ : SiteGate B) (a₀ r₀ : BusLabel B) (p₀ q₀ : Qubit),
          localLiftA g₀ ∈ ctx'.G → (localLiftA g₀)ᴴ ∈ ctx'.G →
          (r₀ = u ∨ r₀ = v) → a₀ ≠ u → a₀ ≠ v → g₀ (p₀, r₀) (q₀, a₀) ≠ 0 →
          (Classification.partialTranspose (terminalMatter ctx' ρ.matrix)).PosSemidef := by
    intro ctx' hFA hFB wl hMem hC hK g₀ a₀ r₀ p₀ q₀ hg₀ hg₀H hr₀ ha₀u ha₀v hne0
    have hInact_a0 : ∀ b : BusLabel B, H a₀ b = 0 := fun b => by
      by_contra h0; rcases hSE a₀ b h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ha₀u rfl
      · exact ha₀v rfl
    obtain ⟨w₀, W₀, hw₀U, hW₀L, hg₀_col, hClique⟩ :=
      HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close.ctx_fullSliceA_inactive_product_and_clique
        ctx' hFA H hH hK g₀ hg₀ hg₀H a₀ hInact_a0
    have hw₀_r0 : w₀ r₀ ≠ 0 := by
      intro h0; apply hne0; rw [hg₀_col, h0, zero_mul]
    have hw₀_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → w₀ k = 0 := fun k hku hkv => by
      have hkr0 : k ≠ r₀ := by rcases hr₀ with rfl | rfl <;> assumption
      have hHkr0 : H k r₀ = 0 := by
        by_contra h0; rcases hSE k r₀ h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hku rfl
        · exact hkv rfl
      rcases hClique k r₀ hkr0 hHkr0 with h1 | h2
      · exact h1
      · exact (hw₀_r0 h2).elim
    let O := singleEdgeBasisO u v w₀
    have ⟨hOL, hOR⟩ := singleEdgeBasisO_unitary u v huv w₀ hw₀U hw₀_supp
    obtain ⟨σ₀, U₀_fn, hU₀U, hg₀_mono⟩ :=
      siteA_isBusMonomialInBasis_O ctx' hFA H hH hK u v a₀ huv ha₀u ha₀v hSE g₀ hg₀ hg₀H
        w₀ W₀ hw₀U hw₀_supp hW₀L hg₀_col g₀ hg₀ hg₀H
    have hσ0_a0 : σ₀ a₀ = u := by
      have hW0_ne : ∃ p q : Qubit, W₀ p q ≠ 0 := by
        by_contra h0; push_neg at h0
        have hZ : W₀ = 0 := by ext p q; exact h0 p q
        rw [hZ, Matrix.mul_zero] at hW₀L; exact zero_ne_one (congrFun (congrFun hW₀L 0) 0)
      obtain ⟨p, q, hWpq⟩ := hW0_ne
      have hVal : (((1 : QMat) ⊗ₖ Oᴴ) * g₀ * ((1 : QMat) ⊗ₖ O)) (p, u) (q, a₀) = W₀ p q := by
        have h1 : (((1 : QMat) ⊗ₖ Oᴴ) * g₀ * ((1 : QMat) ⊗ₖ O)) (p, u) (q, a₀) =
            (((1 : QMat) ⊗ₖ Oᴴ) * g₀) (p, u) (q, a₀) := by
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          rw [Finset.sum_eq_single q]
          · rw [Finset.sum_eq_single a₀]
            · simp [O, singleEdgeBasisO, ha₀u, ha₀v]
            · intro k _ hk; simp [O, singleEdgeBasisO, ha₀u, ha₀v, hk]
            · intro hm; exact (hm (Finset.mem_univ a₀)).elim
          · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ q)).elim
        rw [h1]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_eq_single p]
        · simp only [↓reduceIte, one_mul, hg₀_col, O, singleEdgeBasisO]
          trans (∑ s : BusLabel B, star (w₀ s) * w₀ s) * W₀ p q
          · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
          · have h1' : ∑ s : BusLabel B, star (w₀ s) * w₀ s = 1 := by simpa [dotProduct, Pi.star_apply] using hw₀U
            rw [h1', one_mul]
        · intro x _ hx; refine Finset.sum_eq_zero fun s _ => by simp [Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ p)).elim
      have h2 := hg₀_mono p q u a₀
      rw [hVal] at h2
      by_contra hne_u
      have hne_u' : u ≠ σ₀ a₀ := fun h => hne_u h.symm
      simp [hne_u'] at h2; exact hWpq h2
    let c₁ : BusLabel B := σ₀.symm v
    have hc₁a₀ : c₁ ≠ a₀ := by
      rintro h; apply huv
      calc u = σ₀ a₀ := hσ0_a0.symm
        _ = σ₀ c₁ := by rw [h]
        _ = v := σ₀.apply_symm_apply v
    let W₁ : QMat := U₀_fn c₁
    have hW₁L : W₁ᴴ * W₁ = 1 := (hU₀U c₁).1
    have hg₀_c1 : ∀ (p q : Qubit) (r : BusLabel B),
        (g₀ * ((1 : QMat) ⊗ₖ O)) (p, r) (q, c₁) = O r v * W₁ p q := fun p q r => by
      have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
      let G₀_O : SiteGate B := ((1 : QMat) ⊗ₖ Oᴴ) * g₀ * ((1 : QMat) ⊗ₖ O)
      have hAssoc : g₀ * ((1 : QMat) ⊗ₖ O) = ((1 : QMat) ⊗ₖ O) * G₀_O := by
        calc _ = (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * (g₀ * ((1 : QMat) ⊗ₖ O)) := by rw [hOR', Matrix.one_mul]
          _ = _ := by simp [G₀_O, Matrix.mul_assoc]
      rw [hAssoc]
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single v]
        · dsimp only [G₀_O, O]; rw [hg₀_mono p q v c₁]; simp [c₁, W₁]
        · intro s _ hs; dsimp only [G₀_O, O]; rw [hg₀_mono p q s c₁]; simp [c₁, hs]
        · intro hm; exact (hm (Finset.mem_univ v)).elim
      · intro x _ hx; refine Finset.sum_eq_zero fun s _ => by simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ p)).elim
    have hAllMono : ∀ l ∈ wl, IsBusMonomialInBasis O l.toMatrix := by
      intro l hl
      cases l with
      | siteA g =>
        obtain ⟨σ, U_fn, _, hEq⟩ := siteA_isBusMonomialInBasis_O ctx' hFA H hH hK u v a₀ huv ha₀u ha₀v hSE
          g₀ hg₀ hg₀H w₀ W₀ hw₀U hw₀_supp hW₀L hg₀_col g (hMem _ hl).1 (hMem _ hl).2
        refine ⟨σ, U_fn, fun _ => 1, fun a₁ b₁ a₂ b₂ r j => ?_⟩
        have hMat : (((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * localLiftA g * ((1 : CMatrix Path Path) ⊗ₖ O))
            ((a₁, b₁), r) ((a₂, b₂), j) =
            (if b₁ = b₂ then 1 else 0) * (((1 : QMat) ⊗ₖ Oᴴ) * g * ((1 : QMat) ⊗ₖ O)) (a₁, r) (a₂, j) := by
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
            HeadlineShadowGQFTExclusion.localLiftA_apply, Prod.mk.injEq,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          have hS1 : ∀ (y₁ y₂ : Qubit) (l : BusLabel B),
              (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ k : BusLabel B,
                ((if a₁ = x₁ ∧ b₁ = x₂ then (1 : ℂ) else 0) * star (O k r)) *
                  ((if x₂ = y₂ then (1 : ℂ) else 0) * g (x₁, k) (y₁, l))) =
              if b₁ = y₂ then ∑ k : BusLabel B, star (O k r) * g (a₁, k) (y₁, l) else 0 := by
            intro y₁ y₂ l
            rw [Finset.sum_eq_single a₁]
            · rw [Finset.sum_eq_single b₁]
              · by_cases hb : b₁ = y₂ <;> simp [hb]
              · intro x₂ _ hx2; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx2]
              · intro hm; exact (hm (Finset.mem_univ b₁)).elim
            · intro x₁ _ hx1; refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx1]
            · intro hm; exact (hm (Finset.mem_univ a₁)).elim
          simp_rw [hS1]
          rw [Finset.sum_eq_single a₂]
          · rw [Finset.sum_eq_single b₂]
            · by_cases hb : b₁ = b₂
              · subst hb
                simp only [↓reduceIte, one_mul, and_self, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
                symm
                rw [Finset.sum_eq_single a₂]
                · refine Finset.sum_congr rfl fun l _ => ?_
                  simp only [↓reduceIte, one_mul]; congr 1
                  rw [Finset.sum_eq_single a₁]
                  · simp
                  · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
                  · intro hm; exact (hm (Finset.mem_univ a₁)).elim
                · intro y _ hy; refine Finset.sum_eq_zero fun l _ => by simp [hy]
                · intro hm; exact (hm (Finset.mem_univ a₂)).elim
              · simp [hb]
            · intro y₂ _ hy2; refine Finset.sum_eq_zero fun l _ => by simp [hy2]
            · intro hm; exact (hm (Finset.mem_univ b₂)).elim
          · intro y₁ _ hy1; refine Finset.sum_eq_zero fun y₂ _ => Finset.sum_eq_zero fun l _ => by simp [hy1]
          · intro hm; exact (hm (Finset.mem_univ a₂)).elim
        dsimp only [LocalLetter.toMatrix]
        rw [hMat, hEq]
        by_cases hr : r = σ j <;> simp [hr, Matrix.one_apply, mul_comm]
      | siteB h =>
        exact siteB_isBusMonomialInBasis_O ctx' hFA hFB H hH hd hne hK u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
          g₀ hg₀ hg₀H w₀ W₀ W₁ hw₀U hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 h (hMem _ hl).1 (hMem _ hl).2
    have hTMono : IsBusMonomialInBasis O ctx'.T := hC ▸ isBusMonomialInBasis_localCircuit O hOL hOR wl hAllMono
    exact ppt_of_isBusMonomialInBasis ctx' O hOL hOR hTMono ρ
  by_cases hExInact : ∃ l ∈ wordLetters, ∃ (x y : Path) (r a : BusLabel B),
      (r = u ∨ r = v) ∧ a ≠ u ∧ a ≠ v ∧ l.toMatrix (x, r) (y, a) ≠ 0
  · obtain ⟨l₀, hl₀, ⟨a₁, b₁⟩, ⟨a₂, b₂⟩, r₀, a₀, hr₀, ha₀u, ha₀v, hne0⟩ := hExInact
    cases l₀ with
    | siteA g₀ =>
      have hg₀_ne : g₀ (a₁, r₀) (a₂, a₀) ≠ 0 := by
        intro h0; apply hne0; simp [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_apply, h0]
      exact hAnchorA ctx hFullA hFullB wordLetters hLettersMem hCirc hKern
        g₀ a₀ r₀ a₁ a₂ (hLettersMem _ hl₀).1 (hLettersMem _ hl₀).2 hr₀ ha₀u ha₀v hg₀_ne
    | siteB h₀ =>
      have hh₀_ne : h₀ (b₁, r₀) (b₂, a₀) ≠ 0 := by
        intro h0; apply hne0; simp [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_apply, h0]
      let swapLetter : LocalLetter B → LocalLetter B
        | .siteA g => .siteB g
        | .siteB h => .siteA h
      have hSwapLetterMat : ∀ l : LocalLetter B, (swapLetter l).toMatrix = swapWholeMatrix l.toMatrix := fun l => by
        cases l with
        | siteA g =>
          ext ⟨⟨p₁, q₁⟩, m₁⟩ ⟨⟨p₂, q₂⟩, m₂⟩
          simp [swapLetter, LocalLetter.toMatrix, swapWholeMatrix, swapWholeEquiv,
            HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply]
        | siteB h =>
          ext ⟨⟨p₁, q₁⟩, m₁⟩ ⟨⟨p₂, q₂⟩, m₂⟩
          simp [swapLetter, LocalLetter.toMatrix, swapWholeMatrix, swapWholeEquiv,
            HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply]
      let wlSw : List (LocalLetter B) := wordLetters.map swapLetter
      have hCircSw : localCircuit wlSw = ctx.swap.T := by
        have hInd : ∀ w : List (LocalLetter B), localCircuit (w.map swapLetter) = swapWholeMatrix (localCircuit w) := by
          intro w; induction w with
          | nil =>
            ext ⟨⟨p₁, q₁⟩, m₁⟩ ⟨⟨p₂, q₂⟩, m₂⟩
            simp [localCircuit, swapWholeMatrix, swapWholeEquiv, Matrix.one_apply, Prod.mk.injEq, and_comm]
          | cons l tl ih =>
            have h1 : localCircuit ((l :: tl).map swapLetter) = localCircuit (tl.map swapLetter) * (swapLetter l).toMatrix := rfl
            have h2 : localCircuit (l :: tl) = localCircuit tl * l.toMatrix := rfl
            rw [h1, ih, hSwapLetterMat, ← swapWholeMatrix_mul, ← h2]
        rw [hInd wordLetters, hCirc]; rfl
      have hMemSw : ∀ l ∈ wlSw, l.toMatrix ∈ ctx.swap.G ∧ l.toMatrixᴴ ∈ ctx.swap.G := by
        intro l hl
        obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
        have hInv : swapWholeMatrix (swapWholeMatrix l'.toMatrix) = l'.toMatrix := by
          ext ⟨⟨p₁, q₁⟩, m₁⟩ ⟨⟨p₂, q₂⟩, m₂⟩; rfl
        constructor
        · change swapWholeMatrix (swapLetter l').toMatrix ∈ ctx.G
          rw [hSwapLetterMat, hInv]; exact (hLettersMem l' hl').1
        · change swapWholeMatrix ((swapLetter l').toMatrixᴴ) ∈ ctx.G
          have hInv' : swapWholeMatrix (swapWholeMatrix l'.toMatrixᴴ) = l'.toMatrixᴴ := by
            ext ⟨⟨p₁, q₁⟩, m₁⟩ ⟨⟨p₂, q₂⟩, m₂⟩; rfl
          rw [hSwapLetterMat, ← swapWholeMatrix_conjTranspose, hInv']; exact (hLettersMem l' hl').2
      have hFullSwA : HasFullAliceSliceSpan ctx.swap.ω.matrix := ctx_swap_fullAliceSpan ctx hFullB
      have hFullSwB : HasFullBobSliceSpan ctx.swap.ω.matrix := by
        intro M; obtain ⟨c, hc⟩ := hFullA M; refine ⟨c, ?_⟩; rw [hc]
        ext a₁ a₂; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun p _ => rfl
      have hKernSw := ctx_swap_kern ctx H hKern
      have hh₀Sw : localLiftA h₀ ∈ ctx.swap.G := ctx_swap_liftA_mem ctx h₀ (hLettersMem _ hl₀).1
      have hh₀HSw : (localLiftA h₀)ᴴ ∈ ctx.swap.G := by
        rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
        have h1 : localLiftB h₀ᴴ ∈ ctx.G := by
          simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose] using (hLettersMem _ hl₀).2
        exact ctx_swap_liftA_mem ctx h₀ᴴ h1
      exact ppt_of_swap_ppt ctx ρ (hAnchorA ctx.swap hFullSwA hFullSwB wlSw hMemSw hCircSw hKernSw
        h₀ a₀ r₀ b₁ b₂ hh₀Sw hh₀HSw hr₀ ha₀u ha₀v hh₀_ne)
  · push_neg at hExInact
    by_cases hSameOrd : u.1 = v.1
    · have hNoCross : ∀ i j : BusLabel B, i.1 ≠ j.1 → H i j = 0 := by
        intro i j hij
        by_contra h0
        rcases hSE i j h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hij hSameOrd
        · exact hij hSameOrd.symm
      exact (branchB1_false ctx hFullA hFullB wordLetters hLettersMem hCirc H hH hd hne hKern hNoCross
        u v huv hHuv hSE hExInact).elim
    · exact (iggi_a_branchB1_cross_false ctx wordLetters hLettersMem hCirc H hKern Ktilde f hCmpFull
        u v huv hHuv hSameOrd hExInact).elim

end CrossOrderBarriers

end IGGIAOpRank4Close

/-! ## Top-Level Exports (`iggi_a_cell1_oprank4_close` & `iggi_a_v2_1cell_remaining`) -/

/-- **WHOLE-CELL CLOSURE OF `IGGI_A_C1_OPRANK4_V2` (`IGGI_A_OPRANK_2CELL_V2`, ZERO UNPAID CALLBACKS):**
Discharges 100% of the exact `hC1` callback of frozen `SixBirdsQGGR.Verdict.iggi_a_oprank_2cell_partition`
(`HasRawSliceRank4A ctx_full.ω.matrix ∧ HasRawSliceRank4B ctx_full.ω.matrix`, arbitrary cross-order `H`)
by combining:
- **Branch A (`¬ IsSingleEdge H`):** `IGGIAOpRank4Close.iggi_a_branchA_false` (`False`), and
- **Branch B (`IsSingleEdge H`):** `IGGIAOpRank4Close.iggi_a_branchB_ppt` + `not_gie_of_ppt m`. -/
theorem iggi_a_cell1_oprank4_close
    (m : ConcreteSemantics.Model)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (ctx : QuantumContext (Fin rest))
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0) :
    ∀ (ctx_full : QuantumContext (Fin rest))
      (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
      (Ktilde : CMatrix Path Path) (f : Qubit × Fin rest → ℂ),
      ctx_full.ω = ctx.ω →
      ctx_full.T = ctx.T →
      (∀ l ∈ wordLetters, l.toMatrix ∈ ctx_full.G ∧ l.toMatrixᴴ ∈ ctx_full.G) →
      (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx_full.G ∧ l.toMatrixᴴ ∈ ctx_full.G) →
      localCircuit wordLetters = ctx_full.T →
      localCircuit temporalLetters = sharedTemporalOp ctx_full.LA ctx_full.LB →
      (∀ X, InQuantumShadowKernel ctx_full.ω.matrix ctx_full.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b : Fin rest, f (0, b) = -f (1, b)) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx_full.ω.matrix →
      reachedOrderReflection ctx_full *
          (ctx_full.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (Ktilde * ctx_full.ω.matrix) ⊗ₖ Matrix.diagonal f →
      terminalMatter ctx_full (m.point.mediator.reindex e).matrix =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
      ¬ ((∀ l ∈ wordLetters, ∃ U : CMatrix (Qubit × Qubit × Fin rest) (Qubit × Qubit × Fin rest), l = .siteA U) ∨
         (∀ l ∈ wordLetters, ∃ V : CMatrix (Qubit × Qubit × Fin rest) (Qubit × Qubit × Fin rest), l = .siteB V)) →
      IGGIACell_OpRank4_V2 ctx_full →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  intro ctx_full wordLetters _temporalLetters Ktilde f
    _hωEq _hTEq hWordMem _hTempMem hWordCirc _hTempCirc hkFull _hf _hOpp _hKth _hKtsq _hKtcomm
    hCmpFull hOutFull _hOne hR4
  by_cases hSE : IsSingleEdge H
  · apply not_gie_of_ppt m
    rw [← hOutFull]
    exact IGGIAOpRank4Close.iggi_a_branchB_ppt ctx_full hR4.1 hR4.2 wordLetters hWordMem hWordCirc
      H hH hd hn hkFull Ktilde f hCmpFull hSE (m.point.mediator.reindex e)
  · exact (IGGIAOpRank4Close.iggi_a_branchA_false ctx_full hR4.1 hR4.2 wordLetters hWordMem hWordCirc
      H hH hd hn hkFull hSE).elim

/-- **1-CELL REMAINING PARTITION RETURN (`2 -> 1` OPEN CELLS ON `IGGI_A_OPRANK_2CELL_V2`):**
Wires `iggi_a_cell1_oprank4_close` directly into frozen `SixBirdsQGGR.Verdict.iggi_a_oprank_2cell_partition`,
leaving ONLY `IGGI_A_C2_OPRANK_LE3_V2` (`hC2`) unpaid! -/
theorem iggi_a_v2_1cell_remaining
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hC2 : ∀ (ctx_full : QuantumContext (Fin rest))
      (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
      (Ktilde : CMatrix Path Path) (f : Qubit × Fin rest → ℂ),
      ctx_full.ω = ctx.ω →
      ctx_full.T = ctx.T →
      (∀ l ∈ wordLetters, l.toMatrix ∈ ctx_full.G ∧ l.toMatrixᴴ ∈ ctx_full.G) →
      (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx_full.G ∧ l.toMatrixᴴ ∈ ctx_full.G) →
      localCircuit wordLetters = ctx_full.T →
      localCircuit temporalLetters = sharedTemporalOp ctx_full.LA ctx_full.LB →
      (∀ X, InQuantumShadowKernel ctx_full.ω.matrix ctx_full.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b : Fin rest, f (0, b) = -f (1, b)) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx_full.ω.matrix →
      reachedOrderReflection ctx_full *
          (ctx_full.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (Ktilde * ctx_full.ω.matrix) ⊗ₖ Matrix.diagonal f →
      terminalMatter ctx_full (m.point.mediator.reindex e).matrix =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
      ¬ ((∀ l ∈ wordLetters, ∃ U : CMatrix (Qubit × Qubit × Fin rest) (Qubit × Qubit × Fin rest), l = .siteA U) ∨
         (∀ l ∈ wordLetters, ∃ V : CMatrix (Qubit × Qubit × Fin rest) (Qubit × Qubit × Fin rest), l = .siteB V)) →
      IGGIACell_OpRankLe3_V2 ctx_full →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  iggi_a_oprank_2cell_partition kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut
    (iggi_a_cell1_oprank4_close m e ctx H hH hd hn)
    hC2

end SixBirdsQGGR.Verdict
