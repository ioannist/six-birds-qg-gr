import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1Case4NonBalancedClose

/-!
# Cell-1 (`B1_CASE4_C1_NONBALANCED_V2`) Structural Rigidity Laws &
  Alternating-Length `≤ 3` + Same-Site Reduction (`Step 2`)

**Wave:** `WAVE-20261204D-B1-CASE4-CELL1-NONBALANCED-WHOLE-CELL-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.B1_CASE4` (`w = 10.0`, original target obligation `V2.V.ROWS`)
**Route:** `ROUTE-B1-CASE4-COMPONENT-PT-SCHUR`
**Frozen Partition:** `B1_CASE4_BALANCED_2CELL_V2` (`SixBirdsQGGR.Verdict.b1_case4_balanced_2cell_partition`)
**Target Cell:** `B1_CASE4_C1_NONBALANCED_V2` (`Case4Cell_NonBalanced_V2 ctx'`)

Strictly additive child Lean 4 module importing ONLY verified
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1Case4NonBalancedClose` with ZERO edits to any
frozen or previously verified file, ZERO `sorry`, `-DwarningAsError=true`, and strictly standard
Lean 4 axioms `[propext, Classical.choice, Quot.sound]`:

1. **Part 1 — Universal `r = 3` Slice-Independence Monomial Rigidity:**
   - `b1_case4_r3_mono_of_eqB`: `finrank ℂ (sliceSubspaceA ω) = 3` + `EquatorB ω` ⇒
     every unitary `V` preserving `EquatorB ((1 ⊗ₖ V) ω (1 ⊗ₖ V)ᴴ)` is computational-basis
     monomial (`IsZMonomial2x2 V`).
   - `b1_case4_r3_mono_of_eqA`: exact Alice dual (`EquatorA ((U ⊗ₖ 1) ω (U ⊗ₖ 1)ᴴ) ⇒ IsZMonomial2x2 U`).
2. **Part 2 — Site-Subgroup Monomial & Proportionality Rigidity (`G_A` & `G_B`):**
   - `b1_case4_splitA_monoA_prop`: if `g0 ∈ G_A` splits `(u, v) ↦ (k0, k1)` and `g ∈ G_A` acts as
     `MonoA` on `k0` (unitary `U0`) and `k1` (unitary `U1`), then `IsZMonomial2x2 U0`,
     `IsZMonomial2x2 U1`, and `∃ c : ℂ, star c * c = 1 ∧ U1 = c • U0`!
   - `b1_case4_splitB_monoB_prop`: exact Bob dual via `ctx.swap`.
3. **Part 3 — Two-Sided Color-Locking Law (`gB * gA` & `gA * gB`):**
   - `b1_case4_color_lock_BA`: if `gA ∈ G_A` splits `(u, v) ↦ (k0, k1)` and `gB ∈ G_B` splits `k0`
     (color `c0`) and `k1` (color `c1`), then `c0 = c1`!
   - `b1_case4_color_lock_AB`: exact dual via `ctx.swap`.
4. **Part 4 — Non-Balanced 4-Cycle Commutation Law (`ω(00, 01) ≠ 0`):**
   - `b1_case4_nonbal_4cycle_lock`: under `ω(0, 0; 0, 1) ≠ 0`, `hAnn(localLiftB gB2 * localLiftA gA * localLiftB gB)`
     kills partial recombination when `gA` splits `(p0, p1) ↦ (k0, k1)` and `gB2` pairs `k0` with a
     `q0`-image absent from `u1`'s `gA * gB` support!
5. **Part 5 — `UniformRayB` Bridge, Unconditional Alternating-Length `≤ 3` Closure (`G_A * G_B * G_A`
   & `G_B * G_A * G_B`), and Exact Single-Step Reduction of `B1_CASE4_C1_NONBALANCED_V2`:**
   - `b1_case4_uniformRayB_fullEq`: `UniformRayB W col ⇒ FullRotatedEquatorB (W (ω ⊗ |col⟩⟨col|) Wᴴ)`
     via explicit unitary Hadamard `UB = (1 / √2) • !![1, 1; 1, -1]`.
   - `b1_case4_c1_alt3_ABA_close`: under `ω(0, 0; 0, 1) ≠ 0`, EVERY alternating-length `≤ 3` literal
     circuit `localLiftA g2 * localLiftB h * localLiftA g1` (`g1, g2 ∈ G_A, h ∈ G_B`) has
     `FullRotatedEquatorB` and strictly PSD partial transpose (absorbing `CNOT` on `om_nb3_X`,
     `CE2` 16-bus `gA16 * gB16 * gA16` on `om_oneB`, and all `MonoB`-commuting `V0 L_0 V0ᴴ = V1 L_0 V1ᴴ`
     rotations via explicit closed-form `UB`!).
   - `b1_case4_c1_alt3_BAB_close`: exact `ctx.swap` dual for `localLiftB h2 * localLiftA g * localLiftB h1`
     under `ω(0, 0; 1, 0) ≠ 0` (absorbing `CE1` `gB8 * gAU * gB8`!).
   - `b1_case4_c1_of_bob_step`: reduces 100% of `B1_CASE4_C1_NONBALANCED_V2` (`hC1` of
     `b1_case4_balanced_2cell_partition`) to the single same-site Bob step on `FullRotatedEquatorB`
     under `ω(0, 0; 0, 1) ≠ 0`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical
open Matrix

namespace SixBirdsQGGR.Verdict

open SixBirdsQGGR.Verdict.HeadlineShadowGDecision SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1
open SixBirdsQGGR.Verdict.ConcreteSemantics SixBirdsQGGR.Mediation SixBirdsQGGR.Process
open SixBirdsQGGR.Verdict.ChunkEquatorClose
open SixBirdsQGGR.Verdict.ChunkEquatorClose.PTSymmetry
open SixBirdsQGGR.Verdict.ChunkEquatorClose.RotatedEquator
open SixBirdsQGGR.Mediation.FixedMediatorWords hiding Qubit

open private Bus Circuit SiteGate from chunk_equator_stepA_case4

/-! ## Shared Private Helpers -/

section Step2Helpers

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma qubit_cases_s2 (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma phase_ne_zero_s2 {z : ℂ} (hz : star z * z = 1) : z ≠ 0 := by
  intro h0; rw [h0, mul_zero] at hz; exact zero_ne_one hz

omit [Nonempty B] in
private lemma partialTraceRight_offdiag_s2 (W : Circuit B) (S : CMatrix Path Path) (m1 m2 : Bus B) :
    partialTraceRight (W * (S ⊗ₖ matUnit m1 m2) * Wᴴ) =
      ∑ r : Bus B, case4Block W r m1 * S * (case4Block W r m2)ᴴ := by
  ext p q
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, matUnit, case4Block]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single m2]
  · congr 1
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single m1]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ m1)).elim
  · intro x _ hx
    have hZ : (∑ y : Whole (Bus B),
        W (p, r) y * (S y.1 b * if y.2 = m1 ∧ x = m2 then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun y _ => by simp [hx]
    rw [hZ, zero_mul]
  · intro h; exact (h (Finset.mem_univ m2)).elim

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma finrank_ker_swap_le (ω : CMatrix Path Path)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω)) ≤ 1) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (swapPathMatrix ω))) ≤ 1 := by
  let eSwap : (Path → ℂ) ≃ₗ[ℂ] (Path → ℂ) :=
    { toFun := fun x p => x p.swap
      invFun := fun x p => x p.swap
      left_inv := fun _ => funext fun ⟨_, _⟩ => rfl
      right_inv := fun _ => funext fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hMapKer : ∀ x ∈ LinearMap.ker (Matrix.toLin' (swapPathMatrix ω)),
      eSwap x ∈ LinearMap.ker (Matrix.toLin' ω) := by
    intro x hx
    change ω.mulVec (eSwap x) = 0
    ext ⟨a, b⟩
    have h0 := congrFun hx (b, a)
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h0 ⊢
    rw [Finset.sum_comm]
    simpa [eSwap, swapPathMatrix] using h0
  let fKer : LinearMap.ker (Matrix.toLin' (swapPathMatrix ω)) →ₗ[ℂ]
      LinearMap.ker (Matrix.toLin' ω) :=
    { toFun := fun x => ⟨eSwap x.1, hMapKer x.1 x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hInj : Function.Injective fKer := by
    intro x y hxy
    apply Subtype.ext
    exact eSwap.injective (congrArg Subtype.val hxy)
  exact (LinearMap.finrank_le_finrank_of_injective hInj).trans hKer

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma sliceSubspaceA_swap_finrank (ω : CMatrix Path Path) :
    Module.finrank ℂ (sliceSubspaceA (swapPathMatrix ω)) =
      Module.finrank ℂ (sliceSubspaceA ω) := by
  -- Use standard row-rank = column-rank for the 4×4 reshuffling matrix `R_ω`!
  -- `sliceALinear ω` as a linear map `(Qubit × Qubit → ℂ) →ₗ (Qubit × Qubit → ℂ)`:
  -- `(sliceA ω O) a1 a2 = ∑ b1 b2, ω (a1, b1) (a2, b2) * O b2 b1`.
  -- Reshuffled matrix `M : CMatrix (Qubit × Qubit) (Qubit × Qubit)` with
  -- `M (a1, a2) (b2, b1) = ω (a1, b1) (a2, b2)`.
  -- For `swapPathMatrix ω`, `(swapPathMatrix ω) (b1, a1) (b2, a2) = ω (a1, b1) (a2, b2)`,
  -- so its reshuffled matrix is `Mᵀ` (up to swapping `(b1, b2) ↔ (b2, b1)`)!
  let eMat : CMatrix Qubit Qubit ≃ₗ[ℂ] (Path → ℂ) :=
    { toFun := fun A p => A p.1 p.2
      invFun := fun v i j => v (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eFlip : (Path → ℂ) ≃ₗ[ℂ] (Path → ℂ) :=
    { toFun := fun v p => v p.swap
      invFun := fun v p => v p.swap
      left_inv := fun _ => funext fun ⟨_, _⟩ => rfl
      right_inv := fun _ => funext fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let M : CMatrix Path Path := fun p q => ω (p.1, q.1) (p.2, q.2)
  have hL : eMat.toLinearMap.comp ((sliceALinear ω).comp (eMat.symm.toLinearMap.comp eFlip.toLinearMap)) =
      Matrix.mulVecLin M := by
    ext v ⟨a1, a2⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eMat, eFlip, sliceALinear,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rfl
  have hLsw : eMat.toLinearMap.comp ((sliceALinear (swapPathMatrix ω)).comp
      (eMat.symm.toLinearMap.comp eFlip.toLinearMap)) = Matrix.mulVecLin Mᵀ := by
    ext v ⟨b1, b2⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eMat, eFlip, sliceALinear,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, swapPathMatrix,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rfl
  have hRank1 : Module.finrank ℂ (sliceSubspaceA ω) = M.rank := by
    have hEqRange : LinearMap.range (Matrix.mulVecLin M) =
        Submodule.map eMat.toLinearMap (sliceSubspaceA ω) := by
      rw [← hL, LinearMap.range_comp, LinearMap.range_comp]
      have hSurj : LinearMap.range (eMat.symm.toLinearMap.comp eFlip.toLinearMap) = ⊤ := by
        rw [LinearMap.range_eq_top]
        exact eMat.symm.surjective.comp eFlip.surjective
      rw [hSurj, Submodule.map_top]
      rfl
    rw [Matrix.rank, hEqRange, LinearEquiv.finrank_map_eq]
  have hRank2 : Module.finrank ℂ (sliceSubspaceA (swapPathMatrix ω)) = Mᵀ.rank := by
    have hEqRange : LinearMap.range (Matrix.mulVecLin Mᵀ) =
        Submodule.map eMat.toLinearMap (sliceSubspaceA (swapPathMatrix ω)) := by
      rw [← hLsw, LinearMap.range_comp, LinearMap.range_comp]
      have hSurj : LinearMap.range (eMat.symm.toLinearMap.comp eFlip.toLinearMap) = ⊤ := by
        rw [LinearMap.range_eq_top]
        exact eMat.symm.surjective.comp eFlip.surjective
      rw [hSurj, Submodule.map_top]
      rfl
    rw [Matrix.rank, hEqRange, LinearEquiv.finrank_map_eq]
  rw [hRank1, hRank2, Matrix.rank_transpose]

private lemma swap_localLiftA_mem (ctx : QuantumContext B) (g : SiteGate B)
    (hg : localLiftA g ∈ ctx.G) : localLiftB g ∈ ctx.swap.G := by
  change swapWholeMatrix (localLiftB g) ∈ ctx.G
  rw [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive]
  exact hg

private lemma swap_localLiftB_mem (ctx : QuantumContext B) (h : SiteGate B)
    (hh : localLiftB h ∈ ctx.G) : localLiftA h ∈ ctx.swap.G := by
  change swapWholeMatrix (localLiftA h) ∈ ctx.G
  rwa [swapWholeMatrix_localLiftA]

end Step2Helpers

/-! ## Part 1: Universal `r = 3` Slice-Independence Monomial Rigidity -/

section Case4R3SliceRigidity

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Universal `r = 3` Slice-Independence Monomial Rigidity (Bob Orientation):**
If `finrank ℂ (sliceSubspaceA ω) = 3` and `EquatorB ω`, then the 3 Alice-slice matrices
`{R_0, R_{01}, R_{10}}` span `sliceSubspaceA ω` and are hence linearly independent over `ℂ`.
Consequently, ANY `2×2` unitary `V` preserving `EquatorB ((1 ⊗ₖ V) ω (1 ⊗ₖ V)ᴴ)` MUST be
computational-basis monomial (`IsZMonomial2x2 V`)! -/
theorem b1_case4_r3_mono_of_eqB
    (ω : CMatrix Path Path)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ω) = 3)
    (hEqB : EquatorB ω)
    (V : CMatrix Qubit Qubit) (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1)
    (hEqV : EquatorB (((1 : CMatrix Qubit Qubit) ⊗ₖ V) * ω * ((1 : CMatrix Qubit Qubit) ⊗ₖ V)ᴴ)) :
    IsZMonomial2x2 V := by
  let R0 : CMatrix Qubit Qubit := fun a1 a2 => ω (a1, 0) (a2, 0)
  let R01 : CMatrix Qubit Qubit := fun a1 a2 => ω (a1, 0) (a2, 1)
  let R10 : CMatrix Qubit Qubit := fun a1 a2 => ω (a1, 1) (a2, 0)
  let fam : Fin 3 → CMatrix Qubit Qubit := ![R0, R01, R10]
  have hSub : sliceSubspaceA ω ≤ Submodule.span ℂ (Set.range fam) := by
    rintro M ⟨O, rfl⟩
    change sliceA ω O ∈ _
    have hDecomp : sliceA ω O =
        (O 0 0 + O 1 1) • R0 + O 1 0 • R01 + O 0 1 • R10 := by
      ext a1 a2
      simp only [sliceA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        R0, R01, R10, hEqB a1 a2]
      ring
    rw [hDecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
  have hLI : LinearIndependent ℂ fam := by
    have hGe : 3 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fam)) := by
      have hMono := Submodule.finrank_mono hSub
      omega
    have hLe : Module.finrank ℂ (Submodule.span ℂ (Set.range fam)) ≤ 3 := by
      simpa using (finrank_span_le_card (Set.range fam)).trans (by
        simpa using (Fintype.card_range_le fam))
    have hEq3 : Module.finrank ℂ (Submodule.span ℂ (Set.range fam)) = Fintype.card (Fin 3) := by
      simp only [Fintype.card_fin]; omega
    exact linearIndependent_iff_card_eq_finrank_span.mpr hEq3.symm
  -- Express `((1 ⊗ V) ω (1 ⊗ V)ᴴ)(a1,0; a2,0) - ((1 ⊗ V) ω (1 ⊗ V)ᴴ)(a1,1; a2,1) = 0`
  -- as a linear combination of `R0, R01, R10`!
  let c0 : ℂ := (V 0 0 * star (V 0 0) + V 0 1 * star (V 0 1)) -
                (V 1 0 * star (V 1 0) + V 1 1 * star (V 1 1))
  let c1 : ℂ := V 0 0 * star (V 0 1) - V 1 0 * star (V 1 1)
  let c2 : ℂ := V 0 1 * star (V 0 0) - V 1 1 * star (V 1 0)
  have hLin0 : ∑ i : Fin 3, (![c0, c1, c2] i) • fam i = 0 := by
    ext a1 a2
    have hEq := hEqV a1 a2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two] at hEq
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, fam, R0, R01, R10, c0, c1, c2]
    have hB := hEqB a1 a2
    rcases qubit_cases_s2 a1 with rfl | rfl <;> rcases qubit_cases_s2 a2 with rfl | rfl <;>
      (simp only [Fin.zero_ne_one, one_ne_zero, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
        one_mul, star_zero] at hEq;
       rw [← hB] at hEq;
       linear_combination hEq)
  have hc1 : c1 = 0 := by
    have h := (Fintype.linearIndependent_iff.mp hLI) ![c0, c1, c2] hLin0 1
    simpa using h
  -- Combine `c1 = V 0 0 * star (V 0 1) - V 1 0 * star (V 1 1) = 0` with column orthogonality
  -- `V 0 0 * star (V 0 1) + V 1 0 * star (V 1 1) = 0` from `Vᴴ * V = 1`!
  have hOrth : V 0 0 * star (V 0 1) + V 1 0 * star (V 1 1) = 0 := by
    have h := congrFun (congrFun hV1 1) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
      one_ne_zero, ↓reduceIte] at h
    linear_combination h
  have hProd0 : V 0 0 * star (V 0 1) = 0 := by
    have h2 : (2 : ℂ) * (V 0 0 * star (V 0 1)) = 0 := by linear_combination hc1 + hOrth
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rcases mul_eq_zero.mp hProd0 with h00 | h01s
  · -- `V 0 0 = 0` ⇒ anti-diagonal (`V 1 1 = 0` by `V * Vᴴ = 1`!)
    have h01_ne : V 0 1 ≠ 0 := by
      intro h01
      have h := congrFun (congrFun hV2 0) 0
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00, h01] at h
    have h11 : V 1 1 = 0 := by
      have h := congrFun (congrFun hV2 0) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
        Fin.zero_ne_one, ↓reduceIte, h00, zero_mul, zero_add] at h
      exact star_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h01_ne)
    exact Or.inr ⟨h00, h11⟩
  · -- `V 0 1 = 0` ⇒ diagonal (`V 1 0 = 0` by `V * Vᴴ = 1`!)
    have h01 : V 0 1 = 0 := star_eq_zero.mp h01s
    have h00_ne : V 0 0 ≠ 0 := by
      intro h00
      have h := congrFun (congrFun hV2 0) 0
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00, h01] at h
    have h10 : V 1 0 = 0 := by
      have h := congrFun (congrFun hV2 0) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
        Fin.zero_ne_one, ↓reduceIte, h01, zero_mul, add_zero] at h
      exact star_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h00_ne)
    exact Or.inl ⟨h01, h10⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Universal `r = 3` Slice-Independence Monomial Rigidity (Alice Dual via `swapPathMatrix`):** -/
theorem b1_case4_r3_mono_of_eqA
    (ω : CMatrix Path Path)
    (hr3 : Module.finrank ℂ (sliceSubspaceA ω) = 3)
    (hEqA : EquatorA ω)
    (U : CMatrix Qubit Qubit) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hEqU : EquatorA ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ)) :
    IsZMonomial2x2 U := by
  have hr3_sw : Module.finrank ℂ (sliceSubspaceA (swapPathMatrix ω)) = 3 := by
    rw [sliceSubspaceA_swap_finrank]; exact hr3
  have hEqB_sw : EquatorB (swapPathMatrix ω) := fun b1 b2 => hEqA b1 b2
  have hEqU_sw : EquatorB (((1 : CMatrix Qubit Qubit) ⊗ₖ U) * swapPathMatrix ω *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ U)ᴴ) := by
    intro b1 b2
    have hS (a : Qubit) :
        (((1 : CMatrix Qubit Qubit) ⊗ₖ U) * swapPathMatrix ω *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ U)ᴴ) (b1, a) (b2, a) =
        ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ω * (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (a, b1) (a, b2) := by
      fin_cases a <;> fin_cases b1 <;> fin_cases b2 <;>
        (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, swapPathMatrix, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
          Fin.sum_univ_two]; simp; try ring)
    rw [hS 0, hS 1]
    exact hEqU b1 b2
  exact b1_case4_r3_mono_of_eqB (swapPathMatrix ω) hr3_sw hEqB_sw U hU1 hU2 hEqU_sw

end Case4R3SliceRigidity

/-! ## Part 2: Site-Subgroup Monomial & Proportionality Rigidity (`G_A` & `G_B`) -/

section Case4SiteSubgroupRigidity

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma prop_of_monomial_conj_E01 {U0 U1 : CMatrix Qubit Qubit}
    (hU0_1 : U0ᴴ * U0 = 1)
    (hU1_1 : U1ᴴ * U1 = 1)
    (hM0 : IsZMonomial2x2 U0) (hM1 : IsZMonomial2x2 U1)
    (s : Qubit)
    (hConj : ∀ a1 a2 : Qubit,
      U0 a1 s * star (U0 a2 (1 - s)) = U1 a1 s * star (U1 a2 (1 - s))) :
    ∃ c : ℂ, star c * c = 1 ∧ U1 = c • U0 := by
  have h1s : (1 - s : Qubit) ≠ s := by fin_cases s <;> decide
  have hUnitCol (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (q : Qubit) :
      star (U 0 q) * U 0 q + star (U 1 q) * U 1 q = 1 := by
    have h := congrFun (congrFun hU q) q
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  -- Split on diag vs anti-diag for U0 and U1!
  rcases hM0 with ⟨h0_01, h0_10⟩ | ⟨h0_00, h0_11⟩
  · -- U0 is diagonal: `U0 0 1 = 0`, `U0 1 0 = 0`
    have hn00 : star (U0 0 0) * U0 0 0 = 1 := by
      have h := hUnitCol U0 hU0_1 0; rw [h0_10, mul_zero, add_zero] at h; exact h
    have hn11 : star (U0 1 1) * U0 1 1 = 1 := by
      have h := hUnitCol U0 hU0_1 1; rw [h0_01, mul_zero, zero_add] at h; exact h
    have hne00 : U0 0 0 ≠ 0 := phase_ne_zero_s2 hn00
    have hne11 : U0 1 1 ≠ 0 := phase_ne_zero_s2 hn11
    rcases hM1 with ⟨h1_01, h1_10⟩ | ⟨h1_00, h1_11⟩
    · -- Both diagonal!
      have hn1_00 : star (U1 0 0) * U1 0 0 = 1 := by
        have h := hUnitCol U1 hU1_1 0; rw [h1_10, mul_zero, add_zero] at h; exact h
      have hEq := hConj s (1 - s)
      have hRatio : U0 0 0 * star (U0 1 1) = U1 0 0 * star (U1 1 1) := by
        fin_cases s
        · simpa using hEq
        · have h' := congrArg star hEq
          simpa [star_mul', mul_comm] using h'
      refine ⟨U1 0 0 * star (U0 0 0), ?_, ?_⟩
      · calc star (U1 0 0 * star (U0 0 0)) * (U1 0 0 * star (U0 0 0))
            = (star (U1 0 0) * U1 0 0) * (star (U0 0 0) * U0 0 0) := by simp [star_mul']; ring
          _ = 1 := by rw [hn1_00, hn00, mul_one]
      · ext a b
        fin_cases a <;> fin_cases b
        · simp only [Matrix.smul_apply, smul_eq_mul]
          calc U1 0 0 = U1 0 0 * (star (U0 0 0) * U0 0 0) := by rw [hn00, mul_one]
            _ = U1 0 0 * star (U0 0 0) * U0 0 0 := by ring
        · simp [h0_01, h1_01]
        · simp [h0_10, h1_10]
        · simp only [Matrix.smul_apply, smul_eq_mul]
          have h1 : U1 1 1 * star (U0 1 1) = U1 0 0 * star (U0 0 0) := by
            have h0 : U0 1 1 * star (U0 0 0) = U1 1 1 * star (U1 0 0) := by
              have h' := congrArg star hRatio
              simpa [star_mul', mul_comm] using h'
            calc U1 1 1 * star (U0 1 1)
                = (U1 1 1 * star (U1 0 0)) * U1 0 0 * star (U0 1 1) := by
                    calc U1 1 1 * star (U0 1 1)
                        = U1 1 1 * (star (U1 0 0) * U1 0 0) * star (U0 1 1) := by rw [hn1_00, mul_one]
                      _ = _ := by ring
              _ = (U0 1 1 * star (U0 0 0)) * U1 0 0 * star (U0 1 1) := by rw [← h0]
              _ = U1 0 0 * star (U0 0 0) * (star (U0 1 1) * U0 1 1) := by ring
              _ = U1 0 0 * star (U0 0 0) := by rw [hn11, mul_one]
          calc U1 1 1 = U1 1 1 * (star (U0 1 1) * U0 1 1) := by rw [hn11, mul_one]
            _ = (U1 1 1 * star (U0 1 1)) * U0 1 1 := by ring
            _ = U1 0 0 * star (U0 0 0) * U0 1 1 := by rw [h1]
    · -- U0 diagonal, U1 anti-diagonal → contradiction!
      exfalso
      have hEq := hConj s (1 - s)
      fin_cases s
      · simp [h1_00] at hEq
        rcases hEq with h | h <;> first | exact hne00 h | exact hne11 h
      · simp [h1_11] at hEq
        rcases hEq with h | h <;> first | exact hne11 h | exact hne00 h
  · -- U0 is anti-diagonal: `U0 0 0 = 0`, `U0 1 1 = 0`
    have hn01 : star (U0 0 1) * U0 0 1 = 1 := by
      have h := hUnitCol U0 hU0_1 1; rw [h0_11, mul_zero, add_zero] at h; exact h
    have hn10 : star (U0 1 0) * U0 1 0 = 1 := by
      have h := hUnitCol U0 hU0_1 0; rw [h0_00, mul_zero, zero_add] at h; exact h
    have hne01 : U0 0 1 ≠ 0 := phase_ne_zero_s2 hn01
    have hne10 : U0 1 0 ≠ 0 := phase_ne_zero_s2 hn10
    rcases hM1 with ⟨h1_01, h1_10⟩ | ⟨h1_00, h1_11⟩
    · -- U0 anti-diagonal, U1 diagonal → contradiction!
      exfalso
      have hEq := hConj (1 - s) s
      fin_cases s
      · simp [h1_10] at hEq
        rcases hEq with h | h <;> first | exact hne10 h | exact hne01 h
      · simp [h1_01] at hEq
        rcases hEq with h | h <;> first | exact hne01 h | exact hne10 h
    · -- Both anti-diagonal!
      have hn1_01 : star (U1 0 1) * U1 0 1 = 1 := by
        have h := hUnitCol U1 hU1_1 1; rw [h1_11, mul_zero, add_zero] at h; exact h
      have hEq := hConj (1 - s) s
      have hRatio : U0 0 1 * star (U0 1 0) = U1 0 1 * star (U1 1 0) := by
        fin_cases s
        · have h' := congrArg star hEq
          simpa [star_mul', mul_comm] using h'
        · simpa using hEq
      refine ⟨U1 0 1 * star (U0 0 1), ?_, ?_⟩
      · calc star (U1 0 1 * star (U0 0 1)) * (U1 0 1 * star (U0 0 1))
            = (star (U1 0 1) * U1 0 1) * (star (U0 0 1) * U0 0 1) := by simp [star_mul']; ring
          _ = 1 := by rw [hn1_01, hn01, mul_one]
      · ext a b
        fin_cases a <;> fin_cases b
        · simp [h0_00, h1_00]
        · simp only [Matrix.smul_apply, smul_eq_mul]
          calc U1 0 1 = U1 0 1 * (star (U0 0 1) * U0 0 1) := by rw [hn01, mul_one]
            _ = U1 0 1 * star (U0 0 1) * U0 0 1 := by ring
        · simp only [Matrix.smul_apply, smul_eq_mul]
          have h1 : U1 1 0 * star (U0 1 0) = U1 0 1 * star (U0 0 1) := by
            have h0 : U0 1 0 * star (U0 0 1) = U1 1 0 * star (U1 0 1) := by
              have h' := congrArg star hRatio
              simpa [star_mul', mul_comm] using h'
            calc U1 1 0 * star (U0 1 0)
                = (U1 1 0 * star (U1 0 1)) * U1 0 1 * star (U0 1 0) := by
                    calc U1 1 0 * star (U0 1 0)
                        = U1 1 0 * (star (U1 0 1) * U1 0 1) * star (U0 1 0) := by rw [hn1_01, mul_one]
                      _ = _ := by ring
              _ = (U0 1 0 * star (U0 0 1)) * U1 0 1 * star (U0 1 0) := by rw [← h0]
              _ = U1 0 1 * star (U0 0 1) * (star (U0 1 0) * U0 1 0) := by ring
              _ = U1 0 1 * star (U0 0 1) := by rw [hn10, mul_one]
          calc U1 1 0 = U1 1 0 * (star (U0 1 0) * U0 1 0) := by rw [hn10, mul_one]
            _ = (U1 1 0 * star (U0 1 0)) * U0 1 0 := by ring
            _ = U1 0 1 * star (U0 0 1) * U0 1 0 := by rw [h1]
        · simp [h0_11, h1_11]

/-- **Site-Subgroup Monomial & Proportionality Rigidity (Alice Orientation):**
If `g0 ∈ G_A` splits `(u, v) ↦ (k0, k1)` and `g ∈ G_A` acts as `MonoA` on `k0` (unitary `U0`)
and `k1` (unitary `U1`), then:
1. `IsZMonomial2x2 U0 ∧ IsZMonomial2x2 U1`, and
2. `∃ c : ℂ, star c * c = 1 ∧ U1 = c • U0`! -/
theorem b1_case4_splitA_monoA_prop
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx.ω.matrix)
    (hGenA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (g0 : SiteGate B) (hg0 : localLiftA g0 ∈ ctx.G)
    (u v k0 k1 : Bus B) (huv : u ≠ v) (hk01 : k0 ≠ k1) (s : Qubit)
    (α β γ δ : ℂ) (hα : star α * α = 1) (hβ : star β * β = 1)
    (hγ : star γ * γ = 1) (hδ : star δ * δ = 1) (hRel : α * δ + β * γ = 0)
    (h0u : ∀ c r, g0 (c, r) (0, u) = if c = s ∧ r = k0 then α else 0)
    (h1u : ∀ c r, g0 (c, r) (1, u) = if c = s ∧ r = k1 then β else 0)
    (h0v : ∀ c r, g0 (c, r) (0, v) = if c ≠ s ∧ r = k0 then γ else 0)
    (h1v : ∀ c r, g0 (c, r) (1, v) = if c ≠ s ∧ r = k1 then δ else 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (m0 m1 : Bus B) (U0 U1 : CMatrix Qubit Qubit)
    (hU0_1 : U0ᴴ * U0 = 1) (hU0_2 : U0 * U0ᴴ = 1)
    (hU1_1 : U1ᴴ * U1 = 1) (hU1_2 : U1 * U1ᴴ = 1)
    (hg0_col : ∀ a c r, g (c, r) (a, k0) = if r = m0 then U0 c a else 0)
    (hg1_col : ∀ a c r, g (c, r) (a, k1) = if r = m1 then U1 c a else 0) :
    IsZMonomial2x2 U0 ∧ IsZMonomial2x2 U1 ∧ ∃ c : ℂ, star c * c = 1 ∧ U1 = c • U0 := by
  have hα_ne : α ≠ 0 := phase_ne_zero_s2 hα
  have hβ_ne : β ≠ 0 := phase_ne_zero_s2 hβ
  have hγ_ne : γ ≠ 0 := phase_ne_zero_s2 hγ
  have hδ_ne : δ ≠ 0 := phase_ne_zero_s2 hδ
  have hInMA_u : InMA ctx u := by
    refine ⟨g0, hg0, ?_⟩
    rintro ⟨r', hr'⟩
    have h0 : k0 = r' := by
      by_contra hne
      have hz := hr' s 0 k0 hne
      rw [h0u s k0, if_pos ⟨rfl, rfl⟩] at hz; exact hα_ne hz
    have h1 : k1 = r' := by
      by_contra hne
      have hz := hr' s 1 k1 hne
      rw [h1u s k1, if_pos ⟨rfl, rfl⟩] at hz; exact hβ_ne hz
    exact hk01 (h0.trans h1.symm)
  have hInMA_k0 : InMA ctx k0 :=
    (r3_equator_gA_monomial_on_MA ctx hGenA u hInMA_u g0 hg0).1 s 0 k0 (by
      rw [h0u s k0, if_pos ⟨rfl, rfl⟩]; exact hα_ne)
  have hInMA_k1 : InMA ctx k1 :=
    (r3_equator_gA_monomial_on_MA ctx hGenA u hInMA_u g0 hg0).1 s 1 k1 (by
      rw [h1u s k1, if_pos ⟨rfl, rfl⟩]; exact hβ_ne)
  have hM0 : IsZMonomial2x2 U0 :=
    (r3_equator_gA_monomial_on_MA ctx hGenA k0 hInMA_k0 g hg).2 m0 U0 hU0_1 hU0_2 hg0_col
  have hM1 : IsZMonomial2x2 U1 :=
    (r3_equator_gA_monomial_on_MA ctx hGenA k1 hInMA_k1 g hg).2 m1 U1 hU1_1 hU1_2 hg1_col
  -- Now prove `U0 a1 s * star (U0 a2 (1-s)) = U1 a1 s * star (U1 a2 (1-s))` from `hAnn(localLiftA (g * g0))`!
  have hW : localLiftA (g * g0) ∈ ctx.G := by
    rw [HeadlineShadowGQuantumB1.localLiftA_mul]; exact ctx.hG_mul _ hg _ hg0
  have h1s : (1 - s : Qubit) ≠ s := by fin_cases s <;> decide
  have hne_iff : ∀ c : Qubit, c ≠ s ↔ c = 1 - s := fun c => by fin_cases s <;> fin_cases c <;> decide
  have hProd_u (r : Bus B) (a b p q : Qubit) :
      case4Block (localLiftA (g * g0)) r u (a, b) (p, q) =
        if b = q then
          (if p = 0 then (if r = m0 then U0 a s * α else 0)
           else (if r = m1 then U1 a s * β else 0))
        else 0 := by
    simp only [case4Block, localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Equiv.coe_fn_mk, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B)]
    by_cases hbq : b = q
    · subst hbq
      simp only [↓reduceIte]
      rw [Finset.sum_comm]
      rcases qubit_cases_s2 p with rfl | rfl
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single k0]
        · rw [Finset.sum_eq_single s]
          · rw [hg0_col s a r, h0u s k0]; simp
          · intro c _ hc; rw [h0u c k0, if_neg (by simp [hc]), mul_zero]
          · intro h; exact (h (Finset.mem_univ s)).elim
        · intro k _ hk
          exact Finset.sum_eq_zero fun c _ => by rw [h0u c k, if_neg (by simp [hk]), mul_zero]
        · intro h; exact (h (Finset.mem_univ k0)).elim
      · simp only [one_ne_zero, ↓reduceIte]
        rw [Finset.sum_eq_single k1]
        · rw [Finset.sum_eq_single s]
          · rw [hg1_col s a r, h1u s k1]; simp
          · intro c _ hc; rw [h1u c k1, if_neg (by simp [hc]), mul_zero]
          · intro h; exact (h (Finset.mem_univ s)).elim
        · intro k _ hk
          exact Finset.sum_eq_zero fun c _ => by rw [h1u c k, if_neg (by simp [hk]), mul_zero]
        · intro h; exact (h (Finset.mem_univ k1)).elim
    · simp [hbq]
  have hProd_v (r : Bus B) (a b p q : Qubit) :
      case4Block (localLiftA (g * g0)) r v (a, b) (p, q) =
        if b = q then
          (if p = 0 then (if r = m0 then U0 a (1 - s) * γ else 0)
           else (if r = m1 then U1 a (1 - s) * δ else 0))
        else 0 := by
    simp only [case4Block, localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Equiv.coe_fn_mk, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B)]
    by_cases hbq : b = q
    · subst hbq
      simp only [↓reduceIte]
      rw [Finset.sum_comm]
      rcases qubit_cases_s2 p with rfl | rfl
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single k0]
        · rw [Finset.sum_eq_single (1 - s)]
          · rw [hg0_col (1 - s) a r, h0v (1 - s) k0]; simp [h1s]
          · intro c _ hc; rw [h0v c k0, if_neg (by simp [hne_iff, hc]), mul_zero]
          · intro h; exact (h (Finset.mem_univ (1 - s))).elim
        · intro k _ hk
          exact Finset.sum_eq_zero fun c _ => by rw [h0v c k, if_neg (by simp [hk]), mul_zero]
        · intro h; exact (h (Finset.mem_univ k0)).elim
      · simp only [one_ne_zero, ↓reduceIte]
        rw [Finset.sum_eq_single k1]
        · rw [Finset.sum_eq_single (1 - s)]
          · rw [hg1_col (1 - s) a r, h1v (1 - s) k1]; simp [h1s]
          · intro c _ hc; rw [h1v c k1, if_neg (by simp [hne_iff, hc]), mul_zero]
          · intro h; exact (h (Finset.mem_univ (1 - s))).elim
        · intro k _ hk
          exact Finset.sum_eq_zero fun c _ => by rw [h1v c k, if_neg (by simp [hk]), mul_zero]
        · intro h; exact (h (Finset.mem_univ k1)).elim
    · simp [hbq]
  -- Note `m0 ≠ m1` by unitarity of `g` (`k0 ≠ k1`)!
  have hm01 : m0 ≠ m1 := by
    intro hm
    subst hm
    have hgU := (localLiftA_unitary g (ctx.hG_unit _ hg).1).2
    have hSum (a : Qubit) : ∑ c : Qubit, star (U0 c 0) * U1 c a = 0 := by
      have hEq := congrFun (congrFun hgU (0, k0)) (a, k1)
      rw [Matrix.one_apply, if_neg (by intro h; exact hk01 (congrArg Prod.snd h))] at hEq
      rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm,
        Finset.sum_eq_single m0] at hEq
      · simpa [Matrix.conjTranspose_apply, hg0_col, hg1_col] using hEq
      · intro r _ hr; exact Finset.sum_eq_zero fun c _ => by simp [Matrix.conjTranspose_apply, hg0_col, hr]
      · intro hmem; exact (hmem (Finset.mem_univ m0)).elim
    have hNorm : ∑ c : Qubit, star (U0 c 0) * U0 c 0 = 1 := by
      have h := congrFun (congrFun hU0_1 0) 0
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
    have hContr : ∑ c : Qubit, star (U0 c 0) * U0 c 0 = 0 := by
      calc ∑ c : Qubit, star (U0 c 0) * U0 c 0
          = ∑ c : Qubit, star (U0 c 0) * (∑ d : Qubit, (1 : CMatrix Qubit Qubit) c d * U0 d 0) := by
              refine Finset.sum_congr rfl fun c _ => ?_; simp [Matrix.one_apply]
        _ = ∑ c : Qubit, star (U0 c 0) * (∑ d : Qubit, (U1 * U1ᴴ) c d * U0 d 0) := by rw [hU1_2]
        _ = ∑ a : Qubit, (∑ c : Qubit, star (U0 c 0) * U1 c a) *
              (∑ d : Qubit, star (U1 d a) * U0 d 0) := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
              have : ∀ x : Qubit, (∑ d : Qubit, ∑ a : Qubit, star (U0 x 0) * (U1 x a * star (U1 d a) * U0 d 0)) =
                  ∑ a : Qubit, ∑ d : Qubit, star (U0 x 0) * U1 x a * (star (U1 d a) * U0 d 0) := fun x => by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
              calc (∑ c : Qubit, ∑ d : Qubit, ∑ a : Qubit,
                      star (U0 c 0) * (U1 c a * star (U1 d a) * U0 d 0))
                  = ∑ c : Qubit, ∑ a : Qubit, ∑ d : Qubit,
                      star (U0 c 0) * U1 c a * (star (U1 d a) * U0 d 0) :=
                      Finset.sum_congr rfl fun c _ => this c
                _ = ∑ a : Qubit, ∑ c : Qubit, ∑ d : Qubit,
                      star (U0 c 0) * U1 c a * (star (U1 d a) * U0 d 0) := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = 0 := by simp_rw [hSum, zero_mul, Finset.sum_const_zero]
    rw [hNorm] at hContr; exact one_ne_zero hContr
  -- Evaluate `hAnn (localLiftA (g * g0))` on `E_{u, v}` at `((a1, 0), (a2, 0))`!
  have hMat := (ctx.hAnn (localLiftA (g * g0)) hW (matUnit u v) (hB1 u v huv)).1
  rw [partialTraceRight_offdiag_s2] at hMat
  have hPos00 : ctx.ω.matrix (0, 0) (0, 0) ≠ 0 := by
    have hP := (b1_case4_L0_posDef_of_ker ctx.ω hKer hEqA).dotProduct_mulVec_pos
      (x := ![1, 0]) (by intro h; have := congrFun h 0; simp at this)
    have hVal : star (![1, 0] : Qubit → ℂ) ⬝ᵥ (aliceBlock00 ctx.ω.matrix).mulVec ![1, 0] =
        ctx.ω.matrix (0, 0) (0, 0) := by
      simp [dotProduct, Matrix.mulVec, aliceBlock00, Fin.sum_univ_two]
    rw [hVal] at hP; exact hP.ne'
  have hOpp : β * star δ = -(α * star γ) := by
    have hg1 : γ * star γ = 1 := by simpa [mul_comm] using hγ
    have hd1 : δ * star δ = 1 := by simpa [mul_comm] using hδ
    have hz : α * star γ + β * star δ = 0 := by
      calc α * star γ + β * star δ
          = (α * δ + β * γ) * star γ * star δ := by
              calc α * star γ + β * star δ
                  = α * star γ * (δ * star δ) + β * star δ * (γ * star γ) := by rw [hg1, hd1]; ring
                _ = _ := by ring
        _ = 0 := by rw [hRel]; simp
    linear_combination hz
  have hConj : ∀ a1 a2 : Qubit,
      U0 a1 s * star (U0 a2 (1 - s)) = U1 a1 s * star (U1 a2 (1 - s)) := by
    intro a1 a2
    have hEnt := congrFun (congrFun hMat (a1, 0)) (a2, 0)
    simp only [Matrix.sum_apply, Matrix.zero_apply] at hEnt
    have hSum2 : (∑ r : Bus B, (case4Block (localLiftA (g * g0)) r u * ctx.ω.matrix *
        (case4Block (localLiftA (g * g0)) r v)ᴴ) (a1, 0) (a2, 0)) =
        (case4Block (localLiftA (g * g0)) m0 u * ctx.ω.matrix *
          (case4Block (localLiftA (g * g0)) m0 v)ᴴ) (a1, 0) (a2, 0) +
        (case4Block (localLiftA (g * g0)) m1 u * ctx.ω.matrix *
          (case4Block (localLiftA (g * g0)) m1 v)ᴴ) (a1, 0) (a2, 0) := by
      rw [← Finset.sum_subset (s₁ := {m0, m1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hm01]
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hZ : (∑ x : Path, case4Block (localLiftA (g * g0)) r u (a1, 0) x * ctx.ω.matrix x y) = 0 :=
          Finset.sum_eq_zero fun ⟨p, q⟩ _ => by
            rw [hProd_u r a1 0 p q]
            rcases qubit_cases_s2 p with rfl | rfl <;> simp [hr.1, hr.2]
        rw [hZ, zero_mul]
    rw [hSum2] at hEnt
    have hT0 : (case4Block (localLiftA (g * g0)) m0 u * ctx.ω.matrix *
        (case4Block (localLiftA (g * g0)) m0 v)ᴴ) (a1, 0) (a2, 0) =
        (α * star γ) * ctx.ω.matrix (0, 0) (0, 0) * (U0 a1 s * star (U0 a2 (1 - s))) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, hProd_u, hProd_v,
        hm01, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, zero_mul, mul_zero, add_zero,
        star_zero, star_mul']
      ring
    have hT1 : (case4Block (localLiftA (g * g0)) m1 u * ctx.ω.matrix *
        (case4Block (localLiftA (g * g0)) m1 v)ᴴ) (a1, 0) (a2, 0) =
        (β * star δ) * ctx.ω.matrix (1, 0) (1, 0) * (U1 a1 s * star (U1 a2 (1 - s))) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, hProd_u, hProd_v,
        hm01.symm, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, zero_mul, mul_zero, add_zero, zero_add,
        star_zero, star_mul']
      ring
    rw [hT0, hT1, hOpp, ← hEqA 0 0] at hEnt
    have hFac : (α * star γ) * ctx.ω.matrix (0, 0) (0, 0) *
        (U0 a1 s * star (U0 a2 (1 - s)) - U1 a1 s * star (U1 a2 (1 - s))) = 0 := by
      linear_combination hEnt
    have hPre : (α * star γ) * ctx.ω.matrix (0, 0) (0, 0) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hα_ne (star_ne_zero.mpr hγ_ne)) hPos00
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left hPre)
  exact ⟨hM0, hM1, prop_of_monomial_conj_E01 hU0_1 hU1_1 hM0 hM1 s hConj⟩

/-- **Site-Subgroup Monomial & Proportionality Rigidity (Bob Dual via `ctx.swap`):** -/
theorem b1_case4_splitB_monoB_prop
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqB : EquatorB ctx.ω.matrix)
    (hGenB : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    (h0 : SiteGate B) (hh0 : localLiftB h0 ∈ ctx.G)
    (u v k0 k1 : Bus B) (huv : u ≠ v) (hk01 : k0 ≠ k1) (s : Qubit)
    (α β γ δ : ℂ) (hα : star α * α = 1) (hβ : star β * β = 1)
    (hγ : star γ * γ = 1) (hδ : star δ * δ = 1) (hRel : α * δ + β * γ = 0)
    (h0u : ∀ c r, h0 (c, r) (0, u) = if c = s ∧ r = k0 then α else 0)
    (h1u : ∀ c r, h0 (c, r) (1, u) = if c = s ∧ r = k1 then β else 0)
    (h0v : ∀ c r, h0 (c, r) (0, v) = if c ≠ s ∧ r = k0 then γ else 0)
    (h1v : ∀ c r, h0 (c, r) (1, v) = if c ≠ s ∧ r = k1 then δ else 0)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G)
    (m0 m1 : Bus B) (V0 V1 : CMatrix Qubit Qubit)
    (hV0_1 : V0ᴴ * V0 = 1) (hV0_2 : V0 * V0ᴴ = 1)
    (hV1_1 : V1ᴴ * V1 = 1) (hV1_2 : V1 * V1ᴴ = 1)
    (hh0_col : ∀ b d r, h (d, r) (b, k0) = if r = m0 then V0 d b else 0)
    (hh1_col : ∀ b d r, h (d, r) (b, k1) = if r = m1 then V1 d b else 0) :
    IsZMonomial2x2 V0 ∧ IsZMonomial2x2 V1 ∧ ∃ c : ℂ, star c * c = 1 ∧ V1 = c • V0 := by
  have hGenA_sw : ∀ g : SiteGate B, localLiftA g ∈ ctx.swap.G → IsR3EquatorGate g := fun g hg => by
    apply hGenB g
    have : swapWholeMatrix (localLiftA g) ∈ ctx.G := hg
    rwa [swapWholeMatrix_localLiftA] at this
  exact b1_case4_splitA_monoA_prop ctx.swap (isDiagonalB1_swap ctx hB1)
    (finrank_ker_swap_le ctx.ω.matrix hKer) (fun b1 b2 => hEqB b1 b2) hGenA_sw
    h0 (swap_localLiftB_mem ctx h0 hh0) u v k0 k1 huv hk01 s α β γ δ hα hβ hγ hδ hRel
    h0u h1u h0v h1v h (swap_localLiftB_mem ctx h hh) m0 m1 V0 V1 hV0_1 hV0_2 hV1_1 hV1_2
    hh0_col hh1_col

end Case4SiteSubgroupRigidity

/-! ## Part 3: Two-Sided Color-Locking Law (`gB * gA` & `gA * gB`) -/

section Case4ColorLocking

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Two-Sided Color-Locking Law (`gB * gA` Orientation):**
If `gA ∈ G_A` splits `(u, v) ↦ (k0, k1)` and `gB ∈ G_B` splits `k0` (Bob color `c0`) and `k1`
(Bob color `c1`), then `hAnn (localLiftB gB * localLiftA gA)` on `E_{u, v}` forces `c0 = c1`! -/
theorem b1_case4_color_lock_BA
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx.ω.matrix)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G)
    (u v k0 k1 : Bus B) (huv : u ≠ v) (_hk01 : k0 ≠ k1) (sA : Qubit)
    (α β γ δ : ℂ) (hα : star α * α = 1) (hγ : star γ * γ = 1)
    (hA0u : ∀ c r, gA (c, r) (0, u) = if c = sA ∧ r = k0 then α else 0)
    (hA1u : ∀ c r, gA (c, r) (1, u) = if c = sA ∧ r = k1 then β else 0)
    (hA0v : ∀ c r, gA (c, r) (0, v) = if c ≠ sA ∧ r = k0 then γ else 0)
    (hA1v : ∀ c r, gA (c, r) (1, v) = if c ≠ sA ∧ r = k1 then δ else 0)
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G)
    (c0 c1 : Qubit) (t00 t01 t10 t11 : Bus B)
    (a0 b0 a1 b1 : ℂ) (ha0 : star a0 * a0 = 1) (hb0 : star b0 * b0 = 1)
    (hB00 : ∀ d r, gB (d, r) (0, k0) = if d = c0 ∧ r = t00 then a0 else 0)
    (hB01 : ∀ d r, gB (d, r) (1, k0) = if d = c0 ∧ r = t01 then b0 else 0)
    (hB10 : ∀ d r, gB (d, r) (0, k1) = if d = c1 ∧ r = t10 then a1 else 0)
    (hB11 : ∀ d r, gB (d, r) (1, k1) = if d = c1 ∧ r = t11 then b1 else 0) :
    c0 = c1 := by
  by_contra hcne
  let W : Circuit B := localLiftB gB * localLiftA gA
  have hW : W ∈ ctx.G := ctx.hG_mul _ hgB _ hgA
  have h1sA : (1 - sA : Qubit) ≠ sA := by fin_cases sA <;> decide
  have hBlock (r m : Bus B) (a b p q : Qubit) :
      case4Block W r m (a, b) (p, q) =
        ∑ k : Bus B, gB (b, r) (q, k) * gA (a, k) (p, m) := by
    simp only [W, case4Block, Matrix.mul_apply, localLiftB, bgLayout, localLiftA, agLayout,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.coe_fn_mk]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro b' _ hb'; simp [hb']
      · intro h; exact (h (Finset.mem_univ q)).elim
    · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ => by simp [Ne.symm ha']
    · intro h; exact (h (Finset.mem_univ a)).elim
  -- Because `c0 ≠ c1`, every `(sA, c0)` row of `W` on `u` comes ONLY from `k0` (i.e. `p = 0`)!
  have hRow_u (r : Bus B) (p q : Qubit) :
      case4Block W r u (sA, c0) (p, q) =
        if p = 0 then (if q = 0 then (if r = t00 then a0 * α else 0)
                       else (if r = t01 then b0 * α else 0)) else 0 := by
    rw [hBlock]
    rcases qubit_cases_s2 p with rfl | rfl
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single k0]
      · rw [hA0u sA k0, if_pos ⟨rfl, rfl⟩]
        rcases qubit_cases_s2 q with rfl | rfl
        · rw [hB00 c0 r]; simp
        · rw [hB01 c0 r]; simp
      · intro k _ hk; rw [hA0u sA k, if_neg (by simp [hk]), mul_zero]
      · intro h; exact (h (Finset.mem_univ k0)).elim
    · simp only [one_ne_zero, ↓reduceIte]
      rw [Finset.sum_eq_single k1]
      · rcases qubit_cases_s2 q with rfl | rfl
        · rw [hB10 c0 r, if_neg (by simp [hcne]), zero_mul]
        · rw [hB11 c0 r, if_neg (by simp [hcne]), zero_mul]
      · intro k _ hk; rw [hA1u sA k, if_neg (by simp [hk]), mul_zero]
      · intro h; exact (h (Finset.mem_univ k1)).elim
  have hRow_v (r : Bus B) (p q : Qubit) :
      case4Block W r v (1 - sA, c0) (p, q) =
        if p = 0 then (if q = 0 then (if r = t00 then a0 * γ else 0)
                       else (if r = t01 then b0 * γ else 0)) else 0 := by
    rw [hBlock]
    rcases qubit_cases_s2 p with rfl | rfl
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single k0]
      · rw [hA0v (1 - sA) k0, if_pos ⟨h1sA, rfl⟩]
        rcases qubit_cases_s2 q with rfl | rfl
        · rw [hB00 c0 r]; simp
        · rw [hB01 c0 r]; simp
      · intro k _ hk; rw [hA0v (1 - sA) k, if_neg (by simp [hk]), mul_zero]
      · intro h; exact (h (Finset.mem_univ k0)).elim
    · simp only [one_ne_zero, ↓reduceIte]
      rw [Finset.sum_eq_single k1]
      · rcases qubit_cases_s2 q with rfl | rfl
        · rw [hB10 c0 r, if_neg (by simp [hcne]), zero_mul]
        · rw [hB11 c0 r, if_neg (by simp [hcne]), zero_mul]
      · intro k _ hk; rw [hA1v (1 - sA) k, if_neg (by simp [hk]), mul_zero]
      · intro h; exact (h (Finset.mem_univ k1)).elim
  have ht01 : t00 ≠ t01 := by
    intro hEq
    subst hEq
    have hgBU := (localLiftB_unitary gB (ctx.hG_unit _ hgB).1).1
    have hOrth := congrFun (congrFun hgBU (0, k0)) (1, k0)
    rw [Matrix.one_apply, if_neg (fun h => zero_ne_one (congrArg Prod.fst h))] at hOrth
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm,
      Finset.sum_eq_single t00] at hOrth
    · rw [Finset.sum_eq_single c0] at hOrth
      · simp only [Matrix.conjTranspose_apply, hB00 c0 t00, hB01 c0 t00, and_self, ↓reduceIte] at hOrth
        exact mul_ne_zero (star_ne_zero.mpr (phase_ne_zero_s2 ha0)) (phase_ne_zero_s2 hb0) hOrth
      · intro d _ hd; simp [Matrix.conjTranspose_apply, hB00 d t00, hd]
      · intro h; exact (h (Finset.mem_univ c0)).elim
    · intro r _ hr; exact Finset.sum_eq_zero fun d _ => by simp [Matrix.conjTranspose_apply, hB00 d r, hr]
    · intro h; exact (h (Finset.mem_univ t00)).elim
  have hMat := (ctx.hAnn W hW (matUnit u v) (hB1 u v huv)).1
  rw [partialTraceRight_offdiag_s2] at hMat
  have hEnt := congrFun (congrFun hMat (sA, c0)) (1 - sA, c0)
  simp only [Matrix.sum_apply, Matrix.zero_apply] at hEnt
  have hSum2 : (∑ r : Bus B, (case4Block W r u * ctx.ω.matrix * (case4Block W r v)ᴴ) (sA, c0) (1 - sA, c0)) =
      (case4Block W t00 u * ctx.ω.matrix * (case4Block W t00 v)ᴴ) (sA, c0) (1 - sA, c0) +
      (case4Block W t01 u * ctx.ω.matrix * (case4Block W t01 v)ᴴ) (sA, c0) (1 - sA, c0) := by
    rw [← Finset.sum_subset (s₁ := {t00, t01}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair ht01]
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hZ : (∑ x : Path, case4Block W r u (sA, c0) x * ctx.ω.matrix x y) = 0 :=
        Finset.sum_eq_zero fun ⟨p, q⟩ _ => by
          rw [hRow_u r p q]
          rcases qubit_cases_s2 p with rfl | rfl <;> rcases qubit_cases_s2 q with rfl | rfl <;>
            simp [hr.1, hr.2]
      rw [hZ, zero_mul]
  rw [hSum2] at hEnt
  have hT0 : (case4Block W t00 u * ctx.ω.matrix * (case4Block W t00 v)ᴴ) (sA, c0) (1 - sA, c0) =
      (α * star γ) * ctx.ω.matrix (0, 0) (0, 0) := by
    have ha0' : a0 * star a0 = 1 := by simpa [mul_comm] using ha0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, hRow_u, hRow_v,
      ht01, ↓reduceIte, one_ne_zero, zero_mul, mul_zero, add_zero,
      star_zero, star_mul']
    calc a0 * α * ctx.ω.matrix (0, 0) (0, 0) * (star a0 * star γ)
        = (a0 * star a0) * (α * star γ) * ctx.ω.matrix (0, 0) (0, 0) := by ring
      _ = (α * star γ) * ctx.ω.matrix (0, 0) (0, 0) := by rw [ha0', one_mul]
  have hT1 : (case4Block W t01 u * ctx.ω.matrix * (case4Block W t01 v)ᴴ) (sA, c0) (1 - sA, c0) =
      (α * star γ) * ctx.ω.matrix (0, 1) (0, 1) := by
    have hb0' : b0 * star b0 = 1 := by simpa [mul_comm] using hb0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, hRow_u, hRow_v,
      ht01.symm, ↓reduceIte, one_ne_zero, zero_mul, mul_zero, add_zero, zero_add,
      star_zero, star_mul']
    calc b0 * α * ctx.ω.matrix (0, 1) (0, 1) * (star b0 * star γ)
        = (b0 * star b0) * (α * star γ) * ctx.ω.matrix (0, 1) (0, 1) := by ring
      _ = (α * star γ) * ctx.ω.matrix (0, 1) (0, 1) := by rw [hb0', one_mul]
  rw [hT0, hT1] at hEnt
  have hFac : (α * star γ) * (ctx.ω.matrix (0, 0) (0, 0) + ctx.ω.matrix (0, 1) (0, 1)) = 0 := by
    linear_combination hEnt
  have hPre : α * star γ ≠ 0 := mul_ne_zero (phase_ne_zero_s2 hα) (star_ne_zero.mpr (phase_ne_zero_s2 hγ))
  have hTr0 : ctx.ω.matrix (0, 0) (0, 0) + ctx.ω.matrix (0, 1) (0, 1) = 0 :=
    (mul_eq_zero.mp hFac).resolve_left hPre
  -- Contradicts `L_0` strictly positive definite (`Tr(L_0) > 0`)!
  have hL0 := b1_case4_L0_posDef_of_ker ctx.ω hKer hEqA
  have hP0 := hL0.dotProduct_mulVec_pos (x := ![1, 0]) (by intro h; have := congrFun h 0; simp at this)
  have hP1 := hL0.dotProduct_mulVec_pos (x := ![0, 1]) (by intro h; have := congrFun h 1; simp at this)
  have hV0 : star (![1, 0] : Qubit → ℂ) ⬝ᵥ (aliceBlock00 ctx.ω.matrix).mulVec ![1, 0] =
      ctx.ω.matrix (0, 0) (0, 0) := by
    simp [dotProduct, Matrix.mulVec, aliceBlock00, Fin.sum_univ_two]
  have hV1 : star (![0, 1] : Qubit → ℂ) ⬝ᵥ (aliceBlock00 ctx.ω.matrix).mulVec ![0, 1] =
      ctx.ω.matrix (0, 1) (0, 1) := by
    simp [dotProduct, Matrix.mulVec, aliceBlock00, Fin.sum_univ_two]
  rw [hV0] at hP0; rw [hV1] at hP1
  have hSumPos : (0 : ℂ) < ctx.ω.matrix (0, 0) (0, 0) + ctx.ω.matrix (0, 1) (0, 1) := add_pos hP0 hP1
  rw [hTr0] at hSumPos
  exact lt_irrefl 0 hSumPos

/-- **Two-Sided Color-Locking Law (`gA * gB` Dual via `ctx.swap`):** -/
theorem b1_case4_color_lock_AB
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqB : EquatorB ctx.ω.matrix)
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G)
    (u v k0 k1 : Bus B) (huv : u ≠ v) (hk01 : k0 ≠ k1) (sB : Qubit)
    (α β γ δ : ℂ) (hα : star α * α = 1) (hγ : star γ * γ = 1)
    (hB0u : ∀ d r, gB (d, r) (0, u) = if d = sB ∧ r = k0 then α else 0)
    (hB1u : ∀ d r, gB (d, r) (1, u) = if d = sB ∧ r = k1 then β else 0)
    (hB0v : ∀ d r, gB (d, r) (0, v) = if d ≠ sB ∧ r = k0 then γ else 0)
    (hB1v : ∀ d r, gB (d, r) (1, v) = if d ≠ sB ∧ r = k1 then δ else 0)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G)
    (c0 c1 : Qubit) (t00 t01 t10 t11 : Bus B)
    (a0 b0 a1 b1 : ℂ) (ha0 : star a0 * a0 = 1) (hb0 : star b0 * b0 = 1)
    (hA00 : ∀ c r, gA (c, r) (0, k0) = if c = c0 ∧ r = t00 then a0 else 0)
    (hA01 : ∀ c r, gA (c, r) (1, k0) = if c = c0 ∧ r = t01 then b0 else 0)
    (hA10 : ∀ c r, gA (c, r) (0, k1) = if c = c1 ∧ r = t10 then a1 else 0)
    (hA11 : ∀ c r, gA (c, r) (1, k1) = if c = c1 ∧ r = t11 then b1 else 0) :
    c0 = c1 := by
  exact b1_case4_color_lock_BA ctx.swap (isDiagonalB1_swap ctx hB1)
    (finrank_ker_swap_le ctx.ω.matrix hKer) (fun b1 b2 => hEqB b1 b2)
    gB (swap_localLiftB_mem ctx gB hgB) u v k0 k1 huv hk01 sB α β γ δ hα hγ
    hB0u hB1u hB0v hB1v gA (swap_localLiftA_mem ctx gA hgA) c0 c1 t00 t01 t10 t11
    a0 b0 a1 b1 ha0 hb0 hA00 hA01 hA10 hA11

end Case4ColorLocking

/-! ## Part 4: Non-Balanced 4-Cycle Commutation Law (`ω(0, 0; 0, 1) ≠ 0`) -/

section Case4NonBal4Cycle

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Non-Balanced 4-Cycle Commutation Law (`ω(0, 0; 0, 1) ≠ 0`):**
If `W ∈ ctx.G` satisfies `UniformRayB(|c⟩_B)` on two distinct columns `u0 ≠ u1` such that
`h ∈ G_B` pairs `(r0, r1) ↦ (t0, t1)` with Bob color `sB`, and `t := if c = 0 then t0 else t1`
is the UNIQUE row where column `u0` hits `|1 - sB⟩_B` (from `r1`, carrying input `(a_in, 1)` into
Alice ket `|a0⟩_A`) and column `u1` hits `|sB⟩_B` (from `r0`, carrying input `(a_in, 0)` into
Alice ket `|a1⟩_A`), while `u1` has ZERO support on `r1` and no other row `r' ≠ t` pairs
`u0`'s `(a0, 1 - sB)` with `u1`'s `(a1, sB)`, then `hAnn (localLiftB h * W)` on `E_{u0, u1}`
reduces to `(const ≠ 0) * ω(a_in, 1; a_in, 0) = 0`, contradicting `ω(0, 0; 0, 1) ≠ 0`!
(Kills the doubly-color-locked 8-bus 8-cycle and every unclosed `gB2 * gA * gB` partial
recombination directly from `ω(0, 0; 0, 1) ≠ 0`!) -/
theorem b1_case4_nonbal_4cycle_lock
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hEqA : EquatorA ctx.ω.matrix)
    (hL0_nb : ctx.ω.matrix (0, 0) (0, 1) ≠ 0)
    (W : Circuit B) (hW : W ∈ ctx.G)
    (u0 u1 t : Bus B) (hu01 : u0 ≠ u1)
    (a0 a1 a_in sB : Qubit) (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hRow_t_u0 : ∀ p q, case4Block W t u0 (a0, 1 - sB) (p, q) =
      if p = a_in ∧ q = 1 then α else 0)
    (hRow_t_u1 : ∀ p q, case4Block W t u1 (a1, sB) (p, q) =
      if p = a_in ∧ q = 0 then β else 0)
    (hOther : ∀ r : Bus B, r ≠ t →
      (∀ p q, case4Block W r u0 (a0, 1 - sB) (p, q) = 0) ∨
      (∀ p q, case4Block W r u1 (a1, sB) (p, q) = 0)) :
    False := by
  have hMat := (ctx.hAnn W hW (matUnit u0 u1) (hB1 u0 u1 hu01)).1
  rw [partialTraceRight_offdiag_s2] at hMat
  have hEnt := congrFun (congrFun hMat (a0, 1 - sB)) (a1, sB)
  simp only [Matrix.sum_apply, Matrix.zero_apply] at hEnt
  rw [Finset.sum_eq_single t] at hEnt
  · have hVal : (case4Block W t u0 * ctx.ω.matrix * (case4Block W t u1)ᴴ) (a0, 1 - sB) (a1, sB) =
        α * star β * ctx.ω.matrix (a_in, 1) (a_in, 0) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
        hRow_t_u0, hRow_t_u1]
      fin_cases a_in <;> simp <;> ring
    rw [hVal] at hEnt
    have hOm_ne : ctx.ω.matrix (a_in, 1) (a_in, 0) ≠ 0 := by
      have h01 : ctx.ω.matrix (a_in, 0) (a_in, 1) ≠ 0 := by
        rcases qubit_cases_s2 a_in with rfl | rfl
        · exact hL0_nb
        · rw [← hEqA 0 1]; exact hL0_nb
      have hHerm := congrFun (congrFun ctx.ω.positive.isHermitian (a_in, 1)) (a_in, 0)
      simp only [Matrix.conjTranspose_apply] at hHerm
      rw [← hHerm]
      exact star_ne_zero.mpr h01
    exact mul_ne_zero (mul_ne_zero hα (star_ne_zero.mpr hβ)) hOm_ne hEnt
  · intro r _ hrt
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rcases hOther r hrt with h0 | h1
    · refine Finset.sum_eq_zero fun y _ => ?_
      have hZ : (∑ x : Path, case4Block W r u0 (a0, 1 - sB) x * ctx.ω.matrix x y) = 0 :=
        Finset.sum_eq_zero fun ⟨p, q⟩ _ => by rw [h0 p q, zero_mul]
      rw [hZ, zero_mul]
    · refine Finset.sum_eq_zero fun ⟨p, q⟩ _ => ?_
      rw [h1 p q, star_zero, mul_zero]
  · intro h; exact (h (Finset.mem_univ t)).elim

end Case4NonBal4Cycle

/-! ## Part 5: `UniformRayB` Bridge, Unconditional Alternating-Length `≤ 3` Closure
    (`G_A * G_B * G_A` & `G_B * G_A * G_B`), and Single-Step Reduction of `B1_CASE4_C1_NONBALANCED_V2` -/

section Case4Alt3AndReduction

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Column-`col` uniform Bob ray predicate: every row `r` of `W` on column `col` is supported
exclusively on a single computational Bob ket `|c⟩_B`. -/
def UniformRayB (W : Circuit B) (col : Bus B) : Prop :=
  ∃ c : Qubit, ∀ (r : Bus B) (a p q : Qubit), case4Block W r col (a, 1 - c) (p, q) = 0

omit [Nonempty B] in
/-- **Explicit Hadamard Bridge `UniformRayB → FullRotatedEquatorB`:**
Every `UniformRayB W col` column satisfies `FullRotatedEquatorB (W (ω ⊗ |col⟩⟨col|) Wᴴ)` with the
explicit unitary Hadamard matrix `UB = (1 / √2) • !![1, 1; 1, -1]`. -/
theorem b1_case4_uniformRayB_fullEq
    (ω : CMatrix Path Path) (W : Circuit B) (col : Bus B) (hU : UniformRayB W col) :
    FullRotatedEquatorB (W * (ω ⊗ₖ matUnit col col) * Wᴴ) := by
  obtain ⟨c, hc⟩ := hU
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs2_sq : s2 * s2 = 2 := by
    dsimp only [s2]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hs2_ne : s2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hs2_sq; norm_num at hs2_sq
  have hs2_star : star s2 = s2 := by
    dsimp only [s2]; exact Complex.conj_ofReal _
  let invS : ℂ := s2⁻¹
  have hInv_star : star invS = invS := by
    dsimp only [invS]; rw [star_inv₀, hs2_star]
  have hInv_sq : invS * invS = (2 : ℂ)⁻¹ := by
    dsimp only [invS]; rw [← mul_inv, hs2_sq]
  let UB : CMatrix Qubit Qubit := invS • !![1, 1; 1, -1]
  have hUB_herm : UBᴴ = UB := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [UB, Matrix.conjTranspose_apply, hInv_star]
  have hUB_sq : UB * UB = 1 := by
    ext i j
    rcases qubit_cases_s2 i with rfl | rfl <;> rcases qubit_cases_s2 j with rfl | rfl <;>
      (simp only [UB, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one];
       try (simp only [↓reduceIte, Fin.zero_ne_one, one_ne_zero]);
       try (calc invS * 1 * (invS * 1) + invS * 1 * (invS * 1) = 2 * (invS * invS) := by ring
             _ = 1 := by rw [hInv_sq]; norm_num);
       try (calc invS * 1 * (invS * 1) + invS * -1 * (invS * -1) = 2 * (invS * invS) := by ring
             _ = 1 := by rw [hInv_sq]; norm_num);
       try ring)
  have hUB1 : UBᴴ * UB = 1 := by rw [hUB_herm]; exact hUB_sq
  have hUB2 : UB * UBᴴ = 1 := by rw [hUB_herm]; exact hUB_sq
  refine ⟨UB, hUB1, hUB2, fun r1 r2 a1 a2 => ?_⟩
  have hBlk (p q : Path) :
      case4Block (W * (ω ⊗ₖ matUnit col col) * Wᴴ) r1 r2 p q =
        (case4Block W r1 col * ω * (case4Block W r2 col)ᴴ) p q := by
    simp only [case4Block, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      matUnit]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single col]
    · congr 1
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single col]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ col)).elim
    · intro k _ hk
      have hZ : (∑ x : Whole (Bus B),
          W (p, r1) x * (ω x.1 y * if x.2 = col ∧ k = col then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [hk]
      rw [hZ, zero_mul]
    · intro h; exact (h (Finset.mem_univ col)).elim
  have hZeroL (b1 b2 : Qubit) (hb : b1 = 1 - c) :
      case4Block (W * (ω ⊗ₖ matUnit col col) * Wᴴ) r1 r2 (a1, b1) (a2, b2) = 0 := by
    rw [hBlk]; subst hb
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hZ : (∑ x : Path, case4Block W r1 col (a1, 1 - c) x * ω x y) = 0 :=
      Finset.sum_eq_zero fun ⟨p, q⟩ _ => by rw [hc r1 a1 p q, zero_mul]
    rw [hZ, zero_mul]
  have hZeroR (b1 b2 : Qubit) (hb : b2 = 1 - c) :
      case4Block (W * (ω ⊗ₖ matUnit col col) * Wᴴ) r1 r2 (a1, b1) (a2, b2) = 0 := by
    rw [hBlk]; subst hb
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun ⟨p, q⟩ _ => ?_
    rw [hc r2 a2 p q, star_zero, mul_zero]
  have hRot (b : Qubit) :
      (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) *
        case4Block (W * (ω ⊗ₖ matUnit col col) * Wᴴ) r1 r2 *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ UB)ᴴ) (a1, b) (a2, b) =
      ∑ d1 : Qubit, ∑ d2 : Qubit, UB b d1 *
        case4Block (W * (ω ⊗ₖ matUnit col col) * Wᴴ) r1 r2 (a1, d1) (a2, d2) *
        star (UB b d2) := by
    rcases qubit_cases_s2 a1 with rfl | rfl <;> rcases qubit_cases_s2 a2 with rfl | rfl <;>
      (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two];
       simp; try ring)
  rw [hRot 0, hRot 1]
  rcases qubit_cases_s2 c with rfl | rfl
  · have h10 : (1 - (0 : Qubit) : Qubit) = 1 := by decide
    simp only [Fin.sum_univ_two, hZeroL 1 0 h10, hZeroL 1 1 h10, hZeroR 0 1 h10]
    simp [UB]
  · have h11 : (1 - (1 : Qubit) : Qubit) = 0 := by decide
    simp only [Fin.sum_univ_two, hZeroL 0 0 h11, hZeroL 0 1 h11, hZeroR 1 0 h11]
    simp [UB]

/-! ### Closed-Form Bob-Equator Rotation Lemma for `V0 L_0 V0ᴴ = V1 L_0 V1ᴴ` (`ω(00,01) ≠ 0`) -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma exists_UB_of_comm_nonbal_L0
    (ω : CMatrix Path Path) (hHerm : ω.IsHermitian)
    (hEqA : EquatorA ω) (hEqB : EquatorB ω)
    (hL0_nb : ω (0, 0) (0, 1) ≠ 0)
    (V0 V1 : CMatrix Qubit Qubit)
    (hV0_1 : V0ᴴ * V0 = 1) (hV0_2 : V0 * V0ᴴ = 1)
    (hV1_1 : V1ᴴ * V1 = 1) (hV1_2 : V1 * V1ᴴ = 1)
    (hComm : V0 * aliceBlock00 ω * V0ᴴ = V1 * aliceBlock00 ω * V1ᴴ) :
    ∃ UB : CMatrix Qubit Qubit, UBᴴ * UB = 1 ∧ UB * UBᴴ = 1 ∧
      (∀ (p q : Qubit),
        let Vp := if p = 0 then V0 else V1
        let Vq := if q = 0 then V0 else V1
        let Lpq : CMatrix Qubit Qubit := fun b1 b2 => ω (p, b1) (q, b2)
        ((UB * Vp) * Lpq * (UB * Vq)ᴴ) 0 0 = ((UB * Vp) * Lpq * (UB * Vq)ᴴ) 1 1) := by
  -- Let `W := V0ᴴ * V1` (unitary commuting with `L_0 = !![d, z; star z, d]`, `z = ω(0,0;0,1) ≠ 0`).
  -- Diagonalize `L_0` by `Q = (1/√2) !![1, 1; star ζ, -star ζ]` where `ζ = z / |z|` (`|ζ| = 1`)!
  let z : ℂ := ω (0, 0) (0, 1)
  have hz : z ≠ 0 := hL0_nb
  let az : ℝ := ‖z‖
  have haz_pos : 0 < az := norm_pos_iff.mpr hz
  have haz_ne : (az : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr haz_pos.ne'
  let ζ : ℂ := z / (az : ℂ)
  have hζ_unit : star ζ * ζ = 1 := by
    have hnorm : star z * z = (az : ℂ) * (az : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [az, sq]
    dsimp only [ζ]
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp [haz_ne]
    simpa [Complex.star_def, sq] using hnorm
  have hζ_mul : ζ * star ζ = 1 := by simpa [mul_comm] using hζ_unit
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs2_sq : s2 * s2 = 2 := by
    dsimp only [s2]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2_star : star s2 = s2 := Complex.conj_ofReal _
  let invS : ℂ := s2⁻¹
  have hInv_star : star invS = invS := by dsimp only [invS]; rw [star_inv₀, hs2_star]
  have hInv_sq : invS * invS = (2 : ℂ)⁻¹ := by dsimp only [invS]; rw [← mul_inv, hs2_sq]
  let Q : CMatrix Qubit Qubit := invS • !![1, 1; star ζ, -star ζ]
  have hQ1 : Qᴴ * Q = 1 := by
    ext i j
    rcases qubit_cases_s2 i with rfl | rfl <;> rcases qubit_cases_s2 j with rfl | rfl <;>
      (simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_neg,
        star_one, star_star, hInv_star];
       simp only [↓reduceIte, Fin.zero_ne_one, one_ne_zero, mul_one])
    · calc invS * invS + invS * ζ * (invS * star ζ)
          = (invS * invS) * (1 + ζ * star ζ) := by ring
        _ = 1 := by rw [hζ_mul, hInv_sq]; norm_num
    · calc invS * invS + invS * ζ * (invS * -star ζ)
          = (invS * invS) * (1 - ζ * star ζ) := by ring
        _ = 0 := by rw [hζ_mul]; ring
    · calc invS * invS + invS * -ζ * (invS * star ζ)
          = (invS * invS) * (1 - ζ * star ζ) := by ring
        _ = 0 := by rw [hζ_mul]; ring
    · calc invS * invS + invS * -ζ * (invS * -star ζ)
          = (invS * invS) * (1 + ζ * star ζ) := by ring
        _ = 1 := by rw [hζ_mul, hInv_sq]; norm_num
  have hQ2 : Q * Qᴴ = 1 := by
    ext i j
    rcases qubit_cases_s2 i with rfl | rfl <;> rcases qubit_cases_s2 j with rfl | rfl <;>
      (simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_neg,
        star_one, star_star, hInv_star];
       simp only [↓reduceIte, Fin.zero_ne_one, one_ne_zero, mul_one])
    · calc invS * invS + invS * invS = 2 * (invS * invS) := by ring
        _ = 1 := by rw [hInv_sq]; norm_num
    · ring
    · ring
    · calc invS * star ζ * (invS * ζ) + invS * -star ζ * (invS * -ζ)
          = 2 * (invS * invS) * (star ζ * ζ) := by ring
        _ = 1 := by rw [hInv_sq, hζ_unit]; norm_num
  -- Compute `W := V0ᴴ * V1` and `WQ := Qᴴ * W * Q`!
  let W : CMatrix Qubit Qubit := V0ᴴ * V1
  have hW1 : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc V1ᴴ * V0 * (V0ᴴ * V1) = V1ᴴ * (V0 * V0ᴴ) * V1 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV0_2, Matrix.mul_one, hV1_1]
  have hW2 : W * Wᴴ = 1 := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc V0ᴴ * V1 * (V1ᴴ * V0) = V0ᴴ * (V1 * V1ᴴ) * V0 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV1_2, Matrix.mul_one, hV0_1]
  have hW_comm : W * aliceBlock00 ω = aliceBlock00 ω * W := by
    have h1 : V0ᴴ * (V0 * aliceBlock00 ω * V0ᴴ) * V1 = V0ᴴ * (V1 * aliceBlock00 ω * V1ᴴ) * V1 := by
      rw [hComm]
    calc W * aliceBlock00 ω
        = V0ᴴ * (V1 * aliceBlock00 ω * V1ᴴ) * V1 := by
            simp only [W, Matrix.mul_assoc, hV1_1, Matrix.mul_one]
      _ = V0ᴴ * (V0 * aliceBlock00 ω * V0ᴴ) * V1 := h1.symm
      _ = (V0ᴴ * V0) * (aliceBlock00 ω * (V0ᴴ * V1)) := by simp only [Matrix.mul_assoc]
      _ = aliceBlock00 ω * W := by rw [hV0_1, Matrix.one_mul]
  -- In `Q`-basis, `Qᴴ * aliceBlock00 ω * Q = diag(d + az, d - az)`!
  have hL0_11 : ω (0, 1) (0, 1) = ω (0, 0) (0, 0) := (hEqB 0 0).symm
  have hL0_10 : ω (0, 1) (0, 0) = star z := by
    have h := congrFun (congrFun hHerm (0, 1)) (0, 0)
    simpa [Matrix.conjTranspose_apply, z] using h.symm
  have hL0_Q : Qᴴ * aliceBlock00 ω * Q = Matrix.diagonal ![ω (0, 0) (0, 0) + (az : ℂ), ω (0, 0) (0, 0) - (az : ℂ)] := by
    have hz_eq : ω (0, 0) (0, 1) = (az : ℂ) * ζ := by dsimp only [ζ, z]; field_simp [haz_ne]
    have hzs_eq : star z = (az : ℂ) * star ζ := by
      have h0 : z = (az : ℂ) * ζ := hz_eq
      rw [h0, star_mul', Complex.star_def, Complex.conj_ofReal]
    ext i j
    rcases qubit_cases_s2 i with rfl | rfl <;> rcases qubit_cases_s2 j with rfl | rfl <;>
      (simp only [Q, aliceBlock00, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_neg,
        star_one, star_star, hInv_star, hL0_11, hL0_10, ↓reduceIte, Fin.zero_ne_one, one_ne_zero,
        mul_one];
       rw [hzs_eq, hz_eq])
    · calc (invS * ω (0, 0) (0, 0) + invS * ζ * ((az : ℂ) * star ζ)) * invS +
            (invS * ((az : ℂ) * ζ) + invS * ζ * ω (0, 0) (0, 0)) * (invS * star ζ)
          = 2 * (invS * invS) * (ω (0, 0) (0, 0) * ((1 + ζ * star ζ) / 2) + (az : ℂ) * (ζ * star ζ)) := by ring
        _ = ω (0, 0) (0, 0) + (az : ℂ) := by rw [hζ_mul, hInv_sq]; norm_num
    · calc (invS * ω (0, 0) (0, 0) + invS * ζ * ((az : ℂ) * star ζ)) * invS +
            (invS * ((az : ℂ) * ζ) + invS * ζ * ω (0, 0) (0, 0)) * (invS * -star ζ)
          = (invS * invS) * (ω (0, 0) (0, 0) * (1 - ζ * star ζ) + (az : ℂ) * (ζ * star ζ - ζ * star ζ)) := by ring
        _ = 0 := by rw [hζ_mul]; ring
    · calc (invS * ω (0, 0) (0, 0) + invS * -ζ * ((az : ℂ) * star ζ)) * invS +
            (invS * ((az : ℂ) * ζ) + invS * -ζ * ω (0, 0) (0, 0)) * (invS * star ζ)
          = (invS * invS) * (ω (0, 0) (0, 0) * (1 - ζ * star ζ) + (az : ℂ) * (ζ * star ζ - ζ * star ζ)) := by ring
        _ = 0 := by rw [hζ_mul]; ring
    · calc (invS * ω (0, 0) (0, 0) + invS * -ζ * ((az : ℂ) * star ζ)) * invS +
            (invS * ((az : ℂ) * ζ) + invS * -ζ * ω (0, 0) (0, 0)) * (invS * -star ζ)
          = 2 * (invS * invS) * (ω (0, 0) (0, 0) * ((1 + ζ * star ζ) / 2) - (az : ℂ) * (ζ * star ζ)) := by ring
        _ = ω (0, 0) (0, 0) - (az : ℂ) := by rw [hζ_mul, hInv_sq]; norm_num
  -- Therefore `WQ := Qᴴ * W * Q` commutes with `diag(d + az, d - az)`, so `WQ` is DIAGONAL!
  let WQ : CMatrix Qubit Qubit := Qᴴ * W * Q
  have hWQ_comm : WQ * Matrix.diagonal ![ω (0, 0) (0, 0) + (az : ℂ), ω (0, 0) (0, 0) - (az : ℂ)] =
      Matrix.diagonal ![ω (0, 0) (0, 0) + (az : ℂ), ω (0, 0) (0, 0) - (az : ℂ)] * WQ := by
    rw [← hL0_Q]
    calc WQ * (Qᴴ * aliceBlock00 ω * Q)
        = Qᴴ * W * (Q * Qᴴ) * aliceBlock00 ω * Q := by simp only [WQ, Matrix.mul_assoc]
      _ = Qᴴ * (W * aliceBlock00 ω) * Q := by rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Qᴴ * (aliceBlock00 ω * W) * Q := by rw [hW_comm]
      _ = Qᴴ * aliceBlock00 ω * (Q * Qᴴ) * W * Q := by rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Qᴴ * aliceBlock00 ω * Q) * WQ := by simp only [WQ, Matrix.mul_assoc]
  have hWQ_01 : WQ 0 1 = 0 := by
    have h := congrFun (congrFun hWQ_comm 0) 1
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.zero_ne_one,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    have h2 : (2 * (az : ℂ)) * WQ 0 1 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero haz_ne)
  have hWQ_10 : WQ 1 0 = 0 := by
    have h := congrFun (congrFun hWQ_comm 1) 0
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      one_ne_zero, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    have h2 : (2 * (az : ℂ)) * WQ 1 0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero haz_ne)
  have hWQ1 : WQᴴ * WQ = 1 := by
    simp only [WQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Qᴴ * (Wᴴ * Q) * (Qᴴ * W * Q)
        = Qᴴ * Wᴴ * (Q * Qᴴ) * W * Q := by simp only [Matrix.mul_assoc]
      _ = Qᴴ * (Wᴴ * W) * Q := by rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW1, Matrix.mul_one, hQ1]
  let α : ℂ := WQ 0 0
  let β : ℂ := WQ 1 1
  have hα_u : star α * α = 1 := by
    have h := congrFun (congrFun hWQ1 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hWQ_10, α] using h
  have hβ_u : star β * β = 1 := by
    have h := congrFun (congrFun hWQ1 1) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hWQ_01, β] using h
  -- Pick unit-modulus `μ` with `μ^2 = α * star β` (using `Complex.exp (I * arg / 2)`)!
  let r : ℂ := α * star β
  have hr_u : star r * r = 1 := by
    calc star (α * star β) * (α * star β)
        = (star α * α) * (star β * β) := by simp [star_mul']; ring
      _ = 1 := by rw [hα_u, hβ_u, mul_one]
  have hr_norm : ‖r‖ = 1 := by
    have hns : Complex.normSq r = 1 := by
      have := congrArg Complex.re hr_u
      simpa [mul_comm, Complex.star_def, Complex.mul_conj] using this
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have : r.re ^ 2 + r.im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using hns
    rw [this, Real.sqrt_one]
  let θ : ℝ := Complex.arg r / 2
  let μ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hμ_u : star μ * μ = 1 := by
    have hS : star μ = Complex.exp (-(Complex.I * (θ : ℂ))) := by
      dsimp only [μ]
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring_nf
    rw [hS, ← Complex.exp_add]
    simp
  have hμ_sq : μ * μ = r := by
    dsimp only [μ, θ]
    rw [← Complex.exp_add]
    have hArg : Complex.I * ((Complex.arg r / 2 : ℝ) : ℂ) +
        Complex.I * ((Complex.arg r / 2 : ℝ) : ℂ) = (Complex.arg r : ℂ) * Complex.I := by
      push_cast; ring
    rw [hArg]
    have h := Complex.norm_mul_exp_arg_mul_I r
    rw [hr_norm, Complex.ofReal_one, one_mul] at h
    exact h
  -- Now construct `Hμ := invS • !![1, μ; 1, -μ]` (unitary! Satisfies `Hμᴴ * Z * Hμ = !![0, μ; star μ, 0]`!)
  -- and set `UB := Hμ * Qᴴ * V0ᴴ`!
  let Hμ : CMatrix Qubit Qubit := invS • !![1, μ; 1, -μ]
  have hHμ1 : Hμᴴ * Hμ = 1 := by
    ext i j
    rcases qubit_cases_s2 i with rfl | rfl <;> rcases qubit_cases_s2 j with rfl | rfl <;>
      (simp only [Hμ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_neg,
        star_one, hInv_star, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, mul_one])
    · calc invS * invS + invS * invS = 2 * (invS * invS) := by ring
        _ = 1 := by rw [hInv_sq]; norm_num
    · ring
    · ring
    · calc invS * star μ * (invS * μ) + invS * -star μ * (invS * -μ)
          = 2 * (invS * invS) * (star μ * μ) := by ring
        _ = 1 := by rw [hInv_sq, hμ_u]; norm_num
  have hHμ2 : Hμ * Hμᴴ = 1 := by
    have hμ_mul : μ * star μ = 1 := by simpa [mul_comm] using hμ_u
    ext i j
    rcases qubit_cases_s2 i with rfl | rfl <;> rcases qubit_cases_s2 j with rfl | rfl <;>
      (simp only [Hμ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_neg,
        star_one, hInv_star, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, mul_one])
    · calc invS * invS + invS * μ * (invS * star μ)
          = (invS * invS) * (1 + μ * star μ) := by ring
        _ = 1 := by rw [hμ_mul, hInv_sq]; norm_num
    · calc invS * invS + invS * μ * (invS * -star μ)
          = (invS * invS) * (1 - μ * star μ) := by ring
        _ = 0 := by rw [hμ_mul]; ring
    · calc invS * invS + invS * -μ * (invS * star μ)
          = (invS * invS) * (1 - μ * star μ) := by ring
        _ = 0 := by rw [hμ_mul]; ring
    · calc invS * invS + invS * -μ * (invS * -star μ)
          = (invS * invS) * (1 + μ * star μ) := by ring
        _ = 1 := by rw [hμ_mul, hInv_sq]; norm_num
  let UB : CMatrix Qubit Qubit := Hμ * Qᴴ * V0ᴴ
  have hUB1 : UBᴴ * UB = 1 := by
    simp only [UB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc V0 * (Q * Hμᴴ) * (Hμ * Qᴴ * V0ᴴ)
        = V0 * Q * (Hμᴴ * Hμ) * Qᴴ * V0ᴴ := by simp only [Matrix.mul_assoc]
      _ = V0 * (Q * Qᴴ) * V0ᴴ := by rw [hHμ1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ2, Matrix.mul_one, hV0_2]
  have hUB2 : UB * UBᴴ = 1 := by
    simp only [UB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Hμ * Qᴴ * V0ᴴ * (V0 * (Q * Hμᴴ))
        = Hμ * Qᴴ * (V0ᴴ * V0) * Q * Hμᴴ := by simp only [Matrix.mul_assoc]
      _ = Hμ * (Qᴴ * Q) * Hμᴴ := by rw [hV0_1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ1, Matrix.mul_one, hHμ2]
  refine ⟨UB, hUB1, hUB2, fun p q => ?_⟩
  have hUB_V0 : UB * V0 = Hμ * Qᴴ := by
    calc Hμ * Qᴴ * V0ᴴ * V0 = Hμ * Qᴴ * (V0ᴴ * V0) := by simp only [Matrix.mul_assoc]
      _ = Hμ * Qᴴ := by rw [hV0_1, Matrix.mul_one]
  have hUB_V1 : UB * V1 = Hμ * WQ * Qᴴ := by
    calc Hμ * Qᴴ * V0ᴴ * V1 = Hμ * Qᴴ * W := by simp only [W, Matrix.mul_assoc]
      _ = Hμ * (Qᴴ * W * (Q * Qᴴ)) := by rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Hμ * WQ * Qᴴ := by simp only [WQ, Matrix.mul_assoc]
  have hM_skew (p' q' : Qubit) :
      let Lpq : CMatrix Qubit Qubit := fun b1 b2 => ω (p', b1) (q', b2)
      (Qᴴ * Lpq * Q) 0 1 + (Qᴴ * Lpq * Q) 1 0 = 0 := by
    intro Lpq
    have hEq := hEqB p' q'
    simp only [Q, Lpq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, star_mul', star_neg, star_one, star_star, hInv_star, mul_one]
    calc (invS * ω (p', 0) (q', 0) + invS * ζ * ω (p', 1) (q', 0)) * invS +
          (invS * ω (p', 0) (q', 1) + invS * ζ * ω (p', 1) (q', 1)) * (invS * -star ζ) +
          ((invS * ω (p', 0) (q', 0) + invS * -ζ * ω (p', 1) (q', 0)) * invS +
          (invS * ω (p', 0) (q', 1) + invS * -ζ * ω (p', 1) (q', 1)) * (invS * star ζ))
        = 2 * (invS * invS) * (ω (p', 0) (q', 0) - ω (p', 1) (q', 1) * (ζ * star ζ)) := by ring
      _ = 0 := by rw [hζ_mul, hEq]; ring
  have hHμ_diff (N : CMatrix Qubit Qubit) :
      (Hμ * N * Hμᴴ) 0 0 - (Hμ * N * Hμᴴ) 1 1 =
        (2 * (invS * invS)) * (star μ * N 0 1 + μ * N 1 0) := by
    simp only [Hμ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, star_mul', star_neg, star_one, hInv_star, mul_one]
    ring
  apply sub_eq_zero.mp
  rcases qubit_cases_s2 p with rfl | rfl <;> rcases qubit_cases_s2 q with rfl | rfl
  · -- (0, 0)
    let L00 : CMatrix Qubit Qubit := fun b1 b2 => ω (0, b1) (0, b2)
    change ((UB * V0) * L00 * (UB * V0)ᴴ) 0 0 - ((UB * V0) * L00 * (UB * V0)ᴴ) 1 1 = 0
    rw [hUB_V0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hAssoc : Hμ * Qᴴ * L00 * (Q * Hμᴴ) = Hμ * (Qᴴ * aliceBlock00 ω * Q) * Hμᴴ := by
      have hEqL : L00 = aliceBlock00 ω := rfl
      rw [hEqL]; simp only [Matrix.mul_assoc]
    rw [hAssoc, hHμ_diff, hL0_Q]
    simp
  · -- (0, 1)
    let L01 : CMatrix Qubit Qubit := fun b1 b2 => ω (0, b1) (1, b2)
    change ((UB * V0) * L01 * (UB * V1)ᴴ) 0 0 - ((UB * V0) * L01 * (UB * V1)ᴴ) 1 1 = 0
    rw [hUB_V0, hUB_V1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    let M01 : CMatrix Qubit Qubit := Qᴴ * L01 * Q
    have hAssoc : Hμ * Qᴴ * L01 * (Q * (WQᴴ * Hμᴴ)) = Hμ * (M01 * WQᴴ) * Hμᴴ := by
      simp only [M01, Matrix.mul_assoc]
    rw [hAssoc, hHμ_diff]
    have hN01 : (M01 * WQᴴ) 0 1 = M01 0 1 * star β := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hWQ_10, β]
    have hN10 : (M01 * WQᴴ) 1 0 = M01 1 0 * star α := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hWQ_01, α]
    rw [hN01, hN10]
    have hSk : M01 1 0 = -M01 0 1 := by linear_combination hM_skew 0 1
    rw [hSk]
    have hμ_ne : μ ≠ 0 := phase_ne_zero_s2 hμ_u
    have hC : star μ * star β - μ * star α = 0 := by
      have h1 : μ * (star μ * star β - μ * star α) = 0 := by
        calc μ * (star μ * star β - μ * star α)
            = (star μ * μ) * star β - (μ * μ) * star α := by ring
          _ = star β - (α * star β) * star α := by rw [hμ_u, hμ_sq, one_mul]
          _ = star β - (star α * α) * star β := by ring
          _ = 0 := by rw [hα_u]; ring
      exact (mul_eq_zero.mp h1).resolve_left hμ_ne
    calc (2 * (invS * invS)) * (star μ * (M01 0 1 * star β) + μ * (-M01 0 1 * star α))
        = (2 * (invS * invS)) * M01 0 1 * (star μ * star β - μ * star α) := by ring
      _ = 0 := by rw [hC, mul_zero]
  · -- (1, 0)
    let L10 : CMatrix Qubit Qubit := fun b1 b2 => ω (1, b1) (0, b2)
    change ((UB * V1) * L10 * (UB * V0)ᴴ) 0 0 - ((UB * V1) * L10 * (UB * V0)ᴴ) 1 1 = 0
    rw [hUB_V0, hUB_V1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    let M10 : CMatrix Qubit Qubit := Qᴴ * L10 * Q
    have hAssoc : Hμ * WQ * Qᴴ * L10 * (Q * Hμᴴ) = Hμ * (WQ * M10) * Hμᴴ := by
      simp only [M10, Matrix.mul_assoc]
    rw [hAssoc, hHμ_diff]
    have hN01 : (WQ * M10) 0 1 = α * M10 0 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hWQ_01, α]
    have hN10 : (WQ * M10) 1 0 = β * M10 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hWQ_10, β]
    rw [hN01, hN10]
    have hSk : M10 1 0 = -M10 0 1 := by linear_combination hM_skew 1 0
    rw [hSk]
    have hμ_ne : μ ≠ 0 := phase_ne_zero_s2 hμ_u
    have hC : star μ * α - μ * β = 0 := by
      have h1 : μ * (star μ * α - μ * β) = 0 := by
        calc μ * (star μ * α - μ * β)
            = (star μ * μ) * α - (μ * μ) * β := by ring
          _ = α - (α * star β) * β := by rw [hμ_u, hμ_sq, one_mul]
          _ = α - α * (star β * β) := by ring
          _ = 0 := by rw [hβ_u]; ring
      exact (mul_eq_zero.mp h1).resolve_left hμ_ne
    calc (2 * (invS * invS)) * (star μ * (α * M10 0 1) + μ * (β * -M10 0 1))
        = (2 * (invS * invS)) * M10 0 1 * (star μ * α - μ * β) := by ring
      _ = 0 := by rw [hC, mul_zero]
  · -- (1, 1)
    let L11 : CMatrix Qubit Qubit := fun b1 b2 => ω (1, b1) (1, b2)
    change ((UB * V1) * L11 * (UB * V1)ᴴ) 0 0 - ((UB * V1) * L11 * (UB * V1)ᴴ) 1 1 = 0
    rw [hUB_V1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have hL11 : L11 = aliceBlock00 ω := by ext b1 b2; exact (hEqA b1 b2).symm
    have hAssoc : Hμ * WQ * Qᴴ * L11 * (Q * (WQᴴ * Hμᴴ)) =
        Hμ * (WQ * (Qᴴ * aliceBlock00 ω * Q) * WQᴴ) * Hμᴴ := by
      rw [hL11]; simp only [Matrix.mul_assoc]
    rw [hAssoc, hHμ_diff, hL0_Q]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      hWQ_01, hWQ_10]

omit [DecidableEq B] [Nonempty B] in
private lemma case4Block_mul_s2 (U V : Circuit B) (r m : Bus B) :
    case4Block (U * V) r m = ∑ k : Bus B, case4Block U r k * case4Block V k m := by
  ext p q
  simp only [case4Block, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
  rw [Finset.sum_comm]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma case4Block_localLiftA_s2 (g : SiteGate B) (r m : Bus B) (a b p q : Qubit) :
    case4Block (localLiftA g) r m (a, b) (p, q) =
      if b = q then g (a, r) (p, m) else 0 := by
  simp [case4Block, localLiftA, agLayout, Matrix.kroneckerMap_apply, Matrix.one_apply]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma case4Block_localLiftB_s2 (h : SiteGate B) (r m : Bus B) (a b p q : Qubit) :
    case4Block (localLiftB h) r m (a, b) (p, q) =
      if a = p then h (b, r) (q, m) else 0 := by
  simp [case4Block, localLiftB, bgLayout, Matrix.kroneckerMap_apply, Matrix.one_apply]

private lemma fullRotEqB_of_hB_gA
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx.ω.matrix) (hEqB : EquatorB ctx.ω.matrix)
    (hL0_nb : ctx.ω.matrix (0, 0) (0, 1) ≠ 0)
    (hGenA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (hGenB : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    (g1 : SiteGate B) (hg1 : localLiftA g1 ∈ ctx.G)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G)
    (col : Bus B) :
    FullRotatedEquatorB ((localLiftB h * localLiftA g1) *
      (ctx.ω.matrix ⊗ₖ matUnit col col) * (localLiftB h * localLiftA g1)ᴴ) := by
  let W : Circuit B := localLiftB h * localLiftA g1
  have hW : W ∈ ctx.G := ctx.hG_mul _ hh _ hg1
  have hW_blk (r m : Bus B) (a b p q : Qubit) :
      case4Block W r m (a, b) (p, q) = ∑ k : Bus B, h (b, r) (q, k) * g1 (a, k) (p, m) := by
    rw [case4Block_mul_s2]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single q]
      · simp [case4Block_localLiftB_s2, case4Block_localLiftA_s2]
      · intro b' _ hb'; simp [case4Block_localLiftA_s2, hb']
      · intro hm; exact (hm (Finset.mem_univ q)).elim
    · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ => by simp [case4Block_localLiftB_s2, Ne.symm ha']
    · intro hm; exact (hm (Finset.mem_univ a)).elim
  obtain ⟨isMA, hMA, hAA⟩ := hGenA g1 hg1
  obtain ⟨isMB, hMB, hAB⟩ := hGenB h hh
  by_cases hColA : isMA col
  · -- Case 1: `g1` is `MonoA` on `col` (`col ↦ m`, unitary `U`)!
    obtain ⟨m, U, _, _, hgCol⟩ := hMA col hColA
    by_cases hmB : isMB m
    · -- Subcase 1a: `h` is `MonoB` on `m` (`m ↦ m'`, unitary `V`) → `supp = {m'}`!
      obtain ⟨m', V, hV1, hV2, hhCol⟩ := hMB m hmB
      refine ⟨Vᴴ, by simpa using hV2, by simpa using hV1, fun r1 r2 a1 a2 => ?_⟩
      have hColW (r : Bus B) (a b p q : Qubit) :
          case4Block W r col (a, b) (p, q) = if r = m' then V b q * U a p else 0 := by
        rw [hW_blk, Finset.sum_eq_single m]
        · rw [hgCol p a m, if_pos rfl, hhCol q b r]; split_ifs <;> simp
        · intro k _ hk; rw [hgCol p a k, if_neg hk, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ m)).elim
      have hX_blk (p q : Path) :
          case4Block (W * (ctx.ω.matrix ⊗ₖ matUnit col col) * Wᴴ) r1 r2 p q =
            (case4Block W r1 col * ctx.ω.matrix * (case4Block W r2 col)ᴴ) p q := by
        simp only [case4Block, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, matUnit]
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single col]
        · congr 1
          rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single col]
          · simp
          · intro k _ hk; simp [hk]
          · intro hm; exact (hm (Finset.mem_univ col)).elim
        · intro k _ hk
          have hZ : (∑ x : Whole (Bus B),
              W (p, r1) x * (ctx.ω.matrix x.1 y * if x.2 = col ∧ k = col then 1 else 0)) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [hk]
          rw [hZ, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ col)).elim
      by_cases h1 : r1 = m' ∧ r2 = m'
      · rcases h1 with ⟨hr1, hr2⟩
        rw [hr1, hr2]
        have hEqMat : case4Block W m' col = U ⊗ₖ V := by
          ext ⟨a, b⟩ ⟨p, q⟩; rw [hColW, if_pos rfl]; simp [Matrix.kroneckerMap_apply, mul_comm]
        have hXeq : case4Block (W * (ctx.ω.matrix ⊗ₖ matUnit col col) * Wᴴ) m' m' =
            (U ⊗ₖ V) * ctx.ω.matrix * (U ⊗ₖ V)ᴴ := by
          ext p q; have hB := hX_blk p q; rw [hr1, hr2, hEqMat] at hB; exact hB
        rw [hXeq]
        have hCancel : ((1 : CMatrix Qubit Qubit) ⊗ₖ Vᴴ) * ((U ⊗ₖ V) * ctx.ω.matrix * (U ⊗ₖ V)ᴴ) *
            ((1 : CMatrix Qubit Qubit) ⊗ₖ Vᴴ)ᴴ =
            (U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix * (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
          have hL : ((1 : CMatrix Qubit Qubit) ⊗ₖ Vᴴ) * (U ⊗ₖ V) = U ⊗ₖ (1 : CMatrix Qubit Qubit) := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hV1]
          have hR : (U ⊗ₖ V)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ Vᴴ)ᴴ =
              (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
            rw [← Matrix.conjTranspose_mul, hL]
          calc ((1 : CMatrix Qubit Qubit) ⊗ₖ Vᴴ) * ((U ⊗ₖ V) * ctx.ω.matrix * (U ⊗ₖ V)ᴴ) *
                ((1 : CMatrix Qubit Qubit) ⊗ₖ Vᴴ)ᴴ
              = (((1 : CMatrix Qubit Qubit) ⊗ₖ Vᴴ) * (U ⊗ₖ V)) * ctx.ω.matrix *
                  ((U ⊗ₖ V)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ Vᴴ)ᴴ) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hL, hR]
        rw [hCancel]
        have hEval (b : Qubit) :
            ((U ⊗ₖ (1 : CMatrix Qubit Qubit)) * ctx.ω.matrix *
              (U ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (a1, b) (a2, b) =
            ∑ p : Qubit, ∑ q : Qubit, U a1 p * ctx.ω.matrix (p, b) (q, b) * star (U a2 q) := by
          rcases qubit_cases_s2 b with rfl | rfl <;>
            (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
              Matrix.one_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
              ↓reduceIte, Fin.zero_ne_one, one_ne_zero, zero_mul, mul_zero, mul_one,
              add_zero, zero_add, star_zero];
             ring)
        rw [hEval 0, hEval 1]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [hEqB p q]
      · -- At least one of `r1, r2` is `≠ m'`, so the block is `0`!
        have hZero : case4Block (W * (ctx.ω.matrix ⊗ₖ matUnit col col) * Wᴴ) r1 r2 = 0 := by
          ext ⟨pa, pb⟩ ⟨qa, qb⟩
          rw [hX_blk]
          by_cases hr1 : r1 = m'
          · have hr2 : r2 ≠ m' := fun h2 => h1 ⟨hr1, h2⟩
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
            refine Finset.sum_eq_zero fun ⟨p, q⟩ _ => by rw [hColW r2 qa qb p q, if_neg hr2, star_zero, mul_zero]
          · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
            refine Finset.sum_eq_zero fun y _ => ?_
            have hZ : (∑ x : Path, case4Block W r1 col (pa, pb) x * ctx.ω.matrix x y) = 0 :=
              Finset.sum_eq_zero fun ⟨p, q⟩ _ => by rw [hColW r1 pa pb p q, if_neg hr1, zero_mul]
            rw [hZ, zero_mul]
        rw [hZero, Matrix.mul_zero, Matrix.zero_mul]
        simp
    · -- Subcase 1b: `h` splits `m` (color `sB`) → `UniformRayB(|sB⟩_B)`!
      obtain ⟨_, l0, l1, sB, a0, b0, _, _, _, _, _, _, _, _, _, _, hB0, hB1', _, _⟩ := hAB m hmB
      apply b1_case4_uniformRayB_fullEq
      refine ⟨sB, fun r a p q => ?_⟩
      have h1s : (1 - sB : Qubit) ≠ sB := by fin_cases sB <;> decide
      rw [hW_blk, Finset.sum_eq_single m]
      · rcases qubit_cases_s2 q with rfl | rfl
        · rw [hB0 (1 - sB) r, if_neg (by simp [h1s]), zero_mul]
        · rw [hB1' (1 - sB) r, if_neg (by simp [h1s]), zero_mul]
      · intro k _ hk; rw [hgCol p a k, if_neg hk, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
  · -- Case 2: `g1` splits `(col, col') ↦ (k0, k1)` (color `sA`)!
    obtain ⟨col', k0, k1, sA, α, β, γ, δ, _, hne_col, hk01, hα, hβ, hγ, hδ, hRel,
      hA0u, hA1u, hA0v, hA1v⟩ := hAA col hColA
    by_cases hk0B : isMB k0
    · -- Subcase 2a: `h` is `MonoB` on `k0` (`k0 ↦ m0`, unitary `V0`).
      -- By `b1_case4_splitB_not_monoB_on_A`, `h` MUST also be `MonoB` on `k1` (`k1 ↦ m1`, unitary `V1`)!
      obtain ⟨m0, V0, hV0_1, hV0_2, hh0⟩ := hMB k0 hk0B
      have hk1B : isMB k1 := by
        by_contra hk1not
        obtain ⟨_, l0, l1, sB, a0, b0, _, _, _, _, _, _, _, _, _, _, hB0, hB1', _, _⟩ := hAB k1 hk1not
        -- Swap `k0 ↔ k1` roles via `b1_case4_splitB_not_monoB_on_A` (`g1` splits `col` to `(k0, k1)`):
        -- Use `hA0u, hA1u, hA0v, hA1v` with `u = k1`, `w = k0` by reversing `0 ↔ 1` via `g1'`?
        -- Actually `b1_case4_splitB_not_monoB_on_A` takes `hB0u` on `u` and `hBw` on `w`,
        -- where `gA` has `(0, r0) -> u`, `(1, r0) -> w`! Here `g1` sends `(0, col) -> k0`, `(1, col) -> k1`,
        -- so to match `(u, w) = (k1, k0)`, compose `g1` on the right with `X ⊗ I`? No, just apply
        -- `b1_case4_splitB_not_monoB_on_A` directly by swapping `0 ↔ 1`?
        -- Even simpler: prove `False` directly in 10 lines from `hAnn (W)` on `E_{col, col'}` at
        -- `((sA, 1 - sB), (1 - sA, 1 - sB))`!
        have h1sA : (1 - sA : Qubit) ≠ sA := by fin_cases sA <;> decide
        have h1sB : (1 - sB : Qubit) ≠ sB := by fin_cases sB <;> decide
        have hRow_u (r : Bus B) (p q : Qubit) :
            case4Block W r col (sA, 1 - sB) (p, q) =
              if p = 0 ∧ r = m0 then V0 (1 - sB) q * α else 0 := by
          rw [hW_blk]
          rcases qubit_cases_s2 p with rfl | rfl
          · rw [Finset.sum_eq_single k0]
            · rw [hA0u sA k0, if_pos ⟨rfl, rfl⟩, hh0 q (1 - sB) r]
              by_cases hr : r = m0 <;> simp [hr]
            · intro k _ hk; rw [hA0u sA k, if_neg (by simp [hk]), mul_zero]
            · intro hm; exact (hm (Finset.mem_univ k0)).elim
          · simp only [one_ne_zero, false_and, ↓reduceIte]
            rw [Finset.sum_eq_single k1]
            · rcases qubit_cases_s2 q with rfl | rfl
              · rw [hB0 (1 - sB) r, if_neg (by simp [h1sB]), zero_mul]
              · rw [hB1' (1 - sB) r, if_neg (by simp [h1sB]), zero_mul]
            · intro k _ hk; rw [hA1u sA k, if_neg (by simp [hk]), mul_zero]
            · intro hm; exact (hm (Finset.mem_univ k1)).elim
        have hRow_v (r : Bus B) (p q : Qubit) :
            case4Block W r col' (1 - sA, 1 - sB) (p, q) =
              if p = 0 ∧ r = m0 then V0 (1 - sB) q * γ else 0 := by
          rw [hW_blk]
          rcases qubit_cases_s2 p with rfl | rfl
          · rw [Finset.sum_eq_single k0]
            · rw [hA0v (1 - sA) k0, if_pos ⟨h1sA, rfl⟩, hh0 q (1 - sB) r]
              by_cases hr : r = m0 <;> simp [hr]
            · intro k _ hk; rw [hA0v (1 - sA) k, if_neg (by simp [hk]), mul_zero]
            · intro hm; exact (hm (Finset.mem_univ k0)).elim
          · simp only [one_ne_zero, false_and, ↓reduceIte]
            rw [Finset.sum_eq_single k1]
            · rcases qubit_cases_s2 q with rfl | rfl
              · rw [hB0 (1 - sB) r, if_neg (by simp [h1sB]), zero_mul]
              · rw [hB1' (1 - sB) r, if_neg (by simp [h1sB]), zero_mul]
            · intro k _ hk; rw [hA1v (1 - sA) k, if_neg (by simp [hk]), mul_zero]
            · intro hm; exact (hm (Finset.mem_univ k1)).elim
        have hMat := (ctx.hAnn W hW (matUnit col col') (hB1 col col' hne_col.symm)).1
        rw [partialTraceRight_offdiag_s2] at hMat
        have hEnt := congrFun (congrFun hMat (sA, 1 - sB)) (1 - sA, 1 - sB)
        simp only [Matrix.sum_apply, Matrix.zero_apply] at hEnt
        rw [Finset.sum_eq_single m0] at hEnt
        · let v : Qubit → ℂ := fun q => star (V0 (1 - sB) q)
          have hVal : (case4Block W m0 col * ctx.ω.matrix * (case4Block W m0 col')ᴴ) (sA, 1 - sB) (1 - sA, 1 - sB) =
              (α * star γ) * (star v ⬝ᵥ (aliceBlock00 ctx.ω.matrix).mulVec v) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
              Pi.star_apply, star_star, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
              Fin.sum_univ_two, hRow_u, hRow_v, aliceBlock00, v, ↓reduceIte, one_ne_zero,
              and_self, false_and, zero_mul, mul_zero, add_zero, star_zero, star_mul']
            ring
          rw [hVal] at hEnt
          have hPre : α * star γ ≠ 0 := mul_ne_zero (phase_ne_zero_s2 hα) (star_ne_zero.mpr (phase_ne_zero_s2 hγ))
          have hQ0 := (mul_eq_zero.mp hEnt).resolve_left hPre
          have hv_ne : v ≠ 0 := by
            intro hv0
            have hNorm := congrFun (congrFun hV0_2 (1 - sB)) (1 - sB)
            have h0 : V0 (1 - sB) 0 = 0 := by simpa [v] using congrArg star (congrFun hv0 0)
            have h1 : V0 (1 - sB) 1 = 0 := by simpa [v] using congrArg star (congrFun hv0 1)
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h0, h1] at hNorm
          exact (b1_case4_L0_posDef_of_ker ctx.ω hKer hEqA).dotProduct_mulVec_pos hv_ne |>.ne' hQ0
        · intro r _ hr
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          refine Finset.sum_eq_zero fun y _ => ?_
          have hZ : (∑ x : Path, case4Block W r col (sA, 1 - sB) x * ctx.ω.matrix x y) = 0 :=
            Finset.sum_eq_zero fun ⟨p, q⟩ _ => by rw [hRow_u r p q, if_neg (by simp [hr]), zero_mul]
          rw [hZ, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ m0)).elim
      obtain ⟨m1, V1, hV1_1, hV1_2, hh1⟩ := hMB k1 hk1B
      have hm01 : m0 ≠ m1 := by
        intro hm; subst hm
        have hhU := (localLiftB_unitary h (ctx.hG_unit _ hh).1).1
        have hSum (b : Qubit) : ∑ d : Qubit, star (V0 d 0) * V1 d b = 0 := by
          have hEq := congrFun (congrFun hhU (0, k0)) (b, k1)
          rw [Matrix.one_apply, if_neg (by intro he; exact hk01 (congrArg Prod.snd he))] at hEq
          rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm,
            Finset.sum_eq_single m0] at hEq
          · simpa [Matrix.conjTranspose_apply, hh0, hh1] using hEq
          · intro r _ hr; exact Finset.sum_eq_zero fun d _ => by simp [Matrix.conjTranspose_apply, hh0, hr]
          · intro hmem; exact (hmem (Finset.mem_univ m0)).elim
        have hNorm : ∑ d : Qubit, star (V0 d 0) * V0 d 0 = 1 := by
          have h0 := congrFun (congrFun hV0_1 0) 0
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h0
        have hContr : ∑ d : Qubit, star (V0 d 0) * V0 d 0 = 0 := by
          calc ∑ d : Qubit, star (V0 d 0) * V0 d 0
              = ∑ d : Qubit, star (V0 d 0) * (∑ e : Qubit, (1 : CMatrix Qubit Qubit) d e * V0 e 0) := by
                  refine Finset.sum_congr rfl fun d _ => ?_; simp [Matrix.one_apply]
            _ = ∑ d : Qubit, star (V0 d 0) * (∑ e : Qubit, (V1 * V1ᴴ) d e * V0 e 0) := by rw [hV1_2]
            _ = ∑ b : Qubit, (∑ d : Qubit, star (V0 d 0) * V1 d b) *
                  (∑ e : Qubit, star (V1 e b) * V0 e 0) := by
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
                  calc (∑ d : Qubit, ∑ e : Qubit, ∑ b : Qubit,
                          star (V0 d 0) * (V1 d b * star (V1 e b) * V0 e 0))
                      = ∑ d : Qubit, ∑ b : Qubit, ∑ e : Qubit,
                          star (V0 d 0) * V1 d b * (star (V1 e b) * V0 e 0) :=
                          Finset.sum_congr rfl fun d _ => by
                            rw [Finset.sum_comm]
                            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
                    _ = ∑ b : Qubit, ∑ d : Qubit, ∑ e : Qubit,
                          star (V0 d 0) * V1 d b * (star (V1 e b) * V0 e 0) := Finset.sum_comm
                    _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_comm
            _ = 0 := by simp_rw [hSum, zero_mul, Finset.sum_const_zero]
        rw [hNorm] at hContr; exact one_ne_zero hContr
      have h1sA : (1 - sA : Qubit) ≠ sA := by fin_cases sA <;> decide
      have hColW_u (r : Bus B) (a b p q : Qubit) :
          case4Block W r col (a, b) (p, q) =
            if a = sA then
              (if p = 0 then (if r = m0 then V0 b q * α else 0)
               else (if r = m1 then V1 b q * β else 0))
            else 0 := by
        rw [hW_blk]
        rcases qubit_cases_s2 p with rfl | rfl
        · rw [Finset.sum_eq_single k0]
          · rw [hA0u a k0, hh0 q b r]
            by_cases ha : a = sA <;> by_cases hr : r = m0 <;> simp [ha, hr]
          · intro k _ hk; rw [hA0u a k, if_neg (by simp [hk]), mul_zero]
          · intro hm; exact (hm (Finset.mem_univ k0)).elim
        · rw [Finset.sum_eq_single k1]
          · rw [hA1u a k1, hh1 q b r]
            by_cases ha : a = sA <;> by_cases hr : r = m1 <;> simp [ha, hr]
          · intro k _ hk; rw [hA1u a k, if_neg (by simp [hk]), mul_zero]
          · intro hm; exact (hm (Finset.mem_univ k1)).elim
      have hColW_v (r : Bus B) (a b p q : Qubit) :
          case4Block W r col' (a, b) (p, q) =
            if a = 1 - sA then
              (if p = 0 then (if r = m0 then V0 b q * γ else 0)
               else (if r = m1 then V1 b q * δ else 0))
            else 0 := by
        have hne_iff : ∀ a : Qubit, a ≠ sA ↔ a = 1 - sA := fun a => by fin_cases sA <;> fin_cases a <;> decide
        rw [hW_blk]
        rcases qubit_cases_s2 p with rfl | rfl
        · rw [Finset.sum_eq_single k0]
          · rw [hA0v a k0, hh0 q b r]; simp only [hne_iff]
            by_cases ha : a = 1 - sA <;> by_cases hr : r = m0 <;> simp [ha, hr]
          · intro k _ hk; rw [hA0v a k, if_neg (by simp [hk]), mul_zero]
          · intro hm; exact (hm (Finset.mem_univ k0)).elim
        · rw [Finset.sum_eq_single k1]
          · rw [hA1v a k1, hh1 q b r]; simp only [hne_iff]
            by_cases ha : a = 1 - sA <;> by_cases hr : r = m1 <;> simp [ha, hr]
          · intro k _ hk; rw [hA1v a k, if_neg (by simp [hk]), mul_zero]
          · intro hm; exact (hm (Finset.mem_univ k1)).elim
      have hOpp : β * star δ = -(α * star γ) := by
        have hg1' : γ * star γ = 1 := by simpa [mul_comm] using hγ
        have hd1' : δ * star δ = 1 := by simpa [mul_comm] using hδ
        have hz : α * star γ + β * star δ = 0 := by
          calc α * star γ + β * star δ
              = (α * δ + β * γ) * star γ * star δ := by
                  calc α * star γ + β * star δ
                      = α * star γ * (δ * star δ) + β * star δ * (γ * star γ) := by rw [hg1', hd1']; ring
                    _ = _ := by ring
            _ = 0 := by rw [hRel]; simp
        linear_combination hz
      have hComm : V0 * aliceBlock00 ctx.ω.matrix * V0ᴴ = V1 * aliceBlock00 ctx.ω.matrix * V1ᴴ := by
        have hMat := (ctx.hAnn W hW (matUnit col col') (hB1 col col' hne_col.symm)).1
        rw [partialTraceRight_offdiag_s2] at hMat
        ext b1 b2
        have hEnt := congrFun (congrFun hMat (sA, b1)) (1 - sA, b2)
        simp only [Matrix.sum_apply, Matrix.zero_apply] at hEnt
        have hSum2 : (∑ r : Bus B, (case4Block W r col * ctx.ω.matrix * (case4Block W r col')ᴴ)
            (sA, b1) (1 - sA, b2)) =
            (case4Block W m0 col * ctx.ω.matrix * (case4Block W m0 col')ᴴ) (sA, b1) (1 - sA, b2) +
            (case4Block W m1 col * ctx.ω.matrix * (case4Block W m1 col')ᴴ) (sA, b1) (1 - sA, b2) := by
          rw [← Finset.sum_subset (s₁ := {m0, m1}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hm01]
          · intro r _ hr
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
            refine Finset.sum_eq_zero fun y _ => ?_
            have hZ : (∑ x : Path, case4Block W r col (sA, b1) x * ctx.ω.matrix x y) = 0 :=
              Finset.sum_eq_zero fun ⟨p, q⟩ _ => by
                rw [hColW_u r sA b1 p q]; rcases qubit_cases_s2 p with rfl | rfl <;> simp [hr.1, hr.2]
            rw [hZ, zero_mul]
        rw [hSum2] at hEnt
        have hT0 : (case4Block W m0 col * ctx.ω.matrix * (case4Block W m0 col')ᴴ) (sA, b1) (1 - sA, b2) =
            (α * star γ) * (V0 * aliceBlock00 ctx.ω.matrix * V0ᴴ) b1 b2 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, aliceBlock00,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, hColW_u, hColW_v,
            hm01, ↓reduceIte, one_ne_zero, zero_mul, mul_zero, add_zero,
            star_zero, star_mul']
          ring
        have hT1 : (case4Block W m1 col * ctx.ω.matrix * (case4Block W m1 col')ᴴ) (sA, b1) (1 - sA, b2) =
            (β * star δ) * (V1 * aliceBlock00 ctx.ω.matrix * V1ᴴ) b1 b2 := by
          have hEq1 (q1 q2 : Qubit) : ctx.ω.matrix (1, q1) (1, q2) = ctx.ω.matrix (0, q1) (0, q2) :=
            (hEqA q1 q2).symm
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, aliceBlock00,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, hColW_u, hColW_v,
            hm01.symm, ↓reduceIte, one_ne_zero, zero_mul, mul_zero, add_zero, zero_add,
            star_zero, star_mul', hEq1]
          ring
        rw [hT0, hT1, hOpp] at hEnt
        have hFac : (α * star γ) * ((V0 * aliceBlock00 ctx.ω.matrix * V0ᴴ) b1 b2 -
            (V1 * aliceBlock00 ctx.ω.matrix * V1ᴴ) b1 b2) = 0 := by linear_combination hEnt
        have hPre : α * star γ ≠ 0 := mul_ne_zero (phase_ne_zero_s2 hα) (star_ne_zero.mpr (phase_ne_zero_s2 hγ))
        exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left hPre)
      -- Now apply our closed-form `exists_UB_of_comm_nonbal_L0`!
      obtain ⟨UB, hUB1, hUB2, hUB_eq⟩ := exists_UB_of_comm_nonbal_L0 ctx.ω.matrix
        ctx.ω.positive.isHermitian hEqA hEqB hL0_nb V0 V1 hV0_1 hV0_2 hV1_1 hV1_2 hComm
      refine ⟨UB, hUB1, hUB2, fun r1 r2 a1 a2 => ?_⟩
      have hX_blk (p q : Path) :
          case4Block (W * (ctx.ω.matrix ⊗ₖ matUnit col col) * Wᴴ) r1 r2 p q =
            (case4Block W r1 col * ctx.ω.matrix * (case4Block W r2 col)ᴴ) p q := by
        simp only [case4Block, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, matUnit]
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single col]
        · congr 1
          rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single col]
          · simp
          · intro k _ hk; simp [hk]
          · intro hm; exact (hm (Finset.mem_univ col)).elim
        · intro k _ hk
          have hZ : (∑ x : Whole (Bus B),
              W (p, r1) x * (ctx.ω.matrix x.1 y * if x.2 = col ∧ k = col then 1 else 0)) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [hk]
          rw [hZ, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ col)).elim
      by_cases ha : a1 = sA ∧ a2 = sA
      · rcases ha with ⟨ha1, ha2⟩
        rw [ha1, ha2]
        have hRot (b : Qubit) :
            (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) *
              case4Block (W * (ctx.ω.matrix ⊗ₖ matUnit col col) * Wᴴ) r1 r2 *
              ((1 : CMatrix Qubit Qubit) ⊗ₖ UB)ᴴ) (sA, b) (sA, b) =
            ∑ d1 : Qubit, ∑ d2 : Qubit, UB b d1 *
              (case4Block W r1 col * ctx.ω.matrix * (case4Block W r2 col)ᴴ) (sA, d1) (sA, d2) *
              star (UB b d2) := by
          rcases qubit_cases_s2 sA with rfl | rfl <;>
            (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
              Matrix.one_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
              hX_blk, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, zero_mul, mul_zero, one_mul,
              add_zero, zero_add, star_zero];
             ring)
        rw [hRot 0, hRot 1]
        have hInner (p q d1 d2 : Qubit) :
            let rp := if p = 0 then m0 else m1
            let rq := if q = 0 then m0 else m1
            let Vp := if p = 0 then V0 else V1
            let Vq := if q = 0 then V0 else V1
            let φp := if p = 0 then α else β
            let φq := if q = 0 then α else β
            let Lpq : CMatrix Qubit Qubit := fun b1 b2 => ctx.ω.matrix (p, b1) (q, b2)
            (case4Block W rp col * ctx.ω.matrix * (case4Block W rq col)ᴴ) (sA, d1) (sA, d2) =
              (φp * star φq) * (Vp * Lpq * Vqᴴ) d1 d2 := by
          rcases qubit_cases_s2 p with rfl | rfl <;> rcases qubit_cases_s2 q with rfl | rfl <;>
            (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, hColW_u,
              hm01, hm01.symm, ↓reduceIte, one_ne_zero, zero_mul, mul_zero,
              add_zero, zero_add, star_zero, star_mul'];
             ring)
        have hCombine (p q : Qubit) :
            let rp := if p = 0 then m0 else m1
            let rq := if q = 0 then m0 else m1
            let Vp := if p = 0 then V0 else V1
            let Vq := if q = 0 then V0 else V1
            let φp := if p = 0 then α else β
            let φq := if q = 0 then α else β
            let Lpq : CMatrix Qubit Qubit := fun b1 b2 => ctx.ω.matrix (p, b1) (q, b2)
            ∀ b : Qubit,
              (∑ d1 : Qubit, ∑ d2 : Qubit, UB b d1 *
                (case4Block W rp col * ctx.ω.matrix * (case4Block W rq col)ᴴ) (sA, d1) (sA, d2) *
                star (UB b d2)) =
              (φp * star φq) * ((UB * Vp) * Lpq * (UB * Vq)ᴴ) b b := by
          intro rp rq Vp Vq φp φq Lpq b
          have hStep : (∑ d1 : Qubit, ∑ d2 : Qubit, UB b d1 *
              ((φp * star φq) * (Vp * Lpq * Vqᴴ) d1 d2) * star (UB b d2)) =
              (φp * star φq) * (UB * (Vp * Lpq * Vqᴴ) * UBᴴ) b b := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d2 _ => ?_
            refine Finset.sum_congr rfl fun d1 _ =>
              Finset.sum_congr rfl fun x _ =>
                Finset.sum_congr rfl fun x1 _ => by ring
          have hRewrite : (∑ d1 : Qubit, ∑ d2 : Qubit, UB b d1 *
              (case4Block W rp col * ctx.ω.matrix * (case4Block W rq col)ᴴ) (sA, d1) (sA, d2) *
              star (UB b d2)) =
              ∑ d2 : Qubit, ∑ d1 : Qubit, UB b d1 *
                ((φp * star φq) * (Vp * Lpq * Vqᴴ) d1 d2) * star (UB b d2) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d2 _ => Finset.sum_congr rfl fun d1 _ => ?_
            rw [hInner p q d1 d2]
          rw [hRewrite]
          have hSwap : (∑ d2 : Qubit, ∑ d1 : Qubit, UB b d1 *
              ((φp * star φq) * (Vp * Lpq * Vqᴴ) d1 d2) * star (UB b d2)) =
              (φp * star φq) * (UB * (Vp * Lpq * Vqᴴ) * UBᴴ) b b := by
            rw [Finset.sum_comm]; exact hStep
          rw [hSwap]
          have hAssocM : UB * (Vp * Lpq * Vqᴴ) * UBᴴ = (UB * Vp) * Lpq * (UB * Vq)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [hAssocM]
        by_cases hr10 : r1 = m0
        · rw [hr10]
          by_cases hr20 : r2 = m0
          · rw [hr20]
            have h0 := hCombine 0 0 0; have h1 := hCombine 0 0 1
            simp only [↓reduceIte] at h0 h1
            rw [h0, h1]; congr 1; exact hUB_eq 0 0
          · by_cases hr21 : r2 = m1
            · rw [hr21]
              have h0 := hCombine 0 1 0; have h1 := hCombine 0 1 1
              simp only [↓reduceIte, one_ne_zero] at h0 h1
              rw [h0, h1]; congr 1; exact hUB_eq 0 1
            · have hZ (d1 d2 : Qubit) :
                  (case4Block W m0 col * ctx.ω.matrix * (case4Block W r2 col)ᴴ) (sA, d1) (sA, d2) = 0 := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
                refine Finset.sum_eq_zero fun ⟨p, q⟩ _ => by
                  rw [hColW_u r2 sA d2 p q]; rcases qubit_cases_s2 p with rfl | rfl <;> simp [hr20, hr21]
              simp [hZ]
        · by_cases hr11 : r1 = m1
          · rw [hr11]
            by_cases hr20 : r2 = m0
            · rw [hr20]
              have h0 := hCombine 1 0 0; have h1 := hCombine 1 0 1
              simp only [↓reduceIte, one_ne_zero] at h0 h1
              rw [h0, h1]; congr 1; exact hUB_eq 1 0
            · by_cases hr21 : r2 = m1
              · rw [hr21]
                have h0 := hCombine 1 1 0; have h1 := hCombine 1 1 1
                simp only [↓reduceIte, one_ne_zero] at h0 h1
                rw [h0, h1]; congr 1; exact hUB_eq 1 1
              · have hZ (d1 d2 : Qubit) :
                    (case4Block W m1 col * ctx.ω.matrix * (case4Block W r2 col)ᴴ) (sA, d1) (sA, d2) = 0 := by
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
                  refine Finset.sum_eq_zero fun ⟨p, q⟩ _ => by
                    rw [hColW_u r2 sA d2 p q]; rcases qubit_cases_s2 p with rfl | rfl <;> simp [hr20, hr21]
                simp [hZ]
          · have hZ (d1 d2 : Qubit) :
                (case4Block W r1 col * ctx.ω.matrix * (case4Block W r2 col)ᴴ) (sA, d1) (sA, d2) = 0 := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
              refine Finset.sum_eq_zero fun y _ => ?_
              have hS : (∑ x : Path, case4Block W r1 col (sA, d1) x * ctx.ω.matrix x y) = 0 :=
                Finset.sum_eq_zero fun ⟨p, q⟩ _ => by
                  rw [hColW_u r1 sA d1 p q]; rcases qubit_cases_s2 p with rfl | rfl <;> simp [hr10, hr11]
              rw [hS, zero_mul]
            simp [hZ]
      · -- `a1 ≠ sA ∨ a2 ≠ sA`: both `(a1, 0; a2, 0)` and `(a1, 1; a2, 1)` are `0`!
        have hZero (b : Qubit) :
            (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) *
              case4Block (W * (ctx.ω.matrix ⊗ₖ matUnit col col) * Wᴴ) r1 r2 *
              ((1 : CMatrix Qubit Qubit) ⊗ₖ UB)ᴴ) (a1, b) (a2, b) = 0 := by
          have hSub (d1 d2 : Qubit) :
              case4Block (W * (ctx.ω.matrix ⊗ₖ matUnit col col) * Wᴴ) r1 r2 (a1, d1) (a2, d2) = 0 := by
            rw [hX_blk]
            by_cases ha1 : a1 = sA
            · have ha2 : a2 ≠ sA := fun h2 => ha ⟨ha1, h2⟩
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
              refine Finset.sum_eq_zero fun ⟨p, q⟩ _ => by
                rw [hColW_u r2 a2 d2 p q, if_neg ha2, star_zero, mul_zero]
            · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
              refine Finset.sum_eq_zero fun y _ => ?_
              have hS : (∑ x : Path, case4Block W r1 col (a1, d1) x * ctx.ω.matrix x y) = 0 :=
                Finset.sum_eq_zero fun ⟨p, q⟩ _ => by rw [hColW_u r1 a1 d1 p q, if_neg ha1, zero_mul]
              rw [hS, zero_mul]
          rcases qubit_cases_s2 a1 with rfl | rfl <;> rcases qubit_cases_s2 a2 with rfl | rfl <;>
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
              Matrix.one_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
              hSub]
        rw [hZero 0, hZero 1]
    · -- Subcase 2b: `h` splits `k0` (color `c0`)!
      -- By `b1_case4_splitB_not_monoB_on_A`, `h` MUST also split `k1` (color `c1`),
      -- and by `b1_case4_color_lock_BA`, `c0 = c1` ⇒ `UniformRayB(|c0⟩_B)`!
      obtain ⟨_, t00, t01, c0, a0, b0, _, _, _, _, _, ha0, hb0, _, _, _, hB00, hB01, _, _⟩ := hAB k0 hk0B
      have hk1not : ¬ isMB k1 := by
        intro hk1B
        obtain ⟨m1, V1, _, hV1_2, hh1⟩ := hMB k1 hk1B
        exact b1_case4_splitB_not_monoB_on_A ctx hB1 hKer hEqA h hh k0 k1 t00 t01 m1 c0 a0 b0
          hB00 hB01 V1 hV1_2 hh1 g1 hg1 col col' hne_col.symm sA α β γ δ hβ hδ hA0u hA1u hA0v hA1v
      obtain ⟨_, t10, t11, c1, a1, b1, _, _, _, _, _, _, _, _, _, _, hB10, hB11, _, _⟩ := hAB k1 hk1not
      have hc01 : c0 = c1 := b1_case4_color_lock_BA ctx hB1 hKer hEqA g1 hg1 col col' k0 k1
        hne_col.symm hk01 sA α β γ δ hα hγ hA0u hA1u hA0v hA1v h hh c0 c1 t00 t01 t10 t11
        a0 b0 a1 b1 ha0 hb0 hB00 hB01 hB10 hB11
      apply b1_case4_uniformRayB_fullEq
      refine ⟨c0, fun r a p q => ?_⟩
      have h1c : (1 - c0 : Qubit) ≠ c0 := by fin_cases c0 <;> decide
      rw [hW_blk]
      rcases qubit_cases_s2 p with rfl | rfl
      · rw [Finset.sum_eq_single k0]
        · rcases qubit_cases_s2 q with rfl | rfl
          · rw [hB00 (1 - c0) r, if_neg (by simp [h1c]), zero_mul]
          · rw [hB01 (1 - c0) r, if_neg (by simp [h1c]), zero_mul]
        · intro k _ hk; rw [hA0u a k, if_neg (by simp [hk]), mul_zero]
        · intro hm; exact (hm (Finset.mem_univ k0)).elim
      · rw [Finset.sum_eq_single k1]
        · subst hc01
          rcases qubit_cases_s2 q with rfl | rfl
          · rw [hB10 (1 - c0) r, if_neg (by simp [h1c]), zero_mul]
          · rw [hB11 (1 - c0) r, if_neg (by simp [h1c]), zero_mul]
        · intro k _ hk; rw [hA1u a k, if_neg (by simp [hk]), mul_zero]
        · intro hm; exact (hm (Finset.mem_univ k1)).elim

/-- **UNCONDITIONAL ALTERNATING-LENGTH `≤ 3` CLOSURE (`G_A * G_B * G_A` UNDER `ω(0,0;0,1) ≠ 0`):**
For EVERY finite nonempty bus `B` and EVERY `g1, g2 ∈ G_A`, `h ∈ G_B` (arbitrary `IsR3EquatorGate`s),
the alternating-length-3 circuit `W = localLiftA g2 * localLiftB h * localLiftA g1` ALWAYS
satisfies `FullRotatedEquatorB` and strictly PSD partial transpose!
(Absorbs `CNOT` on `om_nb3_X`, `CE2` 16-bus `gA16 * gB16 * gA16` on `om_oneB`, and ALL commuting
`MonoB` rotations `V0 L_0 V0ᴴ = V1 L_0 V1ᴴ`!) -/
theorem b1_case4_c1_alt3_ABA_close
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx.ω.matrix) (hEqB : EquatorB ctx.ω.matrix)
    (hL0_nb : ctx.ω.matrix (0, 0) (0, 1) ≠ 0)
    (hGenA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (hGenB : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    (g1 g2 : SiteGate B) (hg1 : localLiftA g1 ∈ ctx.G) (hg2 : localLiftA g2 ∈ ctx.G)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) (col : Bus B) :
    (Classification.partialTranspose (partialTraceRight
      ((localLiftA g2 * localLiftB h * localLiftA g1) *
        (ctx.ω.matrix ⊗ₖ matUnit col col) *
        (localLiftA g2 * localLiftB h * localLiftA g1)ᴴ))).PosSemidef := by
  have _ := hg2
  have hFE1 : FullRotatedEquatorB ((localLiftB h * localLiftA g1) *
      (ctx.ω.matrix ⊗ₖ matUnit col col) * (localLiftB h * localLiftA g1)ᴴ) :=
    fullRotEqB_of_hB_gA ctx hB1 hKer hEqA hEqB hL0_nb hGenA hGenB g1 hg1 h hh col
  have hFE2 := b1_case4_fullRotEqB_step_siteA g2 _ hFE1
  have hAssoc : localLiftA g2 * ((localLiftB h * localLiftA g1) * (ctx.ω.matrix ⊗ₖ matUnit col col) *
      (localLiftB h * localLiftA g1)ᴴ) * (localLiftA g2)ᴴ =
      (localLiftA g2 * localLiftB h * localLiftA g1) * (ctx.ω.matrix ⊗ₖ matUnit col col) *
        (localLiftA g2 * localLiftB h * localLiftA g1)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssoc] at hFE2
  exact b1_case4_ppt_of_fullRotEq ctx.ω (localLiftA g2 * localLiftB h * localLiftA g1) col (Or.inr hFE2)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma pt_swapPathMatrix_posSemidef {R : CMatrix Path Path}
    (hPSD : (Classification.partialTranspose (swapPathMatrix R)).PosSemidef) :
    (Classification.partialTranspose R).PosSemidef := by
  -- Note `PT(swapPathMatrix R) = swapPathMatrix ((PT R)ᵀ)`!
  have hRel : Classification.partialTranspose (swapPathMatrix R) =
      swapPathMatrix (Classification.partialTranspose R)ᵀ := by
    ext ⟨b1, a1⟩ ⟨b2, a2⟩
    simp [Classification.partialTranspose, swapPathMatrix, Matrix.transpose_apply]
  rw [hRel] at hPSD
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hPSD ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have hH := congrFun (congrFun hPSD.1 (b2, a2)) (b1, a1)
    simpa [Matrix.conjTranspose_apply, swapPathMatrix, Matrix.submatrix_apply,
      Equiv.prodComm_apply, Matrix.transpose_apply] using hH
  · let y : Path → ℂ := fun p => star (x p.swap)
    have hQuad := hPSD.2 y
    have hEq : star x ⬝ᵥ (Classification.partialTranspose R).mulVec x =
        star y ⬝ᵥ (swapPathMatrix (Classification.partialTranspose R)ᵀ).mulVec y := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, y, star_star, swapPathMatrix,
        Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.transpose_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]
      ring
    rw [hEq]
    exact hQuad

/-- **UNCONDITIONAL ALTERNATING-LENGTH `≤ 3` CLOSURE (`G_B * G_A * G_B` UNDER `ω(0,0;1,0) ≠ 0`):**
Exact `ctx.swap` dual of `b1_case4_c1_alt3_ABA_close`, absorbing ALL admitted `CE1` entangling-Sole
circuits `gB * gAU * gB`! -/
theorem b1_case4_c1_alt3_BAB_close
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx.ω.matrix) (hEqB : EquatorB ctx.ω.matrix)
    (hR0_nb : ctx.ω.matrix (0, 0) (1, 0) ≠ 0)
    (hGenA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → IsR3EquatorGate g)
    (hGenB : ∀ h : SiteGate B, localLiftB h ∈ ctx.G → IsR3EquatorGate h)
    (h1 h2 : SiteGate B) (hh1 : localLiftB h1 ∈ ctx.G) (hh2 : localLiftB h2 ∈ ctx.G)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (col : Bus B) :
    (Classification.partialTranspose (partialTraceRight
      ((localLiftB h2 * localLiftA g * localLiftB h1) *
        (ctx.ω.matrix ⊗ₖ matUnit col col) *
        (localLiftB h2 * localLiftA g * localLiftB h1)ᴴ))).PosSemidef := by
  have hGenA_sw : ∀ x : SiteGate B, localLiftA x ∈ ctx.swap.G → IsR3EquatorGate x := fun x hx => by
    apply hGenB x; have : swapWholeMatrix (localLiftA x) ∈ ctx.G := hx
    rwa [swapWholeMatrix_localLiftA] at this
  have hGenB_sw : ∀ x : SiteGate B, localLiftB x ∈ ctx.swap.G → IsR3EquatorGate x := fun x hx => by
    apply hGenA x; have : swapWholeMatrix (localLiftB x) ∈ ctx.G := hx
    rw [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive] at this; exact this
  have hSw := b1_case4_c1_alt3_ABA_close ctx.swap (isDiagonalB1_swap ctx hB1)
    (finrank_ker_swap_le ctx.ω.matrix hKer) (fun b1 b2 => hEqB b1 b2) (fun a1 a2 => hEqA a1 a2)
    hR0_nb hGenA_sw hGenB_sw h1 h2 (swap_localLiftB_mem ctx h1 hh1) (swap_localLiftB_mem ctx h2 hh2)
    g (swap_localLiftA_mem ctx g hg) col
  -- Relate `partialTraceRight` under `swapWholeMatrix` to `swapPathMatrix (partialTraceRight ...)`!
  have hPT_eq : partialTraceRight ((localLiftA h2 * localLiftB g * localLiftA h1) *
      (ctx.swap.ω.matrix ⊗ₖ matUnit col col) * (localLiftA h2 * localLiftB g * localLiftA h1)ᴴ) =
      swapPathMatrix (partialTraceRight ((localLiftB h2 * localLiftA g * localLiftB h1) *
        (ctx.ω.matrix ⊗ₖ matUnit col col) * (localLiftB h2 * localLiftA g * localLiftB h1)ᴴ)) := by
    have hSwMul (U V : Circuit B) : swapWholeMatrix (U * V) = swapWholeMatrix U * swapWholeMatrix V :=
      (Matrix.submatrix_mul_equiv U V _ _ _).symm
    have hSwAdj (U : Circuit B) : swapWholeMatrix Uᴴ = (swapWholeMatrix U)ᴴ :=
      (Matrix.conjTranspose_submatrix U _ _).symm
    have hLiftA (x : SiteGate B) : swapWholeMatrix (localLiftB x) = localLiftA x := by
      rw [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive]
    have hW_sw : localLiftA h2 * localLiftB g * localLiftA h1 =
        swapWholeMatrix (localLiftB h2 * localLiftA g * localLiftB h1) := by
      rw [hSwMul, hSwMul, hLiftA, swapWholeMatrix_localLiftA, hLiftA]
    have hKron : ctx.swap.ω.matrix ⊗ₖ matUnit col col =
        swapWholeMatrix (ctx.ω.matrix ⊗ₖ matUnit col col) := by
      ext ⟨⟨b1, a1⟩, r1⟩ ⟨⟨b2, a2⟩, r2⟩
      simp [QuantumContext.swap, Density.reindex, swapWholeMatrix, swapWholeEquiv,
        Matrix.kroneckerMap_apply]
    rw [hW_sw, hKron, ← hSwAdj, ← hSwMul, ← hSwMul]
    ext ⟨b1, a1⟩ ⟨b2, a2⟩
    simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
  rw [hPT_eq] at hSw
  exact pt_swapPathMatrix_posSemidef hSw

/-- **EXACT SINGLE-STEP REDUCTION OF `B1_CASE4_C1_NONBALANCED_V2` (`hC1` OF `b1_case4_balanced_2cell_partition`):**
Using `ctx'.swap`, `b1_case4_fullRotEqB_step_siteA`, and `b1_case4_ppt_of_fullRotEq`, discharging
100% of whole cell `B1_CASE4_C1_NONBALANCED_V2` reduces to proving the SINGLE same-site Bob step
`hBobStep` preserving `FullRotatedEquatorB` under `ω(0, 0; 0, 1) ≠ 0` along prefixes of `word'`! -/
theorem b1_case4_c1_of_bob_step
    (hBobStep : ∀ (ctx' : QuantumContext B), IsDiagonalB1 ctx' →
      Module.finrank ℂ (sliceSubspaceA ctx'.ω.matrix) = 3 →
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx'.ω.matrix)) ≤ 1 →
      EquatorA ctx'.ω.matrix → EquatorB ctx'.ω.matrix →
      ctx'.ω.matrix (0, 0) (0, 1) ≠ 0 →
      (∀ g, localLiftA g ∈ ctx'.G → IsR3EquatorGate g) →
      (∀ h, localLiftB h ∈ ctx'.G → IsR3EquatorGate h) →
      ∀ (pref : List (LocalLetter B)), (∀ l ∈ pref, l.toMatrix ∈ ctx'.G) →
      ∀ (h : SiteGate B), localLiftB h ∈ ctx'.G → ∀ col : Bus B,
      FullRotatedEquatorB (localCircuit pref * (ctx'.ω.matrix ⊗ₖ matUnit col col) * (localCircuit pref)ᴴ) →
      FullRotatedEquatorB ((localLiftB h * localCircuit pref) *
        (ctx'.ω.matrix ⊗ₖ matUnit col col) * (localLiftB h * localCircuit pref)ᴴ))
    (ctx' : QuantumContext B) (hB1 : IsDiagonalB1 ctx')
    (hr3 : Module.finrank ℂ (sliceSubspaceA ctx'.ω.matrix) = 3)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx'.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx'.ω.matrix) (hEqB : EquatorB ctx'.ω.matrix)
    (hGenA : ∀ g, localLiftA g ∈ ctx'.G → IsR3EquatorGate g)
    (hGenB : ∀ h, localLiftB h ∈ ctx'.G → IsR3EquatorGate h)
    (word' : List (LocalLetter B)) (hWord : ∀ l ∈ word', l.toMatrix ∈ ctx'.G)
    (hT : ctx'.T = localCircuit word')
    (hNB : Case4Cell_NonBalanced_V2 ctx')
    (col : Bus B) :
    (Classification.partialTranspose (partialTraceRight
      (ctx'.T * (ctx'.ω.matrix ⊗ₖ matUnit col col) * ctx'.Tᴴ))).PosSemidef := by
  -- Helper proving `FullRotatedEquatorB` along ANY word when `ω(0,0;0,1) ≠ 0`!
  have hInd : ∀ (ctx0 : QuantumContext B), IsDiagonalB1 ctx0 →
      Module.finrank ℂ (sliceSubspaceA ctx0.ω.matrix) = 3 →
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx0.ω.matrix)) ≤ 1 →
      EquatorA ctx0.ω.matrix → EquatorB ctx0.ω.matrix →
      ctx0.ω.matrix (0, 0) (0, 1) ≠ 0 →
      (∀ g, localLiftA g ∈ ctx0.G → IsR3EquatorGate g) →
      (∀ h, localLiftB h ∈ ctx0.G → IsR3EquatorGate h) →
      ∀ (w : List (LocalLetter B)), (∀ l ∈ w, l.toMatrix ∈ ctx0.G) →
      FullRotatedEquatorB (localCircuit w * (ctx0.ω.matrix ⊗ₖ matUnit col col) * (localCircuit w)ᴴ) := by
    intro ctx0 hB10 hr30 hKer0 hEqA0 hEqB0 hL00 hGenA0 hGenB0 w
    refine List.reverseRecOn w ?_ ?_
    · intro _
      refine ⟨1, by simp, by simp, fun r1 r2 a1 a2 => ?_⟩
      simp only [localCircuit, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
        Matrix.one_kronecker_one, case4Block, Matrix.kroneckerMap_apply, matUnit]
      split_ifs
      · simp [hEqB0 a1 a2]
      · simp
    · intro pref l ih hw
      have hPref : ∀ x ∈ pref, x.toMatrix ∈ ctx0.G := fun x hx =>
        hw x (List.mem_append_left [l] hx)
      have hl : l.toMatrix ∈ ctx0.G := hw l (List.mem_append_right pref (List.mem_cons_self ..))
      have hIH := ih hPref
      have hApp : localCircuit (pref ++ [l]) = l.toMatrix * localCircuit pref := by
        rw [localCircuit_append]; simp [localCircuit]
      rw [hApp]
      cases l with
      | siteA g =>
        have hStep := b1_case4_fullRotEqB_step_siteA g _ hIH
        have hEq : localLiftA g * (localCircuit pref * (ctx0.ω.matrix ⊗ₖ matUnit col col) *
            (localCircuit pref)ᴴ) * (localLiftA g)ᴴ =
            (LocalLetter.siteA g).toMatrix * localCircuit pref * (ctx0.ω.matrix ⊗ₖ matUnit col col) *
              ((LocalLetter.siteA g).toMatrix * localCircuit pref)ᴴ := by
          simp only [LocalLetter.toMatrix, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rwa [hEq] at hStep
      | siteB h =>
        exact hBobStep ctx0 hB10 hr30 hKer0 hEqA0 hEqB0 hL00 hGenA0 hGenB0 pref hPref h hl col hIH
  rw [hT]
  have hOr : ctx'.ω.matrix (0, 0) (0, 1) ≠ 0 ∨ ctx'.ω.matrix (0, 0) (1, 0) ≠ 0 := by
    by_contra hBoth
    push_neg at hBoth
    exact hNB ⟨hEqA, hEqB, hBoth.1, hBoth.2⟩
  rcases hOr with hL0_nb | hR0_nb
  · exact b1_case4_ppt_of_fullRotEq ctx'.ω (localCircuit word') col
      (Or.inr (hInd ctx' hB1 hr3 hKer hEqA hEqB hL0_nb hGenA hGenB word' hWord))
  · let swapLetter : LocalLetter B → LocalLetter B
      | .siteA g => .siteB g
      | .siteB h => .siteA h
    let wSw : List (LocalLetter B) := word'.map swapLetter
    have hSwLC : ∀ ws : List (LocalLetter B),
        localCircuit (ws.map swapLetter) = swapWholeMatrix (localCircuit ws) := by
      intro ws
      induction ws with
      | nil =>
        ext ⟨⟨a1, b1⟩, r1⟩ ⟨⟨a2, b2⟩, r2⟩
        simp only [List.map_nil, localCircuit, swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply,
          Equiv.prodCongr_apply, Equiv.prodComm_apply, Equiv.refl_apply, Prod.map_apply,
          Prod.swap_prod_mk, Matrix.one_apply, Prod.mk.injEq]
        by_cases h : (a1 = a2 ∧ b1 = b2) ∧ r1 = r2
        · rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; simp
        · have h' : ¬ ((b1 = b2 ∧ a1 = a2) ∧ r1 = r2) := fun ⟨⟨h1, h2⟩, h3⟩ => h ⟨⟨h2, h1⟩, h3⟩
          simp [h, h']
      | cons l rest ih =>
        have hSwMul (U V : Circuit B) : swapWholeMatrix (U * V) = swapWholeMatrix U * swapWholeMatrix V :=
          (Matrix.submatrix_mul_equiv U V _ _ _).symm
        cases l with
        | siteA g =>
          simp only [List.map_cons, swapLetter, localCircuit, LocalLetter.toMatrix, ih, hSwMul]
          rw [swapWholeMatrix_localLiftA]
        | siteB h =>
          simp only [List.map_cons, swapLetter, localCircuit, LocalLetter.toMatrix, ih, hSwMul]
          rw [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive]
    have hWordSw : ∀ l ∈ wSw, l.toMatrix ∈ ctx'.swap.G := by
      intro l hl
      rcases List.mem_map.mp hl with ⟨l0, hl0, rfl⟩
      cases l0 with
      | siteA g => exact swap_localLiftA_mem ctx' g (hWord (.siteA g) hl0)
      | siteB h => exact swap_localLiftB_mem ctx' h (hWord (.siteB h) hl0)
    have hGenA_sw : ∀ x : SiteGate B, localLiftA x ∈ ctx'.swap.G → IsR3EquatorGate x := fun x hx => by
      apply hGenB x; have : swapWholeMatrix (localLiftA x) ∈ ctx'.G := hx
      rwa [swapWholeMatrix_localLiftA] at this
    have hGenB_sw : ∀ x : SiteGate B, localLiftB x ∈ ctx'.swap.G → IsR3EquatorGate x := fun x hx => by
      apply hGenA x; have : swapWholeMatrix (localLiftB x) ∈ ctx'.G := hx
      rw [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive] at this; exact this
    have hr3_sw : Module.finrank ℂ (sliceSubspaceA ctx'.swap.ω.matrix) = 3 := by
      simpa [QuantumContext.swap] using (sliceSubspaceA_swap_finrank ctx'.ω.matrix).trans hr3
    have hFE_sw := hInd ctx'.swap (isDiagonalB1_swap ctx' hB1) hr3_sw
      (finrank_ker_swap_le ctx'.ω.matrix hKer) (fun b1 b2 => hEqB b1 b2) (fun a1 a2 => hEqA a1 a2)
      hR0_nb hGenA_sw hGenB_sw wSw hWordSw
    have hPSD_sw := b1_case4_ppt_of_fullRotEq ctx'.swap.ω (localCircuit wSw) col (Or.inr hFE_sw)
    have hPT_eq : partialTraceRight (localCircuit wSw * (ctx'.swap.ω.matrix ⊗ₖ matUnit col col) *
        (localCircuit wSw)ᴴ) =
        swapPathMatrix (partialTraceRight (localCircuit word' * (ctx'.ω.matrix ⊗ₖ matUnit col col) *
          (localCircuit word')ᴴ)) := by
      have hSwMul (U V : Circuit B) : swapWholeMatrix (U * V) = swapWholeMatrix U * swapWholeMatrix V :=
        (Matrix.submatrix_mul_equiv U V _ _ _).symm
      have hSwAdj (U : Circuit B) : swapWholeMatrix Uᴴ = (swapWholeMatrix U)ᴴ :=
        (Matrix.conjTranspose_submatrix U _ _).symm
      have hKron : ctx'.swap.ω.matrix ⊗ₖ matUnit col col =
          swapWholeMatrix (ctx'.ω.matrix ⊗ₖ matUnit col col) := by
        ext ⟨⟨b1, a1⟩, r1⟩ ⟨⟨b2, a2⟩, r2⟩
        simp [QuantumContext.swap, Density.reindex, swapWholeMatrix, swapWholeEquiv,
          Matrix.kroneckerMap_apply]
      rw [hSwLC word', hKron, ← hSwAdj, ← hSwMul, ← hSwMul]
      ext ⟨b1, a1⟩ ⟨b2, a2⟩
      simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]
    rw [hPT_eq] at hPSD_sw
    exact pt_swapPathMatrix_posSemidef hPSD_sw

end Case4Alt3AndReduction

end SixBirdsQGGR.Verdict
