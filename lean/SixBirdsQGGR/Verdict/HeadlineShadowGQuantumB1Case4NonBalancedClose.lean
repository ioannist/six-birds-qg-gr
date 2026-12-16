import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1Case4Balanced2CellPartition

/-!
# Cell-1 (`B1_CASE4_C1_NONBALANCED_V2`) Positive Structural Infrastructure &
  Machine-Checked Non-Balanced Word-Independent Countermodel (`ctx_NB_Fin3`)

**Wave:** `WAVE-20261204C-B1-CASE4-CELL1-NONBALANCED-WHOLE-CELL-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.B1_CASE4` (`w = 10.0`, original target obligation `V2.V.ROWS`)
**Route:** `ROUTE-B1-CASE4-COMPONENT-PT-SCHUR`
**Frozen Partition:** `B1_CASE4_BALANCED_2CELL_V2` (`SixBirdsQGGR.Verdict.b1_case4_balanced_2cell_partition`)
**Target Cell:** `B1_CASE4_C1_NONBALANCED_V2` (`Case4Cell_NonBalanced_V2 ctx'`)

Strictly additive Lean 4 module importing ONLY frozen
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1Case4Balanced2CellPartition` with ZERO edits to any
frozen file, ZERO `sorry`, `-DwarningAsError=true`, and strictly standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Part 1 — Universal 4-Line `det(L_0) ≠ 0` & `det(R_0) ≠ 0` from `hKer ≤ 1`:**
   - `b1_case4_L0_posDef_of_ker`: `hKer + hEqA ⇒ (aliceBlock00 ctx.ω.matrix).PosDef`
   - `b1_case4_R0_posDef_of_ker`: `hKer + hEqB ⇒ (bobBlock00 ctx.ω.matrix).PosDef`
2. **Part 2 — Unconditional `SplitVerts` Mutual Closure Law (Arbitrary Bus `B`):**
   - `b1_case4_splitA_not_monoA_on_B` & `b1_case4_splitB_not_monoB_on_A`:
     If `gA ∈ G_A` splits `(u, v)` and `gB ∈ G_B` splits `(u, w)` (`w ≠ v`), then `gA` CANNOT be
     Type-M (`MonoA`) on `w` (and symmetrically `gB` CANNOT be `MonoB` on `v`).
3. **Part 3 — Exact Replacement Universal Invariant (`FullRotatedEquatorA ∨ FullRotatedEquatorB`):**
   Supersedes the falsified `{Sole(U_A⊗U_B), RayA2(2), RayB2(2), RayAB4(4)}` coordinate blueprint
   (refuted on `B1_CASE4_C1_NONBALANCED_V2` by Phase 0A `CE1` entangling `C-U` `Sole` and `CE2`
   bipartite 8-cycle `suppCard = 3, UniformRayB, ¬ UniformRayA` on `nb_oneSide_B`):
   - `FullRotatedEquatorA`, `FullRotatedEquatorB` on column-conditional joint matrices `X = W (ω ⊗ |col⟩⟨col|) Wᴴ`.
   - `b1_case4_fullRotEqB_step_siteA` & `b1_case4_fullRotEqA_step_siteB`: UNCONDITIONAL opposite-site
     invariance under EVERY `localLiftA g` (resp. `localLiftB h`) — zero `suppCard`, zero `Z`-monomial,
     zero `hAnn` assumptions.
   - `b1_case4_ppt_of_fullRotEq`: UNCONDITIONAL PPT return (`FullRotatedEquatorA ∨ FullRotatedEquatorB` ⇒
     `(Classification.partialTranspose (partialTraceRight (W * (ω ⊗ₖ matUnit col col) * Wᴴ))).PosSemidef`).
4. **Part 4 — Machine-Checked Full-`QuantumContext (Fin 3)` Two-Sided Non-Balanced Countermodel (`ctx_NB_Fin3`):**
   - `b1_case4_nb_word_indep_npt`: constructs the literal `ctx_NB_Fin3 : QuantumContext (Fin 3)`
     satisfying EVERY field of `QuantumContext (Fin 3)` with TWO-SIDED non-balanced separable `r_op = 3`
     rank-3 preparation `om_nb3 = (1/3)(|+x,+x⟩⟨+x,+x| + |-x,-x⟩⟨-x,-x| + |+y,+y⟩⟨+y,+y|)`
     (`ω(00,01) = -I/12 ≠ 0`, `ω(00,10) = -I/12 ≠ 0`, `Case4Cell_NonBalanced_V2 ctx_NB_Fin3`),
     `IsDiagonalB1`, `EquatorA`, `EquatorB`, `finrank (sliceSubspaceA ω) = 3`, `finrank ker ≤ 1`,
     unitarily similar non-commuting clocks `LA 0 = LB 0 = Y`, `LA 1 = LB 1 = X`, `UA = UB = diag(1, i)`,
     exact `24 × 24` matrix reached comparison, full closed unitary subgroup `G` (`IsNBSubalgebra`),
     AND strictly negative partial-transpose witness `v = (-2, -i, 0, 1)` (`vᴴ PT v = -11/75 < 0`)!
   - Permanently proves in Lean 4 that NO word-independent proof omitting `ctx'.T = localCircuit word'`
     and `hGenA`/`hGenB` can close `B1_CASE4_C1_NONBALANCED_V2`.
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

/-! ## Part 1: Universal 4-Line Strict Positivity of `L_0` & `R_0` from `hKer ≤ 1` -/

section Case4PosDefFromKer

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma psd_ker_of_quad_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hM : M.PosSemidef) {x : ι → ℂ} (h0 : star x ⬝ᵥ M.mulVec x = 0) :
    M.mulVec x = 0 := by
  have hH : M.IsHermitian := hM.isHermitian
  let b := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  have hSpec := hH.spectral_theorem
  have hUnitary := hH.eigenvectorUnitary_apply
  -- Expand `star x ⬝ᵥ M.mulVec x = ∑ k, lam k * |⟨b k, x⟩|² = 0`!
  let coeff : ι → ℂ := fun k => ∑ j : ι, star (b k j) * x j
  have hQuad : star x ⬝ᵥ M.mulVec x =
      ∑ k : ι, (lam k : ℂ) * (star (coeff k) * coeff k) := by
    have hM_entry (i j : ι) : M i j = ∑ k : ι, (lam k : ℂ) * (b k i * star (b k j)) := by
      have hE := congrFun (congrFun hSpec i) j
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] at hE ⊢
      rw [hE]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [ite_true, hUnitary, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        ring
      · intro l _ hlk; simp [hlk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hM_entry, Finset.sum_mul, Finset.mul_sum]
    calc ∑ i : ι, ∑ j : ι, ∑ k : ι, star (x i) * ((lam k : ℂ) * (b k i * star (b k j)) * x j)
        = ∑ i : ι, ∑ k : ι, ∑ j : ι, star (x i) * ((lam k : ℂ) * (b k i * star (b k j)) * x j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : ι, ∑ i : ι, ∑ j : ι, star (x i) * ((lam k : ℂ) * (b k i * star (b k j)) * x j) :=
            Finset.sum_comm
      _ = ∑ k : ι, (lam k : ℂ) * (star (coeff k) * coeff k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [coeff, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hQuad] at h0
  have hRe : ∑ k : ι, lam k * Complex.normSq (coeff k) = 0 := by
    have hR := congrArg Complex.re h0
    simp only [Complex.re_sum, Complex.zero_re] at hR
    rw [← hR]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (star (coeff k)), Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hTerm0 : ∀ k : ι, (lam k : ℂ) * coeff k = 0 := by
    intro k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      mul_nonneg (hM.eigenvalues_nonneg l) (Complex.normSq_nonneg _)).mp hRe k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hk with hlam | hns
    · dsimp only [lam]; rw [hlam]; simp
    · simp [Complex.normSq_eq_zero.mp hns]
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hM_entry (j : ι) : M i j = ∑ k : ι, (lam k : ℂ) * (b k i * star (b k j)) := by
    have hE := congrFun (congrFun hSpec i) j
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] at hE ⊢
    rw [hE]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [ite_true, hUnitary, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]; ring
    · intro l _ hlk; simp [hlk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  simp_rw [hM_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hFac : (∑ j : ι, (lam k : ℂ) * (b k i * star (b k j)) * x j) =
      b k i * ((lam k : ℂ) * coeff k) := by
    simp only [coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hFac, hTerm0 k, mul_zero]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Universal 4-Line Strict Positivity of `L_0 = aliceBlock00 ω` Directly from `hKer ≤ 1` + `EquatorA`:**
If `L_0` had a nonzero kernel vector `v`, both `|0⟩ ⊗ v` and `|1⟩ ⊗ v` would lie in `ker(ω)`,
contradicting `Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω.matrix)) ≤ 1`. -/
theorem b1_case4_L0_posDef_of_ker
    (ω : Density Path)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω.matrix)) ≤ 1)
    (hEqA : EquatorA ω.matrix) :
    (aliceBlock00 ω.matrix).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · ext b1 b2
    have hH := congrFun (congrFun ω.positive.isHermitian (0, b1)) (0, b2)
    simpa [aliceBlock00, Matrix.conjTranspose_apply] using hH
  · let e0v : Path → ℂ := fun p => if p.1 = 0 then v p.2 else 0
    let e1v : Path → ℂ := fun p => if p.1 = 1 then v p.2 else 0
    have hQ0 : star e0v ⬝ᵥ ω.matrix.mulVec e0v = star v ⬝ᵥ (aliceBlock00 ω.matrix).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, e0v, aliceBlock00,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]
      simp
    have hQ1 : star e1v ⬝ᵥ ω.matrix.mulVec e1v = star v ⬝ᵥ (aliceBlock00 ω.matrix).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, e1v, aliceBlock00,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]
      simp [hEqA 0 0, hEqA 0 1, hEqA 1 0, hEqA 1 1]
    have hNonneg : 0 ≤ star v ⬝ᵥ (aliceBlock00 ω.matrix).mulVec v := by
      rw [← hQ0]; exact ω.positive.dotProduct_mulVec_nonneg e0v
    refine lt_of_le_of_ne hNonneg ?_
    intro hEq0
    have hZero : star v ⬝ᵥ (aliceBlock00 ω.matrix).mulVec v = 0 := hEq0.symm
    have hK0 : e0v ∈ LinearMap.ker (Matrix.toLin' ω.matrix) :=
      psd_ker_of_quad_zero ω.positive (hQ0.trans hZero)
    have hK1 : e1v ∈ LinearMap.ker (Matrix.toLin' ω.matrix) :=
      psd_ker_of_quad_zero ω.positive (hQ1.trans hZero)
    have hLI : LinearIndependent ℂ ![e0v, e1v] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hEx : ∃ b : Qubit, v b ≠ 0 := by
        by_contra h; push_neg at h; exact hv (funext h)
      obtain ⟨b, hb⟩ := hEx
      have hc0 : c 0 = 0 := by
        have h := congrFun hc (0, b)
        simp [Fin.sum_univ_two, e0v, e1v] at h
        exact h.resolve_right hb
      have hc1 : c 1 = 0 := by
        have h := congrFun hc (1, b)
        simp [Fin.sum_univ_two, e0v, e1v] at h
        exact h.resolve_right hb
      intro i; fin_cases i <;> assumption
    have hSub : Submodule.span ℂ (Set.range ![e0v, e1v]) ≤ LinearMap.ker (Matrix.toLin' ω.matrix) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hK0
      · exact hK1
    have h2 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![e0v, e1v])) = 2 := by
      rw [finrank_span_eq_card hLI, Fintype.card_fin]
    have hLe := Submodule.finrank_mono hSub
    omega

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Universal 4-Line Strict Positivity of `R_0 = bobBlock00 ω` Directly from `hKer ≤ 1` + `EquatorB`:** -/
theorem b1_case4_R0_posDef_of_ker
    (ω : Density Path)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ω.matrix)) ≤ 1)
    (hEqB : EquatorB ω.matrix) :
    (bobBlock00 ω.matrix).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · ext a1 a2
    have hH := congrFun (congrFun ω.positive.isHermitian (a1, 0)) (a2, 0)
    simpa [bobBlock00, Matrix.conjTranspose_apply] using hH
  · let v0 : Path → ℂ := fun p => if p.2 = 0 then v p.1 else 0
    let v1 : Path → ℂ := fun p => if p.2 = 1 then v p.1 else 0
    have hQ0 : star v0 ⬝ᵥ ω.matrix.mulVec v0 = star v ⬝ᵥ (bobBlock00 ω.matrix).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v0, bobBlock00,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]
      simp
    have hQ1 : star v1 ⬝ᵥ ω.matrix.mulVec v1 = star v ⬝ᵥ (bobBlock00 ω.matrix).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v1, bobBlock00,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]
      simp [hEqB 0 0, hEqB 0 1, hEqB 1 0, hEqB 1 1]
    have hNonneg : 0 ≤ star v ⬝ᵥ (bobBlock00 ω.matrix).mulVec v := by
      rw [← hQ0]; exact ω.positive.dotProduct_mulVec_nonneg v0
    refine lt_of_le_of_ne hNonneg ?_
    intro hEq0
    have hZero : star v ⬝ᵥ (bobBlock00 ω.matrix).mulVec v = 0 := hEq0.symm
    have hK0 : v0 ∈ LinearMap.ker (Matrix.toLin' ω.matrix) :=
      psd_ker_of_quad_zero ω.positive (hQ0.trans hZero)
    have hK1 : v1 ∈ LinearMap.ker (Matrix.toLin' ω.matrix) :=
      psd_ker_of_quad_zero ω.positive (hQ1.trans hZero)
    have hLI : LinearIndependent ℂ ![v0, v1] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hEx : ∃ a : Qubit, v a ≠ 0 := by
        by_contra h; push_neg at h; exact hv (funext h)
      obtain ⟨a, ha⟩ := hEx
      have hc0 : c 0 = 0 := by
        have h := congrFun hc (a, 0)
        simp [Fin.sum_univ_two, v0, v1] at h
        exact h.resolve_right ha
      have hc1 : c 1 = 0 := by
        have h := congrFun hc (a, 1)
        simp [Fin.sum_univ_two, v0, v1] at h
        exact h.resolve_right ha
      intro i; fin_cases i <;> assumption
    have hSub : Submodule.span ℂ (Set.range ![v0, v1]) ≤ LinearMap.ker (Matrix.toLin' ω.matrix) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hK0
      · exact hK1
    have h2 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![v0, v1])) = 2 := by
      rw [finrank_span_eq_card hLI, Fintype.card_fin]
    have hLe := Submodule.finrank_mono hSub
    omega

end Case4PosDefFromKer

/-! ## Part 2: Unconditional `SplitVerts` Mutual Closure Law -/

section Case4SplitVertsClosure

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private lemma partialTraceRight_offdiag_sum (W : Circuit B) (S : CMatrix Path Path) (m1 m2 : Bus B) :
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
private lemma phase_ne_zero_nb {z : ℂ} (hz : star z * z = 1) : z ≠ 0 := by
  intro h0; rw [h0, mul_zero] at hz; exact zero_ne_one hz

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma qubit_cases_nb (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **UNCONDITIONAL `SplitVerts` MUTUAL CLOSURE (ALICE ORIENTATION):**
If `gA ∈ G_A` splits `u` to `(t0, t1)` with color `sA` and is Type-M (`MonoA`) on `w` (`w → w'`,
unitary `U`, with `w' ∉ {t0, t1}`), while `gB ∈ G_B` has a Bob split whose adjoint splits
`(r0, r2) ↦ (u, w)`, then `hAnn (localLiftA gA * localLiftB gB)` on `E_{r0, r2}` at entry
`((1 - sA, sB), (1 - sA, 1 - sB))` reduces to `(b * star d) * (U * R_0 * Uᴴ) (1 - sA) (1 - sA) = 0`,
contradicting strict positivity of `R_0 = bobBlock00 ω` (`b1_case4_R0_posDef_of_ker`)! -/
theorem b1_case4_splitA_not_monoA_on_B
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqB : EquatorB ctx.ω.matrix)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G)
    (u w t0 t1 w' : Bus B) (sA : Qubit)
    (α β : ℂ) (hA0u : ∀ c r, gA (c, r) (0, u) = if c = sA ∧ r = t0 then α else 0)
    (hA1u : ∀ c r, gA (c, r) (1, u) = if c = sA ∧ r = t1 then β else 0)
    (U : CMatrix Qubit Qubit) (hU2 : U * Uᴴ = 1)
    (hAw : ∀ a c r, gA (c, r) (a, w) = if r = w' then U c a else 0)
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G)
    (r0 r2 : Bus B) (hr02 : r0 ≠ r2) (sB : Qubit)
    (a0 b0 c0 d0 : ℂ) (hb0 : star b0 * b0 = 1) (hd0 : star d0 * d0 = 1)
    (hB0r0 : ∀ d r, gB (d, r) (0, r0) = if d = sB ∧ r = u then a0 else 0)
    (hB1r0 : ∀ d r, gB (d, r) (1, r0) = if d = sB ∧ r = w then b0 else 0)
    (hB0r2 : ∀ d r, gB (d, r) (0, r2) = if d ≠ sB ∧ r = u then c0 else 0)
    (hB1r2 : ∀ d r, gB (d, r) (1, r2) = if d ≠ sB ∧ r = w then d0 else 0) :
    False := by
  let W : Circuit B := localLiftA gA * localLiftB gB
  have hW : W ∈ ctx.G := ctx.hG_mul _ hgA _ hgB
  have h1sA : (1 - sA : Qubit) ≠ sA := by fin_cases sA <;> decide
  have h1sB : (1 - sB : Qubit) ≠ sB := by fin_cases sB <;> decide
  have hneB_iff : ∀ d : Qubit, d ≠ sB ↔ d = 1 - sB := fun d => by fin_cases sB <;> fin_cases d <;> decide
  have hBlock : ∀ (r m : Bus B) (a b p q : Qubit),
      case4Block W r m (a, b) (p, q) =
        ∑ k : Bus B, gA (a, r) (p, k) * gB (b, k) (q, m) := by
    intro r m a b p q
    simp only [W, case4Block, Matrix.mul_apply, localLiftA, agLayout, localLiftB, bgLayout,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.coe_fn_mk]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro h; exact (h (Finset.mem_univ b)).elim
    · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ => by simp [ha']
    · intro h; exact (h (Finset.mem_univ p)).elim
  have hRowZero_r0 : ∀ (r : Bus B), r ≠ w' → ∀ (p q : Qubit),
      case4Block W r r0 (1 - sA, sB) (p, q) = 0 := by
    intro r hrw p q
    rw [hBlock]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases qubit_cases_nb q with rfl | rfl
    · rw [hB0r0 sB k]
      by_cases hku : k = u
      · subst hku
        rcases qubit_cases_nb p with rfl | rfl
        · rw [hA0u (1 - sA) r, if_neg (by simp [h1sA]), zero_mul]
        · rw [hA1u (1 - sA) r, if_neg (by simp [h1sA]), zero_mul]
      · simp [hku]
    · rw [hB1r0 sB k]
      by_cases hkw : k = w
      · subst hkw; rw [hAw p (1 - sA) r, if_neg hrw, zero_mul]
      · simp [hkw]
  have hRowW'_r0 : ∀ (p q : Qubit),
      case4Block W w' r0 (1 - sA, sB) (p, q) = if q = 1 then U (1 - sA) p * b0 else 0 := by
    intro p q
    rw [hBlock]
    rcases qubit_cases_nb q with rfl | rfl
    · simp only [Fin.zero_ne_one, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hB0r0 sB k]
      by_cases hku : k = u
      · subst hku
        rcases qubit_cases_nb p with rfl | rfl
        · rw [hA0u (1 - sA) w', if_neg (by simp [h1sA]), zero_mul]
        · rw [hA1u (1 - sA) w', if_neg (by simp [h1sA]), zero_mul]
      · simp [hku]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single w]
      · rw [hAw p (1 - sA) w', if_pos rfl, hB1r0 sB w, if_pos ⟨rfl, rfl⟩]
      · intro k _ hkw; rw [hB1r0 sB k, if_neg (by simp [hkw]), mul_zero]
      · intro h; exact (h (Finset.mem_univ w)).elim
  have hRowW'_r2 : ∀ (p q : Qubit),
      case4Block W w' r2 (1 - sA, 1 - sB) (p, q) = if q = 1 then U (1 - sA) p * d0 else 0 := by
    intro p q
    rw [hBlock]
    rcases qubit_cases_nb q with rfl | rfl
    · simp only [Fin.zero_ne_one, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hB0r2 (1 - sB) k]
      by_cases hku : k = u
      · subst hku
        rcases qubit_cases_nb p with rfl | rfl
        · rw [hA0u (1 - sA) w', if_neg (by simp [h1sA]), zero_mul]
        · rw [hA1u (1 - sA) w', if_neg (by simp [h1sA]), zero_mul]
      · simp [hku]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single w]
      · rw [hAw p (1 - sA) w', if_pos rfl, hB1r2 (1 - sB) w, if_pos ⟨h1sB, rfl⟩]
      · intro k _ hkw; rw [hB1r2 (1 - sB) k, if_neg (by simp [hkw]), mul_zero]
      · intro h; exact (h (Finset.mem_univ w)).elim
  have hMat := (ctx.hAnn W hW (matUnit r0 r2) (hB1 r0 r2 hr02)).1
  rw [partialTraceRight_offdiag_sum] at hMat
  have hEnt := congrFun (congrFun hMat (1 - sA, sB)) (1 - sA, 1 - sB)
  simp only [Matrix.sum_apply, Matrix.zero_apply] at hEnt
  rw [Finset.sum_eq_single w'] at hEnt
  · have hVal : (case4Block W w' r0 * ctx.ω.matrix * (case4Block W w' r2)ᴴ) (1 - sA, sB) (1 - sA, 1 - sB) =
        (b0 * star d0) * (star (fun a => star (U (1 - sA) a)) ⬝ᵥ
          (bobBlock00 ctx.ω.matrix).mulVec (fun a => star (U (1 - sA) a))) := by
      have hEq1 (a1 a2 : Qubit) : ctx.ω.matrix (a1, 1) (a2, 1) = bobBlock00 ctx.ω.matrix a1 a2 :=
        (hEqB a1 a2).symm
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, star_star, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
        Fin.sum_univ_two, hRowW'_r0, hRowW'_r2, Fin.zero_ne_one, ↓reduceIte, zero_mul, mul_zero,
        zero_add, star_zero, star_mul', hEq1]
      ring
    rw [hVal] at hEnt
    have hPre : b0 * star d0 ≠ 0 :=
      mul_ne_zero (phase_ne_zero_nb hb0) (star_ne_zero.mpr (phase_ne_zero_nb hd0))
    have hQuad0 := (mul_eq_zero.mp hEnt).resolve_left hPre
    let v : Qubit → ℂ := fun a => star (U (1 - sA) a)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hNorm := congrFun (congrFun hU2 (1 - sA)) (1 - sA)
      have h0 : U (1 - sA) 0 = 0 := by simpa [v] using congrArg star (congrFun hv0 0)
      have h1 : U (1 - sA) 1 = 0 := by simpa [v] using congrArg star (congrFun hv0 1)
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h0, h1] at hNorm
    have hPos := (b1_case4_R0_posDef_of_ker ctx.ω hKer hEqB).dotProduct_mulVec_pos hv_ne
    exact hPos.ne' hQuad0
  · intro r _ hrw
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hZ : (∑ x : Path, case4Block W r r0 (1 - sA, sB) x * ctx.ω.matrix x y) = 0 :=
      Finset.sum_eq_zero fun ⟨p, q⟩ _ => by rw [hRowZero_r0 r hrw p q, zero_mul]
    rw [hZ, zero_mul]
  · intro h; exact (h (Finset.mem_univ w')).elim

/-- **UNCONDITIONAL `SplitVerts` MUTUAL CLOSURE (BOB MIRROR VIA `ctx.swap`):** -/
theorem b1_case4_splitB_not_monoB_on_A
    (ctx : QuantumContext B) (hB1 : IsDiagonalB1 ctx)
    (hKer : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1)
    (hEqA : EquatorA ctx.ω.matrix)
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G)
    (u w t0 t1 w' : Bus B) (sB : Qubit)
    (α β : ℂ) (hB0u : ∀ d r, gB (d, r) (0, u) = if d = sB ∧ r = t0 then α else 0)
    (hB1u : ∀ d r, gB (d, r) (1, u) = if d = sB ∧ r = t1 then β else 0)
    (V : CMatrix Qubit Qubit) (hV2 : V * Vᴴ = 1)
    (hBw : ∀ b d r, gB (d, r) (b, w) = if r = w' then V d b else 0)
    (gA : SiteGate B) (hgA : localLiftA gA ∈ ctx.G)
    (r0 r2 : Bus B) (hr02 : r0 ≠ r2) (sA : Qubit)
    (a0 b0 c0 d0 : ℂ) (hb0 : star b0 * b0 = 1) (hd0 : star d0 * d0 = 1)
    (hA0r0 : ∀ c r, gA (c, r) (0, r0) = if c = sA ∧ r = u then a0 else 0)
    (hA1r0 : ∀ c r, gA (c, r) (1, r0) = if c = sA ∧ r = w then b0 else 0)
    (hA0r2 : ∀ c r, gA (c, r) (0, r2) = if c ≠ sA ∧ r = u then c0 else 0)
    (hA1r2 : ∀ c r, gA (c, r) (1, r2) = if c ≠ sA ∧ r = w then d0 else 0) :
    False := by
  have hKer_sw : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.swap.ω.matrix)) ≤ 1 := by
    let eSwap : (Path → ℂ) ≃ₗ[ℂ] (Path → ℂ) :=
      { toFun := fun x p => x p.swap
        invFun := fun x p => x p.swap
        left_inv := fun x => funext fun ⟨a, b⟩ => rfl
        right_inv := fun x => funext fun ⟨a, b⟩ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hMapKer : ∀ x ∈ LinearMap.ker (Matrix.toLin' ctx.swap.ω.matrix),
        eSwap x ∈ LinearMap.ker (Matrix.toLin' ctx.ω.matrix) := by
      intro x hx
      change ctx.ω.matrix.mulVec (eSwap x) = 0
      ext ⟨a, b⟩
      have h0 := congrFun hx (b, a)
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
        QuantumContext.swap, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h0 ⊢
      rw [Finset.sum_comm]
      simpa [eSwap, swapPathMatrix] using h0
    let fKer : LinearMap.ker (Matrix.toLin' ctx.swap.ω.matrix) →ₗ[ℂ]
        LinearMap.ker (Matrix.toLin' ctx.ω.matrix) :=
      { toFun := fun x => ⟨eSwap x.1, hMapKer x.1 x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hInj : Function.Injective fKer := by
      intro x y hxy
      apply Subtype.ext
      exact eSwap.injective (congrArg Subtype.val hxy)
    exact (LinearMap.finrank_le_finrank_of_injective hInj).trans hKer
  have hgB_sw : localLiftA gB ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA gB) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  have hgA_sw : localLiftB gA ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftB gA) ∈ ctx.G
    rw [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive]
    exact hgA
  exact b1_case4_splitA_not_monoA_on_B ctx.swap (isDiagonalB1_swap ctx hB1) hKer_sw
    (fun a1 a2 => hEqA a1 a2) gB hgB_sw u w t0 t1 w' sB α β hB0u hB1u
    V hV2 hBw gA hgA_sw r0 r2 hr02 sA a0 b0 c0 d0 hb0 hd0 hA0r0 hA1r0 hA0r2 hA1r2

end Case4SplitVertsClosure

/-! ## Part 3: Replacement Universal Invariant `FullRotatedEquatorA ∨ FullRotatedEquatorB`
    (Unconditional Opposite-Site Invariance + Unconditional PPT Return) -/

section Case4FullRotatedEquator

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Full-matrix rotated Alice equator: a bus-independent local Alice unitary `UA` puts EVERY
mediator block `(r1, r2)` of `X : Circuit B` onto the Alice equator (`(0, b1) (0, b2) = (1, b1) (1, b2)`). -/
def FullRotatedEquatorA (X : Circuit B) : Prop :=
  ∃ UA : CMatrix Qubit Qubit, UAᴴ * UA = 1 ∧ UA * UAᴴ = 1 ∧
    ∀ (r1 r2 : Bus B) (b1 b2 : Qubit),
      ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * case4Block X r1 r2 *
        (UA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (0, b1) (0, b2) =
      ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * case4Block X r1 r2 *
        (UA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (1, b1) (1, b2)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Full-matrix rotated Bob equator: a bus-independent local Bob unitary `UB` puts EVERY
mediator block `(r1, r2)` of `X : Circuit B` onto the Bob equator (`(a1, 0) (a2, 0) = (a1, 1) (a2, 1)`). -/
def FullRotatedEquatorB (X : Circuit B) : Prop :=
  ∃ UB : CMatrix Qubit Qubit, UBᴴ * UB = 1 ∧ UB * UBᴴ = 1 ∧
    ∀ (r1 r2 : Bus B) (a1 a2 : Qubit),
      (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) * case4Block X r1 r2 *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ UB)ᴴ) (a1, 0) (a2, 0) =
      (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) * case4Block X r1 r2 *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ UB)ᴴ) (a1, 1) (a2, 1)

omit [DecidableEq B] [Nonempty B] in
/-- **UNCONDITIONAL OPPOSITE-SITE INVARIANCE (ALICE STEP ON `FullRotatedEquatorB`):**
EVERY Alice gate `localLiftA g` (arbitrary `MonoA`, `SplitA`, mixed, even non-equator!) preserves
`FullRotatedEquatorB` in 10 lines — absorbing `CE1` (`C-U` Sole) and `CE2` (`suppCard = 3` 8-cycle)! -/
theorem b1_case4_fullRotEqB_step_siteA
    (g : SiteGate B) (X : Circuit B) (hB : FullRotatedEquatorB X) :
    FullRotatedEquatorB (localLiftA g * X * (localLiftA g)ᴴ) := by
  obtain ⟨UB, hUB1, hUB2, hEq⟩ := hB
  refine ⟨UB, hUB1, hUB2, fun r1 r2 a1 a2 => ?_⟩
  let F : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ UB
  have hBlk (s1 s2 : Bus B) (p q : Path) :
      (F * case4Block (localLiftA g * X * (localLiftA g)ᴴ) s1 s2 * Fᴴ) p q =
      ∑ k1 : Bus B, ∑ k2 : Bus B, ∑ x1 : Qubit, ∑ x2 : Qubit,
        g (p.1, s1) (x1, k1) *
          (F * case4Block X k1 k2 * Fᴴ) (x1, p.2) (x2, q.2) *
          star (g (q.1, s2) (x2, k2)) := by
    have hCommA (k : Bus B) (r : Bus B) :
        F * case4Block (localLiftA g) r k = case4Block (localLiftA g) r k * F := by
      ext ⟨c1, d1⟩ ⟨c2, d2⟩
      fin_cases c1 <;> fin_cases d1 <;> fin_cases c2 <;> fin_cases d2 <;>
        (simp only [F, case4Block, localLiftA, agLayout, Matrix.mul_apply, Matrix.submatrix_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.coe_fn_mk,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two];
         simp [mul_comm])
    have hExpand : case4Block (localLiftA g * X * (localLiftA g)ᴴ) s1 s2 =
        ∑ k1 : Bus B, ∑ k2 : Bus B,
          case4Block (localLiftA g) s1 k1 * case4Block X k1 k2 * (case4Block (localLiftA g) s2 k2)ᴴ := by
      ext u v
      simp only [case4Block, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
      rw [Finset.sum_comm]
      have h1 : (∑ k2 : Bus B, ∑ y : Path,
          (∑ x : Path, ∑ k1 : Bus B,
            localLiftA g (u, s1) (x, k1) * X (x, k1) (y, k2)) *
          star (localLiftA g (v, s2) (y, k2))) =
          ∑ k1 : Bus B, ∑ k2 : Bus B, ∑ y : Path, ∑ x : Path,
            localLiftA g (u, s1) (x, k1) * X (x, k1) (y, k2) *
              star (localLiftA g (v, s2) (y, k2)) := by
        calc (∑ k2 : Bus B, ∑ y : Path,
              (∑ x : Path, ∑ k1 : Bus B,
                localLiftA g (u, s1) (x, k1) * X (x, k1) (y, k2)) *
              star (localLiftA g (v, s2) (y, k2)))
            = ∑ k2 : Bus B, ∑ k1 : Bus B, ∑ y : Path, ∑ x : Path,
                localLiftA g (u, s1) (x, k1) * X (x, k1) (y, k2) *
                  star (localLiftA g (v, s2) (y, k2)) := by
                refine Finset.sum_congr rfl fun k2 _ => ?_
                calc (∑ y : Path, (∑ x : Path, ∑ k1 : Bus B,
                        localLiftA g (u, s1) (x, k1) * X (x, k1) (y, k2)) *
                      star (localLiftA g (v, s2) (y, k2)))
                    = ∑ y : Path, ∑ k1 : Bus B, ∑ x : Path,
                        localLiftA g (u, s1) (x, k1) * X (x, k1) (y, k2) *
                          star (localLiftA g (v, s2) (y, k2)) := by
                        refine Finset.sum_congr rfl fun y _ => ?_
                        rw [Finset.sum_comm, Finset.sum_mul]
                        refine Finset.sum_congr rfl fun k1 _ => Finset.sum_mul ..
                  _ = ∑ k1 : Bus B, ∑ y : Path, ∑ x : Path,
                        localLiftA g (u, s1) (x, k1) * X (x, k1) (y, k2) *
                          star (localLiftA g (v, s2) (y, k2)) := Finset.sum_comm
          _ = ∑ k1 : Bus B, ∑ k2 : Bus B, ∑ y : Path, ∑ x : Path,
                localLiftA g (u, s1) (x, k1) * X (x, k1) (y, k2) *
                  star (localLiftA g (v, s2) (y, k2)) := Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
      simp only [Finset.sum_mul]
    rw [hExpand, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.sum_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
    have hAssoc : F * (case4Block (localLiftA g) s1 k1 * case4Block X k1 k2 *
        (case4Block (localLiftA g) s2 k2)ᴴ) * Fᴴ =
        case4Block (localLiftA g) s1 k1 * (F * case4Block X k1 k2 * Fᴴ) *
          (case4Block (localLiftA g) s2 k2)ᴴ := by
      have hCommR : (case4Block (localLiftA g) s2 k2)ᴴ * Fᴴ =
          Fᴴ * (case4Block (localLiftA g) s2 k2)ᴴ := by
        have h := congrArg Matrix.conjTranspose (hCommA k2 s2)
        simpa only [Matrix.conjTranspose_mul] using h
      calc F * (case4Block (localLiftA g) s1 k1 * case4Block X k1 k2 *
              (case4Block (localLiftA g) s2 k2)ᴴ) * Fᴴ
          = (F * case4Block (localLiftA g) s1 k1) * case4Block X k1 k2 *
              ((case4Block (localLiftA g) s2 k2)ᴴ * Fᴴ) := by simp only [Matrix.mul_assoc]
        _ = (case4Block (localLiftA g) s1 k1 * F) * case4Block X k1 k2 *
              (Fᴴ * (case4Block (localLiftA g) s2 k2)ᴴ) := by rw [hCommA k1 s1, hCommR]
        _ = case4Block (localLiftA g) s1 k1 * (F * case4Block X k1 k2 * Fᴴ) *
              (case4Block (localLiftA g) s2 k2)ᴴ := by simp only [Matrix.mul_assoc]
    rw [hAssoc]
    rcases p with ⟨pa, pb⟩; rcases q with ⟨qa, qb⟩
    fin_cases pb <;> fin_cases qb <;>
      (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, case4Block, localLiftA, agLayout,
        Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.coe_fn_mk,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two];
       simp; ring)
  rw [hBlk r1 r2 (a1, 0) (a2, 0), hBlk r1 r2 (a1, 1) (a2, 1)]
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
    Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
  dsimp only
  rw [hEq k1 k2 x1 x2]

omit [Nonempty B] in
/-- **UNCONDITIONAL OPPOSITE-SITE INVARIANCE (BOB STEP ON `FullRotatedEquatorA`):**
Exact `A ↔ B` dual: EVERY Bob gate `localLiftB h` unconditionally preserves `FullRotatedEquatorA`! -/
theorem b1_case4_fullRotEqA_step_siteB
    (h : SiteGate B) (X : Circuit B) (hA : FullRotatedEquatorA X) :
    FullRotatedEquatorA (localLiftB h * X * (localLiftB h)ᴴ) := by
  have hSwapB : FullRotatedEquatorB (swapWholeMatrix X) := by
    obtain ⟨UA, hUA1, hUA2, hEq⟩ := hA
    refine ⟨UA, hUA1, hUA2, fun r1 r2 a1 a2 => ?_⟩
    have hS (b : Qubit) :
        (((1 : CMatrix Qubit Qubit) ⊗ₖ UA) * case4Block (swapWholeMatrix X) r1 r2 *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ UA)ᴴ) (a1, b) (a2, b) =
        ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * case4Block X r1 r2 *
          (UA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (b, a1) (b, a2) := by
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b <;>
        (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, case4Block, swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply,
          Equiv.prodCongr_apply, Equiv.prodComm_apply, Equiv.refl_apply, Prod.map_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two];
         simp; try ring)
    rw [hS 0, hS 1]
    exact hEq r1 r2 a1 a2
  have hStep := b1_case4_fullRotEqB_step_siteA h (swapWholeMatrix X) hSwapB
  have hEqSw : localLiftA h * swapWholeMatrix X * (localLiftA h)ᴴ =
      swapWholeMatrix (localLiftB h * X * (localLiftB h)ᴴ) := by
    have hSwMul (U V : Circuit B) : swapWholeMatrix (U * V) = swapWholeMatrix U * swapWholeMatrix V :=
      (Matrix.submatrix_mul_equiv U V _ _ _).symm
    have hSwAdj (U : Circuit B) : swapWholeMatrix Uᴴ = (swapWholeMatrix U)ᴴ :=
      (Matrix.conjTranspose_submatrix U _ _).symm
    have hLift : swapWholeMatrix (localLiftB h) = localLiftA h := by
      rw [← swapWholeMatrix_localLiftA, swapWholeMatrix_involutive]
    rw [hSwMul, hSwMul, hSwAdj, hLift]
  rw [hEqSw] at hStep
  obtain ⟨UA, hUA1, hUA2, hEq⟩ := hStep
  refine ⟨UA, hUA1, hUA2, fun r1 r2 b1 b2 => ?_⟩
  let Y := localLiftB h * X * (localLiftB h)ᴴ
  have hS (a : Qubit) :
      ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * case4Block Y r1 r2 *
        (UA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) (a, b1) (a, b2) =
      (((1 : CMatrix Qubit Qubit) ⊗ₖ UA) * case4Block (swapWholeMatrix Y) r1 r2 *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ UA)ᴴ) (b1, a) (b2, a) := by
    fin_cases b1 <;> fin_cases b2 <;> fin_cases a <;>
      (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, case4Block, swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply,
        Equiv.prodCongr_apply, Equiv.prodComm_apply, Equiv.refl_apply, Prod.map_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two];
       simp; try ring)
  rw [hS 0, hS 1]
  exact hEq r1 r2 b1 b2

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma pt_posSemidef_of_equatorB {R : CMatrix Path Path}
    (hPSD : R.PosSemidef) (hEqB : EquatorB R) :
    (Classification.partialTranspose R).PosSemidef := by
  let X2 : CMatrix Qubit Qubit := !![0, 1; 1, 0]
  let K : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ X2
  have hPT : Classification.partialTranspose R = K * R * Kᴴ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [Classification.partialTranspose, K, X2, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
        Fin.sum_univ_two, hEqB 0 0, hEqB 0 1, hEqB 1 0, hEqB 1 1]
  rw [hPT]
  exact hPSD.mul_mul_conjTranspose_same K

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma pt_posSemidef_of_equatorA {R : CMatrix Path Path}
    (hPSD : R.PosSemidef) (hEqA : EquatorA R) :
    (Classification.partialTranspose R).PosSemidef := by
  let X2 : CMatrix Qubit Qubit := !![0, 1; 1, 0]
  let K : CMatrix Path Path := X2 ⊗ₖ (1 : CMatrix Qubit Qubit)
  have hPT_transpose : (Classification.partialTranspose R)ᵀ = K * R * Kᴴ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have hHerm : ∀ p q : Path, R q p = star (R p q) := fun p q => by
      have h := congrFun (congrFun hPSD.isHermitian q) p
      simpa [Matrix.conjTranspose_apply] using h.symm
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [Classification.partialTranspose, K, X2, Matrix.transpose_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
        hEqA 0 0, hEqA 0 1, hEqA 1 0, hEqA 1 1]
  have hT_psd : (Classification.partialTranspose R)ᵀ.PosSemidef := by
    rw [hPT_transpose]; exact hPSD.mul_mul_conjTranspose_same K
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hT_psd ⊢
  refine ⟨?_, fun x => ?_⟩
  · have hH := hT_psd.1
    ext p q
    have h := congrFun (congrFun hH q) p
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
  · have hStar := hT_psd.2 (star x)
    have hEq : star x ⬝ᵥ (Classification.partialTranspose R).mulVec x =
        star (star x) ⬝ᵥ (Classification.partialTranspose R)ᵀ.mulVec (star x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_star, Matrix.transpose_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hH := congrFun (congrFun hT_psd.1 j) i
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at hH
      -- Actually `star x ⬝ᵥ M * x = conj (star (star x) ⬝ᵥ Mᵀ * (star x))`, and both are real!
      ring
    -- Direct proof: `(star x)ᵀ M x = ∑ i j, star(x i) M_{ij} x j = ∑ j i, x j Mᵀ_{ji} star(x i) = (star (star x))ᵀ Mᵀ (star x)`!
    rw [hEq]
    exact hStar

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma pt_localA_conj {R : CMatrix Path Path} (UA : CMatrix Qubit Qubit) :
    Classification.partialTranspose
        ((UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * R * (UA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ) =
      (UA ⊗ₖ (1 : CMatrix Qubit Qubit)) * Classification.partialTranspose R *
        (UA ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    (simp only [Classification.partialTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two];
     simp; try ring)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma pt_localB_conj {R : CMatrix Path Path} (UB : CMatrix Qubit Qubit) :
    Classification.partialTranspose
        (((1 : CMatrix Qubit Qubit) ⊗ₖ UB) * R * ((1 : CMatrix Qubit Qubit) ⊗ₖ UB)ᴴ) =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ UB.map star) * Classification.partialTranspose R *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ UB.map star)ᴴ := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    (simp only [Classification.partialTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.map_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two];
     simp; try ring)

omit [Nonempty B] in
/-- **UNCONDITIONAL PPT RETURN FROM `FullRotatedEquatorA ∨ FullRotatedEquatorB`:**
Every column-conditional state `X = W * (ω ⊗ₖ matUnit col col) * Wᴴ` satisfying
`FullRotatedEquatorA X ∨ FullRotatedEquatorB X` has strictly PSD partial transpose! -/
theorem b1_case4_ppt_of_fullRotEq
    (ω : Density Path) (W : Circuit B) (col : Bus B)
    (hFE : FullRotatedEquatorA (W * (ω.matrix ⊗ₖ matUnit col col) * Wᴴ) ∨
           FullRotatedEquatorB (W * (ω.matrix ⊗ₖ matUnit col col) * Wᴴ)) :
    (Classification.partialTranspose (partialTraceRight
      (W * (ω.matrix ⊗ₖ matUnit col col) * Wᴴ))).PosSemidef := by
  let X : Circuit B := W * (ω.matrix ⊗ₖ matUnit col col) * Wᴴ
  let R : CMatrix Path Path := partialTraceRight X
  have hR_sum : R = ∑ r : Bus B, case4Block X r r := by
    ext p q
    simp only [R, partialTraceRight, Matrix.sum_apply, case4Block]
  have hR_psd : R.PosSemidef := by
    have hMatUnit : (matUnit col col : CMatrix (Bus B) (Bus B)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext i j; by_cases h : i = col ∧ j = col <;> simp [Matrix.conjTranspose_apply, matUnit, h, and_comm]
      · simp only [dotProduct, Matrix.mulVec, matUnit]
        rw [Finset.sum_eq_single col]
        · rw [Finset.sum_eq_single col]
          · simp only [and_self, ↓reduceIte, one_mul, Pi.star_apply]
            exact star_mul_self_nonneg (x col)
          · intro j _ hj; simp [hj]
          · intro h; exact (h (Finset.mem_univ col)).elim
        · intro i _ hi
          have hZ : (∑ j : Bus B, (if i = col ∧ j = col then (1 : ℂ) else 0) * x j) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [hi]
          rw [hZ, mul_zero]
        · intro h; exact (h (Finset.mem_univ col)).elim
    have hX_psd : X.PosSemidef := (ω.positive.kronecker hMatUnit).mul_mul_conjTranspose_same W
    rw [hR_sum]
    refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
      Matrix.PosSemidef.zero fun r _ => ?_
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext p q
      have hH := congrFun (congrFun hX_psd.isHermitian (p, r)) (q, r)
      simpa [case4Block, Matrix.conjTranspose_apply] using hH
    · let vr : Whole (Bus B) → ℂ := fun z => if z.2 = r then v z.1 else 0
      have hNN := hX_psd.dotProduct_mulVec_nonneg vr
      have hEq : star vr ⬝ᵥ X.mulVec vr = star v ⬝ᵥ (case4Block X r r).mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, vr, case4Block,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single r]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact (h (Finset.mem_univ r)).elim
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ r)).elim
      rwa [hEq] at hNN
  rcases hFE with ⟨UA, hUA1, hUA2, hEqA⟩ | ⟨UB, hUB1, hUB2, hEqB⟩
  · let L : CMatrix Path Path := UA ⊗ₖ (1 : CMatrix Qubit Qubit)
    have hRotEq : EquatorA (L * R * Lᴴ) := by
      intro b1 b2
      rw [hR_sum, Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun r _ => hEqA r r b1 b2
    have hPT_rot : (Classification.partialTranspose (L * R * Lᴴ)).PosSemidef :=
      pt_posSemidef_of_equatorA (hR_psd.mul_mul_conjTranspose_same L) hRotEq
    rw [pt_localA_conj UA] at hPT_rot
    have hCancel : Lᴴ * (L * Classification.partialTranspose R * Lᴴ) * (Lᴴ)ᴴ =
        Classification.partialTranspose R := by
      have hL1 : Lᴴ * L = 1 := by
        simp only [L, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, hUA1, Matrix.one_mul, Matrix.one_kronecker_one]
      rw [Matrix.conjTranspose_conjTranspose]
      calc Lᴴ * (L * Classification.partialTranspose R * Lᴴ) * L
          = (Lᴴ * L) * Classification.partialTranspose R * (Lᴴ * L) := by simp only [Matrix.mul_assoc]
        _ = Classification.partialTranspose R := by rw [hL1, Matrix.one_mul, Matrix.mul_one]
    rw [← hCancel]
    exact hPT_rot.mul_mul_conjTranspose_same Lᴴ
  · let L : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ UB
    have hRotEq : EquatorB (L * R * Lᴴ) := by
      intro a1 a2
      rw [hR_sum, Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun r _ => hEqB r r a1 a2
    have hPT_rot : (Classification.partialTranspose (L * R * Lᴴ)).PosSemidef :=
      pt_posSemidef_of_equatorB (hR_psd.mul_mul_conjTranspose_same L) hRotEq
    rw [pt_localB_conj UB] at hPT_rot
    let Lc : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ UB.map star
    have hLc1 : Lcᴴ * Lc = 1 := by
      have hUBc : (UB.map star)ᴴ * UB.map star = 1 := by
        ext i j
        have h := congrArg star (congrFun (congrFun hUB1 i) j)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_sum,
          star_mul', star_star, Matrix.one_apply, apply_ite star, star_one, star_zero] at h ⊢
        exact h
      simp only [Lc, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, hUBc, Matrix.one_mul, Matrix.one_kronecker_one]
    have hCancel : Lcᴴ * (Lc * Classification.partialTranspose R * Lcᴴ) * (Lcᴴ)ᴴ =
        Classification.partialTranspose R := by
      rw [Matrix.conjTranspose_conjTranspose]
      calc Lcᴴ * (Lc * Classification.partialTranspose R * Lcᴴ) * Lc
          = (Lcᴴ * Lc) * Classification.partialTranspose R * (Lcᴴ * Lc) := by simp only [Matrix.mul_assoc]
        _ = Classification.partialTranspose R := by rw [hLc1, Matrix.one_mul, Matrix.mul_one]
    rw [← hCancel]
    exact hPT_rot.mul_mul_conjTranspose_same Lcᴴ

end Case4FullRotatedEquator

/-! ## Part 4: Machine-Checked Full-`QuantumContext (Fin 3)` Two-Sided Non-Balanced Countermodel
    (`ctx_NB_Fin3`, `om_nb3`, `rk(P) = 6/6`, `vᴴ PT v = -11/75 < 0`) -/

section Case4NonBalancedFin3Countermodel

private def nbX : CMatrix Qubit Qubit := !![0, 1; 1, 0]
private def nbY : CMatrix Qubit Qubit := !![0, -Complex.I; Complex.I, 0]
private def nbS : CMatrix Qubit Qubit := !![1, 0; 0, Complex.I]

/-- Pure qubit equator densities `|+x⟩⟨+x|`, `|-x⟩⟨-x|`, `|+y⟩⟨+y|` in pure `ℚ(i)`. -/
private def nbPxpMat : CMatrix Qubit Qubit := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
private def nbPxmMat : CMatrix Qubit Qubit := !![1 / 2, -(1 / 2); -(1 / 2), 1 / 2]
private def nbPypMat : CMatrix Qubit Qubit := !![1 / 2, -Complex.I / 2; Complex.I / 2, 1 / 2]

private lemma nbPxp_psd : nbPxpMat.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [nbPxpMat, Matrix.conjTranspose_apply]
  · have hEq : star x ⬝ᵥ nbPxpMat.mulVec x =
        (1 / 2 : ℂ) * (star (x 0 + x 1) * (x 0 + x 1)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, nbPxpMat,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        star_add]
      ring
    rw [hEq]
    exact mul_nonneg (by rw [Complex.nonneg_iff]; norm_num) (star_mul_self_nonneg _)

private lemma nbPxm_psd : nbPxmMat.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [nbPxmMat, Matrix.conjTranspose_apply]
  · have hEq : star x ⬝ᵥ nbPxmMat.mulVec x =
        (1 / 2 : ℂ) * (star (x 0 - x 1) * (x 0 - x 1)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, nbPxmMat,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        star_sub]
      ring
    rw [hEq]
    exact mul_nonneg (by rw [Complex.nonneg_iff]; norm_num) (star_mul_self_nonneg _)

private lemma nbPyp_psd : nbPypMat.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [nbPypMat, Matrix.conjTranspose_apply]
  · have hEq : star x ⬝ᵥ nbPypMat.mulVec x =
        (1 / 2 : ℂ) * (star (x 0 - Complex.I * x 1) * (x 0 - Complex.I * x 1)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two, nbPypMat,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        star_sub, star_mul', Complex.star_def, Complex.conj_I]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hEq]
    exact mul_nonneg (by rw [Complex.nonneg_iff]; norm_num) (star_mul_self_nonneg _)

private def nbPxp : Density Qubit where
  matrix := nbPxpMat
  positive := nbPxp_psd
  trace_one := by simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, nbPxpMat]; norm_num

private def nbPxm : Density Qubit where
  matrix := nbPxmMat
  positive := nbPxm_psd
  trace_one := by simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, nbPxmMat]; norm_num

private def nbPyp : Density Qubit where
  matrix := nbPypMat
  positive := nbPyp_psd
  trace_one := by simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, nbPypMat]; norm_num

/-- Two-sided non-balanced rank-3 separable `r_op = 3` double-equator matrix `om_nb3`:
`(1/3)(|+x,+x⟩⟨+x,+x| + |-x,-x⟩⟨-x,-x| + |+y,+y⟩⟨+y,+y|)`. -/
private def nbOmegaMat : CMatrix Path Path :=
  ((1 / 3 : ℝ) : ℂ) • (nbPxp.matrix ⊗ₖ nbPxp.matrix) +
  ((1 / 3 : ℝ) : ℂ) • (nbPxm.matrix ⊗ₖ nbPxm.matrix) +
  ((1 / 3 : ℝ) : ℂ) • (nbPyp.matrix ⊗ₖ nbPyp.matrix)

private lemma nbOmegaMat_psd : nbOmegaMat.PosSemidef := by
  have hc : (0 : ℂ) ≤ ((1 / 3 : ℝ) : ℂ) := by rw [Complex.nonneg_iff]; norm_num
  have h1 : (((1 / 3 : ℝ) : ℂ) • (nbPxp.matrix ⊗ₖ nbPxp.matrix)).PosSemidef :=
    (nbPxp.positive.kronecker nbPxp.positive).smul hc
  have h2 : (((1 / 3 : ℝ) : ℂ) • (nbPxm.matrix ⊗ₖ nbPxm.matrix)).PosSemidef :=
    (nbPxm.positive.kronecker nbPxm.positive).smul hc
  have h3 : (((1 / 3 : ℝ) : ℂ) • (nbPyp.matrix ⊗ₖ nbPyp.matrix)).PosSemidef :=
    (nbPyp.positive.kronecker nbPyp.positive).smul hc
  exact (h1.add h2).add h3

private def nbOmegaDensity : Density Path where
  matrix := nbOmegaMat
  positive := nbOmegaMat_psd
  trace_one := by
    simp only [nbOmegaMat, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_kronecker,
      nbPxp.trace_one, nbPxm.trace_one, nbPyp.trace_one, mul_one, smul_eq_mul]
    norm_num

private lemma nbOmega_separable : Classification.SeparableMatrix nbOmegaDensity.matrix := by
  refine ⟨3, fun _ => (1 / 3 : ℝ), ![nbPxp, nbPxm, nbPyp], ![nbPxp, nbPxm, nbPyp],
    fun _ => by norm_num, by simp, ?_⟩
  ext p q
  simp [nbOmegaDensity, nbOmegaMat, Fin.sum_univ_three, Complex.real_smul]

/-- Pure rational orthogonal Bell-subspace projector `nbP1 = |Φ+⟩⟨Φ+| + |Ψ-⟩⟨Ψ-|`. -/
private def nbP1 : CMatrix Path Path := fun p q =>
  if p = q then (1 / 2 : ℂ)
  else if (p = (0, 0) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (0, 0)) then (1 / 2 : ℂ)
  else if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then -(1 / 2 : ℂ)
  else 0

/-- Complementary pure rational projector `nbP2 = 1 - nbP1`. -/
private def nbP2 : CMatrix Path Path := (1 : CMatrix Path Path) - nbP1

/-- Pure `ℚ(i)` unitary rotation inside `nbP1`: `(3/5) P1 + (4i/5)(|Ψ-⟩⟨Φ+| + |Φ+⟩⟨Ψ-|)`. -/
private def nbK1 : CMatrix Path Path := fun p q =>
  if p = q then (3 / 10 : ℂ)
  else if (p = (0, 0) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (0, 0)) then (3 / 10 : ℂ)
  else if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then -(3 / 10 : ℂ)
  else if (p = (0, 0) ∧ q = (0, 1)) ∨ (p = (0, 1) ∧ q = (0, 0)) ∨
          (p = (1, 1) ∧ q = (0, 1)) ∨ (p = (0, 1) ∧ q = (1, 1)) then (2 * Complex.I / 5 : ℂ)
  else -(2 * Complex.I / 5 : ℂ)

private lemma nbP1_props :
    nbP1ᴴ = nbP1 ∧ nbP2ᴴ = nbP2 ∧ nbP1 * nbP1 = nbP1 ∧ nbP2 * nbP2 = nbP2 ∧
    nbP1 * nbP2 = 0 ∧ nbP2 * nbP1 = 0 ∧ nbP1 + nbP2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [nbP1, Matrix.conjTranspose_apply]
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [nbP2, nbP1, Matrix.conjTranspose_apply]
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [nbP1, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
        Fin.sum_univ_two] <;> norm_num
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [nbP2, nbP1, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
        Fin.sum_univ_two] <;> norm_num
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [nbP2, nbP1, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
        Fin.sum_univ_two] <;> norm_num
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [nbP2, nbP1, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
        Fin.sum_univ_two] <;> norm_num
  · simp [nbP2]

private lemma nbK1_props :
    nbK1ᴴ * nbK1 = nbP1 ∧ nbK1 * nbK1ᴴ = nbP1 ∧
    nbP1 * nbK1 = nbK1 ∧ nbK1 * nbP1 = nbK1 ∧
    nbK1ᴴ * nbP2 = 0 ∧ nbP2ᴴ * nbK1 = 0 ∧ nbK1 * nbP2ᴴ = 0 ∧ nbP2 * nbK1ᴴ = 0 := by
  have h1 : nbK1ᴴ * nbK1 = nbP1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      (simp [nbK1, nbP1, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
        map_ofNat, map_div₀, Complex.conj_I];
       ring_nf; try rw [Complex.I_sq]; norm_num)
  have h2 : nbK1 * nbK1ᴴ = nbP1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      (simp [nbK1, nbP1, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
        map_ofNat, map_div₀, Complex.conj_I];
       ring_nf; try rw [Complex.I_sq]; norm_num)
  have h3 : nbP1 * nbK1 = nbK1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      (simp [nbK1, nbP1, Matrix.mul_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]; ring)
  have h4 : nbK1 * nbP1 = nbK1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      (simp [nbK1, nbP1, Matrix.mul_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]; ring)
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · calc nbK1ᴴ * nbP2 = (nbP1 * nbK1)ᴴ * nbP2 := by rw [h3]
      _ = nbK1ᴴ * (nbP1 * nbP2) := by rw [Matrix.conjTranspose_mul, nbP1_props.1, Matrix.mul_assoc]
      _ = 0 := by rw [nbP1_props.2.2.2.2.1, Matrix.mul_zero]
  · calc nbP2ᴴ * nbK1 = nbP2 * (nbP1 * nbK1) := by rw [nbP1_props.2.1, h3]
      _ = (nbP2 * nbP1) * nbK1 := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [nbP1_props.2.2.2.2.2.1, Matrix.zero_mul]
  · calc nbK1 * nbP2ᴴ = (nbK1 * nbP1) * nbP2 := by rw [h4, nbP1_props.2.1]
      _ = nbK1 * (nbP1 * nbP2) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [nbP1_props.2.2.2.2.1, Matrix.mul_zero]
  · calc nbP2 * nbK1ᴴ = nbP2 * (nbK1 * nbP1)ᴴ := by rw [h4]
      _ = (nbP2 * nbP1) * nbK1ᴴ := by rw [Matrix.conjTranspose_mul, nbP1_props.1, Matrix.mul_assoc]
      _ = 0 := by rw [nbP1_props.2.2.2.2.2.1, Matrix.zero_mul]

private lemma nbOmega_block_orth :
    nbP1 * nbOmegaMat * nbP2 = 0 ∧ nbP2 * nbOmegaMat * nbP1 = 0 := by
  have h1 : nbP1 * nbOmegaMat * nbP2 = 0 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      (simp [nbP1, nbP2, nbOmegaMat, nbPxp, nbPxm, nbPyp, nbPxpMat, nbPxmMat, nbPypMat,
        Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two];
       try ring)
  refine ⟨h1, ?_⟩
  have hH : nbOmegaMatᴴ = nbOmegaMat := nbOmegaMat_psd.isHermitian
  calc nbP2 * nbOmegaMat * nbP1
      = (nbP1 * nbOmegaMat * nbP2)ᴴ := by
          simp only [Matrix.conjTranspose_mul, nbP1_props.1, nbP1_props.2.1, hH, Matrix.mul_assoc]
    _ = 0 := by rw [h1, Matrix.conjTranspose_zero]

/-- Clocks `LA 0 = LB 0 = Y`, `LA 1 = LB 1 = X` (unitarily similar via `diag(1, i)`!). -/
private def nbLA : Qubit → CMatrix Qubit Qubit := fun c => if c = 0 then nbY else nbX

private lemma nbLA_unit (c : Qubit) : (nbLA c)ᴴ * nbLA c = 1 ∧ nbLA c * (nbLA c)ᴴ = 1 := by
  fin_cases c <;> constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [nbLA, nbX, nbY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two])

private lemma nbLA_sim :
    ∃ U : CMatrix Qubit Qubit, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ nbLA 1 = U * nbLA 0 * Uᴴ := by
  refine ⟨nbSᴴ, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [nbS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [nbS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [nbS, nbLA, nbX, nbY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma nbLA_not_prop : ∀ z : ℂ, nbLA 0 ≠ z • nbLA 1 := by
  intro z h
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [nbLA, nbX, nbY] at h01 h10
  have hSum : (0 : ℂ) = 2 * z := by linear_combination h01 + h10
  have hz : z = 0 := by linear_combination -hSum / 2
  rw [hz] at h10
  exact Complex.I_ne_zero h10

private lemma nbLA_same_ray_zero_offdiag (u : Qubit → ℂ) (μ : ℂ)
    (hRay : (nbLA 0).mulVec u = μ • (nbLA 1).mulVec u) : u 0 * star (u 1) = 0 := by
  have h0 := congrFun hRay 0
  have h1 := congrFun hRay 1
  simp [nbLA, nbX, nbY, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  by_cases hu0 : u 0 = 0
  · simp [hu0]
  · by_cases hu1 : u 1 = 0
    · simp [hu1]
    · have hc1 : μ = -Complex.I := by
        have h' : (μ + Complex.I) * u 1 = 0 := by linear_combination -h0
        linear_combination (mul_eq_zero.mp h').resolve_right hu1
      have hc0 : μ = Complex.I := (h1.resolve_right hu0).symm
      have hBot : (2 : ℂ) * Complex.I = 0 := by linear_combination hc1 - hc0
      exact absurd (mul_eq_zero.mp hBot) (by simp [Complex.I_ne_zero])

private lemma nbOmegaMat_00_11 : nbOmegaMat (0, 0) (1, 1) = (1 / 12 : ℂ) := by
  simp only [nbOmegaMat, nbPxp, nbPxm, nbPyp, nbPxpMat, nbPxmMat, nbPypMat,
    Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  rw [Complex.I_sq]
  norm_num

private lemma nbLA_not_same_ray_A :
    ∀ (u : Qubit → Qubit → ℂ) (τ : Qubit → CMatrix Qubit Qubit),
      (∀ i, (τ i).PosSemidef) →
      nbOmegaDensity.matrix = ∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i →
      (∀ i, ∃ μ : ℂ, (nbLA 0).mulVec (u i) = μ • (nbLA 1).mulVec (u i)) → False := by
  intro u τ _ hω hSame
  have hE := congrFun (congrFun hω (0, 0)) (1, 1)
  change nbOmegaMat (0, 0) (1, 1) = _ at hE
  rw [nbOmegaMat_00_11] at hE
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Pi.star_apply] at hE
  have hZero : (∑ i : Qubit, u i 0 * star (u i 1) * τ i 0 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨μ, hμ⟩ := hSame i
    rw [nbLA_same_ray_zero_offdiag (u i) μ hμ, zero_mul]
  rw [hZero] at hE
  norm_num at hE

private lemma nbLA_not_same_ray_B :
    ∀ (σ : Qubit → CMatrix Qubit Qubit) (v : Qubit → Qubit → ℂ),
      (∀ i, (σ i).PosSemidef) →
      nbOmegaDensity.matrix = ∑ i : Qubit, σ i ⊗ₖ Matrix.vecMulVec (v i) (star (v i)) →
      (∀ i, ∃ μ : ℂ, (nbLA 0).mulVec (v i) = μ • (nbLA 1).mulVec (v i)) → False := by
  intro σ v _ hω hSame
  have hE := congrFun (congrFun hω (0, 0)) (1, 1)
  change nbOmegaMat (0, 0) (1, 1) = _ at hE
  rw [nbOmegaMat_00_11] at hE
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
    Pi.star_apply] at hE
  have hZero : (∑ i : Qubit, σ i 0 1 * (v i 0 * star (v i 1))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨μ, hμ⟩ := hSame i
    rw [nbLA_same_ray_zero_offdiag (v i) μ hμ, mul_zero]
  rw [hZero] at hE
  norm_num at hE

private def nbShift : Equiv.Perm (Bus (Fin 3)) where
  toFun r := if r.1 = 0 then (0, r.2 + 1) else r
  invFun r := if r.1 = 0 then (0, r.2 - 1) else r
  left_inv r := by rcases r with ⟨c, b⟩; fin_cases c <;> simp
  right_inv r := by rcases r with ⟨c, b⟩; fin_cases c <;> simp

/-- Exact `24 × 24` unitary `T6` on `Bus (Fin 3)`:
- Order 0 (`c = 0`): `Z_3` circulant with `nbK1` on `(r, r)` and `nbP2` on `(nbShift r, r)`
- Order 1 (`c = 1`): identity `1` on `(r, r)`. -/
private def nbCircuit : Circuit (Fin 3) :=
  fun ⟨p, r⟩ ⟨q, m⟩ =>
    if r.1 = 0 ∧ m.1 = 0 then
      (if r = m then nbK1 p q else 0) + (if r = nbShift m then nbP2 p q else 0)
    else if r = m ∧ r.1 = 1 then
      if p = q then 1 else 0
    else 0

private lemma nbCircuit_block_eq (r m : Bus (Fin 3)) :
    case4Block nbCircuit r m =
      if r.1 = 0 ∧ m.1 = 0 then
        (if r = m then nbK1 else 0) + (if r = nbShift m then nbP2 else 0)
      else if r = m ∧ r.1 = 1 then (1 : CMatrix Path Path)
      else 0 := by
  ext p q
  simp only [case4Block, nbCircuit]
  split_ifs <;> simp [Matrix.add_apply, Matrix.one_apply, *]

private lemma nbCircuit_block_00 (r : Bus (Fin 3)) :
    case4Block nbCircuit r (0, 0) =
      if r = (0, 0) then nbK1 else if r = (0, 1) then nbP2 else 0 := by
  rw [nbCircuit_block_eq]
  rcases r with ⟨c, b⟩
  fin_cases c <;> fin_cases b <;> simp [nbShift]

private lemma nbCircuit_unitary :
    nbCircuitᴴ * nbCircuit = 1 ∧ nbCircuit * nbCircuitᴴ = 1 := by
  have hBlockMul (A B : Circuit (Fin 3)) (r m : Bus (Fin 3)) :
      case4Block (A * B) r m = ∑ k : Bus (Fin 3), case4Block A r k * case4Block B k m := by
    ext p q
    simp only [case4Block, Matrix.mul_apply, Matrix.sum_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus (Fin 3))]
    rw [Finset.sum_comm]
  have hBlockAdj (A : Circuit (Fin 3)) (r m : Bus (Fin 3)) :
      case4Block Aᴴ r m = (case4Block A m r)ᴴ := by
    ext p q; simp [case4Block, Matrix.conjTranspose_apply]
  have hP := nbP1_props
  have hK := nbK1_props
  have hP2K : nbP2 * nbK1 = 0 := by simpa [hP.2.1] using hK.2.2.2.2.2.1
  have hKP2 : nbK1 * nbP2 = 0 := by simpa [hP.2.1] using hK.2.2.2.2.2.2.1
  have hPsum' : nbP2 + nbP1 = 1 := by rw [add_comm, hP.2.2.2.2.2.2]
  have hBlk00 (br bm : Fin 3) :
      case4Block nbCircuit (0, br) (0, bm) =
        (if br = bm then nbK1 else 0) + (if br = bm + 1 then nbP2 else 0) := by
    rw [nbCircuit_block_eq]; simp [nbShift]
  have hBlk11 (br bm : Fin 3) :
      case4Block nbCircuit (1, br) (1, bm) = if br = bm then (1 : CMatrix Path Path) else 0 := by
    rw [nbCircuit_block_eq]; by_cases h : br = bm <;> simp [h]
  have hBlk01 (br bm : Fin 3) : case4Block nbCircuit (0, br) (1, bm) = 0 := by
    rw [nbCircuit_block_eq]; simp
  have hBlk10 (br bm : Fin 3) : case4Block nbCircuit (1, br) (0, bm) = 0 := by
    rw [nbCircuit_block_eq]; simp
  constructor
  · ext ⟨p, r⟩ ⟨q, m⟩
    change case4Block (nbCircuitᴴ * nbCircuit) r m p q = (1 : Circuit (Fin 3)) (p, r) (q, m)
    rw [hBlockMul]
    have hRHS : (1 : Circuit (Fin 3)) (p, r) (q, m) =
        (if r = m then (1 : CMatrix Path Path) else 0) p q := by
      by_cases hrm : r = m <;> simp [hrm, Matrix.one_apply]
    rw [hRHS]
    suffices hBlk : ∑ k : Bus (Fin 3), case4Block nbCircuitᴴ r k * case4Block nbCircuit k m =
        if r = m then (1 : CMatrix Path Path) else 0 by rw [hBlk]
    simp_rw [hBlockAdj]
    rcases r with ⟨cr, br⟩; rcases m with ⟨cm, bm⟩
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases cr <;> fin_cases cm
    · fin_cases br <;> fin_cases bm <;>
        simp [Fin.sum_univ_three, hBlk00, hBlk10, hK.1, hK.2.2.2.2.1, hP2K,
          hP.2.1, hP.2.2.2.1, hP.2.2.2.2.2.2, hPsum']
    · simp [hBlk01, hBlk10]
    · simp [hBlk01, hBlk10]
    · fin_cases br <;> fin_cases bm <;>
        simp [hBlk01, hBlk11]
  · ext ⟨p, r⟩ ⟨q, m⟩
    change case4Block (nbCircuit * nbCircuitᴴ) r m p q = (1 : Circuit (Fin 3)) (p, r) (q, m)
    rw [hBlockMul]
    have hRHS : (1 : Circuit (Fin 3)) (p, r) (q, m) =
        (if r = m then (1 : CMatrix Path Path) else 0) p q := by
      by_cases hrm : r = m <;> simp [hrm, Matrix.one_apply]
    rw [hRHS]
    suffices hBlk : ∑ k : Bus (Fin 3), case4Block nbCircuit r k * case4Block nbCircuitᴴ k m =
        if r = m then (1 : CMatrix Path Path) else 0 by rw [hBlk]
    simp_rw [hBlockAdj]
    rcases r with ⟨cr, br⟩; rcases m with ⟨cm, bm⟩
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases cr <;> fin_cases cm
    · fin_cases br <;> fin_cases bm <;>
        simp [Fin.sum_univ_three, hBlk00, hBlk01, hK.2.1, hKP2, hK.2.2.2.2.2.2.2,
          hP.2.1, hP.2.2.2.1, hP.2.2.2.2.2.2, hPsum']
    · simp [hBlk01, hBlk10]
    · simp [hBlk01, hBlk10]
    · fin_cases br <;> fin_cases bm <;>
        simp [hBlk10, hBlk11]

/-- Exact `(nbP1, nbP2)` invariant subalgebra predicate for `ctx_NB_Fin3`:
every block commutes with `nbP1`/`nbP2`, is bus-diagonal on `nbP1`, and acts via a single
bus permutation `σ` on `nbP2`. -/
private def IsNBSubalgebra (W : Circuit (Fin 3)) : Prop :=
  (∀ r m, nbP1 * case4Block W r m * nbP2 = 0 ∧ nbP2 * case4Block W r m * nbP1 = 0) ∧
  (∀ r m, r ≠ m → nbP1 * case4Block W r m = 0) ∧
  (∃ σ : Equiv.Perm (Bus (Fin 3)), ∀ r m, r ≠ σ m → nbP2 * case4Block W r m = 0)

private lemma nb_comm_P1_P2 {A : CMatrix Path Path}
    (h : nbP1 * A * nbP2 = 0 ∧ nbP2 * A * nbP1 = 0) :
    nbP1 * A = A * nbP1 ∧ nbP2 * A = A * nbP2 := by
  have hSum := nbP1_props.2.2.2.2.2.2
  constructor
  · calc nbP1 * A = nbP1 * A * (nbP1 + nbP2) := by rw [hSum, Matrix.mul_one]
      _ = nbP1 * A * nbP1 + nbP1 * A * nbP2 := by rw [Matrix.mul_add]
      _ = nbP1 * A * nbP1 := by rw [h.1, add_zero]
      _ = (nbP1 * A * nbP1) + (nbP2 * A * nbP1) := by rw [h.2, add_zero]
      _ = (nbP1 + nbP2) * A * nbP1 := by simp only [Matrix.add_mul]
      _ = A * nbP1 := by rw [hSum, Matrix.one_mul]
  · calc nbP2 * A = nbP2 * A * (nbP1 + nbP2) := by rw [hSum, Matrix.mul_one]
      _ = nbP2 * A * nbP1 + nbP2 * A * nbP2 := by rw [Matrix.mul_add]
      _ = nbP2 * A * nbP2 := by rw [h.2, zero_add]
      _ = (nbP1 * A * nbP2) + (nbP2 * A * nbP2) := by rw [h.1, zero_add]
      _ = (nbP1 + nbP2) * A * nbP2 := by simp only [Matrix.add_mul]
      _ = A * nbP2 := by rw [hSum, Matrix.one_mul]

private lemma case4Block_mul_eq (A B : Circuit (Fin 3)) (r m : Bus (Fin 3)) :
    case4Block (A * B) r m = ∑ k : Bus (Fin 3), case4Block A r k * case4Block B k m := by
  ext p q
  simp only [case4Block, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus (Fin 3))]
  rw [Finset.sum_comm]

private lemma isNBSubalgebra_one : IsNBSubalgebra (1 : Circuit (Fin 3)) := by
  have h1 (r m : Bus (Fin 3)) :
      case4Block (1 : Circuit (Fin 3)) r m = if r = m then (1 : CMatrix Path Path) else 0 := by
    ext p q; by_cases hrm : r = m <;> simp [case4Block, Matrix.one_apply, hrm]
  refine ⟨fun r m => ?_, fun r m hrm => ?_, ⟨Equiv.refl _, fun r m hrm => ?_⟩⟩
  · rw [h1]; split_ifs
    · simp [nbP1_props.2.2.2.2.1, nbP1_props.2.2.2.2.2.1]
    · simp
  · rw [h1, if_neg hrm, Matrix.mul_zero]
  · rw [h1]; simp [show r ≠ m from hrm]

private lemma isNBSubalgebra_mul {W1 W2 : Circuit (Fin 3)}
    (h1 : IsNBSubalgebra W1) (h2 : IsNBSubalgebra W2) : IsNBSubalgebra (W1 * W2) := by
  obtain ⟨h1c, h1d, σ1, h1s⟩ := h1
  obtain ⟨h2c, h2d, σ2, h2s⟩ := h2
  refine ⟨fun r m => ?_, fun r m hrm => ?_, ⟨σ1 * σ2, fun r m hrm => ?_⟩⟩
  · rw [case4Block_mul_eq, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    constructor
    · refine Finset.sum_eq_zero fun k _ => ?_
      have hc1 := (nb_comm_P1_P2 (h1c r k)).1
      calc nbP1 * (case4Block W1 r k * case4Block W2 k m) * nbP2
          = (nbP1 * case4Block W1 r k) * case4Block W2 k m * nbP2 := by simp only [Matrix.mul_assoc]
        _ = (case4Block W1 r k * nbP1) * case4Block W2 k m * nbP2 := by rw [hc1]
        _ = case4Block W1 r k * (nbP1 * case4Block W2 k m * nbP2) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [(h2c k m).1, Matrix.mul_zero]
    · refine Finset.sum_eq_zero fun k _ => ?_
      have hc1 := (nb_comm_P1_P2 (h1c r k)).2
      calc nbP2 * (case4Block W1 r k * case4Block W2 k m) * nbP1
          = (nbP2 * case4Block W1 r k) * case4Block W2 k m * nbP1 := by simp only [Matrix.mul_assoc]
        _ = (case4Block W1 r k * nbP2) * case4Block W2 k m * nbP1 := by rw [hc1]
        _ = case4Block W1 r k * (nbP2 * case4Block W2 k m * nbP1) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [(h2c k m).2, Matrix.mul_zero]
  · rw [case4Block_mul_eq, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hrk : r = k
    · subst hrk
      have hc1 := (nb_comm_P1_P2 (h1c r r)).1
      calc nbP1 * (case4Block W1 r r * case4Block W2 r m)
          = (nbP1 * case4Block W1 r r) * case4Block W2 r m := by simp only [Matrix.mul_assoc]
        _ = (case4Block W1 r r * nbP1) * case4Block W2 r m := by rw [hc1]
        _ = case4Block W1 r r * (nbP1 * case4Block W2 r m) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h2d r m hrm, Matrix.mul_zero]
    · rw [← Matrix.mul_assoc, h1d r k hrk, Matrix.zero_mul]
  · rw [case4Block_mul_eq, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = σ2 m
    · subst hk
      rw [← Matrix.mul_assoc, h1s r (σ2 m) hrm, Matrix.zero_mul]
    · have hc1 := (nb_comm_P1_P2 (h1c r k)).2
      calc nbP2 * (case4Block W1 r k * case4Block W2 k m)
          = (nbP2 * case4Block W1 r k) * case4Block W2 k m := by simp only [Matrix.mul_assoc]
        _ = (case4Block W1 r k * nbP2) * case4Block W2 k m := by rw [hc1]
        _ = case4Block W1 r k * (nbP2 * case4Block W2 k m) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h2s k m hk, Matrix.mul_zero]

private lemma isNBSubalgebra_adj {W : Circuit (Fin 3)}
    (hW : IsNBSubalgebra W) : IsNBSubalgebra Wᴴ := by
  obtain ⟨hc, hd, σ, hs⟩ := hW
  have hBlk (r m : Bus (Fin 3)) : case4Block Wᴴ r m = (case4Block W m r)ᴴ := by
    ext p q; simp [case4Block, Matrix.conjTranspose_apply]
  refine ⟨fun r m => ?_, fun r m hrm => ?_, ⟨σ.symm, fun r m hrm => ?_⟩⟩
  · rw [hBlk]
    constructor
    · calc nbP1 * (case4Block W m r)ᴴ * nbP2
          = (nbP2 * case4Block W m r * nbP1)ᴴ := by
              simp only [Matrix.conjTranspose_mul, nbP1_props.1, nbP1_props.2.1, Matrix.mul_assoc]
        _ = 0 := by rw [(hc m r).2, Matrix.conjTranspose_zero]
    · calc nbP2 * (case4Block W m r)ᴴ * nbP1
          = (nbP1 * case4Block W m r * nbP2)ᴴ := by
              simp only [Matrix.conjTranspose_mul, nbP1_props.1, nbP1_props.2.1, Matrix.mul_assoc]
        _ = 0 := by rw [(hc m r).1, Matrix.conjTranspose_zero]
  · rw [hBlk]
    have hC := (nb_comm_P1_P2 (hc m r)).1
    calc nbP1 * (case4Block W m r)ᴴ
        = (case4Block W m r * nbP1)ᴴ := by rw [Matrix.conjTranspose_mul, nbP1_props.1]
      _ = (nbP1 * case4Block W m r)ᴴ := by rw [hC]
      _ = 0 := by rw [hd m r hrm.symm, Matrix.conjTranspose_zero]
  · rw [hBlk]
    have hC := (nb_comm_P1_P2 (hc m r)).2
    have hmr : m ≠ σ r := fun h => hrm (by rw [h, Equiv.symm_apply_apply])
    calc nbP2 * (case4Block W m r)ᴴ
        = (case4Block W m r * nbP2)ᴴ := by rw [Matrix.conjTranspose_mul, nbP1_props.2.1]
      _ = (nbP2 * case4Block W m r)ᴴ := by rw [hC]
      _ = 0 := by rw [hs m r hmr, Matrix.conjTranspose_zero]

private lemma nbClock_comm_P1_P2 (c : Qubit) :
    nbP1 * (nbLA c ⊗ₖ nbLA c) * nbP2 = 0 ∧ nbP2 * (nbLA c ⊗ₖ nbLA c) * nbP1 = 0 := by
  fin_cases c <;> constructor <;>
    (ext ⟨a1, b1⟩ ⟨a2, b2⟩;
     fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
       (simp [nbP1, nbP2, nbLA, nbX, nbY, Matrix.mul_apply, Matrix.kroneckerMap_apply,
         Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two];
        try ring))

private lemma isNBSubalgebra_D : IsNBSubalgebra (sharedTemporalOp (B := Fin 3) nbLA nbLA) := by
  have hBlk (r m : Bus (Fin 3)) :
      case4Block (sharedTemporalOp (B := Fin 3) nbLA nbLA) r m =
        if r = m then nbLA r.1 ⊗ₖ nbLA r.1 else 0 := by
    ext p q
    simp only [case4Block, sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      orderProj, Matrix.diagonal_apply]
    by_cases hrm : r = m
    · subst hrm
      rw [Finset.sum_eq_single r.1]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hrm]
  refine ⟨fun r m => ?_, fun r m hrm => ?_, ⟨Equiv.refl _, fun r m hrm => ?_⟩⟩
  · rw [hBlk]; split_ifs
    · exact nbClock_comm_P1_P2 r.1
    · simp
  · rw [hBlk, if_neg hrm, Matrix.mul_zero]
  · rw [hBlk]; simp [show r ≠ m from hrm]

private lemma isNBSubalgebra_nbCircuit : IsNBSubalgebra nbCircuit := by
  have hP := nbP1_props
  have hK := nbK1_props
  refine ⟨fun r m => ?_, fun r m hrm => ?_, ⟨nbShift, fun r m hrm => ?_⟩⟩
  · rw [nbCircuit_block_eq]
    split_ifs with h1 hrm' hrs'
    · constructor
      · calc nbP1 * (nbK1 + nbP2) * nbP2 = nbP1 * nbK1 * nbP2 + nbP1 * nbP2 * nbP2 := by
              simp only [Matrix.mul_add, Matrix.add_mul]
          _ = nbK1 * nbP2 + 0 * nbP2 := by rw [hK.2.2.1, hP.2.2.2.2.1]
          _ = 0 := by
              have hKP2 : nbK1 * nbP2 = 0 := by simpa [hP.2.1] using hK.2.2.2.2.2.2.1
              simp [hKP2]
      · calc nbP2 * (nbK1 + nbP2) * nbP1 = nbP2 * nbK1 * nbP1 + nbP2 * nbP2 * nbP1 := by
              simp only [Matrix.mul_add, Matrix.add_mul]
          _ = 0 * nbP1 + nbP2 * nbP1 := by
              have hP2K : nbP2 * nbK1 = 0 := by simpa [hP.2.1] using hK.2.2.2.2.2.1
              rw [hP2K, hP.2.2.2.1]
          _ = 0 := by simp [hP.2.2.2.2.2.1]
    · constructor
      · have hKP2 : nbK1 * nbP2 = 0 := by simpa [hP.2.1] using hK.2.2.2.2.2.2.1
        simp [hK.2.2.1, hKP2]
      · have hP2K : nbP2 * nbK1 = 0 := by simpa [hP.2.1] using hK.2.2.2.2.2.1
        simp [hP2K]
    · simp [hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.1]
    · simp
    · simp [hP.2.2.2.2.1, hP.2.2.2.2.2.1]
    · simp
  · rw [nbCircuit_block_eq]
    by_cases h1 : r.1 = 0 ∧ m.1 = 0
    · rw [if_pos h1, if_neg hrm, zero_add]
      by_cases hrs : r = nbShift m
      · rw [if_pos hrs, hP.2.2.2.2.1]
      · rw [if_neg hrs, Matrix.mul_zero]
    · rw [if_neg h1, if_neg (fun h => hrm h.1), Matrix.mul_zero]
  · rw [nbCircuit_block_eq]
    by_cases h1 : r.1 = 0 ∧ m.1 = 0
    · rw [if_pos h1, if_neg hrm, add_zero]
      by_cases hrm' : r = m
      · rw [if_pos hrm']
        simpa [hP.2.1] using hK.2.2.2.2.2.1
      · rw [if_neg hrm', Matrix.mul_zero]
    · rw [if_neg h1]
      by_cases h2 : r = m ∧ r.1 = 1
      · exfalso
        rcases m with ⟨cm, bm⟩
        have hcm : cm = 1 := (Prod.mk.inj h2.1).1.symm.trans h2.2
        have hSh : nbShift (cm, bm) = (cm, bm) := by simp [nbShift, hcm]
        exact hrm (h2.1.trans hSh.symm)
      · rw [if_neg h2, Matrix.mul_zero]

private lemma nbSubalgebra_offdiag_block_zero {W : Circuit (Fin 3)} (hW : IsNBSubalgebra W)
    (r m0 m1 : Bus (Fin 3)) (hne : m0 ≠ m1) :
    case4Block W r m0 * nbOmegaMat * (case4Block W r m1)ᴴ = 0 := by
  obtain ⟨hc, hd, σ, hs⟩ := hW
  have hP := nbP1_props
  have hOm : nbOmegaMat = nbP1 * nbOmegaMat * nbP1 + nbP2 * nbOmegaMat * nbP2 := by
    calc nbOmegaMat = (nbP1 + nbP2) * nbOmegaMat * (nbP1 + nbP2) := by
            rw [hP.2.2.2.2.2.2, Matrix.one_mul, Matrix.mul_one]
      _ = nbP1 * nbOmegaMat * nbP1 + nbP1 * nbOmegaMat * nbP2 +
          nbP2 * nbOmegaMat * nbP1 + nbP2 * nbOmegaMat * nbP2 := by
            simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = nbP1 * nbOmegaMat * nbP1 + nbP2 * nbOmegaMat * nbP2 := by
            rw [nbOmega_block_orth.1, nbOmega_block_orth.2, add_zero, add_zero]
  rw [hOm, Matrix.mul_add, Matrix.add_mul]
  have hT1 : case4Block W r m0 * (nbP1 * nbOmegaMat * nbP1) * (case4Block W r m1)ᴴ = 0 := by
    have hC0 := (nb_comm_P1_P2 (hc r m0)).1
    have hC1 := (nb_comm_P1_P2 (hc r m1)).1
    by_cases hr0 : r = m0
    · have hr1 : r ≠ m1 := hr0 ▸ hne
      have hAdj : nbP1 * (case4Block W r m1)ᴴ = (nbP1 * case4Block W r m1)ᴴ := by
        calc nbP1 * (case4Block W r m1)ᴴ = nbP1ᴴ * (case4Block W r m1)ᴴ := by rw [hP.1]
          _ = (case4Block W r m1 * nbP1)ᴴ := (Matrix.conjTranspose_mul _ _).symm
          _ = (nbP1 * case4Block W r m1)ᴴ := by rw [hC1]
      calc case4Block W r m0 * (nbP1 * nbOmegaMat * nbP1) * (case4Block W r m1)ᴴ
          = case4Block W r m0 * nbP1 * nbOmegaMat * (nbP1 * (case4Block W r m1)ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = case4Block W r m0 * nbP1 * nbOmegaMat * (nbP1 * case4Block W r m1)ᴴ := by rw [hAdj]
        _ = 0 := by rw [hd r m1 hr1, Matrix.conjTranspose_zero, Matrix.mul_zero]
    · calc case4Block W r m0 * (nbP1 * nbOmegaMat * nbP1) * (case4Block W r m1)ᴴ
          = (case4Block W r m0 * nbP1) * nbOmegaMat * nbP1 * (case4Block W r m1)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = (nbP1 * case4Block W r m0) * nbOmegaMat * nbP1 * (case4Block W r m1)ᴴ := by rw [← hC0]
        _ = 0 := by rw [hd r m0 hr0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hT2 : case4Block W r m0 * (nbP2 * nbOmegaMat * nbP2) * (case4Block W r m1)ᴴ = 0 := by
    have hC0 := (nb_comm_P1_P2 (hc r m0)).2
    have hC1 := (nb_comm_P1_P2 (hc r m1)).2
    by_cases hr0 : r = σ m0
    · have hr1 : r ≠ σ m1 := fun h => hne (σ.injective (hr0.symm.trans h))
      have hAdj : nbP2 * (case4Block W r m1)ᴴ = (nbP2 * case4Block W r m1)ᴴ := by
        calc nbP2 * (case4Block W r m1)ᴴ = nbP2ᴴ * (case4Block W r m1)ᴴ := by rw [hP.2.1]
          _ = (case4Block W r m1 * nbP2)ᴴ := (Matrix.conjTranspose_mul _ _).symm
          _ = (nbP2 * case4Block W r m1)ᴴ := by rw [hC1]
      calc case4Block W r m0 * (nbP2 * nbOmegaMat * nbP2) * (case4Block W r m1)ᴴ
          = case4Block W r m0 * nbP2 * nbOmegaMat * (nbP2 * (case4Block W r m1)ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = case4Block W r m0 * nbP2 * nbOmegaMat * (nbP2 * case4Block W r m1)ᴴ := by rw [hAdj]
        _ = 0 := by rw [hs r m1 hr1, Matrix.conjTranspose_zero, Matrix.mul_zero]
    · calc case4Block W r m0 * (nbP2 * nbOmegaMat * nbP2) * (case4Block W r m1)ᴴ
          = (case4Block W r m0 * nbP2) * nbOmegaMat * nbP2 * (case4Block W r m1)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = (nbP2 * case4Block W r m0) * nbOmegaMat * nbP2 * (case4Block W r m1)ᴴ := by rw [← hC0]
        _ = 0 := by rw [hs r m0 hr0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  rw [hT1, hT2, add_zero]

private lemma nb_compressedEffect_eq_trace (W : Circuit (Fin 3)) (r m0 m1 : Bus (Fin 3)) :
    compressedEffect nbOmegaMat W r m0 m1 =
      (case4Block W r m1 * nbOmegaMat * (case4Block W r m0)ᴴ).trace := by
  have hInner (q p : Path) :
      (Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * W) (q, m0) (p, m1) =
        ∑ x : Path, star (W (x, r) (q, m0)) * W (x, r) (p, m1) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.single_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus (Fin 3))]
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy; exact Finset.sum_eq_zero fun k _ => by simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk
      refine Finset.sum_eq_zero fun x _ => ?_
      have hZ : (∑ y : Path, ∑ k' : Bus (Fin 3),
          star (W (y, k') (q, m0)) * ((if y = x then 1 else 0) * if r = k' ∧ r = k then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k' _ => by simp [Ne.symm hk]
      rw [hZ, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [compressedEffect, hInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, case4Block]
  have hL : (∑ p : Path, ∑ q : Path, nbOmegaMat p q * ∑ x : Path, star (W (x, r) (q, m0)) * W (x, r) (p, m1)) =
      ∑ p : Path, ∑ q : Path, ∑ x : Path, W (x, r) (p, m1) * nbOmegaMat p q * star (W (x, r) (q, m0)) := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  have hR : (∑ x : Path, ∑ q : Path, (∑ p : Path, W (x, r) (p, m1) * nbOmegaMat p q) * star (W (x, r) (q, m0))) =
      ∑ x : Path, ∑ q : Path, ∑ p : Path, W (x, r) (p, m1) * nbOmegaMat p q * star (W (x, r) (q, m0)) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => by rw [Finset.sum_mul]
  rw [hL, hR]
  calc (∑ p, ∑ q, ∑ x, W (x, r) (p, m1) * nbOmegaMat p q * star (W (x, r) (q, m0)))
      = ∑ p, ∑ x, ∑ q, W (x, r) (p, m1) * nbOmegaMat p q * star (W (x, r) (q, m0)) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ x, ∑ p, ∑ q, W (x, r) (p, m1) * nbOmegaMat p q * star (W (x, r) (q, m0)) := Finset.sum_comm
    _ = ∑ x, ∑ q, ∑ p, W (x, r) (p, m1) * nbOmegaMat p q * star (W (x, r) (q, m0)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm

private lemma nb_compressedEffect_offdiag {W : Circuit (Fin 3)} (hW : IsNBSubalgebra W)
    (r m0 m1 : Bus (Fin 3)) (hne : m0 ≠ m1) :
    compressedEffect nbOmegaMat W r m0 m1 = 0 := by
  rw [nb_compressedEffect_eq_trace, nbSubalgebra_offdiag_block_zero hW r m1 m0 hne.symm,
    Matrix.trace_zero]

private lemma nbK1_trace : (nbK1 * nbOmegaMat * nbK1ᴴ).trace = (1 / 3 : ℂ) := by
  have hEq : (nbK1 * nbOmegaMat * nbK1ᴴ).trace = (nbP1 * nbOmegaMat).trace := by
    calc (nbK1 * nbOmegaMat * nbK1ᴴ).trace
        = (nbK1ᴴ * (nbK1 * nbOmegaMat)).trace := Matrix.trace_mul_comm _ _
      _ = ((nbK1ᴴ * nbK1) * nbOmegaMat).trace := by rw [Matrix.mul_assoc]
      _ = (nbP1 * nbOmegaMat).trace := by rw [nbK1_props.1]
  rw [hEq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
    nbP1, nbOmegaMat, nbPxp, nbPxm, nbPyp, nbPxpMat, nbPxmMat, nbPypMat,
    Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf; try rw [Complex.I_sq]; norm_num

private lemma nbP2_trace : (nbP2 * nbOmegaMat * nbP2ᴴ).trace = (2 / 3 : ℂ) := by
  have hEq : (nbP2 * nbOmegaMat * nbP2ᴴ).trace = (nbP2 * nbOmegaMat).trace := by
    calc (nbP2 * nbOmegaMat * nbP2ᴴ).trace
        = (nbP2ᴴ * (nbP2 * nbOmegaMat)).trace := Matrix.trace_mul_comm _ _
      _ = ((nbP2 * nbP2) * nbOmegaMat).trace := by rw [nbP1_props.2.1, Matrix.mul_assoc]
      _ = (nbP2 * nbOmegaMat).trace := by rw [nbP1_props.2.2.2.1]
  rw [hEq]
  have hSum : (nbP1 * nbOmegaMat).trace + (nbP2 * nbOmegaMat).trace = nbOmegaMat.trace := by
    rw [← Matrix.trace_add, ← Matrix.add_mul, nbP1_props.2.2.2.2.2.2, Matrix.one_mul]
  have hP1 : (nbP1 * nbOmegaMat).trace = (1 / 3 : ℂ) := by
    rw [← nbK1_trace]
    calc (nbP1 * nbOmegaMat).trace = ((nbK1ᴴ * nbK1) * nbOmegaMat).trace := by rw [nbK1_props.1]
      _ = (nbK1ᴴ * (nbK1 * nbOmegaMat)).trace := by rw [Matrix.mul_assoc]
      _ = (nbK1 * nbOmegaMat * nbK1ᴴ).trace := Matrix.trace_mul_comm _ _
  have hTr1 : nbOmegaMat.trace = 1 := nbOmegaDensity.trace_one
  linear_combination hSum - hP1 + hTr1

private lemma nb_compressedEffect_circuit_diag (r m : Bus (Fin 3)) :
    compressedEffect nbOmegaMat nbCircuit r m m =
      if r.1 = 0 ∧ m.1 = 0 then
        (if r = m then (1 / 3 : ℂ) else 0) + (if r = nbShift m then (2 / 3 : ℂ) else 0)
      else if r = m ∧ r.1 = 1 then 1 else 0 := by
  rw [nb_compressedEffect_eq_trace, nbCircuit_block_eq]
  by_cases h1 : r.1 = 0 ∧ m.1 = 0
  · rw [if_pos h1, if_pos h1]
    have hShiftNe : m ≠ nbShift m := by
      rcases m with ⟨cm, bm⟩
      have hcm : cm = 0 := h1.2; subst hcm
      intro hEq; have hb := (Prod.mk.inj hEq).2; fin_cases bm <;> simp at hb
    by_cases hrm : r = m
    · have hne : r ≠ nbShift m := hrm ▸ hShiftNe
      rw [if_pos hrm, if_neg hne, if_pos hrm, if_neg hne, add_zero, add_zero, nbK1_trace]
    · by_cases hrs : r = nbShift m
      · rw [if_neg hrm, if_pos hrs, if_neg hrm, if_pos hrs, zero_add, zero_add, nbP2_trace]
      · rw [if_neg hrm, if_neg hrs, if_neg hrm, if_neg hrs, add_zero, add_zero,
          Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : r = m ∧ r.1 = 1
    · rw [if_pos h2, if_pos h2]; simpa using nbOmegaDensity.trace_one
    · rw [if_neg h2, if_neg h2, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]

private lemma nb_kernel_diag_eq_zero (X : CMatrix (Bus (Fin 3)) (Bus (Fin 3)))
    (hKer : InQuantumShadowKernel nbOmegaMat nbCircuit X) (j : Bus (Fin 3)) :
    X j j = 0 := by
  have hTrD (r : Bus (Fin 3)) :
      (∑ m : Bus (Fin 3), compressedEffect nbOmegaMat nbCircuit r m m * X m m) = 0 := by
    have h0 := hKer.1 r
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] at h0
    have hEq : (∑ m : Bus (Fin 3), ∑ k : Bus (Fin 3),
        compressedEffect nbOmegaMat nbCircuit r m k * X k m) =
        ∑ m : Bus (Fin 3), compressedEffect nbOmegaMat nbCircuit r m m * X m m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single m]
      · intro k _ hkm; rw [nb_compressedEffect_offdiag isNBSubalgebra_nbCircuit r m k hkm.symm, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rwa [hEq] at h0
  rcases j with ⟨cj, bj⟩
  fin_cases cj
  · have h0 : X (0, 0) (0, 0) + 2 * X (0, 2) (0, 2) = 0 := by
      have h := hTrD (0, 0)
      simp_rw [nb_compressedEffect_circuit_diag] at h
      rw [Fintype.sum_prod_type, Fin.sum_univ_two] at h
      simp [Fin.sum_univ_three, nbShift] at h
      linear_combination (3 : ℂ) * h
    have h1 : X (0, 1) (0, 1) + 2 * X (0, 0) (0, 0) = 0 := by
      have h := hTrD (0, 1)
      simp_rw [nb_compressedEffect_circuit_diag] at h
      rw [Fintype.sum_prod_type, Fin.sum_univ_two] at h
      simp [Fin.sum_univ_three, nbShift] at h
      linear_combination (3 : ℂ) * h
    have h2 : X (0, 2) (0, 2) + 2 * X (0, 1) (0, 1) = 0 := by
      have h := hTrD (0, 2)
      simp_rw [nb_compressedEffect_circuit_diag] at h
      rw [Fintype.sum_prod_type, Fin.sum_univ_two] at h
      simp [Fin.sum_univ_three, nbShift] at h
      linear_combination (3 : ℂ) * h
    fin_cases bj
    · change X (0, 0) (0, 0) = 0; linear_combination (1 / 9 : ℂ) * (h0 - 2 * h2 + 4 * h1)
    · change X (0, 1) (0, 1) = 0; linear_combination (1 / 9 : ℂ) * (h1 - 2 * h0 + 4 * h2)
    · change X (0, 2) (0, 2) = 0; linear_combination (1 / 9 : ℂ) * (h2 - 2 * h1 + 4 * h0)
  · have h := hTrD (1, bj)
    simp_rw [nb_compressedEffect_circuit_diag] at h
    rw [Fintype.sum_prod_type, Fin.sum_univ_two] at h
    fin_cases bj <;> simpa [Fin.sum_univ_three] using h

private lemma nbSubalgebra_hAnn (W : Circuit (Fin 3)) (hW : IsNBSubalgebra W)
    (X : CMatrix (Bus (Fin 3)) (Bus (Fin 3)))
    (hKer : InQuantumShadowKernel nbOmegaMat nbCircuit X) :
    partialTraceRight (W * (nbOmegaMat ⊗ₖ X) * Wᴴ) = 0 ∧
    (∀ j : Bus (Fin 3), Matrix.trace (compressedEffect nbOmegaMat W j * X) = 0) := by
  have hDiag0 := nb_kernel_diag_eq_zero X hKer
  constructor
  · ext a b
    simp only [partialTraceRight, Matrix.zero_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus (Fin 3))]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hSwap :
        (∑ x : Path, ∑ m1 : Bus (Fin 3),
          (∑ y : Path, ∑ m0 : Bus (Fin 3),
            W (a, r) (y, m0) * (nbOmegaMat y x * X m0 m1)) *
          star (W (b, r) (x, m1))) =
        ∑ m0 : Bus (Fin 3), ∑ m1 : Bus (Fin 3),
          X m0 m1 * (case4Block W r m0 * nbOmegaMat * (case4Block W r m1)ᴴ) a b := by
      have hL :
          (∑ x : Path, ∑ m1 : Bus (Fin 3),
            (∑ y : Path, ∑ m0 : Bus (Fin 3),
              W (a, r) (y, m0) * (nbOmegaMat y x * X m0 m1)) *
            star (W (b, r) (x, m1))) =
          ∑ x : Path, ∑ m1 : Bus (Fin 3), ∑ y : Path, ∑ m0 : Bus (Fin 3),
            X m0 m1 * (W (a, r) (y, m0) * nbOmegaMat y x * star (W (b, r) (x, m1))) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m1 _ => ?_
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m0 _ => by ring
      have hR :
          (∑ m0 : Bus (Fin 3), ∑ m1 : Bus (Fin 3),
            X m0 m1 * (case4Block W r m0 * nbOmegaMat * (case4Block W r m1)ᴴ) a b) =
          ∑ m0 : Bus (Fin 3), ∑ m1 : Bus (Fin 3), ∑ x : Path, ∑ y : Path,
            X m0 m1 * (W (a, r) (y, m0) * nbOmegaMat y x * star (W (b, r) (x, m1))) := by
        refine Finset.sum_congr rfl fun m0 _ => Finset.sum_congr rfl fun m1 _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, case4Block,
          Finset.mul_sum, Finset.sum_mul]
      rw [hL, hR]
      calc (∑ x, ∑ m1, ∑ y, ∑ m0,
              X m0 m1 * (W (a, r) (y, m0) * nbOmegaMat y x * star (W (b, r) (x, m1))))
          = ∑ x, ∑ m1, ∑ m0, ∑ y,
              X m0 m1 * (W (a, r) (y, m0) * nbOmegaMat y x * star (W (b, r) (x, m1))) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m1 _ => Finset.sum_comm
        _ = ∑ x, ∑ m0, ∑ m1, ∑ y,
              X m0 m1 * (W (a, r) (y, m0) * nbOmegaMat y x * star (W (b, r) (x, m1))) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ m0, ∑ x, ∑ m1, ∑ y,
              X m0 m1 * (W (a, r) (y, m0) * nbOmegaMat y x * star (W (b, r) (x, m1))) :=
            Finset.sum_comm
        _ = ∑ m0, ∑ m1, ∑ x, ∑ y,
              X m0 m1 * (W (a, r) (y, m0) * nbOmegaMat y x * star (W (b, r) (x, m1))) :=
            Finset.sum_congr rfl fun m0 _ => Finset.sum_comm
    rw [hSwap]
    refine Finset.sum_eq_zero fun m0 _ => Finset.sum_eq_zero fun m1 _ => ?_
    by_cases hEq : m0 = m1
    · subst hEq; rw [hDiag0 m0, zero_mul]
    · rw [nbSubalgebra_offdiag_block_zero hW r m0 m1 hEq, Matrix.zero_apply, mul_zero]
  · intro j
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m0 _ => Finset.sum_eq_zero fun m1 _ => ?_
    by_cases hEq : m0 = m1
    · subst hEq; rw [hDiag0 m0, mul_zero]
    · rw [nb_compressedEffect_offdiag hW j m0 m1 hEq, zero_mul]

private lemma nbD_unitary :
    (sharedTemporalOp (B := Fin 3) nbLA nbLA)ᴴ * sharedTemporalOp (B := Fin 3) nbLA nbLA = 1 ∧
    sharedTemporalOp (B := Fin 3) nbLA nbLA * (sharedTemporalOp (B := Fin 3) nbLA nbLA)ᴴ = 1 := by
  let D := sharedTemporalOp (B := Fin 3) nbLA nbLA
  have hEntry (p q : Path) (r m : Bus (Fin 3)) :
      D (p, r) (q, m) = if r = m then (nbLA r.1 ⊗ₖ nbLA r.1) p q else 0 := by
    simp only [D, sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
      Matrix.diagonal_apply]
    by_cases hrm : r = m
    · subst hrm
      rw [Finset.sum_eq_single r.1]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hrm]
  have hKronU (c : Qubit) :
      (nbLA c ⊗ₖ nbLA c)ᴴ * (nbLA c ⊗ₖ nbLA c) = 1 ∧
      (nbLA c ⊗ₖ nbLA c) * (nbLA c ⊗ₖ nbLA c)ᴴ = 1 := by
    have hU := nbLA_unit c
    constructor
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU.1, Matrix.one_kronecker_one]
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU.2, Matrix.one_kronecker_one]
  change Dᴴ * D = 1 ∧ D * Dᴴ = 1
  constructor
  · ext ⟨p, r⟩ ⟨q, m⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus (Fin 3)), hEntry]
    by_cases hrm : r = m
    · subst hrm
      have h1 : (∑ x : Path, ∑ k : Bus (Fin 3),
          star (if k = r then (nbLA k.1 ⊗ₖ nbLA k.1) x p else 0) *
          (if k = r then (nbLA k.1 ⊗ₖ nbLA k.1) x q else 0)) =
          ((nbLA r.1 ⊗ₖ nbLA r.1)ᴴ * (nbLA r.1 ⊗ₖ nbLA r.1)) p q := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, (hKronU r.1).1]; simp [Matrix.one_apply]
    · have h0 : (∑ x : Path, ∑ k : Bus (Fin 3),
          star (if k = r then (nbLA k.1 ⊗ₖ nbLA k.1) x p else 0) *
          (if k = m then (nbLA k.1 ⊗ₖ nbLA k.1) x q else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases hkr : k = r
        · subst hkr; simp [hrm]
        · simp [hkr]
      rw [h0]; simp [hrm]
  · ext ⟨p, r⟩ ⟨q, m⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus (Fin 3)), hEntry]
    by_cases hrm : r = m
    · subst hrm
      have h1 : (∑ x : Path, ∑ k : Bus (Fin 3),
          (if r = k then (nbLA r.1 ⊗ₖ nbLA r.1) p x else 0) *
          star (if r = k then (nbLA r.1 ⊗ₖ nbLA r.1) q x else 0)) =
          ((nbLA r.1 ⊗ₖ nbLA r.1) * (nbLA r.1 ⊗ₖ nbLA r.1)ᴴ) p q := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, (hKronU r.1).2]; simp [Matrix.one_apply]
    · have h0 : (∑ x : Path, ∑ k : Bus (Fin 3),
          (if r = k then (nbLA r.1 ⊗ₖ nbLA r.1) p x else 0) *
          star (if m = k then (nbLA m.1 ⊗ₖ nbLA m.1) q x else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases hkr : r = k
        · subst hkr; simp [Ne.symm hrm]
        · simp [hkr]
      rw [h0]; simp [hrm]

/-- **Literal Full `QuantumContext (Fin 3)` Two-Sided Non-Balanced Countermodel `ctx_NB_Fin3`:**
Satisfies EVERY field of `QuantumContext (Fin 3)` — including `Case4Cell_NonBalanced_V2`,
`IsDiagonalB1`, `r_op = 3`, `EquatorA ∧ EquatorB`, `dim ker(ω) ≤ 1`, full-rank `P(T6)` (`6/6`),
and exact `24 × 24` reached comparison — while realizing a strictly NPT column (`-11/75 < 0`)! -/
def ctx_NB_Fin3 : QuantumContext (Fin 3) where
  ω := nbOmegaDensity
  hSep := nbOmega_separable
  LA := nbLA
  LB := nbLA
  hLA_unit := nbLA_unit
  hLB_unit := nbLA_unit
  hLA_sim := nbLA_sim
  hLB_sim := nbLA_sim
  hTO_not_prop := ⟨nbLA_not_prop, nbLA_not_prop⟩
  hTO_not_same_ray_A := nbLA_not_same_ray_A
  hTO_not_same_ray_B := nbLA_not_same_ray_B
  G := {W : Circuit (Fin 3) | (Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧ IsNBSubalgebra W}
  hG_unit := fun _ hW => hW.1
  hG_one := ⟨⟨by simp, by simp⟩, isNBSubalgebra_one⟩
  hG_mul := fun W1 h1 W2 h2 =>
    ⟨⟨by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W1ᴴ, h1.1.1,
            Matrix.one_mul, h2.1.1],
      by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W2, h2.1.2,
            Matrix.one_mul, h1.1.2]⟩,
     isNBSubalgebra_mul h1.2 h2.2⟩
  hG_adj := fun W hW => ⟨⟨by simpa using hW.1.2, by simpa using hW.1.1⟩, isNBSubalgebra_adj hW.2⟩
  hD_mem := ⟨nbD_unitary, isNBSubalgebra_D⟩
  T := nbCircuit
  hT_mem := ⟨nbCircuit_unitary, isNBSubalgebra_nbCircuit⟩
  hAnn := fun W hW X hKer => nbSubalgebra_hAnn W hW.2 X hKer

private lemma ctx_NB_Fin3_isDiagonalB1 : IsDiagonalB1 ctx_NB_Fin3 :=
  (isDiagonalB1_iff_effects_diag ctx_NB_Fin3).mpr fun k i j hij =>
    nb_compressedEffect_offdiag isNBSubalgebra_nbCircuit k i j hij

private lemma ctx_NB_Fin3_equator :
    EquatorA ctx_NB_Fin3.ω.matrix ∧ EquatorB ctx_NB_Fin3.ω.matrix := by
  constructor
  · intro b1 b2
    fin_cases b1 <;> fin_cases b2 <;>
      (simp [ctx_NB_Fin3, nbOmegaDensity, nbOmegaMat, nbPxp, nbPxm, nbPyp,
        nbPxpMat, nbPxmMat, nbPypMat]; try ring)
  · intro a1 a2
    fin_cases a1 <;> fin_cases a2 <;>
      (simp [ctx_NB_Fin3, nbOmegaDensity, nbOmegaMat, nbPxp, nbPxm, nbPyp,
        nbPxpMat, nbPxmMat, nbPypMat]; try ring)

private lemma ctx_NB_Fin3_nonbalanced : Case4Cell_NonBalanced_V2 ctx_NB_Fin3 := by
  intro hBal
  have h01 : ctx_NB_Fin3.ω.matrix (0, 0) (0, 1) = 0 := hBal.2.2.1
  have hVal : ctx_NB_Fin3.ω.matrix (0, 0) (0, 1) = -(Complex.I / 12) := by
    simp only [ctx_NB_Fin3, nbOmegaDensity, nbOmegaMat, nbPxp, nbPxm, nbPyp,
      nbPxpMat, nbPxmMat, nbPypMat, Matrix.add_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  rw [hVal] at h01
  have hI : Complex.I = 0 := by linear_combination -(12 : ℂ) * h01
  exact Complex.I_ne_zero hI

private lemma ctx_NB_Fin3_finrank_sliceSubspaceA :
    Module.finrank ℂ (sliceSubspaceA ctx_NB_Fin3.ω.matrix) = 3 := by
  let b : Fin 3 → CMatrix Qubit Qubit := ![(1 : CMatrix Qubit Qubit), nbX, nbY]
  have hLinInd : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h00 := congrFun (congrFun hc 0) 0
    have h01 := congrFun (congrFun hc 0) 1
    have h10 := congrFun (congrFun hc 1) 0
    simp [Fin.sum_univ_three, b, nbX, nbY] at h00 h01 h10
    have hc0 : c 0 = 0 := h00
    have hc1 : c 1 = 0 := by linear_combination (2 : ℂ)⁻¹ * (h01 + h10)
    have hc2 : c 2 = 0 := by
      have hI : Complex.I * c 2 = 0 := by linear_combination (2 : ℂ)⁻¹ * (h10 - h01)
      exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
    intro i; fin_cases i <;> assumption
  have hRange : sliceSubspaceA ctx_NB_Fin3.ω.matrix = Submodule.span ℂ (Set.range b) := by
    apply le_antisymm
    · rintro _ ⟨O, rfl⟩
      have hDecomp : sliceALinear ctx_NB_Fin3.ω.matrix O =
          ((O 0 0 + O 1 1) / 4 + (Complex.I / 12) * (O 0 1 - O 1 0)) • b 0 +
          ((O 0 1 + O 1 0) / 6) • b 1 +
          ((O 0 0 + O 1 1) / 12 + (Complex.I / 12) * (O 0 1 - O 1 0)) • b 2 := by
        ext a1 a2
        fin_cases a1 <;> fin_cases a2 <;>
          (simp [sliceALinear, sliceA, ctx_NB_Fin3, nbOmegaDensity, nbOmegaMat,
            nbPxp, nbPxm, nbPyp, nbPxpMat, nbPxmMat, nbPypMat, b, nbX, nbY, Fin.sum_univ_two];
           ring)
      rw [hDecomp]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      fin_cases i
      · refine ⟨(3 : ℂ) • (1 : CMatrix Qubit Qubit) - (3 : ℂ) • nbY, ?_⟩
        ext a1 a2
        fin_cases a1 <;> fin_cases a2 <;>
          (simp [sliceALinear, sliceA, ctx_NB_Fin3, nbOmegaDensity, nbOmegaMat,
            nbPxp, nbPxm, nbPyp, nbPxpMat, nbPxmMat, nbPypMat, Fin.sum_univ_two, b, nbY];
           ring_nf; simp [Complex.I_sq, hI3]; try ring)
      · refine ⟨(3 : ℂ) • nbX, ?_⟩
        ext a1 a2
        fin_cases a1 <;> fin_cases a2 <;>
          (simp [sliceALinear, sliceA, ctx_NB_Fin3, nbOmegaDensity, nbOmegaMat,
            nbPxp, nbPxm, nbPyp, nbPxpMat, nbPxmMat, nbPypMat, Fin.sum_univ_two, b, nbX];
           ring)
      · refine ⟨-(3 : ℂ) • (1 : CMatrix Qubit Qubit) + (9 : ℂ) • nbY, ?_⟩
        ext a1 a2
        fin_cases a1 <;> fin_cases a2 <;>
          (simp [sliceALinear, sliceA, ctx_NB_Fin3, nbOmegaDensity, nbOmegaMat,
            nbPxp, nbPxm, nbPyp, nbPxpMat, nbPxmMat, nbPypMat, Fin.sum_univ_two, b, nbY];
           ring_nf; simp [Complex.I_sq, hI3]; try ring)
  rw [hRange, finrank_span_eq_card hLinInd, Fintype.card_fin]

private lemma ctx_NB_Fin3_exact_reached_comparison :
    ctx_NB_Fin3.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj (B := Fin 3) 0 - orderProj 1)) * ctx_NB_Fin3.T *
      (ctx_NB_Fin3.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin 3)) (Bus (Fin 3)))) =
    ctx_NB_Fin3.ω.matrix ⊗ₖ (orderProj (B := Fin 3) 0 - orderProj 1) := by
  let Zord : CMatrix (Bus (Fin 3)) (Bus (Fin 3)) := orderProj (B := Fin 3) 0 - orderProj 1
  have hZentry (r m : Bus (Fin 3)) :
      Zord r m = if r = m then (if r.1 = 0 then (1 : ℂ) else -1) else 0 := by
    simp only [Zord, Matrix.sub_apply, orderProj, Matrix.diagonal_apply]
    by_cases hrm : r = m
    · subst hrm; rcases r with ⟨c, b⟩; fin_cases c <;> simp
    · simp [hrm]
  have hComm : ((1 : CMatrix Path Path) ⊗ₖ Zord) * nbCircuit =
      nbCircuit * ((1 : CMatrix Path Path) ⊗ₖ Zord) := by
    ext ⟨p, r⟩ ⟨q, m⟩
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hZentry,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus (Fin 3))]
    have hL : (∑ x : Path, ∑ k : Bus (Fin 3),
        (if p = x then (1 : ℂ) else 0) * (if r = k then (if r.1 = 0 then 1 else -1) else 0) *
          nbCircuit (x, k) (q, m)) =
        (if r.1 = 0 then (1 : ℂ) else -1) * nbCircuit (p, r) (q, m) := by
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hx; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : (∑ x : Path, ∑ k : Bus (Fin 3),
        nbCircuit (p, r) (x, k) *
          ((if x = q then (1 : ℂ) else 0) * (if k = m then (if k.1 = 0 then 1 else -1) else 0))) =
        nbCircuit (p, r) (q, m) * (if m.1 = 0 then (1 : ℂ) else -1) := by
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hx; exact Finset.sum_eq_zero fun k _ => by simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR]
    by_cases hOrd : r.1 = m.1
    · rw [hOrd, mul_comm]
    · have hV0 : nbCircuit (p, r) (q, m) = 0 := by
        simp only [nbCircuit]
        have h1 : ¬ (r.1 = 0 ∧ m.1 = 0) := fun h => hOrd (h.1.trans h.2.symm)
        have h2 : ¬ (r = m ∧ r.1 = 1) := fun h => hOrd (congrArg Prod.fst h.1)
        simp only [h1, h2, ↓reduceIte]
      rw [hV0, mul_zero, zero_mul]
  change nbCircuitᴴ * ((1 : CMatrix Path Path) ⊗ₖ Zord) * nbCircuit *
    (nbOmegaMat ⊗ₖ (1 : CMatrix (Bus (Fin 3)) (Bus (Fin 3)))) = nbOmegaMat ⊗ₖ Zord
  calc nbCircuitᴴ * ((1 : CMatrix Path Path) ⊗ₖ Zord) * nbCircuit * (nbOmegaMat ⊗ₖ 1)
      = nbCircuitᴴ * (((1 : CMatrix Path Path) ⊗ₖ Zord) * nbCircuit) * (nbOmegaMat ⊗ₖ 1) := by
        simp only [Matrix.mul_assoc]
    _ = nbCircuitᴴ * (nbCircuit * ((1 : CMatrix Path Path) ⊗ₖ Zord)) * (nbOmegaMat ⊗ₖ 1) := by
        rw [hComm]
    _ = (nbCircuitᴴ * nbCircuit) * ((1 : CMatrix Path Path) ⊗ₖ Zord) * (nbOmegaMat ⊗ₖ 1) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : CMatrix Path Path) ⊗ₖ Zord) * (nbOmegaMat ⊗ₖ 1) := by
        rw [nbCircuit_unitary.1, Matrix.one_mul]
    _ = nbOmegaMat ⊗ₖ Zord := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private lemma ctx_NB_Fin3_col00_not_ppt :
    ¬ (Classification.partialTranspose (partialTraceRight
        (ctx_NB_Fin3.T * (ctx_NB_Fin3.ω.matrix ⊗ₖ matUnit (0, 0) (0, 0)) * ctx_NB_Fin3.Tᴴ))).PosSemidef := by
  intro hPSD
  let M : CMatrix Path Path :=
    partialTraceRight (ctx_NB_Fin3.T * (ctx_NB_Fin3.ω.matrix ⊗ₖ matUnit (0, 0) (0, 0)) * ctx_NB_Fin3.Tᴴ)
  have hM_eq : M = nbK1 * nbOmegaMat * nbK1ᴴ + nbP2 * nbOmegaMat * nbP2ᴴ := by
    have hSum : M = ∑ r : Bus (Fin 3),
        case4Block nbCircuit r (0, 0) * nbOmegaMat * (case4Block nbCircuit r (0, 0))ᴴ := by
      dsimp only [M, ctx_NB_Fin3, nbOmegaDensity]
      exact partialTraceRight_offdiag_sum nbCircuit nbOmegaMat (0, 0) (0, 0)
    rw [hSum, ← Finset.sum_subset (Finset.subset_univ ({(0, 0), (0, 1)} : Finset (Bus (Fin 3)))),
      Finset.sum_pair (by decide)]
    · have hB0 : case4Block nbCircuit (0, 0) (0, 0) = nbK1 := by rw [nbCircuit_block_00]; simp
      have hB1 : case4Block nbCircuit (0, 1) (0, 0) = nbP2 := by rw [nbCircuit_block_00]; simp
      rw [hB0, hB1]
    · intro ⟨c, b⟩ _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hr
      have hBlk0 : case4Block nbCircuit (c, b) (0, 0) = 0 := by
        rw [nbCircuit_block_00]
        fin_cases c <;> fin_cases b
        · exact (hr.1 ⟨rfl, rfl⟩).elim
        · exact (hr.2 ⟨rfl, rfl⟩).elim
        · simp
        · simp
        · simp
        · simp
      rw [hBlk0, Matrix.zero_mul, Matrix.zero_mul]
  let v : Path → ℂ := fun p =>
    if p = (0, 0) then (-2 : ℂ) else if p = (0, 1) then -Complex.I else if p = (1, 1) then 1 else 0
  have hNonneg := hPSD.dotProduct_mulVec_nonneg v
  change 0 ≤ star v ⬝ᵥ (Classification.partialTranspose M).mulVec v at hNonneg
  have hQF : star v ⬝ᵥ (Classification.partialTranspose M).mulVec v =
      4 * M (0, 0) (0, 0) + 2 * Complex.I * M (0, 1) (0, 0) - 2 * M (0, 1) (1, 0) -
      2 * Complex.I * M (0, 0) (0, 1) + M (0, 1) (0, 1) + Complex.I * M (0, 1) (1, 1) -
      2 * M (1, 0) (0, 1) - Complex.I * M (1, 1) (0, 1) + M (1, 1) (1, 1) := by
    simp [dotProduct, Matrix.mulVec, Classification.partialTranspose,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, v, map_ofNat]
    ring_nf; rw [Complex.I_sq]; ring
  let omVal : CMatrix Path Path := fun p q =>
    if p = q then (1 / 4 : ℂ)
    else if (p = (0, 0) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (0, 0)) then (1 / 12 : ℂ)
    else if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then (1 / 4 : ℂ)
    else if (p = (0, 0) ∧ q = (0, 1)) ∨ (p = (0, 0) ∧ q = (1, 0)) ∨
            (p = (0, 1) ∧ q = (1, 1)) ∨ (p = (1, 0) ∧ q = (1, 1)) then -(Complex.I / 12)
    else Complex.I / 12
  have hOmEq : nbOmegaMat = omVal := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      (simp [nbOmegaMat, nbPxp, nbPxm, nbPyp, nbPxpMat, nbPxmMat, nbPypMat, omVal];
       try (ring_nf; try rw [Complex.I_sq]; ring))
  have hM_val : M = nbK1 * omVal * nbK1ᴴ + nbP2 * omVal * nbP2ᴴ := by rw [hM_eq, hOmEq]
  have hM00 : M (0, 0) (0, 0) = 43 / 300 := by
    rw [hM_val]
    simp [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      nbK1, nbP2, nbP1, omVal, map_ofNat, map_div₀, Complex.conj_I]
    ring
  have hM01 : M (0, 0) (0, 1) = -49 * Complex.I / 300 := by
    rw [hM_val]
    simp [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      nbK1, nbP2, nbP1, omVal, map_ofNat, map_div₀, Complex.conj_I]
    ring
  have hM10 : M (0, 1) (0, 0) = 49 * Complex.I / 300 := by
    rw [hM_val]
    simp [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      nbK1, nbP2, nbP1, omVal, map_ofNat, map_div₀, Complex.conj_I]
    ring
  have hM11 : M (0, 1) (0, 1) = 107 / 300 := by
    rw [hM_val]
    simp [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      nbK1, nbP2, nbP1, omVal, map_ofNat, map_div₀, Complex.conj_I]
    ring_nf; rw [Complex.I_sq]; norm_num
  have hM12 : M (0, 1) (1, 0) = 43 / 300 := by
    rw [hM_val]
    simp [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      nbK1, nbP2, nbP1, omVal, map_ofNat, map_div₀, Complex.conj_I]
    ring_nf; rw [Complex.I_sq]; norm_num
  have hM21 : M (1, 0) (0, 1) = 43 / 300 := by
    rw [hM_val]
    simp [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      nbK1, nbP2, nbP1, omVal, map_ofNat, map_div₀, Complex.conj_I]
    ring_nf; rw [Complex.I_sq]; norm_num
  have hM13 : M (0, 1) (1, 1) = -Complex.I / 300 := by
    rw [hM_val]
    simp [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      nbK1, nbP2, nbP1, omVal, map_ofNat, map_div₀, Complex.conj_I]
    ring
  have hM31 : M (1, 1) (0, 1) = Complex.I / 300 := by
    rw [hM_val]
    simp [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      nbK1, nbP2, nbP1, omVal, map_ofNat, map_div₀, Complex.conj_I]
    ring
  have hM33 : M (1, 1) (1, 1) = 43 / 300 := by
    rw [hM_val]
    simp [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      nbK1, nbP2, nbP1, omVal, map_ofNat, map_div₀, Complex.conj_I]
    ring
  have hEval : star v ⬝ᵥ (Classification.partialTranspose M).mulVec v = ((-11 / 75 : ℝ) : ℂ) := by
    rw [hQF, hM00, hM01, hM10, hM11, hM12, hM21, hM13, hM31, hM33]
    push_cast; ring_nf; rw [Complex.I_sq]; norm_num
  rw [hEval, Complex.nonneg_iff, Complex.ofReal_re] at hNonneg
  norm_num at hNonneg

/-- **HEADLINE MACHINE-CHECKED NON-BALANCED WORD-INDEPENDENT IMPOSSIBILITY THEOREM:**
Exhibits `ctx_NB_Fin3 : QuantumContext (Fin 3)` inside `B1_CASE4_C1_NONBALANCED_V2`
(`Case4Cell_NonBalanced_V2`, two-sided non-balanced `om_nb3`, `IsDiagonalB1`, `r_op = 3`,
`dim ker(ω) ≤ 1`, `EquatorA ∧ EquatorB`, full-rank `P(T6)` (`6/6`), exact `24 × 24` reached
comparison) whose column `(0, 0)` is **STRICTLY NPT** (`-11/75 < 0`).

Permanently proves in Lean 4 that NO word-independent proof omitting `ctx.T = localCircuit word`
and `hGenA`/`hGenB` can ever close `B1_CASE4_C1_NONBALANCED_V2`! -/
theorem b1_case4_nb_word_indep_npt :
    ∃ ctx : QuantumContext (Fin 3),
      IsDiagonalB1 ctx ∧
      Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3 ∧
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ctx.ω.matrix)) ≤ 1 ∧
      EquatorA ctx.ω.matrix ∧
      EquatorB ctx.ω.matrix ∧
      Case4Cell_NonBalanced_V2 ctx ∧
      ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj (B := Fin 3) 0 - orderProj 1)) * ctx.T *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin 3)) (Bus (Fin 3)))) =
        ctx.ω.matrix ⊗ₖ (orderProj (B := Fin 3) 0 - orderProj 1) ∧
      ¬ (Classification.partialTranspose (partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit (0, 0) (0, 0)) * ctx.Tᴴ))).PosSemidef :=
  ⟨ctx_NB_Fin3, ctx_NB_Fin3_isDiagonalB1, ctx_NB_Fin3_finrank_sliceSubspaceA,
   b1_case4_finrank_ker_le_one ctx_NB_Fin3.hSep ctx_NB_Fin3_finrank_sliceSubspaceA,
   ctx_NB_Fin3_equator.1, ctx_NB_Fin3_equator.2, ctx_NB_Fin3_nonbalanced,
   ctx_NB_Fin3_exact_reached_comparison, ctx_NB_Fin3_col00_not_ppt⟩

end Case4NonBalancedFin3Countermodel

end SixBirdsQGGR.Verdict
