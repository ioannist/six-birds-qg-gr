import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIClockedOrbitAndNonProductClose

/-!
# Two-Site Non-Product Unconditional Closures, Pure-State Scalar-`K` Engine,
Arbitrary-Rank `Tᴴ` Block Orthogonality, and Prefix/Suffix Peeling for `V2.V.ROWS.Q.2.II`

**Wave:** `WAVE-20261202C-II-TWOSITE-NONPRODUCT-UNIFORM-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.2.II` | **Route:** `ROUTE-II-REACHED-ORDER-SCHUR` (Round 13)
**Strictly Additive Child of Frozen Module #198**
(`HeadlineShadowGQuantumB2NativeR2IIClockedOrbitAndNonProductClose.lean`).

## Mathematical Architecture (Arbitrary Finite Nonempty `B`, Literal `1 / 100, 1 / 1000`)

1. **Section 1 — UNCONDITIONAL Arbitrary-`|B|` Two-Site Bus-Controlled Post-Processing Schur Closure:**
   - Defines `busControlledLocal UA UB := ∑ r, (UA r ⊗ₖ UB r) ⊗ₖ E_{r,r}`, `busControlledA`,
     and `busControlledB`.
   - Proves `busControlledLocal_localLiftA_isPSDProductSum` and
     `busControlledLocal_localLiftB_isPSDProductSum` (with optional local pre-processing
     `(WA ⊗ₖ WB) ⊗ₖ 1`): EVERY two-site non-product circuit of shape
     `busControlledLocal UA UB * localLiftA U * ((WA ⊗ₖ WB) ⊗ₖ 1)` (or `localLiftB V` dual)
     satisfies exact `IsPSDProductSum` ⇒ exact PPT ⇒ `(reachedOrderSchurForm s z).PosSemidef`
     for all `s ∈ {±1}` and all sector `z`, closing `POST_2L_pure`, `POST_2L_full`, and all
     arbitrary-`|B|` generalizations at literal `1 / 100, 1 / 1000` with ZERO `hExit`!

2. **Section 2 — UNCONDITIONAL Arbitrary-`|B|` Two-Site Pre-Bus-Controlled Entangling Closure
   (`T = localLiftA U * busControlledB W_B` on Site-B-Pure `ω` & `A ↔ B` Dual):**
   - Uses `localLiftA U ∈ ctx.G` AND `ctx.T = localLiftA U * busControlledB W_B ∈ ctx.G` on
     edge-pair kernel probes `X = H j₀ i₀ • E_{i,j} - H j i • E_{i₀,j₀} ∈ Ker_T` to prove
     the exact Kronecker-product dichotomy:
       `(H j i • M_A(i₀, j₀)) ⊗ₖ (|β_i⟩⟨β_j| - |β_{i₀}⟩⟨β_{j₀}|) = 0`.
   - In BOTH branches (`M_A(i₀, j₀) = 0` OR `∀ k ∈ S_H, β_k = c_k • β₀`), constructs an explicit
     `IsPSDProductSum` decomposition of `terminalMatter ctx (z zᴴ)` for EVERY `z : Label B → ℂ`,
     proving `(reachedOrderSchurForm ctx Ktilde hKh s z).PosSemidef` unconditionally across
     ARBITRARY finite nonempty `B`, ARBITRARY `K`, ARBITRARY `H`, ARBITRARY `U`, ARBITRARY `W_B`!
   - Exports standalone model-level literal `1/100, 1/1000` exclusions for both `localLiftA * busControlledB`
     and `localLiftB * busControlledA` (ZERO `hExit`, ZERO `hOrbitSepExit`, ZERO `hStrictII_data`!).

3. **Section 3 — UNCONDITIONAL Arbitrary-`|B|` Pure-State (`ω * ω = ω`, `rk(ω) = 1`) Automatic Scalar-`K` Engine:**
   - Proves elementary Cauchy–Schwarz projection trace bound `herm_proj_trace_re_ge_one_of_ne_zero`
     (`Pᴴ = P ∧ P * P = P ∧ P ≠ 0 → 1 ≤ (P.trace).re`), deriving `ctx_pure_omega_forces_scalar_K`
     (`ω * ω = ω → Ktilde * ω = ω ∨ Ktilde * ω = -ω`) automatically!
   - Exports unconditional arbitrary-`|B|` pure-state single-sector `H`, two-sign-active `H` `False`
     closure, and same-sign cross-order coarrival necessity + standalone model-level `1/100, 1/1000`
     exclusions (ZERO scalar-`K` hypothesis!).

4. **Section 4 — Arbitrary-Rank, Arbitrary-`K` Universal `W`-Matter Proportionality, `Tᴴ` Zero-Edge
   Block Orthogonality, and Prefix/Suffix Letterwise Peeling:**
   - Proves `ctx_orbit_matter_proportional_to_H` (`H a₀ b₀ • ∑_r W_{r,b} ω W_{r,a}ᴴ = H a b • ∑_r W_{r,b₀} ω W_{r,a₀}ᴴ`)
     for EVERY `W ∈ ctx.G` (dropping full-rank `ω`, exact-block, and scalar `K`!),
   - Proves `ctx_adjoint_zero_edge_block_orthogonality` (for ANY `r₀ ≠ r₁` with `H r₀ r₁ = 0`,
     `∑_i (T_{r₁,i})ᴴ ω T_{r₀,i} = 0` AND `∀ i, D_i^{Tᴴ} r₀ r₁ = 0`), directly killing ALL 5 Suite-3
     circuits including `NSK_2L_twoSign_LA_CB` and `ALT_3L_pure_CB_LA_CB`,
   - Proves `localCircuit_take_mem_G`, `localCircuit_drop_mem_G`, and their adjoints in `ctx.G`.

5. **Section 5 — Upgraded Unified Master Return (`r2_ii_twosite_nonproduct_close`):**
   - Strictly subsumes frozen Module #198's `r2_ii_clocked_orbit_and_nonproduct_schur_close` at literal
     `1 / 100, 1 / 1000` with ZERO `hOrbitSepExit` and ZERO `hStrictII_data`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IITwoSiteNonProductClose

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR1SepClockBoundary
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR2IISandwichMargin
open HeadlineShadowGQuantumB2NativeR2IISectorMargin
open HeadlineShadowGQuantumB2NativeR2IIOrbitSep
open HeadlineShadowGQuantumB2NativeR2IIReachedOrderSchur
open HeadlineShadowGQuantumB2NativeR2IIClockedOrbitAndNonProductClose
open HeadlineShadowGQuantumB2R3EqEqFibreElim hiding matterBlock
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

/-! ### Hoisted Private Linear-Algebra Helpers -/

private lemma isPSDProductSum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Matter)
    (hf : ∀ i ∈ s, IsPSDProductSum (f i)) :
    IsPSDProductSum (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isPSDProductSum_zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isPSDProductSum_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma vecMulVec_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  let colV : CMatrix ι (Fin 1) := Matrix.of fun i _ => v i
  have hEq : Matrix.vecMulVec v (star v) = colV * (1 : CMatrix (Fin 1) (Fin 1)) * colVᴴ := by
    ext i j; simp [colV, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hEq]
  exact (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)).mul_mul_conjTranspose_same colV

private lemma partialTraceRight_posSemidef_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix (Qubit × ι) (Qubit × ι)) (hM : M.PosSemidef) :
    (partialTraceRight M).PosSemidef := by
  have hH : (partialTraceRight M).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply, partialTraceRight, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hE := congrFun (congrFun hM.isHermitian.eq (a, k)) (b, k)
    simpa only [Matrix.conjTranspose_apply] using hE
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v => ?_⟩
  have hRewrite : star v ⬝ᵥ (partialTraceRight M *ᵥ v) =
      ∑ k : ι,
        let w : Qubit × ι → ℂ := fun x => if x.2 = k then v x.1 else 0
        star w ⬝ᵥ (M *ᵥ w) := by
    have hLHS : star v ⬝ᵥ (partialTraceRight M *ᵥ v) =
        ∑ k : ι, ∑ a : Qubit, ∑ b : Qubit, star (v a) * (M (a, k) (b, k) * v b) := by
      simp only [dotProduct, Matrix.mulVec, partialTraceRight, Pi.star_apply, Finset.mul_sum,
        Finset.sum_mul]
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hLHS]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [ite_true]
      conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single k]
      · simp only [ite_true]; rw [Finset.mul_sum]
      · intro k' _ hk'; exact Finset.sum_eq_zero fun b _ => by simp [hk']
      · intro h; exact (h (Finset.mem_univ k)).elim
    · intro k' _ hk'; exact Finset.sum_eq_zero fun a _ => by simp [hk']
    · intro h; exact (h (Finset.mem_univ k)).elim
  rw [hRewrite]
  exact Finset.sum_nonneg fun k _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 _

private lemma kronecker_eq_zero_iff (A B : QMat) :
    A ⊗ₖ B = 0 ↔ A = 0 ∨ B = 0 := by
  constructor
  · intro h
    by_cases hA : A = 0
    · exact Or.inl hA
    · right
      have ⟨a1, a2, ha⟩ : ∃ a1 a2 : Qubit, A a1 a2 ≠ 0 := by
        by_contra hall; push_neg at hall
        exact hA (by ext x y; exact hall x y)
      ext b1 b2
      have hE := congrFun (congrFun h (a1, b1)) (a2, b2)
      simp only [Matrix.kroneckerMap_apply, Matrix.zero_apply] at hE
      exact (mul_eq_zero.mp hE).resolve_left ha
  · rintro (rfl | rfl) <;> ext ⟨a1, b1⟩ ⟨a2, b2⟩ <;> simp [Matrix.kroneckerMap_apply]

private lemma star_dot_self_unitary_mulVec (U : QMat) (hU : Uᴴ * U = 1) (v : Qubit → ℂ) :
    star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
  calc
    star (U *ᵥ v) ⬝ᵥ (U *ᵥ v)
        = star v ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ v)) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
            Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun k _ => by ring
    _ = star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = star v ⬝ᵥ v := by rw [hU, Matrix.one_mulVec]

private lemma star_dot_self_eq_sum_normSq_q (v : Qubit → ℂ) :
    star v ⬝ᵥ v = ∑ a : Qubit, (Complex.normSq (v a) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun a _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]

private lemma vecMulVec_eq_smul_vecMulVec_imp_parallel (u v w : Qubit → ℂ) (c : ℂ)
    (hv : star v ⬝ᵥ v = 1)
    (hEq : Matrix.vecMulVec u (star v) = c • Matrix.vecMulVec w (star w)) :
    ∃ α : ℂ, u = α • w := by
  refine ⟨c * (star w ⬝ᵥ v), ?_⟩
  ext a
  have hSum : ∑ b : Qubit, (Matrix.vecMulVec u (star v)) a b * v b =
      ∑ b : Qubit, (c • Matrix.vecMulVec w (star w)) a b * v b :=
    Finset.sum_congr rfl fun b _ => congrArg (· * v b) (congrFun (congrFun hEq a) b)
  have hL : ∑ b : Qubit, (Matrix.vecMulVec u (star v)) a b * v b = u a := by
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, mul_assoc, ← Finset.mul_sum]
    have h1 : (∑ b : Qubit, star (v b) * v b) = 1 := hv
    rw [h1, mul_one]
  have hR : ∑ b : Qubit, (c • Matrix.vecMulVec w (star w)) a b * v b =
      (c * (star w ⬝ᵥ v)) * w a := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hL, hR] at hSum
  simpa only [Pi.smul_apply, smul_eq_mul] using hSum

private lemma vecMulVec_self_eq_swap_imp_parallel (u v : Qubit → ℂ)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hEq : Matrix.vecMulVec u (star v) = Matrix.vecMulVec v (star u)) :
    ∃ σ : ℂ, v = σ • u ∧ star σ * σ = 1 := by
  let σ : ℂ := star u ⬝ᵥ v
  have hvEq : v = σ • u := by
    ext a
    have hSum : ∑ b : Qubit, (Matrix.vecMulVec v (star u)) a b * u b =
        ∑ b : Qubit, (Matrix.vecMulVec u (star v)) a b * u b :=
      Finset.sum_congr rfl fun b _ => congrArg (· * u b) (congrFun (congrFun hEq.symm a) b)
    have hL : ∑ b : Qubit, (Matrix.vecMulVec v (star u)) a b * u b = v a := by
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, mul_assoc, ← Finset.mul_sum]
      have h1 : (∑ b : Qubit, star (u b) * u b) = 1 := hu
      rw [h1, mul_one]
    have hR : ∑ b : Qubit, (Matrix.vecMulVec u (star v)) a b * u b = (star v ⬝ᵥ u) * u a := by
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hL, hR] at hSum
    have hConj : star v ⬝ᵥ u = σ := by
      have hTr := congrArg Matrix.trace hEq
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply] at hTr
      have h1 : (∑ x : Qubit, u x * star (v x)) = star v ⬝ᵥ u :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      have h2 : (∑ x : Qubit, v x * star (u x)) = σ :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [h1, h2] at hTr
      exact hTr
    rw [hConj] at hSum
    simpa only [Pi.smul_apply, smul_eq_mul] using hSum
  have hNorm : star σ * σ = 1 := by
    have h1 : star (σ • u) ⬝ᵥ (σ • u) = 1 := by rw [← hvEq]; exact hv
    have h2 : star (σ • u) ⬝ᵥ (σ • u) = (star σ * σ) * (star u ⬝ᵥ u) := by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [h2, hu, mul_one] at h1
    exact h1
  exact ⟨σ, hvEq, hNorm⟩

/-! ## Section 1: UNCONDITIONAL Arbitrary-`|B|` Two-Site Bus-Controlled Post-Processing Schur Closure -/

section BusControlledPostProcessing

variable {B : Type} [Fintype B] [DecidableEq B]

/-- General bus-controlled two-site local operator `∑ r, (UA r ⊗ₖ UB r) ⊗ₖ E_{r, r}` on `Whole (Label B)`.
Subsumes `sharedTemporalOp`, `busControlledA`, `busControlledB`, and arbitrary products thereof. -/
def busControlledLocal (UA UB : Label B → QMat) : Gate B :=
  ∑ r : Label B, (UA r ⊗ₖ UB r) ⊗ₖ Matrix.single r r (1 : ℂ)

/-- Bus-controlled Site-A operator `∑ r, (UA r ⊗ₖ 1) ⊗ₖ E_{r, r}`. -/
def busControlledA (UA : Label B → QMat) : Gate B :=
  busControlledLocal UA (fun _ => 1)

/-- Bus-controlled Site-B operator `∑ r, (1 ⊗ₖ UB r) ⊗ₖ E_{r, r}`. -/
def busControlledB (UB : Label B → QMat) : Gate B :=
  busControlledLocal (fun _ => 1) UB

lemma busControlledLocal_apply (UA UB : Label B → QMat)
    (p1 p2 : Path) (r1 r2 : Label B) :
    busControlledLocal UA UB (p1, r1) (p2, r2) =
      if r1 = r2 then (UA r1 ⊗ₖ UB r1) p1 p2 else 0 := by
  simp only [busControlledLocal, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  by_cases hr : r1 = r2
  · subst hr
    rw [Finset.sum_eq_single r1]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ r1)).elim
  · rw [if_neg hr]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hNot : ¬ (k = r1 ∧ k = r2) := fun ⟨h1, h2⟩ => hr (h1.symm.trans h2)
    simp [hNot]

lemma busControlledLocal_conjTranspose (UA UB : Label B → QMat) :
    (busControlledLocal UA UB)ᴴ = busControlledLocal (fun r => (UA r)ᴴ) (fun r => (UB r)ᴴ) := by
  ext ⟨p1, r1⟩ ⟨p2, r2⟩
  simp only [Matrix.conjTranspose_apply, busControlledLocal_apply]
  by_cases hr : r1 = r2
  · subst hr
    simp [Matrix.conjTranspose_apply]
  · simp [hr, Ne.symm hr]

lemma busControlledLocal_mul (UA1 UB1 UA2 UB2 : Label B → QMat) :
    busControlledLocal UA1 UB1 * busControlledLocal UA2 UB2 =
      busControlledLocal (fun r => UA1 r * UA2 r) (fun r => UB1 r * UB2 r) := by
  ext ⟨p1, r1⟩ ⟨p2, r2⟩
  simp only [Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single r1]
  · simp only [busControlledLocal_apply, ite_true]
    by_cases hr : r1 = r2
    · subst hr
      simp only [ite_true]
      have hK := congrFun (congrFun (Matrix.mul_kronecker_mul (UA1 r1) (UA2 r1) (UB1 r1) (UB2 r1)).symm p1) p2
      simpa only [Matrix.mul_apply] using hK
    · simp only [hr, ite_false, mul_zero, Finset.sum_const_zero]
  · intro k _ hk
    exact Finset.sum_eq_zero fun p _ => by simp [busControlledLocal_apply, Ne.symm hk]
  · intro h; exact (h (Finset.mem_univ r1)).elim

lemma busControlledA_mul_busControlledB (UA UB : Label B → QMat) :
    busControlledA UA * busControlledB UB = busControlledLocal UA UB := by
  unfold busControlledA busControlledB
  rw [busControlledLocal_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

/-- Exact block formula for partial trace under `busControlledLocal UA UB`:
`Tr_bus(D_loc * M * D_locᴴ) = ∑ r, (UA r ⊗ₖ UB r) * matterBlock M r r * (UA r ⊗ₖ UB r)ᴴ`! -/
theorem partialTraceRight_busControlledLocal_conj (UA UB : Label B → QMat) (M : Gate B) :
    partialTraceRight (busControlledLocal UA UB * M * (busControlledLocal UA UB)ᴴ) =
      ∑ r : Label B, (UA r ⊗ₖ UB r) * matterBlock M r r * (UA r ⊗ₖ UB r)ᴴ := by
  ext p q
  simp only [partialTraceRight, Matrix.sum_apply, busControlledLocal_conjTranspose]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single r]
  · simp only [busControlledLocal_apply, ite_true]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hInner :
        (∑ z : Whole (Label B), busControlledLocal UA UB (p, r) z * M z (y, r)) =
        ∑ x : Path, (UA r ⊗ₖ UB r) p x * matterBlock M r r x y := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single r]
      · simp [busControlledLocal_apply, matterBlock]
      · intro k _ hk; exact Finset.sum_eq_zero fun x _ => by simp [busControlledLocal_apply, Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ r)).elim
    rw [hInner, Matrix.conjTranspose_kronecker]
  · intro k _ hk
    exact Finset.sum_eq_zero fun y _ => by simp [busControlledLocal_apply, hk]
  · intro h; exact (h (Finset.mem_univ r)).elim

omit [DecidableEq B] in
/-- For any `localLiftA U` and separable `ω`, EACH fixed output bus block `matterBlock (localLiftA U * (ω ⊗ ρ) * (localLiftA U)ᴴ) r r`
is ALREADY `IsPSDProductSum`! -/
theorem localLiftA_matterBlock_diag_isPSDProductSum
    (ω : Matter) (hSep : Classification.SeparableMatrix ω)
    (U : CMatrix (Qubit × Label B) (Qubit × Label B))
    (ρ : BusMat B) (hρ : ρ.PosSemidef) (r : Label B) :
    IsPSDProductSum (matterBlock (localLiftA U * (ω ⊗ₖ ρ) * (localLiftA U)ᴴ) r r) := by
  obtain ⟨ι, _, A_i, B_i, hA, hB, hω⟩ := isPSDProductSum_of_separable hSep
  let Ur : CMatrix Qubit (Qubit × Label B) := Matrix.of fun a x => U (a, r) x
  refine ⟨ι, inferInstance,
    fun k => Ur * (A_i k ⊗ₖ ρ) * Urᴴ,
    B_i,
    fun k => ((hA k).kronecker hρ).mul_mul_conjTranspose_same Ur,
    hB, ?_⟩
  have hSumK : (∑ k : ι, A_i k ⊗ₖ B_i k) ⊗ₖ ρ = ∑ k : ι, (A_i k ⊗ₖ B_i k) ⊗ₖ ρ := by
    ext ⟨p, m⟩ ⟨q, n⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [hω, hSumK, Matrix.mul_sum, Matrix.sum_mul]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [matterBlock, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Ur, Matrix.of_apply,
    Matrix.kroneckerMap_apply]
  have hRHS :
      (∑ x : Qubit × Label B,
        (∑ y : Qubit × Label B, U (a1, r) y * (A_i k y.1 x.1 * ρ y.2 x.2)) *
          star (U (a2, r) x)) * B_i k b1 b2 =
      ∑ x : Whole (Label B),
        (∑ y : Whole (Label B),
          localLiftA U ((a1, b1), r) y *
            ((A_i k y.1.1 x.1.1 * B_i k y.1.2 x.1.2) * ρ y.2 x.2)) *
          star (localLiftA U ((a2, b2), r) x) := by
    symm
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single b2]
    · simp only [localLiftA_apply, ite_true, one_mul]
      have hIn : ∀ xa : Qubit, ∀ xm : Label B,
          (∑ y : Whole (Label B),
            localLiftA U ((a1, b1), r) y *
              ((A_i k y.1.1 xa * B_i k y.1.2 b2) * ρ y.2 xm)) =
          (∑ ya : Qubit, ∑ ym : Label B, U (a1, r) (ya, ym) * (A_i k ya xa * ρ ym xm)) *
            B_i k b1 b2 := by
        intro xa xm
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single b1]
        · simp only [localLiftA_apply, ite_true, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ya _ => Finset.sum_congr rfl fun ym _ => by ring
        · intro yb _ hyb
          exact Finset.sum_eq_zero fun ya _ => Finset.sum_eq_zero fun ym _ => by
            simp [localLiftA_apply, Ne.symm hyb]
        · intro h; exact (h (Finset.mem_univ b1)).elim
      have hStep :
          (∑ xa : Qubit, ∑ xm : Label B,
            (∑ y : Whole (Label B),
              localLiftA U ((a1, b1), r) y *
                ((A_i k y.1.1 xa * B_i k y.1.2 b2) * ρ y.2 xm)) *
              star (U (a2, r) (xa, xm))) =
          (∑ x : Qubit × Label B,
            (∑ y : Qubit × Label B, U (a1, r) y * (A_i k y.1 x.1 * ρ y.2 x.2)) *
              star (U (a2, r) x)) * B_i k b1 b2 := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xa _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun xm _ => ?_
        rw [hIn xa xm, Fintype.sum_prod_type]
        ring
      exact hStep
    · intro xb _ hxb
      exact Finset.sum_eq_zero fun xa _ => Finset.sum_eq_zero fun xm _ => by
        simp [localLiftA_apply, Ne.symm hxb]
    · intro h; exact (h (Finset.mem_univ b2)).elim
  exact hRHS.symm

omit [DecidableEq B] in
/-- Exact `A ↔ B` dual: for any `localLiftB V`, EACH fixed output bus block
`matterBlock (localLiftB V * (ω ⊗ ρ) * (localLiftB V)ᴴ) r r` is `IsPSDProductSum`! -/
theorem localLiftB_matterBlock_diag_isPSDProductSum
    (ω : Matter) (hSep : Classification.SeparableMatrix ω)
    (V : CMatrix (Qubit × Label B) (Qubit × Label B))
    (ρ : BusMat B) (hρ : ρ.PosSemidef) (r : Label B) :
    IsPSDProductSum (matterBlock (localLiftB V * (ω ⊗ₖ ρ) * (localLiftB V)ᴴ) r r) := by
  obtain ⟨ι, _, A_i, B_i, hA, hB, hω⟩ := isPSDProductSum_of_separable hSep
  let Vr : CMatrix Qubit (Qubit × Label B) := Matrix.of fun b x => V (b, r) x
  refine ⟨ι, inferInstance,
    A_i,
    fun k => Vr * (B_i k ⊗ₖ ρ) * Vrᴴ,
    hA,
    fun k => ((hB k).kronecker hρ).mul_mul_conjTranspose_same Vr, ?_⟩
  have hSumK : (∑ k : ι, A_i k ⊗ₖ B_i k) ⊗ₖ ρ = ∑ k : ι, (A_i k ⊗ₖ B_i k) ⊗ₖ ρ := by
    ext ⟨p, m⟩ ⟨q, n⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [hω, hSumK, Matrix.mul_sum, Matrix.sum_mul]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [matterBlock, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vr, Matrix.of_apply,
    Matrix.kroneckerMap_apply]
  have hRHS :
      A_i k a1 a2 *
      (∑ x : Qubit × Label B,
        (∑ y : Qubit × Label B, V (b1, r) y * (B_i k y.1 x.1 * ρ y.2 x.2)) *
          star (V (b2, r) x)) =
      ∑ x : Whole (Label B),
        (∑ y : Whole (Label B),
          localLiftB V ((a1, b1), r) y *
            ((A_i k y.1.1 x.1.1 * B_i k y.1.2 x.1.2) * ρ y.2 x.2)) *
          star (localLiftB V ((a2, b2), r) x) := by
    symm
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a2]
    · simp only [localLiftB_apply, ite_true, one_mul]
      have hIn : ∀ xb : Qubit, ∀ xm : Label B,
          (∑ y : Whole (Label B),
            localLiftB V ((a1, b1), r) y *
              ((A_i k y.1.1 a2 * B_i k y.1.2 xb) * ρ y.2 xm)) =
          A_i k a1 a2 * (∑ yb : Qubit, ∑ ym : Label B, V (b1, r) (yb, ym) * (B_i k yb xb * ρ ym xm)) := by
        intro xb xm
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a1]
        · simp only [localLiftB_apply, ite_true, one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun yb _ => Finset.sum_congr rfl fun ym _ => by ring
        · intro ya _ hya
          exact Finset.sum_eq_zero fun yb _ => Finset.sum_eq_zero fun ym _ => by
            simp [localLiftB_apply, Ne.symm hya]
        · intro h; exact (h (Finset.mem_univ a1)).elim
      have hStep :
          (∑ xb : Qubit, ∑ xm : Label B,
            (∑ y : Whole (Label B),
              localLiftB V ((a1, b1), r) y *
                ((A_i k y.1.1 a2 * B_i k y.1.2 xb) * ρ y.2 xm)) *
              star (V (b2, r) (xb, xm))) =
          A_i k a1 a2 *
          (∑ x : Qubit × Label B,
            (∑ y : Qubit × Label B, V (b1, r) y * (B_i k y.1 x.1 * ρ y.2 x.2)) *
              star (V (b2, r) x)) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun xb _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xm _ => ?_
        rw [hIn xb xm, Fintype.sum_prod_type]
        ring
      exact hStep
    · intro xa _ hxa
      exact Finset.sum_eq_zero fun xb _ => Finset.sum_eq_zero fun xm _ => by
        simp [localLiftB_apply, Ne.symm hxa]
    · intro h; exact (h (Finset.mem_univ a2)).elim
  exact hRHS.symm

/-- **UNCONDITIONAL TWO-SITE BUS-CONTROLLED POST-PROCESSING SEPARABILITY (`localLiftA` & `localLiftB`):**
For ANY `busControlledLocal UA UB`, ANY `localLiftA U` (or `localLiftB V`), ANY local single-qubit
pre-processing `(WA ⊗ₖ WB) ⊗ₖ 1`, ANY separable `ω`, and ANY PSD `ρ : BusMat B`, the terminal matter
state is `IsPSDProductSum` (hence exact PPT)! -/
theorem busControlledLocal_localLiftA_isPSDProductSum
    (ω : Matter) (hSep : Classification.SeparableMatrix ω)
    (UA UB : Label B → QMat)
    (U : CMatrix (Qubit × Label B) (Qubit × Label B))
    (WA WB : QMat) (hWA : WAᴴ * WA = 1 ∧ WA * WAᴴ = 1) (hWB : WBᴴ * WB = 1 ∧ WB * WBᴴ = 1)
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    let W := busControlledLocal UA UB * localLiftA U * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B))
    IsPSDProductSum (partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ)) := by
  dsimp only
  let ω' : Matter := (WA ⊗ₖ WB) * ω * (WA ⊗ₖ WB)ᴴ
  have hSep' : Classification.SeparableMatrix ω' := by
    obtain ⟨n, p, α, β, hp, hsum, hω⟩ := hSep
    refine ⟨n, p,
      fun k => ⟨WA * (α k).matrix * WAᴴ, (α k).positive.mul_mul_conjTranspose_same WA,
        by rw [Matrix.trace_mul_cycle, hWA.1, Matrix.one_mul, (α k).trace_one]⟩,
      fun k => ⟨WB * (β k).matrix * WBᴴ, (β k).positive.mul_mul_conjTranspose_same WB,
        by rw [Matrix.trace_mul_cycle, hWB.1, Matrix.one_mul, (β k).trace_one]⟩,
      hp, hsum, ?_⟩
    dsimp only [ω']
    rw [hω, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hConj :
      (busControlledLocal UA UB * localLiftA U * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B))) * (ω ⊗ₖ ρ) *
        (busControlledLocal UA UB * localLiftA U * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B)))ᴴ =
      busControlledLocal UA UB * (localLiftA U * (ω' ⊗ₖ ρ) * (localLiftA U)ᴴ) *
        (busControlledLocal UA UB)ᴴ := by
    have hPre : ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B)) * (ω ⊗ₖ ρ) * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B))ᴴ =
        ω' ⊗ₖ ρ := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    calc
      (busControlledLocal UA UB * localLiftA U * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B))) * (ω ⊗ₖ ρ) *
          (busControlledLocal UA UB * localLiftA U * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B)))ᴴ
          = busControlledLocal UA UB * (localLiftA U *
              (((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B)) * (ω ⊗ₖ ρ) * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B))ᴴ) *
              (localLiftA U)ᴴ) * (busControlledLocal UA UB)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = busControlledLocal UA UB * (localLiftA U * (ω' ⊗ₖ ρ) * (localLiftA U)ᴴ) *
            (busControlledLocal UA UB)ᴴ := by rw [hPre]
  rw [hConj, partialTraceRight_busControlledLocal_conj]
  exact isPSDProductSum_finset_sum Finset.univ _ fun r _ =>
    isPSDProductSum_conj_local (UA r) (UB r)
      (localLiftA_matterBlock_diag_isPSDProductSum ω' hSep' U ρ hρ r)

theorem busControlledLocal_localLiftB_isPSDProductSum
    (ω : Matter) (hSep : Classification.SeparableMatrix ω)
    (UA UB : Label B → QMat)
    (V : CMatrix (Qubit × Label B) (Qubit × Label B))
    (WA WB : QMat) (hWA : WAᴴ * WA = 1 ∧ WA * WAᴴ = 1) (hWB : WBᴴ * WB = 1 ∧ WB * WBᴴ = 1)
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    let W := busControlledLocal UA UB * localLiftB V * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B))
    IsPSDProductSum (partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ)) := by
  dsimp only
  let ω' : Matter := (WA ⊗ₖ WB) * ω * (WA ⊗ₖ WB)ᴴ
  have hSep' : Classification.SeparableMatrix ω' := by
    obtain ⟨n, p, α, β, hp, hsum, hω⟩ := hSep
    refine ⟨n, p,
      fun k => ⟨WA * (α k).matrix * WAᴴ, (α k).positive.mul_mul_conjTranspose_same WA,
        by rw [Matrix.trace_mul_cycle, hWA.1, Matrix.one_mul, (α k).trace_one]⟩,
      fun k => ⟨WB * (β k).matrix * WBᴴ, (β k).positive.mul_mul_conjTranspose_same WB,
        by rw [Matrix.trace_mul_cycle, hWB.1, Matrix.one_mul, (β k).trace_one]⟩,
      hp, hsum, ?_⟩
    dsimp only [ω']
    rw [hω, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hConj :
      (busControlledLocal UA UB * localLiftB V * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B))) * (ω ⊗ₖ ρ) *
        (busControlledLocal UA UB * localLiftB V * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B)))ᴴ =
      busControlledLocal UA UB * (localLiftB V * (ω' ⊗ₖ ρ) * (localLiftB V)ᴴ) *
        (busControlledLocal UA UB)ᴴ := by
    have hPre : ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B)) * (ω ⊗ₖ ρ) * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B))ᴴ =
        ω' ⊗ₖ ρ := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    calc
      (busControlledLocal UA UB * localLiftB V * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B))) * (ω ⊗ₖ ρ) *
          (busControlledLocal UA UB * localLiftB V * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B)))ᴴ
          = busControlledLocal UA UB * (localLiftB V *
              (((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B)) * (ω ⊗ₖ ρ) * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B))ᴴ) *
              (localLiftB V)ᴴ) * (busControlledLocal UA UB)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = busControlledLocal UA UB * (localLiftB V * (ω' ⊗ₖ ρ) * (localLiftB V)ᴴ) *
            (busControlledLocal UA UB)ᴴ := by rw [hPre]
  rw [hConj, partialTraceRight_busControlledLocal_conj]
  exact isPSDProductSum_finset_sum Finset.univ _ fun r _ =>
    isPSDProductSum_conj_local (UA r) (UB r)
      (localLiftB_matterBlock_diag_isPSDProductSum ω' hSep' V ρ hρ r)

/-- **UNCONDITIONAL REACHED-ORDER SCHUR POSITIVITY FOR TWO-SITE BUS-CONTROLLED POST-PROCESSING
(ARBITRARY `|B|`, ARBITRARY `K`, ARBITRARY SEPARABLE `ω`!):** -/
theorem reachedOrderSchurForm_posSemidef_of_busControlledPost_oneSite [Nonempty B]
    (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hShape :
      (∃ (UA UB : Label B → QMat) (U : CMatrix (Qubit × Label B) (Qubit × Label B)) (WA WB : QMat),
        (WAᴴ * WA = 1 ∧ WA * WAᴴ = 1) ∧ (WBᴴ * WB = 1 ∧ WB * WBᴴ = 1) ∧
        ctx.T = busControlledLocal UA UB * localLiftA U * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B))) ∨
      (∃ (UA UB : Label B → QMat) (V : CMatrix (Qubit × Label B) (Qubit × Label B)) (WA WB : QMat),
        (WAᴴ * WA = 1 ∧ WA * WAᴴ = 1) ∧ (WBᴴ * WB = 1 ∧ WB * WBᴴ = 1) ∧
        ctx.T = busControlledLocal UA UB * localLiftB V * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat B))))
    (s : ℂ) (hs : s = 1 ∨ s = -1)
    (z : Label B → ℂ) (hz : ∀ i : Label B, f i ≠ s → z i = 0) :
    (reachedOrderSchurForm ctx Ktilde hKh s z).PosSemidef := by
  apply reachedOrderSchurForm_posSemidef_of_terminalPT_posSemidef ctx f hf Ktilde hKh hKsq hComm
    hCompare s hs z hz
  apply isPSDProductSum_ppt
  unfold terminalMatter
  rcases hShape with ⟨UA, UB, U, WA, WB, hWA, hWB, hT⟩ | ⟨UA, UB, V, WA, WB, hWA, hWB, hT⟩
  · rw [hT]
    exact busControlledLocal_localLiftA_isPSDProductSum ctx.ω.matrix ctx.hSep UA UB U WA WB hWA hWB
      _ (vecMulVec_posSemidef z)
  · rw [hT]
    exact busControlledLocal_localLiftB_isPSDProductSum ctx.ω.matrix ctx.hSep UA UB V WA WB hWA hWB
      _ (vecMulVec_posSemidef z)

/-- **STANDALONE UNCONDITIONAL MODEL-LEVEL LITERAL `1/100, 1/1000` EXCLUSION — TWO-SITE
BUS-CONTROLLED POST-PROCESSING CIRCUITS (ARBITRARY `|B|`, ARBITRARY `K`, ARBITRARY SEPARABLE `ω`,
ZERO `hExit`, ZERO `hOrbitSepExit`, ZERO `hStrictII_data`!):** -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_busControlledPost_oneSite
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hStrictExtracted :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          ¬ IsDiagonalB1 ctx)
    (hPostShape :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          (∃ (UA UB : Label (Fin rest) → QMat)
              (U : CMatrix (Qubit × Label (Fin rest)) (Qubit × Label (Fin rest))) (WA WB : QMat),
            (WAᴴ * WA = 1 ∧ WA * WAᴴ = 1) ∧ (WBᴴ * WB = 1 ∧ WB * WBᴴ = 1) ∧
            ctx.T = busControlledLocal UA UB * localLiftA U * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat (Fin rest)))) ∨
          (∃ (UA UB : Label (Fin rest) → QMat)
              (V : CMatrix (Qubit × Label (Fin rest)) (Qubit × Label (Fin rest))) (WA WB : QMat),
            (WAᴴ * WA = 1 ∧ WA * WAᴴ = 1) ∧ (WBᴴ * WB = 1 ∧ WB * WBᴴ = 1) ∧
            ctx.T = busControlledLocal UA UB * localLiftB V * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat (Fin rest))))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine r2_ii_reached_sector_schur_or_signed_defect kappa m hB hG hBg hStrictExtracted ?_
  intro rest hrest e ctx wordLetters temporalLetters d hOrder hω hWord hTemp hT hTempCirc hReidx
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  left
  intro s hs z hz _
  exact reachedOrderSchurForm_posSemidef_of_busControlledPost_oneSite ctx d.f d.hf d.Ktilde d.hKh
    d.hKsq d.hComm d.hCompare
    (hPostShape rest hrest e ctx wordLetters temporalLetters hOrder hω hWord hTemp hT hTempCirc hReidx)
    s hs z hz

end BusControlledPostProcessing

/-! ## Section 2: UNCONDITIONAL Arbitrary-`|B|` Two-Site Pre-Bus-Controlled Entangling Closure
(`T = localLiftA U * busControlledB W_B` on Site-B-Pure `ω` & `A ↔ B` Dual) -/

section PreBusControlledEntanglingClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private lemma localLiftA_conj_kron_single
    (U : CMatrix (Qubit × Label B) (Qubit × Label B)) (ρA ρB : QMat) (i j : Label B) :
    partialTraceRight (localLiftA U * ((ρA ⊗ₖ ρB) ⊗ₖ Matrix.single i j (1 : ℂ)) * (localLiftA U)ᴴ) =
      partialTraceRight (U * (ρA ⊗ₖ Matrix.single i j (1 : ℂ)) * Uᴴ) ⊗ₖ ρB := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTraceRight, Matrix.kroneckerMap_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hRHS :
      (∑ x : Qubit × Label B,
        (∑ y : Qubit × Label B, U (a1, r) y * (ρA y.1 x.1 * Matrix.single i j (1 : ℂ) y.2 x.2)) *
          star (U (a2, r) x)) * ρB b1 b2 =
      ∑ x : Whole (Label B),
        (∑ y : Whole (Label B),
          localLiftA U ((a1, b1), r) y *
            ((ρA y.1.1 x.1.1 * ρB y.1.2 x.1.2) * Matrix.single i j (1 : ℂ) y.2 x.2)) *
          star (localLiftA U ((a2, b2), r) x) := by
    symm
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single b2]
    · simp only [localLiftA_apply, ite_true, one_mul]
      have hIn (xa : Qubit) (xm : Label B) :
          (∑ y : Whole (Label B),
            localLiftA U ((a1, b1), r) y *
              ((ρA y.1.1 xa * ρB y.1.2 b2) * Matrix.single i j (1 : ℂ) y.2 xm)) =
          (∑ ya : Qubit, ∑ ym : Label B,
            U (a1, r) (ya, ym) * (ρA ya xa * Matrix.single i j (1 : ℂ) ym xm)) * ρB b1 b2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single b1]
        · simp only [localLiftA_apply, ite_true, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ya _ => Finset.sum_congr rfl fun ym _ => by ring
        · intro yb _ hyb
          exact Finset.sum_eq_zero fun ya _ => Finset.sum_eq_zero fun ym _ => by
            simp [localLiftA_apply, Ne.symm hyb]
        · intro h; exact (h (Finset.mem_univ b1)).elim
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xa _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun xm _ => ?_
      rw [hIn xa xm, Fintype.sum_prod_type]
      ring
    · intro xb _ hxb
      exact Finset.sum_eq_zero fun xa _ => Finset.sum_eq_zero fun xm _ => by
        simp [localLiftA_apply, Ne.symm hxb]
    · intro h; exact (h (Finset.mem_univ b2)).elim
  exact hRHS.symm

omit [Nonempty B] in
private lemma localLiftB_conj_kron_single
    (V : CMatrix (Qubit × Label B) (Qubit × Label B)) (ρA ρB : QMat) (i j : Label B) :
    partialTraceRight (localLiftB V * ((ρA ⊗ₖ ρB) ⊗ₖ Matrix.single i j (1 : ℂ)) * (localLiftB V)ᴴ) =
      ρA ⊗ₖ partialTraceRight (V * (ρB ⊗ₖ Matrix.single i j (1 : ℂ)) * Vᴴ) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [partialTraceRight, Matrix.kroneckerMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hRHS :
      ρA a1 a2 *
      (∑ x : Qubit × Label B,
        (∑ y : Qubit × Label B, V (b1, r) y * (ρB y.1 x.1 * Matrix.single i j (1 : ℂ) y.2 x.2)) *
          star (V (b2, r) x)) =
      ∑ x : Whole (Label B),
        (∑ y : Whole (Label B),
          localLiftB V ((a1, b1), r) y *
            ((ρA y.1.1 x.1.1 * ρB y.1.2 x.1.2) * Matrix.single i j (1 : ℂ) y.2 x.2)) *
          star (localLiftB V ((a2, b2), r) x) := by
    symm
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a2]
    · simp only [localLiftB_apply, ite_true, one_mul]
      have hIn (xb : Qubit) (xm : Label B) :
          (∑ y : Whole (Label B),
            localLiftB V ((a1, b1), r) y *
              ((ρA y.1.1 a2 * ρB y.1.2 xb) * Matrix.single i j (1 : ℂ) y.2 xm)) =
          ρA a1 a2 * (∑ yb : Qubit, ∑ ym : Label B,
            V (b1, r) (yb, ym) * (ρB yb xb * Matrix.single i j (1 : ℂ) ym xm)) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a1]
        · simp only [localLiftB_apply, ite_true, one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun yb _ => Finset.sum_congr rfl fun ym _ => by ring
        · intro ya _ hya
          exact Finset.sum_eq_zero fun yb _ => Finset.sum_eq_zero fun ym _ => by
            simp [localLiftB_apply, Ne.symm hya]
        · intro h; exact (h (Finset.mem_univ a1)).elim
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xb _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xm _ => ?_
      rw [hIn xb xm, Fintype.sum_prod_type]
      ring
    · intro xa _ hxa
      exact Finset.sum_eq_zero fun xb _ => Finset.sum_eq_zero fun xm _ => by
        simp [localLiftB_apply, Ne.symm hxa]
    · intro h; exact (h (Finset.mem_univ a2)).elim
  exact hRHS.symm

omit [Nonempty B] in
private lemma busControlledB_conj_kron_single
    (WB : Label B → QMat) (ρA : QMat) (b₀ : Qubit → ℂ) (i j : Label B) :
    busControlledB WB * ((ρA ⊗ₖ Matrix.vecMulVec b₀ (star b₀)) ⊗ₖ Matrix.single i j (1 : ℂ)) *
        (busControlledB WB)ᴴ =
      (ρA ⊗ₖ Matrix.vecMulVec (WB i *ᵥ b₀) (star (WB j *ᵥ b₀))) ⊗ₖ Matrix.single i j (1 : ℂ) := by
  ext ⟨⟨a1, b1⟩, r1⟩ ⟨⟨a2, b2⟩, r2⟩
  simp only [busControlledB, busControlledLocal_conjTranspose, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single r2]
  · simp only [busControlledLocal_apply, ite_true, Matrix.kroneckerMap_apply]
    have hIn (x : Path) :
        (∑ z : Whole (Label B),
          busControlledLocal (fun _ => 1) WB ((a1, b1), r1) z *
            ((ρA z.1.1 x.1 * (b₀ z.1.2 * star (b₀ x.2))) *
              if i = z.2 ∧ j = r2 then (1 : ℂ) else 0)) =
        (if i = r1 ∧ j = r2 then ρA a1 x.1 * (∑ yb : Qubit, WB r1 b1 yb * b₀ yb) * star (b₀ x.2)
          else 0) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single r1]
      · simp only [busControlledLocal_apply, ite_true, Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases hij : i = r1 ∧ j = r2
        · simp only [hij, and_self, ite_true, mul_one]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a1]
          · simp only [ite_true, one_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun yb _ => by ring
          · intro ya _ hya
            exact Finset.sum_eq_zero fun yb _ => by simp [Ne.symm hya]
          · intro h; exact (h (Finset.mem_univ a1)).elim
        · simp only [hij, ite_false, mul_zero]
          exact Finset.sum_eq_zero fun z _ => rfl
      · intro k _ hk; exact Finset.sum_eq_zero fun z _ => by simp [busControlledLocal_apply, Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ r1)).elim
    simp_rw [hIn]
    by_cases hij : i = r1 ∧ j = r2
    · rcases hij with ⟨rfl, rfl⟩
      simp only [and_self, ite_true, mul_one]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a2]
      · simp only [Matrix.conjTranspose_apply, Matrix.one_apply, ite_true, star_one, one_mul,
          star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xb _ => Finset.sum_congr rfl fun yb _ => by ring
      · intro xa _ hxa
        exact Finset.sum_eq_zero fun xb _ => by
          simp [Matrix.conjTranspose_apply, Ne.symm hxa]
      · intro h; exact (h (Finset.mem_univ a2)).elim
    · simp only [hij, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
  · intro k _ hk
    exact Finset.sum_eq_zero fun x _ => by simp [busControlledLocal_apply, hk]
  · intro h; exact (h (Finset.mem_univ r2)).elim

omit [Nonempty B] in
private lemma busControlledA_conj_kron_single
    (WA : Label B → QMat) (a₀ : Qubit → ℂ) (ρB : QMat) (i j : Label B) :
    busControlledA WA * ((Matrix.vecMulVec a₀ (star a₀) ⊗ₖ ρB) ⊗ₖ Matrix.single i j (1 : ℂ)) *
        (busControlledA WA)ᴴ =
      (Matrix.vecMulVec (WA i *ᵥ a₀) (star (WA j *ᵥ a₀)) ⊗ₖ ρB) ⊗ₖ Matrix.single i j (1 : ℂ) := by
  ext ⟨⟨a1, b1⟩, r1⟩ ⟨⟨a2, b2⟩, r2⟩
  simp only [busControlledA, busControlledLocal_conjTranspose, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single r2]
  · simp only [busControlledLocal_apply, ite_true, Matrix.kroneckerMap_apply]
    have hIn (x : Path) :
        (∑ z : Whole (Label B),
          busControlledLocal WA (fun _ => 1) ((a1, b1), r1) z *
            (((a₀ z.1.1 * star (a₀ x.1)) * ρB z.1.2 x.2) *
              if i = z.2 ∧ j = r2 then (1 : ℂ) else 0)) =
        (if i = r1 ∧ j = r2 then (∑ ya : Qubit, WA r1 a1 ya * a₀ ya) * star (a₀ x.1) * ρB b1 x.2
          else 0) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single r1]
      · simp only [busControlledLocal_apply, ite_true, Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases hij : i = r1 ∧ j = r2
        · simp only [hij, and_self, ite_true, mul_one]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          rw [Finset.sum_eq_single b1]
          · simp only [ite_true, mul_one, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ya _ => by ring
          · intro yb _ hyb
            exact Finset.sum_eq_zero fun ya _ => by simp [Ne.symm hyb]
          · intro h; exact (h (Finset.mem_univ b1)).elim
        · simp only [hij, ite_false, mul_zero]
          exact Finset.sum_eq_zero fun z _ => rfl
      · intro k _ hk; exact Finset.sum_eq_zero fun z _ => by simp [busControlledLocal_apply, Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ r1)).elim
    simp_rw [hIn]
    by_cases hij : i = r1 ∧ j = r2
    · rcases hij with ⟨rfl, rfl⟩
      simp only [and_self, ite_true, mul_one]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single b2]
      · simp only [Matrix.conjTranspose_apply, Matrix.one_apply, ite_true, star_one, mul_one,
          star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xa _ => Finset.sum_congr rfl fun ya _ => by ring
      · intro xb _ hxb
        exact Finset.sum_eq_zero fun xa _ => by
          simp [Matrix.conjTranspose_apply, Ne.symm hxb]
      · intro h; exact (h (Finset.mem_univ b2)).elim
    · simp only [hij, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
  · intro k _ hk
    exact Finset.sum_eq_zero fun x _ => by simp [busControlledLocal_apply, hk]
  · intro h; exact (h (Finset.mem_univ r2)).elim

/-- **UNCONDITIONAL ARBITRARY-`|B|` TWO-SITE PRE-BUS-CONTROLLED ENTANGLING CLOSURE (`L_A * C_B`):**
On ANY strict-B2 `QuantumContext B` (arbitrary finite nonempty `B`, arbitrary scalar OR non-scalar
`K`, arbitrary `H`) with Site-B-pure separable preparation `ω = ρA ⊗ₖ |b₀⟩⟨b₀|` (`ρA ⪰ 0, ‖b₀‖ = 1`),
if `ctx.T = localLiftA U * busControlledB WB` with `localLiftA U ∈ ctx.G` and each `WB i` unitary,
then for EVERY bus vector `z : Label B → ℂ`, `terminalMatter ctx (z zᴴ)` is `IsPSDProductSum`!
Hence `(reachedOrderSchurForm ctx Ktilde hKh s z).PosSemidef` holds for ALL `s ∈ {±1}` and ALL `z`! -/
theorem terminalMatter_isPSDProductSum_of_localLiftA_mul_busControlledB_siteBPure
    (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρA : QMat) (hρA : ρA.PosSemidef) (b₀ : Qubit → ℂ) (hb₀ : star b₀ ⬝ᵥ b₀ = 1)
    (hω : ctx.ω.matrix = ρA ⊗ₖ Matrix.vecMulVec b₀ (star b₀))
    (U : CMatrix (Qubit × Label B) (Qubit × Label B)) (hLA_mem : localLiftA U ∈ ctx.G)
    (WB : Label B → QMat) (hWB_unit : ∀ k, (WB k)ᴴ * WB k = 1)
    (hT : ctx.T = localLiftA U * busControlledB WB)
    (z : Label B → ℂ) :
    IsPSDProductSum (terminalMatter ctx (Matrix.vecMulVec z (star z))) := by
  let MA : Label B → Label B → QMat := fun i j =>
    partialTraceRight (U * (ρA ⊗ₖ Matrix.single i j (1 : ℂ)) * Uᴴ)
  let β : Label B → (Qubit → ℂ) := fun k => WB k *ᵥ b₀
  have hβNorm (k : Label B) : star (β k) ⬝ᵥ β k = 1 := by
    dsimp only [β]
    rw [star_dot_self_unitary_mulVec (WB k) (hWB_unit k) b₀, hb₀]
  have hb₀ProjNe : Matrix.vecMulVec b₀ (star b₀) ≠ 0 := by
    intro h0
    have hTr := congrArg Matrix.trace h0
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.zero_apply, Finset.sum_const_zero] at hTr
    have h1 : (∑ x : Qubit, b₀ x * star (b₀ x)) = 1 := by
      rw [← hb₀]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [h1] at hTr; exact one_ne_zero hTr
  -- Exact single-entry readout formulas for `localLiftA U` and `ctx.T = localLiftA U * busControlledB WB`
  have hReadLA (i j : Label B) :
      partialTraceRight (localLiftA U * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * (localLiftA U)ᴴ) =
        MA i j ⊗ₖ Matrix.vecMulVec b₀ (star b₀) := by
    rw [hω]; exact localLiftA_conj_kron_single U ρA (Matrix.vecMulVec b₀ (star b₀)) i j
  have hReadT (i j : Label B) :
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * ctx.Tᴴ) =
        MA i j ⊗ₖ Matrix.vecMulVec (β i) (star (β j)) := by
    rw [hT, hω]
    have hAssoc :
        (localLiftA U * busControlledB WB) *
          ((ρA ⊗ₖ Matrix.vecMulVec b₀ (star b₀)) ⊗ₖ Matrix.single i j (1 : ℂ)) *
          (localLiftA U * busControlledB WB)ᴴ =
        localLiftA U *
          (busControlledB WB *
            ((ρA ⊗ₖ Matrix.vecMulVec b₀ (star b₀)) ⊗ₖ Matrix.single i j (1 : ℂ)) *
            (busControlledB WB)ᴴ) * (localLiftA U)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, busControlledB_conj_kron_single]
    exact localLiftA_conj_kron_single U ρA (Matrix.vecMulVec (β i) (star (β j))) i j
  -- Step 1: Every non-edge `(i, j)` (`i ≠ j, H j i = 0`) has `MA i j = 0`!
  have hNonEdgeZero (i j : Label B) (hij : i ≠ j) (hH0 : H j i = 0) : MA i j = 0 := by
    have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)) := by
      refine (hk _).mpr ⟨fun k => ?_, ?_⟩
      · simp only [Matrix.single_apply]
        have hNot : ¬ (i = k ∧ j = k) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
        simp [hNot]
      · rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]; exact hH0
    have hAnn := (ctx.hAnn (localLiftA U) hLA_mem _ hKer).1
    rw [hReadLA] at hAnn
    exact (kronecker_eq_zero_iff _ _).mp hAnn |>.resolve_right hb₀ProjNe
  -- Step 2: For ANY two off-diagonal pairs `(i, j)` and `(i₀, j₀)`, exact Kronecker dichotomy!
  have hEdgePair (i j i₀ j₀ : Label B) (hij : i ≠ j) (hij₀ : i₀ ≠ j₀) :
      H j₀ i₀ • MA i j = H j i • MA i₀ j₀ ∧
      (H j i • MA i₀ j₀) ⊗ₖ (Matrix.vecMulVec (β i) (star (β j)) -
        Matrix.vecMulVec (β i₀) (star (β j₀))) = 0 := by
    let X : BusMat B :=
      H j₀ i₀ • Matrix.single i j (1 : ℂ) - H j i • Matrix.single i₀ j₀ (1 : ℂ)
    have hXKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      refine (hk X).mpr ⟨fun k => ?_, ?_⟩
      · simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        have h1 : ¬ (i = k ∧ j = k) := fun ⟨ha, hb⟩ => hij (ha.trans hb.symm)
        have h2 : ¬ (i₀ = k ∧ j₀ = k) := fun ⟨ha, hb⟩ => hij₀ (ha.trans hb.symm)
        simp [h1, h2]
      · dsimp only [X]
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_smul, Matrix.trace_mul_single, Matrix.trace_mul_single,
          MulOpposite.op_one, one_smul, one_smul, smul_eq_mul, smul_eq_mul]
        ring
    have hLinW (W : Gate B) (hW : W ∈ ctx.G) :
        H j₀ i₀ • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ) =
        H j i • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single i₀ j₀ (1 : ℂ)) * Wᴴ) := by
      have h0 := (ctx.hAnn W hW X hXKer).1
      have hKron : ctx.ω.matrix ⊗ₖ X =
          H j₀ i₀ • (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) -
          H j i • (ctx.ω.matrix ⊗ₖ Matrix.single i₀ j₀ (1 : ℂ)) := by
        ext ⟨p, a⟩ ⟨q, b⟩
        simp only [X, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hExp : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) =
          H j₀ i₀ • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ) -
          H j i • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single i₀ j₀ (1 : ℂ)) * Wᴴ) := by
        ext p q
        simp only [hKron, partialTraceRight, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hExp] at h0
      exact sub_eq_zero.mp h0
    have hLA_eq := hLinW (localLiftA U) hLA_mem
    rw [hReadLA, hReadLA] at hLA_eq
    have hMAeq : H j₀ i₀ • MA i j = H j i • MA i₀ j₀ := by
      have hSub : (H j₀ i₀ • MA i j - H j i • MA i₀ j₀) ⊗ₖ Matrix.vecMulVec b₀ (star b₀) = 0 := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        have hE := congrFun (congrFun hLA_eq (a1, b1)) (a2, b2)
        simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
          Matrix.sub_apply, Matrix.zero_apply] at hE ⊢
        linear_combination hE
      exact sub_eq_zero.mp ((kronecker_eq_zero_iff _ _).mp hSub |>.resolve_right hb₀ProjNe)
    have hT_eq := hLinW ctx.T ctx.hT_mem
    rw [hReadT, hReadT] at hT_eq
    refine ⟨hMAeq, ?_⟩
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have hE := congrFun (congrFun hT_eq (a1, b1)) (a2, b2)
    have hM := congrFun (congrFun hMAeq a1) a2
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.zero_apply] at hE hM ⊢
    linear_combination hE - hM * (Matrix.vecMulVec (β i) (star (β j))) b1 b2
  -- Expand `terminalMatter ctx (z zᴴ) = ∑ i, ∑ j, (z i * star (z j)) • (MA i j ⊗ₖ |β i⟩⟨β j|)`
  have hExpandZ :
      terminalMatter ctx (Matrix.vecMulVec z (star z)) =
        ∑ i : Label B, ∑ j : Label B,
          (z i * star (z j)) • (MA i j ⊗ₖ Matrix.vecMulVec (β i) (star (β j))) := by
    have hDecomp : Matrix.vecMulVec z (star z) =
        ∑ i : Label B, ∑ j : Label B, (z i * star (z j)) • Matrix.single i j (1 : ℂ) := by
      ext a b
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ b)).elim
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
      · intro h; exact (h (Finset.mem_univ a)).elim
    unfold terminalMatter
    ext p q
    have hKron : ctx.ω.matrix ⊗ₖ Matrix.vecMulVec z (star z) =
        ∑ i : Label B, ∑ j : Label B,
          (z i * star (z j)) • (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) := by
      rw [hDecomp]
      ext ⟨x, a⟩ ⟨y, b⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hKron]
    simp only [partialTraceRight, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact congrFun (congrFun (hReadT i j) p) q
  -- Also note: `MA i i` is ALWAYS PSD!
  have hMAdiagPSD (i : Label B) : (MA i i).PosSemidef := by
    dsimp only [MA]
    have hS : (Matrix.single i i (1 : ℂ)).PosSemidef := by
      let e_i : Label B → ℂ := fun k => if k = i then 1 else 0
      have hEq : Matrix.single i i (1 : ℂ) = Matrix.vecMulVec e_i (star e_i) := by
        ext a b
        simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, e_i]
        by_cases ha : a = i
        · subst ha
          by_cases hb : b = a
          · subst hb; simp
          · simp [hb, Ne.symm hb]
        · by_cases hb : b = i
          · subst hb; simp [ha, Ne.symm ha]
          · simp [ha, hb, Ne.symm ha]
      rw [hEq]
      exact vecMulVec_posSemidef e_i
    exact partialTraceRight_posSemidef_mat _ ((hρA.kronecker hS).mul_mul_conjTranspose_same U)
  -- Pick ANY edge `(i₀, j₀)` of `H` (`H j₀ i₀ ≠ 0`, exists since `H ≠ 0` and `∀ i, H i i = 0`)
  obtain ⟨i₀, j₀, hHij₀⟩ : ∃ i₀ j₀ : Label B, H j₀ i₀ ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hn (by ext j i; exact hall i j)
  have hij₀ : i₀ ≠ j₀ := by
    rintro rfl; exact hHij₀ (hd i₀)
  -- Split on `MA i₀ j₀ = 0` vs `MA i₀ j₀ ≠ 0`!
  by_cases hMA0 : MA i₀ j₀ = 0
  · -- Case 1: `MA i j = 0` for EVERY `i ≠ j` ⇒ diagonal sum of `|z_i|² MA(i,i) ⊗ |β_i⟩⟨β_i|`!
    have hAllOffZero (i j : Label B) (hij : i ≠ j) : MA i j = 0 := by
      have hEq := (hEdgePair i j i₀ j₀ hij hij₀).1
      rw [hMA0, smul_zero] at hEq
      exact (smul_eq_zero.mp hEq).resolve_left hHij₀
    rw [hExpandZ]
    have hDiagOnly :
        (∑ i : Label B, ∑ j : Label B,
          (z i * star (z j)) • (MA i j ⊗ₖ Matrix.vecMulVec (β i) (star (β j)))) =
        ∑ i : Label B,
          ((Complex.normSq (z i) : ℝ) : ℂ) • (MA i i ⊗ₖ Matrix.vecMulVec (β i) (star (β i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Complex.star_def, Complex.mul_conj]
      · intro j _ hji
        rw [hAllOffZero i j (Ne.symm hji), Matrix.zero_kronecker, smul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hDiagOnly]
    exact isPSDProductSum_finset_sum Finset.univ _ fun i _ =>
      isPSDProductSum_smul (Complex.normSq_nonneg (z i))
        (isPSDProductSum_single (hMAdiagPSD i) (vecMulVec_posSemidef (β i)))
  · -- Case 2: `MA i₀ j₀ ≠ 0` ⇒ every vertex in `S_H` has `β k = c k • β i₀`!
    have hHi₀j₀ : H i₀ j₀ ≠ 0 := by
      have hSym := congrFun (congrFun hH.eq i₀) j₀
      simp only [Matrix.conjTranspose_apply] at hSym
      rw [← hSym]
      exact star_ne_zero.mpr hHij₀
    -- Swap `(i, j) = (j₀, i₀)` to get `|β j₀⟩⟨β i₀| = |β i₀⟩⟨β j₀|` ⇒ `β j₀ = σ₀ • β i₀`!
    have hSwap := (hEdgePair j₀ i₀ i₀ j₀ hij₀.symm hij₀).2
    have hScNe : H i₀ j₀ • MA i₀ j₀ ≠ 0 := smul_ne_zero hHi₀j₀ hMA0
    have hProjSwap : Matrix.vecMulVec (β j₀) (star (β i₀)) = Matrix.vecMulVec (β i₀) (star (β j₀)) :=
      sub_eq_zero.mp ((kronecker_eq_zero_iff _ _).mp hSwap |>.resolve_left hScNe)
    obtain ⟨σ₀, hβj₀, _hσ₀⟩ := vecMulVec_self_eq_swap_imp_parallel (β i₀) (β j₀)
      (hβNorm i₀) (hβNorm j₀) hProjSwap.symm
    have hBaseProj : Matrix.vecMulVec (β i₀) (star (β j₀)) =
        star σ₀ • Matrix.vecMulVec (β i₀) (star (β i₀)) := by
      ext a b
      simp only [hβj₀, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        star_mul', Matrix.smul_apply]
      ring
    -- Every vertex `k` incident to an edge of `H` (`∃ l, H l k ≠ 0`) is parallel to `β i₀`!
    let S_H : Finset (Label B) := Finset.univ.filter fun k => ∃ l : Label B, H l k ≠ 0
    have hParallel (k : Label B) (hkS : k ∈ S_H) :
        ∃ c : ℂ, β k = c • β i₀ ∧ star c * c = 1 := by
      obtain ⟨l, hHlk⟩ := (Finset.mem_filter.mp hkS).2
      have hkl : k ≠ l := by rintro rfl; exact hHlk (hd k)
      have hK := (hEdgePair k l i₀ j₀ hkl hij₀).2
      have hSc : H l k • MA i₀ j₀ ≠ 0 := smul_ne_zero hHlk hMA0
      have hEq : Matrix.vecMulVec (β k) (star (β l)) =
          star σ₀ • Matrix.vecMulVec (β i₀) (star (β i₀)) := by
        rw [← hBaseProj]
        exact sub_eq_zero.mp ((kronecker_eq_zero_iff _ _).mp hK |>.resolve_left hSc)
      obtain ⟨c, hc⟩ := vecMulVec_eq_smul_vecMulVec_imp_parallel (β k) (β l) (β i₀) (star σ₀)
        (hβNorm l) hEq
      have hcNorm : star c * c = 1 := by
        have h1 : star (c • β i₀) ⬝ᵥ (c • β i₀) = 1 := by rw [← hc]; exact hβNorm k
        have h2 : star (c • β i₀) ⬝ᵥ (c • β i₀) = (star c * c) * (star (β i₀) ⬝ᵥ β i₀) := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [h2, hβNorm i₀, mul_one] at h1
        exact h1
      exact ⟨c, hc, hcNorm⟩
    let coeff : Label B → ℂ := fun k =>
      if hkS : k ∈ S_H then Classical.choose (hParallel k hkS) else 0
    have hCoeffEq (k : Label B) (hkS : k ∈ S_H) : β k = coeff k • β i₀ := by
      simp only [coeff, dif_pos hkS]
      exact (Classical.choose_spec (hParallel k hkS)).1
    let zTilde : Label B → ℂ := fun k => if k ∈ S_H then coeff k * z k else 0
    let M_SH : QMat := partialTraceRight (U * (ρA ⊗ₖ Matrix.vecMulVec zTilde (star zTilde)) * Uᴴ)
    have hM_SH_psd : M_SH.PosSemidef :=
      partialTraceRight_posSemidef_mat _ ((hρA.kronecker (vecMulVec_posSemidef zTilde)).mul_mul_conjTranspose_same U)
    have hM_SH_eq : M_SH = ∑ i ∈ S_H, ∑ j ∈ S_H, (coeff i * z i * star (coeff j * z j)) • MA i j := by
      have hDec : Matrix.vecMulVec zTilde (star zTilde) =
          ∑ i : Label B, ∑ j : Label B, (zTilde i * star (zTilde j)) • Matrix.single i j (1 : ℂ) := by
        ext a b
        simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.single_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact (h (Finset.mem_univ b)).elim
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
        · intro h; exact (h (Finset.mem_univ a)).elim
      have hK : ρA ⊗ₖ Matrix.vecMulVec zTilde (star zTilde) =
          ∑ i : Label B, ∑ j : Label B,
            (zTilde i * star (zTilde j)) • (ρA ⊗ₖ Matrix.single i j (1 : ℂ)) := by
        rw [hDec]
        ext ⟨x, a⟩ ⟨y, b⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hFull : M_SH = ∑ i : Label B, ∑ j : Label B, (zTilde i * star (zTilde j)) • MA i j := by
        ext a b
        simp only [M_SH, MA, hK, partialTraceRight, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
      rw [hFull]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S_H)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_subset (Finset.subset_univ S_H)]
        · refine Finset.sum_congr rfl fun j hj => by simp [zTilde, hi, hj]
        · intro j _ hj; simp [zTilde, hj]
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [zTilde, hi]
    -- Show exact reconstruction:
    -- `terminalMatter ctx (z zᴴ) = M_SH ⊗ₖ |β i₀⟩⟨β i₀| + ∑_{i ∉ S_H} |z_i|² MA(i,i) ⊗ₖ |β i⟩⟨β i|`!
    have hRecon :
        terminalMatter ctx (Matrix.vecMulVec z (star z)) =
          M_SH ⊗ₖ Matrix.vecMulVec (β i₀) (star (β i₀)) +
          ∑ i ∈ Finset.univ.filter (fun k : Label B => k ∉ S_H),
            ((Complex.normSq (z i) : ℝ) : ℂ) • (MA i i ⊗ₖ Matrix.vecMulVec (β i) (star (β i))) := by
      rw [hExpandZ, hM_SH_eq]
      have hSumSplit :
          (∑ i : Label B, ∑ j : Label B,
            (z i * star (z j)) • (MA i j ⊗ₖ Matrix.vecMulVec (β i) (star (β j)))) =
          (∑ i ∈ S_H, ∑ j : Label B,
            (z i * star (z j)) • (MA i j ⊗ₖ Matrix.vecMulVec (β i) (star (β j)))) +
          (∑ i ∈ Finset.univ.filter (fun k : Label B => k ∉ S_H), ∑ j : Label B,
            (z i * star (z j)) • (MA i j ⊗ₖ Matrix.vecMulVec (β i) (star (β j)))) := by
        have hEq := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Label B => k ∈ S_H)
          (fun i : Label B => ∑ j : Label B,
            (z i * star (z j)) • (MA i j ⊗ₖ Matrix.vecMulVec (β i) (star (β j))))).symm
        have hF : Finset.univ.filter (fun k : Label B => k ∈ S_H) = S_H := by
          ext k; simp
        rw [hF] at hEq
        exact hEq
      rw [hSumSplit]
      congr 1
      · have hDropJ :
            (∑ i ∈ S_H, ∑ j : Label B,
              (z i * star (z j)) • (MA i j ⊗ₖ Matrix.vecMulVec (β i) (star (β j)))) =
            ∑ i ∈ S_H, ∑ j ∈ S_H,
              (z i * star (z j)) • (MA i j ⊗ₖ Matrix.vecMulVec (β i) (star (β j))) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          symm
          refine Finset.sum_subset (Finset.subset_univ S_H) fun j _ hj => ?_
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          have hHji : H j i = 0 := by
            by_contra hNe
            have hHij : H i j ≠ 0 := by
              have hSym := congrFun (congrFun hH.eq i) j
              simp only [Matrix.conjTranspose_apply] at hSym
              rw [← hSym]; exact star_ne_zero.mpr hNe
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hHij⟩⟩)
          rw [hNonEdgeZero i j hij hHji, Matrix.zero_kronecker, smul_zero]
        rw [hDropJ]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        rw [hCoeffEq i hi, hCoeffEq j hj]
        simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
        ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hiNot : i ∉ S_H := (Finset.mem_filter.mp hi).2
        rw [Finset.sum_eq_single i]
        · rw [Complex.star_def, Complex.mul_conj]
        · intro j _ hji
          have hHji : H j i = 0 := by
            by_contra hNe
            exact hiNot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j, hNe⟩⟩)
          rw [hNonEdgeZero i j (Ne.symm hji) hHji, Matrix.zero_kronecker, smul_zero]
        · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hRecon]
    exact isPSDProductSum_add
      (isPSDProductSum_single hM_SH_psd (vecMulVec_posSemidef (β i₀)))
      (isPSDProductSum_finset_sum _ _ fun i _ =>
        isPSDProductSum_smul (Complex.normSq_nonneg (z i))
          (isPSDProductSum_single (hMAdiagPSD i) (vecMulVec_posSemidef (β i))))

/-- Exact `A ↔ B` dual: **UNCONDITIONAL ARBITRARY-`|B|` `localLiftB V * busControlledA WA` CLOSURE**
on any Site-A-pure separable preparation `ω = |a₀⟩⟨a₀| ⊗ₖ ρB`! -/
theorem terminalMatter_isPSDProductSum_of_localLiftB_mul_busControlledA_siteAPure
    (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a₀ : Qubit → ℂ) (ha₀ : star a₀ ⬝ᵥ a₀ = 1) (ρB : QMat) (hρB : ρB.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec a₀ (star a₀) ⊗ₖ ρB)
    (V : CMatrix (Qubit × Label B) (Qubit × Label B)) (hLB_mem : localLiftB V ∈ ctx.G)
    (WA : Label B → QMat) (hWA_unit : ∀ k, (WA k)ᴴ * WA k = 1)
    (hT : ctx.T = localLiftB V * busControlledA WA)
    (z : Label B → ℂ) :
    IsPSDProductSum (terminalMatter ctx (Matrix.vecMulVec z (star z))) := by
  let MB : Label B → Label B → QMat := fun i j =>
    partialTraceRight (V * (ρB ⊗ₖ Matrix.single i j (1 : ℂ)) * Vᴴ)
  let α : Label B → (Qubit → ℂ) := fun k => WA k *ᵥ a₀
  have hαNorm (k : Label B) : star (α k) ⬝ᵥ α k = 1 := by
    dsimp only [α]
    rw [star_dot_self_unitary_mulVec (WA k) (hWA_unit k) a₀, ha₀]
  have ha₀ProjNe : Matrix.vecMulVec a₀ (star a₀) ≠ 0 := by
    intro h0
    have hTr := congrArg Matrix.trace h0
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.zero_apply, Finset.sum_const_zero] at hTr
    have h1 : (∑ x : Qubit, a₀ x * star (a₀ x)) = 1 := by
      rw [← ha₀]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [h1] at hTr; exact one_ne_zero hTr
  have hReadLB (i j : Label B) :
      partialTraceRight (localLiftB V * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * (localLiftB V)ᴴ) =
        Matrix.vecMulVec a₀ (star a₀) ⊗ₖ MB i j := by
    rw [hω]; exact localLiftB_conj_kron_single V (Matrix.vecMulVec a₀ (star a₀)) ρB i j
  have hReadT (i j : Label B) :
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * ctx.Tᴴ) =
        Matrix.vecMulVec (α i) (star (α j)) ⊗ₖ MB i j := by
    rw [hT, hω]
    have hAssoc :
        (localLiftB V * busControlledA WA) *
          ((Matrix.vecMulVec a₀ (star a₀) ⊗ₖ ρB) ⊗ₖ Matrix.single i j (1 : ℂ)) *
          (localLiftB V * busControlledA WA)ᴴ =
        localLiftB V *
          (busControlledA WA *
            ((Matrix.vecMulVec a₀ (star a₀) ⊗ₖ ρB) ⊗ₖ Matrix.single i j (1 : ℂ)) *
            (busControlledA WA)ᴴ) * (localLiftB V)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, busControlledA_conj_kron_single]
    exact localLiftB_conj_kron_single V (Matrix.vecMulVec (α i) (star (α j))) ρB i j
  have hNonEdgeZero (i j : Label B) (hij : i ≠ j) (hH0 : H j i = 0) : MB i j = 0 := by
    have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)) := by
      refine (hk _).mpr ⟨fun k => ?_, ?_⟩
      · simp only [Matrix.single_apply]
        have hNot : ¬ (i = k ∧ j = k) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
        simp [hNot]
      · rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]; exact hH0
    have hAnn := (ctx.hAnn (localLiftB V) hLB_mem _ hKer).1
    rw [hReadLB] at hAnn
    exact (kronecker_eq_zero_iff _ _).mp hAnn |>.resolve_left ha₀ProjNe
  have hEdgePair (i j i₀ j₀ : Label B) (hij : i ≠ j) (hij₀ : i₀ ≠ j₀) :
      H j₀ i₀ • MB i j = H j i • MB i₀ j₀ ∧
      (Matrix.vecMulVec (α i) (star (α j)) -
        Matrix.vecMulVec (α i₀) (star (α j₀))) ⊗ₖ (H j i • MB i₀ j₀) = 0 := by
    let X : BusMat B :=
      H j₀ i₀ • Matrix.single i j (1 : ℂ) - H j i • Matrix.single i₀ j₀ (1 : ℂ)
    have hXKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      refine (hk X).mpr ⟨fun k => ?_, ?_⟩
      · simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        have h1 : ¬ (i = k ∧ j = k) := fun ⟨ha, hb⟩ => hij (ha.trans hb.symm)
        have h2 : ¬ (i₀ = k ∧ j₀ = k) := fun ⟨ha, hb⟩ => hij₀ (ha.trans hb.symm)
        simp [h1, h2]
      · dsimp only [X]
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_smul, Matrix.trace_mul_single, Matrix.trace_mul_single,
          MulOpposite.op_one, one_smul, one_smul, smul_eq_mul, smul_eq_mul]
        ring
    have hLinW (W : Gate B) (hW : W ∈ ctx.G) :
        H j₀ i₀ • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ) =
        H j i • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single i₀ j₀ (1 : ℂ)) * Wᴴ) := by
      have h0 := (ctx.hAnn W hW X hXKer).1
      have hKron : ctx.ω.matrix ⊗ₖ X =
          H j₀ i₀ • (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) -
          H j i • (ctx.ω.matrix ⊗ₖ Matrix.single i₀ j₀ (1 : ℂ)) := by
        ext ⟨p, a⟩ ⟨q, b⟩
        simp only [X, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hExp : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) =
          H j₀ i₀ • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * Wᴴ) -
          H j i • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single i₀ j₀ (1 : ℂ)) * Wᴴ) := by
        ext p q
        simp only [hKron, partialTraceRight, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hExp] at h0
      exact sub_eq_zero.mp h0
    have hLB_eq := hLinW (localLiftB V) hLB_mem
    rw [hReadLB, hReadLB] at hLB_eq
    have hMBeq : H j₀ i₀ • MB i j = H j i • MB i₀ j₀ := by
      have hSub : Matrix.vecMulVec a₀ (star a₀) ⊗ₖ (H j₀ i₀ • MB i j - H j i • MB i₀ j₀) = 0 := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        have hE := congrFun (congrFun hLB_eq (a1, b1)) (a2, b2)
        simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
          Matrix.sub_apply, Matrix.zero_apply] at hE ⊢
        linear_combination hE
      exact sub_eq_zero.mp ((kronecker_eq_zero_iff _ _).mp hSub |>.resolve_left ha₀ProjNe)
    have hT_eq := hLinW ctx.T ctx.hT_mem
    rw [hReadT, hReadT] at hT_eq
    refine ⟨hMBeq, ?_⟩
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have hE := congrFun (congrFun hT_eq (a1, b1)) (a2, b2)
    have hM := congrFun (congrFun hMBeq b1) b2
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.zero_apply] at hE hM ⊢
    linear_combination hE - (Matrix.vecMulVec (α i) (star (α j))) a1 a2 * hM
  have hExpandZ :
      terminalMatter ctx (Matrix.vecMulVec z (star z)) =
        ∑ i : Label B, ∑ j : Label B,
          (z i * star (z j)) • (Matrix.vecMulVec (α i) (star (α j)) ⊗ₖ MB i j) := by
    have hDecomp : Matrix.vecMulVec z (star z) =
        ∑ i : Label B, ∑ j : Label B, (z i * star (z j)) • Matrix.single i j (1 : ℂ) := by
      ext a b
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ b)).elim
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
      · intro h; exact (h (Finset.mem_univ a)).elim
    unfold terminalMatter
    ext p q
    have hKron : ctx.ω.matrix ⊗ₖ Matrix.vecMulVec z (star z) =
        ∑ i : Label B, ∑ j : Label B,
          (z i * star (z j)) • (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) := by
      rw [hDecomp]
      ext ⟨x, a⟩ ⟨y, b⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hKron]
    simp only [partialTraceRight, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact congrFun (congrFun (hReadT i j) p) q
  have hMBdiagPSD (i : Label B) : (MB i i).PosSemidef := by
    dsimp only [MB]
    have hS : (Matrix.single i i (1 : ℂ)).PosSemidef := by
      let e_i : Label B → ℂ := fun k => if k = i then 1 else 0
      have hEq : Matrix.single i i (1 : ℂ) = Matrix.vecMulVec e_i (star e_i) := by
        ext a b
        simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, e_i]
        by_cases ha : a = i
        · subst ha
          by_cases hb : b = a
          · subst hb; simp
          · simp [hb, Ne.symm hb]
        · by_cases hb : b = i
          · subst hb; simp [ha, Ne.symm ha]
          · simp [ha, hb, Ne.symm ha]
      rw [hEq]
      exact vecMulVec_posSemidef e_i
    exact partialTraceRight_posSemidef_mat _ ((hρB.kronecker hS).mul_mul_conjTranspose_same V)
  obtain ⟨i₀, j₀, hHij₀⟩ : ∃ i₀ j₀ : Label B, H j₀ i₀ ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hn (by ext j i; exact hall i j)
  have hij₀ : i₀ ≠ j₀ := by rintro rfl; exact hHij₀ (hd i₀)
  by_cases hMB0 : MB i₀ j₀ = 0
  · have hAllOffZero (i j : Label B) (hij : i ≠ j) : MB i j = 0 := by
      have hEq := (hEdgePair i j i₀ j₀ hij hij₀).1
      rw [hMB0, smul_zero] at hEq
      exact (smul_eq_zero.mp hEq).resolve_left hHij₀
    rw [hExpandZ]
    have hDiagOnly :
        (∑ i : Label B, ∑ j : Label B,
          (z i * star (z j)) • (Matrix.vecMulVec (α i) (star (α j)) ⊗ₖ MB i j)) =
        ∑ i : Label B,
          ((Complex.normSq (z i) : ℝ) : ℂ) • (Matrix.vecMulVec (α i) (star (α i)) ⊗ₖ MB i i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Complex.star_def, Complex.mul_conj]
      · intro j _ hji
        rw [hAllOffZero i j (Ne.symm hji), Matrix.kronecker_zero, smul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hDiagOnly]
    exact isPSDProductSum_finset_sum Finset.univ _ fun i _ =>
      isPSDProductSum_smul (Complex.normSq_nonneg (z i))
        (isPSDProductSum_single (vecMulVec_posSemidef (α i)) (hMBdiagPSD i))
  · have hHi₀j₀ : H i₀ j₀ ≠ 0 := by
      have hSym := congrFun (congrFun hH.eq i₀) j₀
      simp only [Matrix.conjTranspose_apply] at hSym
      rw [← hSym]
      exact star_ne_zero.mpr hHij₀
    have hSwap := (hEdgePair j₀ i₀ i₀ j₀ hij₀.symm hij₀).2
    have hScNe : H i₀ j₀ • MB i₀ j₀ ≠ 0 := smul_ne_zero hHi₀j₀ hMB0
    have hProjSwap : Matrix.vecMulVec (α j₀) (star (α i₀)) = Matrix.vecMulVec (α i₀) (star (α j₀)) :=
      sub_eq_zero.mp ((kronecker_eq_zero_iff _ _).mp hSwap |>.resolve_right hScNe)
    obtain ⟨σ₀, hαj₀, _⟩ := vecMulVec_self_eq_swap_imp_parallel (α i₀) (α j₀)
      (hαNorm i₀) (hαNorm j₀) hProjSwap.symm
    have hBaseProj : Matrix.vecMulVec (α i₀) (star (α j₀)) =
        star σ₀ • Matrix.vecMulVec (α i₀) (star (α i₀)) := by
      ext a b
      simp only [hαj₀, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        star_mul', Matrix.smul_apply]
      ring
    let S_H : Finset (Label B) := Finset.univ.filter fun k => ∃ l : Label B, H l k ≠ 0
    have hParallel (k : Label B) (hkS : k ∈ S_H) :
        ∃ c : ℂ, α k = c • α i₀ ∧ star c * c = 1 := by
      obtain ⟨l, hHlk⟩ := (Finset.mem_filter.mp hkS).2
      have hkl : k ≠ l := by rintro rfl; exact hHlk (hd k)
      have hK := (hEdgePair k l i₀ j₀ hkl hij₀).2
      have hSc : H l k • MB i₀ j₀ ≠ 0 := smul_ne_zero hHlk hMB0
      have hEq : Matrix.vecMulVec (α k) (star (α l)) =
          star σ₀ • Matrix.vecMulVec (α i₀) (star (α i₀)) := by
        rw [← hBaseProj]
        exact sub_eq_zero.mp ((kronecker_eq_zero_iff _ _).mp hK |>.resolve_right hSc)
      obtain ⟨c, hc⟩ := vecMulVec_eq_smul_vecMulVec_imp_parallel (α k) (α l) (α i₀) (star σ₀)
        (hαNorm l) hEq
      have hcNorm : star c * c = 1 := by
        have h1 : star (c • α i₀) ⬝ᵥ (c • α i₀) = 1 := by rw [← hc]; exact hαNorm k
        have h2 : star (c • α i₀) ⬝ᵥ (c • α i₀) = (star c * c) * (star (α i₀) ⬝ᵥ α i₀) := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [h2, hαNorm i₀, mul_one] at h1
        exact h1
      exact ⟨c, hc, hcNorm⟩
    let coeff : Label B → ℂ := fun k =>
      if hkS : k ∈ S_H then Classical.choose (hParallel k hkS) else 0
    have hCoeffEq (k : Label B) (hkS : k ∈ S_H) : α k = coeff k • α i₀ := by
      simp only [coeff, dif_pos hkS]
      exact (Classical.choose_spec (hParallel k hkS)).1
    let zTilde : Label B → ℂ := fun k => if k ∈ S_H then coeff k * z k else 0
    let M_SH : QMat := partialTraceRight (V * (ρB ⊗ₖ Matrix.vecMulVec zTilde (star zTilde)) * Vᴴ)
    have hM_SH_psd : M_SH.PosSemidef :=
      partialTraceRight_posSemidef_mat _ ((hρB.kronecker (vecMulVec_posSemidef zTilde)).mul_mul_conjTranspose_same V)
    have hM_SH_eq : M_SH = ∑ i ∈ S_H, ∑ j ∈ S_H, (coeff i * z i * star (coeff j * z j)) • MB i j := by
      have hDec : Matrix.vecMulVec zTilde (star zTilde) =
          ∑ i : Label B, ∑ j : Label B, (zTilde i * star (zTilde j)) • Matrix.single i j (1 : ℂ) := by
        ext a b
        simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.single_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact (h (Finset.mem_univ b)).elim
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
        · intro h; exact (h (Finset.mem_univ a)).elim
      have hK : ρB ⊗ₖ Matrix.vecMulVec zTilde (star zTilde) =
          ∑ i : Label B, ∑ j : Label B,
            (zTilde i * star (zTilde j)) • (ρB ⊗ₖ Matrix.single i j (1 : ℂ)) := by
        rw [hDec]
        ext ⟨x, a⟩ ⟨y, b⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hFull : M_SH = ∑ i : Label B, ∑ j : Label B, (zTilde i * star (zTilde j)) • MB i j := by
        ext a b
        simp only [M_SH, MB, hK, partialTraceRight, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
      rw [hFull]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S_H)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_subset (Finset.subset_univ S_H)]
        · refine Finset.sum_congr rfl fun j hj => by simp [zTilde, hi, hj]
        · intro j _ hj; simp [zTilde, hj]
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [zTilde, hi]
    have hRecon :
        terminalMatter ctx (Matrix.vecMulVec z (star z)) =
          Matrix.vecMulVec (α i₀) (star (α i₀)) ⊗ₖ M_SH +
          ∑ i ∈ Finset.univ.filter (fun k : Label B => k ∉ S_H),
            ((Complex.normSq (z i) : ℝ) : ℂ) • (Matrix.vecMulVec (α i) (star (α i)) ⊗ₖ MB i i) := by
      rw [hExpandZ, hM_SH_eq]
      have hSumSplit :
          (∑ i : Label B, ∑ j : Label B,
            (z i * star (z j)) • (Matrix.vecMulVec (α i) (star (α j)) ⊗ₖ MB i j)) =
          (∑ i ∈ S_H, ∑ j : Label B,
            (z i * star (z j)) • (Matrix.vecMulVec (α i) (star (α j)) ⊗ₖ MB i j)) +
          (∑ i ∈ Finset.univ.filter (fun k : Label B => k ∉ S_H), ∑ j : Label B,
            (z i * star (z j)) • (Matrix.vecMulVec (α i) (star (α j)) ⊗ₖ MB i j)) := by
        have hEq := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Label B => k ∈ S_H)
          (fun i : Label B => ∑ j : Label B,
            (z i * star (z j)) • (Matrix.vecMulVec (α i) (star (α j)) ⊗ₖ MB i j))).symm
        have hF : Finset.univ.filter (fun k : Label B => k ∈ S_H) = S_H := by ext k; simp
        rw [hF] at hEq
        exact hEq
      rw [hSumSplit]
      congr 1
      · have hDropJ :
            (∑ i ∈ S_H, ∑ j : Label B,
              (z i * star (z j)) • (Matrix.vecMulVec (α i) (star (α j)) ⊗ₖ MB i j)) =
            ∑ i ∈ S_H, ∑ j ∈ S_H,
              (z i * star (z j)) • (Matrix.vecMulVec (α i) (star (α j)) ⊗ₖ MB i j) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          symm
          refine Finset.sum_subset (Finset.subset_univ S_H) fun j _ hj => ?_
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          have hHji : H j i = 0 := by
            by_contra hNe
            have hHij : H i j ≠ 0 := by
              have hSym := congrFun (congrFun hH.eq i) j
              simp only [Matrix.conjTranspose_apply] at hSym
              rw [← hSym]; exact star_ne_zero.mpr hNe
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hHij⟩⟩)
          rw [hNonEdgeZero i j hij hHji, Matrix.kronecker_zero, smul_zero]
        rw [hDropJ]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        rw [hCoeffEq i hi, hCoeffEq j hj]
        simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
        ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hiNot : i ∉ S_H := (Finset.mem_filter.mp hi).2
        rw [Finset.sum_eq_single i]
        · rw [Complex.star_def, Complex.mul_conj]
        · intro j _ hji
          have hHji : H j i = 0 := by
            by_contra hNe
            exact hiNot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j, hNe⟩⟩)
          rw [hNonEdgeZero i j (Ne.symm hji) hHji, Matrix.kronecker_zero, smul_zero]
        · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hRecon]
    exact isPSDProductSum_add
      (isPSDProductSum_single (vecMulVec_posSemidef (α i₀)) hM_SH_psd)
      (isPSDProductSum_finset_sum _ _ fun i _ =>
        isPSDProductSum_smul (Complex.normSq_nonneg (z i))
          (isPSDProductSum_single (vecMulVec_posSemidef (α i)) (hMBdiagPSD i)))

/-- **STANDALONE UNCONDITIONAL MODEL-LEVEL LITERAL `1/100, 1/1000` EXCLUSION — TWO-SITE
PRE-BUS-CONTROLLED `localLiftA U * busControlledB WB` ON SITE-B-PURE `ω = ρA ⊗ₖ |b₀⟩⟨b₀|`
(ARBITRARY `|B|`, ARBITRARY `K`, ARBITRARY `H`, ZERO `hExit`, ZERO `hOrbitSepExit`, ZERO `hStrictII_data`!):** -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_localLiftA_mul_busControlledB_siteBPure
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hStrictExtracted :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          ¬ IsDiagonalB1 ctx)
    (hShapeExtracted :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          ∃ (ρA : QMat) (b₀ : Qubit → ℂ)
            (U : CMatrix (Qubit × Label (Fin rest)) (Qubit × Label (Fin rest)))
            (WB : Label (Fin rest) → QMat),
            ρA.PosSemidef ∧ star b₀ ⬝ᵥ b₀ = 1 ∧
            ctx.ω.matrix = ρA ⊗ₖ Matrix.vecMulVec b₀ (star b₀) ∧
            localLiftA U ∈ ctx.G ∧ (∀ k, (WB k)ᴴ * WB k = 1) ∧
            ctx.T = localLiftA U * busControlledB WB) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine r2_ii_reached_sector_schur_or_signed_defect kappa m hB hG hBg hStrictExtracted ?_
  intro rest hrest e ctx wordLetters temporalLetters d hOrder hω hWord hTemp hT hTempCirc hReidx
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨ρA, b₀, U, WB, hρA, hb₀, hωEq, hLA, hWB, hTeq⟩ :=
    hShapeExtracted rest hrest e ctx wordLetters temporalLetters hOrder hω hWord hTemp hT hTempCirc hReidx
  left
  intro s hs z hz _
  apply reachedOrderSchurForm_posSemidef_of_terminalPT_posSemidef ctx d.f d.hf d.Ktilde d.hKh
    d.hKsq d.hComm d.hCompare s hs z hz
  exact isPSDProductSum_ppt
    (terminalMatter_isPSDProductSum_of_localLiftA_mul_busControlledB_siteBPure ctx d.H d.hH d.hd
      d.hn d.hk ρA hρA b₀ hb₀ hωEq U hLA WB hWB hTeq z)

/-- **STANDALONE UNCONDITIONAL MODEL-LEVEL LITERAL `1/100, 1/1000` EXCLUSION — TWO-SITE
PRE-BUS-CONTROLLED `localLiftB V * busControlledA WA` ON SITE-A-PURE `ω = |a₀⟩⟨a₀| ⊗ₖ ρB`
(ARBITRARY `|B|`, ARBITRARY `K`, ARBITRARY `H`, ZERO `hExit`, ZERO `hOrbitSepExit`, ZERO `hStrictII_data`!):** -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_localLiftB_mul_busControlledA_siteAPure
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hStrictExtracted :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          ¬ IsDiagonalB1 ctx)
    (hShapeExtracted :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          ∃ (a₀ : Qubit → ℂ) (ρB : QMat)
            (V : CMatrix (Qubit × Label (Fin rest)) (Qubit × Label (Fin rest)))
            (WA : Label (Fin rest) → QMat),
            star a₀ ⬝ᵥ a₀ = 1 ∧ ρB.PosSemidef ∧
            ctx.ω.matrix = Matrix.vecMulVec a₀ (star a₀) ⊗ₖ ρB ∧
            localLiftB V ∈ ctx.G ∧ (∀ k, (WA k)ᴴ * WA k = 1) ∧
            ctx.T = localLiftB V * busControlledA WA) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine r2_ii_reached_sector_schur_or_signed_defect kappa m hB hG hBg hStrictExtracted ?_
  intro rest hrest e ctx wordLetters temporalLetters d hOrder hω hWord hTemp hT hTempCirc hReidx
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨a₀, ρB, V, WA, ha₀, hρB, hωEq, hLB, hWA, hTeq⟩ :=
    hShapeExtracted rest hrest e ctx wordLetters temporalLetters hOrder hω hWord hTemp hT hTempCirc hReidx
  left
  intro s hs z hz _
  apply reachedOrderSchurForm_posSemidef_of_terminalPT_posSemidef ctx d.f d.hf d.Ktilde d.hKh
    d.hKsq d.hComm d.hCompare s hs z hz
  exact isPSDProductSum_ppt
    (terminalMatter_isPSDProductSum_of_localLiftB_mul_busControlledA_siteAPure ctx d.H d.hH d.hd
      d.hn d.hk a₀ ha₀ ρB hρB hωEq V hLB WA hWA hTeq z)

end PreBusControlledEntanglingClose

/-! ## Section 3: UNCONDITIONAL Arbitrary-`|B|` Pure-State (`ω * ω = ω`) Automatic Scalar-`K` Engine -/

section PureStateScalarKEngine

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Elementary Cauchy–Schwarz trace lower bound for any nonzero Hermitian orthogonal projection:
`Pᴴ = P ∧ P * P = P ∧ P ≠ 0 → 1 ≤ (P.trace).re`. -/
private lemma herm_proj_trace_re_ge_one_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : CMatrix ι ι) (hPH : P.IsHermitian) (hPsq : P * P = P) (hPne : P ≠ 0) :
    1 ≤ (P.trace).re := by
  -- Pick a column `j₀` of `P` that is nonzero, normalize `u = (P · j₀) / ‖P · j₀‖`
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀ : ι, P i₀ j₀ ≠ 0 := by
    by_contra hall; push_neg at hall; exact hPne (by ext a b; exact hall a b)
  let v : ι → ℂ := fun i => P i j₀
  have hvNormPos : 0 < ∑ i : ι, Complex.normSq (v i) := by
    refine Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hij₀⟩
  let r : ℝ := Real.sqrt (∑ i : ι, Complex.normSq (v i))
  have hrPos : 0 < r := Real.sqrt_pos.mpr hvNormPos
  let u : ι → ℂ := fun i => ((r⁻¹ : ℝ) : ℂ) * v i
  have huNorm : ∑ i : ι, Complex.normSq (u i) = 1 := by
    have hEq : ∑ i : ι, Complex.normSq (u i) = r⁻¹ * r⁻¹ * ∑ i : ι, Complex.normSq (v i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [u, Complex.normSq_mul, Complex.normSq_ofReal]
    rw [hEq]
    have hsq : r * r = ∑ i : ι, Complex.normSq (v i) := Real.mul_self_sqrt hvNormPos.le
    rw [← hsq]
    field_simp [hrPos.ne']
  have hPu : P *ᵥ u = u := by
    ext i
    have hCol : (P *ᵥ v) i = v i := by
      have hE := congrFun (congrFun hPsq i) j₀
      simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, v] using hE
    simp only [Matrix.mulVec, dotProduct, u]
    calc (∑ k : ι, P i k * (((r⁻¹ : ℝ) : ℂ) * v k))
        = ((r⁻¹ : ℝ) : ℂ) * ∑ k : ι, P i k * v k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = ((r⁻¹ : ℝ) : ℂ) * (P *ᵥ v) i := rfl
      _ = ((r⁻¹ : ℝ) : ℂ) * v i := by rw [hCol]
  -- `Q := P - u uᴴ` is PSD: for every `w`, `wᴴ Q w = ‖P w‖² - |⟨u, P w⟩|² ≥ 0` by Cauchy–Schwarz!
  have hDiffPSD : (P - Matrix.vecMulVec u (star u)).PosSemidef := by
    have hDiffH : (P - Matrix.vecMulVec u (star u)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hPH.eq]
      congr 1
      ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hDiffH, fun w => ?_⟩
    let y : ι → ℂ := P *ᵥ w
    have hPw : star w ⬝ᵥ (P *ᵥ w) = ∑ i : ι, (Complex.normSq (y i) : ℂ) := by
      have hEq : P = Pᴴ * P := by rw [hPH.eq, hPsq]
      calc star w ⬝ᵥ (P *ᵥ w) = star w ⬝ᵥ ((Pᴴ * P) *ᵥ w) := by rw [← hEq]
        _ = star (P *ᵥ w) ⬝ᵥ (P *ᵥ w) := by
            rw [← Matrix.mulVec_mulVec]
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
              star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            conv_rhs => arg 2; ext k; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : ι, (Complex.normSq (y i) : ℂ) := by
            simp only [dotProduct, Pi.star_apply, y]
            refine Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have huw : star u ⬝ᵥ w = star u ⬝ᵥ y := by
      have h1 : star u ⬝ᵥ (P *ᵥ w) = star (Pᴴ *ᵥ u) ⬝ᵥ w := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hPH.eq, hPu]
    have hRank1 : star w ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ w) =
        (Complex.normSq (star u ⬝ᵥ y) : ℂ) := by
      have h1 : Matrix.vecMulVec u (star u) *ᵥ w = (star u ⬝ᵥ w) • u := by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, dotProduct_smul, smul_eq_mul, huw]
      have hConj : star w ⬝ᵥ u = star (star u ⬝ᵥ w) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hConj, huw, Complex.star_def, Complex.mul_conj]
    rw [Matrix.sub_mulVec, dotProduct_sub, hPw, hRank1]
    -- Lagrange identity: `∑ |u_i|² * ∑ |y_i|² - |∑ u_i* y_i|² = (1/2) ∑_{i,j} |u_i y_j - u_j y_i|² ≥ 0`!
    have hCS : Complex.normSq (star u ⬝ᵥ y) ≤ ∑ i : ι, Complex.normSq (y i) := by
      have hLag :
          (∑ i : ι, Complex.normSq (u i)) * (∑ i : ι, Complex.normSq (y i)) -
            Complex.normSq (star u ⬝ᵥ y) =
          (2 : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, Complex.normSq (u i * y j - u j * y i) := by
        have hNormDot : Complex.normSq (star u ⬝ᵥ y) =
            (∑ i : ι, ∑ j : ι, (star (u i) * y i * u j * star (y j))).re := by
          have h1 := Complex.mul_conj (star u ⬝ᵥ y)
          have h2 : ((star u ⬝ᵥ y) * star (star u ⬝ᵥ y)).re = Complex.normSq (star u ⬝ᵥ y) := by
            simpa [Complex.star_def] using congrArg Complex.re h1
          rw [← h2]
          congr 1
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hExp :
            (∑ i : ι, ∑ j : ι, Complex.normSq (u i * y j - u j * y i)) =
            2 * ((∑ i : ι, Complex.normSq (u i)) * (∑ j : ι, Complex.normSq (y j))) -
            2 * Complex.normSq (star u ⬝ᵥ y) := by
          have hTerm (i j : ι) :
              Complex.normSq (u i * y j - u j * y i) =
                Complex.normSq (u i) * Complex.normSq (y j) +
                Complex.normSq (u j) * Complex.normSq (y i) -
                (star (u i) * y i * u j * star (y j)).re -
                (star (u j) * y j * u i * star (y i)).re := by
            have h1 := Complex.mul_conj (u i * y j - u j * y i)
            have hRe : ((u i * y j - u j * y i) * star (u i * y j - u j * y i)).re =
                Complex.normSq (u i * y j - u j * y i) := by
              simpa [Complex.star_def] using congrArg Complex.re h1
            rw [← hRe]
            have hAlg : (u i * y j - u j * y i) * star (u i * y j - u j * y i) =
                (u i * star (u i)) * (y j * star (y j)) +
                (u j * star (u j)) * (y i * star (y i)) -
                (star (u i) * y i * u j * star (y j)) -
                (star (u j) * y j * u i * star (y i)) := by
              simp only [star_sub, star_mul']; ring
            rw [hAlg]
            simp only [Complex.sub_re, Complex.add_re, Complex.star_def, Complex.mul_conj]
            simp only [← Complex.ofReal_mul, Complex.ofReal_re]
          simp_rw [hTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have hA : (∑ i : ι, ∑ j : ι, Complex.normSq (u i) * Complex.normSq (y j)) =
              (∑ i : ι, Complex.normSq (u i)) * (∑ j : ι, Complex.normSq (y j)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
          have hB : (∑ i : ι, ∑ j : ι, Complex.normSq (u j) * Complex.normSq (y i)) =
              (∑ i : ι, Complex.normSq (u i)) * (∑ j : ι, Complex.normSq (y j)) := by
            rw [Finset.sum_comm]; exact hA
          have hC : (∑ i : ι, ∑ j : ι, (star (u i) * y i * u j * star (y j)).re) =
              Complex.normSq (star u ⬝ᵥ y) := by
            rw [hNormDot, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ => (Complex.re_sum ..).symm
          have hD : (∑ i : ι, ∑ j : ι, (star (u j) * y j * u i * star (y i)).re) =
              Complex.normSq (star u ⬝ᵥ y) := by
            rw [Finset.sum_comm]; exact hC
          rw [hA, hB, hC, hD]; ring
        rw [hExp]; ring
      rw [huNorm, one_mul] at hLag
      have hNN : 0 ≤ (2 : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, Complex.normSq (u i * y j - u j * y i) :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          Complex.normSq_nonneg _)
      linarith
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
      Complex.re_sum, Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im,
      Finset.sum_const_zero, sub_self, and_true]
    linarith
  -- Every PSD matrix has `(Tr Q).re ≥ 0`, so `(Tr P).re ≥ (Tr (u uᴴ)).re = 1`!
  have hTrDiffNN : 0 ≤ ((P - Matrix.vecMulVec u (star u)).trace).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have hEi := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hDiffPSD).2 (Pi.single i (1 : ℂ))
    have hRe := (Complex.le_def.mp hEi).1
    have hEq : star (Pi.single i (1 : ℂ)) ⬝ᵥ ((P - Matrix.vecMulVec u (star u)) *ᵥ Pi.single i (1 : ℂ)) =
        (P - Matrix.vecMulVec u (star u)) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rwa [hEq] at hRe
  have hTrU : ((Matrix.vecMulVec u (star u)).trace).re = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.re_sum]
    have hEq : ∑ i : ι, (u i * star (u i)).re = ∑ i : ι, Complex.normSq (u i) :=
      Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hEq, huNorm]
  rw [Matrix.trace_sub, Complex.sub_re, hTrU] at hTrDiffNN
  linarith

/-- **UNCONDITIONAL PURE-STATE AUTOMATIC SCALAR-`K` THEOREM (ARBITRARY `|B|`, ARBITRARY `T`!):**
Whenever `ctx.ω` is pure (`ctx.ω.matrix * ctx.ω.matrix = ctx.ω.matrix`), EVERY Hermitian involution
`Ktilde` commuting with `ctx.ω.matrix` acts as a scalar `± 1` on `ctx.ω.matrix`! -/
theorem ctx_pure_omega_forces_scalar_K (ctx : QuantumContext B)
    (hPure : ctx.ω.matrix * ctx.ω.matrix = ctx.ω.matrix)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix) :
    Ktilde * ctx.ω.matrix = ctx.ω.matrix ∨ Ktilde * ctx.ω.matrix = -ctx.ω.matrix := by
  let ωp : Matter := ((2 : ℂ)⁻¹) • (ctx.ω.matrix + Ktilde * ctx.ω.matrix)
  let ωm : Matter := ((2 : ℂ)⁻¹) • (ctx.ω.matrix - Ktilde * ctx.ω.matrix)
  have hωH : ctx.ω.matrix.IsHermitian := ctx.ω.positive.isHermitian
  have hKωH : (Ktilde * ctx.ω.matrix).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hωH.eq, hKh.eq, hComm.eq]
  have hωpH : ωp.IsHermitian := by
    dsimp only [ωp]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hωH.eq, hKωH.eq]
    simp
  have hωmH : ωm.IsHermitian := by
    dsimp only [ωm]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hωH.eq, hKωH.eq]
    simp
  have hKωSq : (Ktilde * ctx.ω.matrix) * (Ktilde * ctx.ω.matrix) = ctx.ω.matrix := by
    calc (Ktilde * ctx.ω.matrix) * (Ktilde * ctx.ω.matrix)
        = Ktilde * (ctx.ω.matrix * Ktilde) * ctx.ω.matrix := by simp only [Matrix.mul_assoc]
      _ = Ktilde * (Ktilde * ctx.ω.matrix) * ctx.ω.matrix := by rw [← hComm.eq]
      _ = (Ktilde * Ktilde) * (ctx.ω.matrix * ctx.ω.matrix) := by simp only [Matrix.mul_assoc]
      _ = ctx.ω.matrix := by rw [hKsq, hPure, Matrix.one_mul]
  have hωKω : ctx.ω.matrix * (Ktilde * ctx.ω.matrix) = Ktilde * ctx.ω.matrix := by
    calc ctx.ω.matrix * (Ktilde * ctx.ω.matrix)
        = (ctx.ω.matrix * Ktilde) * ctx.ω.matrix := by rw [Matrix.mul_assoc]
      _ = (Ktilde * ctx.ω.matrix) * ctx.ω.matrix := by rw [← hComm.eq]
      _ = Ktilde * (ctx.ω.matrix * ctx.ω.matrix) := by rw [Matrix.mul_assoc]
      _ = Ktilde * ctx.ω.matrix := by rw [hPure]
  have hKωω : (Ktilde * ctx.ω.matrix) * ctx.ω.matrix = Ktilde * ctx.ω.matrix := by
    rw [Matrix.mul_assoc, hPure]
  have hωpSq : ωp * ωp = ωp := by
    dsimp only [ωp]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hPure, hωKω, hKωω, hKωSq]
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hωmSq : ωm * ωm = ωm := by
    dsimp only [ωm]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hPure, hωKω, hKωω, hKωSq]
    ext a b; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hSum : ωp + ωm = ctx.ω.matrix := by
    dsimp only [ωp, ωm]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  by_cases hp0 : ωp = 0
  · right
    have h1 : ctx.ω.matrix + Ktilde * ctx.ω.matrix = 0 := by
      have h2 := congrArg (fun M : Matter => (2 : ℂ) • M) hp0
      dsimp only [ωp] at h2
      rw [smul_smul, show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, one_smul, smul_zero] at h2
      exact h2
    exact eq_neg_of_add_eq_zero_right h1
  · by_cases hm0 : ωm = 0
    · left
      have h1 : ctx.ω.matrix - Ktilde * ctx.ω.matrix = 0 := by
        have h2 := congrArg (fun M : Matter => (2 : ℂ) • M) hm0
        dsimp only [ωm] at h2
        rw [smul_smul, show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, one_smul, smul_zero] at h2
        exact h2
      exact (sub_eq_zero.mp h1).symm
    · exfalso
      have h1 : 1 ≤ (ωp.trace).re := herm_proj_trace_re_ge_one_of_ne_zero ωp hωpH hωpSq hp0
      have h2 : 1 ≤ (ωm.trace).re := herm_proj_trace_re_ge_one_of_ne_zero ωm hωmH hωmSq hm0
      have hTr : (ωp.trace).re + (ωm.trace).re = 1 := by
        rw [← Complex.add_re, ← Matrix.trace_add, hSum, ctx.ω.trace_one]; rfl
      linarith

/-- **UNCONDITIONAL PURE-STATE TWO-SIGN-ACTIVE `H` DIRECT `False` (ZERO SCALAR-`K` PREMISE!):** -/
theorem ctx_false_of_pure_omega_two_sign_active_H (ctx : QuantumContext B)
    (hPure : ctx.ω.matrix * ctx.ω.matrix = ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hPosActive : sectorH H f 1 ≠ 0) (hNegActive : sectorH H f (-1) ≠ 0) :
    False := by
  rcases ctx_pure_omega_forces_scalar_K ctx hPure Ktilde hKh hKsq hComm with hPos | hNeg
  · exact ctx_strict_b2_false_of_scalar_K_two_sign_active_H ctx H hH hd hn hk f hf Ktilde hKh hKsq
      hComm hCompare 1 (Or.inl rfl) (by simpa using hPos) hPosActive hNegActive
  · exact ctx_strict_b2_false_of_scalar_K_two_sign_active_H ctx H hH hd hn hk f hf Ktilde hKh hKsq
      hComm hCompare (-1) (Or.inr rfl) (by simpa using hNeg) hPosActive hNegActive

/-- **UNCONDITIONAL PURE-STATE NO SAME-SIGN CROSS-ORDER COARRIVAL DIRECT `False`:** -/
theorem ctx_false_of_pure_omega_no_sameSign_coarrival (ctx : QuantumContext B)
    (hPure : ctx.ω.matrix * ctx.ω.matrix = ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hNoCoarr : ¬ ∃ (r i j : Label B),
      i.1 = 0 ∧ j.1 = 1 ∧ f i = f j ∧
      compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
      compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0) :
    False := by
  rcases ctx_pure_omega_forces_scalar_K ctx hPure Ktilde hKh hKsq hComm with hPos | hNeg
  · exact ctx_false_of_scalarK_no_sameSign_crossOrder_coarrival_II ctx H hH hd hn hk f hf hOpp
      Ktilde hKh hKsq hComm hCompare 1 (Or.inl rfl) (by simpa using hPos) hNoCoarr
  · exact ctx_false_of_scalarK_no_sameSign_crossOrder_coarrival_II ctx H hH hd hn hk f hf hOpp
      Ktilde hKh hKsq hComm hCompare (-1) (Or.inr rfl) (by simpa using hNeg) hNoCoarr

/-- **STANDALONE MODEL-LEVEL LITERAL `1/100, 1/1000` EXCLUSION — PURE `ω` + TWO-SIGN `H`
(ARBITRARY `|B|`, ARBITRARY MULTI-LETTER TWO-SITE `T`, ZERO SCALAR-`K` PREMISE!):** -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_pure_two_sign_active_H
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hNotB1 : ¬ IsDiagonalB1 ctx)
    (hPure : ctx.ω.matrix * ctx.ω.matrix = ctx.ω.matrix)
    (hTwoSign : ∀ d : StrictIIContextData ctx,
      sectorH d.H d.f 1 ≠ 0 ∧ sectorH d.H d.f (-1) ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨d⟩ := extracted_strictII_context_data kappa m hB hG hBg e hOrder ctx hω hT hNotB1
  obtain ⟨hPos, hNeg⟩ := hTwoSign d
  exact (ctx_false_of_pure_omega_two_sign_active_H ctx hPure d.H d.hH d.hd d.hn d.hk d.f d.hf
    d.Ktilde d.hKh d.hKsq d.hComm d.hCompare hPos hNeg).elim

/-- **STANDALONE MODEL-LEVEL LITERAL `1/100, 1/1000` EXCLUSION — PURE `ω` + NO SAME-SIGN COARRIVAL
(ARBITRARY `|B|`, ARBITRARY MULTI-LETTER TWO-SITE `T`, ZERO SCALAR-`K` PREMISE!):** -/
theorem quantum_model_strict_b2_r2_ii_not_gie_of_pure_no_sameSign_coarrival
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hNotB1 : ¬ IsDiagonalB1 ctx)
    (hPure : ctx.ω.matrix * ctx.ω.matrix = ctx.ω.matrix)
    (hNoCoarr : ∀ d : StrictIIContextData ctx,
      ¬ ∃ (r i j : Label (Fin rest)),
        i.1 = 0 ∧ j.1 = 1 ∧ d.f i = d.f j ∧
        compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
        compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨d⟩ := extracted_strictII_context_data kappa m hB hG hBg e hOrder ctx hω hT hNotB1
  exact (ctx_false_of_pure_omega_no_sameSign_coarrival ctx hPure d.H d.hH d.hd d.hn d.hk d.f d.hf
    d.hOppBus d.Ktilde d.hKh d.hKsq d.hComm d.hCompare (hNoCoarr d)).elim

end PureStateScalarKEngine

/-! ## Section 4: Arbitrary-Rank, Arbitrary-`K` Universal `W`-Matter Proportionality,
`Tᴴ` Zero-Edge Block Orthogonality, and Prefix/Suffix Letterwise Peeling -/

section UniversalMatterProportionalityAndPeeling

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private lemma orbitMatterReadout_single_eq_sum_matterBlock (ctx : QuantumContext B)
    (W : Gate B) (a b : Label B) :
    orbitMatterReadout ctx W (Matrix.single b a (1 : ℂ)) =
      ∑ r : Label B, matterBlock W r b * ctx.ω.matrix * (matterBlock W r a)ᴴ := by
  ext p q
  simp only [orbitMatterReadout, partialTraceRight, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
    Matrix.conjTranspose_apply, matterBlock, Matrix.submatrix_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun y _ => by simp
    · intro k _ hk; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ b)).elim
  · intro k _ hk
    apply Finset.sum_eq_zero; intro x _
    have hS0 : (∑ z : Whole (Label B),
        W (p, r) z * (ctx.ω.matrix z.1 x * if b = z.2 ∧ a = k then (1 : ℂ) else 0)) = 0 :=
      Finset.sum_eq_zero fun z _ => by simp [Ne.symm hk]
    rw [hS0, zero_mul]
  · intro h; exact (h (Finset.mem_univ a)).elim

/-- **UNIVERSAL ARBITRARY-RANK ARBITRARY-`K` `W`-MATTER PROPORTIONALITY LAW:**
For EVERY `W ∈ ctx.G` (including `T, Tᴴ, T*D^s, D^s*T`, and every prefix/suffix/letter of `wordLetters`!)
and ANY two off-diagonal index pairs `a ≠ b` and `a₀ ≠ b₀`:
`H a₀ b₀ • ∑ r, W_{r,b} ω W_{r,a}ᴴ = H a b • ∑ r, W_{r,b₀} ω W_{r,a₀}ᴴ`! -/
theorem ctx_orbit_matter_proportional_to_H (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G)
    (a b a₀ b₀ : Label B) (hab : a ≠ b) (hab₀ : a₀ ≠ b₀) :
    H a₀ b₀ • (∑ r : Label B, matterBlock W r b * ctx.ω.matrix * (matterBlock W r a)ᴴ) =
      H a b • (∑ r : Label B, matterBlock W r b₀ * ctx.ω.matrix * (matterBlock W r a₀)ᴴ) := by
  let X : BusMat B :=
    H a₀ b₀ • Matrix.single b a (1 : ℂ) - H a b • Matrix.single b₀ a₀ (1 : ℂ)
  have hXKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    refine (hk X).mpr ⟨fun k => ?_, ?_⟩
    · simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      have h1 : ¬ (b = k ∧ a = k) := fun ⟨hbk, hak⟩ => hab (hak.trans hbk.symm)
      have h2 : ¬ (b₀ = k ∧ a₀ = k) := fun ⟨hbk, hak⟩ => hab₀ (hak.trans hbk.symm)
      simp [h1, h2]
    · dsimp only [X]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_mul_single, Matrix.trace_mul_single,
        MulOpposite.op_one, one_smul, one_smul, smul_eq_mul, smul_eq_mul]
      ring
  have hMat := (ctx.hAnn W hW X hXKer).1
  have hKron : ctx.ω.matrix ⊗ₖ X =
      H a₀ b₀ • (ctx.ω.matrix ⊗ₖ Matrix.single b a (1 : ℂ)) -
      H a b • (ctx.ω.matrix ⊗ₖ Matrix.single b₀ a₀ (1 : ℂ)) := by
    ext ⟨p, x⟩ ⟨q, y⟩
    simp only [X, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hLin : orbitMatterReadout ctx W X =
      H a₀ b₀ • orbitMatterReadout ctx W (Matrix.single b a (1 : ℂ)) -
      H a b • orbitMatterReadout ctx W (Matrix.single b₀ a₀ (1 : ℂ)) := by
    ext p q
    simp only [orbitMatterReadout, partialTraceRight, hKron, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  change orbitMatterReadout ctx W X = 0 at hMat
  rw [hLin, orbitMatterReadout_single_eq_sum_matterBlock, orbitMatterReadout_single_eq_sum_matterBlock] at hMat
  exact sub_eq_zero.mp hMat

/-- **ARBITRARY-RANK, ARBITRARY-`K` `Tᴴ` ZERO-EDGE BLOCK ORTHOGONALITY (DROPS FULL-RANK `ω`,
EXACT-BLOCK, AND SCALAR `K`!):**
For EVERY `r₀ ≠ r₁` with `H r₀ r₁ = 0`:
1. `∑ i, (matterBlock ctx.T r₁ i)ᴴ * ctx.ω.matrix * matterBlock ctx.T r₀ i = 0`, AND
2. `∀ i, compressedEffect ctx.ω.matrix ctx.Tᴴ i r₀ r₁ = 0`!
Directly kills ALL 5 Suite-3 Phase 0A circuits (`MIX_2L_pure/rk2/full`, `ALT_3L_pure_CB_LA_CB`,
`NSK_2L_twoSign_LA_CB`) at `W = ctx.Tᴴ`! -/
theorem ctx_adjoint_zero_edge_block_orthogonality (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r₀ r₁ : Label B) (hNe : r₀ ≠ r₁) (hH0 : H r₀ r₁ = 0) :
    (∑ i : Label B, (matterBlock ctx.T r₁ i)ᴴ * ctx.ω.matrix * matterBlock ctx.T r₀ i = 0) ∧
    (∀ i : Label B, compressedEffect ctx.ω.matrix ctx.Tᴴ i r₀ r₁ = 0) := by
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single r₁ r₀ (1 : ℂ)) := by
    refine (hk _).mpr ⟨fun k => ?_, ?_⟩
    · simp only [Matrix.single_apply]
      have hNot : ¬ (r₁ = k ∧ r₀ = k) := fun ⟨h1, h2⟩ => hNe (h2.trans h1.symm)
      simp [hNot]
    · rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]; exact hH0
  have hAnn := ctx.hAnn ctx.Tᴴ (ctx.hG_adj _ ctx.hT_mem) _ hKer
  constructor
  · have hMat := hAnn.1
    change orbitMatterReadout ctx ctx.Tᴴ (Matrix.single r₁ r₀ (1 : ℂ)) = 0 at hMat
    rw [orbitMatterReadout_single_eq_sum_matterBlock] at hMat
    have hEq : (∑ i : Label B, matterBlock ctx.Tᴴ i r₁ * ctx.ω.matrix * (matterBlock ctx.Tᴴ i r₀)ᴴ) =
        ∑ i : Label B, (matterBlock ctx.T r₁ i)ᴴ * ctx.ω.matrix * matterBlock ctx.T r₀ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : matterBlock ctx.Tᴴ i r₁ = (matterBlock ctx.T r₁ i)ᴴ := by
        ext p q; simp [matterBlock, Matrix.conjTranspose_apply]
      have h2 : (matterBlock ctx.Tᴴ i r₀)ᴴ = matterBlock ctx.T r₀ i := by
        ext p q; simp [matterBlock, Matrix.conjTranspose_apply]
      rw [h1, h2]
    exact hEq.symm.trans hMat
  · intro i
    have hPop := hAnn.2 i
    rwa [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at hPop

/-- Direct `False` exit from ANY `W ∈ ctx.G` violating `W`-matter proportionality. -/
theorem ctx_false_of_orbit_matter_not_proportional_to_H (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hViol : ∃ W ∈ ctx.G, ∃ a b a₀ b₀ : Label B, a ≠ b ∧ a₀ ≠ b₀ ∧
      H a₀ b₀ • (∑ r : Label B, matterBlock W r b * ctx.ω.matrix * (matterBlock W r a)ᴴ) ≠
        H a b • (∑ r : Label B, matterBlock W r b₀ * ctx.ω.matrix * (matterBlock W r a₀)ᴴ)) :
    False := by
  obtain ⟨W, hW, a, b, a₀, b₀, hab, hab₀, hNe⟩ := hViol
  exact hNe (ctx_orbit_matter_proportional_to_H ctx H hk W hW a b a₀ b₀ hab hab₀)

/-- Direct `False` exit from ANY arbitrary-rank arbitrary-`K` `Tᴴ` zero-edge violation. -/
theorem ctx_false_of_adjoint_zero_edge_violation (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hViol : ∃ r₀ r₁ : Label B, r₀ ≠ r₁ ∧ H r₀ r₁ = 0 ∧
      ((∑ i : Label B, (matterBlock ctx.T r₁ i)ᴴ * ctx.ω.matrix * matterBlock ctx.T r₀ i ≠ 0) ∨
       (∃ i : Label B, compressedEffect ctx.ω.matrix ctx.Tᴴ i r₀ r₁ ≠ 0))) :
    False := by
  obtain ⟨r₀, r₁, hNe, hH0, hV⟩ := hViol
  have hOrth := ctx_adjoint_zero_edge_block_orthogonality ctx H hk r₀ r₁ hNe hH0
  rcases hV with hM | ⟨i, hP⟩
  · exact hM hOrth.1
  · exact hP (hOrth.2 i)

/-- **PREFIX / SUFFIX / LETTERWISE PEELING IN `ctx.G`:**
Every subword (`take k`, `drop k`, single letter, and adjoints) of any list of letters in `ctx.G`
belongs to `ctx.G`, hence inherits ALL `ctx.hAnn`, `offdiag(D_r^W) ∈ ℂ • H`, and `W`-matter
proportionality laws! -/
theorem localCircuit_mem_G_of_letters_mem (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G) :
    localCircuit w ∈ ctx.G := by
  induction w with
  | nil => simpa [localCircuit] using ctx.hG_one
  | cons l ws ih =>
    simp only [localCircuit]
    exact ctx.hG_mul _ (ih fun x hx => hw x (List.mem_cons_of_mem l hx))
      _ (hw l List.mem_cons_self)

theorem localCircuit_take_mem_G (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G) (k : ℕ) :
    localCircuit (w.take k) ∈ ctx.G :=
  localCircuit_mem_G_of_letters_mem ctx (w.take k) fun l hl => hw l (List.mem_of_mem_take hl)

theorem localCircuit_drop_mem_G (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G) (k : ℕ) :
    localCircuit (w.drop k) ∈ ctx.G :=
  localCircuit_mem_G_of_letters_mem ctx (w.drop k) fun l hl => hw l (List.mem_of_mem_drop hl)

end UniversalMatterProportionalityAndPeeling

/-! ## Section 5: Upgraded Unified Master Return (`1 / 100, 1 / 1000`, ZERO `hOrbitSepExit`) -/

section UpgradedTwoSiteMasterReturn

/-- **ROUND-13 UPGRADED UNIFIED MASTER RETURN (`r2_ii_twosite_nonproduct_close`):**
Strictly subsumes frozen Module #198 (`r2_ii_clocked_orbit_and_nonproduct_schur_close`) at literal
`1 / 100, 1 / 1000` (ZERO `hOrbitSepExit`, ZERO `hStrictII_data`!) by adding:
1. **UNCONDITIONAL Arbitrary-`|B|` Two-Site Bus-Controlled Post-Processing** (`busControlledLocal * localLiftA/B * localPre`),
2. **UNCONDITIONAL Arbitrary-`|B|` Two-Site Pre-Bus-Controlled Entangling** (`localLiftA * busControlledB` on Site-B-pure `ω` & `localLiftB * busControlledA` on Site-A-pure `ω`),
3. **UNCONDITIONAL Arbitrary-`|B|` Pure-State (`ω² = ω`) Two-Sign & No-Coarrival Closures** (ZERO scalar-`K` premise!),
4. **Arbitrary-Rank, Arbitrary-`K` Universal `W`-Matter Proportionality & `Tᴴ` Zero-Edge Block Orthogonality**,
5. **Prefix / Suffix Letterwise Peeling** (`localCircuit (wordLetters.take k)` & `drop k`),
together with all inherited Module #198 exits! -/
theorem r2_ii_twosite_nonproduct_close
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hStrictExtracted :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          ¬ IsDiagonalB1 ctx)
    (hExit :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
          (d : StrictIIContextData ctx),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          ctx.T = reindexedCircuit m e m.core.word →
          -- New Round-13 Exit A: Two-site busControlledLocal post-processing on one-site circuit
          ((∃ (UA UB : Label (Fin rest) → QMat)
              (U : CMatrix (Qubit × Label (Fin rest)) (Qubit × Label (Fin rest))) (WA WB : QMat),
            (WAᴴ * WA = 1 ∧ WA * WAᴴ = 1) ∧ (WBᴴ * WB = 1 ∧ WB * WBᴴ = 1) ∧
            ctx.T = busControlledLocal UA UB * localLiftA U * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat (Fin rest)))) ∨
           (∃ (UA UB : Label (Fin rest) → QMat)
              (V : CMatrix (Qubit × Label (Fin rest)) (Qubit × Label (Fin rest))) (WA WB : QMat),
            (WAᴴ * WA = 1 ∧ WA * WAᴴ = 1) ∧ (WBᴴ * WB = 1 ∧ WB * WBᴴ = 1) ∧
            ctx.T = busControlledLocal UA UB * localLiftB V * ((WA ⊗ₖ WB) ⊗ₖ (1 : BusMat (Fin rest)))))
          ∨
          -- New Round-13 Exit B: Two-site pre-bus-controlled L_A * C_B (or L_B * C_A) on site-pure ω
          ((∃ (ρA : QMat) (b₀ : Qubit → ℂ)
              (U : CMatrix (Qubit × Label (Fin rest)) (Qubit × Label (Fin rest)))
              (WB : Label (Fin rest) → QMat),
            ρA.PosSemidef ∧ star b₀ ⬝ᵥ b₀ = 1 ∧
            ctx.ω.matrix = ρA ⊗ₖ Matrix.vecMulVec b₀ (star b₀) ∧
            localLiftA U ∈ ctx.G ∧ (∀ k, (WB k)ᴴ * WB k = 1) ∧
            ctx.T = localLiftA U * busControlledB WB) ∨
           (∃ (a₀ : Qubit → ℂ) (ρB : QMat)
              (V : CMatrix (Qubit × Label (Fin rest)) (Qubit × Label (Fin rest)))
              (WA : Label (Fin rest) → QMat),
            star a₀ ⬝ᵥ a₀ = 1 ∧ ρB.PosSemidef ∧
            ctx.ω.matrix = Matrix.vecMulVec a₀ (star a₀) ⊗ₖ ρB ∧
            localLiftB V ∈ ctx.G ∧ (∀ k, (WA k)ᴴ * WA k = 1) ∧
            ctx.T = localLiftB V * busControlledA WA))
          ∨
          -- New Round-13 Exit C: Pure-state ω² = ω automatic two-sign OR no-coarrival False
          (ctx.ω.matrix * ctx.ω.matrix = ctx.ω.matrix ∧
            ((sectorH d.H d.f 1 ≠ 0 ∧ sectorH d.H d.f (-1) ≠ 0) ∨
             ¬ ∃ (r i j : Label (Fin rest)),
               i.1 = 0 ∧ j.1 = 1 ∧ d.f i = d.f j ∧
               compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
               compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0))
          ∨
          -- New Round-13 Exit D: Arbitrary-rank arbitrary-K W-matter proportionality violation
          (∃ W ∈ ctx.G, ∃ a b a₀ b₀ : Label (Fin rest), a ≠ b ∧ a₀ ≠ b₀ ∧
            d.H a₀ b₀ • (∑ r : Label (Fin rest), matterBlock W r b * ctx.ω.matrix * (matterBlock W r a)ᴴ) ≠
              d.H a b • (∑ r : Label (Fin rest), matterBlock W r b₀ * ctx.ω.matrix * (matterBlock W r a₀)ᴴ))
          ∨
          -- New Round-13 Exit E: Arbitrary-rank arbitrary-K Tᴴ zero-edge block orthogonality violation
          (∃ r₀ r₁ : Label (Fin rest), r₀ ≠ r₁ ∧ d.H r₀ r₁ = 0 ∧
            ((∑ i : Label (Fin rest), (matterBlock ctx.T r₁ i)ᴴ * ctx.ω.matrix * matterBlock ctx.T r₀ i ≠ 0) ∨
             (∃ i : Label (Fin rest), compressedEffect ctx.ω.matrix ctx.Tᴴ i r₀ r₁ ≠ 0)))
          ∨
          -- Inherited Module #198 Exits (Schur, Contraction+Residual, One-Site, Product-Unitary,
          -- Scalar-K, Orbit-Prop, X_anti, Tᴴ-Rigidity, D^s*W Commutant, RelClock, Two-Sign X_0, TDAlphabet)
          (∀ s : ℂ, (s = 1 ∨ s = -1) →
            ∀ z : Label (Fin rest) → ℂ, (∀ i, d.f i ≠ s → z i = 0) →
              (∑ i, star (z i) * z i = 1) →
              (reachedOrderSchurForm ctx d.Ktilde d.hKh s z).PosSemidef)
          ∨
          (∀ s : ℂ, (s = 1 ∨ s = -1) →
            ∀ z : Label (Fin rest) → ℂ, (∀ i, d.f i ≠ s → z i = 0) →
              (∑ i, star (z i) * z i = 1) →
              ∃ (C : CMatrix (PacketIdx (Fin rest) s) (PacketIdx (Fin rest) s)) (E : QMat),
                ((1 : CMatrix (PacketIdx (Fin rest) s) (PacketIdx (Fin rest) s)) - Cᴴ * C).PosSemidef ∧
                ((((11 / 1000 : ℝ) * (11 / 1000 : ℝ) : ℝ) : ℂ) • (1 : QMat) - Eᴴ * E).PosSemidef ∧
                (krausPacketG ctx d.Ktilde d.hKh s z 0 * (krausPacketG ctx d.Ktilde d.hKh s z 1)ᴴ)ᴴ =
                  krausPacketG ctx d.Ktilde d.hKh s z 0 * C * (krausPacketG ctx d.Ktilde d.hKh s z 1)ᴴ + E)
          ∨
          ((∀ l ∈ wordLetters, isSiteALetter l) ∨ (∀ l ∈ wordLetters, isSiteBLetter l))
          ∨
          (∃ (U_m : Matter) (V_b : BusMat (Fin rest)),
            (U_mᴴ * U_m = 1 ∧ U_m * U_mᴴ = 1) ∧
            (V_bᴴ * V_b = 1 ∧ V_b * V_bᴴ = 1) ∧
            ctx.T = U_m ⊗ₖ V_b)
          ∨
          ((∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ d.Ktilde * ctx.ω.matrix = ε • ctx.ω.matrix) ∧
            ((sectorH d.H d.f 1 ≠ 0 ∧ sectorH d.H d.f (-1) ≠ 0) ∨
             ¬ ∃ (r i j : Label (Fin rest)),
               i.1 = 0 ∧ j.1 = 1 ∧ d.f i = d.f j ∧
               compressedEffect ctx.ω.matrix ctx.T r i i ≠ 0 ∧
               compressedEffect ctx.ω.matrix ctx.T r j j ≠ 0))
          ∨
          (∃ W ∈ ctx.G, ∃ r a b a₀ b₀ : Label (Fin rest), a ≠ b ∧ a₀ ≠ b₀ ∧
            d.H a₀ b₀ * compressedEffect ctx.ω.matrix W r a b ≠
              d.H a b * compressedEffect ctx.ω.matrix W r a₀ b₀)
          ∨
          (∃ W ∈ ctx.G, ∃ s : ℕ,
            let D := sharedTemporalOp (B := Fin rest) ctx.LA ctx.LB
            let X := crossOrderAntiPartner d.H
            partialTraceRight ((W * D ^ s) * (ctx.ω.matrix ⊗ₖ X) * (W * D ^ s)ᴴ) ≠ 0 ∨
            (∃ r : Label (Fin rest), (compressedEffect ctx.ω.matrix (W * D ^ s) r * X).trace ≠ 0) ∨
            partialTraceRight ((W * Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ X) * (W * Dᴴ ^ s)ᴴ) ≠ 0 ∨
            (∃ r : Label (Fin rest), (compressedEffect ctx.ω.matrix (W * Dᴴ ^ s) r * X).trace ≠ 0))
          ∨
          (∃ W ∈ ctx.G, ∃ X : BusMat (Fin rest), InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
            ∃ s : ℕ,
              ¬ Commute (signedClockPowPosII ctx s) (orderResolvedReadoutII ctx W X 0) ∨
              ¬ Commute (signedClockPowNegII ctx s) (orderResolvedReadoutII ctx W X 0))
          ∨
          (∃ c : ℂ, (relativeClockA ctx ⊗ₖ relativeClockB ctx) * ctx.ω.matrix = c • ctx.ω.matrix)
          ∨
          (∃ W ∈ ctx.G,
            ((embedSectorPhase d.H d.f (-1) * embedSectorPhase d.H d.f (-1)).trace) •
                orbitMatterReadout ctx W (embedSectorPhase d.H d.f 1) ≠
              ((embedSectorPhase d.H d.f 1 * embedSectorPhase d.H d.f 1).trace) •
                orbitMatterReadout ctx W (embedSectorPhase d.H d.f (-1)))
          ∨
          (∃ k₀ : Label (Fin rest),
            (∀ x ∈ orthCompl (coordSubspace ({k₀} : Finset (Label (Fin rest)))),
             ∀ w ∈ coordSubspace ({k₀} : Finset (Label (Fin rest))),
               Matrix.vecMulVec x (star w) ∈ primalFullOrbit ctx (TDAlphabet ctx)) ∧
            ¬ (Classification.partialTranspose
                (terminalMatter ctx (Matrix.single k₀ k₀ (1 : ℂ)))).PosSemidef)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine r2_ii_clocked_orbit_and_nonproduct_schur_close kappa m hB hG hBg hStrictExtracted ?_
  intro rest hrest e ctx wordLetters temporalLetters d hOrder hω hWord hTemp hT hTempCirc hReidx
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  rcases hExit rest hrest e ctx wordLetters temporalLetters d
      hOrder hω hWord hTemp hT hTempCirc hReidx with
    hPost | hPre | hPure | hMatProp | hAdjZ | hSchur | hCR | hOS | hProd | hScal | hPopProp |
    hAnti | hOrdNC | hRelScal | hTwoW | hTD
  · exact Or.inl fun s hs z hz _ =>
      reachedOrderSchurForm_posSemidef_of_busControlledPost_oneSite ctx d.f d.hf d.Ktilde d.hKh
        d.hKsq d.hComm d.hCompare hPost s hs z hz
  · refine Or.inl fun s hs z hz _ => ?_
    apply reachedOrderSchurForm_posSemidef_of_terminalPT_posSemidef ctx d.f d.hf d.Ktilde d.hKh
      d.hKsq d.hComm d.hCompare s hs z hz
    apply isPSDProductSum_ppt
    rcases hPre with ⟨ρA, b₀, U, WB, hρA, hb₀, hωEq, hLA, hWB, hTeq⟩ |
        ⟨a₀, ρB, V, WA, ha₀, hρB, hωEq, hLB, hWA, hTeq⟩
    · exact terminalMatter_isPSDProductSum_of_localLiftA_mul_busControlledB_siteBPure ctx d.H d.hH
        d.hd d.hn d.hk ρA hρA b₀ hb₀ hωEq U hLA WB hWB hTeq z
    · exact terminalMatter_isPSDProductSum_of_localLiftB_mul_busControlledA_siteAPure ctx d.H d.hH
        d.hd d.hn d.hk a₀ ha₀ ρB hρB hωEq V hLB WA hWA hTeq z
  · obtain ⟨hP, hArm⟩ := hPure
    rcases hArm with ⟨hPos, hNeg⟩ | hNoCoarr
    · exact (ctx_false_of_pure_omega_two_sign_active_H ctx hP d.H d.hH d.hd d.hn d.hk d.f d.hf
        d.Ktilde d.hKh d.hKsq d.hComm d.hCompare hPos hNeg).elim
    · exact (ctx_false_of_pure_omega_no_sameSign_coarrival ctx hP d.H d.hH d.hd d.hn d.hk d.f d.hf
        d.hOppBus d.Ktilde d.hKh d.hKsq d.hComm d.hCompare hNoCoarr).elim
  · exact (ctx_false_of_orbit_matter_not_proportional_to_H ctx d.H d.hk hMatProp).elim
  · exact (ctx_false_of_adjoint_zero_edge_violation ctx d.H d.hk hAdjZ).elim
  · exact Or.inl hSchur
  · exact Or.inr (Or.inl hCR)
  · exact Or.inr (Or.inr (Or.inl hOS))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hProd)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hScal))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hPopProp)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAnti))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOrdNC))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hRelScal)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hTwoW))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hTD))))))))))

end UpgradedTwoSiteMasterReturn

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IITwoSiteNonProductClose
