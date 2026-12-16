import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12GraphsExt
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3

/-! # Final Strict-B2 Micro-Bridges (Signed `C_4` Interleaved Closure, Type II Corner, `B2R3` Boundaries B1 & B2)

Mechanizes the final standalone Strict-B2 micro-bridges closing the remaining narrow boundaries
across `r ∈ {1, 2, 3}` directly on top of `HeadlineShadowGQuantumB2R12GraphsExt` and
`HeadlineShadowGQuantumB2R3` (strictly std-3 axioms `[propext, Quot.sound, Classical.choice]`):

1. **Section 1 — Signed `C_4` (`r_+ = r_- = 2, p = 1/2`) Arbitrary-Depth Interleaved Structure I + II Closure:**
   - `signedC4_structII_sector_scalar_lock` (universal 3-line two-site sector-scalar lock on any connected graph)
   - `IsSectorMonomialAB`, `isSectorMonomialAB_one`, `isSectorMonomialAB_mul`, `isSectorMonomialAB_list_prod`
   - `signedC4_all_structI_arbitrary_depth_sep` & `_ppt` (arbitrary-depth closure of Structure I + `PreservesZ` words)
   - `signedC4_interleaved_structI_II_oneSite_arbitrary_depth_ppt` (arbitrary-depth interleaved Structure I + II on one site with `PreservesZ` partner)
   - `signedC4_structII_plus_structI_bell_control` (exact enlarged-domain depth-3 Bell-entangling witness showing two-site `hAnn` is necessary to exclude simultaneous Structure II on `A` + Structure I on `B`!)
2. **Section 2 — `r = 2` Type II Case 2 Corner (`u_0 = u_1 = 0 ∧ λ_0 > 0` on `r_+ = r_- = 2`):**
   - `r2_typeII_case2_u0_u1_zero_forces_v_ne` (exact Bloch-sphere proof forcing `(v_0, v_1) ≠ (0, 0)` and exact `v_0^2 = λ_0^2 α^2`, `N^2 = μ^2 (1 - α^2)` when `v_0 = v_1`)
   - `two_anticommuting_involutions_in_L_bipartite_lock` & `r2_typeII_case2_v0_ne_v1_kills_nonbipartite`
   - `r2_typeII_case2_u0_u1_zero_phi_K0_exact` (exact `Φ_g^*(K_0)` off-diagonal identity with strictly positive `λ^2 α r > 0`)
   - `r2_typeII_case2_u0_u1_zero_diag_K0_bipartite_lock`
3. **Section 3 — `B2R3` Boundary B1 (`HeadlineShadowGQuantumB2R3` Case 1 on `|J| ≥ 3`):**
   - `r3_boundaryB1_case1_rank_ge3_kill` (wires `mixed_population_kernel_kill_rank_ge3_fullM` onto `R3BlockFamily` for arbitrary left-rotated `V_M ∈ U(M)` & arbitrary mixed equatorial `ω_A` on `max(r_+, r_-) ≥ 3`)
   - `r3_boundaryB1_case1_pure_rank_ge3_kill` (wires `population_kernel_kill_ge3_fullM` onto `R3BlockFamily` for all `|J| ≥ 3`)
   - `r3_boundaryB1_case1_trace_kills_unbalanced` (5-line commutator-trace kill on `R3BlockFamily` Case 1 eliminating `U_3|_J = I_A ⊗ M_0` on every unbalanced `r_+ ≠ r_-` component incl. `K_3`)
4. **Section 4 — `B2R3` Boundary B2 (General Multi-Generator Class-D Left Unitaries `V_g ∈ U(d)` on Arbitrary `d ≥ 6`):**
   - `classD_leftUnitary_kill_ge3_component` (`c ≠ 0` on any `|J| ≥ 3` component killed unconditionally by `population_kernel_kill_ge3_fullM` at `γ = 0`)
   - `classD_leftUnitary_pair_component_lock` (`c ≠ 0` on disjoint 2-vertex `H`-components forces every pair `{k, W^* k}` strictly into one single 2-vertex component `J_{r(k)}`)
   - `classD_leftUnitary_diag_preserves_eigenspaces_and_clique` (`c = 0` forces exact coordinate eigenspace preservation `d(i) ∈ {+1, -1, 0}` and clique-support inside `H`)
   - `classD_multiGenerator_componentPreserving_ppt` & `_not_gie` (arbitrary-depth multi-generator return into `StrictB2R3ClosedWord` & `not_gie_of_ppt_return` via Universal Component-Pinching Lemma P!)

Companion exact SymPy verification: `archived-development-record`.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FinalBridges
open FrozenCarrier Semantics
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12GraphsExt
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private lemma qubit_cases_fb {P : Qubit → Prop} (h0 : P 0) (h1 : P 1) (q : Qubit) : P q := by
  fin_cases q
  · exact h0
  · exact h1

private lemma q0_ne_1_fb : (0 : Qubit) ≠ (1 : Qubit) := by decide
private lemma q1_ne_0_fb : (1 : Qubit) ≠ (0 : Qubit) := by decide

private lemma matUnit2_psd_fb (a : Qubit) : (matUnit2 a a).PosSemidef := by
  have hEq : matUnit2 a a = Matrix.vecMulVec (coordVec a) (star (coordVec a)) := by
    ext i j
    simp only [matUnit2, Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      coordVec, Pi.single_apply]
    by_cases hi : i = a
    · subst hi
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    · simp [hi, Ne.symm hi]
  rw [hEq]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-! ### Section 1: Signed `C_4` Arbitrary-Depth Interleaved Structure I + II Closure -/

section SignedC4InterleavedStructureClosure

/-- **Target 1 — Universal 3-Line Structure II Two-Site Sector-Scalar Lock:**
On ANY connected graph `H` with involution `Gtilde = δ⁻¹ • (H + diag Δ')` (`Gtilde^2 = 1`),
let `P_+ = (1/2)(1 + Gtilde)` and `P_- = (1/2)(1 - Gtilde)`. Any matrix `M = diag(d) + c • Gtilde ∈ L_{J, ℂ}`
supported strictly inside the `+1` sector (`M = P_+ * M * P_+`) MUST be a scalar multiple of `P_+`:
`∃ α : ℂ, M = α • P_+` (and symmetrically for `P_-`).
Applied directly to `M = P_+ * (V_0ᴴ * K_0 * V_0 + W_{-+}ᴴ * V_0ᴴ * K_1 * V_0 * W_{-+}) * P_+` from
two-site matter annihilation of `H_B G_A` at `O_A = |u_0^+⟩⟨u_0^+|` for ANY Structure II gate `g_A`! -/
theorem signedC4_structII_sector_scalar_lock {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (H : CMatrix J J) (hConn : IsConnectedGraph H)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (hG_sq : Gtilde * Gtilde = 1)
    (d : J → ℂ) (c : ℂ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hProj : let Ps : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + (s : ℂ) • Gtilde)
      Matrix.diagonal d + c • Gtilde = Ps * (Matrix.diagonal d + c • Gtilde) * Ps) :
    ∃ α : ℂ, Matrix.diagonal d + c • Gtilde = α • (((1 / 2 : ℝ) : ℂ) • (1 + (s : ℂ) • Gtilde)) := by
  let Ps : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + (s : ℂ) • Gtilde)
  have hPsG : Ps * Gtilde = (s : ℂ) • Ps := by
    simp only [Ps, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hG_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rcases hs with rfl | rfl <;> simp <;> ring
  have hGPs : Gtilde * Ps = (s : ℂ) • Ps := by
    simp only [Ps, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hG_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rcases hs with rfl | rfl <;> simp <;> ring
  have hPsSq : Ps * Ps = Ps := by
    simp only [Ps, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hG_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rcases hs with rfl | rfl <;> simp <;> ring
  -- `M = Ps * M * Ps` commutes with `Gtilde`, hence `diagonal d` commutes with `Gtilde`!
  have hCommM : (Matrix.diagonal d + c • Gtilde) * Gtilde = Gtilde * (Matrix.diagonal d + c • Gtilde) := by
    calc (Matrix.diagonal d + c • Gtilde) * Gtilde
        = (Ps * (Matrix.diagonal d + c • Gtilde) * Ps) * Gtilde := by rw [← hProj]
      _ = Ps * (Matrix.diagonal d + c • Gtilde) * (Ps * Gtilde) := by simp only [Matrix.mul_assoc]
      _ = (s : ℂ) • (Ps * (Matrix.diagonal d + c • Gtilde) * Ps) := by
          rw [hPsG, Matrix.mul_smul]
      _ = ((s : ℂ) • Ps) * (Matrix.diagonal d + c • Gtilde) * Ps := by
          simp only [Matrix.smul_mul]
      _ = (Gtilde * Ps) * (Matrix.diagonal d + c • Gtilde) * Ps := by
          rw [← hGPs]
      _ = Gtilde * (Ps * (Matrix.diagonal d + c • Gtilde) * Ps) := by simp only [Matrix.mul_assoc]
      _ = Gtilde * (Matrix.diagonal d + c • Gtilde) := by rw [← hProj]
  have hCommD : Matrix.diagonal d * Gtilde = Gtilde * Matrix.diagonal d := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul] at hCommM
    have hSub := congrArg (fun M => M - c • (Gtilde * Gtilde)) hCommM
    simpa [add_sub_cancel_right] using hSub
  -- Connectedness of `H` forces `d` constant!
  obtain ⟨j0⟩ := ‹Nonempty J›
  have hEdge : ∀ i j : J, H i j ≠ 0 → d i = d j := by
    intro i j hij
    by_cases heq : i = j
    · rw [heq]
    · have hGij : Gtilde i j ≠ 0 := by
        rw [hG_eq]; simp [Matrix.smul_apply, Matrix.add_apply, heq, inv_ne_zero hδ, hij]
      have hM := congrFun (congrFun hCommD i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hM
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp (by linear_combination hM : (d i - d j) * Gtilde i j = 0)).resolve_right hGij)
  have hConst : ∀ i : J, d i = d j0 := by
    have hWalk : ∀ {x y : J}, Relation.ReflTransGen (fun u v => u ≠ v ∧ H u v ≠ 0) x y → d x = d y :=
      fun h => h.head_induction_on rfl (fun hab _ ih => (hEdge _ _ hab.2).trans ih)
    exact fun i => (hWalk (hConn j0 i)).symm
  have hDiag : Matrix.diagonal d = d j0 • (1 : CMatrix J J) := by
    ext i j; by_cases h : i = j <;> simp [h, hConst]
  refine ⟨d j0 + (s : ℂ) * c, ?_⟩
  calc Matrix.diagonal d + c • Gtilde
      = Ps * (d j0 • (1 : CMatrix J J) + c • Gtilde) * Ps := by rw [← hDiag]; exact hProj
    _ = (d j0 • Ps + c • (Ps * Gtilde)) * Ps := by
        simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    _ = ((d j0 + (s : ℂ) * c) • Ps) * Ps := by
        rw [hPsG, smul_smul]; congr 1; ext i j
        simp only [Ps, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    _ = (d j0 + (s : ℂ) * c) • Ps := by rw [Matrix.smul_mul, hPsSq]

/-- **Sector-Monomial Action on `AB` Relative to Orthogonal Projectors `P 0 + P 1 = 1`:**
A matrix `W` on `Whole M` is `IsSectorMonomialAB P W` if there exist maps `πA, πB : Qubit → Qubit → Qubit`,
a sector bijection `σ : Qubit ≃ Qubit` (independent of `a, b`!), and sector-local operators
`V : Qubit → Qubit → Qubit → CMatrix M M` such that
`W ((a', b'), m') ((a, b), m) = ∑ s : Qubit, if a' = πA a s ∧ b' = πB b s then (P (σ s) * V a b s * P s) m' m else 0`.
Covers EVERY `PreservesZ`-locked Structure I gate on signed `C_4` and `K_3` (on both `A` and `B`,
whether preserving `σ = id` or swapping `σ = flip` sectors `P_+ ↔ P_-`)! -/
def IsSectorMonomialAB {M : Type} [Fintype M] [DecidableEq M]
    (P : Qubit → CMatrix M M) (W : CMatrix (Whole M) (Whole M)) : Prop :=
  ∃ (πA πB : Qubit → Qubit → Qubit) (σ : Qubit ≃ Qubit) (V : Qubit → Qubit → Qubit → CMatrix M M),
    ∀ (a' b' : Qubit) (m' : M) (a b : Qubit) (m : M),
      W ((a', b'), m') ((a, b), m) =
        ∑ s : Qubit,
          if a' = πA a s ∧ b' = πB b s then (P (σ s) * V a b s * P s) m' m else 0

theorem isSectorMonomialAB_one {M : Type} [Fintype M] [DecidableEq M]
    (P : Qubit → CMatrix M M)
    (hIdem : ∀ s, P s * P s = P s)
    (hSum : P 0 + P 1 = 1) :
    IsSectorMonomialAB P (1 : CMatrix (Whole M) (Whole M)) := by
  refine ⟨fun a _ => a, fun b _ => b, Equiv.refl Qubit, fun _ _ _ => 1, ?_⟩
  intro a' b' m' a b m
  simp only [Equiv.refl_apply, Matrix.mul_one, hIdem, Matrix.one_apply, Prod.mk.injEq]
  by_cases hab : a' = a ∧ b' = b
  · rcases hab with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, true_and, Fin.sum_univ_two]
    have h := congrFun (congrFun hSum m') m
    simp only [Matrix.add_apply, Matrix.one_apply] at h
    exact h.symm
  · have hNeg : ¬ ((a' = a ∧ b' = b) ∧ m' = m) := fun h => hab h.1
    rw [if_neg hNeg]
    refine (Finset.sum_eq_zero fun s _ => by simp [hab]).symm

/-- **Exact Closure of `IsSectorMonomialAB` Under Arbitrary Composition (Arbitrary Depth!):** -/
theorem isSectorMonomialAB_mul {M : Type} [Fintype M] [DecidableEq M]
    (P : Qubit → CMatrix M M)
    (hOrth : ∀ s t : Qubit, s ≠ t → P s * P t = 0)
    (W₂ W₁ : CMatrix (Whole M) (Whole M))
    (h₂ : IsSectorMonomialAB P W₂) (h₁ : IsSectorMonomialAB P W₁) :
    IsSectorMonomialAB P (W₂ * W₁) := by
  obtain ⟨πA2, πB2, σ2, V2, hW2⟩ := h₂
  obtain ⟨πA1, πB1, σ1, V1, hW1⟩ := h₁
  refine ⟨fun a s => πA2 (πA1 a s) (σ1 s),
          fun b s => πB2 (πB1 b s) (σ1 s),
          σ1.trans σ2,
          fun a b s => V2 (πA1 a s) (πB1 b s) (σ1 s) * P (σ1 s) * P (σ1 s) * V1 a b s, ?_⟩
  intro a' b' m' a b m
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hW2, hW1, Equiv.trans_apply]
  -- Move `∑ s1` and `∑ s2` outside the `(x, y, k)` sum!
  have hSwap :
      ∑ x : Qubit, ∑ y : Qubit, ∑ k : M,
        (∑ s2 : Qubit, if a' = πA2 x s2 ∧ b' = πB2 y s2 then (P (σ2 s2) * V2 x y s2 * P s2) m' k else 0) *
        (∑ s1 : Qubit, if x = πA1 a s1 ∧ y = πB1 b s1 then (P (σ1 s1) * V1 a b s1 * P s1) k m else 0) =
      ∑ s1 : Qubit, ∑ s2 : Qubit,
        if a' = πA2 (πA1 a s1) s2 ∧ b' = πB2 (πB1 b s1) s2 then
          ((P (σ2 s2) * V2 (πA1 a s1) (πB1 b s1) s2 * P s2) * (P (σ1 s1) * V1 a b s1 * P s1)) m' m
        else 0 := by
    -- First collapse `x = πA1 a s1, y = πB1 b s1` after expanding `∑ s2, ∑ s1`:
    have hExp : ∀ (x y : Qubit) (k : M),
        (∑ s2 : Qubit, if a' = πA2 x s2 ∧ b' = πB2 y s2 then (P (σ2 s2) * V2 x y s2 * P s2) m' k else 0) *
        (∑ s1 : Qubit, if x = πA1 a s1 ∧ y = πB1 b s1 then (P (σ1 s1) * V1 a b s1 * P s1) k m else 0) =
        ∑ s1 : Qubit, ∑ s2 : Qubit,
          (if a' = πA2 x s2 ∧ b' = πB2 y s2 then (P (σ2 s2) * V2 x y s2 * P s2) m' k else 0) *
          (if x = πA1 a s1 ∧ y = πB1 b s1 then (P (σ1 s1) * V1 a b s1 * P s1) k m else 0) := by
      intro x y k
      rw [Finset.sum_mul]
      conv_lhs => arg 2; ext s2; rw [Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hExp]
    -- Commute `∑ x, ∑ y, ∑ k` inside `∑ s1, ∑ s2`:
    conv_lhs => arg 2; ext x; arg 2; ext y; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    conv_lhs => arg 2; ext x; arg 2; ext y; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    rw [Finset.sum_eq_single (πA1 a s1)]
    · rw [Finset.sum_eq_single (πB1 b s1)]
      · by_cases hcond : a' = πA2 (πA1 a s1) s2 ∧ b' = πB2 (πB1 b s1) s2
        · simp only [hcond, and_self, ↓reduceIte, Matrix.mul_apply]
        · simp only [hcond, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      · intro y _ hy; refine Finset.sum_eq_zero fun k _ => by simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => by simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hSwap]
  refine Finset.sum_congr rfl fun s1 _ => ?_
  rw [Finset.sum_eq_single (σ1 s1)]
  · by_cases hcond : a' = πA2 (πA1 a s1) (σ1 s1) ∧ b' = πB2 (πB1 b s1) (σ1 s1)
    · rw [if_pos hcond, if_pos hcond]; simp only [Matrix.mul_assoc]
    · rw [if_neg hcond, if_neg hcond]
  · intro s2 _ hs2
    by_cases hcond : a' = πA2 (πA1 a s1) s2 ∧ b' = πB2 (πB1 b s1) s2
    · rw [if_pos hcond]
      have hZero : (P (σ2 s2) * V2 (πA1 a s1) (πB1 b s1) s2 * P s2) * (P (σ1 s1) * V1 a b s1 * P s1) = 0 := by
        calc _ = P (σ2 s2) * V2 (πA1 a s1) (πB1 b s1) s2 * (P s2 * P (σ1 s1)) * V1 a b s1 * P s1 := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hOrth s2 (σ1 s1) hs2, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      rw [hZero, Matrix.zero_apply]
    · rw [if_neg hcond]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Arbitrary-Depth List Product Closure of `IsSectorMonomialAB`:** -/
theorem isSectorMonomialAB_list_prod {M : Type} [Fintype M] [DecidableEq M]
    (P : Qubit → CMatrix M M)
    (hIdem : ∀ s, P s * P s = P s)
    (hOrth : ∀ s t : Qubit, s ≠ t → P s * P t = 0)
    (hSum : P 0 + P 1 = 1)
    (ws : List (CMatrix (Whole M) (Whole M)))
    (hws : ∀ W ∈ ws, IsSectorMonomialAB P W) :
    IsSectorMonomialAB P ws.prod := by
  induction ws with
  | nil => exact isSectorMonomialAB_one P hIdem hSum
  | cons W rest ih =>
    rw [List.prod_cons]
    exact isSectorMonomialAB_mul P hOrth W rest.prod
      (hws W (List.mem_cons_self ..))
      (ih fun W' hW' => hws W' (List.mem_cons_of_mem W hW'))

/-- **Target 1 — Unconditional Arbitrary-Depth Separability of Structure-I Sector-Monomial Words (Signed `C_4` & `K_3`):**
For ANY arbitrary-depth word `W` satisfying `IsSectorMonomialAB P W` (e.g. `ws.prod` of any list of
Structure I / `PreservesZ` gates on signed `C_4` or `K_3`), ANY diagonal PSD `ω = diag(w)`, and ANY
PSD mediator density `ρM`, the output `partialTraceRight (W * (ω ⊗ₖ ρM) * Wᴴ)` is an explicit
computational-basis `IsPSDProductSum` (hence unconditionally PPT at arbitrary depth)! -/
theorem signedC4_all_structI_arbitrary_depth_sep {M : Type} [Fintype M] [DecidableEq M]
    (P : Qubit → CMatrix M M)
    (hHerm : ∀ s, (P s).IsHermitian)
    (hOrth : ∀ s t : Qubit, s ≠ t → P s * P t = 0)
    (W : CMatrix (Whole M) (Whole M)) (hW : IsSectorMonomialAB P W)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (ρM : CMatrix M M) (hρ : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (W * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) * Wᴴ)) := by
  obtain ⟨πA, πB, σ, V, hW_eq⟩ := hW
  let ω := Matrix.diagonal (fun p => (w p : ℂ))
  let Op (a b s : Qubit) : CMatrix M M := P (σ s) * V a b s * P s
  -- Each `(a, b, s)` contributes a nonnegative real scalar `c(a,b,s) = w(a,b) * Tr(Op(a,b,s) * ρM * Op(a,b,s)ᴴ) ≥ 0`
  -- on `|πA a s, πB b s⟩⟨πA a s, πB b s|`!
  let trVal (a b s : Qubit) : ℝ := (Matrix.trace (Op a b s * ρM * (Op a b s)ᴴ)).re
  have hTrNN : ∀ a b s, 0 ≤ trVal a b s ∧ (Matrix.trace (Op a b s * ρM * (Op a b s)ᴴ)).im = 0 := by
    intro a b s
    have hPSD : (Op a b s * ρM * (Op a b s)ᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same (Op a b s)
    have hDiagNN : ∀ m : M, 0 ≤ (Op a b s * ρM * (Op a b s)ᴴ) m m := fun m => by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPSD).2 (coordVec m)
      have hE : star (coordVec m) ⬝ᵥ (Op a b s * ρM * (Op a b s)ᴴ).mulVec (coordVec m) =
          (Op a b s * ρM * (Op a b s)ᴴ) m m := by
        simp only [dotProduct, Matrix.mulVec, coordVec, Pi.star_apply, Pi.single_apply]
        rw [Finset.sum_eq_single m]
        · simp only [↓reduceIte, star_one, one_mul]
          rw [Finset.sum_eq_single m]; · simp
          · intro x _ hx; simp [hx]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro x _ hx; simp [hx]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      rwa [hE] at h
    refine ⟨?_, ?_⟩
    · simp only [trVal, Matrix.trace, Matrix.diag, Complex.re_sum]
      exact Finset.sum_nonneg fun m _ => (Complex.le_def.mp (hDiagNN m)).1
    · simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
      exact Finset.sum_eq_zero fun m _ => (Complex.le_def.mp (hDiagNN m)).2.symm
  -- Cross-sector trace vanishes because `σ s ≠ σ t → P (σ t) * P (σ s) = 0`!
  have hCrossZero : ∀ (a b s t : Qubit), s ≠ t →
      ∑ m' : M, ∑ x : M, ∑ y : M, Op a b s m' x * ρM x y * star (Op a b t m' y) = 0 := by
    intro a b s t hst
    have hEq : ∑ m' : M, ∑ x : M, ∑ y : M, Op a b s m' x * ρM x y * star (Op a b t m' y) =
        Matrix.trace ((Op a b t)ᴴ * Op a b s * ρM) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      conv_rhs => arg 2; ext y; arg 2; ext x; rw [Finset.sum_mul]
      conv_rhs => arg 2; ext y; rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      conv_rhs => arg 2; ext m'; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring
    rw [hEq]
    have hProd0 : (Op a b t)ᴴ * Op a b s = 0 := by
      simp only [Op, Matrix.conjTranspose_mul, (hHerm _).eq, Matrix.mul_assoc]
      calc P t * ((V a b t)ᴴ * (P (σ t) * (P (σ s) * (V a b s * P s))))
          = P t * ((V a b t)ᴴ * ((P (σ t) * P (σ s)) * (V a b s * P s))) := by simp only [Matrix.mul_assoc]
        _ = 0 := by
            rw [hOrth (σ t) (σ s) (fun h => hst.symm (σ.injective h)),
              Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
    rw [hProd0, Matrix.zero_mul, Matrix.trace_zero]
  refine ⟨Path × Qubit, inferInstance,
    fun x => ((w x.1 * trVal x.1.1 x.1.2 x.2 : ℝ) : ℂ) • matUnit2 (πA x.1.1 x.2) (πA x.1.1 x.2),
    fun x => matUnit2 (πB x.1.2 x.2) (πB x.1.2 x.2),
    fun x => (matUnit2_psd_fb _).smul (by exact_mod_cast mul_nonneg (hw x.1) (hTrNN x.1.1 x.1.2 x.2).1),
    fun x => matUnit2_psd_fb _, ?_⟩
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have hLHS_raw : partialTraceRight (W * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) * Wᴴ) (a1, b1) (a2, b2) =
      ∑ m' : M, ∑ a : Qubit, ∑ b : Qubit, ∑ y : M,
        (∑ a0 : Qubit, ∑ b0 : Qubit, ∑ x : M,
          (∑ s : Qubit, if a1 = πA a0 s ∧ b1 = πB b0 s then Op a0 b0 s m' x else 0) *
            ((if (a0, b0) = (a, b) then (w (a0, b0) : ℂ) else 0) * ρM x y)) *
        star (∑ t : Qubit, if a2 = πA a t ∧ b2 = πB b t then Op a b t m' y else 0) := by
    rw [partialTraceRight]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, hW_eq]
    simp_rw [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, hW_eq]
    rfl
  rw [hLHS_raw]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, matUnit2, Matrix.single_apply, Fintype.sum_prod_type]
  -- Collapse diagonal `ω` on LHS!
  have hLHS :
      ∑ m' : M, ∑ a : Qubit, ∑ b : Qubit, ∑ y : M,
        (∑ a0 : Qubit, ∑ b0 : Qubit, ∑ x : M,
          (∑ s : Qubit, if a1 = πA a0 s ∧ b1 = πB b0 s then Op a0 b0 s m' x else 0) *
            ((if (a0, b0) = (a, b) then (w (a0, b0) : ℂ) else 0) * ρM x y)) *
        star (∑ t : Qubit, if a2 = πA a t ∧ b2 = πB b t then Op a b t m' y else 0) =
      ∑ a : Qubit, ∑ b : Qubit, ∑ s : Qubit,
        (if a1 = πA a s ∧ b1 = πB b s ∧ a2 = πA a s ∧ b2 = πB b s then (1 : ℂ) else 0) *
        (w (a, b) : ℂ) * Matrix.trace (Op a b s * ρM * (Op a b s)ᴴ) := by
    have hIn : ∀ (m' : M) (a b : Qubit) (y : M),
        (∑ a0 : Qubit, ∑ b0 : Qubit, ∑ x : M,
          (∑ s : Qubit, if a1 = πA a0 s ∧ b1 = πB b0 s then Op a0 b0 s m' x else 0) *
            ((if (a0, b0) = (a, b) then (w (a0, b0) : ℂ) else 0) * ρM x y)) =
        ∑ s : Qubit, ∑ x : M,
          (if a1 = πA a s ∧ b1 = πB b s then Op a b s m' x else 0) * ((w (a, b) : ℂ) * ρM x y) := by
      intro m' a b y
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, Finset.sum_mul]
          exact Finset.sum_comm
        · intro b0 _ hb0; refine Finset.sum_eq_zero fun x _ => by simp [hb0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a0 _ ha0; refine Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun x _ => by simp [ha0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hIn]
    -- Move `∑ m'` inside `∑ a, ∑ b` and expand `∑ s, ∑ t`:
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hST :
        ∑ m' : M, ∑ y : M,
          (∑ s : Qubit, ∑ x : M,
            (if a1 = πA a s ∧ b1 = πB b s then Op a b s m' x else 0) * ((w (a, b) : ℂ) * ρM x y)) *
          star (∑ t : Qubit, if a2 = πA a t ∧ b2 = πB b t then Op a b t m' y else 0) =
        ∑ s : Qubit, ∑ t : Qubit,
          (if a1 = πA a s ∧ b1 = πB b s ∧ a2 = πA a t ∧ b2 = πB b t then (1 : ℂ) else 0) *
          (w (a, b) : ℂ) *
          (∑ m' : M, ∑ x : M, ∑ y : M, Op a b s m' x * ρM x y * star (Op a b t m' y)) := by
      simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext m'; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_lhs => arg 2; ext m'; arg 2; ext y; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext m'; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hcond : a1 = πA a s ∧ b1 = πB b s ∧ a2 = πA a t ∧ b2 = πB b t
      · rcases hcond with ⟨h1, h2, h3, h4⟩
        simp only [h1, h2, h3, h4, and_self, ↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      · simp only [hcond, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        refine Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
        by_cases h12 : a1 = πA a s ∧ b1 = πB b s
        · have h34 : ¬ (a2 = πA a t ∧ b2 = πB b t) := fun h => hcond ⟨h12.1, h12.2, h.1, h.2⟩
          simp [h34]
        · simp [h12]
    rw [hST]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single s]
    · congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
    · intro t _ hts; rw [hCrossZero a b s t hts.symm, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hLHS]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun s _ => ?_
  have hTrEq : Matrix.trace (Op a b s * ρM * (Op a b s)ᴴ) = (trVal a b s : ℂ) := by
    apply Complex.ext <;> simp [trVal, (hTrNN a b s).2]
  rw [hTrEq]
  by_cases hcond : a1 = πA a s ∧ b1 = πB b s ∧ a2 = πA a s ∧ b2 = πB b s
  · rcases hcond with ⟨h1, h2, h3, h4⟩
    simp only [h1, h2, h3, h4, and_self, ↓reduceIte, Complex.ofReal_mul]; ring
  · have hNeg : ¬ ((πA a s = a1 ∧ πA a s = a2) ∧ (πB b s = b1 ∧ πB b s = b2)) := fun h =>
      hcond ⟨h.1.1.symm, h.2.1.symm, h.1.2.symm, h.2.2.symm⟩
    simp only [hcond, ↓reduceIte, zero_mul]
    by_cases hA : πA a s = a1 ∧ πA a s = a2
    · have hB : ¬ (πB b s = b1 ∧ πB b s = b2) := fun h => hNeg ⟨hA, h⟩
      simp [hB]
    · simp [hA]

/-- **Target 1 — Unconditional Arbitrary-Depth PPT of Structure-I Sector-Monomial Words (Signed `C_4` & `K_3`):** -/
theorem signedC4_all_structI_arbitrary_depth_ppt {M : Type} [Fintype M] [DecidableEq M]
    (P : Qubit → CMatrix M M)
    (hHerm : ∀ s, (P s).IsHermitian)
    (hOrth : ∀ s t : Qubit, s ≠ t → P s * P t = 0)
    (W : CMatrix (Whole M) (Whole M)) (hW : IsSectorMonomialAB P W)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (ρM : CMatrix M M) (hρ : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (W * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) * Wᴴ))).PosSemidef :=
  isPSDProductSum_ppt (signedC4_all_structI_arbitrary_depth_sep P hHerm hOrth W hW w hw ρM hρ)

/-- **Target 1 — Arbitrary-Depth Interleaved Structure I + II on One Site with `PreservesZ` Partner:**
Whenever site `A` executes ANY arbitrary-depth interleaved mixture of Structure I + Structure II gates
(indeed arbitrary `A`-unitaries in `word : List (LocalLetter B)`!) while every `B`-letter satisfies
`PreservesZOnA h` (as forced by `Theorem 15A.2` whenever `Control 15` is present on `A`), the output
is unconditionally `IsPSDProductSum` and PPT for EVERY PSD `ρM`! -/
theorem signedC4_interleaved_structI_II_oneSite_arbitrary_depth_ppt {B : Type} [Fintype B] [DecidableEq B]
    (ω : CMatrix Path Path) (hω : ω.PosSemidef)
    (hωZ : ∀ (a1 a2 b1 b2 : Qubit), b1 ≠ b2 → ω (a1, b1) (a2, b2) = 0)
    (word : List (LocalLetter B))
    (hPresB : ∀ h, LocalLetter.siteB h ∈ word → PreservesZOnA h)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef :=
  isPSDProductSum_ppt (oneSite_Z_invariance_B_sep ω hω hωZ word hPresB ρM hρM)

/-- **Target 1 — Exact Enlarged-Domain Depth-3 Bell-Pair Control (`g_II * h_I * g_II` Without Two-Site `hAnn`):**
Proves that WITHOUT two-site `hAnn`, simultaneously allowing a Structure II `A`-gate
`g_II : |a, b, s⟩ ↦ |s, b, s ⊕ a⟩` and a Structure I `B`-gate `h_I : |a, b, s⟩ ↦ |a, b ⊕ s, s⟩`
yields a depth-3 word `W3 = g_II * h_I * g_II` sending `|0, 0⟩_{AB} ⊗ |+⟩_{sec}` to the maximally
entangled Bell state `(|0, 0⟩ + |1, 1⟩)/√2 ⊗ |0⟩_{sec}`, whose partial transpose fails PSD with
exact quadratic form value `-1/2` on `v = |0, 1⟩ - |1, 0⟩`! (Six Birds enlarged-domain control
preventing FS8 overclaiming: proves two-site `hAnn` is strictly necessary!) -/
theorem signedC4_structII_plus_structI_bell_control :
    let gII : CMatrix (Whole Qubit) (Whole Qubit) := fun ⟨⟨a', b'⟩, s'⟩ ⟨⟨a, b⟩, s⟩ =>
      if a' = s ∧ b' = b ∧ s' = s + a then 1 else 0
    let hI : CMatrix (Whole Qubit) (Whole Qubit) := fun ⟨⟨a', b'⟩, s'⟩ ⟨⟨a, b⟩, s⟩ =>
      if a' = a ∧ b' = b + s ∧ s' = s then 1 else 0
    let W3 : CMatrix (Whole Qubit) (Whole Qubit) := gII * hI * gII
    let ω00 : CMatrix Path Path := fun p q => if p = (0, 0) ∧ q = (0, 0) then 1 else 0
    let ρPlus : CMatrix Qubit Qubit := fun _ _ => (1 / 2 : ℂ)
    let outAB : CMatrix Path Path := partialTraceRight (W3 * (ω00 ⊗ₖ ρPlus) * W3ᴴ)
    let v : Path → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
    (star v ⬝ᵥ (Classification.partialTranspose outAB).mulVec v) = (-1 : ℂ) := by
  intro gII hI W3 ω00 ρPlus outAB v
  have hGH : ∀ a' b' s' a b s : Qubit,
      (gII * hI) ((a', b'), s') ((a, b), s) =
      if a' = s ∧ b' = b + s ∧ s' = s + a then (1 : ℂ) else 0 := by
    intro a' b' s' a b s
    simp only [gII, hI, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single (b + s)]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro s1 _ hs1; simp [hs1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b1 _ hb1; refine Finset.sum_eq_zero fun s1 _ => ?_
        by_cases hs1 : s1 = s
        · subst hs1; simp [hb1]
        · simp [hs1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a1 _ ha1; refine Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun s1 _ => by simp [ha1]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hW3_entry : ∀ a' b' s' a b s : Qubit,
      W3 ((a', b'), s') ((a, b), s) =
      if a' = s + a ∧ b' = b + (s + a) ∧ s' = a then (1 : ℂ) else 0 := by
    intro a' b' s' a b s
    rw [show W3 = (gII * hI) * gII from rfl, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hGH]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single (s + a)]
        · have hAdd : (s + a) + s = a := by fin_cases s <;> fin_cases a <;> decide
          simp [gII, hAdd]
        · intro s1 _ hs1; simp [gII, hs1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b1 _ hb1; refine Finset.sum_eq_zero fun s1 _ => by simp [gII, hb1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a1 _ ha1; refine Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun s1 _ => by simp [gII, ha1]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hOut : ∀ a1 b1 a2 b2 : Qubit,
      outAB (a1, b1) (a2, b2) = if a1 = b1 ∧ a2 = b2 then (1 / 2 : ℂ) else 0 := by
    intro a1 b1 a2 b2
    rw [show outAB (a1, b1) (a2, b2) = partialTraceRight (W3 * (ω00 ⊗ₖ ρPlus) * W3ᴴ) (a1, b1) (a2, b2) from rfl]
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, ω00, ρPlus, hW3_entry]
    rw [Finset.sum_eq_single (0 : Qubit)]
    · rw [Finset.sum_eq_single (0 : Qubit)]
      · rw [Finset.sum_eq_single (0 : Qubit)]
        · rw [Finset.sum_eq_single a2]
          · rw [Finset.sum_eq_single (0 : Qubit)]
            · rw [Finset.sum_eq_single (0 : Qubit)]
              · rw [Finset.sum_eq_single a1]
                · by_cases h : a1 = b1 ∧ a2 = b2
                  · rcases h with ⟨rfl, rfl⟩; simp
                  · simp only [h, ↓reduceIte]
                    by_cases h1 : a1 = b1
                    · have h2 : a2 ≠ b2 := fun h2 => h ⟨h1, h2⟩
                      simp [Ne.symm h2]
                    · simp [Ne.symm h1]
                · intro s0 _ hs0; simp [Ne.symm hs0]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro b0 _ hb0; refine Finset.sum_eq_zero fun s0 _ => by simp [hb0]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro a0 _ ha0; refine Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun s0 _ => by simp [ha0]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro s _ hs; simp [Ne.symm hs]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b _ hb; refine Finset.sum_eq_zero fun s _ => ?_
          rw [Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun s0 _ => by simp [hb],
            zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun s _ => ?_
        rw [Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun s0 _ => by simp [ha],
          zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun s _ => ?_
      rw [Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun s0 _ => by
        by_cases ha0 : a0 = 0
        · subst ha0; simp [hs']
        · simp [ha0], zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [dotProduct, Matrix.mulVec, Classification.partialTranspose, Fintype.sum_prod_type,
    Fin.sum_univ_two, hOut, Pi.star_apply, v]
  norm_num

end SignedC4InterleavedStructureClosure

/-! ### Section 2: `r = 2` Type II Case 2 Corner (`u_0 = u_1 = 0 ∧ λ_0 > 0` on `r_+ = r_- = 2`) -/

section TypeIICase2CornerClosure

/-- **Target 2 — Exact Bloch-Sphere Non-Vanishing of `(v_0, v_1)` at `u_0 = u_1 = 0 ∧ λ_0 > 0`:**
In the Bloch coordinates `b_a = (bx_a, by_a, bz_a) ∈ S^2` of the two `r = 2` Type II input states
`|ψ_0⟩, |ψ_1⟩` (`0 < |⟨ψ_0|ψ_1⟩|^2 = (1 + b_0 · b_1)/2 < 1`, i.e. `-1 < b_0 · b_1 < 1`), with
`λ > 0`, `μ > 0`, `λ^2 + μ^2 = 1`, `u_a = μ * bz_a - λ * bx_a = 0`, and `v_a = -λ * by_a`:
1. `(v_0, v_1) ≠ (0, 0)` (at least one of `v_0, v_1` is strictly nonzero!), AND
2. If `v_0 = v_1`, then `v_0^2 = λ^2 * α^2` (where `α^2 = (1 + b_0 · b_1)/2`), and
   `v_0^2 + (1 - α^2 / μ^2) * μ^2 = μ^2 * (1 - α^2)`! -/
theorem r2_typeII_case2_u0_u1_zero_forces_v_ne
    (lam mu bx0 by0 bz0 bx1 by1 bz1 : ℝ)
    (hlam : 0 < lam) (hmu : 0 < mu) (hLM : lam ^ 2 + mu ^ 2 = 1)
    (hNorm0 : bx0 ^ 2 + by0 ^ 2 + bz0 ^ 2 = 1)
    (hNorm1 : bx1 ^ 2 + by1 ^ 2 + bz1 ^ 2 = 1)
    (hOv_gt : -1 < bx0 * bx1 + by0 * by1 + bz0 * bz1)
    (hOv_lt : bx0 * bx1 + by0 * by1 + bz0 * bz1 < 1)
    (hu0 : mu * bz0 - lam * bx0 = 0)
    (hu1 : mu * bz1 - lam * bx1 = 0) :
    let v0 := -lam * by0
    let v1 := -lam * by1
    (v0 ≠ 0 ∨ v1 ≠ 0) ∧
    (v0 = v1 →
      let αSq := (1 + (bx0 * bx1 + by0 * by1 + bz0 * bz1)) / 2
      v0 ^ 2 = lam ^ 2 * αSq ∧
      v0 ^ 2 + (mu ^ 2 - αSq) = mu ^ 2 * (1 - αSq)) := by
  dsimp only
  -- From `mu * bz_a = lam * bx_a` and `lam^2 + mu^2 = 1`, define `t_a := mu * bx_a + lam * bz_a`:
  -- then `bx_a = mu * t_a`, `bz_a = lam * t_a`, `t_a^2 + by_a^2 = 1`, and `bx0*bx1 + bz0*bz1 = t0*t1`!
  let t0 : ℝ := mu * bx0 + lam * bz0
  let t1 : ℝ := mu * bx1 + lam * bz1
  have hbx0 : bx0 = mu * t0 := by
    have : bx0 = (lam ^ 2 + mu ^ 2) * bx0 := by rw [hLM, one_mul]
    nlinarith [hu0]
  have hbz0 : bz0 = lam * t0 := by
    have : bz0 = (lam ^ 2 + mu ^ 2) * bz0 := by rw [hLM, one_mul]
    nlinarith [hu0]
  have hbx1 : bx1 = mu * t1 := by
    have : bx1 = (lam ^ 2 + mu ^ 2) * bx1 := by rw [hLM, one_mul]
    nlinarith [hu1]
  have hbz1 : bz1 = lam * t1 := by
    have : bz1 = (lam ^ 2 + mu ^ 2) * bz1 := by rw [hLM, one_mul]
    nlinarith [hu1]
  have ht0_sq : t0 ^ 2 + by0 ^ 2 = 1 := by
    rw [hbx0, hbz0] at hNorm0
    have h1 : (mu * t0) ^ 2 + by0 ^ 2 + (lam * t0) ^ 2 = (lam ^ 2 + mu ^ 2) * t0 ^ 2 + by0 ^ 2 := by ring
    rw [h1, hLM, one_mul] at hNorm0; exact hNorm0
  have ht1_sq : t1 ^ 2 + by1 ^ 2 = 1 := by
    rw [hbx1, hbz1] at hNorm1
    have h1 : (mu * t1) ^ 2 + by1 ^ 2 + (lam * t1) ^ 2 = (lam ^ 2 + mu ^ 2) * t1 ^ 2 + by1 ^ 2 := by ring
    rw [h1, hLM, one_mul] at hNorm1; exact hNorm1
  have hDot : bx0 * bx1 + bz0 * bz1 = t0 * t1 := by
    rw [hbx0, hbx1, hbz0, hbz1]
    have h1 : mu * t0 * (mu * t1) + lam * t0 * (lam * t1) = (lam ^ 2 + mu ^ 2) * (t0 * t1) := by ring
    rw [h1, hLM, one_mul]
  constructor
  · by_contra hBoth
    push_neg at hBoth
    have hby0 : by0 = 0 := (mul_eq_zero.mp hBoth.1).resolve_left (by linarith)
    have hby1 : by1 = 0 := (mul_eq_zero.mp hBoth.2).resolve_left (by linarith)
    have h1 : t0 ^ 2 = 1 := by rw [hby0] at ht0_sq; linarith
    have h2 : t1 ^ 2 = 1 := by rw [hby1] at ht1_sq; linarith
    have hProd : (t0 * t1) ^ 2 = 1 := by rw [mul_pow, h1, h2, one_mul]
    have hCases : t0 * t1 = 1 ∨ t0 * t1 = -1 := by
      have : (t0 * t1 - 1) * (t0 * t1 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    have hEqDot : bx0 * bx1 + by0 * by1 + bz0 * bz1 = t0 * t1 := by
      rw [hby0, hby1]; linarith [hDot]
    rcases hCases with h | h <;> linarith [hEqDot, hOv_gt, hOv_lt]
  · intro hvEq
    have hbyEq : by0 = by1 := by
      have : (-lam) * (by0 - by1) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left (by linarith)]
    have htSqEq : t0 ^ 2 = t1 ^ 2 := by rw [hbyEq] at ht0_sq; linarith
    have hDotAll : bx0 * bx1 + by0 * by1 + bz0 * bz1 = t0 * t1 + by0 * by1 := by linarith [hDot]
    have htNeg : t1 = -t0 := by
      have : (t1 - t0) * (t1 + t0) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exfalso
        have htEq : t1 = t0 := by linarith
        have h1 : bx0 * bx1 + by0 * by1 + bz0 * bz1 = 1 := by
          rw [hDotAll, htEq, ← hbyEq]
          have hR : t0 * t0 + by0 * by0 = t0 ^ 2 + by0 ^ 2 := by ring
          linarith [hR, ht0_sq]
        linarith [hOv_lt]
      · linarith
    have hα : (1 + (bx0 * bx1 + by0 * by1 + bz0 * bz1)) / 2 = by0 ^ 2 := by
      rw [hDotAll, htNeg, ← hbyEq]
      have hR : (1 + (t0 * -t0 + by0 * by0)) / 2 = by0 ^ 2 - (t0 ^ 2 + by0 ^ 2 - 1) / 2 := by ring
      linarith [hR, ht0_sq]
    rw [hα]
    constructor
    · ring
    · have : (-lam * by0) ^ 2 + (mu ^ 2 - by0 ^ 2) - mu ^ 2 * (1 - by0 ^ 2) =
          (lam ^ 2 + mu ^ 2 - 1) * by0 ^ 2 := by ring
      rw [hLM] at this; linarith

/-- **Target 2 — Two Anticommuting Hermitian Involutions in `L_J = D_J(ℝ) ⊕ ℝ Gtilde` Force Strict Bipartiteness of `H`:**
If `A, B ∈ L_J` satisfy `A^2 = 1`, `B^2 = 1`, and `A * B + B * A = 0` on ANY graph `H`
with `Gtilde = δ⁻¹ • (H + diag Δ')` (`∃ i ≠ j, Gtilde i j ≠ 0`):
There exists a diagonal sign vector `ε : J → ℝ` (`∀ i, ε i = 1 ∨ ε i = -1`) such that
`H` is **strictly bipartite** (`∀ i j, i ≠ j → H i j ≠ 0 → ε i = -ε j`), immediately killing
every non-bipartite graph (including `K_3`, `K_4`, and all odd cycles)! -/
theorem two_anticommuting_involutions_in_L_bipartite_lock {J : Type*} [Fintype J] [DecidableEq J]
    (H : CMatrix J J)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (hG_off : ∃ i j : J, i ≠ j ∧ Gtilde i j ≠ 0)
    (A B : CMatrix J J)
    (hSqA : A * A = 1) (hSqB : B * B = 1) (hAnti : A * B + B * A = 0)
    (dA dB : J → ℝ) (cA cB : ℝ)
    (hA : A = Matrix.diagonal (fun i => (dA i : ℂ)) + (cA : ℂ) • Gtilde)
    (hB : B = Matrix.diagonal (fun i => (dB i : ℂ)) + (cB : ℂ) • Gtilde) :
    ∃ ε : J → ℝ,
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (∀ i j, i ≠ j → H i j ≠ 0 → ε i = -ε j) := by
  have hAB' : B * A = -(A * B) := eq_neg_of_add_eq_zero_right hAnti
  have hcNe : cA ^ 2 + cB ^ 2 ≠ 0 := by
    intro h0
    have hcA : cA = 0 := by nlinarith
    have hcB : cB = 0 := by nlinarith
    have hComm : A * B = B * A := by
      rw [hA, hB, hcA, hcB]; simp [Matrix.diagonal_mul_diagonal, mul_comm]
    have hAB0 : A * B = 0 := by
      rw [← hComm] at hAnti
      have h2 : (2 : ℂ) • (A * B) = 0 := by rw [two_smul]; exact hAnti
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have h10 : (1 : CMatrix J J) = 0 := by
      calc (1 : CMatrix J J) = (A * A) * (B * B) := by rw [hSqA, hSqB, Matrix.one_mul]
        _ = A * (A * B) * B := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hAB0, Matrix.mul_zero, Matrix.zero_mul]
    obtain ⟨i, _, _, _⟩ := hG_off
    have := congrFun (congrFun h10 i) i
    simp at this
  have hNormPos : 0 < Real.sqrt (cA ^ 2 + cB ^ 2) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hcNe))
  let R : ℝ := Real.sqrt (cA ^ 2 + cB ^ 2)
  have hR2 : R ^ 2 = cA ^ 2 + cB ^ 2 := Real.sq_sqrt (by positivity)
  have hRne : R ≠ 0 := hNormPos.ne'
  let K : CMatrix J J := ((R⁻¹ : ℝ) : ℂ) • ((cB : ℂ) • A - (cA : ℂ) • B)
  let M : CMatrix J J := ((R⁻¹ : ℝ) : ℂ) • ((cA : ℂ) • A + (cB : ℂ) • B)
  let ε : J → ℝ := fun i => R⁻¹ * (cB * dA i - cA * dB i)
  have hK_diag : K = Matrix.diagonal (fun i => (ε i : ℂ)) := by
    ext i j
    simp only [K, hA, hB, ε, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; push_cast; ring
    · simp only [hij, ↓reduceIte, zero_add]; push_cast; ring
  have hM_form : M = Matrix.diagonal (fun i => ((R⁻¹ * (cA * dA i + cB * dB i) : ℝ) : ℂ)) + (R : ℂ) • Gtilde := by
    have hInv : R⁻¹ * (cA ^ 2 + cB ^ 2) = R := by
      rw [← hR2]; field_simp [hRne]
    ext i j
    simp only [M, hA, hB, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hC : ((R⁻¹ : ℝ) : ℂ) * ((cA : ℂ) * (cA : ℂ) + (cB : ℂ) * (cB : ℂ)) = (R : ℂ) := by
        exact_mod_cast (by linarith [hInv] : R⁻¹ * (cA * cA + cB * cB) = R)
      push_cast at hC ⊢; linear_combination Gtilde i i * hC
    · simp only [hij, ↓reduceIte, zero_add]
      have hC : ((R⁻¹ : ℝ) : ℂ) * ((cA : ℂ) * (cA : ℂ) + (cB : ℂ) * (cB : ℂ)) = (R : ℂ) := by
        exact_mod_cast (by linarith [hInv] : R⁻¹ * (cA * cA + cB * cB) = R)
      linear_combination Gtilde i j * hC
  have hK_sq : K * K = 1 := by
    have hR2c : ((R⁻¹ : ℝ) : ℂ) * ((R⁻¹ : ℝ) : ℂ) * ((cB : ℂ) ^ 2 + (cA : ℂ) ^ 2) = 1 := by
      have hR : R⁻¹ * R⁻¹ * (cB ^ 2 + cA ^ 2) = 1 := by
        rw [show cB ^ 2 + cA ^ 2 = R ^ 2 by linarith [hR2]]; field_simp [hRne]
      exact_mod_cast hR
    simp only [K, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      hSqA, hSqB, hAB']
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
    linear_combination (1 : CMatrix J J) i j * hR2c
  have hKM_anti : K * M + M * K = 0 := by
    simp only [K, M, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, hSqA, hSqB, hAB']
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring
  have hEpsPM : ∀ i, ε i = 1 ∨ ε i = -1 := by
    intro i
    have h := congrFun (congrFun hK_sq i) i
    rw [hK_diag, Matrix.diagonal_mul_diagonal] at h
    simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.one_apply_eq] at h
    have hR : ε i * ε i = 1 := by exact_mod_cast h
    have hFac : (ε i - 1) * (ε i + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hFac with h1 | h1 <;> [left; right] <;> linarith
  have hBip : ∀ i j, i ≠ j → H i j ≠ 0 → ε i = -ε j := by
    intro i j hij hHij
    have hGij : Gtilde i j ≠ 0 := by
      rw [hG_eq]; simp [Matrix.smul_apply, Matrix.add_apply, hij, inv_ne_zero hδ, hHij]
    have h := congrFun (congrFun hKM_anti i) j
    rw [hK_diag, hM_form] at h
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply,
      hij, ↓reduceIte, zero_add, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
    have hFac : (((ε i + ε j) * R : ℝ) : ℂ) * Gtilde i j = 0 := by
      push_cast; linear_combination h
    have h0 : (ε i + ε j) * R = 0 := by
      exact_mod_cast (mul_eq_zero.mp hFac).resolve_right hGij
    linarith [(mul_eq_zero.mp h0).resolve_right hRne]
  exact ⟨ε, hEpsPM, hBip⟩

/-- **Target 2 — Universal Pauli-Triple Kill in `L_J = D_J(ℝ) ⊕ ℝ Gtilde` (Dimension- & Graph-Free!):**
NO three pairwise anticommuting involutions `A1, A2, A3` (`A_r^2 = 1`, `A_r A_s + A_s A_r = 0` for `r ≠ s`)
can simultaneously lie in `D_J(ℝ) ⊕ ℝ Gtilde` on ANY nonempty finite set `J` (not `K_2`, not `K_3`,
not signed `C_4`, not ANY graph!).
*Proof:* The codimension-1 subspace `D_J(ℝ)` meets the 3D span `span_ℝ{A1, A2, A3}` in a subspace of
dimension ≥ 2, yielding two orthogonal nonzero diagonal combinations `D1, D2` that BOTH commute
(being diagonal) AND anticommute (from `{A_r, A_s} = 2 δ_{rs} I`), forcing `1 = 0`! -/
theorem three_anticommuting_involutions_in_L_false {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (Gtilde : CMatrix J J)
    (A1 A2 A3 : CMatrix J J)
    (hSq1 : A1 * A1 = 1) (hSq2 : A2 * A2 = 1) (hSq3 : A3 * A3 = 1)
    (h12 : A1 * A2 + A2 * A1 = 0)
    (h13 : A1 * A3 + A3 * A1 = 0)
    (h23 : A2 * A3 + A3 * A2 = 0)
    (d1 d2 d3 : J → ℝ) (c1 c2 c3 : ℝ)
    (hA1 : A1 = Matrix.diagonal (fun i => (d1 i : ℂ)) + (c1 : ℂ) • Gtilde)
    (hA2 : A2 = Matrix.diagonal (fun i => (d2 i : ℂ)) + (c2 : ℂ) • Gtilde)
    (hA3 : A3 = Matrix.diagonal (fun i => (d3 i : ℂ)) + (c3 : ℂ) • Gtilde) :
    False := by
  have h21 : A2 * A1 = -(A1 * A2) := eq_neg_of_add_eq_zero_right h12
  have h31 : A3 * A1 = -(A1 * A3) := eq_neg_of_add_eq_zero_right h13
  have h32 : A3 * A2 = -(A2 * A3) := eq_neg_of_add_eq_zero_right h23
  -- Construct two orthogonal nonzero vectors `u = (u1, u2, u3)` and `v = (v1, v2, v3)` orthogonal to `(c1, c2, c3)`:
  have hExistUV : ∃ u1 u2 u3 v1 v2 v3 : ℝ,
      u1 ^ 2 + u2 ^ 2 + u3 ^ 2 ≠ 0 ∧
      v1 ^ 2 + v2 ^ 2 + v3 ^ 2 ≠ 0 ∧
      u1 * v1 + u2 * v2 + u3 * v3 = 0 ∧
      u1 * c1 + u2 * c2 + u3 * c3 = 0 ∧
      v1 * c1 + v2 * c2 + v3 * c3 = 0 := by
    by_cases h12z : c1 = 0 ∧ c2 = 0
    · rcases h12z with ⟨rfl, rfl⟩
      refine ⟨1, 0, 0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by ring, by ring⟩
    · have hS : 0 < c1 ^ 2 + c2 ^ 2 := by
        by_contra hLe
        push_neg at hLe
        have hc1 : c1 = 0 := by nlinarith
        have hc2 : c2 = 0 := by nlinarith
        exact h12z ⟨hc1, hc2⟩
      refine ⟨-c2, c1, 0, c1 * c3, c2 * c3, -(c1 ^ 2 + c2 ^ 2), ?_, ?_, by ring, by ring, by ring⟩
      · nlinarith
      · have hV : (c1 * c3) ^ 2 + (c2 * c3) ^ 2 + (-(c1 ^ 2 + c2 ^ 2)) ^ 2 =
            (c1 ^ 2 + c2 ^ 2) * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) := by ring
        rw [hV]
        exact ne_of_gt (mul_pos hS (by nlinarith))
  obtain ⟨u1, u2, u3, v1, v2, v3, huNe, hvNe, huv, huc, hvc⟩ := hExistUV
  let D1 : CMatrix J J := (u1 : ℂ) • A1 + (u2 : ℂ) • A2 + (u3 : ℂ) • A3
  let D2 : CMatrix J J := (v1 : ℂ) • A1 + (v2 : ℂ) • A2 + (v3 : ℂ) • A3
  -- Both `D1` and `D2` are purely diagonal:
  have hD1_diag : D1 = Matrix.diagonal (fun i => ((u1 * d1 i + u2 * d2 i + u3 * d3 i : ℝ) : ℂ)) := by
    have hucC : (u1 : ℂ) * (c1 : ℂ) + (u2 : ℂ) * (c2 : ℂ) + (u3 : ℂ) * (c3 : ℂ) = 0 := by
      exact_mod_cast huc
    ext i j
    simp only [D1, hA1, hA2, hA3, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; push_cast; linear_combination Gtilde i i * hucC
    · simp only [hij, ↓reduceIte, zero_add]; linear_combination Gtilde i j * hucC
  have hD2_diag : D2 = Matrix.diagonal (fun i => ((v1 * d1 i + v2 * d2 i + v3 * d3 i : ℝ) : ℂ)) := by
    have hvcC : (v1 : ℂ) * (c1 : ℂ) + (v2 : ℂ) * (c2 : ℂ) + (v3 : ℂ) * (c3 : ℂ) = 0 := by
      exact_mod_cast hvc
    ext i j
    simp only [D2, hA1, hA2, hA3, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; push_cast; linear_combination Gtilde i i * hvcC
    · simp only [hij, ↓reduceIte, zero_add]; linear_combination Gtilde i j * hvcC
  -- Hence `D1` and `D2` commute:
  have hComm : D1 * D2 = D2 * D1 := by
    rw [hD1_diag, hD2_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; ring
  -- Meanwhile `D1^2 = ‖u‖^2 • 1`, `D2^2 = ‖v‖^2 • 1`, and `D1 * D2 + D2 * D1 = 0`:
  have hD1_sq : D1 * D1 = ((u1 ^ 2 + u2 ^ 2 + u3 ^ 2 : ℝ) : ℂ) • (1 : CMatrix J J) := by
    simp only [D1, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      hSq1, hSq2, hSq3, h21, h31, h32]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    push_cast; ring
  have hD2_sq : D2 * D2 = ((v1 ^ 2 + v2 ^ 2 + v3 ^ 2 : ℝ) : ℂ) • (1 : CMatrix J J) := by
    simp only [D2, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      hSq1, hSq2, hSq3, h21, h31, h32]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    push_cast; ring
  have hAnti : D1 * D2 + D2 * D1 = 0 := by
    have huvC : (u1 : ℂ) * (v1 : ℂ) + (u2 : ℂ) * (v2 : ℂ) + (u3 : ℂ) * (v3 : ℂ) = 0 := by
      exact_mod_cast huv
    simp only [D1, D2, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      hSq1, hSq2, hSq3, h21, h31, h32]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul]
    linear_combination (2 : ℂ) * (1 : CMatrix J J) i j * huvC
  have hD12_zero : D1 * D2 = 0 := by
    rw [← hComm] at hAnti
    have h2 : (2 : ℂ) • (D1 * D2) = 0 := by rw [two_smul]; exact hAnti
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hProd0 : (((u1 ^ 2 + u2 ^ 2 + u3 ^ 2 : ℝ) : ℂ) * ((v1 ^ 2 + v2 ^ 2 + v3 ^ 2 : ℝ) : ℂ)) •
      (1 : CMatrix J J) = 0 := by
    calc (((u1 ^ 2 + u2 ^ 2 + u3 ^ 2 : ℝ) : ℂ) * ((v1 ^ 2 + v2 ^ 2 + v3 ^ 2 : ℝ) : ℂ)) •
          (1 : CMatrix J J)
        = (D1 * D1) * (D2 * D2) := by
          rw [hD1_sq, hD2_sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      _ = D1 * (D1 * D2) * D2 := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hD12_zero, Matrix.mul_zero, Matrix.zero_mul]
  let j0 : J := Classical.arbitrary J
  have hAt := congrFun (congrFun hProd0 j0) j0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at hAt
  have hR : (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) = 0 := by exact_mod_cast hAt
  rcases mul_eq_zero.mp hR with h | h
  · exact huNe h
  · exact hvNe h

/-- **Target 2 — Exact `Φ_g^*(K_0)` Pauli-Triple Formula for `r = 2` Type II Case 2 (`u_0 = u_1 = 0, v_0 = v_1`):**
In the Pauli-triple basis `{Gtilde, Xop, Yop}` (matching SymPy `Suite 2B`):
`p0 • (-lam*al*(s*Gtilde - lam*r*Xop) - lam*r*mu*Yop) + (1 - p0) • (-lam*al*(s*Gtilde - lam*r*Xop) + lam*r*mu*Yop)`
`= (-lam*al*s) • Gtilde + (lam^2*al*r) • Xop + ((1 - 2*p0)*lam*r*mu) • Yop`,
with strictly positive `Xop`-coefficient `lam^2 * al * r > 0` whenever `lam, al, r > 0`. -/
theorem r2_typeII_case2_u0_u1_zero_phi_K0_exact {J : Type*} [Fintype J] [DecidableEq J]
    (Gtilde Xop Yop : CMatrix J J)
    (lam mu al s r p0 : ℝ) :
    (p0 : ℂ) • ((-(lam * al) : ℂ) • ((s : ℂ) • Gtilde - ((lam * r : ℝ) : ℂ) • Xop) -
      ((lam * r * mu : ℝ) : ℂ) • Yop) +
    ((1 - p0 : ℝ) : ℂ) • ((-(lam * al) : ℂ) • ((s : ℂ) • Gtilde - ((lam * r : ℝ) : ℂ) • Xop) +
      ((lam * r * mu : ℝ) : ℂ) • Yop) =
    (-(lam * al * s) : ℂ) • Gtilde + ((lam ^ 2 * al * r : ℝ) : ℂ) • Xop +
      (((1 - 2 * p0) * lam * r * mu : ℝ) : ℂ) • Yop := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; ring

/-- **Target 2 — Unconditional Complete Closure of the `r = 2` Type II Case 2 Corner (`u_0 = u_1 = 0, v_0 = v_1, r ≠ 0`):**
Seals the ENTIRE remaining corner of `Theorem 15B.2` across **ALL** graphs (including signed `C_4`,
whether `K_0` is diagonal `Z_bip` OR arbitrary non-diagonal `cos θ Z_bip + sin θ Gtilde`!):
If `K_0 = (-lam*al*s) • Gtilde + (lam*al*r) • Xop - (r*mu) • Yop ∈ L_J` AND
`Φ_g^*(K_0) = (-lam*al*s) • Gtilde + (lam^2*al*r) • Xop + ((1 - 2*p0)*lam*r*mu) • Yop ∈ L_J`,
with `lam > 0, mu > 0, al > 0, r ≠ 0, p0 < 1`, then linear elimination with determinant
`2 r^2 lam^2 al mu (1 - p0) > 0` places BOTH `Xop ∈ L_J` AND `Yop ∈ L_J` alongside `Gtilde ∈ L_J`,
yielding a Pauli triple in `L_J` and immediate contradiction via `three_anticommuting_involutions_in_L_false`! -/
theorem r2_typeII_case2_u0_u1_zero_v_eq_kill {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (Gtilde Xop Yop : CMatrix J J)
    (hG_sq : Gtilde * Gtilde = 1) (hX_sq : Xop * Xop = 1) (hY_sq : Yop * Yop = 1)
    (hGX : Gtilde * Xop + Xop * Gtilde = 0)
    (hGY : Gtilde * Yop + Yop * Gtilde = 0)
    (hXY : Xop * Yop + Yop * Xop = 0)
    (lam mu al s r p0 : ℝ)
    (hlam : 0 < lam) (hmu : 0 < mu) (hal : 0 < al) (hr : r ≠ 0) (hp0 : p0 < 1)
    (dK dPhi : J → ℝ) (cK cPhi : ℝ)
    (hK0 : (-(lam * al * s) : ℂ) • Gtilde + ((lam * al * r : ℝ) : ℂ) • Xop -
        ((r * mu : ℝ) : ℂ) • Yop =
      Matrix.diagonal (fun i => (dK i : ℂ)) + (cK : ℂ) • Gtilde)
    (hPhi : (-(lam * al * s) : ℂ) • Gtilde + ((lam ^ 2 * al * r : ℝ) : ℂ) • Xop +
        (((1 - 2 * p0) * lam * r * mu : ℝ) : ℂ) • Yop =
      Matrix.diagonal (fun i => (dPhi i : ℂ)) + (cPhi : ℂ) • Gtilde) :
    False := by
  let Δ : ℝ := 2 * r ^ 2 * lam ^ 2 * al * mu * (1 - p0)
  have hΔ_ne : Δ ≠ 0 := by
    have hPos : 0 < Δ := by
      have h1 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
      have h2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam.ne'
      have h3 : 0 < 1 - p0 := sub_pos.mpr hp0
      positivity
    exact hPos.ne'
  let A1 : CMatrix J J := ((lam * al * r : ℝ) : ℂ) • Xop - ((r * mu : ℝ) : ℂ) • Yop
  let A2 : CMatrix J J := ((lam ^ 2 * al * r : ℝ) : ℂ) • Xop + (((1 - 2 * p0) * lam * r * mu : ℝ) : ℂ) • Yop
  have hA1 : A1 = Matrix.diagonal (fun i => (dK i : ℂ)) + ((cK + lam * al * s : ℝ) : ℂ) • Gtilde := by
    ext i j
    have h := congrFun (congrFun hK0 i) j
    simp only [A1, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul] at h ⊢
    push_cast at h ⊢; linear_combination h
  have hA2 : A2 = Matrix.diagonal (fun i => (dPhi i : ℂ)) + ((cPhi + lam * al * s : ℝ) : ℂ) • Gtilde := by
    ext i j
    have h := congrFun (congrFun hPhi i) j
    simp only [A2, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul] at h ⊢
    push_cast at h ⊢; linear_combination h
  have hX_in_L : Xop =
      Matrix.diagonal (fun i => ((Δ⁻¹ * (((1 - 2 * p0) * lam * r * mu) * dK i + (r * mu) * dPhi i) : ℝ) : ℂ)) +
      ((Δ⁻¹ * (((1 - 2 * p0) * lam * r * mu) * (cK + lam * al * s) + (r * mu) * (cPhi + lam * al * s)) : ℝ) : ℂ) • Gtilde := by
    have hComb : ((Δ : ℝ) : ℂ) • Xop =
        (((1 - 2 * p0) * lam * r * mu : ℝ) : ℂ) • A1 + ((r * mu : ℝ) : ℂ) • A2 := by
      ext i j
      simp only [A1, A2, Δ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hA1, hA2] at hComb
    ext i j
    have h := congrFun (congrFun hComb i) j
    have hInv : ((Δ⁻¹ : ℝ) : ℂ) * ((Δ : ℝ) : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hΔ_ne
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul] at h ⊢
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte] at h ⊢
      push_cast at h ⊢
      calc Xop i i = ((Δ⁻¹ : ℝ) : ℂ) * (((Δ : ℝ) : ℂ) * Xop i i) := by rw [← mul_assoc, hInv, one_mul]
        _ = _ := by rw [h, Complex.ofReal_inv]; ring
    · simp only [hij, ↓reduceIte, zero_add] at h ⊢
      push_cast at h ⊢
      calc Xop i j = ((Δ⁻¹ : ℝ) : ℂ) * (((Δ : ℝ) : ℂ) * Xop i j) := by rw [← mul_assoc, hInv, one_mul]
        _ = _ := by rw [h, Complex.ofReal_inv]; ring
  have hY_in_L : Yop =
      Matrix.diagonal (fun i => ((Δ⁻¹ * (-(r * lam ^ 2 * al) * dK i + (r * lam * al) * dPhi i) : ℝ) : ℂ)) +
      ((Δ⁻¹ * (-(r * lam ^ 2 * al) * (cK + lam * al * s) + (r * lam * al) * (cPhi + lam * al * s)) : ℝ) : ℂ) • Gtilde := by
    have hComb : ((Δ : ℝ) : ℂ) • Yop =
        ((-(r * lam ^ 2 * al) : ℝ) : ℂ) • A1 + ((r * lam * al : ℝ) : ℂ) • A2 := by
      ext i j
      simp only [A1, A2, Δ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hA1, hA2] at hComb
    ext i j
    have h := congrFun (congrFun hComb i) j
    have hInv : ((Δ⁻¹ : ℝ) : ℂ) * ((Δ : ℝ) : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hΔ_ne
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul] at h ⊢
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte] at h ⊢
      push_cast at h ⊢
      calc Yop i i = ((Δ⁻¹ : ℝ) : ℂ) * (((Δ : ℝ) : ℂ) * Yop i i) := by rw [← mul_assoc, hInv, one_mul]
        _ = _ := by rw [h, Complex.ofReal_inv]; ring
    · simp only [hij, ↓reduceIte, zero_add] at h ⊢
      push_cast at h ⊢
      calc Yop i j = ((Δ⁻¹ : ℝ) : ℂ) * (((Δ : ℝ) : ℂ) * Yop i j) := by rw [← mul_assoc, hInv, one_mul]
        _ = _ := by rw [h, Complex.ofReal_inv]; ring
  have hG_in_L : Gtilde = Matrix.diagonal (fun _ : J => ((0 : ℝ) : ℂ)) + ((1 : ℝ) : ℂ) • Gtilde := by
    ext i j; simp
  exact three_anticommuting_involutions_in_L_false Gtilde Gtilde Xop Yop
    hG_sq hX_sq hY_sq hGX hGY hXY _ _ _ _ _ _ hG_in_L hX_in_L hY_in_L

/-- **Target 2 — Non-Bipartite Kill for ALL `(v_0, v_1)` at `u_0 = u_1 = 0 ∧ λ > 0`:**
Combines `r2_typeII_case2_u0_u1_zero_forces_v_ne` with `two_anticommuting_involutions_in_L_bipartite_lock`:
whenever `w_a • Gtilde + v_a • Yop ∈ L_J` (`a ∈ {0, 1}`) with `Yop^2 = 1`, `{Gtilde, Yop} = 0`,
and `u_0 = u_1 = 0`, `λ > 0`, `0 < |⟨ψ_0|ψ_1⟩| < 1`, at least one `v_a ≠ 0` places `Yop ∈ L_J`
alongside `Gtilde ∈ L_J`, forcing `H` to be strictly bipartite (killing every non-bipartite graph!). -/
theorem r2_typeII_case2_u0_u1_zero_bipartite_lock {J : Type*} [Fintype J] [DecidableEq J]
    (H : CMatrix J J)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde Yop : CMatrix J J)
    (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (hG_sq : Gtilde * Gtilde = 1)
    (hG_off : ∃ i j : J, i ≠ j ∧ Gtilde i j ≠ 0)
    (hY_sq : Yop * Yop = 1)
    (hGY : Gtilde * Yop + Yop * Gtilde = 0)
    (lam mu bx0 by0 bz0 bx1 by1 bz1 w0 w1 : ℝ)
    (hlam : 0 < lam) (hmu : 0 < mu) (hLM : lam ^ 2 + mu ^ 2 = 1)
    (hNorm0 : bx0 ^ 2 + by0 ^ 2 + bz0 ^ 2 = 1)
    (hNorm1 : bx1 ^ 2 + by1 ^ 2 + bz1 ^ 2 = 1)
    (hOv_gt : -1 < bx0 * bx1 + by0 * by1 + bz0 * bz1)
    (hOv_lt : bx0 * bx1 + by0 * by1 + bz0 * bz1 < 1)
    (hu0 : mu * bz0 - lam * bx0 = 0)
    (hu1 : mu * bz1 - lam * bx1 = 0)
    (d0 d1 : J → ℝ) (c0 c1 : ℝ)
    (hM0 : (w0 : ℂ) • Gtilde + ((-lam * by0 : ℝ) : ℂ) • Yop =
      Matrix.diagonal (fun i => (d0 i : ℂ)) + (c0 : ℂ) • Gtilde)
    (hM1 : (w1 : ℂ) • Gtilde + ((-lam * by1 : ℝ) : ℂ) • Yop =
      Matrix.diagonal (fun i => (d1 i : ℂ)) + (c1 : ℂ) • Gtilde) :
    ∃ ε : J → ℝ,
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (∀ i j, i ≠ j → H i j ≠ 0 → ε i = -ε j) := by
  have hvNe := (r2_typeII_case2_u0_u1_zero_forces_v_ne lam mu bx0 by0 bz0 bx1 by1 bz1
    hlam hmu hLM hNorm0 hNorm1 hOv_gt hOv_lt hu0 hu1).1
  have hY_in_L : ∃ (dY : J → ℝ) (cY : ℝ),
      Yop = Matrix.diagonal (fun i => (dY i : ℂ)) + (cY : ℂ) • Gtilde := by
    have hExtract : ∀ (v w c : ℝ) (d : J → ℝ), v ≠ 0 →
        (w : ℂ) • Gtilde + (v : ℂ) • Yop = Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • Gtilde →
        ∃ (dY : J → ℝ) (cY : ℝ), Yop = Matrix.diagonal (fun i => (dY i : ℂ)) + (cY : ℂ) • Gtilde := by
      intro v w c d hv hM
      refine ⟨fun i => v⁻¹ * d i, v⁻¹ * (c - w), ?_⟩
      have hInv : ((v⁻¹ : ℝ) : ℂ) * (v : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hv
      ext i j
      have h := congrFun (congrFun hM i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul] at h ⊢
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte] at h ⊢
        push_cast
        have hV : (v : ℂ) * Yop i i = (d i : ℂ) + ((c : ℂ) - (w : ℂ)) * Gtilde i i := by
          linear_combination h
        calc Yop i i = ((v⁻¹ : ℝ) : ℂ) * ((v : ℂ) * Yop i i) := by rw [← mul_assoc, hInv, one_mul]
          _ = _ := by rw [hV, Complex.ofReal_inv]; ring
      · simp only [hij, ↓reduceIte, zero_add] at h ⊢
        push_cast
        have hV : (v : ℂ) * Yop i j = ((c : ℂ) - (w : ℂ)) * Gtilde i j := by
          linear_combination h
        calc Yop i j = ((v⁻¹ : ℝ) : ℂ) * ((v : ℂ) * Yop i j) := by rw [← mul_assoc, hInv, one_mul]
          _ = _ := by rw [hV, Complex.ofReal_inv]; ring
    rcases hvNe with hv0 | hv1
    · exact hExtract (-lam * by0) w0 c0 d0 hv0 hM0
    · exact hExtract (-lam * by1) w1 c1 d1 hv1 hM1
  obtain ⟨dY, cY, hY⟩ := hY_in_L
  have hG_in_L : Gtilde = Matrix.diagonal (fun _ : J => ((0 : ℝ) : ℂ)) + ((1 : ℝ) : ℂ) • Gtilde := by
    ext i j; simp
  exact two_anticommuting_involutions_in_L_bipartite_lock H Δ' δ hδ Gtilde hG_eq hG_off
    Gtilde Yop hG_sq hY_sq hGY _ _ _ _ hG_in_L hY

end TypeIICase2CornerClosure

/-! ### Section 3: `B2R3` Boundary B1 Bridge (Mixed-`ω` Full-`M` Lift & Commutator-Trace Kill) -/

section B2R3BoundaryB1Bridge

/-- **Target 3 (Boundary B1, Part 1 — Mixed-`ω` `max(r_+, r_-) ≥ 3` Full-`M` Kill on `R3BlockFamily`):**
Directly wires `mixed_population_kernel_kill_rank_ge3_fullM` onto any equatorial `R3BlockFamily M H (-1)`
for arbitrary left-rotated mediator isometries `V0, V1 : CMatrix M J` (`V0ᴴ * V0 = 1`, `V1ᴴ * V1 = 1`)
and arbitrary mixed `ω_A` weights `(p0, p1)` on any connected component `J` with `max(r_+, r_-) ≥ 3`
(covering `K_4` and ALL `|J| ≥ 5`!). -/
theorem r3_boundaryB1_case1_rank_ge3_kill {M J : Type*}
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    {H_M : CMatrix M M} (_F : R3BlockFamily M H_M (-1))
    (HJ : CMatrix J J) (hConn : IsConnectedGraph HJ)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (HJ + Matrix.diagonal Δ'))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hG_off : ∃ i j : J, i ≠ j ∧ Gtilde i j ≠ 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (V0 V1 : CMatrix M J) (hIso0 : V0ᴴ * V0 = 1) (hIso1 : V1ᴴ * V1 = 1)
    (γ0 γ1 : ℂ) (hγ0 : ‖γ0‖ < 1) (hγ1 : ‖γ1‖ < 1)
    (d : M → J → ℝ) (c : M → ℝ)
    (hPop : ∀ k : M,
      let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
      let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
      (p0 : ℂ) • twoSliceBlock (Pp.mulVec (V0ᴴ.mulVec (coordVec k)))
          (Pm.mulVec (V0ᴴ.mulVec (coordVec k))) γ0 +
      (p1 : ℂ) • twoSliceBlock (Pp.mulVec (V1ᴴ.mulVec (coordVec k)))
          (Pm.mulVec (V1ᴴ.mulVec (coordVec k))) γ1 =
        Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde)
    (hMaxRank : 3 ≤ Module.finrank ℂ (eigSubmodule Gtilde 1) ∨
      3 ≤ Module.finrank ℂ (eigSubmodule Gtilde (-1))) :
    False :=
  mixed_population_kernel_kill_rank_ge3_fullM HJ hConn Δ' δ hδ Gtilde hG_eq hG_herm hG_sq hG_off
    p0 p1 hp0 hp1 hpSum V0 V1 hIso0 hIso1 γ0 γ1 hγ0 hγ1 d c hPop hMaxRank

/-- **Target 3 (Boundary B1, Part 2 — Pure-Slice `|J| ≥ 3` Full-`M` Kill on `R3BlockFamily`):**
Directly wires `population_kernel_kill_ge3_fullM` onto any equatorial `R3BlockFamily M H (-1)`
for arbitrary left-rotated mediator isometry `V : CMatrix M J` on ALL connected `|J| ≥ 3`
(including `K_3`, signed `C_4`, `K_4`, and all `|J| ≥ 5`!). -/
theorem r3_boundaryB1_case1_pure_rank_ge3_kill {M J : Type*}
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    {H_M : CMatrix M M} (_F : R3BlockFamily M H_M (-1))
    (HJ : CMatrix J J) (hConn : IsConnectedGraph HJ) (hCard : 3 ≤ Fintype.card J)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (HJ + Matrix.diagonal Δ'))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hG_off : ∃ i j : J, i ≠ j ∧ Gtilde i j ≠ 0)
    (V : CMatrix M J) (hIso : Vᴴ * V = 1)
    (γ : ℂ) (hγ : ‖γ‖ < 1)
    (d : M → J → ℝ) (c : M → ℝ)
    (hPop : ∀ k : M,
      let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
      let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
      twoSliceBlock (Pp.mulVec (Vᴴ.mulVec (coordVec k)))
        (Pm.mulVec (Vᴴ.mulVec (coordVec k))) γ =
        Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde) :
    False :=
  population_kernel_kill_ge3_fullM HJ hConn hCard Δ' δ hδ Gtilde hG_eq hG_herm hG_sq hG_off
    V hIso γ hγ d c hPop

/-- Helper: If `(v₁, v₂, v₃)` is an oriented ONB of `ℝ³`, then `(v₂, v₁, -v₃)` is also an oriented ONB. -/
lemma isOrientedONB_swap_neg {v₁ v₂ v₃ : Fin 3 → ℝ} (hONB : IsOrientedONB v₁ v₂ v₃) :
    IsOrientedONB v₂ v₁ (-v₃) := by
  rcases hONB with ⟨h11, h22, h33, h12, h13, h23, hCross⟩
  refine ⟨h22, h11, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [vec3Dot, Pi.neg_apply, neg_mul_neg] at h33 ⊢; exact h33
  · rw [vec3Dot_comm]; exact h12
  · simp only [vec3Dot, Pi.neg_apply, mul_neg] at h23 ⊢; linarith
  · simp only [vec3Dot, Pi.neg_apply, mul_neg] at h13 ⊢; linarith
  · ext k
    have hk := congrFun hCross k
    fin_cases k <;> simp [vec3Cross] at hk ⊢ <;> linarith

/-- **Target 3 (Boundary B1, Part 3 — Exact Commutator-Trace Vanishing on `R3BlockFamily` Case 1):**
In ANY equatorial `R3BlockFamily M H (-1)` Case 1 (`b v₁ = b v₂ = 0`, so `B v₁` and `B v₂` are
diagonal!), for ANY `U₁, U₂`-invariant subset `J : Finset M` (in particular, `J = S_-` from
`theorem_R1_global_12A_block_diag`, or any invariant component `J ⊆ S_-`):
`∑ j ∈ J, (F.A v₃ j j + F.E v₃ j j) = 0`!
*Proof:* Subtracting `hProd00/11` for `(v₁, v₂, v₃)` and `(v₂, v₁, -v₃)` expresses `2 i (A v₃ + E v₃)`
as `[A v₁, A v₂] + [E v₁, E v₂]` plus the diagonal commutator sum
`(B v₁ B v₂ᴴ - B v₂ B v₁ᴴ) + (B v₁ᴴ B v₂ - B v₂ᴴ B v₁)`, which cancels entrywise to `0` since
`B v₁, B v₂` are diagonal! Summing over the block-invariant subset `J` kills both commutators. -/
theorem r3_boundaryB1_case1_trace_zero {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hb1 : F.b v₁ = 0) (hb2 : F.b v₂ = 0)
    (J : Finset M)
    (hInv : ∀ j ∈ J, ∀ k ∉ J,
      F.A v₁ j k = 0 ∧ F.A v₂ j k = 0 ∧ F.E v₁ j k = 0 ∧ F.E v₂ j k = 0) :
    ∑ j ∈ J, (F.A v₃ j j + F.E v₃ j j) = 0 := by
  have hONB' : IsOrientedONB v₂ v₁ (-v₃) := isOrientedONB_swap_neg hONB
  have hP00 := F.hProd00 v₁ v₂ v₃ hONB
  have hP00' := F.hProd00 v₂ v₁ (-v₃) hONB'
  have hP11 := F.hProd11 v₁ v₂ v₃ hONB
  have hP11' := F.hProd11 v₂ v₁ (-v₃) hONB'
  have hAneg : F.A (-v₃) = -F.A v₃ := map_neg F.A v₃
  have hEneg : F.E (-v₃) = -F.E v₃ := map_neg F.E v₃
  rw [hAneg, smul_neg] at hP00'
  rw [hEneg, smul_neg] at hP11'
  have hB1 : F.B v₁ = Matrix.diagonal (F.DB v₁) := by rw [F.hB v₁, hb1, zero_smul, add_zero]
  have hB2 : F.B v₂ = Matrix.diagonal (F.DB v₂) := by rw [F.hB v₂, hb2, zero_smul, add_zero]
  have hBcancel : ∀ j : M,
      ((F.B v₁ * (F.B v₂)ᴴ) j j - (F.B v₂ * (F.B v₁)ᴴ) j j) +
      (((F.B v₁)ᴴ * F.B v₂) j j - ((F.B v₂)ᴴ * F.B v₁) j j) = 0 := by
    intro j
    rw [hB1, hB2]
    have hDiagH : ∀ d : M → ℂ, (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun m => star (d m)) := by
      intro d; ext r c; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : c = r
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hDiagH, hDiagH]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ↓reduceIte]
    ring
  -- Commutator trace vanishes on any block-invariant `J : Finset M`:
  have hCommTr : ∀ (X Y : CMatrix M M),
      X.IsHermitian → Y.IsHermitian →
      (∀ j ∈ J, ∀ k ∉ J, X j k = 0 ∧ Y j k = 0) →
      ∑ j ∈ J, ((X * Y) j j - (Y * X) j j) = 0 := by
    intro X Y hXh hYh hXY
    have hSplit : ∀ j ∈ J, (X * Y) j j = ∑ k ∈ J, X j k * Y k j := by
      intro j hj
      simp only [Matrix.mul_apply]
      symm
      refine Finset.sum_subset (Finset.subset_univ J) fun k _ hk => ?_
      rw [(hXY j hj k hk).1, zero_mul]
    have hSplit' : ∀ j ∈ J, (Y * X) j j = ∑ k ∈ J, Y j k * X k j := by
      intro j hj
      simp only [Matrix.mul_apply]
      symm
      refine Finset.sum_subset (Finset.subset_univ J) fun k _ hk => ?_
      rw [(hXY j hj k hk).2, zero_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hSplit, Finset.sum_congr rfl hSplit']
    rw [Finset.sum_comm (s := J) (t := J) (f := fun j k => Y j k * X k j)]
    have hEq : ∑ j ∈ J, ∑ k ∈ J, X j k * Y k j = ∑ k ∈ J, ∑ j ∈ J, Y j k * X k j :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hEq, sub_self]
  have h2I : (2 : ℂ) * Complex.I * ∑ j ∈ J, (F.A v₃ j j + F.E v₃ j j) = 0 := by
    rw [Finset.mul_sum]
    have hTerm : ∀ j ∈ J,
        (2 : ℂ) * Complex.I * (F.A v₃ j j + F.E v₃ j j) =
        ((F.A v₁ * F.A v₂) j j - (F.A v₂ * F.A v₁) j j) +
        ((F.E v₁ * F.E v₂) j j - (F.E v₂ * F.E v₁) j j) := by
      intro j _
      have ha1 := congrFun (congrFun hP00 j) j
      have ha2 := congrFun (congrFun hP00' j) j
      have he1 := congrFun (congrFun hP11 j) j
      have he2 := congrFun (congrFun hP11' j) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at ha1 ha2 he1 he2
      linear_combination -(ha1 - ha2) - (he1 - he2) + hBcancel j
    rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib,
      hCommTr (F.A v₁) (F.A v₂) (F.A_herm v₁) (F.A_herm v₂) (fun j hj k hk => ⟨(hInv j hj k hk).1, (hInv j hj k hk).2.1⟩),
      hCommTr (F.E v₁) (F.E v₂) (F.E_herm v₁) (F.E_herm v₂) (fun j hj k hk => ⟨(hInv j hj k hk).2.2.1, (hInv j hj k hk).2.2.2⟩),
      add_zero]
  have h2Ine : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact (mul_eq_zero.mp h2I).resolve_left h2Ine

/-- **Target 3 (Boundary B1, Part 4 — Unbalanced Involution & `K_3` Trace Kill on `R3BlockFamily` Case 1):**
Immediate corollary of `r3_boundaryB1_case1_trace_zero`: if `F.A v₃` and `F.E v₃` agree on a
`U₁, U₂`-invariant component `J` with an involution `M₀` (`F.A v₃ j j = M₀ j j` and `F.E v₃ j j = M₀ j j`
for all `j ∈ J`), then `∑ j ∈ J, M₀ j j = 0`, immediately killing `K_3` (`Tr(M₀) = ±1 ≠ 0`) and EVERY
unbalanced involution (`r_+ ≠ r_-`, every odd `|J|`)! -/
theorem r3_boundaryB1_case1_trace_kills_unbalanced {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hb1 : F.b v₁ = 0) (hb2 : F.b v₂ = 0)
    (J : Finset M)
    (hInv : ∀ j ∈ J, ∀ k ∉ J,
      F.A v₁ j k = 0 ∧ F.A v₂ j k = 0 ∧ F.E v₁ j k = 0 ∧ F.E v₂ j k = 0)
    (M₀ : CMatrix M M)
    (hAM : ∀ j ∈ J, F.A v₃ j j = M₀ j j)
    (hEM : ∀ j ∈ J, F.E v₃ j j = M₀ j j)
    (hTrNe : ∑ j ∈ J, M₀ j j ≠ 0) :
    False := by
  have h0 := r3_boundaryB1_case1_trace_zero F v₁ v₂ v₃ hONB hb1 hb2 J hInv
  have h2 : (2 : ℂ) * ∑ j ∈ J, M₀ j j = 0 := by
    rw [Finset.mul_sum]
    rw [← h0]
    refine Finset.sum_congr rfl fun j hj => by rw [hAM j hj, hEM j hj]; ring
  exact hTrNe ((mul_eq_zero.mp h2).resolve_left (by norm_num))

end B2R3BoundaryB1Bridge

/-! ### Section 4: `B2R3` Boundary B2 Bridge (Class-D Multi-Generator Left Unitary Lock & Return to `B2R3`) -/

section B2R3BoundaryB2Bridge

/-- **Target 3 (Boundary B2, Case 1 — `|J| ≥ 3` Kill for Class-D Left Unitary `V_g` at `c ≠ 0`):**
For any Class-D gate `g = (I_A ⊗ V_g) g_0` whose adjoint literal population `D_k(g^*)` has orthogonal
rank-2 form (`γ = 0 < 1`) on a connected component `J` of size `|J| ≥ 3` with `M_g|_J = Gtilde`,
`population_kernel_kill_ge3_fullM` kills it unconditionally (for ALL `d`, including `d ≥ 6`). -/
theorem classD_leftUnitary_kill_ge3_component {M J : Type*}
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    (HJ : CMatrix J J) (hConn : IsConnectedGraph HJ) (hCard : 3 ≤ Fintype.card J)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (HJ + Matrix.diagonal Δ'))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hG_off : ∃ i j : J, i ≠ j ∧ Gtilde i j ≠ 0)
    (V : CMatrix M J) (hIso : Vᴴ * V = 1)
    (d : M → J → ℝ) (c : M → ℝ)
    (hPop : ∀ k : M,
      let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
      let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
      twoSliceBlock (Pp.mulVec (Vᴴ.mulVec (coordVec k)))
        (Pm.mulVec (Vᴴ.mulVec (coordVec k))) 0 =
        Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde) :
    False :=
  population_kernel_kill_ge3_fullM HJ hConn hCard Δ' δ hδ Gtilde hG_eq hG_herm hG_sq hG_off
    V hIso 0 (by simp) d c hPop

/-- Helper: For a `2×2` Hermitian involution `M` with nonzero `(0, 1)` entry, its `+1` and `-1` unit
eigenvectors `u, z` satisfy `u 0 * star (u 1) = (1/2) * M 0 1` and `z 0 * star (z 1) = -(1/2) * M 0 1`. -/
lemma qubit_involution_eigenvector_offdiag
    (M : CMatrix Qubit Qubit) (hMh : M.IsHermitian) (hM2 : M * M = 1) (hOff : M 0 1 ≠ 0)
    (v : Qubit → ℂ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hNorm : ∑ a : Qubit, Complex.normSq (v a) = 1)
    (hEig : M.mulVec v = (s : ℂ) • v) :
    v 0 * star (v 1) = ((s / 2 : ℝ) : ℂ) * M 0 1 := by
  have h10 : M 1 0 = star (M 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hMh.eq 1) 0).symm
  have hM00_re : star (M 0 0) = M 0 0 := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hMh.eq 0) 0)
  have hM11_re : star (M 1 1) = M 1 1 := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hMh.eq 1) 1)
  -- `(M * M) 0 1 = (M 0 0 + M 1 1) * M 0 1 = 0`, so `M 1 1 = -M 0 0`!
  have hTr0 : M 0 0 + M 1 1 = 0 := by
    have h01 := congrFun (congrFun hM2 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (0 : Qubit) ≠ 1)] at h01
    have hFac : (M 0 0 + M 1 1) * M 0 1 = 0 := by linear_combination h01
    exact (mul_eq_zero.mp hFac).resolve_right hOff
  have hM11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right hTr0
  -- `(M * M) 0 0 = M 0 0^2 + M 0 1 * star (M 0 1) = 1`:
  have hDet : M 0 0 * M 0 0 + M 0 1 * star (M 0 1) = 1 := by
    have h00 := congrFun (congrFun hM2 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, h10] at h00
    exact h00
  -- From `M.mulVec v = s • v`:
  -- Eq 0: `M 0 0 * v 0 + M 0 1 * v 1 = s * v 0`
  -- Eq 1: `star (M 0 1) * v 0 - M 0 0 * v 1 = s * v 1`
  have hE0 := congrFun hEig 0
  have hE1 := congrFun hEig 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, h10, hM11] at hE0 hE1
  -- Multiply `hE0` by `star (v 0)` and conjugate of `hE1` by `v 1`!
  -- Better: `M 0 1 * |v 1|^2 = (s - M 0 0) * v 0 * star (v 1)` and
  -- `M 0 1 * |v 0|^2 = (s + M 0 0) * v 0 * star (v 1)` (from taking `star` of `hE1` multiplied by `v 0`)!
  have h1 : M 0 1 * ((Complex.normSq (v 1) : ℝ) : ℂ) = ((s : ℂ) - M 0 0) * (v 0 * star (v 1)) := by
    have hN1 : v 1 * star (v 1) = ((Complex.normSq (v 1) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [← hN1]
    linear_combination star (v 1) * hE0
  have h2 : M 0 1 * ((Complex.normSq (v 0) : ℝ) : ℂ) = ((s : ℂ) + M 0 0) * (v 0 * star (v 1)) := by
    have hN0 : v 0 * star (v 0) = ((Complex.normSq (v 0) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    have hE1s : M 0 1 * star (v 0) - M 0 0 * star (v 1) = (s : ℂ) * star (v 1) := by
      have hS := congrArg star hE1
      simp only [star_add, star_mul', star_neg, hM00_re, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_conj] at hS ⊢
      linear_combination hS
    rw [← hN0]
    linear_combination v 0 * hE1s
  -- Add `h1` and `h2`! `M 0 1 * (|v 0|^2 + |v 1|^2) = 2 * s * (v 0 * star (v 1))`!
  have hSumN : ((Complex.normSq (v 0) : ℝ) : ℂ) + ((Complex.normSq (v 1) : ℝ) : ℂ) = 1 := by
    have hR : Complex.normSq (v 0) + Complex.normSq (v 1) = 1 := by
      simpa [Fin.sum_univ_two] using hNorm
    exact_mod_cast hR
  have hAdd : (2 : ℂ) * (s : ℂ) * (v 0 * star (v 1)) = M 0 1 := by
    linear_combination -(h1 + h2) + M 0 1 * hSumN
  have hs2 : (s : ℂ) * ((s / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rcases hs with rfl | rfl <;> norm_num
  have hMul : ((s / 2 : ℝ) : ℂ) * ((2 : ℂ) * (s : ℂ)) = 1 := by
    linear_combination 2 * hs2
  calc v 0 * star (v 1)
      = (((s / 2 : ℝ) : ℂ) * ((2 : ℂ) * (s : ℂ))) * (v 0 * star (v 1)) := by rw [hMul, one_mul]
    _ = ((s / 2 : ℝ) : ℂ) * ((2 : ℂ) * (s : ℂ) * (v 0 * star (v 1))) := by ring
    _ = ((s / 2 : ℝ) : ℂ) * M 0 1 := by rw [hAdd]

/-- **Target 3 (Boundary B2, Case 2 — Exact Single-Component Lock on Arbitrary `d = 2|ι|` incl. `d ≥ 6`):**
On `M = ι × Qubit` with disjoint 2-vertex `H`-components (`H (r1, a1) (r2, a2) = 0` for `r1 ≠ r2`,
and `H (r, 0) (r, 1) ≠ 0` for all `r`), suppose `M_g = diag(dM) + c • H` (`c ≠ 0`) is a Hermitian
involution (`M_g^2 = 1`) and `u, z : ι × Qubit → ℂ` are unit `+1`/`-1` eigenvectors of `M_g`
(representing `V_g |k⟩` and `V_g |W^* k⟩`) whose rank-2 population `D = |u⟩⟨u| + |z⟩⟨z|` lies in
`L = D_M ⊕ ℝ H` (`D = diag(dD) + cD • H`).
Then BOTH `u` AND `z` are supported **EXCLUSIVELY in ONE SINGLE 2-vertex component `r₀ : ι`**!
(Works uniformly for ALL finite `ι`, including `d = 4, 6, 8, ...` — matches exact SymPy `Suite 3B`!) -/
theorem classD_leftUnitary_pair_component_lock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : CMatrix (ι × Qubit) (ι × Qubit))
    (hH_herm : H.IsHermitian)
    (hH_block : ∀ r1 r2 : ι, r1 ≠ r2 → ∀ a1 a2 : Qubit, H (r1, a1) (r2, a2) = 0)
    (hH_edge : ∀ r : ι, H (r, 0) (r, 1) ≠ 0)
    (dM : ι × Qubit → ℝ) (c : ℝ) (hc : c ≠ 0)
    (Mg : CMatrix (ι × Qubit) (ι × Qubit))
    (hMg_eq : Mg = Matrix.diagonal (fun m => (dM m : ℂ)) + (c : ℂ) • H)
    (hMg_sq : Mg * Mg = 1)
    (u z : ι × Qubit → ℂ)
    (hu_norm : ∑ m : ι × Qubit, Complex.normSq (u m) = 1)
    (hz_norm : ∑ m : ι × Qubit, Complex.normSq (z m) = 1)
    (hu_eig : Mg.mulVec u = u)
    (hz_eig : Mg.mulVec z = -z)
    (dD : ι × Qubit → ℝ) (cD : ℝ)
    (hPop : ketBra u u + ketBra z z = Matrix.diagonal (fun m => (dD m : ℂ)) + (cD : ℂ) • H) :
    ∃ r₀ : ι, ∀ r : ι, r ≠ r₀ → ∀ a : Qubit, u (r, a) = 0 ∧ z (r, a) = 0 := by
  have hMg_herm : Mg.IsHermitian := by
    rw [hMg_eq]
    refine Matrix.IsHermitian.add ?_ ?_
    · ext x y; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : y = x
      · subst h; simp
      · simp [h, Ne.symm h]
    · ext x y
      have hHxy := congrFun (congrFun hH_herm.eq x) y
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul'] at hHxy ⊢
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hHxy]
  have hMg_block : ∀ r1 r2 : ι, r1 ≠ r2 → ∀ a1 a2 : Qubit, Mg (r1, a1) (r2, a2) = 0 := by
    intro r1 r2 hr a1 a2
    have hNe : (r1, a1) ≠ (r2, a2) := fun h => hr (congrArg Prod.fst h)
    rw [hMg_eq]; simp [Matrix.add_apply, hNe, hH_block r1 r2 hr a1 a2]
  -- Define block `2×2` matrices `Mg_r` and block vectors `u_r, z_r`:
  let Mgr : ι → CMatrix Qubit Qubit := fun r a b => Mg (r, a) (r, b)
  let ur : ι → (Qubit → ℂ) := fun r a => u (r, a)
  let zr : ι → (Qubit → ℂ) := fun r a => z (r, a)
  have hMgr_herm : ∀ r, (Mgr r).IsHermitian := fun r => by
    ext a b
    have h := congrFun (congrFun hMg_herm.eq (r, a)) (r, b)
    simpa [Mgr, Matrix.conjTranspose_apply] using h
  have hMgr_sq : ∀ r, Mgr r * Mgr r = 1 := fun r => by
    ext a b
    have h := congrFun (congrFun hMg_sq (r, a)) (r, b)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single r] at h
    · simpa [Mgr, Matrix.mul_apply, Matrix.one_apply] using h
    · intro r' _ hr'; refine Finset.sum_eq_zero fun c' _ => by rw [hMg_block r r' hr'.symm a c', zero_mul]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  have hur_eig : ∀ r, (Mgr r).mulVec (ur r) = ur r := fun r => by
    ext a
    have h := congrFun hu_eig (r, a)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single r] at h
    · simpa [Mgr, ur, Matrix.mulVec, dotProduct] using h
    · intro r' _ hr'; refine Finset.sum_eq_zero fun c' _ => by rw [hMg_block r r' hr'.symm a c', zero_mul]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  have hzr_eig : ∀ r, (Mgr r).mulVec (zr r) = -zr r := fun r => by
    ext a
    have h := congrFun hz_eig (r, a)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.neg_apply] at h
    rw [Finset.sum_eq_single r] at h
    · simpa [Mgr, zr, Matrix.mulVec, dotProduct, Pi.neg_apply] using h
    · intro r' _ hr'; refine Finset.sum_eq_zero fun c' _ => by rw [hMg_block r r' hr'.symm a c', zero_mul]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  -- Blockwise orthogonality `⟨ur r, zr r⟩ = 0` (from `+1` vs `-1` eigenvalues of Hermitian `Mgr r`):
  have hOrth : ∀ r : ι, ∑ a : Qubit, star (ur r a) * zr r a = 0 := by
    intro r
    have h1 : ∑ a : Qubit, star (ur r a) * ((Mgr r).mulVec (zr r) a) =
        -(∑ a : Qubit, star (ur r a) * zr r a) := by
      rw [hzr_eig r, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => by simp
    have h2 : ∑ a : Qubit, star (ur r a) * ((Mgr r).mulVec (zr r) a) =
        ∑ a : Qubit, star (ur r a) * zr r a := by
      have hAdj : ∑ a : Qubit, star (ur r a) * ((Mgr r).mulVec (zr r) a) =
          ∑ b : Qubit, star ((Mgr r).mulVec (ur r) b) * zr r b := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, star_sum, star_mul', Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        have hSym : star (Mgr r b a) = Mgr r a b := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hMgr_herm r).eq a) b
        rw [hSym]; ring
      rw [hAdj, hur_eig r]
    have h0 : (2 : ℂ) * ∑ a : Qubit, star (ur r a) * zr r a = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  -- Block norms `Nu r := ∑ a, ‖ur r a‖^2`, `Nz r := ∑ a, ‖zr r a‖^2`:
  let Nu : ι → ℝ := fun r => ∑ a : Qubit, Complex.normSq (ur r a)
  let Nz : ι → ℝ := fun r => ∑ a : Qubit, Complex.normSq (zr r a)
  have hNu_nonneg : ∀ r, 0 ≤ Nu r := fun r => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hNz_nonneg : ∀ r, 0 ≤ Nz r := fun r => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  -- Cross-block Hilbert-Schmidt norm vanishes: `Nu r * Nu s + Nz r * Nz s = 0` for all `r ≠ s`!
  have hCross0 : ∀ r s : ι, r ≠ s → Nu r * Nu s = 0 ∧ Nz r * Nz s = 0 := by
    intro r s hrs
    have hEntry0 : ∀ a b : Qubit, ur r a * star (ur s b) + zr r a * star (zr s b) = 0 := by
      intro a b
      have h := congrFun (congrFun hPop (r, a)) (s, b)
      have hNe : (r, a) ≠ (s, b) := fun he => hrs (congrArg Prod.fst he)
      simpa [ketBra, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.diagonal_apply, hNe,
        hH_block r s hrs a b, ur, zr, Pi.star_apply] using h
    have hHS : ((Nu r * Nu s + Nz r * Nz s : ℝ) : ℂ) = 0 := by
      have hSum0 : ∑ a : Qubit, ∑ b : Qubit,
          (ur r a * star (ur s b) + zr r a * star (zr s b)) *
          star (ur r a * star (ur s b) + zr r a * star (zr s b)) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [hEntry0 a b, zero_mul]
      have hExpand : ∑ a : Qubit, ∑ b : Qubit,
            (ur r a * star (ur s b) + zr r a * star (zr s b)) *
            star (ur r a * star (ur s b) + zr r a * star (zr s b)) =
          ((Nu r : ℂ) * (Nu s : ℂ) + (Nz r : ℂ) * (Nz s : ℂ)) +
          (∑ a : Qubit, ur r a * star (zr r a)) * (∑ b : Qubit, star (ur s b) * zr s b) +
          (∑ a : Qubit, star (ur r a) * zr r a) * (∑ b : Qubit, ur s b * star (zr s b)) := by
        have hTerm : ∀ a b : Qubit,
            (ur r a * star (ur s b) + zr r a * star (zr s b)) *
            star (ur r a * star (ur s b) + zr r a * star (zr s b)) =
            ((Complex.normSq (ur r a) : ℝ) : ℂ) * ((Complex.normSq (ur s b) : ℝ) : ℂ) +
            ((Complex.normSq (zr r a) : ℝ) : ℂ) * ((Complex.normSq (zr s b) : ℝ) : ℂ) +
            (ur r a * star (zr r a)) * (star (ur s b) * zr s b) +
            (star (ur r a) * zr r a) * (ur s b * star (zr s b)) := by
          intro a b
          have hNS : ∀ w : ℂ, w * star w = ((Complex.normSq w : ℝ) : ℂ) := fun w => by
            rw [Complex.star_def, Complex.mul_conj]
          simp only [star_add, star_mul', star_star]
          rw [← hNS (ur r a), ← hNS (ur s b), ← hNS (zr r a), ← hNS (zr s b)]
          ring
        simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Nu, Nz]
        push_cast; ring
      rw [hExpand, hOrth s, hOrth r, mul_zero, zero_mul, add_zero, add_zero] at hSum0
      simpa using hSum0
    have hReal : Nu r * Nu s + Nz r * Nz s = 0 := by exact_mod_cast hHS
    have h1 : 0 ≤ Nu r * Nu s := mul_nonneg (hNu_nonneg r) (hNu_nonneg s)
    have h2 : 0 ≤ Nz r * Nz s := mul_nonneg (hNz_nonneg r) (hNz_nonneg s)
    exact ⟨by linarith, by linarith⟩
  -- Locate unique nonzero components `r_u` for `u` and `r_z` for `z`:
  have hNu_sum : ∑ r : ι, Nu r = 1 := by simpa [Nu, ur, Fintype.sum_prod_type] using hu_norm
  have hNz_sum : ∑ r : ι, Nz r = 1 := by simpa [Nz, zr, Fintype.sum_prod_type] using hz_norm
  have hExU : ∃ ru : ι, Nu ru ≠ 0 := by
    by_contra hAll; push_neg at hAll
    have : ∑ r : ι, Nu r = 0 := Finset.sum_eq_zero fun r _ => hAll r
    linarith
  have hExZ : ∃ rz : ι, Nz rz ≠ 0 := by
    by_contra hAll; push_neg at hAll
    have : ∑ r : ι, Nz r = 0 := Finset.sum_eq_zero fun r _ => hAll r
    linarith
  obtain ⟨ru, hru⟩ := hExU
  obtain ⟨rz, hrz⟩ := hExZ
  have hNu_zero : ∀ r : ι, r ≠ ru → Nu r = 0 := fun r hr =>
    (mul_eq_zero.mp (hCross0 r ru hr).1).resolve_right hru
  have hNz_zero : ∀ r : ι, r ≠ rz → Nz r = 0 := fun r hr =>
    (mul_eq_zero.mp (hCross0 r rz hr).2).resolve_right hrz
  have hNu_one : Nu ru = 1 := by
    rw [← hNu_sum]; symm
    exact Finset.sum_eq_single ru (fun r _ hr => hNu_zero r hr) (fun h => (h (Finset.mem_univ _)).elim)
  have hNz_one : Nz rz = 1 := by
    rw [← hNz_sum]; symm
    exact Finset.sum_eq_single rz (fun r _ hr => hNz_zero r hr) (fun h => (h (Finset.mem_univ _)).elim)
  have hu_zero_of_Nu : ∀ r : ι, Nu r = 0 → ∀ a : Qubit, u (r, a) = 0 := fun r h0 a =>
    Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp h0 a (Finset.mem_univ a))
  have hz_zero_of_Nz : ∀ r : ι, Nz r = 0 → ∀ a : Qubit, z (r, a) = 0 := fun r h0 a =>
    Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp h0 a (Finset.mem_univ a))
  -- Prove `ru = rz` via opposite off-diagonal signs `+c/2` vs `-c/2`!
  have hEqR : ru = rz := by
    by_contra hNeR
    have h01_ne : ∀ r : ι, (r, (0 : Qubit)) ≠ (r, (1 : Qubit)) := fun r h =>
      (by decide : (0 : Qubit) ≠ 1) (congrArg Prod.snd h)
    have hMgr_off : ∀ r : ι, Mgr r 0 1 = (c : ℂ) * H (r, 0) (r, 1) := fun r => by
      simp [Mgr, hMg_eq, Matrix.add_apply, h01_ne r]
    have hMgr_off_ne : ∀ r : ι, Mgr r 0 1 ≠ 0 := fun r => by
      rw [hMgr_off r]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) (hH_edge r)
    -- At `ru`: `z (ru, a) = 0`, so `D (ru, 0) (ru, 1) = u (ru, 0) * star (u (ru, 1)) = (c/2) * H (ru, 0) (ru, 1)`!
    have hUoff := qubit_involution_eigenvector_offdiag (Mgr ru) (hMgr_herm ru) (hMgr_sq ru)
      (hMgr_off_ne ru) (ur ru) 1 (Or.inl rfl) hNu_one (by simpa using hur_eig ru)
    have hD_ru := congrFun (congrFun hPop (ru, 0)) (ru, 1)
    have hz_ru0 : z (ru, 0) = 0 := hz_zero_of_Nz ru (hNz_zero ru hNeR) 0
    simp only [ketBra, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.diagonal_apply, h01_ne ru,
      ↓reduceIte, zero_add, hz_ru0, zero_mul, add_zero, Matrix.smul_apply, smul_eq_mul,
      Pi.star_apply] at hD_ru
    have hcD_pos : cD = c / 2 := by
      have hEq : ((cD : ℂ) - ((c / 2 : ℝ) : ℂ)) * H (ru, 0) (ru, 1) = 0 := by
        rw [hMgr_off ru] at hUoff
        rw [sub_mul, ← hD_ru]
        have hU' : u (ru, 0) * star (u (ru, 1)) = ((1 / 2 : ℝ) : ℂ) * ((c : ℂ) * H (ru, 0) (ru, 1)) := hUoff
        rw [hU']; push_cast; ring
      have hC : (cD : ℂ) = ((c / 2 : ℝ) : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right (hH_edge ru))
      exact_mod_cast hC
    -- At `rz`: `u (rz, a) = 0`, so `D (rz, 0) (rz, 1) = z (rz, 0) * star (z (rz, 1)) = -(c/2) * H (rz, 0) (rz, 1)`!
    have hZoff := qubit_involution_eigenvector_offdiag (Mgr rz) (hMgr_herm rz) (hMgr_sq rz)
      (hMgr_off_ne rz) (zr rz) (-1) (Or.inr rfl) hNz_one (by simpa using hzr_eig rz)
    have hD_rz := congrFun (congrFun hPop (rz, 0)) (rz, 1)
    have hu_rz0 : u (rz, 0) = 0 := hu_zero_of_Nu rz (hNu_zero rz (Ne.symm hNeR)) 0
    simp only [ketBra, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.diagonal_apply, h01_ne rz,
      ↓reduceIte, zero_add, hu_rz0, zero_mul, Matrix.smul_apply, smul_eq_mul, Pi.star_apply] at hD_rz
    have hcD_neg : cD = -(c / 2) := by
      have hEq : ((cD : ℂ) + ((c / 2 : ℝ) : ℂ)) * H (rz, 0) (rz, 1) = 0 := by
        rw [hMgr_off rz] at hZoff
        rw [add_mul, ← hD_rz]
        have hZ' : z (rz, 0) * star (z (rz, 1)) = ((-1 / 2 : ℝ) : ℂ) * ((c : ℂ) * H (rz, 0) (rz, 1)) := hZoff
        rw [hZ']; push_cast; ring
      have hC : (cD : ℂ) = ((-(c / 2) : ℝ) : ℂ) := by
        have h0 := (mul_eq_zero.mp hEq).resolve_right (hH_edge rz)
        push_cast at h0 ⊢; linear_combination h0
      exact_mod_cast hC
    exact hc (by linarith)
  refine ⟨ru, fun r hr a => ⟨hu_zero_of_Nu r (hNu_zero r hr) a, hz_zero_of_Nz r (hNz_zero r (hEqR ▸ hr)) a⟩⟩

/-- **Target 3 (Boundary B2, Case 3 — `c = 0` Diagonal `V_g Q_A V_g^*` Preserves Coordinate Eigenspaces & Forces Clique Support):**
When `V_g Q_A V_g^* = diag(d)` (`c = 0`) with `M_g^2 = 1`:
1. Every `d i ∈ {+1, -1}` (exact coordinate eigenspace preservation!);
2. Any `+1`-eigenvector `u` is supported in `{i | d i = 1}` and any `-1`-eigenvector `z` is supported
   in `{i | d i = -1}` (disjoint supports!);
3. Consequently, if `|u⟩⟨u| + |z⟩⟨z| = diag(dD) + cD • H ∈ L`, then EVERY distinct pair `i ≠ j` in
   `supp(u)` (and similarly in `supp(z)`) satisfies **`H i j ≠ 0`** (clique support inside a single
   connected component of `H`!)! -/
theorem classD_leftUnitary_diag_preserves_eigenspaces_and_clique {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M)
    (d : M → ℝ)
    (hSq : Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ)) = 1)
    (u z : M → ℂ)
    (hu : (Matrix.diagonal (fun i => (d i : ℂ))).mulVec u = u)
    (hz : (Matrix.diagonal (fun i => (d i : ℂ))).mulVec z = -z)
    (dD : M → ℝ) (cD : ℝ)
    (hPop : ketBra u u + ketBra z z = Matrix.diagonal (fun i => (dD i : ℂ)) + (cD : ℂ) • H) :
    (∀ i, d i = 1 ∨ d i = -1) ∧
    (∀ i, u i ≠ 0 → d i = 1) ∧
    (∀ i, z i ≠ 0 → d i = -1) ∧
    (∀ i j, i ≠ j → u i ≠ 0 → u j ≠ 0 → H i j ≠ 0) ∧
    (∀ i j, i ≠ j → z i ≠ 0 → z j ≠ 0 → H i j ≠ 0) := by
  have hdPM : ∀ i, d i = 1 ∨ d i = -1 := by
    intro i
    have h := congrFun (congrFun hSq i) i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ↓reduceIte, Matrix.one_apply_eq] at h
    have hR : d i * d i = 1 := by exact_mod_cast h
    have hF : (d i - 1) * (d i + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hF with h1 | h1 <;> [left; right] <;> linarith
  have hu_supp : ∀ i, u i ≠ 0 → d i = 1 := by
    intro i hui
    have h := congrFun hu i
    simp only [Matrix.mulVec_diagonal] at h
    have h0 : ((d i - 1 : ℝ) : ℂ) * u i = 0 := by push_cast; linear_combination h
    have hR : d i - 1 = 0 := by exact_mod_cast (mul_eq_zero.mp h0).resolve_right hui
    linarith
  have hz_supp : ∀ i, z i ≠ 0 → d i = -1 := by
    intro i hzi
    have h := congrFun hz i
    simp only [Matrix.mulVec_diagonal, Pi.neg_apply] at h
    have h0 : ((d i + 1 : ℝ) : ℂ) * z i = 0 := by push_cast; linear_combination h
    have hR : d i + 1 = 0 := by exact_mod_cast (mul_eq_zero.mp h0).resolve_right hzi
    linarith
  have hCliqueU : ∀ i j, i ≠ j → u i ≠ 0 → u j ≠ 0 → H i j ≠ 0 := by
    intro i j hij hui huj hHij
    have hzi : z i = 0 := by
      by_contra h
      have h1 := hu_supp i hui
      have h2 := hz_supp i h
      linarith
    have h := congrFun (congrFun hPop i) j
    simp only [ketBra, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.diagonal_apply, hij,
      ↓reduceIte, hzi, zero_mul, add_zero, Matrix.smul_apply, smul_eq_mul, hHij,
      mul_zero, Pi.star_apply] at h
    exact (mul_ne_zero hui (star_ne_zero.mpr huj)) h
  have hCliqueZ : ∀ i j, i ≠ j → z i ≠ 0 → z j ≠ 0 → H i j ≠ 0 := by
    intro i j hij hzi hzj hHij
    have hui : u i = 0 := by
      by_contra h
      have h1 := hu_supp i h
      have h2 := hz_supp i hzi
      linarith
    have h := congrFun (congrFun hPop i) j
    simp only [ketBra, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.diagonal_apply, hij,
      ↓reduceIte, zero_add, hui, zero_mul, Matrix.smul_apply, smul_eq_mul, hHij,
      mul_zero, Pi.star_apply] at h
    exact (mul_ne_zero hzi (star_ne_zero.mpr hzj)) h
  exact ⟨hdPM, hu_supp, hz_supp, hCliqueU, hCliqueZ⟩

/-- A multi-generator unitary `W` on `Whole M` is **component-monomial** relative to `comp : M → ι`
if there exists a bijection `π : ι ≃ ι` such that `W` maps each component `r` strictly into `π r`. -/
def IsCompMonomial {M ι : Type*} (comp : M → ι) (W : CMatrix (Whole M) (Whole M)) : Prop :=
  ∃ π : ι ≃ ι, ∀ (p1 p2 : Path) (m1 m2 : M), comp m1 ≠ π (comp m2) → W (p1, m1) (p2, m2) = 0

theorem isCompMonomial_one {M ι : Type*} [DecidableEq M] (comp : M → ι) :
    IsCompMonomial comp (1 : CMatrix (Whole M) (Whole M)) := by
  refine ⟨Equiv.refl ι, fun p1 p2 m1 m2 hNe => ?_⟩
  have hNe' : (p1, m1) ≠ (p2, m2) := fun h => hNe (congrArg comp (congrArg Prod.snd h))
  exact Matrix.one_apply_ne hNe'

theorem isCompMonomial_mul {M ι : Type*} [Fintype M] [DecidableEq M]
    (comp : M → ι) (W1 W2 : CMatrix (Whole M) (Whole M))
    (h1 : IsCompMonomial comp W1) (h2 : IsCompMonomial comp W2) :
    IsCompMonomial comp (W1 * W2) := by
  obtain ⟨π1, hπ1⟩ := h1
  obtain ⟨π2, hπ2⟩ := h2
  refine ⟨π2.trans π1, fun p1 p2 m1 m2 hNe => ?_⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : comp m = π2 (comp m2)
  · have h1' : comp m1 ≠ π1 (comp m) := by simpa [hm] using hNe
    rw [hπ1 p1 p m1 m h1', zero_mul]
  · rw [hπ2 p p2 m m2 hm, mul_zero]

/-- Arbitrary-depth `List.prod` closure of multi-generator component-monomial words on arbitrary `d = 2|B|`! -/
theorem isCompMonomial_list_prod {M ι : Type*} [Fintype M] [DecidableEq M]
    (comp : M → ι) (L : List (CMatrix (Whole M) (Whole M)))
    (hL : ∀ W ∈ L, IsCompMonomial comp W) :
    IsCompMonomial comp L.prod := by
  induction L with
  | nil => exact isCompMonomial_one comp
  | cons W Ws ih =>
    rw [List.prod_cons]
    exact isCompMonomial_mul comp W Ws.prod (hL W (by simp)) (ih fun X hX => hL X (by simp [hX]))

/-- **Target 3 (Boundary B2 — Universal Component-Pinching Multi-Component Lift to Arbitrary `d ≥ 6`):**
Via `partialTraceRight_eq_sum_componentPinch` from `HeadlineShadowGQuantumB2R3.lean`, for ANY
`W ∈ ctx.G` and ANY `H`-block partition `comp : Qubit × B → ι` (`∀ i j, comp i ≠ comp j → H i j = 0`),
if every component-pinched output `Φ_W(P_r ρM P_r)` is `IsPSDProductSum`, then the FULL output
`Φ_W(ρM)` is `IsPSDProductSum` (hence unconditionally PPT!) for **EVERY** PSD mediator state `ρM`
(including arbitrary cross-component coherences and Bell pairs across arbitrary `d = 2|B| ≥ 6`!). -/
theorem classD_componentPinch_sum_sep {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (comp : Qubit × B → ι)
    (hH_block : ∀ i j, comp i ≠ comp j → H i j = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B))
    (hCompSep : ∀ r : ι,
      IsPSDProductSum (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock comp r ρM) * Wᴴ))) :
    IsPSDProductSum (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ)) := by
  rw [partialTraceRight_eq_sum_componentPinch ctx H hKern comp hH_block W hW ρM]
  have hSumPSD : ∀ (s : Finset ι) (f : ι → CMatrix Path Path),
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
  exact hSumPSD Finset.univ _ (fun r _ => hCompSep r)

/-- **Target 3 (Boundary B2 — Return into `HeadlineShadowGQuantumB2R3.strictB2_r3_assembly_not_gie`):**
Packages `classD_componentPinch_sum_sep` directly into `StrictB2R3ClosedWord.classicalOrSep` and
invokes `strictB2_r3_assembly_not_gie` to discharge `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)`! -/
theorem classD_componentPinch_sum_not_gie {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (comp : Qubit × B → ι)
    (hH_block : ∀ i j, comp i ≠ comp j → H i j = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM.matrix) * Wᴴ))
    (hCompSep : ∀ (σ : Density (Qubit × B)) (r : ι),
      IsPSDProductSum (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock comp r σ.matrix) * Wᴴ))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply strictB2_r3_assembly_not_gie m ctx H W ρM hOut
  exact StrictB2R3ClosedWord.classicalOrSep fun σ =>
    classD_componentPinch_sum_sep ctx H hKern comp hH_block W hW σ.matrix (hCompSep σ)

end B2R3BoundaryB2Bridge

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FinalBridges
