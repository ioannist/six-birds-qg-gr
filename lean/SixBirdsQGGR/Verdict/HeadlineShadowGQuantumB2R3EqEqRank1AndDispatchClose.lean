import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqActiveWordClose

/-!
# Upstream Gauge-Invariant `EQ_EQ` Dispatcher Bridge (Zero `hEqCtx`), Causal Bloch-Cone PSD Kill,
Generalized `D * g` `A₀`-Amplification, and `rk = 0` Order-Preserving / Mixed-Axis Closures
for `V2.V.ROWS.Q.3.EQ_EQ`

**Wave:** `WAVE-20261202C-EQEQ-DISPATCHER-AND-RANK1-EQUATORIAL-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.3.EQ_EQ`
**Route:** `ROUTE-EQEQ-LITERAL-PREFIX-CLOCK-FIBRE-RIGIDITY`
**Strict Additive Child of Frozen Module #191:**
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqActiveWordClose` (zero frozen edits).

## Architecture (Arbitrary Finite Nonempty `B`, ZERO `PosDef`, ZERO `hEqCtx`, ZERO Canonical-Arm Assumption)

1. **Section 1 — Upstream Gauge-Invariant `EQ_EQ` Dispatcher Bridge (Eliminates `hEqCtx`!):**
   - `UpstreamEqEqChart ctx`: Bare gauge-invariant upstream B2R3 `Le2` rank-3 equatorial chart
     predicate (`¬ IsDiagonalB1 ctx`, `hLe2`, `Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3`,
     `(1 : QMat) ∈ sliceSubspaceA_r3 ctx.ω.matrix`, `(1 : QMat) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix`).
   - `eqEq_context_of_upstream_chart`: Constructively invokes `r3_exists_indefinite_kernel_frame`
     to produce local unitaries `(UA, UB)` and `EquatorialMatchingContext ctx'` for
     `ctx' = ctxConjLocalAB_r3 ctx UA UB hUA hUB`, preserving literal `wordLetters'`,
     `temporalLetters'`, `sharedTemporalOp`, exact reached comparison `K' ⊗ₖ diag(f)`,
     matter-factoring `V' ⊗ₖ U`, and PPT back-transport (`partialTranspose_conj_local_posSemidef`).
   - `quantum_strict_b2_r3_eq_eq_matter_factoring_all_bus_dispatcher_not_gie`: **ZERO-`hEqCtx`**,
     **ZERO-`hCert`**, **ZERO-`PosDef`** arbitrary-bus (`|B| ≥ 1`) matter-factoring exclusion at
     exact `1 / 100, 1 / 1000`!

2. **Section 2 — Causal Bloch-Cone Equatorial PSD Kill (Closes `rk = 1` Causal Words for ALL Clocks!):**
   - `equatorialProj1_posSemidef_of_causal_pos` & `equatorialProj1_neg_posSemidef_of_causal_neg`:
     Elementary completion-of-the-square PSD proof for `c₀² ≥ c₁² + c₂²`.
   - `false_of_causal_bloch_cone_tensor_one_A` & `false_of_causal_bloch_cone_tensor_one_B`:
     Any Hermitian `A` with `A ⊗ₖ 1 ∈ orbitEffectSpan ctx` (or `1 ⊗ₖ M ∈ orbitEffectSpan ctx`),
     `eqCoord1 A 0 ≠ 0`, and `(eqCoord1 A 0)^2 ≥ (eqCoord1 A 1)^2 + (eqCoord1 A 2)^2` yields `False`
     via frozen `false_of_equatorial_psd_in_orbitPlusPerp` (ZERO `PosDef`, ALL clock axes!).
   - `false_of_alice_order_causal_all_clocks` & `false_of_bob_order_causal_all_clocks`: Direct
     specialization closing `rk = 1` causal order-mixing gates (e.g., `F12b`/`W3`) unconditionally!

3. **Section 3 — Generalized `D * g` `A₀`-Amplification (Closes Spacelike `rk = 1` Equatorial Words!):**
   - `aliceOrderObsContract` & `bobOrderObsContract`: Observable-parameterized order contractions
     `M_c^X(g; A₀)` and `N_c^X(h; B₀)`.
   - `alice_dg_obs_diff_tensor_one_mem_orbitEffectSpan` & `bob_dg_obs_diff_tensor_one_mem_orbitEffectSpan`:
     Proves `(M_1^X(g; U_Aᴴ * A₀ * U_A) - M_1^X(g; A₀)) ⊗ₖ 1 ∈ orbitEffectSpan ctx` (both `reHerm`
     and `imHerm`) for EVERY admitted Alice gate `g`, EVERY Hermitian `A₀`, and EVERY `X ∈ Ker_T`
     (and exact Bob mirror!).
   - `alice_dg_axis_obs_pullback_mem_orbitEffectSpan` & `bob_dg_axis_obs_pullback_mem_orbitEffectSpan`:
     Whenever `U_Aᴴ * A₀ * U_A = A₀` (e.g., the Bloch axis `A_*` of `U_A`),
     `M_1^X(g; A₀) ⊗ₖ conjDiff U_B B₀ ∈ orbitEffectSpan ctx` (and exact Bob mirror!).
   - `false_of_alice_dg_obs_amp_causal_all_clocks` & `false_of_bob_dg_obs_amp_causal_all_clocks`:
     Discharges spacelike `rk = 1` equatorial-clock words (e.g., `W5`) directly into Section 2!

4. **Section 4 — `rk = 0` Order-Preserving, Off-Phase Population Gram & Mixed-Axis Clock Closures + ZERO-`hEqCtx` Master:**
   - `cross_order_off_phase_zero_of_non_equatorial_clockA` & `..._clockB`: Non-equatorial clock on
     Alice (resp. Bob) blocks ALL cross-order off-phase Alice (resp. Bob) Heisenberg blocks!
   - `order_preserving_alice_inactive_of_cross_order_H_non_z_norm` & `..._bob_...` (plus `False`
     corollaries): Under cross-order `H` and non-Z-normalizing clock, EVERY order-preserving gate is
     inactive (`HasDiagonalMediatorOrbit`), unconditionally excluding active `rk = 0` order-preserving gates!
   - `false_of_localA_off_phase_pop_gram_ne_zero`, `false_of_localA_adj_off_phase_pop_gram_ne_zero`,
     and Bob mirrors: Closes forward/adjoint single-letter off-phase population couplings (`W1, W2, W4, W6, W7`)!
   - `Rank1DispatchRigidityExit`, `eqeq_rank1_dispatch_rigidity`, and ZERO-`hEqCtx` master consumer
     `quantum_strict_b2_r3_eq_eq_dispatcher_master_not_gie` directly at exact `1 / 100, 1 / 1000`!
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqRank1AndDispatchClose

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll HeadlineShadowGQuantumB2R3EqEqSignFiber
open HeadlineShadowGQuantumB2R3EqEqZControl
open HeadlineShadowGQuantumB2R3EqEqConeDichotomy HeadlineShadowGQuantumB2R3EqEqFibreElim
open HeadlineShadowGQuantumB2R3EqEqObsGramian HeadlineShadowGQuantumB2R3EqEqMomentSep
open HeadlineShadowGQuantumB2R3EqEqQuotientCert
open HeadlineShadowGQuantumB2R3EqEqPrefixFibreRigidity
open HeadlineShadowGQuantumB2R3EqEqActiveWordClose

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

/-! ## Section 1: Upstream Gauge-Invariant `EQ_EQ` Dispatcher Bridge (ZERO `hEqCtx`!) -/

/-- **Bare Gauge-Invariant Upstream `EQ_EQ` Dispatcher Chart (`UpstreamEqEqChart`):**
Captures the exact upstream B2R3 `Le2` rank-3 equatorial-equatorial chart WITHOUT assuming
coordinate-aligned `EquatorialMatchingContext ctx` (`Y 0 0 = Y 1 1`), WITHOUT naming `H`,
and WITHOUT supplying `UA, UB`!
The single gauge-invariant condition `(1 : QMat) ∈ sliceSubspaceA_r3 ctx.ω.matrix` characterizes
`lamA = -1` (equatorial slice) identically across all local-unitary frames! -/
structure UpstreamEqEqChart {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) : Prop where
  notB1 : ¬ IsDiagonalB1 ctx
  le2 : ∀ (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian),
    (∀ i, H i i = 0) → H ≠ 0 →
    (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0) →
    ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2
  rank3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3
  idMemA : (1 : QMat) ∈ sliceSubspaceA_r3 ctx.ω.matrix
  idMemB : (1 : QMat) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix

private lemma sharedTemporalOp_conjLocalAB {B : Type} [Fintype B] [DecidableEq B]
    (LA LB : Qubit → QMat) (UA UB : QMat) :
    ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
      sharedTemporalOp (B := B) LA LB *
      ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))ᴴ =
    sharedTemporalOp (B := B) (fun c => UA * LA c * UAᴴ) (fun c => UB * LB c * UBᴴ) := by
  simp only [sharedTemporalOp, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private lemma reachedOrderReflection_conjLocalAB {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (UA UB : QMat)
    (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (K : PMat) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = K ⊗ₖ Matrix.diagonal f) :
    let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
    reachedOrderReflection ctx' *
        (ctx'.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      ((UA ⊗ₖ UB) * K * (UA ⊗ₖ UB)ᴴ) ⊗ₖ Matrix.diagonal f := by
  intro ctx'
  let U : PMat := UA ⊗ₖ UB
  let V : Gate B := U ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  have hUl : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA.1, hUB.1,
      Matrix.one_kronecker_one]
  have hUr : U * Uᴴ = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA.2, hUB.2,
      Matrix.one_kronecker_one]
  have hVl : Vᴴ * V = 1 := by
    simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hUl, Matrix.one_mul, Matrix.one_kronecker_one]
  have hZ : outputOrderSign (M := Bus B) Prod.fst =
      (1 : PMat) ⊗ₖ Matrix.diagonal (physicalSign (B := B)) := by
    ext ⟨p, i⟩ ⟨q, j⟩
    by_cases hp : p = q <;> by_cases hi : i = j <;>
      simp [outputOrderSign, physicalSign, Matrix.kroneckerMap_apply, hp, hi]
  have hVcommZ : Vᴴ * outputOrderSign (M := Bus B) Prod.fst * V =
      outputOrderSign (M := Bus B) Prod.fst := by
    rw [hZ]
    simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hUl]
  have hJ' : reachedOrderReflection ctx' = V * reachedOrderReflection ctx * Vᴴ := by
    change (V * ctx.T * Vᴴ)ᴴ * outputOrderSign (M := Bus B) Prod.fst * (V * ctx.T * Vᴴ) =
      V * (ctx.Tᴴ * outputOrderSign (M := Bus B) Prod.fst * ctx.T) * Vᴴ
    calc (V * ctx.T * Vᴴ)ᴴ * outputOrderSign (M := Bus B) Prod.fst * (V * ctx.T * Vᴴ)
        = V * ctx.Tᴴ * (Vᴴ * outputOrderSign (M := Bus B) Prod.fst * V) * ctx.T * Vᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = V * (ctx.Tᴴ * outputOrderSign (M := Bus B) Prod.fst * ctx.T) * Vᴴ := by
            rw [hVcommZ]; simp only [Matrix.mul_assoc]
  have hω' : ctx'.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) =
      V * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Vᴴ := by
    change (U * ctx.ω.matrix * Uᴴ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) = _
    simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hJ', hω']
  calc (V * reachedOrderReflection ctx * Vᴴ) *
          (V * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Vᴴ)
      = V * reachedOrderReflection ctx * (Vᴴ * V) *
          (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Vᴴ := by
          simp only [Matrix.mul_assoc]
    _ = V * (reachedOrderReflection ctx *
          (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * Vᴴ := by
          rw [hVl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = V * (K ⊗ₖ Matrix.diagonal f) * Vᴴ := by rw [hCompare]
    _ = (U * K * Uᴴ) ⊗ₖ Matrix.diagonal f := by
          simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **CONSTRUCTIVE UPSTREAM DISPATCHER BRIDGE (`eqEq_context_of_upstream_chart`):**
From the bare gauge-invariant `UpstreamEqEqChart ctx` predicate (NO `EquatorialMatchingContext`
input, NO `H`, NO `UA/UB`!), constructively builds local unitaries `(UA, UB)` and
`EquatorialMatchingContext ctx'` for `ctx' = ctxConjLocalAB_r3 ctx UA UB hUA hUB`, together with
literal conjugated `wordLetters'`, `temporalLetters'`, `sharedTemporalOp`, and PPT back-transport! -/
theorem eqEq_context_of_upstream_chart {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hChart : UpstreamEqEqChart ctx)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hW : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hD : ∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G)
    (hT_word : localCircuit wordLetters = ctx.T)
    (hD_word : localCircuit temporalLetters = sharedTemporalOp (B := B) ctx.LA ctx.LB) :
    ∃ (UA UB : QMat) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1)
      (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1),
      let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
      let wordLetters' := wordLetters.map (localLetterConjAB UA UB)
      let temporalLetters' := temporalLetters.map (localLetterConjAB UA UB)
      ∃ _ : EquatorialMatchingContext ctx',
        (∀ l ∈ wordLetters', l.toMatrix ∈ ctx'.G) ∧
        (∀ l ∈ temporalLetters', l.toMatrix ∈ ctx'.G) ∧
        localCircuit wordLetters' = ctx'.T ∧
        localCircuit temporalLetters' = sharedTemporalOp (B := B) ctx'.LA ctx'.LB ∧
        (∀ ρ : CMatrix (Bus B) (Bus B),
          (Classification.partialTranspose (partialTraceRight
            (localCircuit wordLetters' * (ctx'.ω.matrix ⊗ₖ ρ) *
              (localCircuit wordLetters')ᴴ))).PosSemidef →
          (Classification.partialTranspose (partialTraceRight
            (localCircuit wordLetters * (ctx.ω.matrix ⊗ₖ ρ) *
              (localCircuit wordLetters)ᴴ))).PosSemidef) := by
  obtain ⟨H, hH, hDiag, hNe, _, hKern, _⟩ := (quantum_shadow_dichotomy ctx).resolve_left hChart.notB1
  have hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2 :=
    hChart.le2 H hH hDiag hNe hKern
  obtain ⟨UA, UB, hUA, hUB, lamA, lamB, _, _, _, _, hSliceA, hSliceB⟩ :=
    r3_exists_indefinite_kernel_frame ctx hChart.rank3
  let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
  have hProps := ctxConjLocalAB_r3_props ctx UA UB hUA hUB
  -- `1 ∈ sliceSubspaceA_r3 ctx.ω.matrix` forces `lamA = -1`!
  have h1A' : (1 : QMat) ∈ sliceSubspaceA_r3 ctx'.ω.matrix := by
    rw [hProps.2.2.2.1 1, Matrix.mul_one, hUA.1]
    exact hChart.idMemA
  have hLamA : lamA = -1 := by
    have h0 := (hSliceA 1).mp h1A'
    simp only [Matrix.one_apply_eq] at h0
    have hRe := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, mul_one, Complex.zero_re] at hRe
    linarith
  have h1B' : (1 : QMat) ∈ sliceSubspaceA_r3 ctx'.swap.ω.matrix := by
    rw [hProps.2.2.2.2.1 1, Matrix.mul_one, hUB.1]
    exact hChart.idMemB
  have hLamB : lamB = -1 := by
    have h0 := (hSliceB 1).mp h1B'
    simp only [Matrix.one_apply_eq] at h0
    have hRe := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, mul_one, Complex.zero_re] at hRe
    linarith
  have hEqCtx' : EquatorialMatchingContext ctx' :=
    { H := H
      hermitian := hH
      diagonal_zero := hDiag
      nonzero := hNe
      kernel := fun X => (hProps.1 X).trans (hKern X)
      small := hSmall
      sliceA := fun Y => (hSliceA Y).trans (by
        rw [hLamA]; simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
        exact ⟨fun h0 => by linear_combination h0, fun h0 => by linear_combination h0⟩)
      sliceB := fun Z => (hSliceB Z).trans (by
        rw [hLamB]; simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
        exact ⟨fun h0 => by linear_combination h0, fun h0 => by linear_combination h0⟩) }
  obtain ⟨hW', hReadW⟩ := hProps.2.2.2.2.2 wordLetters hW
  obtain ⟨hD', _⟩ := hProps.2.2.2.2.2 temporalLetters hD
  refine ⟨UA, UB, hUA, hUB, hEqCtx', hW', hD', ?_, ?_, ?_⟩
  · rw [localCircuit_conjAB UA UB hUA hUB wordLetters, hT_word]
    rfl
  · rw [localCircuit_conjAB UA UB hUA hUB temporalLetters, hD_word]
    exact sharedTemporalOp_conjLocalAB ctx.LA ctx.LB UA UB
  · intro ρ hPPT'
    rw [hReadW ρ] at hPPT'
    let U : PMat := UA ⊗ₖ UB
    have hUl : Uᴴ * U = 1 := by
      simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA.1, hUB.1,
        Matrix.one_kronecker_one]
    have h1 := partialTranspose_conj_local_posSemidef UAᴴ UBᴴ _ hPPT'
    have hAdj : UAᴴ ⊗ₖ UBᴴ = Uᴴ := by simp only [U, Matrix.conjTranspose_kronecker]
    rw [hAdj, Matrix.conjTranspose_conjTranspose] at h1
    let R := partialTraceRight (localCircuit wordLetters * (ctx.ω.matrix ⊗ₖ ρ) *
      (localCircuit wordLetters)ᴴ)
    have hUndo : Uᴴ * (U * R * Uᴴ) * U = R := by
      calc Uᴴ * (U * R * Uᴴ) * U = (Uᴴ * U) * R * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = R := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
    change (Classification.partialTranspose (Uᴴ * (U * R * Uᴴ) * U)).PosSemidef at h1
    rwa [hUndo] at h1

private lemma phase_mem_shadow_of_eqCtx {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) :
    h.H ∈ actualShadowSubspace ctx := by
  obtain ⟨k, i, j, hij, hk⟩ := r3_terminal_has_nondiagonal_population ctx h.H
    h.diagonal_zero h.nonzero h.kernel
  obtain ⟨d, t, ht⟩ := compressedEffect_in_L_real ctx h.H h.hermitian h.diagonal_zero
    h.nonzero h.kernel ctx.T ctx.hT_mem k
  have ht0 : t ≠ 0 := by
    intro hz; apply hk; rw [ht, hz]; simp [Matrix.diagonal_apply_ne _ hij]
  have hd : Matrix.diagonal (fun r => (d r : ℂ)) ∈ actualShadowSubspace ctx := by
    apply diagRealSubspace_le_actualShadow ctx
    let D := diagRealSubspace (Bus B)
    have hsum : (∑ r : Bus B, d r • Matrix.single r r (1 : ℂ)) ∈ D :=
      D.sum_mem fun r _ => D.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
    convert hsum using 1
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply]
    by_cases he : r = s
    · subst s
      rw [Finset.sum_eq_single r]
      · simp [Complex.real_smul]
      · intro x _ hx; simp [hx]
      · simp
    · rw [Matrix.diagonal_apply_ne _ he]
      symm
      exact Finset.sum_eq_zero fun x _ => by
        rw [if_neg (fun hx => he (hx.1.symm.trans hx.2)), smul_zero]
  have he : compressedEffect ctx.ω.matrix ctx.T k ∈ actualShadowSubspace ctx :=
    Submodule.subset_span (Or.inl ⟨k, rfl⟩)
  rw [ht] at he
  have hs := (actualShadowSubspace ctx).sub_mem he hd
  rw [add_sub_cancel_left] at hs
  have hReal : t • h.H = (t : ℂ) • h.H := by ext a b; simp [Complex.real_smul]
  rw [← hReal] at hs
  have hInv := (actualShadowSubspace ctx).smul_mem t⁻¹ hs
  simpa [smul_smul, inv_mul_cancel₀ ht0] using hInv

/-- **ZERO-`hEqCtx`, ZERO-`hCert`, ZERO-`PosDef` ALL-BUS (`|B| ≥ 1`) MATTER-FACTORING EXCLUSION:**
Upgrades Module #191's `quantum_strict_b2_r3_eq_eq_matter_factoring_all_bus_not_gie` by COMPLETELY
ELIMINATING `hEqCtx` and taking only the bare gauge-invariant upstream `UpstreamEqEqChart ctx`
predicate! Works for ALL finite nonempty buses (`rest > 0`), arbitrary word length, singular rank-3
and faithful rank-4 `ω`, at exact `1 / 100, 1 / 1000`! -/
theorem quantum_strict_b2_r3_eq_eq_matter_factoring_all_bus_dispatcher_not_gie
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hUpstream : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        UpstreamEqEqChart ctx)
    (hFactAllBus : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (V : PMat) (U : CMatrix (Bus (Fin rest)) (Bus (Fin rest))),
          Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ctx.T = V ⊗ₖ U) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters, hOrder, hω, hW, hD, hT, hDword,
    hReidx, _⟩ := quantum_model_to_context_with_temporal_word kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hChart := hUpstream rest hrest e ctx hOrder hω hReidx
  obtain ⟨UA, UB, hUA, hUB, hEqCtx', hW', hD', hT', _, _⟩ :=
    eqEq_context_of_upstream_chart ctx hChart wordLetters temporalLetters hW hD hT hDword
  let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
  let U_AB : PMat := UA ⊗ₖ UB
  have hUl : U_ABᴴ * U_AB = 1 := by
    simp only [U_AB, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA.1, hUB.1,
      Matrix.one_kronecker_one]
  have hUr : U_AB * U_ABᴴ = 1 := by
    simp only [U_AB, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA.2, hUB.2,
      Matrix.one_kronecker_one]
  -- Extract exact reached comparison on `ctx` (using `hEqCtx'.H`, which is ALSO `ctx`'s shadow H!)
  have hProps := ctxConjLocalAB_r3_props ctx UA UB hUA hUB
  have hH_mem_ctx : hEqCtx'.H ∈ actualShadowSubspace ctx := by
    have hH_mem' := phase_mem_shadow_of_eqCtx ctx' hEqCtx'
    -- `actualShadowSubspace` depends only on `compressedEffect`, which is invariant under `ctxConjLocalAB_r3`!
    obtain ⟨k, i, j, hij, hk⟩ := r3_terminal_has_nondiagonal_population ctx hEqCtx'.H
      hEqCtx'.diagonal_zero hEqCtx'.nonzero (fun X => (hProps.1 X).symm.trans (hEqCtx'.kernel X))
    obtain ⟨d, t, ht⟩ := compressedEffect_in_L_real ctx hEqCtx'.H hEqCtx'.hermitian
      hEqCtx'.diagonal_zero hEqCtx'.nonzero (fun X => (hProps.1 X).symm.trans (hEqCtx'.kernel X))
      ctx.T ctx.hT_mem k
    have ht0 : t ≠ 0 := by
      intro hz; apply hk; rw [ht, hz]; simp [Matrix.diagonal_apply_ne _ hij]
    have hd : Matrix.diagonal (fun r => (d r : ℂ)) ∈ actualShadowSubspace ctx := by
      apply diagRealSubspace_le_actualShadow ctx
      let D := diagRealSubspace (Bus (Fin rest))
      have hsum : (∑ r : Bus (Fin rest), d r • Matrix.single r r (1 : ℂ)) ∈ D :=
        D.sum_mem fun r _ => D.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
      convert hsum using 1
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply]
      by_cases he : r = s
      · subst s
        rw [Finset.sum_eq_single r]
        · simp [Complex.real_smul]
        · intro x _ hx; simp [hx]
        · simp
      · rw [Matrix.diagonal_apply_ne _ he]; symm
        exact Finset.sum_eq_zero fun x _ => by
          rw [if_neg (fun hx => he (hx.1.symm.trans hx.2)), smul_zero]
    have he : compressedEffect ctx.ω.matrix ctx.T k ∈ actualShadowSubspace ctx :=
      Submodule.subset_span (Or.inl ⟨k, rfl⟩)
    rw [ht] at he
    have hs := (actualShadowSubspace ctx).sub_mem he hd
    rw [add_sub_cancel_left] at hs
    have hReal : t • hEqCtx'.H = (t : ℂ) • hEqCtx'.H := by ext a b; simp [Complex.real_smul]
    rw [← hReal] at hs
    have hInv := (actualShadowSubspace ctx).smul_mem t⁻¹ hs
    simpa [smul_smul, inv_mul_cancel₀ ht0] using hInv
  obtain ⟨f, F, rfl, hf, _, _, _, _, _, _, K, hWeighted, _⟩ :=
    ctx_reached_comparison_sign_commutes_H kappa m hBase hShadow hBg e hOrder ctx hω hReidx
      hEqCtx'.H hH_mem_ctx
  have hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) =
      K ⊗ₖ Matrix.diagonal f := by
    calc reachedOrderReflection ctx *
            (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest))))
        = ctx.Tᴴ * ((outputOrderSign Prod.fst * ctx.T) *
            (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest))))) := by
          simp only [reachedOrderReflection, Matrix.mul_assoc]
      _ = K ⊗ₖ Matrix.diagonal f := by
          rw [hWeighted, ← Matrix.mul_assoc, (ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul]
  have hCompare' := reachedOrderReflection_conjLocalAB ctx UA UB hUA hUB K f hCompare
  obtain ⟨V, U, hVl, hVr, hUlB, hUrB, hTfact⟩ := hFactAllBus rest hrest e ctx hOrder hω hReidx
  let V' : PMat := U_AB * V * U_ABᴴ
  have hV'l : V'ᴴ * V' = 1 := by
    calc V'ᴴ * V' = U_AB * Vᴴ * (U_ABᴴ * U_AB) * V * U_ABᴴ := by
            simp only [V', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = U_AB * (Vᴴ * V) * U_ABᴴ := by rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVl, Matrix.mul_one, hUr]
  have hV'r : V' * V'ᴴ = 1 := mul_eq_one_comm.mp hV'l
  have hT'fact : ctx'.T = V' ⊗ₖ U := by
    change (U_AB ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * ctx.T *
        (U_AB ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest))))ᴴ = V' ⊗ₖ U
    rw [hTfact]
    simp only [V', Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  exact False.elim (false_of_matter_factoring_terminal_all_bus ctx' hEqCtx'
    (wordLetters.map (localLetterConjAB UA UB)) (temporalLetters.map (localLetterConjAB UA UB))
    hW' hD' hT' V' hV'l hV'r U hUlB hUrB hT'fact (U_AB * K * U_ABᴴ) f hf hCompare')

/-! ## Section 2: Causal Bloch-Cone Equatorial PSD Kill (Closes `rk = 1` Causal Words for ALL Clocks!) -/

/-- Explicit completion-of-the-square PSD criterion for a `2×2` equatorial matrix
`equatorialProj1 A = c₀ I + c₁ X + c₂ Y`: whenever `0 < c₀` and `c₁² + c₂² ≤ c₀²`,
`equatorialProj1 A` is positive semidefinite! -/
theorem equatorialProj1_posSemidef_of_causal_pos (A : QMat)
    (hPos : 0 < eqCoord1 A 0)
    (hCone : eqCoord1 A 1 ^ 2 + eqCoord1 A 2 ^ 2 ≤ eqCoord1 A 0 ^ 2) :
    (equatorialProj1 A).PosSemidef := by
  let c0 : ℝ := eqCoord1 A 0
  let c1 : ℝ := eqCoord1 A 1
  let c2 : ℝ := eqCoord1 A 2
  have hM : equatorialProj1 A =
      Matrix.of ![![(c0 : ℂ), (c1 : ℂ) - (c2 : ℂ) * Complex.I],
                  ![(c1 : ℂ) + (c2 : ℂ) * Complex.I, (c0 : ℂ)]] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
    · simp [equatorialProj1, Fin.sum_univ_three, pauli3, c0, c1, c2]
      try ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨equatorialProj1_isHermitian A, fun x => ?_⟩
  have hDot : star x ⬝ᵥ (equatorialProj1 A).mulVec x =
      (((c0 * ((x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2) +
         2 * c1 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
         2 * c2 * ((x 0).re * (x 1).im - (x 0).im * (x 1).re)) : ℝ) : ℂ) := by
    rw [hM]
    apply Complex.ext
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.add_re,
        Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.add_re,
        Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
  rw [hDot]
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, Complex.real_le_real]
  -- Multiply by `c0 > 0` and complete the square!
  have hSq :
      c0 * (c0 * ((x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2) +
            2 * c1 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
            2 * c2 * ((x 0).re * (x 1).im - (x 0).im * (x 1).re)) =
      (c0 * (x 0).re + c1 * (x 1).re + c2 * (x 1).im) ^ 2 +
      (c0 * (x 0).im + c1 * (x 1).im - c2 * (x 1).re) ^ 2 +
      (c0 ^ 2 - c1 ^ 2 - c2 ^ 2) * ((x 1).re ^ 2 + (x 1).im ^ 2) := by ring
  have hNonneg : 0 ≤ c0 * (c0 * ((x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2) +
      2 * c1 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
      2 * c2 * ((x 0).re * (x 1).im - (x 0).im * (x 1).re)) := by
    rw [hSq]
    have hDiff : 0 ≤ c0 ^ 2 - c1 ^ 2 - c2 ^ 2 := by linarith
    positivity
  exact nonneg_of_mul_nonneg_right hNonneg hPos

/-- Negative-sign mirror: when `eqCoord1 A 0 < 0` and `c₁² + c₂² ≤ c₀²`, `-equatorialProj1 A` is PSD! -/
theorem equatorialProj1_neg_posSemidef_of_causal_neg (A : QMat)
    (hNeg : eqCoord1 A 0 < 0)
    (hCone : eqCoord1 A 1 ^ 2 + eqCoord1 A 2 ^ 2 ≤ eqCoord1 A 0 ^ 2) :
    (-equatorialProj1 A).PosSemidef := by
  have hEq : -equatorialProj1 A = equatorialProj1 ((-1 : ℝ) • A) := by
    change -equatorialProj1 A = equatorialProj1 (((-1 : ℝ) : ℂ) • A)
    rw [equatorialProj1_real_smul]
    simp
  rw [hEq]
  apply equatorialProj1_posSemidef_of_causal_pos
  · change 0 < eqCoord1 (((-1 : ℝ) : ℂ) • A) 0
    rw [eqCoord1_real_smul]; linarith
  · change eqCoord1 (((-1 : ℝ) : ℂ) • A) 1 ^ 2 + eqCoord1 (((-1 : ℝ) : ℂ) • A) 2 ^ 2 ≤
      eqCoord1 (((-1 : ℝ) : ℂ) • A) 0 ^ 2
    simp only [eqCoord1_real_smul]
    nlinarith

private lemma equatorialProj1_tensor_one_isEquatorial (A : QMat) :
    IsEquatorial (equatorialProj1 A ⊗ₖ (1 : QMat)) := by
  have hH : (equatorialProj1 A ⊗ₖ (1 : QMat)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (equatorialProj1_isHermitian A).eq,
      Matrix.conjTranspose_one]
  refine ⟨hH, ?_, ?_⟩
  · intro a1 a2
    simp [Matrix.kroneckerMap_apply]
  · intro b1 b2
    have hDiag : equatorialProj1 A 0 0 = equatorialProj1 A 1 1 := by
      simp [equatorialProj1, Fin.sum_univ_three, pauli3]
    simp [Matrix.kroneckerMap_apply, hDiag]

private lemma one_tensor_equatorialProj1_isEquatorial (M : QMat) :
    IsEquatorial ((1 : QMat) ⊗ₖ equatorialProj1 M) := by
  have hH : ((1 : QMat) ⊗ₖ equatorialProj1 M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (equatorialProj1_isHermitian M).eq]
  refine ⟨hH, ?_, ?_⟩
  · intro a1 a2
    have hDiag : equatorialProj1 M 0 0 = equatorialProj1 M 1 1 := by
      simp [equatorialProj1, Fin.sum_univ_three, pauli3]
    simp [Matrix.kroneckerMap_apply, hDiag]
  · intro b1 b2
    simp [Matrix.kroneckerMap_apply]

/-- **CAUSAL BLOCH-CONE EQUATORIAL PSD KILL (SITE A, ALL CLOCK AXES, ZERO `PosDef`!):**
For ANY Hermitian `A : QMat` with `A ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx`, if
`eqCoord1 A 0 ≠ 0` and `(eqCoord1 A 1)^2 + (eqCoord1 A 2)^2 ≤ (eqCoord1 A 0)^2`, then `False`!
Works unconditionally for BOTH equatorial AND non-equatorial relative-clock axes, singular rank-3
AND faithful rank-4 `ω`! -/
theorem false_of_causal_bloch_cone_tensor_one_A
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (A : QMat) (hA : A.IsHermitian)
    (hMem : A ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx)
    (hC0 : eqCoord1 A 0 ≠ 0)
    (hCone : eqCoord1 A 1 ^ 2 + eqCoord1 A 2 ^ 2 ≤ eqCoord1 A 0 ^ 2) : False := by
  have hProjMem : InOrbitPlusPerp ctx (equatorialProj1 A ⊗ₖ (1 : QMat)) := by
    have h1 : (1 : QMat) = equatorialProj1 (1 : QMat) := by
      rw [equatorialProj1_one]; ext a b; fin_cases a <;> fin_cases b <;> simp [pauli3]
    conv_rhs => rw [h1]
    rw [← equatorialProj_kronecker A 1 hA Matrix.isHermitian_one]
    exact inOrbitPlusPerp_equatorialProj ctx (inOrbitPlusPerp_of_mem_orbitEffectSpan ctx hMem)
  have hNe0 : equatorialProj1 A ⊗ₖ (1 : QMat) ≠ 0 := by
    intro h0
    have hEnt := congrFun (congrFun h0 (0, 0)) (0, 0)
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Matrix.zero_apply,
      equatorialProj1, Fin.sum_univ_three, pauli3, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, mul_zero, add_zero] at hEnt
    exact hC0 (Complex.ofReal_eq_zero.mp hEnt)
  rcases lt_or_gt_of_ne hC0 with hNeg | hPos
  · refine false_of_equatorial_psd_in_orbitPlusPerp ctx h (-(equatorialProj1 A ⊗ₖ (1 : QMat))) ?_ ?_ ?_ ?_
    · have hBase := equatorialProj1_tensor_one_isEquatorial A
      refine ⟨hBase.1.neg,
        fun a1 a2 => by simp only [Matrix.neg_apply, hBase.2.1 a1 a2],
        fun b1 b2 => by simp only [Matrix.neg_apply, hBase.2.2 b1 b2]⟩
    · have hNegKron : -(equatorialProj1 A ⊗ₖ (1 : QMat)) = (-equatorialProj1 A) ⊗ₖ (1 : QMat) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply]
      rw [hNegKron]
      exact (equatorialProj1_neg_posSemidef_of_causal_neg A hNeg hCone).kronecker Matrix.PosSemidef.one
    · exact neg_ne_zero.mpr hNe0
    · have hEq : -(equatorialProj1 A ⊗ₖ (1 : QMat)) = ((-1 : ℝ) : ℂ) • (equatorialProj1 A ⊗ₖ (1 : QMat)) := by
        simp
      rw [hEq]
      exact inOrbitPlusPerp_real_smul ctx (-1) hProjMem
  · exact false_of_equatorial_psd_in_orbitPlusPerp ctx h (equatorialProj1 A ⊗ₖ (1 : QMat))
      (equatorialProj1_tensor_one_isEquatorial A)
      ((equatorialProj1_posSemidef_of_causal_pos A hPos hCone).kronecker Matrix.PosSemidef.one)
      hNe0 hProjMem

/-- **CAUSAL BLOCH-CONE EQUATORIAL PSD KILL (SITE B, ALL CLOCK AXES, ZERO `PosDef`!):**
Exact Bob mirror! -/
theorem false_of_causal_bloch_cone_tensor_one_B
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (M : QMat) (hM : M.IsHermitian)
    (hMem : (1 : QMat) ⊗ₖ M ∈ orbitEffectSpan ctx)
    (hC0 : eqCoord1 M 0 ≠ 0)
    (hCone : eqCoord1 M 1 ^ 2 + eqCoord1 M 2 ^ 2 ≤ eqCoord1 M 0 ^ 2) : False := by
  have hProjMem : InOrbitPlusPerp ctx ((1 : QMat) ⊗ₖ equatorialProj1 M) := by
    have h1 : (1 : QMat) = equatorialProj1 (1 : QMat) := by
      rw [equatorialProj1_one]; ext a b; fin_cases a <;> fin_cases b <;> simp [pauli3]
    conv_rhs => rw [h1]
    rw [← equatorialProj_kronecker 1 M Matrix.isHermitian_one hM]
    exact inOrbitPlusPerp_equatorialProj ctx (inOrbitPlusPerp_of_mem_orbitEffectSpan ctx hMem)
  have hNe0 : (1 : QMat) ⊗ₖ equatorialProj1 M ≠ 0 := by
    intro h0
    have hEnt := congrFun (congrFun h0 (0, 0)) (0, 0)
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mul_one, Matrix.zero_apply,
      equatorialProj1, Fin.sum_univ_three, pauli3, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, mul_zero, add_zero] at hEnt
    exact hC0 (Complex.ofReal_eq_zero.mp hEnt)
  rcases lt_or_gt_of_ne hC0 with hNeg | hPos
  · refine false_of_equatorial_psd_in_orbitPlusPerp ctx h (-((1 : QMat) ⊗ₖ equatorialProj1 M)) ?_ ?_ ?_ ?_
    · have hBase := one_tensor_equatorialProj1_isEquatorial M
      refine ⟨hBase.1.neg,
        fun a1 a2 => by simp only [Matrix.neg_apply, hBase.2.1 a1 a2],
        fun b1 b2 => by simp only [Matrix.neg_apply, hBase.2.2 b1 b2]⟩
    · have hNegKron : -((1 : QMat) ⊗ₖ equatorialProj1 M) = (1 : QMat) ⊗ₖ (-equatorialProj1 M) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply]
      rw [hNegKron]
      exact Matrix.PosSemidef.one.kronecker (equatorialProj1_neg_posSemidef_of_causal_neg M hNeg hCone)
    · exact neg_ne_zero.mpr hNe0
    · have hEq : -((1 : QMat) ⊗ₖ equatorialProj1 M) = ((-1 : ℝ) : ℂ) • ((1 : QMat) ⊗ₖ equatorialProj1 M) := by
        simp
      rw [hEq]
      exact inOrbitPlusPerp_real_smul ctx (-1) hProjMem
  · exact false_of_equatorial_psd_in_orbitPlusPerp ctx h ((1 : QMat) ⊗ₖ equatorialProj1 M)
      (one_tensor_equatorialProj1_isEquatorial M)
      (Matrix.PosSemidef.one.kronecker (equatorialProj1_posSemidef_of_causal_pos M hPos hCone))
      hNe0 hProjMem

/-- Direct specialization closing ANY `rk = 1` causal Alice order contraction (`F12b`/`W3`) under
ALL clock axes (equatorial OR non-equatorial), ZERO `PosDef`! -/
theorem false_of_alice_order_causal_all_clocks
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : SiteGate B) (hgMem : localLiftA g ∈ ctx.G)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (useIm : Bool)
    (hC0 : eqCoord1 (if useIm then imHerm (aliceOrderContract g X 1)
                     else reHerm (aliceOrderContract g X 1)) 0 ≠ 0)
    (hCone : eqCoord1 (if useIm then imHerm (aliceOrderContract g X 1)
                       else reHerm (aliceOrderContract g X 1)) 1 ^ 2 +
             eqCoord1 (if useIm then imHerm (aliceOrderContract g X 1)
                       else reHerm (aliceOrderContract g X 1)) 2 ^ 2 ≤
             eqCoord1 (if useIm then imHerm (aliceOrderContract g X 1)
                       else reHerm (aliceOrderContract g X 1)) 0 ^ 2) : False := by
  cases useIm
  · exact false_of_causal_bloch_cone_tensor_one_A ctx h _ (reHerm_isHermitian _)
      (reHerm_imHerm_aliceOrderContract_tensor_one_mem ctx g hgMem X hX 1).1 hC0 hCone
  · exact false_of_causal_bloch_cone_tensor_one_A ctx h _ (imHerm_isHermitian _)
      (reHerm_imHerm_aliceOrderContract_tensor_one_mem ctx g hgMem X hX 1).2 hC0 hCone

/-- Exact Bob mirror closing ANY `rk = 1` causal Bob order contraction under ALL clock axes! -/
theorem false_of_bob_order_causal_all_clocks
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hL : SiteGate B) (hhMem : localLiftB hL ∈ ctx.G)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (useIm : Bool)
    (hC0 : eqCoord1 (if useIm then imHerm (bobOrderContract hL X 1)
                     else reHerm (bobOrderContract hL X 1)) 0 ≠ 0)
    (hCone : eqCoord1 (if useIm then imHerm (bobOrderContract hL X 1)
                       else reHerm (bobOrderContract hL X 1)) 1 ^ 2 +
             eqCoord1 (if useIm then imHerm (bobOrderContract hL X 1)
                       else reHerm (bobOrderContract hL X 1)) 2 ^ 2 ≤
             eqCoord1 (if useIm then imHerm (bobOrderContract hL X 1)
                       else reHerm (bobOrderContract hL X 1)) 0 ^ 2) : False := by
  cases useIm
  · exact false_of_causal_bloch_cone_tensor_one_B ctx h _ (reHerm_isHermitian _)
      (reHerm_imHerm_bobOrderContract_tensor_one_mem ctx hL hhMem X hX 1).1 hC0 hCone
  · exact false_of_causal_bloch_cone_tensor_one_B ctx h _ (imHerm_isHermitian _)
      (reHerm_imHerm_bobOrderContract_tensor_one_mem ctx hL hhMem X hX 1).2 hC0 hCone

/-! ## Section 3: Generalized `D * g` `A₀`-Amplification (Closes Spacelike `rk = 1` Equatorial Words!) -/

/-- Observable-parameterized Alice order contraction `M_c^X(g; A₀)`:
contracts `gᴴ * (A₀ ⊗ₖ orderProj c) * g` against `X` on the bus. -/
def aliceOrderObsContract {B : Type} [Fintype B] [DecidableEq B]
    (g : SiteGate B) (X : CMatrix (Bus B) (Bus B)) (A₀ : QMat) (c : Qubit) : QMat :=
  fun a1 a2 => ∑ r : Bus B, ∑ s : Bus B,
    X r s * (gᴴ * (A₀ ⊗ₖ orderProj (B := B) c) * g) (a1, s) (a2, r)

/-- Observable-parameterized Bob order contraction `N_c^X(hL; B₀)`. -/
def bobOrderObsContract {B : Type} [Fintype B] [DecidableEq B]
    (hL : SiteGate B) (X : CMatrix (Bus B) (Bus B)) (B₀ : QMat) (c : Qubit) : QMat :=
  fun b1 b2 => ∑ r : Bus B, ∑ s : Bus B,
    X r s * (hLᴴ * (B₀ ⊗ₖ orderProj (B := B) c) * hL) (b1, s) (b2, r)

private lemma orderProj_conjTranspose' {B : Type} [Fintype B] [DecidableEq B] (c : Qubit) :
    (orderProj (B := B) c)ᴴ = orderProj (B := B) c := by
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases hc : i.1 = c <;> simp [orderProj, hc]
  · simp [orderProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]

private lemma orderProj_mul_orderProj' {B : Type} [Fintype B] [DecidableEq B] (c₁ c₂ : Qubit) :
    orderProj (B := B) c₁ * orderProj (B := B) c₂ = if c₁ = c₂ then orderProj (B := B) c₁ else 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases h12 : c₁ = c₂
    · subst h12; by_cases hc : i.1 = c₁ <;> simp [orderProj, hc]
    · simp only [orderProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        h12, ↓reduceIte, Matrix.zero_apply]
      by_cases h1 : i.1 = c₁
      · simp [h1, h12]
      · simp [h1]
  · by_cases h12 : c₁ = c₂ <;> simp [orderProj, h12, Matrix.diagonal_apply_ne _ hij]

private lemma sharedTemporalOp_conj_general_seed {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (A₀ B₀ : QMat) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let A_obs := ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ
    let B_obs := ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ
    let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
    let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
    Dᴴ * ((A_obs ⊗ₖ B_obs) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D =
      ((A₀ ⊗ₖ B₀) ⊗ₖ orderProj (B := B) 0) +
      (((U_Aᴴ * A₀ * U_A) ⊗ₖ (U_Bᴴ * B₀ * U_B)) ⊗ₖ orderProj (B := B) 1) := by
  intro D A_obs B_obs U_A U_B
  have hDH : Dᴴ = ∑ c : Qubit, ((ctx.LA c)ᴴ ⊗ₖ (ctx.LB c)ᴴ) ⊗ₖ orderProj (B := B) c := by
    simp only [D, sharedTemporalOp, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker,
      orderProj_conjTranspose']
  have hStep :
      Dᴴ * ((A_obs ⊗ₖ B_obs) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D =
        ∑ c : Qubit,
          (((ctx.LA c)ᴴ * A_obs * ctx.LA c) ⊗ₖ ((ctx.LB c)ᴴ * B_obs * ctx.LB c)) ⊗ₖ
            orderProj (B := B) c := by
    rw [hDH]
    simp only [D, sharedTemporalOp, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_eq_single c₁]
    · simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, orderProj_mul_orderProj', ↓reduceIte]
    · intro c₂ _ hc
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, orderProj_mul_orderProj',
        hc, ↓reduceIte, Matrix.kronecker_zero]
    · simp
  rw [hStep, Fin.sum_univ_two]
  have hA0 : (ctx.LA 0)ᴴ * A_obs * ctx.LA 0 = A₀ := by
    simp only [A_obs, ← Matrix.mul_assoc]
    rw [(ctx.hLA_unit 0).1, Matrix.one_mul, Matrix.mul_assoc, (ctx.hLA_unit 0).1, Matrix.mul_one]
  have hB0 : (ctx.LB 0)ᴴ * B_obs * ctx.LB 0 = B₀ := by
    simp only [B_obs, ← Matrix.mul_assoc]
    rw [(ctx.hLB_unit 0).1, Matrix.one_mul, Matrix.mul_assoc, (ctx.hLB_unit 0).1, Matrix.mul_one]
  have hA1 : (ctx.LA 1)ᴴ * A_obs * ctx.LA 1 = U_Aᴴ * A₀ * U_A := by
    simp only [A_obs, U_A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hB1 : (ctx.LB 1)ᴴ * B_obs * ctx.LB 1 = U_Bᴴ * B₀ * U_B := by
    simp only [B_obs, U_B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hA0, hB0, hA1, hB1]

private lemma conj_localLiftA_general_order {B : Type} [Fintype B] [DecidableEq B]
    (g : SiteGate B) (A₀ B₀ : QMat) (c : Qubit) (a1 b1 a2 b2 : Qubit) (s r : Bus B) :
    ((localLiftA g)ᴴ * ((A₀ ⊗ₖ B₀) ⊗ₖ orderProj (B := B) c) * localLiftA g) ((a1, b1), s) ((a2, b2), r) =
      B₀ b1 b2 * (gᴴ * (A₀ ⊗ₖ orderProj (B := B) c) * g) (a1, s) (a2, r) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    localLiftA_apply, Matrix.kroneckerMap_apply, star_mul']
  have hLHS :
      ∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : Bus B,
        (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : Bus B,
          (star (if b'' = b1 then (1 : ℂ) else 0) * star (g (a'', m'') (a1, s))) *
          ((A₀ a'' a' * B₀ b'' b') * orderProj (B := B) c m'' m')) *
        ((if b' = b2 then (1 : ℂ) else 0) * g (a', m') (a2, r)) =
      B₀ b1 b2 *
      ∑ a' : Qubit, ∑ m' : Bus B,
        (∑ a'' : Qubit, ∑ m'' : Bus B,
          star (g (a'', m'') (a1, s)) *
            (A₀ a'' a' * orderProj (B := B) c m'' m')) *
        g (a', m') (a2, r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b2]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      have hInner :
          (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : Bus B,
            (star (if b'' = b1 then (1 : ℂ) else 0) * star (g (a'', m'') (a1, s))) *
            ((A₀ a'' a' * B₀ b'' b2) * orderProj (B := B) c m'' m')) =
          B₀ b1 b2 *
          (∑ a'' : Qubit, ∑ m'' : Bus B,
            star (g (a'', m'') (a1, s)) *
            (A₀ a'' a' * orderProj (B := B) c m'' m')) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a'' _ => ?_
        rw [Finset.sum_eq_single b1]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m'' _ => by simp; ring
        · intro b'' _ hb; simp [hb]
        · simp
      rw [hInner]; simp; ring
    · intro b' _ hb; refine Finset.sum_eq_zero fun m' _ => by simp [hb]
    · simp
  simpa only [Fintype.sum_prod_type] using hLHS

private lemma conj_localLiftB_general_order {B : Type} [Fintype B] [DecidableEq B]
    (hL : SiteGate B) (A₀ B₀ : QMat) (c : Qubit) (a1 b1 a2 b2 : Qubit) (s r : Bus B) :
    ((localLiftB hL)ᴴ * ((A₀ ⊗ₖ B₀) ⊗ₖ orderProj (B := B) c) * localLiftB hL) ((a1, b1), s) ((a2, b2), r) =
      A₀ a1 a2 * (hLᴴ * (B₀ ⊗ₖ orderProj (B := B) c) * hL) (b1, s) (b2, r) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    localLiftB_apply, Matrix.kroneckerMap_apply, star_mul']
  have hLHS :
      ∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : Bus B,
        (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : Bus B,
          (star (if a'' = a1 then (1 : ℂ) else 0) * star (hL (b'', m'') (b1, s))) *
          ((A₀ a'' a' * B₀ b'' b') * orderProj (B := B) c m'' m')) *
        ((if a' = a2 then (1 : ℂ) else 0) * hL (b', m') (b2, r)) =
      A₀ a1 a2 *
      ∑ b' : Qubit, ∑ m' : Bus B,
        (∑ b'' : Qubit, ∑ m'' : Bus B,
          star (hL (b'', m'') (b1, s)) *
            (B₀ b'' b' * orderProj (B := B) c m'' m')) *
        hL (b', m') (b2, r) := by
    rw [Finset.sum_eq_single a2]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      have hInner :
          (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : Bus B,
            (star (if a'' = a1 then (1 : ℂ) else 0) * star (hL (b'', m'') (b1, s))) *
            ((A₀ a'' a2 * B₀ b'' b') * orderProj (B := B) c m'' m')) =
          A₀ a1 a2 *
          (∑ b'' : Qubit, ∑ m'' : Bus B,
            star (hL (b'', m'') (b1, s)) *
            (B₀ b'' b' * orderProj (B := B) c m'' m')) := by
        rw [Finset.sum_eq_single a1]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b'' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m'' _ => by simp; ring
        · intro a'' _ ha
          refine Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun m'' _ => by simp [ha]
        · simp
      rw [hInner]; simp; ring
    · intro a' _ ha
      refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun m' _ => by simp [ha]
    · simp
  simpa only [Fintype.sum_prod_type] using hLHS

/-- **EXACT GENERALIZED `D * g - g` PULLBACK IDENTITY (ALICE, ARBITRARY `A₀, B₀`):**
`matterContract (D * localLiftA g) (((LA 0 A₀ LA 0ᴴ) ⊗ (LB 0 B₀ LB 0ᴴ)) ⊗ 1) X -`
`matterContract (localLiftA g) ((A₀ ⊗ B₀) ⊗ 1) X =`
`M_1^X(g; U_Aᴴ A₀ U_A) ⊗ (U_Bᴴ B₀ U_B) - M_1^X(g; A₀) ⊗ B₀`! -/
theorem matterContract_D_sub_localLiftA_general_seed
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (g : SiteGate B) (A₀ B₀ : QMat)
    (X : CMatrix (Bus B) (Bus B)) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
    let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
    matterContract (D * localLiftA g)
        (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
          (1 : CMatrix (Bus B) (Bus B))) X -
      matterContract (localLiftA g)
        ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X =
      aliceOrderObsContract g X (U_Aᴴ * A₀ * U_A) 1 ⊗ₖ (U_Bᴴ * B₀ * U_B) -
      aliceOrderObsContract g X A₀ 1 ⊗ₖ B₀ := by
  intro D U_A U_B
  have hPsum : orderProj (B := B) 0 + orderProj (B := B) 1 = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; rcases i with ⟨a, bi⟩; fin_cases a <;> simp [orderProj]
    · simp [orderProj, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hSplit1 : ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      ((A₀ ⊗ₖ B₀) ⊗ₖ orderProj (B := B) 0) + ((A₀ ⊗ₖ B₀) ⊗ₖ orderProj (B := B) 1) := by
    rw [← Matrix.kronecker_add, hPsum]
  have hConjD :
      (D * localLiftA g)ᴴ *
        (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
          (1 : CMatrix (Bus B) (Bus B))) * (D * localLiftA g) =
      ((localLiftA g)ᴴ * ((A₀ ⊗ₖ B₀) ⊗ₖ orderProj (B := B) 0) * localLiftA g) +
      ((localLiftA g)ᴴ * (((U_Aᴴ * A₀ * U_A) ⊗ₖ (U_Bᴴ * B₀ * U_B)) ⊗ₖ orderProj (B := B) 1) *
        localLiftA g) := by
    have hAssoc :
        (D * localLiftA g)ᴴ *
          (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
            (1 : CMatrix (Bus B) (Bus B))) * (D * localLiftA g) =
        (localLiftA g)ᴴ *
          (Dᴴ * (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
            (1 : CMatrix (Bus B) (Bus B))) * D) * localLiftA g := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, sharedTemporalOp_conj_general_seed ctx A₀ B₀, Matrix.mul_add, Matrix.add_mul]
  have hConjG :
      (localLiftA g)ᴴ * ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftA g =
      ((localLiftA g)ᴴ * ((A₀ ⊗ₖ B₀) ⊗ₖ orderProj (B := B) 0) * localLiftA g) +
      ((localLiftA g)ᴴ * ((A₀ ⊗ₖ B₀) ⊗ₖ orderProj (B := B) 1) * localLiftA g) := by
    rw [hSplit1, Matrix.mul_add, Matrix.add_mul]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.sub_apply, matterContract, hConjD, hConjG, Matrix.add_apply,
    conj_localLiftA_general_order, Matrix.kroneckerMap_apply, aliceOrderObsContract]
  have hSum (M₁ M₂ : QMat) :
      (∑ r : Bus B, ∑ s : Bus B,
        X r s * (M₂ b1 b2 * (gᴴ * (M₁ ⊗ₖ orderProj (B := B) 1) * g) (a1, s) (a2, r))) =
      (∑ r : Bus B, ∑ s : Bus B,
        X r s * (gᴴ * (M₁ ⊗ₖ orderProj (B := B) 1) * g) (a1, s) (a2, r)) * M₂ b1 b2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hSum (U_Aᴴ * A₀ * U_A) (U_Bᴴ * B₀ * U_B), hSum A₀ B₀]
  ring

/-- Exact Bob mirror of `matterContract_D_sub_localLiftA_general_seed`. -/
theorem matterContract_D_sub_localLiftB_general_seed
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hL : SiteGate B) (A₀ B₀ : QMat)
    (X : CMatrix (Bus B) (Bus B)) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
    let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
    matterContract (D * localLiftB hL)
        (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
          (1 : CMatrix (Bus B) (Bus B))) X -
      matterContract (localLiftB hL)
        ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X =
      (U_Aᴴ * A₀ * U_A) ⊗ₖ bobOrderObsContract hL X (U_Bᴴ * B₀ * U_B) 1 -
      A₀ ⊗ₖ bobOrderObsContract hL X B₀ 1 := by
  intro D U_A U_B
  have hPsum : orderProj (B := B) 0 + orderProj (B := B) 1 = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; rcases i with ⟨a, bi⟩; fin_cases a <;> simp [orderProj]
    · simp [orderProj, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hSplit1 : ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      ((A₀ ⊗ₖ B₀) ⊗ₖ orderProj (B := B) 0) + ((A₀ ⊗ₖ B₀) ⊗ₖ orderProj (B := B) 1) := by
    rw [← Matrix.kronecker_add, hPsum]
  have hConjD :
      (D * localLiftB hL)ᴴ *
        (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
          (1 : CMatrix (Bus B) (Bus B))) * (D * localLiftB hL) =
      ((localLiftB hL)ᴴ * ((A₀ ⊗ₖ B₀) ⊗ₖ orderProj (B := B) 0) * localLiftB hL) +
      ((localLiftB hL)ᴴ * (((U_Aᴴ * A₀ * U_A) ⊗ₖ (U_Bᴴ * B₀ * U_B)) ⊗ₖ orderProj (B := B) 1) *
        localLiftB hL) := by
    have hAssoc :
        (D * localLiftB hL)ᴴ *
          (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
            (1 : CMatrix (Bus B) (Bus B))) * (D * localLiftB hL) =
        (localLiftB hL)ᴴ *
          (Dᴴ * (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
            (1 : CMatrix (Bus B) (Bus B))) * D) * localLiftB hL := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, sharedTemporalOp_conj_general_seed ctx A₀ B₀, Matrix.mul_add, Matrix.add_mul]
  have hConjG :
      (localLiftB hL)ᴴ * ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localLiftB hL =
      ((localLiftB hL)ᴴ * ((A₀ ⊗ₖ B₀) ⊗ₖ orderProj (B := B) 0) * localLiftB hL) +
      ((localLiftB hL)ᴴ * ((A₀ ⊗ₖ B₀) ⊗ₖ orderProj (B := B) 1) * localLiftB hL) := by
    rw [hSplit1, Matrix.mul_add, Matrix.add_mul]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.sub_apply, matterContract, hConjD, hConjG, Matrix.add_apply,
    conj_localLiftB_general_order, Matrix.kroneckerMap_apply, bobOrderObsContract]
  have hSum (M₁ M₂ : QMat) :
      (∑ r : Bus B, ∑ s : Bus B,
        X r s * (M₁ a1 a2 * (hLᴴ * (M₂ ⊗ₖ orderProj (B := B) 1) * hL) (b1, s) (b2, r))) =
      M₁ a1 a2 * (∑ r : Bus B, ∑ s : Bus B,
        X r s * (hLᴴ * (M₂ ⊗ₖ orderProj (B := B) 1) * hL) (b1, s) (b2, r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hSum (U_Aᴴ * A₀ * U_A) (U_Bᴴ * B₀ * U_B), hSum A₀ B₀]
  ring

private lemma reHerm_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (M₁ M₂ : CMatrix ι ι) :
    reHerm (M₁ - M₂) = reHerm M₁ - reHerm M₂ := by
  ext i j; simp [reHerm, Matrix.sub_apply, Matrix.add_apply, Matrix.conjTranspose_apply]; ring

private lemma imHerm_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (M₁ M₂ : CMatrix ι ι) :
    imHerm (M₁ - M₂) = imHerm M₁ - imHerm M₂ := by
  ext i j; simp [imHerm, Matrix.sub_apply, Matrix.conjTranspose_apply]; ring

private lemma sub_kronecker' {ι₁ ι₂ : Type*} (A₁ A₂ : CMatrix ι₁ ι₁) (B : CMatrix ι₂ ι₂) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]; ring

private lemma kronecker_sub' {ι₁ ι₂ : Type*} (A : CMatrix ι₁ ι₁) (B₁ B₂ : CMatrix ι₂ ι₂) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]; ring

/-- **GENERALIZED `D * g` `A₀`-AMPLIFICATION INTO `orbitEffectSpan` (SITE A, `B₀ = 1`):**
For EVERY admitted Alice gate `g`, EVERY `A₀ : QMat`, and EVERY `X ∈ Ker_T`, BOTH `reHerm` and
`imHerm` of `(M_1^X(g; U_Aᴴ A₀ U_A) - M_1^X(g; A₀)) ⊗ₖ 1` lie in `orbitEffectSpan ctx`! -/
theorem alice_dg_obs_diff_tensor_one_mem_orbitEffectSpan
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (g : SiteGate B) (hgMem : localLiftA g ∈ ctx.G)
    (A₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
    let Δ := aliceOrderObsContract g X (U_Aᴴ * A₀ * U_A) 1 - aliceOrderObsContract g X A₀ 1
    reHerm Δ ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx ∧
    imHerm Δ ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx := by
  intro U_A Δ
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUB_u : U_Bᴴ * (1 : QMat) * U_B = 1 := by
    rw [Matrix.mul_one]
    calc U_Bᴴ * U_B = (ctx.LB 1)ᴴ * (ctx.LB 0 * (ctx.LB 0)ᴴ) * ctx.LB 1 := by
            simp only [U_B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLB_unit 0).2, Matrix.mul_one, (ctx.hLB_unit 1).1]
  have hB1 : ctx.LB 0 * (1 : QMat) * (ctx.LB 0)ᴴ = 1 := by
    rw [Matrix.mul_one, (ctx.hLB_unit 0).2]
  have hDiff := matterContract_D_sub_localLiftA_general_seed ctx g A₀ 1 X
  dsimp only at hDiff
  rw [hB1, hUB_u, ← sub_kronecker'] at hDiff
  have hW1 : D * localLiftA g ∈ ctx.G := ctx.hG_mul D ctx.hD_mem (localLiftA g) hgMem
  have hO1 : IsNativeSeed (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (1 : QMat)) ⊗ₖ
      (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hO2 : IsNativeSeed ((A₀ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hRe1 : reHerm (matterContract (D * localLiftA g)
      (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨D * localLiftA g, hW1, _, hO1, X, hX, Or.inl rfl⟩
  have hRe2 : reHerm (matterContract (localLiftA g)
      ((A₀ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨localLiftA g, hgMem, _, hO2, X, hX, Or.inl rfl⟩
  have hIm1 : imHerm (matterContract (D * localLiftA g)
      (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨D * localLiftA g, hW1, _, hO1, X, hX, Or.inr rfl⟩
  have hIm2 : imHerm (matterContract (localLiftA g)
      ((A₀ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨localLiftA g, hgMem, _, hO2, X, hX, Or.inr rfl⟩
  constructor
  · rw [← reHerm_kronecker_right_herm Matrix.isHermitian_one]
    change reHerm (Δ ⊗ₖ (1 : QMat)) ∈ orbitEffectSpan ctx
    rw [← hDiff, reHerm_sub]
    exact Submodule.sub_mem _ hRe1 hRe2
  · rw [← imHerm_kronecker_right_herm Matrix.isHermitian_one]
    change imHerm (Δ ⊗ₖ (1 : QMat)) ∈ orbitEffectSpan ctx
    rw [← hDiff, imHerm_sub]
    exact Submodule.sub_mem _ hIm1 hIm2

/-- Exact Bob mirror of `alice_dg_obs_diff_tensor_one_mem_orbitEffectSpan`. -/
theorem bob_dg_obs_diff_tensor_one_mem_orbitEffectSpan
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hL : SiteGate B) (hhMem : localLiftB hL ∈ ctx.G)
    (B₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
    let Δ := bobOrderObsContract hL X (U_Bᴴ * B₀ * U_B) 1 - bobOrderObsContract hL X B₀ 1
    (1 : QMat) ⊗ₖ reHerm Δ ∈ orbitEffectSpan ctx ∧
    (1 : QMat) ⊗ₖ imHerm Δ ∈ orbitEffectSpan ctx := by
  intro U_B Δ
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
  have hUA_u : U_Aᴴ * (1 : QMat) * U_A = 1 := by
    rw [Matrix.mul_one]
    calc U_Aᴴ * U_A = (ctx.LA 1)ᴴ * (ctx.LA 0 * (ctx.LA 0)ᴴ) * ctx.LA 1 := by
            simp only [U_A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLA_unit 0).2, Matrix.mul_one, (ctx.hLA_unit 1).1]
  have hA1 : ctx.LA 0 * (1 : QMat) * (ctx.LA 0)ᴴ = 1 := by
    rw [Matrix.mul_one, (ctx.hLA_unit 0).2]
  have hDiff := matterContract_D_sub_localLiftB_general_seed ctx hL 1 B₀ X
  dsimp only at hDiff
  rw [hA1, hUA_u, ← kronecker_sub'] at hDiff
  have hW1 : D * localLiftB hL ∈ ctx.G := ctx.hG_mul D ctx.hD_mem (localLiftB hL) hhMem
  have hO1 : IsNativeSeed (((1 : QMat) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
      (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hO2 : IsNativeSeed (((1 : QMat) ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hRe1 : reHerm (matterContract (D * localLiftB hL)
      (((1 : QMat) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨D * localLiftB hL, hW1, _, hO1, X, hX, Or.inl rfl⟩
  have hRe2 : reHerm (matterContract (localLiftB hL)
      (((1 : QMat) ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨localLiftB hL, hhMem, _, hO2, X, hX, Or.inl rfl⟩
  have hIm1 : imHerm (matterContract (D * localLiftB hL)
      (((1 : QMat) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨D * localLiftB hL, hW1, _, hO1, X, hX, Or.inr rfl⟩
  have hIm2 : imHerm (matterContract (localLiftB hL)
      (((1 : QMat) ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨localLiftB hL, hhMem, _, hO2, X, hX, Or.inr rfl⟩
  constructor
  · rw [← reHerm_kronecker_left_herm Matrix.isHermitian_one]
    change reHerm ((1 : QMat) ⊗ₖ Δ) ∈ orbitEffectSpan ctx
    rw [← hDiff, reHerm_sub]
    exact Submodule.sub_mem _ hRe1 hRe2
  · rw [← imHerm_kronecker_left_herm Matrix.isHermitian_one]
    change imHerm ((1 : QMat) ⊗ₖ Δ) ∈ orbitEffectSpan ctx
    rw [← hDiff, imHerm_sub]
    exact Submodule.sub_mem _ hIm1 hIm2

/-- **U_A-AXIS GENERALIZED `D * g` PULLBACK:** Whenever `A₀` commutes with `U_A`
(`U_Aᴴ * A₀ * U_A = A₀`), `M_1^X(g; A₀) ⊗ₖ conjDiff U_B B₀ ∈ orbitEffectSpan ctx`! -/
theorem alice_dg_axis_obs_pullback_mem_orbitEffectSpan
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (g : SiteGate B) (hgMem : localLiftA g ∈ ctx.G)
    (A₀ B₀ : QMat) (hB₀ : B₀.IsHermitian)
    (hFixA : ((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₀ * ((ctx.LA 0)ᴴ * ctx.LA 1) = A₀)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    reHerm (aliceOrderObsContract g X A₀ 1) ⊗ₖ conjDiff ((ctx.LB 0)ᴴ * ctx.LB 1) B₀ ∈
        orbitEffectSpan ctx ∧
    imHerm (aliceOrderObsContract g X A₀ 1) ⊗ₖ conjDiff ((ctx.LB 0)ᴴ * ctx.LB 1) B₀ ∈
        orbitEffectSpan ctx := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
  have hDiff := matterContract_D_sub_localLiftA_general_seed ctx g A₀ B₀ X
  dsimp only at hDiff
  rw [hFixA, ← kronecker_sub'] at hDiff
  have hW1 : D * localLiftA g ∈ ctx.G := ctx.hG_mul D ctx.hD_mem (localLiftA g) hgMem
  have hO1 : IsNativeSeed (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
      (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hO2 : IsNativeSeed ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hRe1 : reHerm (matterContract (D * localLiftA g)
      (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
        (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨D * localLiftA g, hW1, _, hO1, X, hX, Or.inl rfl⟩
  have hRe2 : reHerm (matterContract (localLiftA g)
      ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨localLiftA g, hgMem, _, hO2, X, hX, Or.inl rfl⟩
  have hIm1 : imHerm (matterContract (D * localLiftA g)
      (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
        (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨D * localLiftA g, hW1, _, hO1, X, hX, Or.inr rfl⟩
  have hIm2 : imHerm (matterContract (localLiftA g)
      ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨localLiftA g, hgMem, _, hO2, X, hX, Or.inr rfl⟩
  have hCD : (conjDiff U_B B₀).IsHermitian := conjDiff_isHermitian U_B B₀ hB₀
  constructor
  · rw [← reHerm_kronecker_right_herm hCD]
    change reHerm (aliceOrderObsContract g X A₀ 1 ⊗ₖ (U_Bᴴ * B₀ * U_B - B₀)) ∈ orbitEffectSpan ctx
    rw [← hDiff, reHerm_sub]
    exact Submodule.sub_mem _ hRe1 hRe2
  · rw [← imHerm_kronecker_right_herm hCD]
    change imHerm (aliceOrderObsContract g X A₀ 1 ⊗ₖ (U_Bᴴ * B₀ * U_B - B₀)) ∈ orbitEffectSpan ctx
    rw [← hDiff, imHerm_sub]
    exact Submodule.sub_mem _ hIm1 hIm2

/-- Exact Bob mirror of `alice_dg_axis_obs_pullback_mem_orbitEffectSpan`:
whenever `B₀` commutes with `U_B`, `conjDiff U_A A₀ ⊗ₖ N_1^X(hL; B₀) ∈ orbitEffectSpan ctx`! -/
theorem bob_dg_axis_obs_pullback_mem_orbitEffectSpan
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hL : SiteGate B) (hhMem : localLiftB hL ∈ ctx.G)
    (A₀ B₀ : QMat) (hA₀ : A₀.IsHermitian)
    (hFixB : ((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₀ * ((ctx.LB 0)ᴴ * ctx.LB 1) = B₀)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    conjDiff ((ctx.LA 0)ᴴ * ctx.LA 1) A₀ ⊗ₖ reHerm (bobOrderObsContract hL X B₀ 1) ∈
        orbitEffectSpan ctx ∧
    conjDiff ((ctx.LA 0)ᴴ * ctx.LA 1) A₀ ⊗ₖ imHerm (bobOrderObsContract hL X B₀ 1) ∈
        orbitEffectSpan ctx := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
  have hDiff := matterContract_D_sub_localLiftB_general_seed ctx hL A₀ B₀ X
  dsimp only at hDiff
  rw [hFixB, ← sub_kronecker'] at hDiff
  have hW1 : D * localLiftB hL ∈ ctx.G := ctx.hG_mul D ctx.hD_mem (localLiftB hL) hhMem
  have hO1 : IsNativeSeed (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
      (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hO2 : IsNativeSeed ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := Or.inr ⟨_, rfl⟩
  have hRe1 : reHerm (matterContract (D * localLiftB hL)
      (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
        (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨D * localLiftB hL, hW1, _, hO1, X, hX, Or.inl rfl⟩
  have hRe2 : reHerm (matterContract (localLiftB hL)
      ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨localLiftB hL, hhMem, _, hO2, X, hX, Or.inl rfl⟩
  have hIm1 : imHerm (matterContract (D * localLiftB hL)
      (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ
        (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨D * localLiftB hL, hW1, _, hO1, X, hX, Or.inr rfl⟩
  have hIm2 : imHerm (matterContract (localLiftB hL)
      ((A₀ ⊗ₖ B₀) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X) ∈
      orbitEffectSpan ctx := Submodule.subset_span ⟨localLiftB hL, hhMem, _, hO2, X, hX, Or.inr rfl⟩
  have hCD : (conjDiff U_A A₀).IsHermitian := conjDiff_isHermitian U_A A₀ hA₀
  constructor
  · rw [← reHerm_kronecker_left_herm hCD]
    change reHerm ((U_Aᴴ * A₀ * U_A - A₀) ⊗ₖ bobOrderObsContract hL X B₀ 1) ∈ orbitEffectSpan ctx
    rw [← hDiff, reHerm_sub]
    exact Submodule.sub_mem _ hRe1 hRe2
  · rw [← imHerm_kronecker_left_herm hCD]
    change imHerm ((U_Aᴴ * A₀ * U_A - A₀) ⊗ₖ bobOrderObsContract hL X B₀ 1) ∈ orbitEffectSpan ctx
    rw [← hDiff, imHerm_sub]
    exact Submodule.sub_mem _ hIm1 hIm2

/-- **DIRECT SPACELIKE `rk = 1` EQUATORIAL CLOSURE VIA `A₀`-AMPLIFIED CAUSAL PSD (SITE A):**
Closes spacelike `rk = 1` equatorial words (e.g., `W5`) whenever ANY `A₀ : QMat` yields a causal
Bloch-cone amplified difference `M_1^X(g; U_Aᴴ A₀ U_A) - M_1^X(g; A₀)`! -/
theorem false_of_alice_dg_obs_amp_causal_all_clocks
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : SiteGate B) (hgMem : localLiftA g ∈ ctx.G)
    (A₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (useIm : Bool)
    (hC0 :
      let Δ := aliceOrderObsContract g X (((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₀ * ((ctx.LA 0)ᴴ * ctx.LA 1)) 1 -
        aliceOrderObsContract g X A₀ 1
      eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 0 ≠ 0)
    (hCone :
      let Δ := aliceOrderObsContract g X (((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₀ * ((ctx.LA 0)ᴴ * ctx.LA 1)) 1 -
        aliceOrderObsContract g X A₀ 1
      eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 1 ^ 2 +
      eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 2 ^ 2 ≤
      eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 0 ^ 2) : False := by
  cases useIm
  · exact false_of_causal_bloch_cone_tensor_one_A ctx h _ (reHerm_isHermitian _)
      (alice_dg_obs_diff_tensor_one_mem_orbitEffectSpan ctx g hgMem A₀ X hX).1 hC0 hCone
  · exact false_of_causal_bloch_cone_tensor_one_A ctx h _ (imHerm_isHermitian _)
      (alice_dg_obs_diff_tensor_one_mem_orbitEffectSpan ctx g hgMem A₀ X hX).2 hC0 hCone

/-- Exact Bob mirror of `false_of_alice_dg_obs_amp_causal_all_clocks`. -/
theorem false_of_bob_dg_obs_amp_causal_all_clocks
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hL : SiteGate B) (hhMem : localLiftB hL ∈ ctx.G)
    (B₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (useIm : Bool)
    (hC0 :
      let Δ := bobOrderObsContract hL X (((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₀ * ((ctx.LB 0)ᴴ * ctx.LB 1)) 1 -
        bobOrderObsContract hL X B₀ 1
      eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 0 ≠ 0)
    (hCone :
      let Δ := bobOrderObsContract hL X (((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₀ * ((ctx.LB 0)ᴴ * ctx.LB 1)) 1 -
        bobOrderObsContract hL X B₀ 1
      eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 1 ^ 2 +
      eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 2 ^ 2 ≤
      eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 0 ^ 2) : False := by
  cases useIm
  · exact false_of_causal_bloch_cone_tensor_one_B ctx h _ (reHerm_isHermitian _)
      (bob_dg_obs_diff_tensor_one_mem_orbitEffectSpan ctx hL hhMem B₀ X hX).1 hC0 hCone
  · exact false_of_causal_bloch_cone_tensor_one_B ctx h _ (imHerm_isHermitian _)
      (bob_dg_obs_diff_tensor_one_mem_orbitEffectSpan ctx hL hhMem B₀ X hX).2 hC0 hCone

/-! ## Section 4: `rk = 0` Order-Preserving, Mixed-Axis & Single-Letter Off-Phase Pop Closures + ZERO-`hEqCtx` Master -/

/-- **MIXED-AXIS NON-EQUATORIAL CLOCK-A EXCLUSION OF CROSS-ORDER OFF-PHASE ALICE BLOCKS:**
Whenever Alice's own relative clock `(ctx.LA 0)ᴴ * ctx.LA 1` has a non-equatorial Bloch axis
(`00 ≠ 11`), EVERY admitted Alice gate `g` has ZERO cross-order off-phase Heisenberg block! -/
theorem cross_order_off_phase_zero_of_non_equatorial_clockA
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hNonEqA : ((ctx.LA 0)ᴴ * ctx.LA 1) 0 0 ≠ ((ctx.LA 0)ᴴ * ctx.LA 1) 1 1)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Bus B) (hCross : i.1 ≠ j.1) (hOff : h.H i j = 0) (O : QMat) :
    siteHeisenbergBlock g i j O = 0 := by
  by_contra hNe
  obtain ⟨s, _, hZ, _⟩ := eqeq_localA_cross_order_z_control ctx h g hg O i j hCross hOff hNe
  exact hNonEqA (z_control_relClock_diag_eq ctx.LA (ctx.hLA_unit 0).1 s hZ)

/-- Exact Bob mirror: whenever Bob's relative clock is non-equatorial, EVERY admitted Bob gate has
ZERO cross-order off-phase Heisenberg block! -/
theorem cross_order_off_phase_zero_of_non_equatorial_clockB
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hNonEqB : ((ctx.LB 0)ᴴ * ctx.LB 1) 0 0 ≠ ((ctx.LB 0)ᴴ * ctx.LB 1) 1 1)
    (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
    (i j : Bus B) (hCross : i.1 ≠ j.1) (hOff : h.H i j = 0) (O : QMat) :
    siteHeisenbergBlock hL i j O = 0 := by
  by_contra hNe
  obtain ⟨s, _, hZ, _⟩ := eqeq_localB_cross_order_z_control ctx h hL hh O i j hCross hOff hNe
  exact hNonEqB (z_control_relClock_diag_eq ctx.LB (ctx.hLB_unit 0).1 s hZ)

/-- **`rk = 0` ORDER-PRESERVING ALICE GATE INACTIVITY (CROSS-ORDER `H`, NON-Z-NORMALIZING CLOCK):**
Whenever every `H`-edge is cross-order (AUTOMATIC on `|B| = 2`!) and `ctx.LA` does not normalize
`pauliZ` on either order branch, EVERY order-preserving admitted Alice gate `g`
(`∀ k i, k.1 ≠ i.1 → siteFiber g k i = 0`) is AUTOMATICALLY INACTIVE (`HasDiagonalMediatorOrbit g`)! -/
theorem order_preserving_alice_inactive_of_cross_order_H_non_z_norm
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hCrossH : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
    (hClockA : ∀ (c : Qubit) (s : ℂ), (s = 1 ∨ s = -1) →
      (ctx.LA c)ᴴ * pauliZ * ctx.LA c ≠ s • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hOrdPres : ∀ k i : Bus B, k.1 ≠ i.1 → siteFiber g k i = 0) :
    HasDiagonalMediatorOrbit g := by
  intro O a b i j hij
  have hBlkZero : siteHeisenbergBlock g i j O = 0 := by
    by_cases hSame : i.1 = j.1
    · have hOff : h.H i j = 0 := by
        by_contra hEdge; exact hCrossH i j hEdge hSame
      by_contra hNe
      obtain ⟨s, hs, hTr⟩ := eqeq_localA_off_phase_clock_transport ctx h g hg O i j hij hOff hNe
      rw [hSame] at hTr
      exact hClockA j.1 s hs hTr
    · rw [siteHeisenbergBlock_eq_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k.1 = i.1
      · have hkj : k.1 ≠ j.1 := hki ▸ hSame
        rw [hOrdPres k j hkj, Matrix.mul_zero]
      · rw [hOrdPres k i hki, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
  exact congrFun (congrFun hBlkZero a) b

/-- Contrapositive `False` return for active `rk = 0` order-preserving Alice gates! -/
theorem false_of_active_order_preserving_alice_of_cross_order_H_non_z_norm
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hCrossH : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
    (hClockA : ∀ (c : Qubit) (s : ℂ), (s = 1 ∨ s = -1) →
      (ctx.LA c)ᴴ * pauliZ * ctx.LA c ≠ s • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hOrdPres : ∀ k i : Bus B, k.1 ≠ i.1 → siteFiber g k i = 0)
    (hAct : ¬ HasDiagonalMediatorOrbit g) : False :=
  hAct (order_preserving_alice_inactive_of_cross_order_H_non_z_norm ctx h hCrossH hClockA g hg hOrdPres)

/-- Exact Bob mirror: `rk = 0` order-preserving Bob gate inactivity! -/
theorem order_preserving_bob_inactive_of_cross_order_H_non_z_norm
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hCrossH : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
    (hClockB : ∀ (c : Qubit) (s : ℂ), (s = 1 ∨ s = -1) →
      (ctx.LB c)ᴴ * pauliZ * ctx.LB c ≠ s • pauliZ)
    (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
    (hOrdPres : ∀ k i : Bus B, k.1 ≠ i.1 → siteFiber hL k i = 0) :
    HasDiagonalMediatorOrbit hL := by
  intro O a b i j hij
  have hBlkZero : siteHeisenbergBlock hL i j O = 0 := by
    by_cases hSame : i.1 = j.1
    · have hOff : h.H i j = 0 := by
        by_contra hEdge; exact hCrossH i j hEdge hSame
      by_contra hNe
      obtain ⟨s, hs, hTr⟩ := eqeq_localB_off_phase_clock_transport ctx h hL hh O i j hij hOff hNe
      rw [hSame] at hTr
      exact hClockB j.1 s hs hTr
    · rw [siteHeisenbergBlock_eq_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k.1 = i.1
      · have hkj : k.1 ≠ j.1 := hki ▸ hSame
        rw [hOrdPres k j hkj, Matrix.mul_zero]
      · rw [hOrdPres k i hki, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
  exact congrFun (congrFun hBlkZero a) b

/-- Contrapositive `False` return for active `rk = 0` order-preserving Bob gates! -/
theorem false_of_active_order_preserving_bob_of_cross_order_H_non_z_norm
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hCrossH : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
    (hClockB : ∀ (c : Qubit) (s : ℂ), (s = 1 ∨ s = -1) →
      (ctx.LB c)ᴴ * pauliZ * ctx.LB c ≠ s • pauliZ)
    (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
    (hOrdPres : ∀ k i : Bus B, k.1 ≠ i.1 → siteFiber hL k i = 0)
    (hAct : ¬ HasDiagonalMediatorOrbit hL) : False :=
  hAct (order_preserving_bob_inactive_of_cross_order_H_non_z_norm ctx h hCrossH hClockB hL hh hOrdPres)

/-- **SINGLE-LETTER FORWARD OFF-PHASE POPULATION GRAM CLOSURE (SITE A, ALL CLOCKS, ZERO `PosDef`):**
Directly closes any Alice gate `g` (`localLiftA g ∈ ctx.G`) with nonzero forward off-phase
population Gram contraction `(matterMarginalA ω * ((siteFiber g k i)ᴴ * siteFiber g k j)).trace ≠ 0`! -/
theorem false_of_localA_off_phase_pop_gram_ne_zero
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j k : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (hNe : (matterMarginalA ctx.ω.matrix * ((siteFiber g k i)ᴴ * siteFiber g k j)).trace ≠ 0) :
    False :=
  hNe (eqeq_localA_off_phase_weighted_fiber_gram_zero ctx h g hg i j hij hOff k)

private lemma localLiftA_conjTranspose {B : Type} [Fintype B] [DecidableEq B] (g : SiteGate B) :
    localLiftA gᴴ = (localLiftA g)ᴴ := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [Matrix.conjTranspose_apply, localLiftA_apply]
  by_cases hb : b1 = b2
  · subst hb; simp
  · simp [hb, Ne.symm hb]

private lemma localLiftB_conjTranspose {B : Type} [Fintype B] [DecidableEq B] (hL : SiteGate B) :
    localLiftB hLᴴ = (localLiftB hL)ᴴ := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [Matrix.conjTranspose_apply, localLiftB_apply]
  by_cases ha : a1 = a2
  · subst ha; simp
  · simp [ha, Ne.symm ha]

private lemma siteFiber_conjTranspose {B : Type} [Fintype B] [DecidableEq B]
    (g : SiteGate B) (k i : Bus B) :
    siteFiber gᴴ k i = (siteFiber g i k)ᴴ := by
  ext a b; simp [siteFiber, Matrix.conjTranspose_apply]

/-- **SINGLE-LETTER ADJOINT OFF-PHASE POPULATION GRAM CLOSURE (SITE A, CLOSES `W1, W2, W4, W6, W7`!):**
For ANY admitted Alice gate `g` (`localLiftA g ∈ ctx.G`), ANY `k : Bus B`, and ANY off-phase pair
`u ≠ v` (`h.H u v = 0`), if `(matterMarginalA ω * (siteFiber g u k * (siteFiber g v k)ᴴ)).trace ≠ 0`,
then `False` unconditionally (ZERO `PosDef`, ALL clock axes — equatorial, non-equatorial, mixed-axis)! -/
theorem false_of_localA_adj_off_phase_pop_gram_ne_zero
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (u v k : Bus B) (huv : u ≠ v) (hOff : h.H u v = 0)
    (hNe : (matterMarginalA ctx.ω.matrix * (siteFiber g u k * (siteFiber g v k)ᴴ)).trace ≠ 0) :
    False := by
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hZero := eqeq_localA_off_phase_weighted_fiber_gram_zero ctx h gᴴ hgH u v huv hOff k
  rw [siteFiber_conjTranspose, siteFiber_conjTranspose, Matrix.conjTranspose_conjTranspose] at hZero
  exact hNe hZero

/-- Exact Bob forward off-phase population Gram closure. -/
theorem false_of_localB_off_phase_pop_gram_ne_zero
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
    (i j k : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (hNe : (matterMarginalA ctx.swap.ω.matrix * ((siteFiber hL k i)ᴴ * siteFiber hL k j)).trace ≠ 0) :
    False :=
  hNe (eqeq_localB_off_phase_weighted_fiber_gram_zero ctx h hL hh i j hij hOff k)

/-- Exact Bob adjoint off-phase population Gram closure. -/
theorem false_of_localB_adj_off_phase_pop_gram_ne_zero
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
    (u v k : Bus B) (huv : u ≠ v) (hOff : h.H u v = 0)
    (hNe : (matterMarginalA ctx.swap.ω.matrix * (siteFiber hL u k * (siteFiber hL v k)ᴴ)).trace ≠ 0) :
    False := by
  have hhH : localLiftB hLᴴ ∈ ctx.G := by
    rw [localLiftB_conjTranspose]; exact ctx.hG_adj _ hh
  have hZero := eqeq_localB_off_phase_weighted_fiber_gram_zero ctx h hLᴴ hhH u v huv hOff k
  rw [siteFiber_conjTranspose, siteFiber_conjTranspose, Matrix.conjTranspose_conjTranspose] at hZero
  exact hNe hZero

/-- **Unified Wave-C Exit Disjunction (`Rank1DispatchRigidityExit`):**
Strictly extends frozen Module #191's `ActiveWordRigidityExit` with:
1. Causal Bloch-cone equatorial PSD kills (both direct `A₀ = 1` AND generalized `D * g` `A₀`-amplified),
2. Active `rk = 0` order-preserving Alice/Bob exclusion under cross-order `H` & non-Z-normalizing clocks,
3. Single-letter forward & adjoint off-phase population Gram closures on Alice and Bob! -/
inductive Rank1DispatchRigidityExit {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (wordLetters temporalLetters : List (LocalLetter B)) : Prop
  | ofActiveWord (hExit : ActiveWordRigidityExit ctx h wordLetters temporalLetters)
  | aliceOrderCausalAllClocks
      (g : SiteGate B) (hgMem : localLiftA g ∈ ctx.G)
      (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
      (useIm : Bool)
      (hC0 : eqCoord1 (if useIm then imHerm (aliceOrderContract g X 1)
                       else reHerm (aliceOrderContract g X 1)) 0 ≠ 0)
      (hCone : eqCoord1 (if useIm then imHerm (aliceOrderContract g X 1)
                         else reHerm (aliceOrderContract g X 1)) 1 ^ 2 +
               eqCoord1 (if useIm then imHerm (aliceOrderContract g X 1)
                         else reHerm (aliceOrderContract g X 1)) 2 ^ 2 ≤
               eqCoord1 (if useIm then imHerm (aliceOrderContract g X 1)
                         else reHerm (aliceOrderContract g X 1)) 0 ^ 2)
  | bobOrderCausalAllClocks
      (hL : SiteGate B) (hhMem : localLiftB hL ∈ ctx.G)
      (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
      (useIm : Bool)
      (hC0 : eqCoord1 (if useIm then imHerm (bobOrderContract hL X 1)
                       else reHerm (bobOrderContract hL X 1)) 0 ≠ 0)
      (hCone : eqCoord1 (if useIm then imHerm (bobOrderContract hL X 1)
                         else reHerm (bobOrderContract hL X 1)) 1 ^ 2 +
               eqCoord1 (if useIm then imHerm (bobOrderContract hL X 1)
                         else reHerm (bobOrderContract hL X 1)) 2 ^ 2 ≤
               eqCoord1 (if useIm then imHerm (bobOrderContract hL X 1)
                         else reHerm (bobOrderContract hL X 1)) 0 ^ 2)
  | aliceObsAmpCausalAllClocks
      (g : SiteGate B) (hgMem : localLiftA g ∈ ctx.G)
      (A₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
      (useIm : Bool)
      (hC0 :
        let Δ := aliceOrderObsContract g X (((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₀ * ((ctx.LA 0)ᴴ * ctx.LA 1)) 1 -
          aliceOrderObsContract g X A₀ 1
        eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 0 ≠ 0)
      (hCone :
        let Δ := aliceOrderObsContract g X (((ctx.LA 0)ᴴ * ctx.LA 1)ᴴ * A₀ * ((ctx.LA 0)ᴴ * ctx.LA 1)) 1 -
          aliceOrderObsContract g X A₀ 1
        eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 1 ^ 2 +
        eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 2 ^ 2 ≤
        eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 0 ^ 2)
  | bobObsAmpCausalAllClocks
      (hL : SiteGate B) (hhMem : localLiftB hL ∈ ctx.G)
      (B₀ : QMat) (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
      (useIm : Bool)
      (hC0 :
        let Δ := bobOrderObsContract hL X (((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₀ * ((ctx.LB 0)ᴴ * ctx.LB 1)) 1 -
          bobOrderObsContract hL X B₀ 1
        eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 0 ≠ 0)
      (hCone :
        let Δ := bobOrderObsContract hL X (((ctx.LB 0)ᴴ * ctx.LB 1)ᴴ * B₀ * ((ctx.LB 0)ᴴ * ctx.LB 1)) 1 -
          bobOrderObsContract hL X B₀ 1
        eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 1 ^ 2 +
        eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 2 ^ 2 ≤
        eqCoord1 (if useIm then imHerm Δ else reHerm Δ) 0 ^ 2)
  | activeOrderPreservingAlice
      (hCrossH : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
      (hClockA : ∀ (c : Qubit) (s : ℂ), (s = 1 ∨ s = -1) →
        (ctx.LA c)ᴴ * pauliZ * ctx.LA c ≠ s • pauliZ)
      (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
      (hOrdPres : ∀ k i : Bus B, k.1 ≠ i.1 → siteFiber g k i = 0)
      (hAct : ¬ HasDiagonalMediatorOrbit g)
  | activeOrderPreservingBob
      (hCrossH : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
      (hClockB : ∀ (c : Qubit) (s : ℂ), (s = 1 ∨ s = -1) →
        (ctx.LB c)ᴴ * pauliZ * ctx.LB c ≠ s • pauliZ)
      (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
      (hOrdPres : ∀ k i : Bus B, k.1 ≠ i.1 → siteFiber hL k i = 0)
      (hAct : ¬ HasDiagonalMediatorOrbit hL)
  | localAOffPhasePopGram
      (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
      (i j k : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
      (hNe : (matterMarginalA ctx.ω.matrix * ((siteFiber g k i)ᴴ * siteFiber g k j)).trace ≠ 0)
  | localAAdjOffPhasePopGram
      (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
      (u v k : Bus B) (huv : u ≠ v) (hOff : h.H u v = 0)
      (hNe : (matterMarginalA ctx.ω.matrix * (siteFiber g u k * (siteFiber g v k)ᴴ)).trace ≠ 0)
  | localBOffPhasePopGram
      (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
      (i j k : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
      (hNe : (matterMarginalA ctx.swap.ω.matrix * ((siteFiber hL k i)ᴴ * siteFiber hL k j)).trace ≠ 0)
  | localBAdjOffPhasePopGram
      (hL : SiteGate B) (hh : localLiftB hL ∈ ctx.G)
      (u v k : Bus B) (huv : u ≠ v) (hOff : h.H u v = 0)
      (hNe : (matterMarginalA ctx.swap.ω.matrix * (siteFiber hL u k * (siteFiber hL v k)ᴴ)).trace ≠ 0)

/-- Branch-local discharge of `Rank1DispatchRigidityExit` to `False` (ZERO `PosDef`, arbitrary `|B| ≥ 1`). -/
theorem eqeq_rank1_dispatch_rigidity {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hW : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hD : ∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G)
    (hT_word : localCircuit wordLetters = ctx.T)
    (hD_word : localCircuit temporalLetters = sharedTemporalOp (B := B) ctx.LA ctx.LB)
    (hExit : Rank1DispatchRigidityExit ctx h wordLetters temporalLetters) : False := by
  cases hExit with
  | ofActiveWord hA =>
      exact eqeq_active_word_rigidity ctx h wordLetters temporalLetters hW hD hT_word hD_word hA
  | aliceOrderCausalAllClocks g hgMem X hX useIm hC0 hCone =>
      exact false_of_alice_order_causal_all_clocks ctx h g hgMem X hX useIm hC0 hCone
  | bobOrderCausalAllClocks hL hhMem X hX useIm hC0 hCone =>
      exact false_of_bob_order_causal_all_clocks ctx h hL hhMem X hX useIm hC0 hCone
  | aliceObsAmpCausalAllClocks g hgMem A₀ X hX useIm hC0 hCone =>
      exact false_of_alice_dg_obs_amp_causal_all_clocks ctx h g hgMem A₀ X hX useIm hC0 hCone
  | bobObsAmpCausalAllClocks hL hhMem B₀ X hX useIm hC0 hCone =>
      exact false_of_bob_dg_obs_amp_causal_all_clocks ctx h hL hhMem B₀ X hX useIm hC0 hCone
  | activeOrderPreservingAlice hCrossH hClockA g hg hOrdPres hAct =>
      exact false_of_active_order_preserving_alice_of_cross_order_H_non_z_norm
        ctx h hCrossH hClockA g hg hOrdPres hAct
  | activeOrderPreservingBob hCrossH hClockB hL hh hOrdPres hAct =>
      exact false_of_active_order_preserving_bob_of_cross_order_H_non_z_norm
        ctx h hCrossH hClockB hL hh hOrdPres hAct
  | localAOffPhasePopGram g hg i j k hij hOff hNe =>
      exact false_of_localA_off_phase_pop_gram_ne_zero ctx h g hg i j k hij hOff hNe
  | localAAdjOffPhasePopGram g hg u v k huv hOff hNe =>
      exact false_of_localA_adj_off_phase_pop_gram_ne_zero ctx h g hg u v k huv hOff hNe
  | localBOffPhasePopGram hL hh i j k hij hOff hNe =>
      exact false_of_localB_off_phase_pop_gram_ne_zero ctx h hL hh i j k hij hOff hNe
  | localBAdjOffPhasePopGram hL hh u v k huv hOff hNe =>
      exact false_of_localB_adj_off_phase_pop_gram_ne_zero ctx h hL hh u v k huv hOff hNe

/-- **ZERO-`hEqCtx` MASTER MODEL CONSUMER (`quantum_strict_b2_r3_eq_eq_dispatcher_master_not_gie`):**
COMPLETELY ELIMINATES `hEqCtx`! Takes only the bare gauge-invariant upstream `UpstreamEqEqChart ctx`
predicate (from the actual B2R3 `Le2` rank-3 equatorial chart) plus `Rank1DispatchRigidityExit`
(or inactive-site PPT, transported back to `ctx` via `partialTranspose_conj_local_posSemidef`),
directly returning `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` with
ZERO `PosDef` and ZERO canonical-arm assumption! -/
theorem quantum_strict_b2_r3_eq_eq_dispatcher_master_not_gie
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hUpstream : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        UpstreamEqEqChart ctx)
    (hRigidity : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest))
        (UA UB : QMat) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1)
        (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
        (h : EquatorialMatchingContext (ctxConjLocalAB_r3 ctx UA UB hUA hUB))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
        let wordLetters' := wordLetters.map (localLetterConjAB UA UB)
        let temporalLetters' := temporalLetters.map (localLetterConjAB UA UB)
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) → (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        Rank1DispatchRigidityExit ctx' h wordLetters' temporalLetters' ∨
        ((∀ g, localLiftA g ∈ ctx'.G → HasDiagonalMediatorOrbit g) ∧
         (∀ g, localLiftB g ∈ ctx'.G → HasDiagonalMediatorOrbit g))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters, hOrder, hω, hW, hD, hT, hDword,
    hReidx, hOut⟩ := quantum_model_to_context_with_temporal_word kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hChart := hUpstream rest hrest e ctx hOrder hω hReidx
  obtain ⟨UA, UB, hUA, hUB, hEqCtx', hW', hD', hT', hDword', hPPTBack⟩ :=
    eqEq_context_of_upstream_chart ctx hChart wordLetters temporalLetters hW hD hT hDword
  let ctx' := ctxConjLocalAB_r3 ctx UA UB hUA hUB
  let wordLetters' := wordLetters.map (localLetterConjAB UA UB)
  let temporalLetters' := temporalLetters.map (localLetterConjAB UA UB)
  rcases hRigidity rest hrest e ctx UA UB hUA hUB hEqCtx' wordLetters temporalLetters
    hOrder hω hW hD hT hDword hReidx with hExit | ⟨hOffA, hOffB⟩
  · exact False.elim (eqeq_rank1_dispatch_rigidity ctx' hEqCtx' wordLetters' temporalLetters'
      hW' hD' hT' hDword' hExit)
  · apply not_gie_of_ppt_return m
    rw [← hOut, ← hT]
    apply hPPTBack (m.point.mediator.reindex e).matrix
    exact r3_le2_full_word_ppt_of_inactive_sites ctx' hEqCtx'.H hEqCtx'.hermitian
      hEqCtx'.diagonal_zero hEqCtx'.nonzero hEqCtx'.kernel hEqCtx'.small
      ((hEqCtx'.sliceA _).mpr (by simp)) ((hEqCtx'.sliceA _).mpr (by simp))
      ((hEqCtx'.sliceB _).mpr (by simp)) ((hEqCtx'.sliceB _).mpr (by simp))
      hOffA hOffB wordLetters' hW' _ (m.point.mediator.reindex e).positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqRank1AndDispatchClose
