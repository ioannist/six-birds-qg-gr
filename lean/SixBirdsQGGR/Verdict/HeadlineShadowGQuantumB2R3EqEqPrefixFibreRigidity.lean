import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqQuotientCert

/-!
# Literal Prefix-Clock Pullback Orbit, Coincident-Safe Vandermonde Spectral Separation,
Singular-Support Rigidity, Matter-Factoring Prefix/Terminal Exclusions, and Consumer
for `V2.V.ROWS.Q.3.EQ_EQ`

**Wave:** `WAVE-20261202A-EQEQ-PREFIX-CLOCK-FIBRE-RIGIDITY-NEON`
**Leaf:** `V2.V.ROWS.Q.3.EQ_EQ`
**Route:** `ROUTE-EQEQ-LITERAL-PREFIX-CLOCK-FIBRE-RIGIDITY`

## Architecture (Strictly Additive over Frozen `HeadlineShadowGQuantumB2R3EqEqQuotientCert`,
Arbitrary Finite Nonempty `B`, ZERO `PosDef`, ZERO Canonical-Arm Assumption)

1. **Section 1 — Literal Prefix-Clock Pullback Pool (`InLiteralPrefixPool`) & `signedOrbitSubspace Γ` Bridge:**
   - Defines `InLiteralPrefixPool wordLetters temporalLetters W` capturing `1`, every letter, prefix,
     and suffix of BOTH `wordLetters` and `temporalLetters`, and all their adjoints.
   - Proves unconditionally (`conjAct_prefixClock_mem_signedOrbitSubspace`) that for EVERY
     `p, q ∈ InLiteralPrefixPool wordLetters temporalLetters`, EVERY `j : ℕ`, and EVERY Hermitian
     native seed `O` (`O.IsHermitian ∧ IsNativeSeed O`),
     `conjAct (p * (localCircuit temporalLetters ^ j) * qᴴ) O ∈ signedOrbitSubspace Γ` where
     `Γ = ((wordLetters ++ temporalLetters).map LocalLetter.toMatrix).toFinset`.
   - Feeds directly into frozen `false_of_coupledKernelResidual_ne_zero` and `false_of_eqEq_quotientCert`
     (discharging the LEFT disjunct of `hCert`!).

2. **Section 2 — Uniform Coincident-Safe Clock-Spectral Vandermonde Resonance Separation:**
   - Proves elementary `2 × 2` unitary diagonalization (`unitary2_diag`) and lifts it via
     `ctx.hLA_sim`, `ctx.hLB_sim` to a common 4-eigenvalue spectral decomposition of BOTH clock
     branches `L_0 = LA 0 ⊗ₖ LB 0` and `L_1 = LA 1 ⊗ₖ LB 1` (handling **coincident clock spectra**
     with ZERO non-degeneracy assumption!).
   - Defines the coincident-grouped resonance mode `clockResonanceMode` over the finite set `R` of
     distinct eigenvalue ratios (`R.card ≤ 16 < 64`, uniform in `B`!).
   - Proves exact finite-set Vandermonde elimination (`vandermonde_finset_eq_zero`) and applies it
     to `coupledKernelResidual`: vanishing of `coupledKernelResidual ctx.ω.matrix h.H (conjAct (W * D ^ n) O)`
     for all `n < 16` (a strict subset of `n < 64`) forces EVERY distinct ratio mode `B_ζ(conjAct W O)`
     (`ζ ∈ R`) onto the 1D `H`-line (`clock_vandermonde_resonance_line`)! Contrapositively, ANY off-line
     resonance mode witnesses `∃ n < 16, coupledKernelResidual ≠ 0`, discharging the LEFT disjunct of `hCert`!

3. **Section 3 — Unconditional Singular-Support `Dg - g` Elimination, Commutant Guards & Non-Z-Normalizing Clocks:**
   - Completely removes `hFaith : ctx.ω.matrix.PosDef` from `false_of_alice_dg_elim` and
     `false_of_bob_dg_elim` (`false_of_alice_dg_elim_singular`, `false_of_bob_dg_elim_singular`),
     handling BOTH singular rank-3 and faithful rank-4 `ω`!
   - Proves self-contained ZERO-`PosDef` site-A and site-B relative-clock commutant guards
     (`false_of_relativeClockA_commutant_eqEq`, `false_of_relativeClockB_commutant_eqEq`) directly
     contradicting `ctx.hTO_not_same_ray_A` / `ctx.hTO_not_same_ray_B` on arbitrary-rank `ω`.
   - Proves `off_phase_heisenberg_zero_of_non_z_normalizing_clock_A` & `_B`: whenever
     `(LA c₁)ᴴ * pauliZ * LA c₂ ∉ {±pauliZ}` (resp. `LB`), every admitted local letter has zero
     off-phase Heisenberg block.

4. **Section 4 — Unconditional Arbitrary-Word Matter-Factoring Terminal & Prefix Closure (ZERO `PosDef`, ZERO `hCert`!):**
   - **`exists_adjoint_pop_residual_of_matter_factoring_terminal`** &
     **`false_of_matter_factoring_terminal_cross_order_edge`**: for EVERY finite nonempty `B`,
     BOTH singular rank-3 and faithful rank-4 `ω`, arbitrary literal `wordLetters` & `temporalLetters`,
     coincident or distinct clock spectra, twisted or canonical clock arms: if `ctx.T = V ⊗ₖ U`
     (unitary `V : PMat`, `U : CMatrix (Bus B) (Bus B)`) and `H` has any cross-order edge
     (AUTOMATIC on `|B| = 2` via `literal_eqeq_two_bus_sign_fiber_shape`!), constructs an explicit
     `k : Bus B` with `coupledKernelResidual ctx.ω.matrix h.H (conjAct ctx.Tᴴ (pop_k)) ≠ 0`,
     directly discharging `hCert` into `false_of_eqEq_quotientCert`!
   - **`exists_adjoint_pop_residual_of_matter_factoring_prefix_offphase_route`** &
     **`exists_pop_residual_of_matter_factoring_prefix_forward_offphase_mix`**: for ANY matter-factoring
     prefix `p = V ⊗ₖ U` in `InLiteralPrefixPool wordLetters temporalLetters` (or `ctx.G`) that routes
     an input label onto two distinct labels `(u, v)` with `h.H u v = 0` (the exact obstruction of the
     14-letter short-test survivor, generalized uniformly to arbitrary `B`, arbitrary word length,
     and singular/faithful `ω`), constructively produces `coupledKernelResidual ≠ 0`, discharging `hCert`!

5. **Section 5 — Master Branch-Local & Model-Level Rigidity Consumers (`eqeq_literal_prefix_clock_fibre_rigidity`,
   `quantum_strict_b2_r3_eq_eq_prefix_rigidity_not_gie`):**
   - Directly integrates all proved exits into frozen `false_of_eqEq_quotientCert` and
     `quantum_strict_b2_r3_eq_eq_quotientCert_not_gie` at exact `1 / 100, 1 / 1000`, retaining
     `ctx.T = reindexedCircuit m e m.core.word`, `wordLetters`, `temporalLetters`, ZERO `PosDef`,
     and ZERO canonical-arm assumption.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqPrefixFibreRigidity

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2FinishAll HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3EqEqZControl HeadlineShadowGQuantumB2R3EqEqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqEqSignFiber HeadlineShadowGQuantumB2R3EqEqConeDichotomy
open HeadlineShadowGQuantumB2R3EqEqFibreElim HeadlineShadowGQuantumB2R3EqEqObsGramian
open HeadlineShadowGQuantumB2R3EqEqMomentSep HeadlineShadowGQuantumB2R3EqEqQuotientCert
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

/-! ## Section 1: Literal Prefix-Clock Pullback Pool & `signedOrbitSubspace Γ` Membership -/

/-- A gate `W` is a literal factor of `word` if it is `1`, a single letter of `word`,
a prefix circuit, a suffix circuit, or the adjoint of any of these. -/
def IsLiteralWordFactor {B : Type} [Fintype B] [DecidableEq B]
    (word : List (LocalLetter B)) (W : Gate B) : Prop :=
  W = 1 ∨
  (∃ l ∈ word, W = l.toMatrix ∨ W = l.toMatrixᴴ) ∨
  (∃ pre suf : List (LocalLetter B), word = pre ++ suf ∧
    (W = localCircuit pre ∨ W = (localCircuit pre)ᴴ ∨
     W = localCircuit suf ∨ W = (localCircuit suf)ᴴ))

/-- The literal prefix-clock pool `P` built from BOTH `wordLetters` and `temporalLetters`
(identity, letters, prefixes, suffixes, and all their adjoints — ZERO canonical-arm smuggling). -/
def InLiteralPrefixPool {B : Type} [Fintype B] [DecidableEq B]
    (wordLetters temporalLetters : List (LocalLetter B)) (W : Gate B) : Prop :=
  IsLiteralWordFactor wordLetters W ∨ IsLiteralWordFactor temporalLetters W

/-- Literal generator finset `Γ` from `wordLetters ++ temporalLetters`. -/
def literalGenFinset {B : Type} [Fintype B] [DecidableEq B]
    (wordLetters temporalLetters : List (LocalLetter B)) : Finset (Gate B) :=
  ((wordLetters ++ temporalLetters).map LocalLetter.toMatrix).toFinset

/-- Native population seed `pop_k := I_4 ⊗ E_{k, k}`. -/
def popSeed {B : Type} [Fintype B] [DecidableEq B] (k : Bus B) : Gate B :=
  (1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)

theorem popSeed_isHermitian {B : Type} [Fintype B] [DecidableEq B] (k : Bus B) :
    (popSeed k).IsHermitian := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [popSeed, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.single_apply]
  by_cases hp : p = q <;> by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp [hp, hi, hj, eq_comm]

theorem popSeed_isNativeSeed {B : Type} [Fintype B] [DecidableEq B] (k : Bus B) :
    IsNativeSeed (popSeed k) :=
  Or.inl ⟨k, rfl⟩

theorem mem_literalGenFinset_of_word {B : Type} [Fintype B] [DecidableEq B]
    {wordLetters temporalLetters : List (LocalLetter B)} {l : LocalLetter B}
    (hl : l ∈ wordLetters) :
    l.toMatrix ∈ literalGenFinset wordLetters temporalLetters := by
  rw [literalGenFinset, List.mem_toFinset, List.mem_map]
  exact ⟨l, List.mem_append_left _ hl, rfl⟩

theorem mem_literalGenFinset_of_temporal {B : Type} [Fintype B] [DecidableEq B]
    {wordLetters temporalLetters : List (LocalLetter B)} {l : LocalLetter B}
    (hl : l ∈ temporalLetters) :
    l.toMatrix ∈ literalGenFinset wordLetters temporalLetters := by
  rw [literalGenFinset, List.mem_toFinset, List.mem_map]
  exact ⟨l, List.mem_append_right _ hl, rfl⟩

theorem literalGenFinset_subset_G {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (wordLetters temporalLetters : List (LocalLetter B))
    (hW : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hD : ∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) :
    ∀ g ∈ literalGenFinset wordLetters temporalLetters, g ∈ ctx.G := by
  intro g hg
  rw [literalGenFinset, List.mem_toFinset, List.mem_map] at hg
  obtain ⟨l, hl, rfl⟩ := hg
  rcases List.mem_append.mp hl with hlW | hlD
  · exact hW l hlW
  · exact hD l hlD

theorem one_mem_literalPrefixPool {B : Type} [Fintype B] [DecidableEq B]
    (wordLetters temporalLetters : List (LocalLetter B)) :
    InLiteralPrefixPool wordLetters temporalLetters 1 :=
  Or.inl (Or.inl rfl)

theorem fullWord_mem_literalPrefixPool {B : Type} [Fintype B] [DecidableEq B]
    (wordLetters temporalLetters : List (LocalLetter B)) :
    InLiteralPrefixPool wordLetters temporalLetters (localCircuit wordLetters) ∧
    InLiteralPrefixPool wordLetters temporalLetters (localCircuit wordLetters)ᴴ :=
  ⟨Or.inl (Or.inr (Or.inr ⟨wordLetters, [], (List.append_nil _).symm, Or.inl rfl⟩)),
   Or.inl (Or.inr (Or.inr ⟨wordLetters, [], (List.append_nil _).symm, Or.inr (Or.inl rfl)⟩))⟩

theorem inLiteralPrefixPool_adj {B : Type} [Fintype B] [DecidableEq B]
    {wordLetters temporalLetters : List (LocalLetter B)} {W : Gate B}
    (hW : InLiteralPrefixPool wordLetters temporalLetters W) :
    InLiteralPrefixPool wordLetters temporalLetters Wᴴ := by
  have hFactor : ∀ (w : List (LocalLetter B)), IsLiteralWordFactor w W → IsLiteralWordFactor w Wᴴ := by
    intro w hw
    rcases hw with rfl | ⟨l, hl, rfl | rfl⟩ | ⟨pre, suf, hEq, hC⟩
    · exact Or.inl Matrix.conjTranspose_one
    · exact Or.inr (Or.inl ⟨l, hl, Or.inr rfl⟩)
    · exact Or.inr (Or.inl ⟨l, hl, Or.inl (Matrix.conjTranspose_conjTranspose _)⟩)
    · refine Or.inr (Or.inr ⟨pre, suf, hEq, ?_⟩)
      rcases hC with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Matrix.conjTranspose_conjTranspose _)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl (Matrix.conjTranspose_conjTranspose _)))
  rcases hW with hw | hd
  · exact Or.inl (hFactor wordLetters hw)
  · exact Or.inr (hFactor temporalLetters hd)

theorem conjAct_localCircuit_mem_signedOrbitSubspace {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) (u : List (LocalLetter B))
    (hu : ∀ l ∈ u, l.toMatrix ∈ Γ) {Q : Gate B} (hQ : Q ∈ signedOrbitSubspace Γ) :
    conjAct (localCircuit u) Q ∈ signedOrbitSubspace Γ ∧
    conjAct (localCircuit u)ᴴ Q ∈ signedOrbitSubspace Γ := by
  induction u generalizing Q with
  | nil =>
    simp only [localCircuit, Matrix.conjTranspose_one, conjAct_one]
    exact ⟨hQ, hQ⟩
  | cons l rest ih =>
    have hl : l.toMatrix ∈ Γ := hu l (List.mem_cons_self ..)
    have hrest : ∀ l' ∈ rest, l'.toMatrix ∈ Γ := fun l' hl' => hu l' (List.mem_cons_of_mem l hl')
    change conjAct (localCircuit rest * l.toMatrix) Q ∈ signedOrbitSubspace Γ ∧
      conjAct (localCircuit rest * l.toMatrix)ᴴ Q ∈ signedOrbitSubspace Γ
    rw [conjAct_mul, Matrix.conjTranspose_mul, conjAct_mul]
    exact ⟨(conjAct_mem_signedOrbitSubspace Γ hl (ih hrest hQ).1).1,
           (ih hrest (conjAct_mem_signedOrbitSubspace Γ hl hQ).2).2⟩

theorem conjAct_literalWordFactor_mem_signedOrbitSubspace {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ Γ)
    {W Q : Gate B} (hW : IsLiteralWordFactor word W) (hQ : Q ∈ signedOrbitSubspace Γ) :
    conjAct W Q ∈ signedOrbitSubspace Γ ∧ conjAct Wᴴ Q ∈ signedOrbitSubspace Γ := by
  rcases hW with rfl | ⟨l, hl, rfl | rfl⟩ | ⟨pre, suf, hEq, hC⟩
  · simp only [Matrix.conjTranspose_one, conjAct_one]; exact ⟨hQ, hQ⟩
  · exact conjAct_mem_signedOrbitSubspace Γ (hWord l hl) hQ
  · rw [Matrix.conjTranspose_conjTranspose]
    exact (conjAct_mem_signedOrbitSubspace Γ (hWord l hl) hQ).symm
  · have hPre : ∀ l ∈ pre, l.toMatrix ∈ Γ := fun l hl =>
      hWord l (hEq ▸ List.mem_append_left suf hl)
    have hSuf : ∀ l ∈ suf, l.toMatrix ∈ Γ := fun l hl =>
      hWord l (hEq ▸ List.mem_append_right pre hl)
    rcases hC with rfl | rfl | rfl | rfl
    · exact conjAct_localCircuit_mem_signedOrbitSubspace Γ pre hPre hQ
    · rw [Matrix.conjTranspose_conjTranspose]
      exact (conjAct_localCircuit_mem_signedOrbitSubspace Γ pre hPre hQ).symm
    · exact conjAct_localCircuit_mem_signedOrbitSubspace Γ suf hSuf hQ
    · rw [Matrix.conjTranspose_conjTranspose]
      exact (conjAct_localCircuit_mem_signedOrbitSubspace Γ suf hSuf hQ).symm

theorem conjAct_literalPrefixPool_mem_signedOrbitSubspace {B : Type} [Fintype B] [DecidableEq B]
    (wordLetters temporalLetters : List (LocalLetter B))
    {W Q : Gate B} (hW : InLiteralPrefixPool wordLetters temporalLetters W)
    (hQ : Q ∈ signedOrbitSubspace (literalGenFinset wordLetters temporalLetters)) :
    conjAct W Q ∈ signedOrbitSubspace (literalGenFinset wordLetters temporalLetters) ∧
    conjAct Wᴴ Q ∈ signedOrbitSubspace (literalGenFinset wordLetters temporalLetters) := by
  rcases hW with hw | hd
  · exact conjAct_literalWordFactor_mem_signedOrbitSubspace _ wordLetters
      (fun _ hl => mem_literalGenFinset_of_word hl) hw hQ
  · exact conjAct_literalWordFactor_mem_signedOrbitSubspace _ temporalLetters
      (fun _ hl => mem_literalGenFinset_of_temporal hl) hd hQ

theorem conjAct_pow_mem_signedOrbitSubspace {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) {D : Gate B}
    (hD : ∀ Q ∈ signedOrbitSubspace Γ, conjAct D Q ∈ signedOrbitSubspace Γ)
    (j : ℕ) {Q : Gate B} (hQ : Q ∈ signedOrbitSubspace Γ) :
    conjAct (D ^ j) Q ∈ signedOrbitSubspace Γ := by
  induction j generalizing Q with
  | zero => simp only [pow_zero, conjAct_one]; exact hQ
  | succ j ih =>
    rw [pow_succ, conjAct_mul]
    exact hD _ (ih hQ)

/-- **Unconditional Prefix-Clock Orbit Membership Theorem:**
For EVERY `p, q` in `InLiteralPrefixPool wordLetters temporalLetters`, EVERY `j : ℕ`, and EVERY
Hermitian native seed `O`, `conjAct (p * (localCircuit temporalLetters ^ j) * qᴴ) O` lies in
`signedOrbitSubspace (literalGenFinset wordLetters temporalLetters)`. -/
theorem conjAct_prefixClock_mem_signedOrbitSubspace {B : Type} [Fintype B] [DecidableEq B]
    (wordLetters temporalLetters : List (LocalLetter B))
    {p q O : Gate B}
    (hp : InLiteralPrefixPool wordLetters temporalLetters p)
    (hq : InLiteralPrefixPool wordLetters temporalLetters q)
    (j : ℕ) (hOh : O.IsHermitian) (hOseed : IsNativeSeed O) :
    conjAct (p * (localCircuit temporalLetters ^ j) * qᴴ) O ∈
      signedOrbitSubspace (literalGenFinset wordLetters temporalLetters) := by
  let Γ := literalGenFinset wordLetters temporalLetters
  have hO : O ∈ signedOrbitSubspace Γ :=
    seedSubspace_le_signedOrbitSubspace Γ (Submodule.subset_span ⟨hOh, hOseed⟩)
  have hP : conjAct p O ∈ signedOrbitSubspace Γ :=
    (conjAct_literalPrefixPool_mem_signedOrbitSubspace wordLetters temporalLetters hp hO).1
  have hDstep : ∀ Q ∈ signedOrbitSubspace Γ, conjAct (localCircuit temporalLetters) Q ∈ signedOrbitSubspace Γ :=
    fun Q hQ => (conjAct_localCircuit_mem_signedOrbitSubspace Γ temporalLetters
      (fun _ hl => mem_literalGenFinset_of_temporal hl) hQ).1
  have hPD : conjAct (p * localCircuit temporalLetters ^ j) O ∈ signedOrbitSubspace Γ := by
    rw [conjAct_mul]
    exact conjAct_pow_mem_signedOrbitSubspace Γ hDstep j hP
  rw [conjAct_mul]
  exact (conjAct_literalPrefixPool_mem_signedOrbitSubspace wordLetters temporalLetters hq hPD).2

/-- Direct prefix-clock residual return into frozen `false_of_eqEq_quotientCert` (LEFT disjunct). -/
theorem false_of_prefixClock_coupledKernelResidual_ne_zero {B : Type} [Fintype B] [DecidableEq B]
    [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hW : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hD : ∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G)
    (p q O : Gate B)
    (hp : InLiteralPrefixPool wordLetters temporalLetters p)
    (hq : InLiteralPrefixPool wordLetters temporalLetters q)
    (j : ℕ) (hOh : O.IsHermitian) (hOseed : IsNativeSeed O)
    (hNe : coupledKernelResidual ctx.ω.matrix h.H
      (conjAct (p * (localCircuit temporalLetters ^ j) * qᴴ) O) ≠ 0) : False :=
  false_of_eqEq_quotientCert ctx h (literalGenFinset wordLetters temporalLetters)
    (literalGenFinset_subset_G ctx wordLetters temporalLetters hW hD)
    (Or.inl ⟨_, conjAct_prefixClock_mem_signedOrbitSubspace wordLetters temporalLetters hp hq j hOh hOseed, hNe⟩)

/-! ## Section 2: Uniform Coincident-Safe Clock-Spectral Vandermonde Resonance Separation -/

/-- Exact complex square root helper (self-contained). -/
private lemma exists_csqrt (w : ℂ) : ∃ r : ℂ, r * r = w := by
  let m : ℝ := Real.sqrt (w.re * w.re + w.im * w.im)
  have hm_sq : m * m = w.re * w.re + w.im * w.im :=
    Real.mul_self_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have hre_le_m : |w.re| ≤ m := by
    have h1 : |w.re| * |w.re| ≤ m * m := by
      rw [abs_mul_abs_self, hm_sq]; linarith [mul_self_nonneg w.im]
    nlinarith [abs_nonneg w.re, Real.sqrt_nonneg (w.re * w.re + w.im * w.im)]
  have hp_nn : 0 ≤ (m + w.re) / 2 := by linarith [neg_abs_le w.re]
  have hq_nn : 0 ≤ (m - w.re) / 2 := by linarith [le_abs_self w.re]
  let x : ℝ := Real.sqrt ((m + w.re) / 2)
  let y : ℝ := Real.sqrt ((m - w.re) / 2)
  have hx_sq : x * x = (m + w.re) / 2 := Real.mul_self_sqrt hp_nn
  have hy_sq : y * y = (m - w.re) / 2 := Real.mul_self_sqrt hq_nn
  have hxy_sq : (2 * x * y) * (2 * x * y) = w.im * w.im := by
    calc (2 * x * y) * (2 * x * y) = 4 * (x * x) * (y * y) := by ring
      _ = 4 * ((m + w.re) / 2) * ((m - w.re) / 2) := by rw [hx_sq, hy_sq]
      _ = m * m - w.re * w.re := by ring
      _ = w.im * w.im := by rw [hm_sq]; ring
  have h2xy_nn : 0 ≤ 2 * x * y := by positivity
  by_cases him : 0 ≤ w.im
  · refine ⟨⟨x, y⟩, Complex.ext ?_ ?_⟩
    · simp only [Complex.mul_re]; linarith
    · simp only [Complex.mul_im]; nlinarith
  · push_neg at him
    refine ⟨⟨x, -y⟩, Complex.ext ?_ ?_⟩
    · simp only [Complex.mul_re]; linarith
    · simp only [Complex.mul_im]; nlinarith

/-- Every `2 × 2` unitary matrix is unitarily diagonalizable (handles coincident eigenvalues). -/
theorem unitary2_diag (U : QMat) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) :
    ∃ (V : QMat) (μ : Qubit → ℂ),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ U = V * Matrix.diagonal μ * Vᴴ := by
  by_cases h01 : U 0 1 = 0
  · have h10 : U 1 0 = 0 := by
      have h00_u := congrFun (congrFun hUr 0) 0
      have h00_l := congrFun (congrFun hUl 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fin.sum_univ_two, h01] at h00_u h00_l
      have h10_sq : star (U 1 0) * U 1 0 = 0 := by
        have hComm : U 0 0 * star (U 0 0) = star (U 0 0) * U 0 0 := mul_comm _ _
        linear_combination h00_l - h00_u + hComm
      rcases mul_eq_zero.mp h10_sq with hs | h
      · exact star_eq_zero.mp hs
      · exact h
    refine ⟨1, fun i => U i i, by simp, by simp, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10]
  · -- Find an eigenvalue `lam` solving `lam^2 - (U 0 0 + U 1 1) * lam + (U 0 0 * U 1 1 - U 0 1 * U 1 0) = 0`
    let trU := U 0 0 + U 1 1
    let detU := U 0 0 * U 1 1 - U 0 1 * U 1 0
    obtain ⟨r, hr⟩ := exists_csqrt (trU * trU - 4 * detU)
    let lam : ℂ := (trU + r) / 2
    have hChar : (U 0 0 - lam) * (U 1 1 - lam) = U 0 1 * U 1 0 := by
      have h4 : 4 * ((U 0 0 - lam) * (U 1 1 - lam) - U 0 1 * U 1 0) = 0 := by
        have h2lam : 2 * lam = trU + r := by dsimp only [lam]; ring
        calc 4 * ((U 0 0 - lam) * (U 1 1 - lam) - U 0 1 * U 1 0)
            = (2 * lam) * (2 * lam) - 2 * trU * (2 * lam) + 4 * detU := by dsimp only [trU, detU]; ring
          _ = (trU + r) * (trU + r) - 2 * trU * (trU + r) + 4 * detU := by rw [h2lam]
          _ = r * r - (trU * trU - 4 * detU) := by ring
          _ = 0 := by rw [hr, sub_self]
      have hEq0 : (U 0 0 - lam) * (U 1 1 - lam) - U 0 1 * U 1 0 = 0 :=
        (mul_eq_zero.mp h4).resolve_left (by norm_num)
      exact sub_eq_zero.mp hEq0
    -- Construct nonzero eigenvector `w = (U 0 1, lam - U 0 0)` with `U *ᵥ w = lam • w`
    let w : Qubit → ℂ := fun i => if i = 0 then U 0 1 else lam - U 0 0
    have hMw : U.mulVec w = lam • w := by
      funext i
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w, Fin.zero_eta,
          ↓reduceIte, one_ne_zero, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w,
          ↓reduceIte, Fin.mk_one, one_ne_zero, Pi.smul_apply, smul_eq_mul]
        linear_combination -hChar
    let n2 : ℝ := Complex.normSq (w 0) + Complex.normSq (w 1)
    have hn2_pos : 0 < n2 := by
      have h0pos : 0 < Complex.normSq (w 0) := Complex.normSq_pos.mpr (by simpa [w] using h01)
      linarith [Complex.normSq_nonneg (w 1)]
    let nr : ℝ := Real.sqrt n2
    have hnr_pos : 0 < nr := Real.sqrt_pos.mpr hn2_pos
    have hnr_ne : (nr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnr_pos)
    have hnr_sq : nr * nr = n2 := Real.mul_self_sqrt (le_of_lt hn2_pos)
    let u : Qubit → ℂ := fun i => w i / (nr : ℂ)
    have hu_norm : star (u 0) * u 0 + star (u 1) * u 1 = 1 := by
      have hTerm (i : Qubit) : star (u i) * u i = (Complex.normSq (w i) : ℂ) / ((nr : ℂ) * (nr : ℂ)) := by
        simp only [u, star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_div_comm, mul_comm, Complex.mul_conj]
      rw [hTerm 0, hTerm 1, ← add_div]
      have hNum : (Complex.normSq (w 0) : ℂ) + (Complex.normSq (w 1) : ℂ) = (nr : ℂ) * (nr : ℂ) := by
        exact_mod_cast hnr_sq.symm
      rw [hNum, div_self (mul_ne_zero hnr_ne hnr_ne)]
    have hMu : U.mulVec u = lam • u := by
      funext i
      have hi := congrFun hMw i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, u] at hi ⊢
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hi, mul_div_assoc]
    -- Orthogonal unit column `v = (-star (u 1), star (u 0))`
    let v : Qubit → ℂ := fun i => if i = 0 then -star (u 1) else star (u 0)
    let V : QMat := fun i j => if j = 0 then u i else v i
    have hVl : Vᴴ * V = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          Fin.sum_univ_two, V, v, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one,
          ↓reduceIte, star_neg, star_star]
      · exact hu_norm
      · ring
      · ring
      · linear_combination hu_norm
    have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hVl
    let M : QMat := Vᴴ * U * V
    have hMl : Mᴴ * M = 1 := by
      calc Mᴴ * M = Vᴴ * (Uᴴ * (V * Vᴴ) * U) * V := by
              simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Vᴴ * (Uᴴ * U) * V := by rw [hVr, Matrix.mul_one]
        _ = 1 := by rw [hUl, Matrix.mul_one, hVl]
    have hMr : M * Mᴴ = 1 := mul_eq_one_comm.mp hMl
    have hMcol0 : M 0 0 = lam ∧ M 1 0 = 0 := by
      have hUV0 (k : Qubit) : (U * V) k 0 = lam * u k := by
        have hk := congrFun hMu k
        simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, V,
          Fin.zero_eta, ↓reduceIte, Pi.smul_apply, smul_eq_mul] using hk
      constructor
      · simp only [M, Matrix.mul_assoc, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, hUV0, V, ↓reduceIte]
        linear_combination lam * hu_norm
      · simp only [M, Matrix.mul_assoc, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, hUV0, V, v, one_ne_zero, ↓reduceIte,
          star_neg, star_star]
        ring
    have hM01 : M 0 1 = 0 := by
      have hL0 := congrFun (congrFun hMl 0) 0
      have hR0 := congrFun (congrFun hMr 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fin.sum_univ_two, hMcol0.1, hMcol0.2, star_zero, zero_mul, add_zero] at hL0 hR0
      have hSq : M 0 1 * star (M 0 1) = 0 := by
        have hC : lam * star lam = star lam * lam := mul_comm _ _
        linear_combination hR0 - hL0 - hC
      rcases mul_eq_zero.mp hSq with h | hs
      · exact h
      · exact star_eq_zero.mp hs
    refine ⟨V, fun i => M i i, hVl, hVr, ?_⟩
    have hMdiag : M = Matrix.diagonal (fun i => M i i) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hMcol0.2, hM01]
    rw [← hMdiag]
    calc U = (V * Vᴴ) * U * (V * Vᴴ) := by rw [hVr, Matrix.one_mul, Matrix.mul_one]
      _ = V * M * Vᴴ := by simp only [M, Matrix.mul_assoc]

/-- Elementary finite-set Vandermonde lemma over `ℂ` (zero `Polynomial` imports!):
if `∑ ζ ∈ R, ζ ^ n * f ζ = 0` for all `n < R.card`, then `f ζ = 0` for every `ζ ∈ R`. -/
theorem vandermonde_finset_eq_zero (R : Finset ℂ) (f : ℂ → ℂ)
    (hZero : ∀ n : ℕ, n < R.card → ∑ ζ ∈ R, ζ ^ n * f ζ = 0) :
    ∀ ζ ∈ R, f ζ = 0 := by
  induction R using Finset.induction_on generalizing f with
  | empty => intro ζ hζ; exact (Finset.notMem_empty ζ hζ).elim
  | @insert a s ha ih =>
    have hCard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    let g : ℂ → ℂ := fun ζ => (ζ - a) * f ζ
    have hgZero : ∀ n : ℕ, n < s.card → ∑ ζ ∈ s, ζ ^ n * g ζ = 0 := by
      intro n hn
      have h1 := hZero (n + 1) (by omega)
      have h0 := hZero n (by omega)
      rw [Finset.sum_insert ha] at h1 h0
      have hComb : ∑ ζ ∈ s, ζ ^ n * g ζ =
          (a ^ (n + 1) * f a + ∑ ζ ∈ s, ζ ^ (n + 1) * f ζ) -
          a * (a ^ n * f a + ∑ ζ ∈ s, ζ ^ n * f ζ) := by
        rw [mul_add, Finset.mul_sum]
        have hCancel : a ^ (n + 1) * f a - a * (a ^ n * f a) = 0 := by rw [pow_succ]; ring
        have hSum : ∑ ζ ∈ s, ζ ^ n * g ζ =
            (∑ ζ ∈ s, ζ ^ (n + 1) * f ζ) - ∑ ζ ∈ s, a * (ζ ^ n * f ζ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ζ _ => ?_
          dsimp only [g]
          rw [pow_succ]
          ring
        linear_combination hSum - hCancel
      rw [hComb, h1, h0, mul_zero, sub_zero]
    have hsZero : ∀ ζ ∈ s, f ζ = 0 := by
      intro ζ hζ
      have hgz := ih g hgZero ζ hζ
      have hne : ζ - a ≠ 0 := sub_ne_zero.mpr (fun heq => ha (heq ▸ hζ))
      exact (mul_eq_zero.mp hgz).resolve_left hne
    have h0 := hZero 0 (by omega)
    rw [Finset.sum_insert ha] at h0
    have hSumS : ∑ ζ ∈ s, ζ ^ 0 * f ζ = 0 :=
      Finset.sum_eq_zero fun ζ hζ => by rw [hsZero ζ hζ, mul_zero]
    rw [hSumS, add_zero, pow_zero, one_mul] at h0
    intro ζ hζ
    rcases Finset.mem_insert.mp hζ with rfl | hζs
    · exact h0
    · exact hsZero ζ hζs

/-- Eigenvalues of a `4 × 4` unitary clock branch `L_c = LA c ⊗ LB c` satisfy `L_0 ~ L_1`
via `ctx.hLA_sim` and `ctx.hLB_sim`, giving ONE common eigenvalue tuple `lam : Path → ℂ`
(possibly coincident!) and rank-1 eigenprojectors `E c r : PMat` (`c : Qubit`, `r : Path`). -/
theorem clock_branches_common_spectral_decomp {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) :
    ∃ (lam : Path → ℂ) (E : Qubit → Path → PMat),
      (∀ c n, ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) = ∑ r : Path, (lam r) ^ n • E c r) ∧
      (∀ c n, (((ctx.LA c ⊗ₖ ctx.LB c) ^ n)ᴴ) = ∑ r : Path, (star (lam r)) ^ n • E c r) := by
  obtain ⟨VA, α, hVAl, hVAr, hLA0⟩ := unitary2_diag (ctx.LA 0) (ctx.hLA_unit 0).1 (ctx.hLA_unit 0).2
  obtain ⟨VB, β, hVBl, hVBr, hLB0⟩ := unitary2_diag (ctx.LB 0) (ctx.hLB_unit 0).1 (ctx.hLB_unit 0).2
  obtain ⟨UA, hUAl, hUAr, hLA1⟩ := ctx.hLA_sim
  obtain ⟨UB, hUBl, hUBr, hLB1⟩ := ctx.hLB_sim
  let lam : Path → ℂ := fun p => α p.1 * β p.2
  let W0 : PMat := VA ⊗ₖ VB
  let W1 : PMat := (UA * VA) ⊗ₖ (UB * VB)
  let W : Qubit → PMat := fun c => if c = 0 then W0 else W1
  have hW_unit (c : Qubit) : (W c)ᴴ * W c = 1 ∧ W c * (W c)ᴴ = 1 := by
    fin_cases c
    · constructor
      · simp only [W, W0, Fin.zero_eta, ↓reduceIte, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, hVAl, hVBl, Matrix.one_kronecker_one]
      · simp only [W, W0, Fin.zero_eta, ↓reduceIte, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, hVAr, hVBr, Matrix.one_kronecker_one]
    · have hA1l : (UA * VA)ᴴ * (UA * VA) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UAᴴ, hUAl,
          Matrix.one_mul, hVAl]
      have hB1l : (UB * VB)ᴴ * (UB * VB) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc UBᴴ, hUBl,
          Matrix.one_mul, hVBl]
      have hA1r : (UA * VA) * (UA * VA)ᴴ = 1 := mul_eq_one_comm.mp hA1l
      have hB1r : (UB * VB) * (UB * VB)ᴴ = 1 := mul_eq_one_comm.mp hB1l
      constructor
      · simp only [W, W1, Fin.mk_one, one_ne_zero, ↓reduceIte, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, hA1l, hB1l, Matrix.one_kronecker_one]
      · simp only [W, W1, Fin.mk_one, one_ne_zero, ↓reduceIte, Matrix.conjTranspose_kronecker,
          ← Matrix.mul_kronecker_mul, hA1r, hB1r, Matrix.one_kronecker_one]
  have hDiagKron : Matrix.diagonal α ⊗ₖ Matrix.diagonal β = Matrix.diagonal lam := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
      simp [lam, Matrix.kroneckerMap_apply, ha, hb]
  have hLc_diag (c : Qubit) : ctx.LA c ⊗ₖ ctx.LB c = W c * Matrix.diagonal lam * (W c)ᴴ := by
    fin_cases c
    · simp only [W, W0, Fin.zero_eta, ↓reduceIte]
      rw [hLA0, hLB0, ← hDiagKron]
      simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    · simp only [W, W1, Fin.mk_one, one_ne_zero, ↓reduceIte]
      rw [hLA1, hLB1, hLA0, hLB0, ← hDiagKron]
      simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_assoc]
  let E : Qubit → Path → PMat := fun c r => W c * Matrix.single r r (1 : ℂ) * (W c)ᴴ
  have hPowDiag (c : Qubit) (n : ℕ) :
      (ctx.LA c ⊗ₖ ctx.LB c) ^ n = W c * Matrix.diagonal (fun r => (lam r) ^ n) * (W c)ᴴ := by
    induction n with
    | zero =>
      simp only [pow_zero]
      have hD1 : Matrix.diagonal (fun _ : Path => (1 : ℂ)) = (1 : PMat) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      rw [hD1, Matrix.mul_one, (hW_unit c).2]
    | succ n ih =>
      rw [pow_succ, ih, hLc_diag c]
      calc (W c * Matrix.diagonal (fun r => lam r ^ n) * (W c)ᴴ) * (W c * Matrix.diagonal lam * (W c)ᴴ)
          = W c * Matrix.diagonal (fun r => lam r ^ n) * ((W c)ᴴ * W c) * Matrix.diagonal lam * (W c)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = W c * (Matrix.diagonal (fun r => lam r ^ n) * Matrix.diagonal lam) * (W c)ᴴ := by
            rw [(hW_unit c).1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = W c * Matrix.diagonal (fun r => lam r ^ (n + 1)) * (W c)ᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hFun : (fun r => lam r ^ n * lam r) = fun r => lam r ^ (n + 1) := by
              funext r; rw [pow_succ]
            rw [hFun]
  have hDiagSum (f : Path → ℂ) : Matrix.diagonal f = ∑ r : Path, f r • Matrix.single r r (1 : ℂ) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [hri]
      · simp
    · rw [if_neg hij]
      symm
      exact Finset.sum_eq_zero fun r _ => by
        by_cases hri : r = i
        · subst hri; simp [hij]
        · simp [hri]
  have hE_herm (c : Qubit) (r : Path) : (E c r)ᴴ = E c r := by
    simp only [E, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hS : (Matrix.single r r (1 : ℂ) : PMat)ᴴ = Matrix.single r r (1 : ℂ) := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
    rw [hS]
  refine ⟨lam, E, fun c n => ?_, fun c n => ?_⟩
  · rw [hPowDiag c n, hDiagSum (fun r => (lam r) ^ n), Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [E, Matrix.mul_smul, Matrix.smul_mul]
  · rw [hPowDiag c n, hDiagSum (fun r => (lam r) ^ n), Matrix.mul_sum, Matrix.sum_mul,
      Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hTerm : (W c * ((lam r) ^ n • Matrix.single r r (1 : ℂ)) * (W c)ᴴ)ᴴ =
        (star (lam r)) ^ n • E c r := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_smul, star_pow]
      exact congrArg ((star (lam r)) ^ n • ·) (hE_herm c r)
    exact hTerm

/-- Exact `n`-th power block conjugation law for `D = sharedTemporalOp ctx.LA ctx.LB`. -/
theorem conjAct_sharedTemporalOp_pow_matterBlock {B : Type} [Fintype B] [DecidableEq B]
    (LA LB : Qubit → QMat) (n : ℕ) (Q : Gate B) (i j : Bus B) :
    matterBlock (conjAct (sharedTemporalOp (B := B) LA LB ^ n) Q) i j =
      ((LA i.1 ⊗ₖ LB i.1) ^ n)ᴴ * matterBlock Q i j * ((LA j.1 ⊗ₖ LB j.1) ^ n) := by
  induction n generalizing Q with
  | zero => simp [pow_zero, conjAct_one]
  | succ n ih =>
    rw [pow_succ, conjAct_mul, conjAct_sharedTemporalOp_matterBlock, ih]
    simp only [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Coincident-safe spectral resonance mode `B_ζ(Q)` grouping ALL eigenvalue pairs `(r, s)`
with ratio `lam s * star (lam r) = ζ` into the same equation. -/
def clockResonanceMode {B : Type} [Fintype B] [DecidableEq B]
    (ω : PMat) (lam : Path → ℂ) (E : Qubit → Path → PMat)
    (Q : Gate B) (ζ : ℂ) (i j : Bus B) : ℂ :=
  if i = j then 0
  else ∑ r : Path, ∑ s : Path,
    if lam s * star (lam r) = ζ then (ω * E i.1 r * matterBlock Q i j * E j.1 s).trace else 0

/-- **UNIFORM COINCIDENT-SAFE CLOCK-SPECTRAL VANDERMONDE RESONANCE SEPARATION:**
For ANY finite nonempty `B`, ANY `EquatorialMatchingContext ctx` (singular rank-3 OR faithful rank-4 `ω`,
coincident OR distinct clock spectra!), and ANY Hermitian `Q : Gate B`:
let `lam, E` be the common spectral decomposition of `LA c ⊗ LB c` (`R` = finset of distinct ratios,
`R.card ≤ 16 < 64`). If `coupledKernelResidual ctx.ω.matrix h.H (conjAct (D ^ n) Q) = 0` for all
`n < 16` (hence certainly for all `n < 64`), then EVERY distinct-ratio resonance mode `B_ζ(Q)`
(`ζ ∈ R`) lies strictly on the 1D `H`-line (`∀ i ≠ j, B_ζ(Q) i j = c_ζ * h.H i j`)! -/
theorem clock_vandermonde_resonance_line {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (lam : Path → ℂ) (E : Qubit → Path → PMat)
    (hPow : ∀ c n, ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) = ∑ r : Path, (lam r) ^ n • E c r)
    (hPowH : ∀ c n, (((ctx.LA c ⊗ₖ ctx.LB c) ^ n)ᴴ) = ∑ r : Path, (star (lam r)) ^ n • E c r)
    (Q : Gate B)
    (hResZero : ∀ n : ℕ, n < 16 →
      coupledKernelResidual ctx.ω.matrix h.H
        (conjAct (sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n) Q) = 0) :
    let R : Finset ℂ := Finset.image (fun pq : Path × Path => lam pq.2 * star (lam pq.1)) Finset.univ
    ∀ ζ ∈ R, ∃ c : ℂ, ∀ i j : Bus B, i ≠ j →
      clockResonanceMode ctx.ω.matrix lam E Q ζ i j = c * h.H i j := by
  intro R ζ hζ
  have hRcard : R.card ≤ 16 := by
    calc R.card ≤ (Finset.univ : Finset (Path × Path)).card := Finset.card_image_le
      _ = 16 := by decide
  have hDecomp (n : ℕ) (i j : Bus B) :
      busOffdiagContraction ctx.ω.matrix
        (conjAct (sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n) Q) i j =
      ∑ ξ ∈ R, ξ ^ n * clockResonanceMode ctx.ω.matrix lam E Q ξ i j := by
    by_cases hij : i = j
    · subst hij
      simp [busOffdiagContraction, clockResonanceMode]
    · simp only [busOffdiagContraction, Matrix.of_apply, if_neg hij,
        conjAct_sharedTemporalOp_pow_matterBlock]
      rw [hPowH, hPow]
      have hExpand :
          (ctx.ω.matrix *
            ((∑ r : Path, (star (lam r)) ^ n • E i.1 r) * matterBlock Q i j *
             (∑ s : Path, (lam s) ^ n • E j.1 s))).trace =
          ∑ r : Path, ∑ s : Path,
            (lam s * star (lam r)) ^ n * (ctx.ω.matrix * E i.1 r * matterBlock Q i j * E j.1 s).trace := by
        calc (ctx.ω.matrix *
                ((∑ r : Path, (star (lam r)) ^ n • E i.1 r) * matterBlock Q i j *
                 (∑ s : Path, (lam s) ^ n • E j.1 s))).trace
            = (∑ r : Path, ∑ s : Path,
                ((star (lam r)) ^ n * (lam s) ^ n) •
                  (ctx.ω.matrix * E i.1 r * matterBlock Q i j * E j.1 s)).trace := by
              congr 1
              rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Matrix.mul_sum, Matrix.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
              rw [mul_comm]
          _ = ∑ r : Path, ∑ s : Path,
                (lam s * star (lam r)) ^ n * (ctx.ω.matrix * E i.1 r * matterBlock Q i j * E j.1 s).trace := by
              rw [Matrix.trace_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Matrix.trace_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Matrix.trace_smul, smul_eq_mul, mul_pow]
              ring
      rw [hExpand]
      -- Regroup by distinct ratio `ξ ∈ R`
      have hGrp (r s : Path) :
          (lam s * star (lam r)) ^ n * (ctx.ω.matrix * E i.1 r * matterBlock Q i j * E j.1 s).trace =
          ∑ ξ ∈ R, ξ ^ n * (if lam s * star (lam r) = ξ then
            (ctx.ω.matrix * E i.1 r * matterBlock Q i j * E j.1 s).trace else 0) := by
        have hMem : lam s * star (lam r) ∈ R :=
          Finset.mem_image.mpr ⟨(r, s), Finset.mem_univ _, rfl⟩
        rw [Finset.sum_eq_single (lam s * star (lam r))]
        · simp
        · intro ξ _ hne; rw [if_neg (Ne.symm hne), mul_zero]
        · intro hNot; exact (hNot hMem).elim
      calc ∑ r : Path, ∑ s : Path,
              (lam s * star (lam r)) ^ n * (ctx.ω.matrix * E i.1 r * matterBlock Q i j * E j.1 s).trace
          = ∑ r : Path, ∑ s : Path, ∑ ξ ∈ R,
              ξ ^ n * (if lam s * star (lam r) = ξ then
                (ctx.ω.matrix * E i.1 r * matterBlock Q i j * E j.1 s).trace else 0) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hGrp r s
        _ = ∑ ξ ∈ R, ∑ r : Path, ∑ s : Path,
              ξ ^ n * (if lam s * star (lam r) = ξ then
                (ctx.ω.matrix * E i.1 r * matterBlock Q i j * E j.1 s).trace else 0) := by
            trans ∑ r : Path, ∑ ξ ∈ R, ∑ s : Path,
                ξ ^ n * (if lam s * star (lam r) = ξ then
                  (ctx.ω.matrix * E i.1 r * matterBlock Q i j * E j.1 s).trace else 0)
            · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ ξ ∈ R, ξ ^ n * clockResonanceMode ctx.ω.matrix lam E Q ξ i j := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            simp only [clockResonanceMode, if_neg hij, Finset.mul_sum]
  let normH : ℂ := ((h.Hᴴ * h.H).trace.re : ℂ)
  have hNormH_ne : normH ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (frobNormSq_re_pos_of_ne_zero h.H h.nonzero))
  let trH (ξ : ℂ) : ℂ := ∑ u : Bus B, ∑ v : Bus B, h.H u v * clockResonanceMode ctx.ω.matrix lam E Q ξ v u
  refine ⟨trH ζ / normH, fun i j hij => ?_⟩
  let f : ℂ → ℂ := fun ξ => normH * clockResonanceMode ctx.ω.matrix lam E Q ξ i j - trH ξ * h.H i j
  have hfZero : ∀ n : ℕ, n < R.card → ∑ ξ ∈ R, ξ ^ n * f ξ = 0 := by
    intro n hn
    have hRes := congrFun (congrFun (hResZero n (lt_of_lt_of_le hn hRcard)) i) j
    simp only [coupledKernelResidual, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at hRes
    have hTrDecomp :
        (h.H * busOffdiagContraction ctx.ω.matrix
          (conjAct (sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n) Q)).trace =
        ∑ ξ ∈ R, ξ ^ n * trH ξ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hDecomp n]
      calc ∑ u : Bus B, ∑ v : Bus B, h.H u v * ∑ ξ ∈ R, ξ ^ n * clockResonanceMode ctx.ω.matrix lam E Q ξ v u
          = ∑ u : Bus B, ∑ v : Bus B, ∑ ξ ∈ R,
              ξ ^ n * (h.H u v * clockResonanceMode ctx.ω.matrix lam E Q ξ v u) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ξ _ => by ring
        _ = ∑ ξ ∈ R, ∑ u : Bus B, ∑ v : Bus B,
              ξ ^ n * (h.H u v * clockResonanceMode ctx.ω.matrix lam E Q ξ v u) := by
            trans ∑ u : Bus B, ∑ ξ ∈ R, ∑ v : Bus B,
                ξ ^ n * (h.H u v * clockResonanceMode ctx.ω.matrix lam E Q ξ v u)
            · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ ξ ∈ R, ξ ^ n * trH ξ := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            simp only [trH, Finset.mul_sum]
    rw [hDecomp n i j, hTrDecomp] at hRes
    calc ∑ ξ ∈ R, ξ ^ n * f ξ
        = ∑ ξ ∈ R, (normH * (ξ ^ n * clockResonanceMode ctx.ω.matrix lam E Q ξ i j) -
            (ξ ^ n * trH ξ) * h.H i j) := by
          refine Finset.sum_congr rfl fun ξ _ => by dsimp only [f]; ring
      _ = normH * (∑ ξ ∈ R, ξ ^ n * clockResonanceMode ctx.ω.matrix lam E Q ξ i j) -
          (∑ ξ ∈ R, ξ ^ n * trH ξ) * h.H i j := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = 0 := hRes
  have hfz : f ζ = 0 := vandermonde_finset_eq_zero R f hfZero ζ hζ
  have hEq : normH * clockResonanceMode ctx.ω.matrix lam E Q ζ i j = trH ζ * h.H i j :=
    sub_eq_zero.mp hfz
  rw [div_mul_eq_mul_div, eq_div_iff hNormH_ne, mul_comm]
  exact hEq

/-- Contrapositive witness return: ANY off-line clock resonance mode `B_ζ(conjAct (p * qᴴ) O)`
(`ζ ∈ R`) constructively produces `∃ n < 16, coupledKernelResidual ≠ 0`, closing `False` via
frozen `false_of_eqEq_quotientCert`! -/
theorem false_of_clock_resonance_off_line {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hW : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hD : ∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G)
    (hD_eq : localCircuit temporalLetters = sharedTemporalOp (B := B) ctx.LA ctx.LB)
    (lam : Path → ℂ) (E : Qubit → Path → PMat)
    (hPow : ∀ c n, ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) = ∑ r : Path, (lam r) ^ n • E c r)
    (hPowH : ∀ c n, (((ctx.LA c ⊗ₖ ctx.LB c) ^ n)ᴴ) = ∑ r : Path, (star (lam r)) ^ n • E c r)
    (p O : Gate B) (hp : InLiteralPrefixPool wordLetters temporalLetters p)
    (hOh : O.IsHermitian) (hOseed : IsNativeSeed O)
    (ζ : ℂ) (hζ : ζ ∈ Finset.image (fun pq : Path × Path => lam pq.2 * star (lam pq.1)) Finset.univ)
    (hOffLine : ∀ c : ℂ, ∃ i j : Bus B, i ≠ j ∧
      clockResonanceMode ctx.ω.matrix lam E (conjAct p O) ζ i j ≠ c * h.H i j) :
    False := by
  by_contra hNot
  have hResZero : ∀ n : ℕ, n < 16 →
      coupledKernelResidual ctx.ω.matrix h.H
        (conjAct (sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n) (conjAct p O)) = 0 := by
    intro n _
    by_contra hNe
    have hEqW : conjAct (sharedTemporalOp (B := B) ctx.LA ctx.LB ^ n) (conjAct p O) =
        conjAct (p * (localCircuit temporalLetters ^ n) * (1 : Gate B)ᴴ) O := by
      rw [Matrix.conjTranspose_one, Matrix.mul_one, hD_eq, conjAct_mul]
    rw [hEqW] at hNe
    exact false_of_prefixClock_coupledKernelResidual_ne_zero ctx h wordLetters temporalLetters hW hD
      p 1 O hp (one_mem_literalPrefixPool wordLetters temporalLetters) n hOh hOseed hNe
  obtain ⟨c, hc⟩ := clock_vandermonde_resonance_line ctx h lam E hPow hPowH (conjAct p O) hResZero ζ hζ
  obtain ⟨i, j, hij, hne⟩ := hOffLine c
  exact hne (hc i j hij)

/-! ## Section 3: Unconditional Singular-Support `Dg - g` Elimination, Commutant Guards & Non-Z-Normalizing Clocks -/

/-- **Unconditional Singular-Support Determinant Exclusion (ZERO `PosDef`!):**
Replaces `false_of_equatorial_orbit_cone_dichotomy`'s `PosDef` requirement for the determinant arm! -/
theorem false_of_det_zero_on_equatorialDual_singular {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hDet : ∀ R ∈ equatorialDual ctx, Matrix.det (equatorialCoeff R) = 0) : False :=
  det_equatorialCoeff_ne_zero_of_ctx ctx h (hDet ctx.ω.matrix (omega_mem_equatorialDual ctx h))

private lemma relClock_unitary_mul_conj' {U0 U1 : QMat}
    (h0 : U0ᴴ * U0 = 1 ∧ U0 * U0ᴴ = 1) (h1 : U1ᴴ * U1 = 1 ∧ U1 * U1ᴴ = 1) :
    (U0ᴴ * U1) * (U0ᴴ * U1)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc U1, h1.2, Matrix.one_mul, h0.1]

private lemma eqCoord1_ne_zero_of_equatorialProj1_ne_zero' (A : QMat)
    (hNe : equatorialProj1 A ≠ 0) : eqCoord1 A ≠ 0 := by
  intro h0; apply hNe; simp [equatorialProj1, h0]

/-- **ZERO-`PosDef` Upgrade of `false_of_alice_dg_elim` (`EqEqFibreElim.lean:1334`):**
Works identically on BOTH singular rank-3 and faithful rank-4 `EquatorialMatchingContext ctx`! -/
theorem false_of_alice_dg_elim_singular {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : SiteGate B) (hgMem : localLiftA g ∈ ctx.G) (hgUnit : gᴴ * g = 1)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (B₁ B₂ : QMat) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    (hDet : diffXYDet ((ctx.LB 0)ᴴ * ctx.LB 1) B₁ B₂ ≠ 0)
    (hEqNz :
      equatorialProj1 (reHerm (aliceOrderContract g X 1)) ≠ 0 ∨
      equatorialProj1 (imHerm (aliceOrderContract g X 1)) ≠ 0) : False := by
  let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUB : U_B * U_Bᴴ = 1 := relClock_unitary_mul_conj' (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  obtain ⟨B_X, B_Y, hBX, hBY, hProjX, hProjY⟩ :=
    span_pauliX_pauliY_of_diffXYDet_ne_zero U_B B₁ B₂ hUB hB₁ hB₂ hDet
  have hKill (A : QMat) (hA : A.IsHermitian) (hANe : equatorialProj1 A ≠ 0)
      (hI : A ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx)
      (hXMem : A ⊗ₖ conjDiff U_B B_X ∈ orbitEffectSpan ctx)
      (hYMem : A ⊗ₖ conjDiff U_B B_Y ∈ orbitEffectSpan ctx) : False := by
    refine false_of_det_zero_on_equatorialDual_singular ctx h ?_
    refine det_equatorialCoeff_eq_zero_of_row_ann_mod_perp ctx (eqCoord1 A)
      (eqCoord1_ne_zero_of_equatorialProj1_ne_zero' A hANe) ?_
    intro ν
    change InOrbitPlusPerp ctx (equatorialProj1 A ⊗ₖ pauli3 ν)
    fin_cases ν
    · change InOrbitPlusPerp ctx (equatorialProj1 A ⊗ₖ pauli3 0)
      rw [← equatorialProj1_one, ← equatorialProj_kronecker A (1 : QMat) hA Matrix.isHermitian_one]
      exact inOrbitPlusPerp_equatorialProj ctx (inOrbitPlusPerp_of_mem_orbitEffectSpan ctx hI)
    · change InOrbitPlusPerp ctx (equatorialProj1 A ⊗ₖ pauli3 1)
      rw [← hProjX, ← equatorialProj_kronecker A (conjDiff U_B B_X) hA
        (conjDiff_isHermitian U_B B_X hBX)]
      exact inOrbitPlusPerp_equatorialProj ctx (inOrbitPlusPerp_of_mem_orbitEffectSpan ctx hXMem)
    · change InOrbitPlusPerp ctx (equatorialProj1 A ⊗ₖ pauli3 2)
      rw [← hProjY, ← equatorialProj_kronecker A (conjDiff U_B B_Y) hA
        (conjDiff_isHermitian U_B B_Y hBY)]
      exact inOrbitPlusPerp_equatorialProj ctx (inOrbitPlusPerp_of_mem_orbitEffectSpan ctx hYMem)
  rcases hEqNz with hRe | hIm
  · exact hKill (reHerm (aliceOrderContract g X 1)) (reHerm_isHermitian _) hRe
      (reHerm_imHerm_aliceOrderContract_tensor_one_mem ctx g hgMem X hX 1).1
      (alice_dg_pullback_mem_orbitEffectSpan ctx g hgMem hgUnit B_X hBX X hX).1
      (alice_dg_pullback_mem_orbitEffectSpan ctx g hgMem hgUnit B_Y hBY X hX).1
  · exact hKill (imHerm (aliceOrderContract g X 1)) (imHerm_isHermitian _) hIm
      (reHerm_imHerm_aliceOrderContract_tensor_one_mem ctx g hgMem X hX 1).2
      (alice_dg_pullback_mem_orbitEffectSpan ctx g hgMem hgUnit B_X hBX X hX).2
      (alice_dg_pullback_mem_orbitEffectSpan ctx g hgMem hgUnit B_Y hBY X hX).2

/-- **ZERO-`PosDef` Upgrade of `false_of_bob_dg_elim` (`EqEqFibreElim.lean:1386`):**
Exact Bob mirror working on BOTH singular rank-3 and faithful rank-4 `ω`! -/
theorem false_of_bob_dg_elim_singular {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hL : SiteGate B) (hhMem : localLiftB hL ∈ ctx.G) (hhUnit : hLᴴ * hL = 1)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (A₁ A₂ : QMat) (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    (hDet : diffXYDet ((ctx.LA 0)ᴴ * ctx.LA 1) A₁ A₂ ≠ 0)
    (hEqNz :
      equatorialProj1 (reHerm (bobOrderContract hL X 1)) ≠ 0 ∨
      equatorialProj1 (imHerm (bobOrderContract hL X 1)) ≠ 0) : False := by
  let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
  have hUA : U_A * U_Aᴴ = 1 := relClock_unitary_mul_conj' (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  obtain ⟨A_X, A_Y, hAX, hAY, hProjX, hProjY⟩ :=
    span_pauliX_pauliY_of_diffXYDet_ne_zero U_A A₁ A₂ hUA hA₁ hA₂ hDet
  have hKill (M : QMat) (hM : M.IsHermitian) (hMNe : equatorialProj1 M ≠ 0)
      (hI : (1 : QMat) ⊗ₖ M ∈ orbitEffectSpan ctx)
      (hXMem : conjDiff U_A A_X ⊗ₖ M ∈ orbitEffectSpan ctx)
      (hYMem : conjDiff U_A A_Y ⊗ₖ M ∈ orbitEffectSpan ctx) : False := by
    refine false_of_det_zero_on_equatorialDual_singular ctx h ?_
    refine det_equatorialCoeff_eq_zero_of_col_ann_mod_perp ctx (eqCoord1 M)
      (eqCoord1_ne_zero_of_equatorialProj1_ne_zero' M hMNe) ?_
    intro μ
    change InOrbitPlusPerp ctx (pauli3 μ ⊗ₖ equatorialProj1 M)
    fin_cases μ
    · change InOrbitPlusPerp ctx (pauli3 0 ⊗ₖ equatorialProj1 M)
      rw [← equatorialProj1_one, ← equatorialProj_kronecker (1 : QMat) M Matrix.isHermitian_one hM]
      exact inOrbitPlusPerp_equatorialProj ctx (inOrbitPlusPerp_of_mem_orbitEffectSpan ctx hI)
    · change InOrbitPlusPerp ctx (pauli3 1 ⊗ₖ equatorialProj1 M)
      rw [← hProjX, ← equatorialProj_kronecker (conjDiff U_A A_X) M
        (conjDiff_isHermitian U_A A_X hAX) hM]
      exact inOrbitPlusPerp_equatorialProj ctx (inOrbitPlusPerp_of_mem_orbitEffectSpan ctx hXMem)
    · change InOrbitPlusPerp ctx (pauli3 2 ⊗ₖ equatorialProj1 M)
      rw [← hProjY, ← equatorialProj_kronecker (conjDiff U_A A_Y) M
        (conjDiff_isHermitian U_A A_Y hAY) hM]
      exact inOrbitPlusPerp_equatorialProj ctx (inOrbitPlusPerp_of_mem_orbitEffectSpan ctx hYMem)
  rcases hEqNz with hRe | hIm
  · exact hKill (reHerm (bobOrderContract hL X 1)) (reHerm_isHermitian _) hRe
      (reHerm_imHerm_bobOrderContract_tensor_one_mem ctx hL hhMem X hX 1).1
      (bob_dg_pullback_mem_orbitEffectSpan ctx hL hhMem hhUnit A_X hAX X hX).1
      (bob_dg_pullback_mem_orbitEffectSpan ctx hL hhMem hhUnit A_Y hAY X hX).1
  · exact hKill (imHerm (bobOrderContract hL X 1)) (imHerm_isHermitian _) hIm
      (reHerm_imHerm_bobOrderContract_tensor_one_mem ctx hL hhMem X hX 1).2
      (bob_dg_pullback_mem_orbitEffectSpan ctx hL hhMem hhUnit A_X hAX X hX).2
      (bob_dg_pullback_mem_orbitEffectSpan ctx hL hhMem hhUnit A_Y hAY X hX).2

/-- **Self-Contained Site-A Relative-Clock Commutant Guard (ZERO `PosDef`, Singular & Faithful `ω`):**
Any non-scalar `K : QMat` commuting with `(ctx.LA 1)ᴴ * ctx.LA 0` and with `ctx.ω.matrix` on site A
directly contradicts `ctx.hTO_not_same_ray_A`. -/
theorem false_of_relativeClockA_commutant_eqEq {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (K : QMat) (hNonScalar : ∀ c : ℂ, K ≠ c • (1 : QMat))
    (hCommN : K * ((ctx.LA 1)ᴴ * ctx.LA 0) = ((ctx.LA 1)ᴴ * ctx.LA 0) * K)
    (hCommω : (K ⊗ₖ (1 : QMat)) * ctx.ω.matrix = ctx.ω.matrix * (K ⊗ₖ (1 : QMat))) : False := by
  let N : QMat := (ctx.LA 1)ᴴ * ctx.LA 0
  have hNl : Nᴴ * N = 1 := by
    calc Nᴴ * N = (ctx.LA 0)ᴴ * (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by
            simp only [N, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [(ctx.hLA_unit 1).2, Matrix.mul_one, (ctx.hLA_unit 0).1]
  have hNr : N * Nᴴ = 1 := mul_eq_one_comm.mp hNl
  obtain ⟨U, lam, hUl, hUr, hNdiag⟩ := unitary2_diag N hNl hNr
  have hlam : lam 0 ≠ lam 1 := by
    intro heq
    apply ctx.hTO_not_prop.1 (lam 0)
    have hDsc : Matrix.diagonal lam = lam 0 • (1 : QMat) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [heq]
    have hNsc : N = lam 0 • (1 : QMat) := by
      rw [hNdiag, hDsc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUr]
    calc ctx.LA 0 = (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
      _ = ctx.LA 1 * N := by simp only [N, Matrix.mul_assoc]
      _ = lam 0 • ctx.LA 1 := by rw [hNsc, Matrix.mul_smul, Matrix.mul_one]
  let K' : QMat := Uᴴ * K * U
  have hCommD : K' * Matrix.diagonal lam = Matrix.diagonal lam * K' := by
    have hD : Uᴴ * N * U = Matrix.diagonal lam := by
      rw [hNdiag]
      calc Uᴴ * (U * Matrix.diagonal lam * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal lam * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal lam := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
    rw [← hD]
    calc (Uᴴ * K * U) * (Uᴴ * N * U)
        = Uᴴ * K * (U * Uᴴ) * N * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (K * N) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (N * K) * U := by rw [hCommN]
      _ = Uᴴ * N * (U * Uᴴ) * K * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * N * U) * (Uᴴ * K * U) := by simp only [Matrix.mul_assoc]
  have hK'diag : K' = Matrix.diagonal (fun i => K' i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      have hEnt := congrFun (congrFun hCommD i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hEnt
      have hSub : (lam j - lam i) * K' i j = 0 := by linear_combination hEnt
      have hNe : lam j - lam i ≠ 0 := by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact sub_ne_zero.mpr hlam.symm
        · exact sub_ne_zero.mpr hlam
        · exact (hij rfl).elim
      exact (mul_eq_zero.mp hSub).resolve_left hNe
  let mu : Qubit → ℂ := fun i => K' i i
  have hmu : mu 0 ≠ mu 1 := by
    intro heq
    apply hNonScalar (mu 0)
    have hDsc : Matrix.diagonal mu = mu 0 • (1 : QMat) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [heq]
    calc K = (U * Uᴴ) * K * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
      _ = U * K' * Uᴴ := by simp only [K', Matrix.mul_assoc]
      _ = U * (mu 0 • (1 : QMat)) * Uᴴ := by rw [hK'diag, hDsc]
      _ = mu 0 • (1 : QMat) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUr]
  let W : PMat := U ⊗ₖ (1 : QMat)
  have hWr : W * Wᴴ = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hUr, Matrix.one_mul, Matrix.one_kronecker_one]
  let Ω : PMat := Wᴴ * ctx.ω.matrix * W
  have hΩ_comm : (Matrix.diagonal mu ⊗ₖ (1 : QMat)) * Ω = Ω * (Matrix.diagonal mu ⊗ₖ (1 : QMat)) := by
    have hK_eq : Matrix.diagonal mu ⊗ₖ (1 : QMat) = Wᴴ * (K ⊗ₖ (1 : QMat)) * W := by
      simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      exact congrArg (· ⊗ₖ (1 : QMat)) hK'diag.symm
    rw [hK_eq]
    calc (Wᴴ * (K ⊗ₖ 1) * W) * (Wᴴ * ctx.ω.matrix * W)
        = Wᴴ * (K ⊗ₖ 1) * (W * Wᴴ) * ctx.ω.matrix * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * ((K ⊗ₖ 1) * ctx.ω.matrix) * W := by rw [hWr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Wᴴ * (ctx.ω.matrix * (K ⊗ₖ 1)) * W := by rw [hCommω]
      _ = Wᴴ * ctx.ω.matrix * (W * Wᴴ) * (K ⊗ₖ 1) * W := by rw [hWr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Wᴴ * ctx.ω.matrix * W) * (Wᴴ * (K ⊗ₖ 1) * W) := by simp only [Matrix.mul_assoc]
  have hΩ_off : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → Ω (a1, b1) (a2, b2) = 0 := by
    intro a1 a2 b1 b2 hne
    have hEnt := congrFun (congrFun hΩ_comm (a1, b1)) (a2, b2)
    have hL : ((Matrix.diagonal mu ⊗ₖ (1 : QMat)) * Ω) (a1, b1) (a2, b2) = mu a1 * Ω (a1, b1) (a2, b2) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single b1]
        · simp [Matrix.kroneckerMap_apply]
        · intro b _ hb; simp [Matrix.kroneckerMap_apply, Ne.symm hb]
        · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Matrix.kroneckerMap_apply, Ne.symm ha]
      · simp
    have hR : (Ω * (Matrix.diagonal mu ⊗ₖ (1 : QMat))) (a1, b1) (a2, b2) = Ω (a1, b1) (a2, b2) * mu a2 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a2]
      · rw [Finset.sum_eq_single b2]
        · simp [Matrix.kroneckerMap_apply]
        · intro b _ hb; simp [Matrix.kroneckerMap_apply, hb]
        · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Matrix.kroneckerMap_apply, ha]
      · simp
    rw [hL, hR] at hEnt
    have hSub : (mu a1 - mu a2) * Ω (a1, b1) (a2, b2) = 0 := by linear_combination hEnt
    have hNe : mu a1 - mu a2 ≠ 0 := by
      fin_cases a1 <;> fin_cases a2
      · exact (hne rfl).elim
      · exact sub_ne_zero.mpr hmu
      · exact sub_ne_zero.mpr hmu.symm
      · exact (hne rfl).elim
    exact (mul_eq_zero.mp hSub).resolve_left hNe
  let u : Qubit → Qubit → ℂ := fun i a => U a i
  let τ : Qubit → QMat := fun i b1 b2 => Ω (i, b1) (i, b2)
  have hΩ_psd : Ω.PosSemidef := by
    simpa only [Ω, Matrix.conjTranspose_conjTranspose] using
      ctx.ω.positive.conjTranspose_mul_mul_same W
  have hτ_psd : ∀ i : Qubit, (τ i).PosSemidef := by
    intro i
    let E_i : CMatrix Path Qubit := fun p b => if p = (i, b) then 1 else 0
    have hEq : τ i = E_iᴴ * Ω * E_i := by
      ext b1 b2
      simp only [τ, Matrix.mul_apply, Matrix.conjTranspose_apply, E_i]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single b2]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single b1]
            · simp
            · intro b _ hb; simp [hb]
            · simp
          · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
          · simp
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · simp
    rw [hEq]
    exact hΩ_psd.conjTranspose_mul_mul_same E_i
  have hω_eq : ctx.ω.matrix = ∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i := by
    have hΩ_sum : Ω = ∑ i : Qubit, Matrix.single i i (1 : ℂ) ⊗ₖ τ i := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, τ]
      by_cases ha : a1 = a2
      · subst ha
        rw [Finset.sum_eq_single a1]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      · rw [hΩ_off a1 a2 b1 b2 ha]
        symm
        exact Finset.sum_eq_zero fun i _ => by
          by_cases h1 : i = a1
          · subst h1; simp [ha]
          · simp [h1]
    calc ctx.ω.matrix = (W * Wᴴ) * ctx.ω.matrix * (W * Wᴴ) := by rw [hWr, Matrix.one_mul, Matrix.mul_one]
      _ = W * Ω * Wᴴ := by simp only [Ω, Matrix.mul_assoc]
      _ = ∑ i : Qubit, W * (Matrix.single i i (1 : ℂ) ⊗ₖ τ i) * Wᴴ := by
            rw [hΩ_sum, Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hTerm : W * (Matrix.single i i (1 : ℂ) ⊗ₖ τ i) * Wᴴ =
                (U * Matrix.single i i (1 : ℂ) * Uᴴ) ⊗ₖ τ i := by
              simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
                ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
            rw [hTerm]; congr 1
            ext a1 a2
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
              Matrix.vecMulVec_apply, u, Pi.star_apply]
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hk; simp [hk.symm]
              · simp
            · intro k _ hk; simp [Ne.symm hk]
            · simp
  have hSame : ∀ i : Qubit, ∃ μ : ℂ, (ctx.LA 0).mulVec (u i) = μ • (ctx.LA 1).mulVec (u i) := by
    intro i
    refine ⟨lam i, ?_⟩
    have hNU : N * U = U * Matrix.diagonal lam := by
      rw [hNdiag, Matrix.mul_assoc, hUl, Matrix.mul_one]
    have hEig : N.mulVec (u i) = lam i • u i := by
      ext a
      have hEnt := congrFun (congrFun hNU a) i
      rw [Matrix.mul_diagonal] at hEnt
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u,
        mul_comm] using hEnt
    calc (ctx.LA 0).mulVec (u i)
        = (ctx.LA 1 * (ctx.LA 1)ᴴ * ctx.LA 0).mulVec (u i) := by rw [(ctx.hLA_unit 1).2, Matrix.one_mul]
      _ = (ctx.LA 1).mulVec (N.mulVec (u i)) := by rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = lam i • (ctx.LA 1).mulVec (u i) := by rw [hEig, Matrix.mulVec_smul]
  exact ctx.hTO_not_same_ray_A u τ hτ_psd hω_eq hSame

/-- **Self-Contained Site-B Relative-Clock Commutant Guard (ZERO `PosDef`, Singular & Faithful `ω`):**
Exact site-B mirror via `ctx.swap`. -/
theorem false_of_relativeClockB_commutant_eqEq {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (K : QMat) (hNonScalar : ∀ c : ℂ, K ≠ c • (1 : QMat))
    (hCommN : K * ((ctx.LB 1)ᴴ * ctx.LB 0) = ((ctx.LB 1)ᴴ * ctx.LB 0) * K)
    (hCommω : ((1 : QMat) ⊗ₖ K) * ctx.ω.matrix = ctx.ω.matrix * ((1 : QMat) ⊗ₖ K)) : False := by
  apply false_of_relativeClockA_commutant_eqEq ctx.swap K hNonScalar hCommN
  change (K ⊗ₖ (1 : QMat)) * swapPathMatrix ctx.ω.matrix =
    swapPathMatrix ctx.ω.matrix * (K ⊗ₖ (1 : QMat))
  have hSwapMul : ∀ A C : PMat, swapPathMatrix (A * C) = swapPathMatrix A * swapPathMatrix C :=
    fun A C => (Matrix.submatrix_mul_equiv A C (Equiv.prodComm Qubit Qubit)
      (Equiv.prodComm Qubit Qubit) (Equiv.prodComm Qubit Qubit)).symm
  have hSwapKron : swapPathMatrix ((1 : QMat) ⊗ₖ K) = K ⊗ₖ (1 : QMat) := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [swapPathMatrix, Matrix.kroneckerMap_apply, mul_comm]
  have hEq := congrArg swapPathMatrix hCommω
  rw [hSwapMul, hSwapMul, hSwapKron] at hEq
  exact hEq

/-- **Non-Z-Normalizing Clock Off-Phase Vanishing (Site A):**
Whenever `(ctx.LA c₁)ᴴ * pauliZ * ctx.LA c₂ ∉ {±pauliZ}` for all `c₁, c₂`, EVERY admitted Alice gate
`g` (`localLiftA g ∈ ctx.G`) has zero off-phase Heisenberg block (`H i j = 0 → siteHeisenbergBlock g i j O = 0`). -/
theorem off_phase_heisenberg_zero_of_non_z_normalizing_clock_A
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hClock : ∀ (c₁ c₂ : Qubit) (s : ℂ), (s = 1 ∨ s = -1) →
      (ctx.LA c₁)ᴴ * pauliZ * ctx.LA c₂ ≠ s • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) (O : QMat) :
    siteHeisenbergBlock g i j O = 0 := by
  by_contra hNe
  obtain ⟨s, hs, hTr⟩ := eqeq_localA_off_phase_clock_transport ctx h g hg O i j hij hOff hNe
  exact hClock i.1 j.1 s hs hTr

/-- **Non-Z-Normalizing Clock Off-Phase Vanishing (Site B):** Exact Bob mirror. -/
theorem off_phase_heisenberg_zero_of_non_z_normalizing_clock_B
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hClock : ∀ (c₁ c₂ : Qubit) (s : ℂ), (s = 1 ∨ s = -1) →
      (ctx.LB c₁)ᴴ * pauliZ * ctx.LB c₂ ≠ s • pauliZ)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) (O : QMat) :
    siteHeisenbergBlock g i j O = 0 := by
  by_contra hNe
  obtain ⟨s, hs, hTr⟩ := eqeq_localB_off_phase_clock_transport ctx h g hg O i j hij hOff hNe
  exact hClock i.1 j.1 s hs hTr

/-! ## Section 4: Unconditional Arbitrary-Word Matter-Factoring Terminal & Prefix Closure (ZERO `PosDef`, ZERO `hCert`!) -/

/-- Exact `busOffdiagContraction` for a matter-factoring gate `W = V ⊗ₖ U` on population seed `pop_k`. -/
private lemma busOffdiagContraction_factor_pop {B : Type} [Fintype B] [DecidableEq B]
    (ω : PMat) (hTr : ω.trace = 1) (V : PMat) (hVl : Vᴴ * V = 1)
    (U : CMatrix (Bus B) (Bus B)) (k i j : Bus B) (hij : i ≠ j) :
    busOffdiagContraction ω (conjAct (V ⊗ₖ U) (popSeed k)) i j = star (U k i) * U k j := by
  have hConj : conjAct (V ⊗ₖ U) (popSeed k) = (1 : PMat) ⊗ₖ (Uᴴ * Matrix.single k k (1 : ℂ) * U) := by
    simp only [conjAct, popSeed, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hVl]
  simp only [busOffdiagContraction, Matrix.of_apply, if_neg hij, hConj]
  have hBlk : matterBlock ((1 : PMat) ⊗ₖ (Uᴴ * Matrix.single k k (1 : ℂ) * U)) i j =
      (star (U k i) * U k j) • (1 : PMat) := by
    ext p q
    simp only [matterBlock, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp; ring
      · intro r _ hr; simp [Ne.symm hr]
      · simp
    · intro r _ hr
      have h0 : ∑ x : Bus B, star (U x i) * (if k = x ∧ k = r then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [Ne.symm hr]
      rw [h0, zero_mul]
    · simp
  rw [hBlk, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, hTr, mul_one]

/-- Exact `compressedEffect` for a matter-factoring gate `W = V ⊗ₖ U`. -/
private lemma compressedEffect_factor_eq {B : Type} [Fintype B] [DecidableEq B]
    (ω : PMat) (hTr : ω.trace = 1) (V : PMat) (hVl : Vᴴ * V = 1)
    (U : CMatrix (Bus B) (Bus B)) (k i j : Bus B) :
    compressedEffect ω (V ⊗ₖ U) k i j = star (U k i) * U k j := by
  have hConj : (V ⊗ₖ U)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * (V ⊗ₖ U) =
      (1 : PMat) ⊗ₖ (Uᴴ * Matrix.single k k (1 : ℂ) * U) := by
    simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hVl]
  have hEnt (p q : Path) :
      ((V ⊗ₖ U)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * (V ⊗ₖ U)) (q, i) (p, j) =
      (if q = p then (1 : ℂ) else 0) * (star (U k i) * U k j) := by
    rw [hConj, Matrix.kroneckerMap_apply, Matrix.one_apply]
    congr 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · simp
    · intro r _ hr
      have h0 : ∑ x : Bus B, star (U x i) * (if k = x ∧ k = r then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [Ne.symm hr]
      rw [h0, zero_mul]
    · simp
  unfold compressedEffect
  calc ∑ p : Path, ∑ q : Path,
          ω p q * ((V ⊗ₖ U)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * (V ⊗ₖ U)) (q, i) (p, j)
      = ∑ p : Path, ∑ q : Path, ω p q * ((if q = p then (1 : ℂ) else 0) * (star (U k i) * U k j)) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hEnt p q]
    _ = ∑ p : Path, ω p p * (star (U k i) * U k j) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; simp [hqp]
        · simp
    _ = ω.trace * (star (U k i) * U k j) := by
        rw [← Finset.sum_mul]; rfl
    _ = star (U k i) * U k j := by rw [hTr, one_mul]

/-- If every column of a finite unitary matrix `U` has at most one nonzero entry, then every row
of `U` also has at most one nonzero entry (`U` is monomial!). -/
private lemma unitary_rows_at_most_one_of_cols {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : CMatrix ι ι) (hUl : Uᴴ * U = 1) (_hUr : U * Uᴴ = 1)
    (hCol : ∀ k u v : ι, u ≠ v → U u k * star (U v k) = 0) :
    ∀ k i j : ι, i ≠ j → star (U k i) * U k j = 0 := by
  -- Every column `k` has a unique nonzero row `π k`.
  have hExRow (k : ι) : ∃ r : ι, U r k ≠ 0 := by
    by_contra! hAll
    have h1 := congrFun (congrFun hUl k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have h0 : ∑ r : ι, star (U r k) * U r k = 0 :=
      Finset.sum_eq_zero fun r _ => by simp [hAll r]
    rw [h0] at h1; exact zero_ne_one h1
  let π : ι → ι := fun k => Classical.choose (hExRow k)
  have hπ_ne (k : ι) : U (π k) k ≠ 0 := Classical.choose_spec (hExRow k)
  have hColZero (k r : ι) (hr : r ≠ π k) : U r k = 0 := by
    have h := hCol k r (π k) hr
    exact (mul_eq_zero.mp h).resolve_right (star_ne_zero.mpr (hπ_ne k))
  -- `π` is injective by column orthogonality `(Uᴴ * U)_{k₁, k₂} = 0` for `k₁ ≠ k₂`.
  have hπ_inj : Function.Injective π := by
    intro k₁ k₂ hEq
    by_contra hne
    have hOrth := congrFun (congrFun hUl k₁) k₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hne] at hOrth
    rw [Finset.sum_eq_single (π k₁)] at hOrth
    · rw [hEq] at hOrth
      exact mul_ne_zero (star_ne_zero.mpr (hπ_ne k₁)) (hπ_ne k₂) (by simpa [hEq] using hOrth)
    · intro r _ hr; rw [hColZero k₁ r hr, star_zero, zero_mul]
    · simp
  have hπ_surj : Function.Surjective π := Finite.injective_iff_surjective.mp hπ_inj
  -- Therefore `U k i ≠ 0` forces `π i = k`, so `i = j` if both `U k i ≠ 0` and `U k j ≠ 0`.
  intro k i j hij
  by_contra hNz
  have hi : U k i ≠ 0 := fun h0 => hNz (by rw [h0, star_zero, zero_mul])
  have hj : U k j ≠ 0 := fun h0 => hNz (by rw [h0, mul_zero])
  have hpi : k = π i := by by_contra hne; exact hi (hColZero i k hne)
  have hpj : k = π j := by by_contra hne; exact hj (hColZero j k hne)
  exact hij (hπ_inj (hpi.symm.trans hpj))

/-- **UNCONDITIONAL MATTER-FACTORING TERMINAL CLOSURE (ZERO `PosDef`, ARBITRARY `|B|`, ARBITRARY WORD LENGTH!):**
If `ctx.T = V ⊗ₖ U` (ANY unitary `V : PMat` and ANY unitary `U : CMatrix (Bus B) (Bus B)`),
the exact reached comparison `J (ω ⊗ I) = A ⊗ diag(f)` holds with `f i ∈ {±1}`, and `H` has at least
one cross-order edge (`h.H i₀ j₀ ≠ 0 ∧ i₀.1 ≠ j₀.1`), then **CONSTRUCTIVELY** there exists `k : Bus B`
with `coupledKernelResidual ctx.ω.matrix h.H (conjAct ctx.Tᴴ (popSeed k)) ≠ 0`! -/
theorem exists_adjoint_pop_residual_of_matter_factoring_terminal
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (V : PMat) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (U : CMatrix (Bus B) (Bus B)) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hT : ctx.T = V ⊗ₖ U)
    (A : PMat) (f : Bus B → ℂ) (_hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = A ⊗ₖ Matrix.diagonal f)
    (i₀ j₀ : Bus B) (hEdge : h.H i₀ j₀ ≠ 0) (hCross : i₀.1 ≠ j₀.1) :
    ∃ k : Bus B, coupledKernelResidual ctx.ω.matrix h.H (conjAct ctx.Tᴴ (popSeed k)) ≠ 0 := by
  let Zbus : CMatrix (Bus B) (Bus B) := Matrix.diagonal physicalSign
  have hZ_eq : outputOrderSign (M := Bus B) Prod.fst = (1 : PMat) ⊗ₖ Zbus := by
    ext ⟨p, i⟩ ⟨q, j⟩
    by_cases hp : p = q <;> by_cases hi : i = j <;>
      simp [outputOrderSign, Zbus, physicalSign, Matrix.kroneckerMap_apply, hp, hi]
  have hJ_eq : reachedOrderReflection ctx = (1 : PMat) ⊗ₖ (Uᴴ * Zbus * U) := by
    simp only [reachedOrderReflection, hT, hZ_eq, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hVl]
  -- Contract `Path` trace in `hCompare` to get `Uᴴ * Zbus * U = A.trace • Matrix.diagonal f` (ZERO `PosDef`!)
  have hUZU : Uᴴ * Zbus * U = A.trace • Matrix.diagonal f := by
    ext a b
    have hBlk : ∀ p : Path,
        (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (p, a) (p, b) =
        (A ⊗ₖ Matrix.diagonal f) (p, a) (p, b) :=
      fun p => congrFun (congrFun hCompare (p, a)) (p, b)
    have hLHS : ∑ p : Path,
        (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (p, a) (p, b) =
        (Uᴴ * Zbus * U) a b := by
      rw [hJ_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      have hSum : ∑ p : Path, (ctx.ω.matrix ⊗ₖ (Uᴴ * Zbus * U)) (p, a) (p, b) =
          ctx.ω.matrix.trace * (Uᴴ * Zbus * U) a b := by
        simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul]; rfl
      rw [hSum, ctx.ω.trace_one, one_mul]
    have hRHS : ∑ p : Path, (A ⊗ₖ Matrix.diagonal f) (p, a) (p, b) =
        A.trace * Matrix.diagonal f a b := by
      simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul]; rfl
    rw [← hLHS, Finset.sum_congr rfl (fun p _ => hBlk p), hRHS]
    simp [Matrix.smul_apply, smul_eq_mul]
  -- `A.trace ≠ 0`: since `Uᴴ * Zbus * U` is nonzero (unitary conjugate of `Zbus`!).
  have hAtr_ne : A.trace ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hUZU
    have hZ0 : Zbus = 0 := by
      calc Zbus = (U * Uᴴ) * Zbus * (U * Uᴴ) := by rw [hUr, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * Zbus * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hUZU, Matrix.mul_zero, Matrix.zero_mul]
    let b0 : B := Classical.arbitrary B
    have hEnt := congrFun (congrFun hZ0 (0, b0)) (0, b0)
    simp [Zbus, physicalSign] at hEnt
  -- Hence `U * Matrix.single k k 1 * Uᴴ` commutes with `Zbus`, so cross-order entries vanish!
  have hCrossZero (k u v : Bus B) (huv : u.1 ≠ v.1) : U u k * star (U v k) = 0 := by
    have hCommD : (Matrix.single k k (1 : ℂ)) * (Uᴴ * Zbus * U) =
        (Uᴴ * Zbus * U) * (Matrix.single k k (1 : ℂ)) := by
      rw [hUZU, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      ext r s
      by_cases hrs : r = s
      · subst hrs; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      · simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
        by_cases hkr : k = r <;> by_cases hks : k = s
        · exact (hrs (hkr.symm.trans hks)).elim
        · simp [hkr, hrs]
        · simp [hks, Ne.symm hrs]
        · simp [hkr, hks]
    have hCommZ : (U * Matrix.single k k (1 : ℂ) * Uᴴ) * Zbus =
        Zbus * (U * Matrix.single k k (1 : ℂ) * Uᴴ) := by
      calc (U * Matrix.single k k 1 * Uᴴ) * Zbus
          = U * (Matrix.single k k 1 * (Uᴴ * Zbus * U)) * Uᴴ := by
            simp only [Matrix.mul_assoc, hUr, Matrix.mul_one]
        _ = U * ((Uᴴ * Zbus * U) * Matrix.single k k 1) * Uᴴ := by rw [hCommD]
        _ = (U * Uᴴ) * Zbus * (U * Matrix.single k k 1 * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = Zbus * (U * Matrix.single k k 1 * Uᴴ) := by rw [hUr, Matrix.one_mul]
    have hEnt := congrFun (congrFun hCommZ u) v
    simp only [Zbus, Matrix.mul_diagonal, Matrix.diagonal_mul] at hEnt
    have hEntVal : (U * Matrix.single k k (1 : ℂ) * Uᴴ) u v = U u k * star (U v k) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · simp
      · intro r _ hr
        have h0 : ∑ x : Bus B, U u x * (if k = x ∧ k = r then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [Ne.symm hr]
        rw [h0, zero_mul]
      · simp
    rw [hEntVal] at hEnt
    have hSignNe : physicalSign v - physicalSign u ≠ 0 := by
      rcases u with ⟨a, bu⟩; rcases v with ⟨c, bv⟩
      fin_cases a <;> fin_cases c <;> simp [physicalSign] at huv ⊢
      all_goals norm_num
    have hMul0 : (physicalSign v - physicalSign u) * (U u k * star (U v k)) = 0 := by
      linear_combination hEnt
    exact (mul_eq_zero.mp hMul0).resolve_left hSignNe
  -- By contradiction: if `coupledKernelResidual ω h.H (conjAct Tᴴ (popSeed k)) = 0` for all `k`,
  -- then every column of `U` has ≤ 1 nonzero entry, forcing `T` to have diagonal populations!
  by_contra! hAllZero
  have hNormH_ne : ((h.Hᴴ * h.H).trace.re : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (frobNormSq_re_pos_of_ne_zero h.H h.nonzero))
  have hColMono : ∀ k u v : Bus B, u ≠ v → U u k * star (U v k) = 0 := by
    intro k u v huv
    have hResK := hAllZero k
    have hTadj : ctx.Tᴴ = Vᴴ ⊗ₖ Uᴴ := by rw [hT, Matrix.conjTranspose_kronecker]
    have hBus (a b : Bus B) (hab : a ≠ b) :
        busOffdiagContraction ctx.ω.matrix (conjAct ctx.Tᴴ (popSeed k)) a b =
        U a k * star (U b k) := by
      rw [hTadj, busOffdiagContraction_factor_pop ctx.ω.matrix ctx.ω.trace_one Vᴴ
        (by rw [Matrix.conjTranspose_conjTranspose]; exact hVr) Uᴴ k a b hab]
      simp [Matrix.conjTranspose_apply]
    -- Evaluate `hResK` at cross-order edge `(i₀, j₀)` to force `(h.H * A_k).trace = 0`!
    have hi0j0 : i₀ ≠ j₀ := fun heq => hCross (congrArg Prod.fst heq)
    have hAtEdge := congrFun (congrFun hResK i₀) j₀
    simp only [coupledKernelResidual, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, hBus i₀ j₀ hi0j0, hCrossZero k i₀ j₀ hCross, mul_zero, zero_sub, neg_eq_zero] at hAtEdge
    have hTr0 : (h.H * busOffdiagContraction ctx.ω.matrix (conjAct ctx.Tᴴ (popSeed k))).trace = 0 :=
      (mul_eq_zero.mp hAtEdge).resolve_right hEdge
    have hAtUV := congrFun (congrFun hResK u) v
    simp only [coupledKernelResidual, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, hBus u v huv, hTr0, zero_mul, sub_zero] at hAtUV
    exact (mul_eq_zero.mp hAtUV).resolve_left hNormH_ne
  have hRowMono := unitary_rows_at_most_one_of_cols U hUl hUr hColMono
  obtain ⟨k, i, j, hij, hPopNe⟩ :=
    r3_terminal_has_nondiagonal_population ctx h.H h.diagonal_zero h.nonzero h.kernel
  rw [hT, compressedEffect_factor_eq ctx.ω.matrix ctx.ω.trace_one V hVl U k i j] at hPopNe
  exact hPopNe (hRowMono k i j hij)

/-- Direct `False` return for ANY matter-factoring terminal `T = V ⊗ₖ U` with a cross-order `H`-edge
(ZERO `PosDef`, ZERO canonical arms, arbitrary finite nonempty `B`, arbitrary word length!). -/
theorem false_of_matter_factoring_terminal_cross_order_edge
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hW : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hD : ∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G)
    (hT_word : localCircuit wordLetters = ctx.T)
    (V : PMat) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (U : CMatrix (Bus B) (Bus B)) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hT_fact : ctx.T = V ⊗ₖ U)
    (A : PMat) (f : Bus B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = A ⊗ₖ Matrix.diagonal f)
    (i₀ j₀ : Bus B) (hEdge : h.H i₀ j₀ ≠ 0) (hCross : i₀.1 ≠ j₀.1) : False := by
  obtain ⟨k, hNe⟩ := exists_adjoint_pop_residual_of_matter_factoring_terminal ctx h V hVl hVr
    U hUl hUr hT_fact A f hf hCompare i₀ j₀ hEdge hCross
  have hTadj_pool : InLiteralPrefixPool wordLetters temporalLetters ctx.Tᴴ := by
    rw [← hT_word]; exact (fullWord_mem_literalPrefixPool wordLetters temporalLetters).2
  have hEq : ctx.Tᴴ = ctx.Tᴴ * (localCircuit temporalLetters ^ 0) * (1 : Gate B)ᴴ := by
    simp [pow_zero]
  rw [hEq] at hNe
  exact false_of_prefixClock_coupledKernelResidual_ne_zero ctx h wordLetters temporalLetters hW hD
    ctx.Tᴴ 1 (popSeed k) hTadj_pool (one_mem_literalPrefixPool wordLetters temporalLetters) 0
    (popSeed_isHermitian k) (popSeed_isNativeSeed k) hNe

/-- **UNCONDITIONAL TWO-BUS MATTER-FACTORING TERMINAL MODEL EXCLUSION (ZERO `hCert`, ZERO `PosDef`!):**
On `|B| = 2`, EVERY matter-factoring terminal `ctx.T = V ⊗ₖ U` of ARBITRARY word length (covering
`MED_EQ`, `SC1/2`, canonical & twisted clocks, singular rank-3 & faithful rank-4 `ω`, coincident &
distinct clock spectra) is excluded directly into `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)`! -/
theorem quantum_strict_b2_r3_eq_eq_matter_factoring_two_bus_not_gie
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hEqCtx : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) → (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        EquatorialMatchingContext ctx)
    (hFactTwoBus : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        rest = 2 ∧
        ∃ (V : PMat) (U : CMatrix (Bus (Fin rest)) (Bus (Fin rest))),
          Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ctx.T = V ⊗ₖ U) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r3_eq_eq_quotientCert_not_gie kappa m hBase hShadow hBg hEqCtx ?_
  intro rest hrest e ctx h wordLetters temporalLetters hOrder hω hW hD hT _ hReidx
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨hBus, V, U, hVl, hVr, hUl, hUr, hTfact⟩ := hFactTwoBus rest hrest e ctx hOrder hω hReidx
  obtain ⟨K, f, b₀, b₁, s, _hb, hs, hf_eq, hCompare, hEdges, _⟩ :=
    literal_eqeq_two_bus_sign_fiber_shape kappa m hBase hShadow hBg e hOrder ctx hω hReidx h hBus
  have hf : ∀ i, f i = 1 ∨ f i = -1 := by
    intro i
    rw [hf_eq i]
    rcases hs with rfl | rfl <;> rcases i with ⟨a, b⟩ <;> fin_cases a <;>
      by_cases hbb : b = b₀ <;> simp [physicalSign, hbb]
  obtain ⟨i₀, j₀, hEdge⟩ : ∃ i₀ j₀, h.H i₀ j₀ ≠ 0 := by
    by_contra! hAll; exact h.nonzero (Matrix.ext hAll)
  obtain ⟨k, hNe⟩ := exists_adjoint_pop_residual_of_matter_factoring_terminal ctx h V hVl hVr
    U hUl hUr hTfact K f hf hCompare i₀ j₀ hEdge (hEdges i₀ j₀ hEdge).1
  refine Or.inl ⟨conjAct ctx.Tᴴ (popSeed k), ?_, hNe⟩
  have hTadj_pool : InLiteralPrefixPool wordLetters temporalLetters ctx.Tᴴ := by
    rw [← hT]; exact (fullWord_mem_literalPrefixPool wordLetters temporalLetters).2
  have hEq : ctx.Tᴴ = ctx.Tᴴ * (localCircuit temporalLetters ^ 0) * (1 : Gate (Fin rest))ᴴ := by
    simp [pow_zero]
  rw [hEq]
  exact conjAct_prefixClock_mem_signedOrbitSubspace wordLetters temporalLetters
    hTadj_pool (one_mem_literalPrefixPool wordLetters temporalLetters) 0
    (popSeed_isHermitian k) (popSeed_isNativeSeed k)

/-- **UNCONDITIONAL MATTER-FACTORING PREFIX OFF-PHASE ROUTE EXCLUSION (14-LETTER MECHANISM, ZERO `PosDef`!):**
If ANY literal prefix/subword `p ∈ InLiteralPrefixPool wordLetters temporalLetters` factors as
`p = V ⊗ₖ U` (unitary `V : PMat`) and has a column `k` with nonzero support on two distinct labels
`(u, v)` off the `H`-matching (`u ≠ v`, `h.H u v = 0`, `U u k ≠ 0`, `U v k ≠ 0`), then
`coupledKernelResidual ctx.ω.matrix h.H (conjAct pᴴ (popSeed k)) ≠ 0`, directly discharging `hCert`! -/
theorem exists_adjoint_pop_residual_of_matter_factoring_prefix_offphase_route
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (p : Gate B) (V : PMat) (hVr : V * Vᴴ = 1) (U : CMatrix (Bus B) (Bus B))
    (hp_fact : p = V ⊗ₖ U)
    (k u v : Bus B) (huv : u ≠ v) (hOff : h.H u v = 0)
    (hu : U u k ≠ 0) (hv : U v k ≠ 0) :
    coupledKernelResidual ctx.ω.matrix h.H (conjAct pᴴ (popSeed k)) ≠ 0 := by
  intro hZero
  have hEnt := congrFun (congrFun hZero u) v
  have hPadj : pᴴ = Vᴴ ⊗ₖ Uᴴ := by rw [hp_fact, Matrix.conjTranspose_kronecker]
  have hBus : busOffdiagContraction ctx.ω.matrix (conjAct pᴴ (popSeed k)) u v = U u k * star (U v k) := by
    rw [hPadj, busOffdiagContraction_factor_pop ctx.ω.matrix ctx.ω.trace_one Vᴴ
      (by rw [Matrix.conjTranspose_conjTranspose]; exact hVr) Uᴴ k u v huv]
    simp [Matrix.conjTranspose_apply]
  simp only [coupledKernelResidual, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul, hBus, hOff, mul_zero, sub_zero] at hEnt
  have hNormH_ne : ((h.Hᴴ * h.H).trace.re : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (frobNormSq_re_pos_of_ne_zero h.H h.nonzero))
  exact mul_ne_zero hNormH_ne (mul_ne_zero hu (star_ne_zero.mpr hv)) hEnt

/-- Forward mirror of `exists_adjoint_pop_residual_of_matter_factoring_prefix_offphase_route`:
if `p = V ⊗ₖ U` has a row `k` with nonzero support on two distinct off-phase labels `(u, v)`,
then `coupledKernelResidual ctx.ω.matrix h.H (conjAct p (popSeed k)) ≠ 0`! -/
theorem exists_pop_residual_of_matter_factoring_prefix_forward_offphase_mix
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (p : Gate B) (V : PMat) (hVl : Vᴴ * V = 1) (U : CMatrix (Bus B) (Bus B))
    (hp_fact : p = V ⊗ₖ U)
    (k u v : Bus B) (huv : u ≠ v) (hOff : h.H u v = 0)
    (hu : U k u ≠ 0) (hv : U k v ≠ 0) :
    coupledKernelResidual ctx.ω.matrix h.H (conjAct p (popSeed k)) ≠ 0 := by
  intro hZero
  have hEnt := congrFun (congrFun hZero u) v
  have hBus : busOffdiagContraction ctx.ω.matrix (conjAct p (popSeed k)) u v = star (U k u) * U k v := by
    rw [hp_fact, busOffdiagContraction_factor_pop ctx.ω.matrix ctx.ω.trace_one V hVl U k u v huv]
  simp only [coupledKernelResidual, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul, hBus, hOff, mul_zero, sub_zero] at hEnt
  have hNormH_ne : ((h.Hᴴ * h.H).trace.re : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (frobNormSq_re_pos_of_ne_zero h.H h.nonzero))
  exact mul_ne_zero hNormH_ne (mul_ne_zero (star_ne_zero.mpr hu) hv) hEnt

/-! ## Section 5: Master `eqeq_literal_prefix_clock_fibre_rigidity` & Model-Level Consumer -/

/-- **Unified Prefix-Clock Fibre-Rigidity Exit Disjunction (`PrefixClockRigidityExit`):**
Collects ALL ZERO-`PosDef`, ZERO-canonical-arm, coincident-clock-safe exits on `(ctx, h, wordLetters, temporalLetters)`:
1. Direct literal prefix-clock pullback residual `p * D^j * qᴴ` (`j < 64`),
2. Coincident-safe Vandermonde clock-resonance off-line mode `B_ζ(conjAct p O) ∉ ℂ • H`,
3. Matter-factoring terminal `T = V ⊗ₖ U` with exact reached comparison and cross-order `H`-edge,
4. Matter-factoring prefix/subword `p = V ⊗ₖ U` with adjoint or forward off-phase mixing,
5. Singular-support Alice or Bob `Dg - g` pullback elimination (ZERO `PosDef`!),
6. Site-A or Site-B relative-clock commutant guard (ZERO `PosDef`!),
7. Frozen `false_of_eqEq_quotientCert` equatorial PSD (zero `hHit`) or cubic determinant ideal return. -/
inductive PrefixClockRigidityExit {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (wordLetters temporalLetters : List (LocalLetter B)) : Prop
  | prefixClockResidual (p q O : Gate B) (j : ℕ) (_hj : j < 64)
      (hp : InLiteralPrefixPool wordLetters temporalLetters p)
      (hq : InLiteralPrefixPool wordLetters temporalLetters q)
      (hOh : O.IsHermitian) (hOseed : IsNativeSeed O)
      (hNe : coupledKernelResidual ctx.ω.matrix h.H
        (conjAct (p * (localCircuit temporalLetters ^ j) * qᴴ) O) ≠ 0)
  | clockResonanceOffLine
      (lam : Path → ℂ) (E : Qubit → Path → PMat)
      (hPow : ∀ c n, ((ctx.LA c ⊗ₖ ctx.LB c) ^ n) = ∑ r : Path, (lam r) ^ n • E c r)
      (hPowH : ∀ c n, (((ctx.LA c ⊗ₖ ctx.LB c) ^ n)ᴴ) = ∑ r : Path, (star (lam r)) ^ n • E c r)
      (p O : Gate B) (hp : InLiteralPrefixPool wordLetters temporalLetters p)
      (hOh : O.IsHermitian) (hOseed : IsNativeSeed O)
      (ζ : ℂ) (hζ : ζ ∈ Finset.image (fun pq : Path × Path => lam pq.2 * star (lam pq.1)) Finset.univ)
      (hOffLine : ∀ c : ℂ, ∃ i j : Bus B, i ≠ j ∧
        clockResonanceMode ctx.ω.matrix lam E (conjAct p O) ζ i j ≠ c * h.H i j)
  | matterFactoringTerminal
      (V : PMat) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
      (U : CMatrix (Bus B) (Bus B)) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
      (hT_fact : ctx.T = V ⊗ₖ U)
      (A : PMat) (f : Bus B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
      (hCompare : reachedOrderReflection ctx *
          (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = A ⊗ₖ Matrix.diagonal f)
      (i₀ j₀ : Bus B) (hEdge : h.H i₀ j₀ ≠ 0) (hCross : i₀.1 ≠ j₀.1)
  | matterFactoringPrefixAdjointOffPhase
      (p : Gate B) (hp : InLiteralPrefixPool wordLetters temporalLetters p)
      (V : PMat) (hVr : V * Vᴴ = 1) (U : CMatrix (Bus B) (Bus B))
      (hp_fact : p = V ⊗ₖ U)
      (k u v : Bus B) (huv : u ≠ v) (hOff : h.H u v = 0)
      (hu : U u k ≠ 0) (hv : U v k ≠ 0)
  | matterFactoringPrefixForwardOffPhase
      (p : Gate B) (hp : InLiteralPrefixPool wordLetters temporalLetters p)
      (V : PMat) (hVl : Vᴴ * V = 1) (U : CMatrix (Bus B) (Bus B))
      (hp_fact : p = V ⊗ₖ U)
      (k u v : Bus B) (huv : u ≠ v) (hOff : h.H u v = 0)
      (hu : U k u ≠ 0) (hv : U k v ≠ 0)
  | aliceDgElimSingular
      (g : SiteGate B) (hgMem : localLiftA g ∈ ctx.G) (hgUnit : gᴴ * g = 1)
      (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
      (B₁ B₂ : QMat) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
      (hDet : diffXYDet ((ctx.LB 0)ᴴ * ctx.LB 1) B₁ B₂ ≠ 0)
      (hEqNz :
        equatorialProj1 (reHerm (aliceOrderContract g X 1)) ≠ 0 ∨
        equatorialProj1 (imHerm (aliceOrderContract g X 1)) ≠ 0)
  | bobDgElimSingular
      (hL : SiteGate B) (hhMem : localLiftB hL ∈ ctx.G) (hhUnit : hLᴴ * hL = 1)
      (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
      (A₁ A₂ : QMat) (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
      (hDet : diffXYDet ((ctx.LA 0)ᴴ * ctx.LA 1) A₁ A₂ ≠ 0)
      (hEqNz :
        equatorialProj1 (reHerm (bobOrderContract hL X 1)) ≠ 0 ∨
        equatorialProj1 (imHerm (bobOrderContract hL X 1)) ≠ 0)
  | clockCommutantA
      (K : QMat) (hNonScalar : ∀ c : ℂ, K ≠ c • (1 : QMat))
      (hCommN : K * ((ctx.LA 1)ᴴ * ctx.LA 0) = ((ctx.LA 1)ᴴ * ctx.LA 0) * K)
      (hCommω : (K ⊗ₖ (1 : QMat)) * ctx.ω.matrix = ctx.ω.matrix * (K ⊗ₖ (1 : QMat)))
  | clockCommutantB
      (K : QMat) (hNonScalar : ∀ c : ℂ, K ≠ c • (1 : QMat))
      (hCommN : K * ((ctx.LB 1)ᴴ * ctx.LB 0) = ((ctx.LB 1)ᴴ * ctx.LB 0) * K)
      (hCommω : ((1 : QMat) ⊗ₖ K) * ctx.ω.matrix = ctx.ω.matrix * ((1 : QMat) ⊗ₖ K))
  | equatorialPsd
      (Q : PMat) (hEq : IsEquatorial Q) (hQ : Q.PosSemidef) (hNe : Q ≠ 0)
      (hMem : InOrbitPlusPerp ctx Q)
  | cubicDetIdeal
      (k : ℕ) (Yfam : Fin k → Gate B) (Xfam : Fin k → CMatrix (Bus B) (Bus B))
      (q : Fin k → PMat → ℝ)
      (hY : ∀ j, Yfam j ∈ signedOrbitSubspace (literalGenFinset wordLetters temporalLetters))
      (hXK : ∀ j, InQuantumShadowKernel ctx.ω.matrix ctx.T (Xfam j))
      (hXh : ∀ j, (Xfam j).IsHermitian)
      (hIdeal : ∀ R : PMat, IsEquatorial R →
        Matrix.det (equatorialCoeff R) =
          ∑ j : Fin k, hermInner (Yfam j) (R ⊗ₖ Xfam j) * q j R)

/-- **PROPOSED TARGET DECLARATION (`eqeq_literal_prefix_clock_fibre_rigidity`):**
Branch-local literal prefix-clock fibre-rigidity theorem on ANY finite nonempty bus `B`, BOTH
singular rank-3 and faithful rank-4 `ω`, coincident OR distinct clock spectra, ZERO `PosDef`,
ZERO canonical-arm assumption! Discharges `False` directly into frozen `false_of_eqEq_quotientCert`. -/
theorem eqeq_literal_prefix_clock_fibre_rigidity {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hW : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hD : ∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G)
    (hT_word : localCircuit wordLetters = ctx.T)
    (hD_word : localCircuit temporalLetters = sharedTemporalOp (B := B) ctx.LA ctx.LB)
    (hExit : PrefixClockRigidityExit ctx h wordLetters temporalLetters) : False := by
  cases hExit with
  | prefixClockResidual p q O j _ hp hq hOh hOseed hNe =>
      exact false_of_prefixClock_coupledKernelResidual_ne_zero ctx h wordLetters temporalLetters
        hW hD p q O hp hq j hOh hOseed hNe
  | clockResonanceOffLine lam E hPow hPowH p O hp hOh hOseed ζ hζ hOffLine =>
      exact false_of_clock_resonance_off_line ctx h wordLetters temporalLetters hW hD hD_word
        lam E hPow hPowH p O hp hOh hOseed ζ hζ hOffLine
  | matterFactoringTerminal V hVl hVr U hUl hUr hT_fact A f hf hCompare i₀ j₀ hEdge hCross =>
      exact false_of_matter_factoring_terminal_cross_order_edge ctx h wordLetters temporalLetters
        hW hD hT_word V hVl hVr U hUl hUr hT_fact A f hf hCompare i₀ j₀ hEdge hCross
  | matterFactoringPrefixAdjointOffPhase p hp V hVr U hp_fact k u v huv hOff hu hv =>
      have hNe := exists_adjoint_pop_residual_of_matter_factoring_prefix_offphase_route
        ctx h p V hVr U hp_fact k u v huv hOff hu hv
      have hEq : pᴴ = pᴴ * (localCircuit temporalLetters ^ 0) * (1 : Gate B)ᴴ := by simp [pow_zero]
      rw [hEq] at hNe
      exact false_of_prefixClock_coupledKernelResidual_ne_zero ctx h wordLetters temporalLetters
        hW hD pᴴ 1 (popSeed k) (inLiteralPrefixPool_adj hp)
        (one_mem_literalPrefixPool wordLetters temporalLetters) 0
        (popSeed_isHermitian k) (popSeed_isNativeSeed k) hNe
  | matterFactoringPrefixForwardOffPhase p hp V hVl U hp_fact k u v huv hOff hu hv =>
      have hNe := exists_pop_residual_of_matter_factoring_prefix_forward_offphase_mix
        ctx h p V hVl U hp_fact k u v huv hOff hu hv
      have hEq : p = p * (localCircuit temporalLetters ^ 0) * (1 : Gate B)ᴴ := by simp [pow_zero]
      rw [hEq] at hNe
      exact false_of_prefixClock_coupledKernelResidual_ne_zero ctx h wordLetters temporalLetters
        hW hD p 1 (popSeed k) hp (one_mem_literalPrefixPool wordLetters temporalLetters) 0
        (popSeed_isHermitian k) (popSeed_isNativeSeed k) hNe
  | aliceDgElimSingular g hgMem hgUnit X hX B₁ B₂ hB₁ hB₂ hDet hEqNz =>
      exact false_of_alice_dg_elim_singular ctx h g hgMem hgUnit X hX B₁ B₂ hB₁ hB₂ hDet hEqNz
  | bobDgElimSingular hL hhMem hhUnit X hX A₁ A₂ hA₁ hA₂ hDet hEqNz =>
      exact false_of_bob_dg_elim_singular ctx h hL hhMem hhUnit X hX A₁ A₂ hA₁ hA₂ hDet hEqNz
  | clockCommutantA K hNS hCN hCω =>
      exact false_of_relativeClockA_commutant_eqEq ctx K hNS hCN hCω
  | clockCommutantB K hNS hCN hCω =>
      exact false_of_relativeClockB_commutant_eqEq ctx K hNS hCN hCω
  | equatorialPsd Q hEq hQ hNe hMem =>
      exact false_of_eqEq_quotientCert ctx h (literalGenFinset wordLetters temporalLetters)
        (literalGenFinset_subset_G ctx wordLetters temporalLetters hW hD)
        (Or.inr (Or.inl ⟨Q, hEq, hQ, hNe, hMem⟩))
  | cubicDetIdeal k Yfam Xfam q hY hXK hXh hIdeal =>
      exact false_of_eqEq_quotientCert ctx h (literalGenFinset wordLetters temporalLetters)
        (literalGenFinset_subset_G ctx wordLetters temporalLetters hW hD)
        (Or.inr (Or.inr ⟨k, Yfam, Xfam, q, hY, hXK, hXh, hIdeal⟩))

/-- **MODEL-LEVEL MASTER CONSUMER (`quantum_strict_b2_r3_eq_eq_prefix_rigidity_not_gie`):**
Retains `ctx.T = reindexedCircuit m e m.core.word`, `wordLetters`, and `temporalLetters` on
arbitrary finite nonempty bus `B = Fin rest` at exact `1 / 100, 1 / 1000`, discharging BOTH
`PrefixClockRigidityExit` (via frozen `quantum_strict_b2_r3_eq_eq_quotientCert_not_gie`) AND
the inactive-alphabet PPT branch (`r3_le2_full_word_ppt_of_inactive_sites`) with ZERO `PosDef`
and ZERO canonical-arm assumption! -/
theorem quantum_strict_b2_r3_eq_eq_prefix_rigidity_not_gie
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hEqCtx : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) → (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        EquatorialMatchingContext ctx)
    (hRigidity : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest))
        (h : EquatorialMatchingContext ctx)
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) → (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        PrefixClockRigidityExit ctx h wordLetters temporalLetters ∨
        ((∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g) ∧
         (∀ g, localLiftB g ∈ ctx.G → HasDiagonalMediatorOrbit g))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters, hOrder, hω, hWMemG, hDMemG,
    hT, hD, hReidx, hOut⟩ := quantum_model_to_context_with_temporal_word kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  let h : EquatorialMatchingContext ctx :=
    hEqCtx rest hrest e ctx wordLetters temporalLetters hOrder hω hWMemG hDMemG hT hD hReidx
  rcases hRigidity rest hrest e ctx h wordLetters temporalLetters hOrder hω hWMemG hDMemG
    hT hD hReidx with hExit | ⟨hOffA, hOffB⟩
  · exact False.elim (eqeq_literal_prefix_clock_fibre_rigidity ctx h wordLetters temporalLetters
      hWMemG hDMemG hT hD hExit)
  · apply not_gie_of_ppt_return m
    rw [← hOut, ← hT]
    exact r3_le2_full_word_ppt_of_inactive_sites ctx h.H h.hermitian h.diagonal_zero h.nonzero
      h.kernel h.small ((h.sliceA _).mpr (by simp)) ((h.sliceA _).mpr (by simp))
      ((h.sliceB _).mpr (by simp)) ((h.sliceB _).mpr (by simp)) hOffA hOffB wordLetters hWMemG
      _ (m.point.mediator.reindex e).positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqPrefixFibreRigidity
