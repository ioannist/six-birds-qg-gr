import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqConeDichotomy

/-! # Signed-Primitive Fibre Elimination for `V2.V.ROWS.Q.3.EQ_EQ`

Mechanizes the uniform algebraic laws of `ROUTE-B2-R3-EQEQ-SIGNED-PRIMITIVE-FIBRE-ELIMINATION`
on top of the frozen equatorial orbit-cone dichotomy module
(`HeadlineShadowGQuantumB2R3EqEqConeDichotomy.lean`):

1. **Literal temporal-word extraction (`quantum_model_to_context_with_temporal_word`):**
   Exposes `m.core.order = .shared rest e`, both `wordLetters` (`w_T`) and `temporalLetters`
   (`w_D = m.temporalWord.map mkLetter`), singleton membership of every letter of `w_T` and `w_D`
   in `ctx.G`, `localCircuit wordLetters = ctx.T`, and
   `localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB` — without assuming canonical
   clock arms lie in `ctx.G`.
2. **Equatorial projection `P_E` & `S_H + E⊥` row/col collapse (`equatorialProj`,
   `InOrbitPlusPerp`, `det_equatorialCoeff_eq_zero_of_row_ann_mod_perp`,
   `det_equatorialCoeff_eq_zero_of_col_ann_mod_perp`):**
   Extends single-site row/column annihilation from `orbitEffectSpan ctx` (`S_H`) directly to
   `InOrbitPlusPerp ctx` (`S_H + E⊥`), lifting any `P_E(S_H)` common row or column modulo `E⊥`
   straight into `det C|_L ≡ 0`.
3. **Exact `Dg - g` pullback elimination identities (`aliceOrderContract`, `bobOrderContract`,
   `aliceOrderContract_sum_eq_zero`, `bobOrderContract_sum_eq_zero`,
   `matterContract_localLiftA_orderProj`, `matterContract_D_mul_localLiftA_bobSeed`,
   `matterContract_localLiftB_orderProj`, `matterContract_D_mul_localLiftB_aliceSeed`):**
   Proves uniformly for every finite nonempty `B`, every Alice-local unitary `g` (resp. Bob-local
   `h`) with `localLiftA g ∈ ctx.G` (resp. `localLiftB h ∈ ctx.G`), and every strict-kernel probe
   `X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`:
   - `M_0^X(g) + M_1^X(g) = 0` (and Bob mirror `N_0^X(h) + N_1^X(h) = 0`),
   - `ReH(M_1^X(g)) ⊗ I_B, ImH(M_1^X(g)) ⊗ I_B ∈ S_H`,
   - `ReH(M_1^X(g)) ⊗ (U_Bᴴ B₀ U_B - B₀), ImH(M_1^X(g)) ⊗ (U_Bᴴ B₀ U_B - B₀) ∈ S_H` for every
     Hermitian `B₀ : QMat`, where `U_B = (ctx.LB 0)ᴴ * ctx.LB 1` (and exact Bob mirror with
     `U_A = (ctx.LA 0)ᴴ * ctx.LA 1`).
4. **Non-equatorial clock axis surjectivity & depth-1 elimination (`diffXYDet`,
   `span_pauliX_pauliY_of_diffXYDet_ne_zero`, `false_of_alice_dg_elim`, `false_of_bob_dg_elim`)
   plus exact mixed-fibre block recurrence (`matterBlock`, `conj_block_recurrence`,
   `matterContract_eq_sum_matterBlock`):**
   Whenever `diffXYDet U_B B₁ B₂ ≠ 0` (non-equatorial relative clock axis `n_z(U_B) ≠ 0`) and
   `M_1^X(g)` has nonzero equatorial projection, Cramer's rule spans `{X_B, Y_B}` modulo `Z_B`
   and closes `False` immediately via `false_of_equatorial_orbit_cone_dichotomy` (and Bob mirror).
5. **Unified consumer (`quantum_strict_b2_r3_eq_eq_fibre_elim_not_gie`):**
   Dispatches all four verified closure pathways (Alice `Dg - g`, Bob `Dg - g`, `P_E(S_H)` common
   row/col, and nonzero PSD in `S_H + E⊥`) directly into
   `quantum_strict_b2_r3_eq_eq_not_gie_of_equatorial_dichotomy`.
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFibreElim

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll HeadlineShadowGQuantumB2R3EqEqSignFiber
open HeadlineShadowGQuantumB2R3EqEqConeDichotomy

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

/-! ## Section 1: Literal Model Extraction Exposing Both `w_T` and `w_D` (`m.temporalWord`) -/

/-- Extended literal extractor exposing `m.core.order = .shared rest e`, both `wordLetters` (`w_T`)
and `temporalLetters` (`w_D = m.temporalWord.map mkLetter`), singleton membership of every letter
of `w_T` and `w_D` in `ctx.G`, `localCircuit wordLetters = ctx.T`, and
`localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB`, without assuming canonical clock
arms lie in `ctx.G`. -/
theorem quantum_model_to_context_with_temporal_word (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum) :
    ∃ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∃ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e ∧
        ctx.ω = m.point.matter ∧
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) ∧
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) ∧
        localCircuit wordLetters = ctx.T ∧
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB ∧
        ctx.T = reindexedCircuit m e m.core.word ∧
        partialTraceRight
          (ctx.T *
            (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) *
            ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
  have hData := headline_shadowG_data kappa m hB hG
  obtain ⟨rest, e, hOrder, hTempCirc⟩ := hData.shared_word
  have hrest : 0 < rest := shared_rest_pos m e
  haveI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have htempKnown : temporalKnown (OriginalDisjointControl.row kappa) := by
    change (Tri.pos : Tri) ≠ .unknown; decide
  have hZych : ZychPrimitiveLaw m.temporal := (hB.2.1.2.2.2.1 htempKnown).1
  have hTO : temporalCompatible .pos m := hB.2.2.2.2.1
  have hMatterSel : selected m.domain.matter m.point.matter := hB.1.2.1.1
  have hTargetSel : selected m.domain.target ⟨m.point.target, m.point.target_normalized⟩ :=
    hB.1.2.1.2.1
  have hLA_unit : ∀ c, (localBranchA m.temporal c)ᴴ * localBranchA m.temporal c = 1 ∧
      localBranchA m.temporal c * (localBranchA m.temporal c)ᴴ = 1 := by
    intro c
    fin_cases c
    · change (m.temporal.b1.matrix * m.temporal.a1.matrix)ᴴ *
          (m.temporal.b1.matrix * m.temporal.a1.matrix) = 1 ∧ _
      have h1 : (m.temporal.b1.matrix * m.temporal.a1.matrix)ᴴ *
          (m.temporal.b1.matrix * m.temporal.a1.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.b1.matrixᴴ,
          show m.temporal.b1.matrixᴴ * m.temporal.b1.matrix = 1 from m.temporal.b1.legal,
          Matrix.one_mul,
          show m.temporal.a1.matrixᴴ * m.temporal.a1.matrix = 1 from m.temporal.a1.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    · change (m.temporal.a1.matrix * m.temporal.b1.matrix)ᴴ *
          (m.temporal.a1.matrix * m.temporal.b1.matrix) = 1 ∧ _
      have h1 : (m.temporal.a1.matrix * m.temporal.b1.matrix)ᴴ *
          (m.temporal.a1.matrix * m.temporal.b1.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.a1.matrixᴴ,
          show m.temporal.a1.matrixᴴ * m.temporal.a1.matrix = 1 from m.temporal.a1.legal,
          Matrix.one_mul,
          show m.temporal.b1.matrixᴴ * m.temporal.b1.matrix = 1 from m.temporal.b1.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hLB_unit : ∀ c, (localBranchB m.temporal c)ᴴ * localBranchB m.temporal c = 1 ∧
      localBranchB m.temporal c * (localBranchB m.temporal c)ᴴ = 1 := by
    intro c
    fin_cases c
    · change (m.temporal.b2.matrix * m.temporal.a2.matrix)ᴴ *
          (m.temporal.b2.matrix * m.temporal.a2.matrix) = 1 ∧ _
      have h1 : (m.temporal.b2.matrix * m.temporal.a2.matrix)ᴴ *
          (m.temporal.b2.matrix * m.temporal.a2.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.b2.matrixᴴ,
          show m.temporal.b2.matrixᴴ * m.temporal.b2.matrix = 1 from m.temporal.b2.legal,
          Matrix.one_mul,
          show m.temporal.a2.matrixᴴ * m.temporal.a2.matrix = 1 from m.temporal.a2.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    · change (m.temporal.a2.matrix * m.temporal.b2.matrix)ᴴ *
          (m.temporal.a2.matrix * m.temporal.b2.matrix) = 1 ∧ _
      have h1 : (m.temporal.a2.matrix * m.temporal.b2.matrix)ᴴ *
          (m.temporal.a2.matrix * m.temporal.b2.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.a2.matrixᴴ,
          show m.temporal.a2.matrixᴴ * m.temporal.a2.matrix = 1 from m.temporal.a2.legal,
          Matrix.one_mul,
          show m.temporal.b2.matrixᴴ * m.temporal.b2.matrix = 1 from m.temporal.b2.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hD_eq : reindexedCircuit m e m.temporalWord =
      sharedTemporalOp (B := Fin rest) (localBranchA m.temporal) (localBranchB m.temporal) := by
    ext ⟨⟨a1, b1⟩, ⟨c1, s1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, s2⟩⟩
    simp only [reindexedCircuit, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, hTempCirc, sharedLayout, Equiv.trans_apply, Equiv.prodAssoc_symm_apply,
      Equiv.prodComm_apply, Equiv.apply_symm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply,
      hZych.1, ControlledSchur.controlled, Matrix.one_apply, sharedTemporalOp, Matrix.sum_apply,
      orderProj, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single c1]
    · by_cases hc : c1 = c2 <;> by_cases hs : s1 = s2
      · subst hc; subst hs
        simp [orderBranch_eq_kronecker, Matrix.kroneckerMap_apply]
      · subst hc; simp [hs]
      · simp [hc]
      · simp [hc]
    · intro c _ hcc1
      by_cases h1 : (c1, s1) = (c2, s2)
      · simp [Ne.symm hcc1]
      · simp [h1]
    · intro h; exact (h (Finset.mem_univ c1)).elim
  let ctx : QuantumContext (Fin rest) :=
    { ω := m.point.matter
      hSep := hData.matter_separable
      LA := localBranchA m.temporal
      LB := localBranchB m.temporal
      hLA_unit := hLA_unit
      hLB_unit := hLB_unit
      hLA_sim := ⟨m.temporal.a1.matrix, m.temporal.a1.legal, mul_eq_one_comm.mp m.temporal.a1.legal,
        by
          change m.temporal.a1.matrix * m.temporal.b1.matrix =
            m.temporal.a1.matrix * (m.temporal.b1.matrix * m.temporal.a1.matrix) *
              m.temporal.a1.matrixᴴ
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp m.temporal.a1.legal,
            Matrix.mul_one]⟩
      hLB_sim := ⟨m.temporal.a2.matrix, m.temporal.a2.legal, mul_eq_one_comm.mp m.temporal.a2.legal,
        by
          change m.temporal.a2.matrix * m.temporal.b2.matrix =
            m.temporal.a2.matrix * (m.temporal.b2.matrix * m.temporal.a2.matrix) *
              m.temporal.a2.matrixᴴ
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp m.temporal.a2.legal,
            Matrix.mul_one]⟩
      hTO_not_prop := toPlus_branches_not_proportional m hTO hZych hData.matter_separable
      hTO_not_same_ray_A := fun u τ hτ hω hSame =>
        toPlus_not_same_ray_A m hTO hZych u τ hτ hω hSame
      hTO_not_same_ray_B := fun σ v hσ hω hSame =>
        toPlus_not_same_ray_B m hTO hZych σ v hσ hω hSame
      G := Set.range (signedCircuit m e)
      hG_unit := by rintro _ ⟨s, rfl⟩; exact signedCircuit_unitary m e s
      hG_one := ⟨[], rfl⟩
      hG_mul := by
        rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
        exact ⟨s₂ ++ s₁, signedCircuit_append m e s₂ s₁⟩
      hG_adj := by
        rintro _ ⟨s, rfl⟩
        exact ⟨s.reverse.map fun p => (p.1, !p.2), signedCircuit_inv m e s⟩
      hD_mem := ⟨m.temporalWord.map fun c => (c, true), by
        rw [signedCircuit_all_true, hD_eq]⟩
      T := reindexedCircuit m e m.core.word
      hT_mem := ⟨m.core.word.map fun c => (c, true), by rw [signedCircuit_all_true]⟩
      hAnn := by
        rintro _ ⟨s, rfl⟩ X hX
        exact quantum_signed_word_annihilation m e hData.direct_none hBg hData.mediator_free
          hOrder hMatterSel hTargetSel hData.dynamics_through_G s X hX }
  let mkLetter : Fin m.core.primitiveCount → LocalLetter (Fin rest) := fun c =>
    let U := (m.core.alphabet.operation c).submatrix
      (Equiv.prodCongr (Equiv.refl Qubit) e.symm)
      (Equiv.prodCongr (Equiv.refl Qubit) e.symm)
    match m.core.alphabet.lab c with
    | .a => .siteA U
    | .b => .siteB U
  have hmkLetter : ∀ c : Fin m.core.primitiveCount,
      (mkLetter c).toMatrix = reindexedCircuit m e [c] := by
    intro c
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    dsimp only [mkLetter]
    simp only [reindexedCircuit, ProcessEmbedding.circuit, Matrix.one_mul,
      ProcessEmbedding.globalOperation]
    cases m.core.alphabet.lab c <;>
      simp [LocalLetter.toMatrix, localLiftA, localLiftB, agLayout, bgLayout,
        Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hCirc_any : ∀ u : List (Fin m.core.primitiveCount),
      localCircuit (u.map mkLetter) = reindexedCircuit m e u := by
    intro u
    induction u with
    | nil =>
      simp only [List.map_nil, localCircuit, reindexedCircuit_nil]
    | cons c v ih =>
      simp only [List.map_cons, localCircuit, ih, hmkLetter c]
      have hsplit : c :: v = [c] ++ v := rfl
      rw [hsplit, reindexedCircuit_append]
  have hMem_any : ∀ u : List (Fin m.core.primitiveCount),
      ∀ l ∈ u.map mkLetter, l.toMatrix ∈ ctx.G := by
    intro u l hl
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    rw [hmkLetter c]
    exact ⟨[(c, true)], by simp [signedCircuit]⟩
  refine ⟨rest, hrest, e, ctx, m.core.word.map mkLetter, m.temporalWord.map mkLetter,
    hOrder, rfl, hMem_any m.core.word, hMem_any m.temporalWord,
    hCirc_any m.core.word, (hCirc_any m.temporalWord).trans hD_eq, rfl, ?_⟩
  change partialTraceRight _ = partialTraceRight
    ((FrozenCarrier.nativeOutput m.core m.point).matrix)
  unfold FrozenCarrier.nativeOutput FrozenCarrier.directInput
  rw [hData.direct_none]
  let E_eq : Whole (Qubit × Fin rest) ≃ Whole (Fin m.core.mediatorSize) :=
    Equiv.prodCongr (Equiv.refl Path) e.symm
  have hMat : reindexedCircuit m e m.core.word *
      (m.point.matter.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) *
      (reindexedCircuit m e m.core.word)ᴴ =
      (ProcessEmbedding.circuit m.core.alphabet m.core.word *
        (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix) *
        (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ).submatrix E_eq E_eq := by
    have hKr : m.point.matter.matrix ⊗ₖ (m.point.mediator.reindex e).matrix =
        (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix).submatrix E_eq E_eq := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      simp [Density.reindex, E_eq, Matrix.submatrix_apply]
    rw [hKr]
    change (ProcessEmbedding.circuit m.core.alphabet m.core.word).submatrix E_eq E_eq *
        (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix).submatrix E_eq E_eq *
        ((ProcessEmbedding.circuit m.core.alphabet m.core.word).submatrix E_eq E_eq)ᴴ = _
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [hMat]
  ext a1 a2
  simp only [partialTraceRight, Matrix.submatrix_apply, E_eq,
    Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
  exact Equiv.sum_comp e.symm (fun m' =>
    (ProcessEmbedding.circuit m.core.alphabet m.core.word *
      (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix) *
      (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ) (a1, m') (a2, m'))

/-! ## Section 2: Equatorial Projection `P_E` & `P_E(S_H)` Row/Column Collapse Modulo `E⊥` -/

/-- Single-qubit real equatorial coordinate `a_μ(A) = (1/2) Re Tr(A σ_μ)` for `μ ∈ {I, X, Y}`. -/
def eqCoord1 (A : QMat) (μ : Fin 3) : ℝ :=
  ((A * pauli3 μ).trace).re / 2

/-- Single-qubit orthogonal projection onto `span_ℝ{I, X, Y}`. -/
def equatorialProj1 (A : QMat) : QMat :=
  ∑ μ : Fin 3, ((eqCoord1 A μ : ℝ) : ℂ) • pauli3 μ

/-- Two-qubit orthogonal projection `P_E : Herm(4) → E = span_ℝ{I, X, Y}^{⊗ 2}`. -/
def equatorialProj (A : PMat) : PMat :=
  ∑ μ : Fin 3, ∑ ν : Fin 3, ((equatorialCoeff A μ ν : ℝ) : ℂ) • (pauli3 μ ⊗ₖ pauli3 ν)

/-- Membership in the lifted orbit-plus-perp cone subspace `S_H + E⊥`. -/
def InOrbitPlusPerp {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (P : PMat) : Prop :=
  ∃ M N : PMat, M ∈ orbitEffectSpan ctx ∧ IsEquatorialPerp N ∧ P = M + N

private lemma pauli3_isHermitian' (μ : Fin 3) : (pauli3 μ).IsHermitian := by
  fin_cases μ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauli3, Matrix.conjTranspose_apply]

private lemma trace_pauli3_mul' (μ ν : Fin 3) :
    (pauli3 μ * pauli3 ν).trace = if μ = ν then 2 else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [pauli3, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] <;> ring

private lemma trace_pauli3_kronecker_mul (μ₁ ν₁ μ₂ ν₂ : Fin 3) :
    ((pauli3 μ₁ ⊗ₖ pauli3 ν₁) * (pauli3 μ₂ ⊗ₖ pauli3 ν₂)).trace =
      if μ₁ = μ₂ ∧ ν₁ = ν₂ then 4 else 0 := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_pauli3_mul', trace_pauli3_mul']
  by_cases h1 : μ₁ = μ₂ <;> by_cases h2 : ν₁ = ν₂
  · simp [h1, h2]; norm_num
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma trace_hermitian_mul_hermitian_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : CMatrix ι ι) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace).im = 0 := by
  have hConj : star ((A * B).trace) = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have hIm := congrArg Complex.im hConj
  simp only [Complex.star_def, Complex.conj_im] at hIm
  linarith

private lemma eqCoord1_complex (A : QMat) (hA : A.IsHermitian) (μ : Fin 3) :
    ((eqCoord1 A μ : ℝ) : ℂ) = (A * pauli3 μ).trace / 2 := by
  apply Complex.ext
  · simp [eqCoord1]
  · simp [trace_hermitian_mul_hermitian_im_zero A (pauli3 μ) hA (pauli3_isHermitian' μ)]

private lemma equatorialCoeff_complex' (A : PMat) (hA : A.IsHermitian) (μ ν : Fin 3) :
    ((equatorialCoeff A μ ν : ℝ) : ℂ) = (A * (pauli3 μ ⊗ₖ pauli3 ν)).trace / 4 := by
  have hP : (pauli3 μ ⊗ₖ pauli3 ν).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      (pauli3_isHermitian' μ).eq, (pauli3_isHermitian' ν).eq]
  apply Complex.ext
  · simp [equatorialCoeff]
  · simp [trace_hermitian_mul_hermitian_im_zero A (pauli3 μ ⊗ₖ pauli3 ν) hA hP]

lemma equatorialProj1_isHermitian (A : QMat) : (equatorialProj1 A).IsHermitian := by
  rw [Matrix.IsHermitian]
  simp only [equatorialProj1, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    (pauli3_isHermitian' _).eq, Complex.star_def, Complex.conj_ofReal]

lemma equatorialProj_isHermitian (A : PMat) : (equatorialProj A).IsHermitian := by
  rw [Matrix.IsHermitian]
  simp only [equatorialProj, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_kronecker, (pauli3_isHermitian' _).eq, Complex.star_def,
    Complex.conj_ofReal]

lemma equatorialProj1_pauli3 (μ : Fin 3) : equatorialProj1 (pauli3 μ) = pauli3 μ := by
  simp only [equatorialProj1, eqCoord1, trace_pauli3_mul']
  rw [Finset.sum_eq_single μ]
  · simp
  · intro ν _ hne; simp [Ne.symm hne]
  · simp

lemma equatorialProj1_one : equatorialProj1 (1 : QMat) = pauli3 0 := by
  have h1 : (1 : QMat) = pauli3 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli3]
  rw [h1, equatorialProj1_pauli3]

lemma eqCoord1_add (A₁ A₂ : QMat) (μ : Fin 3) :
    eqCoord1 (A₁ + A₂) μ = eqCoord1 A₁ μ + eqCoord1 A₂ μ := by
  simp only [eqCoord1, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  ring

lemma eqCoord1_real_smul (r : ℝ) (A : QMat) (μ : Fin 3) :
    eqCoord1 ((r : ℂ) • A) μ = r * eqCoord1 A μ := by
  simp only [eqCoord1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

lemma equatorialProj1_add (A₁ A₂ : QMat) :
    equatorialProj1 (A₁ + A₂) = equatorialProj1 A₁ + equatorialProj1 A₂ := by
  simp only [equatorialProj1, eqCoord1_add, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

lemma equatorialProj1_real_smul (r : ℝ) (A : QMat) :
    equatorialProj1 ((r : ℂ) • A) = (r : ℂ) • equatorialProj1 A := by
  simp only [equatorialProj1, eqCoord1_real_smul, Complex.ofReal_mul, Finset.smul_sum, smul_smul]

/-- For any Hermitian `A : PMat`, the residual `A - equatorialProj A` lies in `E⊥`. -/
theorem sub_equatorialProj_isEquatorialPerp (A : PMat) (hA : A.IsHermitian) :
    IsEquatorialPerp (A - equatorialProj A) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hA.eq, (equatorialProj_isHermitian A).eq]
  · intro R hR
    conv_lhs => rw [equatorial_pauli_expansion R hR]
    simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    have hBasis : ((pauli3 μ ⊗ₖ pauli3 ν) * (A - equatorialProj A)).trace = 0 := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm (pauli3 μ ⊗ₖ pauli3 ν) A]
      have h1 : (A * (pauli3 μ ⊗ₖ pauli3 ν)).trace =
          4 * ((equatorialCoeff A μ ν : ℝ) : ℂ) := by
        have hc := equatorialCoeff_complex' A hA μ ν
        linear_combination -4 * hc
      have h2 : ((pauli3 μ ⊗ₖ pauli3 ν) * equatorialProj A).trace =
          4 * ((equatorialCoeff A μ ν : ℝ) : ℂ) := by
        simp only [equatorialProj, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul, trace_pauli3_kronecker_mul]
        rw [Finset.sum_eq_single μ]
        · rw [Finset.sum_eq_single ν]
          · simp; ring
          · intro ν' _ hne; simp [Ne.symm hne]
          · simp
        · intro μ' _ hne
          refine Finset.sum_eq_zero fun ν' _ => ?_
          simp [Ne.symm hne]
        · simp
      rw [h1, h2, sub_self]
    rw [hBasis, mul_zero]

/-- Exact Kronecker factorization of the equatorial projection on Hermitian tensor products:
`P_E(A ⊗ B) = P_E^(1)(A) ⊗ P_E^(1)(B)`. -/
theorem equatorialProj_kronecker (A B : QMat) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    equatorialProj (A ⊗ₖ B) = equatorialProj1 A ⊗ₖ equatorialProj1 B := by
  have hCoeff (μ ν : Fin 3) :
      equatorialCoeff (A ⊗ₖ B) μ ν = eqCoord1 A μ * eqCoord1 B ν := by
    simp only [equatorialCoeff, eqCoord1, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
    have hImA := trace_hermitian_mul_hermitian_im_zero A (pauli3 μ) hA (pauli3_isHermitian' μ)
    have hImB := trace_hermitian_mul_hermitian_im_zero B (pauli3 ν) hB (pauli3_isHermitian' ν)
    simp only [Complex.mul_re, hImA, hImB, mul_zero, sub_zero]
    ring
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [equatorialProj, equatorialProj1, hCoeff, Complex.ofReal_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => by ring

/-- Every element of `orbitEffectSpan ctx` is Hermitian. -/
theorem orbitEffectSpan_isHermitian {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (M : PMat) (hM : M ∈ orbitEffectSpan ctx) :
    M.IsHermitian := by
  refine Submodule.span_induction (p := fun M _ => M.IsHermitian) ?_ ?_ ?_ ?_ hM
  · rintro A ⟨W, _, O, _, X, _, rfl | rfl⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, add_comm, Complex.star_def, Complex.conj_ofReal]
    · rw [Matrix.IsHermitian]
      ext p q
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        star_mul', Complex.star_def, map_neg, Complex.conj_I, Complex.conj_ofReal, map_sub,
        Complex.conj_conj]
      ring
  · exact Matrix.isHermitian_zero
  · intro x y _ _ hx hy
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hx.eq, hy.eq]
  · intro r x _ hx
    rw [Matrix.IsHermitian]
    change ((r : ℂ) • x)ᴴ = (r : ℂ) • x
    rw [Matrix.conjTranspose_smul, hx.eq, Complex.star_def, Complex.conj_ofReal]

lemma isEquatorialPerp_zero : IsEquatorialPerp (0 : PMat) :=
  ⟨Matrix.isHermitian_zero, fun _ _ => by simp⟩

lemma isEquatorialPerp_add {N₁ N₂ : PMat} (h₁ : IsEquatorialPerp N₁) (h₂ : IsEquatorialPerp N₂) :
    IsEquatorialPerp (N₁ + N₂) := by
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_add, h₁.1.eq, h₂.1.eq], fun R hR => ?_⟩
  rw [Matrix.mul_add, Matrix.trace_add, h₁.2 R hR, h₂.2 R hR, add_zero]

lemma isEquatorialPerp_neg {N : PMat} (hN : IsEquatorialPerp N) : IsEquatorialPerp (-N) := by
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hN.1.eq], fun R hR => ?_⟩
  rw [Matrix.mul_neg, Matrix.trace_neg, hN.2 R hR, neg_zero]

lemma isEquatorialPerp_sub {N₁ N₂ : PMat} (h₁ : IsEquatorialPerp N₁) (h₂ : IsEquatorialPerp N₂) :
    IsEquatorialPerp (N₁ - N₂) := by
  rw [sub_eq_add_neg]; exact isEquatorialPerp_add h₁ (isEquatorialPerp_neg h₂)

lemma isEquatorialPerp_real_smul (r : ℝ) {N : PMat} (hN : IsEquatorialPerp N) :
    IsEquatorialPerp ((r : ℂ) • N) := by
  refine ⟨by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hN.1.eq, Complex.star_def,
      Complex.conj_ofReal], fun R hR => ?_⟩
  rw [Matrix.mul_smul, Matrix.trace_smul, hN.2 R hR, smul_zero]

lemma inOrbitPlusPerp_of_mem_orbitEffectSpan {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) {M : PMat} (hM : M ∈ orbitEffectSpan ctx) :
    InOrbitPlusPerp ctx M :=
  ⟨M, 0, hM, isEquatorialPerp_zero, (add_zero M).symm⟩

lemma inOrbitPlusPerp_isHermitian {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) {P : PMat} (hP : InOrbitPlusPerp ctx P) :
    P.IsHermitian := by
  rcases hP with ⟨M, N, hM, hN, rfl⟩
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add,
    (orbitEffectSpan_isHermitian ctx M hM).eq, hN.1.eq]

/-- `S_H + E⊥` is closed under equatorial projection `P_E`. -/
theorem inOrbitPlusPerp_equatorialProj {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) {P : PMat} (hP : InOrbitPlusPerp ctx P) :
    InOrbitPlusPerp ctx (equatorialProj P) := by
  have hHerm := inOrbitPlusPerp_isHermitian ctx hP
  rcases hP with ⟨M, N, hM, hN, hEq⟩
  refine ⟨M, N - (P - equatorialProj P), hM,
    isEquatorialPerp_sub hN (sub_equatorialProj_isEquatorialPerp P hHerm), ?_⟩
  rw [hEq]; abel

lemma inOrbitPlusPerp_add {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) {P₁ P₂ : PMat}
    (h₁ : InOrbitPlusPerp ctx P₁) (h₂ : InOrbitPlusPerp ctx P₂) :
    InOrbitPlusPerp ctx (P₁ + P₂) := by
  rcases h₁ with ⟨M₁, N₁, hM₁, hN₁, rfl⟩
  rcases h₂ with ⟨M₂, N₂, hM₂, hN₂, rfl⟩
  exact ⟨M₁ + M₂, N₁ + N₂, Submodule.add_mem _ hM₁ hM₂, isEquatorialPerp_add hN₁ hN₂, by abel⟩

lemma inOrbitPlusPerp_real_smul {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (r : ℝ) {P : PMat} (hP : InOrbitPlusPerp ctx P) :
    InOrbitPlusPerp ctx ((r : ℂ) • P) := by
  rcases hP with ⟨M, N, hM, hN, rfl⟩
  exact ⟨r • M, (r : ℂ) • N, Submodule.smul_mem _ r hM, isEquatorialPerp_real_smul r hN, by
    change (r : ℂ) • (M + N) = (r : ℂ) • M + (r : ℂ) • N
    rw [smul_add]⟩

lemma trace_eq_zero_of_equatorialDual_inOrbitPlusPerp {B : Type} [Fintype B] [DecidableEq B]
    [Nonempty B] (ctx : QuantumContext B) {R P : PMat}
    (hR : R ∈ equatorialDual ctx) (hP : InOrbitPlusPerp ctx P) :
    (R * P).trace = 0 := by
  rcases hP with ⟨M, N, hM, hN, rfl⟩
  rw [Matrix.mul_add, Matrix.trace_add, hR.2 M hM, hN.2 R hR.1, add_zero]

/-- **Extended Alice-Site Row Collapse Modulo `E⊥`:**
If a nonzero real vector `v : Fin 3 → ℝ` satisfies `(v · σ_A) ⊗ σ_ν ∈ S_H + E⊥` for all
`ν ∈ {I, X, Y}` (equivalently `(v · σ_A) ⊗ σ_ν ∈ P_E(S_H)`), then `det C(R) = 0` for every
`R ∈ equatorialDual ctx`. -/
theorem det_equatorialCoeff_eq_zero_of_row_ann_mod_perp {B : Type} [Fintype B] [DecidableEq B]
    [Nonempty B] (ctx : QuantumContext B)
    (v : Fin 3 → ℝ) (hv : v ≠ 0)
    (hRow : ∀ ν : Fin 3,
      InOrbitPlusPerp ctx ((∑ μ : Fin 3, (v μ : ℂ) • pauli3 μ) ⊗ₖ pauli3 ν)) :
    ∀ R ∈ equatorialDual ctx, Matrix.det (equatorialCoeff R) = 0 := by
  intro R hR
  rw [← Matrix.det_transpose]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv, ?_⟩
  funext ν
  have hTr : (R * ((∑ μ : Fin 3, (v μ : ℂ) • pauli3 μ) ⊗ₖ pauli3 ν)).trace = 0 :=
    trace_eq_zero_of_equatorialDual_inOrbitPlusPerp ctx hR (hRow ν)
  have hTrBasis (μ : Fin 3) :
      (R * (pauli3 μ ⊗ₖ pauli3 ν)).trace = 4 * ((equatorialCoeff R μ ν : ℝ) : ℂ) := by
    have hc := equatorialCoeff_complex' R hR.1.1 μ ν
    linear_combination -4 * hc
  have hExpand :
      (R * ((∑ μ : Fin 3, (v μ : ℂ) • pauli3 μ) ⊗ₖ pauli3 ν)).trace =
        4 * ((∑ μ : Fin 3, equatorialCoeff R μ ν * v μ : ℝ) : ℂ) := by
    have hK : (∑ μ : Fin 3, (v μ : ℂ) • pauli3 μ) ⊗ₖ pauli3 ν =
        ∑ μ : Fin 3, (v μ : ℂ) • (pauli3 μ ⊗ₖ pauli3 ν) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hK, Matrix.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hTrBasis, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [hExpand] at hTr
  have hRe := congrArg Complex.re hTr
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hRe
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
    (mul_eq_zero.mp hRe).resolve_left (by norm_num)

/-- **Extended Bob-Site Column Collapse Modulo `E⊥`:**
If a nonzero real vector `v : Fin 3 → ℝ` satisfies `σ_μ ⊗ (v · σ_B) ∈ S_H + E⊥` for all
`μ ∈ {I, X, Y}` (equivalently `σ_μ ⊗ (v · σ_B) ∈ P_E(S_H)`), then `det C(R) = 0` for every
`R ∈ equatorialDual ctx`. -/
theorem det_equatorialCoeff_eq_zero_of_col_ann_mod_perp {B : Type} [Fintype B] [DecidableEq B]
    [Nonempty B] (ctx : QuantumContext B)
    (v : Fin 3 → ℝ) (hv : v ≠ 0)
    (hCol : ∀ μ : Fin 3,
      InOrbitPlusPerp ctx (pauli3 μ ⊗ₖ (∑ ν : Fin 3, (v ν : ℂ) • pauli3 ν))) :
    ∀ R ∈ equatorialDual ctx, Matrix.det (equatorialCoeff R) = 0 := by
  intro R hR
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv, ?_⟩
  funext μ
  have hTr : (R * (pauli3 μ ⊗ₖ (∑ ν : Fin 3, (v ν : ℂ) • pauli3 ν))).trace = 0 :=
    trace_eq_zero_of_equatorialDual_inOrbitPlusPerp ctx hR (hCol μ)
  have hTrBasis (ν : Fin 3) :
      (R * (pauli3 μ ⊗ₖ pauli3 ν)).trace = 4 * ((equatorialCoeff R μ ν : ℝ) : ℂ) := by
    have hc := equatorialCoeff_complex' R hR.1.1 μ ν
    linear_combination -4 * hc
  have hExpand :
      (R * (pauli3 μ ⊗ₖ (∑ ν : Fin 3, (v ν : ℂ) • pauli3 ν))).trace =
        4 * ((∑ ν : Fin 3, equatorialCoeff R μ ν * v ν : ℝ) : ℂ) := by
    have hK : pauli3 μ ⊗ₖ (∑ ν : Fin 3, (v ν : ℂ) • pauli3 ν) =
        ∑ ν : Fin 3, (v ν : ℂ) • (pauli3 μ ⊗ₖ pauli3 ν) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hK, Matrix.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hTrBasis, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  rw [hExpand] at hTr
  have hRe := congrArg Complex.re hTr
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hRe
  simpa [Matrix.mulVec, dotProduct] using (mul_eq_zero.mp hRe).resolve_left (by norm_num)

/-! ## Section 3: Exact `Dg - g` Pullback Elimination Identities -/

/-- Hermitian real part `(M + Mᴴ) / 2`. -/
def reHerm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : CMatrix ι ι) : CMatrix ι ι :=
  ((1 / 2 : ℝ) : ℂ) • (M + Mᴴ)

/-- Hermitian imaginary part `(-i (M - Mᴴ)) / 2`. -/
def imHerm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : CMatrix ι ι) : CMatrix ι ι :=
  ((1 / 2 : ℝ) : ℂ) • ((-Complex.I) • (M - Mᴴ))

lemma reHerm_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (M : CMatrix ι ι) :
    (reHerm M).IsHermitian := by
  rw [Matrix.IsHermitian, reHerm, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm, Complex.star_def, Complex.conj_ofReal]

lemma imHerm_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (M : CMatrix ι ι) :
    (imHerm M).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext p q
  simp only [imHerm, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    star_mul', Complex.star_def, map_neg, Complex.conj_I, Complex.conj_ofReal, map_sub,
    Complex.conj_conj]
  ring

lemma reHerm_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α) (f : α → CMatrix ι ι) :
    reHerm (∑ i ∈ s, f i) = ∑ i ∈ s, reHerm (f i) := by
  simp only [reHerm, Matrix.conjTranspose_sum, ← Finset.sum_add_distrib, Finset.smul_sum]

lemma imHerm_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α) (f : α → CMatrix ι ι) :
    imHerm (∑ i ∈ s, f i) = ∑ i ∈ s, imHerm (f i) := by
  simp only [imHerm, Matrix.conjTranspose_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]

lemma reHerm_kronecker_right_herm {M H : QMat} (hH : H.IsHermitian) :
    reHerm (M ⊗ₖ H) = reHerm M ⊗ₖ H := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have hEq : (M ⊗ₖ H)ᴴ = Mᴴ ⊗ₖ H := by rw [Matrix.conjTranspose_kronecker, hH.eq]
  simp only [reHerm, hEq, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    smul_eq_mul]
  ring

lemma imHerm_kronecker_right_herm {M H : QMat} (hH : H.IsHermitian) :
    imHerm (M ⊗ₖ H) = imHerm M ⊗ₖ H := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have hEq : (M ⊗ₖ H)ᴴ = Mᴴ ⊗ₖ H := by rw [Matrix.conjTranspose_kronecker, hH.eq]
  simp only [imHerm, hEq, Matrix.smul_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    smul_eq_mul]
  ring

lemma reHerm_kronecker_left_herm {H M : QMat} (hH : H.IsHermitian) :
    reHerm (H ⊗ₖ M) = H ⊗ₖ reHerm M := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have hEq : (H ⊗ₖ M)ᴴ = H ⊗ₖ Mᴴ := by rw [Matrix.conjTranspose_kronecker, hH.eq]
  simp only [reHerm, hEq, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    smul_eq_mul]
  ring

lemma imHerm_kronecker_left_herm {H M : QMat} (hH : H.IsHermitian) :
    imHerm (H ⊗ₖ M) = H ⊗ₖ imHerm M := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have hEq : (H ⊗ₖ M)ᴴ = H ⊗ₖ Mᴴ := by rw [Matrix.conjTranspose_kronecker, hH.eq]
  simp only [imHerm, hEq, Matrix.smul_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    smul_eq_mul]
  ring

/-- Single-letter Alice order-projector contraction
`M_c^X(g)_{a1, a2} = ∑_{r, s} X_{r, s} (gᴴ (I_A ⊗ Π_c) g)_{(a1, s), (a2, r)}`. -/
def aliceOrderContract {B : Type} [Fintype B] [DecidableEq B]
    (g : CMatrix (Qubit × Bus B) (Qubit × Bus B))
    (X : CMatrix (Bus B) (Bus B)) (c : Qubit) : QMat :=
  fun a1 a2 =>
    ∑ r : Bus B, ∑ s : Bus B,
      X r s * (gᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) c) * g) (a1, s) (a2, r)

/-- Single-letter Bob order-projector contraction
`N_c^X(h)_{b1, b2} = ∑_{r, s} X_{r, s} (hᴴ (I_B ⊗ Π_c) h)_{(b1, s), (b2, r)}`. -/
def bobOrderContract {B : Type} [Fintype B] [DecidableEq B]
    (h : CMatrix (Qubit × Bus B) (Qubit × Bus B))
    (X : CMatrix (Bus B) (Bus B)) (c : Qubit) : QMat :=
  fun b1 b2 =>
    ∑ r : Bus B, ∑ s : Bus B,
      X r s * (hᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) c) * h) (b1, s) (b2, r)

private lemma orderProj_sum_eq_one {B : Type} [DecidableEq B] :
    orderProj (B := B) 0 + orderProj (B := B) 1 = 1 := by
  ext ⟨c1, b1⟩ ⟨c2, b2⟩
  simp only [Matrix.add_apply, orderProj, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : (c1, b1) = (c2, b2)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    fin_cases c1 <;> simp
  · simp [h]

private lemma trace_eq_zero_of_orderProj_ann {B : Type} [Fintype B] [DecidableEq B]
    (X : CMatrix (Bus B) (Bus B)) (hOrd : ∀ c : Qubit, (orderProj c * X).trace = 0) :
    X.trace = 0 := by
  have h1 : X.trace = ((orderProj (B := B) 0 + orderProj (B := B) 1) * X).trace := by
    rw [orderProj_sum_eq_one, Matrix.one_mul]
  rw [h1, Matrix.add_mul, Matrix.trace_add, hOrd 0, hOrd 1, add_zero]

/-- **Zero-Sum Law (Alice):** `M_0^X(g) + M_1^X(g) = 0` for any unitary `g` and any `X` with
`Tr(Π_c X) = 0`. -/
theorem aliceOrderContract_sum_eq_zero {B : Type} [Fintype B] [DecidableEq B]
    (g : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (hg : gᴴ * g = 1)
    (X : CMatrix (Bus B) (Bus B)) (hOrd : ∀ c : Qubit, (orderProj c * X).trace = 0) :
    aliceOrderContract g X 0 + aliceOrderContract g X 1 = 0 := by
  have hSum :
      gᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) 0) * g +
      gᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) 1) * g = 1 := by
    calc
      gᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) 0) * g +
      gᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) 1) * g
          = gᴴ * (((1 : QMat) ⊗ₖ orderProj (B := B) 0) +
              ((1 : QMat) ⊗ₖ orderProj (B := B) 1)) * g := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = gᴴ * ((1 : QMat) ⊗ₖ (orderProj (B := B) 0 + orderProj (B := B) 1)) * g := by
            rw [Matrix.kronecker_add]
      _ = gᴴ * 1 * g := by rw [orderProj_sum_eq_one, Matrix.one_kronecker_one]
      _ = 1 := by rw [Matrix.mul_one, hg]
  have hTr0 : X.trace = 0 := trace_eq_zero_of_orderProj_ann X hOrd
  ext a1 a2
  simp only [Matrix.add_apply, Matrix.zero_apply, aliceOrderContract]
  have hComb :
      (∑ r : Bus B, ∑ s : Bus B,
          X r s * (gᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) 0) * g) (a1, s) (a2, r)) +
      (∑ r : Bus B, ∑ s : Bus B,
          X r s * (gᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) 1) * g) (a1, s) (a2, r)) =
      ∑ r : Bus B, ∑ s : Bus B,
          X r s * (1 : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (a1, s) (a2, r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_add]
    congr 1
    exact congrFun (congrFun hSum (a1, s)) (a2, r)
  rw [hComb]
  have hDiag :
      (∑ r : Bus B, ∑ s : Bus B,
          X r s * (1 : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (a1, s) (a2, r)) =
      (if a1 = a2 then (1 : ℂ) else 0) * X.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · by_cases ha : a1 = a2 <;> simp [Matrix.one_apply, ha]
    · intro s _ hsr
      have hne : (a1, s) ≠ (a2, r) := fun heq => hsr (congrArg Prod.snd heq)
      simp [hne]
    · simp
  rw [hDiag, hTr0, mul_zero]

/-- **Zero-Sum Law (Bob):** `N_0^X(h) + N_1^X(h) = 0` for any unitary `h` and any `X` with
`Tr(Π_c X) = 0`. -/
theorem bobOrderContract_sum_eq_zero {B : Type} [Fintype B] [DecidableEq B]
    (h : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (hh : hᴴ * h = 1)
    (X : CMatrix (Bus B) (Bus B)) (hOrd : ∀ c : Qubit, (orderProj c * X).trace = 0) :
    bobOrderContract h X 0 + bobOrderContract h X 1 = 0 :=
  aliceOrderContract_sum_eq_zero h hh X hOrd

private lemma conj_localLiftA_tensor_bob_order {B : Type} [Fintype B] [DecidableEq B]
    (g : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (H : QMat) (c : Qubit) :
    ((localLiftA g)ᴴ * (((1 : QMat) ⊗ₖ H) ⊗ₖ orderProj (B := B) c) * localLiftA g) =
      fun ⟨⟨a1, b1⟩, s⟩ ⟨⟨a2, b2⟩, r⟩ =>
        H b1 b2 * (gᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) c) * g) (a1, s) (a2, r) := by
  ext ⟨⟨a1, b1⟩, s⟩ ⟨⟨a2, b2⟩, r⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
  have hLHS :
      ∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : Bus B,
        (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : Bus B,
          (star (if b'' = b1 then (1 : ℂ) else 0) * star (g (a'', m'') (a1, s))) *
          (((if a'' = a' then (1 : ℂ) else 0) * H b'' b') * orderProj (B := B) c m'' m')) *
        ((if b' = b2 then (1 : ℂ) else 0) * g (a', m') (a2, r)) =
      H b1 b2 *
      ∑ a' : Qubit, ∑ m' : Bus B,
        (∑ a'' : Qubit, ∑ m'' : Bus B,
          star (g (a'', m'') (a1, s)) *
            ((if a'' = a' then (1 : ℂ) else 0) * orderProj (B := B) c m'' m')) *
        g (a', m') (a2, r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b2]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      have hInner :
          (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : Bus B,
            (star (if b'' = b1 then (1 : ℂ) else 0) * star (g (a'', m'') (a1, s))) *
            (((if a'' = a' then (1 : ℂ) else 0) * H b'' b2) * orderProj (B := B) c m'' m')) =
          H b1 b2 *
          (∑ a'' : Qubit, ∑ m'' : Bus B,
            star (g (a'', m'') (a1, s)) *
            ((if a'' = a' then (1 : ℂ) else 0) * orderProj (B := B) c m'' m')) := by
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

private lemma conj_localLiftB_tensor_alice_order {B : Type} [Fintype B] [DecidableEq B]
    (h : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (H : QMat) (c : Qubit) :
    ((localLiftB h)ᴴ * ((H ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) c) * localLiftB h) =
      fun ⟨⟨a1, b1⟩, s⟩ ⟨⟨a2, b2⟩, r⟩ =>
        H a1 a2 * (hᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) c) * h) (b1, s) (b2, r) := by
  ext ⟨⟨a1, b1⟩, s⟩ ⟨⟨a2, b2⟩, r⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    localLiftB_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
  have hLHS :
      ∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : Bus B,
        (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : Bus B,
          (star (if a'' = a1 then (1 : ℂ) else 0) * star (h (b'', m'') (b1, s))) *
          ((H a'' a' * (if b'' = b' then (1 : ℂ) else 0)) * orderProj (B := B) c m'' m')) *
        ((if a' = a2 then (1 : ℂ) else 0) * h (b', m') (b2, r)) =
      H a1 a2 *
      ∑ b' : Qubit, ∑ m' : Bus B,
        (∑ b'' : Qubit, ∑ m'' : Bus B,
          star (h (b'', m'') (b1, s)) *
            ((if b'' = b' then (1 : ℂ) else 0) * orderProj (B := B) c m'' m')) *
        h (b', m') (b2, r) := by
    rw [Finset.sum_eq_single a2]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      have hInner :
          (∑ a'' : Qubit, ∑ b'' : Qubit, ∑ m'' : Bus B,
            (star (if a'' = a1 then (1 : ℂ) else 0) * star (h (b'', m'') (b1, s))) *
            ((H a'' a2 * (if b'' = b' then (1 : ℂ) else 0)) * orderProj (B := B) c m'' m')) =
          H a1 a2 *
          (∑ b'' : Qubit, ∑ m'' : Bus B,
            star (h (b'', m'') (b1, s)) *
            ((if b'' = b' then (1 : ℂ) else 0) * orderProj (B := B) c m'' m')) := by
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

/-- Population-sum identity (Alice): contracting `I_4 ⊗ Π_c` through `localLiftA g` gives
`M_c^X(g) ⊗ I_B`. -/
theorem matterContract_localLiftA_orderProj {B : Type} [Fintype B] [DecidableEq B]
    (g : CMatrix (Qubit × Bus B) (Qubit × Bus B))
    (X : CMatrix (Bus B) (Bus B)) (c : Qubit) :
    matterContract (localLiftA g) ((1 : PMat) ⊗ₖ orderProj c) X =
      aliceOrderContract g X c ⊗ₖ (1 : QMat) := by
  have h1 : (1 : PMat) = (1 : QMat) ⊗ₖ (1 : QMat) := Matrix.one_kronecker_one.symm
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [matterContract, h1, conj_localLiftA_tensor_bob_order, Matrix.kroneckerMap_apply,
    aliceOrderContract, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

/-- Population-sum identity (Bob): contracting `I_4 ⊗ Π_c` through `localLiftB h` gives
`I_A ⊗ N_c^X(h)`. -/
theorem matterContract_localLiftB_orderProj {B : Type} [Fintype B] [DecidableEq B]
    (h : CMatrix (Qubit × Bus B) (Qubit × Bus B))
    (X : CMatrix (Bus B) (Bus B)) (c : Qubit) :
    matterContract (localLiftB h) ((1 : PMat) ⊗ₖ orderProj c) X =
      (1 : QMat) ⊗ₖ bobOrderContract h X c := by
  have h1 : (1 : PMat) = (1 : QMat) ⊗ₖ (1 : QMat) := Matrix.one_kronecker_one.symm
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [matterContract, h1, conj_localLiftB_tensor_alice_order, Matrix.kroneckerMap_apply,
    bobOrderContract, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

private lemma orderProj_eq_sum_single {B : Type} [Fintype B] [DecidableEq B] (c : Qubit) :
    orderProj (B := B) c =
      ∑ k ∈ Finset.univ.filter (fun k : Bus B => k.1 = c), Matrix.single k k (1 : ℂ) := by
  ext i j
  simp only [orderProj, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.single_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hc : i.1 = c
    · rw [Finset.sum_eq_single i]
      · simp [hc]
      · intro k _ hki; simp [hki]
      · intro hi; exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)).elim
    · simp only [hc, ↓reduceIte]
      refine (Finset.sum_eq_zero fun k hk => ?_).symm
      have hne : k ≠ i := fun hki => hc (hki ▸ (Finset.mem_filter.mp hk).2)
      simp [hne]
  · simp only [hij, ↓reduceIte]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]

private lemma kronecker_sum_right {m n p q ι : Type*} (s : Finset ι)
    (A : Matrix m n ℂ) (f : ι → Matrix p q ℂ) :
    A ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, (A ⊗ₖ f i) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private lemma matterContract_sum_obs {B : Type} [Fintype B] [DecidableEq B] {ι : Type*}
    (s : Finset ι) (W : Gate B) (f : ι → Gate B) (X : CMatrix (Bus B) (Bus B)) :
    matterContract W (∑ i ∈ s, f i) X = ∑ i ∈ s, matterContract W (f i) X := by
  ext p q
  simp only [matterContract, Matrix.sum_apply]
  have hStep :
      ∀ r s' : Bus B,
        X r s' * (Wᴴ * (∑ i ∈ s, f i) * W) (p, s') (q, r) =
          ∑ i ∈ s, X r s' * (Wᴴ * f i * W) (p, s') (q, r) := by
    intro r s'
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Finset.mul_sum]
  simp_rw [hStep]
  calc
    ∑ r : Bus B, ∑ s' : Bus B, ∑ i ∈ s, X r s' * (Wᴴ * f i * W) (p, s') (q, r)
        = ∑ r : Bus B, ∑ i ∈ s, ∑ s' : Bus B, X r s' * (Wᴴ * f i * W) (p, s') (q, r) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ i ∈ s, ∑ r : Bus B, ∑ s' : Bus B, X r s' * (Wᴴ * f i * W) (p, s') (q, r) :=
          Finset.sum_comm

/-- Real and imaginary Hermitian parts of `M_c^X(g) ⊗ I_B` lie in `orbitEffectSpan ctx`. -/
theorem reHerm_imHerm_aliceOrderContract_tensor_one_mem {B : Type} [Fintype B] [DecidableEq B]
    [Nonempty B] (ctx : QuantumContext B)
    (g : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (hg : localLiftA g ∈ ctx.G)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (c : Qubit) :
    reHerm (aliceOrderContract g X c) ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx ∧
    imHerm (aliceOrderContract g X c) ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx := by
  have h1Herm : (1 : QMat).IsHermitian := Matrix.isHermitian_one
  have hDecomp :
      matterContract (localLiftA g) ((1 : PMat) ⊗ₖ orderProj c) X =
        ∑ k ∈ Finset.univ.filter (fun k : Bus B => k.1 = c),
          matterContract (localLiftA g) ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) X := by
    rw [orderProj_eq_sum_single c, kronecker_sum_right, matterContract_sum_obs]
  rw [← reHerm_kronecker_right_herm h1Herm, ← imHerm_kronecker_right_herm h1Herm,
    ← matterContract_localLiftA_orderProj g X c, hDecomp, reHerm_sum, imHerm_sum]
  constructor
  · refine Submodule.sum_mem _ fun k _ => Submodule.subset_span ?_
    exact ⟨localLiftA g, hg, (1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ),
      Or.inl ⟨k, rfl⟩, X, hX, Or.inl rfl⟩
  · refine Submodule.sum_mem _ fun k _ => Submodule.subset_span ?_
    exact ⟨localLiftA g, hg, (1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ),
      Or.inl ⟨k, rfl⟩, X, hX, Or.inr rfl⟩

/-- Real and imaginary Hermitian parts of `I_A ⊗ N_c^X(h)` lie in `orbitEffectSpan ctx`. -/
theorem reHerm_imHerm_bobOrderContract_tensor_one_mem {B : Type} [Fintype B] [DecidableEq B]
    [Nonempty B] (ctx : QuantumContext B)
    (h : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (hh : localLiftB h ∈ ctx.G)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (c : Qubit) :
    (1 : QMat) ⊗ₖ reHerm (bobOrderContract h X c) ∈ orbitEffectSpan ctx ∧
    (1 : QMat) ⊗ₖ imHerm (bobOrderContract h X c) ∈ orbitEffectSpan ctx := by
  have h1Herm : (1 : QMat).IsHermitian := Matrix.isHermitian_one
  have hDecomp :
      matterContract (localLiftB h) ((1 : PMat) ⊗ₖ orderProj c) X =
        ∑ k ∈ Finset.univ.filter (fun k : Bus B => k.1 = c),
          matterContract (localLiftB h) ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) X := by
    rw [orderProj_eq_sum_single c, kronecker_sum_right, matterContract_sum_obs]
  rw [← reHerm_kronecker_left_herm h1Herm, ← imHerm_kronecker_left_herm h1Herm,
    ← matterContract_localLiftB_orderProj h X c, hDecomp, reHerm_sum, imHerm_sum]
  constructor
  · refine Submodule.sum_mem _ fun k _ => Submodule.subset_span ?_
    exact ⟨localLiftB h, hh, (1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ),
      Or.inl ⟨k, rfl⟩, X, hX, Or.inl rfl⟩
  · refine Submodule.sum_mem _ fun k _ => Submodule.subset_span ?_
    exact ⟨localLiftB h, hh, (1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ),
      Or.inl ⟨k, rfl⟩, X, hX, Or.inr rfl⟩

/-- Unitary conjugation difference `Uᴴ B₀ U - B₀`. -/
def conjDiff (U B₀ : QMat) : QMat :=
  Uᴴ * B₀ * U - B₀

lemma conjDiff_isHermitian (U B₀ : QMat) (hB₀ : B₀.IsHermitian) :
    (conjDiff U B₀).IsHermitian := by
  rw [Matrix.IsHermitian, conjDiff, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB₀.eq, Matrix.mul_assoc]

lemma conjDiff_add (U B₁ B₂ : QMat) :
    conjDiff U (B₁ + B₂) = conjDiff U B₁ + conjDiff U B₂ := by
  simp only [conjDiff, Matrix.mul_add, Matrix.add_mul]
  abel

lemma conjDiff_smul (U : QMat) (c : ℂ) (B₀ : QMat) :
    conjDiff U (c • B₀) = c • conjDiff U B₀ := by
  simp only [conjDiff, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma orderProj_conjTranspose {B : Type} [DecidableEq B] (c : Qubit) :
    (orderProj (B := B) c)ᴴ = orderProj (B := B) c := by
  ext i j
  simp only [Matrix.conjTranspose_apply, orderProj, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij; by_cases hc : j.1 = c <;> simp [hc]
  · simp [hij, Ne.symm hij]

private lemma orderProj_mul_orderProj {B : Type} [Fintype B] [DecidableEq B] (c₁ c₂ : Qubit) :
    orderProj (B := B) c₁ * orderProj (B := B) c₂ = if c₁ = c₂ then orderProj (B := B) c₁ else 0 := by
  ext i j
  simp only [orderProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases h12 : c₁ = c₂
  · subst h12
    by_cases hij : i = j
    · subst hij; by_cases hc : i.1 = c₁ <;> simp [hc]
    · simp [hij]
  · simp only [h12, ↓reduceIte, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : i.1 = c₁
      · simp [h1, h12]
      · simp [h1]
    · simp [hij]

private lemma sharedTemporalOp_conj_bobSeed {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (B₀ : QMat) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let B_obs := ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ
    let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
    Dᴴ * (((1 : QMat) ⊗ₖ B_obs) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D =
      (((1 : QMat) ⊗ₖ B₀) ⊗ₖ orderProj (B := B) 0) +
      (((1 : QMat) ⊗ₖ (U_Bᴴ * B₀ * U_B)) ⊗ₖ orderProj (B := B) 1) := by
  intro D B_obs U_B
  have hDH : Dᴴ = ∑ c : Qubit, ((ctx.LA c)ᴴ ⊗ₖ (ctx.LB c)ᴴ) ⊗ₖ orderProj (B := B) c := by
    simp only [D, sharedTemporalOp, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker,
      orderProj_conjTranspose]
  have hStep :
      Dᴴ * (((1 : QMat) ⊗ₖ B_obs) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D =
        ∑ c : Qubit,
          ((1 : QMat) ⊗ₖ ((ctx.LB c)ᴴ * B_obs * ctx.LB c)) ⊗ₖ orderProj (B := B) c := by
    rw [hDH]
    simp only [D, sharedTemporalOp, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_eq_single c₁]
    · simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, orderProj_mul_orderProj, ↓reduceIte,
        (ctx.hLA_unit c₁).1]
    · intro c₂ _ hc
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, orderProj_mul_orderProj,
        hc, ↓reduceIte, Matrix.kronecker_zero]
    · simp
  rw [hStep, Fin.sum_univ_two]
  have h0 : (ctx.LB 0)ᴴ * B_obs * ctx.LB 0 = B₀ := by
    simp only [B_obs, ← Matrix.mul_assoc]
    rw [(ctx.hLB_unit 0).1, Matrix.one_mul, Matrix.mul_assoc, (ctx.hLB_unit 0).1, Matrix.mul_one]
  have h1 : (ctx.LB 1)ᴴ * B_obs * ctx.LB 1 = U_Bᴴ * B₀ * U_B := by
    simp only [B_obs, U_B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [h0, h1]

private lemma sharedTemporalOp_conj_aliceSeed {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (A₀ : QMat) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let A_obs := ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ
    let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
    Dᴴ * ((A_obs ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D =
      ((A₀ ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 0) +
      (((U_Aᴴ * A₀ * U_A) ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 1) := by
  intro D A_obs U_A
  have hDH : Dᴴ = ∑ c : Qubit, ((ctx.LA c)ᴴ ⊗ₖ (ctx.LB c)ᴴ) ⊗ₖ orderProj (B := B) c := by
    simp only [D, sharedTemporalOp, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker,
      orderProj_conjTranspose]
  have hStep :
      Dᴴ * ((A_obs ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D =
        ∑ c : Qubit,
          (((ctx.LA c)ᴴ * A_obs * ctx.LA c) ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) c := by
    rw [hDH]
    simp only [D, sharedTemporalOp, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_eq_single c₁]
    · simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, orderProj_mul_orderProj, ↓reduceIte,
        (ctx.hLB_unit c₁).1]
    · intro c₂ _ hc
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, orderProj_mul_orderProj,
        hc, ↓reduceIte, Matrix.kronecker_zero]
    · simp
  rw [hStep, Fin.sum_univ_two]
  have h0 : (ctx.LA 0)ᴴ * A_obs * ctx.LA 0 = A₀ := by
    simp only [A_obs, ← Matrix.mul_assoc]
    rw [(ctx.hLA_unit 0).1, Matrix.one_mul, Matrix.mul_assoc, (ctx.hLA_unit 0).1, Matrix.mul_one]
  have h1 : (ctx.LA 1)ᴴ * A_obs * ctx.LA 1 = U_Aᴴ * A₀ * U_A := by
    simp only [A_obs, U_A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [h0, h1]

/-- **Exact `Dg - g` Pullback Identity (Alice):**
For any Alice-local unitary `g`, any `B₀ : QMat` with `B_obs = L_B(0) B₀ L_B(0)ᴴ`, and any
`X` with `Tr(Π_c X) = 0`:
`matterContract (D * localLiftA g) ((1 ⊗ B_obs) ⊗ 1) X = M_1^X(g) ⊗ (U_Bᴴ B₀ U_B - B₀)`. -/
theorem matterContract_D_mul_localLiftA_bobSeed {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (g : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (hg : gᴴ * g = 1)
    (B₀ : QMat) (X : CMatrix (Bus B) (Bus B))
    (hOrd : ∀ c : Qubit, (orderProj c * X).trace = 0) :
    matterContract (sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g)
        (((1 : QMat) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X =
      aliceOrderContract g X 1 ⊗ₖ conjDiff ((ctx.LB 0)ᴴ * ctx.LB 1) B₀ := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let B_obs := ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ
  let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
  have hConj :
      (D * localLiftA g)ᴴ *
        (((1 : QMat) ⊗ₖ B_obs) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        (D * localLiftA g) =
      ((localLiftA g)ᴴ * (((1 : QMat) ⊗ₖ B₀) ⊗ₖ orderProj (B := B) 0) * localLiftA g) +
      ((localLiftA g)ᴴ * (((1 : QMat) ⊗ₖ (U_Bᴴ * B₀ * U_B)) ⊗ₖ orderProj (B := B) 1) *
        localLiftA g) := by
    have hAssoc :
        (D * localLiftA g)ᴴ *
          (((1 : QMat) ⊗ₖ B_obs) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (D * localLiftA g) =
        (localLiftA g)ᴴ *
          (Dᴴ * (((1 : QMat) ⊗ₖ B_obs) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D) *
          localLiftA g := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, sharedTemporalOp_conj_bobSeed ctx B₀, Matrix.mul_add, Matrix.add_mul]
  have hSumZero := aliceOrderContract_sum_eq_zero g hg X hOrd
  have hM0 : aliceOrderContract g X 0 = -aliceOrderContract g X 1 :=
    eq_neg_of_add_eq_zero_left hSumZero
  change matterContract (D * localLiftA g)
      (((1 : QMat) ⊗ₖ B_obs) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X =
    aliceOrderContract g X 1 ⊗ₖ conjDiff U_B B₀
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [matterContract, hConj, Matrix.add_apply, conj_localLiftA_tensor_bob_order,
    Matrix.kroneckerMap_apply, conjDiff, Matrix.sub_apply]
  have hExpand :
      ∑ r : Bus B, ∑ s : Bus B,
        X r s *
          (B₀ b1 b2 * (gᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) 0) * g) (a1, s) (a2, r) +
           (U_Bᴴ * B₀ * U_B) b1 b2 *
             (gᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) 1) * g) (a1, s) (a2, r)) =
      aliceOrderContract g X 0 a1 a2 * B₀ b1 b2 +
      aliceOrderContract g X 1 a1 a2 * (U_Bᴴ * B₀ * U_B) b1 b2 := by
    simp only [mul_add, Finset.sum_add_distrib, aliceOrderContract, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hExpand, hM0, Matrix.neg_apply]
  ring

/-- **Exact `Dg - g` Pullback Identity (Bob Mirror):**
For any Bob-local unitary `h`, any `A₀ : QMat` with `A_obs = L_A(0) A₀ L_A(0)ᴴ`, and any
`X` with `Tr(Π_c X) = 0`:
`matterContract (D * localLiftB h) ((A_obs ⊗ 1) ⊗ 1) X = (U_Aᴴ A₀ U_A - A₀) ⊗ N_1^X(h)`. -/
theorem matterContract_D_mul_localLiftB_aliceSeed {B : Type} [Fintype B] [DecidableEq B]
    [Nonempty B] (ctx : QuantumContext B)
    (h : CMatrix (Qubit × Bus B) (Qubit × Bus B)) (hh : hᴴ * h = 1)
    (A₀ : QMat) (X : CMatrix (Bus B) (Bus B))
    (hOrd : ∀ c : Qubit, (orderProj c * X).trace = 0) :
    matterContract (sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftB h)
        (((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X =
      conjDiff ((ctx.LA 0)ᴴ * ctx.LA 1) A₀ ⊗ₖ bobOrderContract h X 1 := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let A_obs := ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ
  let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
  have hConj :
      (D * localLiftB h)ᴴ *
        ((A_obs ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        (D * localLiftB h) =
      ((localLiftB h)ᴴ * ((A₀ ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 0) * localLiftB h) +
      ((localLiftB h)ᴴ * (((U_Aᴴ * A₀ * U_A) ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 1) *
        localLiftB h) := by
    have hAssoc :
        (D * localLiftB h)ᴴ *
          ((A_obs ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (D * localLiftB h) =
        (localLiftB h)ᴴ *
          (Dᴴ * ((A_obs ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * D) *
          localLiftB h := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, sharedTemporalOp_conj_aliceSeed ctx A₀, Matrix.mul_add, Matrix.add_mul]
  have hSumZero := bobOrderContract_sum_eq_zero h hh X hOrd
  have hN0 : bobOrderContract h X 0 = -bobOrderContract h X 1 :=
    eq_neg_of_add_eq_zero_left hSumZero
  change matterContract (D * localLiftB h)
      ((A_obs ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) X =
    conjDiff U_A A₀ ⊗ₖ bobOrderContract h X 1
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [matterContract, hConj, Matrix.add_apply, conj_localLiftB_tensor_alice_order,
    Matrix.kroneckerMap_apply, conjDiff, Matrix.sub_apply]
  have hExpand :
      ∑ r : Bus B, ∑ s : Bus B,
        X r s *
          (A₀ a1 a2 * (hᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) 0) * h) (b1, s) (b2, r) +
           (U_Aᴴ * A₀ * U_A) a1 a2 *
             (hᴴ * ((1 : QMat) ⊗ₖ orderProj (B := B) 1) * h) (b1, s) (b2, r)) =
      A₀ a1 a2 * bobOrderContract h X 0 b1 b2 +
      (U_Aᴴ * A₀ * U_A) a1 a2 * bobOrderContract h X 1 b1 b2 := by
    simp only [mul_add, Finset.sum_add_distrib, bobOrderContract, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hExpand, hN0, Matrix.neg_apply]
  ring

/-- **Orbit-Span Containment (Alice `Dg - g`):**
For any Alice-local unitary `g` with `localLiftA g ∈ ctx.G`, any Hermitian `B₀ : QMat`, and any
`X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`, BOTH
`reHerm (M_1^X(g)) ⊗ (U_Bᴴ B₀ U_B - B₀)` and `imHerm (M_1^X(g)) ⊗ (U_Bᴴ B₀ U_B - B₀)` lie in
`orbitEffectSpan ctx`. -/
theorem alice_dg_pullback_mem_orbitEffectSpan {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (g : CMatrix (Qubit × Bus B) (Qubit × Bus B))
    (hgMem : localLiftA g ∈ ctx.G) (hgUnit : gᴴ * g = 1)
    (B₀ : QMat) (hB₀ : B₀.IsHermitian)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    reHerm (aliceOrderContract g X 1) ⊗ₖ conjDiff ((ctx.LB 0)ᴴ * ctx.LB 1) B₀ ∈
        orbitEffectSpan ctx ∧
    imHerm (aliceOrderContract g X 1) ⊗ₖ conjDiff ((ctx.LB 0)ᴴ * ctx.LB 1) B₀ ∈
        orbitEffectSpan ctx := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let O : Gate B :=
    ((1 : QMat) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  have hW : D * localLiftA g ∈ ctx.G := ctx.hG_mul D ctx.hD_mem (localLiftA g) hgMem
  have hO : IsNativeSeed O := Or.inr ⟨(1 : QMat) ⊗ₖ (ctx.LB 0 * B₀ * (ctx.LB 0)ᴴ), rfl⟩
  have hCD : (conjDiff ((ctx.LB 0)ᴴ * ctx.LB 1) B₀).IsHermitian :=
    conjDiff_isHermitian _ B₀ hB₀
  have hEq := matterContract_D_mul_localLiftA_bobSeed ctx g hgUnit B₀ X hX.2
  rw [← reHerm_kronecker_right_herm hCD, ← imHerm_kronecker_right_herm hCD, ← hEq]
  exact ⟨Submodule.subset_span ⟨D * localLiftA g, hW, O, hO, X, hX, Or.inl rfl⟩,
         Submodule.subset_span ⟨D * localLiftA g, hW, O, hO, X, hX, Or.inr rfl⟩⟩

/-- **Orbit-Span Containment (Bob `Dg - g`):**
For any Bob-local unitary `h` with `localLiftB h ∈ ctx.G`, any Hermitian `A₀ : QMat`, and any
`X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`, BOTH
`(U_Aᴴ A₀ U_A - A₀) ⊗ reHerm (N_1^X(h))` and `(U_Aᴴ A₀ U_A - A₀) ⊗ imHerm (N_1^X(h))` lie in
`orbitEffectSpan ctx`. -/
theorem bob_dg_pullback_mem_orbitEffectSpan {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (h : CMatrix (Qubit × Bus B) (Qubit × Bus B))
    (hhMem : localLiftB h ∈ ctx.G) (hhUnit : hᴴ * h = 1)
    (A₀ : QMat) (hA₀ : A₀.IsHermitian)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    conjDiff ((ctx.LA 0)ᴴ * ctx.LA 1) A₀ ⊗ₖ reHerm (bobOrderContract h X 1) ∈
        orbitEffectSpan ctx ∧
    conjDiff ((ctx.LA 0)ᴴ * ctx.LA 1) A₀ ⊗ₖ imHerm (bobOrderContract h X 1) ∈
        orbitEffectSpan ctx := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let O : Gate B :=
    ((ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  have hW : D * localLiftB h ∈ ctx.G := ctx.hG_mul D ctx.hD_mem (localLiftB h) hhMem
  have hO : IsNativeSeed O := Or.inr ⟨(ctx.LA 0 * A₀ * (ctx.LA 0)ᴴ) ⊗ₖ (1 : QMat), rfl⟩
  have hCD : (conjDiff ((ctx.LA 0)ᴴ * ctx.LA 1) A₀).IsHermitian :=
    conjDiff_isHermitian _ A₀ hA₀
  have hEq := matterContract_D_mul_localLiftB_aliceSeed ctx h hhUnit A₀ X hX.2
  rw [← reHerm_kronecker_left_herm hCD, ← imHerm_kronecker_left_herm hCD, ← hEq]
  exact ⟨Submodule.subset_span ⟨D * localLiftB h, hW, O, hO, X, hX, Or.inl rfl⟩,
         Submodule.subset_span ⟨D * localLiftB h, hW, O, hO, X, hX, Or.inr rfl⟩⟩

/-! ## Section 4: Non-Equatorial Clock-Axis Surjectivity, Depth-1 Kills & Block Recurrence -/

/-- The `2×2` equatorial `(X, Y)` determinant of `[conjDiff U B₁, conjDiff U B₂]`.
Nonvanishing for some Hermitian `B₁, B₂` characterizes a non-equatorial relative clock rotation
axis (`n_z(U) ≠ 0`, `U ∉ ℂ·I`). -/
def diffXYDet (U B₁ B₂ : QMat) : ℝ :=
  eqCoord1 (conjDiff U B₁) 1 * eqCoord1 (conjDiff U B₂) 2 -
  eqCoord1 (conjDiff U B₁) 2 * eqCoord1 (conjDiff U B₂) 1

lemma eqCoord1_conjDiff_zero {U B₀ : QMat} (hU : U * Uᴴ = 1) :
    eqCoord1 (conjDiff U B₀) 0 = 0 := by
  have hP0 : pauli3 0 = (1 : QMat) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli3]
  have hTr : (conjDiff U B₀ * pauli3 0).trace = 0 := by
    rw [hP0, Matrix.mul_one, conjDiff, Matrix.trace_sub, Matrix.trace_mul_comm (Uᴴ * B₀) U,
      ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
  simp [eqCoord1, hTr]

/-- **Cramer's-Rule Surjectivity onto `{X, Y}`:**
Whenever `U * Uᴴ = 1`, `B₁, B₂` are Hermitian, and `diffXYDet U B₁ B₂ ≠ 0`, there exist explicit
Hermitian `B_X, B_Y : QMat` whose `conjDiff U` equatorial projections equal `pauli3 1 = X` and
`pauli3 2 = Y` respectively. -/
theorem span_pauliX_pauliY_of_diffXYDet_ne_zero (U B₁ B₂ : QMat)
    (hU : U * Uᴴ = 1) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    (hDet : diffXYDet U B₁ B₂ ≠ 0) :
    ∃ B_X B_Y : QMat,
      B_X.IsHermitian ∧ B_Y.IsHermitian ∧
      equatorialProj1 (conjDiff U B_X) = pauli3 1 ∧
      equatorialProj1 (conjDiff U B_Y) = pauli3 2 := by
  let d : ℝ := diffXYDet U B₁ B₂
  let x1 : ℝ := eqCoord1 (conjDiff U B₁) 1
  let y1 : ℝ := eqCoord1 (conjDiff U B₁) 2
  let x2 : ℝ := eqCoord1 (conjDiff U B₂) 1
  let y2 : ℝ := eqCoord1 (conjDiff U B₂) 2
  have hd : x1 * y2 - y1 * x2 = d := rfl
  have hd_ne : d ≠ 0 := hDet
  let B_X : QMat := ((y2 / d : ℝ) : ℂ) • B₁ + ((-y1 / d : ℝ) : ℂ) • B₂
  let B_Y : QMat := ((-x2 / d : ℝ) : ℂ) • B₁ + ((x1 / d : ℝ) : ℂ) • B₂
  have hHermLin (r₁ r₂ : ℝ) : (((r₁ : ℂ) • B₁) + ((r₂ : ℂ) • B₂)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hB₁.eq, hB₂.eq, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal]
  have hEqLin (r₁ r₂ : ℝ) (μ : Fin 3) :
      eqCoord1 (conjDiff U (((r₁ : ℂ) • B₁) + ((r₂ : ℂ) • B₂))) μ =
        r₁ * eqCoord1 (conjDiff U B₁) μ + r₂ * eqCoord1 (conjDiff U B₂) μ := by
    rw [conjDiff_add, conjDiff_smul, conjDiff_smul, eqCoord1_add, eqCoord1_real_smul,
      eqCoord1_real_smul]
  refine ⟨B_X, B_Y, hHermLin _ _, hHermLin _ _, ?_, ?_⟩
  · simp only [equatorialProj1, Fin.sum_univ_three]
    rw [eqCoord1_conjDiff_zero hU, hEqLin _ _ 1, hEqLin _ _ 2]
    have h1 : (y2 / d) * x1 + (-y1 / d) * x2 = 1 := by
      field_simp [hd_ne]
      linarith [hd]
    have h2 : (y2 / d) * y1 + (-y1 / d) * y2 = 0 := by
      field_simp [hd_ne]; ring
    change ((0 : ℝ) : ℂ) • pauli3 0 +
        (((y2 / d) * x1 + (-y1 / d) * x2 : ℝ) : ℂ) • pauli3 1 +
        (((y2 / d) * y1 + (-y1 / d) * y2 : ℝ) : ℂ) • pauli3 2 = pauli3 1
    rw [h1, h2]
    simp
  · simp only [equatorialProj1, Fin.sum_univ_three]
    rw [eqCoord1_conjDiff_zero hU, hEqLin _ _ 1, hEqLin _ _ 2]
    have h1 : (-x2 / d) * x1 + (x1 / d) * x2 = 0 := by
      field_simp [hd_ne]; ring
    have h2 : (-x2 / d) * y1 + (x1 / d) * y2 = 1 := by
      field_simp [hd_ne]
      linarith [hd]
    change ((0 : ℝ) : ℂ) • pauli3 0 +
        (((-x2 / d) * x1 + (x1 / d) * x2 : ℝ) : ℂ) • pauli3 1 +
        (((-x2 / d) * y1 + (x1 / d) * y2 : ℝ) : ℂ) • pauli3 2 = pauli3 2
    rw [h1, h2]
    simp

private lemma eqCoord1_ne_zero_of_equatorialProj1_ne_zero (A : QMat)
    (hNe : equatorialProj1 A ≠ 0) : eqCoord1 A ≠ 0 := by
  intro h0
  apply hNe
  simp [equatorialProj1, h0]

private lemma relClock_unitary_mul_conj {U0 U1 : QMat}
    (h0 : U0ᴴ * U0 = 1 ∧ U0 * U0ᴴ = 1) (h1 : U1ᴴ * U1 = 1 ∧ U1 * U1ᴴ = 1) :
    (U0ᴴ * U1) * (U0ᴴ * U1)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc U1, h1.2, Matrix.one_mul, h0.1]

/-- **Depth-1 Alice `Dg - g` Elimination Theorem:**
For ANY finite nonempty `B`, ANY faithful `EquatorialMatchingContext ctx`, ANY Alice-local
unitary `g` (`localLiftA g ∈ ctx.G`, `gᴴ * g = 1`), and ANY strict-kernel probe `X`:
if `U_B = (ctx.LB 0)ᴴ * ctx.LB 1` has non-equatorial axis (`∃ B₁ B₂ Herm, diffXYDet U_B B₁ B₂ ≠ 0`)
and `M_1^X(g)` has nonzero equatorial projection (in either its real or imaginary Hermitian part),
then `False` directly via `false_of_equatorial_orbit_cone_dichotomy`! -/
theorem false_of_alice_dg_elim {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hFaith : ctx.ω.matrix.PosDef) (h : EquatorialMatchingContext ctx)
    (g : CMatrix (Qubit × Bus B) (Qubit × Bus B))
    (hgMem : localLiftA g ∈ ctx.G) (hgUnit : gᴴ * g = 1)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (B₁ B₂ : QMat) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    (hDet : diffXYDet ((ctx.LB 0)ᴴ * ctx.LB 1) B₁ B₂ ≠ 0)
    (hEqNz :
      equatorialProj1 (reHerm (aliceOrderContract g X 1)) ≠ 0 ∨
      equatorialProj1 (imHerm (aliceOrderContract g X 1)) ≠ 0) :
    False := by
  let U_B := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUB : U_B * U_Bᴴ = 1 := relClock_unitary_mul_conj (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  obtain ⟨B_X, B_Y, hBX, hBY, hProjX, hProjY⟩ :=
    span_pauliX_pauliY_of_diffXYDet_ne_zero U_B B₁ B₂ hUB hB₁ hB₂ hDet
  have hKill (A : QMat) (hA : A.IsHermitian) (hANe : equatorialProj1 A ≠ 0)
      (hI : A ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx)
      (hXMem : A ⊗ₖ conjDiff U_B B_X ∈ orbitEffectSpan ctx)
      (hYMem : A ⊗ₖ conjDiff U_B B_Y ∈ orbitEffectSpan ctx) : False := by
    refine false_of_equatorial_orbit_cone_dichotomy ctx hFaith h (Or.inr ?_)
    refine det_equatorialCoeff_eq_zero_of_row_ann_mod_perp ctx (eqCoord1 A)
      (eqCoord1_ne_zero_of_equatorialProj1_ne_zero A hANe) ?_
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

/-- **Depth-1 Bob `Dg - g` Elimination Theorem (Exact Mirror):**
For ANY finite nonempty `B`, ANY faithful `EquatorialMatchingContext ctx`, ANY Bob-local
unitary `hL` (`localLiftB hL ∈ ctx.G`, `hLᴴ * hL = 1`), and ANY strict-kernel probe `X`:
if `U_A = (ctx.LA 0)ᴴ * ctx.LA 1` has non-equatorial axis (`∃ A₁ A₂ Herm, diffXYDet U_A A₁ A₂ ≠ 0`)
and `N_1^X(hL)` has nonzero equatorial projection, then `False` directly via
`false_of_equatorial_orbit_cone_dichotomy`! -/
theorem false_of_bob_dg_elim {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hFaith : ctx.ω.matrix.PosDef) (h : EquatorialMatchingContext ctx)
    (hL : CMatrix (Qubit × Bus B) (Qubit × Bus B))
    (hhMem : localLiftB hL ∈ ctx.G) (hhUnit : hLᴴ * hL = 1)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (A₁ A₂ : QMat) (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    (hDet : diffXYDet ((ctx.LA 0)ᴴ * ctx.LA 1) A₁ A₂ ≠ 0)
    (hEqNz :
      equatorialProj1 (reHerm (bobOrderContract hL X 1)) ≠ 0 ∨
      equatorialProj1 (imHerm (bobOrderContract hL X 1)) ≠ 0) :
    False := by
  let U_A := (ctx.LA 0)ᴴ * ctx.LA 1
  have hUA : U_A * U_Aᴴ = 1 := relClock_unitary_mul_conj (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  obtain ⟨A_X, A_Y, hAX, hAY, hProjX, hProjY⟩ :=
    span_pauliX_pauliY_of_diffXYDet_ne_zero U_A A₁ A₂ hUA hA₁ hA₂ hDet
  have hKill (M : QMat) (hM : M.IsHermitian) (hMNe : equatorialProj1 M ≠ 0)
      (hI : (1 : QMat) ⊗ₖ M ∈ orbitEffectSpan ctx)
      (hXMem : conjDiff U_A A_X ⊗ₖ M ∈ orbitEffectSpan ctx)
      (hYMem : conjDiff U_A A_Y ⊗ₖ M ∈ orbitEffectSpan ctx) : False := by
    refine false_of_equatorial_orbit_cone_dichotomy ctx hFaith h (Or.inr ?_)
    refine det_equatorialCoeff_eq_zero_of_col_ann_mod_perp ctx (eqCoord1 M)
      (eqCoord1_ne_zero_of_equatorialProj1_ne_zero M hMNe) ?_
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

/-! ### Exact Mixed-Fibre Block Recurrence `(gᴴ Q g)_{ij} = ∑_{k, l} g_{ki}ᴴ Q_{kl} g_{lj}` -/

/-- The `4×4` matter block `Q_{i, j} : PMat` at mediator indices `(i, j) : Bus B × Bus B`. -/
def matterBlock {B : Type} (Q : Gate B) (i j : Bus B) : PMat :=
  fun p q => Q (p, i) (q, j)

/-- Exact signed-fibre conjugation block recurrence:
`(gᴴ Q g)_{i, j} = ∑_{k, l} g_{k, i}ᴴ Q_{k, l} g_{l, j}`. -/
theorem conj_block_recurrence {B : Type} [Fintype B] [DecidableEq B]
    (g Q : Gate B) (i j : Bus B) :
    matterBlock (gᴴ * Q * g) i j =
      ∑ k : Bus B, ∑ l : Bus B,
        (matterBlock g k i)ᴴ * matterBlock Q k l * matterBlock g l j := by
  ext p q
  simp only [matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]
  have hLHS :
      (∑ x : Whole (Bus B),
          (∑ y : Whole (Bus B), star (g y (p, i)) * Q y x) * g x (q, j)) =
      ∑ r : Path, ∑ l : Bus B,
        (∑ s : Path, ∑ k : Bus B, star (g (s, k) (p, i)) * Q (s, k) (r, l)) * g (r, l) (q, j) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
    congr 1
    exact Fintype.sum_prod_type _
  rw [hLHS]
  calc
    ∑ r : Path, ∑ l : Bus B,
        (∑ s : Path, ∑ k : Bus B, star (g (s, k) (p, i)) * Q (s, k) (r, l)) * g (r, l) (q, j)
        = ∑ l : Bus B, ∑ r : Path,
            ∑ s : Path, ∑ k : Bus B,
              (star (g (s, k) (p, i)) * Q (s, k) (r, l)) * g (r, l) (q, j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_mul ..
    _ = ∑ k : Bus B, ∑ l : Bus B,
          ∑ r : Path, ∑ s : Path,
            star (g (s, k) (p, i)) * Q (s, k) (r, l) * g (r, l) (q, j) := by
          trans ∑ l : Bus B, ∑ k : Bus B, ∑ r : Path, ∑ s : Path,
              star (g (s, k) (p, i)) * Q (s, k) (r, l) * g (r, l) (q, j)
          · refine Finset.sum_congr rfl fun l _ => ?_
            trans ∑ r : Path, ∑ k : Bus B, ∑ s : Path,
                star (g (s, k) (p, i)) * Q (s, k) (r, l) * g (r, l) (q, j)
            · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
            · exact Finset.sum_comm
          · exact Finset.sum_comm
    _ = ∑ k : Bus B, ∑ l : Bus B,
          ∑ r : Path, (∑ s : Path, star (g (s, k) (p, i)) * Q (s, k) (r, l)) * g (r, l) (q, j) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun r _ => (Finset.sum_mul ..).symm

/-- Exact block contraction identity:
`matterContract W O X = ∑_{r, s} X_{r, s} • matterBlock (Wᴴ O W) s r`. -/
theorem matterContract_eq_sum_matterBlock {B : Type} [Fintype B] [DecidableEq B]
    (W O : Gate B) (X : CMatrix (Bus B) (Bus B)) :
    matterContract W O X =
      ∑ r : Bus B, ∑ s : Bus B, X r s • matterBlock (Wᴴ * O * W) s r := by
  ext p q
  simp only [matterContract, matterBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Exact one-step signed-fibre propagation step: for any `W, g ∈ ctx.G`, `W * g ∈ ctx.G` and
`matterContract (W * g) O X` expands via `conj_block_recurrence` on `Q = Wᴴ * O * W`. -/
theorem matterContract_mul_eq_sum_conj_block {B : Type} [Fintype B] [DecidableEq B]
    (W g O : Gate B) (X : CMatrix (Bus B) (Bus B)) :
    matterContract (W * g) O X =
      ∑ r : Bus B, ∑ s : Bus B,
        X r s •
          ∑ k : Bus B, ∑ l : Bus B,
            (matterBlock g k s)ᴴ * matterBlock (Wᴴ * O * W) k l * matterBlock g l r := by
  rw [matterContract_eq_sum_matterBlock]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have hAssoc : (W * g)ᴴ * O * (W * g) = gᴴ * (Wᴴ * O * W) * g := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssoc, conj_block_recurrence]

/-! ## Section 5: Unified Fibre-Elimination Consumer Theorem -/

/-- **Unified Signed-Primitive Fibre-Elimination Consumer (`V2.V.ROWS.Q.3.EQ_EQ`):**
Combines all four uniform closure pathways into the exact headline negation
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`:
1. Depth-1 Alice `Dg - g` pullback elimination (`n_z(U_B) ≠ 0` and `P_E^(1)(M_1^X(g)) ≠ 0`),
2. Depth-1 Bob `Dg - g` pullback elimination (`n_z(U_A) ≠ 0` and `P_E^(1)(N_1^X(h)) ≠ 0`),
3. Common row or column in `P_E(S_H)` (`S_H + E⊥`), forcing `det C|_L ≡ 0`,
4. Nonzero positive semidefinite matrix `P ∈ S_H + E⊥`. -/
theorem quantum_strict_b2_r3_eq_eq_fibre_elim_not_gie
    (m : Model) {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hFaith : ctx.ω.matrix.PosDef) (h : EquatorialMatchingContext ctx)
    (hElim :
      (∃ (g : CMatrix (Qubit × Bus B) (Qubit × Bus B))
          (X : CMatrix (Bus B) (Bus B)) (B₁ B₂ : QMat),
          localLiftA g ∈ ctx.G ∧ gᴴ * g = 1 ∧
          InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
          B₁.IsHermitian ∧ B₂.IsHermitian ∧
          diffXYDet ((ctx.LB 0)ᴴ * ctx.LB 1) B₁ B₂ ≠ 0 ∧
          (equatorialProj1 (reHerm (aliceOrderContract g X 1)) ≠ 0 ∨
           equatorialProj1 (imHerm (aliceOrderContract g X 1)) ≠ 0)) ∨
      (∃ (hL : CMatrix (Qubit × Bus B) (Qubit × Bus B))
          (X : CMatrix (Bus B) (Bus B)) (A₁ A₂ : QMat),
          localLiftB hL ∈ ctx.G ∧ hLᴴ * hL = 1 ∧
          InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
          A₁.IsHermitian ∧ A₂.IsHermitian ∧
          diffXYDet ((ctx.LA 0)ᴴ * ctx.LA 1) A₁ A₂ ≠ 0 ∧
          (equatorialProj1 (reHerm (bobOrderContract hL X 1)) ≠ 0 ∨
           equatorialProj1 (imHerm (bobOrderContract hL X 1)) ≠ 0)) ∨
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧
          ∀ ν : Fin 3,
            InOrbitPlusPerp ctx ((∑ μ : Fin 3, (v μ : ℂ) • pauli3 μ) ⊗ₖ pauli3 ν)) ∨
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧
          ∀ μ : Fin 3,
            InOrbitPlusPerp ctx (pauli3 μ ⊗ₖ (∑ ν : Fin 3, (v ν : ℂ) • pauli3 ν))) ∨
      (∃ P : PMat, P.PosSemidef ∧ P ≠ 0 ∧ InOrbitPlusPerp ctx P)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hElim with
    ⟨g, X, B₁, B₂, hgMem, hgUnit, hX, hB₁, hB₂, hDet, hEqNz⟩ |
    ⟨hL, X, A₁, A₂, hhMem, hhUnit, hX, hA₁, hA₂, hDet, hEqNz⟩ |
    ⟨v, hv, hRow⟩ |
    ⟨v, hv, hCol⟩ |
    ⟨P, hP, hPne, ⟨M, N, hM, hN, hEq⟩⟩
  · exact (false_of_alice_dg_elim ctx hFaith h g hgMem hgUnit X hX B₁ B₂ hB₁ hB₂ hDet hEqNz).elim
  · exact (false_of_bob_dg_elim ctx hFaith h hL hhMem hhUnit X hX A₁ A₂ hA₁ hA₂ hDet hEqNz).elim
  · exact quantum_strict_b2_r3_eq_eq_not_gie_of_equatorial_dichotomy m ctx hFaith h
      (Or.inr (det_equatorialCoeff_eq_zero_of_row_ann_mod_perp ctx v hv hRow))
  · exact quantum_strict_b2_r3_eq_eq_not_gie_of_equatorial_dichotomy m ctx hFaith h
      (Or.inr (det_equatorialCoeff_eq_zero_of_col_ann_mod_perp ctx v hv hCol))
  · exact quantum_strict_b2_r3_eq_eq_not_gie_of_equatorial_dichotomy m ctx hFaith h
      (Or.inl ⟨P, M, N, hP, hPne, hM, hN, hEq⟩)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFibreElim
