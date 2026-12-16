import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedRegimeClose

/-!
# Cross-Order `all_Z` Edge-Zeroing, Regime-1 `edgeCount = 2` Non-`S`-Gate Split Elimination,
Regime-3 `D^k * g` `orderProj 0` Commutant Laws, & Arbitrary-Word Bare-Subset / Component-Union
Order Transport for `V2.V.ROWS.Q.3.EQ_TILTED`

Route: `ROUTE-B2-R3-EQTILTED-SIGNED-MIXED-WORD-KERNEL-CAPTURE`
Wave:  `WAVE-20261202E-EQTILTED-UNIFORM-REGIME123-FINISH-NEON`

Strictly additive thin child module importing frozen Module #179
(`HeadlineShadowGQuantumB2R3EqTiltedRegimeClose.lean`) ONLY, across arbitrary finite nonempty
bus `B`, both faithful and singular preparations `ω`, ZERO edits to frozen upstream modules,
ZERO extra axioms:

1. **Section 1 — Universal Cross-Order `all_Z` Edge-Zeroing & ALL-`edgeCount` Regime-1 `all_Z` Closure:**
   - `eq_tilted_cross_order_all_Z_edge_zero`: on any cross-order edge `{u, v}` (`u.1 ≠ v.1`) with
     `¬P01` (`(LA u.1)ᴴ Z (LA v.1) ∉ ℂ • Z`) and `ZeroOffPhaseA`, `g * D` on `single_edge_anti_ker`
     plus the `su(2)` Pauli cross-product forces `B_{uv}(O) = B_{vu}(O) = 0` for all `O` (ZERO `hSym`,
     ZERO `hClockB`).
   - `eq_tilted_regime1_all_Z_forces_inactive`, `false_of_eq_tilted_regime1_ge2_all_Z` (drops
     `hAllSame` from Module #179!), and `eq_tilted_regime1_edge1_crossOrder_all_Z_ppt` (full-cone
     native PPT without `hSymAll`!).

2. **Section 2 — Regime-1 `edgeCount = 2` Split Same-Order: Universal Non-`S`-Gate `tQ ≠ 0` Elimination:**
   - `eq_tilted_zeroOffPhase_edge2_split_forces_Z_normalizing`: from `g` + `gᴴ` on `X_diff` and
     frozen `eq_tilted_zeroOffPhase_edge2_no_equal_edge_split`, proves the exact diagonal /
     off-diagonal dichotomy on the 4 transport unitaries `(U0, U1, S0, S1)` (elementary `Fin 2`
     Choi projection proof, ZERO `D`, ZERO `hClockB`).
   - `eq_tilted_zeroOffPhase_edge2_split_ray_alignment`: from `ZeroOffPhaseA (g * g)` on cross-edge
     rays `(v0, u0)`, proves `|w0><w0| ∈ {|v0><v0|, |v1><v1|}` (`tQ = ±tP`), forcing `g * g` to
     preserve or swap `{e, f}`.
   - `eq_tilted_zeroOffPhase_edge2_split_forces_S_phase`: from `hAnn (g * g, X_diff).1`, proves
     `(U0 1 1 / U0 0 0)² = -1` (diagonal branch) or `(U0 1 0 / U0 0 1)² = -1` (off-diagonal branch),
     eliminating EVERY non-`S`-gate `tQ ≠ 0` split with ZERO `D` and ZERO `hClockB`!
   - `false_of_eq_tilted_regime1_edge2_all_sameOrder_no_S_split`: wires directly into frozen
     `false_of_eq_tilted_regime1_edge2_all_sameOrder_of_bare`.

3. **Section 3 — Regime-3 (`¬P00 ∧ ¬P11 ∧ P01`) `D^k * g` Cross-Order Non-Edge Commutant Laws:**
   - `orderZeroCrossDual`: traceless dual fiber matrix `K_{ij} = ∑_{m.1 = 0} F_{m,j} ρ_A F_{m,i}ᴴ`.
   - `eq_tilted_non_edge_orderProj0_commutes_clock_pow`: `K_{ij}.trace = 0` and
     `Commute K_{ij} (((LA 1)^k)ᴴ * (LA 0)^k)` for every `k : ℕ` (ZERO `hClockB`!).
   - `eq_tilted_non_edge_orderProj0_nilpotent_zero`: kills EVERY nilpotent `K_{ij}` (including
     `phaseExchange` across ALL Regime-3 clocks, ZERO `hClockB`!).
   - `eq_tilted_non_edge_orderProj0_zero_of_noncomm_UA12`: whenever `[UA₁, UA₂] ≠ 0`, forces
     `K_{ij} = 0` unconditionally (ZERO `hClockB`!).
   - `eq_tilted_regime3_zeroCrossOff_of_dual_detects`: discharges `hZeroCross` directly into
     Module #179's Regime-3 `edgeCount ≥ 3`, `edgeCount = 1`, and `edgeCount = 2` closures.

4. **Section 4 — Universal Bob Component-Union Preservation & Arbitrary-Word Order Transport:**
   - `eq_tilted_localB_preserves_compUnion`: every Bob gate conjugates `siteSupport S` to `onSite Q`
     for ANY union of matching components `S` (ALL 3 regimes, ZERO `hAllSame`!).
   - `false_of_eq_tilted_word_preserves_bare_subsets` & `false_of_eq_tilted_same_order_edges_word_preserves_compUnions`:
     arbitrary-word order transport closing mixed singleton swaps and component-union preserving
     words directly to `False` with ZERO `hWeighted`!

5. **Section 5 — Unified Round-7 Consumer (`quantum_strict_b2_r3_eq_tilted_regime_finish_not_gie`):**
   - Strictly shrinks `hCtx` relative to frozen Module #179
     (`quantum_strict_b2_r3_eq_tilted_all_regime1_and_regime3_not_gie`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedRegimeFinish

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqMatchZControl
open HeadlineShadowGQuantumB2R3EqTiltedCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open HeadlineShadowGQuantumB2R3EqTiltedNonPureClose
open HeadlineShadowGQuantumB2R3EqTiltedPacketGram
open HeadlineShadowGQuantumB2R3EqTiltedMixedWordCapture
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private trace_mul_partialTraceRight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open private liftA_mem_swap_iff swap_kernel from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private MovesMatchingComponents siteSupport diagonal_projector_is_support
  siteBlock liftA_heisenberg_tensor_entry trace_tensor_slice kron_one_left_injective from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private PhasePair PhasePair.comp PhasePair.u PhasePair.v PhasePair.distinct
  PhasePair.edge PhasePair.vertices busProj pairProj onSite phasePair_of_card_two
  cross_component_rays_in_shadow rayOuter construct_pair_ray_transport
  PairRayTransport PairRayTransport.v0 PairRayTransport.v1 PairRayTransport.w0 PairRayTransport.w1
  PairRayTransport.U0 PairRayTransport.U1 PairRayTransport.u0 PairRayTransport.u1
  PairRayTransport.nv0 PairRayTransport.nv1 PairRayTransport.nw0 PairRayTransport.nw1
  PairRayTransport.v0supp PairRayTransport.w0supp PairRayTransport.w1supp
  PairRayTransport.w0ne
  PairRayTransport.in0 PairRayTransport.in1 PairRayTransport.gate0 PairRayTransport.gate1
  crossed_rays_force_population_trace_zero unitary_qubit_trace_zero_of_weighted_trace_zero
  pair_ray_matter_block from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private qubit_eq_zero_or_one from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open private unique_edge_data no_terminal_of_inactive_equatorial_ge2 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private sharedTemporalOp_entry eq_tilted_annihilator_mem_span_pauliZ from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open private pauli_mul_table pauli_hermitian qmat_pauli_decomp from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open private siteGate_comm_qubit_eq_onSite from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open private trace_localLiftA_mul_D_single from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedRegimeClose

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [DecidableEq B] [Nonempty B] in
private lemma compSet_eq_of_mem {H : CMatrix (Bus B) (Bus B)} (hH : H.IsHermitian)
    (c₁ c₂ : GraphComp H hH) (x : Bus B)
    (h1 : x ∈ compSet H hH c₁) (h2 : x ∈ compSet H hH c₂) : c₁ = c₂ :=
  (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2

omit [DecidableEq B] [Nonempty B] in
private lemma compSet_edge_mem {H : CMatrix (Bus B) (Bus B)} (hH : H.IsHermitian)
    (c : GraphComp H hH) (x y : Bus B) (hx : x ∈ compSet H hH c) (hxy : H x y ≠ 0) :
    y ∈ compSet H hH c := by
  by_cases hEq : x = y
  · exact hEq ▸ hx
  · simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← hx, compOf_eq_iff]
    exact Relation.ReflTransGen.single (graphAdj_symm H hH ⟨hEq, hxy⟩)

omit [DecidableEq B] [Nonempty B] in
private lemma compSet_mem_self {H : CMatrix (Bus B) (Bus B)} (hH : H.IsHermitian) (x : Bus B) :
    x ∈ compSet H hH (compOf H hH x) := by
  simp [compSet]

/-! ## Section 1: Universal Cross-Order `all_Z` Edge-Zeroing & ALL-`edgeCount` Regime-1 `all_Z` Closure -/

section Section1CrossOrderAllZ

/-- **Universal Cross-Order `all_Z` Edge-Zeroing Theorem (Regime 1 & Regime 2 `¬P01`, ZERO `hSym`,
ZERO `hClockB`!):**
For ANY `EquatorialTiltedMatchingContext`, ANY admitted Alice gate `g` satisfying `ZeroOffPhaseA`,
and ANY cross-order edge `(u, v)` (`h.H u v ≠ 0`, `u.1 ≠ v.1`) with
`(ctx.LA u.1)ᴴ * pauliZ * ctx.LA v.1 ∉ ℂ • pauliZ`, if both `B_{uv}(O)` and `B_{vu}(O)` lie in
`ℂ • pauliZ` for every `O : QMat`, then `B_{uv}(O) = 0` and `B_{vu}(O) = 0` for EVERY `O : QMat`. -/
theorem eq_tilted_cross_order_all_Z_edge_zero
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hZero : ZeroOffPhaseA ctx h g)
    (u v : Bus B) (huv : h.H u v ≠ 0)
    (hClock : ∀ w : ℂ, (ctx.LA u.1)ᴴ * pauliZ * ctx.LA v.1 ≠ w • pauliZ)
    (hZuv : ∀ O : QMat, ∃ z : ℂ,
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v = z • pauliZ)
    (hZvu : ∀ O : QMat, ∃ z : ℂ,
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u = z • pauliZ) :
    ∀ O : QMat,
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v = 0 ∧
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u = 0 := by
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hne : u ≠ v := fun eq => huv (eq ▸ h.diagonal_zero u)
  have hHvu : h.H v u = star (h.H u v) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq v) u).symm
  have hvu_ne : h.H v u ≠ 0 := by rw [hHvu]; exact star_ne_zero.mpr huv
  let blk (O : QMat) (i j : Bus B) : QMat :=
    siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j
  let α (O : QMat) : ℂ := h.H u v * (blk O v u 0 0)
  let β (O : QMat) : ℂ := h.H v u * (blk O u v 0 0)
  have hBvu_eq (O : QMat) : h.H u v • blk O v u = α O • pauliZ := by
    obtain ⟨z, hz⟩ := hZvu O
    have h00 : blk O v u 0 0 = z := by
      have := congrFun (congrFun hz 0) 0
      simpa [blk, pauliZ] using this
    dsimp only [α]
    rw [h00]
    dsimp only [blk]
    rw [hz, smul_smul]
  have hBuv_eq (O : QMat) : h.H v u • blk O u v = β O • pauliZ := by
    obtain ⟨z, hz⟩ := hZuv O
    have h00 : blk O u v 0 0 = z := by
      have := congrFun (congrFun hz 0) 0
      simpa [blk, pauliZ] using this
    dsimp only [β]
    rw [h00]
    dsimp only [blk]
    rw [hz, smul_smul]
  have hα_add (O₁ O₂ : QMat) : α (O₁ + O₂) = α O₁ + α O₂ := by
    dsimp only [α, blk, siteBlock]
    rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    ring
  have hα_smul (c : ℂ) (O : QMat) : α (c • O) = c * α O := by
    dsimp only [α, blk, siteBlock]
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    ring
  have hβ_add (O₁ O₂ : QMat) : β (O₁ + O₂) = β O₁ + β O₂ := by
    dsimp only [β, blk, siteBlock]
    rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    ring
  have hβ_smul (c : ℂ) (O : QMat) : β (c • O) = c * β O := by
    dsimp only [β, blk, siteBlock]
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    ring
  have hα_one : α (1 : QMat) = 0 := by
    dsimp only [α, blk, siteBlock]
    rw [Matrix.one_kronecker_one, Matrix.mul_one, hgU]
    simp [hne.symm]
  have hβ_one : β (1 : QMat) = 0 := by
    dsimp only [β, blk, siteBlock]
    rw [Matrix.one_kronecker_one, Matrix.mul_one, hgU]
    simp [hne]
  -- Step 1: `g * D` on `single_edge_anti_ker` forces `α O = 0 ↔ β O = 0` for every `O`!
  have hClockSym : ∀ w : ℂ, (ctx.LA v.1)ᴴ * pauliZ * ctx.LA u.1 ≠ w • pauliZ := by
    intro w hw
    apply hClock (star w)
    have hAdj := congrArg Matrix.conjTranspose hw
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, pauli_hermitian.2.2.eq] at hAdj
    rw [← Matrix.mul_assoc] at hAdj
    exact hAdj
  have hKerEquiv (O : QMat) : α O = 0 ↔ β O = 0 := by
    let Xanti : CMatrix (Bus B) (Bus B) :=
      h.H u v • Matrix.single u v (1 : ℂ) - h.H v u • Matrix.single v u (1 : ℂ)
    have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xanti :=
      single_edge_anti_ker ctx h u v huv
    let D : Gate (Bus B) := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let W : Gate (Bus B) := localLiftA g * D
    have hWmem : W ∈ ctx.G := ctx.hG_mul _ hg D ctx.hD_mem
    have hAnnW : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ) = 0 :=
      (ctx.hAnn W hWmem _ hKer).1
    have hEqOB (OB : QMat) :
        α O * (((ctx.LA v.1)ᴴ * pauliZ * ctx.LA u.1) *
          sliceA_r3 ctx.ω.matrix ((ctx.LB v.1)ᴴ * OB * ctx.LB u.1)).trace =
        β O * (((ctx.LA u.1)ᴴ * pauliZ * ctx.LA v.1) *
          sliceA_r3 ctx.ω.matrix ((ctx.LB u.1)ᴴ * OB * ctx.LB v.1)).trace := by
      have hTr0 : ((O ⊗ₖ OB) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ)).trace = 0 := by
        rw [hAnnW, Matrix.mul_zero, Matrix.trace_zero]
      have hKsub : ctx.ω.matrix ⊗ₖ Xanti =
          h.H u v • (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) -
          h.H v u • (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ)) := by
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        simp only [Xanti, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hPR :
          partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xanti) * Wᴴ) =
          h.H u v • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Wᴴ) -
          h.H v u • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single v u (1 : ℂ)) * Wᴴ) := by
        rw [hKsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul]
        ext p q
        simp only [partialTraceRight, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hPR, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hTr0
      rw [trace_localLiftA_mul_D_single ctx g O OB u v,
        trace_localLiftA_mul_D_single ctx g O OB v u] at hTr0
      have h1 :
          h.H u v * (((ctx.LA v.1)ᴴ * blk O v u * ctx.LA u.1) *
            sliceA_r3 ctx.ω.matrix ((ctx.LB v.1)ᴴ * OB * ctx.LB u.1)).trace =
          α O * (((ctx.LA v.1)ᴴ * pauliZ * ctx.LA u.1) *
            sliceA_r3 ctx.ω.matrix ((ctx.LB v.1)ᴴ * OB * ctx.LB u.1)).trace := by
        rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, ← Matrix.smul_mul,
          ← Matrix.mul_smul, hBvu_eq O, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul]
      have h2 :
          h.H v u * (((ctx.LA u.1)ᴴ * blk O u v * ctx.LA v.1) *
            sliceA_r3 ctx.ω.matrix ((ctx.LB u.1)ᴴ * OB * ctx.LB v.1)).trace =
          β O * (((ctx.LA u.1)ᴴ * pauliZ * ctx.LA v.1) *
            sliceA_r3 ctx.ω.matrix ((ctx.LB u.1)ᴴ * OB * ctx.LB v.1)).trace := by
        rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, ← Matrix.smul_mul,
          ← Matrix.mul_smul, hBuv_eq O, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul]
      rw [h1, h2] at hTr0
      exact sub_eq_zero.mp hTr0
    constructor
    · intro hα0
      by_contra hβne
      have hInZ : ∃ w : ℂ, (ctx.LA u.1)ᴴ * pauliZ * ctx.LA v.1 = w • pauliZ := by
        apply eq_tilted_annihilator_mem_span_pauliZ ctx h
        intro Y hY
        obtain ⟨OB0, rfl⟩ := hY
        let OB : QMat := ctx.LB u.1 * OB0 * (ctx.LB v.1)ᴴ
        have hLB : (ctx.LB u.1)ᴴ * OB * ctx.LB v.1 = OB0 := by
          simp only [OB, Matrix.mul_assoc, (ctx.hLB_unit v.1).1, Matrix.mul_one]
          rw [← Matrix.mul_assoc (ctx.LB u.1)ᴴ (ctx.LB u.1), (ctx.hLB_unit u.1).1, Matrix.one_mul]
        have he := hEqOB OB
        rw [hα0, zero_mul, hLB] at he
        exact (mul_eq_zero.mp he.symm).resolve_left hβne
      obtain ⟨w, hw⟩ := hInZ
      exact hClock w hw
    · intro hβ0
      by_contra hαne
      have hInZ : ∃ w : ℂ, (ctx.LA v.1)ᴴ * pauliZ * ctx.LA u.1 = w • pauliZ := by
        apply eq_tilted_annihilator_mem_span_pauliZ ctx h
        intro Y hY
        obtain ⟨OB0, rfl⟩ := hY
        let OB : QMat := ctx.LB v.1 * OB0 * (ctx.LB u.1)ᴴ
        have hLB : (ctx.LB v.1)ᴴ * OB * ctx.LB u.1 = OB0 := by
          simp only [OB, Matrix.mul_assoc, (ctx.hLB_unit u.1).1, Matrix.mul_one]
          rw [← Matrix.mul_assoc (ctx.LB v.1)ᴴ (ctx.LB v.1), (ctx.hLB_unit v.1).1, Matrix.one_mul]
        have he := hEqOB OB
        rw [hβ0, zero_mul, hLB] at he
        exact (mul_eq_zero.mp he).resolve_left hαne
      obtain ⟨w, hw⟩ := hInZ
      exact hClockSym w hw
  -- Step 2: Show `β pauliX = 0 ∧ β pauliY = 0 ∧ β pauliZ = 0` via the `su(2)` Pauli cross-product!
  have hHermConj (O : QMat) (hOH : O.IsHermitian) : α O = star (β O) := by
    have hPH : (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g).IsHermitian := by
      change (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g)ᴴ = _
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hOH.eq, Matrix.mul_assoc]
    have hE := congrFun (congrFun hPH.eq (0, v)) (0, u)
    have hBvu : blk O v u 0 0 = star (blk O u v 0 0) := by
      simpa [blk, siteBlock, Matrix.conjTranspose_apply] using hE.symm
    dsimp only [α, β]
    rw [hBvu, hHvu, star_mul', star_star]
  have hProdOff (O₁ O₂ : QMat) (h1 : β O₁ = 0) (h2 : β O₂ = 0) : blk (O₁ * O₂) u v = 0 := by
    have hB1 : blk O₁ u v = 0 := by
      have hEq := hBuv_eq O₁; rw [h1, zero_smul] at hEq
      exact (smul_eq_zero.mp hEq).resolve_left hvu_ne
    have hB2 : blk O₂ u v = 0 := by
      have hEq := hBuv_eq O₂; rw [h2, zero_smul] at hEq
      exact (smul_eq_zero.mp hEq).resolve_left hvu_ne
    have hMul : gᴴ * ((O₁ * O₂) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g =
        (gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) *
        (gᴴ * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) := by
      have h12 : (O₁ * O₂) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) =
          (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [h12]
      calc
        gᴴ * ((O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * g
            = gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * gᴴ) *
                (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g := by
              rw [mul_eq_one_comm.mp hgU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) *
            (gᴴ * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) := by
              simp only [Matrix.mul_assoc]
    ext a b
    change (gᴴ * ((O₁ * O₂) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, u) (b, v) = 0
    rw [hMul, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hku : k = u
    · subst hku
      have hk2 : (gᴴ * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (c, k) (b, v) = 0 :=
        congrFun (congrFun hB2 c) b
      rw [hk2, mul_zero]
    · by_cases hkv : k = v
      · subst hkv
        have hk1 : (gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, u) (c, k) = 0 :=
          congrFun (congrFun hB1 a) c
        rw [hk1, zero_mul]
      · have hHuk : h.H u k = 0 := by
          by_contra hneH
          let hComp : GraphComp h.H h.hermitian := compOf h.H h.hermitian u
          have h2 : (compSet h.H h.hermitian hComp).card ≤ 2 := h.small hComp
          have huM : u ∈ compSet h.H h.hermitian hComp := compSet_mem_self h.hermitian u
          have hvM : v ∈ compSet h.H h.hermitian hComp := compSet_edge_mem h.hermitian hComp u v huM huv
          have hkM : k ∈ compSet h.H h.hermitian hComp := compSet_edge_mem h.hermitian hComp u k huM hneH
          have h3 : ({u, v, k} : Finset (Bus B)) ⊆ compSet h.H h.hermitian hComp := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hCard3 : ({u, v, k} : Finset (Bus B)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Ne.symm hkv]
            · simp [hne, Ne.symm hku]
          have hLe := Finset.card_le_card h3
          omega
        have hk1 : (gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, u) (c, k) = 0 :=
          congrFun (congrFun (hZero O₁ u k (Ne.symm hku) hHuk) a) c
        rw [hk1, zero_mul]
  have hPauliZero : β pauliX = 0 ∧ β pauliY = 0 ∧ β pauliZ = 0 := by
    by_contra hNotAll
    have hEx : ∃ P₀ : QMat, P₀.IsHermitian ∧ β P₀ ≠ 0 := by
      by_cases hx : β pauliX ≠ 0
      · exact ⟨pauliX, pauli_hermitian.1, hx⟩
      · by_cases hy : β pauliY ≠ 0
        · exact ⟨pauliY, pauli_hermitian.2.1, hy⟩
        · by_cases hz : β pauliZ ≠ 0
          · exact ⟨pauliZ, pauli_hermitian.2.2, hz⟩
          · push_neg at hx hy hz; exact (hNotAll ⟨hx, hy, hz⟩).elim
    obtain ⟨P₀, hP₀H, hβ0ne⟩ := hEx
    have hα0ne : α P₀ ≠ 0 := fun h0 => hβ0ne ((hKerEquiv P₀).mp h0)
    -- Proportionality: `∀ O, β O = (β P₀ / α P₀) * α O`!
    have hProp (O : QMat) : β O = (β P₀ / α P₀) * α O := by
      let O' : QMat := O + (-(α O / α P₀)) • P₀
      have hα' : α O' = 0 := by
        dsimp only [O']
        rw [hα_add, hα_smul]
        field_simp [hα0ne]; ring
      have hβ' : β O' = 0 := (hKerEquiv O').mp hα'
      have hβ_exp : β O' = β O - (α O / α P₀) * β P₀ := by
        dsimp only [O']
        rw [hβ_add, hβ_smul]; ring
      rw [hβ_exp] at hβ'
      have := sub_eq_zero.mp hβ'
      rw [this]; ring
    -- Choose real vector `v = (vx, vy, vz)` with `β pauliX = a * vx`, `β pauliY = a * vy`, `β pauliZ = a * vz`!
    let a : ℂ := β P₀
    have ha_ne : a ≠ 0 := hβ0ne
    have hRatioReal (P : QMat) (hPH : P.IsHermitian) : star (β P / a) = β P / a := by
      have h1 := hProp P
      have h2 := hHermConj P hPH
      have h0 := hHermConj P₀ hP₀H
      rw [h2, h0] at h1
      change β P = (a / star a) * star (β P) at h1
      have ha_star : star a ≠ 0 := star_ne_zero.mpr ha_ne
      have hCross : β P * star a = a * star (β P) := by
        calc β P * star a = ((a / star a) * star (β P)) * star a := by rw [← h1]
          _ = a * star (β P) := by field_simp [ha_star]
      rw [star_div₀, div_eq_div_iff ha_star ha_ne]
      linear_combination -hCross
    let vx : ℝ := (β pauliX / a).re
    let vy : ℝ := (β pauliY / a).re
    let vz : ℝ := (β pauliZ / a).re
    have hv_eq (P : QMat) (hPH : P.IsHermitian) : β P = a * ((β P / a).re : ℂ) := by
      have hIm : (β P / a).im = 0 := by
        have hS := congrArg Complex.im (hRatioReal P hPH)
        simp only [Complex.star_def, Complex.conj_im] at hS
        linarith
      have hC : β P / a = ((β P / a).re : ℂ) := Complex.ext rfl (by simp [hIm])
      rw [← hC, mul_div_cancel₀ _ ha_ne]
    have hvx : β pauliX = a * (vx : ℂ) := hv_eq pauliX pauli_hermitian.1
    have hvy : β pauliY = a * (vy : ℂ) := hv_eq pauliY pauli_hermitian.2.1
    have hvz : β pauliZ = a * (vz : ℂ) := hv_eq pauliZ pauli_hermitian.2.2
    have hv_nz : vx ^ 2 + vy ^ 2 + vz ^ 2 ≠ 0 := by
      intro h0
      have hx0 : vx = 0 := by nlinarith
      have hy0 : vy = 0 := by nlinarith
      have hz0 : vz = 0 := by nlinarith
      exact hNotAll ⟨by simp [hvx, hx0], by simp [hvy, hy0], by simp [hvz, hz0]⟩
    -- Build two real vectors `r, s ∈ ℝ³` orthogonal to `(vx, vy, vz)` with `r × s = c0 • (vx, vy, vz)`, `c0 ≠ 0`!
    have hExistsCross : ∃ rx ry rz sx sy sz : ℝ,
        rx * vx + ry * vy + rz * vz = 0 ∧
        sx * vx + sy * vy + sz * vz = 0 ∧
        (ry * sz - rz * sy) * vx + (rz * sx - rx * sz) * vy + (rx * sy - ry * sx) * vz ≠ 0 := by
      by_cases hxy : vx ^ 2 + vy ^ 2 ≠ 0
      · refine ⟨-vy, vx, 0, -vx * vz, -vy * vz, vx ^ 2 + vy ^ 2, by ring, by ring, ?_⟩
        have hEq :
            (vx * (vx ^ 2 + vy ^ 2) - 0 * (-vy * vz)) * vx +
            (0 * (-vx * vz) - (-vy) * (vx ^ 2 + vy ^ 2)) * vy +
            ((-vy) * (-vy * vz) - vx * (-vx * vz)) * vz =
            (vx ^ 2 + vy ^ 2) * (vx ^ 2 + vy ^ 2 + vz ^ 2) := by ring
        rw [hEq]; exact mul_ne_zero hxy hv_nz
      · push_neg at hxy
        have hx0 : vx = 0 := by nlinarith
        have hy0 : vy = 0 := by nlinarith
        have hz_ne : vz ≠ 0 := by intro hz0; apply hv_nz; rw [hx0, hy0, hz0]; ring
        refine ⟨1, 0, 0, 0, 1, 0, by simp [hx0, hy0], by simp [hx0, hy0], ?_⟩
        simpa [hx0, hy0] using hz_ne
    obtain ⟨rx, ry, rz, sx, sy, sz, hrv, hsv, hCross⟩ := hExistsCross
    let E₁ : QMat := (rx : ℂ) • pauliX + (ry : ℂ) • pauliY + (rz : ℂ) • pauliZ
    let E₂ : QMat := (sx : ℂ) • pauliX + (sy : ℂ) • pauliY + (sz : ℂ) • pauliZ
    have hβE1 : β E₁ = 0 := by
      dsimp only [E₁]
      rw [hβ_add, hβ_add, hβ_smul, hβ_smul, hβ_smul, hvx, hvy, hvz]
      have : (rx : ℂ) * (a * (vx : ℂ)) + (ry : ℂ) * (a * (vy : ℂ)) + (rz : ℂ) * (a * (vz : ℂ)) =
          a * ((rx * vx + ry * vy + rz * vz : ℝ) : ℂ) := by push_cast; ring
      rw [this, hrv, Complex.ofReal_zero, mul_zero]
    have hβE2 : β E₂ = 0 := by
      dsimp only [E₂]
      rw [hβ_add, hβ_add, hβ_smul, hβ_smul, hβ_smul, hvx, hvy, hvz]
      have : (sx : ℂ) * (a * (vx : ℂ)) + (sy : ℂ) * (a * (vy : ℂ)) + (sz : ℂ) * (a * (vz : ℂ)) =
          a * ((sx * vx + sy * vy + sz * vz : ℝ) : ℂ) := by push_cast; ring
      rw [this, hsv, Complex.ofReal_zero, mul_zero]
    have hB12 : blk (E₁ * E₂) u v = 0 := hProdOff E₁ E₂ hβE1 hβE2
    have hβ12_zero : β (E₁ * E₂) = 0 := by dsimp only [β]; rw [hB12]; simp
    have hE12_decomp : E₁ * E₂ =
        ((rx * sx + ry * sy + rz * sz : ℝ) : ℂ) • (1 : QMat) +
        (Complex.I * ((ry * sz - rz * sy : ℝ) : ℂ)) • pauliX +
        (Complex.I * ((rz * sx - rx * sz : ℝ) : ℂ)) • pauliY +
        (Complex.I * ((rx * sy - ry * sx : ℝ) : ℂ)) • pauliZ := by
      have hP := pauli_mul_table
      dsimp only [E₁, E₂]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1,
        hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hE12_decomp, hβ_add, hβ_add, hβ_add, hβ_smul, hβ_smul, hβ_smul, hβ_smul,
      hβ_one, mul_zero, zero_add, hvx, hvy, hvz] at hβ12_zero
    have hFactor :
        Complex.I * ((ry * sz - rz * sy : ℝ) : ℂ) * (a * (vx : ℂ)) +
        Complex.I * ((rz * sx - rx * sz : ℝ) : ℂ) * (a * (vy : ℂ)) +
        Complex.I * ((rx * sy - ry * sx : ℝ) : ℂ) * (a * (vz : ℂ)) =
        Complex.I * a *
          ((((ry * sz - rz * sy) * vx + (rz * sx - rx * sz) * vy +
            (rx * sy - ry * sx) * vz : ℝ) : ℂ)) := by push_cast; ring
    rw [hFactor] at hβ12_zero
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero ha_ne)
      (Complex.ofReal_ne_zero.mpr hCross) hβ12_zero
  -- Step 3: Decompose arbitrary `O` in the Pauli basis!
  intro O
  have hβO : β O = 0 := by
    rw [qmat_pauli_decomp O, hβ_add, hβ_add, hβ_add, hβ_smul, hβ_smul, hβ_smul, hβ_smul,
      hβ_one, hPauliZero.1, hPauliZero.2.1, hPauliZero.2.2]
    ring
  have hαO : α O = 0 := (hKerEquiv O).mpr hβO
  constructor
  · have hEq := hBuv_eq O; rw [hβO, zero_smul] at hEq
    exact (smul_eq_zero.mp hEq).resolve_left hvu_ne
  · have hEq := hBvu_eq O; rw [hαO, zero_smul] at hEq
    exact (smul_eq_zero.mp hEq).resolve_left huv

/-- **ALL-`edgeCount` Regime-1 `all_Z` ⇒ Inactive Alice (ANY edge orientation — same-order,
mixed, or cross-order! ZERO `hAllSame`, ZERO `hClockB`!):** -/
theorem eq_tilted_regime1_all_Z_forces_inactive
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hAllZ : ∀ (O : QMat) (u v : Bus B), u ≠ v →
      ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v = z • pauliZ) :
    HasDiagonalMediatorOrbit g := by
  have hZero : ZeroOffPhaseA ctx h g :=
    regime1_implies_zeroOffPhaseA ctx h hR00 hR11 hR01 g hg
  have hR10 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ := by
    intro w hw; apply hR01 (star w)
    have hAdj := congrArg Matrix.conjTranspose hw
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, pauli_hermitian.2.2.eq] at hAdj
    rw [← Matrix.mul_assoc] at hAdj
    exact hAdj
  intro O a b u v huv
  by_cases hHuv : h.H u v = 0
  · exact congrFun (congrFun (hZero O u v huv hHuv) a) b
  · by_cases hSame : u.1 = v.1
    · have hClock : ∀ w : ℂ, (ctx.LA u.1)ᴴ * pauliZ * ctx.LA u.1 ≠ w • pauliZ := by
        rcases qubit_eq_zero_or_one u.1 with hu | hu
        · simpa only [hu] using hR00
        · simpa only [hu] using hR11
      have hSym : ∀ O' : QMat,
          h.H u v • siteBlock (gᴴ * (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u =
          h.H v u • siteBlock (gᴴ * (O' ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v :=
        fun O' => eq_tilted_same_order_edge_symmetric_of_clock_not_Z ctx h g hg O' u v hHuv
          hSame hClock
      exact congrFun (congrFun (eq_tilted_all_Z_block_symmetric_edge_zero ctx h g hg hZero u v
        hHuv (fun O' => hAllZ O' u v huv) hSym O) a) b
    · have hClock : ∀ w : ℂ, (ctx.LA u.1)ᴴ * pauliZ * ctx.LA v.1 ≠ w • pauliZ := by
        rcases qubit_eq_zero_or_one u.1 with hu | hu <;>
          rcases qubit_eq_zero_or_one v.1 with hv | hv
        · exact (hSame (hu.trans hv.symm)).elim
        · simpa only [hu, hv] using hR01
        · simpa only [hu, hv] using hR10
        · exact (hSame (hu.trans hv.symm)).elim
      have hZ0 := (eq_tilted_cross_order_all_Z_edge_zero ctx h g hg hZero u v hHuv hClock
        (fun O' => hAllZ O' u v huv) (fun O' => hAllZ O' v u huv.symm) O).1
      exact congrFun (congrFun hZ0 a) b

/-- **100% Unconditional Regime-1 `edgeCount ≥ 2` `all_Z` Closure (ANY edge orientation — drops
`hAllSame` from Module #179! ZERO `hClockB`, ZERO `hBranch`!):** -/
theorem false_of_eq_tilted_regime1_ge2_all_Z
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (hCount2 : 2 ≤ h.edgeCount)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hAllZ : ∀ (g : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA g ∈ ctx.G → u ≠ v →
      ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v = z • pauliZ) :
    False := by
  have hInactA : ∀ g : SiteGate B, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g :=
    fun g hg => eq_tilted_regime1_all_Z_forces_inactive ctx h hR00 hR11 hR01 g hg
      (fun O u v huv => hAllZ g O u v hg huv)
  exact no_terminal_of_inactive_equatorial_ge2 h hCount2 hInactA wordLetters hWordT hWordMem

/-- **100% Unconditional Regime-1 `edgeCount = 1` Cross-Order `all_Z` Full-Cone Native PPT Closure
(ZERO `hSymAll`, ZERO `hClockB`!):** -/
theorem eq_tilted_regime1_edge1_crossOrder_all_Z_ppt
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordT : localCircuit wordLetters = ctx.T)
    (A : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hOne : h.edgeCount = 1)
    (hAllCross : ∀ i j : Bus B, h.H i j ≠ 0 → i.1 ≠ j.1)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hR01 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (hAllZ : ∀ (g : SiteGate B) (O : QMat) (u v : Bus B),
      localLiftA g ∈ ctx.G → u ≠ v →
      ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v = z • pauliZ) :
    ∀ ρ : CMatrix (Bus B) (Bus B), ρ.PosSemidef → (terminalPT ctx ρ).PosSemidef := by
  refine eq_tilted_regime1_edge1_crossOrder_ppt_of_sym ctx h wordLetters hWordMem hWordT
    A f hWeighted hOne hAllCross hR00 hR11 hR01 ?_
  intro g O u v hg huv
  have hInact : HasDiagonalMediatorOrbit g :=
    eq_tilted_regime1_all_Z_forces_inactive ctx h hR00 hR11 hR01 g hg
      (fun O' i j hij => hAllZ g O' i j hg hij)
  have hne : u ≠ v := fun eq => huv (eq ▸ h.diagonal_zero u)
  have hBvu : siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) v u = 0 := by
    ext a b; exact hInact O a b v u (Ne.symm hne)
  have hBuv : siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) u v = 0 := by
    ext a b; exact hInact O a b u v hne
  rw [hBvu, hBuv, smul_zero, smul_zero]

end Section1CrossOrderAllZ

/-! ## Section 2: Regime-1 `edgeCount = 2` Split Same-Order Non-`S`-Gate `tQ ≠ 0` Elimination -/

section Section2Edge2SplitNonSGate

private lemma qubit_diag_conj_pauliZ (U : QMat) (hU : Uᴴ * U = 1) (h01 : U 0 1 = 0)
    (h10 : U 1 0 = 0) : Uᴴ * pauliZ * U = pauliZ := by
  have h00 : (starRingEnd ℂ) (U 0 0) * U 0 0 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h10] using
      congrFun (congrFun hU 0) 0
  have h11 : (starRingEnd ℂ) (U 1 1) * U 1 1 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01] using
      congrFun (congrFun hU 1) 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, h01, h10]
  · exact h00
  · linear_combination h11

private lemma qubit_off_conj_pauliZ (U : QMat) (hU : Uᴴ * U = 1) (h00 : U 0 0 = 0)
    (h11 : U 1 1 = 0) : Uᴴ * pauliZ * U = -pauliZ := by
  have h10 : (starRingEnd ℂ) (U 1 0) * U 1 0 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00] using
      congrFun (congrFun hU 0) 0
  have h01 : (starRingEnd ℂ) (U 0 1) * U 0 1 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h11] using
      congrFun (congrFun hU 1) 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, h00, h11]
  · linear_combination h10
  · exact h01

/-- Pure `M₂(ℂ)` Choi-orthogonality classification: if four qubit unitaries `(U0, U1, S0, S1)`
satisfy the four pairwise Hilbert-Schmidt orthogonalities `Tr(U0ᴴ S0) = Tr(U1ᴴ S1) = Tr(U0ᴴ U1) =
Tr(S0ᴴ S1) = 0`, and for a nonzero `c : ℂ` satisfy
`∀ O, (U0ᴴ O U0 - U1ᴴ O U1) - (S0ᴴ O S0 - S1ᴴ O S1) = c * Tr(pauliZ * O) • pauliZ`,
then EITHER `{U0, S1}` are both diagonal and `{U1, S0}` are both off-diagonal,
OR `{U0, S1}` are both off-diagonal and `{U1, S0}` are both diagonal! -/
theorem qubit_four_unitary_Z_choi_split_dichotomy
    (U0 U1 S0 S1 : QMat)
    (hU0 : U0ᴴ * U0 = 1) (hU1 : U1ᴴ * U1 = 1) (hS0 : S0ᴴ * S0 = 1) (hS1 : S1ᴴ * S1 = 1)
    (h0S0 : (U0ᴴ * S0).trace = 0) (h1S1 : (U1ᴴ * S1).trace = 0)
    (h01 : (U0ᴴ * U1).trace = 0) (hS01 : (S0ᴴ * S1).trace = 0)
    (c : ℂ) (hc : c ≠ 0)
    (hM : ∀ O : QMat, (U0ᴴ * O * U0 - U1ᴴ * O * U1) - (S0ᴴ * O * S0 - S1ᴴ * O * S1) =
      (c * (pauliZ * O).trace) • pauliZ) :
    ((U0 0 1 = 0 ∧ U0 1 0 = 0 ∧ S1 0 1 = 0 ∧ S1 1 0 = 0 ∧
      U1 0 0 = 0 ∧ U1 1 1 = 0 ∧ S0 0 0 = 0 ∧ S0 1 1 = 0) ∨
     (U0 0 0 = 0 ∧ U0 1 1 = 0 ∧ S1 0 0 = 0 ∧ S1 1 1 = 0 ∧
      U1 0 1 = 0 ∧ U1 1 0 = 0 ∧ S0 0 1 = 0 ∧ S0 1 0 = 0)) := by
  -- Extract the exact entrywise identity from `hM (Matrix.single a b 1)`!
  have hEnt (a b x y : Qubit) :
      star (U0 a x) * U0 b y - star (U1 a x) * U1 b y -
        star (S0 a x) * S0 b y + star (S1 a x) * S1 b y =
      c * pauliZ b a * pauliZ x y := by
    have he := congrFun (congrFun (hM (Matrix.single a b (1 : ℂ))) x) y
    have hQuad (U : QMat) :
        (Uᴴ * Matrix.single a b (1 : ℂ) * U) x y = star (U a x) * U b y := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp
    have hTrZ : (pauliZ * Matrix.single a b (1 : ℂ)).trace = pauliZ b a := by
      simp only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hQuad, hTrZ] at he
    linear_combination he
  -- Helper: trace identity `∑ a x, U a x * star (V a x) = (Vᴴ * U).trace`
  have hHS (U V : QMat) : ∑ a : Qubit, ∑ x : Qubit, U a x * star (V a x) = (Vᴴ * U).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    ring
  have hTr00 : (U0ᴴ * U0).trace = 2 := by rw [hU0]; simp
  have hTr11 : (U1ᴴ * U1).trace = 2 := by rw [hU1]; simp
  have hTrS00 : (S0ᴴ * S0).trace = 2 := by rw [hS0]; simp
  have hTrS11 : (S1ᴴ * S1).trace = 2 := by rw [hS1]; simp
  have hS00 : (S0ᴴ * U0).trace = 0 := by
    have h1 := congrArg star h0S0
    have h2 : star (U0ᴴ * S0).trace = (S0ᴴ * U0).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simpa [h2] using h1
  have h10 : (U1ᴴ * U0).trace = 0 := by
    have h1 := congrArg star h01
    have h2 : star (U0ᴴ * U1).trace = (U1ᴴ * U0).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simpa [h2] using h1
  have hS11 : (S1ᴴ * U1).trace = 0 := by
    have h1 := congrArg star h1S1
    have h2 : star (U1ᴴ * S1).trace = (S1ᴴ * U1).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simpa [h2] using h1
  have hS1S0 : (S1ᴴ * S0).trace = 0 := by
    have h1 := congrArg star hS01
    have h2 : star (S0ᴴ * S1).trace = (S1ᴴ * S0).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simpa [h2] using h1
  -- Linear system for `(U0, S1)` with `α := (S1ᴴ * U0).trace`:
  let α : ℂ := (S1ᴴ * U0).trace
  have hα_star : (U0ᴴ * S1).trace = star α := by
    dsimp only [α]
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hEqU0 (b y : Qubit) :
      2 * U0 b y + α * S1 b y = c * (pauliZ b b * pauliZ y y) * U0 b y := by
    have hSum := Finset.sum_congr (show (Finset.univ : Finset Qubit) = Finset.univ from rfl)
      fun a _ => Finset.sum_congr (show (Finset.univ : Finset Qubit) = Finset.univ from rfl)
        fun x _ => congrArg (U0 a x * ·) (hEnt a b x y)
    have hL :
        (∑ a : Qubit, ∑ x : Qubit, U0 a x *
          (star (U0 a x) * U0 b y - star (U1 a x) * U1 b y -
            star (S0 a x) * S0 b y + star (S1 a x) * S1 b y)) =
        2 * U0 b y + α * S1 b y := by
      have hDist : ∀ a x : Qubit, U0 a x *
          (star (U0 a x) * U0 b y - star (U1 a x) * U1 b y -
            star (S0 a x) * S0 b y + star (S1 a x) * S1 b y) =
          (U0 a x * star (U0 a x)) * U0 b y - (U0 a x * star (U1 a x)) * U1 b y -
          (U0 a x * star (S0 a x)) * S0 b y + (U0 a x * star (S1 a x)) * S1 b y := fun a x => by ring
      simp_rw [hDist, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hHS,
        hTr00, h10, hS00]
      dsimp only [α]; ring
    have hR :
        (∑ a : Qubit, ∑ x : Qubit, U0 a x * (c * pauliZ b a * pauliZ x y)) =
        c * (pauliZ b b * pauliZ y y) * U0 b y := by
      fin_cases b <;> fin_cases y <;> simp [Fin.sum_univ_two, pauliZ] <;> ring
    rw [hL, hR] at hSum; exact hSum
  have hEqS1 (b y : Qubit) :
      star α * U0 b y + 2 * S1 b y = c * (pauliZ b b * pauliZ y y) * S1 b y := by
    have hSum := Finset.sum_congr (show (Finset.univ : Finset Qubit) = Finset.univ from rfl)
      fun a _ => Finset.sum_congr (show (Finset.univ : Finset Qubit) = Finset.univ from rfl)
        fun x _ => congrArg (S1 a x * ·) (hEnt a b x y)
    have hL :
        (∑ a : Qubit, ∑ x : Qubit, S1 a x *
          (star (U0 a x) * U0 b y - star (U1 a x) * U1 b y -
            star (S0 a x) * S0 b y + star (S1 a x) * S1 b y)) =
        star α * U0 b y + 2 * S1 b y := by
      have hDist : ∀ a x : Qubit, S1 a x *
          (star (U0 a x) * U0 b y - star (U1 a x) * U1 b y -
            star (S0 a x) * S0 b y + star (S1 a x) * S1 b y) =
          (S1 a x * star (U0 a x)) * U0 b y - (S1 a x * star (U1 a x)) * U1 b y -
          (S1 a x * star (S0 a x)) * S0 b y + (S1 a x * star (S1 a x)) * S1 b y := fun a x => by ring
      simp_rw [hDist, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hHS,
        hα_star, h1S1, hS01, hTrS11]
      ring
    have hR :
        (∑ a : Qubit, ∑ x : Qubit, S1 a x * (c * pauliZ b a * pauliZ x y)) =
        c * (pauliZ b b * pauliZ y y) * S1 b y := by
      fin_cases b <;> fin_cases y <;> simp [Fin.sum_univ_two, pauliZ] <;> ring
    rw [hL, hR] at hSum; exact hSum
  -- Linear system for `(U1, S0)` with `β := (S0ᴴ * U1).trace`:
  let β : ℂ := (S0ᴴ * U1).trace
  have hβ_star : (U1ᴴ * S0).trace = star β := by
    dsimp only [β]
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hEqU1 (b y : Qubit) :
      -(2 * U1 b y + β * S0 b y) = c * (pauliZ b b * pauliZ y y) * U1 b y := by
    have hSum := Finset.sum_congr (show (Finset.univ : Finset Qubit) = Finset.univ from rfl)
      fun a _ => Finset.sum_congr (show (Finset.univ : Finset Qubit) = Finset.univ from rfl)
        fun x _ => congrArg (U1 a x * ·) (hEnt a b x y)
    have hL :
        (∑ a : Qubit, ∑ x : Qubit, U1 a x *
          (star (U0 a x) * U0 b y - star (U1 a x) * U1 b y -
            star (S0 a x) * S0 b y + star (S1 a x) * S1 b y)) =
        -(2 * U1 b y + β * S0 b y) := by
      have hDist : ∀ a x : Qubit, U1 a x *
          (star (U0 a x) * U0 b y - star (U1 a x) * U1 b y -
            star (S0 a x) * S0 b y + star (S1 a x) * S1 b y) =
          (U1 a x * star (U0 a x)) * U0 b y - (U1 a x * star (U1 a x)) * U1 b y -
          (U1 a x * star (S0 a x)) * S0 b y + (U1 a x * star (S1 a x)) * S1 b y := fun a x => by ring
      simp_rw [hDist, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hHS,
        h01, hTr11, hS11]
      dsimp only [β]; ring
    have hR :
        (∑ a : Qubit, ∑ x : Qubit, U1 a x * (c * pauliZ b a * pauliZ x y)) =
        c * (pauliZ b b * pauliZ y y) * U1 b y := by
      fin_cases b <;> fin_cases y <;> simp [Fin.sum_univ_two, pauliZ] <;> ring
    rw [hL, hR] at hSum; exact hSum
  have hEqS0 (b y : Qubit) :
      -(star β * U1 b y + 2 * S0 b y) = c * (pauliZ b b * pauliZ y y) * S0 b y := by
    have hSum := Finset.sum_congr (show (Finset.univ : Finset Qubit) = Finset.univ from rfl)
      fun a _ => Finset.sum_congr (show (Finset.univ : Finset Qubit) = Finset.univ from rfl)
        fun x _ => congrArg (S0 a x * ·) (hEnt a b x y)
    have hL :
        (∑ a : Qubit, ∑ x : Qubit, S0 a x *
          (star (U0 a x) * U0 b y - star (U1 a x) * U1 b y -
            star (S0 a x) * S0 b y + star (S1 a x) * S1 b y)) =
        -(star β * U1 b y + 2 * S0 b y) := by
      have hDist : ∀ a x : Qubit, S0 a x *
          (star (U0 a x) * U0 b y - star (U1 a x) * U1 b y -
            star (S0 a x) * S0 b y + star (S1 a x) * S1 b y) =
          (S0 a x * star (U0 a x)) * U0 b y - (S0 a x * star (U1 a x)) * U1 b y -
          (S0 a x * star (S0 a x)) * S0 b y + (S0 a x * star (S1 a x)) * S1 b y := fun a x => by ring
      simp_rw [hDist, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hHS,
        h0S0, hβ_star, hTrS00, hS1S0]
      ring
    have hR :
        (∑ a : Qubit, ∑ x : Qubit, S0 a x * (c * pauliZ b a * pauliZ x y)) =
        c * (pauliZ b b * pauliZ y y) * S0 b y := by
      fin_cases b <;> fin_cases y <;> simp [Fin.sum_univ_two, pauliZ] <;> ring
    rw [hL, hR] at hSum; exact hSum
  -- Determinant elimination for `(U0, S1)`:
  have hDetA (b y : Qubit) :
      ((2 - c * (pauliZ b b * pauliZ y y)) ^ 2 - α * star α) * U0 b y = 0 ∧
      ((2 - c * (pauliZ b b * pauliZ y y)) ^ 2 - α * star α) * S1 b y = 0 := by
    have h1 := hEqU0 b y; have h2 := hEqS1 b y
    constructor
    · linear_combination (2 - c * (pauliZ b b * pauliZ y y)) * h1 - α * h2
    · linear_combination (2 - c * (pauliZ b b * pauliZ y y)) * h2 - star α * h1
  have hDetB (b y : Qubit) :
      ((2 + c * (pauliZ b b * pauliZ y y)) ^ 2 - β * star β) * U1 b y = 0 ∧
      ((2 + c * (pauliZ b b * pauliZ y y)) ^ 2 - β * star β) * S0 b y = 0 := by
    have h1 := hEqU1 b y; have h2 := hEqS0 b y
    constructor
    · linear_combination -(2 + c * (pauliZ b b * pauliZ y y)) * h1 + β * h2
    · linear_combination -(2 + c * (pauliZ b b * pauliZ y y)) * h2 + star β * h1
  have hSignDiag (b : Qubit) : pauliZ b b * pauliZ b b = 1 := by fin_cases b <;> simp [pauliZ]
  have hSignOff01 : pauliZ 0 0 * pauliZ 1 1 = -1 := by simp [pauliZ]
  have hSignOff10 : pauliZ 1 1 * pauliZ 0 0 = -1 := by simp [pauliZ]
  -- At most one of `(2 - c)² - |α|²` and `(2 + c)² - |α|²` can vanish since their diff is `8 c ≠ 0`!
  have hDiffA : ((2 + c) ^ 2 - α * star α) - ((2 - c) ^ 2 - α * star α) ≠ 0 := by
    have hEq : ((2 + c) ^ 2 - α * star α) - ((2 - c) ^ 2 - α * star α) = 8 * c := by ring
    rw [hEq]; exact mul_ne_zero (by norm_num) hc
  have hDiffB : ((2 + c) ^ 2 - β * star β) - ((2 - c) ^ 2 - β * star β) ≠ 0 := by
    have hEq : ((2 + c) ^ 2 - β * star β) - ((2 - c) ^ 2 - β * star β) = 8 * c := by ring
    rw [hEq]; exact mul_ne_zero (by norm_num) hc
  have hA_dich :
      (U0 0 1 = 0 ∧ U0 1 0 = 0 ∧ S1 0 1 = 0 ∧ S1 1 0 = 0) ∨
      (U0 0 0 = 0 ∧ U0 1 1 = 0 ∧ S1 0 0 = 0 ∧ S1 1 1 = 0) := by
    by_cases hp : (2 + c) ^ 2 - α * star α ≠ 0
    · left
      have h01 := hDetA 0 1; rw [hSignOff01] at h01
      have h10 := hDetA 1 0; rw [hSignOff10] at h10
      have hN : (2 - c * (-1)) ^ 2 - α * star α = (2 + c) ^ 2 - α * star α := by ring
      rw [hN] at h01 h10
      exact ⟨(mul_eq_zero.mp h01.1).resolve_left hp, (mul_eq_zero.mp h10.1).resolve_left hp,
        (mul_eq_zero.mp h01.2).resolve_left hp, (mul_eq_zero.mp h10.2).resolve_left hp⟩
    · right
      push_neg at hp
      have hm : (2 - c) ^ 2 - α * star α ≠ 0 := by
        intro h0; apply hDiffA; rw [hp, h0, sub_zero]
      have h00 := hDetA 0 0; rw [hSignDiag 0, mul_one] at h00
      have h11 := hDetA 1 1; rw [hSignDiag 1, mul_one] at h11
      exact ⟨(mul_eq_zero.mp h00.1).resolve_left hm, (mul_eq_zero.mp h11.1).resolve_left hm,
        (mul_eq_zero.mp h00.2).resolve_left hm, (mul_eq_zero.mp h11.2).resolve_left hm⟩
  have hB_dich :
      (U1 0 0 = 0 ∧ U1 1 1 = 0 ∧ S0 0 0 = 0 ∧ S0 1 1 = 0) ∨
      (U1 0 1 = 0 ∧ U1 1 0 = 0 ∧ S0 0 1 = 0 ∧ S0 1 0 = 0) := by
    by_cases hp : (2 + c) ^ 2 - β * star β ≠ 0
    · left
      have h00 := hDetB 0 0; rw [hSignDiag 0, mul_one] at h00
      have h11 := hDetB 1 1; rw [hSignDiag 1, mul_one] at h11
      exact ⟨(mul_eq_zero.mp h00.1).resolve_left hp, (mul_eq_zero.mp h11.1).resolve_left hp,
        (mul_eq_zero.mp h00.2).resolve_left hp, (mul_eq_zero.mp h11.2).resolve_left hp⟩
    · right
      push_neg at hp
      have hm : (2 - c) ^ 2 - β * star β ≠ 0 := by
        intro h0; apply hDiffB; rw [hp, h0, sub_zero]
      have h01 := hDetB 0 1; rw [hSignOff01] at h01
      have h10 := hDetB 1 0; rw [hSignOff10] at h10
      have hN : (2 + c * (-1)) ^ 2 - β * star β = (2 - c) ^ 2 - β * star β := by ring
      rw [hN] at h01 h10
      exact ⟨(mul_eq_zero.mp h01.1).resolve_left hm, (mul_eq_zero.mp h10.1).resolve_left hm,
        (mul_eq_zero.mp h01.2).resolve_left hm, (mul_eq_zero.mp h10.2).resolve_left hm⟩
  -- Rule out same-parity combinations (all 4 diagonal OR all 4 off-diagonal) using `hM pauliZ`!
  have hTrZZ : (pauliZ * pauliZ).trace = 2 := by
    simp [Matrix.trace, Fin.sum_univ_two, pauliZ]; norm_num
  rcases hA_dich with ⟨hU001, hU010, hS101, hS110⟩ | ⟨hU000, hU011, hS100, hS111⟩
  · rcases hB_dich with ⟨hU100, hU111, hS000, hS011⟩ | ⟨hU101, hU110, hS001, hS010⟩
    · exact Or.inl ⟨hU001, hU010, hS101, hS110, hU100, hU111, hS000, hS011⟩
    · exfalso
      have hZ := hM pauliZ
      rw [qubit_diag_conj_pauliZ U0 hU0 hU001 hU010, qubit_diag_conj_pauliZ U1 hU1 hU101 hU110,
        qubit_diag_conj_pauliZ S0 hS0 hS001 hS010, qubit_diag_conj_pauliZ S1 hS1 hS101 hS110,
        hTrZZ, sub_self] at hZ
      have h00 := congrFun (congrFun hZ 0) 0
      simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, mul_one] at h00
      exact mul_ne_zero hc (by norm_num) h00.symm
  · rcases hB_dich with ⟨hU100, hU111, hS000, hS011⟩ | ⟨hU101, hU110, hS001, hS010⟩
    · exfalso
      have hZ := hM pauliZ
      rw [qubit_off_conj_pauliZ U0 hU0 hU000 hU011, qubit_off_conj_pauliZ U1 hU1 hU100 hU111,
        qubit_off_conj_pauliZ S0 hS0 hS000 hS011, qubit_off_conj_pauliZ S1 hS1 hS100 hS111,
        hTrZZ, sub_self] at hZ
      have h00 := congrFun (congrFun hZ 0) 0
      simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, mul_one] at h00
      exact mul_ne_zero hc (by norm_num) h00.symm
    · exact Or.inr ⟨hU000, hU011, hS100, hS111, hU101, hU110, hS001, hS010⟩

/-- **Regime-1 / `ZeroOffPhaseA` `edgeCount = 2` Split-Transport Normal Form & Non-`S`-Gate
Elimination (ZERO `D`, ZERO `hClockB`, ZERO `hBranch`!):**
At `edgeCount = 2` (including split same-order `{e ⊆ ord 0, f ⊆ ord 1}`!), if an admitted Alice
gate `g ∈ ctx.G` satisfies `ZeroOffPhaseA` on `g, gᴴ, g * g` and splits edges `e, f` with
`tP, tQ, tR ≠ 0`, then:
1. The four transport unitaries `(U0, U1, S0, S1)` satisfy the exact diagonal/off-diagonal
   `Z`-normalizing dichotomy (`U0, S1` diagonal & `U1, S0` off-diagonal, OR vice versa),
2. The ray overlap satisfies `a0 = 0 ∨ c0 = 0` (`|w0><w0| ∈ {|v0><v0|, |v1><v1|}`, `tQ = ±tP`),
3. **`g * g` forces the 1-point `S`-gate phase:**
   - in the diagonal `(U0, S1)` branch, `(U0 1 1) ^ 2 = -((U0 0 0) ^ 2)` (i.e. `(U0 1 1 / U0 0 0)² = -1`),
   - in the off-diagonal `(U0, S1)` branch, `(U1 1 1) ^ 2 = -((U1 0 0) ^ 2)`!
In particular, **every non-`S`-gate `tQ ≠ 0` split is unconditionally impossible with ZERO `D`!** -/
theorem eq_tilted_zeroOffPhase_edge2_split_forces_S_phase
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hZeroGG : ZeroOffPhaseA ctx h (g * g))
    (e f : PhasePair h.H h.hermitian) (hef : PhasePair.comp e ≠ PhasePair.comp f)
    (P Q R : CMatrix (Bus B) (Bus B))
    (hPH : P.IsHermitian) (hPI : P * P = P)
    (hQH : Q.IsHermitian) (hQI : Q * Q = Q) (hQT : Q.trace = 2)
    (hRH : R.IsHermitian) (hRI : R * R = R) (hRT : R.trace = 2)
    (hP : gᴴ * onSite (pairProj e) * g = onSite P)
    (hQ : g * onSite (pairProj e) * gᴴ = onSite Q)
    (hR : g * onSite (pairProj f) * gᴴ = onSite R)
    (dP dQ dR : Bus B → ℝ) (tP tQ tR : ℝ)
    (htP : tP ≠ 0) (htQ : tQ ≠ 0) (htR : tR ≠ 0)
    (hPForm : P = Matrix.diagonal (fun i => (dP i : ℂ)) + (tP : ℂ) • h.H)
    (hQForm : Q = Matrix.diagonal (fun i => (dQ i : ℂ)) + (tQ : ℂ) • h.H)
    (hRForm : R = Matrix.diagonal (fun i => (dR i : ℂ)) + (tR : ℂ) • h.H) :
    ∃ (r : PairRayTransport g e e f P) (s : PairRayTransport g f e f P),
      let U0 := PairRayTransport.U0 r
      let U1 := PairRayTransport.U1 r
      let S0 := PairRayTransport.U0 s
      let S1 := PairRayTransport.U1 s
      ((U0 0 1 = 0 ∧ U0 1 0 = 0 ∧ S1 0 1 = 0 ∧ S1 1 0 = 0 ∧
        U1 0 0 = 0 ∧ U1 1 1 = 0 ∧ S0 0 0 = 0 ∧ S0 1 1 = 0 ∧
        U0 1 1 ^ 2 = -(U0 0 0 ^ 2)) ∨
       (U0 0 0 = 0 ∧ U0 1 1 = 0 ∧ S1 0 0 = 0 ∧ S1 1 1 = 0 ∧
        U1 0 1 = 0 ∧ U1 1 0 = 0 ∧ S0 0 1 = 0 ∧ S0 1 0 = 0 ∧
        U1 1 1 ^ 2 = -(U1 0 0 ^ 2))) := by
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgAH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hggMem : localLiftA (g * g) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]; exact ctx.hG_mul _ hg _ hg
  obtain ⟨r⟩ := construct_pair_ray_transport e e f hef g hgU P Q hP hQ hPH hPI hQH hQI hQT
    dP dQ tP tQ htP htQ hPForm hQForm
  obtain ⟨s⟩ := construct_pair_ray_transport f e f hef g hgU P R hP hR hPH hPI hRH hRI hRT
    dP dR tP tR htP htR hPForm hRForm
  let U0 := PairRayTransport.U0 r
  let U1 := PairRayTransport.U1 r
  let S0 := PairRayTransport.U0 s
  let S1 := PairRayTransport.U1 s
  have hU0 : U0ᴴ * U0 = 1 := PairRayTransport.u0 r
  have hU1 : U1ᴴ * U1 = 1 := PairRayTransport.u1 r
  have hS0 : S0ᴴ * S0 = 1 := PairRayTransport.u0 s
  have hS1 : S1ᴴ * S1 = 1 := PairRayTransport.u1 s
  have hRayMul (a b c : Bus B → ℂ) (hb : ∑ k, star (b k) * b k = 1) :
      rayOuter a b * rayOuter b c = rayOuter a c := by
    ext x y
    simp only [rayOuter, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    calc (∑ k : Bus B, a x * star (b k) * (b k * star (c y)))
        = a x * (∑ k : Bus B, star (b k) * b k) * star (c y) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = a x * star (c y) := by rw [hb, mul_one]
  have hv1supp_of (a : PhasePair h.H h.hermitian) (v : Bus B → ℂ)
      (hIn : rayOuter v v = pairProj a * (1 - P)) :
      ∀ k, k ∉ compSet h.H h.hermitian (PhasePair.comp a) → v k = 0 := by
    intro k hk
    have hkk := congrFun (congrFun hIn k) k
    simp only [rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, pairProj, busProj, mediatorSupportProj,
      Matrix.diagonal_mul, hk, ↓reduceIte, zero_mul] at hkk
    by_contra hne
    exact mul_ne_zero hne (star_ne_zero.mpr hne) hkk
  have hv1supp_r := hv1supp_of e _ (PairRayTransport.in1 r)
  have hv1supp_s := hv1supp_of f _ (PairRayTransport.in1 s)
  have hw1ne_of (a : PhasePair h.H h.hermitian) (M0 : CMatrix (Bus B) (Bus B))
      (d0' : Bus B → ℝ) (t0 : ℝ) (ht0 : t0 ≠ 0)
      (hM0 : g * onSite (pairProj a) * gᴴ = onSite M0)
      (hM0Form : M0 = Matrix.diagonal (fun i => (d0' i : ℂ)) + (t0 : ℂ) • h.H)
      (x : PairRayTransport g a e f P) :
      PairRayTransport.w1 x (PhasePair.u f) ≠ 0 := by
    have hSum : onSite (pairProj a) =
        onSite (rayOuter (PairRayTransport.v0 x) (PairRayTransport.v0 x)) +
        onSite (rayOuter (PairRayTransport.v1 x) (PairRayTransport.v1 x)) := by
      simp only [onSite, ← Matrix.kronecker_add]; congr 1
      rw [PairRayTransport.in0 x, PairRayTransport.in1 x, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    have hT (v w : Bus B → ℂ) (U : QMat) (hUL : Uᴴ * U = 1) (hv : ∑ k, star (v k) * v k = 1)
        (hG : g * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v) :
        (U ⊗ₖ rayOuter w v) * gᴴ = onSite (rayOuter w w) := by
      have h1' : (U ⊗ₖ rayOuter w v) * (Uᴴ ⊗ₖ rayOuter v w) = onSite (rayOuter w w) := by
        simp only [onSite, ← Matrix.mul_kronecker_mul, mul_eq_one_comm.mp hUL, hRayMul w v w hv]
      have h2' : onSite (rayOuter v v) * gᴴ = Uᴴ ⊗ₖ rayOuter v w := by
        have hAdj := congrArg Matrix.conjTranspose hG
        have hRv : (rayOuter v v)ᴴ = rayOuter v v := by
          ext i j; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
        have hRwv : (rayOuter w v)ᴴ = rayOuter v w := by
          ext i j; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
        simpa [onSite, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, hRv, hRwv] using hAdj
      calc (U ⊗ₖ rayOuter w v) * gᴴ
          = (U ⊗ₖ rayOuter w v) * (onSite (rayOuter v v) * gᴴ) := by
            rw [← Matrix.mul_assoc]; congr 1
            simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hRayMul w v v hv]
        _ = onSite (rayOuter w w) := by rw [h2', h1']
    have hMexp : M0 =
        rayOuter (PairRayTransport.w0 x) (PairRayTransport.w0 x) +
        rayOuter (PairRayTransport.w1 x) (PairRayTransport.w1 x) := by
      apply kron_one_left_injective
      change onSite M0 = onSite _
      rw [← hM0, hSum, Matrix.mul_add, Matrix.add_mul, PairRayTransport.gate0 x,
        PairRayTransport.gate1 x,
        hT _ _ _ (PairRayTransport.u0 x) (PairRayTransport.nv0 x) (PairRayTransport.gate0 x),
        hT _ _ _ (PairRayTransport.u1 x) (PairRayTransport.nv1 x) (PairRayTransport.gate1 x)]
      simp only [onSite, Matrix.kronecker_add]
    have huf_not_e : PhasePair.u f ∉ compSet h.H h.hermitian (PhasePair.comp e) := by
      intro hmem
      have hfmem : PhasePair.u f ∈ compSet h.H h.hermitian (PhasePair.comp f) := by
        rw [PhasePair.vertices f]; simp
      exact hef (compSet_eq_of_mem h.hermitian _ _ _ hmem hfmem)
    have he := congrFun (congrFun hMexp (PhasePair.u f)) (PhasePair.v f)
    rw [hM0Form] at he
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct f), zero_add,
      Matrix.smul_apply, smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
      PairRayTransport.w0supp x _ huf_not_e, zero_mul] at he
    intro hz
    rw [hz, zero_mul] at he
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) (PhasePair.edge f) he
  have hw1ne_r := hw1ne_of e Q dQ tQ htQ hQ hQForm r
  have hw1ne_s := hw1ne_of f R dR tR htR hR hRForm s
  -- Step 1: Four pairwise Hilbert-Schmidt orthogonalities `Tr(U0ᴴ S0) = Tr(U1ᴴ S1) = Tr(U0ᴴ U1) = Tr(S0ᴴ S1) = 0`!
  let ρ := reducedA_r3 ctx.ω.matrix
  have hρ : ρ.PosSemidef := partialTraceRight_posSemidef ctx.ω.positive
  have hρT : ρ.trace = 1 := by
    change Matrix.trace (partialTraceRight ctx.ω.matrix) = 1
    rw [← Matrix.one_mul (partialTraceRight ctx.ω.matrix), trace_mul_partialTraceRight,
      Matrix.one_kronecker_one, Matrix.one_mul, ctx.ω.trace_one]
  have hUnitProd (A B : QMat) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
      (Aᴴ * B)ᴴ * (Aᴴ * B) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A Aᴴ, mul_eq_one_comm.mp hA, Matrix.one_mul, hB]
  have h0S0 : (U0ᴴ * S0).trace = 0 := by
    have hX := cross_component_rays_in_shadow ctx h.H h.hermitian h.kernel (PhasePair.comp f)
      (PhasePair.comp e) hef.symm (PairRayTransport.v0 s) (PairRayTransport.v0 r)
      (PairRayTransport.v0supp s) (PairRayTransport.v0supp r)
    have hT := crossed_rays_force_population_trace_zero ctx g hg
      (PairRayTransport.v0 s) (PairRayTransport.v0 r) (PairRayTransport.w0 s) (PairRayTransport.w0 r)
      (PairRayTransport.nv0 s) (PairRayTransport.nv0 r) S0 U0
      (PairRayTransport.gate0 s) (PairRayTransport.gate0 r) hX (PhasePair.u e)
      (PairRayTransport.w0ne s) (PairRayTransport.w0ne r)
    exact unitary_qubit_trace_zero_of_weighted_trace_zero ρ (U0ᴴ * S0) hρ.isHermitian hρT
      (hUnitProd U0 S0 hU0 hS0) hT
  have h1S1 : (U1ᴴ * S1).trace = 0 := by
    have hX := cross_component_rays_in_shadow ctx h.H h.hermitian h.kernel (PhasePair.comp f)
      (PhasePair.comp e) hef.symm (PairRayTransport.v1 s) (PairRayTransport.v1 r)
      hv1supp_s hv1supp_r
    have hT := crossed_rays_force_population_trace_zero ctx g hg
      (PairRayTransport.v1 s) (PairRayTransport.v1 r) (PairRayTransport.w1 s) (PairRayTransport.w1 r)
      (PairRayTransport.nv1 s) (PairRayTransport.nv1 r) S1 U1
      (PairRayTransport.gate1 s) (PairRayTransport.gate1 r) hX (PhasePair.u f)
      hw1ne_s hw1ne_r
    exact unitary_qubit_trace_zero_of_weighted_trace_zero ρ (U1ᴴ * S1) hρ.isHermitian hρT
      (hUnitProd U1 S1 hU1 hS1) hT
  -- Adjoint gate equations for `gᴴ`:
  have hGateAdj (v w : Bus B → ℂ) (U : QMat) (hUL : Uᴴ * U = 1)
      (hv : ∑ k, star (v k) * v k = 1)
      (hG : g * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v) :
      gᴴ * onSite (rayOuter w w) = Uᴴ ⊗ₖ rayOuter v w := by
    have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
    have h1 := congrArg (fun M => gᴴ * M * (Uᴴ ⊗ₖ rayOuter v w)) hG
    have hLHS : gᴴ * (g * onSite (rayOuter v v)) * (Uᴴ ⊗ₖ rayOuter v w) = Uᴴ ⊗ₖ rayOuter v w := by
      rw [← Matrix.mul_assoc gᴴ g, hgU, Matrix.one_mul]
      simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hRayMul v v w hv]
    have hRHS : gᴴ * (U ⊗ₖ rayOuter w v) * (Uᴴ ⊗ₖ rayOuter v w) = gᴴ * onSite (rayOuter w w) := by
      rw [Matrix.mul_assoc]
      simp only [onSite, ← Matrix.mul_kronecker_mul, hUR, hRayMul w v w hv]
    exact hRHS.symm.trans (h1.symm.trans hLHS)
  have hGateAdj_r0 := hGateAdj (PairRayTransport.v0 r) (PairRayTransport.w0 r) U0 hU0
    (PairRayTransport.nv0 r) (PairRayTransport.gate0 r)
  have hGateAdj_r1 := hGateAdj (PairRayTransport.v1 r) (PairRayTransport.w1 r) U1 hU1
    (PairRayTransport.nv1 r) (PairRayTransport.gate1 r)
  have hGateAdj_s0 := hGateAdj (PairRayTransport.v0 s) (PairRayTransport.w0 s) S0 hS0
    (PairRayTransport.nv0 s) (PairRayTransport.gate0 s)
  have hGateAdj_s1 := hGateAdj (PairRayTransport.v1 s) (PairRayTransport.w1 s) S1 hS1
    (PairRayTransport.nv1 s) (PairRayTransport.gate1 s)
  have hv_ne_of_in (a : PhasePair h.H h.hermitian) (v : Bus B → ℂ)
      (hIn : rayOuter v v = pairProj a * P ∨ rayOuter v v = pairProj a * (1 - P)) :
      v (PhasePair.u a) ≠ 0 := by
    have huMem : PhasePair.u a ∈ compSet h.H h.hermitian (PhasePair.comp a) := by
      rw [PhasePair.vertices a]; simp
    rcases hIn with hIn | hIn
    · have he := congrFun (congrFun hIn (PhasePair.u a)) (PhasePair.v a)
      have hR' : (pairProj a * P) (PhasePair.u a) (PhasePair.v a) =
          (tP : ℂ) * h.H (PhasePair.u a) (PhasePair.v a) := by
        simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, huMem, ↓reduceIte,
          one_mul, hPForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct a),
          zero_add, Matrix.smul_apply, smul_eq_mul]
      rw [hR'] at he; intro h0
      have hL0 : rayOuter v v (PhasePair.u a) (PhasePair.v a) = 0 := by
        simp [rayOuter, Matrix.vecMulVec_apply, h0]
      rw [hL0] at he
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr htP) (PhasePair.edge a) he.symm
    · have he := congrFun (congrFun hIn (PhasePair.u a)) (PhasePair.v a)
      have hR' : (pairProj a * (1 - P)) (PhasePair.u a) (PhasePair.v a) =
          -((tP : ℂ) * h.H (PhasePair.u a) (PhasePair.v a)) := by
        simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, huMem, ↓reduceIte,
          one_mul, Matrix.sub_apply, Matrix.one_apply_ne (PhasePair.distinct a), zero_sub,
          hPForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct a),
          zero_add, Matrix.smul_apply, smul_eq_mul]
      rw [hR'] at he; intro h0
      have hL0 : rayOuter v v (PhasePair.u a) (PhasePair.v a) = 0 := by
        simp [rayOuter, Matrix.vecMulVec_apply, h0]
      rw [hL0] at he
      exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr htP) (PhasePair.edge a)) he.symm
  have h01 : (U0ᴴ * U1).trace = 0 := by
    have hX := cross_component_rays_in_shadow ctx h.H h.hermitian h.kernel (PhasePair.comp f)
      (PhasePair.comp e) hef.symm (PairRayTransport.w1 r) (PairRayTransport.w0 r)
      (PairRayTransport.w1supp r) (PairRayTransport.w0supp r)
    have hT := crossed_rays_force_population_trace_zero ctx gᴴ hgAH
      (PairRayTransport.w1 r) (PairRayTransport.w0 r) (PairRayTransport.v1 r) (PairRayTransport.v0 r)
      (PairRayTransport.nw1 r) (PairRayTransport.nw0 r) U1ᴴ U0ᴴ
      hGateAdj_r1 hGateAdj_r0 hX (PhasePair.u e)
      (hv_ne_of_in e _ (Or.inr (PairRayTransport.in1 r)))
      (hv_ne_of_in e _ (Or.inl (PairRayTransport.in0 r)))
    have hEqU : U0ᴴᴴ * U1ᴴ = (U1 * U0ᴴ)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hZ := unitary_qubit_trace_zero_of_weighted_trace_zero ρ (U0ᴴᴴ * U1ᴴ) hρ.isHermitian hρT
      (hUnitProd U0ᴴ U1ᴴ (by simpa [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mp hU0)
        (by simpa [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mp hU1)) hT
    rw [Matrix.conjTranspose_conjTranspose] at hZ
    have hTr : (U0ᴴ * U1).trace = star (U0 * U1ᴴ).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.trace_mul_comm]
    rw [hTr, hZ, star_zero]
  have hS01 : (S0ᴴ * S1).trace = 0 := by
    have hX := cross_component_rays_in_shadow ctx h.H h.hermitian h.kernel (PhasePair.comp f)
      (PhasePair.comp e) hef.symm (PairRayTransport.w1 s) (PairRayTransport.w0 s)
      (PairRayTransport.w1supp s) (PairRayTransport.w0supp s)
    have hT := crossed_rays_force_population_trace_zero ctx gᴴ hgAH
      (PairRayTransport.w1 s) (PairRayTransport.w0 s) (PairRayTransport.v1 s) (PairRayTransport.v0 s)
      (PairRayTransport.nw1 s) (PairRayTransport.nw0 s) S1ᴴ S0ᴴ
      hGateAdj_s1 hGateAdj_s0 hX (PhasePair.u f)
      (hv_ne_of_in f _ (Or.inr (PairRayTransport.in1 s)))
      (hv_ne_of_in f _ (Or.inl (PairRayTransport.in0 s)))
    have hZ := unitary_qubit_trace_zero_of_weighted_trace_zero ρ (S0ᴴᴴ * S1ᴴ) hρ.isHermitian hρT
      (hUnitProd S0ᴴ S1ᴴ (by simpa [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mp hS0)
        (by simpa [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mp hS1)) hT
    rw [Matrix.conjTranspose_conjTranspose] at hZ
    have hTr : (S0ᴴ * S1).trace = star (S0 * S1ᴴ).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.trace_mul_comm]
    rw [hTr, hZ, star_zero]
  -- Step 2: `hAnn(g, X_diff)` gives `M(O) ∈ ℂ • Z` and `hAnn(gᴴ, X_diff)` gives `M*(O) ∈ ℂ • Z`!
  let M (O : QMat) : QMat := (U0ᴴ * O * U0 - U1ᴴ * O * U1) - (S0ᴴ * O * S0 - S1ᴴ * O * S1)
  let Mstar (O : QMat) : QMat := (U0 * O * U0ᴴ - U1 * O * U1ᴴ) - (S0 * O * S0ᴴ - S1 * O * S1ᴴ)
  have hM_in_Z (O : QMat) : ∃ z : ℂ, M O = z • pauliZ := by
    obtain ⟨C, hC⟩ := eq_tilted_localA_offDiagonal_phase_mod_Z ctx h g hg O
    obtain ⟨ze, hze⟩ := hC (PhasePair.u e) (PhasePair.v e) (PhasePair.distinct e)
    obtain ⟨zf, hzf⟩ := hC (PhasePair.u f) (PhasePair.v f) (PhasePair.distinct f)
    have hPo (a : PhasePair h.H h.hermitian) :
        P (PhasePair.u a) (PhasePair.v a) = (tP : ℂ) * h.H (PhasePair.u a) (PhasePair.v a) := by
      rw [hPForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct a), zero_add,
        Matrix.smul_apply, smul_eq_mul]
    have hre := pair_ray_matter_block e e f hef g P r O
    have hsf := pair_ray_matter_block f e f hef g P s O
    rw [hPo e] at hre; rw [hPo f] at hsf
    have hNz : (tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) * h.H (PhasePair.u f) (PhasePair.v f) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr htP) (PhasePair.edge e)) (PhasePair.edge f)
    refine ⟨(h.H (PhasePair.u f) (PhasePair.v f) * ze - h.H (PhasePair.u e) (PhasePair.v e) * zf) /
      ((tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) * h.H (PhasePair.u f) (PhasePair.v f)), ?_⟩
    ext a b
    have hre' := congrFun (congrFun hre a) b
    have hsf' := congrFun (congrFun hsf a) b
    have hze' := congrFun (congrFun hze a) b
    have hzf' := congrFun (congrFun hzf a) b
    simp only [siteBlock, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hre' hsf' hze' hzf'
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hScale :
        ((tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) * h.H (PhasePair.u f) (PhasePair.v f)) *
          (((U0ᴴ * O * U0) a b - (U1ᴴ * O * U1) a b) - ((S0ᴴ * O * S0) a b - (S1ᴴ * O * S1) a b)) =
        (h.H (PhasePair.u f) (PhasePair.v f) * ze - h.H (PhasePair.u e) (PhasePair.v e) * zf) * pauliZ a b := by
      linear_combination h.H (PhasePair.u f) (PhasePair.v f) * (hze' - hre') -
        h.H (PhasePair.u e) (PhasePair.v e) * (hzf' - hsf')
    exact mul_left_cancel₀ hNz (by rw [hScale, ← mul_assoc, mul_div_cancel₀ _ hNz])
  -- Compute `(g * (O ⊗ 1) * gᴴ)` on `e` and `f` directly from `hGateAdj` to get `Mstar O ∈ ℂ • Z`!
  have hAdjBlock_e (O : QMat) :
      siteBlock (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (PhasePair.u e) (PhasePair.v e) =
      ((tQ : ℂ) * h.H (PhasePair.u e) (PhasePair.v e)) • (U0 * O * U0ᴴ - S0 * O * S0ᴴ) := by
    -- `w0, w0'` are orthonormal on `e` with `|w0><w0| = pairProj e * Q` and `|w0'><w0'| = pairProj e * (1 - Q)`!
    have hIn0 : rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) = pairProj e * Q := by
      have h1 := congrArg (fun M => onSite (pairProj e) * M) hQ
      -- Use `pairProj e = |v0><v0| + |v1><v1|` and `g * |v0><v0| = U0 ⊗ |w0><v0|` directly!
      -- Even simpler: compute `siteBlock (g * (O ⊗ 1) * gᴴ) (u e) (v e)` from
      -- `gᴴ * onSite (pairProj e) = U0ᴴ ⊗ |v0><w0| + S0ᴴ ⊗ |u0><w0'|`!
      -- Wait: `w0 r` and `w0 s` span `e`, so `pairProj e = rayOuter (w0 r) (w0 r) + rayOuter (w0 s) (w0 s)`!
      -- Let's verify `Q * pairProj e = rayOuter (w0 r) (w0 r)`:
      have hQ0 : onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) =
          onSite (pairProj e) * onSite Q := by
        have hG0 := PairRayTransport.gate0 r
        have hG1 := PairRayTransport.gate1 r
        have hSum : onSite (pairProj e) =
            onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r)) +
            onSite (rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r)) := by
          simp only [onSite, ← Matrix.kronecker_add]
          congr 1
          rw [PairRayTransport.in0 r, PairRayTransport.in1 r, ← Matrix.mul_add, add_sub_cancel,
            Matrix.mul_one]
        have hQexp : onSite Q =
            onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) +
            onSite (rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r)) := by
          rw [← hQ, hSum, Matrix.mul_add, Matrix.add_mul, hG0, hG1]
          have hT (v w : Bus B → ℂ) (U : QMat) (hUL : Uᴴ * U = 1) (hv : ∑ k, star (v k) * v k = 1)
              (hG : g * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v) :
              (U ⊗ₖ rayOuter w v) * gᴴ = onSite (rayOuter w w) := by
            have h1' : (U ⊗ₖ rayOuter w v) * (Uᴴ ⊗ₖ rayOuter v w) = onSite (rayOuter w w) := by
              simp only [onSite, ← Matrix.mul_kronecker_mul, mul_eq_one_comm.mp hUL, hRayMul w v w hv]
            have h2' : onSite (rayOuter v v) * gᴴ = Uᴴ ⊗ₖ rayOuter v w := by
              have hAdj := congrArg Matrix.conjTranspose hG
              have hRv : (rayOuter v v)ᴴ = rayOuter v v := by
                ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
              have hRwv : (rayOuter w v)ᴴ = rayOuter v w := by
                ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
              simpa [onSite, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
                Matrix.conjTranspose_one, hRv, hRwv] using hAdj
            calc (U ⊗ₖ rayOuter w v) * gᴴ
                = (U ⊗ₖ rayOuter w v) * (onSite (rayOuter v v) * gᴴ) := by
                  rw [← Matrix.mul_assoc]; congr 1
                  simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hRayMul w v v hv]
              _ = onSite (rayOuter w w) := by rw [h2', h1']
          rw [hT _ _ _ hU0 (PairRayTransport.nv0 r) hG0, hT _ _ _ hU1 (PairRayTransport.nv1 r) hG1]
        rw [hQexp, Matrix.mul_add]
        have hP0 : onSite (pairProj e) * onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) =
            onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) := by
          simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          congr 1; ext x y
          simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter,
            Matrix.vecMulVec_apply]
          by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e)
          · simp [hx]
          · simp [hx, PairRayTransport.w0supp r x hx]
        have hP1 : onSite (pairProj e) * onSite (rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r)) = 0 := by
          simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          have hZ : pairProj e * rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) = 0 := by
            ext x y
            simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter,
              Matrix.vecMulVec_apply, Matrix.zero_apply]
            by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e)
            · have hNot : x ∉ compSet h.H h.hermitian (PhasePair.comp f) := by
                intro hxf
                exact hef (compSet_eq_of_mem h.hermitian _ _ x hx hxf)
              simp [hx, PairRayTransport.w1supp r x hNot]
            · simp [hx]
          rw [hZ, Matrix.kronecker_zero]
        rw [hP0, hP1, add_zero]
      have hEq : onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) = onSite (pairProj e * Q) := by
        simpa only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using hQ0
      exact kron_one_left_injective hEq
    -- Similarly `|w0 s><w0 s| = pairProj e * (1 - Q)`:
    have hIn1 : rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s) = pairProj e * (1 - Q) := by
      -- Since `w0 r` and `w0 s` are orthogonal unit vectors supported on `e` (which has card 2!):
      have hDisj : rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) *
          rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s) = 0 := by
        have hOrth : onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) *
            onSite (rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s)) = 0 := by
          have h1 : onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) =
              onSite (pairProj e) * onSite Q := by
            simpa only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul] using
              congrArg onSite hIn0
          -- `g * onSite(pairProj f) * gᴴ = onSite R` and `Q * R = 0` since `pairProj e * pairProj f = 0`!
          have hQR : Q * R = 0 := by
            have hPEF : pairProj e * pairProj f = 0 := by
              ext x y
              simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul_diagonal,
                Matrix.diagonal_apply, Matrix.zero_apply]
              by_cases hxy : x = y
              · subst hxy
                by_cases hxe : x ∈ compSet h.H h.hermitian (PhasePair.comp e)
                · have hxf : x ∉ compSet h.H h.hermitian (PhasePair.comp f) := fun hf =>
                    hef (compSet_eq_of_mem h.hermitian _ _ x hxe hf)
                  simp [hxe, hxf]
                · simp [hxe]
              · simp [hxy]
            have hM0 : onSite Q * onSite R = 0 := by
              rw [← hQ, ← hR]
              calc (g * onSite (pairProj e) * gᴴ) * (g * onSite (pairProj f) * gᴴ)
                  = g * onSite (pairProj e) * (gᴴ * g) * onSite (pairProj f) * gᴴ := by
                    simp only [Matrix.mul_assoc]
                _ = g * (onSite (pairProj e) * onSite (pairProj f)) * gᴴ := by
                    rw [hgU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                _ = 0 := by
                    simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPEF,
                      Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]
            exact kron_one_left_injective (by simpa only [onSite, ← Matrix.mul_kronecker_mul,
              Matrix.one_mul, Matrix.kronecker_zero] using hM0)
          -- Also `rayOuter (w0 s) (w0 s) = pairProj e * R`!
          have hS0_in : onSite (rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s)) =
              onSite (pairProj e) * onSite R := by
            have hSum : onSite (pairProj f) =
                onSite (rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s)) +
                onSite (rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s)) := by
              simp only [onSite, ← Matrix.kronecker_add]; congr 1
              rw [PairRayTransport.in0 s, PairRayTransport.in1 s, ← Matrix.mul_add, add_sub_cancel,
                Matrix.mul_one]
            have hRexp : onSite R =
                onSite (rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s)) +
                onSite (rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s)) := by
              rw [← hR, hSum, Matrix.mul_add, Matrix.add_mul, PairRayTransport.gate0 s,
                PairRayTransport.gate1 s]
              have hT (v w : Bus B → ℂ) (U : QMat) (hUL : Uᴴ * U = 1) (hv : ∑ k, star (v k) * v k = 1)
                  (hG : g * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v) :
                  (U ⊗ₖ rayOuter w v) * gᴴ = onSite (rayOuter w w) := by
                have h1' : (U ⊗ₖ rayOuter w v) * (Uᴴ ⊗ₖ rayOuter v w) = onSite (rayOuter w w) := by
                  simp only [onSite, ← Matrix.mul_kronecker_mul, mul_eq_one_comm.mp hUL, hRayMul w v w hv]
                have h2' : onSite (rayOuter v v) * gᴴ = Uᴴ ⊗ₖ rayOuter v w := by
                  have hAdj := congrArg Matrix.conjTranspose hG
                  have hRv : (rayOuter v v)ᴴ = rayOuter v v := by
                    ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
                  have hRwv : (rayOuter w v)ᴴ = rayOuter v w := by
                    ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
                  simpa [onSite, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
                    Matrix.conjTranspose_one, hRv, hRwv] using hAdj
                calc (U ⊗ₖ rayOuter w v) * gᴴ
                    = (U ⊗ₖ rayOuter w v) * (onSite (rayOuter v v) * gᴴ) := by
                      rw [← Matrix.mul_assoc]; congr 1
                      simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hRayMul w v v hv]
                  _ = onSite (rayOuter w w) := by rw [h2', h1']
              rw [hT _ _ _ hS0 (PairRayTransport.nv0 s) (PairRayTransport.gate0 s),
                hT _ _ _ hS1 (PairRayTransport.nv1 s) (PairRayTransport.gate1 s)]
            rw [hRexp, Matrix.mul_add]
            have hP0 : onSite (pairProj e) * onSite (rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s)) =
                onSite (rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s)) := by
              simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext x y
              simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter, Matrix.vecMulVec_apply]
              by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e)
              · simp [hx]
              · simp [hx, PairRayTransport.w0supp s x hx]
            have hP1 : onSite (pairProj e) * onSite (rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s)) = 0 := by
              simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
              have hZ : pairProj e * rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s) = 0 := by
                ext x y
                simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter,
                  Matrix.vecMulVec_apply, Matrix.zero_apply]
                by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e)
                · have hNot : x ∉ compSet h.H h.hermitian (PhasePair.comp f) := fun hxf =>
                    hef (compSet_eq_of_mem h.hermitian _ _ x hx hxf)
                  simp [hx, PairRayTransport.w1supp s x hNot]
                · simp [hx]
              rw [hZ, Matrix.kronecker_zero]
            rw [hP0, hP1, add_zero]
          rw [h1, hS0_in]
          -- `Q` commutes with `pairProj e` (since `Q = diag + tQ • H` is block-diagonal on components!)
          have hComm : Q * pairProj e = pairProj e * Q := by
            ext x y
            simp only [pairProj, busProj, mediatorSupportProj, Matrix.mul_diagonal, Matrix.diagonal_mul,
              hQForm, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
            by_cases hxy : x = y
            · subst hxy; by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e) <;> simp [hx]
            · simp only [if_neg hxy, zero_add]
              by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e) <;>
                by_cases hy : y ∈ compSet h.H h.hermitian (PhasePair.comp e)
              · simp [hx, hy]
              · have h0 : h.H x y = 0 := by
                  by_contra hneH
                  exact hy (compSet_edge_mem h.hermitian _ x y hx hneH)
                simp [hx, hy, h0]
              · have h0 : h.H x y = 0 := by
                  by_contra hneH
                  have hHyx : h.H y x ≠ 0 := by
                    have hEq : h.H y x = star (h.H x y) := by
                      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq y) x).symm
                    rw [hEq]; exact star_ne_zero.mpr hneH
                  exact hx (compSet_edge_mem h.hermitian _ y x hy hHyx)
                simp [hx, hy, h0]
              · simp [hx, hy]
          simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          have h0 : pairProj e * Q * (pairProj e * R) = 0 := by
            calc pairProj e * Q * (pairProj e * R)
                = pairProj e * (Q * pairProj e) * R := by simp only [Matrix.mul_assoc]
              _ = pairProj e * (pairProj e * Q) * R := by rw [hComm]
              _ = pairProj e * pairProj e * (Q * R) := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hQR, Matrix.mul_zero]
          rw [h0, Matrix.kronecker_zero]
        exact kron_one_left_injective (by simpa only [onSite, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.kronecker_zero] using hOrth)
      -- Since `w0 r, w0 s` are orthogonal unit vectors on the 2-element set `{u e, v e}`,
      -- `|w0 r><w0 r| + |w0 s><w0 s| = pairProj e`!
      have hSumW : rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) +
          rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s) = pairProj e := by
        have hOrthInn : ∑ k : Bus B, star (PairRayTransport.w0 r k) * PairRayTransport.w0 s k = 0 := by
          have hE := congrFun (congrFun hDisj (PhasePair.u e)) (PhasePair.u e)
          simp only [rayOuter, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
            Matrix.zero_apply] at hE
          have hFact : (∑ k : Bus B, PairRayTransport.w0 r (PhasePair.u e) *
              star (PairRayTransport.w0 r k) * (PairRayTransport.w0 s k *
                star (PairRayTransport.w0 s (PhasePair.u e)))) =
              PairRayTransport.w0 r (PhasePair.u e) *
                (∑ k : Bus B, star (PairRayTransport.w0 r k) * PairRayTransport.w0 s k) *
                star (PairRayTransport.w0 s (PhasePair.u e)) := by
            rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hFact] at hE
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hE).resolve_right
            (star_ne_zero.mpr (PairRayTransport.w0ne s)))).resolve_left (PairRayTransport.w0ne r)
        -- 2D orthonormal basis completeness on `{u e, v e}`:
        let au := PairRayTransport.w0 r (PhasePair.u e)
        let av := PairRayTransport.w0 r (PhasePair.v e)
        let bu := PairRayTransport.w0 s (PhasePair.u e)
        let bv := PairRayTransport.w0 s (PhasePair.v e)
        have hSum2 (f0 : Bus B → ℂ) (hf0 : ∀ k, k ∉ compSet h.H h.hermitian (PhasePair.comp e) → f0 k = 0) :
            ∑ k : Bus B, f0 k = f0 (PhasePair.u e) + f0 (PhasePair.v e) := by
          rw [← Finset.sum_subset (Finset.subset_univ (compSet h.H h.hermitian (PhasePair.comp e)))
            (fun k _ hk => hf0 k hk), PhasePair.vertices e,
            Finset.sum_pair (PhasePair.distinct e)]
        have hNa : star au * au + star av * av = 1 := by
          have := PairRayTransport.nw0 r
          rw [hSum2 _ (fun k hk => by simp [PairRayTransport.w0supp r k hk])] at this
          exact this
        have hNb : star bu * bu + star bv * bv = 1 := by
          have := PairRayTransport.nw0 s
          rw [hSum2 _ (fun k hk => by simp [PairRayTransport.w0supp s k hk])] at this
          exact this
        have hOab : star au * bu + star av * bv = 0 := by
          rw [hSum2 _ (fun k hk => by simp [PairRayTransport.w0supp r k hk])] at hOrthInn
          exact hOrthInn
        -- Explicit 2×2 unitary row-orthonormality from column-orthonormality:
        let W2 : QMat := !![au, bu; av, bv]
        have hWL : W2ᴴ * W2 = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [W2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
          · exact hNa
          · exact hOab
          · have := congrArg star hOab
            simpa [mul_comm] using this
          · exact hNb
        have hWR : W2 * W2ᴴ = 1 := mul_eq_one_comm.mp hWL
        have hRow00 : au * star au + bu * star bu = 1 := by
          simpa [W2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
            congrFun (congrFun hWR 0) 0
        have hRow01 : au * star av + bu * star bv = 0 := by
          simpa [W2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
            congrFun (congrFun hWR 0) 1
        have hRow10 : av * star au + bv * star bu = 0 := by
          simpa [W2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
            congrFun (congrFun hWR 1) 0
        have hRow11 : av * star av + bv * star bv = 1 := by
          simpa [W2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
            congrFun (congrFun hWR 1) 1
        ext x y
        simp only [Matrix.add_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
          pairProj, busProj, mediatorSupportProj, Matrix.diagonal_apply]
        by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e)
        · by_cases hy : y ∈ compSet h.H h.hermitian (PhasePair.comp e)
          · rw [PhasePair.vertices e] at hx hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · simpa [PhasePair.vertices e] using hRow00
            · simpa [PhasePair.distinct e] using hRow01
            · simpa [(PhasePair.distinct e).symm] using hRow10
            · simpa [PhasePair.vertices e] using hRow11
          · simp [PairRayTransport.w0supp r y hy, PairRayTransport.w0supp s y hy,
              show x ≠ y from fun eq => hy (eq ▸ hx)]
        · simp [PairRayTransport.w0supp r x hx, PairRayTransport.w0supp s x hx, hx]
      calc rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s)
          = pairProj e - rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) :=
            eq_sub_of_add_eq' hSumW
        _ = pairProj e - pairProj e * Q := by rw [hIn0]
        _ = pairProj e * (1 - Q) := by rw [Matrix.mul_sub, Matrix.mul_one]
    -- Now compute `onSite (pairProj e) * (g * (O ⊗ 1) * gᴴ) * onSite (pairProj e)` directly!
    have hProjE : onSite (pairProj e) =
        onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) +
        onSite (rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s)) := by
      simp only [onSite, ← Matrix.kronecker_add]; congr 1
      rw [hIn0, hIn1, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    have hProd (v w : Bus B → ℂ) (U : QMat) (hUL : Uᴴ * U = 1) (hv : ∑ k, star (v k) * v k = 1)
        (hG : gᴴ * onSite (rayOuter w w) = Uᴴ ⊗ₖ rayOuter v w) :
        onSite (rayOuter w w) * g = U ⊗ₖ rayOuter w v := by
      have hAdj := congrArg Matrix.conjTranspose hG
      have hRw : (rayOuter w w)ᴴ = rayOuter w w := by
        ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      have hRvw : (rayOuter v w)ᴴ = rayOuter w v := by
        ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      simpa [onSite, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, hRw, hRvw] using hAdj
    have hCrossV0U0 : rayOuter (PairRayTransport.w0 r) (PairRayTransport.v0 r) *
        rayOuter (PairRayTransport.v0 s) (PairRayTransport.w0 s) = 0 := by
      ext x y
      simp only [rayOuter, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ compSet h.H h.hermitian (PhasePair.comp e)
      · have hNot : k ∉ compSet h.H h.hermitian (PhasePair.comp f) := fun hkf =>
          hef (compSet_eq_of_mem h.hermitian _ _ k hk hkf)
        simp [PairRayTransport.v0supp s k hNot]
      · simp [PairRayTransport.v0supp r k hk]
    have hCrossU0V0 : rayOuter (PairRayTransport.w0 s) (PairRayTransport.v0 s) *
        rayOuter (PairRayTransport.v0 r) (PairRayTransport.w0 r) = 0 := by
      ext x y
      simp only [rayOuter, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ compSet h.H h.hermitian (PhasePair.comp e)
      · have hNot : k ∉ compSet h.H h.hermitian (PhasePair.comp f) := fun hkf =>
          hef (compSet_eq_of_mem h.hermitian _ _ k hk hkf)
        simp [PairRayTransport.v0supp s k hNot]
      · simp [PairRayTransport.v0supp r k hk]
    have hSand :
        onSite (pairProj e) * (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) * onSite (pairProj e) =
        (U0 * O * U0ᴴ) ⊗ₖ rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) +
        (S0 * O * S0ᴴ) ⊗ₖ rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s) := by
      have hL1 : onSite (pairProj e) * g =
          U0 ⊗ₖ rayOuter (PairRayTransport.w0 r) (PairRayTransport.v0 r) +
          S0 ⊗ₖ rayOuter (PairRayTransport.w0 s) (PairRayTransport.v0 s) := by
        rw [hProjE, Matrix.add_mul,
          hProd _ _ _ hU0 (PairRayTransport.nv0 r) hGateAdj_r0,
          hProd _ _ _ hS0 (PairRayTransport.nv0 s) hGateAdj_s0]
      have hR1 : gᴴ * onSite (pairProj e) =
          U0ᴴ ⊗ₖ rayOuter (PairRayTransport.v0 r) (PairRayTransport.w0 r) +
          S0ᴴ ⊗ₖ rayOuter (PairRayTransport.v0 s) (PairRayTransport.w0 s) := by
        rw [hProjE, Matrix.mul_add, hGateAdj_r0, hGateAdj_s0]
      calc onSite (pairProj e) * (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) * onSite (pairProj e)
          = (onSite (pairProj e) * g) * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (gᴴ * onSite (pairProj e)) := by
            simp only [Matrix.mul_assoc]
        _ = (U0 ⊗ₖ rayOuter (PairRayTransport.w0 r) (PairRayTransport.v0 r) +
             S0 ⊗ₖ rayOuter (PairRayTransport.w0 s) (PairRayTransport.v0 s)) *
            (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (U0ᴴ ⊗ₖ rayOuter (PairRayTransport.v0 r) (PairRayTransport.w0 r) +
             S0ᴴ ⊗ₖ rayOuter (PairRayTransport.v0 s) (PairRayTransport.w0 s)) := by rw [hL1, hR1]
        _ = (U0 * O * U0ᴴ) ⊗ₖ rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) +
            (S0 * O * S0ᴴ) ⊗ₖ rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s) := by
            simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
              hRayMul _ _ _ (PairRayTransport.nv0 r), hRayMul _ _ _ (PairRayTransport.nv0 s),
              hCrossV0U0, hCrossU0V0, Matrix.kronecker_zero, add_zero, zero_add]
    have huMem : PhasePair.u e ∈ compSet h.H h.hermitian (PhasePair.comp e) := by
      rw [PhasePair.vertices e]; simp
    have hvMem : PhasePair.v e ∈ compSet h.H h.hermitian (PhasePair.comp e) := by
      rw [PhasePair.vertices e]; simp
    ext a b
    have hE := congrFun (congrFun hSand (a, PhasePair.u e)) (b, PhasePair.v e)
    have hL : (onSite (pairProj e) * (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) *
        onSite (pairProj e)) (a, PhasePair.u e) (b, PhasePair.v e) =
        (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (a, PhasePair.u e) (b, PhasePair.v e) := by
      have hMulL (X : SiteGate B) : (onSite (pairProj e) * X) (a, PhasePair.u e) (b, PhasePair.v e) =
          X (a, PhasePair.u e) (b, PhasePair.v e) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a, Finset.sum_eq_single (PhasePair.u e)]
        · simp [onSite, pairProj, busProj, mediatorSupportProj, huMem]
        · intro m _ hm; simp [onSite, pairProj, busProj, mediatorSupportProj, hm.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro q _ hq; refine Finset.sum_eq_zero fun m _ => by simp [onSite, hq.symm]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      rw [Matrix.mul_assoc, hMulL]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b, Finset.sum_eq_single (PhasePair.v e)]
      · simp [onSite, pairProj, busProj, mediatorSupportProj, hvMem]
      · intro m _ hm; simp [onSite, pairProj, busProj, mediatorSupportProj, hm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro q _ hq; refine Finset.sum_eq_zero fun m _ => by simp [onSite, hq]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    rw [hL, hIn0, hIn1] at hE
    have hQ0 : (pairProj e * Q) (PhasePair.u e) (PhasePair.v e) =
        (tQ : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) := by
      simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, huMem, ↓reduceIte, one_mul,
        hQForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct e), zero_add,
        Matrix.smul_apply, smul_eq_mul]
    have hQ1 : (pairProj e * (1 - Q)) (PhasePair.u e) (PhasePair.v e) =
        -((tQ : ℂ) * h.H (PhasePair.u e) (PhasePair.v e)) := by
      simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, huMem, ↓reduceIte, one_mul,
        Matrix.sub_apply, Matrix.one_apply_ne (PhasePair.distinct e), zero_sub,
        hQForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct e), zero_add,
        Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, hQ0, hQ1] at hE
    simp only [siteBlock, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination hE
  -- Exact symmetric block on `f` (`w1 r` and `w1 s`):
  have hAdjBlock_f (O : QMat) :
      siteBlock (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (PhasePair.u f) (PhasePair.v f) =
      ((tQ : ℂ) * h.H (PhasePair.u f) (PhasePair.v f)) • (U1 * O * U1ᴴ - S1 * O * S1ᴴ) := by
    have hIn0 : rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) = pairProj f * Q := by
      have hSum : onSite (pairProj e) =
          onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r)) +
          onSite (rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r)) := by
        simp only [onSite, ← Matrix.kronecker_add]; congr 1
        rw [PairRayTransport.in0 r, PairRayTransport.in1 r, ← Matrix.mul_add, add_sub_cancel,
          Matrix.mul_one]
      have hQexp : onSite Q =
          onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) +
          onSite (rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r)) := by
        rw [← hQ, hSum, Matrix.mul_add, Matrix.add_mul, PairRayTransport.gate0 r,
          PairRayTransport.gate1 r]
        have hT (v w : Bus B → ℂ) (U : QMat) (hUL : Uᴴ * U = 1) (hv : ∑ k, star (v k) * v k = 1)
            (hG : g * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v) :
            (U ⊗ₖ rayOuter w v) * gᴴ = onSite (rayOuter w w) := by
          have h1' : (U ⊗ₖ rayOuter w v) * (Uᴴ ⊗ₖ rayOuter v w) = onSite (rayOuter w w) := by
            simp only [onSite, ← Matrix.mul_kronecker_mul, mul_eq_one_comm.mp hUL, hRayMul w v w hv]
          have h2' : onSite (rayOuter v v) * gᴴ = Uᴴ ⊗ₖ rayOuter v w := by
            have hAdj := congrArg Matrix.conjTranspose hG
            have hRv : (rayOuter v v)ᴴ = rayOuter v v := by
              ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
            have hRwv : (rayOuter w v)ᴴ = rayOuter v w := by
              ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
            simpa [onSite, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, hRv, hRwv] using hAdj
          calc (U ⊗ₖ rayOuter w v) * gᴴ
              = (U ⊗ₖ rayOuter w v) * (onSite (rayOuter v v) * gᴴ) := by
                rw [← Matrix.mul_assoc]; congr 1
                simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hRayMul w v v hv]
            _ = onSite (rayOuter w w) := by rw [h2', h1']
        rw [hT _ _ _ hU0 (PairRayTransport.nv0 r) (PairRayTransport.gate0 r),
          hT _ _ _ hU1 (PairRayTransport.nv1 r) (PairRayTransport.gate1 r)]
      have hQ0 : onSite (rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r)) =
          onSite (pairProj f) * onSite Q := by
        rw [hQexp, Matrix.mul_add]
        have hP0 : onSite (pairProj f) * onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) = 0 := by
          simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          have hZ : pairProj f * rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) = 0 := by
            ext x y
            simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter,
              Matrix.vecMulVec_apply, Matrix.zero_apply]
            by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f)
            · have hNot : x ∉ compSet h.H h.hermitian (PhasePair.comp e) := fun hxe =>
                hef (compSet_eq_of_mem h.hermitian _ _ x hxe hx)
              simp [hx, PairRayTransport.w0supp r x hNot]
            · simp [hx]
          rw [hZ, Matrix.kronecker_zero]
        have hP1 : onSite (pairProj f) * onSite (rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r)) =
            onSite (rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r)) := by
          simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext x y
          simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter, Matrix.vecMulVec_apply]
          by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f)
          · simp [hx]
          · simp [hx, PairRayTransport.w1supp r x hx]
        rw [hP0, hP1, zero_add]
      exact kron_one_left_injective (by simpa only [onSite, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul] using hQ0)
    have hIn1 : rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s) = pairProj f * (1 - Q) := by
      have hDisj : rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) *
          rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s) = 0 := by
        have hQR : Q * R = 0 := by
          have hPEF : pairProj e * pairProj f = 0 := by
            ext x y
            simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_apply, Matrix.zero_apply]
            by_cases hxy : x = y
            · subst hxy
              by_cases hxe : x ∈ compSet h.H h.hermitian (PhasePair.comp e)
              · have hxf : x ∉ compSet h.H h.hermitian (PhasePair.comp f) := fun hf =>
                  hef (compSet_eq_of_mem h.hermitian _ _ x hxe hf)
                simp [hxe, hxf]
              · simp [hxe]
            · simp [hxy]
          have hM0 : onSite Q * onSite R = 0 := by
            rw [← hQ, ← hR]
            calc (g * onSite (pairProj e) * gᴴ) * (g * onSite (pairProj f) * gᴴ)
                = g * onSite (pairProj e) * (gᴴ * g) * onSite (pairProj f) * gᴴ := by
                  simp only [Matrix.mul_assoc]
              _ = g * (onSite (pairProj e) * onSite (pairProj f)) * gᴴ := by
                  rw [hgU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = 0 := by
                  simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPEF,
                    Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]
          exact kron_one_left_injective (by simpa only [onSite, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, Matrix.kronecker_zero] using hM0)
        have hS1_in : rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s) = pairProj f * R := by
          have hSum : onSite (pairProj f) =
              onSite (rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s)) +
              onSite (rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s)) := by
            simp only [onSite, ← Matrix.kronecker_add]; congr 1
            rw [PairRayTransport.in0 s, PairRayTransport.in1 s, ← Matrix.mul_add, add_sub_cancel,
              Matrix.mul_one]
          have hRexp : onSite R =
              onSite (rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s)) +
              onSite (rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s)) := by
            rw [← hR, hSum, Matrix.mul_add, Matrix.add_mul, PairRayTransport.gate0 s,
              PairRayTransport.gate1 s]
            have hT (v w : Bus B → ℂ) (U : QMat) (hUL : Uᴴ * U = 1) (hv : ∑ k, star (v k) * v k = 1)
                (hG : g * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v) :
                (U ⊗ₖ rayOuter w v) * gᴴ = onSite (rayOuter w w) := by
              have h1' : (U ⊗ₖ rayOuter w v) * (Uᴴ ⊗ₖ rayOuter v w) = onSite (rayOuter w w) := by
                simp only [onSite, ← Matrix.mul_kronecker_mul, mul_eq_one_comm.mp hUL, hRayMul w v w hv]
              have h2' : onSite (rayOuter v v) * gᴴ = Uᴴ ⊗ₖ rayOuter v w := by
                have hAdj := congrArg Matrix.conjTranspose hG
                have hRv : (rayOuter v v)ᴴ = rayOuter v v := by
                  ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
                have hRwv : (rayOuter w v)ᴴ = rayOuter v w := by
                  ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
                simpa [onSite, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
                  Matrix.conjTranspose_one, hRv, hRwv] using hAdj
              calc (U ⊗ₖ rayOuter w v) * gᴴ
                  = (U ⊗ₖ rayOuter w v) * (onSite (rayOuter v v) * gᴴ) := by
                    rw [← Matrix.mul_assoc]; congr 1
                    simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hRayMul w v v hv]
                _ = onSite (rayOuter w w) := by rw [h2', h1']
            rw [hT _ _ _ hS0 (PairRayTransport.nv0 s) (PairRayTransport.gate0 s),
              hT _ _ _ hS1 (PairRayTransport.nv1 s) (PairRayTransport.gate1 s)]
          have hQ0 : onSite (rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s)) =
              onSite (pairProj f) * onSite R := by
            rw [hRexp, Matrix.mul_add]
            have hP0 : onSite (pairProj f) * onSite (rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s)) = 0 := by
              simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
              have hZ : pairProj f * rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s) = 0 := by
                ext x y
                simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter,
                  Matrix.vecMulVec_apply, Matrix.zero_apply]
                by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f)
                · have hNot : x ∉ compSet h.H h.hermitian (PhasePair.comp e) := fun hxe =>
                    hef (compSet_eq_of_mem h.hermitian _ _ x hxe hx)
                  simp [hx, PairRayTransport.w0supp s x hNot]
                · simp [hx]
              rw [hZ, Matrix.kronecker_zero]
            have hP1 : onSite (pairProj f) * onSite (rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s)) =
                onSite (rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s)) := by
              simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext x y
              simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter, Matrix.vecMulVec_apply]
              by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f)
              · simp [hx]
              · simp [hx, PairRayTransport.w1supp s x hx]
            rw [hP0, hP1, zero_add]
          exact kron_one_left_injective (by simpa only [onSite, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul] using hQ0)
        have hComm : Q * pairProj f = pairProj f * Q := by
          ext x y
          simp only [pairProj, busProj, mediatorSupportProj, Matrix.mul_diagonal, Matrix.diagonal_mul,
            hQForm, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
          by_cases hxy : x = y
          · subst hxy; by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f) <;> simp [hx]
          · simp only [if_neg hxy, zero_add]
            by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f) <;>
              by_cases hy : y ∈ compSet h.H h.hermitian (PhasePair.comp f)
            · simp [hx, hy]
            · have h0 : h.H x y = 0 := by
                by_contra hneH; exact hy (compSet_edge_mem h.hermitian _ x y hx hneH)
              simp [hx, hy, h0]
            · have h0 : h.H x y = 0 := by
                by_contra hneH
                have hHyx : h.H y x ≠ 0 := by
                  have hEq : h.H y x = star (h.H x y) := by
                    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq y) x).symm
                  rw [hEq]; exact star_ne_zero.mpr hneH
                exact hx (compSet_edge_mem h.hermitian _ y x hy hHyx)
              simp [hx, hy, h0]
            · simp [hx, hy]
        rw [hIn0, hS1_in]
        calc pairProj f * Q * (pairProj f * R)
            = pairProj f * (Q * pairProj f) * R := by simp only [Matrix.mul_assoc]
          _ = pairProj f * (pairProj f * Q) * R := by rw [hComm]
          _ = pairProj f * pairProj f * (Q * R) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hQR, Matrix.mul_zero]
      have hSumW : rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) +
          rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s) = pairProj f := by
        have hOrthInn : ∑ k : Bus B, star (PairRayTransport.w1 r k) * PairRayTransport.w1 s k = 0 := by
          have hE := congrFun (congrFun hDisj (PhasePair.u f)) (PhasePair.u f)
          simp only [rayOuter, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
            Matrix.zero_apply] at hE
          have hFact : (∑ k : Bus B, PairRayTransport.w1 r (PhasePair.u f) *
              star (PairRayTransport.w1 r k) * (PairRayTransport.w1 s k *
                star (PairRayTransport.w1 s (PhasePair.u f)))) =
              PairRayTransport.w1 r (PhasePair.u f) *
                (∑ k : Bus B, star (PairRayTransport.w1 r k) * PairRayTransport.w1 s k) *
                star (PairRayTransport.w1 s (PhasePair.u f)) := by
            rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hFact] at hE
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hE).resolve_right
            (star_ne_zero.mpr hw1ne_s))).resolve_left hw1ne_r
        let au := PairRayTransport.w1 r (PhasePair.u f)
        let av := PairRayTransport.w1 r (PhasePair.v f)
        let bu := PairRayTransport.w1 s (PhasePair.u f)
        let bv := PairRayTransport.w1 s (PhasePair.v f)
        have hSum2 (f0 : Bus B → ℂ) (hf0 : ∀ k, k ∉ compSet h.H h.hermitian (PhasePair.comp f) → f0 k = 0) :
            ∑ k : Bus B, f0 k = f0 (PhasePair.u f) + f0 (PhasePair.v f) := by
          rw [← Finset.sum_subset (Finset.subset_univ (compSet h.H h.hermitian (PhasePair.comp f)))
            (fun k _ hk => hf0 k hk), PhasePair.vertices f, Finset.sum_pair (PhasePair.distinct f)]
        have hNa : star au * au + star av * av = 1 := by
          have := PairRayTransport.nw1 r
          rw [hSum2 _ (fun k hk => by simp [PairRayTransport.w1supp r k hk])] at this; exact this
        have hNb : star bu * bu + star bv * bv = 1 := by
          have := PairRayTransport.nw1 s
          rw [hSum2 _ (fun k hk => by simp [PairRayTransport.w1supp s k hk])] at this; exact this
        have hOab : star au * bu + star av * bv = 0 := by
          rw [hSum2 _ (fun k hk => by simp [PairRayTransport.w1supp r k hk])] at hOrthInn; exact hOrthInn
        let W2 : QMat := !![au, bu; av, bv]
        have hWL : W2ᴴ * W2 = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [W2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
          · exact hNa
          · exact hOab
          · have := congrArg star hOab; simpa [mul_comm] using this
          · exact hNb
        have hWR : W2 * W2ᴴ = 1 := mul_eq_one_comm.mp hWL
        have hRow00 : au * star au + bu * star bu = 1 := by
          simpa [W2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
            congrFun (congrFun hWR 0) 0
        have hRow01 : au * star av + bu * star bv = 0 := by
          simpa [W2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
            congrFun (congrFun hWR 0) 1
        have hRow10 : av * star au + bv * star bu = 0 := by
          simpa [W2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
            congrFun (congrFun hWR 1) 0
        have hRow11 : av * star av + bv * star bv = 1 := by
          simpa [W2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
            congrFun (congrFun hWR 1) 1
        ext x y
        simp only [Matrix.add_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
          pairProj, busProj, mediatorSupportProj, Matrix.diagonal_apply]
        by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f)
        · by_cases hy : y ∈ compSet h.H h.hermitian (PhasePair.comp f)
          · rw [PhasePair.vertices f] at hx hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · simpa [PhasePair.vertices f] using hRow00
            · simpa [PhasePair.distinct f] using hRow01
            · simpa [(PhasePair.distinct f).symm] using hRow10
            · simpa [PhasePair.vertices f] using hRow11
          · simp [PairRayTransport.w1supp r y hy, PairRayTransport.w1supp s y hy,
              show x ≠ y from fun eq => hy (eq ▸ hx)]
        · simp [PairRayTransport.w1supp r x hx, PairRayTransport.w1supp s x hx, hx]
      calc rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s)
          = pairProj f - rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) := eq_sub_of_add_eq' hSumW
        _ = pairProj f - pairProj f * Q := by rw [hIn0]
        _ = pairProj f * (1 - Q) := by rw [Matrix.mul_sub, Matrix.mul_one]
    have hProjF : onSite (pairProj f) =
        onSite (rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r)) +
        onSite (rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s)) := by
      simp only [onSite, ← Matrix.kronecker_add]; congr 1
      rw [hIn0, hIn1, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    have hProd (v w : Bus B → ℂ) (U : QMat)
        (hG : gᴴ * onSite (rayOuter w w) = Uᴴ ⊗ₖ rayOuter v w) :
        onSite (rayOuter w w) * g = U ⊗ₖ rayOuter w v := by
      have hAdj := congrArg Matrix.conjTranspose hG
      have hRw : (rayOuter w w)ᴴ = rayOuter w w := by
        ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      have hRvw : (rayOuter v w)ᴴ = rayOuter w v := by
        ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      simpa [onSite, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, hRw, hRvw] using hAdj
    have hCross1 : rayOuter (PairRayTransport.w1 r) (PairRayTransport.v1 r) *
        rayOuter (PairRayTransport.v1 s) (PairRayTransport.w1 s) = 0 := by
      ext x y
      simp only [rayOuter, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ compSet h.H h.hermitian (PhasePair.comp e)
      · have hNot : k ∉ compSet h.H h.hermitian (PhasePair.comp f) := fun hkf =>
          hef (compSet_eq_of_mem h.hermitian _ _ k hk hkf)
        simp [hv1supp_s k hNot]
      · simp [hv1supp_r k hk]
    have hCross2 : rayOuter (PairRayTransport.w1 s) (PairRayTransport.v1 s) *
        rayOuter (PairRayTransport.v1 r) (PairRayTransport.w1 r) = 0 := by
      ext x y
      simp only [rayOuter, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ compSet h.H h.hermitian (PhasePair.comp e)
      · have hNot : k ∉ compSet h.H h.hermitian (PhasePair.comp f) := fun hkf =>
          hef (compSet_eq_of_mem h.hermitian _ _ k hk hkf)
        simp [hv1supp_s k hNot]
      · simp [hv1supp_r k hk]
    have hSand :
        onSite (pairProj f) * (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) * onSite (pairProj f) =
        (U1 * O * U1ᴴ) ⊗ₖ rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) +
        (S1 * O * S1ᴴ) ⊗ₖ rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s) := by
      have hL1 : onSite (pairProj f) * g =
          U1 ⊗ₖ rayOuter (PairRayTransport.w1 r) (PairRayTransport.v1 r) +
          S1 ⊗ₖ rayOuter (PairRayTransport.w1 s) (PairRayTransport.v1 s) := by
        rw [hProjF, Matrix.add_mul, hProd _ _ _ hGateAdj_r1, hProd _ _ _ hGateAdj_s1]
      have hR1 : gᴴ * onSite (pairProj f) =
          U1ᴴ ⊗ₖ rayOuter (PairRayTransport.v1 r) (PairRayTransport.w1 r) +
          S1ᴴ ⊗ₖ rayOuter (PairRayTransport.v1 s) (PairRayTransport.w1 s) := by
        rw [hProjF, Matrix.mul_add, hGateAdj_r1, hGateAdj_s1]
      calc onSite (pairProj f) * (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) * onSite (pairProj f)
          = (onSite (pairProj f) * g) * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (gᴴ * onSite (pairProj f)) := by
            simp only [Matrix.mul_assoc]
        _ = (U1 * O * U1ᴴ) ⊗ₖ rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) +
            (S1 * O * S1ᴴ) ⊗ₖ rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s) := by
            rw [hL1, hR1]
            simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
              hRayMul _ _ _ (PairRayTransport.nv1 r), hRayMul _ _ _ (PairRayTransport.nv1 s),
              hCross1, hCross2, Matrix.kronecker_zero, add_zero, zero_add]
    have huMem : PhasePair.u f ∈ compSet h.H h.hermitian (PhasePair.comp f) := by
      rw [PhasePair.vertices f]; simp
    have hvMem : PhasePair.v f ∈ compSet h.H h.hermitian (PhasePair.comp f) := by
      rw [PhasePair.vertices f]; simp
    ext a b
    have hE := congrFun (congrFun hSand (a, PhasePair.u f)) (b, PhasePair.v f)
    have hL : (onSite (pairProj f) * (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) *
        onSite (pairProj f)) (a, PhasePair.u f) (b, PhasePair.v f) =
        (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (a, PhasePair.u f) (b, PhasePair.v f) := by
      have hMulL (X : SiteGate B) : (onSite (pairProj f) * X) (a, PhasePair.u f) (b, PhasePair.v f) =
          X (a, PhasePair.u f) (b, PhasePair.v f) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a, Finset.sum_eq_single (PhasePair.u f)]
        · simp [onSite, pairProj, busProj, mediatorSupportProj, huMem]
        · intro m _ hm; simp [onSite, pairProj, busProj, mediatorSupportProj, hm.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro q _ hq; refine Finset.sum_eq_zero fun m _ => by simp [onSite, hq.symm]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      rw [Matrix.mul_assoc, hMulL]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b, Finset.sum_eq_single (PhasePair.v f)]
      · simp [onSite, pairProj, busProj, mediatorSupportProj, hvMem]
      · intro m _ hm; simp [onSite, pairProj, busProj, mediatorSupportProj, hm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro q _ hq; refine Finset.sum_eq_zero fun m _ => by simp [onSite, hq]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    rw [hL, hIn0, hIn1] at hE
    have hQ0 : (pairProj f * Q) (PhasePair.u f) (PhasePair.v f) =
        (tQ : ℂ) * h.H (PhasePair.u f) (PhasePair.v f) := by
      simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, huMem, ↓reduceIte, one_mul,
        hQForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct f), zero_add,
        Matrix.smul_apply, smul_eq_mul]
    have hQ1 : (pairProj f * (1 - Q)) (PhasePair.u f) (PhasePair.v f) =
        -((tQ : ℂ) * h.H (PhasePair.u f) (PhasePair.v f)) := by
      simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, huMem, ↓reduceIte, one_mul,
        Matrix.sub_apply, Matrix.one_apply_ne (PhasePair.distinct f), zero_sub,
        hQForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct f), zero_add,
        Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, hQ0, hQ1] at hE
    simp only [siteBlock, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination hE
  have hMstar_in_Z (O : QMat) : ∃ w : ℂ, Mstar O = w • pauliZ := by
    obtain ⟨C, hC⟩ := eq_tilted_localA_offDiagonal_phase_mod_Z ctx h gᴴ hgAH O
    obtain ⟨ze, hze⟩ := hC (PhasePair.u e) (PhasePair.v e) (PhasePair.distinct e)
    obtain ⟨zf, hzf⟩ := hC (PhasePair.u f) (PhasePair.v f) (PhasePair.distinct f)
    rw [Matrix.conjTranspose_conjTranspose] at hze hzf
    have hNz : (tQ : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) * h.H (PhasePair.u f) (PhasePair.v f) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr htQ) (PhasePair.edge e)) (PhasePair.edge f)
    refine ⟨(h.H (PhasePair.u f) (PhasePair.v f) * ze - h.H (PhasePair.u e) (PhasePair.v e) * zf) /
      ((tQ : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) * h.H (PhasePair.u f) (PhasePair.v f)), ?_⟩
    ext a b
    have hre' := congrFun (congrFun (hAdjBlock_e O) a) b
    have hsf' := congrFun (congrFun (hAdjBlock_f O) a) b
    have hze' := congrFun (congrFun hze a) b
    have hzf' := congrFun (congrFun hzf a) b
    simp only [siteBlock, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hre' hsf' hze' hzf'
    simp only [Mstar, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hScale :
        ((tQ : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) * h.H (PhasePair.u f) (PhasePair.v f)) *
          (((U0 * O * U0ᴴ) a b - (U1 * O * U1ᴴ) a b) - ((S0 * O * S0ᴴ) a b - (S1 * O * S1ᴴ) a b)) =
        (h.H (PhasePair.u f) (PhasePair.v f) * ze - h.H (PhasePair.u e) (PhasePair.v e) * zf) * pauliZ a b := by
      linear_combination h.H (PhasePair.u f) (PhasePair.v f) * (hze' - hre') -
        h.H (PhasePair.u e) (PhasePair.v e) * (hzf' - hsf')
    exact mul_left_cancel₀ hNz (by rw [hScale, ← mul_assoc, mul_div_cancel₀ _ hNz])
  -- Hilbert-Schmidt duality: `M(O) = c * Tr(Z * O) • Z` with `c ≠ 0`!
  have hM_form : ∃ c : ℂ, c ≠ 0 ∧ ∀ O : QMat, M O = (c * (pauliZ * O).trace) • pauliZ := by
    have hAdjTr (O P0 : QMat) : (P0 * M O).trace = (Mstar P0 * O).trace := by
      dsimp only [M, Mstar]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
      have hC (U : QMat) : (P0 * (Uᴴ * O * U)).trace = ((U * P0 * Uᴴ) * O).trace := by
        calc (P0 * (Uᴴ * O * U)).trace = (U * (P0 * (Uᴴ * O))).trace := by
              rw [← Matrix.mul_assoc P0 (Uᴴ * O) U, Matrix.trace_mul_comm]
          _ = ((U * P0 * Uᴴ) * O).trace := by simp only [Matrix.mul_assoc]
      rw [hC U0, hC U1, hC S0, hC S1]
    obtain ⟨wZ, hwZ⟩ := hMstar_in_Z pauliZ
    have hForm (O : QMat) : M O = ((wZ / 2) * (pauliZ * O).trace) • pauliZ := by
      obtain ⟨z, hz⟩ := hM_in_Z O
      have hTr1 : (pauliZ * M O).trace = 2 * z := by
        rw [hz, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        have hZZ : (pauliZ * pauliZ).trace = 2 := by
          simp [Matrix.trace, Fin.sum_univ_two, pauliZ]; norm_num
        rw [hZZ]; ring
      have hTr2 : (Mstar pauliZ * O).trace = wZ * (pauliZ * O).trace := by
        rw [hwZ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have hz_eq : z = (wZ / 2) * (pauliZ * O).trace := by
        have hEq := hAdjTr O pauliZ; rw [hTr1, hTr2] at hEq
        linear_combination hEq / 2
      rw [hz, hz_eq]
    have hwZ_ne : wZ ≠ 0 := by
      intro hw0
      apply eq_tilted_zeroOffPhase_edge2_no_equal_edge_split ctx h g hg e f hef P Q R
        hPH hPI hQH hQI hQT hRH hRI hRT hP hQ hR dP dQ dR tP tQ tR htP htQ htR
        hPForm hQForm hRForm
      intro O
      have hM0 : M O = 0 := by rw [hForm O, hw0]; simp
      have hPo (a : PhasePair h.H h.hermitian) :
          P (PhasePair.u a) (PhasePair.v a) = (tP : ℂ) * h.H (PhasePair.u a) (PhasePair.v a) := by
        rw [hPForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct a), zero_add,
          Matrix.smul_apply, smul_eq_mul]
      have hre := pair_ray_matter_block e e f hef g P r O
      have hsf := pair_ray_matter_block f e f hef g P s O
      rw [hPo e] at hre; rw [hPo f] at hsf
      rw [hre, hsf, smul_smul, smul_smul]
      have hSub : U0ᴴ * O * U0 - U1ᴴ * O * U1 = S0ᴴ * O * S0 - S1ᴴ * O * S1 := sub_eq_zero.mp hM0
      rw [hSub]; congr 1; ring
    exact ⟨wZ / 2, div_ne_zero hwZ_ne (by norm_num), hForm⟩
  obtain ⟨c, hc, hMc⟩ := hM_form
  have hDich := qubit_four_unitary_Z_choi_split_dichotomy U0 U1 S0 S1 hU0 hU1 hS0 hS1
    h0S0 h1S1 h01 hS01 c hc hMc
  -- Step 3: Ray overlap alignment via `ZeroOffPhaseA (g * g)` on cross-edge rays `(v0 r, v0 s)`!
  let a0 : ℂ := ∑ k : Bus B, star (PairRayTransport.v0 r k) * PairRayTransport.w0 r k
  let a1 : ℂ := ∑ k : Bus B, star (PairRayTransport.v1 r k) * PairRayTransport.w0 r k
  let c0 : ℂ := ∑ k : Bus B, star (PairRayTransport.v0 r k) * PairRayTransport.w0 s k
  let c1 : ℂ := ∑ k : Bus B, star (PairRayTransport.v1 r k) * PairRayTransport.w0 s k
  let b0 : ℂ := ∑ k : Bus B, star (PairRayTransport.v0 s k) * PairRayTransport.w1 r k
  let b1 : ℂ := ∑ k : Bus B, star (PairRayTransport.v1 s k) * PairRayTransport.w1 r k
  let d0 : ℂ := ∑ k : Bus B, star (PairRayTransport.v0 s k) * PairRayTransport.w1 s k
  let d1 : ℂ := ∑ k : Bus B, star (PairRayTransport.v1 s k) * PairRayTransport.w1 s k
  have hInnMul (x y z w : Bus B → ℂ) :
      rayOuter x y * rayOuter z w = (∑ k : Bus B, star (y k) * z k) • rayOuter x w := by
    ext i j
    simp only [rayOuter, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.star_apply]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
  -- `g * onSite(pairProj e) = U0 ⊗ |w0 r><v0 r| + U1 ⊗ |w1 r><v1 r|` and same for `f`!
  have hg_e : g * onSite (pairProj e) =
      U0 ⊗ₖ rayOuter (PairRayTransport.w0 r) (PairRayTransport.v0 r) +
      U1 ⊗ₖ rayOuter (PairRayTransport.w1 r) (PairRayTransport.v1 r) := by
    have hSum : onSite (pairProj e) =
        onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r)) +
        onSite (rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r)) := by
      simp only [onSite, ← Matrix.kronecker_add]; congr 1
      rw [PairRayTransport.in0 r, PairRayTransport.in1 r, ← Matrix.mul_add, add_sub_cancel,
        Matrix.mul_one]
    rw [hSum, Matrix.mul_add, PairRayTransport.gate0 r, PairRayTransport.gate1 r]
  have hg_f : g * onSite (pairProj f) =
      S0 ⊗ₖ rayOuter (PairRayTransport.w0 s) (PairRayTransport.v0 s) +
      S1 ⊗ₖ rayOuter (PairRayTransport.w1 s) (PairRayTransport.v1 s) := by
    have hSum : onSite (pairProj f) =
        onSite (rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s)) +
        onSite (rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s)) := by
      simp only [onSite, ← Matrix.kronecker_add]; congr 1
      rw [PairRayTransport.in0 s, PairRayTransport.in1 s, ← Matrix.mul_add, add_sub_cancel,
        Matrix.mul_one]
    rw [hSum, Matrix.mul_add, PairRayTransport.gate0 s, PairRayTransport.gate1 s]
  -- Expand `(g * g) * onSite(|v0 r><v0 r|)` and `(g * g) * onSite(|v0 s><v0 s|)`:
  have hgg_v0r : (g * g) * onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r)) =
      a0 • ((U0 * U0) ⊗ₖ rayOuter (PairRayTransport.w0 r) (PairRayTransport.v0 r)) +
      a1 • ((U1 * U0) ⊗ₖ rayOuter (PairRayTransport.w1 r) (PairRayTransport.v0 r)) := by
    have hw_in : onSite (pairProj e) * (U0 ⊗ₖ rayOuter (PairRayTransport.w0 r) (PairRayTransport.v0 r)) =
        U0 ⊗ₖ rayOuter (PairRayTransport.w0 r) (PairRayTransport.v0 r) := by
      simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext x y
      simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter, Matrix.vecMulVec_apply]
      by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e)
      · simp [hx]
      · simp [hx, PairRayTransport.w0supp r x hx]
    calc (g * g) * onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r))
        = g * (g * onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r))) := by
          simp only [Matrix.mul_assoc]
      _ = (g * onSite (pairProj e)) * (U0 ⊗ₖ rayOuter (PairRayTransport.w0 r) (PairRayTransport.v0 r)) := by
          rw [PairRayTransport.gate0 r, Matrix.mul_assoc, hw_in]
      _ = _ := by
          rw [hg_e, Matrix.add_mul]
          simp only [← Matrix.mul_kronecker_mul, hInnMul, Matrix.kronecker_smul]; rfl
  have hgg_v0s : (g * g) * onSite (rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s)) =
      c0 • ((U0 * S0) ⊗ₖ rayOuter (PairRayTransport.w0 r) (PairRayTransport.v0 s)) +
      c1 • ((U1 * S0) ⊗ₖ rayOuter (PairRayTransport.w1 r) (PairRayTransport.v0 s)) := by
    have hw_in : onSite (pairProj e) * (S0 ⊗ₖ rayOuter (PairRayTransport.w0 s) (PairRayTransport.v0 s)) =
        S0 ⊗ₖ rayOuter (PairRayTransport.w0 s) (PairRayTransport.v0 s) := by
      simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext x y
      simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter, Matrix.vecMulVec_apply]
      by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e)
      · simp [hx]
      · simp [hx, PairRayTransport.w0supp s x hx]
    calc (g * g) * onSite (rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s))
        = g * (g * onSite (rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s))) := by
          simp only [Matrix.mul_assoc]
      _ = (g * onSite (pairProj e)) * (S0 ⊗ₖ rayOuter (PairRayTransport.w0 s) (PairRayTransport.v0 s)) := by
          rw [PairRayTransport.gate0 s, Matrix.mul_assoc, hw_in]
      _ = _ := by
          rw [hg_e, Matrix.add_mul]
          simp only [← Matrix.mul_kronecker_mul, hInnMul, Matrix.kronecker_smul]; rfl
  -- Cross-component orthogonality `ZeroOffPhaseA (g * g)` gives `star a0 * c0 * (U0ᴴ O U0) + star a1 * c1 * (U1ᴴ O U1) = 0`!
  have hZeroCrossGG (O : QMat) :
      onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r)) *
        ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g)) *
        onSite (rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s)) = 0 := by
    ext ⟨a, x⟩ ⟨b, y⟩
    simp only [Matrix.zero_apply]
    have hM : onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r)) *
        ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g)) *
        onSite (rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s)) =
        (onSite (pairProj e) * onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r))) *
        ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g)) *
        (onSite (rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s)) * onSite (pairProj f)) := by
      have h1 : pairProj e * rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r) =
          rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r) := by
        ext i j; simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter, Matrix.vecMulVec_apply]
        by_cases hi : i ∈ compSet h.H h.hermitian (PhasePair.comp e)
        · simp [hi]
        · simp [hi, PairRayTransport.v0supp r i hi]
      have h2 : rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s) * pairProj f =
          rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s) := by
        ext i j; simp only [pairProj, busProj, mediatorSupportProj, Matrix.mul_diagonal, rayOuter, Matrix.vecMulVec_apply]
        by_cases hj : j ∈ compSet h.H h.hermitian (PhasePair.comp f)
        · simp [hj]
        · simp [hj, PairRayTransport.v0supp s j hj]
      simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h1, h2]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c1' _ => Finset.sum_eq_zero fun m2 _ => ?_
    by_cases hm2 : m2 ∈ compSet h.H h.hermitian (PhasePair.comp f)
    · rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine mul_eq_zero_of_left (Finset.sum_eq_zero fun c2' _ => Finset.sum_eq_zero fun m1 _ => ?_) _
      by_cases hm1 : m1 ∈ compSet h.H h.hermitian (PhasePair.comp e)
      · have hne12 : m1 ≠ m2 := fun eq => hef (compSet_eq_of_mem h.hermitian _ _ m1 hm1 (eq ▸ hm2))
        have hH12 : h.H m1 m2 = 0 := by
          by_contra hneH
          have hm2e := compSet_edge_mem h.hermitian _ m1 m2 hm1 hneH
          exact hef (compSet_eq_of_mem h.hermitian _ _ m2 hm2e hm2)
        have hZ := congrFun (congrFun (hZeroGG O m1 m2 hne12 hH12) c2') c1'
        exact mul_eq_zero_of_right _ hZ
      · exact mul_eq_zero_of_left (by simp [onSite, rayOuter, Matrix.vecMulVec_apply,
          PairRayTransport.v0supp r m1 hm1]) _
    · exact mul_eq_zero_of_right _ (by simp [onSite, rayOuter, Matrix.vecMulVec_apply,
        PairRayTransport.v0supp s m2 hm2])
  have hAC_eq (O : QMat) :
      (star a0 * c0) • (U0ᴴ * O * U0) + (star a1 * c1) • (U1ᴴ * O * U1) = 0 := by
    have hW0W1 : rayOuter (PairRayTransport.v0 r) (PairRayTransport.w0 r) *
        rayOuter (PairRayTransport.w1 r) (PairRayTransport.v0 s) = 0 := by
      ext i j; simp only [rayOuter, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ compSet h.H h.hermitian (PhasePair.comp e)
      · have hNot : k ∉ compSet h.H h.hermitian (PhasePair.comp f) := fun hkf =>
          hef (compSet_eq_of_mem h.hermitian _ _ k hk hkf)
        simp [PairRayTransport.w1supp r k hNot]
      · simp [PairRayTransport.w0supp r k hk]
    have hW1W0 : rayOuter (PairRayTransport.v0 r) (PairRayTransport.w1 r) *
        rayOuter (PairRayTransport.w0 r) (PairRayTransport.v0 s) = 0 := by
      ext i j; simp only [rayOuter, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ compSet h.H h.hermitian (PhasePair.comp e)
      · have hNot : k ∉ compSet h.H h.hermitian (PhasePair.comp f) := fun hkf =>
          hef (compSet_eq_of_mem h.hermitian _ _ k hk hkf)
        simp [PairRayTransport.w1supp r k hNot]
      · simp [PairRayTransport.w0supp r k hk]
    have hAdjL : onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r)) * (g * g)ᴴ =
        star a0 • ((U0 * U0)ᴴ ⊗ₖ rayOuter (PairRayTransport.v0 r) (PairRayTransport.w0 r)) +
        star a1 • ((U1 * U0)ᴴ ⊗ₖ rayOuter (PairRayTransport.v0 r) (PairRayTransport.w1 r)) := by
      have h1 := congrArg Matrix.conjTranspose hgg_v0r
      have hRv : (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r))ᴴ =
          rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r) := by
        ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      have hRw0 : (rayOuter (PairRayTransport.w0 r) (PairRayTransport.v0 r))ᴴ =
          rayOuter (PairRayTransport.v0 r) (PairRayTransport.w0 r) := by
        ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      have hRw1 : (rayOuter (PairRayTransport.w1 r) (PairRayTransport.v0 r))ᴴ =
          rayOuter (PairRayTransport.v0 r) (PairRayTransport.w1 r) := by
        ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      simpa [onSite, Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hRv, hRw0, hRw1] using h1
    have h0 := hZeroCrossGG O
    have hRew :
        onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r)) *
          ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g)) *
          onSite (rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s)) =
        (U0ᴴ * ((star a0 * c0) • (U0ᴴ * O * U0) + (star a1 * c1) • (U1ᴴ * O * U1)) * S0) ⊗ₖ
          rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 s) := by
      calc onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r)) *
            ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g)) *
            onSite (rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s))
          = (onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r)) * (g * g)ᴴ) *
              (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
              ((g * g) * onSite (rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s))) := by
            simp only [Matrix.mul_assoc]
        _ = (star a0 * c0) • (((U0 * U0)ᴴ * O * (U0 * S0)) ⊗ₖ
              rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 s)) +
            (star a1 * c1) • (((U1 * U0)ᴴ * O * (U1 * S0)) ⊗ₖ
              rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 s)) := by
            rw [hAdjL, hgg_v0s]
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              ← Matrix.mul_kronecker_mul, Matrix.mul_one, hRayMul _ _ _ (PairRayTransport.nw0 r),
              hRayMul _ _ _ (PairRayTransport.nw1 r), hW0W1, hW1W0, Matrix.kronecker_zero,
              smul_zero, add_zero, zero_add]
            simp only [mul_comm c0 (star a0), mul_comm c1 (star a1)]
        _ = (U0ᴴ * ((star a0 * c0) • (U0ᴴ * O * U0) + (star a1 * c1) • (U1ᴴ * O * U1)) * S0) ⊗ₖ
              rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 s) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.add_kronecker, Matrix.smul_kronecker,
              Matrix.mul_assoc]
    rw [hRew] at h0
    have hv0rne : PairRayTransport.v0 r (PhasePair.u e) ≠ 0 :=
      hv_ne_of_in e _ (Or.inl (PairRayTransport.in0 r))
    have hv0sne : PairRayTransport.v0 s (PhasePair.u f) ≠ 0 :=
      hv_ne_of_in f _ (Or.inl (PairRayTransport.in0 s))
    have hMat0 : U0ᴴ * ((star a0 * c0) • (U0ᴴ * O * U0) + (star a1 * c1) • (U1ᴴ * O * U1)) * S0 = 0 := by
      ext i j
      have he := congrFun (congrFun h0 (i, PhasePair.u e)) (j, PhasePair.u f)
      simp only [Matrix.kroneckerMap_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.zero_apply] at he
      exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero hv0rne (star_ne_zero.mpr hv0sne))
    have hL := congrArg (fun X => U0 * X * S0ᴴ) hMat0
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hL
    have hSimp : U0 * (U0ᴴ * ((star a0 * c0) • (U0ᴴ * O * U0) + (star a1 * c1) • (U1ᴴ * O * U1)) * S0) * S0ᴴ =
        (star a0 * c0) • (U0ᴴ * O * U0) + (star a1 * c1) • (U1ᴴ * O * U1) := by
      calc U0 * (U0ᴴ * ((star a0 * c0) • (U0ᴴ * O * U0) + (star a1 * c1) • (U1ᴴ * O * U1)) * S0) * S0ᴴ
          = (U0 * U0ᴴ) * ((star a0 * c0) • (U0ᴴ * O * U0) + (star a1 * c1) • (U1ᴴ * O * U1)) * (S0 * S0ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = (star a0 * c0) • (U0ᴴ * O * U0) + (star a1 * c1) • (U1ᴴ * O * U1) := by
            rw [mul_eq_one_comm.mp hU0, mul_eq_one_comm.mp hS0, Matrix.one_mul, Matrix.mul_one]
    exact hSimp.symm.trans hL
  -- Plug `O = 1` and `O = pauliZ` into `hAC_eq` to conclude `a0 = 0 ∨ c0 = 0`!
  have ha0c0_zero : a0 = 0 ∨ c0 = 0 := by
    have h1 := hAC_eq 1
    simp only [Matrix.mul_one, hU0, hU1] at h1
    have hSum0 : star a0 * c0 + star a1 * c1 = 0 := by
      have := congrFun (congrFun h1 0) 0
      simpa using this
    have hZ := hAC_eq pauliZ
    -- In BOTH branches of `hDich`, `U0ᴴ Z U0` and `U1ᴴ Z U1` have OPPOSITE signs (`±Z` vs `∓Z`)!
    have hOpp : U0ᴴ * pauliZ * U0 = -(U1ᴴ * pauliZ * U1) := by
      rcases hDich with ⟨h1, h2, _, _, h5, h6, _, _⟩ | ⟨h1, h2, _, _, h5, h6, _, _⟩
      · rw [qubit_diag_conj_pauliZ U0 hU0 h1 h2, qubit_off_conj_pauliZ U1 hU1 h5 h6, neg_neg]
      · rw [qubit_off_conj_pauliZ U0 hU0 h1 h2, qubit_diag_conj_pauliZ U1 hU1 h5 h6]
    rw [hOpp, smul_neg] at hZ
    have hDiff0 : (star a0 * c0 - star a1 * c1) = 0 := by
      have hU1Z_ne : (U1ᴴ * pauliZ * U1) 0 0 ≠ 0 := by
        rcases hDich with ⟨_, _, _, _, h5, h6, _, _⟩ | ⟨_, _, _, _, h5, h6, _, _⟩
        · rw [qubit_off_conj_pauliZ U1 hU1 h5 h6]; simp [pauliZ]
        · rw [qubit_diag_conj_pauliZ U1 hU1 h5 h6]; simp [pauliZ]
      have he := congrFun (congrFun hZ 0) 0
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at he
      have hFact : -(star a0 * c0 * (U1ᴴ * pauliZ * U1) 0 0) +
          star a1 * c1 * (U1ᴴ * pauliZ * U1) 0 0 =
          -(star a0 * c0 - star a1 * c1) * (U1ᴴ * pauliZ * U1) 0 0 := by ring
      rw [hFact] at he
      exact neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hU1Z_ne)
    have hProd0 : star a0 * c0 = 0 := by linear_combination (hSum0 + hDiff0) / 2
    rcases mul_eq_zero.mp hProd0 with hA | hC
    · exact Or.inl (star_eq_zero.mp hA)
    · exact Or.inr hC
  -- Step 4: Evaluate `hAnn (g * g, X_diff)` at `O = Matrix.single 0 1 1` to force the 1-point `S`-gate phase!
  -- First show `b0 = 0 ∨ d0 = 0` symmetrically on `f`, and in fact `c0 = 0 → (|a0|=1, a1=0, |c1|=1, d0=0, |b0|=1, b1=0, |d1|=1)`
  -- and `a0 = 0 → (|a1|=1, c1=0, |c0|=1, b0=0, |b1|=1, d1=0, |d0|=1)`!
  -- Even cleaner: directly compute `tQ = +tP` when `c0 = 0` (so `w0 r` is a unit phase times `v0 r`, hence
  -- `pairProj e * Q = pairProj e * P`, forcing `tQ = tP`, hence `pairProj f * Q = pairProj f * P`, so `w1 r` is a unit phase times `v0 s`!)
  -- and `tQ = -tP` when `a0 = 0` (so `w0 r` is a unit phase times `v1 r`, hence `tQ = -tP`, hence `w1 r` is a unit phase times `v1 s`!)!
  have hQ_eq_P_or_neg :
      (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) =
         rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r) ∧
       rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s) =
         rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r) ∧
       rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) =
         rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s) ∧
       rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s) =
         rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s)) ∨
      (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) =
         rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r) ∧
       rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s) =
         rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r) ∧
       rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) =
         rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s) ∧
       rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s) =
         rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s)) := by
    -- Expand `|w0 r>` in the orthonormal basis `{v0 r, v1 r}` of `e`:
    -- `w0 r = a0 • v0 r + a1 • v1 r` and `w0 s = c0 • v0 r + c1 • v1 r`!
    have hExpE (w : Bus B → ℂ) (hw : ∀ k, k ∉ compSet h.H h.hermitian (PhasePair.comp e) → w k = 0) :
        w = (∑ k, star (PairRayTransport.v0 r k) * w k) • PairRayTransport.v0 r +
            (∑ k, star (PairRayTransport.v1 r k) * w k) • PairRayTransport.v1 r := by
      have hSumV : rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r) +
          rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r) = pairProj e := by
        rw [PairRayTransport.in0 r, PairRayTransport.in1 r, ← Matrix.mul_add, add_sub_cancel,
          Matrix.mul_one]
      funext x
      have h1 : (pairProj e).mulVec w x = w x := by
        simp only [Matrix.mulVec, dotProduct, pairProj, busProj, mediatorSupportProj, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single x]
        · by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e)
          · simp [hx]
          · simp [hx, hw x hx]
        · intro k _ hkx; simp [Ne.symm hkx]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      rw [← h1, ← hSumV]
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, add_mul,
        Finset.sum_add_distrib, Finset.sum_mul]
      congr 1 <;> (refine Finset.sum_congr rfl fun k _ => by ring)
    have hw0r_exp : PairRayTransport.w0 r = a0 • PairRayTransport.v0 r + a1 • PairRayTransport.v1 r :=
      hExpE _ (PairRayTransport.w0supp r)
    have hw0s_exp : PairRayTransport.w0 s = c0 • PairRayTransport.v0 r + c1 • PairRayTransport.v1 r :=
      hExpE _ (PairRayTransport.w0supp s)
    -- Wait: recall `rayOuter (w0 r) (w0 r) = pairProj e * Q` and `rayOuter (w1 r) (w1 r) = pairProj f * Q`!
    -- From `a0 = 0` or `c0 = 0`, we immediately get `tQ = -tP` or `tQ = +tP`!
    have hVorth : ∑ k : Bus B, star (PairRayTransport.v0 r k) * PairRayTransport.v1 r k = 0 := by
      have hMul0 : rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r) *
          rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r) = 0 := by
        rw [PairRayTransport.in0 r, PairRayTransport.in1 r]
        have hComm : P * pairProj e = pairProj e * P := by
          ext x y
          simp only [pairProj, busProj, mediatorSupportProj, Matrix.mul_diagonal, Matrix.diagonal_mul,
            hPForm, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
          by_cases hxy : x = y
          · subst hxy; by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e) <;> simp [hx]
          · simp only [if_neg hxy, zero_add]
            by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e) <;>
              by_cases hy : y ∈ compSet h.H h.hermitian (PhasePair.comp e)
            · simp [hx, hy]
            · have h0 : h.H x y = 0 := by
                by_contra hneH; exact hy (compSet_edge_mem h.hermitian _ x y hx hneH)
              simp [hx, hy, h0]
            · have h0 : h.H x y = 0 := by
                by_contra hneH
                have hHyx : h.H y x ≠ 0 := by
                  have hEq : h.H y x = star (h.H x y) := by
                    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq y) x).symm
                  rw [hEq]; exact star_ne_zero.mpr hneH
                exact hx (compSet_edge_mem h.hermitian _ y x hy hHyx)
              simp [hx, hy, h0]
            · simp [hx, hy]
        calc pairProj e * P * (pairProj e * (1 - P))
            = pairProj e * (P * pairProj e) * (1 - P) := by simp only [Matrix.mul_assoc]
          _ = pairProj e * pairProj e * (P * (1 - P)) := by rw [hComm]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPI, sub_self, Matrix.mul_zero]
      have hE := congrFun (congrFun hMul0 (PhasePair.u e)) (PhasePair.u e)
      rw [hInnMul] at hE
      simp only [Matrix.smul_apply, smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.zero_apply] at hE
      exact (mul_eq_zero.mp hE).resolve_right (mul_ne_zero
        (hv_ne_of_in e _ (Or.inl (PairRayTransport.in0 r)))
        (star_ne_zero.mpr (hv_ne_of_in e _ (Or.inr (PairRayTransport.in1 r)))))
    have hVorth' : ∑ k : Bus B, star (PairRayTransport.v1 r k) * PairRayTransport.v0 r k = 0 := by
      have := congrArg star hVorth
      simpa [star_sum, star_mul', mul_comm] using this
    have hScaleRay (z : ℂ) (hz : z * star z = 1) (v : Bus B → ℂ) :
        rayOuter (z • v) (z • v) = rayOuter v v := by
      ext x y; simp only [rayOuter, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply, star_mul']
      calc z * v x * (star z * star (v y)) = (z * star z) * (v x * star (v y)) := by ring
        _ = v x * star (v y) := by rw [hz, one_mul]
    have hNormEq (w : Bus B → ℂ) (x y : ℂ) (hw : w = x • PairRayTransport.v0 r + y • PairRayTransport.v1 r)
        (hnw : ∑ k, star (w k) * w k = 1) :
        x * star x + y * star y = 1 := by
      rw [hw] at hnw
      have hEx : ∀ k, star ((x • PairRayTransport.v0 r + y • PairRayTransport.v1 r) k) *
          (x • PairRayTransport.v0 r + y • PairRayTransport.v1 r) k =
          (x * star x) * (star (PairRayTransport.v0 r k) * PairRayTransport.v0 r k) +
          (y * star y) * (star (PairRayTransport.v1 r k) * PairRayTransport.v1 r k) +
          (star x * y) * (star (PairRayTransport.v0 r k) * PairRayTransport.v1 r k) +
          (star y * x) * (star (PairRayTransport.v1 r k) * PairRayTransport.v0 r k) := by
        intro k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul']; ring
      simp_rw [hEx, Finset.sum_add_distrib, ← Finset.mul_sum, PairRayTransport.nv0 r,
        PairRayTransport.nv1 r, hVorth, hVorth'] at hnw
      linear_combination hnw
    -- Also extract `pairProj e * Q` and `pairProj f * Q` from `hQ`:
    have hW0r_Q : rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) = pairProj e * Q := by
      -- Already proved inside `hAdjBlock_e`; repeat 10-line projection check directly from `hQ`:
      have hSum : onSite (pairProj e) =
          onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r)) +
          onSite (rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r)) := by
        simp only [onSite, ← Matrix.kronecker_add]; congr 1
        rw [PairRayTransport.in0 r, PairRayTransport.in1 r, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
      have hQexp : onSite Q =
          onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) +
          onSite (rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r)) := by
        rw [← hQ, hSum, Matrix.mul_add, Matrix.add_mul, PairRayTransport.gate0 r, PairRayTransport.gate1 r]
        have hT (v w : Bus B → ℂ) (U : QMat) (hUL : Uᴴ * U = 1) (hv : ∑ k, star (v k) * v k = 1)
            (hG : g * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v) :
            (U ⊗ₖ rayOuter w v) * gᴴ = onSite (rayOuter w w) := by
          have h1' : (U ⊗ₖ rayOuter w v) * (Uᴴ ⊗ₖ rayOuter v w) = onSite (rayOuter w w) := by
            simp only [onSite, ← Matrix.mul_kronecker_mul, mul_eq_one_comm.mp hUL, hRayMul w v w hv]
          have h2' : onSite (rayOuter v v) * gᴴ = Uᴴ ⊗ₖ rayOuter v w := by
            have hAdj := congrArg Matrix.conjTranspose hG
            have hRv : (rayOuter v v)ᴴ = rayOuter v v := by
              ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
            have hRwv : (rayOuter w v)ᴴ = rayOuter v w := by
              ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
            simpa [onSite, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, hRv, hRwv] using hAdj
          calc (U ⊗ₖ rayOuter w v) * gᴴ
              = (U ⊗ₖ rayOuter w v) * (onSite (rayOuter v v) * gᴴ) := by
                rw [← Matrix.mul_assoc]; congr 1
                simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hRayMul w v v hv]
            _ = onSite (rayOuter w w) := by rw [h2', h1']
        rw [hT _ _ _ hU0 (PairRayTransport.nv0 r) (PairRayTransport.gate0 r),
          hT _ _ _ hU1 (PairRayTransport.nv1 r) (PairRayTransport.gate1 r)]
      have hQ0 : onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) =
          onSite (pairProj e) * onSite Q := by
        rw [hQexp, Matrix.mul_add]
        have hP0 : onSite (pairProj e) * onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) =
            onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) := by
          simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext x y
          simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter, Matrix.vecMulVec_apply]
          by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e)
          · simp [hx]
          · simp [hx, PairRayTransport.w0supp r x hx]
        have hP1 : onSite (pairProj e) * onSite (rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r)) = 0 := by
          simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          have hZ : pairProj e * rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) = 0 := by
            ext x y; simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter,
              Matrix.vecMulVec_apply, Matrix.zero_apply]
            by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e)
            · have hNot : x ∉ compSet h.H h.hermitian (PhasePair.comp f) := fun hxf =>
                hef (compSet_eq_of_mem h.hermitian _ _ x hx hxf)
              simp [hx, PairRayTransport.w1supp r x hNot]
            · simp [hx]
          rw [hZ, Matrix.kronecker_zero]
        rw [hP0, hP1, add_zero]
      exact kron_one_left_injective (by simpa only [onSite, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul] using hQ0)
    have hW1r_Q : rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) = pairProj f * Q := by
      have hSum : onSite (pairProj e) =
          onSite (rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r)) +
          onSite (rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r)) := by
        simp only [onSite, ← Matrix.kronecker_add]; congr 1
        rw [PairRayTransport.in0 r, PairRayTransport.in1 r, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
      have hQexp : onSite Q =
          onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) +
          onSite (rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r)) := by
        rw [← hQ, hSum, Matrix.mul_add, Matrix.add_mul, PairRayTransport.gate0 r, PairRayTransport.gate1 r]
        have hT (v w : Bus B → ℂ) (U : QMat) (hUL : Uᴴ * U = 1) (hv : ∑ k, star (v k) * v k = 1)
            (hG : g * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v) :
            (U ⊗ₖ rayOuter w v) * gᴴ = onSite (rayOuter w w) := by
          have h1' : (U ⊗ₖ rayOuter w v) * (Uᴴ ⊗ₖ rayOuter v w) = onSite (rayOuter w w) := by
            simp only [onSite, ← Matrix.mul_kronecker_mul, mul_eq_one_comm.mp hUL, hRayMul w v w hv]
          have h2' : onSite (rayOuter v v) * gᴴ = Uᴴ ⊗ₖ rayOuter v w := by
            have hAdj := congrArg Matrix.conjTranspose hG
            have hRv : (rayOuter v v)ᴴ = rayOuter v v := by
              ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
            have hRwv : (rayOuter w v)ᴴ = rayOuter v w := by
              ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
            simpa [onSite, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, hRv, hRwv] using hAdj
          calc (U ⊗ₖ rayOuter w v) * gᴴ
              = (U ⊗ₖ rayOuter w v) * (onSite (rayOuter v v) * gᴴ) := by
                rw [← Matrix.mul_assoc]; congr 1
                simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hRayMul w v v hv]
            _ = onSite (rayOuter w w) := by rw [h2', h1']
        rw [hT _ _ _ hU0 (PairRayTransport.nv0 r) (PairRayTransport.gate0 r),
          hT _ _ _ hU1 (PairRayTransport.nv1 r) (PairRayTransport.gate1 r)]
      have hQ0 : onSite (rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r)) =
          onSite (pairProj f) * onSite Q := by
        rw [hQexp, Matrix.mul_add]
        have hP0 : onSite (pairProj f) * onSite (rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r)) = 0 := by
          simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          have hZ : pairProj f * rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) = 0 := by
            ext x y; simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter,
              Matrix.vecMulVec_apply, Matrix.zero_apply]
            by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f)
            · have hNot : x ∉ compSet h.H h.hermitian (PhasePair.comp e) := fun hxe =>
                hef (compSet_eq_of_mem h.hermitian _ _ x hxe hx)
              simp [hx, PairRayTransport.w0supp r x hNot]
            · simp [hx]
          rw [hZ, Matrix.kronecker_zero]
        have hP1 : onSite (pairProj f) * onSite (rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r)) =
            onSite (rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r)) := by
          simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext x y
          simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter, Matrix.vecMulVec_apply]
          by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f)
          · simp [hx]
          · simp [hx, PairRayTransport.w1supp r x hx]
        rw [hP0, hP1, zero_add]
      exact kron_one_left_injective (by simpa only [onSite, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul] using hQ0)
    -- Helper: two rank-1 Hermitian projections of the form `pairProj a * (diag d + t H)` with equal `t`
    -- are EQUAL iff their diagonal entries agree (Wait: in fact, `d(u)(1-d(u)) = t²|H_{uv}|²` has 2 roots
    -- `d` and `1 - d`, so `tQ = tP` alone doesn't force `dQ f = dP f` UNLESS we also apply `ZeroOffPhaseA(g²)`
    -- to `(v1 r, v1 s)`!)!
    -- Apply `ZeroOffPhaseA(g²)` to `(v1 r, v1 s)` symmetrically to get `b0 = 0 ∨ d0 = 0` TOO!
    have hb0d0_and_orth : (b0 = 0 ∨ d0 = 0) ∧ star b0 * d0 + star b1 * d1 = 0 := by
      have hgg_v1r : (g * g) * onSite (rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r)) =
          b0 • ((S0 * U1) ⊗ₖ rayOuter (PairRayTransport.w0 s) (PairRayTransport.v1 r)) +
          b1 • ((S1 * U1) ⊗ₖ rayOuter (PairRayTransport.w1 s) (PairRayTransport.v1 r)) := by
        have hw_in : onSite (pairProj f) * (U1 ⊗ₖ rayOuter (PairRayTransport.w1 r) (PairRayTransport.v1 r)) =
            U1 ⊗ₖ rayOuter (PairRayTransport.w1 r) (PairRayTransport.v1 r) := by
          simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext x y
          simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter, Matrix.vecMulVec_apply]
          by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f)
          · simp [hx]
          · simp [hx, PairRayTransport.w1supp r x hx]
        calc (g * g) * onSite (rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r))
            = g * (g * onSite (rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r))) := by
              simp only [Matrix.mul_assoc]
          _ = (g * onSite (pairProj f)) * (U1 ⊗ₖ rayOuter (PairRayTransport.w1 r) (PairRayTransport.v1 r)) := by
              rw [PairRayTransport.gate1 r, Matrix.mul_assoc, hw_in]
          _ = _ := by
              rw [hg_f, Matrix.add_mul]
              simp only [← Matrix.mul_kronecker_mul, hInnMul, Matrix.kronecker_smul]; rfl
      have hgg_v1s : (g * g) * onSite (rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s)) =
          d0 • ((S0 * S1) ⊗ₖ rayOuter (PairRayTransport.w0 s) (PairRayTransport.v1 s)) +
          d1 • ((S1 * S1) ⊗ₖ rayOuter (PairRayTransport.w1 s) (PairRayTransport.v1 s)) := by
        have hw_in : onSite (pairProj f) * (S1 ⊗ₖ rayOuter (PairRayTransport.w1 s) (PairRayTransport.v1 s)) =
            S1 ⊗ₖ rayOuter (PairRayTransport.w1 s) (PairRayTransport.v1 s) := by
          simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1; ext x y
          simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, rayOuter, Matrix.vecMulVec_apply]
          by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f)
          · simp [hx]
          · simp [hx, PairRayTransport.w1supp s x hx]
        calc (g * g) * onSite (rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s))
            = g * (g * onSite (rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s))) := by
              simp only [Matrix.mul_assoc]
          _ = (g * onSite (pairProj f)) * (S1 ⊗ₖ rayOuter (PairRayTransport.w1 s) (PairRayTransport.v1 s)) := by
              rw [PairRayTransport.gate1 s, Matrix.mul_assoc, hw_in]
          _ = _ := by
              rw [hg_f, Matrix.add_mul]
              simp only [← Matrix.mul_kronecker_mul, hInnMul, Matrix.kronecker_smul]; rfl
      have hZero11 (O : QMat) :
          onSite (rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r)) *
            ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g)) *
            onSite (rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s)) = 0 := by
        ext ⟨a, x⟩ ⟨b, y⟩
        simp only [Matrix.zero_apply]
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun c1' _ => Finset.sum_eq_zero fun m2 _ => ?_
        by_cases hm2 : m2 ∈ compSet h.H h.hermitian (PhasePair.comp f)
        · rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine mul_eq_zero_of_left (Finset.sum_eq_zero fun c2' _ => Finset.sum_eq_zero fun m1 _ => ?_) _
          by_cases hm1 : m1 ∈ compSet h.H h.hermitian (PhasePair.comp e)
          · have hne12 : m1 ≠ m2 := fun eq => hef (compSet_eq_of_mem h.hermitian _ _ m1 hm1 (eq ▸ hm2))
            have hH12 : h.H m1 m2 = 0 := by
              by_contra hneH
              exact hef (compSet_eq_of_mem h.hermitian _ _ m2
                (compSet_edge_mem h.hermitian _ m1 m2 hm1 hneH) hm2)
            exact mul_eq_zero_of_right _ (congrFun (congrFun (hZeroGG O m1 m2 hne12 hH12) c2') c1')
          · exact mul_eq_zero_of_left (by simp [onSite, rayOuter, Matrix.vecMulVec_apply,
              hv1supp_r m1 hm1]) _
        · exact mul_eq_zero_of_right _ (by simp [onSite, rayOuter, Matrix.vecMulVec_apply,
            hv1supp_s m2 hm2])
      have hBD_eq (O : QMat) :
          (star b0 * d0) • (S0ᴴ * O * S0) + (star b1 * d1) • (S1ᴴ * O * S1) = 0 := by
        have hW0W1 : rayOuter (PairRayTransport.v1 r) (PairRayTransport.w0 s) *
            rayOuter (PairRayTransport.w1 s) (PairRayTransport.v1 s) = 0 := by
          ext i j; simp only [rayOuter, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k ∈ compSet h.H h.hermitian (PhasePair.comp e)
          · have hNot : k ∉ compSet h.H h.hermitian (PhasePair.comp f) := fun hkf =>
              hef (compSet_eq_of_mem h.hermitian _ _ k hk hkf)
            simp [PairRayTransport.w1supp s k hNot]
          · simp [PairRayTransport.w0supp s k hk]
        have hW1W0 : rayOuter (PairRayTransport.v1 r) (PairRayTransport.w1 s) *
            rayOuter (PairRayTransport.w0 s) (PairRayTransport.v1 s) = 0 := by
          ext i j; simp only [rayOuter, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k ∈ compSet h.H h.hermitian (PhasePair.comp e)
          · have hNot : k ∉ compSet h.H h.hermitian (PhasePair.comp f) := fun hkf =>
              hef (compSet_eq_of_mem h.hermitian _ _ k hk hkf)
            simp [PairRayTransport.w1supp s k hNot]
          · simp [PairRayTransport.w0supp s k hk]
        have hAdjL : onSite (rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r)) * (g * g)ᴴ =
            star b0 • ((S0 * U1)ᴴ ⊗ₖ rayOuter (PairRayTransport.v1 r) (PairRayTransport.w0 s)) +
            star b1 • ((S1 * U1)ᴴ ⊗ₖ rayOuter (PairRayTransport.v1 r) (PairRayTransport.w1 s)) := by
          have h1 := congrArg Matrix.conjTranspose hgg_v1r
          have hRv : (rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r))ᴴ =
              rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r) := by
            ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
          have hRw0 : (rayOuter (PairRayTransport.w0 s) (PairRayTransport.v1 r))ᴴ =
              rayOuter (PairRayTransport.v1 r) (PairRayTransport.w0 s) := by
            ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
          have hRw1 : (rayOuter (PairRayTransport.w1 s) (PairRayTransport.v1 r))ᴴ =
              rayOuter (PairRayTransport.v1 r) (PairRayTransport.w1 s) := by
            ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
          simpa [onSite, Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hRv, hRw0, hRw1] using h1
        have h0 := hZero11 O
        have hRew :
            onSite (rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r)) *
              ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g)) *
              onSite (rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s)) =
            (U1ᴴ * ((star b0 * d0) • (S0ᴴ * O * S0) + (star b1 * d1) • (S1ᴴ * O * S1)) * S1) ⊗ₖ
              rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 s) := by
          calc onSite (rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r)) *
                ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g)) *
                onSite (rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s))
              = (onSite (rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r)) * (g * g)ᴴ) *
                  (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
                  ((g * g) * onSite (rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s))) := by
                simp only [Matrix.mul_assoc]
            _ = (star b0 * d0) • (((S0 * U1)ᴴ * O * (S0 * S1)) ⊗ₖ
                  rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 s)) +
                (star b1 * d1) • (((S1 * U1)ᴴ * O * (S1 * S1)) ⊗ₖ
                  rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 s)) := by
                rw [hAdjL, hgg_v1s]
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                  ← Matrix.mul_kronecker_mul, Matrix.mul_one, hRayMul _ _ _ (PairRayTransport.nw0 s),
                  hRayMul _ _ _ (PairRayTransport.nw1 s), hW0W1, hW1W0, Matrix.kronecker_zero,
                  smul_zero, add_zero, zero_add]
                simp only [mul_comm d0 (star b0), mul_comm d1 (star b1)]
            _ = (U1ᴴ * ((star b0 * d0) • (S0ᴴ * O * S0) + (star b1 * d1) • (S1ᴴ * O * S1)) * S1) ⊗ₖ
                  rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 s) := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
                  Matrix.mul_smul, Matrix.smul_mul, Matrix.add_kronecker, Matrix.smul_kronecker,
                  Matrix.mul_assoc]
        rw [hRew] at h0
        have hv1rne : PairRayTransport.v1 r (PhasePair.u e) ≠ 0 :=
          hv_ne_of_in e _ (Or.inr (PairRayTransport.in1 r))
        have hv1sne : PairRayTransport.v1 s (PhasePair.u f) ≠ 0 :=
          hv_ne_of_in f _ (Or.inr (PairRayTransport.in1 s))
        have hMat0 : U1ᴴ * ((star b0 * d0) • (S0ᴴ * O * S0) + (star b1 * d1) • (S1ᴴ * O * S1)) * S1 = 0 := by
          ext i j
          have he := congrFun (congrFun h0 (i, PhasePair.u e)) (j, PhasePair.u f)
          simp only [Matrix.kroneckerMap_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
            Matrix.zero_apply] at he
          exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero hv1rne (star_ne_zero.mpr hv1sne))
        have hL := congrArg (fun X => U1 * X * S1ᴴ) hMat0
        simp only [Matrix.mul_zero, Matrix.zero_mul] at hL
        have hSimp : U1 * (U1ᴴ * ((star b0 * d0) • (S0ᴴ * O * S0) + (star b1 * d1) • (S1ᴴ * O * S1)) * S1) * S1ᴴ =
            (star b0 * d0) • (S0ᴴ * O * S0) + (star b1 * d1) • (S1ᴴ * O * S1) := by
          calc U1 * (U1ᴴ * ((star b0 * d0) • (S0ᴴ * O * S0) + (star b1 * d1) • (S1ᴴ * O * S1)) * S1) * S1ᴴ
              = (U1 * U1ᴴ) * ((star b0 * d0) • (S0ᴴ * O * S0) + (star b1 * d1) • (S1ᴴ * O * S1)) * (S1 * S1ᴴ) := by
                simp only [Matrix.mul_assoc]
            _ = (star b0 * d0) • (S0ᴴ * O * S0) + (star b1 * d1) • (S1ᴴ * O * S1) := by
                rw [mul_eq_one_comm.mp hU1, mul_eq_one_comm.mp hS1, Matrix.one_mul, Matrix.mul_one]
        exact hSimp.symm.trans hL
      have h1 := hBD_eq 1
      simp only [Matrix.mul_one, hS0, hS1] at h1
      have hSum0 : star b0 * d0 + star b1 * d1 = 0 := by
        simpa using congrFun (congrFun h1 0) 0
      have hZ := hBD_eq pauliZ
      have hOpp : S0ᴴ * pauliZ * S0 = -(S1ᴴ * pauliZ * S1) := by
        rcases hDich with ⟨_, _, h3, h4, _, _, h7, h8⟩ | ⟨_, _, h3, h4, _, _, h7, h8⟩
        · rw [qubit_off_conj_pauliZ S0 hS0 h7 h8, qubit_diag_conj_pauliZ S1 hS1 h3 h4]
        · rw [qubit_diag_conj_pauliZ S0 hS0 h7 h8, qubit_off_conj_pauliZ S1 hS1 h3 h4, neg_neg]
      rw [hOpp, smul_neg] at hZ
      have hDiff0 : star b0 * d0 - star b1 * d1 = 0 := by
        have hS1Z_ne : (S1ᴴ * pauliZ * S1) 0 0 ≠ 0 := by
          rcases hDich with ⟨_, _, h3, h4, _, _, _, _⟩ | ⟨_, _, h3, h4, _, _, _, _⟩
          · rw [qubit_diag_conj_pauliZ S1 hS1 h3 h4]; simp [pauliZ]
          · rw [qubit_off_conj_pauliZ S1 hS1 h3 h4]; simp [pauliZ]
        have he := congrFun (congrFun hZ 0) 0
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply] at he
        have hFact : -(star b0 * d0 * (S1ᴴ * pauliZ * S1) 0 0) +
            star b1 * d1 * (S1ᴴ * pauliZ * S1) 0 0 =
            -(star b0 * d0 - star b1 * d1) * (S1ᴴ * pauliZ * S1) 0 0 := by ring
        rw [hFact] at he
        exact neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hS1Z_ne)
      have hProd0 : star b0 * d0 = 0 := by linear_combination (hSum0 + hDiff0) / 2
      refine ⟨?_, hSum0⟩
      rcases mul_eq_zero.mp hProd0 with hB | hD
      · exact Or.inl (star_eq_zero.mp hB)
      · exact Or.inr hD
    have hb0d0_zero : b0 = 0 ∨ d0 = 0 := hb0d0_and_orth.1
    have hBD_orth : star b0 * d0 + star b1 * d1 = 0 := hb0d0_and_orth.2
    -- Expand `w1 r, w1 s` in `{v0 s, v1 s}` on `f` and match signs of `tQ / tP`!
    have hExpF (w : Bus B → ℂ) (hw : ∀ k, k ∉ compSet h.H h.hermitian (PhasePair.comp f) → w k = 0) :
        w = (∑ k, star (PairRayTransport.v0 s k) * w k) • PairRayTransport.v0 s +
            (∑ k, star (PairRayTransport.v1 s k) * w k) • PairRayTransport.v1 s := by
      have hSumV : rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s) +
          rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s) = pairProj f := by
        rw [PairRayTransport.in0 s, PairRayTransport.in1 s, ← Matrix.mul_add, add_sub_cancel,
          Matrix.mul_one]
      funext x
      have h1 : (pairProj f).mulVec w x = w x := by
        simp only [Matrix.mulVec, dotProduct, pairProj, busProj, mediatorSupportProj, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single x]
        · by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f)
          · simp [hx]
          · simp [hx, hw x hx]
        · intro k _ hkx; simp [Ne.symm hkx]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      rw [← h1, ← hSumV]
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply, add_mul,
        Finset.sum_add_distrib, Finset.sum_mul]
      congr 1 <;> (refine Finset.sum_congr rfl fun k _ => by ring)
    have hw1r_exp : PairRayTransport.w1 r = b0 • PairRayTransport.v0 s + b1 • PairRayTransport.v1 s :=
      hExpF _ (PairRayTransport.w1supp r)
    have hw1s_exp : PairRayTransport.w1 s = d0 • PairRayTransport.v0 s + d1 • PairRayTransport.v1 s :=
      hExpF _ (PairRayTransport.w1supp s)
    have hUorth : ∑ k : Bus B, star (PairRayTransport.v0 s k) * PairRayTransport.v1 s k = 0 := by
      have hMul0 : rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s) *
          rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s) = 0 := by
        rw [PairRayTransport.in0 s, PairRayTransport.in1 s]
        have hComm : P * pairProj f = pairProj f * P := by
          ext x y
          simp only [pairProj, busProj, mediatorSupportProj, Matrix.mul_diagonal, Matrix.diagonal_mul,
            hPForm, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
          by_cases hxy : x = y
          · subst hxy; by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f) <;> simp [hx]
          · simp only [if_neg hxy, zero_add]
            by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f) <;>
              by_cases hy : y ∈ compSet h.H h.hermitian (PhasePair.comp f)
            · simp [hx, hy]
            · have h0 : h.H x y = 0 := by
                by_contra hneH; exact hy (compSet_edge_mem h.hermitian _ x y hx hneH)
              simp [hx, hy, h0]
            · have h0 : h.H x y = 0 := by
                by_contra hneH
                have hHyx : h.H y x ≠ 0 := by
                  have hEq : h.H y x = star (h.H x y) := by
                    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq y) x).symm
                  rw [hEq]; exact star_ne_zero.mpr hneH
                exact hx (compSet_edge_mem h.hermitian _ y x hy hHyx)
              simp [hx, hy, h0]
            · simp [hx, hy]
        calc pairProj f * P * (pairProj f * (1 - P))
            = pairProj f * (P * pairProj f) * (1 - P) := by simp only [Matrix.mul_assoc]
          _ = pairProj f * pairProj f * (P * (1 - P)) := by rw [hComm]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPI, sub_self, Matrix.mul_zero]
      have hE := congrFun (congrFun hMul0 (PhasePair.u f)) (PhasePair.u f)
      rw [hInnMul] at hE
      simp only [Matrix.smul_apply, smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.zero_apply] at hE
      exact (mul_eq_zero.mp hE).resolve_right (mul_ne_zero
        (hv_ne_of_in f _ (Or.inl (PairRayTransport.in0 s)))
        (star_ne_zero.mpr (hv_ne_of_in f _ (Or.inr (PairRayTransport.in1 s)))))
    have hUorth' : ∑ k : Bus B, star (PairRayTransport.v1 s k) * PairRayTransport.v0 s k = 0 := by
      have := congrArg star hUorth; simpa [star_sum, star_mul', mul_comm] using this
    have hNormEqF (w : Bus B → ℂ) (x y : ℂ) (hw : w = x • PairRayTransport.v0 s + y • PairRayTransport.v1 s)
        (hnw : ∑ k, star (w k) * w k = 1) : x * star x + y * star y = 1 := by
      rw [hw] at hnw
      have hEx : ∀ k, star ((x • PairRayTransport.v0 s + y • PairRayTransport.v1 s) k) *
          (x • PairRayTransport.v0 s + y • PairRayTransport.v1 s) k =
          (x * star x) * (star (PairRayTransport.v0 s k) * PairRayTransport.v0 s k) +
          (y * star y) * (star (PairRayTransport.v1 s k) * PairRayTransport.v1 s k) +
          (star x * y) * (star (PairRayTransport.v0 s k) * PairRayTransport.v1 s k) +
          (star y * x) * (star (PairRayTransport.v1 s k) * PairRayTransport.v0 s k) := by
        intro k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul']; ring
      simp_rw [hEx, Finset.sum_add_distrib, ← Finset.mul_sum, PairRayTransport.nv0 s,
        PairRayTransport.nv1 s, hUorth, hUorth'] at hnw
      linear_combination hnw
    have hPQ_off (a : PhasePair h.H h.hermitian) (M0 : CMatrix (Bus B) (Bus B)) (d0' : Bus B → ℝ) (t0 : ℝ)
        (hM0 : M0 = Matrix.diagonal (fun i => (d0' i : ℂ)) + (t0 : ℂ) • h.H) :
        (pairProj a * M0) (PhasePair.u a) (PhasePair.v a) = (t0 : ℂ) * h.H (PhasePair.u a) (PhasePair.v a) := by
      have huM : PhasePair.u a ∈ compSet h.H h.hermitian (PhasePair.comp a) := by
        rw [PhasePair.vertices a]; simp
      simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, huM, ↓reduceIte, one_mul,
        hM0, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct a), zero_add,
        Matrix.smul_apply, smul_eq_mul]
    have hPQ_off_neg (a : PhasePair h.H h.hermitian) (M0 : CMatrix (Bus B) (Bus B)) (d0' : Bus B → ℝ) (t0 : ℝ)
        (hM0 : M0 = Matrix.diagonal (fun i => (d0' i : ℂ)) + (t0 : ℂ) • h.H) :
        (pairProj a * (1 - M0)) (PhasePair.u a) (PhasePair.v a) = -((t0 : ℂ) * h.H (PhasePair.u a) (PhasePair.v a)) := by
      have huM : PhasePair.u a ∈ compSet h.H h.hermitian (PhasePair.comp a) := by
        rw [PhasePair.vertices a]; simp
      simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, huM, ↓reduceIte, one_mul,
        Matrix.sub_apply, Matrix.one_apply_ne (PhasePair.distinct a), zero_sub,
        hM0, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct a), zero_add,
        Matrix.smul_apply, smul_eq_mul]
    -- Orthogonality of `w0 r` and `w0 s` gives `star a0 * c0 + star a1 * c1 = 0`:
    have hAC_orth : star a0 * c0 + star a1 * c1 = 0 := by
      have h1 := hAC_eq 1; simp only [Matrix.mul_one, hU0, hU1] at h1
      simpa using congrFun (congrFun h1 0) 0
    have hNormW0r : a0 * star a0 + a1 * star a1 = 1 := hNormEq _ a0 a1 hw0r_exp (PairRayTransport.nw0 r)
    have hNormW0s : c0 * star c0 + c1 * star c1 = 1 := hNormEq _ c0 c1 hw0s_exp (PairRayTransport.nw0 s)
    have hNormW1r : b0 * star b0 + b1 * star b1 = 1 := hNormEqF _ b0 b1 hw1r_exp (PairRayTransport.nw1 r)
    have hNormW1s : d0 * star d0 + d1 * star d1 = 1 := hNormEqF _ d0 d1 hw1s_exp (PairRayTransport.nw1 s)
    rcases ha0c0_zero with ha0 | hc0
    · -- `a0 = 0` => `w0 r = a1 • v1 r` => `rayOuter (w0 r) (w0 r) = rayOuter (v1 r) (v1 r)` => `tQ = -tP`!
      have ha1_unit : a1 * star a1 = 1 := by simpa [ha0] using hNormW0r
      have hW0r_eq : rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) =
          rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r) := by
        rw [hw0r_exp, ha0, zero_smul, zero_add]; exact hScaleRay a1 ha1_unit _
      have hc1 : c1 = 0 := by
        rw [ha0, star_zero, zero_mul, zero_add] at hAC_orth
        have ha1_ne : a1 ≠ 0 := fun h0 => by simp [h0] at ha1_unit
        exact (mul_eq_zero.mp hAC_orth).resolve_left (star_ne_zero.mpr ha1_ne)
      have hc0_unit : c0 * star c0 = 1 := by simpa [hc1] using hNormW0s
      have hW0s_eq : rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s) =
          rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r) := by
        rw [hw0s_exp, hc1, zero_smul, add_zero]; exact hScaleRay c0 hc0_unit _
      have htQ_neg : tQ = -tP := by
        have hEq := congrFun (congrFun (hW0r_Q.symm.trans (hW0r_eq.trans (PairRayTransport.in1 r)))
          (PhasePair.u e)) (PhasePair.v e)
        rw [hPQ_off e Q dQ tQ hQForm, hPQ_off_neg e P dP tP hPForm] at hEq
        rw [← neg_mul] at hEq
        have hC : (tQ : ℂ) = ((-tP : ℝ) : ℂ) := by
          simpa [Complex.ofReal_neg] using mul_right_cancel₀ (PhasePair.edge e) hEq
        exact Complex.ofReal_injective hC
      -- Now `b0` MUST be `0` (otherwise `d0 = 0` gives `tQ = +tP`, contradicting `tQ = -tP` and `tP ≠ 0`!):
      have hb0 : b0 = 0 := by
        rcases hb0d0_zero with hb0 | hd0
        · exact hb0
        · exfalso
          have hd1_unit : d1 * star d1 = 1 := by simpa [hd0] using hNormW1s
          have hb1 : b1 = 0 := by
            rw [hd0, mul_zero, zero_add] at hBD_orth
            have hd1_ne : d1 ≠ 0 := fun h0 => by simp [h0] at hd1_unit
            exact star_eq_zero.mp ((mul_eq_zero.mp hBD_orth).resolve_right hd1_ne)
          have hb0_unit : b0 * star b0 = 1 := by simpa [hb1] using hNormW1r
          have hW1r_eq : rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) =
              rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s) := by
            rw [hw1r_exp, hb1, zero_smul, add_zero]; exact hScaleRay b0 hb0_unit _
          have htQ_pos : tQ = tP := by
            have hEq := congrFun (congrFun (hW1r_Q.symm.trans (hW1r_eq.trans (PairRayTransport.in0 s)))
              (PhasePair.u f)) (PhasePair.v f)
            rw [hPQ_off f Q dQ tQ hQForm, hPQ_off f P dP tP hPForm] at hEq
            exact Complex.ofReal_injective (mul_right_cancel₀ (PhasePair.edge f) hEq)
          exact htP (by linarith)
      have hb1_unit : b1 * star b1 = 1 := by simpa [hb0] using hNormW1r
      have hW1r_eq : rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) =
          rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s) := by
        rw [hw1r_exp, hb0, zero_smul, zero_add]; exact hScaleRay b1 hb1_unit _
      have hd1 : d1 = 0 := by
        rw [hb0, star_zero, zero_mul, zero_add] at hBD_orth
        have hb1_ne : b1 ≠ 0 := fun h0 => by simp [h0] at hb1_unit
        exact (mul_eq_zero.mp hBD_orth).resolve_left (star_ne_zero.mpr hb1_ne)
      have hd0_unit : d0 * star d0 = 1 := by simpa [hd1] using hNormW1s
      have hW1s_eq : rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s) =
          rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s) := by
        rw [hw1s_exp, hd1, zero_smul, add_zero]; exact hScaleRay d0 hd0_unit _
      exact Or.inr ⟨hW0r_eq, hW0s_eq, hW1r_eq, hW1s_eq⟩
    · -- `c0 = 0` => `w0 s = c1 • v1 r`, `a1 = 0`, `w0 r = a0 • v0 r`, `tQ = +tP`!
      have hc1_unit : c1 * star c1 = 1 := by simpa [hc0] using hNormW0s
      have ha1 : a1 = 0 := by
        rw [hc0, mul_zero, zero_add] at hAC_orth
        have hc1_ne : c1 ≠ 0 := fun h0 => by simp [h0] at hc1_unit
        exact star_eq_zero.mp ((mul_eq_zero.mp hAC_orth).resolve_right hc1_ne)
      have ha0_unit : a0 * star a0 = 1 := by simpa [ha1] using hNormW0r
      have hW0r_eq : rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) =
          rayOuter (PairRayTransport.v0 r) (PairRayTransport.v0 r) := by
        rw [hw0r_exp, ha1, zero_smul, add_zero]; exact hScaleRay a0 ha0_unit _
      have hW0s_eq : rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s) =
          rayOuter (PairRayTransport.v1 r) (PairRayTransport.v1 r) := by
        rw [hw0s_exp, hc0, zero_smul, zero_add]; exact hScaleRay c1 hc1_unit _
      have htQ_pos : tQ = tP := by
        have hEq := congrFun (congrFun (hW0r_Q.symm.trans (hW0r_eq.trans (PairRayTransport.in0 r)))
          (PhasePair.u e)) (PhasePair.v e)
        rw [hPQ_off e Q dQ tQ hQForm, hPQ_off e P dP tP hPForm] at hEq
        exact Complex.ofReal_injective (mul_right_cancel₀ (PhasePair.edge e) hEq)
      have hd0 : d0 = 0 := by
        rcases hb0d0_zero with hb0 | hd0
        · exfalso
          have hb1_unit : b1 * star b1 = 1 := by simpa [hb0] using hNormW1r
          have hW1r_eq : rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) =
              rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s) := by
            rw [hw1r_exp, hb0, zero_smul, zero_add]; exact hScaleRay b1 hb1_unit _
          have htQ_neg : tQ = -tP := by
            have hEq := congrFun (congrFun (hW1r_Q.symm.trans (hW1r_eq.trans (PairRayTransport.in1 s)))
              (PhasePair.u f)) (PhasePair.v f)
            rw [hPQ_off f Q dQ tQ hQForm, hPQ_off_neg f P dP tP hPForm] at hEq
            rw [← neg_mul] at hEq
            have hC : (tQ : ℂ) = ((-tP : ℝ) : ℂ) := by
              simpa [Complex.ofReal_neg] using mul_right_cancel₀ (PhasePair.edge f) hEq
            exact Complex.ofReal_injective hC
          exact htP (by linarith)
        · exact hd0
      have hd1_unit : d1 * star d1 = 1 := by simpa [hd0] using hNormW1s
      have hb1 : b1 = 0 := by
        rw [hd0, mul_zero, zero_add] at hBD_orth
        have hd1_ne : d1 ≠ 0 := fun h0 => by simp [h0] at hd1_unit
        exact star_eq_zero.mp ((mul_eq_zero.mp hBD_orth).resolve_right hd1_ne)
      have hb0_unit : b0 * star b0 = 1 := by simpa [hb1] using hNormW1r
      have hW1r_eq : rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) =
          rayOuter (PairRayTransport.v0 s) (PairRayTransport.v0 s) := by
        rw [hw1r_exp, hb1, zero_smul, add_zero]; exact hScaleRay b0 hb0_unit _
      have hW1s_eq : rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s) =
          rayOuter (PairRayTransport.v1 s) (PairRayTransport.v1 s) := by
        rw [hw1s_exp, hd0, zero_smul, zero_add]; exact hScaleRay d1 hd1_unit _
      exact Or.inl ⟨hW0r_eq, hW0s_eq, hW1r_eq, hW1s_eq⟩
  -- Step 5: Evaluate `(g * g)ᴴ * (Matrix.single 0 1 1 ⊗ 1) * (g * g)` on `e` and `f` via `hAnn(g*g, X_diff)`!
  -- First notice that in BOTH Case 1 (`tQ = +tP`) and Case 2 (`tQ = -tP`), we get explicit formulas for
  -- `B^{g²}_e(O)` and `B^{g²}_f(O)`:
  --   Case 1: `B^{g²}_e(O) = tP H_e • ((U0²)ᴴ O (U0²) - (S0 U1)ᴴ O (S0 U1))`,
  --           `B^{g²}_f(O) = tP H_f • ((U1 S0)ᴴ O (U1 S0) - (S1²)ᴴ O (S1²))`!
  --   Case 2: `B^{g²}_e(O) = tP H_e • ((U1 U0)ᴴ O (U1 U0) - (S1 U1)ᴴ O (S1 U1))`,
  --           `B^{g²}_f(O) = tP H_f • ((U0 S0)ᴴ O (U0 S0) - (S0 S1)ᴴ O (S0 S1))`!
  -- And `hAnn (g * g, X_diff)` forces the `(0, 1)` entry of `B^{g²}_e(single 0 1 1)/H_e - B^{g²}_f(single 0 1 1)/H_f`
  -- to be `0` (since `pauliZ 0 1 = 0`!)!
  have hGG_diff_01 (O : QMat) :
      (h.H (PhasePair.u f) (PhasePair.v f) •
        siteBlock ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g)) (PhasePair.u e) (PhasePair.v e) -
       h.H (PhasePair.u e) (PhasePair.v e) •
        siteBlock ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g)) (PhasePair.u f) (PhasePair.v f)) 0 1 = 0 := by
    obtain ⟨C, hC⟩ := eq_tilted_localA_offDiagonal_phase_mod_Z ctx h (g * g) hggMem O
    obtain ⟨ze, hze⟩ := hC (PhasePair.u e) (PhasePair.v e) (PhasePair.distinct e)
    obtain ⟨zf, hzf⟩ := hC (PhasePair.u f) (PhasePair.v f) (PhasePair.distinct f)
    have h1 := congrFun (congrFun hze 0) 1
    have h2 := congrFun (congrFun hzf 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero] at h1 h2
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [siteBlock] at h1 h2 ⊢
    rw [h1, h2]; ring
  -- Helper: compute `(g*g)ᴴ * (O ⊗ 1) * (g*g)` sandwiched by `onSite (pairProj e)` from ray transport!
  have hQuadBlock (a : PhasePair h.H h.hermitian) (va vb : Bus B → ℂ) (wa wb : Bus B → ℂ)
      (Ua Ub : QMat) (hva : ∑ k, star (va k) * va k = 1) (hvb : ∑ k, star (vb k) * vb k = 1)
      (hwa : ∑ k, star (wa k) * wa k = 1) (hwb : ∑ k, star (wb k) * wb k = 1)
      (hWperp : rayOuter va wa * rayOuter wb vb = 0)
      (hWperp' : rayOuter vb wb * rayOuter wa va = 0)
      (hInA : rayOuter va va = pairProj a * P) (hInB : rayOuter vb vb = pairProj a * (1 - P))
      (hGA : (g * g) * onSite (rayOuter va va) = Ua ⊗ₖ rayOuter wa va)
      (hGB : (g * g) * onSite (rayOuter vb vb) = Ub ⊗ₖ rayOuter wb vb)
      (O : QMat) :
      siteBlock ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g))
        (PhasePair.u a) (PhasePair.v a) =
      ((tP : ℂ) * h.H (PhasePair.u a) (PhasePair.v a)) • (Uaᴴ * O * Ua - Ubᴴ * O * Ub) := by
    have hProj : onSite (pairProj a) = onSite (rayOuter va va) + onSite (rayOuter vb vb) := by
      simp only [onSite, ← Matrix.kronecker_add]; congr 1
      rw [hInA, hInB, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    have hAdjG (v w : Bus B → ℂ) (U : QMat) (hG : (g * g) * onSite (rayOuter v v) = U ⊗ₖ rayOuter w v) :
        onSite (rayOuter v v) * (g * g)ᴴ = Uᴴ ⊗ₖ rayOuter v w := by
      have h1 := congrArg Matrix.conjTranspose hG
      have hRv : (rayOuter v v)ᴴ = rayOuter v v := by
        ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      have hRwv : (rayOuter w v)ᴴ = rayOuter v w := by
        ext x y; simp [rayOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      simpa [onSite, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, hRv, hRwv] using h1
    have hSand :
        onSite (pairProj a) * ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g)) *
          onSite (pairProj a) =
        (Uaᴴ * O * Ua) ⊗ₖ rayOuter va va + (Ubᴴ * O * Ub) ⊗ₖ rayOuter vb vb := by
      have hL : onSite (pairProj a) * (g * g)ᴴ =
          Uaᴴ ⊗ₖ rayOuter va wa + Ubᴴ ⊗ₖ rayOuter vb wb := by
        rw [hProj, Matrix.add_mul, hAdjG _ _ _ hGA, hAdjG _ _ _ hGB]
      have hR : (g * g) * onSite (pairProj a) =
          Ua ⊗ₖ rayOuter wa va + Ub ⊗ₖ rayOuter wb vb := by
        rw [hProj, Matrix.mul_add, hGA, hGB]
      calc onSite (pairProj a) * ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g)) *
            onSite (pairProj a)
          = (onSite (pairProj a) * (g * g)ᴴ) * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
              ((g * g) * onSite (pairProj a)) := by simp only [Matrix.mul_assoc]
        _ = (Uaᴴ * O * Ua) ⊗ₖ rayOuter va va + (Ubᴴ * O * Ub) ⊗ₖ rayOuter vb vb := by
            rw [hL, hR]
            simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
              hRayMul _ _ _ hwa, hRayMul _ _ _ hwb, hWperp, hWperp', Matrix.kronecker_zero,
              add_zero, zero_add]
    have huMem : PhasePair.u a ∈ compSet h.H h.hermitian (PhasePair.comp a) := by
      rw [PhasePair.vertices a]; simp
    have hvMem : PhasePair.v a ∈ compSet h.H h.hermitian (PhasePair.comp a) := by
      rw [PhasePair.vertices a]; simp
    ext i j
    have hE := congrFun (congrFun hSand (i, PhasePair.u a)) (j, PhasePair.v a)
    have hL : (onSite (pairProj a) * ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g)) *
        onSite (pairProj a)) (i, PhasePair.u a) (j, PhasePair.v a) =
        ((g * g)ᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * g)) (i, PhasePair.u a) (j, PhasePair.v a) := by
      have hMulL (X : SiteGate B) : (onSite (pairProj a) * X) (i, PhasePair.u a) (j, PhasePair.v a) =
          X (i, PhasePair.u a) (j, PhasePair.v a) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single (PhasePair.u a)]
        · simp [onSite, pairProj, busProj, mediatorSupportProj, huMem]
        · intro m _ hm; simp [onSite, pairProj, busProj, mediatorSupportProj, hm.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro q _ hq; refine Finset.sum_eq_zero fun m _ => by simp [onSite, hq.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [Matrix.mul_assoc, hMulL]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j, Finset.sum_eq_single (PhasePair.v a)]
      · simp [onSite, pairProj, busProj, mediatorSupportProj, hvMem]
      · intro m _ hm; simp [onSite, pairProj, busProj, mediatorSupportProj, hm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro q _ hq; refine Finset.sum_eq_zero fun m _ => by simp [onSite, hq]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hL, hInA, hInB] at hE
    have hP0 : (pairProj a * P) (PhasePair.u a) (PhasePair.v a) =
        (tP : ℂ) * h.H (PhasePair.u a) (PhasePair.v a) := by
      simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, huMem, ↓reduceIte, one_mul,
        hPForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct a), zero_add,
        Matrix.smul_apply, smul_eq_mul]
    have hP1 : (pairProj a * (1 - P)) (PhasePair.u a) (PhasePair.v a) =
        -((tP : ℂ) * h.H (PhasePair.u a) (PhasePair.v a)) := by
      simp only [pairProj, busProj, mediatorSupportProj, Matrix.diagonal_mul, huMem, ↓reduceIte, one_mul,
        Matrix.sub_apply, Matrix.one_apply_ne (PhasePair.distinct a), zero_sub,
        hPForm, Matrix.add_apply, Matrix.diagonal_apply_ne _ (PhasePair.distinct a), zero_add,
        Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, hP0, hP1] at hE
    simp only [siteBlock, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination hE
  -- Helper: from `rayOuter w w = rayOuter v v`, deduce `g * (U ⊗ rayOuter w v')` = `(V * U) ⊗ rayOuter w' v'`
  -- (up to the phase `⟨v | w⟩` which cancels in `(V U)ᴴ O (V U)`!).
  have hStepGG (v1 v2 w1 w2 : Bus B → ℂ) (Ua Ub : QMat)
      (hv2 : ∑ k, star (v2 k) * v2 k = 1) (hw1 : ∑ k, star (w1 k) * w1 k = 1)
      (hMatch : rayOuter w1 w1 = rayOuter v2 v2)
      (hG1 : g * onSite (rayOuter v1 v1) = Ua ⊗ₖ rayOuter w1 v1)
      (hG2 : g * onSite (rayOuter v2 v2) = Ub ⊗ₖ rayOuter w2 v2) :
      ∃ z : ℂ, z * star z = 1 ∧
        (g * g) * onSite (rayOuter v1 v1) = (z • (Ub * Ua)) ⊗ₖ rayOuter w2 v1 := by
    let z : ℂ := ∑ k : Bus B, star (v2 k) * w1 k
    have hz_unit : z * star z = 1 := by
      have hM : rayOuter v2 v2 * rayOuter w1 w1 = rayOuter v2 v2 := by
        rw [hMatch]; exact hRayMul v2 v2 v2 hv2
      have hTr1 : (rayOuter v2 v2 * rayOuter w1 w1).trace = z * star z := by
        rw [hInnMul, Matrix.trace_smul, smul_eq_mul]
        change z * (rayOuter v2 w1).trace = z * star z
        congr 1
        simp only [Matrix.trace, Matrix.diag_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
          z, star_sum, star_mul', star_star, mul_comm]
      have hTr2 : (rayOuter v2 v2).trace = 1 := by
        simp only [Matrix.trace, Matrix.diag_apply, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply]
        simpa [mul_comm] using hv2
      rw [hM, hTr2] at hTr1; exact hTr1.symm
    refine ⟨z, hz_unit, ?_⟩
    have hProjW : onSite (rayOuter v2 v2) * (Ua ⊗ₖ rayOuter w1 v1) = Ua ⊗ₖ rayOuter w1 v1 := by
      rw [← hMatch]
      simp only [onSite, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hRayMul w1 w1 v1 hw1]
    calc (g * g) * onSite (rayOuter v1 v1)
        = g * (g * onSite (rayOuter v1 v1)) := by simp only [Matrix.mul_assoc]
      _ = g * (onSite (rayOuter v2 v2) * (Ua ⊗ₖ rayOuter w1 v1)) := by rw [hG1, hProjW]
      _ = (g * onSite (rayOuter v2 v2)) * (Ua ⊗ₖ rayOuter w1 v1) := by simp only [Matrix.mul_assoc]
      _ = (Ub ⊗ₖ rayOuter w2 v2) * (Ua ⊗ₖ rayOuter w1 v1) := by rw [hG2]
      _ = (Ub * Ua) ⊗ₖ (z • rayOuter w2 v1) := by
          simp only [← Matrix.mul_kronecker_mul, hInnMul]; rfl
      _ = (z • (Ub * Ua)) ⊗ₖ rayOuter w2 v1 := by
          rw [Matrix.kronecker_smul, Matrix.smul_kronecker]
  -- Helper: compute `((z • U)ᴴ * O * (z • U))` = `Uᴴ * O * U` when `z * star z = 1`!
  have hUnphase (z : ℂ) (hz : z * star z = 1) (U O : QMat) :
      (z • U)ᴴ * O * (z • U) = Uᴴ * O * U := by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hz, one_smul]
  -- Helper: for diagonal unitaries `D0, D1` (`Tr(D0ᴴ D1) = 0`) and off-diagonal unitaries `F0, F1` (`Tr(F0ᴴ F1) = 0`),
  -- extract the exact `(0, 1)` entry of `(D0²)ᴴ |0><1| (D0²) + (D1²)ᴴ |0><1| (D1²) - (F0 F1)ᴴ |0><1| (F0 F1) - (F1 F0)ᴴ |0><1| (F1 F0)`
  -- and `(F1 D0)ᴴ |0><1| (F1 D0) ...`!
  have hPhaseKill (D0 D1 F0 F1 : QMat)
      (hD0 : D0ᴴ * D0 = 1) (hD1 : D1ᴴ * D1 = 1) (hF0 : F0ᴴ * F0 = 1) (hF1 : F1ᴴ * F1 = 1)
      (hD0_01 : D0 0 1 = 0) (hD0_10 : D0 1 0 = 0) (hD1_01 : D1 0 1 = 0) (hD1_10 : D1 1 0 = 0)
      (hF0_00 : F0 0 0 = 0) (hF0_11 : F0 1 1 = 0) (hF1_00 : F1 0 0 = 0) (hF1_11 : F1 1 1 = 0)
      (hOrthD : (D0ᴴ * D1).trace = 0) (hOrthF : (F0ᴴ * F1).trace = 0) :
      (((D0 * D0)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (D0 * D0) -
        (F0 * F1)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (F0 * F1)) -
       ((F1 * F0)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (F1 * F0) -
        (D1 * D1)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (D1 * D1))) 0 1 =
      2 * (star (D0 0 0) ^ 2 * D0 1 1 ^ 2 + 1) ∧
      (((F1 * D0)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (F1 * D0) -
        (D1 * F1)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (D1 * F1)) -
       ((D0 * F0)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (D0 * F0) -
        (F0 * D1)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (F0 * D1))) 0 1 =
      2 * (star (F1 1 0) * F1 0 1 *
        (star (D0 0 0) * D0 1 1 + D0 0 0 * star (D0 1 1))) ∧
      (((F0 * F0)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (F0 * F0) -
        (D1 * D0)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (D1 * D0)) -
       ((D0 * D1)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (D0 * D1) -
        (F1 * F1)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (F1 * F1))) 0 1 =
      2 * (star (D0 0 0) ^ 2 * D0 1 1 ^ 2 + 1) ∧
      (((D0 * F0)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (D0 * F0) -
        (F1 * D0)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (F1 * D0)) -
       ((F0 * D1)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (F0 * D1) -
        (D1 * F1)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (D1 * F1))) 0 1 =
      2 * (star (F0 1 0) * F0 0 1 *
        (star (D0 0 0) * D0 1 1 + D0 0 0 * star (D0 1 1))) := by
    have hD0_u0 : star (D0 0 0) * D0 0 0 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hD0_10] using
        congrFun (congrFun hD0 0) 0
    have hD0_u1 : star (D0 1 1) * D0 1 1 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hD0_01] using
        congrFun (congrFun hD0 1) 1
    have hD1_u0 : star (D1 0 0) * D1 0 0 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hD1_10] using
        congrFun (congrFun hD1 0) 0
    have hD1_u1 : star (D1 1 1) * D1 1 1 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hD1_01] using
        congrFun (congrFun hD1 1) 1
    have hF0_u0 : star (F0 1 0) * F0 1 0 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hF0_00] using
        congrFun (congrFun hF0 0) 0
    have hF0_u1 : star (F0 0 1) * F0 0 1 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hF0_11] using
        congrFun (congrFun hF0 1) 1
    have hF1_u0 : star (F1 1 0) * F1 1 0 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hF1_00] using
        congrFun (congrFun hF1 0) 0
    have hF1_u1 : star (F1 0 1) * F1 0 1 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hF1_11] using
        congrFun (congrFun hF1 1) 1
    have hRelD : star (D1 0 0) * D1 1 1 = -(star (D0 0 0) * D0 1 1) := by
      have hTr : star (D0 0 0) * D1 0 0 + star (D0 1 1) * D1 1 1 = 0 := by
        simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, hD0_01, hD0_10, hD1_01, hD1_10] using hOrthD
      calc star (D1 0 0) * D1 1 1
          = (star (D0 1 1) * D0 1 1) * (star (D1 0 0) * D1 1 1) := by rw [hD0_u1, one_mul]
        _ = star (D1 0 0) * D0 1 1 * (star (D0 1 1) * D1 1 1) := by ring
        _ = star (D1 0 0) * D0 1 1 * (-(star (D0 0 0) * D1 0 0)) := by
            rw [eq_neg_of_add_eq_zero_right hTr]
        _ = -(star (D1 0 0) * D1 0 0) * (star (D0 0 0) * D0 1 1) := by ring
        _ = -(star (D0 0 0) * D0 1 1) := by rw [hD1_u0]; ring
    have hRelF : star (F0 1 0) * F0 0 1 = -(star (F1 1 0) * F1 0 1) := by
      have hTr : star (F0 1 0) * F1 1 0 + star (F0 0 1) * F1 0 1 = 0 := by
        simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, hF0_00, hF0_11, hF1_00, hF1_11, add_comm] using hOrthF
      have hTrS : F0 1 0 * star (F1 1 0) + F0 0 1 * star (F1 0 1) = 0 := by
        have := congrArg star hTr; simpa [star_mul', mul_comm] using this
      calc star (F0 1 0) * F0 0 1
          = (star (F1 0 1) * F1 0 1) * (star (F0 1 0) * F0 0 1) := by rw [hF1_u1, one_mul]
        _ = star (F0 1 0) * F1 0 1 * (F0 0 1 * star (F1 0 1)) := by ring
        _ = star (F0 1 0) * F1 0 1 * (-(F0 1 0 * star (F1 1 0))) := by
            rw [eq_neg_of_add_eq_zero_right hTrS]
        _ = -(star (F0 1 0) * F0 1 0) * (star (F1 1 0) * F1 0 1) := by ring
        _ = -(star (F1 1 0) * F1 0 1) := by rw [hF0_u0]; ring
    have hRelF_prod : star (F0 0 1) * star (F1 1 0) * (F0 1 0 * F1 0 1) = -1 := by
      have h1 : (star (F0 1 0) * F0 0 1) * (F1 1 0 * star (F1 0 1)) = -1 := by
        rw [hRelF]
        calc -(star (F1 1 0) * F1 0 1) * (F1 1 0 * star (F1 0 1))
            = -((star (F1 1 0) * F1 1 0) * (star (F1 0 1) * F1 0 1)) := by ring
          _ = -1 := by rw [hF1_u0, hF1_u1]; ring
      have h2 := congrArg star h1
      simp only [star_mul', star_star, star_neg, star_one] at h2
      linear_combination h2
    have hQuad01 (U : QMat) :
        (Uᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * U) 0 1 = star (U 0 0) * U 1 1 := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two]
    have hQuad10 (U : QMat) :
        (Uᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * U) 0 1 = star (U 1 0) * U 0 1 := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.sub_apply, hQuad01]
      have hD0sq0 : (D0 * D0) 0 0 = D0 0 0 * D0 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD0_01, hD0_10]
      have hD0sq1 : (D0 * D0) 1 1 = D0 1 1 * D0 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD0_01, hD0_10]
      have hD1sq0 : (D1 * D1) 0 0 = D1 0 0 * D1 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD1_01, hD1_10]
      have hD1sq1 : (D1 * D1) 1 1 = D1 1 1 * D1 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD1_01, hD1_10]
      have hF01_0 : (F0 * F1) 0 0 = F0 0 1 * F1 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hF0_00, hF1_00]
      have hF01_1 : (F0 * F1) 1 1 = F0 1 0 * F1 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hF0_11, hF1_11]
      have hF10_0 : (F1 * F0) 0 0 = F1 0 1 * F0 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hF0_00, hF1_00]
      have hF10_1 : (F1 * F0) 1 1 = F1 1 0 * F0 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hF0_11, hF1_11]
      rw [hD0sq0, hD0sq1, hD1sq0, hD1sq1, hF01_0, hF01_1, hF10_0, hF10_1]
      have hD1sq : star (D1 0 0 * D1 0 0) * (D1 1 1 * D1 1 1) = star (D0 0 0) ^ 2 * D0 1 1 ^ 2 := by
        have h1 : star (D1 0 0 * D1 0 0) * (D1 1 1 * D1 1 1) = (star (D1 0 0) * D1 1 1) ^ 2 := by
          simp only [star_mul']; ring
        rw [h1, hRelD]; ring
      have hF01_val : star (F0 0 1 * F1 1 0) * (F0 1 0 * F1 0 1) = -1 := by
        simpa [star_mul'] using hRelF_prod
      have hF10_val : star (F1 0 1 * F0 1 0) * (F1 1 0 * F0 0 1) = -1 := by
        have h2 := congrArg star hF01_val
        simp only [star_mul', star_star, star_neg, star_one] at h2 ⊢
        linear_combination h2
      rw [hD1sq, hF01_val, hF10_val]
      simp only [star_mul']; ring
    · simp only [Matrix.sub_apply, hQuad10]
      have hF1D0_10 : (F1 * D0) 1 0 = F1 1 0 * D0 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD0_10, hF1_11]
      have hF1D0_01 : (F1 * D0) 0 1 = F1 0 1 * D0 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD0_01, hF1_00]
      have hD1F1_10 : (D1 * F1) 1 0 = D1 1 1 * F1 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD1_10, hF1_00]
      have hD1F1_01 : (D1 * F1) 0 1 = D1 0 0 * F1 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD1_01, hF1_11]
      have hD0F0_10 : (D0 * F0) 1 0 = D0 1 1 * F0 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD0_10, hF0_00]
      have hD0F0_01 : (D0 * F0) 0 1 = D0 0 0 * F0 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD0_01, hF0_11]
      have hF0D1_10 : (F0 * D1) 1 0 = F0 1 0 * D1 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD1_10, hF0_11]
      have hF0D1_01 : (F0 * D1) 0 1 = F0 0 1 * D1 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD1_01, hF0_00]
      rw [hF1D0_10, hF1D0_01, hD1F1_10, hD1F1_01, hD0F0_10, hD0F0_01, hF0D1_10, hF0D1_01]
      have hRelD_conj : star (D1 1 1) * D1 0 0 = -(star (D0 1 1) * D0 0 0) := by
        have := congrArg star hRelD; simp only [star_mul', star_star, star_neg] at this
        linear_combination this
      simp only [star_mul']
      have hT1 : star (F1 1 0) * star (D0 0 0) * (F1 0 1 * D0 1 1) =
          (star (F1 1 0) * F1 0 1) * (star (D0 0 0) * D0 1 1) := by ring
      have hT2 : star (D1 1 1) * star (F1 1 0) * (D1 0 0 * F1 0 1) =
          (star (F1 1 0) * F1 0 1) * (-(star (D0 1 1) * D0 0 0)) := by
        rw [← hRelD_conj]; ring
      have hT3 : star (D0 1 1) * star (F0 1 0) * (D0 0 0 * F0 0 1) =
          (-(star (F1 1 0) * F1 0 1)) * (star (D0 1 1) * D0 0 0) := by
        rw [← hRelF]; ring
      have hT4 : star (F0 1 0) * star (D1 0 0) * (F0 0 1 * D1 1 1) =
          (-(star (F1 1 0) * F1 0 1)) * (-(star (D0 0 0) * D0 1 1)) := by
        rw [← hRelF, ← hRelD]; ring
      rw [hT1, hT2, hT3, hT4]; ring
    · simp only [Matrix.sub_apply, hQuad01]
      have hF0sq0 : (F0 * F0) 0 0 = F0 0 1 * F0 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hF0_00]
      have hF0sq1 : (F0 * F0) 1 1 = F0 1 0 * F0 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hF0_11]
      have hF1sq0 : (F1 * F1) 0 0 = F1 0 1 * F1 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hF1_00]
      have hF1sq1 : (F1 * F1) 1 1 = F1 1 0 * F1 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hF1_11]
      have hD10_0 : (D1 * D0) 0 0 = D1 0 0 * D0 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD0_10, hD1_01]
      have hD10_1 : (D1 * D0) 1 1 = D1 1 1 * D0 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD0_01, hD1_10]
      have hD01_0 : (D0 * D1) 0 0 = D0 0 0 * D1 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD0_01, hD1_10]
      have hD01_1 : (D0 * D1) 1 1 = D0 1 1 * D1 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD0_10, hD1_01]
      rw [hF0sq0, hF0sq1, hF1sq0, hF1sq1, hD10_0, hD10_1, hD01_0, hD01_1]
      have hF0v : star (F0 0 1 * F0 1 0) * (F0 1 0 * F0 0 1) = 1 := by
        calc star (F0 0 1 * F0 1 0) * (F0 1 0 * F0 0 1)
            = (star (F0 0 1) * F0 0 1) * (star (F0 1 0) * F0 1 0) := by simp only [star_mul']; ring
          _ = 1 := by rw [hF0_u1, hF0_u0, mul_one]
      have hF1v : star (F1 0 1 * F1 1 0) * (F1 1 0 * F1 0 1) = 1 := by
        calc star (F1 0 1 * F1 1 0) * (F1 1 0 * F1 0 1)
            = (star (F1 0 1) * F1 0 1) * (star (F1 1 0) * F1 1 0) := by simp only [star_mul']; ring
          _ = 1 := by rw [hF1_u1, hF1_u0, mul_one]
      have hD10v : star (D1 0 0 * D0 0 0) * (D1 1 1 * D0 1 1) = -(star (D0 0 0) ^ 2 * D0 1 1 ^ 2) := by
        calc star (D1 0 0 * D0 0 0) * (D1 1 1 * D0 1 1)
            = (star (D1 0 0) * D1 1 1) * (star (D0 0 0) * D0 1 1) := by simp only [star_mul']; ring
          _ = -(star (D0 0 0) * D0 1 1) * (star (D0 0 0) * D0 1 1) := by rw [hRelD]
          _ = -(star (D0 0 0) ^ 2 * D0 1 1 ^ 2) := by ring
      have hD01v : star (D0 0 0 * D1 0 0) * (D0 1 1 * D1 1 1) = -(star (D0 0 0) ^ 2 * D0 1 1 ^ 2) := by
        calc star (D0 0 0 * D1 0 0) * (D0 1 1 * D1 1 1)
            = (star (D1 0 0) * D1 1 1) * (star (D0 0 0) * D0 1 1) := by simp only [star_mul']; ring
          _ = -(star (D0 0 0) * D0 1 1) * (star (D0 0 0) * D0 1 1) := by rw [hRelD]
          _ = -(star (D0 0 0) ^ 2 * D0 1 1 ^ 2) := by ring
      rw [hF0v, hF1v, hD10v, hD01v]; ring
    · simp only [Matrix.sub_apply, hQuad10]
      have hD0F0_10 : (D0 * F0) 1 0 = D0 1 1 * F0 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD0_10, hF0_00]
      have hD0F0_01 : (D0 * F0) 0 1 = D0 0 0 * F0 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD0_01, hF0_11]
      have hF1D0_10 : (F1 * D0) 1 0 = F1 1 0 * D0 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD0_10, hF1_11]
      have hF1D0_01 : (F1 * D0) 0 1 = F1 0 1 * D0 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD0_01, hF1_00]
      have hF0D1_10 : (F0 * D1) 1 0 = F0 1 0 * D1 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD1_10, hF0_11]
      have hF0D1_01 : (F0 * D1) 0 1 = F0 0 1 * D1 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD1_01, hF0_00]
      have hD1F1_10 : (D1 * F1) 1 0 = D1 1 1 * F1 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD1_10, hF1_00]
      have hD1F1_01 : (D1 * F1) 0 1 = D1 0 0 * F1 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, hD1_01, hF1_11]
      rw [hD0F0_10, hD0F0_01, hF1D0_10, hF1D0_01, hF0D1_10, hF0D1_01, hD1F1_10, hD1F1_01]
      have hRelD_conj : star (D1 1 1) * D1 0 0 = -(star (D0 1 1) * D0 0 0) := by
        have := congrArg star hRelD; simp only [star_mul', star_star, star_neg] at this
        linear_combination this
      have hRelF' : star (F1 1 0) * F1 0 1 = -(star (F0 1 0) * F0 0 1) := by
        rw [hRelF, neg_neg]
      simp only [star_mul']
      have hT1 : star (D0 1 1) * star (F0 1 0) * (D0 0 0 * F0 0 1) =
          (star (F0 1 0) * F0 0 1) * (star (D0 1 1) * D0 0 0) := by ring
      have hT2 : star (F1 1 0) * star (D0 0 0) * (F1 0 1 * D0 1 1) =
          (-(star (F0 1 0) * F0 0 1)) * (star (D0 0 0) * D0 1 1) := by
        rw [← hRelF']; ring
      have hT3 : star (F0 1 0) * star (D1 0 0) * (F0 0 1 * D1 1 1) =
          (star (F0 1 0) * F0 0 1) * (-(star (D0 0 0) * D0 1 1)) := by
        rw [← hRelD]; ring
      have hT4 : star (D1 1 1) * star (F1 1 0) * (D1 0 0 * F1 0 1) =
          (-(star (F0 1 0) * F0 0 1)) * (-(star (D0 1 1) * D0 0 0)) := by
        rw [← hRelF', ← hRelD_conj]; ring
      rw [hT1, hT2, hT3, hT4]; ring
  -- Also note `Tr(U0ᴴ S1) = 0` and `Tr(U1ᴴ S0) = 0` follow immediately from `hMc (Matrix.single 0 1 1) = 0`!
  have h0S1_and_1S0 : (U0ᴴ * S1).trace = 0 ∧ (U1ᴴ * S0).trace = 0 := by
    have hTr01 : (pauliZ * (Matrix.single 0 1 (1 : ℂ) : QMat)).trace = 0 := by
      rw [Matrix.trace_mul_single]; simp [pauliZ]
    have hM01 := hMc ((Matrix.single 0 1 (1 : ℂ) : QMat))
    rw [hTr01, mul_zero, zero_smul] at hM01
    have hQuad01 (U : QMat) :
        (Uᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * U) 0 1 = star (U 0 0) * U 1 1 := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two]
    have hQuad10 (U : QMat) :
        (Uᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * U) 1 0 = star (U 0 1) * U 1 0 := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two]
    have hE01 := congrFun (congrFun hM01 0) 1
    have hE10 := congrFun (congrFun hM01 1) 0
    simp only [M, Matrix.sub_apply, Matrix.zero_apply, hQuad01, hQuad10] at hE01 hE10
    rcases hDich with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · simp only [h5, h7, star_zero, zero_mul, sub_zero, zero_sub] at hE01
      simp only [h1, h3, star_zero, zero_mul, sub_zero, zero_sub] at hE10
      have hU0_u0 : star (U0 0 0) * U0 0 0 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h2] using
          congrFun (congrFun hU0 0) 0
      have hS1_u0 : star (S1 0 0) * S1 0 0 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h4] using
          congrFun (congrFun hS1 0) 0
      have hU1_u1 : star (U1 0 1) * U1 0 1 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h6] using
          congrFun (congrFun hU1 1) 1
      have hS0_u1 : star (S0 0 1) * S0 0 1 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h8] using
          congrFun (congrFun hS0 1) 1
      constructor
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, h1, h2, h3, h4, mul_zero, add_zero, zero_add]
        have hRel : star (U0 0 0) * U0 1 1 + star (S1 0 0) * S1 1 1 = 0 := by linear_combination hE01
        have hS1_u1_ne : star (S1 0 0) * U0 1 1 ≠ 0 := by
          intro hz
          rcases mul_eq_zero.mp hz with h0 | h0
          · rw [h0, zero_mul] at hS1_u0; exact zero_ne_one hS1_u0
          · have hU0_u1 : star (U0 1 1) * U0 1 1 = 1 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h1] using
                congrFun (congrFun hU0 1) 1
            rw [h0, mul_zero] at hU0_u1; exact zero_ne_one hU0_u1
        have hProd : (star (S1 0 0) * U0 1 1) * (star (U0 0 0) * S1 0 0 + star (U0 1 1) * S1 1 1) = 0 := by
          have hU0_u1 : star (U0 1 1) * U0 1 1 = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h1] using
              congrFun (congrFun hU0 1) 1
          calc (star (S1 0 0) * U0 1 1) * (star (U0 0 0) * S1 0 0 + star (U0 1 1) * S1 1 1)
              = (star (S1 0 0) * S1 0 0) * (star (U0 0 0) * U0 1 1) +
                (star (U0 1 1) * U0 1 1) * (star (S1 0 0) * S1 1 1) := by ring
            _ = star (U0 0 0) * U0 1 1 + star (S1 0 0) * S1 1 1 := by rw [hS1_u0, hU0_u1]; ring
            _ = 0 := hRel
        exact (mul_eq_zero.mp hProd).resolve_left hS1_u1_ne
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, h5, h6, h7, h8, mul_zero, add_zero, zero_add]
        have hRel : star (U1 0 1) * U1 1 0 + star (S0 0 1) * S0 1 0 = 0 := by linear_combination -hE10
        have hS0_ne : star (S0 0 1) * U1 1 0 ≠ 0 := by
          intro hz
          rcases mul_eq_zero.mp hz with h0 | h0
          · rw [h0, zero_mul] at hS0_u1; exact zero_ne_one hS0_u1
          · have hU1_u0 : star (U1 1 0) * U1 1 0 = 1 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h5] using
                congrFun (congrFun hU1 0) 0
            rw [h0, mul_zero] at hU1_u0; exact zero_ne_one hU1_u0
        have hProd : (star (S0 0 1) * U1 1 0) * (star (U1 1 0) * S0 1 0 + star (U1 0 1) * S0 0 1) = 0 := by
          have hU1_u0 : star (U1 1 0) * U1 1 0 = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h5] using
              congrFun (congrFun hU1 0) 0
          calc (star (S0 0 1) * U1 1 0) * (star (U1 1 0) * S0 1 0 + star (U1 0 1) * S0 0 1)
              = (star (U1 1 0) * U1 1 0) * (star (S0 0 1) * S0 1 0) +
                (star (S0 0 1) * S0 0 1) * (star (U1 0 1) * U1 1 0) := by ring
            _ = star (S0 0 1) * S0 1 0 + star (U1 0 1) * U1 1 0 := by rw [hU1_u0, hS0_u1]; ring
            _ = 0 := by linear_combination hRel
        exact (mul_eq_zero.mp hProd).resolve_left hS0_ne
    · simp only [h1, h3, star_zero, zero_mul, sub_zero, zero_sub] at hE01
      simp only [h5, h7, star_zero, zero_mul, sub_zero, zero_sub] at hE10
      have hU0_u1 : star (U0 0 1) * U0 0 1 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h2] using
          congrFun (congrFun hU0 1) 1
      have hS1_u1 : star (S1 0 1) * S1 0 1 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h4] using
          congrFun (congrFun hS1 1) 1
      have hU1_u0 : star (U1 0 0) * U1 0 0 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h6] using
          congrFun (congrFun hU1 0) 0
      have hS0_u0 : star (S0 0 0) * S0 0 0 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h8] using
          congrFun (congrFun hS0 0) 0
      constructor
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, h1, h2, h3, h4, mul_zero, add_zero, zero_add]
        have hRel : star (U0 0 1) * U0 1 0 + star (S1 0 1) * S1 1 0 = 0 := by linear_combination hE10
        have hS1_ne : star (S1 0 1) * U0 1 0 ≠ 0 := by
          intro hz
          rcases mul_eq_zero.mp hz with h0 | h0
          · rw [h0, zero_mul] at hS1_u1; exact zero_ne_one hS1_u1
          · have hU0_u0 : star (U0 1 0) * U0 1 0 = 1 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h1] using
                congrFun (congrFun hU0 0) 0
            rw [h0, mul_zero] at hU0_u0; exact zero_ne_one hU0_u0
        have hProd : (star (S1 0 1) * U0 1 0) * (star (U0 1 0) * S1 1 0 + star (U0 0 1) * S1 0 1) = 0 := by
          have hU0_u0 : star (U0 1 0) * U0 1 0 = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h1] using
              congrFun (congrFun hU0 0) 0
          calc (star (S1 0 1) * U0 1 0) * (star (U0 1 0) * S1 1 0 + star (U0 0 1) * S1 0 1)
              = (star (U0 1 0) * U0 1 0) * (star (S1 0 1) * S1 1 0) +
                (star (S1 0 1) * S1 0 1) * (star (U0 0 1) * U0 1 0) := by ring
            _ = star (S1 0 1) * S1 1 0 + star (U0 0 1) * U0 1 0 := by rw [hU0_u0, hS1_u1]; ring
            _ = 0 := by linear_combination hRel
        exact (mul_eq_zero.mp hProd).resolve_left hS1_ne
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, h5, h6, h7, h8, mul_zero, add_zero, zero_add]
        have hRel : star (U1 0 0) * U1 1 1 + star (S0 0 0) * S0 1 1 = 0 := by linear_combination -hE01
        have hS0_ne : star (S0 0 0) * U1 1 1 ≠ 0 := by
          intro hz
          rcases mul_eq_zero.mp hz with h0 | h0
          · rw [h0, zero_mul] at hS0_u0; exact zero_ne_one hS0_u0
          · have hU1_u1 : star (U1 1 1) * U1 1 1 = 1 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h5] using
                congrFun (congrFun hU1 1) 1
            rw [h0, mul_zero] at hU1_u1; exact zero_ne_one hU1_u1
        have hProd : (star (S0 0 0) * U1 1 1) * (star (U1 0 0) * S0 0 0 + star (U1 1 1) * S0 1 1) = 0 := by
          have hU1_u1 : star (U1 1 1) * U1 1 1 = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h5] using
              congrFun (congrFun hU1 1) 1
          calc (star (S0 0 0) * U1 1 1) * (star (U1 0 0) * S0 0 0 + star (U1 1 1) * S0 1 1)
              = (star (S0 0 0) * S0 0 0) * (star (U1 0 0) * U1 1 1) +
                (star (U1 1 1) * U1 1 1) * (star (S0 0 0) * S0 1 1) := by ring
            _ = star (U1 0 0) * U1 1 1 + star (S0 0 0) * S0 1 1 := by rw [hS0_u0, hU1_u1]; ring
            _ = 0 := hRel
        exact (mul_eq_zero.mp hProd).resolve_left hS0_ne
  -- Now finish in BOTH Case 1 (`tQ = +tP`) and Case 2 (`tQ = -tP`), for BOTH branches of `hDich`!
  have hNzP : (tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) * h.H (PhasePair.u f) (PhasePair.v f) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr htP) (PhasePair.edge e)) (PhasePair.edge f)
  -- Helper: from `star a ^ 2 * b ^ 2 + 1 = 0` with `star a * a = 1`, deduce `b ^ 2 = -(a ^ 2)`!
  have hSqNeg (a b : ℂ) (ha : star a * a = 1) (h0 : star a ^ 2 * b ^ 2 + 1 = 0) :
      b ^ 2 = -(a ^ 2) := by
    have h1 : (a ^ 2) * (star a ^ 2 * b ^ 2 + 1) = 0 := by rw [h0, mul_zero]
    have h2 : (a ^ 2) * (star a ^ 2 * b ^ 2 + 1) = (star a * a) ^ 2 * b ^ 2 + a ^ 2 := by ring
    rw [h2, ha, one_pow, one_mul] at h1
    exact eq_neg_of_add_eq_zero_left h1
  refine ⟨r, s, ?_⟩
  rcases hQ_eq_P_or_neg with ⟨hW0r, hW0s, hW1r, hW1s⟩ | ⟨hW0r, hW0s, hW1r, hW1s⟩
  · -- Case 1: `tQ = +tP`: `g²` maps `v0 r -> U0² ⊗ w0 r`, `v1 r -> (S0 U1) ⊗ w0 s`,
    -- `v0 s -> (U1 S0) ⊗ w1 r`, `v1 s -> S1² ⊗ w1 s`!
    obtain ⟨z0, hz0, hG0⟩ := hStepGG _ _ _ _ U0 U0 (PairRayTransport.nv0 r) (PairRayTransport.nw0 r)
      hW0r (PairRayTransport.gate0 r) (PairRayTransport.gate0 r)
    obtain ⟨z1, hz1, hG1⟩ := hStepGG _ _ _ _ U1 S0 (PairRayTransport.nv0 s) (PairRayTransport.nw1 r)
      hW1r (PairRayTransport.gate1 r) (PairRayTransport.gate0 s)
    obtain ⟨z2, hz2, hG2⟩ := hStepGG _ _ _ _ S0 U1 (PairRayTransport.nv1 r) (PairRayTransport.nw0 s)
      hW0s (PairRayTransport.gate0 s) (PairRayTransport.gate1 r)
    obtain ⟨z3, hz3, hG3⟩ := hStepGG _ _ _ _ S1 S1 (PairRayTransport.nv1 s) (PairRayTransport.nw1 s)
      hW1s (PairRayTransport.gate1 s) (PairRayTransport.gate1 s)
    -- `w0 r ⊥ w0 s` (same as `v0 r ⊥ v1 r`) and `w1 r ⊥ w1 s` (same as `v0 s ⊥ v1 s`)!
    have hW0_perp : rayOuter (PairRayTransport.v0 r) (PairRayTransport.w0 r) *
        rayOuter (PairRayTransport.w0 s) (PairRayTransport.v1 r) = 0 := by
      have h0 : rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) *
          rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s) = 0 := by
        rw [hW0r, hW0s, PairRayTransport.in0 r, PairRayTransport.in1 r]
        have hComm : P * pairProj e = pairProj e * P := by
          ext x y; simp only [pairProj, busProj, mediatorSupportProj, Matrix.mul_diagonal, Matrix.diagonal_mul,
            hPForm, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
          by_cases hxy : x = y
          · subst hxy; by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e) <;> simp [hx]
          · simp only [if_neg hxy, zero_add]
            by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e) <;>
              by_cases hy : y ∈ compSet h.H h.hermitian (PhasePair.comp e)
            · simp [hx, hy]
            · have h0 : h.H x y = 0 := by
                by_contra hneH; exact hy (compSet_edge_mem h.hermitian _ x y hx hneH)
              simp [hx, hy, h0]
            · have h0 : h.H x y = 0 := by
                by_contra hneH
                have hHyx : h.H y x ≠ 0 := by
                  have hEq : h.H y x = star (h.H x y) := by
                    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq y) x).symm
                  rw [hEq]; exact star_ne_zero.mpr hneH
                exact hx (compSet_edge_mem h.hermitian _ y x hy hHyx)
              simp [hx, hy, h0]
            · simp [hx, hy]
        calc pairProj e * P * (pairProj e * (1 - P))
            = pairProj e * (P * pairProj e) * (1 - P) := by simp only [Matrix.mul_assoc]
          _ = pairProj e * pairProj e * (P * (1 - P)) := by rw [hComm]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPI, sub_self, Matrix.mul_zero]
      have hInn : ∑ k, star (PairRayTransport.w0 r k) * PairRayTransport.w0 s k = 0 := by
        have he := congrFun (congrFun h0 (PhasePair.u e)) (PhasePair.u e)
        rw [hInnMul] at he
        simp only [Matrix.smul_apply, smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
          Matrix.zero_apply] at he
        exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero (PairRayTransport.w0ne r)
          (star_ne_zero.mpr (PairRayTransport.w0ne s)))
      rw [hInnMul, hInn, zero_smul]
    have hW0_perp' : rayOuter (PairRayTransport.v1 r) (PairRayTransport.w0 s) *
        rayOuter (PairRayTransport.w0 r) (PairRayTransport.v0 r) = 0 := by
      have hInn : ∑ k, star (PairRayTransport.w0 s k) * PairRayTransport.w0 r k = 0 := by
        have he := congrFun (congrFun hW0_perp (PhasePair.u e)) (PhasePair.u e)
        rw [hInnMul] at he
        simp only [Matrix.smul_apply, smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
          Matrix.zero_apply] at he
        have h1 : ∑ k, star (PairRayTransport.w0 r k) * PairRayTransport.w0 s k = 0 :=
          (mul_eq_zero.mp he).resolve_right (mul_ne_zero (hv_ne_of_in e _ (Or.inl (PairRayTransport.in0 r)))
            (star_ne_zero.mpr (hv_ne_of_in e _ (Or.inr (PairRayTransport.in1 r)))))
        have := congrArg star h1; simpa [star_sum, star_mul', mul_comm] using this
      rw [hInnMul, hInn, zero_smul]
    have hW1_perp : rayOuter (PairRayTransport.v0 s) (PairRayTransport.w1 r) *
        rayOuter (PairRayTransport.w1 s) (PairRayTransport.v1 s) = 0 := by
      have h0 : rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) *
          rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s) = 0 := by
        rw [hW1r, hW1s, PairRayTransport.in0 s, PairRayTransport.in1 s]
        have hComm : P * pairProj f = pairProj f * P := by
          ext x y; simp only [pairProj, busProj, mediatorSupportProj, Matrix.mul_diagonal, Matrix.diagonal_mul,
            hPForm, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
          by_cases hxy : x = y
          · subst hxy; by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f) <;> simp [hx]
          · simp only [if_neg hxy, zero_add]
            by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f) <;>
              by_cases hy : y ∈ compSet h.H h.hermitian (PhasePair.comp f)
            · simp [hx, hy]
            · have h0 : h.H x y = 0 := by
                by_contra hneH; exact hy (compSet_edge_mem h.hermitian _ x y hx hneH)
              simp [hx, hy, h0]
            · have h0 : h.H x y = 0 := by
                by_contra hneH
                have hHyx : h.H y x ≠ 0 := by
                  have hEq : h.H y x = star (h.H x y) := by
                    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq y) x).symm
                  rw [hEq]; exact star_ne_zero.mpr hneH
                exact hx (compSet_edge_mem h.hermitian _ y x hy hHyx)
              simp [hx, hy, h0]
            · simp [hx, hy]
        calc pairProj f * P * (pairProj f * (1 - P))
            = pairProj f * (P * pairProj f) * (1 - P) := by simp only [Matrix.mul_assoc]
          _ = pairProj f * pairProj f * (P * (1 - P)) := by rw [hComm]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPI, sub_self, Matrix.mul_zero]
      have hInn : ∑ k, star (PairRayTransport.w1 r k) * PairRayTransport.w1 s k = 0 := by
        have he := congrFun (congrFun h0 (PhasePair.u f)) (PhasePair.u f)
        rw [hInnMul] at he
        simp only [Matrix.smul_apply, smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
          Matrix.zero_apply] at he
        exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero hw1ne_r
          (star_ne_zero.mpr hw1ne_s))
      rw [hInnMul, hInn, zero_smul]
    have hW1_perp' : rayOuter (PairRayTransport.v1 s) (PairRayTransport.w1 s) *
        rayOuter (PairRayTransport.w1 r) (PairRayTransport.v0 s) = 0 := by
      have hInn : ∑ k, star (PairRayTransport.w1 s k) * PairRayTransport.w1 r k = 0 := by
        have he := congrFun (congrFun hW1_perp (PhasePair.u f)) (PhasePair.u f)
        rw [hInnMul] at he
        simp only [Matrix.smul_apply, smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
          Matrix.zero_apply] at he
        have h1 : ∑ k, star (PairRayTransport.w1 r k) * PairRayTransport.w1 s k = 0 :=
          (mul_eq_zero.mp he).resolve_right (mul_ne_zero (hv_ne_of_in f _ (Or.inl (PairRayTransport.in0 s)))
            (star_ne_zero.mpr (hv_ne_of_in f _ (Or.inr (PairRayTransport.in1 s)))))
        have := congrArg star h1; simpa [star_sum, star_mul', mul_comm] using this
      rw [hInnMul, hInn, zero_smul]
    have hBe := hQuadBlock e _ _ _ _ _ _ (PairRayTransport.nv0 r) (PairRayTransport.nv1 r)
      (PairRayTransport.nw0 r) (PairRayTransport.nw0 s) hW0_perp hW0_perp'
      (PairRayTransport.in0 r) (PairRayTransport.in1 r) hG0 hG1 ((Matrix.single 0 1 (1 : ℂ) : QMat))
    have hBf := hQuadBlock f _ _ _ _ _ _ (PairRayTransport.nv0 s) (PairRayTransport.nv1 s)
      (PairRayTransport.nw1 r) (PairRayTransport.nw1 s) hW1_perp hW1_perp'
      (PairRayTransport.in0 s) (PairRayTransport.in1 s) hG2 hG3 ((Matrix.single 0 1 (1 : ℂ) : QMat))
    rw [hUnphase z0 hz0, hUnphase z1 hz1] at hBe
    rw [hUnphase z2 hz2, hUnphase z3 hz3] at hBf
    have hD01 := hGG_diff_01 ((Matrix.single 0 1 (1 : ℂ) : QMat))
    rw [hBe, hBf] at hD01
    have hZeroM :
        (((U0 * U0)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (U0 * U0) -
          (S0 * U1)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (S0 * U1)) -
         ((U1 * S0)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (U1 * S0) -
          (S1 * S1)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (S1 * S1))) 0 1 = 0 := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hD01 ⊢
      have hFact :
          h.H (PhasePair.u f) (PhasePair.v f) *
            ((tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) *
              (((U0 * U0)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (U0 * U0)) 0 1 -
                ((S0 * U1)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (S0 * U1)) 0 1)) -
          h.H (PhasePair.u e) (PhasePair.v e) *
            ((tP : ℂ) * h.H (PhasePair.u f) (PhasePair.v f) *
              (((U1 * S0)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (U1 * S0)) 0 1 -
                ((S1 * S1)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (S1 * S1)) 0 1)) =
          ((tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) * h.H (PhasePair.u f) (PhasePair.v f)) *
            ((((U0 * U0)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (U0 * U0)) 0 1 -
              ((S0 * U1)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (S0 * U1)) 0 1) -
             (((U1 * S0)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (U1 * S0)) 0 1 -
              ((S1 * S1)ᴴ * (Matrix.single 0 1 (1 : ℂ) : QMat) * (S1 * S1)) 0 1)) := by ring
      rw [hFact] at hD01
      exact (mul_eq_zero.mp hD01).resolve_left hNzP
    rcases hDich with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · left
      have hK := (hPhaseKill U0 S1 S0 U1 hU0 hS1 hS0 hU1 h1 h2 h3 h4 h7 h8 h5 h6 h0S1_and_1S0.1
        (by
          have := congrArg star h0S1_and_1S0.2
          have hT : star (U1ᴴ * S0).trace = (S0ᴴ * U1).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simpa [hT] using this)).1
      rw [hK] at hZeroM
      have hSq0 : star (U0 0 0) ^ 2 * U0 1 1 ^ 2 + 1 = 0 :=
        (mul_eq_zero.mp hZeroM).resolve_left (by norm_num)
      have hU0_u0 : star (U0 0 0) * U0 0 0 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h2] using
          congrFun (congrFun hU0 0) 0
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hSqNeg (U0 0 0) (U0 1 1) hU0_u0 hSq0⟩
    · right
      have hK := (hPhaseKill U1 S0 U0 S1 hU1 hS0 hU0 hS1 h5 h6 h7 h8 h1 h2 h3 h4 h0S1_and_1S0.2
        h0S1_and_1S0.1).2.2.1
      rw [hK] at hZeroM
      have hSq0 : star (U1 0 0) ^ 2 * U1 1 1 ^ 2 + 1 = 0 :=
        (mul_eq_zero.mp hZeroM).resolve_left (by norm_num)
      have hU1_u0 : star (U1 0 0) * U1 0 0 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h6] using
          congrFun (congrFun hU1 0) 0
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hSqNeg (U1 0 0) (U1 1 1) hU1_u0 hSq0⟩
  · -- Case 2 (`tQ = -tP`): `g²` maps `v0 r -> (U1 U0) ⊗ w1 r`, `v1 r -> (S1 U1) ⊗ w1 s`,
    -- `v0 s -> (U0 S0) ⊗ w0 r`, `v1 s -> (S0 S1) ⊗ w0 s`!
    obtain ⟨z0, hz0, hG0⟩ := hStepGG _ _ _ _ U0 U1 (PairRayTransport.nv1 r) (PairRayTransport.nw0 r)
      hW0r (PairRayTransport.gate0 r) (PairRayTransport.gate1 r)
    obtain ⟨z1, hz1, hG1⟩ := hStepGG _ _ _ _ U1 S1 (PairRayTransport.nv1 s) (PairRayTransport.nw1 r)
      hW1r (PairRayTransport.gate1 r) (PairRayTransport.gate1 s)
    obtain ⟨z2, hz2, hG2⟩ := hStepGG _ _ _ _ S0 U0 (PairRayTransport.nv0 r) (PairRayTransport.nw0 s)
      hW0s (PairRayTransport.gate0 s) (PairRayTransport.gate0 r)
    obtain ⟨z3, hz3, hG3⟩ := hStepGG _ _ _ _ S1 S0 (PairRayTransport.nv0 s) (PairRayTransport.nw1 s)
      hW1s (PairRayTransport.gate1 s) (PairRayTransport.gate0 s)
    have hW1_perp : rayOuter (PairRayTransport.v0 r) (PairRayTransport.w1 r) *
        rayOuter (PairRayTransport.w1 s) (PairRayTransport.v1 r) = 0 := by
      have h0 : rayOuter (PairRayTransport.w1 r) (PairRayTransport.w1 r) *
          rayOuter (PairRayTransport.w1 s) (PairRayTransport.w1 s) = 0 := by
        rw [hW1r, hW1s, PairRayTransport.in1 s, PairRayTransport.in0 s]
        have hComm : (1 - P) * pairProj f = pairProj f * (1 - P) := by
          ext x y; simp only [pairProj, busProj, mediatorSupportProj, Matrix.mul_diagonal, Matrix.diagonal_mul,
            Matrix.sub_apply, Matrix.one_apply, hPForm, Matrix.add_apply, Matrix.diagonal_apply,
            Matrix.smul_apply, smul_eq_mul]
          by_cases hxy : x = y
          · subst hxy; by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f) <;> simp [hx]
          · simp only [if_neg hxy, zero_add, zero_sub]
            by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp f) <;>
              by_cases hy : y ∈ compSet h.H h.hermitian (PhasePair.comp f)
            · simp [hx, hy]
            · have h0 : h.H x y = 0 := by
                by_contra hneH; exact hy (compSet_edge_mem h.hermitian _ x y hx hneH)
              simp [hx, hy, h0]
            · have h0 : h.H x y = 0 := by
                by_contra hneH
                have hHyx : h.H y x ≠ 0 := by
                  have hEq : h.H y x = star (h.H x y) := by
                    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq y) x).symm
                  rw [hEq]; exact star_ne_zero.mpr hneH
                exact hx (compSet_edge_mem h.hermitian _ y x hy hHyx)
              simp [hx, hy, h0]
            · simp [hx, hy]
        calc pairProj f * (1 - P) * (pairProj f * P)
            = pairProj f * ((1 - P) * pairProj f) * P := by simp only [Matrix.mul_assoc]
          _ = pairProj f * pairProj f * ((1 - P) * P) := by rw [hComm]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPI, sub_self, Matrix.mul_zero]
      have hInn : ∑ k, star (PairRayTransport.w1 r k) * PairRayTransport.w1 s k = 0 := by
        have he := congrFun (congrFun h0 (PhasePair.u f)) (PhasePair.u f)
        rw [hInnMul] at he
        simp only [Matrix.smul_apply, smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
          Matrix.zero_apply] at he
        exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero hw1ne_r
          (star_ne_zero.mpr hw1ne_s))
      rw [hInnMul, hInn, zero_smul]
    have hW1_perp' : rayOuter (PairRayTransport.v1 r) (PairRayTransport.w1 s) *
        rayOuter (PairRayTransport.w1 r) (PairRayTransport.v0 r) = 0 := by
      have hInn : ∑ k, star (PairRayTransport.w1 s k) * PairRayTransport.w1 r k = 0 := by
        have he := congrFun (congrFun hW1_perp (PhasePair.u e)) (PhasePair.u e)
        rw [hInnMul] at he
        simp only [Matrix.smul_apply, smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
          Matrix.zero_apply] at he
        have h1 : ∑ k, star (PairRayTransport.w1 r k) * PairRayTransport.w1 s k = 0 :=
          (mul_eq_zero.mp he).resolve_right (mul_ne_zero (hv_ne_of_in e _ (Or.inl (PairRayTransport.in0 r)))
            (star_ne_zero.mpr (hv_ne_of_in e _ (Or.inr (PairRayTransport.in1 r)))))
        have := congrArg star h1; simpa [star_sum, star_mul', mul_comm] using this
      rw [hInnMul, hInn, zero_smul]
    have hW0_perp : rayOuter (PairRayTransport.v0 s) (PairRayTransport.w0 r) *
        rayOuter (PairRayTransport.w0 s) (PairRayTransport.v1 s) = 0 := by
      have h0 : rayOuter (PairRayTransport.w0 r) (PairRayTransport.w0 r) *
          rayOuter (PairRayTransport.w0 s) (PairRayTransport.w0 s) = 0 := by
        rw [hW0r, hW0s, PairRayTransport.in1 r, PairRayTransport.in0 r]
        have hComm : (1 - P) * pairProj e = pairProj e * (1 - P) := by
          ext x y; simp only [pairProj, busProj, mediatorSupportProj, Matrix.mul_diagonal, Matrix.diagonal_mul,
            Matrix.sub_apply, Matrix.one_apply, hPForm, Matrix.add_apply, Matrix.diagonal_apply,
            Matrix.smul_apply, smul_eq_mul]
          by_cases hxy : x = y
          · subst hxy; by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e) <;> simp [hx]
          · simp only [if_neg hxy, zero_add, zero_sub]
            by_cases hx : x ∈ compSet h.H h.hermitian (PhasePair.comp e) <;>
              by_cases hy : y ∈ compSet h.H h.hermitian (PhasePair.comp e)
            · simp [hx, hy]
            · have h0 : h.H x y = 0 := by
                by_contra hneH; exact hy (compSet_edge_mem h.hermitian _ x y hx hneH)
              simp [hx, hy, h0]
            · have h0 : h.H x y = 0 := by
                by_contra hneH
                have hHyx : h.H y x ≠ 0 := by
                  have hEq : h.H y x = star (h.H x y) := by
                    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq y) x).symm
                  rw [hEq]; exact star_ne_zero.mpr hneH
                exact hx (compSet_edge_mem h.hermitian _ y x hy hHyx)
              simp [hx, hy, h0]
            · simp [hx, hy]
        calc pairProj e * (1 - P) * (pairProj e * P)
            = pairProj e * ((1 - P) * pairProj e) * P := by simp only [Matrix.mul_assoc]
          _ = pairProj e * pairProj e * ((1 - P) * P) := by rw [hComm]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPI, sub_self, Matrix.mul_zero]
      have hInn : ∑ k, star (PairRayTransport.w0 r k) * PairRayTransport.w0 s k = 0 := by
        have he := congrFun (congrFun h0 (PhasePair.u e)) (PhasePair.u e)
        rw [hInnMul] at he
        simp only [Matrix.smul_apply, smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
          Matrix.zero_apply] at he
        exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero (PairRayTransport.w0ne r)
          (star_ne_zero.mpr (PairRayTransport.w0ne s)))
      rw [hInnMul, hInn, zero_smul]
    have hW0_perp' : rayOuter (PairRayTransport.v1 s) (PairRayTransport.w0 s) *
        rayOuter (PairRayTransport.w0 r) (PairRayTransport.v0 s) = 0 := by
      have hInn : ∑ k, star (PairRayTransport.w0 s k) * PairRayTransport.w0 r k = 0 := by
        have he := congrFun (congrFun hW0_perp (PhasePair.u f)) (PhasePair.u f)
        rw [hInnMul] at he
        simp only [Matrix.smul_apply, smul_eq_mul, rayOuter, Matrix.vecMulVec_apply, Pi.star_apply,
          Matrix.zero_apply] at he
        have h1 : ∑ k, star (PairRayTransport.w0 r k) * PairRayTransport.w0 s k = 0 :=
          (mul_eq_zero.mp he).resolve_right (mul_ne_zero (hv_ne_of_in f _ (Or.inl (PairRayTransport.in0 s)))
            (star_ne_zero.mpr (hv_ne_of_in f _ (Or.inr (PairRayTransport.in1 s)))))
        have := congrArg star h1; simpa [star_sum, star_mul', mul_comm] using this
      rw [hInnMul, hInn, zero_smul]
    have hBe := hQuadBlock e _ _ _ _ _ _ (PairRayTransport.nv0 r) (PairRayTransport.nv1 r)
      (PairRayTransport.nw1 r) (PairRayTransport.nw1 s) hW1_perp hW1_perp'
      (PairRayTransport.in0 r) (PairRayTransport.in1 r) hG0 hG1 ((Matrix.single 1 0 (1 : ℂ) : QMat))
    have hBf := hQuadBlock f _ _ _ _ _ _ (PairRayTransport.nv0 s) (PairRayTransport.nv1 s)
      (PairRayTransport.nw0 r) (PairRayTransport.nw0 s) hW0_perp hW0_perp'
      (PairRayTransport.in0 s) (PairRayTransport.in1 s) hG2 hG3 ((Matrix.single 1 0 (1 : ℂ) : QMat))
    rw [hUnphase z0 hz0, hUnphase z1 hz1] at hBe
    rw [hUnphase z2 hz2, hUnphase z3 hz3] at hBf
    have hD01 := hGG_diff_01 ((Matrix.single 1 0 (1 : ℂ) : QMat))
    rw [hBe, hBf] at hD01
    have hZeroM :
        (((U1 * U0)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (U1 * U0) -
          (S1 * U1)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (S1 * U1)) -
         ((U0 * S0)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (U0 * S0) -
          (S0 * S1)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (S0 * S1))) 0 1 = 0 := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hD01 ⊢
      have hFact :
          h.H (PhasePair.u f) (PhasePair.v f) *
            ((tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) *
              (((U1 * U0)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (U1 * U0)) 0 1 -
                ((S1 * U1)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (S1 * U1)) 0 1)) -
          h.H (PhasePair.u e) (PhasePair.v e) *
            ((tP : ℂ) * h.H (PhasePair.u f) (PhasePair.v f) *
              (((U0 * S0)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (U0 * S0)) 0 1 -
                ((S0 * S1)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (S0 * S1)) 0 1)) =
          ((tP : ℂ) * h.H (PhasePair.u e) (PhasePair.v e) * h.H (PhasePair.u f) (PhasePair.v f)) *
            ((((U1 * U0)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (U1 * U0)) 0 1 -
              ((S1 * U1)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (S1 * U1)) 0 1) -
             (((U0 * S0)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (U0 * S0)) 0 1 -
              ((S0 * S1)ᴴ * (Matrix.single 1 0 (1 : ℂ) : QMat) * (S0 * S1)) 0 1)) := by ring
      rw [hFact] at hD01
      exact (mul_eq_zero.mp hD01).resolve_left hNzP
    rcases hDich with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · left
      have hK := (hPhaseKill U0 S1 S0 U1 hU0 hS1 hS0 hU1 h1 h2 h3 h4 h7 h8 h5 h6 h0S1_and_1S0.1
        (by
          have := congrArg star h0S1_and_1S0.2
          have hT : star (U1ᴴ * S0).trace = (S0ᴴ * U1).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simpa [hT] using this)).2.1
      rw [hK] at hZeroM
      have hU0_u0 : star (U0 0 0) * U0 0 0 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h2] using
          congrFun (congrFun hU0 0) 0
      have hU0_u1 : star (U0 1 1) * U0 1 1 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h1] using
          congrFun (congrFun hU0 1) 1
      have hU1_u0 : star (U1 1 0) * U1 1 0 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h5] using
          congrFun (congrFun hU1 0) 0
      have hU1_u1 : star (U1 0 1) * U1 0 1 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h6] using
          congrFun (congrFun hU1 1) 1
      have hNe1 : (2 : ℂ) * (star (U1 1 0) * U1 0 1) ≠ 0 := by
        refine mul_ne_zero (by norm_num) (mul_ne_zero ?_ ?_)
        · intro hz; rw [hz, zero_mul] at hU1_u0; exact zero_ne_one hU1_u0
        · intro hz; rw [hz, mul_zero] at hU1_u1; exact zero_ne_one hU1_u1
      have hSum0 : star (U0 0 0) * U0 1 1 + U0 0 0 * star (U0 1 1) = 0 := by
        have hF : 2 * (star (U1 1 0) * U1 0 1 *
            (star (U0 0 0) * U0 1 1 + U0 0 0 * star (U0 1 1))) =
            (2 * (star (U1 1 0) * U1 0 1)) *
            (star (U0 0 0) * U0 1 1 + U0 0 0 * star (U0 1 1)) := by ring
        rw [hF] at hZeroM
        exact (mul_eq_zero.mp hZeroM).resolve_left hNe1
      have hSq0 : star (U0 0 0) ^ 2 * U0 1 1 ^ 2 + 1 = 0 := by
        have h1' : (star (U0 0 0) * U0 1 1) * (star (U0 0 0) * U0 1 1 + U0 0 0 * star (U0 1 1)) = 0 := by
          rw [hSum0, mul_zero]
        have h2' : (star (U0 0 0) * U0 1 1) * (star (U0 0 0) * U0 1 1 + U0 0 0 * star (U0 1 1)) =
            star (U0 0 0) ^ 2 * U0 1 1 ^ 2 + (star (U0 0 0) * U0 0 0) * (star (U0 1 1) * U0 1 1) := by ring
        rw [h2', hU0_u0, hU0_u1, mul_one] at h1'
        exact h1'
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hSqNeg (U0 0 0) (U0 1 1) hU0_u0 hSq0⟩
    · right
      have hK := (hPhaseKill U1 S0 U0 S1 hU1 hS0 hU0 hS1 h5 h6 h7 h8 h1 h2 h3 h4 h0S1_and_1S0.2
        h0S1_and_1S0.1).2.2.2
      rw [hK] at hZeroM
      have hU1_u0 : star (U1 0 0) * U1 0 0 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h6] using
          congrFun (congrFun hU1 0) 0
      have hU1_u1 : star (U1 1 1) * U1 1 1 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h5] using
          congrFun (congrFun hU1 1) 1
      have hU0_u0 : star (U0 1 0) * U0 1 0 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h1] using
          congrFun (congrFun hU0 0) 0
      have hU0_u1 : star (U0 0 1) * U0 0 1 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h2] using
          congrFun (congrFun hU0 1) 1
      have hNe1 : (2 : ℂ) * (star (U0 1 0) * U0 0 1) ≠ 0 := by
        refine mul_ne_zero (by norm_num) (mul_ne_zero ?_ ?_)
        · intro hz; rw [hz, zero_mul] at hU0_u0; exact zero_ne_one hU0_u0
        · intro hz; rw [hz, mul_zero] at hU0_u1; exact zero_ne_one hU0_u1
      have hSum0 : star (U1 0 0) * U1 1 1 + U1 0 0 * star (U1 1 1) = 0 := by
        have hF : 2 * (star (U0 1 0) * U0 0 1 *
            (star (U1 0 0) * U1 1 1 + U1 0 0 * star (U1 1 1))) =
            (2 * (star (U0 1 0) * U0 0 1)) *
            (star (U1 0 0) * U1 1 1 + U1 0 0 * star (U1 1 1)) := by ring
        rw [hF] at hZeroM
        exact (mul_eq_zero.mp hZeroM).resolve_left hNe1
      have hSq0 : star (U1 0 0) ^ 2 * U1 1 1 ^ 2 + 1 = 0 := by
        have h1' : (star (U1 0 0) * U1 1 1) * (star (U1 0 0) * U1 1 1 + U1 0 0 * star (U1 1 1)) = 0 := by
          rw [hSum0, mul_zero]
        have h2' : (star (U1 0 0) * U1 1 1) * (star (U1 0 0) * U1 1 1 + U1 0 0 * star (U1 1 1)) =
            star (U1 0 0) ^ 2 * U1 1 1 ^ 2 + (star (U1 0 0) * U1 0 0) * (star (U1 1 1) * U1 1 1) := by ring
        rw [h2', hU1_u0, hU1_u1, mul_one] at h1'
        exact h1'
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hSqNeg (U1 0 0) (U1 1 1) hU1_u0 hSq0⟩

end Section2Edge2SplitNonSGate

/-! ## Section 3: Regime-3 (`¬P00 ∧ ¬P11 ∧ P01`) `D^k * g` `orderProj 0` Commutant Laws -/

section Section3Regime3OrderProj0Commutant

/-- Exact traceless dual fiber matrix `K_{ij} = ∑_{m.1 = 0} F_{m,j} ρ_A F_{m,i}ᴴ` measuring the
`OB = 1` pairing of `siteBlock (gᴴ * (OA ⊗ orderProj 0) * g) i j` against `matterMarginalA ctx.ω.matrix`. -/
def orderZeroCrossDual (ctx : QuantumContext B) (g : SiteGate B) (i j : Bus B) : QMat :=
  ∑ m : Bus B, if m.1 = 0 then
    siteBlock g m j * matterMarginalA ctx.ω.matrix * (siteBlock g m i)ᴴ
  else 0

/-- Exact duality identity: `(siteBlock (gᴴ * (OA ⊗ orderProj 0) * g) i j * matterMarginalA ctx.ω.matrix).trace =
(OA * orderZeroCrossDual ctx g i j).trace`. -/
theorem trace_orderProj0_siteBlock_eq_dual
    (ctx : QuantumContext B) (g : SiteGate B) (i j : Bus B) (OA : QMat) :
    (siteBlock (gᴴ * (OA ⊗ₖ orderProj (B := B) 0) * g) i j * matterMarginalA ctx.ω.matrix).trace =
    (OA * orderZeroCrossDual ctx g i j).trace := by
  have hBlock :
      siteBlock (gᴴ * (OA ⊗ₖ orderProj (B := B) 0) * g) i j =
      ∑ m : Bus B, if m.1 = 0 then (siteBlock g m i)ᴴ * OA * siteBlock g m j else 0 := by
    ext a b
    simp only [siteBlock, Matrix.sum_apply]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hIn (c : Qubit) (m : Bus B) :
        (gᴴ * (OA ⊗ₖ orderProj (B := B) 0)) (a, i) (c, m) =
        if m.1 = 0 then ∑ d : Qubit, star (g (d, m) (a, i)) * OA d c else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_eq_single m]
      · simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, orderProj,
          Matrix.diagonal_apply_eq]
        by_cases hm : m.1 = 0
        · simp [hm]
        · simp [hm]
      · intro k _ hkm
        refine Finset.sum_eq_zero fun d _ => by
          simp [Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply_ne _ hkm]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    simp_rw [hIn]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m.1 = 0
    · simp only [hm, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, siteBlock,
        Finset.sum_mul]
    · simp [hm]
  rw [hBlock, Matrix.sum_mul, Matrix.trace_sum]
  dsimp only [orderZeroCrossDual]
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m.1 = 0
  · simp only [hm, ↓reduceIte]
    calc (((siteBlock g m i)ᴴ * OA * siteBlock g m j) * matterMarginalA ctx.ω.matrix).trace
        = ((siteBlock g m i)ᴴ * (OA * (siteBlock g m j * matterMarginalA ctx.ω.matrix))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((OA * (siteBlock g m j * matterMarginalA ctx.ω.matrix)) * (siteBlock g m i)ᴴ).trace :=
          Matrix.trace_mul_comm _ _
      _ = (OA * (siteBlock g m j * matterMarginalA ctx.ω.matrix * (siteBlock g m i)ᴴ)).trace := by
          simp only [Matrix.mul_assoc]
  · simp [hm]

omit [Nonempty B] in
/-- `sharedTemporalOp` powers: `(sharedTemporalOp LA LB) ^ k = sharedTemporalOp (fun c => LA c ^ k) (fun c => LB c ^ k)`. -/
private theorem sharedTemporalOp_pow
    (LA LB : Qubit → QMat) (k : ℕ) :
    (sharedTemporalOp (B := B) LA LB) ^ k =
    sharedTemporalOp (B := B) (fun c => LA c ^ k) (fun c => LB c ^ k) := by
  induction k with
  | zero =>
    ext ⟨p1, m1⟩ ⟨p2, m2⟩
    rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩
    simp only [pow_zero, sharedTemporalOp_entry, Matrix.one_kronecker_one, Matrix.one_apply]
    by_cases hm : m1 = m2
    · subst hm; simp
    · simp [hm]
  | succ n ih =>
    rw [pow_succ, ih]
    ext ⟨p1, m1⟩ ⟨p2, m2⟩
    rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m2]
    · by_cases hm : m1 = m2
      · subst hm
        simp only [sharedTemporalOp_entry, ↓reduceIte]
        have hM := congrFun (congrFun (Matrix.mul_kronecker_mul (LA m1.1 ^ n) (LA m1.1)
          (LB m1.1 ^ n) (LB m1.1)) (a1, b1)) (a2, b2)
        simpa only [pow_succ, Matrix.mul_apply] using hM.symm
      · simp only [sharedTemporalOp_entry, if_neg hm, zero_mul, Finset.sum_const_zero]
    · intro m _ hm
      refine Finset.sum_eq_zero fun p _ => by
        rcases p with ⟨pa, pb⟩
        simp only [sharedTemporalOp_entry, if_neg hm, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ m2)).elim

/-- **UNIVERSAL `D^k * g` `orderProj 0` COMMUTANT LAW (ALL 3 REGIMES, ZERO `hClockB`!):**
For EVERY `EquatorialTiltedMatchingContext`, EVERY admitted Alice gate `g ∈ ctx.G`, EVERY
non-edge `(i, j)` (`i ≠ j, h.H i j = 0`), and EVERY `k : ℕ`:
1. `(orderZeroCrossDual ctx g i j).trace = 0` (from population fiber Gram annihilation!), AND
2. `Commute (orderZeroCrossDual ctx g i j) (((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k))`! -/
theorem eq_tilted_non_edge_orderProj0_commutes_clock_pow
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) (k : ℕ) :
    (orderZeroCrossDual ctx g i j).trace = 0 ∧
    Commute (orderZeroCrossDual ctx g i j) (((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k)) := by
  -- Part 1: `Tr(K_{ij}) = 0` from `eq_tilted_localA_off_phase_weighted_fiber_gram_zero`!
  have hTr0 : (orderZeroCrossDual ctx g i j).trace = 0 := by
    dsimp only [orderZeroCrossDual]
    rw [Matrix.trace_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m.1 = 0
    · simp only [hm, ↓reduceIte]
      have hGram := eq_tilted_localA_off_phase_weighted_fiber_gram_zero ctx h g hg i j hij hOff m
      calc (siteBlock g m j * matterMarginalA ctx.ω.matrix * (siteBlock g m i)ᴴ).trace
          = (siteBlock g m j * (matterMarginalA ctx.ω.matrix * (siteBlock g m i)ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((matterMarginalA ctx.ω.matrix * (siteBlock g m i)ᴴ) * siteBlock g m j).trace :=
            Matrix.trace_mul_comm _ _
        _ = (matterMarginalA ctx.ω.matrix * ((siteBlock g m i)ᴴ * siteBlock g m j)).trace := by
            simp only [Matrix.mul_assoc]
        _ = 0 := hGram
    · simp [hm]
  -- Part 2: Apply `D^k * localLiftA g ∈ ctx.G` on `Matrix.single j i 1` with `OB = 1`!
  have hPowUnit (L : Qubit → QMat)
      (hL : ∀ c, (L c)ᴴ * L c = 1 ∧ L c * (L c)ᴴ = 1) (n : ℕ) (c : Qubit) :
      ((L c) ^ n)ᴴ * (L c) ^ n = 1 ∧ (L c) ^ n * ((L c) ^ n)ᴴ = 1 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.conjTranspose_mul]
      constructor
      · calc (L c)ᴴ * ((L c) ^ m)ᴴ * ((L c) ^ m * L c)
            = (L c)ᴴ * (((L c) ^ m)ᴴ * (L c) ^ m) * L c := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [ih.1, Matrix.mul_one, (hL c).1]
      · calc (L c) ^ m * L c * ((L c)ᴴ * ((L c) ^ m)ᴴ)
            = (L c) ^ m * (L c * (L c)ᴴ) * ((L c) ^ m)ᴴ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [(hL c).2, Matrix.mul_one, ih.2]
  have hLAk_unit (c : Qubit) := hPowUnit ctx.LA ctx.hLA_unit k c
  have hLBk_unit (c : Qubit) := hPowUnit ctx.LB ctx.hLB_unit k c
  have hDk_mem_all : ∀ n : ℕ, (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ n ∈ ctx.G := by
    intro n
    induction n with
    | zero => simpa only [pow_zero] using ctx.hG_one
    | succ m ih => rw [pow_succ]; exact ctx.hG_mul _ ih _ ctx.hD_mem
  have hDk_mem : (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k ∈ ctx.G := hDk_mem_all k
  let U : QMat := ((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k)
  have hUU : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    constructor
    · dsimp only [U]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc ((ctx.LA 0) ^ k)ᴴ * (ctx.LA 1) ^ k * (((ctx.LA 1) ^ k)ᴴ * (ctx.LA 0) ^ k)
          = ((ctx.LA 0) ^ k)ᴴ * ((ctx.LA 1) ^ k * ((ctx.LA 1) ^ k)ᴴ) * (ctx.LA 0) ^ k := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(hLAk_unit 1).2, Matrix.mul_one, (hLAk_unit 0).1]
    · dsimp only [U]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc ((ctx.LA 1) ^ k)ᴴ * (ctx.LA 0) ^ k * (((ctx.LA 0) ^ k)ᴴ * (ctx.LA 1) ^ k)
          = ((ctx.LA 1) ^ k)ᴴ * ((ctx.LA 0) ^ k * ((ctx.LA 0) ^ k)ᴴ) * (ctx.LA 1) ^ k := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(hLAk_unit 0).2, Matrix.mul_one, (hLAk_unit 1).1]
  -- For every `OA : QMat`, show `(OA * K).trace = (U * OA * Uᴴ * K).trace`!
  have hTrEq (OA : QMat) :
      (OA * orderZeroCrossDual ctx g i j).trace =
      ((U * OA * Uᴴ) * orderZeroCrossDual ctx g i j).trace := by
    have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
      apply (h.kernel _).mpr
      refine ⟨fun m => ?_, ?_⟩
      · have hne : ¬ (j = m ∧ i = m) := fun ⟨a, b⟩ => hij (b.trans a.symm)
        simp [hne]
      · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hOff
    let Dk : Gate (Bus B) := (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k
    let W : Gate (Bus B) := Dk * localLiftA g
    have hWmem : W ∈ ctx.G := ctx.hG_mul Dk hDk_mem _ hg
    have hAnnW : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Wᴴ) = 0 :=
      (ctx.hAnn W hWmem _ hKer).1
    let OA0 : QMat := (ctx.LA 0) ^ k * OA * ((ctx.LA 0) ^ k)ᴴ
    have hTr0 : ((OA0 ⊗ₖ (1 : QMat)) * partialTraceRight
        (W * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Wᴴ)).trace = 0 := by
      rw [hAnnW, Matrix.mul_zero, Matrix.trace_zero]
    have hDkConj :
        Dkᴴ * ((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Dk =
        (OA ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 0 +
        ((U * OA * Uᴴ) ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := B) 1 := by
      have hLA0 : ((ctx.LA 0) ^ k)ᴴ * OA0 * (ctx.LA 0) ^ k = OA := by
        simp only [OA0, Matrix.mul_assoc, (hLAk_unit 0).1, Matrix.mul_one]
        rw [← Matrix.mul_assoc ((ctx.LA 0) ^ k)ᴴ ((ctx.LA 0) ^ k), (hLAk_unit 0).1, Matrix.one_mul]
      have hLA1 : ((ctx.LA 1) ^ k)ᴴ * OA0 * (ctx.LA 1) ^ k = U * OA * Uᴴ := by
        simp only [OA0, U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      have hDent (x y : Whole (Bus B)) :
          Dk x y = if x.2 = y.2 then (((ctx.LA x.2.1) ^ k) ⊗ₖ ((ctx.LB x.2.1) ^ k)) x.1 y.1 else 0 := by
        rcases x with ⟨⟨xa, xb⟩, xm⟩; rcases y with ⟨⟨ya, yb⟩, ym⟩
        change ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ k) ((xa, xb), xm) ((ya, yb), ym) = _
        rw [sharedTemporalOp_pow]
        exact sharedTemporalOp_entry (fun c => ctx.LA c ^ k) (fun c => ctx.LB c ^ k)
          (xa, xb) (ya, yb) xm ym
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m2]
      · have hIn (p : Path) :
            (Dkᴴ * ((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) ((a1, b1), m1) (p, m2) =
            if m1 = m2 then
              ∑ q : Path, (((ctx.LA m1.1) ^ k)ᴴ ⊗ₖ ((ctx.LB m1.1) ^ k)ᴴ) (a1, b1) q *
                (OA0 ⊗ₖ (1 : QMat)) q p
            else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m2]
          · by_cases hm : m1 = m2
            · subst hm
              simp only [↓reduceIte, Matrix.conjTranspose_apply, hDent, Matrix.kroneckerMap_apply,
                Matrix.one_apply_eq, mul_one, star_mul']
            · simp only [hm, ↓reduceIte]
              refine Finset.sum_eq_zero fun q _ => by
                simp only [Matrix.conjTranspose_apply, hDent, if_neg (Ne.symm hm), star_zero, zero_mul]
          · intro m _ hm
            refine Finset.sum_eq_zero fun q _ => by
              simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ m2)).elim
        simp_rw [hIn]
        by_cases hm : m1 = m2
        · subst hm
          simp only [↓reduceIte, hDent, Matrix.add_apply, Matrix.kroneckerMap_apply, orderProj,
            Matrix.diagonal_apply_eq]
          have hBlock :
              (∑ x : Path, (∑ q : Path, ((((ctx.LA m1.1) ^ k)ᴴ a1 q.1 * ((ctx.LB m1.1) ^ k)ᴴ b1 q.2) *
                (OA0 q.1 x.1 * (1 : QMat) q.2 x.2))) *
                (((ctx.LA m1.1) ^ k) x.1 a2 * ((ctx.LB m1.1) ^ k) x.2 b2)) =
              ((((ctx.LA m1.1) ^ k)ᴴ * OA0 * (ctx.LA m1.1) ^ k) a1 a2) *
              ((((ctx.LB m1.1) ^ k)ᴴ * (1 : QMat) * (ctx.LB m1.1) ^ k) b1 b2) := by
            have hMul :
                ((((ctx.LA m1.1) ^ k)ᴴ ⊗ₖ ((ctx.LB m1.1) ^ k)ᴴ) * (OA0 ⊗ₖ (1 : QMat)) *
                  (((ctx.LA m1.1) ^ k) ⊗ₖ ((ctx.LB m1.1) ^ k))) (a1, b1) (a2, b2) =
                ((((ctx.LA m1.1) ^ k)ᴴ * OA0 * (ctx.LA m1.1) ^ k) ⊗ₖ
                  (((ctx.LB m1.1) ^ k)ᴴ * (1 : QMat) * (ctx.LB m1.1) ^ k)) (a1, b1) (a2, b2) := by
              simp only [← Matrix.mul_kronecker_mul]
            simpa only [Matrix.mul_apply, Matrix.kroneckerMap_apply] using hMul
          rw [hBlock, Matrix.mul_one, (hLBk_unit m1.1).1]
          rcases qubit_eq_zero_or_one m1.1 with h0 | h1
          · rw [h0, hLA0]; simp
          · rw [h1, hLA1]; simp
        · simp only [hm, ↓reduceIte, zero_mul, Finset.sum_const_zero, Matrix.add_apply,
            Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply_ne _ hm, mul_zero, add_zero]
      · intro m _ hm
        refine Finset.sum_eq_zero fun p _ => by simp only [hDent, if_neg hm, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ m2)).elim
    -- Pull trace back to `g`:
    have hTrPull :
        (((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (W * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Wᴴ)).trace = 0 := by
      rw [← trace_mul_partialTraceRight]; exact hTr0
    have hCycle :
        (((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          (W * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Wᴴ)).trace =
        (((localLiftA g)ᴴ * (Dkᴴ * ((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Dk) *
          localLiftA g) * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))).trace := by
      calc (((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (W * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Wᴴ)).trace
          = (Wᴴ * (((OA0 ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
              (W * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))))).trace := by
            rw [← Matrix.mul_assoc _ _ Wᴴ, Matrix.trace_mul_comm]
        _ = _ := by simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hCycle, hDkConj] at hTrPull
    -- Rewrite `orderProj 1 = 1 - orderProj 0` and drop the `1` term via `hAnn (localLiftA g) hKer`!
    have hP1 : orderProj (B := B) 1 = (1 : CMatrix (Bus B) (Bus B)) - orderProj (B := B) 0 := by
      ext m1 m2; simp only [orderProj, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hm : m1 = m2
      · subst hm
        rcases qubit_eq_zero_or_one m1.1 with h0 | h1
        · simp [h0]
        · simp [h1]
      · simp [hm]
    have hEval (X : QMat) (P : CMatrix (Bus B) (Bus B)) :
        (((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ P) * localLiftA g) *
          (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))).trace =
        (siteBlock (gᴴ * (X ⊗ₖ P) * g) i j * matterMarginalA ctx.ω.matrix).trace := by
      have hLiftP (a1 b1 a2 b2 : Qubit) :
          ((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ P) * localLiftA g) ((a1, b1), i) ((a2, b2), j) =
          (gᴴ * (X ⊗ₖ P) * g) (a1, i) (a2, j) * (1 : QMat) b1 b2 := by
        -- Standard `localLiftA` factorization on `Qubit_A × Bus B` with `1` on `Qubit_B`!
        have hLA (q1 q2 : Qubit) (r1 r2 : Qubit) (m1 m2 : Bus B) :
            localLiftA g ((q1, r1), m1) ((q2, r2), m2) =
            if r1 = r2 then g (q1, m1) (q2, m2) else 0 := by
          by_cases hr : r1 = r2 <;> simp [localLiftA, agLayout, hr]
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hL1 (p : Path) (m : Bus B) :
            ((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ P)) ((a1, b1), i) (p, m) =
            if p.2 = b1 then (gᴴ * (X ⊗ₖ P)) (a1, i) (p.1, m) else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single b1]
          · by_cases hp : p.2 = b1
            · subst hp
              simp only [↓reduceIte, Matrix.conjTranspose_apply, hLA, Matrix.kroneckerMap_apply,
                Matrix.one_apply_eq, mul_one]
              rw [Matrix.mul_apply, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun qa _ => Finset.sum_congr rfl fun mb _ => by
                simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
            · simp only [hp, ↓reduceIte]
              refine Finset.sum_eq_zero fun qa _ => Finset.sum_eq_zero fun mb _ => by
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
          · intro qb _ hqb
            refine Finset.sum_eq_zero fun qa _ => Finset.sum_eq_zero fun mb _ => by
              simp [Matrix.conjTranspose_apply, hLA, hqb]
          · intro hb; exact (hb (Finset.mem_univ b1)).elim
        simp_rw [hL1, hLA]
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b1]
        · by_cases hb : b1 = b2
          · subst hb
            simp only [↓reduceIte, Matrix.one_apply_eq, mul_one]
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
          · simp only [hb, ↓reduceIte, Matrix.one_apply_ne hb, mul_zero, Finset.sum_const_zero]
        · intro qb _ hqb
          refine Finset.sum_eq_zero fun qa _ => Finset.sum_eq_zero fun m _ => by simp [hqb]
        · intro hb; exact (hb (Finset.mem_univ b1)).elim
      have hTrS :
          (((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ P) * localLiftA g) *
            (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))).trace =
          ∑ p : Path, ∑ q : Path,
            ((localLiftA g)ᴴ * ((X ⊗ₖ (1 : QMat)) ⊗ₖ P) * localLiftA g) (p, i) (q, j) *
              ctx.ω.matrix q p := by
        rw [Matrix.trace, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single i]
        · simp only [Matrix.diag_apply]
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single j]
          · simp only [Matrix.kroneckerMap_apply, Matrix.single_apply_same, mul_one]
          · intro m _ hm; simp [Matrix.kroneckerMap_apply, hm.symm]
          · intro hm; exact (hm (Finset.mem_univ j)).elim
        · intro m _ hm
          simp only [Matrix.diag_apply]
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k' _ => ?_
          have hne : ¬ (j = k' ∧ i = m) := fun ⟨_, b⟩ => hm b.symm
          simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, hne, ↓reduceIte, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      rw [hTrS]
      simp only [Fintype.sum_prod_type, hLiftP, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        siteBlock, matterMarginalA]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_eq_single b1]
      · simp
      · intro b2 _ hb2; simp [hb2]
      · intro hb; exact (hb (Finset.mem_univ b1)).elim
    have hAnn1 :
        (siteBlock (gᴴ * ((U * OA * Uᴴ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j *
          matterMarginalA ctx.ω.matrix).trace = 0 := by
      have hG0 := (ctx.hAnn _ hg _ hKer).1
      have hT : (((U * OA * Uᴴ) ⊗ₖ (1 : QMat)) * partialTraceRight
          (localLiftA g * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)).trace = 0 := by
        rw [hG0, Matrix.mul_zero, Matrix.trace_zero]
      rw [trace_mul_partialTraceRight, ← Matrix.mul_assoc _ _ (localLiftA g)ᴴ,
        Matrix.trace_mul_comm] at hT
      have hT' : (((localLiftA g)ᴴ * (((U * OA * Uᴴ) ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
          localLiftA g) * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))).trace = 0 := by
        simpa only [Matrix.mul_assoc] using hT
      rwa [hEval] at hT'
    have hKronSub :
        (U * OA * Uᴴ) ⊗ₖ ((1 : CMatrix (Bus B) (Bus B)) - orderProj (B := B) 0) =
        (U * OA * Uᴴ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) - (U * OA * Uᴴ) ⊗ₖ orderProj (B := B) 0 := by
      ext x y; simp [Matrix.kroneckerMap_apply, mul_sub]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, hEval, hEval,
      hP1, hKronSub, Matrix.mul_sub, Matrix.sub_mul] at hTrPull
    have hSubBlk :
        siteBlock (gᴴ * ((U * OA * Uᴴ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g -
          gᴴ * ((U * OA * Uᴴ) ⊗ₖ orderProj (B := B) 0) * g) i j =
        siteBlock (gᴴ * ((U * OA * Uᴴ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j -
        siteBlock (gᴴ * ((U * OA * Uᴴ) ⊗ₖ orderProj (B := B) 0) * g) i j := by
      ext a b; rfl
    rw [hSubBlk, Matrix.sub_mul, Matrix.trace_sub, hAnn1, zero_sub,
      trace_orderProj0_siteBlock_eq_dual, trace_orderProj0_siteBlock_eq_dual] at hTrPull
    exact sub_eq_zero.mp (by linear_combination hTrPull)
  refine ⟨hTr0, ?_⟩
  -- Deduce `K * U = U * K` from `∀ OA, (OA * K).trace = (OA * (Uᴴ * K * U)).trace`!
  have hConjK : orderZeroCrossDual ctx g i j = Uᴴ * orderZeroCrossDual ctx g i j * U := by
    ext a b
    have he := hTrEq (Matrix.single b a (1 : ℂ))
    have hR : ((U * Matrix.single b a (1 : ℂ) * Uᴴ) * orderZeroCrossDual ctx g i j).trace =
        (Matrix.single b a (1 : ℂ) * (Uᴴ * orderZeroCrossDual ctx g i j * U)).trace := by
      calc ((U * Matrix.single b a (1 : ℂ) * Uᴴ) * orderZeroCrossDual ctx g i j).trace
          = (U * (Matrix.single b a (1 : ℂ) * (Uᴴ * orderZeroCrossDual ctx g i j))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((Matrix.single b a (1 : ℂ) * (Uᴴ * orderZeroCrossDual ctx g i j)) * U).trace :=
            Matrix.trace_mul_comm _ _
        _ = (Matrix.single b a (1 : ℂ) * (Uᴴ * orderZeroCrossDual ctx g i j * U)).trace := by
            simp only [Matrix.mul_assoc]
    rw [hR, Matrix.trace_single_mul, Matrix.trace_single_mul] at he
    simpa using he
  change orderZeroCrossDual ctx g i j * U = U * orderZeroCrossDual ctx g i j
  calc orderZeroCrossDual ctx g i j * U
      = (U * (Uᴴ * orderZeroCrossDual ctx g i j * U)) := by
        rw [← Matrix.mul_assoc U (Uᴴ * orderZeroCrossDual ctx g i j), ← Matrix.mul_assoc U Uᴴ,
          hUU.2, Matrix.one_mul]
    _ = U * orderZeroCrossDual ctx g i j := by rw [← hConjK]

/-- **Nilpotent `orderZeroCrossDual` Elimination (Kills `phaseExchange` Across ALL 3 Regimes,
ZERO `hClockB`!):**
If `K := orderZeroCrossDual ctx g i j` is nilpotent (`K * K = 0`) on a non-edge `(i, j)`, then
`K = 0` unconditionally! -/
theorem eq_tilted_non_edge_orderProj0_nilpotent_zero
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (hNilp : orderZeroCrossDual ctx g i j * orderZeroCrossDual ctx g i j = 0) :
    orderZeroCrossDual ctx g i j = 0 := by
  let K : QMat := orderZeroCrossDual ctx g i j
  let U : QMat := (ctx.LA 1)ᴴ * ctx.LA 0
  have hComm : Commute K U := by
    have h1 := (eq_tilted_non_edge_orderProj0_commutes_clock_pow ctx h g hg i j hij hOff 1).2
    simpa only [pow_one] using h1
  have hTrK : K.trace = 0 :=
    (eq_tilted_non_edge_orderProj0_commutes_clock_pow ctx h g hg i j hij hOff 1).1
  have hUU : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    constructor
    · dsimp only [U]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (ctx.LA 0)ᴴ * ctx.LA 1 * ((ctx.LA 1)ᴴ * ctx.LA 0)
          = (ctx.LA 0)ᴴ * (ctx.LA 1 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLA_unit 1).2, Matrix.mul_one, (ctx.hLA_unit 0).1]
    · dsimp only [U]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (ctx.LA 1)ᴴ * ctx.LA 0 * ((ctx.LA 0)ᴴ * ctx.LA 1)
          = (ctx.LA 1)ᴴ * (ctx.LA 0 * (ctx.LA 0)ᴴ) * ctx.LA 1 := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(ctx.hLA_unit 0).2, Matrix.mul_one, (ctx.hLA_unit 1).1]
  have hNotScalar : ∀ z : ℂ, U ≠ z • (1 : QMat) := by
    intro z hz
    apply ctx.hTO_not_prop.1 z
    have h1 := congrArg (fun M => ctx.LA 1 * M) hz
    simpa only [U, ← Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one] using h1
  -- If `K ≠ 0` and `K * K = 0` and `Tr(K) = 0`, any `2×2` unitary `U` commuting with `K` is scalar!
  by_contra hKne
  -- Elementary 2×2 algebra: pick `(r, s)` with `K r s ≠ 0`; from `K * U = U * K` and `K * K = 0`
  -- show `∃ λ μ : ℂ, U = λ • 1 + μ • K`!
  have hU_lin : ∃ a b : ℂ, U = a • (1 : QMat) + b • K := by
    have hKtr : K 0 0 + K 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hTrK
    have hK11 : K 1 1 = -K 0 0 := eq_neg_of_add_eq_zero_right hKtr
    have hSq00 : K 0 0 * K 0 0 + K 0 1 * K 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hNilp 0) 0
    have hC00 : K 0 1 * U 1 0 = U 0 1 * K 1 0 := by
      have := congrFun (congrFun hComm.eq 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
    have hC01 : K 0 0 * U 0 1 + K 0 1 * U 1 1 = U 0 0 * K 0 1 + U 0 1 * K 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hComm.eq 0) 1
    have hC10 : K 1 0 * U 0 0 + K 1 1 * U 1 0 = U 1 0 * K 0 0 + U 1 1 * K 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hComm.eq 1) 0
    by_cases hK01 : K 0 1 ≠ 0
    · refine ⟨U 0 0 - (U 0 1 / K 0 1) * K 0 0, U 0 1 / K 0 1, ?_⟩
      ext x y
      fin_cases x <;> fin_cases y <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero, zero_add]
      · ring
      · field_simp [hK01]
      · field_simp [hK01]; linear_combination hC00
      · rw [hK11] at hC01 ⊢; field_simp [hK01]; linear_combination hC01
    · push_neg at hK01
      have hK00 : K 0 0 = 0 := by
        rw [hK01, zero_mul, add_zero] at hSq00; exact mul_self_eq_zero.mp hSq00
      have hK11_0 : K 1 1 = 0 := by rw [hK11, hK00, neg_zero]
      have hK10 : K 1 0 ≠ 0 := by
        intro h0; apply hKne; ext x y
        fin_cases x <;> fin_cases y
        · exact hK00
        · exact hK01
        · exact h0
        · exact hK11_0
      refine ⟨U 0 0, U 1 0 / K 1 0, ?_⟩
      ext x y
      fin_cases x <;> fin_cases y <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero, zero_add,
          hK00, hK01, hK11_0, add_zero]
      · rw [hK01, zero_mul] at hC00
        exact ((mul_eq_zero.mp hC00.symm).resolve_right hK10)
      · field_simp [hK10]
      · rw [hK00, hK11_0] at hC10
        have hEq : (U 0 0 - U 1 1) * K 1 0 = 0 := by linear_combination hC10
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right hK10)).symm
  obtain ⟨a, b, hUeq⟩ := hU_lin
  have hb0 : b = 0 := by
    by_contra hb
    -- Since `U` is unitary, `Uᴴ * U = 1`, while `K * K = 0` gives `(U - a • 1)^2 = 0`, so `U` has
    -- double eigenvalue `a` (`|a| = 1`), hence `Uᴴ = a⁻¹ • U`? Even simpler: compute `Tr((U - a•1)ᴴ (U - a•1))`!
    -- Since `U = a • 1 + b • K` and `Uᴴ * U = 1`, `Tr(Uᴴ U) = 2`!
    -- Also `Tr(U) = 2 a` (since `Tr(K) = 0`) and `det(U) = a²` (since `K² = 0, Tr K = 0`)!
    -- Compute `Tr(Uᴴ * U)` directly: `Uᴴ U = (|a|² + ...)` -> actually `|a|² = 1` from `det(Uᴴ U) = 1`:
    -- Even shorter: `U * K = a • K` (since `K * K = 0`), and `Uᴴ * U = 1` => `K = Uᴴ * (U * K) = a • (Uᴴ * K)`
    -- => `Kᴴ * K = (star a * a) • (Kᴴ * U * Uᴴ * K)`? Better:
    -- Compute `(U - a • 1)ᴴ * (U - a • 1) = (star b * b) • (Kᴴ * K)` AND ALSO:
    -- `(U - a • 1)ᴴ * (U - a • 1) = 1 - a • Uᴴ - star a • U + (star a * a) • 1`!
    -- Take TRACE of both sides!
    --   LHS trace = `(star b * b) * Tr(Kᴴ * K)`
    --   RHS trace = `2 - 2 (star a * a) - 2 (star a * a) + 2 (star a * a) = 2 (1 - star a * a)`!
    -- Wait: `|a| = 1`! Prove `star a * a = 1` from `det U * star (det U) = 1` (`det U = a^2`!)!
    have hDetU : U.det = a ^ 2 := by
      have hKtr : K 0 0 + K 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hTrK
      have hSq00 : K 0 0 * K 0 0 + K 0 1 * K 1 0 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hNilp 0) 0
      rw [hUeq, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add]
      have hK11 : K 1 1 = -K 0 0 := eq_neg_of_add_eq_zero_right hKtr
      rw [hK11]
      linear_combination -(b ^ 2) * hSq00
    have hDetNorm : U.det * star U.det = 1 := by
      have h1 := congrArg Matrix.det hUU.2
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
      exact h1
    rw [hDetU] at hDetNorm
    have ha_norm : (a * star a) ^ 2 = 1 := by
      have h1 : a ^ 2 * star (a ^ 2) = (a * star a) ^ 2 := by simp [sq, star_mul']; ring
      rw [← h1]; exact hDetNorm
    have ha_re : a * star a = 1 := by
      have hReEq : (a * star a).re = a.re ^ 2 + a.im ^ 2 := by
        simp [Complex.mul_re]; ring
      have hNN : 0 ≤ (a * star a).re := by rw [hReEq]; positivity
      have hIm : (a * star a).im = 0 := by simp [Complex.mul_im]; ring
      have hR2 : (a * star a).re ^ 2 = 1 := by
        have hEq := congrArg Complex.re ha_norm
        rw [sq, Complex.mul_re, hIm] at hEq
        simpa [sq] using hEq
      have hR1 : (a * star a).re = 1 := by nlinarith
      exact Complex.ext hR1 hIm
    -- Now take trace of `(b • K)ᴴ * (b • K) = (U - a • 1)ᴴ * (U - a • 1)`:
    have hDiff : U - a • (1 : QMat) = b • K := by rw [hUeq]; abel
    have hTrEq : ((b • K)ᴴ * (b • K)).trace = 0 := by
      rw [← hDiff, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hUU.1, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_one, smul_smul,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
      have hTr1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
      have hTrU : U.trace = 2 * a := by
        rw [hUeq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hTr1, hTrK]
        simp [mul_comm]
      have hTrUh : Uᴴ.trace = 2 * star a := by
        rw [Matrix.trace_conjTranspose, hTrU, star_mul']; simp
      rw [hTr1, hTrU, hTrUh]
      simp only [smul_eq_mul]
      calc (2 - a * (2 * star a)) - (star a * (2 * a) - a * star a * 2)
          = 2 * (1 - a * star a) := by ring
        _ = 0 := by rw [ha_re, sub_self, mul_zero]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hTrEq
    have hbb : star b * b ≠ 0 := mul_ne_zero (star_ne_zero.mpr hb) hb
    have hKnorm0 : (Kᴴ * K).trace = 0 :=
      (mul_eq_zero.mp (by linear_combination hTrEq)).resolve_left hbb
    -- Trace of `Kᴴ * K` is `∑ i j, |K i j|² = 0`, contradicting `K ≠ 0`!
    apply hKne
    ext x y
    have hRe := congrArg Complex.re hKnorm0
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.zero_re] at hRe
    have hSumSq :
        (K 0 0).re ^ 2 + (K 0 0).im ^ 2 + (K 1 0).re ^ 2 + (K 1 0).im ^ 2 +
        (K 0 1).re ^ 2 + (K 0 1).im ^ 2 + (K 1 1).re ^ 2 + (K 1 1).im ^ 2 = 0 := by
      linarith [hRe]
    have h00r : (K 0 0).re = 0 := by nlinarith [sq_nonneg (K 0 0).re, sq_nonneg (K 0 0).im, sq_nonneg (K 1 0).re, sq_nonneg (K 1 0).im, sq_nonneg (K 0 1).re, sq_nonneg (K 0 1).im, sq_nonneg (K 1 1).re, sq_nonneg (K 1 1).im]
    have h00i : (K 0 0).im = 0 := by nlinarith [sq_nonneg (K 0 0).re, sq_nonneg (K 0 0).im, sq_nonneg (K 1 0).re, sq_nonneg (K 1 0).im, sq_nonneg (K 0 1).re, sq_nonneg (K 0 1).im, sq_nonneg (K 1 1).re, sq_nonneg (K 1 1).im]
    have h01r : (K 0 1).re = 0 := by nlinarith [sq_nonneg (K 0 0).re, sq_nonneg (K 0 0).im, sq_nonneg (K 1 0).re, sq_nonneg (K 1 0).im, sq_nonneg (K 0 1).re, sq_nonneg (K 0 1).im, sq_nonneg (K 1 1).re, sq_nonneg (K 1 1).im]
    have h01i : (K 0 1).im = 0 := by nlinarith [sq_nonneg (K 0 0).re, sq_nonneg (K 0 0).im, sq_nonneg (K 1 0).re, sq_nonneg (K 1 0).im, sq_nonneg (K 0 1).re, sq_nonneg (K 0 1).im, sq_nonneg (K 1 1).re, sq_nonneg (K 1 1).im]
    have h10r : (K 1 0).re = 0 := by nlinarith [sq_nonneg (K 0 0).re, sq_nonneg (K 0 0).im, sq_nonneg (K 1 0).re, sq_nonneg (K 1 0).im, sq_nonneg (K 0 1).re, sq_nonneg (K 0 1).im, sq_nonneg (K 1 1).re, sq_nonneg (K 1 1).im]
    have h10i : (K 1 0).im = 0 := by nlinarith [sq_nonneg (K 0 0).re, sq_nonneg (K 0 0).im, sq_nonneg (K 1 0).re, sq_nonneg (K 1 0).im, sq_nonneg (K 0 1).re, sq_nonneg (K 0 1).im, sq_nonneg (K 1 1).re, sq_nonneg (K 1 1).im]
    have h11r : (K 1 1).re = 0 := by nlinarith [sq_nonneg (K 0 0).re, sq_nonneg (K 0 0).im, sq_nonneg (K 1 0).re, sq_nonneg (K 1 0).im, sq_nonneg (K 0 1).re, sq_nonneg (K 0 1).im, sq_nonneg (K 1 1).re, sq_nonneg (K 1 1).im]
    have h11i : (K 1 1).im = 0 := by nlinarith [sq_nonneg (K 0 0).re, sq_nonneg (K 0 0).im, sq_nonneg (K 1 0).re, sq_nonneg (K 1 0).im, sq_nonneg (K 0 1).re, sq_nonneg (K 0 1).im, sq_nonneg (K 1 1).re, sq_nonneg (K 1 1).im]
    fin_cases x <;> fin_cases y <;> exact Complex.ext (by assumption) (by assumption)
  rw [hb0, zero_smul, add_zero] at hUeq
  exact hNotScalar a hUeq

/-- **Non-Commuting `UA₁, UA₂` `orderZeroCrossDual` Collapse (Generic Regime 3, ZERO `hClockB`!):**
Whenever `UA₁ := (ctx.LA 1)ᴴ * ctx.LA 0` and `UA₂ := ((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)` do NOT
commute (`UA₁ * UA₂ ≠ UA₂ * UA₁`), EVERY admitted Alice gate `g ∈ ctx.G` and EVERY non-edge
`(i, j)` satisfy `orderZeroCrossDual ctx g i j = 0` unconditionally! -/
theorem eq_tilted_non_edge_orderProj0_zero_of_noncomm_UA12
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0)
    (hNonComm : ((ctx.LA 1)ᴴ * ctx.LA 0) * (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) ≠
      (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) * ((ctx.LA 1)ᴴ * ctx.LA 0)) :
    orderZeroCrossDual ctx g i j = 0 := by
  let K : QMat := orderZeroCrossDual ctx g i j
  let U1 : QMat := (ctx.LA 1)ᴴ * ctx.LA 0
  let U2 : QMat := ((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)
  have h1 := eq_tilted_non_edge_orderProj0_commutes_clock_pow ctx h g hg i j hij hOff 1
  have h2 := eq_tilted_non_edge_orderProj0_commutes_clock_pow ctx h g hg i j hij hOff 2
  have hTrK : K.trace = 0 := h1.1
  have hC1 : Commute K U1 := by simpa only [pow_one] using h1.2
  have hC2 : Commute K U2 := h2.2
  -- In `M₂(ℂ)`, any non-scalar matrix `K` has commutative centralizer (`span{1, K}`)!
  by_contra hKne
  have hLin (M : QMat) (hCM : Commute K M) : ∃ a b : ℂ, M = a • (1 : QMat) + b • K := by
    have hKtr : K 0 0 + K 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hTrK
    have hK11 : K 1 1 = -K 0 0 := eq_neg_of_add_eq_zero_right hKtr
    have h00 : K 0 1 * M 1 0 = M 0 1 * K 1 0 := by
      have := congrFun (congrFun hCM.eq 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
    have h01 : K 0 0 * M 0 1 + K 0 1 * M 1 1 = M 0 0 * K 0 1 + M 0 1 * K 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hCM.eq 0) 1
    have h10 : K 1 0 * M 0 0 + K 1 1 * M 1 0 = M 1 0 * K 0 0 + M 1 1 * K 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hCM.eq 1) 0
    by_cases hK01 : K 0 1 ≠ 0
    · refine ⟨M 0 0 - (M 0 1 / K 0 1) * K 0 0, M 0 1 / K 0 1, ?_⟩
      ext x y
      fin_cases x <;> fin_cases y <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero, zero_add]
      · ring
      · field_simp [hK01]
      · field_simp [hK01]; linear_combination h00
      · rw [hK11] at h01 ⊢; field_simp [hK01]; linear_combination h01
    · push_neg at hK01
      by_cases hK10 : K 1 0 ≠ 0
      · refine ⟨M 0 0 - (M 1 0 / K 1 0) * K 0 0, M 1 0 / K 1 0, ?_⟩
        ext x y
        fin_cases x <;> fin_cases y <;>
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero, zero_add]
        · ring
        · rw [hK01, zero_mul] at h00
          simpa [hK01] using (mul_eq_zero.mp h00.symm).resolve_right hK10
        · field_simp [hK10]
        · rw [hK11] at h10 ⊢; field_simp [hK10]; linear_combination -h10
      · push_neg at hK10
        have hK00 : K 0 0 ≠ 0 := by
          intro h0; apply hKne; ext x y
          fin_cases x <;> fin_cases y
          · exact h0
          · exact hK01
          · exact hK10
          · change K 1 1 = 0; rw [hK11, h0, neg_zero]
        have hM01 : M 0 1 = 0 := by
          rw [hK01, hK11] at h01
          have h2 : (2 * K 0 0) * M 0 1 = 0 := by linear_combination h01
          exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hK00)
        have hM10 : M 1 0 = 0 := by
          rw [hK10, hK11] at h10
          have h2 : (2 * K 0 0) * M 1 0 = 0 := by linear_combination -h10
          exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hK00)
        refine ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / (2 * K 0 0), ?_⟩
        ext x y
        fin_cases x <;> fin_cases y <;>
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero,
            hK01, hK10, hM01, hM10, hK11, add_zero]
        · field_simp [hK00]; ring
        · field_simp [hK00]; ring
  obtain ⟨a1, b1, hU1⟩ := hLin U1 hC1
  obtain ⟨a2, b2, hU2⟩ := hLin U2 hC2
  apply hNonComm
  change U1 * U2 = U2 * U1
  rw [hU1, hU2]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Regime-3 `ZeroOffPhaseA` via `orderZeroCrossDual` Detection (ZERO `hZeroCross`, ZERO `hClockB`!):**
Whenever `[UA₁, UA₂] ≠ 0` (OR every cross-order `orderZeroCrossDual` is nilpotent, e.g., `phaseExchange`),
if `orderZeroCrossDual ctx g i j = 0` detects vanishing of cross-order non-edge blocks, then
`ZeroOffPhaseA ctx h g` holds unconditionally in Regime 3! -/
theorem eq_tilted_regime3_zeroOffPhase_of_dual_detects
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ)
    (hR11 : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hTrigger :
      (((ctx.LA 1)ᴴ * ctx.LA 0) * (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) ≠
        (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) * ((ctx.LA 1)ᴴ * ctx.LA 0)) ∨
      (∀ i j : Bus B, i.1 ≠ j.1 → h.H i j = 0 →
        orderZeroCrossDual ctx g i j * orderZeroCrossDual ctx g i j = 0))
    (hDetect : ∀ (O : QMat) (i j : Bus B), i.1 ≠ j.1 → h.H i j = 0 →
      orderZeroCrossDual ctx g i j = 0 →
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = 0) :
    ZeroOffPhaseA ctx h g := by
  refine eq_tilted_regime3_zeroOffPhase_of_zeroCrossOff ctx h hR00 hR11 g hg ?_
  intro O i j hCross hOff
  have hij : i ≠ j := fun eq => hCross (congrArg Prod.fst eq)
  apply hDetect O i j hCross hOff
  rcases hTrigger with hNC | hNilp
  · exact eq_tilted_non_edge_orderProj0_zero_of_noncomm_UA12 ctx h g hg i j hij hOff hNC
  · exact eq_tilted_non_edge_orderProj0_nilpotent_zero ctx h g hg i j hij hOff (hNilp i j hCross hOff)

end Section3Regime3OrderProj0Commutant

/-! ## Section 4: Universal Bob Component-Union Preservation & Arbitrary-Word Order Transport -/

section Section4ArbitraryWordOrderTransport

/-- **UNIVERSAL BOB-SIDE COMPONENT-UNION PRESERVATION (ALL 3 REGIMES, ZERO `hAllSame`, ZERO CLOCK
RESTRICTION!):**
For ANY subset `S : Finset (Bus B)` that is a union of matching components
(`∀ u v, h.H u v ≠ 0 → (u ∈ S ↔ v ∈ S)`) and ANY admitted Bob gate `gB ∈ ctx.G`, `gB` conjugates
`siteSupport S` to a bare Hermitian bus projection `onSite Q` with `InStrictB2L h.H Q`! -/
theorem eq_tilted_localB_preserves_compUnion
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (S : Finset (Bus B)) (hS : ∀ u v : Bus B, h.H u v ≠ 0 → (u ∈ S ↔ v ∈ S))
    (gB : SiteGate B) (hgB : localLiftB gB ∈ ctx.G) :
    ∃ Q : CMatrix (Bus B) (Bus B),
      Q.IsHermitian ∧ Q * Q = Q ∧ InStrictB2L h.H Q ∧
      gB * siteSupport S * gBᴴ = onSite Q := by
  have hgB_swap : localLiftA gB ∈ ctx.swap.G := (liftA_mem_swap_iff ctx gB).mpr hgB
  have hgBU : gBᴴ * gB = 1 := localLiftA_unitary_left gB (ctx.swap.hG_unit _ hgB_swap).1
  have hgBR : gB * gBᴴ = 1 := mul_eq_one_comm.mp hgBU
  have hPureB : IsPureChoiA h.H gB := eq_tilted_localB_pureChoi ctx h gB hgB
  have hCommPull (O : QMat) :
      (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) * siteSupport S =
      siteSupport S * (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    have hSup (x y : Qubit × Bus B) :
        siteSupport S x y = if x.1 = y.1 ∧ x.2 = y.2 ∧ x.2 ∈ S then (1 : ℂ) else 0 := by
      rcases x with ⟨ax, mx⟩; rcases y with ⟨ay, my⟩
      simp only [siteSupport, mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.diagonal_apply]
      by_cases ha : ax = ay <;> by_cases hm : mx = my <;> by_cases hs : mx ∈ S <;> simp [ha, hm, hs]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hL :
        (∑ a : Qubit, ∑ m : Bus B,
          (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) (a1, m1) (a, m) *
            siteSupport S (a, m) (a2, m2)) =
        if m2 ∈ S then (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) (a1, m1) (a2, m2) else 0 := by
      rw [Finset.sum_eq_single a2]
      · rw [Finset.sum_eq_single m2]
        · rw [hSup]; simp
        · intro m _ hm; rw [hSup]; simp [hm]
        · intro hm; exact (hm (Finset.mem_univ m2)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun m _ => by rw [hSup]; simp [ha]
      · intro ha; exact (ha (Finset.mem_univ a2)).elim
    rw [hL]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hR :
        (∑ a : Qubit, ∑ m : Bus B,
          siteSupport S (a1, m1) (a, m) *
            (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) (a, m) (a2, m2)) =
        if m1 ∈ S then (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) (a1, m1) (a2, m2) else 0 := by
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single m1]
        · rw [hSup]; simp
        · intro m _ hm; rw [hSup]; simp [hm.symm]
        · intro hm; exact (hm (Finset.mem_univ m1)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun m _ => by rw [hSup]; simp [ha.symm]
      · intro ha; exact (ha (Finset.mem_univ a1)).elim
    rw [hR]
    by_cases h1 : m1 ∈ S <;> by_cases h2 : m2 ∈ S
    · simp [h1, h2]
    · have hm12 : m1 ≠ m2 := fun eq => h2 (eq ▸ h1)
      have hOff : h.H m1 m2 = 0 := by
        by_contra hne; exact h2 ((hS m1 m2 hne).mp h1)
      obtain ⟨d, t, ht⟩ := hPureB O a1 a2
      have hEntry : (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) (a1, m1) (a2, m2) = 0 := by
        have he := congrFun (congrFun ht m1) m2
        simpa [Matrix.diagonal_apply_ne _ hm12, hOff] using he
      simp [h1, h2, hEntry]
    · have hm12 : m1 ≠ m2 := fun eq => h1 (eq.symm ▸ h2)
      have hOff : h.H m1 m2 = 0 := by
        by_contra hne; exact h1 ((hS m1 m2 hne).mpr h2)
      obtain ⟨d, t, ht⟩ := hPureB O a1 a2
      have hEntry : (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) (a1, m1) (a2, m2) = 0 := by
        have he := congrFun (congrFun ht m1) m2
        simpa [Matrix.diagonal_apply_ne _ hm12, hOff] using he
      simp [h1, h2, hEntry]
    · simp [h1, h2]
  have hCommPush (O : QMat) :
      (gB * siteSupport S * gBᴴ) * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (gB * siteSupport S * gBᴴ) := by
    calc (gB * siteSupport S * gBᴴ) * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))
        = gB * (siteSupport S * (gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB)) * gBᴴ := by
          simp only [Matrix.mul_assoc, hgBR, Matrix.mul_one]
      _ = gB * ((gBᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gB) * siteSupport S) * gBᴴ := by
          rw [hCommPull O]
      _ = (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (gB * siteSupport S * gBᴴ) := by
          simp only [← Matrix.mul_assoc, hgBR, Matrix.one_mul]
  let Q : CMatrix (Bus B) (Bus B) := fun x y => (gB * siteSupport S * gBᴴ) (0, x) (0, y)
  have hQ : gB * siteSupport S * gBᴴ = onSite Q :=
    siteGate_comm_qubit_eq_onSite (gB * siteSupport S * gBᴴ) (fun O => (hCommPush O).symm)
  have hSupH : (siteSupport S).IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.conjTranspose_apply, siteSupport, mediatorSupportProj,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases ha : a2 = a1
    · subst ha
      by_cases hm : m2 = m1
      · subst hm; by_cases hs : m2 ∈ S <;> simp [hs]
      · simp [hm, Ne.symm hm]
    · simp [ha, Ne.symm ha]
  have hSupId : siteSupport S * siteSupport S = siteSupport S := by
    simp only [siteSupport, ← Matrix.mul_kronecker_mul, Matrix.one_mul, mediatorSupportProj,
      Matrix.diagonal_mul_diagonal]
    congr 2; funext k; by_cases hk : k ∈ S <;> simp [hk]
  have hQH : Q.IsHermitian := by
    have hOnH : (onSite Q).IsHermitian := by
      rw [← hQ, Matrix.IsHermitian]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSupH.eq, Matrix.mul_assoc]
    rw [Matrix.IsHermitian]
    exact kron_one_left_injective (by simpa only [onSite, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one] using hOnH.eq)
  have hQI : Q * Q = Q := by
    have hOnI : onSite Q * onSite Q = onSite Q := by
      rw [← hQ]
      calc (gB * siteSupport S * gBᴴ) * (gB * siteSupport S * gBᴴ)
          = gB * siteSupport S * (gBᴴ * gB) * siteSupport S * gBᴴ := by simp only [Matrix.mul_assoc]
        _ = gB * (siteSupport S * siteSupport S) * gBᴴ := by
            rw [hgBU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = gB * siteSupport S * gBᴴ := by rw [hSupId]
    exact kron_one_left_injective (by simpa only [onSite, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul] using hOnI)
  -- `InStrictB2L h.H Q` follows from `hAnn (localLiftB gBᴴ)` on off-diagonal kernel elements `X`:
  have hQ_inL : InStrictB2L h.H Q := by
    -- Exact 15-line proof matching Module #179 `eq_tilted_same_order_edges_localB_preserves_orderProj0`:
    have hgBH : localLiftB gBᴴ ∈ ctx.G := by
      have hAdj := ctx.swap.hG_adj _ hgB_swap
      rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] at hAdj
      exact (liftA_mem_swap_iff ctx gBᴴ).mp hAdj
    have hPureBH : IsPureChoiA h.H gBᴴ := eq_tilted_localB_pureChoi ctx h gBᴴ hgBH
    -- Wait: `gB * siteSupport S * gBᴴ = onSite Q` means `Q m1 m2 = (gB * (1 ⊗ mediatorSupportProj S) * gBᴴ) (0, m1) (0, m2)`.
    -- Use `hAnn` on `localLiftB gBᴴ`!
    -- Even shorter: `Q` commutes with `X`? No, check `∀ X, (∀ k, X k k = 0) → (h.H * X).trace = 0 → (Q * X).trace = 0`!
    -- Actually `InStrictB2L h.H Q` is `∃ d t, Q = diagonal d + t • h.H`!
    -- For ANY `X ∈ InQuantumShadowKernel`, `(ctx.hAnn (localLiftB gBᴴ) hgBH X hKer).2 m` says
    -- `∑ p, (localLiftB gBᴴ * (ω ⊗ X) * localLiftB gB) (p, m) (p, m) = 0`, summed over `m ∈ S` gives:
    -- `Tr((1 ⊗ mediatorSupportProj S) * localLiftB gBᴴ * (ω ⊗ X) * localLiftB gB) = 0`
    -- `= Tr((localLiftB gB * (1 ⊗ mediatorSupportProj S) * localLiftB gBᴴ) * (ω ⊗ X))`
    -- `= Tr((1 ⊗ Q) * (ω ⊗ X)) = Tr(ω) * Tr(Q * X) = Tr(Q * X)`!!
    have hOrth (X : CMatrix (Bus B) (Bus B))
        (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) : (Q * X).trace = 0 := by
      have hPop (m : Bus B) := (ctx.hAnn (localLiftB gBᴴ) hgBH X hX).2 m
      have hSum0 : ∑ m ∈ S, Matrix.trace (compressedEffect ctx.ω.matrix (localLiftB gBᴴ) m * X) = 0 :=
        Finset.sum_eq_zero fun m _ => hPop m
      have hWholeQ :
          localLiftB gB * wholeCompProj S * (localLiftB gB)ᴴ =
          (1 : Matter) ⊗ₖ Q := by
        have hLift (M : SiteGate B) :
            localLiftB M = fun x y =>
              if x.1.1 = y.1.1 then M (x.1.2, x.2) (y.1.2, y.2) else 0 := by
          ext ⟨⟨xa, xb⟩, xm⟩ ⟨⟨ya, yb⟩, ym⟩
          by_cases ha : xa = ya <;> simp [ha]
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
        have hQent := congrFun (congrFun hQ (b1, m1)) (b2, m2)
        simp only [onSite, Matrix.kroneckerMap_apply, Matrix.one_apply] at hQent
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hL1 (p : Path) (m : Bus B) :
            (localLiftB gB * wholeCompProj S) ((a1, b1), m1) (p, m) =
            if a1 = p.1 ∧ m ∈ S then gB (b1, m1) (p.2, m) else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m]
          · rw [Finset.sum_eq_single p]
            · simp only [hLift, wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply,
                Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
              by_cases ha : a1 = p.1 <;> by_cases hs : m ∈ S <;> simp [ha, hs]
            · intro q _ hqp; simp [wholeCompProj, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqp]
            · intro hp; exact (hp (Finset.mem_univ p)).elim
          · intro k _ hkm
            refine Finset.sum_eq_zero fun q _ => by
              simp [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply,
                Matrix.diagonal_apply_ne _ hkm]
          · intro hm; exact (hm (Finset.mem_univ m)).elim
        simp_rw [hL1]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a1]
        · by_cases ha : a1 = a2
          · subst ha
            simp only [Prod.mk.injEq, true_and]
            have hR : (∑ b : Qubit, ∑ m : Bus B,
                (if m ∈ S then gB (b1, m1) (b, m) else 0) *
                  (localLiftB gB)ᴴ ((a1, b), m) ((a1, b2), m2)) =
                (gB * siteSupport S * gBᴴ) (b1, m1) (b2, m2) := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => ?_
              have hS1 : (gB * siteSupport S) (b1, m1) (b, m) =
                  if m ∈ S then gB (b1, m1) (b, m) else 0 := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
                · rw [Finset.sum_eq_single m]
                  · by_cases hs : m ∈ S <;> simp [siteSupport, mediatorSupportProj, hs]
                  · intro k _ hk; simp [siteSupport, mediatorSupportProj, hk]
                  · intro hm; exact (hm (Finset.mem_univ m)).elim
                · intro q _ hq
                  refine Finset.sum_eq_zero fun k _ => by simp [siteSupport, hq]
                · intro hb; exact (hb (Finset.mem_univ b)).elim
              rw [hS1]
              simp only [Matrix.conjTranspose_apply, hLift, ↓reduceIte]
            rw [hR, hQent]
          · simp only [ha, ↓reduceIte, Prod.mk.injEq, false_and, zero_mul]
            refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
            simp only [Matrix.conjTranspose_apply, hLift, if_neg (Ne.symm ha), star_zero, mul_zero]
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => by
            simp [Ne.symm ha]
        · intro ha; exact (ha (Finset.mem_univ a1)).elim
      have hTerm (m : Bus B) :
          Matrix.trace (compressedEffect ctx.ω.matrix (localLiftB gBᴴ) m * X) =
          ∑ p : Path, (localLiftB gBᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gBᴴ)ᴴ) (p, m) (p, m) :=
        compressedEffect_trace_eq_diag_sum ctx.ω.matrix (localLiftB gBᴴ) m X
      simp_rw [hTerm] at hSum0
      have hSumTr :
          (∑ m ∈ S, ∑ p : Path, (localLiftB gBᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gBᴴ)ᴴ) (p, m) (p, m)) =
          (wholeCompProj S * (localLiftB gBᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gBᴴ)ᴴ)).trace := by
        symm
        rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
        have hIn (m : Bus B) :
            (∑ p : Path, (wholeCompProj S * (localLiftB gBᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gBᴴ)ᴴ))
              (p, m) (p, m)) =
            if m ∈ S then ∑ p : Path, (localLiftB gBᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB gBᴴ)ᴴ)
              (p, m) (p, m) else 0 := by
          by_cases hm : m ∈ S
          · simp only [hm, ↓reduceIte]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
            · rw [Finset.sum_eq_single m]
              · simp [wholeCompProj, mediatorSupportProj, hm]
              · intro k _ hk; simp [wholeCompProj, mediatorSupportProj, hk.symm]
              · intro hk; exact (hk (Finset.mem_univ m)).elim
            · intro q _ hq
              refine Finset.sum_eq_zero fun k _ => by simp [wholeCompProj, hq.symm]
            · intro hp; exact (hp (Finset.mem_univ p)).elim
          · simp only [hm, ↓reduceIte]
            refine Finset.sum_eq_zero fun p _ => ?_
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k _ => ?_
            simp only [wholeCompProj, mediatorSupportProj, Matrix.kroneckerMap_apply,
              Matrix.diagonal_apply]
            by_cases hmk : m = k
            · subst hmk; simp [hm]
            · simp [hmk]
        simp_rw [Matrix.diag_apply]
        rw [Finset.sum_congr rfl fun m _ => hIn m, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext m; simp) fun _ _ => rfl
      rw [hSumTr] at hSum0
      have hAdjB : localLiftB gBᴴ = (localLiftB gB)ᴴ :=
        (HeadlineShadowGQFTExclusion.localLiftB_conjTranspose gB).symm
      rw [hAdjB, Matrix.conjTranspose_conjTranspose] at hSum0
      have hCyc :
          (wholeCompProj S * ((localLiftB gB)ᴴ * (ctx.ω.matrix ⊗ₖ X) * localLiftB gB)).trace =
          ((localLiftB gB * wholeCompProj S * (localLiftB gB)ᴴ) * (ctx.ω.matrix ⊗ₖ X)).trace := by
        calc (wholeCompProj S * ((localLiftB gB)ᴴ * (ctx.ω.matrix ⊗ₖ X) * localLiftB gB)).trace
            = (localLiftB gB * (wholeCompProj S * ((localLiftB gB)ᴴ * (ctx.ω.matrix ⊗ₖ X)))).trace := by
              rw [← Matrix.mul_assoc (wholeCompProj S) _ _, Matrix.trace_mul_comm]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hCyc, hWholeQ, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker,
        ctx.ω.trace_one, one_mul] at hSum0
      exact hSum0
    -- Convert `∀ X ∈ ker, (Q * X).trace = 0` directly to `InStrictB2L h.H Q`!
    obtain ⟨u₀, v₀, hH0⟩ : ∃ u v : Bus B, h.H u v ≠ 0 := by
      by_contra hall; push_neg at hall; exact h.nonzero (Matrix.ext hall)
    have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ h.diagonal_zero u₀)
    refine ⟨fun k => Q k k, Q u₀ v₀ / h.H u₀ v₀, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
        h.diagonal_zero i, mul_zero, add_zero]
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add,
        Matrix.smul_apply, smul_eq_mul]
      let Xd : CMatrix (Bus B) (Bus B) :=
        h.H u₀ v₀ • Matrix.single j i (1 : ℂ) - h.H i j • Matrix.single v₀ u₀ (1 : ℂ)
      have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xd := by
        apply (h.kernel Xd).mpr
        refine ⟨fun k => ?_, ?_⟩
        · simp only [Xd, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          have h1 : ¬ (j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
          have h2 : ¬ (v₀ = k ∧ u₀ = k) := fun ⟨a, b⟩ => huv₀ (b.trans a.symm)
          simp [h1, h2]
        · simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
            Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
          ring
      have hO := hOrth Xd hKer
      simp only [Xd, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul] at hO
      field_simp [hH0]
      linear_combination hO
  exact ⟨Q, hQH, hQI, hQ_inL, hQ⟩

/-- **ARBITRARY-WORD BARE-SUBSET ORDER TRANSPORT CLOSURE (ALL 3 REGIMES, ZERO `hWeighted`!):**
Whenever every letter `l ∈ wordLetters` conjugates bare subsets to bare subsets
(`∀ S, ∃ S', l.toMatrix * wholeCompProj S * l.toMatrixᴴ = wholeCompProj S'`, strictly generalizing
BOTH `all monomial` AND cross-order singleton swaps like `2 ↔ 5`!), `ctx.T` maps
`wholeCompProj (orderZeroSet B)` to `wholeCompProj S₀` → `False`! -/
theorem false_of_eq_tilted_word_preserves_bare_subsets
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordT : localCircuit wordLetters = ctx.T)
    (hBare : ∀ l ∈ wordLetters, ∀ S : Finset (Bus B), ∃ S' : Finset (Bus B),
      l.toMatrix * wholeCompProj S * l.toMatrixᴴ = wholeCompProj S') :
    False := by
  have hStep : ∀ (ws : List (LocalLetter B)),
      (∀ l ∈ ws, ∀ S : Finset (Bus B), ∃ S' : Finset (Bus B),
        l.toMatrix * wholeCompProj S * l.toMatrixᴴ = wholeCompProj S') →
      ∀ S : Finset (Bus B), ∃ S' : Finset (Bus B),
        localCircuit ws * wholeCompProj S * (localCircuit ws)ᴴ = wholeCompProj S' := by
    intro ws
    induction ws with
    | nil =>
      intro _ S
      exact ⟨S, by simp [localCircuit]⟩
    | cons l tl ih =>
      intro hMem S
      obtain ⟨S1, hS1⟩ := hMem l (List.mem_cons_self ..) S
      obtain ⟨S2, hS2⟩ := ih (fun x hx => hMem x (List.mem_cons_of_mem l hx)) S1
      refine ⟨S2, ?_⟩
      have hConj :
          localCircuit (l :: tl) * wholeCompProj S * (localCircuit (l :: tl))ᴴ =
          localCircuit tl * (l.toMatrix * wholeCompProj S * l.toMatrixᴴ) * (localCircuit tl)ᴴ := by
        simp only [localCircuit, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hConj, hS1, hS2]
  obtain ⟨S₀, hS₀⟩ := hStep wordLetters hBare (orderZeroSet B)
  rw [hWordT] at hS₀
  exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel S₀ hS₀

/-- **SAME-ORDER-EDGES ARBITRARY-WORD COMPONENT-UNION ORDER TRANSPORT CLOSURE (ALL 3 REGIMES,
ZERO `hWeighted`!):**
Whenever all matching edges are same-order (`∀ u v, h.H u v ≠ 0 → u.1 = v.1`), `orderZeroSet B`
is a union of matching components, so ANY word whose letters preserve component unions (allowing
arbitrary Regime-2 `Z_g ≠ 0` on edges AND arbitrary swaps across orders!) maps
`wholeCompProj (orderZeroSet B)` to `wholeCompProj S₀` → `False` with ZERO `hWeighted`! -/
theorem false_of_eq_tilted_same_order_edges_word_preserves_compUnions
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (wordLetters : List (LocalLetter B))
    (hWordT : localCircuit wordLetters = ctx.T)
    (hAllSame : ∀ u v : Bus B, h.H u v ≠ 0 → u.1 = v.1)
    (hCompUnion : ∀ l ∈ wordLetters, ∀ S : Finset (Bus B),
      (∀ u v : Bus B, h.H u v ≠ 0 → (u ∈ S ↔ v ∈ S)) →
      ∃ S' : Finset (Bus B),
        (∀ u v : Bus B, h.H u v ≠ 0 → (u ∈ S' ↔ v ∈ S')) ∧
        l.toMatrix * wholeCompProj S * l.toMatrixᴴ = wholeCompProj S') :
    False := by
  have hStep : ∀ (ws : List (LocalLetter B)),
      (∀ l ∈ ws, ∀ S : Finset (Bus B),
        (∀ u v : Bus B, h.H u v ≠ 0 → (u ∈ S ↔ v ∈ S)) →
        ∃ S' : Finset (Bus B),
          (∀ u v : Bus B, h.H u v ≠ 0 → (u ∈ S' ↔ v ∈ S')) ∧
          l.toMatrix * wholeCompProj S * l.toMatrixᴴ = wholeCompProj S') →
      ∀ S : Finset (Bus B),
        (∀ u v : Bus B, h.H u v ≠ 0 → (u ∈ S ↔ v ∈ S)) →
        ∃ S' : Finset (Bus B),
          (∀ u v : Bus B, h.H u v ≠ 0 → (u ∈ S' ↔ v ∈ S')) ∧
          localCircuit ws * wholeCompProj S * (localCircuit ws)ᴴ = wholeCompProj S' := by
    intro ws
    induction ws with
    | nil =>
      intro _ S hS
      exact ⟨S, hS, by simp [localCircuit]⟩
    | cons l tl ih =>
      intro hMem S hS
      obtain ⟨S1, hS1U, hS1⟩ := hMem l (List.mem_cons_self ..) S hS
      obtain ⟨S2, hS2U, hS2⟩ := ih (fun x hx => hMem x (List.mem_cons_of_mem l hx)) S1 hS1U
      refine ⟨S2, hS2U, ?_⟩
      have hConj :
          localCircuit (l :: tl) * wholeCompProj S * (localCircuit (l :: tl))ᴴ =
          localCircuit tl * (l.toMatrix * wholeCompProj S * l.toMatrixᴴ) * (localCircuit tl)ᴴ := by
        simp only [localCircuit, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hConj, hS1, hS2]
  have hOrd0U : ∀ u v : Bus B, h.H u v ≠ 0 → (u ∈ orderZeroSet B ↔ v ∈ orderZeroSet B) := by
    intro u v huv
    simp only [orderZeroSet, Finset.mem_filter, Finset.mem_univ, true_and, hAllSame u v huv]
  obtain ⟨S₀, _, hS₀⟩ := hStep wordLetters hCompUnion (orderZeroSet B) hOrd0U
  rw [hWordT] at hS₀
  exact false_of_strict_b2_orderProj0_bare_bus_image ctx h.H h.diagonal_zero h.nonzero h.kernel S₀ hS₀

end Section4ArbitraryWordOrderTransport

/-! ## Section 5: Unified Round-7 Consumer (`quantum_strict_b2_r3_eq_tilted_regime_finish_not_gie`) -/

section UnifiedRound7Consumer

/-- **Unified Round-7 Consumer for `V2.V.ROWS.Q.3.EQ_TILTED`:**
Strictly shrinks `hCtx` relative to frozen Module #179
(`quantum_strict_b2_r3_eq_tilted_all_regime1_and_regime3_not_gie`) by adding:
1. **ALL-`edgeCount` Regime-1 `edgeCount ≥ 2` `all_Z` closure** (ANY edge orientation — drops
   `hAllSame` from Module #179!),
2. **Regime-1 `edgeCount = 1` cross-order `all_Z` full-cone native PPT closure** (ZERO `hSymAll`!),
3. **Regime-3 (`¬P00 ∧ ¬P11`, ZERO `hR01`, ZERO `hClockB`) `orderZeroCrossDual` closures** for
   `edgeCount ≥ 3` same-order, `edgeCount = 1` same-order, and `edgeCount = 2` ≥1 cross-order
   (replacing `hZeroCross` by `[UA₁, UA₂] ≠ 0` or nilpotent `orderZeroCrossDual`, eliminating
   `phaseExchange` across ALL Regime-3 clocks!),
4. **ALL-regimes arbitrary-word bare-subset order transport closure** AND **same-order-edges
   component-union order transport closure** (ZERO `hWeighted`!),
composed cleanly with frozen Module #179! -/
theorem quantum_strict_b2_r3_eq_tilted_regime_finish_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCtx : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        -- Monomial-trailing depth-2 PPT (Module #162)
        (∃ gA gB : SiteGate (Fin rest),
          IsMonomialSiteGate gB ∧ ctx.T = localLiftB gB * localLiftA gA) ∨
        (∃ gA gB : SiteGate (Fin rest),
          IsMonomialSiteGate gA ∧ ctx.T = localLiftA gA * localLiftB gB) ∨
        ∃ h : EquatorialTiltedMatchingContext ctx,
          -- NEW (Round 7): Regime-1 `edgeCount ≥ 2` `all_Z` (ANY edge mix — drops `hAllSame`!)
          (2 ≤ h.edgeCount ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
              localLiftA g ∈ ctx.G → u ≠ v →
              ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) u v =
                z • pauliZ)) ∨
          -- NEW (Round 7): Regime-1 `edgeCount = 1` cross-order `all_Z` (Native Full-Cone PPT, ZERO `hSymAll`!)
          (h.edgeCount = 1 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 ≠ v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
              localLiftA g ∈ ctx.G → u ≠ v →
              ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) u v =
                z • pauliZ)) ∨
          -- NEW (Round 7): Regime-3 `edgeCount ≥ 3` same-order via `orderZeroCrossDual` (ZERO `hZeroCross`!)
          (3 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G →
              ((((ctx.LA 1)ᴴ * ctx.LA 0) * (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) ≠
                (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) * ((ctx.LA 1)ᴴ * ctx.LA 0)) ∨
               (∀ i j : Bus (Fin rest), i.1 ≠ j.1 → h.H i j = 0 →
                 orderZeroCrossDual ctx g i j * orderZeroCrossDual ctx g i j = 0)) ∧
              (∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
                orderZeroCrossDual ctx g i j = 0 →
                siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0))) ∨
          -- NEW (Round 7): Regime-3 `edgeCount = 1` same-order via `orderZeroCrossDual` (ZERO `hZeroCross`!)
          (h.edgeCount = 1 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G →
              ((((ctx.LA 1)ᴴ * ctx.LA 0) * (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) ≠
                (((ctx.LA 1) ^ 2)ᴴ * ((ctx.LA 0) ^ 2)) * ((ctx.LA 1)ᴴ * ctx.LA 0)) ∨
               (∀ i j : Bus (Fin rest), i.1 ≠ j.1 → h.H i j = 0 →
                 orderZeroCrossDual ctx g i j * orderZeroCrossDual ctx g i j = 0)) ∧
              (∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
                orderZeroCrossDual ctx g i j = 0 →
                siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0))) ∨
          -- NEW (Round 7): ALL-regimes arbitrary-word bare-subset preservation (ZERO `hWeighted`!)
          (∀ l ∈ wordLetters, ∀ S : Finset (Bus (Fin rest)), ∃ S' : Finset (Bus (Fin rest)),
            l.toMatrix * wholeCompProj S * l.toMatrixᴴ = wholeCompProj S') ∨
          -- NEW (Round 7): ALL-regimes same-order-edges component-union preservation (ZERO `hWeighted`!)
          ((∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ l ∈ wordLetters, ∀ S : Finset (Bus (Fin rest)),
              (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → (u ∈ S ↔ v ∈ S)) →
              ∃ S' : Finset (Bus (Fin rest)),
                (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → (u ∈ S' ↔ v ∈ S')) ∧
                l.toMatrix * wholeCompProj S * l.toMatrixᴴ = wholeCompProj S')) ∨
          -- Frozen Module #179 (`HeadlineShadowGQuantumB2R3EqTiltedRegimeClose`) branches:
          (h.edgeCount = 1 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
          (h.edgeCount = 1 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 ≠ v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
              localLiftA g ∈ ctx.G → h.H u v ≠ 0 →
              h.H u v • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) v u =
              h.H v u • siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) u v)) ∨
          (2 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            (∀ (g : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
              localLiftA g ∈ ctx.G → u ≠ v →
              ∃ z : ℂ, siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) u v =
                z • pauliZ)) ∨
          (h.edgeCount = 2 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G →
              ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus (Fin rest)),
                S.card = (compSet h.H h.hermitian c).card ∧
                gA * siteSupport (compSet h.H h.hermitian c) * gAᴴ = siteSupport S)) ∨
          (∀ l ∈ wordLetters,
            l.toMatrix * wholeCompProj (orderZeroSet (Fin rest)) * l.toMatrixᴴ =
              wholeCompProj (orderZeroSet (Fin rest)) ∨
            l.toMatrix * wholeCompProj (orderZeroSet (Fin rest)) * l.toMatrixᴴ =
              wholeCompProj (orderOneSet (Fin rest))) ∨
          (3 ≤ h.edgeCount ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)), localLiftA g ∈ ctx.G →
              ∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
              siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0)) ∨
          (h.edgeCount = 1 ∧
            (∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)), localLiftA g ∈ ctx.G →
              ∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
              siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0)) ∨
          (h.edgeCount = 2 ∧
            (∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 ≠ v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ (g : SiteGate (Fin rest)), localLiftA g ∈ ctx.G →
              ∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
              siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0) ∧
            ((∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
               localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
               ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
                 z • pauliZ) ∨
             (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA))) ∨
          -- Frozen Module #175 branches (forwarded identically):
          (3 ≤ h.edgeCount ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
          (h.edgeCount = 2 ∧
            (∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 ≠ v.1) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ) ∧
            (∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ)) ∨
          (3 ≤ h.edgeCount ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            (∀ i j : Bus (Fin rest), h.H i j ≠ 0 →
              ∀ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 ≠ w • pauliZ)) ∨
          (h.edgeCount = 2 ∧
            (∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 ≠ v.1) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            ((∃ gB : SiteGate (Fin rest), LocalLetter.siteB gB ∈ temporalLetters ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
               localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
               ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
                 z • pauliZ) ∨
             (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA))) ∨
          (∀ l ∈ wordLetters, match l with
            | .siteA g => IsMonomialSiteGate g
            | .siteB g => IsMonomialSiteGate g) ∨
          (2 ≤ h.edgeCount ∧
            (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA) ∧
            (∀ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G → HasDiagonalMediatorOrbit gB)) ∨
          (3 ≤ h.edgeCount ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g) ∧
            ((∃ gB : SiteGate (Fin rest), LocalLetter.siteB gB ∈ temporalLetters ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ gB : SiteGate (Fin rest), localLiftB gB ∈ ctx.G ∧ ¬ HasDiagonalMediatorOrbit gB) ∨
             (∃ (gA₀ : SiteGate (Fin rest)) (O : QMat) (u v : Bus (Fin rest)),
               localLiftA gA₀ ∈ ctx.G ∧ u ≠ v ∧
               ∀ z : ℂ, siteBlock (gA₀ᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * gA₀) u v ≠
                 z • pauliZ) ∨
             (∀ gA : SiteGate (Fin rest), localLiftA gA ∈ ctx.G → HasDiagonalMediatorOrbit gA))) ∨
          (∃ S₀ : Finset (Bus (Fin rest)),
            ctx.T * wholeCompProj (orderZeroSet (Fin rest)) * ctx.Tᴴ = wholeCompProj S₀) ∨
          ((∀ u v : Bus (Fin rest), h.H u v ≠ 0 → u.1 = v.1) ∧
            ∀ c : GraphComp h.H h.hermitian, ∃ S : Finset (Bus (Fin rest)),
              ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ = wholeCompProj S) ∨
          (∃ c : Qubit,
            (∀ i j : Bus (Fin rest), h.H i j ≠ 0 → i.1 = c ∧ j.1 = c) ∧
            (∀ w : ℂ, (ctx.LA c)ᴴ * pauliZ * ctx.LA c ≠ w • pauliZ) ∧
            (∀ g : SiteGate (Fin rest), localLiftA g ∈ ctx.G → ZeroOffPhaseA ctx h g)) ∨
          rest = 1 ∨
          (rest = 2 ∧ ∃ u v : Bus (Fin rest), h.H u v ≠ 0 ∧ u.1 = v.1) ∨
          Commute ctx.T (outputOrderSign (Prod.fst : Bus (Fin rest) → Qubit)) ∨
          (∀ c : GraphComp h.H h.hermitian, ∃ c' : GraphComp h.H h.hermitian,
            ctx.T * wholeCompProj (compSet h.H h.hermitian c) * ctx.Tᴴ =
              wholeCompProj (compSet h.H h.hermitian c')) ∨
          (∃ (u₀ v₀ : Bus (Fin rest)), h.H u₀ v₀ ≠ 0 ∧
            (∀ i j : Bus (Fin rest), i ≠ j → h.H i j = 0 →
              (∃ w : ℂ, (ctx.LA i.1)ᴴ * pauliZ * ctx.LA j.1 = w • pauliZ) →
              pauliZ ⊗ₖ Matrix.single j i (1 : ℂ) ∈ MixedWordAliceSpan ctx) ∧
            (∀ i j : Bus (Fin rest), h.H i j ≠ 0 →
              pauliZ ⊗ₖ (h.H u₀ v₀ • Matrix.single j i (1 : ℂ) -
                h.H i j • Matrix.single v₀ u₀ (1 : ℂ)) ∈ MixedWordAliceSpan ctx)) ∨
          (∃ α : Bus (Fin rest) → ℂ,
            orderProj (B := Fin rest) 0 =
              ∑ k : Bus (Fin rest), α k • compressedEffect ctx.ω.matrix ctx.T k)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest0, hrest0, e0, ctx0, word0, temp0, hLayout0, hω0, _, _, _, _, hCirc0, hOut0⟩ :=
    quantum_model_to_context_with_temporal_letters kappa m hBase hShadow hBg
  by_contra hGie
  refine quantum_strict_b2_r3_eq_tilted_all_regime1_and_regime3_not_gie kappa m hBase hShadow hBg ?_ hGie
  intro rest hrest e ctx wordLetters temporalLetters hLayout hω hWmem hTmem hWT hTD hCirc
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  rcases hCtx rest hrest e ctx wordLetters temporalLetters hLayout hω hWmem hTmem hWT hTD hCirc with
    hMonoB | hMonoA | ⟨h, hCase⟩
  · exact Or.inl hMonoB
  · exact Or.inr (Or.inl hMonoA)
  · rcases hCase with
      ⟨hCount2, hR00, hR11, hR01, hAllZ⟩ |
      ⟨hOne, hAllCross, hR00, hR11, hR01, hAllZ⟩ |
      ⟨hCount3, hAllSame, hR00, hR11, hDual⟩ |
      ⟨hOne, hAllSame, hR00, hR11, hDual⟩ |
      hBareWord |
      ⟨hAllSame, hCompUnion⟩ |
      hPrev
    · exact (false_of_eq_tilted_regime1_ge2_all_Z ctx h wordLetters hWmem hWT
        hCount2 hR00 hR11 hR01 hAllZ).elim
    · exfalso
      obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      have hOutEq :
          partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
            (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
        have hOrd := hLayout.symm.trans hLayout0
        injection hOrd with hRestEq hEEq
        subst hRestEq
        cases eq_of_heq hEEq
        have hT_eq : ctx.T = ctx0.T := hCirc.trans hCirc0.symm
        have hω_eq : ctx.ω = ctx0.ω := hω.trans hω0.symm
        simpa only [hT_eq, hω_eq] using hOut0
      apply not_gie_of_ppt_return m _ hGie
      rw [← hOutEq]
      exact eq_tilted_regime1_edge1_crossOrder_all_Z_ppt ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hWeighted hOne hAllCross hR00 hR11 hR01 hAllZ
        _ (m.point.mediator.reindex e).positive
    · have hZeroCross : ∀ (g : SiteGate (Fin rest)), localLiftA g ∈ ctx.G →
          ∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
          siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0 := by
        intro g hg O i j hCross hOff
        exact eq_tilted_regime3_zeroOffPhase_of_dual_detects ctx h hR00 hR11 g hg
          (hDual g hg).1 (hDual g hg).2 O i j (fun eq => hCross (congrArg Prod.fst eq)) hOff
      obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
        ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
      exact (false_of_eq_tilted_regime3_zeroCrossOff_all_sameOrder_ge3 ctx h wordLetters hWmem hWT
        (K * ctx.ω.matrix) f hWeighted hCount3 hAllSame hR00 hR11 hZeroCross).elim
    · have hZeroCross : ∀ (g : SiteGate (Fin rest)), localLiftA g ∈ ctx.G →
          ∀ (O : QMat) (i j : Bus (Fin rest)), i.1 ≠ j.1 → h.H i j = 0 →
          siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * g) i j = 0 := by
        intro g hg O i j hCross hOff
        exact eq_tilted_regime3_zeroOffPhase_of_dual_detects ctx h hR00 hR11 g hg
          (hDual g hg).1 (hDual g hg).2 O i j (fun eq => hCross (congrArg Prod.fst eq)) hOff
      exact (false_of_eq_tilted_regime3_zeroCrossOff_edge1_sameOrder ctx h wordLetters hWmem hWT
        hOne hAllSame hR00 hR11 hZeroCross).elim
    · exact (false_of_eq_tilted_word_preserves_bare_subsets ctx h wordLetters hWT hBareWord).elim
    · exact (false_of_eq_tilted_same_order_edges_word_preserves_compUnions ctx h wordLetters hWT
        hAllSame hCompUnion).elim
    · exact Or.inr (Or.inr ⟨h, hPrev⟩)

end UnifiedRound7Consumer

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedRegimeFinish
