import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIDualMargin
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Strict-B2 Rank-2 Cross-Order-Edge IG/GI: Same-Layout Extraction, Raw-Slice-4 Orthogonal
Component Subspaces, Double Support-Face Closed-Cone Duality & Congruence Spectral Return

**Wave:** `WAVE-20261201-IGGI-A-DOUBLE-FACE-SPECTRAL-NEON`
**Leaf:** `V2.V.ROWS.Q.2.IGGI_A` (`w = 8.0`)
**Route:** `ROUTE-B2-R2-IGGI-SIGNED-ORBIT-DOUBLE-FACE-SPECTRAL`

## Architecture & Scope (100% Uniform Across Arbitrary Finite Nonempty `B`, Asymmetric & Both-Low)

1. **Section 1 — Same-Layout Full-Alphabet Extractor Upgrade:**
   - `quantum_model_to_context_full_alphabet_with_order`: upgrades Module #127's
     `quantum_model_to_context_full_alphabet` on the EXACT SAME extracted layout
     `(rest, hrest, e, ctx, primitiveLetters, wordLetters, temporalLetters)` to also expose:
     (i) `m.core.order = .shared rest e` (`hOrder`), AND
     (ii) `∀ c : Fin m.core.primitiveCount, (primitiveLetters c).toMatrix = reindexedCircuit m e [c]`
          (the singleton-circuit identification).

2. **Section 2 — Rank-Free Raw-Slice-4 Orthogonal Component-Subspace Preservation Law:**
   - Covers BOTH asymmetric (one side paired rank `< 7`) AND both-low (both sides paired rank `< 7`)
     regimes wherever the acting site has raw slice rank 4 — WITHOUT requiring paired rank ≥ 7 or
     pointwise spectator fixation (calibrated against Codex's 5-bus rank-6 `S_{56}` control!).
   - Proves unconditionally (`rawSlice4_siteB_colVec_orth`, `rawSlice4_siteB_compSubspace_orth`,
     `rawSlice4_siteB_compSubspace_finrank_eq_card`, plus Site-A mirrors and adjoint/product
     preservation):
     for any acting local unitary `g ∈ ctx.G` and `H`-component partition `C_α ⊆ Label B`,
     annihilation on `E_{ij}` (`H i j = 0`) makes the mediator column-coefficient subspaces
     `𝒱(g, C_α)` pairwise orthogonal, and unitarity forces `finrank ℂ (𝒱(g, C_α)) = |C_α|`!

3. **Section 3 — Double Support-Face (`P = supp ω`, `R = supp ω^Γ`) Closed-Cone Duality
   (Exact Zero-Margin Separation!):**
   - `exists_support_proj_strict_lower_bound`: for EVERY nonzero PSD `M : Matter`, constructs the
     exact spectral support projector `P` (`Pᴴ = P`, `P² = P`, `P M P = M`) and strict eigenvalue
     lower bound `c > 0` with `(M - (c : ℂ) • P).PosSemidef`.
   - Defines the double-face annihilator subspace `doubleFaceAnnihilator P R L` and the double-face
     dual convex cone `doubleFaceDualCone P R L = { P A P + (R B R)^{Γ_B} + E | A, B ⪰ 0, E ∈ L_DF }`.
   - Proves unconditionally:
     - `doubleFaceDualCone_trace_re_nonneg`: exact soundness (`Q ∈ 𝒦_DF → 0 ≤ (Q * ω).trace.re`),
     - `doubleFaceDualCone_isClosed`: exact closedness via trace coercivity
       `c_ω Tr(P A P) + c_Γ Tr(R B R) ≤ Tr(X ω).re` and finite-dimensional compactness!
     - `mem_doubleFaceDualCone_iff_forall_feasible_nonneg`: exact ZERO-MARGIN Hahn–Banach
       primal-dual equivalence (`Q ∈ 𝒦_DF ↔ ∀ feasible double-face PPT σ, 0 ≤ Tr(Q σ).re`)!

4. **Section 4 — Exact Arbitrary-Component-Size Congruence Spectral Equivalence (`D_v + β_v H`)
   & Master Native Returns (`11 / 1000`):**
   - Defines `congruenceNormalizedH d H` (`S_v = D_v^{-1/2} H D_v^{-1/2}` on positive diagonal support)
     and proves the **exact bidirectional congruence equivalence**
     `diag_add_smul_posSemidef_iff_congruence_spectral`:
     `(Matrix.diagonal d + (β : ℂ) • H).PosSemidef ↔`
     `(∀ i, 0 ≤ d i) ∧ (∀ i j, d i = 0 → β • H i j = 0) ∧ (∀ k, 0 ≤ 1 + β * hSv.eigenvalues k)`
     (valid for arbitrary finite index type `ι`, including boundary equality `= 0`!).
   - Proves `shiftedMarginPencilSector_eq_diag_add_smul_H` and wires BOTH the double-face closed-cone
     exit and the congruence spectral exit into `quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_spectral`
     at literal threshold `1/100 + 1/1000 = 11/1000`!
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical Topology
open scoped Matrix.Norms.Elementwise

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12Close HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR1MixedFinish
open HeadlineShadowGQuantumB2NativeR2CloseAll
open HeadlineShadowGQuantumB2NativeR2NoCrossMonomial
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR2IGGIOpAnn
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIFinal
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR2IGGISupportRed
open HeadlineShadowGQuantumB2NativeR2IGGIInverseOrbit
open HeadlineShadowGQuantumB2NativeR2IGGIDualMargin

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Section 1: Same-Layout Full-Alphabet Extractor Upgrade (`hOrder` + Singleton Circuit) -/

/-- **Same-Layout Full-Alphabet Native Extraction (`hOrder` + Singleton Circuit Exposed):**
Upgrades `quantum_model_to_context_full_alphabet` on the EXACT SAME extracted layout
`(rest, hrest, e, ctx, primitiveLetters, wordLetters, temporalLetters)` so downstream assembly
receives BOTH `m.core.order = .shared rest e` AND
`∀ c, (primitiveLetters c).toMatrix = reindexedCircuit m e [c]` without re-extracting! -/
theorem quantum_model_to_context_full_alphabet_with_order
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa)) (hG : ShadowGPredicate m)
    (hBg : m.core.background = .quantum) :
    ∃ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e ∧
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∃ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        ctx.ω = m.point.matter ∧
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix = reindexedCircuit m e [c]) ∧
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) ∧
        wordLetters = m.core.word.map primitiveLetters ∧
        temporalLetters = m.temporalWord.map primitiveLetters ∧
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
    match c with
    | 0 =>
      change (m.temporal.b1.matrix * m.temporal.a1.matrix)ᴴ *
          (m.temporal.b1.matrix * m.temporal.a1.matrix) = 1 ∧ _
      have h1 : (m.temporal.b1.matrix * m.temporal.a1.matrix)ᴴ *
          (m.temporal.b1.matrix * m.temporal.a1.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.b1.matrixᴴ,
          show m.temporal.b1.matrixᴴ * m.temporal.b1.matrix = 1 from m.temporal.b1.legal,
          Matrix.one_mul, show m.temporal.a1.matrixᴴ * m.temporal.a1.matrix = 1 from m.temporal.a1.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    | 1 =>
      change (m.temporal.a1.matrix * m.temporal.b1.matrix)ᴴ *
          (m.temporal.a1.matrix * m.temporal.b1.matrix) = 1 ∧ _
      have h1 : (m.temporal.a1.matrix * m.temporal.b1.matrix)ᴴ *
          (m.temporal.a1.matrix * m.temporal.b1.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.a1.matrixᴴ,
          show m.temporal.a1.matrixᴴ * m.temporal.a1.matrix = 1 from m.temporal.a1.legal,
          Matrix.one_mul, show m.temporal.b1.matrixᴴ * m.temporal.b1.matrix = 1 from m.temporal.b1.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
  have hLB_unit : ∀ c, (localBranchB m.temporal c)ᴴ * localBranchB m.temporal c = 1 ∧
      localBranchB m.temporal c * (localBranchB m.temporal c)ᴴ = 1 := by
    intro c
    match c with
    | 0 =>
      change (m.temporal.b2.matrix * m.temporal.a2.matrix)ᴴ *
          (m.temporal.b2.matrix * m.temporal.a2.matrix) = 1 ∧ _
      have h1 : (m.temporal.b2.matrix * m.temporal.a2.matrix)ᴴ *
          (m.temporal.b2.matrix * m.temporal.a2.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.b2.matrixᴴ,
          show m.temporal.b2.matrixᴴ * m.temporal.b2.matrix = 1 from m.temporal.b2.legal,
          Matrix.one_mul, show m.temporal.a2.matrixᴴ * m.temporal.a2.matrix = 1 from m.temporal.a2.legal]
      exact ⟨h1, mul_eq_one_comm.mp h1⟩
    | 1 =>
      change (m.temporal.a2.matrix * m.temporal.b2.matrix)ᴴ *
          (m.temporal.a2.matrix * m.temporal.b2.matrix) = 1 ∧ _
      have h1 : (m.temporal.a2.matrix * m.temporal.b2.matrix)ᴴ *
          (m.temporal.a2.matrix * m.temporal.b2.matrix) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc m.temporal.a2.matrixᴴ,
          show m.temporal.a2.matrixᴴ * m.temporal.a2.matrix = 1 from m.temporal.a2.legal,
          Matrix.one_mul, show m.temporal.b2.matrixᴴ * m.temporal.b2.matrix = 1 from m.temporal.b2.legal]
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
      hLA_sim := ⟨m.temporal.a1.matrix, m.temporal.a1.legal, mul_eq_one_comm.mp m.temporal.a1.legal, by
        change m.temporal.a1.matrix * m.temporal.b1.matrix =
          m.temporal.a1.matrix * (m.temporal.b1.matrix * m.temporal.a1.matrix) * m.temporal.a1.matrixᴴ
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp m.temporal.a1.legal, Matrix.mul_one]⟩
      hLB_sim := ⟨m.temporal.a2.matrix, m.temporal.a2.legal, mul_eq_one_comm.mp m.temporal.a2.legal, by
        change m.temporal.a2.matrix * m.temporal.b2.matrix =
          m.temporal.a2.matrix * (m.temporal.b2.matrix * m.temporal.a2.matrix) * m.temporal.a2.matrixᴴ
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp m.temporal.a2.legal, Matrix.mul_one]⟩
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
  have hMapCirc (w : List (Fin m.core.primitiveCount)) :
      localCircuit (w.map mkLetter) = reindexedCircuit m e w := by
    induction w with
    | nil => simp only [List.map_nil, localCircuit, reindexedCircuit_nil]
    | cons c u ih =>
      simp only [List.map_cons, localCircuit, ih, hmkLetter c]
      have hsplit : c :: u = [c] ++ u := rfl
      rw [hsplit, reindexedCircuit_append]
  have hPrimMem : ∀ c : Fin m.core.primitiveCount,
      (mkLetter c).toMatrix ∈ ctx.G ∧ (mkLetter c).toMatrixᴴ ∈ ctx.G := by
    intro c
    have hMem : (mkLetter c).toMatrix ∈ ctx.G := by
      rw [hmkLetter c]
      exact ⟨[(c, true)], by simp [signedCircuit]⟩
    exact ⟨hMem, ctx.hG_adj _ hMem⟩
  refine ⟨rest, hrest, e, hOrder, ctx, mkLetter, m.core.word.map mkLetter,
    m.temporalWord.map mkLetter, rfl, hmkLetter, hPrimMem, rfl, rfl, ?_, ?_,
    hMapCirc m.core.word, ?_, rfl, ?_⟩
  · intro l hl
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    exact (hPrimMem c).1
  · intro l hl
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    exact (hPrimMem c).1
  · rw [hMapCirc m.temporalWord, hD_eq]
  · change partialTraceRight _ = partialTraceRight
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
      have hR : reindexedCircuit m e m.core.word =
          (ProcessEmbedding.circuit m.core.alphabet m.core.word).submatrix E_eq E_eq := rfl
      rw [hR]
      ext x y
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
      calc
        ∑ z : Whole (Qubit × Fin rest),
            (∑ w : Whole (Qubit × Fin rest),
              ProcessEmbedding.circuit m.core.alphabet m.core.word (E_eq x) (E_eq w) *
                (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix) (E_eq w) (E_eq z)) *
              star (ProcessEmbedding.circuit m.core.alphabet m.core.word (E_eq y) (E_eq z))
            = ∑ z : Whole (Qubit × Fin rest),
                (∑ w : Whole (Fin m.core.mediatorSize),
                  ProcessEmbedding.circuit m.core.alphabet m.core.word (E_eq x) w *
                    (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix) w (E_eq z)) *
                  star (ProcessEmbedding.circuit m.core.alphabet m.core.word (E_eq y) (E_eq z)) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              congr 1
              exact Fintype.sum_equiv E_eq _ _ fun _ => rfl
        _ = ∑ z : Whole (Fin m.core.mediatorSize),
              (∑ w : Whole (Fin m.core.mediatorSize),
                ProcessEmbedding.circuit m.core.alphabet m.core.word (E_eq x) w *
                  (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix) w z) *
                star (ProcessEmbedding.circuit m.core.alphabet m.core.word (E_eq y) z) :=
              Fintype.sum_equiv E_eq _ _ fun _ => rfl
    rw [hMat]
    ext p q
    simp only [partialTraceRight, Matrix.submatrix_apply, E_eq, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-! ## Section 2: Rank-Free Raw-Slice-4 Orthogonal Component-Subspace Preservation Law -/

section RawSlice4ComponentSubspaces

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Raw Bob `2 × 2` slice of a two-qubit preparation `ω` at Alice indices `(a₁, a₂)`. -/
def rawSliceB (ω : Matter) (a₁ a₂ : Qubit) : QMat :=
  fun b₁ b₂ => ω (a₁, b₁) (a₂, b₂)

/-- Raw Alice `2 × 2` slice of a two-qubit preparation `ω` at Bob indices `(b₁, b₂)`. -/
def rawSliceA (ω : Matter) (b₁ b₂ : Qubit) : QMat :=
  fun a₁ a₂ => ω (a₁, b₁) (a₂, b₂)

/-- Raw slice rank 4 on Site B (`span_ℂ { rawSliceB ω a₁ a₂ } = ⊤` in `M_2(ℂ)`). -/
def HasRawSliceRank4B (ω : Matter) : Prop :=
  Submodule.span ℂ (Set.range fun p : Qubit × Qubit => rawSliceB ω p.1 p.2) = ⊤

/-- Raw slice rank 4 on Site A (`span_ℂ { rawSliceA ω b₁ b₂ } = ⊤` in `M_2(ℂ)`). -/
def HasRawSliceRank4A (ω : Matter) : Prop :=
  Submodule.span ℂ (Set.range fun p : Qubit × Qubit => rawSliceA ω p.1 p.2) = ⊤

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Mediator column-coefficient vector `r ↦ g (q_out, r) (q_in, i)` for a single-site gate `g`. -/
def siteColVec (g : SiteGate B) (i : Label B) (q_out q_in : Qubit) : Label B → ℂ :=
  fun r => g (q_out, r) (q_in, i)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Mediator image subspace `𝒱(g, S) ≤ (Label B → ℂ)` spanned by all column-coefficient vectors
of `g` originating from input labels `i ∈ S`. -/
def mediatorColSubspace (g : SiteGate B) (S : Finset (Label B)) :
    Submodule ℂ (Label B → ℂ) :=
  Submodule.span ℂ
    {v : Label B → ℂ | ∃ i ∈ S, ∃ q_out q_in : Qubit, v = siteColVec g i q_out q_in}

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem trace_mul_zero_of_span_top {C : QMat} {fam : Qubit × Qubit → QMat}
    (hSpan : Submodule.span ℂ (Set.range fam) = ⊤)
    (hZero : ∀ p : Qubit × Qubit, (C * fam p).trace = 0) : C = 0 := by
  have hAll : ∀ M : QMat, (C * M).trace = 0 := by
    intro M
    have hMem : M ∈ Submodule.span ℂ (Set.range fam) := by rw [hSpan]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hMem
    · rintro _ ⟨p, rfl⟩; exact hZero p
    · simp
    · intro x y _ _ hx hy; rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
    · intro c x _ hx; rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]
  ext x y
  have hSingle := hAll (Matrix.single y x (1 : ℂ))
  simpa [Matrix.trace_mul_single] using hSingle

/-- **Rank-Free Raw-Slice-4 Column-Vector Orthogonality (Site B):**
Whenever Site B has raw slice rank 4 (`HasRawSliceRank4B ctx.ω.matrix`, NO paired-rank-7 floor!),
any admitted Site-B gate `localLiftB g ∈ ctx.G` and any two labels `i ≠ j` with `H j i = 0`
(in particular labels in distinct `H`-components!) have pairwise orthogonal mediator column
coefficient vectors `star (siteColVec g j b₂ y) ⬝ᵥ siteColVec g i b₁ x = 0`! -/
theorem rawSlice4_siteB_colVec_orth (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    (hRawB : HasRawSliceRank4B ctx.ω.matrix)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G)
    {i j : Label B} (hij : i ≠ j) (hMissing : H j i = 0)
    (b₁ b₂ x y : Qubit) :
    star (siteColVec g j b₂ y) ⬝ᵥ siteColVec g i b₁ x = 0 := by
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) := by
    refine (hk _).mpr ⟨fun k => ?_, by rwa [trace_mul_matUnit]⟩
    simp [matUnit, show ¬ (k = i ∧ k = j) from fun e => hij (e.1.symm.trans e.2)]
  have hAnn := (ctx.hAnn (localLiftB g) hg (matUnit i j) hKer).1
  let C : QMat := fun y' x' =>
    ∑ r : Label B, star (g (b₂, r) (y', j)) * g (b₁, r) (x', i)
  have hCzero : C = 0 := by
    refine trace_mul_zero_of_span_top hRawB fun p => ?_
    have hEntry := congrFun (congrFun hAnn (p.1, b₁)) (p.2, b₂)
    simp only [partialTraceRight, Matrix.zero_apply] at hEntry
    have hEq : (C * rawSliceB ctx.ω.matrix p.1 p.2).trace =
        ∑ r : Label B,
          (localLiftB g * (ctx.ω.matrix ⊗ₖ matUnit i j) * (localLiftB g)ᴴ)
            ((p.1, b₁), r) ((p.2, b₂), r) := by
      trans (∑ r : Label B, ∑ y' : Qubit, ∑ x' : Qubit,
          star (g (b₂, r) (y', j)) * g (b₁, r) (x', i) * ctx.ω.matrix (p.1, x') (p.2, y'))
      · calc
          (C * rawSliceB ctx.ω.matrix p.1 p.2).trace
              = ∑ y' : Qubit, ∑ x' : Qubit, ∑ r : Label B,
                  star (g (b₂, r) (y', j)) * g (b₁, r) (x', i) *
                    ctx.ω.matrix (p.1, x') (p.2, y') := by
                simp only [C, rawSliceB, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
                  Finset.sum_mul]
          _ = ∑ y' : Qubit, ∑ r : Label B, ∑ x' : Qubit,
                  star (g (b₂, r) (y', j)) * g (b₁, r) (x', i) *
                    ctx.ω.matrix (p.1, x') (p.2, y') :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : Label B, ∑ y' : Qubit, ∑ x' : Qubit,
                  star (g (b₂, r) (y', j)) * g (b₁, r) (x', i) *
                    ctx.ω.matrix (p.1, x') (p.2, y') := Finset.sum_comm
      · refine Finset.sum_congr rfl fun r _ => ?_
        -- Direct expansion of `(localLiftB g * (ω ⊗ matUnit i j) * (localLiftB g)ᴴ) ((p.1,b1),r) ((p.2,b2),r)`
        symm
        calc
          (localLiftB g * (ctx.ω.matrix ⊗ₖ matUnit i j) * (localLiftB g)ᴴ)
              ((p.1, b₁), r) ((p.2, b₂), r)
              = ∑ q : Path, ∑ m : Label B,
                  (∑ w1 : Path, ∑ m1 : Label B,
                    localLiftB g ((p.1, b₁), r) (w1, m1) *
                      (ctx.ω.matrix w1 q * matUnit i j m1 m)) *
                  star (localLiftB g ((p.2, b₂), r) (q, m)) := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun m _ => ?_
                rw [Matrix.mul_apply, Fintype.sum_prod_type]
                simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
          _ = ∑ q : Path,
                (∑ w1 : Path, localLiftB g ((p.1, b₁), r) (w1, i) * ctx.ω.matrix w1 q) *
                  star (localLiftB g ((p.2, b₂), r) (q, j)) := by
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.sum_eq_single j]
                · congr 1
                  refine Finset.sum_congr rfl fun w1 _ => ?_
                  rw [Finset.sum_eq_single i]
                  · simp [matUnit]
                  · intro m1 _ hm1; simp [matUnit, hm1]
                  · simp
                · intro m _ hm
                  have h0 : (∑ w1 : Path, ∑ m1 : Label B,
                      localLiftB g ((p.1, b₁), r) (w1, m1) *
                        (ctx.ω.matrix w1 q * matUnit i j m1 m)) = 0 :=
                    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [matUnit, hm]
                  rw [h0, zero_mul]
                · simp
          _ = ∑ y' : Qubit, ∑ x' : Qubit,
                star (g (b₂, r) (y', j)) * g (b₁, r) (x', i) * ctx.ω.matrix (p.1, x') (p.2, y') := by
                rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                rw [Finset.sum_eq_single p.2]
                · refine Finset.sum_congr rfl fun y' _ => ?_
                  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_eq_single p.1]
                  · rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun x' _ => ?_
                    simp [localLiftB, bgLayout, Matrix.kroneckerMap_apply]
                    ring
                  · intro a' _ ha'
                    exact Finset.sum_eq_zero fun x' _ => by
                      simp [localLiftB, bgLayout, Matrix.kroneckerMap_apply,
                        Matrix.one_apply_ne (Ne.symm ha')]
                  · simp
                · intro a' _ ha'
                  exact Finset.sum_eq_zero fun y' _ => by
                    simp [localLiftB, bgLayout, Matrix.kroneckerMap_apply,
                      Matrix.one_apply_ne (Ne.symm ha')]
                · simp
    rw [hEq, hEntry]
  have hxy := congrFun (congrFun hCzero y) x
  simpa [C, siteColVec, dotProduct, Pi.star_apply] using hxy

/-- **Rank-Free Raw-Slice-4 Column-Vector Orthogonality (Site A Mirror):** -/
theorem rawSlice4_siteA_colVec_orth (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    (hRawA : HasRawSliceRank4A ctx.ω.matrix)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    {i j : Label B} (hij : i ≠ j) (hMissing : H j i = 0)
    (a₁ a₂ x y : Qubit) :
    star (siteColVec g j a₂ y) ⬝ᵥ siteColVec g i a₁ x = 0 := by
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) := by
    refine (hk _).mpr ⟨fun k => ?_, by rwa [trace_mul_matUnit]⟩
    simp [matUnit, show ¬ (k = i ∧ k = j) from fun e => hij (e.1.symm.trans e.2)]
  have hAnn := (ctx.hAnn (localLiftA g) hg (matUnit i j) hKer).1
  let C : QMat := fun y' x' =>
    ∑ r : Label B, star (g (a₂, r) (y', j)) * g (a₁, r) (x', i)
  have hCzero : C = 0 := by
    refine trace_mul_zero_of_span_top hRawA fun p => ?_
    have hEntry := congrFun (congrFun hAnn (a₁, p.1)) (a₂, p.2)
    simp only [partialTraceRight, Matrix.zero_apply] at hEntry
    have hEq : (C * rawSliceA ctx.ω.matrix p.1 p.2).trace =
        ∑ r : Label B,
          (localLiftA g * (ctx.ω.matrix ⊗ₖ matUnit i j) * (localLiftA g)ᴴ)
            ((a₁, p.1), r) ((a₂, p.2), r) := by
      trans (∑ r : Label B, ∑ y' : Qubit, ∑ x' : Qubit,
          star (g (a₂, r) (y', j)) * g (a₁, r) (x', i) * ctx.ω.matrix (x', p.1) (y', p.2))
      · calc
          (C * rawSliceA ctx.ω.matrix p.1 p.2).trace
              = ∑ y' : Qubit, ∑ x' : Qubit, ∑ r : Label B,
                  star (g (a₂, r) (y', j)) * g (a₁, r) (x', i) *
                    ctx.ω.matrix (x', p.1) (y', p.2) := by
                simp only [C, rawSliceA, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
                  Finset.sum_mul]
          _ = ∑ y' : Qubit, ∑ r : Label B, ∑ x' : Qubit,
                  star (g (a₂, r) (y', j)) * g (a₁, r) (x', i) *
                    ctx.ω.matrix (x', p.1) (y', p.2) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : Label B, ∑ y' : Qubit, ∑ x' : Qubit,
                  star (g (a₂, r) (y', j)) * g (a₁, r) (x', i) *
                    ctx.ω.matrix (x', p.1) (y', p.2) := Finset.sum_comm
      · refine Finset.sum_congr rfl fun r _ => ?_
        symm
        calc
          (localLiftA g * (ctx.ω.matrix ⊗ₖ matUnit i j) * (localLiftA g)ᴴ)
              ((a₁, p.1), r) ((a₂, p.2), r)
              = ∑ q : Path, ∑ m : Label B,
                  (∑ w1 : Path, ∑ m1 : Label B,
                    localLiftA g ((a₁, p.1), r) (w1, m1) *
                      (ctx.ω.matrix w1 q * matUnit i j m1 m)) *
                  star (localLiftA g ((a₂, p.2), r) (q, m)) := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun m _ => ?_
                rw [Matrix.mul_apply, Fintype.sum_prod_type]
                simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
          _ = ∑ q : Path,
                (∑ w1 : Path, localLiftA g ((a₁, p.1), r) (w1, i) * ctx.ω.matrix w1 q) *
                  star (localLiftA g ((a₂, p.2), r) (q, j)) := by
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.sum_eq_single j]
                · congr 1
                  refine Finset.sum_congr rfl fun w1 _ => ?_
                  rw [Finset.sum_eq_single i]
                  · simp [matUnit]
                  · intro m1 _ hm1; simp [matUnit, hm1]
                  · simp
                · intro m _ hm
                  have h0 : (∑ w1 : Path, ∑ m1 : Label B,
                      localLiftA g ((a₁, p.1), r) (w1, m1) *
                        (ctx.ω.matrix w1 q * matUnit i j m1 m)) = 0 :=
                    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [matUnit, hm]
                  rw [h0, zero_mul]
                · simp
          _ = ∑ y' : Qubit, ∑ x' : Qubit,
                star (g (a₂, r) (y', j)) * g (a₁, r) (x', i) * ctx.ω.matrix (x', p.1) (y', p.2) := by
                rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                refine Finset.sum_congr rfl fun y' _ => ?_
                rw [Finset.sum_eq_single p.2]
                · rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_mul]
                  refine Finset.sum_congr rfl fun x' _ => ?_
                  rw [Finset.sum_eq_single p.1]
                  · simp [localLiftA, agLayout, Matrix.kroneckerMap_apply]
                    ring
                  · intro b' _ hb'
                    simp [localLiftA, agLayout, Matrix.kroneckerMap_apply,
                      Matrix.one_apply_ne (Ne.symm hb')]
                  · simp
                · intro b' _ hb'
                  simp [localLiftA, agLayout, Matrix.kroneckerMap_apply,
                    Matrix.one_apply_ne (Ne.symm hb')]
                · simp
    rw [hEq, hEntry]
  have hxy := congrFun (congrFun hCzero y) x
  simpa [C, siteColVec, dotProduct, Pi.star_apply] using hxy

omit [DecidableEq B] [Nonempty B] in
/-- **Pairwise Orthogonality of Mediator Component Subspaces:**
Whenever all cross-pairs `(i ∈ S₁, j ∈ S₂)` satisfy column-vector orthogonality, the spanned
mediator subspaces `mediatorColSubspace g S₁` and `mediatorColSubspace g S₂` are orthogonal! -/
theorem mediatorColSubspace_orth (g : SiteGate B) {S₁ S₂ : Finset (Label B)}
    (hOrth : ∀ i ∈ S₁, ∀ j ∈ S₂, ∀ q₁ q₂ x y : Qubit,
      star (siteColVec g j q₂ y) ⬝ᵥ siteColVec g i q₁ x = 0)
    {u v : Label B → ℂ}
    (hu : u ∈ mediatorColSubspace g S₁) (hv : v ∈ mediatorColSubspace g S₂) :
    star v ⬝ᵥ u = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i, hi, q₁, x, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, hj, q₂, y, rfl⟩
      exact hOrth i hi j hj q₁ q₂ x y
    · simp [dotProduct]
    · intro v₁ v₂ _ _ h₁ h₂
      simp only [Pi.add_apply, star_add, dotProduct, add_mul, Finset.sum_add_distrib] at h₁ h₂ ⊢
      rw [h₁, h₂, add_zero]
    · intro c v' _ h'
      rw [star_smul, smul_dotProduct, h', smul_zero]
  · simp [dotProduct]
  · intro u₁ u₂ _ _ h₁ h₂
    rw [dotProduct_add, h₁, h₂, add_zero]
  · intro c u' _ h'
    rw [dotProduct_smul, h', smul_zero]

omit [Nonempty B] in
/-- **Unitary Dimension Lower Bound (`|S| ≤ finrank (mediatorColSubspace g S)`):**
For ANY unitary `g : SiteGate B` and ANY label subset `S : Finset (Label B)`, injectivity of `g`
on the `2 |S|`-dimensional source subspace `ℂ² ⊗ span(S)` into `ℂ² ⊗ 𝒱(g, S)` forces
`S.card ≤ Module.finrank ℂ (mediatorColSubspace g S)`! -/
theorem card_le_finrank_mediatorColSubspace (g : SiteGate B) (hg : gᴴ * g = 1)
    (S : Finset (Label B)) :
    S.card ≤ Module.finrank ℂ (mediatorColSubspace g S) := by
  -- Define source subspace `Src = {w : Qubit × Label B → ℂ | ∀ q i, i ∉ S → w (q, i) = 0}`
  -- and target subspace `Tgt = {w : Qubit × Label B → ℂ | ∀ q, (fun r => w (q, r)) ∈ 𝒱(g, S)}`.
  let V := mediatorColSubspace g S
  let Src : Submodule ℂ (Qubit × Label B → ℂ) :=
    { carrier := {w | ∀ q : Qubit, ∀ i : Label B, i ∉ S → w (q, i) = 0}
      add_mem' := fun h1 h2 q i hi => by simp [h1 q i hi, h2 q i hi]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun c _ h q i hi => by simp [h q i hi] }
  let Tgt : Submodule ℂ (Qubit × Label B → ℂ) :=
    { carrier := {w | ∀ q : Qubit, (fun r => w (q, r)) ∈ V}
      add_mem' := fun h1 h2 q => V.add_mem (h1 q) (h2 q)
      zero_mem' := fun _ => V.zero_mem
      smul_mem' := fun c _ h q => V.smul_mem c (h q) }
  -- Show `g.mulVec` maps `Src` injectively into `Tgt`:
  let φ : Src →ₗ[ℂ] Tgt :=
    { toFun := fun w => ⟨g.mulVec w.1, fun q => by
        have hEq : (fun r => g.mulVec w.1 (q, r)) =
            ∑ i ∈ S, ∑ x : Qubit, w.1 (x, i) • siteColVec g i q x := by
          ext r
          simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            siteColVec]
          rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_comm]
          symm
          calc
            (∑ i ∈ S, ∑ x : Qubit, w.1 (x, i) * g (q, r) (x, i))
                = ∑ i : Label B, ∑ x : Qubit, w.1 (x, i) * g (q, r) (x, i) := by
                  refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi =>
                    Finset.sum_eq_zero fun x _ => by rw [w.2 x i hi, zero_mul]
            _ = ∑ i : Label B, ∑ x : Qubit, g (q, r) (x, i) * w.1 (x, i) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => mul_comm _ _
        rw [hEq]
        refine V.sum_mem fun i hi => V.sum_mem fun x _ => V.smul_mem _ ?_
        exact Submodule.subset_span ⟨i, hi, q, x, rfl⟩⟩
      map_add' := fun w1 w2 => Subtype.ext (Matrix.mulVec_add g w1.1 w2.1)
      map_smul' := fun c w => Subtype.ext (Matrix.mulVec_smul g c w.1) }
  have hInj : Function.Injective φ := by
    intro w1 w2 hEq
    have hVec : g.mulVec w1.1 = g.mulVec w2.1 := congrArg Subtype.val hEq
    have hMul := congrArg (gᴴ).mulVec hVec
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg, Matrix.one_mulVec, Matrix.one_mulVec] at hMul
    exact Subtype.ext hMul
  have hRankLe : Module.finrank ℂ Src ≤ Module.finrank ℂ Tgt :=
    LinearMap.finrank_le_finrank_of_injective hInj
  -- Compute `finrank Src = 2 * S.card` via explicit `LinearEquiv (Qubit × {i // i ∈ S} → ℂ) ≃ₗ[ℂ] Src`:
  let eSrc : (Qubit × {i : Label B // i ∈ S} → ℂ) ≃ₗ[ℂ] Src :=
    { toFun := fun f => ⟨fun p => if h : p.2 ∈ S then f (p.1, ⟨p.2, h⟩) else 0,
        fun _ _ hi => dif_neg hi⟩
      map_add' := fun f1 f2 => Subtype.ext (by ext ⟨q, i⟩; by_cases h : i ∈ S <;> simp [h])
      map_smul' := fun c f => Subtype.ext (by ext ⟨q, i⟩; by_cases h : i ∈ S <;> simp [h])
      invFun := fun w p => w.1 (p.1, p.2.1)
      left_inv := fun f => by ext ⟨q, ⟨i, hi⟩⟩; simp [hi]
      right_inv := fun w => Subtype.ext (by
        ext ⟨q, i⟩
        by_cases h : i ∈ S
        · simp [h]
        · simp [h, w.2 q i h]) }
  -- Compute `finrank Tgt = 2 * finrank V` via `LinearEquiv (Qubit → V) ≃ₗ[ℂ] Tgt`:
  let eTgt : (Qubit → V) ≃ₗ[ℂ] Tgt :=
    { toFun := fun f => ⟨fun p => (f p.1).1 p.2, fun q => (f q).2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      invFun := fun w q => ⟨fun r => w.1 (q, r), w.2 q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hDimSrc : Module.finrank ℂ Src = 2 * S.card := by
    rw [← LinearEquiv.finrank_eq eSrc, Module.finrank_pi_fintype]
    simp [Fintype.card_prod, Fintype.card_coe]
  have hDimTgt : Module.finrank ℂ Tgt = 2 * Module.finrank ℂ V := by
    rw [← LinearEquiv.finrank_eq eTgt, Module.finrank_pi_fintype]
    simp [Finset.sum_const, Fintype.card_fin]
  rw [hDimSrc, hDimTgt] at hRankLe
  change S.card ≤ Module.finrank ℂ V
  omega

omit [Nonempty B] in
/-- **RANK-FREE ORTHOGONAL COMPONENT-SUBSPACE DIMENSION CONSERVATION THEOREM:**
Given ANY finite partition `C : ι → Finset (Label B)` of `Finset.univ` (in particular the
connected components of `H`!) and ANY unitary `g : SiteGate B` whose component subspaces
`mediatorColSubspace g (C α)` are pairwise orthogonal across `α ≠ β`:
1. `Module.finrank ℂ (mediatorColSubspace g (C α)) = (C α).card` for EVERY component `α`!
2. For every singleton component `(C α).card = 1`, `mediatorColSubspace g (C α)` is 1-dimensional! -/
theorem finrank_mediatorColSubspace_eq_card_of_orth_partition {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (g : SiteGate B) (hg : gᴴ * g = 1)
    (C : ι → Finset (Label B))
    (hCover : ∀ i : Label B, ∃! α : ι, i ∈ C α)
    (hOrth : ∀ α β : ι, α ≠ β →
      ∀ i ∈ C α, ∀ j ∈ C β, ∀ q₁ q₂ x y : Qubit,
        star (siteColVec g j q₂ y) ⬝ᵥ siteColVec g i q₁ x = 0) :
    ∀ α : ι, Module.finrank ℂ (mediatorColSubspace g (C α)) = (C α).card := by
  have hLower : ∀ α : ι, (C α).card ≤ Module.finrank ℂ (mediatorColSubspace g (C α)) :=
    fun α => card_le_finrank_mediatorColSubspace g hg (C α)
  -- Sum of cards equals `Fintype.card (Label B)`:
  have hSumCard : ∑ α : ι, (C α).card = Fintype.card (Label B) := by
    have hDisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι) : Set ι) C := by
      intro α _ β _ hab
      change Disjoint (C α) (C β)
      rw [Finset.disjoint_left]
      intro i hiα hiβ
      exact hab ((hCover i).unique hiα hiβ)
    have hBiUnion : Finset.univ.biUnion C = Finset.univ := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact (hCover i).exists
    rw [← Finset.card_biUnion hDisj, hBiUnion, Finset.card_univ]
  -- Pairwise orthogonality forces `iSupIndep (fun α => mediatorColSubspace g (C α))`!
  have hIndep : iSupIndep (fun α : ι => mediatorColSubspace g (C α)) := by
    intro α
    rw [Submodule.disjoint_def]
    intro v hvα hvSup
    -- Define the `ℂ`-linear functional `w ↦ star v ⬝ᵥ w`; every `V β` (`β ≠ α`) lies in its kernel!
    let φv : (Label B → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun w => star v ⬝ᵥ w
        map_add' := fun w₁ w₂ => dotProduct_add _ _ _
        map_smul' := fun c w => by simp [dotProduct_smul] }
    have hLeKer : (⨆ (β : ι) (_ : β ≠ α), mediatorColSubspace g (C β)) ≤ LinearMap.ker φv := by
      refine iSup₂_le fun β hβα => ?_
      intro w hwβ
      rw [LinearMap.mem_ker]
      change star v ⬝ᵥ w = 0
      have hvw : star w ⬝ᵥ v = 0 :=
        mediatorColSubspace_orth g (hOrth α β hβα.symm) hvα hwβ
      have hStar := congrArg star hvw
      have hDot : star (star w ⬝ᵥ v) = star v ⬝ᵥ w := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      rwa [hDot, star_zero] at hStar
    have hSelf0 : star v ⬝ᵥ v = 0 := hLeKer hvSup
    have hRe0 : ∑ r : Label B, ‖v r‖ ^ 2 = 0 := by
      have hEq : (star v ⬝ᵥ v).re = ∑ r : Label B, ‖v r‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [← hEq, hSelf0, Complex.zero_re]
    ext r
    have hTerm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖v k‖).mp hRe0 r (Finset.mem_univ r)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hTerm)
  have hFinrankSup : ∀ s : Finset ι,
      Module.finrank ℂ (↥(⨆ α ∈ s, mediatorColSubspace g (C α))) =
        ∑ α ∈ s, Module.finrank ℂ (mediatorColSubspace g (C α)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hSupEq : (⨆ α ∈ insert a s, mediatorColSubspace g (C α)) =
          mediatorColSubspace g (C a) ⊔ ⨆ α ∈ s, mediatorColSubspace g (C α) := by
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun α hα => ?_
          rcases Finset.mem_insert.mp hα with rfl | hs
          · exact le_sup_left
          · exact le_sup_of_le_right (le_iSup₂_of_le α hs le_rfl)
        · exact sup_le (le_iSup₂_of_le a (Finset.mem_insert_self a s) le_rfl)
            (iSup₂_le fun α hs => le_iSup₂_of_le α (Finset.mem_insert_of_mem hs) le_rfl)
      rw [hSupEq]
      have hDisjA : Disjoint (mediatorColSubspace g (C a))
          (⨆ α ∈ s, mediatorColSubspace g (C α)) := by
        refine Disjoint.mono_right ?_ (hIndep a)
        refine iSup₂_le fun β hβs => ?_
        have hne : β ≠ a := fun h => ha (h ▸ hβs)
        exact le_iSup₂_of_le β hne le_rfl
      have hAdd := Submodule.finrank_sup_add_finrank_inf_eq
        (mediatorColSubspace g (C a)) (⨆ α ∈ s, mediatorColSubspace g (C α))
      rw [hDisjA.eq_bot, finrank_bot, add_zero] at hAdd
      rw [hAdd, ih]
  have hSumLe : ∑ α : ι, Module.finrank ℂ (mediatorColSubspace g (C α)) ≤ Fintype.card (Label B) := by
    calc
      ∑ α : ι, Module.finrank ℂ (mediatorColSubspace g (C α))
          = Module.finrank ℂ (↥(⨆ α ∈ (Finset.univ : Finset ι), mediatorColSubspace g (C α))) :=
            (hFinrankSup Finset.univ).symm
      _ ≤ Module.finrank ℂ (Label B → ℂ) := Submodule.finrank_le _
      _ = Fintype.card (Label B) := Module.finrank_pi ℂ
  have hSumEq : ∑ α : ι, Module.finrank ℂ (mediatorColSubspace g (C α)) = ∑ α : ι, (C α).card :=
    le_antisymm (by rwa [hSumCard]) (Finset.sum_le_sum fun α _ => hLower α)
  intro α
  exact ((Finset.sum_eq_sum_iff_of_le (fun β _ => hLower β)).mp hSumEq.symm α (Finset.mem_univ α)).symm

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem localLiftB_conjTranspose (g : SiteGate B) :
    (localLiftB g)ᴴ = localLiftB gᴴ := by
  ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
  simp only [Matrix.conjTranspose_apply, localLiftB, bgLayout, Matrix.submatrix_apply,
    Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, star_mul']
  by_cases ha : a₂ = a₁
  · subst ha; simp
  · simp [Matrix.one_apply_ne ha, Matrix.one_apply_ne (Ne.symm ha)]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem localLiftA_conjTranspose (g : SiteGate B) :
    (localLiftA g)ᴴ = localLiftA gᴴ := by
  ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
  simp only [Matrix.conjTranspose_apply, localLiftA, agLayout, Matrix.submatrix_apply,
    Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, star_mul']
  by_cases hb : b₂ = b₁
  · subst hb; simp
  · simp [Matrix.one_apply_ne hb, Matrix.one_apply_ne (Ne.symm hb)]

omit [DecidableEq B] [Nonempty B] in
private theorem localLiftB_mul (g₁ g₂ : SiteGate B) :
    localLiftB g₁ * localLiftB g₂ = localLiftB (g₁ * g₂) := by
  ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
  simp only [Matrix.mul_apply, localLiftB, bgLayout, Matrix.submatrix_apply, Equiv.coe_fn_mk,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₁]
  · simp only [Matrix.one_apply_eq, one_mul]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [Matrix.one_apply_eq, one_mul]
    · simp [Matrix.one_apply_ne ha]
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ =>
      Finset.sum_eq_zero fun s _ => by simp [Matrix.one_apply_ne (Ne.symm ha)]
  · simp

omit [DecidableEq B] [Nonempty B] in
private theorem localLiftA_mul (g₁ g₂ : SiteGate B) :
    localLiftA g₁ * localLiftA g₂ = localLiftA (g₁ * g₂) := by
  ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
  simp only [Matrix.mul_apply, localLiftA, agLayout, Matrix.submatrix_apply, Equiv.coe_fn_mk,
    Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single b₁]
  · simp only [Matrix.one_apply_eq, one_mul]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [Matrix.one_apply_eq, one_mul]
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
    · simp [Matrix.one_apply_ne hb]
  · intro b _ hb
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun m _ => by
      simp [Matrix.one_apply_ne (Ne.symm hb)]
  · simp

omit [Nonempty B] in
private theorem localLiftB_unitary_left {g : SiteGate B}
    (hU : (localLiftB g)ᴴ * localLiftB g = 1) : gᴴ * g = 1 := by
  rw [localLiftB_conjTranspose, localLiftB_mul] at hU
  ext ⟨b₁, m₁⟩ ⟨b₂, m₂⟩
  have h := congrFun (congrFun hU ((0, b₁), m₁)) ((0, b₂), m₂)
  simpa [localLiftB, bgLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply] using h

omit [Nonempty B] in
private theorem localLiftA_unitary_left {g : SiteGate B}
    (hU : (localLiftA g)ᴴ * localLiftA g = 1) : gᴴ * g = 1 := by
  rw [localLiftA_conjTranspose, localLiftA_mul] at hU
  ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩
  have h := congrFun (congrFun hU ((a₁, 0), m₁)) ((a₂, 0), m₂)
  simpa [localLiftA, agLayout, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply] using h

/-- **RANK-FREE RAW-SLICE-4 `H`-COMPONENT SUBSPACE PRESERVATION LAW (SITE B):**
Whenever Site B has raw slice rank 4 (`HasRawSliceRank4B ctx.ω.matrix`, covering BOTH asymmetric
and both-low paired-rank `< 7` regimes, with ZERO pointwise spectator fixation required!):
for EVERY admitted Site-B gate `localLiftB g ∈ ctx.G`:
1. Mediator column subspaces `mediatorColSubspace g (compSet H hH c₁)` and
   `mediatorColSubspace g (compSet H hH c₂)` are pairwise orthogonal across distinct `H`-components
   `c₁ ≠ c₂ : GraphComp H hH`; AND
2. `Module.finrank ℂ (mediatorColSubspace g (compSet H hH c)) = (compSet H hH c).card` for EVERY
   `H`-component `c : GraphComp H hH`! -/
theorem rawSlice4_siteB_compSubspace_law (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    (hRawB : HasRawSliceRank4B ctx.ω.matrix)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    (∀ c₁ c₂ : GraphComp H hH, c₁ ≠ c₂ →
      ∀ u ∈ mediatorColSubspace g (compSet H hH c₁),
      ∀ v ∈ mediatorColSubspace g (compSet H hH c₂),
        star v ⬝ᵥ u = 0) ∧
    (∀ c : GraphComp H hH,
      Module.finrank ℂ (mediatorColSubspace g (compSet H hH c)) = (compSet H hH c).card) := by
  have hgU : gᴴ * g = 1 := localLiftB_unitary_left (ctx.hG_unit (localLiftB g) hg).1
  have hOrthElem : ∀ c₁ c₂ : GraphComp H hH, c₁ ≠ c₂ →
      ∀ i ∈ compSet H hH c₁, ∀ j ∈ compSet H hH c₂, ∀ q₁ q₂ x y : Qubit,
        star (siteColVec g j q₂ y) ⬝ᵥ siteColVec g i q₁ x = 0 := by
    intro c₁ c₂ hne i hi j hj q₁ q₂ x y
    have hci : compOf H hH i = c₁ := (Finset.mem_filter.mp hi).2
    have hcj : compOf H hH j = c₂ := (Finset.mem_filter.mp hj).2
    have hCompNe : compOf H hH i ≠ compOf H hH j := by rw [hci, hcj]; exact hne
    have hij : i ≠ j := fun h => hCompNe (congrArg (compOf H hH) h)
    have hMiss : H j i = 0 := H_eq_zero_across_comp H hH hCompNe.symm
    exact rawSlice4_siteB_colVec_orth ctx H hk hRawB g hg hij hMiss q₁ q₂ x y
  refine ⟨fun c₁ c₂ hne u hu v hv => mediatorColSubspace_orth g (hOrthElem c₁ c₂ hne) hu hv, ?_⟩
  refine finrank_mediatorColSubspace_eq_card_of_orth_partition g hgU (compSet H hH) ?_ hOrthElem
  intro i
  exact ⟨compOf H hH i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩,
    fun c hc => (Finset.mem_filter.mp hc).2.symm⟩

/-- **Adjoint Preservation of Raw-Slice-4 `H`-Component Subspace Law (Site B):** -/
theorem rawSlice4_siteB_compSubspace_law_adj (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    (hRawB : HasRawSliceRank4B ctx.ω.matrix)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    (∀ c₁ c₂ : GraphComp H hH, c₁ ≠ c₂ →
      ∀ u ∈ mediatorColSubspace gᴴ (compSet H hH c₁),
      ∀ v ∈ mediatorColSubspace gᴴ (compSet H hH c₂),
        star v ⬝ᵥ u = 0) ∧
    (∀ c : GraphComp H hH,
      Module.finrank ℂ (mediatorColSubspace gᴴ (compSet H hH c)) = (compSet H hH c).card) := by
  have hgAdj : localLiftB gᴴ ∈ ctx.G := by
    rw [← localLiftB_conjTranspose]
    exact ctx.hG_adj (localLiftB g) hg
  exact rawSlice4_siteB_compSubspace_law ctx H hH hk hRawB gᴴ hgAdj

/-- **Product Preservation of Raw-Slice-4 `H`-Component Subspace Law (Site B):** -/
theorem rawSlice4_siteB_compSubspace_law_mul (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    (hRawB : HasRawSliceRank4B ctx.ω.matrix)
    (g₁ g₂ : SiteGate B) (hg₁ : localLiftB g₁ ∈ ctx.G) (hg₂ : localLiftB g₂ ∈ ctx.G) :
    (∀ c₁ c₂ : GraphComp H hH, c₁ ≠ c₂ →
      ∀ u ∈ mediatorColSubspace (g₁ * g₂) (compSet H hH c₁),
      ∀ v ∈ mediatorColSubspace (g₁ * g₂) (compSet H hH c₂),
        star v ⬝ᵥ u = 0) ∧
    (∀ c : GraphComp H hH,
      Module.finrank ℂ (mediatorColSubspace (g₁ * g₂) (compSet H hH c)) = (compSet H hH c).card) := by
  have hgMul : localLiftB (g₁ * g₂) ∈ ctx.G := by
    rw [← localLiftB_mul]
    exact ctx.hG_mul (localLiftB g₁) hg₁ (localLiftB g₂) hg₂
  exact rawSlice4_siteB_compSubspace_law ctx H hH hk hRawB (g₁ * g₂) hgMul

/-- **RANK-FREE RAW-SLICE-4 `H`-COMPONENT SUBSPACE PRESERVATION LAW (SITE A MIRROR):** -/
theorem rawSlice4_siteA_compSubspace_law (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    (hRawA : HasRawSliceRank4A ctx.ω.matrix)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    (∀ c₁ c₂ : GraphComp H hH, c₁ ≠ c₂ →
      ∀ u ∈ mediatorColSubspace g (compSet H hH c₁),
      ∀ v ∈ mediatorColSubspace g (compSet H hH c₂),
        star v ⬝ᵥ u = 0) ∧
    (∀ c : GraphComp H hH,
      Module.finrank ℂ (mediatorColSubspace g (compSet H hH c)) = (compSet H hH c).card) := by
  have hgU : gᴴ * g = 1 := localLiftA_unitary_left (ctx.hG_unit (localLiftA g) hg).1
  have hOrthElem : ∀ c₁ c₂ : GraphComp H hH, c₁ ≠ c₂ →
      ∀ i ∈ compSet H hH c₁, ∀ j ∈ compSet H hH c₂, ∀ q₁ q₂ x y : Qubit,
        star (siteColVec g j q₂ y) ⬝ᵥ siteColVec g i q₁ x = 0 := by
    intro c₁ c₂ hne i hi j hj q₁ q₂ x y
    have hci : compOf H hH i = c₁ := (Finset.mem_filter.mp hi).2
    have hcj : compOf H hH j = c₂ := (Finset.mem_filter.mp hj).2
    have hCompNe : compOf H hH i ≠ compOf H hH j := by rw [hci, hcj]; exact hne
    have hij : i ≠ j := fun h => hCompNe (congrArg (compOf H hH) h)
    have hMiss : H j i = 0 := H_eq_zero_across_comp H hH hCompNe.symm
    exact rawSlice4_siteA_colVec_orth ctx H hk hRawA g hg hij hMiss q₁ q₂ x y
  refine ⟨fun c₁ c₂ hne u hu v hv => mediatorColSubspace_orth g (hOrthElem c₁ c₂ hne) hu hv, ?_⟩
  refine finrank_mediatorColSubspace_eq_card_of_orth_partition g hgU (compSet H hH) ?_ hOrthElem
  intro i
  exact ⟨compOf H hH i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩,
    fun c hc => (Finset.mem_filter.mp hc).2.symm⟩

/-- **Adjoint Preservation of Raw-Slice-4 `H`-Component Subspace Law (Site A Mirror):** -/
theorem rawSlice4_siteA_compSubspace_law_adj (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    (hRawA : HasRawSliceRank4A ctx.ω.matrix)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    (∀ c₁ c₂ : GraphComp H hH, c₁ ≠ c₂ →
      ∀ u ∈ mediatorColSubspace gᴴ (compSet H hH c₁),
      ∀ v ∈ mediatorColSubspace gᴴ (compSet H hH c₂),
        star v ⬝ᵥ u = 0) ∧
    (∀ c : GraphComp H hH,
      Module.finrank ℂ (mediatorColSubspace gᴴ (compSet H hH c)) = (compSet H hH c).card) := by
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← localLiftA_conjTranspose]
    exact ctx.hG_adj (localLiftA g) hg
  exact rawSlice4_siteA_compSubspace_law ctx H hH hk hRawA gᴴ hgAdj

/-- **Product Preservation of Raw-Slice-4 `H`-Component Subspace Law (Site A Mirror):** -/
theorem rawSlice4_siteA_compSubspace_law_mul (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ k, X k k = 0) ∧ (H * X).trace = 0)
    (hRawA : HasRawSliceRank4A ctx.ω.matrix)
    (g₁ g₂ : SiteGate B) (hg₁ : localLiftA g₁ ∈ ctx.G) (hg₂ : localLiftA g₂ ∈ ctx.G) :
    (∀ c₁ c₂ : GraphComp H hH, c₁ ≠ c₂ →
      ∀ u ∈ mediatorColSubspace (g₁ * g₂) (compSet H hH c₁),
      ∀ v ∈ mediatorColSubspace (g₁ * g₂) (compSet H hH c₂),
        star v ⬝ᵥ u = 0) ∧
    (∀ c : GraphComp H hH,
      Module.finrank ℂ (mediatorColSubspace (g₁ * g₂) (compSet H hH c)) = (compSet H hH c).card) := by
  have hgMul : localLiftA (g₁ * g₂) ∈ ctx.G := by
    rw [← localLiftA_mul]
    exact ctx.hG_mul (localLiftA g₁) hg₁ (localLiftA g₂) hg₂
  exact rawSlice4_siteA_compSubspace_law ctx H hH hk hRawA (g₁ * g₂) hgMul

end RawSlice4ComponentSubspaces

/-! ## Section 3: Double Support-Face (`P = supp ω`, `R = supp ω^Γ`) Closed-Cone Duality -/

section DoubleSupportFaceClosedCone

private theorem ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨hr, rfl⟩

private theorem ofReal_nonneg_complex_mp {r : ℝ} (hr : (0 : ℂ) ≤ (r : ℂ)) : 0 ≤ r :=
  (Complex.nonneg_iff.mp hr).1

private theorem ofReal_smul_posSemidef_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM.isHermitian.eq]; simp
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (ofReal_nonneg_complex hc) ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 x)

private theorem psd_trace_mul_re_nonneg_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : CMatrix ι ι} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U : CMatrix ι ι := hA.isHermitian.eigenvectorUnitary
  let lam : ι → ℝ := hA.isHermitian.eigenvalues
  have hSpec : A = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  have hTrEq : (A * B).trace =
      ∑ k : ι, (lam k : ℂ) * (Uᴴ * B * U) k k := by
    rw [hSpec]
    calc
      (U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ * B).trace
          = (U * (Matrix.diagonal (fun k => (lam k : ℂ)) * (Uᴴ * B))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal (fun k => (lam k : ℂ)) * (Uᴴ * B)) * U).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun k => (lam k : ℂ)) * (Uᴴ * B * U)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ∑ k : ι, (lam k : ℂ) * (Uᴴ * B * U) k k := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [hTrEq, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  have hUBU : (Uᴴ * B * U).PosSemidef := by
    simpa [Matrix.mul_assoc] using hB.conjTranspose_mul_mul_same U
  have hDiag := Complex.nonneg_iff.mp (hUBU.diag_nonneg (i := k))
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hA.eigenvalues_nonneg k) hDiag.1

/-- **Canonical Support Projector & Strict Positive Lower Bound on Support (`M ≥ c • P`):**
For ANY nonzero PSD matrix `M : Matter`, constructs an orthogonal projector `P`
(`P.IsHermitian`, `P * P = P`, `P * M * P = M`) and a strictly positive real `c > 0`
such that `(M - (c : ℂ) • P).PosSemidef`! -/
theorem exists_support_proj_strict_lower_bound (M : Matter) (hM : M.PosSemidef) (hNe : M ≠ 0) :
    ∃ (P : Matter) (c : ℝ),
      P.IsHermitian ∧ P * P = P ∧ P * M * P = M ∧
      0 < c ∧ (M - (c : ℂ) • P).PosSemidef := by
  let hMh := hM.isHermitian
  let U : Matter := hMh.eigenvectorUnitary
  let lam : Path → ℝ := hMh.eigenvalues
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hMh.eigenvectorUnitary
  have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hMh.eigenvectorUnitary
  have hLamNN : ∀ k : Path, 0 ≤ lam k := fun k => hM.eigenvalues_nonneg k
  have hSpec : M = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hMh.spectral_theorem
  let posSet : Finset Path := Finset.univ.filter fun k => 0 < lam k
  have hPosNonempty : posSet.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    apply hNe
    rw [hSpec]
    have hDiag0 : Matrix.diagonal (fun k => (lam k : ℂ)) = 0 := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        have hNotPos : ¬ (0 < lam p) := fun h => by
          have : p ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩
          rw [hEmpty] at this; exact Finset.notMem_empty p this
        have h0 : lam p = 0 := le_antisymm (not_lt.mp hNotPos) (hLamNN p)
        simp [h0]
      · simp [hpq]
    rw [hDiag0, Matrix.mul_zero, Matrix.zero_mul]
  let c : ℝ := posSet.inf' hPosNonempty lam
  have hcPos : 0 < c := (Finset.lt_inf'_iff hPosNonempty).mpr fun k hk => (Finset.mem_filter.mp hk).2
  have hcLe : ∀ k : Path, 0 < lam k → c ≤ lam k := fun k hk =>
    Finset.inf'_le lam (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  let dP : Path → ℂ := fun k => if 0 < lam k then 1 else 0
  let P : Matter := U * Matrix.diagonal dP * Uᴴ
  have hPh : P.IsHermitian := by
    rw [Matrix.IsHermitian]
    have hD : (Matrix.diagonal dP)ᴴ = Matrix.diagonal dP := by
      ext p q
      by_cases hpq : p = q
      · subst hpq; by_cases h : 0 < lam p <;> simp [dP, h]
      · simp [Matrix.conjTranspose_apply, hpq, Ne.symm hpq]
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD, Matrix.mul_assoc]
  have hP2 : P * P = P := by
    have hD2 : Matrix.diagonal dP * Matrix.diagonal dP = Matrix.diagonal dP := by
      rw [Matrix.diagonal_mul_diagonal]
      ext p q
      by_cases hpq : p = q
      · subst hpq; by_cases h : 0 < lam p <;> simp [dP, h]
      · simp [hpq]
    calc
      P * P = U * (Matrix.diagonal dP * (Uᴴ * U) * Matrix.diagonal dP) * Uᴴ := by
            simp only [P, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dP * Matrix.diagonal dP) * Uᴴ := by rw [hUl, Matrix.mul_one]
      _ = P := by rw [hD2]
  have hPMP : P * M * P = M := by
    have hDMD : Matrix.diagonal dP * Matrix.diagonal (fun k => (lam k : ℂ)) * Matrix.diagonal dP =
        Matrix.diagonal (fun k => (lam k : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext p q
      by_cases hpq : p = q
      · subst hpq
        by_cases h : 0 < lam p
        · simp [dP, h]
        · have h0 : lam p = 0 := le_antisymm (not_lt.mp h) (hLamNN p)
          simp [dP, h0]
      · simp [hpq]
    calc
      P * M * P = U * (Matrix.diagonal dP * (Uᴴ * U) * Matrix.diagonal (fun k => (lam k : ℂ)) *
          (Uᴴ * U) * Matrix.diagonal dP) * Uᴴ := by
            conv_lhs => rw [hSpec]
            simp only [P, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dP * Matrix.diagonal (fun k => (lam k : ℂ)) * Matrix.diagonal dP) * Uᴴ := by
            rw [hUl, Matrix.mul_one, Matrix.mul_one]
      _ = M := by rw [hDMD, ← hSpec]
  have hSubPSD : (M - (c : ℂ) • P).PosSemidef := by
    let dDiff : Path → ℂ := fun k => ((lam k - if 0 < lam k then c else 0 : ℝ) : ℂ)
    have hDiffEq : M - (c : ℂ) • P = U * Matrix.diagonal dDiff * Uᴴ := by
      have hSubDiag :
          Matrix.diagonal (fun k => (lam k : ℂ)) - (c : ℂ) • Matrix.diagonal dP =
            Matrix.diagonal dDiff := by
        ext p q
        by_cases hpq : p = q
        · subst hpq; by_cases h : 0 < lam p <;> simp [dP, dDiff, h]
        · simp [hpq]
      calc
        M - (c : ℂ) • P
            = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ -
                U * ((c : ℂ) • Matrix.diagonal dP) * Uᴴ := by
              rw [hSpec]; simp only [P, Matrix.mul_smul, Matrix.smul_mul]
        _ = U * (Matrix.diagonal (fun k => (lam k : ℂ)) - (c : ℂ) • Matrix.diagonal dP) * Uᴴ := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = U * Matrix.diagonal dDiff * Uᴴ := by rw [hSubDiag]
    rw [hDiffEq]
    have hDiagPSD : (Matrix.diagonal dDiff).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro k
      by_cases h : 0 < lam k
      · simp only [dDiff, h, ite_true]
        exact ofReal_nonneg_complex (sub_nonneg.mpr (hcLe k h))
      · simp only [dDiff, h, ite_false, sub_zero]
        exact ofReal_nonneg_complex (hLamNN k)
    simpa [Matrix.mul_assoc] using hDiagPSD.mul_mul_conjTranspose_same U
  exact ⟨P, c, hPh, hP2, hPMP, hcPos, hSubPSD⟩

/-- **Double Support-Face Annihilator Subspace `L_DF(P, R, L)`:**
Extends any real annihilator subspace `L : Submodule ℝ Matter` by BOTH facial annihilators
`{X - P X P | Xᴴ = X}` (orthogonal to `P σ P = σ`) and `{(Y - R Y R)^{Γ_B} | Yᴴ = Y}`
(orthogonal to `R σ^{Γ_B} R = σ^{Γ_B}`). -/
def doubleFaceAnnihilator (P R : Matter) (L : Submodule ℝ Matter) : Submodule ℝ Matter :=
  L ⊔
    Submodule.span ℝ {Z : Matter | ∃ X : Matter, X.IsHermitian ∧ Z = X - P * X * P} ⊔
    Submodule.span ℝ {Z : Matter | ∃ Y : Matter, Y.IsHermitian ∧
      Z = Classification.partialTranspose (Y - R * Y * R)}

/-- **Double Support-Face Convex Dual Cone `𝒦_DF(P, R, L)`:**
`{ P A P + (R B R)^{Γ_B} + E | A.PosSemidef, B.PosSemidef, E ∈ doubleFaceAnnihilator P R L }`. -/
def doubleFaceDualCone (P R : Matter) (L : Submodule ℝ Matter) : Set Matter :=
  {Q : Matter | ∃ A B E : Matter,
    A.PosSemidef ∧ B.PosSemidef ∧ E ∈ doubleFaceAnnihilator P R L ∧
    Q = P * A * P + Classification.partialTranspose (R * B * R) + E}

/-- Any `E ∈ doubleFaceAnnihilator P R L` pairs to `0` against any Hermitian `σ` satisfying
`P σ P = σ`, `R σ^{Γ_B} R = σ^{Γ_B}`, and `∀ F ∈ L, (F * σ).trace.re = 0`. -/
theorem doubleFaceAnnihilator_trace_re_zero (P R : Matter)
    (L : Submodule ℝ Matter)
    (σ : Matter) (hPσ : P * σ * P = σ)
    (hRσ : R * Classification.partialTranspose σ * R = Classification.partialTranspose σ)
    (hLσ : ∀ F ∈ L, (F * σ).trace.re = 0)
    {E : Matter} (hE : E ∈ doubleFaceAnnihilator P R L) :
    (E * σ).trace.re = 0 := by
  have hSub (S₁ S₂ : Submodule ℝ Matter)
      (h₁ : ∀ Z ∈ S₁, (Z * σ).trace.re = 0) (h₂ : ∀ Z ∈ S₂, (Z * σ).trace.re = 0) :
      ∀ Z ∈ S₁ ⊔ S₂, (Z * σ).trace.re = 0 := by
    intro Z hZ
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hZ
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, h₁ z₁ hz₁, h₂ z₂ hz₂, add_zero]
  refine hSub _ _ (hSub _ _ hLσ ?_) ?_ E hE
  · intro Z hZ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
    · rintro _ ⟨X, _, rfl⟩
      have hTr : ((X - P * X * P) * σ).trace = 0 := by
        rw [Matrix.sub_mul, Matrix.trace_sub]
        have hCyc : (P * X * P * σ).trace = (X * (P * σ * P)).trace := by
          calc
            (P * X * P * σ).trace = ((P * X) * (P * σ)).trace := by simp only [Matrix.mul_assoc]
            _ = (P * (X * (P * σ))).trace := by simp only [Matrix.mul_assoc]
            _ = ((X * (P * σ)) * P).trace := Matrix.trace_mul_comm _ _
            _ = (X * (P * σ * P)).trace := by simp only [Matrix.mul_assoc]
        rw [hCyc, hPσ, sub_self]
      rw [hTr, Complex.zero_re]
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, hx, hy, add_zero]
    · intro c x _ hx
      have hSmul : (c • x : Matter) = (c : ℂ) • x := by ext p q; simp [Complex.real_smul]
      rw [hSmul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hx, mul_zero]
  · intro Z hZ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
    · rintro _ ⟨Y, _, rfl⟩
      have hTr : (Classification.partialTranspose (Y - R * Y * R) * σ).trace = 0 := by
        rw [trace_partialTranspose_mul, Matrix.sub_mul, Matrix.trace_sub]
        have hCyc : (R * Y * R * Classification.partialTranspose σ).trace =
            (Y * (R * Classification.partialTranspose σ * R)).trace := by
          calc
            (R * Y * R * Classification.partialTranspose σ).trace
                = (R * (Y * (R * Classification.partialTranspose σ))).trace := by
                  simp only [Matrix.mul_assoc]
            _ = ((Y * (R * Classification.partialTranspose σ)) * R).trace := Matrix.trace_mul_comm _ _
            _ = (Y * (R * Classification.partialTranspose σ * R)).trace := by
                  simp only [Matrix.mul_assoc]
        rw [hCyc, hRσ, sub_self]
      rw [hTr, Complex.zero_re]
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, hx, hy, add_zero]
    · intro c x _ hx
      have hSmul : (c • x : Matter) = (c : ℂ) • x := by ext p q; simp [Complex.real_smul]
      rw [hSmul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hx, mul_zero]

/-- **Double Support-Face Soundness (`Q ∈ 𝒦_DF → 0 ≤ Tr(Q σ).re`):**
Valid for `σ = ctx.ω.matrix` AND every double-face feasible PPT preparation! -/
theorem doubleFaceDualCone_trace_re_nonneg (P R : Matter)
    (L : Submodule ℝ Matter)
    (σ : Matter) (hσ : σ.PosSemidef) (hσPT : (Classification.partialTranspose σ).PosSemidef)
    (hPσ : P * σ * P = σ)
    (hRσ : R * Classification.partialTranspose σ * R = Classification.partialTranspose σ)
    (hLσ : ∀ F ∈ L, (F * σ).trace.re = 0)
    {Q : Matter} (hQ : Q ∈ doubleFaceDualCone P R L) :
    0 ≤ (Q * σ).trace.re := by
  obtain ⟨A, B, E, hA, hB, hE, rfl⟩ := hQ
  have h1 : (P * A * P * σ).trace = (A * σ).trace := by
    calc
      (P * A * P * σ).trace = (P * (A * (P * σ))).trace := by simp only [Matrix.mul_assoc]
      _ = ((A * (P * σ)) * P).trace := Matrix.trace_mul_comm _ _
      _ = (A * (P * σ * P)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * σ).trace := by rw [hPσ]
  have h2 : (Classification.partialTranspose (R * B * R) * σ).trace =
      (B * Classification.partialTranspose σ).trace := by
    rw [trace_partialTranspose_mul]
    calc
      (R * B * R * Classification.partialTranspose σ).trace
          = (R * (B * (R * Classification.partialTranspose σ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((B * (R * Classification.partialTranspose σ)) * R).trace := Matrix.trace_mul_comm _ _
      _ = (B * (R * Classification.partialTranspose σ * R)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (B * Classification.partialTranspose σ).trace := by rw [hRσ]
  have h3 : (E * σ).trace.re = 0 :=
    doubleFaceAnnihilator_trace_re_zero P R L σ hPσ hRσ hLσ hE
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
    Complex.add_re, Complex.add_re, h1, h2, h3, add_zero]
  exact add_nonneg (psd_trace_mul_re_nonneg_local hA hσ) (psd_trace_mul_re_nonneg_local hB hσPT)

/-- `doubleFaceDualCone P R L` is convex over `ℝ`. -/
theorem doubleFaceDualCone_convex (P R : Matter) (L : Submodule ℝ Matter) :
    Convex ℝ (doubleFaceDualCone P R L) := by
  intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb _
  obtain ⟨A₁, B₁, E₁, hA₁, hB₁, hE₁, rfl⟩ := hQ₁
  obtain ⟨A₂, B₂, E₂, hA₂, hB₂, hE₂, rfl⟩ := hQ₂
  refine ⟨(a : ℂ) • A₁ + (b : ℂ) • A₂, (a : ℂ) • B₁ + (b : ℂ) • B₂,
    a • E₁ + b • E₂,
    (ofReal_smul_posSemidef_local hA₁ ha).add (ofReal_smul_posSemidef_local hA₂ hb),
    (ofReal_smul_posSemidef_local hB₁ ha).add (ofReal_smul_posSemidef_local hB₂ hb),
    Submodule.add_mem _ (Submodule.smul_mem _ a hE₁) (Submodule.smul_mem _ b hE₂), ?_⟩
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [Classification.partialTranspose, Complex.real_smul, Matrix.mul_add, Matrix.add_mul]
  ring

private theorem psd_entry_norm_le_trace_re {M : Matter} (hM : M.PosSemidef) (p q : Path) :
    ‖M p q‖ ≤ M.trace.re := by
  have hDiagNN (r : Path) : 0 ≤ (M r r).re := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := r))).1
  have hDiagIm (r : Path) : (M r r).im = 0 := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := r))).2.symm
  have hDiagLeTr (r : Path) : (M r r).re ≤ M.trace.re := by
    have hEq : M.trace.re = ∑ k : Path, (M k k).re := by
      simp [Matrix.trace, Matrix.diag_apply]
    rw [hEq]
    exact Finset.single_le_sum (fun k _ => hDiagNN k) (Finset.mem_univ r)
  by_cases hpq : p = q
  · subst hpq
    have hNorm : ‖M p p‖ = (M p p).re := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hDiagIm p]
      simp [Real.sqrt_sq (hDiagNN p)]
    rw [hNorm]
    exact hDiagLeTr p
  · by_cases hZero : M p q = 0
    · rw [hZero, norm_zero]
      exact le_trans (hDiagNN p) (hDiagLeTr p)
    · let u : ℂ := -(star (M p q)) / (‖M p q‖ : ℂ)
      have huNorm : star u * u = 1 := by
        have hN : (‖M p q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hZero)
        have hStarN : star (‖M p q‖ : ℂ) = (‖M p q‖ : ℂ) := by simp
        dsimp only [u]
        rw [star_div₀, star_neg, star_star, hStarN, div_mul_div_comm, neg_mul_neg]
        have hMul : M p q * star (M p q) = (‖M p q‖ : ℂ) * (‖M p q‖ : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.conj_mul', sq]
        rw [hMul, div_self (mul_ne_zero hN hN)]
      let x : Path → ℂ := fun r => if r = p then 1 else if r = q then u else 0
      have hQuad : 0 ≤ (star x ⬝ᵥ M.mulVec x).re :=
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 x)).1
      have hExpand : star x ⬝ᵥ M.mulVec x =
          M p p + M q q + u * M p q + star u * M q p := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, x]
        rw [Finset.sum_eq_add p q hpq]
        · have hInner (a : Path) :
              (∑ b : Path, M a b * (if b = p then 1 else if b = q then u else 0)) =
                M a p + M a q * u := by
            rw [Finset.sum_eq_add p q hpq]
            · simp [Ne.symm hpq]
            · intro b _ hb; simp [hb.1, hb.2]
            · simp
            · simp
          rw [hInner p, hInner q]
          simp only [ite_true, if_neg (Ne.symm hpq), star_one, one_mul]
          calc
            (M p p + M p q * u) + star u * (M q p + M q q * u)
                = M p p + (star u * u) * M q q + u * M p q + star u * M q p := by ring
            _ = M p p + M q q + u * M p q + star u * M q p := by rw [huNorm, one_mul]
        · intro r _ hr; simp [hr.1, hr.2]
        · simp
        · simp
      have hU1 : u * M p q = -((‖M p q‖ : ℂ)) := by
        have hN : (‖M p q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hZero)
        dsimp only [u]
        rw [div_mul_eq_mul_div, neg_mul]
        have hMul : star (M p q) * M p q = (‖M p q‖ : ℂ) * (‖M p q‖ : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', sq]
        rw [hMul, neg_div, mul_div_cancel_right₀ _ hN]
      have hU2 : star u * M q p = -((‖M p q‖ : ℂ)) := by
        have hHerm : M q p = star (M p q) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM.isHermitian.eq q) p).symm
        rw [hHerm, ← star_mul', hU1]
        simp
      rw [hExpand, hU1, hU2] at hQuad
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hQuad
      have hSumTwo : (M p p).re + (M q q).re ≤ M.trace.re := by
        have hEq : M.trace.re = ∑ k : Path, (M k k).re := by simp [Matrix.trace, Matrix.diag_apply]
        rw [hEq]
        have hSub : ({p, q} : Finset Path) ⊆ Finset.univ := Finset.subset_univ _
        have hLe := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun k _ _ => hDiagNN k)
        rwa [Finset.sum_pair hpq] at hLe
      linarith [norm_nonneg (M p q)]

private theorem psd_norm_le_trace_re {M : Matter} (hM : M.PosSemidef) :
    ‖M‖ ≤ M.trace.re := by
  have hTrNN : 0 ≤ M.trace.re := by
    have hEq : M.trace.re = ∑ k : Path, (M k k).re := by simp [Matrix.trace, Matrix.diag_apply]
    rw [hEq]
    exact Finset.sum_nonneg fun k _ => (Complex.nonneg_iff.mp (hM.diag_nonneg (i := k))).1
  rw [pi_norm_le_iff_of_nonneg hTrNN]
  intro p
  rw [pi_norm_le_iff_of_nonneg hTrNN]
  intro q
  exact psd_entry_norm_le_trace_re hM p q

private theorem isClosed_posSemidef_matter : IsClosed {M : Matter | M.PosSemidef} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u M hu hLim
  have hEntryCont (a b : Path) : Continuous (fun A : Matter => A a b) :=
    (continuous_apply b).comp (continuous_apply a)
  have hHerm : M.IsHermitian := by
    ext p q
    have h1 : Filter.Tendsto (fun n => star (u n q p)) Filter.atTop (nhds (star (M q p))) :=
      (continuous_star.continuousAt.tendsto).comp
        ((hEntryCont q p).continuousAt.tendsto.comp hLim)
    have h2 : Filter.Tendsto (fun n => u n p q) Filter.atTop (nhds (M p q)) :=
      (hEntryCont p q).continuousAt.tendsto.comp hLim
    have hEq : (fun n => star (u n q p)) = (fun n => u n p q) := by
      ext n
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hu n).isHermitian.eq p) q
    rw [hEq] at h1
    exact tendsto_nhds_unique h1 h2
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x => ?_⟩
  have hCont : Continuous (fun A : Matter => star x ⬝ᵥ A.mulVec x) := by
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_finset_sum _ fun p _ => Continuous.mul continuous_const ?_
    refine continuous_finset_sum _ fun q _ => Continuous.mul ?_ continuous_const
    exact (continuous_apply q).comp (continuous_apply p)
  have hTend : Filter.Tendsto (fun n => star x ⬝ᵥ (u n).mulVec x) Filter.atTop
      (nhds (star x ⬝ᵥ M.mulVec x)) :=
    hCont.continuousAt.tendsto.comp hLim
  have hRe : 0 ≤ (star x ⬝ᵥ M.mulVec x).re :=
    ge_of_tendsto' (Complex.continuous_re.continuousAt.tendsto.comp hTend) fun n =>
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hu n)).2 x)).1
  have hIm : (star x ⬝ᵥ M.mulVec x).im = 0 := by
    have hZeroFn : (fun n => (star x ⬝ᵥ (u n).mulVec x).im) = fun _ => (0 : ℝ) := by
      ext n
      exact (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hu n)).2 x)).2.symm
    have hTIm : Filter.Tendsto (fun n => (star x ⬝ᵥ (u n).mulVec x).im) Filter.atTop
        (nhds (star x ⬝ᵥ M.mulVec x).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hTend
    rw [hZeroFn] at hTIm
    exact tendsto_nhds_unique hTIm tendsto_const_nhds
  exact Complex.nonneg_iff.mpr ⟨hRe, hIm.symm⟩

private theorem continuous_partialTranspose_matter :
    Continuous (Classification.partialTranspose : Matter → Matter) := by
  refine continuous_pi fun ⟨a1, b1⟩ => continuous_pi fun ⟨a2, b2⟩ => ?_
  exact (continuous_apply (a2, b1)).comp (continuous_apply (a1, b2))

/-- **EXACT DOUBLE SUPPORT-FACE CLOSED-CONE THEOREM (ZERO-MARGIN COMPACTNESS!):**
Whenever `P = supp(ω)` and `R = supp(ω^{Γ_B})` satisfy `ω ≥ c_ω P`, `ω^{Γ_B} ≥ c_Γ R` with
`c_ω > 0, c_Γ > 0` (guaranteed unconditionally for every `ctx.ω` by
`exists_support_proj_strict_lower_bound`!), the double-face dual cone
`doubleFaceDualCone P R L` is **CLOSED** in `Matter`! -/
theorem doubleFaceDualCone_isClosed (ω P R : Matter) (c_ω c_Γ : ℝ)
    (hPh : P.IsHermitian) (hP2 : P * P = P) (hPω : P * ω * P = ω)
    (hcω : 0 < c_ω) (hLowω : (ω - (c_ω : ℂ) • P).PosSemidef)
    (hRh : R.IsHermitian) (hR2 : R * R = R)
    (hRω : R * Classification.partialTranspose ω * R = Classification.partialTranspose ω)
    (hcΓ : 0 < c_Γ) (hLowΓ : (Classification.partialTranspose ω - (c_Γ : ℂ) • R).PosSemidef)
    (L : Submodule ℝ Matter) (hLω : ∀ F ∈ L, (F * ω).trace.re = 0) :
    IsClosed (doubleFaceDualCone P R L) := by
  rw [← isSeqClosed_iff_isClosed]
  intro Xn X hXn hLim
  choose An Bn En hAn hBn hEn hEqn using hXn
  let A' : ℕ → Matter := fun n => P * An n * P
  let B' : ℕ → Matter := fun n => R * Bn n * R
  have hA'PSD (n : ℕ) : (A' n).PosSemidef := by
    have h := (hAn n).mul_mul_conjTranspose_same P
    simpa only [A', hPh.eq] using h
  have hB'PSD (n : ℕ) : (B' n).PosSemidef := by
    have h := (hBn n).mul_mul_conjTranspose_same R
    simpa only [B', hRh.eq] using h
  have hPA'P (n : ℕ) : P * A' n * P = A' n := by
    dsimp only [A']; simp only [← Matrix.mul_assoc, hP2]; simp only [Matrix.mul_assoc, hP2]
  have hRB'R (n : ℕ) : R * B' n * R = B' n := by
    dsimp only [B']; simp only [← Matrix.mul_assoc, hR2]; simp only [Matrix.mul_assoc, hR2]
  -- Evaluate the continuous functional `Y ↦ Tr(Y * ω).re` on `Xn`:
  have hTrCont : Continuous (fun Y : Matter => (Y * ω).trace.re) := by
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun q _ =>
      Continuous.mul ((continuous_apply q).comp (continuous_apply p)) continuous_const
  have hTrTend : Filter.Tendsto (fun n => (Xn n * ω).trace.re) Filter.atTop
      (nhds ((X * ω).trace.re)) := hTrCont.continuousAt.tendsto.comp hLim
  -- A convergent sequence in `ℝ` is bounded above by some `M_bound ≥ 0`:
  obtain ⟨M0, hM0⟩ := hTrTend.isBoundedUnder_le
  -- Actually `isBoundedUnder_le` gives eventually `≤ M0`; take `M_bound = max 0 ...` for all `n`!
  rw [Filter.eventually_map, Filter.eventually_atTop] at hM0
  obtain ⟨N0, hN0⟩ := hM0
  let M_bound : ℝ := max (max M0 0) ((Finset.range (N0 + 1)).sup' (by simp) (fun n => (Xn n * ω).trace.re))
  have hBoundAll (n : ℕ) : (Xn n * ω).trace.re ≤ M_bound := by
    by_cases hn : N0 ≤ n
    · exact le_trans (hN0 n hn) (le_trans (le_max_left _ _) (le_max_left _ _))
    · have hLt : n < N0 + 1 := by omega
      exact le_trans (Finset.le_sup' (fun k => (Xn k * ω).trace.re) (Finset.mem_range.mpr hLt))
        (le_max_right _ _)
  have hMBoundNN : 0 ≤ M_bound := le_trans (le_max_right _ _) (le_max_left _ _)
  -- Trace coercivity: `c_ω * Tr(A' n).re + c_Γ * Tr(B' n).re ≤ (Xn n * ω).trace.re`!
  have hCoerc (n : ℕ) : c_ω * (A' n).trace.re + c_Γ * (B' n).trace.re ≤ (Xn n * ω).trace.re := by
    have hE0 : (En n * ω).trace.re = 0 :=
      doubleFaceAnnihilator_trace_re_zero P R L ω hPω hRω hLω (hEn n)
    have hDecomp : (Xn n * ω).trace.re =
        (A' n * ω).trace.re + (B' n * Classification.partialTranspose ω).trace.re := by
      rw [hEqn n, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
        Complex.add_re, Complex.add_re, hE0, add_zero, trace_partialTranspose_mul]
    have h1 : c_ω * (A' n).trace.re ≤ (A' n * ω).trace.re := by
      have hNonneg := psd_trace_mul_re_nonneg_local (hA'PSD n) hLowω
      have hPA' : A' n * P = A' n := by
        calc A' n * P = (P * An n * P) * P := rfl
          _ = P * An n * (P * P) := by simp only [Matrix.mul_assoc]
          _ = A' n := by rw [hP2]
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hPA'] at hNonneg
      linarith
    have h2 : c_Γ * (B' n).trace.re ≤ (B' n * Classification.partialTranspose ω).trace.re := by
      have hNonneg := psd_trace_mul_re_nonneg_local (hB'PSD n) hLowΓ
      have hRB' : B' n * R = B' n := by
        calc B' n * R = (R * Bn n * R) * R := rfl
          _ = R * Bn n * (R * R) := by simp only [Matrix.mul_assoc]
          _ = B' n := by rw [hR2]
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hRB'] at hNonneg
      linarith
    linarith
  have hA'Norm (n : ℕ) : ‖A' n‖ ≤ M_bound / c_ω := by
    have hTrB_NN : 0 ≤ (B' n).trace.re := by
      have hEq : (B' n).trace.re = ∑ k : Path, (B' n k k).re := by simp [Matrix.trace, Matrix.diag_apply]
      rw [hEq]
      exact Finset.sum_nonneg fun k _ => (Complex.nonneg_iff.mp ((hB'PSD n).diag_nonneg (i := k))).1
    have hLe : c_ω * (A' n).trace.re ≤ M_bound := by
      have := hCoerc n; have := hBoundAll n; nlinarith
    exact le_trans (psd_norm_le_trace_re (hA'PSD n)) ((le_div_iff₀ hcω).mpr (by linarith))
  have hB'Norm (n : ℕ) : ‖B' n‖ ≤ M_bound / c_Γ := by
    have hTrA_NN : 0 ≤ (A' n).trace.re := by
      have hEq : (A' n).trace.re = ∑ k : Path, (A' n k k).re := by simp [Matrix.trace, Matrix.diag_apply]
      rw [hEq]
      exact Finset.sum_nonneg fun k _ => (Complex.nonneg_iff.mp ((hA'PSD n).diag_nonneg (i := k))).1
    have hLe : c_Γ * (B' n).trace.re ≤ M_bound := by
      have := hCoerc n; have := hBoundAll n; nlinarith
    exact le_trans (psd_norm_le_trace_re (hB'PSD n)) ((le_div_iff₀ hcΓ).mpr (by linarith))
  -- Extract convergent subsequences from compact closed balls in finite-dimensional `Matter`:
  have hCompA : IsCompact (Metric.closedBall (0 : Matter) (M_bound / c_ω)) :=
    isCompact_closedBall 0 (M_bound / c_ω)
  have hCompB : IsCompact (Metric.closedBall (0 : Matter) (M_bound / c_Γ)) :=
    isCompact_closedBall 0 (M_bound / c_Γ)
  obtain ⟨A_lim, _, φ, hφMono, hALim⟩ :=
    hCompA.tendsto_subseq (fun n => by simpa [Metric.mem_closedBall, dist_zero_right] using hA'Norm n)
  obtain ⟨B_lim, _, ψ, hψMono, hBLim⟩ :=
    hCompB.tendsto_subseq (fun n => by simpa [Metric.mem_closedBall, dist_zero_right] using hB'Norm (φ n))
  let sub : ℕ → ℕ := φ ∘ ψ
  have hSubMono : StrictMono sub := hφMono.comp hψMono
  have hALim' : Filter.Tendsto (A' ∘ sub) Filter.atTop (nhds A_lim) :=
    hALim.comp hψMono.tendsto_atTop
  have hXLim' : Filter.Tendsto (Xn ∘ sub) Filter.atTop (nhds X) :=
    hLim.comp hSubMono.tendsto_atTop
  have hAPSD : A_lim.PosSemidef :=
    isClosed_posSemidef_matter.mem_of_tendsto hALim' (Filter.Eventually.of_forall fun n => hA'PSD (sub n))
  have hBPSD : B_lim.PosSemidef :=
    isClosed_posSemidef_matter.mem_of_tendsto hBLim (Filter.Eventually.of_forall fun n => hB'PSD (sub n))
  have hPA : P * A_lim * P = A_lim := by
    have hC : Continuous (fun M : Matter => P * M * P) := by
      refine continuous_pi fun p => continuous_pi fun q => ?_
      simp only [Matrix.mul_apply]
      refine continuous_finset_sum _ fun r _ => Continuous.mul ?_ continuous_const
      exact continuous_finset_sum _ fun s _ =>
        Continuous.mul continuous_const ((continuous_apply r).comp (continuous_apply s))
    have h1 := hC.continuousAt.tendsto.comp hALim'
    have hEq : (fun n => P * A' (sub n) * P) = (A' ∘ sub) := funext fun n => hPA'P (sub n)
    change Filter.Tendsto (fun n => P * A' (sub n) * P) Filter.atTop (nhds (P * A_lim * P)) at h1
    rw [hEq] at h1
    exact tendsto_nhds_unique h1 hALim'
  have hRB : R * B_lim * R = B_lim := by
    have hC : Continuous (fun M : Matter => R * M * R) := by
      refine continuous_pi fun p => continuous_pi fun q => ?_
      simp only [Matrix.mul_apply]
      refine continuous_finset_sum _ fun r _ => Continuous.mul ?_ continuous_const
      exact continuous_finset_sum _ fun s _ =>
        Continuous.mul continuous_const ((continuous_apply r).comp (continuous_apply s))
    have h1 := hC.continuousAt.tendsto.comp hBLim
    have hEq : (fun n => R * B' (sub n) * R) = (B' ∘ sub) := funext fun n => hRB'R (sub n)
    change Filter.Tendsto (fun n => R * B' (sub n) * R) Filter.atTop (nhds (R * B_lim * R)) at h1
    rw [hEq] at h1
    exact tendsto_nhds_unique h1 hBLim
  have hPTLim : Filter.Tendsto (fun n => Classification.partialTranspose (B' (sub n)))
      Filter.atTop (nhds (Classification.partialTranspose B_lim)) :=
    continuous_partialTranspose_matter.continuousAt.tendsto.comp hBLim
  let E_lim : Matter := X - A_lim - Classification.partialTranspose B_lim
  have hELim : Filter.Tendsto (En ∘ sub) Filter.atTop (nhds E_lim) := by
    have hEq : (En ∘ sub) = fun n => Xn (sub n) - A' (sub n) - Classification.partialTranspose (B' (sub n)) := by
      funext n
      have h := hEqn (sub n)
      change En (sub n) = Xn (sub n) - A' (sub n) - Classification.partialTranspose (B' (sub n))
      rw [h]; abel
    rw [hEq]
    exact (hXLim'.sub hALim').sub hPTLim
  have hLClosed : IsClosed (doubleFaceAnnihilator P R L : Set Matter) :=
    Submodule.closed_of_finiteDimensional (doubleFaceAnnihilator P R L)
  have hELimMem : E_lim ∈ doubleFaceAnnihilator P R L :=
    hLClosed.mem_of_tendsto hELim (Filter.Eventually.of_forall fun n => hEn (sub n))
  refine ⟨A_lim, B_lim, E_lim, hAPSD, hBPSD, hELimMem, ?_⟩
  rw [hPA, hRB]
  dsimp only [E_lim]
  abel

private theorem riesz_trace_rep_real (f : Matter →ₗ[ℝ] ℝ) :
    ∃ S : Matter, ∀ X : Matter, f X = (X * S).trace.re := by
  let S : Matter := fun q p =>
    ((f (Matrix.single p q (1 : ℂ)) : ℂ) - Complex.I * (f (Matrix.single p q Complex.I) : ℂ))
  refine ⟨S, fun X => ?_⟩
  have hExp : X = ∑ p : Path, ∑ q : Path,
      ((X p q).re • Matrix.single p q (1 : ℂ) + (X p q).im • Matrix.single p q Complex.I) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [Complex.re_add_im]
      · intro q _ hq; simp [hq]
      · simp
    · intro p _ hp
      exact Finset.sum_eq_zero fun q _ => by simp [hp]
    · simp
  conv_lhs => rw [hExp]
  simp only [map_sum, map_add, map_smul, smul_eq_mul]
  have hTr : (X * S).trace.re =
      ∑ p : Path, ∑ q : Path,
        ((X p q).re * f (Matrix.single p q 1) + (X p q).im * f (Matrix.single p q Complex.I)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [S, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hTr]

/-- **EXACT ZERO-MARGIN DOUBLE SUPPORT-FACE HAHN–BANACH PRIMAL-DUAL THEOREM:**
For ANY Hermitian `Q : Matter`, `Q ∈ doubleFaceDualCone P R L` IF AND ONLY IF
`0 ≤ (Q * σ).trace.re` for EVERY double-face feasible PPT Hermitian matrix `σ`
(`σ.PosSemidef`, `(Classification.partialTranspose σ).PosSemidef`, `P * σ * P = σ`,
`R * σ^{Γ_B} * R = σ^{Γ_B}`, `∀ F ∈ L, (F * σ).trace.re = 0`) — INCLUDING AT ZERO MARGIN! -/
theorem mem_doubleFaceDualCone_iff_forall_feasible_nonneg
    (ω P R : Matter) (c_ω c_Γ : ℝ)
    (hPh : P.IsHermitian) (hP2 : P * P = P) (hPω : P * ω * P = ω)
    (hcω : 0 < c_ω) (hLowω : (ω - (c_ω : ℂ) • P).PosSemidef)
    (hRh : R.IsHermitian) (hR2 : R * R = R)
    (hRω : R * Classification.partialTranspose ω * R = Classification.partialTranspose ω)
    (hcΓ : 0 < c_Γ) (hLowΓ : (Classification.partialTranspose ω - (c_Γ : ℂ) • R).PosSemidef)
    (L : Submodule ℝ Matter) (hLω : ∀ F ∈ L, (F * ω).trace.re = 0)
    (hLHerm : ∀ F ∈ L, F.IsHermitian)
    (Q : Matter) (hQh : Q.IsHermitian) :
    Q ∈ doubleFaceDualCone P R L ↔
      ∀ σ : Matter, σ.PosSemidef → (Classification.partialTranspose σ).PosSemidef →
        P * σ * P = σ →
        R * Classification.partialTranspose σ * R = Classification.partialTranspose σ →
        (∀ F ∈ L, (F * σ).trace.re = 0) →
        0 ≤ (Q * σ).trace.re := by
  constructor
  · intro hQ σ hσ hσPT hPσ hRσ hLσ
    exact doubleFaceDualCone_trace_re_nonneg P R L σ hσ hσPT hPσ hRσ hLσ hQ
  · intro hPrimal
    by_contra hNotMem
    have hPT0 : Classification.partialTranspose (0 : Matter) = 0 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; rfl
    have hConv := doubleFaceDualCone_convex P R L
    have hClosed := doubleFaceDualCone_isClosed ω P R c_ω c_Γ hPh hP2 hPω hcω hLowω
      hRh hR2 hRω hcΓ hLowΓ L hLω
    obtain ⟨f, u, hfu, hfK⟩ :=
      geometric_hahn_banach_point_closed hConv hClosed hNotMem
    have h0Mem : (0 : Matter) ∈ doubleFaceDualCone P R L :=
      ⟨0, 0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, Submodule.zero_mem _, by simp [hPT0]⟩
    have huNeg : u < 0 := by simpa using hfK 0 h0Mem
    have hfQNeg : f Q < 0 := lt_trans hfu huNeg
    have hfConeNN : ∀ X ∈ doubleFaceDualCone P R L, 0 ≤ f X := by
      intro X hX
      by_contra hNeg
      push_neg at hNeg
      let t : ℝ := (u - 1) / f X
      have htPos : 0 ≤ t := div_nonneg_of_nonpos (by linarith) (le_of_lt hNeg)
      have htX : t • X ∈ doubleFaceDualCone P R L := by
        obtain ⟨A, B, E, hA, hB, hE, rfl⟩ := hX
        refine ⟨(t : ℂ) • A, (t : ℂ) • B, t • E,
          ofReal_smul_posSemidef_local hA htPos, ofReal_smul_posSemidef_local hB htPos,
          Submodule.smul_mem _ t hE, ?_⟩
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp [Classification.partialTranspose, Complex.real_smul]
      have hGt := hfK (t • X) htX
      rw [map_smul, smul_eq_mul] at hGt
      have hEval : t * f X = u - 1 := div_mul_cancel₀ (u - 1) (ne_of_lt hNeg)
      linarith
    obtain ⟨S_raw, hRep⟩ := riesz_trace_rep_real f.toLinearMap
    let σ : Matter := (1 / 2 : ℂ) • (S_raw + S_rawᴴ)
    have hσh : σ.IsHermitian := by
      ext p q
      simp [σ, Matrix.conjTranspose_apply, add_comm]
    have hRepHerm : ∀ X : Matter, X.IsHermitian → f X = (X * σ).trace.re := by
      intro X hXh
      have h1 : (X * S_rawᴴ).trace = star (X * S_raw).trace := by
        calc
          (X * S_rawᴴ).trace = (S_rawᴴ * Xᴴ).trace := by rw [hXh.eq, Matrix.trace_mul_comm]
          _ = ((X * S_raw)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
          _ = star (X * S_raw).trace := Matrix.trace_conjTranspose (X * S_raw)
      have h2 : (X * σ).trace = (1 / 2 : ℂ) * ((X * S_raw).trace + star (X * S_raw).trace) := by
        simp only [σ, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
          smul_eq_mul, h1]
      have hRe : (X * σ).trace.re = (X * S_raw).trace.re := by
        rw [h2]
        simp [Complex.mul_re]
        ring
      rw [hRe]
      exact hRep X
    have hfAnn0 : ∀ E ∈ doubleFaceAnnihilator P R L, f E = 0 := by
      intro E hE
      have hMem1 : E ∈ doubleFaceDualCone P R L :=
        ⟨0, 0, E, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, hE, by simp [hPT0]⟩
      have hMem2 : -E ∈ doubleFaceDualCone P R L :=
        ⟨0, 0, -E, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, Submodule.neg_mem _ hE, by simp [hPT0]⟩
      have h1 := hfConeNN E hMem1
      have h2 := hfConeNN (-E) hMem2
      rw [map_neg] at h2
      linarith
    -- 1. `∀ F ∈ L, (F * σ).trace.re = 0`:
    have hLσ : ∀ F ∈ L, (F * σ).trace.re = 0 := by
      intro F hF
      rw [← hRepHerm F (hLHerm F hF)]
      exact hfAnn0 F (Submodule.mem_sup_left (Submodule.mem_sup_left hF))
    -- 2. `P * σ * P = σ` (via Hermitian test `X = σ - P σ P`):
    have hPσ : P * σ * P = σ := by
      let D : Matter := σ - P * σ * P
      have hDh : D.IsHermitian := by
        have hPσh : (P * σ * P).IsHermitian := by
          rw [Matrix.IsHermitian]
          simp only [Matrix.conjTranspose_mul, hPh.eq, hσh.eq, Matrix.mul_assoc]
        exact hσh.sub hPσh
      have hMem : D - P * D * P ∈ doubleFaceAnnihilator P R L :=
        Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨D, hDh, rfl⟩))
      have hPD : P * D * P = 0 := by
        dsimp only [D]
        simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hP2]
        simp only [Matrix.mul_assoc, hP2, sub_self]
      rw [hPD, sub_zero] at hMem
      have h0 : (D * σ).trace.re = 0 := by rw [← hRepHerm D hDh]; exact hfAnn0 D hMem
      have hSq : (D * D).trace.re = 0 := by
        have hEq : (D * D).trace = (D * σ).trace := by
          dsimp only [D]
          rw [Matrix.mul_sub, Matrix.trace_sub]
          have hCyc : ((σ - P * σ * P) * (P * σ * P)).trace =
              (P * (σ - P * σ * P) * P * σ).trace := by
            calc
              ((σ - P * σ * P) * (P * σ * P)).trace
                  = (((σ - P * σ * P) * P * σ) * P).trace := by simp only [Matrix.mul_assoc]
              _ = (P * ((σ - P * σ * P) * P * σ)).trace := (Matrix.trace_mul_comm _ _).symm
              _ = (P * (σ - P * σ * P) * P * σ).trace := by simp only [Matrix.mul_assoc]
          rw [hCyc, hPD, Matrix.zero_mul, Matrix.trace_zero, sub_zero]
        rw [hEq, h0]
      have hD0 : D = 0 := by
        have hSum0 : ∑ p : Path, ∑ q : Path, ‖D p q‖ ^ 2 = 0 := by
          have hEq : (D * D).trace.re = ∑ p : Path, ∑ q : Path, ‖D p q‖ ^ 2 := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            have hqp : D q p = star (D p q) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hDh.eq q) p).symm
            rw [hqp, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [← hEq, hSq]
        ext p q
        have h1 := Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg fun b _ => sq_nonneg ‖D a b‖) |>.mp hSum0 p (Finset.mem_univ p)
        have h2 := Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg ‖D p b‖)
          |>.mp h1 q (Finset.mem_univ q)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
      exact (sub_eq_zero.mp hD0).symm
    -- 3. `R * σ^{Γ_B} * R = σ^{Γ_B}` (identical Hermitian test `Y = σ^{Γ_B} - R σ^{Γ_B} R`):
    have hRσ : R * Classification.partialTranspose σ * R = Classification.partialTranspose σ := by
      let σPT := Classification.partialTranspose σ
      have hσPTh : σPT.IsHermitian := partialTranspose_isHermitian σ hσh
      let D : Matter := σPT - R * σPT * R
      have hDh : D.IsHermitian := by
        have hRσh : (R * σPT * R).IsHermitian := by
          rw [Matrix.IsHermitian]
          simp only [Matrix.conjTranspose_mul, hRh.eq, hσPTh.eq, Matrix.mul_assoc]
        exact hσPTh.sub hRσh
      have hMem : Classification.partialTranspose (D - R * D * R) ∈ doubleFaceAnnihilator P R L :=
        Submodule.mem_sup_right (Submodule.subset_span ⟨D, hDh, rfl⟩)
      have hRD : R * D * R = 0 := by
        dsimp only [D]
        simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hR2]
        simp only [Matrix.mul_assoc, hR2, sub_self]
      rw [hRD, sub_zero] at hMem
      have h0 : (D * σPT).trace.re = 0 := by
        have h := hfAnn0 _ hMem
        rw [hRepHerm _ (partialTranspose_isHermitian D hDh), trace_partialTranspose_mul] at h
        exact h
      have hSq : (D * D).trace.re = 0 := by
        have hEq : (D * D).trace = (D * σPT).trace := by
          dsimp only [D]
          rw [Matrix.mul_sub, Matrix.trace_sub]
          have hCyc : ((σPT - R * σPT * R) * (R * σPT * R)).trace =
              (R * (σPT - R * σPT * R) * R * σPT).trace := by
            calc
              ((σPT - R * σPT * R) * (R * σPT * R)).trace
                  = (((σPT - R * σPT * R) * R * σPT) * R).trace := by simp only [Matrix.mul_assoc]
              _ = (R * ((σPT - R * σPT * R) * R * σPT)).trace := (Matrix.trace_mul_comm _ _).symm
              _ = (R * (σPT - R * σPT * R) * R * σPT).trace := by simp only [Matrix.mul_assoc]
          rw [hCyc, hRD, Matrix.zero_mul, Matrix.trace_zero, sub_zero]
        rw [hEq, h0]
      have hD0 : D = 0 := by
        have hSum0 : ∑ p : Path, ∑ q : Path, ‖D p q‖ ^ 2 = 0 := by
          have hEq : (D * D).trace.re = ∑ p : Path, ∑ q : Path, ‖D p q‖ ^ 2 := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            have hqp : D q p = star (D p q) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hDh.eq q) p).symm
            rw [hqp, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [← hEq, hSq]
        ext p q
        have h1 := Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg fun b _ => sq_nonneg ‖D a b‖) |>.mp hSum0 p (Finset.mem_univ p)
        have h2 := Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg ‖D p b‖)
          |>.mp h1 q (Finset.mem_univ q)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
      exact (sub_eq_zero.mp hD0).symm
    -- 4. `σ.PosSemidef` (testing `A = |v⟩⟨v| ⪰ 0`):
    have hσPSD : σ.PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hσh, fun v => ?_⟩
      let Av : Matter := Matrix.vecMulVec v (star v)
      have hAvPSD : Av.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
      have hPAvMem : P * Av * P ∈ doubleFaceDualCone P R L :=
        ⟨Av, 0, 0, hAvPSD, Matrix.PosSemidef.zero, Submodule.zero_mem _, by simp [hPT0]⟩
      have hPAvh : (P * Av * P).IsHermitian := by
        have h := hAvPSD.mul_mul_conjTranspose_same P
        simpa only [hPh.eq] using h.isHermitian
      have hNN := hfConeNN (P * Av * P) hPAvMem
      rw [hRepHerm _ hPAvh] at hNN
      have hTrEq : (P * Av * P * σ).trace = star v ⬝ᵥ σ.mulVec v := by
        calc
          (P * Av * P * σ).trace = (P * (Av * (P * σ))).trace := by simp only [Matrix.mul_assoc]
          _ = ((Av * (P * σ)) * P).trace := Matrix.trace_mul_comm _ _
          _ = (Av * (P * σ * P)).trace := by simp only [Matrix.mul_assoc]
          _ = (Av * σ).trace := by rw [hPσ]
          _ = star v ⬝ᵥ σ.mulVec v := by
                simp only [Av, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
                  Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hTrEq] at hNN
      have hIm0 : (star v ⬝ᵥ σ.mulVec v).im = 0 := by
        have hStar : star (star v ⬝ᵥ σ.mulVec v) = star v ⬝ᵥ σ.mulVec v := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hqp : star (σ q p) = σ p q := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hσh.eq p) q
          rw [hqp]; ring
        have h := congrArg Complex.im hStar
        simp only [Complex.star_def, Complex.conj_im] at h
        linarith
      exact Complex.nonneg_iff.mpr ⟨hNN, hIm0.symm⟩
    -- 5. `(Classification.partialTranspose σ).PosSemidef` (testing `B = |v⟩⟨v| ⪰ 0`):
    have hσPTPSD : (Classification.partialTranspose σ).PosSemidef := by
      have hσPTh : (Classification.partialTranspose σ).IsHermitian :=
        partialTranspose_isHermitian σ hσh
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hσPTh, fun v => ?_⟩
      let Bv : Matter := Matrix.vecMulVec v (star v)
      have hBvPSD : Bv.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
      have hRBvMem : Classification.partialTranspose (R * Bv * R) ∈ doubleFaceDualCone P R L :=
        ⟨0, Bv, 0, Matrix.PosSemidef.zero, hBvPSD, Submodule.zero_mem _, by simp⟩
      have hRBvh : (Classification.partialTranspose (R * Bv * R)).IsHermitian := by
        refine partialTranspose_isHermitian _ ?_
        have h := hBvPSD.mul_mul_conjTranspose_same R
        simpa only [hRh.eq] using h.isHermitian
      have hNN := hfConeNN _ hRBvMem
      rw [hRepHerm _ hRBvh, trace_partialTranspose_mul] at hNN
      have hTrEq : (R * Bv * R * Classification.partialTranspose σ).trace =
          star v ⬝ᵥ (Classification.partialTranspose σ).mulVec v := by
        calc
          (R * Bv * R * Classification.partialTranspose σ).trace
              = (R * (Bv * (R * Classification.partialTranspose σ))).trace := by
                simp only [Matrix.mul_assoc]
          _ = ((Bv * (R * Classification.partialTranspose σ)) * R).trace := Matrix.trace_mul_comm _ _
          _ = (Bv * (R * Classification.partialTranspose σ * R)).trace := by
                simp only [Matrix.mul_assoc]
          _ = (Bv * Classification.partialTranspose σ).trace := by rw [hRσ]
          _ = star v ⬝ᵥ (Classification.partialTranspose σ).mulVec v := by
                simp only [Bv, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
                  Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hTrEq] at hNN
      have hIm0 : (star v ⬝ᵥ (Classification.partialTranspose σ).mulVec v).im = 0 := by
        have hStar : star (star v ⬝ᵥ (Classification.partialTranspose σ).mulVec v) =
            star v ⬝ᵥ (Classification.partialTranspose σ).mulVec v := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hqp : star (Classification.partialTranspose σ q p) =
              Classification.partialTranspose σ p q := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hσPTh.eq p) q
          rw [hqp]; ring
        have h := congrArg Complex.im hStar
        simp only [Complex.star_def, Complex.conj_im] at h
        linarith
      exact Complex.nonneg_iff.mpr ⟨hNN, hIm0.symm⟩
    have hGe0 := hPrimal σ hσPSD hσPTPSD hPσ hRσ hLσ
    rw [hRepHerm Q hQh] at hfQNeg
    linarith

end DoubleSupportFaceClosedCone

/-! ## Section 4: Exact Arbitrary-Component-Size Congruence Spectral Return (`D_v + β_v H`) -/

section CongruenceSpectralReturn

/-- Exact normalized congruence matrix `S_v = D_v^{-1/2} H D_v^{-1/2}` restricted to the
strictly positive diagonal support `{i | 0 < d i}` (with `0` rows/columns on `d i ≤ 0`). -/
def congruenceNormalizedH {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (H : CMatrix ι ι) : CMatrix ι ι :=
  fun i j =>
    if 0 < d i ∧ 0 < d j then
      ((1 / Real.sqrt (d i) : ℝ) : ℂ) * H i j * ((1 / Real.sqrt (d j) : ℝ) : ℂ)
    else 0

theorem congruenceNormalizedH_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) {H : CMatrix ι ι} (hH : H.IsHermitian) :
    (congruenceNormalizedH d H).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, congruenceNormalizedH]
  by_cases hij : 0 < d j ∧ 0 < d i
  · have hij' : 0 < d i ∧ 0 < d j := ⟨hij.2, hij.1⟩
    rw [if_pos hij, if_pos hij']
    have hji : star (H j i) = H i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) (H j i) = H i j from hji]
    ring
  · have hij' : ¬ (0 < d i ∧ 0 < d j) := fun h => hij ⟨h.2, h.1⟩
    rw [if_neg hij, if_neg hij', star_zero]

/-- **EXACT ARBITRARY-SIZE CONGRUENCE SPECTRAL EQUIVALENCE (`D_v + β_v H ⪰ 0`):**
For ANY finite index type `ι`, real diagonal `d : ι → ℝ`, real scalar `β : ℝ`, and Hermitian
`H : CMatrix ι ι` (arbitrary component size, INCLUDING boundary equality `= 0`!):
`(Matrix.diagonal (fun i => (d i : ℂ)) + (β : ℂ) • H).PosSemidef` holds **IF AND ONLY IF**:
1. `∀ i, 0 ≤ d i`,
2. `∀ i j, d i = 0 → (β : ℂ) * H i j = 0` (zero rows wherever `D_v` has zero diagonal), AND
3. `∀ k : ι, 0 ≤ 1 + β * (congruenceNormalizedH_isHermitian d hH).eigenvalues k`
   (equivalently `1 + β λ_min(S_v) ≥ 0` for `β ≥ 0` and `1 + β λ_max(S_v) ≥ 0` for `β ≤ 0`)! -/
theorem diag_add_smul_posSemidef_iff_congruence_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (β : ℝ) {H : CMatrix ι ι} (hH : H.IsHermitian) (hdH : ∀ i, H i i = 0) :
    (Matrix.diagonal (fun i => (d i : ℂ)) + (β : ℂ) • H).PosSemidef ↔
      (∀ i : ι, 0 ≤ d i) ∧
      (∀ i j : ι, d i = 0 → (β : ℂ) * H i j = 0) ∧
      (∀ k : ι, 0 ≤ 1 + β * (congruenceNormalizedH_isHermitian d hH).eigenvalues k) := by
  let M : CMatrix ι ι := Matrix.diagonal (fun i => (d i : ℂ)) + (β : ℂ) • H
  let S : CMatrix ι ι := congruenceNormalizedH d H
  have hSh : S.IsHermitian := congruenceNormalizedH_isHermitian d hH
  have hMh : M.IsHermitian := by
    have hD : (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian := by
      ext i j; by_cases h : i = j <;> simp [Matrix.conjTranspose_apply, h, Ne.symm]
    have hB : ((β : ℂ) • H).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq]; simp
    exact hD.add hB
  -- Note `(1 + (β : ℂ) • S).PosSemidef ↔ ∀ k, 0 ≤ 1 + β * hSh.eigenvalues k`!
  have hIS_iff : ((1 : CMatrix ι ι) + (β : ℂ) • S).PosSemidef ↔
      ∀ k : ι, 0 ≤ 1 + β * hSh.eigenvalues k := by
    let U : CMatrix ι ι := hSh.eigenvectorUnitary
    have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hSh.eigenvectorUnitary
    have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hSh.eigenvectorUnitary
    have hSpec : S = U * Matrix.diagonal (fun k => (hSh.eigenvalues k : ℂ)) * Uᴴ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hSh.spectral_theorem
    have hDiagEq : (1 : CMatrix ι ι) + (β : ℂ) • S =
        U * Matrix.diagonal (fun k => ((1 + β * hSh.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
      have h1 : (1 : CMatrix ι ι) = U * (1 : CMatrix ι ι) * Uᴴ := by rw [Matrix.mul_one, hUr]
      conv_lhs => rw [h1, hSpec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext p q
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq]
    constructor
    · intro hPSD k
      have hConj := hPSD.mul_mul_conjTranspose_same Uᴴ
      rw [hDiagEq] at hConj
      have hSimp : Uᴴ * (U * Matrix.diagonal (fun k => ((1 + β * hSh.eigenvalues k : ℝ) : ℂ)) * Uᴴ) * Uᴴᴴ =
          Matrix.diagonal (fun k => ((1 + β * hSh.eigenvalues k : ℝ) : ℂ)) := by
        rw [Matrix.conjTranspose_conjTranspose]
        calc
          Uᴴ * (U * Matrix.diagonal (fun k => ((1 + β * hSh.eigenvalues k : ℝ) : ℂ)) * Uᴴ) * U
              = (Uᴴ * U) * Matrix.diagonal (fun k => ((1 + β * hSh.eigenvalues k : ℝ) : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun k => ((1 + β * hSh.eigenvalues k : ℝ) : ℂ)) := by
                rw [hUl, Matrix.one_mul, Matrix.mul_one]
      rw [hSimp, Matrix.posSemidef_diagonal_iff] at hConj
      exact ofReal_nonneg_complex_mp (hConj k)
    · intro hEig
      rw [hDiagEq]
      have hDiagPSD : (Matrix.diagonal (fun k => ((1 + β * hSh.eigenvalues k : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro k
        exact ofReal_nonneg_complex (hEig k)
      simpa [Matrix.mul_assoc] using hDiagPSD.mul_mul_conjTranspose_same U
  constructor
  · intro hMPSD
    have hdNN : ∀ i : ι, 0 ≤ d i := by
      intro i
      have h := (Complex.nonneg_iff.mp (hMPSD.diag_nonneg (i := i))).1
      simpa [M, hdH i] using h
    have hZeroRow : ∀ i j : ι, d i = 0 → (β : ℂ) * H i j = 0 := by
      intro i j hdi
      by_cases hij : i = j
      · subst hij; simp [hdH i]
      · by_contra hNe
        let u : ℂ := -(star (M i j))
        have hMii : M i i = 0 := by simp [M, hdi, hdH i]
        have hMij : M i j = (β : ℂ) * H i j := by simp [M, hij]
        have hMji : M j i = star (M i j) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hMh.eq j) i).symm
        have hNormPos : 0 < ‖M i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by rwa [hMij]))
        let t : ℝ := (‖M i j‖ ^ 2 * d j + 1) / (2 * ‖M i j‖ ^ 2)
        let x : ι → ℂ := fun k => if k = i then (t : ℂ) else if k = j then u else 0
        have hQuad := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hMPSD).2 x)).1
        have hExpand : star x ⬝ᵥ M.mulVec x =
            (t : ℂ) * (u * M i j + star u * M j i) + (star u * u) * M j j := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, x]
          rw [Finset.sum_eq_add i j hij]
          · have hIn (a : ι) :
                (∑ b : ι, M a b * (if b = i then (t : ℂ) else if b = j then u else 0)) =
                  M a i * (t : ℂ) + M a j * u := by
              rw [Finset.sum_eq_add i j hij]
              · simp [Ne.symm hij]
              · intro b _ hb; simp [hb.1, hb.2]
              · simp
              · simp
            rw [hIn i, hIn j, hMii]
            simp only [ite_true, if_neg (Ne.symm hij), Complex.star_def, Complex.conj_ofReal,
              zero_mul, zero_add]
            ring
          · intro k _ hk; simp [hk.1, hk.2]
          · simp
          · simp
        have hU1 : u * M i j = -((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
          dsimp only [u]; rw [neg_mul, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hU2 : star u * M j i = -((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
          rw [hMji, ← star_mul', hU1]; simp
        have hUNorm : star u * u = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
          dsimp only [u]; rw [star_neg, neg_mul_neg, star_star, mul_comm, Complex.star_def,
            Complex.conj_mul', Complex.ofReal_pow]
        have hMjj : M j j = (d j : ℂ) := by simp [M, hdH j]
        rw [hExpand, hU1, hU2, hUNorm, hMjj] at hQuad
        simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero] at hQuad
        have hVal : t * (2 * ‖M i j‖ ^ 2) = ‖M i j‖ ^ 2 * d j + 1 :=
          div_mul_cancel₀ _ (by linarith)
        linarith
    refine ⟨hdNN, hZeroRow, hIS_iff.mp ?_⟩
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨(Matrix.isHermitian_one).add (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hSh.eq]; simp), fun y => ?_⟩
    let x : ι → ℂ := fun i => if 0 < d i then ((1 / Real.sqrt (d i) : ℝ) : ℂ) * y i else 0
    have hMx : 0 ≤ star x ⬝ᵥ M.mulVec x := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMPSD).2 x
    have hDiff : star y ⬝ᵥ ((1 : CMatrix ι ι) + (β : ℂ) • S).mulVec y - star x ⬝ᵥ M.mulVec x =
        ∑ i : ι, if 0 < d i then 0 else star (y i) * y i := by
      have hRHS : star x ⬝ᵥ M.mulVec x =
          (∑ i : ι, if 0 < d i then star (y i) * y i else 0) +
          (β : ℂ) * ∑ i : ι, ∑ j : ι, star (y i) * S i j * y j := by
        have hSplit : star x ⬝ᵥ M.mulVec x =
            star x ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℂ))).mulVec x +
            star x ⬝ᵥ ((β : ℂ) • H).mulVec x := by
          dsimp only [M]
          rw [Matrix.add_mulVec, dotProduct_add]
        rw [hSplit]
        congr 1
        · simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [x]
          by_cases hi : 0 < d i
          · rw [if_pos hi, if_pos hi, star_mul', Complex.star_def, Complex.conj_ofReal]
            have hSq : ((1 / Real.sqrt (d i) : ℝ) : ℂ) * (d i : ℂ) *
                ((1 / Real.sqrt (d i) : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
              have hR : (1 / Real.sqrt (d i)) * d i * (1 / Real.sqrt (d i)) = 1 := by
                have hne : Real.sqrt (d i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hi)
                field_simp [hne]
                rw [sq]
                exact (Real.mul_self_sqrt (le_of_lt hi)).symm
              rw [hR]; simp
            calc
              ((1 / Real.sqrt (d i) : ℝ) : ℂ) * (starRingEnd ℂ) (y i) *
                  ((d i : ℂ) * (((1 / Real.sqrt (d i) : ℝ) : ℂ) * y i))
                  = (((1 / Real.sqrt (d i) : ℝ) : ℂ) * (d i : ℂ) *
                      ((1 / Real.sqrt (d i) : ℝ) : ℂ)) * ((starRingEnd ℂ) (y i) * y i) := by ring
              _ = (starRingEnd ℂ) (y i) * y i := by rw [hSq, one_mul]
          · simp [hi]
        · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [x, S, congruenceNormalizedH]
          by_cases hi : 0 < d i <;> by_cases hj : 0 < d j
          · simp only [hi, hj, and_self, ite_true, star_mul', Complex.star_def, Complex.conj_ofReal]
            ring
          · simp [hi, hj]
          · simp [hi, hj]
          · simp [hi, hj]
      have hLHS : star y ⬝ᵥ ((1 : CMatrix ι ι) + (β : ℂ) • S).mulVec y =
          (∑ i : ι, star (y i) * y i) +
          (β : ℂ) * ∑ i : ι, ∑ j : ι, star (y i) * S i j * y j := by
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]
        congr 1
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hLHS, hRHS]
      have hSub : (∑ i : ι, star (y i) * y i) - (∑ i : ι, if 0 < d i then star (y i) * y i else 0) =
          ∑ i : ι, if 0 < d i then 0 else star (y i) * y i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by by_cases hi : 0 < d i <;> simp [hi]
      linear_combination hSub
    have hNonnegTail : 0 ≤ ∑ i : ι, if 0 < d i then (0 : ℂ) else star (y i) * y i := by
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases hi : 0 < d i
      · simp [hi]
      · simp only [if_neg hi]
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        exact ofReal_nonneg_complex (sq_nonneg _)
    have hAdd := add_nonneg hMx hNonnegTail
    have hEq : star y ⬝ᵥ ((1 : CMatrix ι ι) + (β : ℂ) • S).mulVec y =
        star x ⬝ᵥ M.mulVec x + ∑ i : ι, if 0 < d i then (0 : ℂ) else star (y i) * y i := by
      linear_combination hDiff
    rw [hEq]
    exact hAdd
  · rintro ⟨hdNN, hZeroRow, hEig⟩
    have hIS : ((1 : CMatrix ι ι) + (β : ℂ) • S).PosSemidef := hIS_iff.mpr hEig
    let Dhalf : CMatrix ι ι := Matrix.diagonal fun i => ((Real.sqrt (d i) : ℝ) : ℂ)
    have hDh : Dhalfᴴ = Dhalf := by
      ext i j; by_cases h : i = j <;> simp [Dhalf, Matrix.conjTranspose_apply, h, Ne.symm]
    have hFact : M = Dhalf * ((1 : CMatrix ι ι) + (β : ℂ) • S) * Dhalfᴴ := by
      rw [hDh]
      ext i j
      simp only [M, Dhalf, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
        Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, S, congruenceNormalizedH]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, hdH i, mul_zero, add_zero]
        have hSq : ((Real.sqrt (d i) : ℝ) : ℂ) * ((Real.sqrt (d i) : ℝ) : ℂ) = (d i : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hdNN i)]
        by_cases hi : 0 < d i <;> simp [hi, hSq]
      · simp only [Matrix.diagonal_apply_ne _ hij, zero_add]
        by_cases hi : 0 < d i
        · by_cases hj : 0 < d j
          · rw [if_pos ⟨hi, hj⟩]
            have h1 : ((Real.sqrt (d i) : ℝ) : ℂ) * ((1 / Real.sqrt (d i) : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, mul_one_div_cancel (ne_of_gt (Real.sqrt_pos.mpr hi))]; simp
            have h2 : ((1 / Real.sqrt (d j) : ℝ) : ℂ) * ((Real.sqrt (d j) : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.mpr hj))]; simp
            calc
              (β : ℂ) * H i j = (β : ℂ) * (1 * H i j * 1) := by ring
              _ = (β : ℂ) * (((Real.sqrt (d i) : ℝ) : ℂ) * ((1 / Real.sqrt (d i) : ℝ) : ℂ) *
                    H i j * (((1 / Real.sqrt (d j) : ℝ) : ℂ) * ((Real.sqrt (d j) : ℝ) : ℂ))) := by
                  rw [h1, h2]
              _ = _ := by ring
          · have hdj : d j = 0 := le_antisymm (not_lt.mp hj) (hdNN j)
            have hZeroJI : (β : ℂ) * H j i = 0 := hZeroRow j i hdj
            have hZeroIJ : (β : ℂ) * H i j = 0 := by
              have hS := congrArg star hZeroJI
              have hHji : star (H j i) = H i j := by
                simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
              simpa [star_mul', hHji] using hS
            rw [hZeroIJ, if_neg (fun h => hj h.2)]
            simp
        · have hdi : d i = 0 := le_antisymm (not_lt.mp hi) (hdNN i)
          rw [hZeroRow i j hdi, if_neg (fun h => hi h.1)]
          simp
    change M.PosSemidef
    rw [hFact]
    exact hIS.mul_mul_conjTranspose_same Dhalf

/-- **Sign-Specific Congruence Criterion (`β ≥ 0` via `λ_min(S_v)` and `β ≤ 0` via `λ_max(S_v)`):**
Immediate corollary of `diag_add_smul_posSemidef_iff_congruence_spectral` matching Codex's exact
`1 + β_v λ_{min/max}(S_v) ≥ 0` spectral inequality! -/
theorem diag_add_smul_posSemidef_of_extreme_eig {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (β : ℝ) {H : CMatrix ι ι} (hH : H.IsHermitian) (hdH : ∀ i, H i i = 0)
    (hdNN : ∀ i : ι, 0 ≤ d i)
    (hZeroRow : ∀ i j : ι, d i = 0 → (β : ℂ) * H i j = 0)
    (hExt :
      (0 ≤ β → ∀ k : ι, 0 ≤ 1 + β * (congruenceNormalizedH_isHermitian d hH).eigenvalues k) ∧
      (β ≤ 0 → ∀ k : ι, 0 ≤ 1 + β * (congruenceNormalizedH_isHermitian d hH).eigenvalues k)) :
    (Matrix.diagonal (fun i => (d i : ℂ)) + (β : ℂ) • H).PosSemidef := by
  refine (diag_add_smul_posSemidef_iff_congruence_spectral d β hH hdH).mpr ⟨hdNN, hZeroRow, ?_⟩
  rcases le_total 0 β with hPos | hNeg
  · exact hExt.1 hPos
  · exact hExt.2 hNeg

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Real shifted diagonal of `shiftedMarginPencil ctx H v` on label `i`. -/
def shiftedPencilDiag (ctx : QuantumContext B) (v : Path → ℂ) (i : Label B) : ℝ :=
  11 / 1000 + (star v ⬝ᵥ (terminalPT ctx (Matrix.single i i 1)).mulVec v).re

/-- Real common off-diagonal coefficient `β_v` of `shiftedMarginPencil ctx H v`. -/
def shiftedPencilBeta (ctx : QuantumContext B) (H : BusMat B) (v : Path → ℂ) : ℝ :=
  (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H)).mulVec v).re

/-- Exact identification `shiftedMarginPencilSector ctx H f s v = D_v + β_v • H_sec` on each
comparison sign sector `s ∈ {1, -1}`! -/
theorem shiftedMarginPencilSector_eq_diag_add_smul_H (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ) :
    shiftedMarginPencilSector ctx H f s v =
      Matrix.diagonal (fun i : {i : Label B // f i = s} => (shiftedPencilDiag ctx v i.1 : ℂ)) +
        (shiftedPencilBeta ctx H v : ℂ) • H.submatrix Subtype.val Subtype.val := by
  have hQuadReal (M : Matter) (hMh : M.IsHermitian) :
      ((star v ⬝ᵥ M.mulVec v).re : ℂ) = star v ⬝ᵥ M.mulVec v := by
    have hStar : star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hqp : star (M q p) = M p q := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hMh.eq p) q
      rw [hqp]; ring
    have hIm : (star v ⬝ᵥ M.mulVec v).im = 0 := by
      have h := congrArg Complex.im hStar
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    exact Complex.ext rfl (by simp [hIm])
  have hSingleHerm (i : Label B) : (terminalPT ctx (Matrix.single i i 1)).IsHermitian := by
    refine partialTranspose_isHermitian _ ?_
    have hMat : (Matrix.single i i (1 : ℂ) : BusMat B).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_single]; simp
    have hKr : (ctx.ω.matrix ⊗ₖ (Matrix.single i i (1 : ℂ) : BusMat B)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, ctx.ω.positive.isHermitian.eq, hMat.eq]
    rw [terminalMatter, Matrix.IsHermitian]
    ext p q
    simp only [partialTraceRight, Matrix.conjTranspose_apply, star_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hConj : (ctx.T * (ctx.ω.matrix ⊗ₖ (Matrix.single i i (1 : ℂ) : BusMat B)) * ctx.Tᴴ)ᴴ =
        ctx.T * (ctx.ω.matrix ⊗ₖ (Matrix.single i i (1 : ℂ) : BusMat B)) * ctx.Tᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hKr.eq, Matrix.mul_assoc]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hConj (p, m)) (q, m)
  have hHHerm : (terminalPT ctx (((H * H).trace)⁻¹ • H)).IsHermitian := by
    refine partialTranspose_isHermitian _ ?_
    have hTrReal : star ((H * H).trace) = (H * H).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq]
    have hScHerm : ((((H * H).trace)⁻¹ • H) : BusMat B).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_inv₀, hTrReal, hH.eq]
    have hKr : (ctx.ω.matrix ⊗ₖ (((H * H).trace)⁻¹ • H)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, ctx.ω.positive.isHermitian.eq, hScHerm.eq]
    rw [terminalMatter, Matrix.IsHermitian]
    ext p q
    simp only [partialTraceRight, Matrix.conjTranspose_apply, star_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hConj : (ctx.T * (ctx.ω.matrix ⊗ₖ (((H * H).trace)⁻¹ • H)) * ctx.Tᴴ)ᴴ =
        ctx.T * (ctx.ω.matrix ⊗ₖ (((H * H).trace)⁻¹ • H)) * ctx.Tᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hKr.eq, Matrix.mul_assoc]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hConj (p, m)) (q, m)
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [shiftedMarginPencilSector, shiftedMarginPencil, mediatorMatrix, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, shiftedPencilDiag, shiftedPencilBeta]
  rw [hQuadReal _ hHHerm]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, mul_one, Complex.ofReal_add]
    have h11 : ((11 / 1000 : ℝ) : ℂ) = (11 / 1000 : ℂ) := by norm_num
    rw [h11, hQuadReal _ (hSingleHerm i)]
    ring
  · have hSubNe : (⟨i, hi⟩ : {k : Label B // f k = s}) ≠ ⟨j, hj⟩ := fun h =>
      hij (congrArg Subtype.val h)
    simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hSubNe]

/-- **MASTER UNIFIED DOUBLE SUPPORT-FACE & CONGRUENCE SPECTRAL CONSUMER (`V2.V.ROWS.Q.2.IGGI_A`):**
Covers arbitrary finite nonempty `B`, BOTH asymmetric AND both-low regimes, BOTH faithful AND
singular `ω` (including faithful `ω` with singular `ω^{Γ_B}`!), at literal threshold
`1 / 100 + 1 / 1000 = 11 / 1000`!
Each reached comparison `(f, Ktilde)` is discharged by EITHER:
- **(Exit DF — Double Support-Face Closed-Cone Duality):** Every double-face feasible PPT
  preparation `σ` (`P σ P = σ`, `R σ^{Γ_B} R = σ^{Γ_B}`, `σ ⪰ 0`, `σ^{Γ_B} ⪰ 0`, `σ ⊥ L`)
  satisfies `0 ≤ (shiftedPTPullback ctx v z * σ).trace.re` (via exact zero-margin closed-cone
  duality, feeding directly into `IO5` with compression `0`!), OR
- **(Exit CS — Arbitrary-Size Congruence Spectral Criterion):** On both sign sectors `s ∈ {1, -1}`,
  `D_v ≥ 0`, zero-row on `d_i = 0`, and `∀ k, 0 ≤ 1 + β_v * λ_k(D_v^{-1/2} H_sec D_v^{-1/2})`! -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_spectral
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hDoubleFaceOrSpectral : ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
      (∀ i, f i = 1 ∨ f i = -1) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
      ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
      ∀ s : ℂ, (s = 1 ∨ s = -1) →
        -- Exit DF: Double support-face primal nonnegativity (⇔ closed-cone dual certificate in 𝒦_DF!)
        (∀ z : Label (Fin rest) → ℂ,
          (∀ i : Label (Fin rest), f i ≠ s → z i = 0) →
          (∑ i : Label (Fin rest), star (z i) * z i = 1) →
          ∃ (P R : Matter),
            P.IsHermitian ∧ P * ctx.ω.matrix * P = ctx.ω.matrix ∧
            R.IsHermitian ∧ R * Classification.partialTranspose ctx.ω.matrix * R =
              Classification.partialTranspose ctx.ω.matrix ∧
            shiftedPTPullback ctx v z ∈
              doubleFaceDualCone P R (fullPrepAnnihilator ctx f Ktilde)) ∨
        -- Exit CS: Exact arbitrary-size congruence spectral criterion on `D_v + β_v • H_sec`
        ((∀ i : {i : Label (Fin rest) // f i = s}, 0 ≤ shiftedPencilDiag ctx v i.1) ∧
         (∀ i j : {i : Label (Fin rest) // f i = s},
           shiftedPencilDiag ctx v i.1 = 0 →
           (shiftedPencilBeta ctx H v : ℂ) * H i.1 j.1 = 0) ∧
         (∀ k : {i : Label (Fin rest) // f i = s},
           0 ≤ 1 + shiftedPencilBeta ctx H v *
             (congruenceNormalizedH_isHermitian
               (fun i : {i : Label (Fin rest) // f i = s} => shiftedPencilDiag ctx v i.1)
               (hH.submatrix Subtype.val)).eigenvalues k))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r2_iggi_cross_not_gie_of_inverse_orbit_edge_or_margin
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  intro f Ktilde hf hKth hKtsq hKtcomm hCmp hDecouple
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, Submodule.zero_mem _, Matrix.PosSemidef.zero, ?_⟩))))
  intro v hv
  have hSector (s : ℂ) (hs : s = 1 ∨ s = -1) :
      (shiftedMarginPencilSector ctx H f s v).PosSemidef := by
    rcases hDoubleFaceOrSpectral f Ktilde hf hKth hKtsq hKtcomm hCmp hDecouple v hv s hs with
      hDF | ⟨hdNN, hZeroRow, hEig⟩
    · refine shiftedMarginPencilSector_posSemidef_of_pullback_nonneg ctx H hH hd hn hk f s v ?_
      intro z hzSupp hzUnit
      obtain ⟨P, R, _, hPω, _, hRω, hMem⟩ := hDF z hzSupp hzUnit
      have hωPT : (Classification.partialTranspose ctx.ω.matrix).PosSemidef :=
        Classification.separable_partialTranspose_positive ctx.ω.matrix ctx.hSep
      have hLω : ∀ F ∈ fullPrepAnnihilator ctx f Ktilde, (F * ctx.ω.matrix).trace.re = 0 := by
        intro F hF
        have h0 := fullPrepAnnihilator_trace_zero ctx f Ktilde hKtcomm hCmp hF
        rw [h0, Complex.zero_re]
      exact doubleFaceDualCone_trace_re_nonneg P R (fullPrepAnnihilator ctx f Ktilde)
        ctx.ω.matrix ctx.ω.positive hωPT hPω hRω hLω hMem
    · rw [shiftedMarginPencilSector_eq_diag_add_smul_H ctx H hH f s v]
      have hHsec : (H.submatrix (Subtype.val : {i : Label (Fin rest) // f i = s} → Label (Fin rest))
          Subtype.val).IsHermitian := hH.submatrix Subtype.val
      have hdHsec : ∀ i : {i : Label (Fin rest) // f i = s},
          H.submatrix Subtype.val Subtype.val i i = 0 := fun i => hd i.1
      exact (diag_add_smul_posSemidef_iff_congruence_spectral
        (fun i : {i : Label (Fin rest) // f i = s} => shiftedPencilDiag ctx v i.1)
        (shiftedPencilBeta ctx H v) hHsec hdHsec).mpr ⟨hdNN, hZeroRow, hEig⟩
  rw [faceCompressedPencilSector_eq_shiftedMarginPencilSector_of_psd_mem ctx H f 1
      (Submodule.zero_mem _) Matrix.PosSemidef.zero v,
    faceCompressedPencilSector_eq_shiftedMarginPencilSector_of_psd_mem ctx H f (-1)
      (Submodule.zero_mem _) Matrix.PosSemidef.zero v]
  exact ⟨hSector 1 (Or.inl rfl), hSector (-1) (Or.inr rfl)⟩

/-- Every element of `fullPrepAnnihilator ctx f Ktilde` is Hermitian. -/
theorem fullPrepAnnihilator_isHermitian (ctx : QuantumContext B)
    (f : Label B → ℂ) (Ktilde : Matter) {F : Matter}
    (hF : F ∈ fullPrepAnnihilator ctx f Ktilde) : F.IsHermitian := by
  have hSup (S₁ S₂ : Submodule ℝ Matter)
      (h₁ : ∀ Z ∈ S₁, Z.IsHermitian) (h₂ : ∀ Z ∈ S₂, Z.IsHermitian) :
      ∀ Z ∈ S₁ ⊔ S₂, Z.IsHermitian := by
    intro Z hZ
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hZ
    exact (h₁ z₁ hz₁).add (h₂ z₂ hz₂)
  have hSpanHerm (S : Set Matter) (hS : ∀ Z ∈ S, Z.IsHermitian) :
      ∀ Z ∈ Submodule.span ℝ S, Z.IsHermitian := by
    intro Z hZ
    refine Submodule.span_induction (p := fun X _ => X.IsHermitian) hS Matrix.isHermitian_zero
      (fun _ _ _ _ hx hy => hx.add hy) (fun r x _ hx => ?_) hZ
    ext p q
    have hqp : star (x q p) = x p q := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hx.eq p) q
    simp [Matrix.conjTranspose_apply, Complex.real_smul, star_mul', hqp]
  have hAddHerm (D : Matter) : (D + Dᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hSubIHerm (D : Matter) : (Complex.I • (D - Dᴴ)).IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_I, map_sub, Complex.conj_conj]
    ring
  refine hSup _ _ (hSup _ _ (hSup _ _ (hSup _ _ (fun _ h => hermOperatorKernelSpan_isHermitian ctx h)
    (hSpanHerm _ ?_)) (hSpanHerm _ ?_)) (hSpanHerm _ ?_)) (hSpanHerm _ ?_) F hF
  · rintro _ ⟨M, rfl⟩; exact hAddHerm _
  · rintro _ ⟨M, rfl⟩; exact hSubIHerm _
  · rintro _ ⟨p, rfl⟩; exact hAddHerm _
  · rintro _ ⟨p, rfl⟩; exact hSubIHerm _

/-- **EXACT ZERO-MARGIN PRIMAL-TO-DUAL DOUBLE SUPPORT-FACE EXTRACTION:**
Constructs the canonical spectral support projectors `P = supp(ω)` and `R = supp(ω^{Γ_B})`
unconditionally for ANY `ctx : QuantumContext B` (faithful OR singular `ω`, faithful OR singular
`ω^{Γ_B}`!) and proves that zero-margin primal nonnegativity on the double support face yields
a compressed dual certificate in `doubleFaceDualCone P R (fullPrepAnnihilator ctx f Ktilde)`! -/
theorem doubleFaceDualCone_of_doubleFace_primal_nonneg (ctx : QuantumContext B)
    (f : Label B → ℂ) (Ktilde : Matter)
    (hKtcomm : Commute Ktilde ctx.ω.matrix)
    (hCmp : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    ∃ (P R : Matter),
      P.IsHermitian ∧ P * P = P ∧ P * ctx.ω.matrix * P = ctx.ω.matrix ∧
      R.IsHermitian ∧ R * R = R ∧
      R * Classification.partialTranspose ctx.ω.matrix * R =
        Classification.partialTranspose ctx.ω.matrix ∧
      ∀ (Q : Matter), Q.IsHermitian →
        (∀ σ : Matter, σ.PosSemidef → (Classification.partialTranspose σ).PosSemidef →
          P * σ * P = σ →
          R * Classification.partialTranspose σ * R = Classification.partialTranspose σ →
          (∀ F ∈ fullPrepAnnihilator ctx f Ktilde, (F * σ).trace.re = 0) →
          0 ≤ (Q * σ).trace.re) →
        Q ∈ doubleFaceDualCone P R (fullPrepAnnihilator ctx f Ktilde) := by
  have hωNe : ctx.ω.matrix ≠ 0 := by
    intro h0
    have hTr := ctx.ω.trace_one
    rw [h0, Matrix.trace_zero] at hTr
    exact zero_ne_one hTr
  have hωPT : (Classification.partialTranspose ctx.ω.matrix).PosSemidef :=
    Classification.separable_partialTranspose_positive ctx.ω.matrix ctx.hSep
  have hωPTNe : Classification.partialTranspose ctx.ω.matrix ≠ 0 := by
    intro h0
    have hTr : (Classification.partialTranspose ctx.ω.matrix).trace = ctx.ω.matrix.trace := by
      simp [Matrix.trace, Matrix.diag_apply, Classification.partialTranspose]
    rw [h0, Matrix.trace_zero, ctx.ω.trace_one] at hTr
    exact zero_ne_one hTr
  obtain ⟨P, c_ω, hPh, hP2, hPω, hcω, hLowω⟩ :=
    exists_support_proj_strict_lower_bound ctx.ω.matrix ctx.ω.positive hωNe
  obtain ⟨R, c_Γ, hRh, hR2, hRω, hcΓ, hLowΓ⟩ :=
    exists_support_proj_strict_lower_bound (Classification.partialTranspose ctx.ω.matrix) hωPT hωPTNe
  have hLω : ∀ F ∈ fullPrepAnnihilator ctx f Ktilde, (F * ctx.ω.matrix).trace.re = 0 := by
    intro F hF
    rw [fullPrepAnnihilator_trace_zero ctx f Ktilde hKtcomm hCmp hF, Complex.zero_re]
  refine ⟨P, R, hPh, hP2, hPω, hRh, hR2, hRω, fun Q hQh hPrimal => ?_⟩
  exact (mem_doubleFaceDualCone_iff_forall_feasible_nonneg ctx.ω.matrix P R c_ω c_Γ
    hPh hP2 hPω hcω hLowω hRh hR2 hRω hcΓ hLowΓ (fullPrepAnnihilator ctx f Ktilde)
    hLω (fun F hF => fullPrepAnnihilator_isHermitian ctx f Ktilde hF) Q hQh).mpr hPrimal

/-- **MASTER UNIFIED PRIMAL DOUBLE-FACE OR CONGRUENCE SPECTRAL CONSUMER (`V2.V.ROWS.Q.2.IGGI_A`):**
Automatically constructs `P = supp(ω)`, `R = supp(ω^{Γ_B})` via
`doubleFaceDualCone_of_doubleFace_primal_nonneg` and discharges `¬ thresholdCompatible .pos
(entanglementSignal m) (1 / 100) (1 / 1000)` whenever each reached comparison `(f, Ktilde)`
satisfies EITHER:
- **(Exit DF-Primal):** Zero-margin primal nonnegativity on the canonical double support face
  (`∀ feasible double-face PPT σ, 0 ≤ Tr(shiftedPTPullback ctx v z * σ).re`), OR
- **(Exit CS):** Exact arbitrary-size congruence spectral criterion on `D_v + β_v H_sec`! -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_primal_or_spectral
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hPrimalOrSpectral : ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
      (∀ i, f i = 1 ∨ f i = -1) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
      ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
      ∀ s : ℂ, (s = 1 ∨ s = -1) →
        -- Exit DF-Primal: holds on canonical support projectors `(P, R)` with `P ω P = ω`, `R ω^Γ R = ω^Γ`
        (∀ P R : Matter,
          P.IsHermitian → P * P = P → P * ctx.ω.matrix * P = ctx.ω.matrix →
          R.IsHermitian → R * R = R →
          R * Classification.partialTranspose ctx.ω.matrix * R =
            Classification.partialTranspose ctx.ω.matrix →
          ∀ z : Label (Fin rest) → ℂ,
            (∀ i : Label (Fin rest), f i ≠ s → z i = 0) →
            (∑ i : Label (Fin rest), star (z i) * z i = 1) →
            ∀ σ : Matter, σ.PosSemidef → (Classification.partialTranspose σ).PosSemidef →
              P * σ * P = σ →
              R * Classification.partialTranspose σ * R = Classification.partialTranspose σ →
              (∀ F ∈ fullPrepAnnihilator ctx f Ktilde, (F * σ).trace.re = 0) →
              0 ≤ (shiftedPTPullback ctx v z * σ).trace.re) ∨
        -- Exit CS: Exact arbitrary-size congruence spectral criterion on `D_v + β_v H_sec`
        ((∀ i : {i : Label (Fin rest) // f i = s}, 0 ≤ shiftedPencilDiag ctx v i.1) ∧
         (∀ i j : {i : Label (Fin rest) // f i = s},
           shiftedPencilDiag ctx v i.1 = 0 →
           (shiftedPencilBeta ctx H v : ℂ) * H i.1 j.1 = 0) ∧
         (∀ k : {i : Label (Fin rest) // f i = s},
           0 ≤ 1 + shiftedPencilBeta ctx H v *
             (congruenceNormalizedH_isHermitian
               (fun i : {i : Label (Fin rest) // f i = s} => shiftedPencilDiag ctx v i.1)
               (hH.submatrix Subtype.val)).eigenvalues k))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r2_iggi_cross_not_gie_of_doubleFace_spectral
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  intro f Ktilde hf hKth hKtsq hKtcomm hCmp hDecouple v hv s hs
  rcases hPrimalOrSpectral f Ktilde hf hKth hKtsq hKtcomm hCmp hDecouple v hv s hs with hPr | hSpec
  · left
    obtain ⟨P, R, hPh, hP2, hPω, hRh, hR2, hRω, hLift⟩ :=
      doubleFaceDualCone_of_doubleFace_primal_nonneg ctx f Ktilde hKtcomm hCmp
    intro z hzSupp hzUnit
    refine ⟨P, R, hPh, hPω, hRh, hRω,
      hLift (shiftedPTPullback ctx v z) (shiftedPTPullback_isHermitian ctx v z)
        (hPr P R hPh hP2 hPω hRh hR2 hRω z hzSupp hzUnit)⟩
  · exact Or.inr hSpec

end CongruenceSpectralReturn

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
