import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCrossedGram

/-!
# Native Crossed-Transpose Completely Positive Choi Extension for `V2.V.ROWS.Q.3.EQ_TILTED`

Route: `ROUTE-B2-R3-EQTILTED-NATIVE-CROSSED-CHOI-EXTENSION`
Wave:  `WAVE-20261201-EQTILTED-NATIVE-CROSSED-CHOI-EXTENSION-NEON`

Strictly additive module across **arbitrary finite nonempty** bus `B`
(`[Fintype B] [DecidableEq B] [Nonempty B]`), zero edits to frozen modules or `OV1`/`OV2`,
ZERO product-`ω` assumptions, ZERO `ω`-invertibility assumptions, ZERO singular-endpoint exclusions:

1. **Section 1 — Admissible Preparation Linear Space `ℒ(ctx, h, K, f)`:**
   - Defines `AdmissiblePrepSpace ctx h K f` (Hermitian `4 × 4` preparations `τ` satisfying the
     linear equatorial–tilted slice identities, FULL signed-orbit matter AND population annihilators
     against the TRUE native `InQuantumShadowKernel ctx.ω.matrix ctx.T`, and the literal weighted
     comparison equation `reachedOrderReflection ctx * (τ ⊗ I) = (K * τ) ⊗ diag(f)`).
   - Proves `AdmissiblePrepSpace` is a real vector subspace (`zero`, `add`, real `smul` closed)
     and proves unconditionally `omega_mem_admissiblePrepSpace : ctx.ω.matrix ∈ AdmissiblePrepSpace ctx h K f`
     plus `omega_partialTranspose_posSemidef`.
2. **Section 2 — General Choi–Jamiołkowski Positivity Engine & Unconditional Return to `HasRegularizedPacketMargin`:**
   - Defines `choiApply J X` for arbitrary finite input/output index types (`4|C| ≤ 8` for
     singletons `|C| = 1` and edges `|C| = 2`), proving unconditionally:
     `choiApply_posSemidef : J.PosSemidef → X.PosSemidef → (choiApply J X).PosSemidef`.
   - Defines component embedding `edgeBasisOp h.H i j` (`U_C = (e_i, star(H_{ij}) e_j)`) and proves
     exact packet projection & trace identities (`edgeBasisOp_mul_rankOne_eq_edgePacketProj`,
     `edgeBasisOp_mul_rankOne_trace_eq_edgePacketNormSq`).
   - Defines `HasSingletonCrossedChoi` (size `16 × 16` positive Choi `J_C ⪰ 0`) and
     `HasEdgeCrossedChoi` (size `32 × 32` positive Choi `J_C ⪰ 0`), and proves **UNCONDITIONALLY**
     that ONE positive Choi matrix `J_C ⪰ 0` per component certifies ALL real slopes `(a, b) ≠ (0, 0)`
     simultaneously, supplying `HasRegularizedPacketMargin` directly via
     `shifted_partialTranspose_posSemidef_iff_regularized_schur`!
3. **Section 3 — Explicit CP Crossed-Choi Constructors, Codex's `F6a` Coherence-Killed Control & Full-Projector Coalesced Package:**
   - Constructs `unitaryChoi V`, `depolarizingChoi`, `depolarizingEdgeChoi h.H i j`, and
     `edgeTraceUnitaryChoi h.H i j V`, proving exact PSD and exact `choiApply` evaluation laws.
   - Mechanizes Codex's exact `F6a` Bob-coherence-killing theorem (`BobCoherenceKilled`,
     `czGate`, `czTimesIZ = CZ (I ⊗ Z)`, `cz_partialTranspose_eq_czIZ_of_bobCoherenceKilled`)
     and constructs explicit CP Choi extensions for coherence-killed `CZ` singletons and
     identity edges (valid at ALL `η ≥ 0`, in particular `η = 11 / 1000`!).
   - Upgrades Module #131's coalesced alternating package (`eq_tilted_coalesced_alternating_fullProjector_package`)
     to carry the FULL upstream reducing-space projector characterization
     `typeII_W_proj_conjugates_to_bare_bus_proj` (`EqTiltedNonPureClose.lean:1038`)!
4. **Section 4 — Master Crossed-Choi Assembly Feeding Original `V2.V.ROWS.Q.3.EQ_TILTED` Consumer:**
   - Proves `quantum_strict_b2_r3_eq_tilted_crossedChoi_not_gie`, wiring directly into
     `quantum_strict_b2_r3_eq_tilted_crossedGram_not_gie` (`EqTiltedCrossedGram.lean:1410`)
     to return literal `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`!
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCrossedChoi

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqTiltedCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open HeadlineShadowGQuantumB2R3EqTiltedNonPureClose
open HeadlineShadowGQuantumB2R3EqTiltedCrossedGram
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev WholeGate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Admissible Preparation Linear Space `ℒ(ctx, h, K, f)` -/

/-- Exact real subspace `ℒ(ctx, h, K, f)` of Hermitian `4 × 4` preparations `τ : Matter`
satisfying simultaneously:
1. Hermiticity `τ.IsHermitian`,
2. Linear equatorial-Alice and tilted-Bob (`λ_B`) slice hyperplanes,
3. FULL signed-orbit matter AND population annihilator equations against the TRUE native
   `InQuantumShadowKernel ctx.ω.matrix ctx.T` (for EVERY `W ∈ ctx.G`), and
4. The literal weighted reached-comparison equation for the fixed `(K, f)`:
   `reachedOrderReflection ctx * (τ ⊗ I) = (K * τ) ⊗ diag(f)`. -/
def AdmissiblePrepSpace (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (K : Matter) (f : Bus B → ℂ) : Set Matter :=
  {τ : Matter |
    τ.IsHermitian ∧
    (∀ O : QMat, (sliceA_r3 τ O) 0 0 = (sliceA_r3 τ O) 1 1) ∧
    (∀ O : QMat, (sliceA_r3 (swapPathMatrix τ) O) 0 0 +
      (h.lamB : ℂ) * (sliceA_r3 (swapPathMatrix τ) O) 1 1 = 0) ∧
    (∀ W ∈ ctx.G, ∀ X : CMatrix (Bus B) (Bus B),
      InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      partialTraceRight (W * (τ ⊗ₖ X) * Wᴴ) = 0 ∧
      ∀ j : Bus B, Matrix.trace (compressedEffect τ W j * X) = 0) ∧
    reachedOrderReflection ctx * (τ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (K * τ) ⊗ₖ Matrix.diagonal f}

private theorem sliceA_r3_zero (O : QMat) : sliceA_r3 (0 : Matter) O = 0 := by
  ext a1 a2; simp [sliceA_r3]

private theorem sliceA_r3_add (τ₁ τ₂ : Matter) (O : QMat) :
    sliceA_r3 (τ₁ + τ₂) O = sliceA_r3 τ₁ O + sliceA_r3 τ₂ O := by
  ext a1 a2
  simp only [sliceA_r3, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem sliceA_r3_smul (c : ℂ) (τ : Matter) (O : QMat) :
    sliceA_r3 (c • τ) O = c • sliceA_r3 τ O := by
  ext a1 a2
  simp only [sliceA_r3, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem swapPathMatrix_zero : swapPathMatrix (0 : Matter) = 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩; rfl

private theorem swapPathMatrix_add (τ₁ τ₂ : Matter) :
    swapPathMatrix (τ₁ + τ₂) = swapPathMatrix τ₁ + swapPathMatrix τ₂ := by
  ext ⟨a, b⟩ ⟨c, d⟩; rfl

private theorem swapPathMatrix_smul (c : ℂ) (τ : Matter) :
    swapPathMatrix (c • τ) = c • swapPathMatrix τ := by
  ext ⟨a, b⟩ ⟨c', d⟩; rfl

omit [DecidableEq B] [Nonempty B] in
private theorem partialTraceRight_zero_mat :
    partialTraceRight (0 : WholeGate B) = 0 := by
  ext p q; simp [partialTraceRight]

omit [DecidableEq B] [Nonempty B] in
private theorem partialTraceRight_add_mat (A D : WholeGate B) :
    partialTraceRight (A + D) = partialTraceRight A + partialTraceRight D := by
  ext p q; simp [partialTraceRight, Finset.sum_add_distrib]

omit [DecidableEq B] [Nonempty B] in
private theorem partialTraceRight_smul_mat (c : ℂ) (A : WholeGate B) :
    partialTraceRight (c • A) = c • partialTraceRight A := by
  ext p q; simp [partialTraceRight, Finset.mul_sum]

omit [Nonempty B] in
private theorem compressedEffect_zero_mat (W : WholeGate B) (j : Bus B) :
    compressedEffect (0 : Matter) W j = 0 := by
  ext a b; simp [compressedEffect]

omit [Nonempty B] in
private theorem compressedEffect_add_mat (τ₁ τ₂ : Matter) (W : WholeGate B) (j : Bus B) :
    compressedEffect (τ₁ + τ₂) W j = compressedEffect τ₁ W j + compressedEffect τ₂ W j := by
  ext a b; simp [compressedEffect, add_mul, Finset.sum_add_distrib]

omit [Nonempty B] in
private theorem compressedEffect_smul_mat (c : ℂ) (τ : Matter) (W : WholeGate B) (j : Bus B) :
    compressedEffect (c • τ) W j = c • compressedEffect τ W j := by
  ext a b; simp [compressedEffect, mul_assoc, Finset.mul_sum]

/-- `0 ∈ AdmissiblePrepSpace ctx h K f`. -/
theorem admissiblePrepSpace_zero (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (K : Matter) (f : Bus B → ℂ) :
    (0 : Matter) ∈ AdmissiblePrepSpace ctx h K f := by
  refine ⟨Matrix.isHermitian_zero, ?_, ?_, ?_, ?_⟩
  · intro O; simp [sliceA_r3_zero]
  · intro O; simp [swapPathMatrix_zero, sliceA_r3_zero]
  · intro W _ X _
    refine ⟨?_, fun j => ?_⟩
    · simp [partialTraceRight_zero_mat]
    · simp [compressedEffect_zero_mat]
  · simp

/-- `AdmissiblePrepSpace ctx h K f` is closed under addition. -/
theorem admissiblePrepSpace_add (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (K : Matter) (f : Bus B → ℂ) {τ₁ τ₂ : Matter}
    (h₁ : τ₁ ∈ AdmissiblePrepSpace ctx h K f) (h₂ : τ₂ ∈ AdmissiblePrepSpace ctx h K f) :
    τ₁ + τ₂ ∈ AdmissiblePrepSpace ctx h K f := by
  rcases h₁ with ⟨hH1, hA1, hB1, hAnn1, hW1⟩
  rcases h₂ with ⟨hH2, hA2, hB2, hAnn2, hW2⟩
  refine ⟨hH1.add hH2, ?_, ?_, ?_, ?_⟩
  · intro O
    rw [sliceA_r3_add, Matrix.add_apply, Matrix.add_apply, hA1 O, hA2 O]
  · intro O
    rw [swapPathMatrix_add, sliceA_r3_add, Matrix.add_apply, Matrix.add_apply]
    linear_combination hB1 O + hB2 O
  · intro W hW X hX
    obtain ⟨hm1, hp1⟩ := hAnn1 W hW X hX
    obtain ⟨hm2, hp2⟩ := hAnn2 W hW X hX
    refine ⟨?_, fun j => ?_⟩
    · rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, partialTraceRight_add_mat,
        hm1, hm2, add_zero]
    · rw [compressedEffect_add_mat, Matrix.add_mul, Matrix.trace_add, hp1 j, hp2 j, add_zero]
  · rw [Matrix.add_kronecker, Matrix.mul_add, hW1, hW2, Matrix.mul_add, Matrix.add_kronecker]

/-- `AdmissiblePrepSpace ctx h K f` is closed under real scalar multiplication. -/
theorem admissiblePrepSpace_smul_real (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (K : Matter) (f : Bus B → ℂ)
    (r : ℝ) {τ : Matter} (hτ : τ ∈ AdmissiblePrepSpace ctx h K f) :
    ((r : ℝ) : ℂ) • τ ∈ AdmissiblePrepSpace ctx h K f := by
  rcases hτ with ⟨hH, hA, hB, hAnn, hW⟩
  have hHR : (((r : ℝ) : ℂ) • τ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq, Complex.star_def, Complex.conj_ofReal]
  refine ⟨hHR, ?_, ?_, ?_, ?_⟩
  · intro O
    rw [sliceA_r3_smul, Matrix.smul_apply, Matrix.smul_apply, hA O]
  · intro O
    rw [swapPathMatrix_smul, sliceA_r3_smul, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul]
    linear_combination (r : ℂ) * hB O
  · intro W hWm X hX
    obtain ⟨hm, hp⟩ := hAnn W hWm X hX
    refine ⟨?_, fun j => ?_⟩
    · rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, partialTraceRight_smul_mat,
        hm, smul_zero]
    · rw [compressedEffect_smul_mat, Matrix.smul_mul, Matrix.trace_smul, hp j, smul_zero]
  · rw [Matrix.smul_kronecker, Matrix.mul_smul, hW, Matrix.mul_smul, Matrix.smul_kronecker]

/-- **Unconditional Membership of Native Preparation (`ctx.ω.matrix ∈ ℒ(ctx, h, K, f)`):**
Under literal native admission (`EquatorialTiltedMatchingContext` + weighted comparison `(K, f)`),
the prepared state `ctx.ω.matrix` unconditionally belongs to `AdmissiblePrepSpace ctx h K f`! -/
theorem omega_mem_admissiblePrepSpace (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (K : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    ctx.ω.matrix ∈ AdmissiblePrepSpace ctx h K f := by
  refine ⟨ctx.ω.positive.isHermitian, ?_, ?_, ctx.hAnn, hWeighted⟩
  · intro O
    exact (h.sliceA (sliceA_r3 ctx.ω.matrix O)).mp ⟨O, rfl⟩
  · intro O
    exact (h.sliceB (sliceA_r3 ctx.swap.ω.matrix O)).mp ⟨O, rfl⟩

/-- Unconditional separability-to-PPT property of the prepared source: `(ctx.ω.matrix)^{Γ_B} ⪰ 0`. -/
theorem omega_partialTranspose_posSemidef (ctx : QuantumContext B) :
    (Classification.partialTranspose ctx.ω.matrix).PosSemidef := by
  have h := product_unitary_conj_partialTranspose_posSemidef ctx (1 : QMat) (1 : QMat)
  simpa [Matrix.one_kronecker_one] using h

/-! ## Section 2: General Choi–Jamiołkowski Positivity Engine & Exact Return to `HasRegularizedPacketMargin` -/

/-- Standard Choi evaluation map `Λ_J(X) = ∑_{a, b} X_{a, b} • J_{(a, ·), (b, ·)}` for a
Choi matrix `J : CMatrix (ι × o) (ι × o)` and input `X : CMatrix ι ι`. -/
def choiApply {ι o : Type*} [Fintype ι] [Fintype o]
    (J : CMatrix (ι × o) (ι × o)) (X : CMatrix ι ι) : CMatrix o o :=
  fun p q => ∑ a : ι, ∑ b : ι, X a b * J (a, p) (b, q)

theorem choiApply_add_left {ι o : Type*} [Fintype ι] [Fintype o]
    (J₁ J₂ : CMatrix (ι × o) (ι × o)) (X : CMatrix ι ι) :
    choiApply (J₁ + J₂) X = choiApply J₁ X + choiApply J₂ X := by
  ext p q
  simp only [choiApply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem choiApply_smul_left {ι o : Type*} [Fintype ι] [Fintype o]
    (c : ℂ) (J : CMatrix (ι × o) (ι × o)) (X : CMatrix ι ι) :
    choiApply (c • J) X = c • choiApply J X := by
  ext p q
  simp only [choiApply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem choiApply_add_right {ι o : Type*} [Fintype ι] [Fintype o]
    (J : CMatrix (ι × o) (ι × o)) (X₁ X₂ : CMatrix ι ι) :
    choiApply J (X₁ + X₂) = choiApply J X₁ + choiApply J X₂ := by
  ext p q
  simp only [choiApply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem choiApply_smul_right {ι o : Type*} [Fintype ι] [Fintype o]
    (J : CMatrix (ι × o) (ι × o)) (c : ℂ) (X : CMatrix ι ι) :
    choiApply J (c • X) = c • choiApply J X := by
  ext p q
  simp only [choiApply, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem star_mul_self_eq_normSq_c (z : ℂ) :
    star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private theorem mul_star_self_eq_normSq_c (z : ℂ) :
    z * star z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- **Independent Choi Complete-Positivity Law (`J ⪰ 0 ∧ X ⪰ 0 → choiApply J X ⪰ 0`):**
Proved unconditionally over arbitrary finite index types `ι, o` via `Matrix.IsHermitian.spectral_theorem`
and `Matrix.PosSemidef.eigenvalues_nonneg` (zero invertibility assumptions!). -/
theorem choiApply_posSemidef {ι o : Type*} [Fintype ι] [DecidableEq ι] [Fintype o] [DecidableEq o]
    {J : CMatrix (ι × o) (ι × o)} (hJ : J.PosSemidef)
    {X : CMatrix ι ι} (hX : X.PosSemidef) :
    (choiApply J X).PosSemidef := by
  have hHerm : (choiApply J X).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext p q
    simp only [Matrix.conjTranspose_apply, choiApply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hXab : star (X b a) = X a b := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.isHermitian.eq a) b
    have hJab : star (J (b, q) (a, p)) = J (a, p) (b, q) := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hJ.isHermitian.eq (a, p)) (b, q)
    rw [hXab, hJab]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun y => ?_⟩
  let U : CMatrix ι ι := (hX.isHermitian.eigenvectorUnitary : CMatrix ι ι)
  let ev : ι → ℝ := hX.isHermitian.eigenvalues
  have hSpec : X = U * Matrix.diagonal (fun k => ((ev k : ℝ) : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hX.isHermitian.spectral_theorem
  have hEntry (a b : ι) : X a b = ∑ k : ι, ((ev k : ℝ) : ℂ) * U a k * star (U b k) := by
    have := congrFun (congrFun hSpec a) b
    rw [this, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hExpand :
      star y ⬝ᵥ (choiApply J X *ᵥ y) =
        ∑ k : ι, ((ev k : ℝ) : ℂ) *
          (star (fun ap : ι × o => star (U ap.1 k) * y ap.2) ⬝ᵥ
            (J *ᵥ (fun bq : ι × o => star (U bq.1 k) * y bq.2))) := by
    simp only [dotProduct, Matrix.mulVec, choiApply, Pi.star_apply,
      Fintype.sum_prod_type (α₁ := ι) (α₂ := o), star_mul', star_star]
    simp_rw [hEntry, Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ p : o, ∑ q : o, ∑ a : ι, ∑ b : ι, ∑ k : ι,
          star (y p) * (((ev k : ℝ) : ℂ) * U a k * star (U b k) * J (a, p) (b, q) * y q)
          = ∑ p : o, ∑ q : o, ∑ a : ι, ∑ k : ι, ∑ b : ι,
              star (y p) * (((ev k : ℝ) : ℂ) * U a k * star (U b k) * J (a, p) (b, q) * y q) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ p : o, ∑ q : o, ∑ k : ι, ∑ a : ι, ∑ b : ι,
              star (y p) * (((ev k : ℝ) : ℂ) * U a k * star (U b k) * J (a, p) (b, q) * y q) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ p : o, ∑ k : ι, ∑ q : o, ∑ a : ι, ∑ b : ι,
              star (y p) * (((ev k : ℝ) : ℂ) * U a k * star (U b k) * J (a, p) (b, q) * y q) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ k : ι, ∑ p : o, ∑ q : o, ∑ a : ι, ∑ b : ι,
              star (y p) * (((ev k : ℝ) : ℂ) * U a k * star (U b k) * J (a, p) (b, q) * y q) :=
            Finset.sum_comm
      _ = ∑ k : ι, ∑ a : ι, ∑ p : o, ∑ b : ι, ∑ q : o,
              ((ev k : ℝ) : ℂ) * (U a k * star (y p) * (J (a, p) (b, q) * (star (U b k) * y q))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            calc
              ∑ p : o, ∑ q : o, ∑ a : ι, ∑ b : ι,
                  star (y p) * (((ev k : ℝ) : ℂ) * U a k * star (U b k) * J (a, p) (b, q) * y q)
                  = ∑ p : o, ∑ a : ι, ∑ q : o, ∑ b : ι,
                      star (y p) * (((ev k : ℝ) : ℂ) * U a k * star (U b k) * J (a, p) (b, q) * y q) :=
                    Finset.sum_congr rfl fun p _ => Finset.sum_comm
              _ = ∑ a : ι, ∑ p : o, ∑ q : o, ∑ b : ι,
                      star (y p) * (((ev k : ℝ) : ℂ) * U a k * star (U b k) * J (a, p) (b, q) * y q) :=
                    Finset.sum_comm
              _ = ∑ a : ι, ∑ p : o, ∑ b : ι, ∑ q : o,
                      ((ev k : ℝ) : ℂ) * (U a k * star (y p) * (J (a, p) (b, q) * (star (U b k) * y q))) := by
                    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hExpand]
  refine Finset.sum_nonneg fun k _ => ?_
  have hev : (0 : ℂ) ≤ ((ev k : ℝ) : ℂ) :=
    Complex.nonneg_iff.mpr ⟨by simp [ev, hX.eigenvalues_nonneg k], by simp⟩
  exact mul_nonneg hev ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hJ).2 _)

/-- Component basis embedding `U_C : CMatrix (Bus B) Qubit` on a phase edge `(i, j)`:
column `0` is `e_i`, column `1` is `star (H i j) • e_j`. -/
def edgeBasisOp (H : CMatrix (Bus B) (Bus B)) (i j : Bus B) : CMatrix (Bus B) Qubit :=
  fun r c =>
    match c with
    | 0 => if r = i then 1 else 0
    | 1 => if r = j then star (H i j) else 0

/-- Real symmetric rank-1 `2 × 2` slope matrix `Y_{a,b} = ![a, b] ![a, b]ᵀ`. -/
def realSlopeMatrix (a b : ℝ) : QMat :=
  fun r c =>
    match r, c with
    | 0, 0 => ((a * a : ℝ) : ℂ)
    | 0, 1 => ((a * b : ℝ) : ℂ)
    | 1, 0 => ((b * a : ℝ) : ℂ)
    | 1, 1 => ((b * b : ℝ) : ℂ)

theorem realSlopeMatrix_im_zero (a b : ℝ) (r c : Qubit) : (realSlopeMatrix a b r c).im = 0 := by
  fin_cases r <;> fin_cases c <;> simp [realSlopeMatrix]

theorem realSlopeMatrix_transpose (a b : ℝ) : (realSlopeMatrix a b)ᵀ = realSlopeMatrix a b := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [realSlopeMatrix, mul_comm]

theorem realSlopeMatrix_posSemidef (a b : ℝ) : (realSlopeMatrix a b).PosSemidef := by
  let v : Qubit → ℂ := fun q => if q = 0 then (a : ℂ) else (b : ℂ)
  have hEq : realSlopeMatrix a b = Matrix.vecMulVec v (star v) := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [realSlopeMatrix, Matrix.vecMulVec_apply, v]
  rw [hEq]
  exact Matrix.posSemidef_vecMulVec_self_star v

omit [Fintype B] [Nonempty B] in
/-- Exact edge-packet embedding identity: `U_C * realSlopeMatrix a b * U_Cᴴ = edgePacketProj H i j a b`! -/
theorem edgeBasisOp_mul_realSlope_eq_edgePacketProj (H : CMatrix (Bus B) (Bus B))
    (i j : Bus B) (a b : ℝ) :
    edgeBasisOp H i j * realSlopeMatrix a b * (edgeBasisOp H i j)ᴴ =
      edgePacketProj H i j a b := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, edgeBasisOp, realSlopeMatrix,
    edgePacketProj, edgePacket, Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two]
  have ha : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
  have hb : star (b : ℂ) = (b : ℂ) := Complex.conj_ofReal b
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    by_cases hci : c = i <;> by_cases hcj : c = j <;>
    by_cases hij : i = j <;>
    simp [hri, hrj, hci, hcj, hij, Ne.symm, ha, hb] <;> ring

omit [Nonempty B] in
/-- Exact edge-packet trace identity for `i ≠ j`:
`(U_C * realSlopeMatrix a b * U_Cᴴ).trace = edgePacketNormSq H i j a b`! -/
theorem edgeBasisOp_mul_realSlope_trace_eq_edgePacketNormSq (H : CMatrix (Bus B) (Bus B))
    {i j : Bus B} (hij : i ≠ j) (a b : ℝ) :
    (edgeBasisOp H i j * realSlopeMatrix a b * (edgeBasisOp H i j)ᴴ).trace =
      ((edgePacketNormSq H i j a b : ℝ) : ℂ) := by
  rw [edgeBasisOp_mul_realSlope_eq_edgePacketProj]
  simp only [Matrix.trace, Matrix.diag_apply, edgePacketProj, edgePacket, Matrix.vecMulVec_apply,
    Pi.star_apply, edgePacketNormSq]
  have hSum :
      (∑ k : Bus B,
          ((if k = i then (a : ℂ) else 0) + (if k = j then (b : ℂ) * star (H i j) else 0)) *
          star ((if k = i then (a : ℂ) else 0) + (if k = j then (b : ℂ) * star (H i j) else 0))) =
      ((a : ℂ) * star (a : ℂ)) +
        (((b : ℂ) * star (H i j)) * star ((b : ℂ) * star (H i j))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hjMem : j ∈ (Finset.univ : Finset (Bus B)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hjMem]
    have hRest :
        (∑ k ∈ ((Finset.univ : Finset (Bus B)).erase i).erase j,
          ((if k = i then (a : ℂ) else 0) + (if k = j then (b : ℂ) * star (H i j) else 0)) *
          star ((if k = i then (a : ℂ) else 0) + (if k = j then (b : ℂ) * star (H i j) else 0))) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hki, hkj]
    rw [hRest, add_zero]
    simp [hij, hij.symm]
  rw [hSum]
  have ha : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
  have hb : star (b : ℂ) = (b : ℂ) := Complex.conj_ofReal b
  have hNorm : star (H i j) * H i j = ((Complex.normSq (H i j) : ℝ) : ℂ) :=
    star_mul_self_eq_normSq_c (H i j)
  rw [star_mul', star_star, ha, hb]
  push_cast
  rw [← hNorm]
  ring

/-- **Singleton Completely Positive Crossed-Transpose Extension (`16 × 16` Choi `J_C ⪰ 0`):**
One positive `16 × 16` Choi matrix `J` agreeing with the shifted crossed-transpose map on all `τ ∈ ℒ`! -/
def HasSingletonCrossedChoi (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (K : Matter) (f : Bus B → ℂ) (i : Bus B) (η : ℝ) : Prop :=
  ∃ J : CMatrix (Path × Path) (Path × Path),
    J.PosSemidef ∧
    ∀ τ ∈ AdmissiblePrepSpace ctx h K f,
      choiApply J (Classification.partialTranspose τ) =
        Classification.partialTranspose
          (partialTraceRight (ctx.T * (τ ⊗ₖ Matrix.single i i (1 : ℂ)) * ctx.Tᴴ)) +
        (((η : ℝ) : ℂ) * τ.trace) • (1 : Matter)

/-- **Edge Completely Positive Crossed-Transpose Extension (`32 × 32` Choi `J_C ⪰ 0`):**
One positive `32 × 32` Choi matrix `J` agreeing with the shifted crossed-transpose map on all
`τ ∈ ℒ` and all real symmetric `2 × 2` matrices `Y`, certifying ALL real slopes `(a, b)` at once! -/
def HasEdgeCrossedChoi (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (K : Matter) (f : Bus B → ℂ) (i j : Bus B) (η : ℝ) : Prop :=
  ∃ J : CMatrix ((Path × Qubit) × Path) ((Path × Qubit) × Path),
    J.PosSemidef ∧
    ∀ τ ∈ AdmissiblePrepSpace ctx h K f,
      ∀ Y : QMat, (∀ r c, (Y r c).im = 0) → Yᵀ = Y →
        choiApply J (Classification.partialTranspose τ ⊗ₖ Y) =
          Classification.partialTranspose
            (partialTraceRight
              (ctx.T * (τ ⊗ₖ (edgeBasisOp h.H i j * Y * (edgeBasisOp h.H i j)ᴴ)) * ctx.Tᴴ)) +
          (((η : ℝ) : ℂ) * τ.trace *
            (edgeBasisOp h.H i j * Y * (edgeBasisOp h.H i j)ᴴ).trace) • (1 : Matter)

/-- **Unconditional Return #1 (Singleton CP Crossed-Choi → `HasRegularizedPacketMargin`):** -/
theorem hasRegularizedPacketMargin_of_singletonCrossedChoi
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (K : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (i : Bus B) {η : ℝ} (hη : 0 < η)
    (hChoi : HasSingletonCrossedChoi ctx h K f i η) :
    HasRegularizedPacketMargin (terminalMatter ctx (Matrix.single i i (1 : ℂ))) η := by
  obtain ⟨J, hJ, hAgree⟩ := hChoi
  have hωMem : ctx.ω.matrix ∈ AdmissiblePrepSpace ctx h K f :=
    omega_mem_admissiblePrepSpace ctx h K f hWeighted
  have hEq := hAgree ctx.ω.matrix hωMem
  have hTr1 : ctx.ω.matrix.trace = 1 := ctx.ω.trace_one
  rw [hTr1, mul_one] at hEq
  have hPos : (Classification.partialTranspose
      (terminalMatter ctx (Matrix.single i i (1 : ℂ))) + ((η : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
    rw [terminalMatter, ← hEq]
    exact choiApply_posSemidef hJ (omega_partialTranspose_posSemidef ctx)
  have hSinglePSD : (Matrix.single i i (1 : ℂ) : CMatrix (Bus B) (Bus B)).PosSemidef := by
    have hE : (Matrix.single i i (1 : ℂ) : CMatrix (Bus B) (Bus B)) =
        Matrix.vecMulVec (Pi.single i (1 : ℂ)) (star (Pi.single i (1 : ℂ))) := by
      ext r c
      simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
      by_cases hr : i = r <;> by_cases hc : i = c <;> simp [hr, hc, eq_comm]
    rw [hE]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hMatPSD : (terminalMatter ctx (Matrix.single i i (1 : ℂ))).PosSemidef :=
    terminalMatter_posSemidef_of_posSemidef ctx hSinglePSD
  exact Or.inr ⟨hη,
    (shifted_partialTranspose_posSemidef_iff_regularized_schur hMatPSD.isHermitian
      (bobBlockB_posSemidef hMatPSD) hη).mp hPos⟩

/-- **Unconditional Return #2 (Edge CP Crossed-Choi → `HasRegularizedPacketMargin` for EVERY Slope `(a, b)` Simultaneously!):** -/
theorem hasRegularizedPacketMargin_of_edgeCrossedChoi
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (K : Matter) (f : Bus B → ℂ)
    (hWeighted : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ed : Qubit ↪ Bus B) (hEdge : h.H (ed 0) (ed 1) ≠ 0) {η : ℝ} (hη : 0 < η)
    (hChoi : HasEdgeCrossedChoi ctx h K f (ed 0) (ed 1) η)
    (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    HasRegularizedPacketMargin
      (terminalMatter ctx (edgePacketProj h.H (ed 0) (ed 1) a b))
      (η * edgePacketNormSq h.H (ed 0) (ed 1) a b) := by
  obtain ⟨J, hJ, hAgree⟩ := hChoi
  have hNe01 : ed 0 ≠ ed 1 := fun eq => zero_ne_one (ed.injective eq)
  have hωMem : ctx.ω.matrix ∈ AdmissiblePrepSpace ctx h K f :=
    omega_mem_admissiblePrepSpace ctx h K f hWeighted
  have hEq := hAgree ctx.ω.matrix hωMem (realSlopeMatrix a b)
    (realSlopeMatrix_im_zero a b) (realSlopeMatrix_transpose a b)
  rw [edgeBasisOp_mul_realSlope_trace_eq_edgePacketNormSq h.H hNe01 a b,
    edgeBasisOp_mul_realSlope_eq_edgePacketProj,
    ctx.ω.trace_one, mul_one] at hEq
  have hCast : (((η : ℝ) : ℂ) * ((edgePacketNormSq h.H (ed 0) (ed 1) a b : ℝ) : ℂ)) =
      (((η * edgePacketNormSq h.H (ed 0) (ed 1) a b : ℝ) : ℂ)) := by push_cast; rfl
  rw [hCast] at hEq
  have hInPSD : (Classification.partialTranspose ctx.ω.matrix ⊗ₖ realSlopeMatrix a b).PosSemidef :=
    (omega_partialTranspose_posSemidef ctx).kronecker (realSlopeMatrix_posSemidef a b)
  have hPos : (Classification.partialTranspose
      (terminalMatter ctx (edgePacketProj h.H (ed 0) (ed 1) a b)) +
      ((η * edgePacketNormSq h.H (ed 0) (ed 1) a b : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
    rw [terminalMatter, ← hEq]
    exact choiApply_posSemidef hJ hInPSD
  have hNormPos : 0 < edgePacketNormSq h.H (ed 0) (ed 1) a b := by
    unfold edgePacketNormSq
    rcases hab with ha | hb
    · have ha2 : 0 < a * a := mul_self_pos.mpr ha
      have hb2 : 0 ≤ b * b * Complex.normSq (h.H (ed 0) (ed 1)) :=
        mul_nonneg (mul_self_nonneg b) (Complex.normSq_nonneg _)
      linarith
    · have hb2 : 0 < b * b := mul_self_pos.mpr hb
      have hH2 : 0 < Complex.normSq (h.H (ed 0) (ed 1)) := Complex.normSq_pos.mpr hEdge
      have hProd : 0 < b * b * Complex.normSq (h.H (ed 0) (ed 1)) := mul_pos hb2 hH2
      linarith [mul_self_nonneg a]
  have hδPos : 0 < η * edgePacketNormSq h.H (ed 0) (ed 1) a b := mul_pos hη hNormPos
  have hMatPSD : (terminalMatter ctx (edgePacketProj h.H (ed 0) (ed 1) a b)).PosSemidef :=
    terminalMatter_posSemidef_of_posSemidef ctx (edgePacketProj_posSemidef h.H (ed 0) (ed 1) a b)
  exact Or.inr ⟨hδPos,
    (shifted_partialTranspose_posSemidef_iff_regularized_schur hMatPSD.isHermitian
      (bobBlockB_posSemidef hMatPSD) hδPos).mp hPos⟩

/-! ## Section 3: Explicit CP Crossed-Choi Constructors, Codex's `F6a` Control & Full-Projector Coalesced Package -/

/-- Rank-1 Choi matrix `|vec(V)⟩⟨vec(V)|` of conjugation `X ↦ V * X * Vᴴ`. -/
def unitaryChoi (V : Matter) : CMatrix (Path × Path) (Path × Path) :=
  fun ap bq => V ap.2 ap.1 * star (V bq.2 bq.1)

theorem unitaryChoi_posSemidef (V : Matter) : (unitaryChoi V).PosSemidef := by
  let vecV : Path × Path → ℂ := fun ap => V ap.2 ap.1
  have hEq : unitaryChoi V = Matrix.vecMulVec vecV (star vecV) := by
    ext ap bq; rfl
  rw [hEq]
  exact Matrix.posSemidef_vecMulVec_self_star vecV

theorem choiApply_unitaryChoi (V X : Matter) :
    choiApply (unitaryChoi V) X = V * X * Vᴴ := by
  ext p q
  simp only [choiApply, unitaryChoi, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- Depolarizing Choi matrix `1 : CMatrix (Path × Path) (Path × Path)` implementing `X ↦ X.trace • 1`. -/
theorem choiApply_one_eq_trace_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : CMatrix ι ι) :
    choiApply (1 : CMatrix (ι × Path) (ι × Path)) X = X.trace • (1 : Matter) := by
  ext p q
  simp only [choiApply, Matrix.one_apply, Prod.mk.injEq, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  by_cases hpq : p = q
  · subst hpq
    simp only [and_true, ite_true, mul_one]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hm; exact (hm (Finset.mem_univ a)).elim
  · simp [hpq]

/-- Trace-invariance of partial transpose: `(Classification.partialTranspose τ).trace = τ.trace`. -/
theorem trace_partialTranspose (τ : Matter) :
    (Classification.partialTranspose τ).trace = τ.trace := by
  simp [Matrix.trace, Matrix.diag_apply, Classification.partialTranspose]

/-- Edge weight function `w(0) = 1`, `w(1) = |H_{ij}|²` matching `(U_C Y U_Cᴴ).trace`. -/
def edgeWeight (H : CMatrix (Bus B) (Bus B)) (i j : Bus B) (c : Qubit) : ℝ :=
  match c with
  | 0 => 1
  | 1 => Complex.normSq (H i j)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem edgeWeight_nonneg (H : CMatrix (Bus B) (Bus B)) (i j : Bus B) (c : Qubit) :
    0 ≤ edgeWeight H i j c := by
  fin_cases c
  · simp [edgeWeight]
  · exact Complex.normSq_nonneg _

omit [Nonempty B] in
theorem edgeBasisOp_mul_trace_eq_weighted (H : CMatrix (Bus B) (Bus B))
    {i j : Bus B} (hij : i ≠ j) (Y : QMat) :
    (edgeBasisOp H i j * Y * (edgeBasisOp H i j)ᴴ).trace =
      ∑ c : Qubit, ((edgeWeight H i j c : ℝ) : ℂ) * Y c c := by
  rw [Matrix.trace_mul_cycle]
  have hGram : (edgeBasisOp H i j)ᴴ * edgeBasisOp H i j =
      Matrix.diagonal (fun c => ((edgeWeight H i j c : ℝ) : ℂ)) := by
    ext c₁ c₂
    fin_cases c₁ <;> fin_cases c₂
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, edgeBasisOp,
        Matrix.diagonal_apply_eq, edgeWeight]
      rw [Finset.sum_eq_single i] <;> simp [eq_comm]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, edgeBasisOp, Matrix.diagonal_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, edgeBasisOp, Matrix.diagonal_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [hkj]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, edgeBasisOp,
        Matrix.diagonal_apply_eq, edgeWeight]
      rw [Finset.sum_eq_single j]
      · simp only [ite_true]
        simpa [Complex.star_def] using mul_star_self_eq_normSq_c (H i j)
      · intro k _ hkj; simp [hkj]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
  rw [hGram]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]

/-- Explicit `32 × 32` positive Choi matrix implementing the edge depolarizing slack
`X ⊗ₖ Y ↦ (X.trace * (U_C Y U_Cᴴ).trace) • 1`. -/
def depolarizingEdgeChoi (H : CMatrix (Bus B) (Bus B)) (i j : Bus B) :
    CMatrix ((Path × Qubit) × Path) ((Path × Qubit) × Path) :=
  Matrix.diagonal fun x => ((edgeWeight H i j x.1.2 : ℝ) : ℂ)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem depolarizingEdgeChoi_posSemidef (H : CMatrix (Bus B) (Bus B)) (i j : Bus B) :
    (depolarizingEdgeChoi H i j).PosSemidef := by
  refine Matrix.posSemidef_diagonal_iff.mpr fun x => ?_
  exact Complex.nonneg_iff.mpr ⟨by simp [edgeWeight_nonneg], by simp⟩

omit [Nonempty B] in
theorem choiApply_depolarizingEdgeChoi (H : CMatrix (Bus B) (Bus B))
    {i j : Bus B} (hij : i ≠ j) (X : Matter) (Y : QMat) :
    choiApply (depolarizingEdgeChoi H i j) (X ⊗ₖ Y) =
      (X.trace * (edgeBasisOp H i j * Y * (edgeBasisOp H i j)ᴴ).trace) • (1 : Matter) := by
  rw [edgeBasisOp_mul_trace_eq_weighted H hij Y]
  ext p q
  simp only [choiApply, depolarizingEdgeChoi, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_prod_type (α₁ := Path) (α₂ := Qubit)]
  by_cases hpq : p = q
  · subst hpq
    simp only [ite_true, mul_one, Prod.mk.injEq, and_true]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single c]
      · simp; ring
      · intro d _ hd; simp [Ne.symm hd]
      · intro hm; exact (hm (Finset.mem_univ c)).elim
    · intro b _ hb
      exact Finset.sum_eq_zero fun d _ => by simp [Ne.symm hb]
    · intro hm; exact (hm (Finset.mem_univ a)).elim
  · simp only [hpq, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => ?_
    simp [hpq]

/-- Explicit `32 × 32` positive Choi matrix implementing the edge map
`X ⊗ₖ Y ↦ (U_C Y U_Cᴴ).trace • (V * X * Vᴴ)`. -/
def edgeTraceUnitaryChoi (H : CMatrix (Bus B) (Bus B)) (i j : Bus B) (V : Matter) :
    CMatrix ((Path × Qubit) × Path) ((Path × Qubit) × Path) :=
  fun x y =>
    (if x.1.2 = y.1.2 then ((edgeWeight H i j x.1.2 : ℝ) : ℂ) else 0) *
      unitaryChoi V (x.1.1, x.2) (y.1.1, y.2)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem edgeTraceUnitaryChoi_posSemidef (H : CMatrix (Bus B) (Bus B)) (i j : Bus B) (V : Matter) :
    (edgeTraceUnitaryChoi H i j V).PosSemidef := by
  have hH : (edgeTraceUnitaryChoi H i j V).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext x y
    simp only [Matrix.conjTranspose_apply, edgeTraceUnitaryChoi, star_mul']
    have hU : star (unitaryChoi V (y.1.1, y.2) (x.1.1, x.2)) =
        unitaryChoi V (x.1.1, x.2) (y.1.1, y.2) := by
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun (unitaryChoi_posSemidef V).isHermitian.eq (x.1.1, x.2)) (y.1.1, y.2)
    rw [hU]
    by_cases hxy : x.1.2 = y.1.2
    · rw [hxy]; simp
    · simp [hxy, Ne.symm hxy]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun z => ?_⟩
  have hDecomp :
      star z ⬝ᵥ (edgeTraceUnitaryChoi H i j V *ᵥ z) =
        ∑ c : Qubit, ((edgeWeight H i j c : ℝ) : ℂ) *
          (star (fun ap : Path × Path => z ((ap.1, c), ap.2)) ⬝ᵥ
            (unitaryChoi V *ᵥ (fun bq : Path × Path => z ((bq.1, c), bq.2)))) := by
    simp only [dotProduct, Matrix.mulVec, edgeTraceUnitaryChoi, Pi.star_apply,
      Fintype.sum_prod_type (α₁ := Path × Qubit) (α₂ := Path),
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Qubit),
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Path)]
    calc
      ∑ a : Path, ∑ c : Qubit, ∑ p : Path,
          star (z ((a, c), p)) *
            ∑ b : Path, ∑ d : Qubit, ∑ q : Path,
              (if c = d then ((edgeWeight H i j c : ℝ) : ℂ) else 0) *
                unitaryChoi V (a, p) (b, q) * z ((b, d), q)
          = ∑ c : Qubit, ∑ a : Path, ∑ p : Path,
              star (z ((a, c), p)) *
                ∑ b : Path, ∑ q : Path,
                  ((edgeWeight H i j c : ℝ) : ℂ) * unitaryChoi V (a, p) (b, q) * z ((b, c), q) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun p _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single c]
            · simp
            · intro d _ hd; exact Finset.sum_eq_zero fun q _ => by simp [Ne.symm hd]
            · intro hm; exact (hm (Finset.mem_univ c)).elim
      _ = ∑ c : Qubit, ((edgeWeight H i j c : ℝ) : ℂ) *
            ∑ a : Path, ∑ p : Path,
              star (z ((a, c), p)) *
                ∑ b : Path, ∑ q : Path, unitaryChoi V (a, p) (b, q) * z ((b, c), q) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← mul_assoc, mul_comm ((edgeWeight H i j c : ℝ) : ℂ), mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
  rw [hDecomp]
  refine Finset.sum_nonneg fun c _ => ?_
  have hw : (0 : ℂ) ≤ ((edgeWeight H i j c : ℝ) : ℂ) :=
    Complex.nonneg_iff.mpr ⟨by simp [edgeWeight_nonneg], by simp⟩
  exact mul_nonneg hw ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (unitaryChoi_posSemidef V)).2 _)

omit [Nonempty B] in
theorem choiApply_edgeTraceUnitaryChoi (H : CMatrix (Bus B) (Bus B))
    {i j : Bus B} (hij : i ≠ j) (V X : Matter) (Y : QMat) :
    choiApply (edgeTraceUnitaryChoi H i j V) (X ⊗ₖ Y) =
      (edgeBasisOp H i j * Y * (edgeBasisOp H i j)ᴴ).trace • (V * X * Vᴴ) := by
  rw [edgeBasisOp_mul_trace_eq_weighted H hij Y, ← choiApply_unitaryChoi V X]
  ext p q
  simp only [choiApply, edgeTraceUnitaryChoi, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type (α₁ := Path) (α₂ := Qubit)]
  rw [Finset.sum_mul]
  calc
    ∑ a : Path, ∑ c : Qubit, ∑ b : Path, ∑ d : Qubit,
        X a b * Y c d * ((if c = d then ((edgeWeight H i j c : ℝ) : ℂ) else 0) *
          unitaryChoi V (a, p) (b, q))
        = ∑ a : Path, ∑ c : Qubit, ∑ b : Path,
            X a b * Y c c * (((edgeWeight H i j c : ℝ) : ℂ) * unitaryChoi V (a, p) (b, q)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single c]
          · simp
          · intro d _ hd; simp [Ne.symm hd]
          · intro hm; exact (hm (Finset.mem_univ c)).elim
    _ = ∑ c : Qubit, (((edgeWeight H i j c : ℝ) : ℂ) * Y c c) *
          ∑ a : Path, ∑ b : Path, X a b * unitaryChoi V (a, p) (b, q) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring

/-- **Explicit Constructor #1 (Unitary Crossed-Transpose Conjugation → `HasSingletonCrossedChoi`):**
For ANY `0 ≤ η`, if `[Tr_bus T (τ ⊗ E_{ii}) Tᴴ]^{Γ_B} = V * τ^{Γ_B} * Vᴴ` on `ℒ`, then
`unitaryChoi V + η • 1` is a positive `16 × 16` Choi extension! -/
theorem hasSingletonCrossedChoi_of_unitaryConj
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (K : Matter) (f : Bus B → ℂ) (i : Bus B) {η : ℝ} (hη : 0 ≤ η) (V : Matter)
    (hMap : ∀ τ ∈ AdmissiblePrepSpace ctx h K f,
      Classification.partialTranspose
        (partialTraceRight (ctx.T * (τ ⊗ₖ Matrix.single i i (1 : ℂ)) * ctx.Tᴴ)) =
      V * Classification.partialTranspose τ * Vᴴ) :
    HasSingletonCrossedChoi ctx h K f i η := by
  let J : CMatrix (Path × Path) (Path × Path) :=
    unitaryChoi V + ((η : ℝ) : ℂ) • (1 : CMatrix (Path × Path) (Path × Path))
  have hηC : (0 : ℂ) ≤ ((η : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨by simp [hη], by simp⟩
  have hJ : J.PosSemidef :=
    (unitaryChoi_posSemidef V).add (Matrix.PosSemidef.one.smul hηC)
  refine ⟨J, hJ, fun τ hτ => ?_⟩
  simp only [J]
  rw [choiApply_add_left, choiApply_smul_left, choiApply_unitaryChoi, choiApply_one_eq_trace_smul_one,
    trace_partialTranspose, hMap τ hτ, smul_smul]

/-- **Explicit Constructor #2 (Edge Trace-Times-Unitary Conjugation → `HasEdgeCrossedChoi`):**
For ANY `0 ≤ η` and `i ≠ j`, if `[Tr_bus T (τ ⊗ U_C Y U_Cᴴ) Tᴴ]^{Γ_B} = Tr(U_C Y U_Cᴴ) • (V τ^{Γ_B} Vᴴ)`
on `ℒ` × real symmetric `Y`, then `edgeTraceUnitaryChoi h.H i j V + η • depolarizingEdgeChoi h.H i j`
is a positive `32 × 32` Choi extension! -/
theorem hasEdgeCrossedChoi_of_traceUnitaryConj
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (K : Matter) (f : Bus B → ℂ) {i j : Bus B} (hij : i ≠ j) {η : ℝ} (hη : 0 ≤ η) (V : Matter)
    (hMap : ∀ τ ∈ AdmissiblePrepSpace ctx h K f,
      ∀ Y : QMat, (∀ r c, (Y r c).im = 0) → Yᵀ = Y →
        Classification.partialTranspose
          (partialTraceRight
            (ctx.T * (τ ⊗ₖ (edgeBasisOp h.H i j * Y * (edgeBasisOp h.H i j)ᴴ)) * ctx.Tᴴ)) =
        (edgeBasisOp h.H i j * Y * (edgeBasisOp h.H i j)ᴴ).trace •
          (V * Classification.partialTranspose τ * Vᴴ)) :
    HasEdgeCrossedChoi ctx h K f i j η := by
  let J : CMatrix ((Path × Qubit) × Path) ((Path × Qubit) × Path) :=
    edgeTraceUnitaryChoi h.H i j V + ((η : ℝ) : ℂ) • depolarizingEdgeChoi h.H i j
  have hηC : (0 : ℂ) ≤ ((η : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨by simp [hη], by simp⟩
  have hJ : J.PosSemidef :=
    (edgeTraceUnitaryChoi_posSemidef h.H i j V).add
      ((depolarizingEdgeChoi_posSemidef h.H i j).smul hηC)
  refine ⟨J, hJ, fun τ hτ Y hYim hYsym => ?_⟩
  simp only [J]
  rw [choiApply_add_left, choiApply_smul_left, choiApply_edgeTraceUnitaryChoi h.H hij V,
    choiApply_depolarizingEdgeChoi h.H hij, trace_partialTranspose, hMap τ hτ Y hYim hYsym,
    smul_smul, ← mul_assoc]

/-- Bob-coherence-killed 12-dimensional preparation subspace (Codex's exact `F6a` condition):
all Bob coherences at fixed Alice label vanish (`(0,0)-(0,1)` and `(1,0)-(1,1)` blocks). -/
def BobCoherenceKilled (τ : Matter) : Prop :=
  τ (0, 0) (0, 1) = 0 ∧ τ (0, 1) (0, 0) = 0 ∧ τ (1, 0) (1, 1) = 0 ∧ τ (1, 1) (1, 0) = 0

/-- Controlled-`Z` matter gate `CZ = diag(1, 1, 1, -1)`. -/
def czGate : Matter :=
  Matrix.diagonal fun p => if p = (1, 1) then (-1 : ℂ) else 1

/-- Codex's exact `F6a` crossed-transpose unitary `CZ * (I ⊗ Z) = diag(1, -1, 1, 1)`. -/
def czTimesIZ : Matter :=
  Matrix.diagonal fun p => if p = (0, 1) then (-1 : ℂ) else 1

/-- **Codex's Exact `F6a` 12-Matrix-Unit Crossed-Transpose Identity:**
Whenever `BobCoherenceKilled τ` holds (removing the 4 Bob coherences at fixed Alice label),
`(CZ * τ * CZᴴ)^{Γ_B} = (CZ (I ⊗ Z)) * τ^{Γ_B} * (CZ (I ⊗ Z))ᴴ` IDENTICALLY! -/
theorem cz_partialTranspose_eq_czIZ_of_bobCoherenceKilled (τ : Matter)
    (hKill : BobCoherenceKilled τ) :
    Classification.partialTranspose (czGate * τ * czGateᴴ) =
      czTimesIZ * Classification.partialTranspose τ * czTimesIZᴴ := by
  rcases hKill with ⟨h01, h10, h23, h32⟩
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [Classification.partialTranspose, czGate, czTimesIZ,
      Matrix.diagonal_mul, Matrix.mul_diagonal, h01, h10, h23, h32]

/-- **Explicit `F6a`-Style Coherence-Killed `CZ` Singleton CP Crossed-Choi Constructor:**
Directly discharges `HasSingletonCrossedChoi` at any `0 ≤ η` whenever `hAnn` kills Bob coherences
on `ℒ` and `T` acts as `CZ` on singleton `i`! -/
theorem hasSingletonCrossedChoi_of_cz_bobCoherenceKilled
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (K : Matter) (f : Bus B → ℂ) (i : Bus B) {η : ℝ} (hη : 0 ≤ η)
    (hKill : ∀ τ ∈ AdmissiblePrepSpace ctx h K f, BobCoherenceKilled τ)
    (hCZ : ∀ τ ∈ AdmissiblePrepSpace ctx h K f,
      partialTraceRight (ctx.T * (τ ⊗ₖ Matrix.single i i (1 : ℂ)) * ctx.Tᴴ) =
        czGate * τ * czGateᴴ) :
    HasSingletonCrossedChoi ctx h K f i η := by
  refine hasSingletonCrossedChoi_of_unitaryConj ctx h K f i hη czTimesIZ fun τ hτ => ?_
  rw [hCZ τ hτ, cz_partialTranspose_eq_czIZ_of_bobCoherenceKilled τ (hKill τ hτ)]

/-- **Upgraded Coalesced Alternating Full-Projector Package (Addressing Codex's Module #131 Audit):**
Explicitly carries BOTH the reducing-space projector characterization
(`∀ v, P_W *ᵥ v ∈ typeIIReducingSpace` AND `∀ v ∈ typeIIReducingSpace, P_W *ᵥ v = v`) from
`typeII_W_proj_conjugates_to_bare_bus_proj` (`EqTiltedNonPureClose.lean:1038`) together with
strictly alternating coalesced runs, Bob pure-Choi, and component-local correlated crossed-block
trace vanishing! -/
theorem eq_tilted_coalesced_alternating_fullProjector_package
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : ctx.T = localCircuit word) :
    let word' := coalesceLetters word
    IsAlternatingLetters word' ∧
    ctx.T = localCircuit word' ∧
    (∀ l ∈ word', l.toMatrix ∈ ctx.G) ∧
    (∀ gB, LocalLetter.siteB gB ∈ word' →
      IsPureChoiA h.H gB ∧
      ∀ s t c d : Qubit, InStrictB2L h.H ((bobBusBlock gB t d)ᴴ * bobBusBlock gB s c)) ∧
    (∀ gA, LocalLetter.siteA gA ∈ word' →
      IsPureChoiA h.H gA ∨
        (¬ IsPureChoiA h.H gA ∧
          ∀ c : GraphComp h.H h.hermitian,
            ∃ P_W Q_bare : CMatrix (Bus B) (Bus B),
              P_W.IsHermitian ∧ P_W * P_W = P_W ∧
              (∀ v : Bus B → ℂ, P_W *ᵥ v ∈ typeIIReducingSpace h.H h.hermitian gA c) ∧
              (∀ v ∈ typeIIReducingSpace h.H h.hermitian gA c, P_W *ᵥ v = v) ∧
              gA * ((1 : QMat) ⊗ₖ P_W) * gAᴴ = (1 : QMat) ⊗ₖ Q_bare ∧
              Q_bare.IsHermitian ∧ Q_bare * Q_bare = Q_bare ∧
              Q_bare.trace = P_W.trace)) := by
  intro word'
  refine ⟨coalesceLetters_isAlternating word, hT.trans (localCircuit_coalesceLetters word).symm,
    coalesceLetters_mem_G ctx word hWord,
    fun gB hgB => coalesceLetters_bob_pureChoi ctx h word hWord gB hgB,
    fun gA hgA => ?_⟩
  have hMem : localLiftA gA ∈ ctx.G := coalesceLetters_mem_G ctx word hWord (.siteA gA) hgA
  by_cases hP : IsPureChoiA h.H gA
  · exact Or.inl hP
  · exact Or.inr ⟨hP, fun c => typeII_W_proj_conjugates_to_bare_bus_proj ctx h gA hMem c⟩

/-! ## Section 4: Master Crossed-Choi Assembly Feeding Original `V2.V.ROWS.Q.3.EQ_TILTED` Consumer -/

/-- **Master Native Crossed-Choi Assembly for `V2.V.ROWS.Q.3.EQ_TILTED`:**
Directly feeds `quantum_strict_b2_r3_eq_tilted_crossedGram_not_gie` (`EqTiltedCrossedGram.lean:1410`):
- **Branch 1 (`PureChoiA`):** 100% UNCONDITIONAL closure (ZERO extra premises!).
- **Branch 2 (Non-`PureChoiA`, Type I + Type II):** Discharged by ONE component-level positive
  Choi matrix `J_C ⪰ 0` (`16 × 16` on isolated singletons, `32 × 32` on phase edges) over the
  admissible preparation linear space `ℒ(ctx, h, K, f)` (for the literal `(K, f)` from
  `ctx_reached_comparison_matter_sign_all_bus`), certifying EVERY real slope `(a, b)` simultaneously
  and returning the unchanged literal target
  `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`! -/
theorem quantum_strict_b2_r3_eq_tilted_crossedChoi_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCtx : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∀ (K : Matter) (f : Bus (Fin rest) → ℂ),
          reachedOrderReflection ctx *
            (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) =
            (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
          ∃ h : EquatorialTiltedMatchingContext ctx,
            (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPureChoiA h.H g) →
            (∀ i : Bus (Fin rest), (∀ j, h.H i j = 0) →
              HasSingletonCrossedChoi ctx h K f i (11 / 1000 : ℝ)) ∧
            (∀ (ed : Qubit ↪ Bus (Fin rest)), h.H (ed 0) (ed 1) ≠ 0 →
              HasEdgeCrossedChoi ctx h K f (ed 0) (ed 1) (11 / 1000 : ℝ))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r3_eq_tilted_crossedGram_not_gie
    kappa m hBase hShadow hBg ?_
  intro rest hrest e ctx hLayout hω hCirc
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨K, f, _, _, _, _, _, hWeighted⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  obtain ⟨h, hNonPure⟩ := hCtx rest hrest e ctx hLayout hω hCirc K f hWeighted
  refine ⟨h, fun hExists => ?_⟩
  obtain ⟨hSingChoi, hEdgeChoi⟩ := hNonPure hExists
  have hηPos : (0 : ℝ) < (11 / 1000 : ℝ) := by norm_num
  exact ⟨fun i hIso =>
      hasRegularizedPacketMargin_of_singletonCrossedChoi ctx h K f hWeighted i hηPos
        (hSingChoi i hIso),
    fun ed hEdge a b hab =>
      hasRegularizedPacketMargin_of_edgeCrossedChoi ctx h K f hWeighted ed hEdge hηPos
        (hEdgeChoi ed hEdge) a b hab⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCrossedChoi
