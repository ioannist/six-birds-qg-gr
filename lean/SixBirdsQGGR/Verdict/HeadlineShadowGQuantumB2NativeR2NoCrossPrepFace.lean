import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossSchurDom
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIDualMargin

/-!
# Signed Inverse-Population Source System, Rank-2 Separable Preparation-Face Classification
(`dim ≤ 4`: Case 2A Two-Ray PPT Ratio + Case 2B `2 × 2` PSD Cone Face), and Full-Alphabet
Master Return for `V2.V.ROWS.Q.2.IGGI_NOCROSS`

**Wave:** `WAVE-20261201-IGGI-NOCROSS-SIGNED-INVERSE-PREPARATION-FACE-NEON`
**Leaf:** `V2.V.ROWS.Q.2.IGGI_NOCROSS`
**Route:** `ROUTE-B2-R2-IGGI-NOCROSS-SIGNED-INVERSE-PREPARATION-FACE`

## Architecture (Strictly Additive, Arbitrary Finite Nonempty `B`, Literal `11 / 1000`)

1. **Section 1 — Bare `Tᴴ` Inverse-Population, Anchor-Coupled, Clock-Dressed `D^{s₁} Tᴴ D^{s₂}`,
   `T²`, and Full-Alphabet Source Linear System on Trial Preparations `σ`:**
   - Defines `terminalMatterOf ctx σ ρM := partialTraceRight (ctx.T * (σ ⊗ₖ ρM) * ctx.Tᴴ)` and proves
     additivity, scaling, positivity, and agreement with `terminalMatter ctx ρM`.
   - Proves unconditionally that `ctx.ω.matrix` satisfies:
     * every bare inverse-population non-edge row `Tr((T_{jk} T_{ik}ᴴ) * ω) = 0`,
     * every bare inverse-population anchor-coupling row
       `Tr((H_{ba} T_{jk} T_{ik}ᴴ - H_{ji} T_{bk} T_{ak}ᴴ) * ω) = 0`,
     * every two-sided clock-dressed inverse-population row `D^{s₁} Tᴴ D^{s₂}`,
     * every `T²` population and matter row,
     * every signed-word `W ∈ ctx.G` population and matter row (with Hermitian parts in
       `fullPrepAnnihilator ctx f Ktilde`).

2. **Section 2 — Case 2A: Rank-2 Separable Preparation Face with Independent Local Factors
   (Dimension 2 under PPT) & Exact Opposite-Sign Ratio Pinning:**
   - Proves the exact local-congruence partial-transpose identity
     `((S_A ⊗ₖ S_B) * X * (S_A ⊗ₖ S_B)ᴴ)^{Γ_B} = (S_A ⊗ₖ S_B.map star) * X^{Γ_B} * (S_A ⊗ₖ S_B.map star)ᴴ`.
   - Proves that for ANY `σ̃` supported on `{|00⟩, |11⟩}`, `σ̃ ⪰ 0 ∧ σ̃^{Γ_B} ⪰ 0` kills the
     off-diagonal coherence `σ̃ (0,0) (1,1) = 0`.
   - Lifts this across arbitrary invertible `S_A, S_B ∈ GL_2(ℂ)` (`S_A.det ≠ 0`, `S_B.det ≠ 0`)
     covering orthogonal AND non-orthogonal independent product rays (e.g. `|0+⟩, |10⟩`):
     every PPT `σ = (S_A ⊗ₖ S_B) * σ̃ * (S_A ⊗ₖ S_B)ᴴ` collapses to a nonnegative combination
     `σ = p₀ • ρ₀ + p₁ • ρ₁` of the two normalized product rays!
   - Proves exact ratio pinning (`case2A_shiftedPT_of_annihilator_ratio`): ANY annihilator `E`
     with `(E * ctx.ω.matrix).trace = 0` and `(E * ρ₀).trace.re ≠ 0 ∨ (E * ρ₁).trace.re ≠ 0`
     forces `p₀ (|c₁| + |c₀|) = |c₁|` and `p₁ (|c₁| + |c₀|) = |c₀|`, reducing shifted PPT on the
     actual native `ρ` to the single `4 × 4` matrix inequality
     `|c₁| • (M₀^{Γ_B} + δ I₄) + |c₀| • (M₁^{Γ_B} + δ I₄) ⪰ 0` (`δ = 11 / 1000`),
     plus the unpinned both-rays theorem (`case2A_shiftedPT_of_both_rays`).

3. **Section 3 — Case 2B: Rank-2 Separable Preparation Face with a Common Local Factor
   (Closed `2 × 2` PSD Cone Face, Dimension 4 — Site-A & Site-B Mirrors):**
   - Proves automatic PPT for every `|u⟩⟨u| ⊗ σ_B` (`σ_B ⪰ 0`) and `σ_A ⊗ |v⟩⟨v|` (`σ_A ⪰ 0`).
   - Defines the exact native-`ρ` shifted-PT pullback `nativeShiftedPTPullback ctx ρM v` and
     its exact `2 × 2` compressions `compressSiteA u` / `compressSiteB v`.
   - Proves that any `2 × 2` PSD dual certificate `compressSiteA u (Q_v(ρ)) = A₂ + compressSiteA u E`
     (`A₂ ⪰ 0`, `(E * ctx.ω.matrix).trace = 0`, e.g., `E ∈ fullPrepAnnihilator ctx f Ktilde`)
     — or its Site-B mirror — delivers `(terminalMatter ctx ρ.matrix)^{Γ_B} + (11/1000) I₄ ⪰ 0`!

4. **Section 4 — Exact Bridge to Module #126 Schur Domination & Full-Alphabet Master Consumer:**
   - Proves `schur_domination_of_shiftedPT_posSemidef` reconciling the preparation-face exit
     with Module #126's Cauchy–Binet Schur domination `hDom`.
   - Proves `quantum_strict_b2_r2_iggi_nocross_prepFace_not_gie` using
     `quantum_model_to_context_full_alphabet` on arbitrary finite nonempty `B = Fin rest` at
     literal `11 / 1000`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossPrepFace

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2NativeR12ActiveClose
open HeadlineShadowGQuantumB2NativeR2NoCrossMonomial
open HeadlineShadowGQuantumB2NativeR2NoCrossBlock
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR2IGGIOpAnn
open HeadlineShadowGQuantumB2NativeR2IGGISupportRed
open HeadlineShadowGQuantumB2NativeR2IGGIInverseOrbit
open HeadlineShadowGQuantumB2NativeR2IGGIFinal
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR2IGGIDualMargin
open HeadlineShadowGQuantumB2NativeR2NoCrossMyDom
open HeadlineShadowGQuantumB2NativeR2NoCrossClockGram
open HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder
open HeadlineShadowGQuantumB2NativeR2NoCrossSchurDom

open private matterBlock terminalMatter_positive
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Trial-Preparation Channel & Signed Inverse-Population Source System -/

/-- Terminal matter state for an arbitrary trial preparation `σ : Matter` and bus state `ρM`. -/
def terminalMatterOf (ctx : QuantumContext B) (σ : Matter) (ρM : BusMat B) : Matter :=
  partialTraceRight (ctx.T * (σ ⊗ₖ ρM) * ctx.Tᴴ)

theorem terminalMatterOf_self (ctx : QuantumContext B) (ρM : BusMat B) :
    terminalMatterOf ctx ctx.ω.matrix ρM = terminalMatter ctx ρM := rfl

theorem terminalMatterOf_add (ctx : QuantumContext B) (σ₁ σ₂ : Matter) (ρM : BusMat B) :
    terminalMatterOf ctx (σ₁ + σ₂) ρM =
      terminalMatterOf ctx σ₁ ρM + terminalMatterOf ctx σ₂ ρM := by
  have hK : (σ₁ + σ₂) ⊗ₖ ρM = σ₁ ⊗ₖ ρM + σ₂ ⊗ₖ ρM := by
    ext ⟨p₁, l₁⟩ ⟨p₂, l₂⟩
    simp [Matrix.kroneckerMap_apply, add_mul]
  rw [terminalMatterOf, hK, Matrix.mul_add, Matrix.add_mul]
  ext p q
  simp only [terminalMatterOf, partialTraceRight, Matrix.add_apply, Finset.sum_add_distrib]

theorem terminalMatterOf_smul (ctx : QuantumContext B) (c : ℂ) (σ : Matter) (ρM : BusMat B) :
    terminalMatterOf ctx (c • σ) ρM = c • terminalMatterOf ctx σ ρM := by
  have hK : (c • σ) ⊗ₖ ρM = c • (σ ⊗ₖ ρM) := by
    ext ⟨p₁, l₁⟩ ⟨p₂, l₂⟩
    simp [Matrix.kroneckerMap_apply, mul_assoc]
  rw [terminalMatterOf, hK, Matrix.mul_smul, Matrix.smul_mul]
  ext p q
  simp only [terminalMatterOf, partialTraceRight, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Block expansion of `terminalMatterOf ctx σ ρM`:
`∑ r, ∑ i, ∑ j, ρM i j • (T_{r, i} * σ * T_{r, j}ᴴ)`. -/
theorem terminalMatterOf_eq_block_sum (ctx : QuantumContext B) (σ : Matter) (ρM : BusMat B) :
    terminalMatterOf ctx σ ρM =
      ∑ r : Label B, ∑ i : Label B, ∑ j : Label B,
        ρM i j • (matterBlock ctx.T r i * σ * (matterBlock ctx.T r j)ᴴ) := by
  ext p q
  simp only [terminalMatterOf, partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 (b : Path) (j : Label B) :
      (ctx.T * (σ ⊗ₖ ρM)) (p, r) (b, j) * ctx.Tᴴ (b, j) (q, r) =
        ∑ a : Path, ∑ i : Label B,
          ρM i j * (matterBlock ctx.T r i p a * σ a b * (matterBlock ctx.T r j)ᴴ b q) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.kroneckerMap_apply, matterBlock, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
    ring
  simp_rw [h1]
  have hSwap1 :
      (∑ b : Path, ∑ j : Label B, ∑ a : Path, ∑ i : Label B,
        ρM i j * (matterBlock ctx.T r i p a * σ a b * (matterBlock ctx.T r j)ᴴ b q)) =
      ∑ i : Label B, ∑ j : Label B, ∑ b : Path, ∑ a : Path,
        ρM i j * (matterBlock ctx.T r i p a * σ a b * (matterBlock ctx.T r j)ᴴ b q) := by
    calc
      (∑ b : Path, ∑ j : Label B, ∑ a : Path, ∑ i : Label B,
          ρM i j * (matterBlock ctx.T r i p a * σ a b * (matterBlock ctx.T r j)ᴴ b q))
          = ∑ j : Label B, ∑ b : Path, ∑ i : Label B, ∑ a : Path,
              ρM i j * (matterBlock ctx.T r i p a * σ a b * (matterBlock ctx.T r j)ᴴ b q) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ j : Label B, ∑ i : Label B, ∑ b : Path, ∑ a : Path,
            ρM i j * (matterBlock ctx.T r i p a * σ a b * (matterBlock ctx.T r j)ᴴ b q) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ i : Label B, ∑ j : Label B, ∑ b : Path, ∑ a : Path,
            ρM i j * (matterBlock ctx.T r i p a * σ a b * (matterBlock ctx.T r j)ᴴ b q) :=
            Finset.sum_comm
  rw [hSwap1]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]

/-- Trace of `terminalMatterOf ctx σ ρM` equals `σ.trace * ρM.trace` by unitarity of `ctx.T`. -/
theorem terminalMatterOf_trace (ctx : QuantumContext B) (σ : Matter) (ρM : BusMat B) :
    (terminalMatterOf ctx σ ρM).trace = σ.trace * ρM.trace := by
  have hTrPT : (partialTraceRight (ctx.T * (σ ⊗ₖ ρM) * ctx.Tᴴ)).trace =
      (ctx.T * (σ ⊗ₖ ρM) * ctx.Tᴴ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight, Fintype.sum_prod_type]
  rw [terminalMatterOf, hTrPT, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    (ctx.hG_unit ctx.T ctx.hT_mem).1, Matrix.one_mul]
  rw [Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]

omit [Fintype B] [Nonempty B] in
/-- Exact linear equivalence between `matUnit i j` (Module #115) and `kernelMatrixUnit i j` (Module #126). -/
lemma matUnit_eq_kernelMatrixUnit (i j : Label B) :
    matUnit i j = kernelMatrixUnit i j := by
  ext a b
  simp [matUnit, kernelMatrixUnit]

/-- Explicit trace-zero soundness for ANY signed word `W ∈ ctx.G` and ANY `X ∈ InQuantumShadowKernel`:
both `popRow W X k` and `matterRow W X M` annihilate `ctx.ω.matrix`! -/
theorem ctx_signedWord_popRow_trace_zero (ctx : QuantumContext B)
    (W : Gate B) (hW : W ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (k : Label B) :
    (popRow W X k * ctx.ω.matrix).trace = 0 := by
  rw [Matrix.trace_mul_comm]
  exact ctx_operatorKernelSpan_trace_zero ctx (popRow_mem_operatorKernelSpan ctx W hW X hX k)

theorem ctx_signedWord_matterRow_trace_zero (ctx : QuantumContext B)
    (W : Gate B) (hW : W ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (M : Matter) :
    (matterRow W X M * ctx.ω.matrix).trace = 0 := by
  rw [Matrix.trace_mul_comm]
  exact ctx_operatorKernelSpan_trace_zero ctx (matterRow_mem_operatorKernelSpan ctx W hW X hX M)

/-- **Stage 1A — Bare `Tᴴ` Inverse-Population Row Soundness on Non-Edges:**
For every non-edge `i ≠ j` (`H j i = 0`) and every column `k : Label B`,
`Tr((T_{jk} * T_{ik}ᴴ) * ω) = 0`! -/
theorem ctx_bare_Tadj_popRow_nonEdge_trace_zero (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ l, X l l = 0) ∧ (H * X).trace = 0)
    (i j k : Label B) (hij : i ≠ j) (hNonEdge : H j i = 0) :
    (matterBlock ctx.T j k * (matterBlock ctx.T i k)ᴴ * ctx.ω.matrix).trace = 0 := by
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) := by
    rw [matUnit_eq_kernelMatrixUnit]
    exact kernelMatrixUnit_mem_shadowKernel ctx H hKern i j hij hNonEdge
  have hZero := ctx_signedWord_popRow_trace_zero ctx ctx.Tᴴ (ctx.hG_adj _ ctx.hT_mem)
    (matUnit i j) hX k
  rwa [popRow_Tadj_matUnit] at hZero

omit [Nonempty B] in
/-- **Exact Formula for Bare `Tᴴ` Inverse-Population Row on Anchor Coupling `H_{ba} E_{ij} - H_{ji} E_{ab}`:** -/
theorem popRow_Tadj_anchorCoupling (T : Gate B) (H : BusMat B) (a b i j k : Label B) :
    popRow Tᴴ (kernelAnchorCoupling H a b i j) k =
      H b a • (matterBlock T j k * (matterBlock T i k)ᴴ) -
      H j i • (matterBlock T b k * (matterBlock T a k)ᴴ) := by
  have hLin : ∀ (c₁ c₂ : ℂ) (X₁ X₂ : BusMat B),
      popRow Tᴴ (c₁ • X₁ - c₂ • X₂) k = c₁ • popRow Tᴴ X₁ k - c₂ • popRow Tᴴ X₂ k := by
    intro c₁ c₂ X₁ X₂
    ext p q
    simp only [popRow, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [kernelAnchorCoupling, hLin, ← matUnit_eq_kernelMatrixUnit, ← matUnit_eq_kernelMatrixUnit,
    popRow_Tadj_matUnit, popRow_Tadj_matUnit]

/-- **Stage 1B — Bare `Tᴴ` Inverse-Population Row Soundness on Anchor Couplings:**
For every `a ≠ b`, `i ≠ j`, and every column `k : Label B`,
`Tr((H_{ba} • (T_{jk} T_{ik}ᴴ) - H_{ji} • (T_{bk} T_{ak}ᴴ)) * ω) = 0`! -/
theorem ctx_bare_Tadj_popRow_anchorCoupling_trace_zero (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ l, X l l = 0) ∧ (H * X).trace = 0)
    (a b i j k : Label B) (hab : a ≠ b) (hij : i ≠ j) :
    ((H b a • (matterBlock ctx.T j k * (matterBlock ctx.T i k)ᴴ) -
      H j i • (matterBlock ctx.T b k * (matterBlock ctx.T a k)ᴴ)) * ctx.ω.matrix).trace = 0 := by
  have hX := kernelAnchorCoupling_mem_shadowKernel ctx H hKern a b i j hab hij
  have hZero := ctx_signedWord_popRow_trace_zero ctx ctx.Tᴴ (ctx.hG_adj _ ctx.hT_mem)
    (kernelAnchorCoupling H a b i j) hX k
  rwa [popRow_Tadj_anchorCoupling] at hZero

/-- **Stage 2A — Two-Sided Clock-Dressed Inverse-Population Row Soundness (`D^{s₁} Tᴴ D^{s₂}`):**
For every `s₂ : ℕ`, non-edge `i ≠ j` (`H j i = 0`), and `k : Label B`,
`Tr(((C_{j.1}^{s₂})ᴴ * T_{jk} * T_{ik}ᴴ * C_{i.1}^{s₂}) * ω) = 0`! -/
theorem ctx_clockDressed_Tadj_popRow_nonEdge_trace_zero (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ l, X l l = 0) ∧ (H * X).trace = 0)
    (s₂ : ℕ) (i j k : Label B) (hij : i ≠ j) (hNonEdge : H j i = 0) :
    (((ctx.LA j.1 ⊗ₖ ctx.LB j.1) ^ s₂)ᴴ * matterBlock ctx.T j k *
      (matterBlock ctx.T i k)ᴴ * (ctx.LA i.1 ⊗ₖ ctx.LB i.1) ^ s₂ * ctx.ω.matrix).trace = 0 := by
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) := by
    rw [matUnit_eq_kernelMatrixUnit]
    exact kernelMatrixUnit_mem_shadowKernel ctx H hKern i j hij hNonEdge
  have hMem : popRow ((sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ 0 * ctx.Tᴴ *
      (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ s₂) (matUnit i j) k ∈ operatorKernelSpan ctx :=
    ctx_Dpow_Tadj_Dpow_popRow_mem ctx 0 s₂ (matUnit i j) hX k
  have hZero := ctx_operatorKernelSpan_trace_zero ctx hMem
  rw [Matrix.trace_mul_comm] at hZero
  rwa [popRow_Dpow_Tadj_Dpow_matUnit] at hZero

/-- **Stage 2B — `T²` Population & Matter Row Soundness:** -/
theorem ctx_Tsq_popRow_trace_zero (ctx : QuantumContext B)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (k : Label B) :
    (popRow (ctx.T * ctx.T) X k * ctx.ω.matrix).trace = 0 :=
  ctx_signedWord_popRow_trace_zero ctx (ctx.T * ctx.T) (ctx.hG_mul _ ctx.hT_mem _ ctx.hT_mem) X hX k

theorem ctx_Tsq_matterRow_trace_zero (ctx : QuantumContext B)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) (M : Matter) :
    (matterRow (ctx.T * ctx.T) X M * ctx.ω.matrix).trace = 0 :=
  ctx_signedWord_matterRow_trace_zero ctx (ctx.T * ctx.T) (ctx.hG_mul _ ctx.hT_mem _ ctx.hT_mem) X hX M

/-! ## Section 2: Case 2A — Two Independent Product Rays (Dim-2 PPT Face & Ratio Pinning) -/

/-- Rank-1 unnormalized product matrix `|a⟩⟨a| ⊗ |b⟩⟨b|`. -/
def productRayMat (a b : Qubit → ℂ) : Matter :=
  Matrix.vecMulVec a (star a) ⊗ₖ Matrix.vecMulVec b (star b)

/-- Trace of `productRayMat a b` equals `(∑ i, star (a i) * a i) * (∑ j, star (b j) * b j)`. -/
theorem productRayMat_trace (a b : Qubit → ℂ) :
    (productRayMat a b).trace = (star a ⬝ᵥ a) * (star b ⬝ᵥ b) := by
  simp only [productRayMat, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
  ring

/-- Every `productRayMat a b` is positive semidefinite. -/
theorem productRayMat_posSemidef (a b : Qubit → ℂ) :
    (productRayMat a b).PosSemidef := by
  let v : Path → ℂ := fun p => a p.1 * b p.2
  have hEq : productRayMat a b = Matrix.vecMulVec v (star v) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [productRayMat, v, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, star_mul']
    ring
  rw [hEq]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun w => ?_⟩
  · ext p q; simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  · have hDot : star w ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ w) =
        star (star v ⬝ᵥ w) * (star v ⬝ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hDot, RCLike.nonneg_iff]
    set c : ℂ := star v ⬝ᵥ w
    constructor
    · change 0 ≤ (star c * c).re
      have hRe : (star c * c).re = c.re * c.re + c.im * c.im := by simp [Complex.mul_re]
      rw [hRe]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · change (star c * c).im = 0
      simp [Complex.mul_im]
      ring

/-- **Exact Local-Congruence Partial-Transpose Identity:**
For ANY two `2 × 2` matrices `S_A, S_B : QMat` and ANY `X : Matter`,
`((S_A ⊗ₖ S_B) * X * (S_A ⊗ₖ S_B)ᴴ)^{Γ_B} = (S_A ⊗ₖ S_B.map star) * X^{Γ_B} * (S_A ⊗ₖ S_B.map star)ᴴ`! -/
theorem localCongruence_partialTranspose (S_A S_B : QMat) (X : Matter) :
    Classification.partialTranspose ((S_A ⊗ₖ S_B) * X * (S_A ⊗ₖ S_B)ᴴ) =
      (S_A ⊗ₖ S_B.map star) * Classification.partialTranspose X * (S_A ⊗ₖ S_B.map star)ᴴ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Classification.partialTranspose, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_mul', star_star]
  ring

/-- Predicate: a `4 × 4` matrix `X` is supported exclusively on the two-ray subspace `{|00⟩, |11⟩}`. -/
def SupportedOnDiag0011 (X : Matter) : Prop :=
  ∀ p q : Path, ((p ≠ (0, 0) ∧ p ≠ (1, 1)) ∨ (q ≠ (0, 0) ∧ q ≠ (1, 1))) → X p q = 0

/-- **PPT Kills Off-Diagonal Coherence on `{|00⟩, |11⟩}`:**
If `X` is supported on `{|00⟩, |11⟩}`, `X ⪰ 0`, and `X^{Γ_B} ⪰ 0`, then `X (0,0) (1,1) = 0`
and `X (1,1) (0,0) = 0`! -/
theorem supportedOnDiag0011_ppt_offdiag_zero {X : Matter}
    (hSupp : SupportedOnDiag0011 X) (hX : X.PosSemidef)
    (hPT : (Classification.partialTranspose X).PosSemidef) :
    X (0, 0) (1, 1) = 0 ∧ X (1, 1) (0, 0) = 0 := by
  set z : ℂ := X (0, 0) (1, 1)
  have h1100 : X (1, 1) (0, 0) = star z := by
    have hH := congrFun (congrFun hX.isHermitian.eq (1, 1)) (0, 0)
    simpa [Matrix.conjTranspose_apply, z] using hH.symm
  have h0101 : X (0, 1) (0, 1) = 0 := hSupp (0, 1) (0, 1) (Or.inl ⟨by decide, by decide⟩)
  have h1010 : X (1, 0) (1, 0) = 0 := hSupp (1, 0) (1, 0) (Or.inl ⟨by decide, by decide⟩)
  -- Test vector `v = (-z) • |01⟩ + |10⟩`
  let v : Path → ℂ := fun p => if p = (0, 1) then -z else if p = (1, 0) then 1 else 0
  have hQuad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPT).2 v
  have hEval : star v ⬝ᵥ (Classification.partialTranspose X *ᵥ v) =
      -((star z * z) + (z * star z)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Classification.partialTranspose, Pi.star_apply, v]
    simp only [Prod.mk.injEq, zero_ne_one, one_ne_zero, and_true, and_false, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, star_zero, star_one, star_neg]
    rw [h0101, h1010, h1100]
    ring
  rw [hEval, RCLike.nonneg_iff] at hQuad
  have hNonneg : z.re * z.re + z.im * z.im ≤ 0 := by
    have h1 := hQuad.1
    simp only [RCLike.re_to_complex, Complex.neg_re, Complex.add_re, Complex.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im] at h1
    linarith
  have hre0 : z.re = 0 := by nlinarith
  have him0 : z.im = 0 := by nlinarith
  have hz0 : z = 0 := Complex.ext hre0 him0
  exact ⟨hz0, by rw [h1100, hz0, star_zero]⟩

/-- Any `X` supported on `{|00⟩, |11⟩}` with `X ⪰ 0` and `X^{Γ_B} ⪰ 0` is diagonal in `{|00⟩, |11⟩}`:
`X = (X (0,0) (0,0)).re • |00⟩⟨00| + (X (1,1) (1,1)).re • |11⟩⟨11|` with nonnegative coefficients. -/
theorem supportedOnDiag0011_ppt_eq_diag {X : Matter}
    (hSupp : SupportedOnDiag0011 X) (hX : X.PosSemidef)
    (hPT : (Classification.partialTranspose X).PosSemidef) :
    0 ≤ (X (0, 0) (0, 0)).re ∧ 0 ≤ (X (1, 1) (1, 1)).re ∧
    X = ((X (0, 0) (0, 0)).re : ℂ) • productRayMat (Pi.single 0 1) (Pi.single 0 1) +
        ((X (1, 1) (1, 1)).re : ℂ) • productRayMat (Pi.single 1 1) (Pi.single 1 1) := by
  obtain ⟨h03, h30⟩ := supportedOnDiag0011_ppt_offdiag_zero hSupp hX hPT
  have hDiag (p : Path) : 0 ≤ (X p p).re ∧ (X p p).im = 0 := by
    have hD := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 (Pi.single p 1)
    have hEq : star (Pi.single p (1 : ℂ)) ⬝ᵥ (X *ᵥ Pi.single p 1) = X p p := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hEq, RCLike.nonneg_iff] at hD
    exact hD
  refine ⟨(hDiag (0, 0)).1, (hDiag (1, 1)).1, ?_⟩
  ext p q
  fin_cases p <;> fin_cases q
  · simp only [Matrix.add_apply, Matrix.smul_apply, productRayMat, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply, smul_eq_mul,
      Fin.zero_eta, zero_ne_one, ↓reduceIte, mul_one, mul_zero, star_one, star_zero, add_zero]
    exact Complex.ext rfl (hDiag (0, 0)).2
  · have h0 := hSupp (0, 0) (0, 1) (Or.inr ⟨by decide, by decide⟩)
    simp [h0, productRayMat, Matrix.vecMulVec_apply]
  · have h0 := hSupp (0, 0) (1, 0) (Or.inr ⟨by decide, by decide⟩)
    simp [h0, productRayMat, Matrix.vecMulVec_apply]
  · simp [h03, productRayMat, Matrix.vecMulVec_apply]
  · have h0 := hSupp (0, 1) (0, 0) (Or.inl ⟨by decide, by decide⟩)
    simp [h0, productRayMat, Matrix.vecMulVec_apply]
  · have h0 := hSupp (0, 1) (0, 1) (Or.inl ⟨by decide, by decide⟩)
    simp [h0, productRayMat, Matrix.vecMulVec_apply]
  · have h0 := hSupp (0, 1) (1, 0) (Or.inl ⟨by decide, by decide⟩)
    simp [h0, productRayMat, Matrix.vecMulVec_apply]
  · have h0 := hSupp (0, 1) (1, 1) (Or.inl ⟨by decide, by decide⟩)
    simp [h0, productRayMat, Matrix.vecMulVec_apply]
  · have h0 := hSupp (1, 0) (0, 0) (Or.inl ⟨by decide, by decide⟩)
    simp [h0, productRayMat, Matrix.vecMulVec_apply]
  · have h0 := hSupp (1, 0) (0, 1) (Or.inl ⟨by decide, by decide⟩)
    simp [h0, productRayMat, Matrix.vecMulVec_apply]
  · have h0 := hSupp (1, 0) (1, 0) (Or.inl ⟨by decide, by decide⟩)
    simp [h0, productRayMat, Matrix.vecMulVec_apply]
  · have h0 := hSupp (1, 0) (1, 1) (Or.inl ⟨by decide, by decide⟩)
    simp [h0, productRayMat, Matrix.vecMulVec_apply]
  · simp [h30, productRayMat, Matrix.vecMulVec_apply]
  · have h0 := hSupp (1, 1) (0, 1) (Or.inr ⟨by decide, by decide⟩)
    simp [h0, productRayMat, Matrix.vecMulVec_apply]
  · have h0 := hSupp (1, 1) (1, 0) (Or.inr ⟨by decide, by decide⟩)
    simp [h0, productRayMat, Matrix.vecMulVec_apply]
  · simp only [Matrix.add_apply, Matrix.smul_apply, productRayMat, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply, smul_eq_mul,
      Fin.mk_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero, star_one, star_zero, zero_add]
    exact Complex.ext rfl (hDiag (1, 1)).2

/-- Action of local congruence `S_A ⊗ₖ S_B` on computational basis product rays `|k k⟩⟨k k|`:
`(S_A ⊗ₖ S_B) * (|k⟩⟨k| ⊗ |k⟩⟨k|) * (S_A ⊗ₖ S_B)ᴴ = |S_A · k⟩⟨S_A · k| ⊗ |S_B · k⟩⟨S_B · k|`. -/
theorem localCongruence_basis_productRay (S_A S_B : QMat) (k : Qubit) :
    (S_A ⊗ₖ S_B) * productRayMat (Pi.single k 1) (Pi.single k 1) * (S_A ⊗ₖ S_B)ᴴ =
      productRayMat (fun a => S_A a k) (fun b => S_B b k) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [productRayMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply,
    star_mul', Finset.sum_mul]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]
        · simp; ring
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha; simp [ha]
      · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha; simp [ha]
  · simp

private lemma mat_inv_of_det_ne_zero (M : QMat) (hDet : M.det ≠ 0) :
    ∃ N : QMat, N * M = 1 ∧ M * N = 1 := by
  have hUnit : IsUnit M.det := isUnit_iff_ne_zero.mpr hDet
  refine ⟨M⁻¹, Matrix.nonsing_inv_mul M hUnit, Matrix.mul_nonsing_inv M hUnit⟩

private lemma det_map_star_ne_zero (M : QMat) (hDet : M.det ≠ 0) :
    (M.map star).det ≠ 0 := by
  have hEq : (M.map star).det = star M.det := by
    simpa [Complex.star_def] using (RingHom.map_det (starRingEnd ℂ) M).symm
  rw [hEq]
  exact star_ne_zero.mpr hDet

/-- **Case 2A Rank-2 Support-Face Collapse Theorem (Dimension 2 under PPT):**
For ANY invertible local congruence `S_A, S_B ∈ GL_2(ℂ)` (`S_A.det ≠ 0`, `S_B.det ≠ 0`, handling
both orthogonal AND non-orthogonal independent product rays!), if `σ = (S_A ⊗ₖ S_B) * σTilde * (S_A ⊗ₖ S_B)ᴴ`
with `SupportedOnDiag0011 σTilde`, `σ ⪰ 0`, and `σ^{Γ_B} ⪰ 0`, THEN `σ` is a nonnegative combination
of the two product rays `|S_A · 0, S_B · 0⟩` and `|S_A · 1, S_B · 1⟩`! -/
theorem case2A_ppt_support_eq_twoRay_comb {S_A S_B : QMat}
    (hDetA : S_A.det ≠ 0) (hDetB : S_B.det ≠ 0)
    {σ σTilde : Matter} (hCong : σ = (S_A ⊗ₖ S_B) * σTilde * (S_A ⊗ₖ S_B)ᴴ)
    (hSupp : SupportedOnDiag0011 σTilde)
    (hσPos : σ.PosSemidef) (hσPT : (Classification.partialTranspose σ).PosSemidef) :
    ∃ w₀ w₁ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧
      σ = (w₀ : ℂ) • productRayMat (fun a => S_A a 0) (fun b => S_B b 0) +
          (w₁ : ℂ) • productRayMat (fun a => S_A a 1) (fun b => S_B b 1) := by
  obtain ⟨IA, hIA_l, _⟩ := mat_inv_of_det_ne_zero S_A hDetA
  obtain ⟨IB, hIB_l, _⟩ := mat_inv_of_det_ne_zero S_B hDetB
  obtain ⟨IBc, hIBc_l, _⟩ := mat_inv_of_det_ne_zero (S_B.map star) (det_map_star_ne_zero S_B hDetB)
  have hInv : (IA ⊗ₖ IB) * (S_A ⊗ₖ S_B) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hIA_l, hIB_l, Matrix.one_kronecker_one]
  have hInvPT : (IA ⊗ₖ IBc) * (S_A ⊗ₖ S_B.map star) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hIA_l, hIBc_l, Matrix.one_kronecker_one]
  have hTilde_eq : σTilde = (IA ⊗ₖ IB) * σ * (IA ⊗ₖ IB)ᴴ := by
    rw [hCong]
    calc
      σTilde = 1 * σTilde * 1ᴴ := by simp
      _ = ((IA ⊗ₖ IB) * (S_A ⊗ₖ S_B)) * σTilde * ((IA ⊗ₖ IB) * (S_A ⊗ₖ S_B))ᴴ := by rw [hInv]
      _ = (IA ⊗ₖ IB) * ((S_A ⊗ₖ S_B) * σTilde * (S_A ⊗ₖ S_B)ᴴ) * (IA ⊗ₖ IB)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hTilde_pos : σTilde.PosSemidef := by
    rw [hTilde_eq]
    simpa only [Matrix.conjTranspose_conjTranspose] using
      hσPos.conjTranspose_mul_mul_same (IA ⊗ₖ IB)ᴴ
  have hTildePT_eq : Classification.partialTranspose σTilde =
      (IA ⊗ₖ IBc) * Classification.partialTranspose σ * (IA ⊗ₖ IBc)ᴴ := by
    rw [hCong, localCongruence_partialTranspose]
    calc
      Classification.partialTranspose σTilde
          = 1 * Classification.partialTranspose σTilde * 1ᴴ := by simp
      _ = ((IA ⊗ₖ IBc) * (S_A ⊗ₖ S_B.map star)) * Classification.partialTranspose σTilde *
            ((IA ⊗ₖ IBc) * (S_A ⊗ₖ S_B.map star))ᴴ := by rw [hInvPT]
      _ = (IA ⊗ₖ IBc) *
            ((S_A ⊗ₖ S_B.map star) * Classification.partialTranspose σTilde * (S_A ⊗ₖ S_B.map star)ᴴ) *
            (IA ⊗ₖ IBc)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hTildePT_pos : (Classification.partialTranspose σTilde).PosSemidef := by
    rw [hTildePT_eq]
    simpa only [Matrix.conjTranspose_conjTranspose] using
      hσPT.conjTranspose_mul_mul_same (IA ⊗ₖ IBc)ᴴ
  obtain ⟨hw0, hw1, hDiag⟩ := supportedOnDiag0011_ppt_eq_diag hSupp hTilde_pos hTildePT_pos
  set w0 : ℝ := (σTilde (0, 0) (0, 0)).re
  set w1 : ℝ := (σTilde (1, 1) (1, 1)).re
  refine ⟨w0, w1, hw0, hw1, ?_⟩
  rw [hCong, hDiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul,
    localCongruence_basis_productRay S_A S_B 0, localCongruence_basis_productRay S_A S_B 1]

/-- **Helper:** Scalar multiplication of a PSD matrix by a nonnegative real number is PSD. -/
theorem posSemidef_smul_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hM.isHermitian.eq]
  · have hMv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v
    have hEq : star v ⬝ᵥ (((c : ℂ) • M) *ᵥ v) = (c : ℂ) * (star v ⬝ᵥ (M *ᵥ v)) := by
      simp [Matrix.smul_mulVec, dotProduct_smul]
    rw [hEq, RCLike.nonneg_iff]
    rw [RCLike.nonneg_iff] at hMv
    rcases hMv with ⟨hre, him⟩
    constructor
    · change 0 ≤ ((c : ℂ) * (star v ⬝ᵥ (M *ᵥ v))).re
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hc (by simpa using hre)
    · change ((c : ℂ) * (star v ⬝ᵥ (M *ᵥ v))).im = 0
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        (show (star v ⬝ᵥ (M *ᵥ v)).im = 0 by simpa using him), mul_zero]

/-- **Helper:** Rescaling back from `s • M ⪰ 0` with `0 < s` gives `M ⪰ 0`. -/
theorem posSemidef_of_smul_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} {s : ℝ} (hs : 0 < s) (hsM : ((s : ℂ) • M).PosSemidef) :
    M.PosSemidef := by
  have hInv : ((s⁻¹ : ℝ) : ℂ) • ((s : ℂ) • M) = M := by
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hs), Complex.ofReal_one, one_smul]
  rw [← hInv]
  exact posSemidef_smul_of_nonneg hsM (inv_nonneg.mpr hs.le)

/-- **Case 2A Unpinned / Both-Rays Shifted-PPT Return (`δ = 11 / 1000`):**
If `ctx.ω.matrix = p₀ • ρ₀ + p₁ • ρ₁` (`p₀, p₁ ≥ 0`, `p₀ + p₁ = 1`) and BOTH individual normalized
ray outputs `M_k = terminalMatterOf ctx ρ_k ρM` satisfy `M_k^{Γ_B} + δ I₄ ⪰ 0`, then
`(terminalMatter ctx ρM)^{Γ_B} + δ I₄ ⪰ 0`! -/
theorem case2A_shiftedPT_of_both_rays (ctx : QuantumContext B) (ρM : BusMat B)
    (ρ₀ ρ₁ : Matter) (p₀ p₁ : ℝ) (hp0 : 0 ≤ p₀) (hp1 : 0 ≤ p₁) (hSum : p₀ + p₁ = 1)
    (hω : ctx.ω.matrix = (p₀ : ℂ) • ρ₀ + (p₁ : ℂ) • ρ₁) (δ : ℝ)
    (h0 : (Classification.partialTranspose (terminalMatterOf ctx ρ₀ ρM) + (δ : ℂ) • (1 : Matter)).PosSemidef)
    (h1 : (Classification.partialTranspose (terminalMatterOf ctx ρ₁ ρM) + (δ : ℂ) • (1 : Matter)).PosSemidef) :
    (Classification.partialTranspose (terminalMatter ctx ρM) + (δ : ℂ) • (1 : Matter)).PosSemidef := by
  have hComb :
      Classification.partialTranspose (terminalMatter ctx ρM) + (δ : ℂ) • (1 : Matter) =
        (p₀ : ℂ) • (Classification.partialTranspose (terminalMatterOf ctx ρ₀ ρM) + (δ : ℂ) • (1 : Matter)) +
        (p₁ : ℂ) • (Classification.partialTranspose (terminalMatterOf ctx ρ₁ ρM) + (δ : ℂ) • (1 : Matter)) := by
    have hM : terminalMatter ctx ρM =
        (p₀ : ℂ) • terminalMatterOf ctx ρ₀ ρM + (p₁ : ℂ) • terminalMatterOf ctx ρ₁ ρM := by
      rw [← terminalMatterOf_self, hω, terminalMatterOf_add, terminalMatterOf_smul,
        terminalMatterOf_smul]
    rw [hM]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Classification.partialTranspose, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hSumC : (p₀ : ℂ) + (p₁ : ℂ) = 1 := by exact_mod_cast hSum
    linear_combination -(δ : ℂ) * (1 : Matter) (a₁, b₁) (a₂, b₂) * hSumC
  rw [hComb]
  exact (posSemidef_smul_of_nonneg h0 hp0).add (posSemidef_smul_of_nonneg h1 hp1)

/-- **Case 2A Exact Opposite-Sign Ratio-Pinning Lemma (Zero Strict-Positivity Assumptions!):**
If `p₀, p₁ ≥ 0`, `p₀ + p₁ = 1`, `ctx.ω.matrix = p₀ • ρ₀ + p₁ • ρ₁`, and ANY annihilator `E`
satisfies `(E * ctx.ω.matrix).trace = 0` with `c₀ := (E * ρ₀).trace.re`, `c₁ := (E * ρ₁).trace.re`,
and `c₀ ≠ 0 ∨ c₁ ≠ 0`, THEN:
1. `0 < |c₁| + |c₀|`,
2. `p₀ * (|c₁| + |c₀|) = |c₁|` and `p₁ * (|c₁| + |c₀|) = |c₀|`,
3. `(|c₁| + |c₀|) • (M^{Γ_B} + δ I₄) = |c₁| • (M₀^{Γ_B} + δ I₄) + |c₀| • (M₁^{Γ_B} + δ I₄)`! -/
theorem case2A_annihilator_ratio_pin (ctx : QuantumContext B)
    (ρ₀ ρ₁ : Matter) (p₀ p₁ : ℝ) (hp0 : 0 ≤ p₀) (hp1 : 0 ≤ p₁) (hSum : p₀ + p₁ = 1)
    (hω : ctx.ω.matrix = (p₀ : ℂ) • ρ₀ + (p₁ : ℂ) • ρ₁)
    (E : Matter) (hE : (E * ctx.ω.matrix).trace = 0)
    (hNz : (E * ρ₀).trace.re ≠ 0 ∨ (E * ρ₁).trace.re ≠ 0) :
    let c₀ : ℝ := (E * ρ₀).trace.re
    let c₁ : ℝ := (E * ρ₁).trace.re
    0 < |c₁| + |c₀| ∧
    p₀ * (|c₁| + |c₀|) = |c₁| ∧
    p₁ * (|c₁| + |c₀|) = |c₀| := by
  intro c₀ c₁
  have hLinC : (p₀ : ℂ) * (E * ρ₀).trace + (p₁ : ℂ) * (E * ρ₁).trace = 0 := by
    rw [hω, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hE
    exact hE
  have hLinR : p₀ * c₀ + p₁ * c₁ = 0 := by
    have hRe := congrArg Complex.re hLinC
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at hRe
    exact hRe
  have hAbsEq : p₀ * |c₀| = p₁ * |c₁| := by
    have hNeg : p₀ * c₀ = -(p₁ * c₁) := by linarith
    have hA := congrArg abs hNeg
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hp1] at hA
    exact hA
  have hDenPos : 0 < |c₁| + |c₀| := by
    rcases hNz with h0 | h1
    · have : 0 < |c₀| := abs_pos.mpr h0
      linarith [abs_nonneg c₁]
    · have : 0 < |c₁| := abs_pos.mpr h1
      linarith [abs_nonneg c₀]
  refine ⟨hDenPos, ?_, ?_⟩
  · calc
      p₀ * (|c₁| + |c₀|) = p₀ * |c₁| + p₀ * |c₀| := by ring
      _ = p₀ * |c₁| + p₁ * |c₁| := by rw [hAbsEq]
      _ = (p₀ + p₁) * |c₁| := by ring
      _ = |c₁| := by rw [hSum, one_mul]
  · calc
      p₁ * (|c₁| + |c₀|) = p₁ * |c₁| + p₁ * |c₀| := by ring
      _ = p₀ * |c₀| + p₁ * |c₀| := by rw [← hAbsEq]
      _ = (p₀ + p₁) * |c₀| := by ring
      _ = |c₀| := by rw [hSum, one_mul]

/-- **Case 2A Ratio-Pinned Single `4 × 4` Matrix Inequality Return (`δ = 11 / 1000`):**
Under ANY annihilator `E` (`(E * ctx.ω.matrix).trace = 0`, in particular any `E ∈ fullPrepAnnihilator`
or any signed-word `popRow`/`matterRow`) with `c₀ ≠ 0 ∨ c₁ ≠ 0`, positivity of the SINGLE `4 × 4`
matrix `|c₁| • (M₀^{Γ_B} + δ I₄) + |c₀| • (M₁^{Γ_B} + δ I₄)` on the SAME actual native `ρ`
implies `(terminalMatter ctx ρM)^{Γ_B} + δ I₄ ⪰ 0`! -/
theorem case2A_shiftedPT_of_annihilator_ratio (ctx : QuantumContext B) (ρM : BusMat B)
    (ρ₀ ρ₁ : Matter) (p₀ p₁ : ℝ) (hp0 : 0 ≤ p₀) (hp1 : 0 ≤ p₁) (hSum : p₀ + p₁ = 1)
    (hω : ctx.ω.matrix = (p₀ : ℂ) • ρ₀ + (p₁ : ℂ) • ρ₁)
    (E : Matter) (hE : (E * ctx.ω.matrix).trace = 0)
    (hNz : (E * ρ₀).trace.re ≠ 0 ∨ (E * ρ₁).trace.re ≠ 0) (δ : ℝ)
    (hRatioPSD :
      (Complex.ofReal |(E * ρ₁).trace.re| •
          (Classification.partialTranspose (terminalMatterOf ctx ρ₀ ρM) + (δ : ℂ) • (1 : Matter)) +
        Complex.ofReal |(E * ρ₀).trace.re| •
          (Classification.partialTranspose (terminalMatterOf ctx ρ₁ ρM) + (δ : ℂ) • (1 : Matter))).PosSemidef) :
    (Classification.partialTranspose (terminalMatter ctx ρM) + (δ : ℂ) • (1 : Matter)).PosSemidef := by
  set c₀ : ℝ := (E * ρ₀).trace.re
  set c₁ : ℝ := (E * ρ₁).trace.re
  obtain ⟨hDenPos, hp0_eq, hp1_eq⟩ :=
    case2A_annihilator_ratio_pin ctx ρ₀ ρ₁ p₀ p₁ hp0 hp1 hSum hω E hE hNz
  refine posSemidef_of_smul_pos hDenPos ?_
  have hScale :
      ((|c₁| + |c₀| : ℝ) : ℂ) •
        (Classification.partialTranspose (terminalMatter ctx ρM) + (δ : ℂ) • (1 : Matter)) =
      Complex.ofReal |c₁| • (Classification.partialTranspose (terminalMatterOf ctx ρ₀ ρM) + (δ : ℂ) • (1 : Matter)) +
      Complex.ofReal |c₀| • (Classification.partialTranspose (terminalMatterOf ctx ρ₁ ρM) + (δ : ℂ) • (1 : Matter)) := by
    have hM : terminalMatter ctx ρM =
        (p₀ : ℂ) • terminalMatterOf ctx ρ₀ ρM + (p₁ : ℂ) • terminalMatterOf ctx ρ₁ ρM := by
      rw [← terminalMatterOf_self, hω, terminalMatterOf_add, terminalMatterOf_smul,
        terminalMatterOf_smul]
    rw [hM]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Classification.partialTranspose, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_add]
    have hp0C : (p₀ : ℂ) * (Complex.ofReal |c₁| + Complex.ofReal |c₀|) = Complex.ofReal |c₁| := by
      exact_mod_cast hp0_eq
    have hp1C : (p₁ : ℂ) * (Complex.ofReal |c₁| + Complex.ofReal |c₀|) = Complex.ofReal |c₀| := by
      exact_mod_cast hp1_eq
    linear_combination
      terminalMatterOf ctx ρ₀ ρM (a₁, b₂) (a₂, b₁) * hp0C +
      terminalMatterOf ctx ρ₁ ρM (a₁, b₂) (a₂, b₁) * hp1C
  rw [hScale]
  exact hRatioPSD

/-! ## Section 3: Case 2B — Common Local Factor (`2 × 2` PSD Cone Face, Site-A & Site-B) -/

/-- Exact transpose of a PSD matrix is PSD. -/
theorem posSemidef_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hM : M.PosSemidef) : Mᵀ.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
  · ext i j
    have hH := congrFun (congrFun hM.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hH
  · have hMv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (star v)
    have hEq : star v ⬝ᵥ (Mᵀ *ᵥ v) = star (star v) ⬝ᵥ (M *ᵥ star v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hEq]
    exact hMv

/-- Kronecker product of two PSD matrices is PSD (direct quadratic-form reduction on `Qubit = Fin 2`). -/
private lemma posSemidef_vecMulVec_kronecker {u : Qubit → ℂ} {τ : QMat} (hτ : τ.PosSemidef) :
    (Matrix.vecMulVec u (star u) ⊗ₖ τ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun w => ?_⟩
  · ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hH := congrFun (congrFun hτ.isHermitian.eq b₁) b₂
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, star_mul', star_star] at hH ⊢
    rw [hH]; ring
  · let y : Qubit → ℂ := fun b => ∑ a : Qubit, star (u a) * w (a, b)
    have hEq : star w ⬝ᵥ ((Matrix.vecMulVec u (star u) ⊗ₖ τ) *ᵥ w) = star y ⬝ᵥ (τ *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, y,
        star_add, star_mul', star_star]
      ring
    rw [hEq]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hτ).2 y

private lemma posSemidef_kronecker_vecMulVec {τ : QMat} {v : Qubit → ℂ} (hτ : τ.PosSemidef) :
    (τ ⊗ₖ Matrix.vecMulVec v (star v)).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun w => ?_⟩
  · ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hH := congrFun (congrFun hτ.isHermitian.eq a₁) a₂
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, star_mul', star_star] at hH ⊢
    rw [hH]; ring
  · let y : Qubit → ℂ := fun a => ∑ b : Qubit, star (v b) * w (a, b)
    have hEq : star w ⬝ᵥ ((τ ⊗ₖ Matrix.vecMulVec v (star v)) *ᵥ w) = star y ⬝ᵥ (τ *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, y,
        star_add, star_mul', star_star]
      ring
    rw [hEq]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hτ).2 y

/-- **Case 2B Automatic PPT (Site-A Common Ray):** Every `|u⟩⟨u| ⊗ τ_B` with `τ_B ⪰ 0` is PPT! -/
theorem case2B_commonRayA_ppt_auto (u : Qubit → ℂ) {τ_B : QMat} (hτ : τ_B.PosSemidef) :
    (Classification.partialTranspose (Matrix.vecMulVec u (star u) ⊗ₖ τ_B)).PosSemidef := by
  have hPT : Classification.partialTranspose (Matrix.vecMulVec u (star u) ⊗ₖ τ_B) =
      Matrix.vecMulVec u (star u) ⊗ₖ τ_Bᵀ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  rw [hPT]
  exact posSemidef_vecMulVec_kronecker (posSemidef_transpose hτ)

/-- **Case 2B Automatic PPT (Site-B Common Ray):** Every `τ_A ⊗ |v⟩⟨v|` with `τ_A ⪰ 0` is PPT! -/
theorem case2B_commonRayB_ppt_auto {τ_A : QMat} (hτ : τ_A.PosSemidef) (v : Qubit → ℂ) :
    (Classification.partialTranspose (τ_A ⊗ₖ Matrix.vecMulVec v (star v))).PosSemidef := by
  have hPT : Classification.partialTranspose (τ_A ⊗ₖ Matrix.vecMulVec v (star v)) =
      τ_A ⊗ₖ Matrix.vecMulVec (star v) (star (star v)) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, star_star]
    ring
  rw [hPT]
  exact posSemidef_kronecker_vecMulVec hτ

/-- `2 × 2` Site-A compression `⟨u|_A Q |u⟩_A` for Case 2B common Site-A ray `|u⟩⟨u| ⊗ τ_B`. -/
def compressSiteA (u : Qubit → ℂ) (Q : Matter) : QMat :=
  Matrix.of fun b₁ b₂ => ∑ a₁ : Qubit, ∑ a₂ : Qubit, star (u a₁) * Q (a₁, b₁) (a₂, b₂) * u a₂

/-- `2 × 2` Site-B compression `⟨v|_B Q |v⟩_B` for Case 2B common Site-B ray `τ_A ⊗ |v⟩⟨v|`. -/
def compressSiteB (v : Qubit → ℂ) (Q : Matter) : QMat :=
  Matrix.of fun a₁ a₂ => ∑ b₁ : Qubit, ∑ b₂ : Qubit, star (v b₁) * Q (a₁, b₁) (a₂, b₂) * v b₂

/-- Exact trace-compression identity for Case 2B Site-A common ray. -/
theorem trace_mul_commonRayA (u : Qubit → ℂ) (τ_B : QMat) (Q : Matter) :
    (Q * (Matrix.vecMulVec u (star u) ⊗ₖ τ_B)).trace = (compressSiteA u Q * τ_B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, compressSiteA,
    Matrix.of_apply]
  ring

/-- Exact trace-compression identity for Case 2B Site-B common ray. -/
theorem trace_mul_commonRayB (τ_A : QMat) (v : Qubit → ℂ) (Q : Matter) :
    (Q * (τ_A ⊗ₖ Matrix.vecMulVec v (star v))).trace = (compressSiteB v Q * τ_A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, compressSiteB,
    Matrix.of_apply]
  ring

/-- Exact native-`ρ` shifted-PT pullback `Q_v(ρM)` on arbitrary trial preparations `σ : Matter`
at literal threshold `δ = 11 / 1000`:
`Tr(Q_v(ρM) * σ) = (11 / 1000) * ‖v‖² * Tr(σ) + vᴴ (Φ_T(σ, ρM))^{Γ_B} v`! -/
def nativeShiftedPTPullback (ctx : QuantumContext B) (ρM : BusMat B) (v : Path → ℂ) : Matter :=
  ((11 / 1000 : ℂ) * (star v ⬝ᵥ v)) • (1 : Matter) +
    ∑ r : Label B, ∑ i : Label B, ∑ j : Label B,
      ρM i j • ((matterBlock ctx.T r j)ᴴ *
        Classification.partialTranspose (Matrix.vecMulVec v (star v)) *
        matterBlock ctx.T r i)

/-- **Exact Trace-Pairing Identity for `nativeShiftedPTPullback` on Arbitrary `σ, ρM, v`:** -/
theorem nativeShiftedPTPullback_trace_eq (ctx : QuantumContext B) (σ : Matter) (ρM : BusMat B)
    (v : Path → ℂ) :
    (nativeShiftedPTPullback ctx ρM v * σ).trace =
      (11 / 1000 : ℂ) * (star v ⬝ᵥ v) * σ.trace +
        star v ⬝ᵥ (Classification.partialTranspose (terminalMatterOf ctx σ ρM) *ᵥ v) := by
  rw [quadForm_partialTranspose_eq_trace, terminalMatterOf_eq_block_sum,
    nativeShiftedPTPullback, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  congr 1
  calc
    ((matterBlock ctx.T r j)ᴴ *
        Classification.partialTranspose (Matrix.vecMulVec v (star v)) *
        matterBlock ctx.T r i * σ).trace
        = (Classification.partialTranspose (Matrix.vecMulVec v (star v)) *
            matterBlock ctx.T r i * σ * (matterBlock ctx.T r j)ᴴ).trace := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
    _ = (Classification.partialTranspose (Matrix.vecMulVec v (star v)) *
          (matterBlock ctx.T r i * σ * (matterBlock ctx.T r j)ᴴ)).trace := by
          simp only [Matrix.mul_assoc]

/-- For normalized `ctx.ω` (`Tr(ω) = 1`), `(nativeShiftedPTPullback ctx ρM v * ω).trace` equals
the exact shifted-PT quadratic form `vᴴ ((terminalMatter ctx ρM)^{Γ_B} + (11/1000) I₄) v`! -/
theorem nativeShiftedPTPullback_trace_omega_eq (ctx : QuantumContext B) (ρM : BusMat B)
    (v : Path → ℂ) :
    (nativeShiftedPTPullback ctx ρM v * ctx.ω.matrix).trace =
      star v ⬝ᵥ
        ((Classification.partialTranspose (terminalMatter ctx ρM) +
          ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)) *ᵥ v) := by
  rw [nativeShiftedPTPullback_trace_eq, terminalMatterOf_self, ctx.ω.trace_one, mul_one]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, add_comm]
  norm_num

private lemma shiftedPT_isHermitian (ctx : QuantumContext B) (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix) +
      ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).IsHermitian := by
  have hM : (terminalMatter ctx ρ.matrix).IsHermitian :=
    (terminalMatter_positive ctx ρ.positive).isHermitian
  have hPT : (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).IsHermitian := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have h := congrFun (congrFun hM.eq (a₁, b₂)) (a₂, b₁)
    simpa [Classification.partialTranspose, Matrix.conjTranspose_apply] using h
  have hId : (((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  exact hPT.add hId

private lemma quadForm_im_zero_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hM : M.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
  have hConj : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij := congrFun (congrFun hM.eq j) i
    simp only [Matrix.conjTranspose_apply] at hij
    rw [hij]
    ring
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hConj)

/-- **Case 2B Site-A `2 × 2` Compressed PSD Dual Return (`δ = 11 / 1000`):**
If `ctx.ω.matrix = |u⟩⟨u| ⊗ τ_B` with `τ_B ⪰ 0`, and for every `v : Path → ℂ` there exist
`A₂ : QMat` (`A₂.PosSemidef`) and `E : Matter` (`(E * ctx.ω.matrix).trace = 0`, in particular any
`E ∈ fullPrepAnnihilator ctx f Ktilde`) such that
`compressSiteA u (nativeShiftedPTPullback ctx ρ.matrix v) = A₂ + compressSiteA u E`,
THEN `(Classification.partialTranspose (terminalMatter ctx ρ.matrix) + (11/1000) I₄).PosSemidef`! -/
theorem case2B_siteA_shiftedPT_of_2x2_dual_cert (ctx : QuantumContext B)
    (ρ : Density (Label B)) (u : Qubit → ℂ) (τ_B : QMat) (hτ : τ_B.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ_B)
    (hDual : ∀ v : Path → ℂ, ∃ (A₂ : QMat) (E : Matter),
      A₂.PosSemidef ∧ (E * ctx.ω.matrix).trace = 0 ∧
      compressSiteA u (nativeShiftedPTPullback ctx ρ.matrix v) = A₂ + compressSiteA u E) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix) +
      ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
  have hHerm := shiftedPT_isHermitian ctx ρ
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v => ?_⟩
  obtain ⟨A₂, E, hA2, hE, hCert⟩ := hDual v
  rw [RCLike.nonneg_iff]
  refine ⟨?_, quadForm_im_zero_of_isHermitian hHerm v⟩
  rw [← nativeShiftedPTPullback_trace_omega_eq, hω, trace_mul_commonRayA, hCert,
    Matrix.add_mul, Matrix.trace_add, ← trace_mul_commonRayA, ← hω, hE, add_zero]
  exact trace_mul_posSemidef_re_nonneg hA2 hτ

/-- **Case 2B Site-B `2 × 2` Compressed PSD Dual Return (`δ = 11 / 1000`):**
Mirror of `case2B_siteA_shiftedPT_of_2x2_dual_cert` for `ctx.ω.matrix = τ_A ⊗ |v_ray⟩⟨v_ray|`. -/
theorem case2B_siteB_shiftedPT_of_2x2_dual_cert (ctx : QuantumContext B)
    (ρ : Density (Label B)) (τ_A : QMat) (hτ : τ_A.PosSemidef) (v_ray : Qubit → ℂ)
    (hω : ctx.ω.matrix = τ_A ⊗ₖ Matrix.vecMulVec v_ray (star v_ray))
    (hDual : ∀ v : Path → ℂ, ∃ (A₂ : QMat) (E : Matter),
      A₂.PosSemidef ∧ (E * ctx.ω.matrix).trace = 0 ∧
      compressSiteB v_ray (nativeShiftedPTPullback ctx ρ.matrix v) = A₂ + compressSiteB v_ray E) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix) +
      ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
  have hHerm := shiftedPT_isHermitian ctx ρ
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v => ?_⟩
  obtain ⟨A₂, E, hA2, hE, hCert⟩ := hDual v
  rw [RCLike.nonneg_iff]
  refine ⟨?_, quadForm_im_zero_of_isHermitian hHerm v⟩
  rw [← nativeShiftedPTPullback_trace_omega_eq, hω, trace_mul_commonRayB, hCert,
    Matrix.add_mul, Matrix.trace_add, ← trace_mul_commonRayB, ← hω, hE, add_zero]
  exact trace_mul_posSemidef_re_nonneg hA2 hτ

/-! ## Section 4: Route-P3 Bridge to Module #126 Schur Domination & Full-Alphabet Master Return -/

/-- **Exact Route-P3 Reconciliation with Module #126:**
Whenever `(Classification.partialTranspose (terminalMatter ctx ρ.matrix) + (11 / 1000) I₄).PosSemidef`
(delivered by Case 2A two-ray ratio pinning OR Case 2B `2 × 2` compressed PSD duality!), Module #126's
exact Cauchy–Binet Schur domination inequality `hDom` holds unconditionally! -/
theorem schur_domination_of_shiftedPT_posSemidef (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B))
    (hShift : (Classification.partialTranspose (terminalMatter ctx ρ.matrix) +
      ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef) :
    ∀ v : Qubit → ℂ,
      -((star v ⬝ᵥ (schurDefect (terminalMatter ctx ρ.matrix) (11 / 1000)).mulVec v).re) ≤
        (1 / 6 : ℝ) * ∑ i : RoutedGramIdx B H hH, ∑ j : RoutedGramIdx B H hH,
          ∑ k : RoutedGramIdx B H hH,
            Complex.normSq (minor3 (schurGramRow3 (routedNativeGram ctx H hH ρ (11 / 1000)) v) i j k) := by
  intro v
  have hMPos : (terminalMatter ctx ρ.matrix).PosSemidef := terminalMatter_positive ctx ρ.positive
  have hδPos : (0 : ℝ) < 11 / 1000 := by norm_num
  have hSchurPos :=
    (partialTranspose_shift_posSemidef_iff_schur_sum_posSemidef _ hMPos (11 / 1000) hδPos).mp hShift
  have hQuad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hSchurPos).2 v
  rw [Matrix.add_mulVec, dotProduct_add, RCLike.nonneg_iff] at hQuad
  have hCB := terminalMatter_schurGram_eq_routed_cauchyBinet ctx H hH hKern ρ (11 / 1000) hδPos.le v
  have hRe : (star v ⬝ᵥ (schurGram (terminalMatter ctx ρ.matrix) (11 / 1000) *ᵥ v)).re +
      (star v ⬝ᵥ (schurDefect (terminalMatter ctx ρ.matrix) (11 / 1000) *ᵥ v)).re ≥ 0 := by
    simpa [Complex.add_re] using hQuad.1
  rw [hCB, Complex.ofReal_re] at hRe
  linarith

/-- **Direct Master Return from Case 2A Ratio Pinning (Wiring into Module #126's Schur Return):** -/
theorem ctx_not_gie_of_case2A_ratio_pin
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (ρ₀ ρ₁ : Matter) (p₀ p₁ : ℝ) (hp0 : 0 ≤ p₀) (hp1 : 0 ≤ p₁) (hSum : p₀ + p₁ = 1)
    (hω : ctx.ω.matrix = (p₀ : ℂ) • ρ₀ + (p₁ : ℂ) • ρ₁)
    (E : Matter) (hE : (E * ctx.ω.matrix).trace = 0)
    (hNz : (E * ρ₀).trace.re ≠ 0 ∨ (E * ρ₁).trace.re ≠ 0)
    (hRatioPSD :
      (Complex.ofReal |(E * ρ₁).trace.re| •
          (Classification.partialTranspose (terminalMatterOf ctx ρ₀ ρ.matrix) +
            ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)) +
        Complex.ofReal |(E * ρ₀).trace.re| •
          (Classification.partialTranspose (terminalMatterOf ctx ρ₁ ρ.matrix) +
            ((11 / 1000 : ℝ) : ℂ) • (1 : Matter))).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hShift := case2A_shiftedPT_of_annihilator_ratio ctx ρ.matrix ρ₀ ρ₁ p₀ p₁ hp0 hp1 hSum hω
    E hE hNz (11 / 1000) hRatioPSD
  exact ctx_not_gie_of_schur_domination m ctx H hH hKern ρ hOut
    (schur_domination_of_shiftedPT_posSemidef ctx H hH hKern ρ hShift)

/-- **Direct Master Return from Case 2B Site-A `2 × 2` Compressed PSD Dual Certificate:** -/
theorem ctx_not_gie_of_case2B_siteA_dual
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (u : Qubit → ℂ) (τ_B : QMat) (hτ : τ_B.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ_B)
    (hDual : ∀ v : Path → ℂ, ∃ (A₂ : QMat) (E : Matter),
      A₂.PosSemidef ∧ (E * ctx.ω.matrix).trace = 0 ∧
      compressSiteA u (nativeShiftedPTPullback ctx ρ.matrix v) = A₂ + compressSiteA u E) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hShift := case2B_siteA_shiftedPT_of_2x2_dual_cert ctx ρ u τ_B hτ hω hDual
  exact ctx_not_gie_of_schur_domination m ctx H hH hKern ρ hOut
    (schur_domination_of_shiftedPT_posSemidef ctx H hH hKern ρ hShift)

/-- **Direct Master Return from Case 2B Site-B `2 × 2` Compressed PSD Dual Certificate:** -/
theorem ctx_not_gie_of_case2B_siteB_dual
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (τ_A : QMat) (hτ : τ_A.PosSemidef) (v_ray : Qubit → ℂ)
    (hω : ctx.ω.matrix = τ_A ⊗ₖ Matrix.vecMulVec v_ray (star v_ray))
    (hDual : ∀ v : Path → ℂ, ∃ (A₂ : QMat) (E : Matter),
      A₂.PosSemidef ∧ (E * ctx.ω.matrix).trace = 0 ∧
      compressSiteB v_ray (nativeShiftedPTPullback ctx ρ.matrix v) = A₂ + compressSiteB v_ray E) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hShift := case2B_siteB_shiftedPT_of_2x2_dual_cert ctx ρ τ_A hτ v_ray hω hDual
  exact ctx_not_gie_of_schur_domination m ctx H hH hKern ρ hOut
    (schur_domination_of_shiftedPT_posSemidef ctx H hH hKern ρ hShift)

/-- **UNIFIED FULL-ALPHABET MASTER PREPARATION-FACE CONSUMER FOR `V2.V.ROWS.Q.2.IGGI_NOCROSS`:**
Uses `quantum_model_to_context_full_alphabet` (preserving ALL primitive local letters,
`wordLetters`, `temporalLetters`, and the exact native mediator density `ρ`) across arbitrary
finite nonempty `B = Fin rest` at literal `11 / 1000`, integrating:
1. **Exit 1 (Cheapest Discriminator — Bare `Tᴴ` Inverse-Population Non-Edge / Anchor Coupling):**
   `Tr(T_{jk} T_{ik}ᴴ * ω) ≠ 0` or `Tr((H_{ba} T_{jk} T_{ik}ᴴ - H_{ji} T_{bk} T_{ak}ᴴ) * ω) ≠ 0` → `False`,
2. **Exit 2 (Clock-Dressed `D^{s₁} Tᴴ D^{s₂}`, `T²`, & Full Signed-Alphabet `W ∈ ctx.G` Obstruction):**
   nonzero `popRow` or `matterRow` on any `X ∈ InQuantumShadowKernel` → `False`,
3. **Exit 3 (Case 2A — Two Independent Product Rays `S_A ⊗ S_B`, Dimension 2 under PPT):**
   - Ratio-pinned `|c₁| • (M₀^{Γ_B} + δ I₄) + |c₀| • (M₁^{Γ_B} + δ I₄) ⪰ 0` via ANY annihilator `E`, OR
   - Unpinned both-rays `(M₀^{Γ_B} + δ I₄) ⪰ 0 ∧ (M₁^{Γ_B} + δ I₄) ⪰ 0` on the actual native `ρ` → `¬ GIE+`,
4. **Exit 4 (Case 2B — Common Local Factor `2 × 2` PSD Cone Face, Site-A OR Site-B):**
   compressed `2 × 2` PSD dual certificate `Q_B(v) = A₂ + E_B` (`A₂ ⪰ 0`, `(E * ω).trace = 0`) → `¬ GIE+`,
5. **Exit 5 (Module #126 Fallback — Direct Native-`ρ` Cauchy–Binet Schur Domination `hDom`):** → `¬ GIE+`! -/
theorem quantum_strict_b2_r2_iggi_nocross_prepFace_not_gie
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hFaceExit : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (H : BusMat (Fin rest)) (hH : H.IsHermitian),
          (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          (∀ i j, i.1 ≠ j.1 → H i j = 0) ∧
          ( -- Exit 1: Bare `Tᴴ` inverse-population non-edge or anchor-coupling obstruction
            (∃ (i j k : Label (Fin rest)), i ≠ j ∧ H j i = 0 ∧
              (matterBlock ctx.T j k * (matterBlock ctx.T i k)ᴴ * ctx.ω.matrix).trace ≠ 0) ∨
            (∃ (a b i j k : Label (Fin rest)), a ≠ b ∧ i ≠ j ∧
              ((H b a • (matterBlock ctx.T j k * (matterBlock ctx.T i k)ᴴ) -
                H j i • (matterBlock ctx.T b k * (matterBlock ctx.T a k)ᴴ)) * ctx.ω.matrix).trace ≠ 0) ∨
            -- Exit 2: Clock-dressed `D^{s₁} Tᴴ D^{s₂}`, `T²`, or general signed-word `W ∈ ctx.G` obstruction
            (∃ (W : Gate (Fin rest)), W ∈ ctx.G ∧
              ∃ (X : BusMat (Fin rest)), InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
                ((∃ k : Label (Fin rest), (popRow W X k * ctx.ω.matrix).trace ≠ 0) ∨
                 (∃ M : Matter, (matterRow W X M * ctx.ω.matrix).trace ≠ 0))) ∨
            -- Exit 3: Case 2A (Two-ray PPT preparation face — ratio-pinned OR unpinned both-rays!)
            (let ρ : Density (Label (Fin rest)) := m.point.mediator.reindex e
             ∃ (ρ₀ ρ₁ : Matter) (p₀ p₁ : ℝ),
               0 ≤ p₀ ∧ 0 ≤ p₁ ∧ p₀ + p₁ = 1 ∧
               ctx.ω.matrix = (p₀ : ℂ) • ρ₀ + (p₁ : ℂ) • ρ₁ ∧
               ((∃ E : Matter, (E * ctx.ω.matrix).trace = 0 ∧
                   ((E * ρ₀).trace.re ≠ 0 ∨ (E * ρ₁).trace.re ≠ 0) ∧
                   (Complex.ofReal |(E * ρ₁).trace.re| •
                       (Classification.partialTranspose (terminalMatterOf ctx ρ₀ ρ.matrix) +
                         ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)) +
                     Complex.ofReal |(E * ρ₀).trace.re| •
                       (Classification.partialTranspose (terminalMatterOf ctx ρ₁ ρ.matrix) +
                         ((11 / 1000 : ℝ) : ℂ) • (1 : Matter))).PosSemidef) ∨
                ((Classification.partialTranspose (terminalMatterOf ctx ρ₀ ρ.matrix) +
                    ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef ∧
                 (Classification.partialTranspose (terminalMatterOf ctx ρ₁ ρ.matrix) +
                    ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef))) ∨
            -- Exit 4: Case 2B (Common local factor `2 × 2` PSD cone face — Site-A OR Site-B!)
            (let ρ : Density (Label (Fin rest)) := m.point.mediator.reindex e
             (∃ (u : Qubit → ℂ) (τ_B : QMat),
                τ_B.PosSemidef ∧ ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ_B ∧
                ∀ v : Path → ℂ, ∃ (A₂ : QMat) (E : Matter),
                  A₂.PosSemidef ∧ (E * ctx.ω.matrix).trace = 0 ∧
                  compressSiteA u (nativeShiftedPTPullback ctx ρ.matrix v) = A₂ + compressSiteA u E) ∨
             (∃ (τ_A : QMat) (v_ray : Qubit → ℂ),
                τ_A.PosSemidef ∧ ctx.ω.matrix = τ_A ⊗ₖ Matrix.vecMulVec v_ray (star v_ray) ∧
                ∀ v : Path → ℂ, ∃ (A₂ : QMat) (E : Matter),
                  A₂.PosSemidef ∧ (E * ctx.ω.matrix).trace = 0 ∧
                  compressSiteB v_ray (nativeShiftedPTPullback ctx ρ.matrix v) = A₂ + compressSiteB v_ray E)) ∨
            -- Exit 5: Direct Module #126 Cauchy–Binet Schur domination on native `ρ`
            (let ρ : Density (Label (Fin rest)) := m.point.mediator.reindex e
             ∀ v : Qubit → ℂ,
               -((star v ⬝ᵥ (schurDefect (terminalMatter ctx ρ.matrix) (11 / 1000)).mulVec v).re) ≤
                 (1 / 6 : ℝ) * ∑ i : RoutedGramIdx (Fin rest) H hH, ∑ j : RoutedGramIdx (Fin rest) H hH,
                   ∑ k : RoutedGramIdx (Fin rest) H hH,
                     Complex.normSq (minor3 (schurGramRow3 (routedNativeGram ctx H hH ρ (11 / 1000)) v) i j k)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, primitiveLetters, wordLetters, temporalLetters,
    hω, hPrim, hWmap, hTmap, _hWordMem, _hTempMem, hCirc, hTempCirc, hT, hOut⟩ :=
    quantum_model_to_context_full_alphabet kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, _hd, _hn, hKern, _hCross, hExit⟩ :=
    hFaceExit rest hrest e ctx primitiveLetters wordLetters temporalLetters
      hω hPrim hWmap hTmap hCirc hTempCirc hT
  let ρ : Density (Label (Fin rest)) := m.point.mediator.reindex e
  have hOut' : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix :=
    hOut.symm
  rcases hExit with hBareNE | hBareAnc | hSignedObs | hCase2A | hCase2B | hDom
  · obtain ⟨i, j, k, hij, hNonEdge, hNe⟩ := hBareNE
    exact False.elim (hNe (ctx_bare_Tadj_popRow_nonEdge_trace_zero ctx H hKern i j k hij hNonEdge))
  · obtain ⟨a, b, i, j, k, hab, hij, hNe⟩ := hBareAnc
    exact False.elim (hNe (ctx_bare_Tadj_popRow_anchorCoupling_trace_zero ctx H hKern a b i j k hab hij))
  · obtain ⟨W, hW, X, hX, hViol⟩ := hSignedObs
    rcases hViol with ⟨k, hPop⟩ | ⟨M, hMat⟩
    · exact False.elim (hPop (ctx_signedWord_popRow_trace_zero ctx W hW X hX k))
    · exact False.elim (hMat (ctx_signedWord_matterRow_trace_zero ctx W hW X hX M))
  · obtain ⟨ρ₀, ρ₁, p₀, p₁, hp0, hp1, hSum, hω2A, h2ACase⟩ := hCase2A
    rcases h2ACase with ⟨E, hE, hNz, hRatioPSD⟩ | ⟨h0, h1⟩
    · exact ctx_not_gie_of_case2A_ratio_pin m ctx H hH hKern ρ hOut'
        ρ₀ ρ₁ p₀ p₁ hp0 hp1 hSum hω2A E hE hNz hRatioPSD
    · have hShift := case2A_shiftedPT_of_both_rays ctx ρ.matrix ρ₀ ρ₁ p₀ p₁ hp0 hp1 hSum hω2A
        (11 / 1000) h0 h1
      exact ctx_not_gie_of_schur_domination m ctx H hH hKern ρ hOut'
        (schur_domination_of_shiftedPT_posSemidef ctx H hH hKern ρ hShift)
  · rcases hCase2B with ⟨u, τ_B, hτ, hωA, hDual⟩ | ⟨τ_A, v_ray, hτ, hωB, hDual⟩
    · exact ctx_not_gie_of_case2B_siteA_dual m ctx H hH hKern ρ hOut' u τ_B hτ hωA hDual
    · exact ctx_not_gie_of_case2B_siteB_dual m ctx H hH hKern ρ hOut' τ_A hτ v_ray hωB hDual
  · exact ctx_not_gie_of_schur_domination m ctx H hH hKern ρ hOut' hDom

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossPrepFace
