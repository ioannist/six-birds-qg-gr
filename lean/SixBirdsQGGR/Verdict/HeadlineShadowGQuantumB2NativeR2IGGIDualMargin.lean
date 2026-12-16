import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIInverseOrbit

/-! # Strict-B2 Rank-2 Cross-Order-Edge IG/GI Full-Alphabet Dual Shifted-PT Margin Certificate

**Wave:** `WAVE-20261201-IGGI-A-FULL-ALPHABET-DUAL-MARGIN-NEON`
**Leaf:** `V2.V.ROWS.Q.2.IGGI_A`
**Route:** `ROUTE-B2-R2-IGGI-FULL-ALPHABET-DUAL-MARGIN`

## Architecture & Scope (Universal over arbitrary finite nonempty `B`, faithful AND singular `ω`)

1. **Section 1 — Exact Dual Shifted-PT Pullback `Q_{v,z}` & Support-Face Conic Certificate:**
   - Defines `sectorMatterOp ctx z r := ∑ i, z i • matterBlock ctx.T r i` and the exact `4 × 4`
     Hermitian pullback matrix on preparations
     `shiftedPTPullback ctx v z := (11 / 1000 : ℂ) • 1 + ∑ r, (sectorMatterOp ctx z r)ᴴ * PT(|v⟩⟨v|) * sectorMatterOp ctx z r`.
   - Proves exact Frobenius/trace self-adjointness of `Classification.partialTranspose`, exact
     trace-pairing identity
     `(shiftedPTPullback ctx v z * σ).trace = (11/1000) * σ.trace + ⟨v, PT(Φ_T(σ, z zᴴ)) v⟩`,
     and exact Hermitianity `shiftedPTPullback_isHermitian`.
   - Packages the concrete real-linear preparation annihilator space
     `fullPrepAnnihilator ctx f Ktilde` combining:
     (i) `hermOperatorKernelSpan ctx` (all signed words in `ctx.G`, both terminal and temporal),
     (ii) comparison-commutant annihilators from `Commute Ktilde ctx.ω.matrix`, and
     (iii) weighted reached-comparison annihilators from
           `reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ 1) = (Ktilde * ctx.ω.matrix) ⊗ₖ diag f`.
   - Proves **support-face dual certificate soundness** (`shiftedPTPullback_trace_re_nonneg_of_face_dual_cert`)
     covering BOTH faithful (`P = 1`) and singular (`P * ω * P = ω`, e.g., `P = kerProj R` for PSD
     `R ∈ hermOperatorKernelSpan ctx` or `supp(ω)`) preparations:
     `P * Q_{v,z} * P = P * (A + B^{Γ_B} + E) * P` (`A, B ⪰ 0`, `E ∈ fullPrepAnnihilator ctx f Ktilde`)
     implies `0 ≤ (Q_{v,z} * ctx.ω.matrix).trace.re`.
   - Proves the exact sector-wise lift (`shiftedMarginPencilSector_posSemidef_of_pullback_nonneg`):
     nonnegativity of `(shiftedPTPullback ctx v z * ctx.ω.matrix).trace.re` for every unit `z`
     supported in sign sector `s ∈ {1, -1}` is equivalent to
     `(shiftedMarginPencilSector ctx H f s v).PosSemidef`.

2. **Section 2 — Opposite-Site Monomial Label-Indexed Block Pullbacks (`M_A ⊗ U_iᴴ M_B U_i` & Dual):**
   - Proves exact permutation-cancelling pullback identities for arbitrary monomial Site-B and
     Site-A letters:
     `(localLiftB ((1 ⊗ V) * diagControlledA U))ᴴ * ((M_A ⊗ M_B) ⊗ 1) * localLiftB ((1 ⊗ V) * diagControlledA U)`
     `= labelIndexedBlockB M_A M_B U` (`= ∑_i (M_A ⊗ U_iᴴ M_B U_i) ⊗ E_{ii}`),
     and the Alice mirror `labelIndexedBlockA M_A M_B U`.
   - Wires directly into `ctx_IG_siteB_letter_monomial_block` and `ctx_GI_siteA_letter_monomial_block`
     (`hFull + 7 ≤ paired_rank + cross-order H-edge`) to prove that EVERY `Wᴴ * labelIndexedBlock * W`
     (`W ∈ ctx.G`) lands in `signedObsSpan ctx` and contracts against every kernel probe into
     `operatorKernelSpan ctx` (and `hermOperatorKernelSpan ctx` for Hermitian `M_A, M_B`).

3. **Section 3 — Full Native Alphabet Extraction (`word` + `temporalWord`) & Unconditional Monomial-Product Circuit Closure:**
   - Extracts BOTH `wordLetters` (`localCircuit wordLetters = ctx.T`) AND `temporalLetters`
     (`localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB`) plus all primitive letters
     directly into `ctx.G` (`quantum_model_to_context_full_alphabet`).
   - Proves exact unitary-monomial permutation extraction (`unitary_monomial_perm_phase`) and closure
     of `IsMonomialProductGate` under `1`, monomial Site-A/Site-B letters, and `localCircuit`.
   - Proves **unconditional** explicit global dual certificate `(A = (11/1000) • 1, B ⪰ 0, E = 0)`
     for every `IsMonomialProductGate ctx.T`, and hence **100% unconditional closure** whenever
     BOTH `IG` and `GI` satisfy `hFull + 7 ≤ paired_rank` under a cross-order `H`-edge
     (directly excluding any local-circuit lift of Codex's paired-rank-7 5-bus control!).

4. **Section 4 — Master Return Consumers Feeding Original `V2.V.ROWS.Q.2.IGGI_A` Target:**
   - `quantum_strict_b2_r2_iggi_cross_not_gie_of_both_sites_paired_rank_seven` (unconditional!).
   - `quantum_strict_b2_r2_iggi_cross_not_gie_of_face_dual_certificate` (general asymmetric `IG`/`GI`
     consumer at the unchanged `1/100 + 1/1000` margin, with the remaining uniform `(P, A, B, E)`
     construction explicitly exposed and zero FS1 hiding).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIDualMargin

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

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Exact Dual Shifted-PT Pullback `Q_{v,z}` & Support-Face Conic Certificate -/

/-- The `4 × 4` matter Kraus operator `T_{r, z} = ∑_i z_i • T_{r, i}` obtained by contracting
output label `r` of `ctx.T` against a mediator vector `z : Label B → ℂ`. -/
def sectorMatterOp (ctx : QuantumContext B) (z : Label B → ℂ) (r : Label B) : Matter :=
  ∑ i : Label B, z i • matterBlock ctx.T r i

/-- The exact `4 × 4` Hermitian pullback matrix `Q_{v, z}` on input preparations `σ : Matter`
for a matter test vector `v : Path → ℂ` and mediator vector `z : Label B → ℂ`:
`Q_{v, z} = (11 / 1000) • 1 + ∑_r (T_{r, z})ᴴ * (|v⟩⟨v|)^{Γ_B} * T_{r, z}`. -/
def shiftedPTPullback (ctx : QuantumContext B) (v : Path → ℂ) (z : Label B → ℂ) : Matter :=
  (11 / 1000 : ℂ) • (1 : Matter) +
    ∑ r : Label B,
      (sectorMatterOp ctx z r)ᴴ *
        Classification.partialTranspose (Matrix.vecMulVec v (star v)) *
        sectorMatterOp ctx z r

/-- `Classification.partialTranspose` is Hermitian-preserving. -/
theorem partialTranspose_isHermitian (M : Matter) (hM : M.IsHermitian) :
    (Classification.partialTranspose M).IsHermitian := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have h := congrFun (congrFun hM.eq (a₁, b₂)) (a₂, b₁)
  simpa [Classification.partialTranspose, Matrix.conjTranspose_apply] using h

/-- `Classification.partialTranspose` is self-adjoint under the Frobenius/trace pairing:
`Tr(M^{Γ_B} * N) = Tr(M * N^{Γ_B})`. -/
theorem trace_partialTranspose_mul (M N : Matter) :
    (Classification.partialTranspose M * N).trace =
      (M * Classification.partialTranspose N).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Classification.partialTranspose,
    Fintype.sum_prod_type]
  -- Left: ∑ a₁, ∑ b₁, ∑ a₂, ∑ b₂, M (a₁, b₂) (a₂, b₁) * N (a₂, b₂) (a₁, b₁)
  -- Right: ∑ a₁, ∑ b₁, ∑ a₂, ∑ b₂, M (a₁, b₁) (a₂, b₂) * N (a₂, b₁) (a₁, b₂)
  -- Swapping b₁ ↔ b₂ transforms left identically into right!
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  calc
    (∑ b₁ : Qubit, ∑ a₂ : Qubit, ∑ b₂ : Qubit, M (a₁, b₂) (a₂, b₁) * N (a₂, b₂) (a₁, b₁))
        = ∑ a₂ : Qubit, ∑ b₁ : Qubit, ∑ b₂ : Qubit, M (a₁, b₂) (a₂, b₁) * N (a₂, b₂) (a₁, b₁) := by
          rw [Finset.sum_comm]
    _ = ∑ a₂ : Qubit, ∑ b₂ : Qubit, ∑ b₁ : Qubit, M (a₁, b₂) (a₂, b₁) * N (a₂, b₂) (a₁, b₁) := by
          refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
    _ = ∑ b₂ : Qubit, ∑ a₂ : Qubit, ∑ b₁ : Qubit, M (a₁, b₂) (a₂, b₁) * N (a₂, b₂) (a₁, b₁) := by
          rw [Finset.sum_comm]

/-- `Classification.partialTranspose` is an involution: `(M^{Γ_B})^{Γ_B} = M`. -/
theorem partialTranspose_involutive (M : Matter) :
    Classification.partialTranspose (Classification.partialTranspose M) = M := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rfl

/-- Exact quadratic-form / trace pairing for partial transpose:
`vᴴ * M^{Γ_B} * v = Tr((|v⟩⟨v|)^{Γ_B} * M)`. -/
theorem quadForm_partialTranspose_eq_trace (M : Matter) (v : Path → ℂ) :
    star v ⬝ᵥ (Classification.partialTranspose M *ᵥ v) =
      (Classification.partialTranspose (Matrix.vecMulVec v (star v)) * M).trace := by
  rw [trace_partialTranspose_mul]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring

/-- `shiftedPTPullback ctx v z` is Hermitian for every `v : Path → ℂ` and `z : Label B → ℂ`. -/
theorem shiftedPTPullback_isHermitian (ctx : QuantumContext B) (v : Path → ℂ) (z : Label B → ℂ) :
    (shiftedPTPullback ctx v z).IsHermitian := by
  have h1 : ((11 / 1000 : ℂ) • (1 : Matter)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    have hs : star (11 / 1000 : ℂ) = (11 / 1000 : ℂ) := by norm_num
    rw [hs]
  have hvv : (Matrix.vecMulVec v (star v)).IsHermitian := by
    ext p q; simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  have hpt : (Classification.partialTranspose (Matrix.vecMulVec v (star v))).IsHermitian :=
    partialTranspose_isHermitian _ hvv
  have hSum :
      (∑ r : Label B,
        (sectorMatterOp ctx z r)ᴴ *
          Classification.partialTranspose (Matrix.vecMulVec v (star v)) *
          sectorMatterOp ctx z r).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hpt.eq, Matrix.mul_assoc]
  exact h1.add hSum

/-- Exact Kraus formula for `partialTraceRight (ctx.T * (σ ⊗ₖ |z⟩⟨z|) * ctx.Tᴴ)`:
it equals `∑ r, sectorMatterOp ctx z r * σ * (sectorMatterOp ctx z r)ᴴ`. -/
theorem partialTraceRight_rankOne_eq_kraus_sum (ctx : QuantumContext B) (σ : Matter)
    (z : Label B → ℂ) :
    partialTraceRight (ctx.T * (σ ⊗ₖ Matrix.vecMulVec z (star z)) * ctx.Tᴴ) =
      ∑ r : Label B, sectorMatterOp ctx z r * σ * (sectorMatterOp ctx z r)ᴴ := by
  ext p q
  simp only [partialTraceRight, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hOp (x y : Path) :
      sectorMatterOp ctx z r x y = ∑ i : Label B, z i * ctx.T (x, r) (y, i) := by
    simp [sectorMatterOp, matterBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hStep (j : Label B) :
      (ctx.T * (σ ⊗ₖ Matrix.vecMulVec z (star z))) (p, r) (b, j) =
        ∑ a : Path, ∑ i : Label B, ctx.T (p, r) (a, i) * (σ a b * (z i * star (z j))) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]
  simp_rw [hStep]
  simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, hOp, star_sum, star_mul']
  rw [Finset.sum_mul]
  calc
    (∑ j : Label B,
        (∑ a : Path, ∑ i : Label B,
          ctx.T (p, r) (a, i) * (σ a b * (z i * star (z j)))) * star (ctx.T (q, r) (b, j)))
        = ∑ j : Label B, ∑ a : Path, ∑ i : Label B,
            ctx.T (p, r) (a, i) * σ a b * z i * star (z j) * star (ctx.T (q, r) (b, j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ a : Path, ∑ j : Label B, ∑ i : Label B,
          ctx.T (p, r) (a, i) * σ a b * z i * star (z j) * star (ctx.T (q, r) (b, j)) :=
        Finset.sum_comm
    _ = ∑ a : Path,
          (∑ i : Label B, z i * ctx.T (p, r) (a, i)) * σ a b *
            (∑ j : Label B, star (z j) * star (ctx.T (q, r) (b, j))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring

/-- **Exact Trace-Pairing Identity for `shiftedPTPullback` (`Q_{v, z}`):**
For EVERY preparation matrix `σ : Matter`, test vector `v : Path → ℂ`, and mediator vector
`z : Label B → ℂ`,
`Tr(Q_{v, z} * σ) = (11 / 1000) * Tr(σ) + vᴴ * (Φ_T(σ, |z⟩⟨z|))^{Γ_B} * v`. -/
theorem shiftedPTPullback_trace_eq_shifted_quadForm (ctx : QuantumContext B)
    (σ : Matter) (v : Path → ℂ) (z : Label B → ℂ) :
    (shiftedPTPullback ctx v z * σ).trace =
      (11 / 1000 : ℂ) * σ.trace +
        star v ⬝ᵥ
          (Classification.partialTranspose
            (partialTraceRight (ctx.T * (σ ⊗ₖ Matrix.vecMulVec z (star z)) * ctx.Tᴴ)) *ᵥ v) := by
  rw [quadForm_partialTranspose_eq_trace, partialTraceRight_rankOne_eq_kraus_sum]
  rw [shiftedPTPullback, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc
    ((sectorMatterOp ctx z r)ᴴ *
        Classification.partialTranspose (Matrix.vecMulVec v (star v)) *
        sectorMatterOp ctx z r * σ).trace
        = (Classification.partialTranspose (Matrix.vecMulVec v (star v)) *
            sectorMatterOp ctx z r * σ * (sectorMatterOp ctx z r)ᴴ).trace := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
    _ = (Classification.partialTranspose (Matrix.vecMulVec v (star v)) *
          (sectorMatterOp ctx z r * σ * (sectorMatterOp ctx z r)ᴴ)).trace := by
          simp only [Matrix.mul_assoc]

/-- **PSD Trace Pairing Nonnegativity:** For any two PSD matrices `A, S : CMatrix ι ι`,
`0 ≤ (A * S).trace.re`. -/
theorem trace_mul_posSemidef_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A S : CMatrix ι ι} (hA : A.PosSemidef) (hS : S.PosSemidef) :
    0 ≤ (A * S).trace.re := by
  let hSh := hS.isHermitian
  let U : CMatrix ι ι := hSh.eigenvectorUnitary
  let ev : ι → ℝ := hSh.eigenvalues
  have hSpec : S = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hSh.spectral_theorem
  have hEvNN : ∀ k : ι, 0 ≤ ev k := fun k => hS.eigenvalues_nonneg k
  have hTr : (A * S).trace = ∑ k : ι, (ev k : ℂ) * ((Uᴴ * A * U) k k) := by
    calc
      (A * S).trace = (A * (U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ)).trace := by
            rw [hSpec]
      _ = ((Uᴴ * A * U) * Matrix.diagonal (fun k => (ev k : ℂ))).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * (U * Matrix.diagonal (fun k => (ev k : ℂ)))) Uᴴ]
            simp only [Matrix.mul_assoc]
      _ = ∑ k : ι, (Uᴴ * A * U) k k * (ev k : ℂ) := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
      _ = ∑ k : ι, (ev k : ℂ) * ((Uᴴ * A * U) k k) :=
            Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hUAU : (Uᴴ * A * U).PosSemidef := hA.conjTranspose_mul_mul_same U
  rw [hTr, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  have hDiag : 0 ≤ ((Uᴴ * A * U) k k).re := by
    have hDot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hUAU).2 (Pi.single k 1)
    have hEq : star (Pi.single k (1 : ℂ)) ⬝ᵥ ((Uᴴ * A * U) *ᵥ Pi.single k 1) =
        (Uᴴ * A * U) k k := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hEq] at hDot
    exact (RCLike.nonneg_iff.mp hDot).1
  have hMulRe : ((ev k : ℂ) * (Uᴴ * A * U) k k).re = ev k * ((Uᴴ * A * U) k k).re := by
    simp [Complex.mul_re]
  rw [hMulRe]
  exact mul_nonneg (hEvNN k) hDiag

/-- **Concrete Full Preparation Annihilator Space `fullPrepAnnihilator ctx f Ktilde`:**
The real-linear subspace of `Matter` generated by ALL native linear equations `ℰ(ω) = 0`:
1. `hermOperatorKernelSpan ctx` (Hermitianized operator-kernel rows across the ENTIRE signed
   alphabet `ctx.G`, including terminal letters, temporal letters, and opposite-site monomial
   label-indexed block pullbacks),
2. Hermitianized comparison-commutant annihilators
   `(Ktilde * M - M * Ktilde) + (Ktilde * M - M * Ktilde)ᴴ` and
   `I • ((Ktilde * M - M * Ktilde) - (Ktilde * M - M * Ktilde)ᴴ)`,
3. Hermitianized weighted reached-comparison annihilators
   `M * (orderSign r • T_{r,i} - f i • (T_{r,i} * Ktilde))` (real & imaginary parts). -/
def orderSign (r : Label B) : ℂ := if r.1 = 0 then 1 else -1

/-- Concrete generators of `fullPrepAnnihilator ctx f Ktilde`. -/
def fullPrepAnnihilator (ctx : QuantumContext B) (f : Label B → ℂ) (Ktilde : Matter) :
    Submodule ℝ Matter :=
  hermOperatorKernelSpan ctx ⊔
    Submodule.span ℝ (Set.range fun M : Matter =>
      (Ktilde * M - M * Ktilde) + (Ktilde * M - M * Ktilde)ᴴ) ⊔
    Submodule.span ℝ (Set.range fun M : Matter =>
      Complex.I • ((Ktilde * M - M * Ktilde) - (Ktilde * M - M * Ktilde)ᴴ)) ⊔
    Submodule.span ℝ (Set.range fun p : Matter × Label B × Label B =>
      let D := p.1 * (orderSign p.2.1 • matterBlock ctx.T p.2.1 p.2.2 -
        f p.2.2 • (matterBlock ctx.T p.2.1 p.2.2 * Ktilde))
      D + Dᴴ) ⊔
    Submodule.span ℝ (Set.range fun p : Matter × Label B × Label B =>
      let D := p.1 * (orderSign p.2.1 • matterBlock ctx.T p.2.1 p.2.2 -
        f p.2.2 • (matterBlock ctx.T p.2.1 p.2.2 * Ktilde))
      Complex.I • (D - Dᴴ))

/-- Every element of `hermOperatorKernelSpan ctx` lies in `fullPrepAnnihilator ctx f Ktilde`. -/
theorem hermOperatorKernelSpan_le_fullPrepAnnihilator (ctx : QuantumContext B)
    (f : Label B → ℂ) (Ktilde : Matter) :
    hermOperatorKernelSpan ctx ≤ fullPrepAnnihilator ctx f Ktilde := by
  intro E hE
  exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.mem_sup_left hE)))

private lemma orderSign_mul_block_omega_eq (ctx : QuantumContext B)
    (f : Label B → ℂ) (Ktilde : Matter)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (r i : Label B) :
    orderSign r • (matterBlock ctx.T r i * ctx.ω.matrix) =
      f i • (matterBlock ctx.T r i * Ktilde * ctx.ω.matrix) := by
  have hTunit : ctx.T * ctx.Tᴴ = 1 := (ctx.hG_unit ctx.T ctx.hT_mem).2
  have hEq :
      outputOrderSign (M := Label B) Prod.fst *
        ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      ctx.T * ((Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) := by
    have hMul := congrArg (fun M => ctx.T * M) hCompare
    dsimp only [reachedOrderReflection] at hMul
    calc
      outputOrderSign (M := Label B) Prod.fst * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))
          = (ctx.T * ctx.Tᴴ) * outputOrderSign (M := Label B) Prod.fst *
              ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) := by
            rw [hTunit, Matrix.one_mul]
      _ = ctx.T * (ctx.Tᴴ * outputOrderSign (M := Label B) Prod.fst * ctx.T *
            (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) := by
            simp only [Matrix.mul_assoc]
      _ = ctx.T * ((Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) := by
            simpa only [Matrix.mul_assoc] using hMul
  ext p q
  have hEnt := congrFun (congrFun hEq (p, r)) (q, i)
  have hLHS :
      (outputOrderSign (M := Label B) Prod.fst *
          ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) (p, r) (q, i) =
        orderSign r * (matterBlock ctx.T r i * ctx.ω.matrix) p q := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hRow (a : Path) (m : Label B) :
        (outputOrderSign (M := Label B) Prod.fst * ctx.T) (p, r) (a, m) =
          orderSign r * ctx.T (p, r) (a, m) := by
      simp [outputOrderSign, Matrix.diagonal_mul, orderSign]
    simp_rw [hRow]
    have hInner (a : Path) :
        (∑ m : Label B,
            (orderSign r * ctx.T (p, r) (a, m)) * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) (a, m) (q, i)) =
          orderSign r * (ctx.T (p, r) (a, i) * ctx.ω.matrix a q) := by
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]; ring
      · intro m _ hmi
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hmi]
      · simp
    simp_rw [hInner, ← Finset.mul_sum]
    rfl
  have hRHS :
      (ctx.T * ((Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)) (p, r) (q, i) =
        f i * (matterBlock ctx.T r i * Ktilde * ctx.ω.matrix) p q := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hInner (a : Path) :
        (∑ m : Label B,
            ctx.T (p, r) (a, m) * ((Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) (a, m) (q, i)) =
          f i * (ctx.T (p, r) (a, i) * (Ktilde * ctx.ω.matrix) a q) := by
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq]; ring
      · intro m _ hmi
        simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hmi]
      · simp
    simp_rw [hInner, ← Finset.mul_sum]
    rw [Matrix.mul_assoc]
    rfl
  rw [hLHS, hRHS] at hEnt
  simpa only [Matrix.smul_apply, smul_eq_mul] using hEnt

/-- **Soundness of `fullPrepAnnihilator ctx f Ktilde`:**
Every `E ∈ fullPrepAnnihilator ctx f Ktilde` satisfies `(E * ctx.ω.matrix).trace = 0`! -/
theorem fullPrepAnnihilator_trace_zero (ctx : QuantumContext B)
    (f : Label B → ℂ) (Ktilde : Matter) (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    {E : Matter} (hE : E ∈ fullPrepAnnihilator ctx f Ktilde) :
    (E * ctx.ω.matrix).trace = 0 := by
  -- Use `Submodule.mem_sup` decomposition on the 5 summands
  have hZeroOfPair (D : Matter) (hD : (D * ctx.ω.matrix).trace = 0) :
      ((D + Dᴴ) * ctx.ω.matrix).trace = 0 ∧
      ((Complex.I • (D - Dᴴ)) * ctx.ω.matrix).trace = 0 := by
    have hDH : (Dᴴ * ctx.ω.matrix).trace = 0 := by
      have hConj : (Dᴴ * ctx.ω.matrix).trace = star (D * ctx.ω.matrix).trace := by
        calc
          (Dᴴ * ctx.ω.matrix).trace = (Dᴴ * ctx.ω.matrixᴴ).trace := by
                rw [ctx.ω.positive.isHermitian.eq]
          _ = ((ctx.ω.matrix * D)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
          _ = star (ctx.ω.matrix * D).trace := Matrix.trace_conjTranspose _
          _ = star (D * ctx.ω.matrix).trace := by rw [Matrix.trace_mul_comm]
      rw [hConj, hD, star_zero]
    constructor
    · rw [Matrix.add_mul, Matrix.trace_add, hD, hDH, add_zero]
    · rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub, hD, hDH,
        sub_zero, smul_zero]
  have hLinear : ∀ S : Submodule ℝ Matter,
      (∀ x ∈ S, (x * ctx.ω.matrix).trace = 0) →
      ∀ T : Submodule ℝ Matter,
      (∀ x ∈ T, (x * ctx.ω.matrix).trace = 0) →
      ∀ x ∈ S ⊔ T, (x * ctx.ω.matrix).trace = 0 := by
    intro S hS T hT x hx
    rcases Submodule.mem_sup.mp hx with ⟨s, hs, t, ht, rfl⟩
    rw [Matrix.add_mul, Matrix.trace_add, hS s hs, hT t ht, add_zero]
  have hSpan : ∀ (gen : Set Matter),
      (∀ g ∈ gen, (g * ctx.ω.matrix).trace = 0) →
      ∀ x ∈ Submodule.span ℝ gen, (x * ctx.ω.matrix).trace = 0 := by
    intro gen hgen x hx
    refine Submodule.span_induction (p := fun y _ => (y * ctx.ω.matrix).trace = 0) ?_ ?_ ?_ ?_ hx
    · exact hgen
    · simp
    · intro a b _ _ ha hb; rw [Matrix.add_mul, Matrix.trace_add, ha, hb, add_zero]
    · intro r a _ ha
      have hEq : (r • a) * ctx.ω.matrix = (r : ℂ) • (a * ctx.ω.matrix) := by
        ext p q; simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc]
      rw [hEq, Matrix.trace_smul, ha, smul_zero]
  have hCommZero (M : Matter) : ((Ktilde * M - M * Ktilde) * ctx.ω.matrix).trace = 0 := by
    rw [Matrix.sub_mul, Matrix.trace_sub]
    have hEq : (Ktilde * M * ctx.ω.matrix).trace = (M * Ktilde * ctx.ω.matrix).trace := by
      calc
        (Ktilde * M * ctx.ω.matrix).trace = (M * (ctx.ω.matrix * Ktilde)).trace := by
              rw [Matrix.mul_assoc, Matrix.trace_mul_comm Ktilde, Matrix.mul_assoc]
        _ = (M * (Ktilde * ctx.ω.matrix)).trace := by rw [hComm.eq]
        _ = (M * Ktilde * ctx.ω.matrix).trace := by rw [Matrix.mul_assoc]
    rw [hEq, sub_self]
  have hCmpZero (M : Matter) (r i : Label B) :
      ((M * (orderSign r • matterBlock ctx.T r i -
          f i • (matterBlock ctx.T r i * Ktilde))) * ctx.ω.matrix).trace = 0 := by
    have hMul :
        (M * (orderSign r • matterBlock ctx.T r i -
            f i • (matterBlock ctx.T r i * Ktilde))) * ctx.ω.matrix = 0 := by
      rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
        orderSign_mul_block_omega_eq ctx f Ktilde hCompare r i, sub_self, Matrix.mul_zero]
    rw [hMul, Matrix.trace_zero]
  refine hLinear _ (hLinear _ (hLinear _ (hLinear _ ?_ _ ?_) _ ?_) _ ?_) _ ?_ E hE
  · intro x hx
    rw [Matrix.trace_mul_comm]
    exact ctx_hermOperatorKernelSpan_trace_zero ctx hx
  · refine hSpan _ ?_
    rintro _ ⟨M, rfl⟩
    exact (hZeroOfPair _ (hCommZero M)).1
  · refine hSpan _ ?_
    rintro _ ⟨M, rfl⟩
    exact (hZeroOfPair _ (hCommZero M)).2
  · refine hSpan _ ?_
    rintro _ ⟨⟨M, r, i⟩, rfl⟩
    exact (hZeroOfPair _ (hCmpZero M r i)).1
  · refine hSpan _ ?_
    rintro _ ⟨⟨M, r, i⟩, rfl⟩
    exact (hZeroOfPair _ (hCmpZero M r i)).2

/-- **Support-Face Dual Shifted-PT Preparation Certificate (`Q_{v,z} = A + B^{Γ_B} + E` on `P`):**
Works identically for BOTH faithful (`P = 1`) and singular (`P * ω * P = ω`, e.g., `P = kerProj R`)
preparations `ctx.ω` across arbitrary finite nonempty `B`!
If on a support-confining face `P` (`P * ctx.ω.matrix * P = ctx.ω.matrix`),
`P * Q_{v, z} * P = P * (A + B^{Γ_B} + E) * P` with `A ⪰ 0`, `B ⪰ 0`, and
`(E * ctx.ω.matrix).trace = 0` (in particular any `E ∈ fullPrepAnnihilator ctx f Ktilde`),
then `0 ≤ (shiftedPTPullback ctx v z * ctx.ω.matrix).trace.re`! -/
private lemma vecMulVec_star_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) :
    (Matrix.vecMulVec u (star u)).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun w => ?_⟩
  · ext i j; simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  · have hEq : star w ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ w) =
        star (star u ⬝ᵥ w) * (star u ⬝ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hEq, RCLike.nonneg_iff]
    set c : ℂ := star u ⬝ᵥ w
    constructor
    · change 0 ≤ (star c * c).re
      have hRe : (star c * c).re = c.re * c.re + c.im * c.im := by
        simp [Complex.mul_re]
      rw [hRe]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · change (star c * c).im = 0
      simp [Complex.mul_im]
      ring

private lemma isHermitian_quadForm_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hM : M.IsHermitian) (x : ι → ℂ) :
    (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
  have hConj : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij := congrFun (congrFun hM.eq j) i
    simp only [Matrix.conjTranspose_apply] at hij
    rw [hij]
    ring
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hConj)

theorem shiftedPTPullback_trace_re_nonneg_of_face_dual_cert (ctx : QuantumContext B)
    (v : Path → ℂ) (z : Label B → ℂ)
    (P : Matter) (hPω : P * ctx.ω.matrix * P = ctx.ω.matrix)
    (A Bmat E : Matter) (hA : A.PosSemidef) (hB : Bmat.PosSemidef)
    (hE : (E * ctx.ω.matrix).trace = 0)
    (hCert : P * shiftedPTPullback ctx v z * P =
      P * (A + Classification.partialTranspose Bmat + E) * P) :
    0 ≤ (shiftedPTPullback ctx v z * ctx.ω.matrix).trace.re := by
  have hTrP (X : Matter) : (X * (P * ctx.ω.matrix * P)).trace = ((P * X * P) * ctx.ω.matrix).trace := by
    calc
      (X * (P * ctx.ω.matrix * P)).trace
          = ((X * P * ctx.ω.matrix) * P).trace := by simp only [Matrix.mul_assoc]
      _ = (P * (X * P * ctx.ω.matrix)).trace := Matrix.trace_mul_comm _ P
      _ = ((P * X * P) * ctx.ω.matrix).trace := by simp only [Matrix.mul_assoc]
  have hTrEq :
      (shiftedPTPullback ctx v z * ctx.ω.matrix).trace =
        ((A + Classification.partialTranspose Bmat + E) * ctx.ω.matrix).trace := by
    calc
      (shiftedPTPullback ctx v z * ctx.ω.matrix).trace
          = (shiftedPTPullback ctx v z * (P * ctx.ω.matrix * P)).trace := by rw [hPω]
      _ = ((P * shiftedPTPullback ctx v z * P) * ctx.ω.matrix).trace := hTrP _
      _ = ((P * (A + Classification.partialTranspose Bmat + E) * P) * ctx.ω.matrix).trace := by
            rw [hCert]
      _ = ((A + Classification.partialTranspose Bmat + E) * (P * ctx.ω.matrix * P)).trace :=
            (hTrP _).symm
      _ = ((A + Classification.partialTranspose Bmat + E) * ctx.ω.matrix).trace := by rw [hPω]
  rw [hTrEq, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, hE, add_zero]
  rw [Complex.add_re]
  have hA_nn : 0 ≤ (A * ctx.ω.matrix).trace.re :=
    trace_mul_posSemidef_re_nonneg hA ctx.ω.positive
  have hB_nn : 0 ≤ (Classification.partialTranspose Bmat * ctx.ω.matrix).trace.re := by
    rw [trace_partialTranspose_mul]
    exact trace_mul_posSemidef_re_nonneg hB
      (Classification.separable_partialTranspose_positive ctx.ω.matrix ctx.hSep)
  exact add_nonneg hA_nn hB_nn

/-- Specialization of `shiftedPTPullback_trace_re_nonneg_of_face_dual_cert` with `E ∈ fullPrepAnnihilator`. -/
theorem shiftedPTPullback_trace_re_nonneg_of_fullPrepAnnihilator_cert (ctx : QuantumContext B)
    (f : Label B → ℂ) (Ktilde : Matter) (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (v : Path → ℂ) (z : Label B → ℂ)
    (P : Matter) (hPω : P * ctx.ω.matrix * P = ctx.ω.matrix)
    (A Bmat E : Matter) (hA : A.PosSemidef) (hB : Bmat.PosSemidef)
    (hE : E ∈ fullPrepAnnihilator ctx f Ktilde)
    (hCert : P * shiftedPTPullback ctx v z * P =
      P * (A + Classification.partialTranspose Bmat + E) * P) :
    0 ≤ (shiftedPTPullback ctx v z * ctx.ω.matrix).trace.re :=
  shiftedPTPullback_trace_re_nonneg_of_face_dual_cert ctx v z P hPω A Bmat E hA hB
    (fullPrepAnnihilator_trace_zero ctx f Ktilde hComm hCompare hE) hCert

/-- **Exact Sector-Wise Lift from Pullback `Q_{v, z}` Nonnegativity to `shiftedMarginPencilSector` PSD:**
For any strict-B2 context `(ctx, H)`, sign partition `f`, sector `s`, and matter vector `v`,
if `0 ≤ (shiftedPTPullback ctx v z * ctx.ω.matrix).trace.re` for every unit mediator vector `z`
supported in `{i | f i = s}`, then `(shiftedMarginPencilSector ctx H f s v).PosSemidef`! -/
theorem shiftedMarginPencilSector_posSemidef_of_pullback_nonneg (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ)
    (hNonneg : ∀ z : Label B → ℂ,
      (∀ i : Label B, f i ≠ s → z i = 0) →
      (∑ i : Label B, star (z i) * z i = 1) →
      0 ≤ (shiftedPTPullback ctx v z * ctx.ω.matrix).trace.re) :
    (shiftedMarginPencilSector ctx H f s v).PosSemidef := by
  have hMH : (shiftedMarginPencilSector ctx H f s v).IsHermitian :=
    (shiftedMarginPencil_isHermitian ctx H hH v).submatrix Subtype.val
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hMH, fun x => ?_⟩
  let normSqR : ℝ := ∑ i : {k : Label B // f k = s}, (star (x i) * x i).re
  have hTermNN (i : {k : Label B // f k = s}) : 0 ≤ (star (x i) * x i).re := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hNormNN : 0 ≤ normSqR := Finset.sum_nonneg fun i _ => hTermNN i
  by_cases hZero : normSqR = 0
  · have hx0 : x = 0 := by
      funext i
      have hTerm0 : (star (x i) * x i).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hTermNN j)).mp hZero i (Finset.mem_univ i)
      have hEq : (x i).re * (x i).re + (x i).im * (x i).im = 0 := by
        simpa [Complex.star_def, Complex.mul_re] using hTerm0
      have hre : (x i).re = 0 := by nlinarith
      have him : (x i).im = 0 := by nlinarith
      exact Complex.ext hre him
    rw [hx0]
    simp
  · have hNormPos : 0 < normSqR := lt_of_le_of_ne hNormNN (Ne.symm hZero)
    let r : ℝ := Real.sqrt normSqR
    have hrPos : 0 < r := Real.sqrt_pos.mpr hNormPos
    have hrSq : r * r = normSqR := Real.mul_self_sqrt hNormNN
    have hrNe : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrPos)
    -- Embed normalized `x / r` into `Label B → ℂ`, supported in `{i | f i = s}`
    let z : Label B → ℂ := fun i => if h : f i = s then x ⟨i, h⟩ / (r : ℂ) else 0
    have hzSupp : ∀ i : Label B, f i ≠ s → z i = 0 := fun i hi => dif_neg hi
    have hSubSum (g : Label B → ℂ) (hg : ∀ i, f i ≠ s → g i = 0) :
        (∑ i : Label B, g i) = ∑ i : {k : Label B // f k = s}, g i.1 := by
      have h1 :
          (∑ i : Label B, g i) =
            (∑ i ∈ Finset.univ.filter (fun k : Label B => f k = s), g i) +
            (∑ i ∈ Finset.univ.filter (fun k : Label B => ¬ f k = s), g i) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Label B => f k = s) g).symm
      have hOut :
          ∑ i ∈ Finset.univ.filter (fun k : Label B => ¬ f k = s), g i = 0 :=
        Finset.sum_eq_zero fun i hi => hg i (Finset.mem_filter.mp hi).2
      rw [h1, hOut, add_zero]
      exact Finset.sum_subtype (Finset.univ.filter (fun k : Label B => f k = s))
        (fun _ => by simp) g
    have hzUnit : ∑ i : Label B, star (z i) * z i = 1 := by
      rw [hSubSum (fun i => star (z i) * z i) (fun i hi => by simp [hzSupp i hi])]
      have hTerm (i : {k : Label B // f k = s}) :
          star (z i.1) * z i.1 = (star (x i) * x i) / ((r : ℂ) * (r : ℂ)) := by
        simp only [z, i.2, dite_true, star_div₀, Complex.star_def, Complex.conj_ofReal]
        ring
      simp_rw [hTerm, ← Finset.sum_div]
      have hNum : (∑ i : {k : Label B // f k = s}, star (x i) * x i) = (normSqR : ℂ) := by
        apply Complex.ext
        · simp [normSqR]
        · simp only [Complex.ofReal_im, Complex.im_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [Complex.mul_im]; ring
      rw [hNum]
      have hDen : ((r : ℂ) * (r : ℂ)) = (normSqR : ℂ) := by exact_mod_cast hrSq
      rw [hDen, div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt hNormPos))]
    -- Form rank-one mediator density `ρ_z = |z⟩⟨z|`
    let ρz : Density (Label B) :=
      { matrix := Matrix.vecMulVec z (star z)
        positive := vecMulVec_star_posSemidef z
        trace_one := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
          simpa [mul_comm] using hzUnit }
    -- Exact trace pairing identity: `star z ⬝ᵥ (shiftedMarginPencil *ᵥ z) = Tr(Q_{v,z} * ω)`
    have hPair :
        star z ⬝ᵥ (shiftedMarginPencil ctx H v *ᵥ z) =
          (shiftedPTPullback ctx v z * ctx.ω.matrix).trace := by
      have hTrPencil := ctx_shifted_quadForm_eq_trace_pencil ctx H hH hd hn hk ρz v
      have hTrPull := shiftedPTPullback_trace_eq_shifted_quadForm ctx ctx.ω.matrix v z
      rw [ctx.ω.trace_one, mul_one] at hTrPull
      have hLHS :
          (shiftedMarginPencil ctx H v * ρz.matrix).trace =
            star z ⬝ᵥ (shiftedMarginPencil ctx H v *ᵥ z) := by
        simp only [ρz, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [← hLHS, ← hTrPencil]
      exact hTrPull.symm
    -- Relate `star x ⬝ᵥ (sector *ᵥ x) = normSqR * (star z ⬝ᵥ (full *ᵥ z))`
    have hScale :
        star x ⬝ᵥ (shiftedMarginPencilSector ctx H f s v *ᵥ x) =
          (normSqR : ℂ) * (star z ⬝ᵥ (shiftedMarginPencil ctx H v *ᵥ z)) := by
      have hFullZ :
          star z ⬝ᵥ (shiftedMarginPencil ctx H v *ᵥ z) =
            ((r : ℂ) * (r : ℂ))⁻¹ *
              (star x ⬝ᵥ (shiftedMarginPencilSector ctx H f s v *ᵥ x)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, shiftedMarginPencilSector,
          Matrix.submatrix_apply, Finset.mul_sum]
        calc
          (∑ i : Label B, ∑ j : Label B, star (z i) * (shiftedMarginPencil ctx H v i j * z j))
              = ∑ i : {k : Label B // f k = s},
                  ∑ j : Label B, star (z i.1) * (shiftedMarginPencil ctx H v i.1 j * z j) :=
                hSubSum _ (fun i hi => by simp [hzSupp i hi])
          _ = ∑ i : {k : Label B // f k = s},
                ∑ j : {k : Label B // f k = s},
                  star (z i.1) * (shiftedMarginPencil ctx H v i.1 j.1 * z j.1) :=
                Finset.sum_congr rfl fun i _ => hSubSum _ (fun j hj => by simp [hzSupp j hj])
          _ = ∑ i : {k : Label B // f k = s},
                ∑ j : {k : Label B // f k = s},
                  ((r : ℂ) * (r : ℂ))⁻¹ *
                    (star (x i) * (shiftedMarginPencil ctx H v i.1 j.1 * x j)) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                simp only [z, i.2, j.2, dite_true, star_div₀, Complex.star_def, Complex.conj_ofReal]
                field_simp [hrNe]
      have hDen : ((r : ℂ) * (r : ℂ)) = (normSqR : ℂ) := by exact_mod_cast hrSq
      rw [hFullZ, hDen, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hNormPos)), one_mul]
    have hRealQuad :
        (star x ⬝ᵥ (shiftedMarginPencilSector ctx H f s v *ᵥ x)).im = 0 :=
      isHermitian_quadForm_im_zero hMH x
    rw [RCLike.nonneg_iff]
    refine ⟨?_, by simpa using hRealQuad⟩
    rw [hScale, hPair]
    change 0 ≤ ((normSqR : ℂ) * (shiftedPTPullback ctx v z * ctx.ω.matrix).trace).re
    have hMulRe :
        ((normSqR : ℂ) * (shiftedPTPullback ctx v z * ctx.ω.matrix).trace).re =
          normSqR * (shiftedPTPullback ctx v z * ctx.ω.matrix).trace.re := by
      simp [Complex.mul_re]
    rw [hMulRe]
    exact mul_nonneg hNormNN (hNonneg z hzSupp hzUnit)

/-! ## Section 2: Opposite-Site Monomial Label-Indexed Block Pullbacks (`M_A ⊗ U_iᴴ M_B U_i`) -/

/-- Label-indexed diagonal matter observable `∑_i (M_A ⊗ (U i)ᴴ * M_B * U i) ⊗ E_{i, i}` on
`Whole (Label B)`, produced by pulling back `(M_A ⊗ M_B) ⊗ 1` through ANY monomial Site-B letter! -/
def labelIndexedBlockB (M_A M_B : QMat) (U : Label B → QMat) : Gate B :=
  Matrix.of fun ⟨⟨a₁, b₁⟩, i⟩ ⟨⟨a₂, b₂⟩, j⟩ =>
    if i = j then M_A a₁ a₂ * ((U i)ᴴ * M_B * U i) b₁ b₂ else 0

/-- Exact Site-A mirror `∑_i ((U i)ᴴ * M_A * U i ⊗ M_B) ⊗ E_{i, i}` on `Whole (Label B)`,
produced by pulling back `(M_A ⊗ M_B) ⊗ 1` through ANY monomial Site-A letter! -/
def labelIndexedBlockA (M_A M_B : QMat) (U : Label B → QMat) : Gate B :=
  Matrix.of fun ⟨⟨a₁, b₁⟩, i⟩ ⟨⟨a₂, b₂⟩, j⟩ =>
    if i = j then ((U i)ᴴ * M_A * U i) a₁ a₂ * M_B b₁ b₂ else 0

omit [Nonempty B] in
/-- **Exact Permutation-Cancelling Pullback Law for Monomial Site-B Letters:**
For EVERY unitary `V : BusMat B` (`Vᴴ * V = 1`), EVERY label-indexed `U : Label B → QMat`, and
EVERY `M_A, M_B : QMat`, pulling back `(M_A ⊗ M_B) ⊗ 1` through `localLiftB ((1 ⊗ V) * diagControlledA U)`
cancels the mediator matrix `V` identically and yields the pure label-indexed diagonal observable
`labelIndexedBlockB M_A M_B U`! -/
theorem pullback_localLiftB_monomial_matterObs
    (V : BusMat B) (hV : Vᴴ * V = 1) (U : Label B → QMat) (M_A M_B : QMat) :
    (localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U))ᴴ *
        ((M_A ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) *
        localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U) =
      labelIndexedBlockB M_A M_B U := by
  let L := localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U)
  have hBlk (k i : Label B) :
      matterBlock L k i = V k i • ((1 : QMat) ⊗ₖ U i) :=
    matterBlock_localLiftB_factored V U k i
  ext ⟨⟨a₁, b₁⟩, i⟩ ⟨⟨a₂, b₂⟩, j⟩
  -- Compute entry `(p₁, i), (p₂, j)` of `Lᴴ * ((M_A ⊗ M_B) ⊗ 1) * L` via `matterBlock`:
  have hEntry :
      (Lᴴ * ((M_A ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) * L) ((a₁, b₁), i) ((a₂, b₂), j) =
        (∑ k : Label B, (matterBlock L k i)ᴴ * (M_A ⊗ₖ M_B) * matterBlock L k j) (a₁, b₁) (a₂, b₂) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hLeft (x : Path) (k : Label B) :
        (Lᴴ * ((M_A ⊗ₖ M_B) ⊗ₖ (1 : BusMat B))) ((a₁, b₁), i) (x, k) =
          ((matterBlock L k i)ᴴ * (M_A ⊗ₖ M_B)) (a₁, b₁) x := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hInner (y : Path) :
          (∑ m : Label B,
              Lᴴ ((a₁, b₁), i) (y, m) * ((M_A ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) (y, m) (x, k)) =
            star (L (y, k) ((a₁, b₁), i)) * (M_A ⊗ₖ M_B) y x := by
        rw [Finset.sum_eq_single k]
        · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
        · intro m _ hmk
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hmk]
        · simp
      simp_rw [hInner]
      rfl
    simp_rw [hLeft]
    rw [Finset.sum_comm]
    simp only [Matrix.sum_apply, Matrix.mul_apply, matterBlock, Matrix.submatrix_apply]
  rw [hEntry]
  have hSumEq :
      (∑ k : Label B, (matterBlock L k i)ᴴ * (M_A ⊗ₖ M_B) * matterBlock L k j) =
        (Vᴴ * V) i j • (M_A ⊗ₖ ((U i)ᴴ * M_B * U j)) := by
    have hTerm (k : Label B) :
        (matterBlock L k i)ᴴ * (M_A ⊗ₖ M_B) * matterBlock L k j =
          (star (V k i) * V k j) • (M_A ⊗ₖ ((U i)ᴴ * M_B * U j)) := by
      rw [hBlk k i, hBlk k j, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, mul_comm (V k j), Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    simp_rw [hTerm, ← Finset.sum_smul]
    congr 1
  rw [hSumEq, hV]
  by_cases hij : i = j
  · subst hij
    simp [labelIndexedBlockB, Matrix.one_apply_eq, Matrix.kroneckerMap_apply]
  · simp [labelIndexedBlockB, Matrix.one_apply_ne hij, hij]

omit [Nonempty B] in
/-- **Exact Permutation-Cancelling Pullback Law for Monomial Site-A Letters (GI Mirror):** -/
theorem pullback_localLiftA_monomial_matterObs
    (V : BusMat B) (hV : Vᴴ * V = 1) (U : Label B → QMat) (M_A M_B : QMat) :
    (localLiftA (((1 : QMat) ⊗ₖ V) * diagControlledA U))ᴴ *
        ((M_A ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) *
        localLiftA (((1 : QMat) ⊗ₖ V) * diagControlledA U) =
      labelIndexedBlockA M_A M_B U := by
  let L := localLiftA (((1 : QMat) ⊗ₖ V) * diagControlledA U)
  have hBlk (k i : Label B) :
      matterBlock L k i = V k i • (U i ⊗ₖ (1 : QMat)) :=
    matterBlock_localLiftA_factored V U k i
  ext ⟨⟨a₁, b₁⟩, i⟩ ⟨⟨a₂, b₂⟩, j⟩
  have hEntry :
      (Lᴴ * ((M_A ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) * L) ((a₁, b₁), i) ((a₂, b₂), j) =
        (∑ k : Label B, (matterBlock L k i)ᴴ * (M_A ⊗ₖ M_B) * matterBlock L k j) (a₁, b₁) (a₂, b₂) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hLeft (x : Path) (k : Label B) :
        (Lᴴ * ((M_A ⊗ₖ M_B) ⊗ₖ (1 : BusMat B))) ((a₁, b₁), i) (x, k) =
          ((matterBlock L k i)ᴴ * (M_A ⊗ₖ M_B)) (a₁, b₁) x := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hInner (y : Path) :
          (∑ m : Label B,
              Lᴴ ((a₁, b₁), i) (y, m) * ((M_A ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) (y, m) (x, k)) =
            star (L (y, k) ((a₁, b₁), i)) * (M_A ⊗ₖ M_B) y x := by
        rw [Finset.sum_eq_single k]
        · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
        · intro m _ hmk
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hmk]
        · simp
      simp_rw [hInner]
      rfl
    simp_rw [hLeft]
    rw [Finset.sum_comm]
    simp only [Matrix.sum_apply, Matrix.mul_apply, matterBlock, Matrix.submatrix_apply]
  rw [hEntry]
  have hSumEq :
      (∑ k : Label B, (matterBlock L k i)ᴴ * (M_A ⊗ₖ M_B) * matterBlock L k j) =
        (Vᴴ * V) i j • (((U i)ᴴ * M_A * U j) ⊗ₖ M_B) := by
    have hTerm (k : Label B) :
        (matterBlock L k i)ᴴ * (M_A ⊗ₖ M_B) * matterBlock L k j =
          (star (V k i) * V k j) • (((U i)ᴴ * M_A * U j) ⊗ₖ M_B) := by
      rw [hBlk k i, hBlk k j, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, mul_comm (V k j), Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    simp_rw [hTerm, ← Finset.sum_smul]
    congr 1
  rw [hSumEq, hV]
  by_cases hij : i = j
  · subst hij
    simp [labelIndexedBlockA, Matrix.one_apply_eq, Matrix.kroneckerMap_apply]
  · simp [labelIndexedBlockA, Matrix.one_apply_ne hij, hij]

/-- **Strict IG Opposite-Site Monomial Label-Indexed Block Injection into `signedObsSpan` & `operatorKernelSpan`:**
For EVERY admitted Site-B local letter `localLiftB g ∈ ctx.G` under `hFull + 7 ≤ paired_rank + cross-order H-edge`,
there exists a label-indexed family of unitaries `U : Label B → QMat` (from its monomial factorization)
such that for EVERY `W ∈ ctx.G` and EVERY `M_A, M_B : QMat`:
1. `Wᴴ * labelIndexedBlockB M_A M_B U * W ∈ signedObsSpan ctx`, AND
2. for EVERY `X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`, its contracted matter row
   `operatorEffect W X (labelIndexedBlockB M_A M_B U)` lies in `operatorKernelSpan ctx`! -/
theorem ctx_IG_siteB_letter_labelIndexedBlock_mem_signedObsSpan
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (g : SiteGate B) (hg : localLiftB g ∈ ctx.G) :
    ∃ (V : BusMat B) (U : Label B → QMat),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      (∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0) ∧
      (∀ (W : Gate B), W ∈ ctx.G → ∀ (M_A M_B : QMat),
        Wᴴ * labelIndexedBlockB M_A M_B U * W ∈ signedObsSpan ctx) ∧
      (∀ (W : Gate B), W ∈ ctx.G → ∀ (M_A M_B : QMat) (X : BusMat B),
        InQuantumShadowKernel ctx.ω.matrix ctx.T X →
        operatorEffect W X (labelIndexedBlockB M_A M_B U) ∈ operatorKernelSpan ctx) := by
  obtain ⟨V, U, hV, hU, hgEq, hMon⟩ :=
    ctx_IG_full_siteB_monomial ctx H hH hd hk hFull hr x y hx hy he g hg
  have hBase (M_A M_B : QMat) : labelIndexedBlockB M_A M_B U ∈ signedObsSpan ctx := by
    have hNat : ((M_A ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) ∈ signedObsSpan ctx := by
      have hEq : ((M_A ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) = nativeObservable (M_A ⊗ₖ M_B) 0 := by
        simp [nativeObservable]
      rw [hEq]
      exact nativeObservable_mem_signedObsSpan ctx (M_A ⊗ₖ M_B) 0
    have hConj := signedObsSpan_conj_mem ctx hNat (localLiftB g) hg
    rw [hgEq, pullback_localLiftB_monomial_matterObs V hV.1 U M_A M_B] at hConj
    exact hConj
  refine ⟨V, U, hV, hU, hMon, ?_, ?_⟩
  · intro W hW M_A M_B
    exact signedObsSpan_conj_mem ctx (hBase M_A M_B) W hW
  · intro W hW M_A M_B X hX
    have hMem := signedObsSpan_conj_mem ctx (hBase M_A M_B) W hW
    have hOp := operatorEffect_mem_operatorKernelSpan_of_signedObsSpan ctx hMem X hX
    simpa only [operatorEffect, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using hOp

/-- **Strict GI Opposite-Site Monomial Label-Indexed Block Injection (Alice Mirror):** -/
theorem ctx_GI_siteA_letter_labelIndexedBlock_mem_signedObsSpan
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFull : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hr : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    ∃ (V : BusMat B) (U : Label B → QMat),
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      (∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0) ∧
      (∀ (W : Gate B), W ∈ ctx.G → ∀ (M_A M_B : QMat),
        Wᴴ * labelIndexedBlockA M_A M_B U * W ∈ signedObsSpan ctx) ∧
      (∀ (W : Gate B), W ∈ ctx.G → ∀ (M_A M_B : QMat) (X : BusMat B),
        InQuantumShadowKernel ctx.ω.matrix ctx.T X →
        operatorEffect W X (labelIndexedBlockA M_A M_B U) ∈ operatorKernelSpan ctx) := by
  obtain ⟨V, U, hV, hU, hgEq, hMon⟩ :=
    ctx_GI_full_siteA_monomial ctx H hH hd hk hFull hr x y hx hy he g hg
  have hBase (M_A M_B : QMat) : labelIndexedBlockA M_A M_B U ∈ signedObsSpan ctx := by
    have hNat : ((M_A ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) ∈ signedObsSpan ctx := by
      have hEq : ((M_A ⊗ₖ M_B) ⊗ₖ (1 : BusMat B)) = nativeObservable (M_A ⊗ₖ M_B) 0 := by
        simp [nativeObservable]
      rw [hEq]
      exact nativeObservable_mem_signedObsSpan ctx (M_A ⊗ₖ M_B) 0
    have hConj := signedObsSpan_conj_mem ctx hNat (localLiftA g) hg
    rw [hgEq, pullback_localLiftA_monomial_matterObs V hV.1 U M_A M_B] at hConj
    exact hConj
  refine ⟨V, U, hV, hU, hMon, ?_, ?_⟩
  · intro W hW M_A M_B
    exact signedObsSpan_conj_mem ctx (hBase M_A M_B) W hW
  · intro W hW M_A M_B X hX
    have hMem := signedObsSpan_conj_mem ctx (hBase M_A M_B) W hW
    have hOp := operatorEffect_mem_operatorKernelSpan_of_signedObsSpan ctx hMem X hX
    simpa only [operatorEffect, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using hOp

/-! ## Section 3: Full Native Alphabet Extraction (`word` + `temporalWord`) & Monomial-Product Circuits -/

/-- **Full-Alphabet Native Extraction (`m.core.word` AND `m.temporalWord` + All Primitive Letters):**
Extracts a `QuantumContext (Fin rest)` from any `.quantum` headline model `m` together with BOTH:
- `wordLetters` (`localCircuit wordLetters = ctx.T`, all letters in `ctx.G`), AND
- `temporalLetters` (`localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB`, all letters in `ctx.G`), AND
- `primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest)` whose matrices AND adjoints
  all belong to `ctx.G`! -/
theorem quantum_model_to_context_full_alphabet (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa)) (hG : ShadowGPredicate m)
    (hBg : m.core.background = .quantum) :
    ∃ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∃ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        ctx.ω = m.point.matter ∧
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
  refine ⟨rest, hrest, e, ctx, mkLetter, m.core.word.map mkLetter, m.temporalWord.map mkLetter,
    rfl, hPrimMem, rfl, rfl, ?_, ?_, hMapCirc m.core.word, ?_, rfl, ?_⟩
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

omit [Nonempty B] in
/-- Exact extraction of permutation `π` and unit-modulus phase `φ` from a unitary column-monomial
mediator matrix `V : BusMat B`. -/
theorem unitary_monomial_perm_phase (V : BusMat B)
    (hVl : Vᴴ * V = 1)
    (hMon : ∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0) :
    ∃ (π : Equiv.Perm (Label B)) (φ : Label B → ℂ),
      (∀ k, star (φ k) * φ k = 1) ∧
      (∀ r k : Label B, V r k = if r = π k then φ k else 0) := by
  have hEx : ∀ k : Label B, ∃ r : Label B, V r k ≠ 0 := by
    intro k
    by_contra hAll
    push_neg at hAll
    have h1 : (Vᴴ * V) k k = 1 := by rw [hVl, Matrix.one_apply_eq]
    have h0 : (Vᴴ * V) k k = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [Matrix.conjTranspose_apply, hAll r]
    rw [h0] at h1
    exact zero_ne_one h1
  let f : Label B → Label B := fun k => Classical.choose (hEx k)
  have hf_ne (k : Label B) : V (f k) k ≠ 0 := Classical.choose_spec (hEx k)
  have hZero_of_ne (r k : Label B) (h : r ≠ f k) : V r k = 0 :=
    (hMon k r (f k) h).resolve_right (hf_ne k)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    by_contra hne
    have h0 : (Vᴴ * V) k₁ k₂ = 0 := by rw [hVl, Matrix.one_apply_ne hne]
    rw [Matrix.mul_apply, Finset.sum_eq_single (f k₁)] at h0
    · simp only [Matrix.conjTranspose_apply] at h0
      rw [heq] at h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · rw [← heq] at h1
        exact hf_ne k₁ (star_eq_zero.mp h1)
      · exact hf_ne k₂ h2
    · intro r _ hr
      simp [Matrix.conjTranspose_apply, hZero_of_ne r k₁ hr]
    · simp
  let π : Equiv.Perm (Label B) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let φ : Label B → ℂ := fun k => V (π k) k
  have hφ_unit (k : Label B) : star (φ k) * φ k = 1 := by
    have h1 : (Vᴴ * V) k k = 1 := by rw [hVl, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single (f k)] at h1
    · simpa [φ, π, Matrix.conjTranspose_apply] using h1
    · intro r _ hr
      simp [Matrix.conjTranspose_apply, hZero_of_ne r k hr]
    · simp
  refine ⟨π, φ, hφ_unit, fun r k => ?_⟩
  by_cases h : r = π k
  · subst h; simp [φ]
  · simp only [h, ite_false]
    exact hZero_of_ne r k h

/-- A whole-system gate `W : Gate B` is a **monomial-product gate** if it permutes mediator labels
via a permutation `π` while applying a product of single-qubit unitaries `A_i ⊗ B_i` on each label `i`. -/
def IsMonomialProductGate (W : Gate B) : Prop :=
  ∃ (π : Equiv.Perm (Label B)) (A B_op : Label B → QMat),
    (∀ i, (A i)ᴴ * A i = 1 ∧ A i * (A i)ᴴ = 1) ∧
    (∀ i, (B_op i)ᴴ * B_op i = 1 ∧ B_op i * (B_op i)ᴴ = 1) ∧
    ∀ r i : Label B, matterBlock W r i = if r = π i then A i ⊗ₖ B_op i else 0

omit [Fintype B] [Nonempty B] in
theorem isMonomialProductGate_one : IsMonomialProductGate (1 : Gate B) := by
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => 1,
    fun _ => by simp, fun _ => by simp, fun r i => ?_⟩
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases h : r = i
  · subst h
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
      simp [matterBlock, Matrix.kroneckerMap_apply, ha, hb]
  · simp [matterBlock, h]

omit [Nonempty B] in
theorem isMonomialProductGate_mul {W₁ W₂ : Gate B}
    (h₁ : IsMonomialProductGate W₁) (h₂ : IsMonomialProductGate W₂) :
    IsMonomialProductGate (W₁ * W₂) := by
  obtain ⟨π₁, A₁, B₁, hA₁, hB₁, hBlk₁⟩ := h₁
  obtain ⟨π₂, A₂, B₂, hA₂, hB₂, hBlk₂⟩ := h₂
  refine ⟨π₂.trans π₁, fun i => A₁ (π₂ i) * A₂ i, fun i => B₁ (π₂ i) * B₂ i, ?_, ?_, ?_⟩
  · intro i
    constructor
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A₁ (π₂ i))ᴴ,
        (hA₁ (π₂ i)).1, Matrix.one_mul, (hA₂ i).1]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A₂ i),
        (hA₂ i).2, Matrix.one_mul, (hA₁ (π₂ i)).2]
  · intro i
    constructor
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B₁ (π₂ i))ᴴ,
        (hB₁ (π₂ i)).1, Matrix.one_mul, (hB₂ i).1]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B₂ i),
        (hB₂ i).2, Matrix.one_mul, (hB₁ (π₂ i)).2]
  · intro r i
    rw [matterBlock_mul, Finset.sum_eq_single (π₂ i)]
    · rw [hBlk₁ r (π₂ i), hBlk₂ (π₂ i) i, if_pos rfl]
      by_cases hr : r = π₁ (π₂ i)
      · simp [hr, ← Matrix.mul_kronecker_mul]
      · simp [hr]
    · intro m _ hm
      rw [hBlk₂ m i, if_neg hm, Matrix.mul_zero]
    · simp

omit [Nonempty B] in
theorem isMonomialProductGate_localLiftB_monomial
    (V : BusMat B) (hVl : Vᴴ * V = 1)
    (hMon : ∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0)
    (U : Label B → QMat) (hU : ∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) :
    IsMonomialProductGate (localLiftB (((1 : QMat) ⊗ₖ V) * diagControlledA U)) := by
  obtain ⟨π, φ, hφ, hVeq⟩ := unitary_monomial_perm_phase V hVl hMon
  refine ⟨π, fun i => φ i • (1 : QMat), U, ?_, hU, ?_⟩
  · intro i
    constructor
    · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hφ i, one_smul, Matrix.one_mul]
    · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, mul_comm, hφ i, one_smul, Matrix.one_mul]
  · intro r i
    rw [matterBlock_localLiftB_factored, hVeq r i]
    by_cases h : r = π i
    · subst h; simp [Matrix.smul_kronecker]
    · simp [h]

omit [Nonempty B] in
theorem isMonomialProductGate_localLiftA_monomial
    (V : BusMat B) (hVl : Vᴴ * V = 1)
    (hMon : ∀ k i j : Label B, i ≠ j → V i k = 0 ∨ V j k = 0)
    (U : Label B → QMat) (hU : ∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) :
    IsMonomialProductGate (localLiftA (((1 : QMat) ⊗ₖ V) * diagControlledA U)) := by
  obtain ⟨π, φ, hφ, hVeq⟩ := unitary_monomial_perm_phase V hVl hMon
  refine ⟨π, U, fun i => φ i • (1 : QMat), hU, ?_, ?_⟩
  · intro i
    constructor
    · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hφ i, one_smul, Matrix.one_mul]
    · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, mul_comm, hφ i, one_smul, Matrix.one_mul]
  · intro r i
    rw [matterBlock_localLiftA_factored, hVeq r i]
    by_cases h : r = π i
    · subst h; simp [Matrix.kronecker_smul]
    · simp [h]

/-- Exact partial-transpose conjugation identity for a product operator `A ⊗ B_op`:
`(A ⊗ B_op)ᴴ * M^{Γ_B} * (A ⊗ B_op) = ((A ⊗ conj(B_op))ᴴ * M * (A ⊗ conj(B_op)))^{Γ_B}`! -/
theorem product_conj_partialTranspose (A B_op : QMat) (M : Matter) :
    (A ⊗ₖ B_op)ᴴ * Classification.partialTranspose M * (A ⊗ₖ B_op) =
      Classification.partialTranspose
        ((A ⊗ₖ B_op.map star)ᴴ * M * (A ⊗ₖ B_op.map star)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Classification.partialTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.map_apply, Fintype.sum_prod_type]
  calc
    (∑ p₂ : Qubit, ∑ q₂ : Qubit,
        (∑ p₁ : Qubit, ∑ q₁ : Qubit,
          star (A p₁ a₁ * B_op q₁ b₁) * M (p₁, q₂) (p₂, q₁)) * (A p₂ a₂ * B_op q₂ b₂))
        = ∑ p₂ : Qubit, ∑ p₁ : Qubit, ∑ q₂ : Qubit, ∑ q₁ : Qubit,
            star (A p₁ a₁) * star (B_op q₁ b₁) * M (p₁, q₂) (p₂, q₁) * A p₂ a₂ * B_op q₂ b₂ := by
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          have h1 (q₂ : Qubit) :
              (∑ p₁ : Qubit, ∑ q₁ : Qubit,
                star (A p₁ a₁ * B_op q₁ b₁) * M (p₁, q₂) (p₂, q₁)) * (A p₂ a₂ * B_op q₂ b₂) =
                ∑ p₁ : Qubit, ∑ q₁ : Qubit,
                  star (A p₁ a₁) * star (B_op q₁ b₁) * M (p₁, q₂) (p₂, q₁) * A p₂ a₂ * B_op q₂ b₂ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p₁ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q₁ _ => by rw [star_mul']; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
    _ = ∑ p₂ : Qubit, ∑ p₁ : Qubit, ∑ q₁ : Qubit, ∑ q₂ : Qubit,
          star (A p₁ a₁) * star (B_op q₂ b₁) * M (p₁, q₁) (p₂, q₂) * A p₂ a₂ * B_op q₁ b₂ := rfl
    _ = ∑ p₂ : Qubit, ∑ q₂ : Qubit,
          (∑ p₁ : Qubit, ∑ q₁ : Qubit,
            star (A p₁ a₁ * star (B_op q₁ b₂)) * M (p₁, q₁) (p₂, q₂)) *
            (A p₂ a₂ * star (B_op q₂ b₁)) := by
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          have hSwap :
              (∑ p₁ : Qubit, ∑ q₁ : Qubit, ∑ q₂ : Qubit,
                  star (A p₁ a₁) * star (B_op q₂ b₁) * M (p₁, q₁) (p₂, q₂) * A p₂ a₂ * B_op q₁ b₂) =
                ∑ q₂ : Qubit, ∑ p₁ : Qubit, ∑ q₁ : Qubit,
                  star (A p₁ a₁) * star (B_op q₂ b₁) * M (p₁, q₁) (p₂, q₂) * A p₂ a₂ * B_op q₁ b₂ := by
            calc
              (∑ p₁ : Qubit, ∑ q₁ : Qubit, ∑ q₂ : Qubit,
                  star (A p₁ a₁) * star (B_op q₂ b₁) * M (p₁, q₁) (p₂, q₂) * A p₂ a₂ * B_op q₁ b₂)
                  = ∑ p₁ : Qubit, ∑ q₂ : Qubit, ∑ q₁ : Qubit,
                      star (A p₁ a₁) * star (B_op q₂ b₁) * M (p₁, q₁) (p₂, q₂) * A p₂ a₂ * B_op q₁ b₂ :=
                    Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
              _ = ∑ q₂ : Qubit, ∑ p₁ : Qubit, ∑ q₁ : Qubit,
                    star (A p₁ a₁) * star (B_op q₂ b₁) * M (p₁, q₁) (p₂, q₂) * A p₂ a₂ * B_op q₁ b₂ :=
                  Finset.sum_comm
          rw [hSwap]
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q₁ _ => by rw [star_mul', star_star]; ring

/-- **Unconditional Global Dual Certificate for Any `IsMonomialProductGate ctx.T`:**
For EVERY `v : Path → ℂ` and EVERY `z : Label B → ℂ`, `shiftedPTPullback ctx v z` equals
`(11/1000) • 1 + Bmat^{Γ_B}` with an EXPLICIT PSD `Bmat` (zero annihilator `E = 0` needed!). -/
private lemma ofReal_smul_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := by
  have hEq : (c : ℂ) • M = c • M := by
    ext i j; simp [Complex.real_smul]
  rw [hEq]
  exact hM.smul hc

theorem monomialProductGate_global_dual_cert (ctx : QuantumContext B)
    (hMonT : IsMonomialProductGate ctx.T) (v : Path → ℂ) (z : Label B → ℂ) :
    ∃ Bmat : Matter, Bmat.PosSemidef ∧
      shiftedPTPullback ctx v z =
        (11 / 1000 : ℂ) • (1 : Matter) + Classification.partialTranspose Bmat := by
  obtain ⟨π, A, B_op, _, _, hBlk⟩ := hMonT
  let Mv : Matter := Matrix.vecMulVec v (star v)
  have hMvPos : Mv.PosSemidef := vecMulVec_star_posSemidef v
  let C : Label B → Matter := fun i => A i ⊗ₖ (B_op i).map star
  let Bmat : Matter :=
    ∑ i : Label B, (star (z i) * z i) • ((C i)ᴴ * Mv * C i)
  have hBPos : Bmat.PosSemidef := by
    have hTermPos (i : Label B) :
        ((star (z i) * z i) • ((C i)ᴴ * Mv * C i)).PosSemidef := by
      have hW : (star (z i) * z i) = (((z i).re * (z i).re + (z i).im * (z i).im : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [Complex.mul_re]
        · simp [Complex.mul_im]; ring
      rw [hW]
      have hNonneg : (0 : ℝ) ≤ (z i).re * (z i).re + (z i).im * (z i).im :=
        add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      exact ofReal_smul_posSemidef (hMvPos.conjTranspose_mul_mul_same (C i)) hNonneg
    have hSum : ∀ (s : Finset (Label B)),
        (∑ i ∈ s, (star (z i) * z i) • ((C i)ᴴ * Mv * C i)).PosSemidef := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using Matrix.PosSemidef.zero
      | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (hTermPos a).add ih
    exact hSum Finset.univ
  refine ⟨Bmat, hBPos, ?_⟩
  rw [shiftedPTPullback]
  congr 1
  have hSec (r : Label B) :
      sectorMatterOp ctx z r = z (π.symm r) • (A (π.symm r) ⊗ₖ B_op (π.symm r)) := by
    rw [sectorMatterOp, Finset.sum_eq_single (π.symm r)]
    · rw [hBlk r (π.symm r), Equiv.apply_symm_apply, if_pos rfl]
    · intro i _ hi
      have hne : r ≠ π i := fun h => hi (by rw [h, Equiv.symm_apply_apply])
      rw [hBlk r i, if_neg hne, smul_zero]
    · simp
  have hTerm (r : Label B) :
      (sectorMatterOp ctx z r)ᴴ *
          Classification.partialTranspose (Matrix.vecMulVec v (star v)) *
          sectorMatterOp ctx z r =
        Classification.partialTranspose
          ((star (z (π.symm r)) * z (π.symm r)) • ((C (π.symm r))ᴴ * Mv * C (π.symm r))) := by
    change (sectorMatterOp ctx z r)ᴴ * Classification.partialTranspose Mv * sectorMatterOp ctx z r = _
    rw [hSec r, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_comm (z (π.symm r)), product_conj_partialTranspose]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    dsimp only [C]
    simp only [Classification.partialTranspose, Matrix.smul_apply]
  simp_rw [hTerm]
  have hPTsum (g : Label B → Matter) :
      (∑ r : Label B, Classification.partialTranspose (g r)) =
        Classification.partialTranspose (∑ r : Label B, g r) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [Matrix.sum_apply]
    change ∑ c, g c (a₁, b₂) (a₂, b₁) = (∑ r, g r) (a₁, b₂) (a₂, b₁)
    rw [Matrix.sum_apply]
  rw [hPTsum]
  congr 1
  exact Fintype.sum_equiv π.symm _ _ fun _ => rfl

/-- **Unconditional Monomial-Product Circuit Theorem when BOTH IG & GI Have `hFull + 7 ≤ paired_rank`:**
Whenever a strict cross-order-edge context satisfies BOTH IG (`hFullA`, `7 ≤ paired_rank_IG`) AND
GI (`hFullB`, `7 ≤ paired_rank_GI`), EVERY admitted local letter (`siteA` or `siteB`) is a
`IsMonomialProductGate`, hence `ctx.T = localCircuit word` is an `IsMonomialProductGate`! -/
theorem ctx_T_isMonomialProductGate_of_both_sites_paired_rank_seven
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hrA : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (hFullB : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hrB : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (x y : Label B) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (word : List (LocalLetter B))
    (hWordMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hTWord : ctx.T = localCircuit word) :
    IsMonomialProductGate ctx.T := by
  have hCirc : ∀ (w : List (LocalLetter B)), (∀ l ∈ w, l.toMatrix ∈ ctx.G) →
      IsMonomialProductGate (localCircuit w) := by
    intro w
    induction w with
    | nil => intro _; exact isMonomialProductGate_one
    | cons l s ih =>
      intro hw
      rw [localCircuit]
      have hlMem : l.toMatrix ∈ ctx.G := hw l (List.mem_cons_self ..)
      have hsMon : IsMonomialProductGate (localCircuit s) :=
        ih fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')
      have hlMon : IsMonomialProductGate l.toMatrix := by
        cases l with
        | siteA g =>
          obtain ⟨V, U, hV, hU, hgEq, hMon⟩ :=
            ctx_GI_full_siteA_monomial ctx H hH hd hk hFullB hrB x y hx hy he g hlMem
          change IsMonomialProductGate (localLiftA g)
          rw [hgEq]
          exact isMonomialProductGate_localLiftA_monomial V hV.1 hMon U hU
        | siteB g =>
          obtain ⟨V, U, hV, hU, hgEq, hMon⟩ :=
            ctx_IG_full_siteB_monomial ctx H hH hd hk hFullA hrA x y hx hy he g hlMem
          change IsMonomialProductGate (localLiftB g)
          rw [hgEq]
          exact isMonomialProductGate_localLiftB_monomial V hV.1 hMon U hU
      exact isMonomialProductGate_mul hsMon hlMon
  rw [hTWord]
  exact hCirc word hWordMem

/-! ## Section 4: Master Return Theorems Feeding Original `V2.V.ROWS.Q.2.IGGI_A` Consumer -/

/-- **MASTER SUPPORT-FACE DUAL-MARGIN CONSUMER FOR `V2.V.ROWS.Q.2.IGGI_A`:**
Covers arbitrary finite nonempty `B`, BOTH faithful (`P = 1`) and singular (`P * ω * P = ω`, e.g.,
`P = kerProj R`) preparations `ω`, BOTH `K = 1` and mixed-sign `K`, at the unchanged `1/100 + 1/1000`
acceptance threshold!
Any reached comparison `(f, Ktilde)` is discharged by EITHER:
- Exits `IO1`–`IO4` from `HeadlineShadowGQuantumB2NativeR2IGGIInverseOrbit`, OR
- **Dual Margin Exit (`DM`):** For every unit `v : Path → ℂ`, each comparison sign sector `s ∈ {1, -1}`,
  and every unit `z : Label (Fin rest) → ℂ` supported in `{i | f i = s}`, there exist a support-confining
  face `P` (`P * ctx.ω.matrix * P = ctx.ω.matrix`), PSD matrices `A, Bmat ⪰ 0`, and an annihilator
  `E ∈ fullPrepAnnihilator ctx f Ktilde` certifying
  `P * shiftedPTPullback ctx v z * P = P * (A + Classification.partialTranspose Bmat + E) * P`!
Note (honest FS1 accounting): uniformly constructing `(P, A, Bmat, E)` for general asymmetric `IG`/`GI`
(single-site `7 ≤ paired_rank`) remains the explicit `hDualMarginExit` hypothesis below. -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_face_dual_certificate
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
    (hDualMarginExit : ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
      (∀ i, f i = 1 ∨ f i = -1) →
      Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
      -- Exit DM: Support-Face Dual Shifted-PT Preparation Certificate (A, B >= 0, E in fullPrepAnnihilator)
      (∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
        ∀ s : ℂ, (s = 1 ∨ s = -1) →
        ∀ z : Label (Fin rest) → ℂ,
          (∀ i : Label (Fin rest), f i ≠ s → z i = 0) →
          (∑ i : Label (Fin rest), star (z i) * z i = 1) →
          ∃ (P A Bmat E : Matter),
            P * ctx.ω.matrix * P = ctx.ω.matrix ∧
            A.PosSemidef ∧
            Bmat.PosSemidef ∧
            E ∈ fullPrepAnnihilator ctx f Ktilde ∧
            P * shiftedPTPullback ctx v z * P =
              P * (A + Classification.partialTranspose Bmat + E) * P)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r2_iggi_cross_not_gie_of_inverse_orbit_edge_or_margin
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  intro f Ktilde hf hKth hKtsq hKtcomm hCmp hDecouple
  -- Take R = 0 ∈ hermOperatorKernelSpan ctx in Exit IO5 (faceCompressedPencilSector at kerProj 0 = 1)!
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, Submodule.zero_mem _, Matrix.PosSemidef.zero, ?_⟩))))
  intro v hv
  have hCert := hDualMarginExit f Ktilde hf hKth hKtsq hKtcomm hCmp hDecouple v hv
  have hSector (s : ℂ) (hs : s = 1 ∨ s = -1) :
      (shiftedMarginPencilSector ctx H f s v).PosSemidef := by
    refine shiftedMarginPencilSector_posSemidef_of_pullback_nonneg ctx H hH hd hn hk f s v ?_
    intro z hzSupp hzUnit
    obtain ⟨P, A, Bmat, E, hPω, hA, hBmat, hE, hEq⟩ := hCert s hs z hzSupp hzUnit
    exact shiftedPTPullback_trace_re_nonneg_of_fullPrepAnnihilator_cert
      ctx f Ktilde hKtcomm hCmp v z P hPω A Bmat E hA hBmat hE hEq
  rw [faceCompressedPencilSector_eq_shiftedMarginPencilSector_of_psd_mem ctx H f 1
      (Submodule.zero_mem _) Matrix.PosSemidef.zero v,
    faceCompressedPencilSector_eq_shiftedMarginPencilSector_of_psd_mem ctx H f (-1)
      (Submodule.zero_mem _) Matrix.PosSemidef.zero v]
  exact ⟨hSector 1 (Or.inl rfl), hSector (-1) (Or.inr rfl)⟩

/-- **100% UNCONDITIONAL CLOSURE FOR TWO-SIDED FULL-SLICE + PAIRED-RANK-7 (`IG ∧ GI`) SUBFAMILY:**
Whenever a strict-B2 rank-2 cross-order-edge `.quantum` realization satisfies BOTH
`IG` (`hFullA`, `7 ≤ paired_rank_IG`) AND `GI` (`hFullB`, `7 ≤ paired_rank_GI`) — covering BOTH
faithful and singular `ω`, arbitrary finite nonempty `B`, and arbitrary `K` (and directly closing
every local-circuit lift of Codex's paired-rank-7 5-bus control!) — `ctx.T` is unconditionally an
`IsMonomialProductGate`, supplying an explicit global dual certificate `(A = (11/1000) • 1, B ⪰ 0, E = 0)`
and discharging literal `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
with ZERO extra exit hypotheses! -/
theorem quantum_strict_b2_r2_iggi_cross_not_gie_of_both_sites_paired_rank_seven
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (word : List (LocalLetter (Fin rest)))
    (hWordMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hTWord : ctx.T = localCircuit word)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hFullA : ∀ a b, matterClockSliceSubspace ctx a b = ⊤)
    (hrA : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx))
    (hFullB : ∀ a b, matterClockSliceSubspace ctx.swap a b = ⊤)
    (hrB : 7 ≤ Module.finrank ℂ (crossRectangleImage ctx.swap))
    (x y : Label (Fin rest)) (hx : x.1 = 0) (hy : y.1 = 1) (he : H x y ≠ 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hMonT : IsMonomialProductGate ctx.T :=
    ctx_T_isMonomialProductGate_of_both_sites_paired_rank_seven
      ctx H hH hd hk hFullA hrA hFullB hrB x y hx hy he word hWordMem hTWord
  refine quantum_strict_b2_r2_iggi_cross_not_gie_of_face_dual_certificate
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  intro f Ktilde _ _ _ _ _ _ v _ s _ z _ _
  obtain ⟨Bmat, hBPos, hPull⟩ := monomialProductGate_global_dual_cert ctx hMonT v z
  have h11 : ((11 / 1000 : ℂ) • (1 : Matter)).PosSemidef := by
    have hCast : (11 / 1000 : ℂ) = ((11 / 1000 : ℝ) : ℂ) := by norm_num
    rw [hCast]
    exact ofReal_smul_posSemidef (Matrix.PosSemidef.one (n := Path) (R := ℂ)) (by norm_num)
  refine ⟨1, (11 / 1000 : ℂ) • (1 : Matter), Bmat, 0, by simp, h11, hBPos,
    Submodule.zero_mem _, ?_⟩
  simp [hPull]

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIDualMargin
