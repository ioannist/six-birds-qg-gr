import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SplitProj3B3
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond

/-! # Signed-Edge Quotient Transport, Paired-Word Return & First Mixed-Split Obstructions (`3B-III`)

Mechanizes the uniform arbitrary-bus (`[Fintype B] [DecidableEq B] [Nonempty B]`)
algebraic laws of `ROUTE-B2-R3-3B3-SIGNED-EDGE-TRANSPORT-PAIRED-APPEND`:

1. **Exact Quotient Transport Modulo `𝒩 = InKernelOrbitSpan ctx`:**
   - `InKernelOrbitSpan ctx`: complex linear span of `U * (ω ⊗ₖ X) * Uᴴ` for `U ∈ ctx.G` and
     `InQuantumShadowKernel ctx.ω.matrix ctx.T X`.
   - Exact Hilbert–Schmidt orthogonality `InKernelOrbitSpan ctx ⊥ InSignedPacketSpan ctx`.
   - Exact quotient transport: `H r₀ s₀ • (U * (ω ⊗ₖ E_{ji}) * Uᴴ) - H i j • (U * (ω ⊗ₖ E_{s₀ r₀}) * Uᴴ) ∈ 𝒩`
     with nontrivial pivot `ω ⊗ₖ E_{s₀ r₀} ∉ 𝒩` (from `r3_terminal_has_nondiagonal_population`),
     specializing to both bus-monomial edge transport and full-sum split block transport
     (retaining coincident `a = b` cross terms).

2. **Exact Paired-Word / Mixed-Split Return Bridge to `r3_3B3_not_gie_of_signed_packet_orbit_or_fullSum_ppt`:**
   - `r3_3B3_pairWord_AT_zero`: applies `r3_3B3_pairWord_siteA_local_offdiag_zero` with `g = 1`
     to supply `fullMatterBlock ctx.ω.matrix ctx.T s₀ r₀ = 0`.
   - `r3_3B3_pairWord_basis_ppt`: applies `r3_3B3_pairWord_ppt` on `Matrix.single i i 1`
     to supply basis PPT outputs.
   - `r3_3B3_not_gie_of_pairWord_or_signedPacketSpan_defect` and
     `r3_3B3_not_gie_of_mixed_split_or_signedPacketSpan_defect`: discharge the consumer theorem
     `r3_3B3_not_gie_of_signed_packet_orbit_or_fullSum_ppt` (`SplitProj3B3.lean:1312`) directly to
     `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`.

3. **Universal Singular Equatorial Leg-Density Invertibility:**
   - `r3_3B3_omega_ker_dim_le1`: purely algebraic 2×2 Cayley–Hamilton proof that every
     equatorial state `ω` with `1 ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix` and
     `Matrix.single 0 1 1 ∈ sliceSubspaceA_r3 ctx.ω.matrix` satisfies `dim ker(ω) ≤ 1`.
   - `r3_3B3_pairFixed_leg_density_isUnit`: proves `IsUnit (L₀ * ctx.ω.matrix * L₀ᴴ).det`
     for EVERY equal-leg pair (`L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1`, `L₀ * ω * L₀ᴴ = L₁ * ω * L₁ᴴ`),
     even when `ω` is singular of rank 3!

4. **Uniform First Mixed Split Append Obstructions (Arbitrary Bus `B`):**
   - `r3_3B3_pairFixedB_asymmetric_splitA_row_separation` and corollaries (`deg ≥ 2` / `A = 0`):
     eliminates the size-3 asymmetric split (`PairFixedB` + site-A split with `m₀ ∉ S, m₁ ∈ S`).
   - `r3_3B3_pairFixedA_noncomp_internal_splitA_separation` and corollary (`deg ≥ 2` / `A = 0`):
     eliminates non-computational `PairFixedA` + internal site-A split pairing `(m₀, m₁)`.
   - `r3_3B3_pairFixedB_internal_splitA_exterior_zero` and corollary:
     eliminates `PairFixedB` + internal site-A split pairing `(m₀, m₁)` whenever `Tr(L₀ ω_swap L₀ᴴ Jᴴ) ≠ 0`.
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PairAppend3B3

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQFTExclusion hiding localLiftA_apply localLiftB_apply
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3Uncond
open HeadlineShadowGQuantumB2R3CloseAll
open HeadlineShadowGQuantumB2R3Finish3B3
open HeadlineShadowGQuantumB2R3Finish
open HeadlineShadowGQuantumB2R3PrefixMatter3B3
open HeadlineShadowGQuantumB2R3SplitProj3B3

open private compressedObservable_trace from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Finish3B3

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

variable {B : Type} [Fintype B] [DecidableEq B]

/-! ## Section 1: Exact Quotient Transport Modulo `𝒩 = InKernelOrbitSpan ctx` -/

/-- The lifted strict-kernel orbit subspace `𝒩 = span_ℂ {U * (ω ⊗ₖ X) * Uᴴ : U ∈ ctx.G, X ∈ ker}`:
Hilbert–Schmidt orthogonal complement to every observable in `InSignedPacketSpan ctx`. -/
inductive InKernelOrbitSpan [Nonempty B] (ctx : QuantumContext B) : Gate B → Prop
  | gen (U : Gate B) (hU : U ∈ ctx.G) (X : CMatrix (Bus B) (Bus B))
      (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
      InKernelOrbitSpan ctx (U * (ctx.ω.matrix ⊗ₖ X) * Uᴴ)
  | add {M₁ M₂ : Gate B} :
      InKernelOrbitSpan ctx M₁ → InKernelOrbitSpan ctx M₂ → InKernelOrbitSpan ctx (M₁ + M₂)
  | smul (c : ℂ) {M : Gate B} :
      InKernelOrbitSpan ctx M → InKernelOrbitSpan ctx (c • M)

lemma InKernelOrbitSpan.sub [Nonempty B] {ctx : QuantumContext B} {M₁ M₂ : Gate B}
    (h₁ : InKernelOrbitSpan ctx M₁) (h₂ : InKernelOrbitSpan ctx M₂) :
    InKernelOrbitSpan ctx (M₁ - M₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ M₂]
  exact h₁.add (h₂.smul (-1))

/-- `InKernelOrbitSpan ctx` is invariant under conjugation `M ↦ V * M * Vᴴ` by any `V ∈ ctx.G`. -/
theorem InKernelOrbitSpan.conj [Nonempty B] {ctx : QuantumContext B} {V M : Gate B}
    (hV : V ∈ ctx.G) (hM : InKernelOrbitSpan ctx M) :
    InKernelOrbitSpan ctx (V * M * Vᴴ) := by
  induction hM with
  | gen U hU X hX =>
    have hEq : V * (U * (ctx.ω.matrix ⊗ₖ X) * Uᴴ) * Vᴴ =
        (V * U) * (ctx.ω.matrix ⊗ₖ X) * (V * U)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hEq]
    exact InKernelOrbitSpan.gen (V * U) (ctx.hG_mul V hV U hU) X hX
  | add _ _ ih₁ ih₂ =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact ih₁.add ih₂
  | smul c _ ih =>
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact ih.smul c

/-- `InKernelOrbitSpan ctx` is invariant under inverse conjugation `M ↦ Vᴴ * M * V` for `V ∈ ctx.G`. -/
theorem InKernelOrbitSpan.conj_adj [Nonempty B] {ctx : QuantumContext B} {V M : Gate B}
    (hV : V ∈ ctx.G) (hM : InKernelOrbitSpan ctx M) :
    InKernelOrbitSpan ctx (Vᴴ * M * V) := by
  have h := hM.conj (ctx.hG_adj V hV)
  rwa [Matrix.conjTranspose_conjTranspose] at h

/-- **Exact Hilbert–Schmidt Duality (`InSignedPacketSpan ⊥ InKernelOrbitSpan`):**
Every observable `O ∈ InSignedPacketSpan ctx` annihilates every lifted kernel-orbit matrix
`M ∈ InKernelOrbitSpan ctx` under the Hilbert–Schmidt trace pairing `(O * M).trace = 0`. -/
theorem inKernelOrbitSpan_orth_inSignedPacketSpan [Nonempty B] (ctx : QuantumContext B)
    (O : Gate B) (hO : InSignedPacketSpan ctx O)
    (M : Gate B) (hM : InKernelOrbitSpan ctx M) :
    (O * M).trace = 0 := by
  induction hM with
  | gen U hU X hX =>
    have hCyc : (O * (U * (ctx.ω.matrix ⊗ₖ X) * Uᴴ)).trace =
        ((Uᴴ * O * U) * (ctx.ω.matrix ⊗ₖ X)).trace := by
      calc
        (O * (U * (ctx.ω.matrix ⊗ₖ X) * Uᴴ)).trace
            = ((O * U * (ctx.ω.matrix ⊗ₖ X)) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (O * U * (ctx.ω.matrix ⊗ₖ X))).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * O * U) * (ctx.ω.matrix ⊗ₖ X)).trace := by simp only [Matrix.mul_assoc]
    rw [hCyc, ← compressedObservable_trace]
    exact inSignedPacketSpan_compressedObservable_ann ctx O hO U hU X hX
  | add _ _ ih₁ ih₂ =>
    rw [Matrix.mul_add, Matrix.trace_add, ih₁, ih₂, add_zero]
  | smul c _ ih =>
    rw [Matrix.mul_smul, Matrix.trace_smul, ih, smul_zero]

private lemma one_mem_G [Nonempty B] (ctx : QuantumContext B) : (1 : Gate B) ∈ ctx.G := by
  have h := ctx.hG_mul _ (ctx.hG_adj _ ctx.hT_mem) _ ctx.hT_mem
  rwa [(ctx.hG_unit _ ctx.hT_mem).1] at h

/-- **Universal Quotient Transport Modulo `𝒩`:**
For any nonzero `H`-pivot `(r₀, s₀)`, any off-diagonal pair `i ≠ j`, and ANY admitted gate
`U ∈ ctx.G`, the lifted packet difference
`H r₀ s₀ • (U * (ω ⊗ₖ E_{ji}) * Uᴴ) - H i j • (U * (ω ⊗ₖ E_{s₀ r₀}) * Uᴴ)`
lies in `InKernelOrbitSpan ctx`. -/
theorem inKernelOrbitSpan_packet_diff [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r₀ s₀ i j : Bus B) (hPivot : H r₀ s₀ ≠ 0) (hij : i ≠ j)
    (U : Gate B) (hU : U ∈ ctx.G) :
    InKernelOrbitSpan ctx
      (H r₀ s₀ • (U * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Uᴴ) -
        H i j • (U * (ctx.ω.matrix ⊗ₖ Matrix.single s₀ r₀ (1 : ℂ)) * Uᴴ)) := by
  have hrs : r₀ ≠ s₀ := fun h => hPivot (h ▸ hDiag r₀)
  let X : CMatrix (Bus B) (Bus B) :=
    H r₀ s₀ • Matrix.single j i (1 : ℂ) - H i j • Matrix.single s₀ r₀ (1 : ℂ)
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    refine (hKern X).mpr ⟨?_, ?_⟩
    · intro k
      simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      have h1 : ¬ (j = k ∧ i = k) := fun h => hij (h.2.trans h.1.symm)
      have h2 : ¬ (s₀ = k ∧ r₀ = k) := fun h => hrs (h.2.trans h.1.symm)
      simp [h1, h2]
    · simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
      ring
  have hGen := InKernelOrbitSpan.gen U hU X hX
  have hEq : U * (ctx.ω.matrix ⊗ₖ X) * Uᴴ =
      H r₀ s₀ • (U * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * Uᴴ) -
        H i j • (U * (ctx.ω.matrix ⊗ₖ Matrix.single s₀ r₀ (1 : ℂ)) * Uᴴ) := by
    have hKron : ctx.ω.matrix ⊗ₖ X =
        H r₀ s₀ • (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) -
          H i j • (ctx.ω.matrix ⊗ₖ Matrix.single s₀ r₀ (1 : ℂ)) := by
      ext ⟨p, a⟩ ⟨q, b⟩
      simp only [X, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hKron, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rwa [hEq] at hGen

/-- **Nontriviality of the Quotient Generator `[q]_𝒩 ≠ 0`:**
For any nonzero `H`-edge `(r₀, s₀)`, the lifted packet `ω ⊗ₖ E_{s₀ r₀}` does NOT lie in
`InKernelOrbitSpan ctx` (certified via `r3_terminal_has_nondiagonal_population`). -/
theorem not_inKernelOrbitSpan_phase_pivot [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r₀ s₀ : Bus B) (hPivot : H r₀ s₀ ≠ 0) :
    ¬ InKernelOrbitSpan ctx (ctx.ω.matrix ⊗ₖ Matrix.single s₀ r₀ (1 : ℂ)) := by
  intro hMem
  obtain ⟨m, i, j, hij, hEff⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKern
  have hDiff := inKernelOrbitSpan_packet_diff ctx H hDiag hKern r₀ s₀ i j hPivot hij 1 (one_mem_G ctx)
  simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at hDiff
  have hScaled := hDiff.add (hMem.smul (H i j))
  have hSimpl :
      H r₀ s₀ • (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) -
        H i j • (ctx.ω.matrix ⊗ₖ Matrix.single s₀ r₀ (1 : ℂ)) +
        H i j • (ctx.ω.matrix ⊗ₖ Matrix.single s₀ r₀ (1 : ℂ)) =
      H r₀ s₀ • (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) := sub_add_cancel _ _
  rw [hSimpl] at hScaled
  have hO : InSignedPacketSpan ctx (ctx.Tᴴ * busProj m * ctx.T) :=
    InSignedPacketSpan.conj ctx.hT_mem (InSignedPacketSpan.pop m)
  have hZero := inKernelOrbitSpan_orth_inSignedPacketSpan ctx _ hO _ hScaled
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hZero
  have hTrEq : ((ctx.Tᴴ * busProj m * ctx.T) * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ))).trace =
      compressedEffect ctx.ω.matrix ctx.T m i j := by
    rw [← compressedObservable_trace, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
    simp only [compressedObservable, compressedEffect, busProj, Matrix.trace, Matrix.diag,
      columnBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
  rw [hTrEq] at hZero
  exact (mul_ne_zero hPivot hEff) hZero

/-- **Exact Full-Sum Block Expansion of a Conjugated Matrix Unit:**
`U * (ω ⊗ₖ E_{j,i}) * Uᴴ = ∑_{a,b} (columnBlock U a j * ω * (columnBlock U b i)ᴴ) ⊗ₖ E_{a,b}`,
retaining BOTH off-diagonal (`a ≠ b`) and coincident (`a = b`) cross terms. -/
theorem gate_conj_matrixUnit_eq_sum_blocks (ω : PMat) (U : Gate B) (i j : Bus B) :
    U * (ω ⊗ₖ Matrix.single j i (1 : ℂ)) * Uᴴ =
      ∑ a : Bus B, ∑ b : Bus B,
        (columnBlock U a j * ω * (columnBlock U b i)ᴴ) ⊗ₖ Matrix.single a b (1 : ℂ) := by
  ext ⟨p, a⟩ ⟨q, b⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Matrix.single_apply, columnBlock]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [and_self, ↓reduceIte, mul_one,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B)]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun s _ => ?_
          simp
        · intro k _ hk; simp [Ne.symm hk]
        · simp
      · intro k _ hk
        refine Finset.sum_eq_zero fun t _ => ?_
        have hLeft : (∑ s : Path, ∑ l : Bus B,
            U (p, a) (s, l) * (ω s t * (if j = l ∧ i = k then (1 : ℂ) else 0))) = 0 := by
          refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun l _ => ?_
          simp [Ne.symm hk]
        rw [hLeft, zero_mul]
      · simp
    · intro b' _ hb'; simp [hb']
    · simp
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp [ha']
  · simp

/-- **Exact Full-Sum Split Block Transport Modulo `𝒩`:**
For any `U ∈ ctx.G` (including every split letter `L`), the full block sum retaining coincident
`a = b` cross terms satisfies exact quotient proportionality modulo `InKernelOrbitSpan ctx`. -/
theorem inKernelOrbitSpan_fullSum_block_transport [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r₀ s₀ i j : Bus B) (hPivot : H r₀ s₀ ≠ 0) (hij : i ≠ j)
    (U : Gate B) (hU : U ∈ ctx.G) :
    InKernelOrbitSpan ctx
      (H r₀ s₀ • (∑ a : Bus B, ∑ b : Bus B,
          (columnBlock U a j * ctx.ω.matrix * (columnBlock U b i)ᴴ) ⊗ₖ Matrix.single a b (1 : ℂ)) -
        H i j • (∑ a : Bus B, ∑ b : Bus B,
          (columnBlock U a s₀ * ctx.ω.matrix * (columnBlock U b r₀)ᴴ) ⊗ₖ Matrix.single a b (1 : ℂ))) := by
  rw [← gate_conj_matrixUnit_eq_sum_blocks ctx.ω.matrix U i j,
      ← gate_conj_matrixUnit_eq_sum_blocks ctx.ω.matrix U r₀ s₀]
  exact inKernelOrbitSpan_packet_diff ctx H hDiag hKern r₀ s₀ i j hPivot hij U hU

/-- **General Bus-Monomial Edge Transport Modulo `𝒩`:**
For any bus-monomial gate `U ∈ ctx.G` with permutation `σ : Bus B → Bus B` and `4×4` blocks `M`,
`H r₀ s₀ • ((M j * ω * (M i)ᴴ) ⊗ₖ E_{σ j, σ i}) - H i j • ((M s₀ * ω * (M r₀)ᴴ) ⊗ₖ E_{σ s₀, σ r₀}) ∈ 𝒩`. -/
theorem inKernelOrbitSpan_busMonomial_edge_transport [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r₀ s₀ i j : Bus B) (hPivot : H r₀ s₀ ≠ 0) (hij : i ≠ j)
    (U : Gate B) (hU : U ∈ ctx.G)
    (σ : Bus B → Bus B) (M : Bus B → PMat)
    (hMon : ∀ p q a b, U (p, a) (q, b) = if a = σ b then M b p q else 0) :
    InKernelOrbitSpan ctx
      (H r₀ s₀ • ((M j * ctx.ω.matrix * (M i)ᴴ) ⊗ₖ Matrix.single (σ j) (σ i) (1 : ℂ)) -
        H i j • ((M s₀ * ctx.ω.matrix * (M r₀)ᴴ) ⊗ₖ Matrix.single (σ s₀) (σ r₀) (1 : ℂ))) := by
  have hCollapse (x y : Bus B) :
      U * (ctx.ω.matrix ⊗ₖ Matrix.single y x (1 : ℂ)) * Uᴴ =
        (M y * ctx.ω.matrix * (M x)ᴴ) ⊗ₖ Matrix.single (σ y) (σ x) (1 : ℂ) := by
    rw [gate_conj_matrixUnit_eq_sum_blocks]
    rw [Finset.sum_eq_single (σ y)]
    · rw [Finset.sum_eq_single (σ x)]
      · congr 1
        have hBy : columnBlock U (σ y) y = M y := by
          ext p q; simp [columnBlock, hMon]
        have hBx : columnBlock U (σ x) x = M x := by
          ext p q; simp [columnBlock, hMon]
        rw [hBy, hBx]
      · intro b _ hb
        have hB0 : columnBlock U b x = 0 := by
          ext p q; simp [columnBlock, hMon, hb]
        rw [hB0, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_kronecker]
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      have hA0 : columnBlock U a y = 0 := by
        ext p q; simp [columnBlock, hMon, ha]
      rw [hA0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_kronecker]
    · simp
  rw [← hCollapse i j, ← hCollapse r₀ s₀]
  exact inKernelOrbitSpan_packet_diff ctx H hDiag hKern r₀ s₀ i j hPivot hij U hU

/-! ## Section 2: Exact Paired-Word / Mixed-Split Return Bridge to `hOrbitOrPPT` -/

omit [Fintype B] in
private lemma localLiftA_one : localLiftA (1 : SiteGate B) = (1 : Gate B) := by
  ext ⟨⟨a₁, b₁⟩, k₁⟩ ⟨⟨a₂, b₂⟩, k₂⟩
  simp only [localLiftA, Matrix.one_apply, Prod.mk.injEq]
  by_cases hb : b₁ = b₂
  · subst hb; by_cases ha : a₁ = a₂ <;> by_cases hk : k₁ = k₂ <;> simp [ha, hk]
  · simp [hb]

private lemma isR3SplitOrLocal_one_empty : IsR3SplitOrLocal (1 : SiteGate B) (∅ : Set (Bus B)) := by
  refine ⟨?_, fun u hu => (Set.notMem_empty u hu).elim⟩
  intro u _
  refine ⟨u, (1 : CMatrix Qubit Qubit), by simp, by simp, ?_⟩
  intro b m a
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases hm : m = u <;> by_cases hb : b = a <;> simp [hm, hb]

/-- **Exact `A_T = 0` Discharge for Any Paired Word (`Is3B3PairWord`):**
Applying `r3_3B3_pairWord_siteA_local_offdiag_zero` (`Uncond.lean:462`) with the trivial local
identity `g = 1` immediately proves `fullMatterBlock ctx.ω.matrix ctx.T s₀ r₀ = 0`. -/
theorem r3_3B3_pairWord_AT_zero [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hGe3 : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hTerm : ctx.T = localCircuit w) (hWord : Is3B3PairWord ctx w)
    (r₀ s₀ : Bus B) (hPivot : H r₀ s₀ ≠ 0) :
    fullMatterBlock ctx.ω.matrix ctx.T s₀ r₀ = 0 := by
  have hrs : s₀ ≠ r₀ := fun h => hPivot (h ▸ hDiag r₀)
  have hZero := r3_3B3_pairWord_siteA_local_offdiag_zero ctx H hH hDiag hNe hKern c₀ hGe3
    w hMem hWord (1 : SiteGate B) (by rw [localLiftA_one]; exact one_mem_G ctx)
    isR3SplitOrLocal_one_empty s₀ r₀ hrs
  rw [localLiftA_one, Matrix.one_mul, ← hTerm] at hZero
  rw [← partialTraceRight_matrixUnit_eq_fullMatterBlock]
  exact hZero

/-- **Exact Basis PPT Discharge for Any Paired Word (`Is3B3PairWord`):**
Applies `r3_3B3_pairWord_ppt` (`Uncond.lean:166`) to each rank-1 basis density `Matrix.single i i 1`. -/
theorem r3_3B3_pairWord_basis_ppt [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hTerm : ctx.T = localCircuit w) (hWord : Is3B3PairWord ctx w)
    (i : Bus B) :
    (Classification.partialTranspose (fullMatterBlock ctx.ω.matrix ctx.T i i)).PosSemidef := by
  have hSinglePSD : (Matrix.single i i (1 : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
      by_cases h1 : i = a ∧ i = b
      · obtain ⟨rfl, rfl⟩ := h1; simp
      · have h2 : ¬ (i = b ∧ i = a) := fun h => h1 ⟨h.2, h.1⟩
        simp [h1, h2]
    · intro x
      have hQuad : star x ⬝ᵥ (Matrix.single i i (1 : ℂ) *ᵥ x) = star (x i) * x i := by
        simp only [dotProduct, Matrix.mulVec, Matrix.single_apply]
        rw [Finset.sum_eq_single i]
        · congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        · intro a _ ha
          simp [Ne.symm ha]
        · simp
      rw [hQuad]
      exact (mul_star_self_nonneg (x i)).trans_eq (mul_comm _ _)
  have hPPT := r3_3B3_pairWord_ppt ctx H hH hDiag hNe hKern w hMem hWord
    (Matrix.single i i (1 : ℂ)) hSinglePSD
  rw [← hTerm, partialTraceRight_matrixUnit_eq_fullMatterBlock] at hPPT
  exact hPPT

/-- **Direct Paired-Word Supply of `hOrbitOrPPT` Third Disjunct (`SplitProj3B3.lean:1335`):** -/
theorem r3_3B3_pairWord_supplies_hOrbitOrPPT_third [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hGe3 : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hTerm : ctx.T = localCircuit w) (hWord : Is3B3PairWord ctx w) :
    ∃ (r₀ s₀ : Bus B), H r₀ s₀ ≠ 0 ∧
      fullMatterBlock ctx.ω.matrix ctx.T s₀ r₀ = 0 ∧
      ∀ i : Bus B,
        (Classification.partialTranspose (fullMatterBlock ctx.ω.matrix ctx.T i i)).PosSemidef := by
  obtain ⟨r₀, s₀, hPivot⟩ : ∃ r₀ s₀, H r₀ s₀ ≠ 0 := by
    by_contra! hZ; exact hNe (Matrix.ext hZ)
  exact ⟨r₀, s₀, hPivot,
    r3_3B3_pairWord_AT_zero ctx H hH hDiag hNe hKern c₀ hGe3 w hMem hTerm hWord r₀ s₀ hPivot,
    r3_3B3_pairWord_basis_ppt ctx H hH hDiag hNe hKern w hMem hTerm hWord⟩

/-- **Unified Binary Dichotomy Return to `¬ thresholdCompatible .pos (entanglementSignal m)`:**
Discharges `r3_3B3_not_gie_of_signed_packet_orbit_or_fullSum_ppt` (`SplitProj3B3.lean:1312`)
directly from the clean binary dichotomy:
  either `Is3B3PairWord ctx w` (paired-word PPT return via `A_T = 0` + basis PPT), OR
  a strict-kernel defect of some observable `O ∈ InSignedPacketSpan ctx`. -/
theorem r3_3B3_not_gie_of_pairWord_or_signedPacketSpan_defect [Nonempty B]
    (m : Model) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hDichotomy :
      Is3B3PairWord ctx w ∨
      ∃ (O : Gate B) (_ : InSignedPacketSpan ctx O)
        (r₀ s₀ i j : Bus B) (_ : H r₀ s₀ ≠ 0) (_ : i ≠ j),
        H r₀ s₀ * compressedObservable ctx.ω.matrix O i j -
          H i j * compressedObservable ctx.ω.matrix O r₀ s₀ ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine r3_3B3_not_gie_of_signed_packet_orbit_or_fullSum_ppt m ctx H hH hDiag hNe hKern
    c₀ hCard hEqA hEqB w hLeg hTerm ρ hρ hNative ?_
  intro _
  rcases hDichotomy with hPair | hDef
  · right; right; left
    obtain ⟨r₀, s₀, hPivot, hAT0, hBasis⟩ :=
      r3_3B3_pairWord_supplies_hOrbitOrPPT_third ctx H hH hDiag hNe hKern c₀ hCard w hLeg.1 hTerm hPair
    exact ⟨r₀, s₀, hPivot, hAT0, fun i _ => hBasis i⟩
  · exact Or.inl hDef

/-- **Mixed-Split Induction Reduction of Full `3B-III` Leaf:**
Combines `r3_3B3_not_gie_of_pairWord_or_signedPacketSpan_defect` with
`r3_3B3_pairWord_of_mixed_split_steps` (`Uncond.lean:2795`), reducing the entire `3B-III` leaf
directly to `Is3B3MixedSplitClosedA ctx ∧ Is3B3MixedSplitClosedA ctx.swap` OR a signed-packet defect. -/
theorem r3_3B3_not_gie_of_mixed_split_or_signedPacketSpan_defect [Nonempty B]
    (m : Model) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (hSliceA : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (hSliceB : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hStepOrDefect :
      (Is3B3MixedSplitClosedA ctx ∧ Is3B3MixedSplitClosedA ctx.swap) ∨
      ∃ (O : Gate B) (_ : InSignedPacketSpan ctx O)
        (r₀ s₀ i j : Bus B) (_ : H r₀ s₀ ≠ 0) (_ : i ≠ j),
        H r₀ s₀ * compressedObservable ctx.ω.matrix O i j -
          H i j * compressedObservable ctx.ω.matrix O r₀ s₀ ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine r3_3B3_not_gie_of_pairWord_or_signedPacketSpan_defect m ctx H hH hDiag hNe hKern
    c₀ hCard hEqA hEqB w hLeg hTerm ρ hρ hNative ?_
  rcases hStepOrDefect with ⟨hMA, hMB⟩ | hDef
  · exact Or.inl (r3_3B3_pairWord_of_mixed_split_steps ctx H hH hDiag hNe hKern c₀ hCard
      hEqA hEqB hSliceA hSliceB hMA hMB w hLeg)
  · exact Or.inr hDef

/-! ## Section 3: Universal Singular Equatorial Leg-Density Invertibility (`dim ker(ω) ≤ 1`) -/

private lemma cayley_hamilton_2x2 (K : CMatrix Qubit Qubit) :
    K * K - K.trace • K + K.det • (1 : CMatrix Qubit Qubit) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

/-- **Universal Kernel-Dimension Bound (`dim ker(ω) ≤ 1`) for Rank-3 Equatorial States:**
Any two kernel vectors `u, v ∈ ker(ctx.ω.matrix)` are linearly dependent whenever `hEqA`,
`1 ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix`, and `Matrix.single 0 1 1 ∈ sliceSubspaceA_r3 ctx.ω.matrix`
(so even singular rank-3 equatorial `ω` has `rank(ω) ≥ 3`, never `≤ 2`!).
Proof uses `r3_3B3_equatorial_block_isUnit` and the exact 2×2 Cayley–Hamilton identity
`N + tr(K) • D + det(K) • Nᴴ = 0`. -/
theorem r3_3B3_omega_ker_dim_le1 [Nonempty B] (ctx : QuantumContext B)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0, b) (0, b') = ctx.ω.matrix (1, b) (1, b'))
    (hSliceB : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (hE01 : Matrix.single (0 : Qubit) 1 (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (u v : Path → ℂ) (hu : ctx.ω.matrix *ᵥ u = 0) (hv : ctx.ω.matrix *ᵥ v = 0) :
    ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α • u + β • v = 0 := by
  let ω := ctx.ω.matrix
  let D : CMatrix Qubit Qubit := Matrix.of fun b b' => ω (0, b) (0, b')
  let N : CMatrix Qubit Qubit := Matrix.of fun b b' => ω (0, b) (1, b')
  have hDUnit : IsUnit D.det := r3_3B3_equatorial_block_isUnit ctx hEqA hSliceB
  have hDInj : Function.Injective D.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det D).mpr hDUnit)
  have hHerm : ∀ p q : Path, ω q p = star (ω p q) := fun p q => by
    have h := congrFun (congrFun ctx.ω.positive.1 q) p
    simpa [Matrix.conjTranspose_apply] using h.symm
  let u₁ : Qubit → ℂ := fun b => u (1, b)
  let v₁ : Qubit → ℂ := fun b => v (1, b)
  by_cases hDet : u₁ 0 * v₁ 1 - u₁ 1 * v₁ 0 = 0
  · -- `u₁` and `v₁` are linearly dependent in `ℂ²`, so some nontrivial combination kills `w₁`,
    -- and then `D *ᵥ w₀ = 0` forces `w₀ = 0`!
    have hDep1 : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α • u₁ + β • v₁ = 0 := by
      by_cases hu0 : u₁ 0 = 0
      · by_cases hu1 : u₁ 1 = 0
        · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
          funext b; fin_cases b <;> dsimp <;> simp [hu0, hu1]
        · refine ⟨v₁ 1, -u₁ 1, Or.inr (neg_ne_zero.mpr hu1), ?_⟩
          funext b; fin_cases b <;> dsimp
          · rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hDet
            have hv0 : v₁ 0 = 0 := (mul_eq_zero.mp hDet).resolve_left hu1
            simp [hu0, hv0]
          · ring
      · refine ⟨v₁ 0, -u₁ 0, Or.inr (neg_ne_zero.mpr hu0), ?_⟩
        funext b; fin_cases b <;> dsimp
        · ring
        · linear_combination -hDet
    obtain ⟨α, β, hNZ, hZero1⟩ := hDep1
    refine ⟨α, β, hNZ, ?_⟩
    let w : Path → ℂ := α • u + β • v
    have hwKer : ω *ᵥ w = 0 := by
      change ctx.ω.matrix *ᵥ (α • u + β • v) = 0
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv, smul_zero, smul_zero,
        add_zero]
    have hw1 : ∀ b : Qubit, w (1, b) = 0 := fun b => congrFun hZero1 b
    have hw0_eq : D *ᵥ (fun b => w (0, b)) = 0 := by
      funext b
      have hRow := congrFun hwKer (0, b)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
        Fin.sum_univ_two, hw1, mul_zero, add_zero, Pi.zero_apply] at hRow
      simpa [D, Matrix.mulVec, dotProduct] using hRow
    have hw0 : (fun b => w (0, b)) = 0 := hDInj (by simpa [Matrix.mulVec_zero] using hw0_eq)
    funext ⟨a, b⟩
    fin_cases a
    · exact congrFun hw0 b
    · exact hw1 b
  · -- `u₁, v₁` span `ℂ²`, so every `y ∈ ℂ²` lifts to `(K *ᵥ y, y) ∈ ker(ω)`!
    exfalso
    let δ : ℂ := u₁ 0 * v₁ 1 - u₁ 1 * v₁ 0
    have hLift (y : Qubit → ℂ) : ∃ x : Qubit → ℂ,
        D *ᵥ x + N *ᵥ y = 0 ∧ Nᴴ *ᵥ x + D *ᵥ y = 0 := by
      let α : ℂ := (y 0 * v₁ 1 - y 1 * v₁ 0) / δ
      let β : ℂ := (u₁ 0 * y 1 - u₁ 1 * y 0) / δ
      let w : Path → ℂ := α • u + β • v
      have hwKer : ω *ᵥ w = 0 := by
        change ctx.ω.matrix *ᵥ (α • u + β • v) = 0
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv, smul_zero, smul_zero,
          add_zero]
      have hw1 : ∀ b : Qubit, w (1, b) = y b := by
        intro b
        fin_cases b <;> dsimp
        · change (y 0 * v₁ 1 - y 1 * v₁ 0) / δ * u₁ 0 + (u₁ 0 * y 1 - u₁ 1 * y 0) / δ * v₁ 0 = y 0
          have hMul : ((y 0 * v₁ 1 - y 1 * v₁ 0) / δ * u₁ 0 +
              (u₁ 0 * y 1 - u₁ 1 * y 0) / δ * v₁ 0) * δ = y 0 * δ := by
            have h1 : (y 0 * v₁ 1 - y 1 * v₁ 0) / δ * u₁ 0 * δ = (y 0 * v₁ 1 - y 1 * v₁ 0) * u₁ 0 := by
              rw [mul_right_comm, div_mul_cancel₀ _ hDet]
            have h2 : (u₁ 0 * y 1 - u₁ 1 * y 0) / δ * v₁ 0 * δ = (u₁ 0 * y 1 - u₁ 1 * y 0) * v₁ 0 := by
              rw [mul_right_comm, div_mul_cancel₀ _ hDet]
            rw [add_mul, h1, h2]; dsimp only [δ]; ring
          exact mul_right_cancel₀ hDet hMul
        · change (y 0 * v₁ 1 - y 1 * v₁ 0) / δ * u₁ 1 + (u₁ 0 * y 1 - u₁ 1 * y 0) / δ * v₁ 1 = y 1
          have hMul : ((y 0 * v₁ 1 - y 1 * v₁ 0) / δ * u₁ 1 +
              (u₁ 0 * y 1 - u₁ 1 * y 0) / δ * v₁ 1) * δ = y 1 * δ := by
            have h1 : (y 0 * v₁ 1 - y 1 * v₁ 0) / δ * u₁ 1 * δ = (y 0 * v₁ 1 - y 1 * v₁ 0) * u₁ 1 := by
              rw [mul_right_comm, div_mul_cancel₀ _ hDet]
            have h2 : (u₁ 0 * y 1 - u₁ 1 * y 0) / δ * v₁ 1 * δ = (u₁ 0 * y 1 - u₁ 1 * y 0) * v₁ 1 := by
              rw [mul_right_comm, div_mul_cancel₀ _ hDet]
            rw [add_mul, h1, h2]; dsimp only [δ]; ring
          exact mul_right_cancel₀ hDet hMul
      refine ⟨fun b => w (0, b), ?_, ?_⟩
      · funext b
        have hRow := congrFun hwKer (0, b)
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
          Fin.sum_univ_two, hw1, Pi.zero_apply] at hRow
        simpa [D, N, Matrix.mulVec, dotProduct] using hRow
      · funext b
        have hRow := congrFun hwKer (1, b)
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
          Fin.sum_univ_two, hw1, Pi.zero_apply] at hRow
        have hBlock0 : ∀ b' : Qubit, ω (1, b) (0, b') = Nᴴ b b' := fun b' => by
          simp [N, Matrix.conjTranspose_apply, hHerm (0, b') (1, b)]
        have hBlock1 : ∀ b' : Qubit, ω (1, b) (1, b') = D b b' := fun b' =>
          (hEqA b b').symm
        simp only [hBlock0, hBlock1] at hRow
        simpa [Matrix.mulVec, dotProduct] using hRow
    obtain ⟨x₀, hDK0, hNK0⟩ := hLift (fun b => if b = 0 then (1 : ℂ) else 0)
    obtain ⟨x₁, hDK1, hNK1⟩ := hLift (fun b => if b = 1 then (1 : ℂ) else 0)
    let K : CMatrix Qubit Qubit := Matrix.of fun b j => if j = 0 then x₀ b else x₁ b
    have hDK : D * K = -N := by
      ext b j
      fin_cases j <;> dsimp
      · have h := congrFun hDK0 b
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h
        have h' : (D * K) b 0 + N b 0 = 0 := by
          simpa [K, Matrix.mul_apply, Fin.sum_univ_two] using h
        exact eq_neg_of_add_eq_zero_left h'
      · have h := congrFun hDK1 b
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h
        have h' : (D * K) b 1 + N b 1 = 0 := by
          simpa [K, Matrix.mul_apply, Fin.sum_univ_two] using h
        exact eq_neg_of_add_eq_zero_left h'
    have hNK : Nᴴ * K = -D := by
      ext b j
      fin_cases j <;> dsimp
      · have h := congrFun hNK0 b
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h
        have h' : (Nᴴ * K) b 0 + D b 0 = 0 := by
          simpa [K, Matrix.mul_apply, Fin.sum_univ_two] using h
        exact eq_neg_of_add_eq_zero_left h'
      · have h := congrFun hNK1 b
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h
        have h' : (Nᴴ * K) b 1 + D b 1 = 0 := by
          simpa [K, Matrix.mul_apply, Fin.sum_univ_two] using h
        exact eq_neg_of_add_eq_zero_left h'
    -- Exact 2×2 Cayley–Hamilton identity: `N + tr(K) • D + det(K) • Nᴴ = 0`!
    have hLinDep : N + K.trace • D + K.det • Nᴴ = 0 := by
      have hCH := congrArg (fun M => Nᴴ * M) (cayley_hamilton_2x2 K)
      simp only [Matrix.mul_zero, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
        ← Matrix.mul_assoc, hNK, Matrix.neg_mul, hDK, neg_neg, smul_neg, sub_neg_eq_add] at hCH
      exact hCH
    obtain ⟨X, hX⟩ := hE01
    change sliceA_r3 ω X = Matrix.single (0 : Qubit) 1 (1 : ℂ) at hX
    have h01 : (sliceA_r3 ω X) 0 1 = 1 := by rw [hX]; simp
    have h00 : (sliceA_r3 ω X) 0 0 = 0 := by rw [hX]; simp
    have h10 : (sliceA_r3 ω X) 1 0 = 0 := by rw [hX]; simp
    have hSum0 :
        (sliceA_r3 ω X) 0 1 + K.trace * (sliceA_r3 ω X) 0 0 + K.det * (sliceA_r3 ω X) 1 0 = 0 := by
      have hEntry (b b' : Qubit) :
          ω (0, b) (1, b') + K.trace * ω (0, b) (0, b') + K.det * ω (1, b) (0, b') = 0 := by
        have h := congrFun (congrFun hLinDep b) b'
        have h10' : (starRingEnd ℂ) (ω (0, b') (1, b)) = ω (1, b) (0, b') :=
          (hHerm (0, b') (1, b)).symm
        simpa [D, N, Matrix.conjTranspose_apply, h10'] using h
      simp only [sliceA_r3, Finset.mul_sum]
      calc
        (∑ b : Qubit, ∑ b' : Qubit, ω (0, b) (1, b') * X b' b) +
            (∑ b : Qubit, ∑ b' : Qubit, K.trace * (ω (0, b) (0, b') * X b' b)) +
            (∑ b : Qubit, ∑ b' : Qubit, K.det * (ω (1, b) (0, b') * X b' b))
            = ∑ b : Qubit, ∑ b' : Qubit,
                (ω (0, b) (1, b') + K.trace * ω (0, b) (0, b') + K.det * ω (1, b) (0, b')) * X b' b := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring
        _ = 0 := by
              refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => ?_
              rw [hEntry b b', zero_mul]
    rw [h01, h00, h10] at hSum0
    norm_num at hSum0

private lemma leg_coisometries_full (L₀ L₁ : Matrix Qubit Path ℂ)
    (hc : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1) :
    L₀ * L₀ᴴ = 1 ∧ L₁ * L₁ᴴ = 1 ∧ L₀ * L₁ᴴ = 0 ∧ L₁ * L₀ᴴ = 0 := by
  let L : CMatrix Path Path := fun p q => if p.1 = 0 then L₀ p.2 q else L₁ p.2 q
  have hL : Lᴴ * L = 1 := by
    ext p q
    have he := congrFun (congrFun hc p) q
    simpa [L, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two] using he
  have hR := mul_eq_one_comm.mp hL
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext b c
  · simpa [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hR (0, b)) (0, c)
  · simpa [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hR (1, b)) (1, c)
  · simpa [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hR (0, b)) (1, c)
  · simpa [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hR (1, b)) (0, c)

/-- **Universal Leg-Density Invertibility for Every Equal-Leg Pair (Even Singular Rank-3 `ω`):**
For ANY `L₀, L₁ : Matrix Qubit Path ℂ` with `L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1` and
`L₀ * ctx.ω.matrix * L₀ᴴ = L₁ * ctx.ω.matrix * L₁ᴴ`, the `2×2` leg density `L₀ * ω * L₀ᴴ`
is strictly invertible (`IsUnit (L₀ * ctx.ω.matrix * L₀ᴴ).det`)! -/
theorem r3_3B3_pairFixed_leg_density_isUnit [Nonempty B] (ctx : QuantumContext B)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0, b) (0, b') = ctx.ω.matrix (1, b) (1, b'))
    (hSliceB : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (hE01 : Matrix.single (0 : Qubit) 1 (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (L₀ L₁ : Matrix Qubit Path ℂ)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hEq : L₀ * ctx.ω.matrix * L₀ᴴ = L₁ * ctx.ω.matrix * L₁ᴴ) :
    IsUnit (L₀ * ctx.ω.matrix * L₀ᴴ).det := by
  let M : CMatrix Qubit Qubit := L₀ * ctx.ω.matrix * L₀ᴴ
  apply (Matrix.isUnit_iff_isUnit_det M).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  obtain ⟨h00, h11, h01, h10⟩ := leg_coisometries_full L₀ L₁ hComp
  have hNull : ∀ z : Qubit → ℂ, M *ᵥ z = 0 → z = 0 := by
    intro z hz
    by_contra hzNe
    have hKer0 : ctx.ω.matrix *ᵥ (L₀ᴴ *ᵥ z) = 0 := by
      apply (ctx.ω.positive.dotProduct_mulVec_zero_iff (L₀ᴴ *ᵥ z)).mp
      calc
        star (L₀ᴴ *ᵥ z) ⬝ᵥ (ctx.ω.matrix *ᵥ (L₀ᴴ *ᵥ z))
            = star z ⬝ᵥ ((L₀ * ctx.ω.matrix * L₀ᴴ) *ᵥ z) := by
              rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
                ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                Matrix.mul_assoc]
        _ = star z ⬝ᵥ 0 := by rw [hz]
        _ = 0 := dotProduct_zero _
    have hKer1 : ctx.ω.matrix *ᵥ (L₁ᴴ *ᵥ z) = 0 := by
      apply (ctx.ω.positive.dotProduct_mulVec_zero_iff (L₁ᴴ *ᵥ z)).mp
      calc
        star (L₁ᴴ *ᵥ z) ⬝ᵥ (ctx.ω.matrix *ᵥ (L₁ᴴ *ᵥ z))
            = star z ⬝ᵥ ((L₁ * ctx.ω.matrix * L₁ᴴ) *ᵥ z) := by
              rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
                ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                Matrix.mul_assoc]
        _ = star z ⬝ᵥ (M *ᵥ z) := by rw [← hEq]
        _ = star z ⬝ᵥ 0 := by rw [hz]
        _ = 0 := dotProduct_zero _
    obtain ⟨α, β, hNZ, hDep⟩ :=
      r3_3B3_omega_ker_dim_le1 ctx hEqA hSliceB hE01 (L₀ᴴ *ᵥ z) (L₁ᴴ *ᵥ z) hKer0 hKer1
    have hα : α • z = 0 := by
      have h := congrArg (fun x => L₀ *ᵥ x) hDep
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
        Matrix.mulVec_mulVec, h00, h01, Matrix.one_mulVec, Matrix.zero_mulVec, smul_zero,
        add_zero] at h
      exact h
    have hβ : β • z = 0 := by
      have h := congrArg (fun x => L₁ *ᵥ x) hDep
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
        Matrix.mulVec_mulVec, h10, h11, Matrix.one_mulVec, Matrix.zero_mulVec, smul_zero,
        zero_add] at h
      exact h
    rcases hNZ with hαNe | hβNe
    · exact hzNe ((smul_eq_zero.mp hα).resolve_left hαNe)
    · exact hzNe ((smul_eq_zero.mp hβ).resolve_left hβNe)
  intro x y h
  exact sub_eq_zero.mp (hNull (x - y) (by rw [Matrix.mulVec_sub, h, sub_self]))

/-! ## Section 4: Uniform First Mixed Split Append Obstructions (Arbitrary Bus `B`) -/

private lemma unitary_row_unique_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : CMatrix ι ι) (hg : g * gᴴ = 1) (r c₀ : ι) (hUnit : g r c₀ * star (g r c₀) = 1)
    (c : ι) (hc : c ≠ c₀) :
    g r c = 0 := by
  have hRow : ∑ x : ι, g r x * star (g r x) = 1 := by
    have h := congrFun (congrFun hg r) r
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hSumRe : ∑ x : ι, Complex.normSq (g r x) = 1 := by
    have hRe := congrArg Complex.re hRow
    rw [Complex.re_sum] at hRe
    have hTerm : ∀ x : ι, (g r x * star (g r x)).re = Complex.normSq (g r x) := fun x => by
      change (g r x * (starRingEnd ℂ) (g r x)).re = Complex.normSq (g r x)
      rw [Complex.mul_conj, Complex.ofReal_re]
    simpa [hTerm] using hRe
  have hUnitRe : Complex.normSq (g r c₀) = 1 := by
    have hRe := congrArg Complex.re hUnit
    change (g r c₀ * (starRingEnd ℂ) (g r c₀)).re = (1 : ℂ).re at hRe
    rw [Complex.mul_conj, Complex.ofReal_re] at hRe
    simpa using hRe
  have hRestZero : ∑ x ∈ Finset.univ.erase c₀, Complex.normSq (g r x) = 0 := by
    have hSplit := Finset.add_sum_erase Finset.univ (fun x => Complex.normSq (g r x))
      (Finset.mem_univ c₀)
    linarith
  have hZeroSq : Complex.normSq (g r c) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg _)).mp hRestZero c
      (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
  exact Complex.normSq_eq_zero.mp hZeroSq

private lemma pairFixedA_row_vanish_exterior [Nonempty B] (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (u m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ)
    (hm : m₀ ≠ m₁) (hvu : v ≠ u) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hu : ∀ a b k p, localCircuit w ((a, b), k) (p, u) =
      if k = m₀ then U a 0 * L₀ b p else if k = m₁ then U a 0 * L₁ b p else 0)
    (hv : ∀ a b k p, localCircuit w ((a, b), k) (p, v) =
      if k = m₀ then U a 1 * (J * L₀) b p else if k = m₁ then -(U a 1 * (J * L₁) b p) else 0)
    (t : Bus B) (htu : t ≠ u) (htv : t ≠ v) (k : Bus B) (hk : k = m₀ ∨ k = m₁)
    (a b : Qubit) (p : Path) :
    localCircuit w ((a, b), k) (p, t) = 0 := by
  have hW := (ctx.hG_unit _ (localCircuit_mem_G_of_3B3 ctx w hMem)).2
  have hUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hJr : J * Jᴴ = 1 := mul_eq_one_comm.mp hJ
  obtain ⟨h00, h11, _, _⟩ := leg_coisometries_full L₀ L₁ hComp
  have hRowSum : ∑ x : Whole (Bus B),
      localCircuit w ((a, b), k) x * star (localCircuit w ((a, b), k) x) = 1 := by
    have h := congrFun (congrFun hW ((a, b), k)) ((a, b), k)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hPairSat :
      (∑ q : Path, localCircuit w ((a, b), k) (q, u) * star (localCircuit w ((a, b), k) (q, u))) +
      (∑ q : Path, localCircuit w ((a, b), k) (q, v) * star (localCircuit w ((a, b), k) (q, v))) = 1 := by
    have hUrow : U a 0 * star (U a 0) + U a 1 * star (U a 1) = 1 := by
      have h := congrFun (congrFun hUr a) a
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
    have hL (L : Matrix Qubit Path ℂ) (hLL : L * Lᴴ = 1) :
        (∑ q : Path, L b q * star (L b q)) = 1 ∧
        (∑ q : Path, (J * L) b q * star ((J * L) b q)) = 1 := by
      constructor
      · have h := congrFun (congrFun hLL b) b
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
      · have hJL : (J * L) * (J * L)ᴴ = 1 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L, hLL,
            Matrix.one_mul, hJr]
        have h := congrFun (congrFun hJL b) b
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
        exact h
    rcases hk with rfl | rfl
    · simp only [hu, hv, ↓reduceIte]
      have h1 : (∑ q : Path, U a 0 * L₀ b q * star (U a 0 * L₀ b q)) = U a 0 * star (U a 0) := by
        calc
          _ = (U a 0 * star (U a 0)) * (∑ q : Path, L₀ b q * star (L₀ b q)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_; rw [star_mul']; ring
          _ = U a 0 * star (U a 0) := by rw [(hL L₀ h00).1, mul_one]
      have h2 : (∑ q : Path, U a 1 * (J * L₀) b q * star (U a 1 * (J * L₀) b q)) =
          U a 1 * star (U a 1) := by
        calc
          _ = (U a 1 * star (U a 1)) * (∑ q : Path, (J * L₀) b q * star ((J * L₀) b q)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_; rw [star_mul']; ring
          _ = U a 1 * star (U a 1) := by rw [(hL L₀ h00).2, mul_one]
      rw [h1, h2, hUrow]
    · simp only [hu, hv, hm.symm, ↓reduceIte]
      have h1 : (∑ q : Path, U a 0 * L₁ b q * star (U a 0 * L₁ b q)) = U a 0 * star (U a 0) := by
        calc
          _ = (U a 0 * star (U a 0)) * (∑ q : Path, L₁ b q * star (L₁ b q)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_; rw [star_mul']; ring
          _ = U a 0 * star (U a 0) := by rw [(hL L₁ h11).1, mul_one]
      have h2 : (∑ q : Path, (-(U a 1 * (J * L₁) b q)) * star (-(U a 1 * (J * L₁) b q))) =
          U a 1 * star (U a 1) := by
        calc
          _ = (U a 1 * star (U a 1)) * (∑ q : Path, (J * L₁) b q * star ((J * L₁) b q)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
                rw [star_neg, neg_mul_neg, star_mul']; ring
          _ = U a 1 * star (U a 1) := by rw [(hL L₁ h11).2, mul_one]
      rw [h1, h2, hUrow]
  have hSumRe : ∑ x : Bus B, ∑ q : Path, Complex.normSq (localCircuit w ((a, b), k) (q, x)) = 1 := by
    have hRe := congrArg Complex.re hRowSum
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm, Complex.re_sum] at hRe
    have hTerm : ∀ x : Bus B, ∀ q : Path,
        (localCircuit w ((a, b), k) (q, x) * star (localCircuit w ((a, b), k) (q, x))).re =
          Complex.normSq (localCircuit w ((a, b), k) (q, x)) := fun x q => by
      change (localCircuit w ((a, b), k) (q, x) * (starRingEnd ℂ) (localCircuit w ((a, b), k) (q, x))).re = _
      rw [Complex.mul_conj, Complex.ofReal_re]
    simpa [Complex.re_sum, hTerm] using hRe
  have hPairRe :
      (∑ q : Path, Complex.normSq (localCircuit w ((a, b), k) (q, u))) +
      (∑ q : Path, Complex.normSq (localCircuit w ((a, b), k) (q, v))) = 1 := by
    have hRe := congrArg Complex.re hPairSat
    have hTerm : ∀ x : Bus B, ∀ q : Path,
        (localCircuit w ((a, b), k) (q, x) * star (localCircuit w ((a, b), k) (q, x))).re =
          Complex.normSq (localCircuit w ((a, b), k) (q, x)) := fun x q => by
      change (localCircuit w ((a, b), k) (q, x) * (starRingEnd ℂ) (localCircuit w ((a, b), k) (q, x))).re = _
      rw [Complex.mul_conj, Complex.ofReal_re]
    simpa [Complex.add_re, Complex.re_sum, hTerm] using hRe
  let f : Bus B → ℝ := fun x => ∑ q : Path, Complex.normSq (localCircuit w ((a, b), k) (q, x))
  have hfNonneg : ∀ x, 0 ≤ f x := fun x => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
  have hSplit1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)
  have hvMem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
  have hSplit2 := Finset.add_sum_erase (Finset.univ.erase u) f hvMem
  have hRestZero : ∑ x ∈ (Finset.univ.erase u).erase v, f x = 0 := by linarith
  have htMem : t ∈ (Finset.univ.erase u).erase v :=
    Finset.mem_erase.mpr ⟨htv, Finset.mem_erase.mpr ⟨htu, Finset.mem_univ t⟩⟩
  have hft0 : f t = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hfNonneg x)).mp hRestZero t htMem
  have hNorm0 : Complex.normSq (localCircuit w ((a, b), k) (p, t)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => Complex.normSq_nonneg _)).mp hft0 p (Finset.mem_univ p)
  exact Complex.normSq_eq_zero.mp hNorm0

private lemma unitary_block_row_vanish (g : SiteGate B) (hg : g * gᴴ = 1)
    (m₀ n_loc : Bus B) (D : CMatrix Qubit Qubit) (hDr : D * Dᴴ = 1)
    (hCol : ∀ b k a, g (b, k) (a, m₀) = if k = n_loc then D b a else 0)
    (b a : Qubit) (m : Bus B) (hm : m ≠ m₀) :
    g (b, n_loc) (a, m) = 0 := by
  have hRow : ∑ x : Qubit × Bus B, g (b, n_loc) x * star (g (b, n_loc) x) = 1 := by
    have h := congrFun (congrFun hg (b, n_loc)) (b, n_loc)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hSat : ∑ x : Qubit, g (b, n_loc) (x, m₀) * star (g (b, n_loc) (x, m₀)) = 1 := by
    simp only [hCol, ↓reduceIte]
    have h := congrFun (congrFun hDr b) b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hSumRe : ∑ y : Bus B, ∑ x : Qubit, Complex.normSq (g (b, n_loc) (x, y)) = 1 := by
    have hRe := congrArg Complex.re hRow
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B), Finset.sum_comm, Complex.re_sum] at hRe
    have hTerm : ∀ y : Bus B, ∀ x : Qubit,
        (g (b, n_loc) (x, y) * star (g (b, n_loc) (x, y))).re =
          Complex.normSq (g (b, n_loc) (x, y)) := fun y x => by
      change (g (b, n_loc) (x, y) * (starRingEnd ℂ) (g (b, n_loc) (x, y))).re = _
      rw [Complex.mul_conj, Complex.ofReal_re]
    simpa [Complex.re_sum, hTerm] using hRe
  have hSatRe : ∑ x : Qubit, Complex.normSq (g (b, n_loc) (x, m₀)) = 1 := by
    have hRe := congrArg Complex.re hSat
    have hTerm : ∀ x : Qubit,
        (g (b, n_loc) (x, m₀) * star (g (b, n_loc) (x, m₀))).re =
          Complex.normSq (g (b, n_loc) (x, m₀)) := fun x => by
      change (g (b, n_loc) (x, m₀) * (starRingEnd ℂ) (g (b, n_loc) (x, m₀))).re = _
      rw [Complex.mul_conj, Complex.ofReal_re]
    simpa [Complex.re_sum, hTerm] using hRe
  let f : Bus B → ℝ := fun y => ∑ x : Qubit, Complex.normSq (g (b, n_loc) (x, y))
  have hSplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ m₀)
  have hRest0 : ∑ y ∈ Finset.univ.erase m₀, f y = 0 := by linarith
  have hfm0 : f m = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _)).mp
      hRest0 m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
  have hNorm0 : Complex.normSq (g (b, n_loc) (a, m)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg _)).mp hfm0 a (Finset.mem_univ a)
  exact Complex.normSq_eq_zero.mp hNorm0

omit [DecidableEq B] in
private lemma localLiftA_mul_entry (g : SiteGate B) (W : Gate B)
    (a b : Qubit) (k : Bus B) (p : Path) (t : Bus B) :
    (localLiftA g * W) ((a, b), k) (p, t) =
      ∑ x : Qubit, ∑ m : Bus B, g (a, k) (x, m) * W ((x, b), m) (p, t) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single b]
  · simp [localLiftA, agLayout]
  · intro b' _ hb'; simp [localLiftA, agLayout, hb'.symm]
  · simp

private lemma mem_G_swap_word [Nonempty B] (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G) :
    ∀ l ∈ w.map LocalLetter.swap, l.toMatrix ∈ ctx.swap.G := by
  intro l hl
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
  change swapWholeMatrix l₀.swap.toMatrix ∈ ctx.G
  cases l₀ with
  | siteA g₀ => simpa [LocalLetter.swap, LocalLetter.toMatrix, localLiftB_swap] using hMem _ hl₀
  | siteB g₀ => simpa [LocalLetter.swap, LocalLetter.toMatrix, localLiftA_swap] using hMem _ hl₀

/-- **First Mixed Split Append Obstruction 1 (Size-3 Asymmetric Split on `PairFixedB` + `splitA`):**
Given ANY `PairFixedB` column `u` (`m₀ ≠ m₁`, partner `v ≠ u`) and ANY unitary site-A split
`g` (`IsR3SplitOrLocal g S`) with `m₀ ∉ S` (local block `D` to `n_loc`) and `m₁ ∈ S` (split with
color `c` to `n₀ ≠ n₁`), let `V := localLiftA g * localCircuit w`. Then:
1. For EVERY `t ∉ {u, v}`, the entire Alice `(1 - c)` row of `fullMatterBlock ctx.ω.matrix V u t`
   vanishes identically!
2. For `t = v`, `fullMatterBlock ctx.ω.matrix V u v` has a NONZERO entry in its Alice `(1 - c)`
   row (certified universally even on singular rank-3 `ω` via `r3_3B3_pairFixed_leg_density_isUnit`)! -/
theorem r3_3B3_pairFixedB_asymmetric_splitA_row_separation [Nonempty B] (ctx : QuantumContext B)
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a, 0) (a', 0) = ctx.ω.matrix (a, 1) (a', 1))
    (hSliceA : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (hE01B : Matrix.single (0 : Qubit) 1 (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (u m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ)
    (hm : m₀ ≠ m₁) (hvu : v ≠ u) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hEq : L₀ * ctx.swap.ω.matrix * L₀ᴴ = L₁ * ctx.swap.ω.matrix * L₁ᴴ)
    (hu : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, u) =
      if k = m₀ then U b 0 * L₀ a p else if k = m₁ then U b 0 * L₁ a p else 0)
    (hv : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, v) =
      if k = m₀ then U b 1 * (J * L₀) a p else if k = m₁ then -(U b 1 * (J * L₁) a p) else 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hSplit : IsR3SplitOrLocal g S)
    (hm0NotS : m₀ ∉ S) (hm1InS : m₁ ∈ S) :
    ∃ c : Qubit,
      (∀ t : Bus B, t ≠ u → t ≠ v → ∀ b₁ a₂ b₂ : Qubit,
        fullMatterBlock ctx.ω.matrix (localLiftA g * localCircuit w) u t (1 - c, b₁) (a₂, b₂) = 0) ∧
      (∃ b₁ a₂ b₂ : Qubit,
        fullMatterBlock ctx.ω.matrix (localLiftA g * localCircuit w) u v (1 - c, b₁) (a₂, b₂) ≠ 0) := by
  have hgr : g * gᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  obtain ⟨n_loc, D, hDl, hDr, hDcol⟩ := hSplit.1 m₀ hm0NotS
  obtain ⟨j₁, c, n₀, n₁, φ₀, φ₁, ψ₀, ψ₁, _, _, _, hφ₀, hφ₁, _, _, _,
    hGm1_0, hGm1_1, _, _⟩ := hSplit.2 m₁ hm1InS
  -- Translate `hu` and `hv` from `w.map LocalLetter.swap` back to `localCircuit w`:
  have hW_u : ∀ a b k p, localCircuit w ((a, b), k) (p, u) =
      if k = m₀ then U b 0 * L₀ a (p.2, p.1) else if k = m₁ then U b 0 * L₁ a (p.2, p.1) else 0 := by
    intro a b k ⟨p1, p2⟩
    have h := hu b a k (p2, p1)
    rwa [← localCircuit_swap] at h
  have hW_v : ∀ a b k p, localCircuit w ((a, b), k) (p, v) =
      if k = m₀ then U b 1 * (J * L₀) a (p.2, p.1)
      else if k = m₁ then -(U b 1 * (J * L₁) a (p.2, p.1)) else 0 := by
    intro a b k ⟨p1, p2⟩
    have h := hv b a k (p2, p1)
    rwa [← localCircuit_swap] at h
  -- For `t ∉ {u, v}`, `localCircuit w ((a, b), m₀) (p, t) = 0`!
  have hW_ext : ∀ t : Bus B, t ≠ u → t ≠ v → ∀ a b p,
      localCircuit w ((a, b), m₀) (p, t) = 0 := by
    intro t htu htv a b ⟨p1, p2⟩
    have h0 := pairFixedA_row_vanish_exterior ctx.swap (w.map LocalLetter.swap)
      (mem_G_swap_word ctx w hMem) u m₀ m₁ v U J L₀ L₁ hm hvu hU hJ hComp hu hv
      t htu htv m₀ (Or.inl rfl) b a (p2, p1)
    rwa [← localCircuit_swap] at h0
  let V : Gate B := localLiftA g * localCircuit w
  -- Compute `V ((1 - c, b), k) (p, u)`: vanishes identically for ALL `k ≠ n_loc`!
  have hV_u_1mc : ∀ b k p,
      V ((1 - c, b), k) (p, u) = if k = n_loc then U b 0 * (D * L₀) (1 - c) (p.2, p.1) else 0 := by
    intro b k p
    rw [show V = localLiftA g * localCircuit w from rfl, localLiftA_mul_entry]
    have hInner (x : Qubit) :
        (∑ m : Bus B, g (1 - c, k) (x, m) * localCircuit w ((x, b), m) (p, u)) =
          g (1 - c, k) (x, m₀) * (U b 0 * L₀ x (p.2, p.1)) +
          g (1 - c, k) (x, m₁) * (U b 0 * L₁ x (p.2, p.1)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
      have hm1Mem : m₁ ∈ Finset.univ.erase m₀ := Finset.mem_erase.mpr ⟨hm.symm, Finset.mem_univ m₁⟩
      rw [← Finset.add_sum_erase _ _ hm1Mem]
      have hRest : ∑ m ∈ (Finset.univ.erase m₀).erase m₁,
          g (1 - c, k) (x, m) * localCircuit w ((x, b), m) (p, u) = 0 := by
        refine Finset.sum_eq_zero fun m hm' => ?_
        have hne1 : m ≠ m₁ := (Finset.mem_erase.mp hm').1
        have hne0 : m ≠ m₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm').2).1
        simp [hW_u, hne0, hne1]
      rw [hRest, add_zero, hW_u, hW_u]
      simp [hm.symm]
    have hGm1_zero (x : Qubit) : g (1 - c, k) (x, m₁) = 0 := by
      have hcNe : 1 - c ≠ c := by fin_cases c <;> decide
      fin_cases x <;> dsimp
      · rw [hGm1_0]; simp [hcNe]
      · rw [hGm1_1]; simp [hcNe]
    simp_rw [hInner, hGm1_zero, zero_mul, add_zero, hDcol]
    by_cases hk : k = n_loc
    · subst hk
      simp only [↓reduceIte, Matrix.mul_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    · simp [hk]
  -- At `k = n_loc`, row `(a, n_loc)` of `g` is saturated by `m₀`, so `V ((a, b), n_loc) (p, t)`
  -- depends ONLY on `localCircuit w ((x, b), m₀) (p, t)`!
  have hV_nloc : ∀ a b p t,
      V ((a, b), n_loc) (p, t) =
        ∑ x : Qubit, D a x * localCircuit w ((x, b), m₀) (p, t) := by
    intro a b p t
    rw [show V = localLiftA g * localCircuit w from rfl, localLiftA_mul_entry]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single m₀]
    · simp [hDcol]
    · intro m _ hm0
      rw [unitary_block_row_vanish g hgr m₀ n_loc D hDr hDcol a x m hm0, zero_mul]
    · simp
  refine ⟨c, ?_, ?_⟩
  · -- Part 1: zero Alice `(1 - c)` row for every `t ∉ {u, v}`!
    intro t htu htv b₁ a₂ b₂
    change fullMatterBlock ctx.ω.matrix V u t (1 - c, b₁) (a₂, b₂) = 0
    simp only [fullMatterBlock, HeadlineShadowGQuantumB2R3PrefixSplit3B3.matterBlock,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, columnBlock, Matrix.of_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = n_loc
    · rw [hk]
      refine Finset.sum_eq_zero fun q _ => ?_
      have hZero2 : V ((a₂, b₂), n_loc) (q, t) = 0 := by
        rw [hV_nloc]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hW_ext t htu htv x b₂ q, mul_zero]
      simp [hZero2]
    · refine Finset.sum_eq_zero fun q _ => ?_
      have hZero1 : ∀ p : Path, V ((1 - c, b₁), k) (p, u) = 0 := fun p => by
        rw [hV_u_1mc, if_neg hk]
      simp [hZero1]
  · -- Part 2: nonzero Alice `(1 - c)` row on `(u, v)` via `r3_3B3_pairFixed_leg_density_isUnit`!
    have hEqSwap : ∀ a a' : Qubit,
        ctx.swap.ω.matrix (0, a) (0, a') = ctx.swap.ω.matrix (1, a) (1, a') := hEqB
    have hSliceSwap : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.swap.ω.matrix := hSliceA
    have hLegUnit : IsUnit (L₀ * ctx.swap.ω.matrix * L₀ᴴ).det :=
      r3_3B3_pairFixed_leg_density_isUnit ctx.swap hEqSwap hSliceSwap hE01B L₀ L₁ hComp hEq
    let M : CMatrix Qubit Qubit := D * (L₀ * ctx.swap.ω.matrix * L₀ᴴ) * Jᴴ * Dᴴ
    have hMUnit : IsUnit M.det := by
      have hDdet : IsUnit D.det :=
        IsUnit.of_mul_eq_one Dᴴ.det (by rw [← Matrix.det_mul, hDr, Matrix.det_one])
      have hJdet : IsUnit Jᴴ.det :=
        IsUnit.of_mul_eq_one J.det (by rw [← Matrix.det_mul, hJ, Matrix.det_one])
      have hDHdet : IsUnit Dᴴ.det :=
        IsUnit.of_mul_eq_one D.det (by rw [← Matrix.det_mul, hDl, Matrix.det_one])
      simp only [M, Matrix.det_mul]
      exact ((hDdet.mul hLegUnit).mul hJdet).mul hDHdet
    -- Since `M` is invertible, its `(1 - c)` row is nonzero!
    obtain ⟨a₂, hMa₂⟩ : ∃ a₂ : Qubit, M (1 - c) a₂ ≠ 0 := by
      by_contra! hAll0
      have hDet0 : M.det = 0 := by
        rw [Matrix.det_fin_two]
        fin_cases c
        · have h0 : M 1 0 = 0 := hAll0 0
          have h1 : M 1 1 = 0 := hAll0 1
          rw [h0, h1]; ring
        · have h0 : M 0 0 = 0 := hAll0 0
          have h1 : M 0 1 = 0 := hAll0 1
          rw [h0, h1]; ring
      exact hMUnit.ne_zero hDet0
    -- Unitary `U` has nonzero columns `0` and `1`!
    obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Qubit, U b₁ 0 ≠ 0 := by
      by_contra! hZ
      have h := congrFun (congrFun hU 0) 0
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hZ] at h
    obtain ⟨b₂, hb₂⟩ : ∃ b₂ : Qubit, U b₂ 1 ≠ 0 := by
      by_contra! hZ
      have h := congrFun (congrFun hU 1) 1
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hZ] at h
    refine ⟨b₁, a₂, b₂, ?_⟩
    -- Compute the exact value of `fullMatterBlock ctx.ω.matrix V u v (1 - c, b₁) (a₂, b₂)`:
    have hVal : fullMatterBlock ctx.ω.matrix V u v (1 - c, b₁) (a₂, b₂) =
        (U b₁ 0 * star (U b₂ 1)) * M (1 - c) a₂ := by
      simp only [fullMatterBlock, HeadlineShadowGQuantumB2R3PrefixSplit3B3.matterBlock,
        Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, columnBlock, Matrix.of_apply]
      rw [Finset.sum_eq_single n_loc]
      · have hVv : ∀ q : Path,
            V ((a₂, b₂), n_loc) (q, v) = U b₂ 1 * (D * (J * L₀)) a₂ (q.2, q.1) := fun q => by
          rw [hV_nloc]
          simp only [hW_v, ↓reduceIte, Matrix.mul_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        have hVu : ∀ p : Path,
            V ((1 - c, b₁), n_loc) (p, u) = U b₁ 0 * (D * L₀) (1 - c) (p.2, p.1) := fun p => by
          rw [hV_u_1mc, if_pos rfl]
        simp_rw [hVu, hVv]
        have hMexp : M (1 - c) a₂ =
            ∑ q : Path, (∑ p : Path, (D * L₀) (1 - c) (p.2, p.1) * ctx.ω.matrix p q) *
              star ((D * (J * L₀)) a₂ (q.2, q.1)) := by
          have hMform : M = (D * L₀) * ctx.swap.ω.matrix * (D * (J * L₀))ᴴ := by
            simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [hMform]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          have hSwapSum : ∀ f : Path → ℂ, (∑ p : Path, f p) = ∑ p : Path, f (p.2, p.1) := fun f => by
            refine Fintype.sum_equiv (Equiv.prodComm Qubit Qubit) _ _ (fun ⟨_, _⟩ => rfl)
          rw [hSwapSum]
          refine Finset.sum_congr rfl fun q _ => ?_
          congr 1
          rw [hSwapSum]
          refine Finset.sum_congr rfl fun p _ => rfl
        rw [hMexp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [star_mul', Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      · intro k _ hk
        refine Finset.sum_eq_zero fun q _ => ?_
        have hZero1 : ∀ p : Path, V ((1 - c, b₁), k) (p, u) = 0 := fun p => by
          rw [hV_u_1mc, if_neg hk]
        simp [hZero1]
      · simp
    rw [hVal]
    exact mul_ne_zero (mul_ne_zero hb₁ (star_ne_zero.mpr hb₂)) hMa₂

/-- **Corollary 1A (`PairFixedB` + Asymmetric `splitA` Impossible Whenever `u` Has an Exterior `H`-Neighbor):**
If `∃ t ∉ {u, v}, H t u ≠ 0` (in particular, whenever `u` has `H`-degree `≥ 2`!), then
an asymmetric site-A split (`m₀ ∉ S, m₁ ∈ S`) on a `PairFixedB` column yields `False` immediately! -/
theorem r3_3B3_pairFixedB_asymmetric_splitA_impossible_of_ext_edge [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a, 0) (a', 0) = ctx.ω.matrix (a, 1) (a', 1))
    (hSliceA : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (hE01B : Matrix.single (0 : Qubit) 1 (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (u m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ)
    (hm : m₀ ≠ m₁) (hvu : v ≠ u) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hEq : L₀ * ctx.swap.ω.matrix * L₀ᴴ = L₁ * ctx.swap.ω.matrix * L₁ᴴ)
    (hu : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, u) =
      if k = m₀ then U b 0 * L₀ a p else if k = m₁ then U b 0 * L₁ a p else 0)
    (hv : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, v) =
      if k = m₀ then U b 1 * (J * L₀) a p else if k = m₁ then -(U b 1 * (J * L₁) a p) else 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hSplit : IsR3SplitOrLocal g S)
    (hm0NotS : m₀ ∉ S) (hm1InS : m₁ ∈ S)
    (t : Bus B) (htv : t ≠ v) (hEdge : H t u ≠ 0) :
    False := by
  have htu : t ≠ u := fun h => hEdge (h ▸ hDiag u)
  obtain ⟨c, hZeroExt, ⟨b₁, a₂, b₂, hNZ⟩⟩ :=
    r3_3B3_pairFixedB_asymmetric_splitA_row_separation ctx hEqB hSliceA hE01B
      w hMem u m₀ m₁ v U J L₀ L₁ hm hvu hU hJ hComp hEq hu hv g hg S hSplit hm0NotS hm1InS
  have hVG : localLiftA g * localCircuit w ∈ ctx.G :=
    ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)
  have hProp := fullMatterBlock_eq_phase_smul ctx H hDiag hKern (localLiftA g * localCircuit w) hVG
    t u hEdge u v hvu.symm
  have hEntry := congrFun (congrFun hProp (1 - c, b₁)) (a₂, b₂)
  simp only [Matrix.smul_apply, smul_eq_mul, hZeroExt t htu htv b₁ a₂ b₂, mul_zero] at hEntry
  exact hNZ hEntry

/-- **Corollary 1B (`PairFixedB` + Asymmetric `splitA` Impossible Whenever `u` Has `H`-Degree `≥ 2`):** -/
theorem r3_3B3_pairFixedB_asymmetric_splitA_impossible_of_deg_ge2 [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a, 0) (a', 0) = ctx.ω.matrix (a, 1) (a', 1))
    (hSliceA : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (hE01B : Matrix.single (0 : Qubit) 1 (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (u m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ)
    (hm : m₀ ≠ m₁) (hvu : v ≠ u) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hEq : L₀ * ctx.swap.ω.matrix * L₀ᴴ = L₁ * ctx.swap.ω.matrix * L₁ᴴ)
    (hu : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, u) =
      if k = m₀ then U b 0 * L₀ a p else if k = m₁ then U b 0 * L₁ a p else 0)
    (hv : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, v) =
      if k = m₀ then U b 1 * (J * L₀) a p else if k = m₁ then -(U b 1 * (J * L₁) a p) else 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hSplit : IsR3SplitOrLocal g S)
    (hm0NotS : m₀ ∉ S) (hm1InS : m₁ ∈ S)
    (t₁ t₂ : Bus B) (htNe : t₁ ≠ t₂) (hE1 : H t₁ u ≠ 0) (hE2 : H t₂ u ≠ 0) :
    False := by
  by_cases h1 : t₁ = v
  · have h2 : t₂ ≠ v := fun h => htNe (h1.trans h.symm)
    exact r3_3B3_pairFixedB_asymmetric_splitA_impossible_of_ext_edge ctx H hDiag hKern
      hEqB hSliceA hE01B w hMem u m₀ m₁ v U J L₀ L₁ hm hvu hU hJ hComp hEq hu hv
      g hg S hSplit hm0NotS hm1InS t₂ h2 hE2
  · exact r3_3B3_pairFixedB_asymmetric_splitA_impossible_of_ext_edge ctx H hDiag hKern
      hEqB hSliceA hE01B w hMem u m₀ m₁ v U J L₀ L₁ hm hvu hU hJ hComp hEq hu hv
      g hg S hSplit hm0NotS hm1InS t₁ h1 hE1

/-- **Corollary 1C (`PairFixedB` + Asymmetric `splitA` Impossible Whenever `A_V = 0` on Any `H`-Edge):** -/
theorem r3_3B3_pairFixedB_asymmetric_splitA_impossible_of_A_zero [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a, 0) (a', 0) = ctx.ω.matrix (a, 1) (a', 1))
    (hSliceA : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.ω.matrix)
    (hE01B : Matrix.single (0 : Qubit) 1 (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (u m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ)
    (hm : m₀ ≠ m₁) (hvu : v ≠ u) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hEq : L₀ * ctx.swap.ω.matrix * L₀ᴴ = L₁ * ctx.swap.ω.matrix * L₁ᴴ)
    (hu : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, u) =
      if k = m₀ then U b 0 * L₀ a p else if k = m₁ then U b 0 * L₁ a p else 0)
    (hv : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, v) =
      if k = m₀ then U b 1 * (J * L₀) a p else if k = m₁ then -(U b 1 * (J * L₁) a p) else 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hSplit : IsR3SplitOrLocal g S)
    (hm0NotS : m₀ ∉ S) (hm1InS : m₁ ∈ S)
    (r₀ s₀ : Bus B) (hPivot : H r₀ s₀ ≠ 0)
    (hA0 : fullMatterBlock ctx.ω.matrix (localLiftA g * localCircuit w) s₀ r₀ = 0) :
    False := by
  obtain ⟨c, _, ⟨b₁, a₂, b₂, hNZ⟩⟩ :=
    r3_3B3_pairFixedB_asymmetric_splitA_row_separation ctx hEqB hSliceA hE01B
      w hMem u m₀ m₁ v U J L₀ L₁ hm hvu hU hJ hComp hEq hu hv g hg S hSplit hm0NotS hm1InS
  have hVG : localLiftA g * localCircuit w ∈ ctx.G :=
    ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)
  have hProp := fullMatterBlock_eq_phase_smul ctx H hDiag hKern (localLiftA g * localCircuit w) hVG
    r₀ s₀ hPivot u v hvu.symm
  simp only [hA0, smul_zero] at hProp
  exact hNZ (congrFun (congrFun hProp (1 - c, b₁)) (a₂, b₂))

/-- **First Mixed Split Append Obstruction 2 (Non-Computational `PairFixedA` + Internal `splitA`):**
Given ANY `PairFixedA` column `u` (`m₀ ≠ m₁`, partner `v ≠ u`, non-computational `U 0 0 ≠ 0 ∧ U 1 0 ≠ 0`,
`L₀ * ω * L₁ᴴ ≠ 0`) and ANY unitary internal site-A split `g` pairing `(m₀, m₁)` with opposite phase
products `star ψ₁ * φ₁ = -(star ψ₀ * φ₀)`, let `V := localLiftA g * localCircuit w`. Then:
1. For EVERY `t ∉ {u, v}`, `fullMatterBlock ctx.ω.matrix V u t = 0` identically!
2. For `t = v`, the Alice `(c, 1 - c)` block of `fullMatterBlock ctx.ω.matrix V u v` equals
   `-2 * (φ₀ * star ψ₀) * U 0 0 * star (U 0 1) • (L₀ * ω * L₁ᴴ * Jᴴ) ≠ 0`! -/
theorem r3_3B3_pairFixedA_noncomp_internal_splitA_separation [Nonempty B] (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (u m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ)
    (hm : m₀ ≠ m₁) (hvu : v ≠ u) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hU00 : U 0 0 ≠ 0) (hU10 : U 1 0 ≠ 0)
    (hCross : L₀ * ctx.ω.matrix * L₁ᴴ ≠ 0)
    (hu : ∀ a b k p, localCircuit w ((a, b), k) (p, u) =
      if k = m₀ then U a 0 * L₀ b p else if k = m₁ then U a 0 * L₁ b p else 0)
    (hv : ∀ a b k p, localCircuit w ((a, b), k) (p, v) =
      if k = m₀ then U a 1 * (J * L₀) b p else if k = m₁ then -(U a 1 * (J * L₁) b p) else 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (c : Qubit) (n₀ n₁ : Bus B) (hn : n₀ ≠ n₁) (φ₀ φ₁ ψ₀ ψ₁ : ℂ)
    (hφ₀ : φ₀ * star φ₀ = 1) (hφ₁ : φ₁ * star φ₁ = 1)
    (hψ₀ : ψ₀ * star ψ₀ = 1) (hψ₁ : ψ₁ * star ψ₁ = 1)
    (hSign : star ψ₁ * φ₁ = -(star ψ₀ * φ₀))
    (hGm0_0 : ∀ a k, g (a, k) (0, m₀) = if a = c ∧ k = n₀ then φ₀ else 0)
    (hGm0_1 : ∀ a k, g (a, k) (1, m₀) = if a = c ∧ k = n₁ then φ₁ else 0)
    (hGm1_0 : ∀ a k, g (a, k) (0, m₁) = if a = 1 - c ∧ k = n₀ then ψ₀ else 0)
    (hGm1_1 : ∀ a k, g (a, k) (1, m₁) = if a = 1 - c ∧ k = n₁ then ψ₁ else 0) :
    (∀ t : Bus B, t ≠ u → t ≠ v →
      fullMatterBlock ctx.ω.matrix (localLiftA g * localCircuit w) u t = 0) ∧
    (∃ b₁ b₂ : Qubit,
      fullMatterBlock ctx.ω.matrix (localLiftA g * localCircuit w) u v (c, b₁) (1 - c, b₂) ≠ 0) := by
  have hgr : g * gᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hRow_c0 : ∀ x, g (c, n₀) x = if x = (0, m₀) then φ₀ else 0 := fun x => by
    by_cases hx : x = (0, m₀)
    · subst hx; simp [hGm0_0]
    · rw [if_neg hx]
      exact unitary_row_unique_pair g hgr (c, n₀) (0, m₀) (by simpa [hGm0_0] using hφ₀) x hx
  have hRow_c1 : ∀ x, g (c, n₁) x = if x = (1, m₀) then φ₁ else 0 := fun x => by
    by_cases hx : x = (1, m₀)
    · subst hx; simp [hGm0_1]
    · rw [if_neg hx]
      exact unitary_row_unique_pair g hgr (c, n₁) (1, m₀) (by simpa [hGm0_1] using hφ₁) x hx
  have hRow_d0 : ∀ x, g (1 - c, n₀) x = if x = (0, m₁) then ψ₀ else 0 := fun x => by
    by_cases hx : x = (0, m₁)
    · subst hx; simp [hGm1_0]
    · rw [if_neg hx]
      exact unitary_row_unique_pair g hgr (1 - c, n₀) (0, m₁) (by simpa [hGm1_0] using hψ₀) x hx
  have hRow_d1 : ∀ x, g (1 - c, n₁) x = if x = (1, m₁) then ψ₁ else 0 := fun x => by
    by_cases hx : x = (1, m₁)
    · subst hx; simp [hGm1_1]
    · rw [if_neg hx]
      exact unitary_row_unique_pair g hgr (1 - c, n₁) (1, m₁) (by simpa [hGm1_1] using hψ₁) x hx
  let V : Gate B := localLiftA g * localCircuit w
  have hV_expand (a b : Qubit) (k : Bus B) (p : Path) (t : Bus B) :
      V ((a, b), k) (p, t) =
        ∑ x : Qubit, ∑ m : Bus B, g (a, k) (x, m) * localCircuit w ((x, b), m) (p, t) :=
    localLiftA_mul_entry g (localCircuit w) a b k p t
  -- For `k ∉ {n₀, n₁}`, `V ((a, b), k) (p, u) = 0`!
  have hV_u_out (a b : Qubit) (k : Bus B) (hk0 : k ≠ n₀) (hk1 : k ≠ n₁) (p : Path) :
      V ((a, b), k) (p, u) = 0 := by
    rw [hV_expand]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases hm0 : m = m₀
    · subst hm0; fin_cases x <;> dsimp <;> simp [hGm0_0, hGm0_1, hk0, hk1]
    · by_cases hm1 : m = m₁
      · subst hm1; fin_cases x <;> dsimp <;> simp [hGm1_0, hGm1_1, hk0, hk1]
      · simp [hu, hm0, hm1]
  -- For `t ∉ {u, v}` and `k ∈ {n₀, n₁}`, `V ((a, b), k) (p, t) = 0`!
  have hV_ext_in (t : Bus B) (htu : t ≠ u) (htv : t ≠ v) (a b : Qubit)
      (k : Bus B) (hk : k = n₀ ∨ k = n₁) (p : Path) :
      V ((a, b), k) (p, t) = 0 := by
    rw [hV_expand]
    have hPair0 (x : Qubit) (m : Bus B) (hm' : m = m₀ ∨ m = m₁) :
        localCircuit w ((x, b), m) (p, t) = 0 :=
      pairFixedA_row_vanish_exterior ctx w hMem u m₀ m₁ v U J L₀ L₁ hm hvu hU hJ hComp hu hv
        t htu htv m hm' x b p
    have haCase : a = c ∨ a = 1 - c := by fin_cases c <;> fin_cases a <;> simp
    rcases hk with rfl | rfl <;> rcases haCase with rfl | rfl
    · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
      rw [hRow_c0 (x, m)]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [hPair0 0 m (Or.inl rfl), mul_zero]
      · simp
    · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
      rw [hRow_d0 (x, m)]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [hPair0 0 m (Or.inr rfl), mul_zero]
      · simp
    · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
      rw [hRow_c1 (x, m)]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [hPair0 1 m (Or.inl rfl), mul_zero]
      · simp
    · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
      rw [hRow_d1 (x, m)]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [hPair0 1 m (Or.inr rfl), mul_zero]
      · simp
  constructor
  · -- Part 1: `fullMatterBlock ω V u t = 0` for all `t ∉ {u, v}`!
    intro t htu htv
    change fullMatterBlock ctx.ω.matrix V u t = 0
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [fullMatterBlock, HeadlineShadowGQuantumB2R3PrefixSplit3B3.matterBlock,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      columnBlock, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk0 : k = n₀
    · refine Finset.sum_eq_zero fun q _ => ?_
      simp [hV_ext_in t htu htv a₂ b₂ k (Or.inl hk0) q]
    · by_cases hk1 : k = n₁
      · refine Finset.sum_eq_zero fun q _ => ?_
        simp [hV_ext_in t htu htv a₂ b₂ k (Or.inr hk1) q]
      · refine Finset.sum_eq_zero fun q _ => ?_
        simp [hV_u_out a₁ b₁ k hk0 hk1]
  · -- Part 2: nonzero `(c, 1 - c)` block on `(u, v)`!
    have hU01 : U 0 1 ≠ 0 := by
      intro h0
      have hCol1 := congrFun (congrFun hU 1) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h0, star_zero,
        zero_mul, zero_add, Matrix.one_apply_eq] at hCol1
      have hU11 : U 1 1 ≠ 0 := fun h1 => by simp [h1] at hCol1
      have hOrth := congrFun (congrFun hU 0) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h0, mul_zero,
        zero_add, Matrix.one_apply_ne (by decide : (0 : Qubit) ≠ 1)] at hOrth
      exact (mul_ne_zero (star_ne_zero.mpr hU10) hU11) hOrth
    have hUOrth : U 1 0 * star (U 1 1) = -(U 0 0 * star (U 0 1)) := by
      have h := congrArg star (congrFun (congrFun hU 0) 1)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply_ne (by decide : (0 : Qubit) ≠ 1), star_add, star_mul', star_star,
        star_zero] at h
      linear_combination h
    have hMatNZ : L₀ * ctx.ω.matrix * L₁ᴴ * Jᴴ ≠ 0 := by
      intro hZ
      have hZ' : (L₀ * ctx.ω.matrix * L₁ᴴ * Jᴴ) * J = 0 * J := congrArg (fun M => M * J) hZ
      rw [Matrix.mul_assoc (L₀ * ctx.ω.matrix * L₁ᴴ), hJ, Matrix.mul_one, Matrix.zero_mul] at hZ'
      exact hCross hZ'
    obtain ⟨b₁, b₂, hEntryNZ⟩ : ∃ b₁ b₂ : Qubit, (L₀ * ctx.ω.matrix * L₁ᴴ * Jᴴ) b₁ b₂ ≠ 0 := by
      by_contra! hAll0; exact hMatNZ (Matrix.ext hAll0)
    have hφ₀NZ : φ₀ ≠ 0 := fun h => by simp [h] at hφ₀
    have hψ₀NZ : ψ₀ ≠ 0 := fun h => by simp [h] at hψ₀
    refine ⟨b₁, b₂, ?_⟩
    have hVu0 (p : Path) : V ((c, b₁), n₀) (p, u) = φ₀ * U 0 0 * L₀ b₁ p := by
      rw [hV_expand, Finset.sum_eq_single (0 : Qubit)]
      · rw [Finset.sum_eq_single m₀]
        · simp [hRow_c0, hu]; ring
        · intro m _ hm0; simp [hRow_c0, hm0]
        · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun m _ => ?_; simp [hRow_c0, hx]
      · simp
    have hVu1 (p : Path) : V ((c, b₁), n₁) (p, u) = φ₁ * U 1 0 * L₀ b₁ p := by
      rw [hV_expand, Finset.sum_eq_single (1 : Qubit)]
      · rw [Finset.sum_eq_single m₀]
        · simp [hRow_c1, hu]; ring
        · intro m _ hm0; simp [hRow_c1, hm0]
        · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun m _ => ?_; simp [hRow_c1, hx]
      · simp
    have hVv0 (q : Path) : V ((1 - c, b₂), n₀) (q, v) = -(ψ₀ * U 0 1 * (J * L₁) b₂ q) := by
      rw [hV_expand, Finset.sum_eq_single (0 : Qubit)]
      · rw [Finset.sum_eq_single m₁]
        · simp [hRow_d0, hv, hm.symm]; ring
        · intro m _ hm1; simp [hRow_d0, hm1]
        · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun m _ => ?_; simp [hRow_d0, hx]
      · simp
    have hVv1 (q : Path) : V ((1 - c, b₂), n₁) (q, v) = -(ψ₁ * U 1 1 * (J * L₁) b₂ q) := by
      rw [hV_expand, Finset.sum_eq_single (1 : Qubit)]
      · rw [Finset.sum_eq_single m₁]
        · simp [hRow_d1, hv, hm.symm]; ring
        · intro m _ hm1; simp [hRow_d1, hm1]
        · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun m _ => ?_; simp [hRow_d1, hx]
      · simp
    have hVal : fullMatterBlock ctx.ω.matrix V u v (c, b₁) (1 - c, b₂) =
        (-2 * (φ₀ * star ψ₀) * U 0 0 * star (U 0 1)) * (L₀ * ctx.ω.matrix * L₁ᴴ * Jᴴ) b₁ b₂ := by
      simp only [fullMatterBlock, HeadlineShadowGQuantumB2R3PrefixSplit3B3.matterBlock,
        Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, columnBlock, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n₀)]
      have hn1Mem : n₁ ∈ Finset.univ.erase n₀ := Finset.mem_erase.mpr ⟨hn.symm, Finset.mem_univ n₁⟩
      rw [← Finset.add_sum_erase _ _ hn1Mem]
      have hRest : ∑ k ∈ (Finset.univ.erase n₀).erase n₁,
          ∑ q : Path, (∑ p : Path, V ((c, b₁), k) (p, u) * ctx.ω.matrix p q) *
            star (V ((1 - c, b₂), k) (q, v)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun q _ => ?_
        have hk1 : k ≠ n₁ := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ n₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hV_u_out c b₁ k hk0 hk1]
      rw [hRest, add_zero]
      simp_rw [hVu0, hVu1, hVv0, hVv1]
      have hEntry : (L₀ * ctx.ω.matrix * L₁ᴴ * Jᴴ) b₁ b₂ =
          ∑ q : Path, (∑ p : Path, L₀ b₁ p * ctx.ω.matrix p q) * star ((J * L₁) b₂ q) := by
        have hEqM : L₀ * ctx.ω.matrix * L₁ᴴ * Jᴴ = L₀ * ctx.ω.matrix * (J * L₁)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hEqM]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hT0 :
          (∑ q : Path, (∑ p : Path, φ₀ * U 0 0 * L₀ b₁ p * ctx.ω.matrix p q) *
            star (-(ψ₀ * U 0 1 * (J * L₁) b₂ q))) =
          -(φ₀ * star ψ₀ * U 0 0 * star (U 0 1)) * (L₀ * ctx.ω.matrix * L₁ᴴ * Jᴴ) b₁ b₂ := by
        rw [hEntry, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [star_neg, star_mul', star_mul', Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      have hT1 :
          (∑ q : Path, (∑ p : Path, φ₁ * U 1 0 * L₀ b₁ p * ctx.ω.matrix p q) *
            star (-(ψ₁ * U 1 1 * (J * L₁) b₂ q))) =
          -(φ₁ * star ψ₁ * U 1 0 * star (U 1 1)) * (L₀ * ctx.ω.matrix * L₁ᴴ * Jᴴ) b₁ b₂ := by
        rw [hEntry, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [star_neg, star_mul', star_mul', Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hT0, hT1]
      have hCoeff :
          -(φ₀ * star ψ₀ * U 0 0 * star (U 0 1)) + -(φ₁ * star ψ₁ * U 1 0 * star (U 1 1)) =
            -2 * (φ₀ * star ψ₀) * U 0 0 * star (U 0 1) := by
        have hSign' : φ₁ * star ψ₁ = -(φ₀ * star ψ₀) := by
          linear_combination hSign
        calc
          -(φ₀ * star ψ₀ * U 0 0 * star (U 0 1)) + -(φ₁ * star ψ₁ * U 1 0 * star (U 1 1))
              = -(φ₀ * star ψ₀ * (U 0 0 * star (U 0 1))) -
                  (φ₁ * star ψ₁) * (U 1 0 * star (U 1 1)) := by ring
          _ = -(φ₀ * star ψ₀ * (U 0 0 * star (U 0 1))) -
                  (-(φ₀ * star ψ₀)) * (-(U 0 0 * star (U 0 1))) := by rw [hSign', hUOrth]
          _ = -2 * (φ₀ * star ψ₀) * U 0 0 * star (U 0 1) := by ring
      rw [← add_mul, hCoeff]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hVal]
    refine mul_ne_zero ?_ hEntryNZ
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hφ₀NZ (star_ne_zero.mpr hψ₀NZ))) hU00)
      (star_ne_zero.mpr hU01)

/-- **Corollary 2 (`PairFixedA` Non-Computational + Internal `splitA` Impossible Under Exterior `H`-Edge):** -/
theorem r3_3B3_pairFixedA_noncomp_internal_splitA_impossible_of_ext_edge [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (u m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ)
    (hm : m₀ ≠ m₁) (hvu : v ≠ u) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hU00 : U 0 0 ≠ 0) (hU10 : U 1 0 ≠ 0)
    (hCross : L₀ * ctx.ω.matrix * L₁ᴴ ≠ 0)
    (hu : ∀ a b k p, localCircuit w ((a, b), k) (p, u) =
      if k = m₀ then U a 0 * L₀ b p else if k = m₁ then U a 0 * L₁ b p else 0)
    (hv : ∀ a b k p, localCircuit w ((a, b), k) (p, v) =
      if k = m₀ then U a 1 * (J * L₀) b p else if k = m₁ then -(U a 1 * (J * L₁) b p) else 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (c : Qubit) (n₀ n₁ : Bus B) (hn : n₀ ≠ n₁) (φ₀ φ₁ ψ₀ ψ₁ : ℂ)
    (hφ₀ : φ₀ * star φ₀ = 1) (hφ₁ : φ₁ * star φ₁ = 1)
    (hψ₀ : ψ₀ * star ψ₀ = 1) (hψ₁ : ψ₁ * star ψ₁ = 1)
    (hSign : star ψ₁ * φ₁ = -(star ψ₀ * φ₀))
    (hGm0_0 : ∀ a k, g (a, k) (0, m₀) = if a = c ∧ k = n₀ then φ₀ else 0)
    (hGm0_1 : ∀ a k, g (a, k) (1, m₀) = if a = c ∧ k = n₁ then φ₁ else 0)
    (hGm1_0 : ∀ a k, g (a, k) (0, m₁) = if a = 1 - c ∧ k = n₀ then ψ₀ else 0)
    (hGm1_1 : ∀ a k, g (a, k) (1, m₁) = if a = 1 - c ∧ k = n₁ then ψ₁ else 0)
    (t : Bus B) (htv : t ≠ v) (hEdge : H t u ≠ 0) :
    False := by
  have htu : t ≠ u := fun h => hEdge (h ▸ hDiag u)
  obtain ⟨hZeroExt, ⟨b₁, b₂, hNZ⟩⟩ :=
    r3_3B3_pairFixedA_noncomp_internal_splitA_separation ctx w hMem u m₀ m₁ v U J L₀ L₁
      hm hvu hU hJ hComp hU00 hU10 hCross hu hv g hg c n₀ n₁ hn φ₀ φ₁ ψ₀ ψ₁
      hφ₀ hφ₁ hψ₀ hψ₁ hSign hGm0_0 hGm0_1 hGm1_0 hGm1_1
  have hVG : localLiftA g * localCircuit w ∈ ctx.G :=
    ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)
  have hProp := fullMatterBlock_eq_phase_smul ctx H hDiag hKern (localLiftA g * localCircuit w) hVG
    t u hEdge u v hvu.symm
  simp only [hZeroExt t htu htv, smul_zero] at hProp
  exact hNZ (congrFun (congrFun hProp (c, b₁)) (1 - c, b₂))

/-- **First Mixed Split Append Obstruction 3 (`PairFixedB` + Internal `splitA` Pairing `(m₀, m₁)`):**
Given ANY `PairFixedB` column `u` (`m₀ ≠ m₁`, partner `v ≠ u`) with `Tr(L₀ * ω_swap * L₀ᴴ * Jᴴ) ≠ 0`
and ANY unitary internal site-A split `g` pairing `(m₀, m₁)`, let `V := localLiftA g * localCircuit w`.
Then `fullMatterBlock ctx.ω.matrix V u t = 0` for EVERY `t ∉ {u, v}`, while the Alice `(c, c)` block
of `fullMatterBlock ctx.ω.matrix V u v` is nonzero (`(U b₁ 0 * star (U b₂ 1)) * Tr(L₀ ω_swap L₀ᴴ Jᴴ)`). -/
theorem r3_3B3_pairFixedB_internal_splitA_separation [Nonempty B] (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (u m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ)
    (hm : m₀ ≠ m₁) (hvu : v ≠ u) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hTr : (L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ).trace ≠ 0)
    (hu : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, u) =
      if k = m₀ then U b 0 * L₀ a p else if k = m₁ then U b 0 * L₁ a p else 0)
    (hv : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, v) =
      if k = m₀ then U b 1 * (J * L₀) a p else if k = m₁ then -(U b 1 * (J * L₁) a p) else 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (c : Qubit) (n₀ n₁ : Bus B) (hn : n₀ ≠ n₁) (φ₀ φ₁ ψ₀ ψ₁ : ℂ)
    (hφ₀ : φ₀ * star φ₀ = 1) (hφ₁ : φ₁ * star φ₁ = 1)
    (hψ₀ : ψ₀ * star ψ₀ = 1) (hψ₁ : ψ₁ * star ψ₁ = 1)
    (hGm0_0 : ∀ a k, g (a, k) (0, m₀) = if a = c ∧ k = n₀ then φ₀ else 0)
    (hGm0_1 : ∀ a k, g (a, k) (1, m₀) = if a = c ∧ k = n₁ then φ₁ else 0)
    (hGm1_0 : ∀ a k, g (a, k) (0, m₁) = if a = 1 - c ∧ k = n₀ then ψ₀ else 0)
    (hGm1_1 : ∀ a k, g (a, k) (1, m₁) = if a = 1 - c ∧ k = n₁ then ψ₁ else 0) :
    (∀ t : Bus B, t ≠ u → t ≠ v →
      fullMatterBlock ctx.ω.matrix (localLiftA g * localCircuit w) u t = 0) ∧
    (∃ b₁ b₂ : Qubit,
      fullMatterBlock ctx.ω.matrix (localLiftA g * localCircuit w) u v (c, b₁) (c, b₂) ≠ 0) := by
  have hgr : g * gᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hRow_c0 : ∀ x, g (c, n₀) x = if x = (0, m₀) then φ₀ else 0 := fun x => by
    by_cases hx : x = (0, m₀)
    · subst hx; simp [hGm0_0]
    · rw [if_neg hx]
      exact unitary_row_unique_pair g hgr (c, n₀) (0, m₀) (by simpa [hGm0_0] using hφ₀) x hx
  have hRow_c1 : ∀ x, g (c, n₁) x = if x = (1, m₀) then φ₁ else 0 := fun x => by
    by_cases hx : x = (1, m₀)
    · subst hx; simp [hGm0_1]
    · rw [if_neg hx]
      exact unitary_row_unique_pair g hgr (c, n₁) (1, m₀) (by simpa [hGm0_1] using hφ₁) x hx
  have hRow_d0 : ∀ x, g (1 - c, n₀) x = if x = (0, m₁) then ψ₀ else 0 := fun x => by
    by_cases hx : x = (0, m₁)
    · subst hx; simp [hGm1_0]
    · rw [if_neg hx]
      exact unitary_row_unique_pair g hgr (1 - c, n₀) (0, m₁) (by simpa [hGm1_0] using hψ₀) x hx
  have hRow_d1 : ∀ x, g (1 - c, n₁) x = if x = (1, m₁) then ψ₁ else 0 := fun x => by
    by_cases hx : x = (1, m₁)
    · subst hx; simp [hGm1_1]
    · rw [if_neg hx]
      exact unitary_row_unique_pair g hgr (1 - c, n₁) (1, m₁) (by simpa [hGm1_1] using hψ₁) x hx
  have hW_u : ∀ a b k p, localCircuit w ((a, b), k) (p, u) =
      if k = m₀ then U b 0 * L₀ a (p.2, p.1) else if k = m₁ then U b 0 * L₁ a (p.2, p.1) else 0 := by
    intro a b k ⟨p1, p2⟩; have h := hu b a k (p2, p1); rwa [← localCircuit_swap] at h
  have hW_v : ∀ a b k p, localCircuit w ((a, b), k) (p, v) =
      if k = m₀ then U b 1 * (J * L₀) a (p.2, p.1)
      else if k = m₁ then -(U b 1 * (J * L₁) a (p.2, p.1)) else 0 := by
    intro a b k ⟨p1, p2⟩; have h := hv b a k (p2, p1); rwa [← localCircuit_swap] at h
  let V : Gate B := localLiftA g * localCircuit w
  have hV_expand (a b : Qubit) (k : Bus B) (p : Path) (t : Bus B) :
      V ((a, b), k) (p, t) =
        ∑ x : Qubit, ∑ m : Bus B, g (a, k) (x, m) * localCircuit w ((x, b), m) (p, t) :=
    localLiftA_mul_entry g (localCircuit w) a b k p t
  have hV_u_out (a b : Qubit) (k : Bus B) (hk0 : k ≠ n₀) (hk1 : k ≠ n₁) (p : Path) :
      V ((a, b), k) (p, u) = 0 := by
    rw [hV_expand]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases hm0 : m = m₀
    · subst hm0; fin_cases x <;> dsimp <;> simp [hGm0_0, hGm0_1, hk0, hk1]
    · by_cases hm1 : m = m₁
      · subst hm1; fin_cases x <;> dsimp <;> simp [hGm1_0, hGm1_1, hk0, hk1]
      · simp [hW_u, hm0, hm1]
  have hV_ext_in (t : Bus B) (htu : t ≠ u) (htv : t ≠ v) (a b : Qubit)
      (k : Bus B) (hk : k = n₀ ∨ k = n₁) (p : Path) :
      V ((a, b), k) (p, t) = 0 := by
    rw [hV_expand]
    have hPair0 (x : Qubit) (m : Bus B) (hm' : m = m₀ ∨ m = m₁) :
        localCircuit w ((x, b), m) (p, t) = 0 := by
      rcases p with ⟨p1, p2⟩
      have h0 := pairFixedA_row_vanish_exterior ctx.swap (w.map LocalLetter.swap)
        (mem_G_swap_word ctx w hMem) u m₀ m₁ v U J L₀ L₁ hm hvu hU hJ hComp hu hv
        t htu htv m hm' b x (p2, p1)
      rwa [← localCircuit_swap] at h0
    have haCase : a = c ∨ a = 1 - c := by fin_cases c <;> fin_cases a <;> simp
    rcases hk with rfl | rfl <;> rcases haCase with rfl | rfl
    · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
      rw [hRow_c0 (x, m)]; split_ifs with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [hPair0 0 m (Or.inl rfl), mul_zero]
      · simp
    · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
      rw [hRow_d0 (x, m)]; split_ifs with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [hPair0 0 m (Or.inr rfl), mul_zero]
      · simp
    · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
      rw [hRow_c1 (x, m)]; split_ifs with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [hPair0 1 m (Or.inl rfl), mul_zero]
      · simp
    · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
      rw [hRow_d1 (x, m)]; split_ifs with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [hPair0 1 m (Or.inr rfl), mul_zero]
      · simp
  constructor
  · intro t htu htv
    change fullMatterBlock ctx.ω.matrix V u t = 0
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [fullMatterBlock, HeadlineShadowGQuantumB2R3PrefixSplit3B3.matterBlock,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      columnBlock, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk0 : k = n₀
    · refine Finset.sum_eq_zero fun q _ => ?_
      simp [hV_ext_in t htu htv a₂ b₂ k (Or.inl hk0) q]
    · by_cases hk1 : k = n₁
      · refine Finset.sum_eq_zero fun q _ => ?_
        simp [hV_ext_in t htu htv a₂ b₂ k (Or.inr hk1) q]
      · refine Finset.sum_eq_zero fun q _ => ?_
        simp [hV_u_out a₁ b₁ k hk0 hk1]
  · obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Qubit, U b₁ 0 ≠ 0 := by
      by_contra! hZ
      have h := congrFun (congrFun hU 0) 0
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hZ] at h
    obtain ⟨b₂, hb₂⟩ : ∃ b₂ : Qubit, U b₂ 1 ≠ 0 := by
      by_contra! hZ
      have h := congrFun (congrFun hU 1) 1
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hZ] at h
    refine ⟨b₁, b₂, ?_⟩
    have hVu0 (p : Path) : V ((c, b₁), n₀) (p, u) = φ₀ * U b₁ 0 * L₀ 0 (p.2, p.1) := by
      rw [hV_expand, Finset.sum_eq_single (0 : Qubit)]
      · rw [Finset.sum_eq_single m₀]
        · simp [hRow_c0, hW_u]; ring
        · intro m _ hm0; simp [hRow_c0, hm0]
        · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun m _ => ?_; simp [hRow_c0, hx]
      · simp
    have hVu1 (p : Path) : V ((c, b₁), n₁) (p, u) = φ₁ * U b₁ 0 * L₀ 1 (p.2, p.1) := by
      rw [hV_expand, Finset.sum_eq_single (1 : Qubit)]
      · rw [Finset.sum_eq_single m₀]
        · simp [hRow_c1, hW_u]; ring
        · intro m _ hm0; simp [hRow_c1, hm0]
        · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun m _ => ?_; simp [hRow_c1, hx]
      · simp
    have hVv0 (q : Path) : V ((c, b₂), n₀) (q, v) = φ₀ * U b₂ 1 * (J * L₀) 0 (q.2, q.1) := by
      rw [hV_expand, Finset.sum_eq_single (0 : Qubit)]
      · rw [Finset.sum_eq_single m₀]
        · simp [hRow_c0, hW_v]; ring
        · intro m _ hm0; simp [hRow_c0, hm0]
        · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun m _ => ?_; simp [hRow_c0, hx]
      · simp
    have hVv1 (q : Path) : V ((c, b₂), n₁) (q, v) = φ₁ * U b₂ 1 * (J * L₀) 1 (q.2, q.1) := by
      rw [hV_expand, Finset.sum_eq_single (1 : Qubit)]
      · rw [Finset.sum_eq_single m₀]
        · simp [hRow_c1, hW_v]; ring
        · intro m _ hm0; simp [hRow_c1, hm0]
        · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun m _ => ?_; simp [hRow_c1, hx]
      · simp
    have hVal : fullMatterBlock ctx.ω.matrix V u v (c, b₁) (c, b₂) =
        (U b₁ 0 * star (U b₂ 1)) * (L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ).trace := by
      simp only [fullMatterBlock, HeadlineShadowGQuantumB2R3PrefixSplit3B3.matterBlock,
        Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, columnBlock, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n₀)]
      have hn1Mem : n₁ ∈ Finset.univ.erase n₀ := Finset.mem_erase.mpr ⟨hn.symm, Finset.mem_univ n₁⟩
      rw [← Finset.add_sum_erase _ _ hn1Mem]
      have hRest : ∑ k ∈ (Finset.univ.erase n₀).erase n₁,
          ∑ q : Path, (∑ p : Path, V ((c, b₁), k) (p, u) * ctx.ω.matrix p q) *
            star (V ((c, b₂), k) (q, v)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun q _ => ?_
        have hk1 : k ≠ n₁ := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ n₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hV_u_out c b₁ k hk0 hk1]
      rw [hRest, add_zero]
      simp_rw [hVu0, hVu1, hVv0, hVv1]
      have hDiagEntry (a : Qubit) : (L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ) a a =
          ∑ q : Path, (∑ p : Path, L₀ a (p.2, p.1) * ctx.ω.matrix p q) * star ((J * L₀) a (q.2, q.1)) := by
        have hEqM : L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ = L₀ * ctx.swap.ω.matrix * (J * L₀)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hEqM]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        have hSwapSum : ∀ f : Path → ℂ, (∑ p : Path, f p) = ∑ p : Path, f (p.2, p.1) := fun f =>
          Fintype.sum_equiv (Equiv.prodComm Qubit Qubit) _ _ (fun ⟨_, _⟩ => rfl)
        rw [hSwapSum]
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1
        rw [hSwapSum]
        refine Finset.sum_congr rfl fun p _ => rfl
      have hT0 :
          (∑ q : Path, (∑ p : Path, φ₀ * U b₁ 0 * L₀ 0 (p.2, p.1) * ctx.ω.matrix p q) *
            star (φ₀ * U b₂ 1 * (J * L₀) 0 (q.2, q.1))) =
          (U b₁ 0 * star (U b₂ 1)) * (L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ) 0 0 := by
        rw [hDiagEntry 0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [star_mul', star_mul', Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        linear_combination (U b₁ 0 * star (U b₂ 1) * L₀ 0 (p.2, p.1) * ctx.ω.matrix p q *
          star ((J * L₀) 0 (q.2, q.1))) * hφ₀
      have hT1 :
          (∑ q : Path, (∑ p : Path, φ₁ * U b₁ 0 * L₀ 1 (p.2, p.1) * ctx.ω.matrix p q) *
            star (φ₁ * U b₂ 1 * (J * L₀) 1 (q.2, q.1))) =
          (U b₁ 0 * star (U b₂ 1)) * (L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ) 1 1 := by
        rw [hDiagEntry 1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [star_mul', star_mul', Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        linear_combination (U b₁ 0 * star (U b₂ 1) * L₀ 1 (p.2, p.1) * ctx.ω.matrix p q *
          star ((J * L₀) 1 (q.2, q.1))) * hφ₁
      rw [hT0, hT1, Matrix.trace_fin_two]
      ring
    rw [hVal]
    exact mul_ne_zero (mul_ne_zero hb₁ (star_ne_zero.mpr hb₂)) hTr

/-- **Corollary 3 (`PairFixedB` + Internal `splitA` Impossible Under Exterior `H`-Edge):** -/
theorem r3_3B3_pairFixedB_internal_splitA_impossible_of_ext_edge [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (u m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ)
    (hm : m₀ ≠ m₁) (hvu : v ≠ u) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hTr : (L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ).trace ≠ 0)
    (hu : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, u) =
      if k = m₀ then U b 0 * L₀ a p else if k = m₁ then U b 0 * L₁ a p else 0)
    (hv : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, v) =
      if k = m₀ then U b 1 * (J * L₀) a p else if k = m₁ then -(U b 1 * (J * L₁) a p) else 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (c : Qubit) (n₀ n₁ : Bus B) (hn : n₀ ≠ n₁) (φ₀ φ₁ ψ₀ ψ₁ : ℂ)
    (hφ₀ : φ₀ * star φ₀ = 1) (hφ₁ : φ₁ * star φ₁ = 1)
    (hψ₀ : ψ₀ * star ψ₀ = 1) (hψ₁ : ψ₁ * star ψ₁ = 1)
    (hGm0_0 : ∀ a k, g (a, k) (0, m₀) = if a = c ∧ k = n₀ then φ₀ else 0)
    (hGm0_1 : ∀ a k, g (a, k) (1, m₀) = if a = c ∧ k = n₁ then φ₁ else 0)
    (hGm1_0 : ∀ a k, g (a, k) (0, m₁) = if a = 1 - c ∧ k = n₀ then ψ₀ else 0)
    (hGm1_1 : ∀ a k, g (a, k) (1, m₁) = if a = 1 - c ∧ k = n₁ then ψ₁ else 0)
    (t : Bus B) (htv : t ≠ v) (hEdge : H t u ≠ 0) :
    False := by
  have htu : t ≠ u := fun h => hEdge (h ▸ hDiag u)
  obtain ⟨hZeroExt, ⟨b₁, b₂, hNZ⟩⟩ :=
    r3_3B3_pairFixedB_internal_splitA_separation ctx w hMem u m₀ m₁ v U J L₀ L₁
      hm hvu hU hJ hComp hTr hu hv g hg c n₀ n₁ hn φ₀ φ₁ ψ₀ ψ₁
      hφ₀ hφ₁ hψ₀ hψ₁ hGm0_0 hGm0_1 hGm1_0 hGm1_1
  have hVG : localLiftA g * localCircuit w ∈ ctx.G :=
    ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)
  have hProp := fullMatterBlock_eq_phase_smul ctx H hDiag hKern (localLiftA g * localCircuit w) hVG
    t u hEdge u v hvu.symm
  simp only [hZeroExt t htu htv, smul_zero] at hProp
  exact hNZ (congrFun (congrFun hProp (c, b₁)) (c, b₂))

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PairAppend3B3
