import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIEdgeActive
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIFinal
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IINonPrep

/-!
# Edge-Kernel Quadrature & Inverse Order-Resolved Clock Commutator Law (Strict B2 Type II)

This module establishes two unconditional, all-bus leverage layers for strict B2 Type II
quantum contexts (`V2.V.ROWS.Q.2.II`, `ROUTE-B2-R2-II-EDGE-PHASE-QUADRATURE-ORBIT`):

1. **Unconditional Edge-Kernel Quadrature Layer (Certificate 1):**
   For any strict Hermitian zero-diagonal phase `H` and any edge `(a, b)`, the anti-Hermitian
   edge probe `edgeKernelVec (H a b) a b := H a b • E_{ab} - star (H a b) • E_{ba}` lies in
   `InQuantumShadowKernel ctx.ω.matrix ctx.T`. Consequently `hAnn` forces `(H a b) • β_W` to be
   Hermitian for every `W ∈ ctx.G`, yielding column-fixing twist transport
   (`edgeCrossForm_mul_colFixing`), the C1 least real subspace `edgeQuadratureSpan`, and
   exact quadrature return lemmas wired to `ctx_r2_ii_min_edge_prefix`.

2. **Unconditional All-Bus `D * Tᴴ` Order-Resolved Cross-Operator Commutator Law (Certificate 2):**
   Following the Phase 0A K1 discovery (where narrow `{W*·D, W*·Δ_j·D}` fails on 582/587 strict
   bank instances while `D * Tᴴ` alone rejects 603/603 = 100% of the archived + bank corpus),
   splitting any `W ∈ ctx.G` readout on `X ∈ InQuantumShadowKernel` into order-0 and order-1
   half-sums `orderHalfMatter ω W c X` yields:
   - `A₀ + A₁ = 0` and `Tr(A₀) = 0` (from `ctx.hAnn W`), and
   - `Commute ((L₁)ᴴ * L₀) A₀` (from `ctx.hAnn (D * W)`).
   Combined with `ctx.hTO_not_same_ray_A` (`not_commute_relClock_sub_productRays`), this proves
   that for ANY split-ray terminal `T * (P a ⊗ 1) = (V * P a) ⊗ U a` with arbitrary `U 0 ≠ U 1`,
   arbitrary `ω`-preserving (even entangling!) unitary `V`, arbitrary output dressing `L ∈ ctx.G`,
   and ZERO `T^2` normalization assumption:
   - At every finite nonempty bus `B`, `U a * orderProj 0 * (U a)ᴴ` is orthogonal to the entire
     strict kernel; if `H` has any opposite-order edge, `False` follows unconditionally!
   - At `|B| = 2`, the opposite-order edge is automatic from `strict_b2_ii_two_bus_phase_submatching`,
     giving unconditional `False` and literal `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)`.
   - At every finite nonempty bus `B`, flat split-ray terminals with arbitrary `supp(ω)`-preserving
     unitary `V` return `terminalMatter ctx ρ = ω` (PPT), unconditionally excluding GIE.
-/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIPhaseQuad

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12ActiveClose
open HeadlineShadowGQuantumB2NativeR2IICloseAll HeadlineShadowGQuantumB2NativeR2IIFinish
open HeadlineShadowGQuantumB2NativeR2IIComplete HeadlineShadowGQuantumB2NativeR2IIFinal
open HeadlineShadowGQuantumB2NativeR2IIApplicability HeadlineShadowGQuantumB2NativeR2IINonPrep
open HeadlineShadowGQuantumB2NativeR2IISector HeadlineShadowGQuantumB2NativeR2NoCrossMonomial
open HeadlineShadowGQuantumB2NativeR2IIEdgeActive

open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private forward_population_of_split_frame from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIComplete
open private orderWeight outputOrderSign_tensor from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIApplicability

private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev Mediator (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ### Section 1: Unconditional Edge-Kernel Quadrature Layer (Certificate 1) -/

omit [Fintype B] [Nonempty B] in
/-- The edge-kernel matrix `h • E_{ab} - star h • E_{ba}` for a strict phase entry `h = H a b`. -/
def edgeKernelVec (h : ℂ) (a b : Label B) : Mediator B :=
  h • matUnit a b - star h • matUnit b a

/-- For every Hermitian zero-diagonal strict phase `H` and every pair `(a, b)`,
`edgeKernelVec (H a b) a b` lies in `InQuantumShadowKernel ctx.ω.matrix ctx.T`.
No single-edge, rank, flatness, or bus-size assumption is used. -/
theorem ctx_edge_X0_mem_kernel (ctx : QuantumContext B)
    (H : Mediator B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKernel : ∀ X : Mediator B, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a b : Label B) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (edgeKernelVec (H a b) a b) := by
  apply (hKernel _).mpr
  constructor
  · intro i
    by_cases hab : a = b
    · subst hab
      simp [edgeKernelVec, hDiag a]
    · have h1 : matUnit a b i i = 0 := by
        simp [matUnit, show ¬ (i = a ∧ i = b) from fun h => hab (h.1.symm.trans h.2)]
      have h2 : matUnit b a i i = 0 := by
        simp [matUnit, show ¬ (i = b ∧ i = a) from fun h => hab (h.2.symm.trans h.1)]
      simp [edgeKernelVec, Matrix.sub_apply, Matrix.smul_apply, h1, h2]
  · unfold edgeKernelVec
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, trace_mul_matUnit, trace_mul_matUnit]
    have hba : H b a = star (H a b) := by
      have h := congrFun (congrFun hH.eq b) a
      simpa [Matrix.conjTranspose_apply] using h.symm
    simp only [smul_eq_mul, hba, mul_comm, sub_self]

omit [Nonempty B] in
/-- The edge cross-operator bilinear form `Φ_W(Y) := ∑_k W_{ka} Y W_{kb}ᴴ`. -/
def edgeCrossForm (W : Gate B) (a b : Label B) (Y : Matter) : Matter :=
  ∑ k : Label B, matterBlock W k a * Y * (matterBlock W k b)ᴴ

omit [Nonempty B] in
/-- The context edge cross operator `β_W := Φ_W(ctx.ω.matrix)` for edge `(a, b)`. -/
def edgeCrossOp (ctx : QuantumContext B) (W : Gate B) (a b : Label B) : Matter :=
  edgeCrossForm W a b ctx.ω.matrix

omit [Nonempty B] in
/-- `partialTraceRight (W * (Y ⊗ₖ matUnit a b) * Wᴴ) = edgeCrossForm W a b Y`. -/
theorem partialTraceRight_matUnit_eq_edgeCrossForm (W : Gate B) (a b : Label B) (Y : Matter) :
    partialTraceRight (W * (Y ⊗ₖ matUnit a b) * Wᴴ) = edgeCrossForm W a b Y := by
  ext p q
  simp only [partialTraceRight, edgeCrossForm, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, matterBlock, Matrix.submatrix_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single b]
  · congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [Matrix.kroneckerMap_apply, matUnit]
    · intro y _ hy
      simp [Matrix.kroneckerMap_apply, matUnit, hy]
    · simp
  · intro y _ hy
    have hz : (∑ j : Whole (Label B),
        W (p, k) j * (Y ⊗ₖ matUnit a b) j (r, y)) = 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro z _
      simp [Matrix.kroneckerMap_apply, matUnit, hy]
    rw [hz, zero_mul]
  · simp

omit [DecidableEq B] [Nonempty B] in
/-- Adjoint symmetry of `edgeCrossForm`: `(Φ_W(Y))ᴴ = Φ_W(Yᴴ)` with `(a, b)` swapped. -/
theorem edgeCrossForm_conjTranspose (W : Gate B) (a b : Label B) (Y : Matter) :
    (edgeCrossForm W a b Y)ᴴ = edgeCrossForm W b a Yᴴ := by
  unfold edgeCrossForm
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **Unconditional Edge-Kernel Quadrature Law (`hAnn` on `X₀`):**
For every `W ∈ ctx.G` and every `(a, b)`, `(H a b) • edgeCrossOp ctx W a b` is Hermitian.
Applies to arbitrary finite nonempty `B` and arbitrary `ω` (no flatness or single-edge assumption). -/
theorem ctx_edge_quadrature_of_hAnn (ctx : QuantumContext B)
    (H : Mediator B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKernel : ∀ X : Mediator B, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a b : Label B) (W : Gate B) (hW : W ∈ ctx.G) :
    ((H a b) • edgeCrossOp ctx W a b).IsHermitian := by
  have hX0 := ctx_edge_X0_mem_kernel ctx H hH hDiag hKernel a b
  have hM := (ctx.hAnn W hW _ hX0).1
  have hLin :
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ edgeKernelVec (H a b) a b) * Wᴴ) =
        (H a b) • edgeCrossOp ctx W a b - ((H a b) • edgeCrossOp ctx W a b)ᴴ := by
    have hKron :
        ctx.ω.matrix ⊗ₖ edgeKernelVec (H a b) a b =
          (H a b) • (ctx.ω.matrix ⊗ₖ matUnit a b) -
          star (H a b) • (ctx.ω.matrix ⊗ₖ matUnit b a) := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [edgeKernelVec, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    rw [hKron, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    have hPTsub : ∀ M₁ M₂ : Gate B,
        partialTraceRight (M₁ - M₂) = partialTraceRight M₁ - partialTraceRight M₂ := by
      intro M₁ M₂; ext p q; simp [partialTraceRight, Finset.sum_sub_distrib]
    have hPTsmul : ∀ (c : ℂ) (M : Gate B),
        partialTraceRight (c • M) = c • partialTraceRight M := by
      intro c M; ext p q; simp [partialTraceRight, Finset.mul_sum]
    rw [hPTsub, hPTsmul, hPTsmul,
      partialTraceRight_matUnit_eq_edgeCrossForm, partialTraceRight_matUnit_eq_edgeCrossForm]
    unfold edgeCrossOp
    rw [Matrix.conjTranspose_smul, edgeCrossForm_conjTranspose, ctx.ω.positive.isHermitian.eq]
  rw [hLin] at hM
  rw [Matrix.IsHermitian]
  exact (sub_eq_zero.mp hM).symm

omit [DecidableEq B] [Nonempty B] in
/-- **Column-Fixing Twist Transport:**
If `g : Gate B` fixes columns `a` and `b` (i.e. `matterBlock g r a = 0` for `r ≠ a` and
`matterBlock g r b = 0` for `r ≠ b`), then `Φ_{W g}(Y) = Φ_W(g_{aa} Y g_{bb}ᴴ)`. -/
theorem edgeCrossForm_mul_colFixing (W g : Gate B) (a b : Label B) (Y : Matter)
    (hFixA : ∀ r : Label B, r ≠ a → matterBlock g r a = 0)
    (hFixB : ∀ r : Label B, r ≠ b → matterBlock g r b = 0) :
    edgeCrossForm (W * g) a b Y =
      edgeCrossForm W a b (matterBlock g a a * Y * (matterBlock g b b)ᴴ) := by
  have hBlockMul : ∀ (k c : Label B),
      (∀ r : Label B, r ≠ c → matterBlock g r c = 0) →
      matterBlock (W * g) k c = matterBlock W k c * matterBlock g c c := by
    intro k c hFix
    ext p q
    simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single c]
    · intro s _ hs
      have h0 : g (r, s) (q, c) = 0 := congrFun (congrFun (hFix s hs) r) q
      rw [h0, mul_zero]
    · simp
  unfold edgeCrossForm
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hBlockMul k a hFixA, hBlockMul k b hFixB, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Nonempty B] in
/-- The C1 least real subspace `𝔅 := span_ℝ { (H a b) • β_W | W ∈ ctx.G }` containing every
admitted scaled edge cross operator. -/
def edgeQuadratureSpan (ctx : QuantumContext B) (H : Mediator B) (a b : Label B) :
    Submodule ℝ Matter :=
  Submodule.span ℝ { M : Matter | ∃ W ∈ ctx.G, M = (H a b) • edgeCrossOp ctx W a b }

/-- Every element of `edgeQuadratureSpan ctx H a b` is Hermitian. -/
theorem edgeQuadratureSpan_le_hermitian (ctx : QuantumContext B)
    (H : Mediator B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKernel : ∀ X : Mediator B, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a b : Label B) {M : Matter} (hM : M ∈ edgeQuadratureSpan ctx H a b) :
    M.IsHermitian := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
  · rintro _ ⟨W, hW, rfl⟩
    exact ctx_edge_quadrature_of_hAnn ctx H hH hDiag hKernel a b W hW
  · exact Matrix.isHermitian_zero
  · intro x y _ _ hx hy
    exact hx.add hy
  · intro r x _ hx
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hx.eq, star_trivial]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- `Herm ∩ i • Herm = {0}` on complex matrices. -/
theorem hermitian_and_I_smul_hermitian_eq_zero (A : Matter)
    (h1 : A.IsHermitian) (h2 : (Complex.I • A).IsHermitian) : A = 0 := by
  have hEq : Complex.I • A = (-Complex.I) • A := by
    have hh := h2.eq
    rw [Matrix.conjTranspose_smul, h1.eq, Complex.star_def, Complex.conj_I] at hh
    exact hh.symm
  have h2I : ((2 : ℂ) * Complex.I) • A = 0 := by
    ext p q
    have hpq := congrFun (congrFun hEq p) q
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, neg_mul] at hpq ⊢
    linear_combination hpq
  exact (smul_eq_zero.mp h2I).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)

/-- Return from the C1 subspace `edgeQuadratureSpan`: any non-Hermitian member gives `False`. -/
theorem false_of_edgeQuadratureSpan_not_le_herm (ctx : QuantumContext B)
    (H : Mediator B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKernel : ∀ X : Mediator B, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a b : Label B) (M : Matter) (hM : M ∈ edgeQuadratureSpan ctx H a b)
    (hNotHerm : ¬ M.IsHermitian) : False :=
  hNotHerm (edgeQuadratureSpan_le_hermitian ctx H hH hDiag hKernel a b hM)

/-- Direct return from a single quadrature witness `W ∈ ctx.G`. -/
theorem false_of_edge_quadrature_witness (ctx : QuantumContext B)
    (H : Mediator B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKernel : ∀ X : Mediator B, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a b : Label B) (W : Gate B) (hW : W ∈ ctx.G)
    (hNotHerm : ¬ ((H a b) • edgeCrossOp ctx W a b).IsHermitian) : False :=
  hNotHerm (ctx_edge_quadrature_of_hAnn ctx H hH hDiag hKernel a b W hW)

/-- Return from a column-fixing quadrature pair `(g₁, g₂)` at any admitted word `W ∈ ctx.G`:
if `h • Φ_W(g₁_a ω g₁_bᴴ) ≠ 0` and `h • Φ_W(g₂_a ω g₂_bᴴ) - I • (h • Φ_W(g₁_a ω g₁_bᴴ))` is
Hermitian, then `False`. -/
theorem false_of_colFixing_quadrature_pair (ctx : QuantumContext B)
    (H : Mediator B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKernel : ∀ X : Mediator B, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a b : Label B) (W g₁ g₂ : Gate B) (hW : W ∈ ctx.G) (hg₁ : g₁ ∈ ctx.G) (hg₂ : g₂ ∈ ctx.G)
    (hFix₁A : ∀ r, r ≠ a → matterBlock g₁ r a = 0)
    (hFix₁B : ∀ r, r ≠ b → matterBlock g₁ r b = 0)
    (hFix₂A : ∀ r, r ≠ a → matterBlock g₂ r a = 0)
    (hFix₂B : ∀ r, r ≠ b → matterBlock g₂ r b = 0)
    (hNe : (H a b) • edgeCrossForm W a b (matterBlock g₁ a a * ctx.ω.matrix * (matterBlock g₁ b b)ᴴ) ≠ 0)
    (hQuad : ((H a b) • edgeCrossForm W a b (matterBlock g₂ a a * ctx.ω.matrix * (matterBlock g₂ b b)ᴴ) -
      Complex.I • ((H a b) • edgeCrossForm W a b
        (matterBlock g₁ a a * ctx.ω.matrix * (matterBlock g₁ b b)ᴴ))).IsHermitian) :
    False := by
  let A₁ := (H a b) • edgeCrossForm W a b (matterBlock g₁ a a * ctx.ω.matrix * (matterBlock g₁ b b)ᴴ)
  let A₂ := (H a b) • edgeCrossForm W a b (matterBlock g₂ a a * ctx.ω.matrix * (matterBlock g₂ b b)ᴴ)
  have hA₁ : A₁.IsHermitian := by
    have h := ctx_edge_quadrature_of_hAnn ctx H hH hDiag hKernel a b (W * g₁) (ctx.hG_mul _ hW _ hg₁)
    unfold edgeCrossOp at h
    rwa [edgeCrossForm_mul_colFixing W g₁ a b ctx.ω.matrix hFix₁A hFix₁B] at h
  have hA₂ : A₂.IsHermitian := by
    have h := ctx_edge_quadrature_of_hAnn ctx H hH hDiag hKernel a b (W * g₂) (ctx.hG_mul _ hW _ hg₂)
    unfold edgeCrossOp at h
    rwa [edgeCrossForm_mul_colFixing W g₂ a b ctx.ω.matrix hFix₂A hFix₂B] at h
  have hIA₁ : (Complex.I • A₁).IsHermitian := by
    have hSub : A₂ - (A₂ - Complex.I • A₁) = Complex.I • A₁ := by abel
    rw [← hSub]
    exact hA₂.sub hQuad
  exact hNe (hermitian_and_I_smul_hermitian_eq_zero A₁ hA₁ hIA₁)

/-- Wiring of Step 1 (`ctx_r2_ii_min_edge_prefix`) to Certificate 1: at the minimal activating
prefix `W* = P k*`, every right-twist `W* * g` (`g ∈ ctx.G`) — including `D` and every
letter-deletion conjugate `Δ_j = (P (j - 1))ᴴ * l_jᴴ * P (j - 1)` — produces a Hermitian
scaled edge cross operator. -/
theorem ctx_r2_ii_min_edge_prefix_quadrature (ctx : QuantumContext B)
    (hStrict : ¬ IsDiagonalB1 ctx)
    (H : Mediator B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKernel : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a b : Label B) (hEdge : H a b ≠ 0)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hLetters : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    let P := fun k => localCircuit (word.take k)
    ∃ k : ℕ, 0 < k ∧ k ≤ word.length ∧
      P (k - 1) ∈ ctx.G ∧ P k ∈ ctx.G ∧
      (∀ m i j, i ≠ j → compressedEffect ctx.ω.matrix (P (k - 1)) m i j = 0) ∧
      (∃ m, compressedEffect ctx.ω.matrix (P k) m a b ≠ 0) ∧
      (∀ g ∈ ctx.G, ((H a b) • edgeCrossOp ctx (P k * g) a b).IsHermitian) := by
  dsimp only
  obtain ⟨k, hPos, hLen, _, hPm1, hPk, hPrevDiag, hAct, _⟩ :=
    ctx_r2_ii_min_edge_prefix ctx hStrict H hH hDiag hKernel a b hEdge word hT hLetters
  refine ⟨k, hPos, hLen, hPm1, hPk, hPrevDiag, hAct, fun g hg => ?_⟩
  exact ctx_edge_quadrature_of_hAnn ctx H hH hDiag hKernel a b _ (ctx.hG_mul _ hPk _ hg)

/-! ### Section 2: Unconditional All-Bus `D * W` Order-Resolved Commutator Law (Certificate 2) -/

omit [Nonempty B] in
/-- The order-`c` partial trace of `W * (ω ⊗ₖ X) * Wᴴ` over the bus coordinate `b : B`. -/
def orderHalfMatter (ω : Matter) (W : Gate B) (c : Qubit) (X : Mediator B) : Matter :=
  ∑ b : B, matterBlock (W * (ω ⊗ₖ X) * Wᴴ) (c, b) (c, b)

omit [Nonempty B] in
/-- The order-`c` cross operator for a matrix unit `matUnit i j`. -/
def orderHalfCross (ω : Matter) (W : Gate B) (c : Qubit) (i j : Label B) : Matter :=
  ∑ b : B, matterBlock W (c, b) i * ω * (matterBlock W (c, b) j)ᴴ

omit [DecidableEq B] [Nonempty B] in
/-- Exact splitting `partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ) = A₀ + A₁`. -/
theorem partialTraceRight_eq_orderHalfMatter_add (ω : Matter) (W : Gate B) (X : Mediator B) :
    partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ) =
      orderHalfMatter ω W 0 X + orderHalfMatter ω W 1 X := by
  ext p q
  simp only [partialTraceRight, orderHalfMatter, Matrix.add_apply, Matrix.sum_apply, matterBlock,
    Matrix.submatrix_apply]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]

omit [Nonempty B] in
/-- Specialization of `orderHalfMatter` to a matrix unit `matUnit i j`. -/
theorem orderHalfMatter_matUnit_eq_orderHalfCross (ω : Matter) (W : Gate B) (c : Qubit)
    (i j : Label B) :
    orderHalfMatter ω W c (matUnit i j) = orderHalfCross ω W c i j := by
  ext p q
  simp only [orderHalfMatter, orderHalfCross, Matrix.sum_apply, matterBlock, Matrix.submatrix_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j]
  · congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Matrix.kroneckerMap_apply, matUnit]
    · intro y _ hy
      simp [Matrix.kroneckerMap_apply, matUnit, hy]
    · simp
  · intro y _ hy
    have hz : (∑ x : Whole (Label B),
        W (p, (c, b)) x * (ω ⊗ₖ matUnit i j) x (r, y)) = 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro z _
      simp [Matrix.kroneckerMap_apply, matUnit, hy]
    rw [hz, zero_mul]
  · simp

omit [Nonempty B] in
/-- Trace of `orderHalfMatter ω W c X` equals the order-`c` sum of compressed population traces. -/
theorem orderHalfMatter_trace_eq_sum_compressedEffect (ω : Matter) (W : Gate B) (c : Qubit)
    (X : Mediator B) :
    (orderHalfMatter ω W c X).trace =
      ∑ b : B, (compressedEffect ω W (c, b) * X).trace := by
  simp only [orderHalfMatter, Matrix.trace_sum, compressedEffect_trace_eq_diag_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Matrix.trace, Matrix.diag_apply, matterBlock]

omit [Nonempty B] in
/-- Left multiplication by the shared temporal clock `D = sharedTemporalOp LA LB` conjugates
each order-`c` half-matter operator by `LA c ⊗ₖ LB c`. -/
theorem orderHalfMatter_mul_sharedTemporalOp (LA LB : Qubit → CMatrix Qubit Qubit)
    (ω : Matter) (W : Gate B) (c : Qubit) (X : Mediator B) :
    orderHalfMatter ω (sharedTemporalOp (B := B) LA LB * W) c X =
      (LA c ⊗ₖ LB c) * orderHalfMatter ω W c X * (LA c ⊗ₖ LB c)ᴴ := by
  let D : Gate B := sharedTemporalOp (B := B) LA LB
  have hBlock : ∀ (b : B) (M : Gate B),
      matterBlock (D * M * Dᴴ) (c, b) (c, b) =
        (LA c ⊗ₖ LB c) * matterBlock M (c, b) (c, b) * (LA c ⊗ₖ LB c)ᴴ := by
    intro b M
    have hDrow : ∀ (p q : Path) (l : Label B),
        D (p, (c, b)) (q, l) = if l = (c, b) then (LA c ⊗ₖ LB c) p q else 0 := by
      intro p q l
      change (∑ a : Qubit, ((LA a ⊗ₖ LB a) ⊗ₖ orderProj (B := B) a)) (p, (c, b)) (q, l) = _
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single c]
      · by_cases hl : l = (c, b)
        · subst hl; simp
        · simp [hl, Ne.symm hl]
      · intro a _ ha
        by_cases hl : (c, b) = l
        · subst hl; simp [Ne.symm ha]
        · simp [hl]
      · simp
    ext p q
    simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (c, b)]
    · rw [hDrow q r (c, b), if_pos rfl]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (c, b)]
      · rw [hDrow p x (c, b), if_pos rfl]
      · intro y _ hy
        rw [hDrow p x y, if_neg hy, zero_mul]
      · simp
    · intro l _ hl
      rw [hDrow q r l, if_neg hl, star_zero, mul_zero]
    · simp
  unfold orderHalfMatter
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hAssoc : (D * W) * (ω ⊗ₖ X) * (D * W)ᴴ = D * (W * (ω ⊗ₖ X) * Wᴴ) * Dᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssoc]
  exact hBlock b (W * (ω ⊗ₖ X) * Wᴴ)

/-- From `ctx.hAnn W`, the order-0 and order-1 half-matter sums cancel on every kernel probe `X`. -/
theorem ctx_orderHalfMatter_add_zero (ctx : QuantumContext B)
    (W : Gate B) (hW : W ∈ ctx.G) (X : Mediator B)
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    orderHalfMatter ctx.ω.matrix W 0 X + orderHalfMatter ctx.ω.matrix W 1 X = 0 := by
  rw [← partialTraceRight_eq_orderHalfMatter_add]
  exact (ctx.hAnn W hW X hX).1

/-- From `ctx.hAnn W`, each order-`c` half-matter sum is traceless on every kernel probe `X`. -/
theorem ctx_orderHalfMatter_trace_zero (ctx : QuantumContext B)
    (W : Gate B) (hW : W ∈ ctx.G) (c : Qubit) (X : Mediator B)
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (orderHalfMatter ctx.ω.matrix W c X).trace = 0 := by
  rw [orderHalfMatter_trace_eq_sum_compressedEffect]
  exact Finset.sum_eq_zero fun b _ => (ctx.hAnn W hW X hX).2 (c, b)

/-- **Unconditional All-Bus `D * W` Clock-Commutator Law:**
For EVERY `W ∈ ctx.G` (in particular `W = ctx.Tᴴ`) and EVERY `X ∈ InQuantumShadowKernel`,
combining `ctx.hAnn W` and `ctx.hAnn (D * W)` forces:
1. `L₀ * A₀ * L₀ᴴ = L₁ * A₀ * L₁ᴴ`, and
2. `Commute (L₁ᴴ * L₀) A₀`,
where `L_c := ctx.LA c ⊗ₖ ctx.LB c` and `A₀ := orderHalfMatter ctx.ω.matrix W 0 X`. -/
theorem ctx_DW_orderHalfMatter_commute (ctx : QuantumContext B)
    (W : Gate B) (hW : W ∈ ctx.G) (X : Mediator B)
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    let L₀ : Matter := ctx.LA 0 ⊗ₖ ctx.LB 0
    let L₁ : Matter := ctx.LA 1 ⊗ₖ ctx.LB 1
    let A₀ : Matter := orderHalfMatter ctx.ω.matrix W 0 X
    L₀ * A₀ * L₀ᴴ = L₁ * A₀ * L₁ᴴ ∧ Commute (L₁ᴴ * L₀) A₀ := by
  dsimp only
  let L₀ : Matter := ctx.LA 0 ⊗ₖ ctx.LB 0
  let L₁ : Matter := ctx.LA 1 ⊗ₖ ctx.LB 1
  let A₀ : Matter := orderHalfMatter ctx.ω.matrix W 0 X
  let A₁ : Matter := orderHalfMatter ctx.ω.matrix W 1 X
  have hAdd : A₀ + A₁ = 0 := ctx_orderHalfMatter_add_zero ctx W hW X hX
  have hA₁ : A₁ = -A₀ := eq_neg_of_add_eq_zero_right hAdd
  have hDW : sharedTemporalOp (B := B) ctx.LA ctx.LB * W ∈ ctx.G :=
    ctx.hG_mul _ ctx.hD_mem _ hW
  have hDAdd := ctx_orderHalfMatter_add_zero ctx _ hDW X hX
  rw [orderHalfMatter_mul_sharedTemporalOp, orderHalfMatter_mul_sharedTemporalOp] at hDAdd
  change L₀ * A₀ * L₀ᴴ + L₁ * A₁ * L₁ᴴ = 0 at hDAdd
  rw [hA₁, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hDAdd
  refine ⟨hDAdd, ?_⟩
  have hL₀u : L₀ᴴ * L₀ = 1 ∧ L₀ * L₀ᴴ = 1 := by
    constructor
    · rw [show L₀ = _ from rfl, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        (ctx.hLA_unit 0).1, (ctx.hLB_unit 0).1, Matrix.one_kronecker_one]
    · rw [show L₀ = _ from rfl, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        (ctx.hLA_unit 0).2, (ctx.hLB_unit 0).2, Matrix.one_kronecker_one]
  have hL₁u : L₁ᴴ * L₁ = 1 ∧ L₁ * L₁ᴴ = 1 := by
    constructor
    · rw [show L₁ = _ from rfl, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        (ctx.hLA_unit 1).1, (ctx.hLB_unit 1).1, Matrix.one_kronecker_one]
    · rw [show L₁ = _ from rfl, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        (ctx.hLA_unit 1).2, (ctx.hLB_unit 1).2, Matrix.one_kronecker_one]
  show (L₁ᴴ * L₀) * A₀ = A₀ * (L₁ᴴ * L₀)
  have h := congrArg (fun M : Matter => L₁ᴴ * M * L₀) hDAdd
  dsimp only at h
  calc
    (L₁ᴴ * L₀) * A₀ = L₁ᴴ * (L₀ * A₀ * (L₀ᴴ * L₀)) := by
      rw [hL₀u.1, Matrix.mul_one, Matrix.mul_assoc]
    _ = L₁ᴴ * (L₀ * A₀ * L₀ᴴ) * L₀ := by simp only [Matrix.mul_assoc]
    _ = L₁ᴴ * (L₁ * A₀ * L₁ᴴ) * L₀ := h
    _ = (L₁ᴴ * L₁) * A₀ * (L₁ᴴ * L₀) := by simp only [Matrix.mul_assoc]
    _ = A₀ * (L₁ᴴ * L₀) := by rw [hL₁u.1, Matrix.one_mul]

/-- Specialization of `ctx_DW_orderHalfMatter_commute` to `W = ctx.Tᴴ` and any cross-sign
matrix unit `matUnit i j` (`f i ≠ f j`), directly mirroring the 603/603 Phase 0A witness. -/
theorem ctx_cross_sign_DTadj_commute (ctx : QuantumContext B)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hComparison : ∀ X : Mediator B, reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ X) * reachedOrderReflection ctx =
        ctx.ω.matrix ⊗ₖ (Matrix.diagonal f * X * Matrix.diagonal f))
    (i j : Label B) (hij : f i ≠ f j) :
    let L₀ : Matter := ctx.LA 0 ⊗ₖ ctx.LB 0
    let L₁ : Matter := ctx.LA 1 ⊗ₖ ctx.LB 1
    let S₀ : Matter := orderHalfCross ctx.ω.matrix ctx.Tᴴ 0 i j
    S₀ + orderHalfCross ctx.ω.matrix ctx.Tᴴ 1 i j = 0 ∧
      S₀.trace = 0 ∧
      Commute (L₁ᴴ * L₀) S₀ := by
  dsimp only
  have hKer := ctx_r2_ii_off_sector_kernel ctx f hf hComparison i j hij
  have hTh := ctx.hG_adj _ ctx.hT_mem
  have hAdd := ctx_orderHalfMatter_add_zero ctx ctx.Tᴴ hTh (matUnit i j) hKer
  have hTr := ctx_orderHalfMatter_trace_zero ctx ctx.Tᴴ hTh 0 (matUnit i j) hKer
  have hComm := (ctx_DW_orderHalfMatter_commute ctx ctx.Tᴴ hTh (matUnit i j) hKer).2
  rw [orderHalfMatter_matUnit_eq_orderHalfCross, orderHalfMatter_matUnit_eq_orderHalfCross] at hAdd
  rw [orderHalfMatter_matUnit_eq_orderHalfCross] at hTr hComm
  exact ⟨hAdd, hTr, hComm⟩

/-! ### Section 3: Product-Ray Clock Non-Commutation & All-Bus Split-Ray Phase Exclusion -/

/-- **Relative Clock Cannot Commute with `P 0 - P 1` for Orthogonal Product Rays:**
Direct 2-qubit consequence of `ctx.hTO_not_same_ray_A`. -/
theorem not_commute_relClock_sub_productRays (ctx : QuantumContext B)
    (u v : Qubit → Qubit → ℂ)
    (hu : ∀ a, star (u a) ⬝ᵥ u a = 1) (hv : ∀ a, star (v a) ⬝ᵥ v a = 1)
    (w : Qubit → ℝ) (hw : ∀ a, 0 < w a)
    (hω : ctx.ω.matrix = ∑ a : Qubit,
      (w a : ℂ) • (Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a))))
    (hOrth : (Matrix.vecMulVec (u 0) (star (u 0)) ⊗ₖ Matrix.vecMulVec (v 0) (star (v 0))) *
      (Matrix.vecMulVec (u 1) (star (u 1)) ⊗ₖ Matrix.vecMulVec (v 1) (star (v 1))) = 0) :
    let P (a : Qubit) : Matter :=
      Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a))
    let R : Matter := (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 0 ⊗ₖ ctx.LB 0)
    ¬ Commute R (P 0 - P 1) := by
  dsimp only
  let P (a : Qubit) : Matter :=
    Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a))
  let R : Matter := (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 0 ⊗ₖ ctx.LB 0)
  let RA : CMatrix Qubit Qubit := (ctx.LA 1)ᴴ * ctx.LA 0
  let RB : CMatrix Qubit Qubit := (ctx.LB 1)ᴴ * ctx.LB 0
  have hR : R = RA ⊗ₖ RB := by
    simp only [R, RA, RB, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  let ψ (a : Qubit) : Path → ℂ := fun p => u a p.1 * v a p.2
  have hP_eq (a : Qubit) : P a = Matrix.vecMulVec (ψ a) (star (ψ a)) := by
    ext p q
    simp only [P, ψ, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul]
    ring
  have hNorm (a : Qubit) : star (ψ a) ⬝ᵥ ψ a = 1 := by
    simp only [dotProduct, ψ, Pi.star_apply, star_mul, Fintype.sum_prod_type]
    have hFac : (∑ p : Qubit, ∑ q : Qubit, star (v a q) * star (u a p) * (u a p * v a q)) =
        (∑ p : Qubit, star (u a p) * u a p) * (∑ q : Qubit, star (v a q) * v a q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hFac]
    change (star (u a) ⬝ᵥ u a) * (star (v a) ⬝ᵥ v a) = 1
    rw [hu a, hv a, mul_one]
  have hPP (a : Qubit) : P a * P a = P a := by
    rw [hP_eq, Matrix.vecMulVec_mul_vecMulVec, hNorm a, one_smul]
  have hP01 : P 0 * P 1 = 0 := hOrth
  have hP10 : P 1 * P 0 = 0 := by
    have hHerm (a : Qubit) : (P a)ᴴ = P a := by
      rw [hP_eq]
      ext p q
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    have h := congrArg Matrix.conjTranspose hP01
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hHerm] using h
  have hPψ_self (a : Qubit) : (P a).mulVec (ψ a) = ψ a := by
    rw [hP_eq]
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply]
    have hF : (∑ q : Path, ψ a p * star (ψ a q) * ψ a q) =
        ψ a p * (star (ψ a) ⬝ᵥ ψ a) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [mul_assoc]
    rw [hF, hNorm a, mul_one]
  have hPψ_other (a b : Qubit) (hab : a ≠ b) : (P a).mulVec (ψ b) = 0 := by
    have hProd : P a * P b = 0 := by
      match a, b with
      | 0, 0 => exact (hab rfl).elim
      | 0, 1 => exact hP01
      | 1, 0 => exact hP10
      | 1, 1 => exact (hab rfl).elim
    have h := congrArg (fun M : Matter => M.mulVec (ψ b)) hProd
    dsimp only at h
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, hPψ_self b] at h
    exact h
  intro hComm
  change Commute R (P 0 - P 1) at hComm
  have hEigen (a : Qubit) : ∃ μ : ℂ, (ctx.LA 0).mulVec (u a) = μ • (ctx.LA 1).mulVec (u a) := by
    let z : Path → ℂ := R.mulVec (ψ a)
    have hAz : (P 0 - P 1).mulVec z = (orderSign a) • z := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, ← hComm.eq, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec]
      match a with
      | 0 =>
        rw [hPψ_self 0, hPψ_other 1 0 (by decide), sub_zero]
        simp [orderSign]
      | 1 =>
        rw [hPψ_other 0 1 (by decide), hPψ_self 1, zero_sub, Matrix.mulVec_neg]
        simp [orderSign]
    have hPz : (P a).mulVec z = z := by
      match a with
      | 0 =>
        have hP1z : (P 1).mulVec z = 0 := by
          have h := congrArg (fun w : Path → ℂ => (P 1).mulVec w) hAz
          dsimp only at h
          rw [Matrix.mulVec_mulVec, Matrix.mul_sub, hP10, hPP 1, zero_sub, Matrix.neg_mulVec] at h
          simp only [orderSign, ite_true, one_smul] at h
          have h2 : (2 : ℂ) • (P 1).mulVec z = 0 := by
            funext p
            have hp := congrFun h p
            simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp ⊢
            linear_combination -hp
          exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
        rw [Matrix.sub_mulVec, hP1z, sub_zero] at hAz
        simpa [orderSign] using hAz
      | 1 =>
        have hP0z : (P 0).mulVec z = 0 := by
          have h := congrArg (fun w : Path → ℂ => (P 0).mulVec w) hAz
          dsimp only at h
          rw [Matrix.mulVec_mulVec, Matrix.mul_sub, hPP 0, hP01, sub_zero] at h
          simp only [orderSign, show (1 : Qubit) ≠ 0 by decide, ite_false, neg_one_smul,
            Matrix.mulVec_neg] at h
          have h2 : (2 : ℂ) • (P 0).mulVec z = 0 := by
            funext p
            have hp := congrFun h p
            simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp ⊢
            linear_combination hp
          exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
        rw [Matrix.sub_mulVec, hP0z, zero_sub] at hAz
        have hSign1 : orderSign 1 = -1 := by simp [orderSign]
        rw [hSign1, neg_one_smul] at hAz
        exact neg_inj.mp hAz
    let c : ℂ := star (ψ a) ⬝ᵥ z
    have hz_col : z = c • ψ a := by
      rw [← hPz, hP_eq]
      funext p
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply, c]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    have hz_kron (p : Path) : z p = (RA.mulVec (u a) p.1) * (RB.mulVec (v a) p.2) := by
      simp only [z, hR, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, ψ,
        Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hv_ne : ∃ q : Qubit, RB.mulVec (v a) q ≠ 0 := by
      by_contra! hzero
      have hRBv : RB.mulVec (v a) = 0 := funext hzero
      have hRBunit : RBᴴ * RB = 1 := by
        simp only [RB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc
          (ctx.LB 0)ᴴ * ctx.LB 1 * ((ctx.LB 1)ᴴ * ctx.LB 0)
              = (ctx.LB 0)ᴴ * (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by simp only [Matrix.mul_assoc]
          _ = (ctx.LB 0)ᴴ * ctx.LB 0 := by rw [(ctx.hLB_unit 1).2, Matrix.mul_one]
          _ = 1 := (ctx.hLB_unit 0).1
      have hv0 : v a = 0 := by
        have h := congrArg RBᴴ.mulVec hRBv
        simpa only [Matrix.mulVec_mulVec, hRBunit, Matrix.one_mulVec, Matrix.mulVec_zero] using h
      have h1 := hv a
      rw [hv0] at h1
      simp at h1
    obtain ⟨q₀, hq₀⟩ := hv_ne
    let μ : ℂ := c * v a q₀ / RB.mulVec (v a) q₀
    have hRA_eig : RA.mulVec (u a) = μ • u a := by
      funext i
      have hpt := congrFun hz_col (i, q₀)
      rw [hz_kron (i, q₀)] at hpt
      simp only [Pi.smul_apply, smul_eq_mul, ψ] at hpt ⊢
      dsimp only [μ]
      rw [div_mul_eq_mul_div, eq_div_iff hq₀]
      linear_combination hpt
    refine ⟨μ, ?_⟩
    have h := congrArg (ctx.LA 1).mulVec hRA_eig
    rw [Matrix.mulVec_mulVec, show ctx.LA 1 * RA = ctx.LA 0 by
      simp only [RA, ← Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.one_mul],
      Matrix.mulVec_smul] at h
    exact h
  apply ctx.hTO_not_same_ray_A u
    (fun a => (w a : ℂ) • Matrix.vecMulVec (v a) (star (v a)))
  · intro a
    exact (Matrix.posSemidef_vecMulVec_self_star (v a)).smul (Complex.nonneg_iff.mpr ⟨(hw a).le, rfl⟩)
  · rw [hω]
    refine Finset.sum_congr rfl fun a _ => ?_
    ext p q
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · exact hEigen

/-- **All-Bus Split-Ray Kernel-Orthogonality Theorem (via `Tᴴ` + `D * Tᴴ`):**
For ANY finite nonempty bus `B`, ANY orthogonal product rank-1 decomposition `ω = ∑ w_a P_a`,
ANY split-ray terminal `T * (P a ⊗ 1) = (V * P a) ⊗ U a` with `Vᴴ * ω * V = ω` (allowing
arbitrary `U 0 ≠ U 1` and arbitrary — even entangling! — `ω`-preserving unitary `V`),
the pulled-back order projector `U a * orderProj 0 * (U a)ᴴ` annihilates the ENTIRE
strict shadow kernel `InQuantumShadowKernel ctx.ω.matrix ctx.T`! -/
theorem strict_b2_r2_ii_split_ray_orderProj_orth_kernel (ctx : QuantumContext B)
    (u v : Qubit → Qubit → ℂ)
    (hu : ∀ a, star (u a) ⬝ᵥ u a = 1) (hv : ∀ a, star (v a) ⬝ᵥ v a = 1)
    (w : Qubit → ℝ) (hw : ∀ a, 0 < w a)
    (hω : ctx.ω.matrix = ∑ a : Qubit,
      (w a : ℂ) • (Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a))))
    (hOrth : (Matrix.vecMulVec (u 0) (star (u 0)) ⊗ₖ Matrix.vecMulVec (v 0) (star (v 0))) *
      (Matrix.vecMulVec (u 1) (star (u 1)) ⊗ₖ Matrix.vecMulVec (v 1) (star (v 1))) = 0)
    (V : Matter) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) (hVω : Vᴴ * ctx.ω.matrix * V = ctx.ω.matrix)
    (U : Qubit → Mediator B) (hU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1)
    (hAct : ∀ a : Qubit,
      ctx.T * ((Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a))) ⊗ₖ
        (1 : Mediator B)) =
      (V * (Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a)))) ⊗ₖ U a)
    (a : Qubit) (X : Mediator B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    ((U a * orderProj (B := B) 0 * (U a)ᴴ) * X).trace = 0 := by
  let P (c : Qubit) : Matter :=
    Matrix.vecMulVec (u c) (star (u c)) ⊗ₖ Matrix.vecMulVec (v c) (star (v c))
  have hωP : ctx.ω.matrix = ∑ c : Qubit, (w c : ℂ) • P c := hω
  have hActP : ∀ c : Qubit, ctx.T * (P c ⊗ₖ (1 : Mediator B)) = (V * P c) ⊗ₖ U c := hAct
  have hP_herm (c : Qubit) : (P c)ᴴ = P c := by
    simp only [P, Matrix.conjTranspose_kronecker]
    congr 1 <;> (ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm])
  have hP_idem (c : Qubit) : P c * P c = P c := by
    simp only [P, ← Matrix.mul_kronecker_mul, Matrix.vecMulVec_mul_vecMulVec, hu c, hv c, one_smul]
  have hP_tr (c : Qubit) : (P c).trace = 1 := by
    simp only [P, Matrix.trace_kronecker]
    have htr : ∀ (x : Qubit → ℂ), star x ⬝ᵥ x = 1 → (Matrix.vecMulVec x (star x)).trace = 1 := by
      intro x hx
      simpa only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct,
        Pi.star_apply, mul_comm] using hx
    rw [htr (u c) (hu c), htr (v c) (hv c), mul_one]
  -- Conjugated `ω = V * ω * Vᴴ = ∑ c, w c • (V * P c * Vᴴ)`
  have hωV : ctx.ω.matrix = ∑ c : Qubit, (w c : ℂ) • (V * P c * Vᴴ) := by
    have h1 : V * ctx.ω.matrix * Vᴴ = ctx.ω.matrix := by
      calc
        V * ctx.ω.matrix * Vᴴ = V * (Vᴴ * ctx.ω.matrix * V) * Vᴴ := by rw [hVω]
        _ = (V * Vᴴ) * ctx.ω.matrix * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
        _ = ctx.ω.matrix := by rw [hV.2, Matrix.one_mul, Matrix.mul_one]
    rw [← h1, hωP, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  -- Key 4-line pull-back: `Tᴴ * ((V * P c * Vᴴ) ⊗ X) * T = P c ⊗ (U c)ᴴ * X * U c`
  have hPull (c : Qubit) :
      ctx.Tᴴ * ((V * P c * Vᴴ) ⊗ₖ X) * ctx.T = P c ⊗ₖ ((U c)ᴴ * X * U c) := by
    have hLeft : ctx.Tᴴ * ((V * P c) ⊗ₖ (1 : Mediator B)) = P c ⊗ₖ (U c)ᴴ := by
      have h := congrArg (fun M : Gate B => ctx.Tᴴ * M * ((1 : Matter) ⊗ₖ (U c)ᴴ)) (hActP c)
      dsimp only at h
      have hL : ctx.Tᴴ * (ctx.T * (P c ⊗ₖ (1 : Mediator B))) * ((1 : Matter) ⊗ₖ (U c)ᴴ) =
          P c ⊗ₖ (U c)ᴴ := by
        rw [← Matrix.mul_assoc ctx.Tᴴ ctx.T, (ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      have hR : ctx.Tᴴ * ((V * P c) ⊗ₖ U c) * ((1 : Matter) ⊗ₖ (U c)ᴴ) =
          ctx.Tᴴ * ((V * P c) ⊗ₖ (1 : Mediator B)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, (hU c).2]
      exact (hR.symm.trans h.symm).trans hL
    have hRight : ((P c * Vᴴ) ⊗ₖ (1 : Mediator B)) * ctx.T = P c ⊗ₖ U c := by
      have h := congrArg Matrix.conjTranspose hLeft
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, hP_herm c] using h
    have hMid : (V * P c * Vᴴ) ⊗ₖ X =
        ((V * P c) ⊗ₖ (1 : Mediator B)) * ((1 : Matter) ⊗ₖ X) *
          ((P c * Vᴴ) ⊗ₖ (1 : Mediator B)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
      congr 1
      calc
        V * P c * Vᴴ = V * (P c * P c) * Vᴴ := by rw [hP_idem c]
        _ = V * P c * (P c * Vᴴ) := by simp only [Matrix.mul_assoc]
    rw [hMid]
    calc
      ctx.Tᴴ * (((V * P c) ⊗ₖ (1 : Mediator B)) * ((1 : Matter) ⊗ₖ X) *
            ((P c * Vᴴ) ⊗ₖ (1 : Mediator B))) * ctx.T
          = (ctx.Tᴴ * ((V * P c) ⊗ₖ (1 : Mediator B))) * ((1 : Matter) ⊗ₖ X) *
              (((P c * Vᴴ) ⊗ₖ (1 : Mediator B)) * ctx.T) := by simp only [Matrix.mul_assoc]
      _ = (P c ⊗ₖ (U c)ᴴ) * ((1 : Matter) ⊗ₖ X) * (P c ⊗ₖ U c) := by rw [hLeft, hRight]
      _ = (P c * (1 : Matter) * P c) ⊗ₖ ((U c)ᴴ * X * U c) := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      _ = P c ⊗ₖ ((U c)ᴴ * X * U c) := by rw [Matrix.mul_one, hP_idem c]
  -- Compute `A₀ = orderHalfMatter ω Tᴴ 0 X`
  let t (c : Qubit) : ℂ := ((U c * orderProj (B := B) 0 * (U c)ᴴ) * X).trace
  have hA₀_eq : orderHalfMatter ctx.ω.matrix ctx.Tᴴ 0 X =
      ((w 0 : ℂ) * t 0) • P 0 + ((w 1 : ℂ) * t 1) • P 1 := by
    have hConj : ctx.Tᴴ * (ctx.ω.matrix ⊗ₖ X) * ctx.T =
        ∑ c : Qubit, (w c : ℂ) • (P c ⊗ₖ ((U c)ᴴ * X * U c)) := by
      have hK : ctx.ω.matrix ⊗ₖ X = ∑ c : Qubit, (w c : ℂ) • ((V * P c * Vᴴ) ⊗ₖ X) := by
        rw [hωV]
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_mul, mul_assoc]
      rw [hK, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, hPull c]
    have hTraceDiag (c : Qubit) :
        (∑ b : B, ((U c)ᴴ * X * U c) (0, b) (0, b)) = t c := by
      dsimp only [t]
      have hTr : ((U c * orderProj (B := B) 0 * (U c)ᴴ) * X).trace =
          (orderProj (B := B) 0 * ((U c)ᴴ * X * U c)).trace := by
        calc
          ((U c * orderProj (B := B) 0 * (U c)ᴴ) * X).trace
              = (U c * (orderProj (B := B) 0 * ((U c)ᴴ * X))).trace := by simp only [Matrix.mul_assoc]
          _ = (orderProj (B := B) 0 * ((U c)ᴴ * X) * U c).trace := Matrix.trace_mul_comm _ _
          _ = (orderProj (B := B) 0 * ((U c)ᴴ * X * U c)).trace := by simp only [Matrix.mul_assoc]
      rw [hTr, trace_orderProj_mul]
    ext p q
    simp only [orderHalfMatter, matterBlock, Matrix.submatrix_apply,
      Matrix.conjTranspose_conjTranspose, hConj, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.add_apply, smul_eq_mul]
    rw [Finset.sum_comm, Fin.sum_univ_two]
    congr 1
    · rw [← hTraceDiag 0, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_; ring
    · rw [← hTraceDiag 1, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_; ring
  -- Use `Tr(A₀) = 0` from `ctx.hAnn Tᴴ` to collapse `A₀ = (w 0 * t 0) • (P 0 - P 1)`
  have hTr0 := ctx_orderHalfMatter_trace_zero ctx ctx.Tᴴ (ctx.hG_adj _ ctx.hT_mem) 0 X hX
  rw [hA₀_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hP_tr 0, hP_tr 1,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hTr0
  have hOpp : (w 1 : ℂ) * t 1 = -((w 0 : ℂ) * t 0) := eq_neg_of_add_eq_zero_right hTr0
  have hA₀_sub : orderHalfMatter ctx.ω.matrix ctx.Tᴴ 0 X =
      ((w 0 : ℂ) * t 0) • (P 0 - P 1) := by
    rw [hA₀_eq, hOpp, neg_smul, ← sub_eq_add_neg, smul_sub]
  -- Apply `ctx_DW_orderHalfMatter_commute` + `not_commute_relClock_sub_productRays`!
  have hComm := (ctx_DW_orderHalfMatter_commute ctx ctx.Tᴴ (ctx.hG_adj _ ctx.hT_mem) X hX).2
  rw [hA₀_sub] at hComm
  have hDiff : ((w 0 : ℂ) * t 0) •
      (((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 0 ⊗ₖ ctx.LB 0)) * (P 0 - P 1) -
        (P 0 - P 1) * ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 0 ⊗ₖ ctx.LB 0))) = 0 := by
    have hEq := hComm.eq
    rw [Matrix.mul_smul, Matrix.smul_mul] at hEq
    rw [smul_sub, sub_eq_zero]
    exact hEq
  have hNotComm :
      ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 0 ⊗ₖ ctx.LB 0)) * (P 0 - P 1) -
        (P 0 - P 1) * ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 0 ⊗ₖ ctx.LB 0)) ≠ 0 := by
    intro hz
    exact not_commute_relClock_sub_productRays ctx u v hu hv w hw hω hOrth (sub_eq_zero.mp hz)
  have hwt0 : (w 0 : ℂ) * t 0 = 0 := (smul_eq_zero.mp hDiff).resolve_right hNotComm
  have ht0 : t 0 = 0 := (mul_eq_zero.mp hwt0).resolve_left (Complex.ofReal_ne_zero.mpr (hw 0).ne')
  have ht1 : t 1 = 0 := by
    rw [hwt0, neg_zero] at hOpp
    exact (mul_eq_zero.mp hOpp).resolve_left (Complex.ofReal_ne_zero.mpr (hw 1).ne')
  match a with
  | 0 => exact ht0
  | 1 => exact ht1

/-- **All-Bus `D * Tᴴ` Opposite-Order Phase Exclusion for Split-Ray Terminals:**
For ANY finite nonempty bus `B`, ANY orthogonal product rank-1 decomposition `ω = ∑ w_a P_a`,
ANY single-sign reached comparison (`K * ω = s • ω`, automatic for flat rank-2!), ANY split-ray
terminal `T * (P a ⊗ 1) = (V * P a) ⊗ U a` with `Vᴴ * ω * V = ω` (allowing arbitrary `U 0 ≠ U 1`
and arbitrary — even entangling! — `ω`-preserving `V`), and ANY strict phase `H` having at least
one opposite-order edge `(i, j)` (`i.1 ≠ j.1 ∧ H i j ≠ 0`): **`False`!** -/
theorem strict_b2_r2_ii_false_of_split_ray_opposite_order_edge (ctx : QuantumContext B)
    (H : Mediator B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (_hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (s : ℂ) (hs : s = 1 ∨ s = -1) (hSign : K * ctx.ω.matrix = s • ctx.ω.matrix)
    (u v : Qubit → Qubit → ℂ)
    (hu : ∀ a, star (u a) ⬝ᵥ u a = 1) (hv : ∀ a, star (v a) ⬝ᵥ v a = 1)
    (w : Qubit → ℝ) (hw : ∀ a, 0 < w a)
    (hω : ctx.ω.matrix = ∑ a : Qubit,
      (w a : ℂ) • (Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a))))
    (hOrth : (Matrix.vecMulVec (u 0) (star (u 0)) ⊗ₖ Matrix.vecMulVec (v 0) (star (v 0))) *
      (Matrix.vecMulVec (u 1) (star (u 1)) ⊗ₖ Matrix.vecMulVec (v 1) (star (v 1))) = 0)
    (V : Matter) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) (hVω : Vᴴ * ctx.ω.matrix * V = ctx.ω.matrix)
    (U : Qubit → Mediator B) (hU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1)
    (hAct : ∀ a : Qubit,
      ctx.T * ((Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a))) ⊗ₖ
        (1 : Mediator B)) =
      (V * (Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a)))) ⊗ₖ U a)
    (i₀ j₀ : Label B) (hOppOrd : i₀.1 ≠ j₀.1) (hEdge : H i₀ j₀ ≠ 0) :
    False := by
  let P (a : Qubit) : Matter :=
    Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a))
  have hωP : ctx.ω.matrix = ∑ a : Qubit, (w a : ℂ) • P a := hω
  have hP01 : P 0 * P 1 = 0 := hOrth
  have hActP : ∀ a : Qubit, ctx.T * (P a ⊗ₖ (1 : Mediator B)) = (V * P a) ⊗ₖ U a := hAct
  have hP_herm (a : Qubit) : (P a)ᴴ = P a := by
    simp only [P, Matrix.conjTranspose_kronecker]
    congr 1 <;> (ext p q; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm])
  have hP_idem (a : Qubit) : P a * P a = P a := by
    simp only [P, ← Matrix.mul_kronecker_mul, Matrix.vecMulVec_mul_vecMulVec, hu a, hv a, one_smul]
  have hP_tr (a : Qubit) : (P a).trace = 1 := by
    simp only [P, Matrix.trace_kronecker]
    have htr : ∀ (x : Qubit → ℂ), star x ⬝ᵥ x = 1 → (Matrix.vecMulVec x (star x)).trace = 1 := by
      intro x hx
      simpa only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct,
        Pi.star_apply, mul_comm] using hx
    rw [htr (u a) (hu a), htr (v a) (hv a), mul_one]
  have hP10 : P 1 * P 0 = 0 := by
    have h := congrArg Matrix.conjTranspose hP01
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hP_herm] using h
  have hPω (a : Qubit) : ctx.ω.matrix * P a = (w a : ℂ) • P a := by
    rw [hωP, Fin.sum_univ_two, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    match a with
    | 0 => rw [hP_idem 0, hP10, smul_zero, add_zero]
    | 1 => rw [hP01, hP_idem 1, smul_zero, zero_add]
  have hStrict : ¬ IsDiagonalB1 ctx := by
    intro hB1
    obtain ⟨k, x, y, hxy, hPop⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKer
    exact hPop ((isDiagonalB1_iff_effects_diag ctx).mp hB1 k x y hxy)
  -- Step 1: Extract `(U a)ᴴ * Z * U a = s • F` for each `a : Qubit`
  let Z : Mediator B := Matrix.diagonal orderWeight
  let F : Mediator B := Matrix.diagonal f
  have hUZU (a : Qubit) : (U a)ᴴ * Z * U a = s • F := by
    have h1 : (P a ⊗ₖ (1 : Mediator B)) * reachedOrderReflection ctx * (P a ⊗ₖ (1 : Mediator B)) =
        P a ⊗ₖ ((U a)ᴴ * Z * U a) := by
      have hActAdj : ((P a ⊗ₖ (1 : Mediator B)) * ctx.Tᴴ) = (P a * Vᴴ) ⊗ₖ (U a)ᴴ := by
        have h := congrArg Matrix.conjTranspose (hActP a)
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, hP_herm a] using h
      calc
        (P a ⊗ₖ (1 : Mediator B)) * reachedOrderReflection ctx * (P a ⊗ₖ (1 : Mediator B))
            = ((P a ⊗ₖ (1 : Mediator B)) * ctx.Tᴴ) * ((1 : Matter) ⊗ₖ Z) *
                (ctx.T * (P a ⊗ₖ (1 : Mediator B))) := by
              unfold reachedOrderReflection
              rw [show outputOrderSign (M := Label B) Prod.fst = (1 : Matter) ⊗ₖ Z from
                outputOrderSign_tensor]
              simp only [Matrix.mul_assoc]
        _ = ((P a * Vᴴ) ⊗ₖ (U a)ᴴ) * ((1 : Matter) ⊗ₖ Z) * ((V * P a) ⊗ₖ U a) := by
              rw [hActAdj, hActP a]
        _ = ((P a * Vᴴ) * (1 : Matter) * (V * P a)) ⊗ₖ ((U a)ᴴ * Z * U a) := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        _ = P a ⊗ₖ ((U a)ᴴ * Z * U a) := by
              have hPV : (P a * Vᴴ) * (1 : Matter) * (V * P a) = P a := by
                rw [Matrix.mul_one, Matrix.mul_assoc (P a), ← Matrix.mul_assoc Vᴴ V, hV.1,
                  Matrix.one_mul, hP_idem a]
              rw [hPV]
    have h2 : (P a ⊗ₖ (1 : Mediator B)) *
        (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B))) *
        (P a ⊗ₖ (1 : Mediator B)) =
        ((w a : ℂ) • P a) ⊗ₖ ((U a)ᴴ * Z * U a) := by
      have hCommP : (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) * (P a ⊗ₖ (1 : Mediator B)) =
          (w a : ℂ) • (P a ⊗ₖ (1 : Mediator B)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hPω a]
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      calc
        (P a ⊗ₖ (1 : Mediator B)) * (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B))) *
            (P a ⊗ₖ (1 : Mediator B))
            = (P a ⊗ₖ (1 : Mediator B)) * reachedOrderReflection ctx *
                ((ctx.ω.matrix ⊗ₖ (1 : Mediator B)) * (P a ⊗ₖ (1 : Mediator B))) := by
              simp only [Matrix.mul_assoc]
        _ = (w a : ℂ) • ((P a ⊗ₖ (1 : Mediator B)) * reachedOrderReflection ctx *
              (P a ⊗ₖ (1 : Mediator B))) := by
              rw [hCommP, Matrix.mul_smul]
        _ = ((w a : ℂ) • P a) ⊗ₖ ((U a)ᴴ * Z * U a) := by
              rw [h1]
              ext ⟨p1, m1⟩ ⟨p2, m2⟩
              simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
              ring
    have h3 : (P a ⊗ₖ (1 : Mediator B)) *
        ((K * ctx.ω.matrix) ⊗ₖ F) * (P a ⊗ₖ (1 : Mediator B)) =
        ((w a : ℂ) • P a) ⊗ₖ (s • F) := by
      rw [hSign, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc, hPω a, Matrix.mul_smul, hP_idem a]
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hEq := (h2.symm.trans (congrArg (fun M => (P a ⊗ₖ (1 : Mediator B)) * M * (P a ⊗ₖ (1 : Mediator B))) hCompare)).trans h3
    ext r t
    have hTrEq := congrArg (fun M : Gate B => ∑ p : Path, M (p, r) (p, t)) hEq
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul,
      ← Finset.mul_sum] at hTrEq
    change ((w a : ℂ) * (P a).trace) * ((U a)ᴴ * Z * U a) r t =
      ((w a : ℂ) * (P a).trace) * (s • F) r t at hTrEq
    rw [hP_tr a, mul_one] at hTrEq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hw a).ne') hTrEq
  -- Step 2: `M_a := U a * orderProj 0 * (U a)ᴴ` commutes with `Z`, so `M_a i₀ j₀ = 0`
  let M (a : Qubit) : Mediator B := U a * orderProj (B := B) 0 * (U a)ᴴ
  have hM_comm_Z (a : Qubit) : Commute (M a) Z := by
    have hQF : Commute (orderProj (B := B) 0) F := by
      show Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext x; ring
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hUFU : U a * F * (U a)ᴴ = s • Z := by
      have h := congrArg (fun A : Mediator B => s • (U a * A * (U a)ᴴ)) (hUZU a)
      dsimp only at h
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs2, one_smul] at h
      calc
        U a * F * (U a)ᴴ = s • (U a * ((U a)ᴴ * Z * U a) * (U a)ᴴ) := h.symm
        _ = s • ((U a * (U a)ᴴ) * Z * (U a * (U a)ᴴ)) := by simp only [Matrix.mul_assoc]
        _ = s • Z := by rw [(hU a).2, Matrix.one_mul, Matrix.mul_one]
    have hCommSZ : Commute (M a) (s • Z) := by
      rw [← hUFU]
      show (U a * orderProj 0 * (U a)ᴴ) * (U a * F * (U a)ᴴ) =
        (U a * F * (U a)ᴴ) * (U a * orderProj 0 * (U a)ᴴ)
      calc
        (U a * orderProj 0 * (U a)ᴴ) * (U a * F * (U a)ᴴ)
            = U a * orderProj 0 * ((U a)ᴴ * U a) * F * (U a)ᴴ := by simp only [Matrix.mul_assoc]
        _ = U a * (orderProj 0 * F) * (U a)ᴴ := by
              rw [(hU a).1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U a * (F * orderProj 0) * (U a)ᴴ := by rw [hQF.eq]
        _ = U a * F * ((U a)ᴴ * U a) * orderProj 0 * (U a)ᴴ := by
              rw [(hU a).1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U a * F * (U a)ᴴ) * (U a * orderProj 0 * (U a)ᴴ) := by simp only [Matrix.mul_assoc]
    show M a * Z = Z * M a
    have h := congrArg (s • ·) hCommSZ.eq
    simpa only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs2, one_smul] using h
  have hM_i0j0 (a : Qubit) : M a i₀ j₀ = 0 := by
    have h := congrFun (congrFun (hM_comm_Z a).eq i₀) j₀
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    have hZne : orderWeight i₀ ≠ orderWeight j₀ := by
      rcases i₀ with ⟨a1, b1⟩
      rcases j₀ with ⟨a2, b2⟩
      change a1 ≠ a2 at hOppOrd
      match a1, a2 with
      | 0, 0 => exact (hOppOrd rfl).elim
      | 0, 1 => norm_num [orderWeight]
      | 1, 0 => norm_num [orderWeight]
      | 1, 1 => exact (hOppOrd rfl).elim
    have hSub : (orderWeight j₀ - orderWeight i₀) * M a i₀ j₀ = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr hZne.symm)
  -- Step 3: Kernel orthogonality + `M a i₀ j₀ = 0` forces `M a` to be DIAGONAL!
  have hM_diag (a : Qubit) (x y : Label B) (hxy : x ≠ y) : M a x y = 0 := by
    have hi0j0 : i₀ ≠ j₀ := fun h => hOppOrd (congrArg Prod.fst h)
    let X : Mediator B := H i₀ j₀ • matUnit y x - H x y • matUnit j₀ i₀
    have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      apply (hKer X).mpr
      constructor
      · intro r
        have h1 : matUnit y x r r = 0 := by
          simp [matUnit, show ¬ (r = y ∧ r = x) from fun h => hxy (h.2.symm.trans h.1)]
        have h2 : matUnit j₀ i₀ r r = 0 := by
          simp [matUnit, show ¬ (r = j₀ ∧ r = i₀) from fun h => hi0j0 (h.2.symm.trans h.1)]
        simp [X, Matrix.sub_apply, Matrix.smul_apply, h1, h2]
      · simp only [X, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
          trace_mul_matUnit, smul_eq_mul, mul_comm, sub_self]
    have hOrthM := strict_b2_r2_ii_split_ray_orderProj_orth_kernel ctx u v hu hv w hw hω hOrth
      V hV hVω U hU hAct a X hX
    change (M a * X).trace = 0 at hOrthM
    simp only [X, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
      trace_mul_matUnit, smul_eq_mul, hM_i0j0 a, mul_zero, sub_zero] at hOrthM
    exact (mul_eq_zero.mp hOrthM).resolve_left hEdge
  -- Step 4: Diagonal projection `M a` forces `U a k i₀ = 0 ∨ U a k j₀ = 0` for every `k`!
  have hU_disjoint (a : Qubit) (k : Label B) : U a k i₀ = 0 ∨ U a k j₀ = 0 := by
    have hQ0_idem : orderProj (B := B) 0 * orderProj (B := B) 0 = orderProj (B := B) 0 := by
      ext r t
      by_cases hrt : r = t
      · subst hrt; by_cases hr : r.1 = 0 <;> simp [orderProj, hr]
      · simp [orderProj, hrt]
    have hM_idem : M a * M a = M a := by
      calc
        M a * M a = U a * orderProj 0 * ((U a)ᴴ * U a) * orderProj 0 * (U a)ᴴ := by
          simp only [M, Matrix.mul_assoc]
        _ = U a * (orderProj 0 * orderProj 0) * (U a)ᴴ := by
          rw [(hU a).1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = M a := by rw [hQ0_idem]
    have hDiagSq : M a k k * M a k k = M a k k := by
      have h := congrFun (congrFun hM_idem k) k
      rw [Matrix.mul_apply, Finset.sum_eq_single k] at h
      · exact h
      · intro r _ hr
        rw [hM_diag a k r hr.symm, zero_mul]
      · simp
    have h01 : M a k k = 0 ∨ M a k k = 1 := by
      have h := sub_eq_zero.mpr hDiagSq
      have hfac : M a k k * (M a k k - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with hz | h1
      · exact Or.inl hz
      · exact Or.inr (sub_eq_zero.mp h1)
    have hMkk_sum : M a k k = ∑ l : Label B, if l.1 = 0 then U a k l * star (U a k l) else 0 := by
      change (U a * orderProj (B := B) 0 * (U a)ᴴ) k k = _
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [orderProj, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      by_cases hl : l.1 = 0 <;> simp [hl]
    have hTot_sum : (∑ l : Label B, U a k l * star (U a k l)) = 1 := by
      have h := congrFun (congrFun (hU a).2 k) k
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] using h
    have hZeroOrd : (∀ l : Label B, l.1 = 0 → U a k l = 0) ∨
        (∀ l : Label B, l.1 = 1 → U a k l = 0) := by
      rcases h01 with h0 | h1
      · left
        rw [hMkk_sum] at h0
        have hRe : (∑ l : Label B, (if l.1 = 0 then U a k l * star (U a k l) else 0).re) = 0 := by
          have h := congrArg Complex.re h0
          simpa only [Complex.zero_re, Complex.re_sum] using h
        have hEach : ∀ l ∈ (Finset.univ : Finset (Label B)),
            (if l.1 = 0 then U a k l * star (U a k l) else 0).re = 0 := by
          rw [← Finset.sum_eq_zero_iff_of_nonneg]
          · exact hRe
          · intro l _
            by_cases hl : l.1 = 0
            · simp only [hl, ite_true, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
              exact Complex.normSq_nonneg _
            · simp [hl]
        intro l hl
        have hrl := hEach l (Finset.mem_univ l)
        simp only [hl, ite_true, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hrl
        exact Complex.normSq_eq_zero.mp hrl
      · right
        have hDiff : (∑ l : Label B, if l.1 = 1 then U a k l * star (U a k l) else 0) = 0 := by
          have hSplit :
              (∑ l : Label B, U a k l * star (U a k l)) =
              (∑ l : Label B, if l.1 = 0 then U a k l * star (U a k l) else 0) +
              (∑ l : Label B, if l.1 = 1 then U a k l * star (U a k l) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rcases l with ⟨c, b⟩
            match c with
            | 0 => simp
            | 1 => simp
          rw [hTot_sum, ← hMkk_sum, h1] at hSplit
          linear_combination -hSplit
        have hRe : (∑ l : Label B, (if l.1 = 1 then U a k l * star (U a k l) else 0).re) = 0 := by
          have h := congrArg Complex.re hDiff
          simpa only [Complex.zero_re, Complex.re_sum] using h
        have hEach : ∀ l ∈ (Finset.univ : Finset (Label B)),
            (if l.1 = 1 then U a k l * star (U a k l) else 0).re = 0 := by
          rw [← Finset.sum_eq_zero_iff_of_nonneg]
          · exact hRe
          · intro l _
            by_cases hl : l.1 = 1
            · simp only [hl, ite_true, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
              exact Complex.normSq_nonneg _
            · simp [hl]
        intro l hl
        have hrl := hEach l (Finset.mem_univ l)
        simp only [hl, ite_true, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hrl
        exact Complex.normSq_eq_zero.mp hrl
    rcases i₀ with ⟨a1, b1⟩
    rcases j₀ with ⟨a2, b2⟩
    change a1 ≠ a2 at hOppOrd
    rcases hZeroOrd with hZ0 | hZ1
    · match a1, a2 with
      | 0, 0 => exact (hOppOrd rfl).elim
      | 0, 1 => exact Or.inl (hZ0 (0, b1) rfl)
      | 1, 0 => exact Or.inr (hZ0 (0, b2) rfl)
      | 1, 1 => exact (hOppOrd rfl).elim
    · match a1, a2 with
      | 0, 0 => exact (hOppOrd rfl).elim
      | 0, 1 => exact Or.inr (hZ1 (1, b2) rfl)
      | 1, 0 => exact Or.inl (hZ1 (1, b1) rfl)
      | 1, 1 => exact (hOppOrd rfl).elim
  -- Step 5: Compute `compressedEffect ω T k i₀ j₀ = 0` for all `k`, contradicting `hStrict`!
  apply hStrict
  apply ctx_strict_isDiagonalB1_of_edge_coeff_zero ctx H hH hDiag hKer i₀ j₀ hEdge
  intro k
  rw [forward_population_of_split_frame ctx.T ctx.ω.matrix V P hV.1
    (fun a => hP_herm a) hP_idem hP_tr (fun a => (w a : ℂ)) hωP U hActP]
  apply Finset.sum_eq_zero
  intro a _
  rcases hU_disjoint a k with hz | hz <;> simp [hz]

/-- Label-dependent output dressing (`stripOutputFrame`) preserves the all-bus `D * Tᴴ`
opposite-order phase exclusion. -/
theorem strict_b2_r2_ii_false_of_stripped_split_ray_opposite_order_edge (ctx : QuantumContext B)
    (L : Gate B) (hLmem : L ∈ ctx.G) (hL : ∀ i j, i.2 ≠ j.2 → L i j = 0)
    (H : Mediator B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (s : ℂ) (hs : s = 1 ∨ s = -1) (hSign : K * ctx.ω.matrix = s • ctx.ω.matrix)
    (u v : Qubit → Qubit → ℂ)
    (hu : ∀ a, star (u a) ⬝ᵥ u a = 1) (hv : ∀ a, star (v a) ⬝ᵥ v a = 1)
    (w : Qubit → ℝ) (hw : ∀ a, 0 < w a)
    (hω : ctx.ω.matrix = ∑ a : Qubit,
      (w a : ℂ) • (Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a))))
    (hOrth : (Matrix.vecMulVec (u 0) (star (u 0)) ⊗ₖ Matrix.vecMulVec (v 0) (star (v 0))) *
      (Matrix.vecMulVec (u 1) (star (u 1)) ⊗ₖ Matrix.vecMulVec (v 1) (star (v 1))) = 0)
    (V : Matter) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) (hVω : Vᴴ * ctx.ω.matrix * V = ctx.ω.matrix)
    (U : Qubit → Mediator B) (hU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1)
    (hAct : ∀ a : Qubit,
      (Lᴴ * ctx.T) * ((Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a))) ⊗ₖ
        (1 : Mediator B)) =
      (V * (Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a)))) ⊗ₖ U a)
    (i₀ j₀ : Label B) (hOppOrd : i₀.1 ≠ j₀.1) (hEdge : H i₀ j₀ ≠ 0) :
    False := by
  let S := stripOutputFrame ctx L hLmem hL
  have hKerS X := (stripOutputFrame_kernel ctx L hLmem hL X).trans (hKer X)
  have hCompS : reachedOrderReflection S * (S.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * S.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    change reachedOrderReflection (stripOutputFrame ctx L hLmem hL) *
      (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) = _
    rwa [stripOutputFrame_comparison]
  exact strict_b2_r2_ii_false_of_split_ray_opposite_order_edge S H hH hDiag hNe hKerS
    K f hf hCompS s hs hSign u v hu hv w hw hω hOrth V hV hVω U hU hAct i₀ j₀ hOppOrd hEdge

/-- **Two-Bus Unconditional Flat Split-Ray Exclusion (ZERO opposite-order / `T^2` / `U₀ = U₁`
hypotheses; arbitrary entangling `V` commuting with `P 0 + P 1` and arbitrary output frame `L`):**
Discharges the flat single-sign `U₀ ≠ U₁` gap left open by `R2IIComplete` and `R2IIFinal`! -/
theorem quantum_model_strict_b2_r2_ii_two_bus_false_of_flat_split_ray
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label (Fin 2)) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hωEq : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hStrict : ¬ IsDiagonalB1 ctx)
    (L : Gate (Fin 2)) (hLmem : L ∈ ctx.G) (hL : ∀ i j, i.2 ≠ j.2 → L i j = 0)
    (u v : Qubit → Qubit → ℂ)
    (hu : ∀ a, star (u a) ⬝ᵥ u a = 1) (hv : ∀ a, star (v a) ⬝ᵥ v a = 1)
    (hω : ctx.ω.matrix = (1 / 2 : ℂ) •
      ((Matrix.vecMulVec (u 0) (star (u 0)) ⊗ₖ Matrix.vecMulVec (v 0) (star (v 0))) +
       (Matrix.vecMulVec (u 1) (star (u 1)) ⊗ₖ Matrix.vecMulVec (v 1) (star (v 1)))))
    (hOrth : (Matrix.vecMulVec (u 0) (star (u 0)) ⊗ₖ Matrix.vecMulVec (v 0) (star (v 0))) *
      (Matrix.vecMulVec (u 1) (star (u 1)) ⊗ₖ Matrix.vecMulVec (v 1) (star (v 1))) = 0)
    (V : Matter) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hVP : Commute V
      ((Matrix.vecMulVec (u 0) (star (u 0)) ⊗ₖ Matrix.vecMulVec (v 0) (star (v 0))) +
       (Matrix.vecMulVec (u 1) (star (u 1)) ⊗ₖ Matrix.vecMulVec (v 1) (star (v 1)))))
    (U : Qubit → Mediator (Fin 2)) (hU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1)
    (hAct : ∀ a : Qubit,
      (Lᴴ * ctx.T) * ((Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a))) ⊗ₖ
        (1 : Mediator (Fin 2))) =
      (V * (Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a)))) ⊗ₖ U a) :
    False := by
  let P (a : Qubit) : Matter :=
    Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a))
  have hωP : ctx.ω.matrix = (1 / 2 : ℂ) • (P 0 + P 1) := hω
  have hP01 : P 0 * P 1 = 0 := hOrth
  have hVPP : Commute V (P 0 + P 1) := hVP
  have hP_herm (a : Qubit) : (P a)ᴴ = P a := by
    simp only [P, Matrix.conjTranspose_kronecker]
    congr 1 <;> (ext p q; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm])
  have hP_idem (a : Qubit) : P a * P a = P a := by
    simp only [P, ← Matrix.mul_kronecker_mul, Matrix.vecMulVec_mul_vecMulVec, hu a, hv a, one_smul]
  have hP10 : P 1 * P 0 = 0 := by
    have h := congrArg Matrix.conjTranspose hP01
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hP_herm] using h
  have hFlat : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix := by
    rw [hωP]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add (P 0),
      Matrix.mul_add (P 1), hP_idem 0, hP_idem 1, hP01, hP10, add_zero, zero_add]
  have hVω : Vᴴ * ctx.ω.matrix * V = ctx.ω.matrix := by
    rw [hωP, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      Vᴴ * (P 0 + P 1) * V = Vᴴ * (V * (P 0 + P 1)) := by rw [Matrix.mul_assoc, hVPP.eq]
      _ = (Vᴴ * V) * (P 0 + P 1) := by rw [← Matrix.mul_assoc]
      _ = P 0 + P 1 := by rw [hV.1, Matrix.one_mul]
  have hωSum : ctx.ω.matrix = ∑ a : Qubit,
      ((1 / 2 : ℝ) : ℂ) •
        (Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a))) := by
    rw [Fin.sum_univ_two, hω, smul_add]
    norm_num
  obtain ⟨H, hH, hDiag, hNe, _, hKer, _⟩ := (quantum_shadow_dichotomy ctx).resolve_left hStrict
  obtain ⟨K, f, hf, _, hK, hComm, hSq, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hωEq hT
  obtain ⟨s, hs, hSign⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ K * ctx.ω.matrix = s • ctx.ω.matrix := by
    rcases ctx_flat_rank_two_comparison_uniform_all_bus ctx hFlat K f hK hComm hSq
        hCompare hStrict with hp | hm
    · exact ⟨1, Or.inl rfl, by simpa only [one_smul] using hp⟩
    · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_smul] using hm⟩
  obtain ⟨⟨t, ht⟩, _⟩ := strict_b2_ii_two_bus_phase_submatching kappa m hB hG hBg e hOrder
    ctx hωEq hT H hH hDiag hNe hKer
  exact strict_b2_r2_ii_false_of_stripped_split_ray_opposite_order_edge ctx L hLmem hL
    H hH hDiag hNe hKer K f hf hCompare s hs hSign u v hu hv
    (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) hωSum hOrth V hV hVω U hU hAct
    (0, t) (1, 1 - t) (by simp) ht

/-- Literal two-bus GIE exclusion corollary of `quantum_model_strict_b2_r2_ii_two_bus_false_of_flat_split_ray`. -/
theorem quantum_model_strict_b2_r2_ii_two_bus_not_gie_of_flat_split_ray
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label (Fin 2)) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hωEq : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hStrict : ¬ IsDiagonalB1 ctx)
    (L : Gate (Fin 2)) (hLmem : L ∈ ctx.G) (hL : ∀ i j, i.2 ≠ j.2 → L i j = 0)
    (u v : Qubit → Qubit → ℂ)
    (hu : ∀ a, star (u a) ⬝ᵥ u a = 1) (hv : ∀ a, star (v a) ⬝ᵥ v a = 1)
    (hω : ctx.ω.matrix = (1 / 2 : ℂ) •
      ((Matrix.vecMulVec (u 0) (star (u 0)) ⊗ₖ Matrix.vecMulVec (v 0) (star (v 0))) +
       (Matrix.vecMulVec (u 1) (star (u 1)) ⊗ₖ Matrix.vecMulVec (v 1) (star (v 1)))))
    (hOrth : (Matrix.vecMulVec (u 0) (star (u 0)) ⊗ₖ Matrix.vecMulVec (v 0) (star (v 0))) *
      (Matrix.vecMulVec (u 1) (star (u 1)) ⊗ₖ Matrix.vecMulVec (v 1) (star (v 1))) = 0)
    (V : Matter) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (hVP : Commute V
      ((Matrix.vecMulVec (u 0) (star (u 0)) ⊗ₖ Matrix.vecMulVec (v 0) (star (v 0))) +
       (Matrix.vecMulVec (u 1) (star (u 1)) ⊗ₖ Matrix.vecMulVec (v 1) (star (v 1)))))
    (U : Qubit → Mediator (Fin 2)) (hU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1)
    (hAct : ∀ a : Qubit,
      (Lᴴ * ctx.T) * ((Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a))) ⊗ₖ
        (1 : Mediator (Fin 2))) =
      (V * (Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ Matrix.vecMulVec (v a) (star (v a)))) ⊗ₖ U a) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (quantum_model_strict_b2_r2_ii_two_bus_false_of_flat_split_ray kappa m hB hG hBg e hOrder
    ctx hωEq hT hStrict L hLmem hL u v hu hv hω hOrth V hV hVP U hU hAct).elim

/-- **All-Bus Flat Split-Ray PPT / GIE Exclusion with Arbitrary (Even Entangling!) `V`:**
Upgrades `R2IIComplete.quantum_strict_b2_r2_ii_not_gie_of_split_local_output_frame` from local
product `V = UA ⊗ₖ UB` to ANY unitary `V` commuting with `P 0 + P 1` (even maximally entangling
`V`), across EVERY finite nonempty bus `B`! -/
theorem quantum_strict_b2_r2_ii_not_gie_of_flat_split_ray_any_V
    (m : Model) (ctx : QuantumContext B) (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (P : Qubit → Matter) (hP : ∀ a, (P a).IsHermitian) (hPP : ∀ a, P a * P a = P a)
    (hω : ctx.ω.matrix = (1 / 2 : ℂ) • (P 0 + P 1))
    (V : Matter) (hV : V * Vᴴ = 1) (hVP : Commute V (P 0 + P 1))
    (U : Qubit → Mediator B) (hU : ∀ a, (U a)ᴴ * U a = 1)
    (hAct : ∀ a, ctx.T * (P a ⊗ₖ (1 : Mediator B)) = (V * P a) ⊗ₖ U a) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  have hωSum : ctx.ω.matrix = ∑ a : Qubit, (1 / 2 : ℂ) • P a := by
    rw [Fin.sum_univ_two, hω, smul_add]
  rw [terminalMatter_eq_of_split_output_frame ctx V P hP hPP (fun _ => (1 / 2 : ℂ)) hωSum U hU hAct ρ]
  have hFix : V * ctx.ω.matrix * Vᴴ = ctx.ω.matrix := by
    rw [hω, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      V * (P 0 + P 1) * Vᴴ = (P 0 + P 1) * V * Vᴴ := by rw [hVP.eq]
      _ = (P 0 + P 1) * (V * Vᴴ) := by rw [Matrix.mul_assoc]
      _ = P 0 + P 1 := by rw [hV, Matrix.mul_one]
  rw [hFix]
  exact separableMatrix_partialTranspose_posSemidef _ ctx.hSep

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIPhaseQuad
