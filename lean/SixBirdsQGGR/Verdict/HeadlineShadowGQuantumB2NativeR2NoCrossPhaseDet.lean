import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossPrepFace

/-!
# Native Diagonal + Single-Phase Scalar Determinant Criterion, Certified Phase-Interval
Endpoint Convexity, and Five Unconditional Subfamily Closures for `V2.V.ROWS.Q.2.IGGI_NOCROSS`

**Wave:** `WAVE-20261201-IGGI-NOCROSS-NATIVE-PHASE-ENDPOINT-DETERMINANT-NEON`
**Leaf:** `V2.V.ROWS.Q.2.IGGI_NOCROSS`
**Route:** `ROUTE-B2-R2-IGGI-NOCROSS-NATIVE-PHASE-ENDPOINT-DETERMINANT`

## Architecture (Strictly Additive, Arbitrary Finite Nonempty `B`, Literal `11 / 1000`, ZERO `hFaceExit`)

1. **Section 1 — Exact Native-Kernel Projection Identity (`terminalMatter_eq_diag_add_phase`):**
   For any strict `H` (`H.IsHermitian`, `∀ i, H i i = 0`, `H ≠ 0`, `∀ X, InQuantumShadowKernel ω T X ↔
   (∀ i, X i i = 0) ∧ (H * X).trace = 0`), defines `diagVec ρ i := ρ i i`,
   `phaseCoord H ρ := (H * ρ).trace`, and `trHSq H := (H * H).trace`, proves `0 < (trHSq H).re`,
   `ρ - (Matrix.diagonal (diagVec ρ) + (phaseCoord H ρ / trHSq H) • H) ∈ InQuantumShadowKernel`,
   and the exact identity:
   ```
   terminalMatter ctx ρ =
     terminalMatter ctx (Matrix.diagonal (diagVec ρ)) +
     (phaseCoord H ρ / trHSq H) • terminalMatter ctx H
   ```

2. **Section 2 — Exact Bidirectional Sanpera–Tarrach–Vidal Scalar Determinant Criterion
   (`shifted_pt_posSemidef_iff_det_nonneg`, `ctx_not_gie_of_phaseDetF_nonneg`):**
   Using `two_qubit_partialTranspose_at_most_one_neg_eigenvalue` (`IGGIMarginPencil.lean:324`),
   proves unconditionally that for EVERY PSD two-qubit matrix `M : Matter` and EVERY `δ > 0`
   (including literal `δ = 11 / 1000` and exact boundary equality `det = 0`!):
   ```
   (Classification.partialTranspose M + ((δ : ℝ) : ℂ) • 1).PosSemidef ↔
     0 ≤ ((Classification.partialTranspose M + ((δ : ℝ) : ℂ) • 1).det).re
   ```
   Specializes to `M = terminalMatter ctx ρ.matrix` giving
   `terminalMatter_shifted_pt_posSemidef_iff_phaseDetF_nonneg` and wiring directly into
   `ctx_not_gie_of_direct_rho_ppt_shift` (`NoCrossSignedOrder.lean:1504`).

3. **Section 3 — Phase-Interval Endpoint Convexity & Diagonal PSD Majorants (`diag(d) ± H ⪰ 0`):**
   - Proves convexity of `t ↦ phaseDetMatrix ctx H p (t : ℂ) δ` in the PSD cone (`phaseDetMatrix_convex_in_t`)
     and `ctx_not_gie_of_phase_endpoints_nonneg` (returning `¬ GIE+` whenever `t_min ≤ t ≤ t_max`
     and both certified PSD endpoints have `0 ≤ F(p, t_min)` and `0 ≤ F(p, t_max)`).
   - Proves the exact diagonal-majorant phase bound `phaseCoord_abs_le_of_diag_majorant`:
     whenever `(Matrix.diagonal d - H).PosSemidef ∧ (Matrix.diagonal d + H).PosSemidef`,
     `|(H * ρ.matrix).trace.re| ≤ ∑ i, d i * (ρ.matrix i i).re` for EVERY density `ρ`.

4. **Section 4 — Five Unconditional Subfamily Closures (ZERO `hFaceExit`!) & Clean Master Consumer:**
   - **Subfamily A (`ctx_not_gie_of_zero_phase_response`):** Whenever `partialTranspose (Φ(H)) = 0`
     (in particular `Φ(H) = 0`, covering all `EUREKA` `<T, D>`-saturated survivors!) and every
     diagonal output `Φ(E_{ii})` satisfies `0 ≤ F(e_i, 0)`, proves `¬ GIE+` for EVERY `ρ`.
   - **Subfamily B (`ctx_strict_H_false_of_orderPure_effects`, `ctx_strict_H_false_of_orderPreserving`):**
     Whenever every compressed effect `compressedEffect ω T k` is order-pure (in particular for
     EVERY order-preserving terminal `T`, generalizing Codex's Instances 7 & 8!), rank-nullity on
     `BusMat B` proves `False` unconditionally (`orderProj 0, orderProj 1 ∈ span{D_k(T)}`).
   - **Subfamily C (`ctx_strict_H_false_of_pureBus_noCross`):**
     Every pure-bus terminal `T = 1 ⊗ₖ V_bus` on strict no-cross-order `H` is unconditionally
     excluded (`False`).
   - **Subfamily D (`ctx_strict_H_false_of_siteA_diag_orderMixing`):**
     Every 1-site `Z_A`-controlled `T = |0⟩⟨0|_A ⊗ (1 ⊗ V₀) + |1⟩⟨1|_A ⊗ (1 ⊗ V₁)` on `Z_A`-block-diagonal
     `ω = |0⟩⟨0|_A ⊗ τ₀ + |1⟩⟨1|_A ⊗ τ₁` with cross-order mixing `∑_{r.1=0} V₀ r i * star (V₀ r j) ≠ 0`
     forces `[R_A, Z_A] = 0` via `ctx_orderResolvedReadout_laws` at `D * T`, contradicting
     `ctx.hTO_not_same_ray_A` (`False`)!
   - **Subfamily E (`ctx_not_gie_of_diag_majorant_endpoints`):**
     Whenever a diagonal PSD majorant `diag(d) ± H ⪰ 0` has shifted-PPT diagonal endpoints
     `Φ(E_{ii})^{Γ_B} ± (d i / tr(H^2)) Φ(H)^{Γ_B} + (11/1000) I_4 ⪰ 0` for all `i`, proves
     `¬ GIE+` for EVERY `ρ`.
   - **Clean Master Consumer (`quantum_strict_b2_r2_iggi_nocross_not_gie_of_phaseDetF`):**
     Wires `quantum_model_to_context_full_alphabet` directly into `ctx_not_gie_of_phaseDetF_nonneg`
     with ZERO `hFaceExit` wrapper, exposing only the single crisp scalar inequality `0 ≤ F(p, t)`
     on any remaining coupled active-`Φ(H)` instance.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossPhaseDet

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
open HeadlineShadowGQuantumB2NativeR2NoCrossPrepFace

open private matterBlock terminalMatter_positive
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

private theorem real_smul_eq_complex_smul {ι : Type*} (r : ℝ) (M : CMatrix ι ι) :
    r • M = (r : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

private theorem posSemidef_finset_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → CMatrix ι ι) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  induction s using Finset.cons_induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Exact Native-Kernel Projection Identity (`Φ(ρ) = Φ(diag p) + (t / tr(H^2)) Φ(H)`) -/

/-- Diagonal coordinate vector `p_i := ρ_{ii}` of a bus matrix `ρ`. -/
def diagVec (ρ : BusMat B) : Label B → ℂ := fun i => ρ i i

/-- Single phase coordinate `t := Tr(H * ρ)`. -/
def phaseCoord (H ρ : BusMat B) : ℂ := (H * ρ).trace

/-- Frobenius norm squared `Tr(H * H)` of a Hermitian matrix `H`. -/
def trHSq (H : BusMat B) : ℂ := (H * H).trace

omit [DecidableEq B] [Nonempty B] in
/-- For any Hermitian `H`, `Tr(H * H) = ∑ i j, Complex.normSq (H i j)` (real and nonnegative). -/
theorem trHSq_eq_sum_normSq (H : BusMat B) (hH : H.IsHermitian) :
    trHSq H = ∑ i : Label B, ∑ j : Label B, (Complex.normSq (H i j) : ℂ) := by
  simp only [trHSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : H j i = star (H i j) := by
    have h := congrFun (congrFun hH.eq i) j
    have hs := congrArg star h
    simpa [Matrix.conjTranspose_apply] using hs
  rw [hji, Complex.star_def, Complex.mul_conj]

omit [DecidableEq B] [Nonempty B] in
theorem trHSq_im_zero (H : BusMat B) (hH : H.IsHermitian) :
    (trHSq H).im = 0 := by
  rw [trHSq_eq_sum_normSq H hH]
  simp

omit [DecidableEq B] [Nonempty B] in
theorem trHSq_re_pos (H : BusMat B) (hH : H.IsHermitian) (hne : H ≠ 0) :
    0 < (trHSq H).re := by
  have hEx : ∃ i j : Label B, H i j ≠ 0 := by
    by_contra hAll
    push_neg at hAll
    apply hne
    ext i j
    exact hAll i j
  obtain ⟨i₀, j₀, hij⟩ := hEx
  rw [trHSq_eq_sum_normSq H hH]
  simp only [Complex.re_sum, Complex.ofReal_re]
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) ?_
  refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
  refine Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ?_
  exact ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hij⟩

omit [DecidableEq B] [Nonempty B] in
theorem trHSq_ne_zero (H : BusMat B) (hH : H.IsHermitian) (hne : H ≠ 0) :
    trHSq H ≠ 0 := by
  intro h0
  have hpos := trHSq_re_pos H hH hne
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

omit [DecidableEq B] [Nonempty B] in
/-- For any two Hermitian matrices `H, ρ`, `(H * ρ).trace` is real (`im = 0`). -/
theorem phaseCoord_im_zero (H ρ : BusMat B) (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    (phaseCoord H ρ).im = 0 := by
  have hConj : star (phaseCoord H ρ) = phaseCoord H ρ := by
    change star ((H * ρ).trace) = (H * ρ).trace
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq, hρ.eq, Matrix.trace_mul_comm]
  have hIm := congrArg Complex.im hConj
  simp only [Complex.star_def, Complex.conj_im] at hIm
  linarith

omit [DecidableEq B] [Nonempty B] in
theorem phaseCoord_eq_ofReal_re (H ρ : BusMat B) (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    phaseCoord H ρ = ((phaseCoord H ρ).re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using phaseCoord_im_zero H ρ hH hρ

omit [DecidableEq B] [Nonempty B] in
theorem trHSq_eq_ofReal_re (H : BusMat B) (hH : H.IsHermitian) :
    trHSq H = ((trHSq H).re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using trHSq_im_zero H hH

omit [Nonempty B] in
/-- Trace of `H * Matrix.diagonal p` vanishes whenever `H` has zero diagonal. -/
theorem trace_mul_diagonal_zero (H : BusMat B) (hd : ∀ i, H i i = 0) (p : Label B → ℂ) :
    (H * Matrix.diagonal p).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [hd i]
  · intro j _ hji; simp [hji]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- **Exact Native-Kernel Remainder Membership:**
Subtracting `diag(p) + (t / tr(H^2)) • H` from `ρ` lands literally in `InQuantumShadowKernel`. -/
theorem sub_diag_add_phase_mem_kernel (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : BusMat B) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T
      (ρ - (Matrix.diagonal (diagVec ρ) + (phaseCoord H ρ / trHSq H) • H)) := by
  rw [hKern]
  refine ⟨?_, ?_⟩
  · intro i
    simp [diagVec, hd i]
  · have htrNe : trHSq H ≠ 0 := trHSq_ne_zero H hH hne
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      trace_mul_diagonal_zero H hd (diagVec ρ), zero_add, smul_eq_mul]
    change phaseCoord H ρ - (phaseCoord H ρ / trHSq H) * trHSq H = 0
    rw [div_mul_cancel₀ _ htrNe, sub_self]

theorem terminalMatter_add (ctx : QuantumContext B) (X Y : BusMat B) :
    terminalMatter ctx (X + Y) = terminalMatter ctx X + terminalMatter ctx Y := by
  have hK : ctx.ω.matrix ⊗ₖ (X + Y) = ctx.ω.matrix ⊗ₖ X + ctx.ω.matrix ⊗ₖ Y := by
    ext ⟨p₁, l₁⟩ ⟨p₂, l₂⟩
    simp [Matrix.kroneckerMap_apply, mul_add]
  rw [terminalMatter, hK, Matrix.mul_add, Matrix.add_mul]
  ext p q
  simp only [terminalMatter, partialTraceRight, Matrix.add_apply, Finset.sum_add_distrib]

theorem terminalMatter_smul (ctx : QuantumContext B) (c : ℂ) (X : BusMat B) :
    terminalMatter ctx (c • X) = c • terminalMatter ctx X := by
  have hK : ctx.ω.matrix ⊗ₖ (c • X) = c • (ctx.ω.matrix ⊗ₖ X) := by
    ext ⟨p₁, l₁⟩ ⟨p₂, l₂⟩
    simp [Matrix.kroneckerMap_apply, mul_left_comm]
  rw [terminalMatter, hK, Matrix.mul_smul, Matrix.smul_mul]
  ext p q
  simp only [terminalMatter, partialTraceRight, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem terminalMatter_sub (ctx : QuantumContext B) (X Y : BusMat B) :
    terminalMatter ctx (X - Y) = terminalMatter ctx X - terminalMatter ctx Y := by
  rw [sub_eq_add_neg, terminalMatter_add, ← neg_one_smul ℂ Y, terminalMatter_smul]
  simp [sub_eq_add_neg]

theorem terminalMatter_zero_of_kernel (ctx : QuantumContext B) (X : BusMat B)
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    terminalMatter ctx X = 0 :=
  (ctx.hAnn ctx.T ctx.hT_mem X hX).1

theorem terminalMatter_sum {ι : Type*} (ctx : QuantumContext B) (s : Finset ι)
    (f : ι → BusMat B) :
    terminalMatter ctx (∑ i ∈ s, f i) = ∑ i ∈ s, terminalMatter ctx (f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : (0 : BusMat B) = (0 : ℂ) • (0 : BusMat B) := by simp
    rw [h0, terminalMatter_smul, zero_smul]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, terminalMatter_add, ih]

theorem terminalMatter_diagonal_eq_sum (ctx : QuantumContext B) (p : Label B → ℂ) :
    terminalMatter ctx (Matrix.diagonal p) =
      ∑ i : Label B, p i • terminalMatter ctx (Matrix.single i i (1 : ℂ)) := by
  have hDiag : Matrix.diagonal p = ∑ i : Label B, p i • Matrix.single i i (1 : ℂ) := by
    ext r c
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul]
    by_cases hrc : r = c
    · subst hrc
      rw [if_pos rfl, Finset.sum_eq_single r]
      · simp
      · intro i _ hir; simp [hir]
      · intro h; exact (h (Finset.mem_univ r)).elim
    · rw [if_neg hrc]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hir : i = r
      · subst hir; simp [hrc]
      · simp [hir]
  rw [hDiag, terminalMatter_sum]
  refine Finset.sum_congr rfl fun i _ => terminalMatter_smul ctx (p i) _

/-- **EXACT NATIVE-KERNEL PROJECTION IDENTITY (`ROUTE-B2-R2-IGGI-NOCROSS-NATIVE-PHASE-ENDPOINT-DETERMINANT`):**
For EVERY strict-`H` context and EVERY bus matrix `ρ`, the terminal two-qubit matter state depends
ONLY on the diagonal vector `p = diagVec ρ` and the single scalar phase `t = phaseCoord H ρ`:
`Φ(ρ) = Φ(diag p) + (t / tr(H^2)) • Φ(H)`. -/
theorem terminalMatter_eq_diag_add_phase (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : BusMat B) :
    terminalMatter ctx ρ =
      terminalMatter ctx (Matrix.diagonal (diagVec ρ)) +
      (phaseCoord H ρ / trHSq H) • terminalMatter ctx H := by
  have hRem := sub_diag_add_phase_mem_kernel ctx H hH hd hne hKern ρ
  have hZero := terminalMatter_zero_of_kernel ctx _ hRem
  rw [terminalMatter_sub, terminalMatter_add, terminalMatter_smul] at hZero
  exact sub_eq_zero.mp hZero

/-! ## Section 2: Exact Bidirectional Sanpera–Tarrach–Vidal Scalar Determinant Criterion -/

/-- Shifted partial-transpose matrix `Φ(diag p)^{Γ_B} + (t / tr(H^2)) Φ(H)^{Γ_B} + δ I_4`. -/
def phaseDetMatrix (ctx : QuantumContext B) (H : BusMat B)
    (p : Label B → ℂ) (t : ℂ) (δ : ℝ) : Matter :=
  Classification.partialTranspose (terminalMatter ctx (Matrix.diagonal p)) +
    (t / trHSq H) • Classification.partialTranspose (terminalMatter ctx H) +
    ((δ : ℝ) : ℂ) • (1 : Matter)

/-- Scalar quartic determinant `F(p, t) := det(phaseDetMatrix ctx H p t δ)`. -/
def phaseDetF (ctx : QuantumContext B) (H : BusMat B)
    (p : Label B → ℂ) (t : ℂ) (δ : ℝ) : ℂ :=
  (phaseDetMatrix ctx H p t δ).det

theorem partialTranspose_add_matter (A B_m : Matter) :
    Classification.partialTranspose (A + B_m) =
      Classification.partialTranspose A + Classification.partialTranspose B_m := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Classification.partialTranspose]

theorem partialTranspose_smul_matter (c : ℂ) (A : Matter) :
    Classification.partialTranspose (c • A) = c • Classification.partialTranspose A := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Classification.partialTranspose]

theorem partialTranspose_sum_matter {ι : Type*} (s : Finset ι) (f : ι → Matter) :
    Classification.partialTranspose (∑ i ∈ s, f i) =
      ∑ i ∈ s, Classification.partialTranspose (f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Classification.partialTranspose]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, partialTranspose_add_matter, ih]

theorem partialTranspose_isHermitian_matter (M : Matter) (hM : M.IsHermitian) :
    (Classification.partialTranspose M).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.conjTranspose_apply, Classification.partialTranspose]
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq (a₁, b₂)) (a₂, b₁)

theorem phaseDetMatrix_eq_shifted_partialTranspose (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : BusMat B) (δ : ℝ) :
    phaseDetMatrix ctx H (diagVec ρ) (phaseCoord H ρ) δ =
      Classification.partialTranspose (terminalMatter ctx ρ) + ((δ : ℝ) : ℂ) • (1 : Matter) := by
  rw [terminalMatter_eq_diag_add_phase ctx H hH hd hne hKern ρ,
    partialTranspose_add_matter, partialTranspose_smul_matter]
  rfl

/-- **EXACT BIDIRECTIONAL SANPERA–TARRACH–VIDAL SCALAR DETERMINANT CRITERION:**
For EVERY PSD two-qubit matrix `M : Matter` and EVERY strictly positive shift `δ > 0`
(in particular `δ = 11 / 1000`!), the shifted partial transpose `M^{Γ_B} + δ I_4` is positive
semidefinite **IF AND ONLY IF** its scalar determinant has nonnegative real part (including exact
boundary equality `det = 0`!). -/
theorem shifted_pt_posSemidef_iff_det_nonneg (M : Matter) (hM : M.PosSemidef)
    (δ : ℝ) (hδ : 0 < δ) :
    (Classification.partialTranspose M + ((δ : ℝ) : ℂ) • (1 : Matter)).PosSemidef ↔
      0 ≤ ((Classification.partialTranspose M + ((δ : ℝ) : ℂ) • (1 : Matter)).det).re := by
  have hPt : (Classification.partialTranspose M).IsHermitian :=
    partialTranspose_isHermitian_matter M hM.isHermitian
  let U : Matter := hPt.eigenvectorUnitary
  let ev : Path → ℝ := hPt.eigenvalues
  have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hPt.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hPt.eigenvectorUnitary
  have hSpec : Classification.partialTranspose M =
      U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hPt.spectral_theorem
  have hShSpec : Classification.partialTranspose M + ((δ : ℝ) : ℂ) • (1 : Matter) =
      U * Matrix.diagonal (fun k => ((ev k + δ : ℝ) : ℂ)) * Uᴴ := by
    have hD : Matrix.diagonal (fun _ : Path => (δ : ℂ)) = ((δ : ℝ) : ℂ) • (1 : Matter) := by
      ext r c; by_cases h : r = c <;> simp [h]
    have hId : ((δ : ℝ) : ℂ) • (1 : Matter) =
        U * Matrix.diagonal (fun _ : Path => (δ : ℂ)) * Uᴴ := by
      rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUr]
    rw [hSpec, hId, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hDet : (Classification.partialTranspose M + ((δ : ℝ) : ℂ) • (1 : Matter)).det =
      ((∏ k : Path, (ev k + δ) : ℝ) : ℂ) := by
    rw [hShSpec, Matrix.det_mul, Matrix.det_mul, mul_comm (U.det), mul_assoc,
      ← Matrix.det_mul, hUr, Matrix.det_one, mul_one, Matrix.det_diagonal]
    push_cast
    rfl
  have hDetRe : ((Classification.partialTranspose M + ((δ : ℝ) : ℂ) • (1 : Matter)).det).re =
      ∏ k : Path, (ev k + δ) := by
    rw [hDet, Complex.ofReal_re]
  have hPosIff :
      (Classification.partialTranspose M + ((δ : ℝ) : ℂ) • (1 : Matter)).PosSemidef ↔
        ∀ k : Path, 0 ≤ ev k + δ := by
    rw [hShSpec]
    constructor
    · intro hPSD k
      have hDiag : (Matrix.diagonal (fun r : Path => ((ev r + δ : ℝ) : ℂ))).PosSemidef := by
        have hEq : Matrix.diagonal (fun r : Path => ((ev r + δ : ℝ) : ℂ)) =
            Uᴴ * (U * Matrix.diagonal (fun r : Path => ((ev r + δ : ℝ) : ℂ)) * Uᴴ) * U := by
          simp only [← Matrix.mul_assoc, hUl, Matrix.one_mul]
          rw [Matrix.mul_assoc, hUl, Matrix.mul_one]
        rw [hEq]
        exact hPSD.conjTranspose_mul_mul_same U
      have hQuad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hDiag).2 (Pi.single k (1 : ℂ))
      have hCalc : star (Pi.single k (1 : ℂ)) ⬝ᵥ
          (Matrix.diagonal (fun r : Path => ((ev r + δ : ℝ) : ℂ)) *ᵥ Pi.single k (1 : ℂ)) =
          ((ev k + δ : ℝ) : ℂ) := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hCalc] at hQuad
      exact (Complex.le_def.mp hQuad).1
    · intro hAll
      have hDiag : (Matrix.diagonal (fun r : Path => ((ev r + δ : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro r
        rw [Complex.le_def]
        exact ⟨by simpa using hAll r, by simp⟩
      have hEq : U * Matrix.diagonal (fun r : Path => ((ev r + δ : ℝ) : ℂ)) * Uᴴ =
          (Uᴴ)ᴴ * Matrix.diagonal (fun r : Path => ((ev r + δ : ℝ) : ℂ)) * Uᴴ := by
        rw [Matrix.conjTranspose_conjTranspose]
      rw [hEq]
      exact hDiag.conjTranspose_mul_mul_same Uᴴ
  rw [hPosIff, hDetRe]
  constructor
  · intro hAll
    exact Finset.prod_nonneg fun k _ => hAll k
  · intro hProdNonneg k₀
    by_contra hlt
    push_neg at hlt
    have hNeg0 : ev k₀ < 0 := by linarith
    have hOtherPos : ∀ q ∈ Finset.univ.erase k₀, 0 < ev q + δ := by
      intro q hq
      have hqk : q ≠ k₀ := (Finset.mem_erase.mp hq).1
      have hNonnegQ : 0 ≤ ev q := by
        by_contra hNegQ
        push_neg at hNegQ
        exact hqk (two_qubit_partialTranspose_at_most_one_neg_eigenvalue M hM hPt q k₀ hNegQ hNeg0)
      linarith
    have hProdRestPos : 0 < ∏ q ∈ Finset.univ.erase k₀, (ev q + δ) :=
      Finset.prod_pos hOtherPos
    have hProdEq : ∏ k : Path, (ev k + δ) =
        (ev k₀ + δ) * ∏ q ∈ Finset.univ.erase k₀, (ev q + δ) :=
      (Finset.mul_prod_erase Finset.univ (fun k => ev k + δ) (Finset.mem_univ k₀)).symm
    have hProdNeg : ∏ k : Path, (ev k + δ) < 0 := by
      rw [hProdEq]
      exact mul_neg_of_neg_of_pos hlt hProdRestPos
    linarith

/-- **Exact Bidirectional Equivalence on `terminalMatter ctx ρ.matrix` at Literal `δ = 11 / 1000`:** -/
theorem terminalMatter_shifted_pt_posSemidef_iff_phaseDetF_nonneg (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix) +
      ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef ↔
    0 ≤ (phaseDetF ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000)).re := by
  have hEq := phaseDetMatrix_eq_shifted_partialTranspose ctx H hH hd hne hKern ρ.matrix (11 / 1000)
  rw [phaseDetF, hEq]
  exact shifted_pt_posSemidef_iff_det_nonneg (terminalMatter ctx ρ.matrix)
    (terminalMatter_positive ctx ρ.positive) (11 / 1000) (by norm_num)

/-- **Direct Native `¬ GIE+` Return from the Scalar Determinant Criterion `0 ≤ F(p, t)`:**
Composes the exact Sanpera–Tarrach–Vidal equivalence with `ctx_not_gie_of_direct_rho_ppt_shift`
(`NoCrossSignedOrder.lean:1504`) at literal `11 / 1000`. -/
theorem ctx_not_gie_of_phaseDetF_nonneg
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (hF : 0 ≤ (phaseDetF ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000)).re) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hShift :
      (Classification.partialTranspose (terminalMatter ctx ρ.matrix) +
        (11 / 1000 : ℝ) • (1 : Matter)).PosSemidef := by
    rw [real_smul_eq_complex_smul]
    exact (terminalMatter_shifted_pt_posSemidef_iff_phaseDetF_nonneg ctx H hH hd hne hKern ρ).mpr hF
  exact ctx_not_gie_of_direct_rho_ppt_shift m ctx ρ hOut hShift

/-! ## Section 3: Phase-Interval Endpoint Convexity & Diagonal PSD Majorants (`diag(d) ± H ⪰ 0`) -/

/-- **Affinity / Convexity of `phaseDetMatrix` Along the Real Phase Interval `[t_min, t_max]`:**
If `t_min ≤ t ≤ t_max` and both endpoints `phaseDetMatrix ctx H p t_min δ` and
`phaseDetMatrix ctx H p t_max δ` are PSD, then `phaseDetMatrix ctx H p t δ` is PSD! -/
theorem phaseDetMatrix_convex_in_t (ctx : QuantumContext B) (H : BusMat B)
    (p : Label B → ℂ) (δ t_min t t_max : ℝ)
    (hlo : t_min ≤ t) (hhi : t ≤ t_max)
    (hMin : (phaseDetMatrix ctx H p (t_min : ℂ) δ).PosSemidef)
    (hMax : (phaseDetMatrix ctx H p (t_max : ℂ) δ).PosSemidef) :
    (phaseDetMatrix ctx H p (t : ℂ) δ).PosSemidef := by
  by_cases hEq : t_min = t_max
  · have ht : t = t_min := le_antisymm (hEq ▸ hhi) hlo
    simpa [ht] using hMin
  · have hPos : 0 < t_max - t_min := sub_pos.mpr (lt_of_le_of_ne (hlo.trans hhi) hEq)
    let lam : ℝ := (t - t_min) / (t_max - t_min)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hlo) hPos.le
    have hlam1 : 0 ≤ 1 - lam := by
      have hle : lam ≤ 1 := (div_le_one hPos).mpr (by linarith)
      linarith
    have hComb : ((1 - lam : ℝ) : ℂ) • phaseDetMatrix ctx H p (t_min : ℂ) δ +
        ((lam : ℝ) : ℂ) • phaseDetMatrix ctx H p (t_max : ℂ) δ =
        phaseDetMatrix ctx H p (t : ℂ) δ := by
      have hScalar : ((1 - lam : ℝ) : ℂ) + ((lam : ℝ) : ℂ) = 1 := by
        push_cast; ring
      have hT : ((1 - lam : ℝ) : ℂ) * (t_min : ℂ) + ((lam : ℝ) : ℂ) * (t_max : ℂ) = (t : ℂ) := by
        have hReal : (1 - lam) * t_min + lam * t_max = t := by
          dsimp [lam]
          field_simp [hPos.ne']
          ring
        exact_mod_cast hReal
      simp only [phaseDetMatrix, smul_add, smul_smul]
      have h1 :
          (((1 - lam : ℝ) : ℂ) • Classification.partialTranspose (terminalMatter ctx (Matrix.diagonal p)) +
            (((1 - lam : ℝ) : ℂ) * ((t_min : ℂ) / trHSq H)) • Classification.partialTranspose (terminalMatter ctx H) +
            (((1 - lam : ℝ) : ℂ) * ((δ : ℝ) : ℂ)) • (1 : Matter)) +
          (((lam : ℝ) : ℂ) • Classification.partialTranspose (terminalMatter ctx (Matrix.diagonal p)) +
            (((lam : ℝ) : ℂ) * ((t_max : ℂ) / trHSq H)) • Classification.partialTranspose (terminalMatter ctx H) +
            (((lam : ℝ) : ℂ) * ((δ : ℝ) : ℂ)) • (1 : Matter)) =
          (((1 - lam : ℝ) : ℂ) + ((lam : ℝ) : ℂ)) • Classification.partialTranspose (terminalMatter ctx (Matrix.diagonal p)) +
          ((((1 - lam : ℝ) : ℂ) * (t_min : ℂ) + ((lam : ℝ) : ℂ) * (t_max : ℂ)) / trHSq H) •
            Classification.partialTranspose (terminalMatter ctx H) +
          ((((1 - lam : ℝ) : ℂ) + ((lam : ℝ) : ℂ)) * ((δ : ℝ) : ℂ)) • (1 : Matter) := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [h1, hScalar, hT, one_smul, one_mul]
    rw [← hComb]
    have h1 : (((1 - lam : ℝ) : ℂ) • phaseDetMatrix ctx H p (t_min : ℂ) δ).PosSemidef := by
      rw [← real_smul_eq_complex_smul]
      exact hMin.smul hlam1
    have h2 : (((lam : ℝ) : ℂ) • phaseDetMatrix ctx H p (t_max : ℂ) δ).PosSemidef := by
      rw [← real_smul_eq_complex_smul]
      exact hMax.smul hlam0
    exact h1.add h2

/-- **Certified Primal-Endpoint Scalar Determinant Return:**
If `X_min, X_max : Density (Label B)` share the diagonal `p = diagVec ρ.matrix`, bracket the
reached phase `(H * X_min).trace.re ≤ (H * ρ).trace.re ≤ (H * X_max).trace.re`, and both satisfy
`0 ≤ F(p, t_min)` and `0 ≤ F(p, t_max)` at `δ = 11 / 1000`, then `¬ GIE+` holds! -/
theorem ctx_not_gie_of_phase_endpoints_nonneg
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ X_min X_max : Density (Label B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (hDiagMin : diagVec X_min.matrix = diagVec ρ.matrix)
    (hDiagMax : diagVec X_max.matrix = diagVec ρ.matrix)
    (hLo : (phaseCoord H X_min.matrix).re ≤ (phaseCoord H ρ.matrix).re)
    (hHi : (phaseCoord H ρ.matrix).re ≤ (phaseCoord H X_max.matrix).re)
    (hFmin : 0 ≤ (phaseDetF ctx H (diagVec ρ.matrix) (phaseCoord H X_min.matrix) (11 / 1000)).re)
    (hFmax : 0 ≤ (phaseDetF ctx H (diagVec ρ.matrix) (phaseCoord H X_max.matrix) (11 / 1000)).re) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hMinPSD : (phaseDetMatrix ctx H (diagVec ρ.matrix)
      ((phaseCoord H X_min.matrix).re : ℂ) (11 / 1000)).PosSemidef := by
    rw [← phaseCoord_eq_ofReal_re H X_min.matrix hH X_min.positive.isHermitian, ← hDiagMin,
      phaseDetMatrix_eq_shifted_partialTranspose ctx H hH hd hne hKern X_min.matrix (11 / 1000)]
    rw [terminalMatter_shifted_pt_posSemidef_iff_phaseDetF_nonneg ctx H hH hd hne hKern X_min]
    simpa [hDiagMin] using hFmin
  have hMaxPSD : (phaseDetMatrix ctx H (diagVec ρ.matrix)
      ((phaseCoord H X_max.matrix).re : ℂ) (11 / 1000)).PosSemidef := by
    rw [← phaseCoord_eq_ofReal_re H X_max.matrix hH X_max.positive.isHermitian, ← hDiagMax,
      phaseDetMatrix_eq_shifted_partialTranspose ctx H hH hd hne hKern X_max.matrix (11 / 1000)]
    rw [terminalMatter_shifted_pt_posSemidef_iff_phaseDetF_nonneg ctx H hH hd hne hKern X_max]
    simpa [hDiagMax] using hFmax
  have hMidPSD := phaseDetMatrix_convex_in_t ctx H (diagVec ρ.matrix) (11 / 1000)
    (phaseCoord H X_min.matrix).re (phaseCoord H ρ.matrix).re (phaseCoord H X_max.matrix).re
    hLo hHi hMinPSD hMaxPSD
  rw [← phaseCoord_eq_ofReal_re H ρ.matrix hH ρ.positive.isHermitian,
    phaseDetMatrix_eq_shifted_partialTranspose ctx H hH hd hne hKern ρ.matrix (11 / 1000)] at hMidPSD
  rw [← real_smul_eq_complex_smul] at hMidPSD
  exact ctx_not_gie_of_direct_rho_ppt_shift m ctx ρ hOut hMidPSD

/-- Hilbert–Schmidt inner product of two PSD matrices has nonnegative real part. -/
theorem trace_mul_posSemidef_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B_m : CMatrix ι ι) (hA : A.PosSemidef) (hB : B_m.PosSemidef) :
    0 ≤ (A * B_m).trace.re := by
  let hBh := hB.isHermitian
  let U : CMatrix ι ι := hBh.eigenvectorUnitary
  let ev : ι → ℝ := hBh.eigenvalues
  have hSpec : B_m = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hBh.spectral_theorem
  have hEvNN : ∀ k : ι, 0 ≤ ev k := fun k => hB.eigenvalues_nonneg k
  have hTr : (A * B_m).trace =
      ∑ k : ι, (ev k : ℂ) * (star (fun i => U i k) ⬝ᵥ (A *ᵥ (fun i => U i k))) := by
    have hCyc : (A * B_m).trace = ((Uᴴ * A * U) * Matrix.diagonal (fun k => (ev k : ℂ))).trace := by
      calc
        (A * B_m).trace = (A * ((U * Matrix.diagonal (fun k => (ev k : ℂ))) * Uᴴ)).trace := by
          rw [hSpec]
        _ = ((A * (U * Matrix.diagonal (fun k => (ev k : ℂ)))) * Uᴴ).trace := by
          simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (A * (U * Matrix.diagonal (fun k => (ev k : ℂ))))).trace :=
          Matrix.trace_mul_comm _ Uᴴ
        _ = ((Uᴴ * A * U) * Matrix.diagonal (fun k => (ev k : ℂ))).trace := by
          simp only [Matrix.mul_assoc]
    rw [hCyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [ite_true]
      rw [mul_comm, Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
    · intro l _ hlk; simp [hlk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  rw [hTr, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  have hQuad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (fun i => U i k)
  have hQuadRe : 0 ≤ (star (fun i => U i k) ⬝ᵥ (A *ᵥ (fun i => U i k))).re :=
    (Complex.le_def.mp hQuad).1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hEvNN k) hQuadRe

omit [Nonempty B] in
/-- **Exact Diagonal-PSD-Majorant Phase Bound (`diag(d) ± H ⪰ 0`):**
For ANY real diagonal majorant `d : Label B → ℝ` satisfying `diag(d) - H ⪰ 0` AND `diag(d) + H ⪰ 0`,
every density `ρ : Density (Label B)` satisfies the exact phase interval bound
`|(H * ρ.matrix).trace.re| ≤ ∑ i, d i * (ρ.matrix i i).re`! -/
theorem phaseCoord_abs_le_of_diag_majorant
    (H : BusMat B) (d : Label B → ℝ)
    (hSub : (Matrix.diagonal (fun i => (d i : ℂ)) - H).PosSemidef)
    (hAdd : (Matrix.diagonal (fun i => (d i : ℂ)) + H).PosSemidef)
    (ρ : Density (Label B)) :
    |(phaseCoord H ρ.matrix).re| ≤ ∑ i : Label B, d i * (ρ.matrix i i).re := by
  let D : BusMat B := Matrix.diagonal (fun i => (d i : ℂ))
  have hTrD : (D * ρ.matrix).trace.re = ∑ i : Label B, d i * (ρ.matrix i i).re := by
    simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have h1 : 0 ≤ ((D - H) * ρ.matrix).trace.re :=
    trace_mul_posSemidef_re_nonneg (D - H) ρ.matrix hSub ρ.positive
  have h2 : 0 ≤ ((D + H) * ρ.matrix).trace.re :=
    trace_mul_posSemidef_re_nonneg (D + H) ρ.matrix hAdd ρ.positive
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, hTrD] at h1
  rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, hTrD] at h2
  change |(H * ρ.matrix).trace.re| ≤ ∑ i : Label B, d i * (ρ.matrix i i).re
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ## Section 4: Five Unconditional Subfamily Closures (ZERO `hFaceExit`!) & Clean Master Consumer -/

/-- Helper: diagonal entries of any PSD matrix are real and nonnegative. -/
theorem posSemidef_diag_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : CMatrix ι ι) (hρ : ρ.PosSemidef) (i : ι) :
    0 ≤ (ρ i i).re ∧ (ρ i i).im = 0 := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 (Pi.single i (1 : ℂ))
  have hEq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (ρ *ᵥ Pi.single i (1 : ℂ)) = ρ i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hEq] at h
  exact ⟨(Complex.le_def.mp h).1, (Complex.le_def.mp h).2.symm⟩

omit [Nonempty B] in
/-- Helper: single diagonal basis matrix `E_{ii}` is PSD. -/
theorem single_diag_posSemidef (i : Label B) :
    (Matrix.single i i (1 : ℂ) : BusMat B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
  · have hEq : star x ⬝ᵥ ((Matrix.single i i (1 : ℂ) : BusMat B) *ᵥ x) =
        (Complex.normSq (x i) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.single_apply, Pi.star_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp [mul_comm, Complex.mul_conj]
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · intro j _ hji
        have h0 : ∑ k : Label B, (if i = j ∧ i = k then (1 : ℂ) else 0) * x k = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [Ne.symm hji]
        rw [h0, mul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hEq, Complex.le_def]
    exact ⟨by simpa using Complex.normSq_nonneg (x i), by simp⟩

/-- **UNCONDITIONAL SUBFAMILY A (ZERO `hFaceExit`!) — Zero Phase Response (`Φ(H)^{Γ_B} = 0`):**
Whenever `Classification.partialTranspose (terminalMatter ctx H) = 0` (in particular whenever
`terminalMatter ctx H = 0`, covering ALL `EUREKA` `<T, D>`-saturated survivors across arbitrary
finite nonempty `B`!) AND every diagonal basis output `Φ(E_{ii})` satisfies `0 ≤ F(e_i, 0)` at
`11 / 1000`, proves `¬ GIE+` UNCONDITIONALLY for EVERY `ρ : Density (Label B)`! -/
theorem ctx_not_gie_of_zero_phase_response
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (hZeroPhase : Classification.partialTranspose (terminalMatter ctx H) = 0)
    (hDiagDet : ∀ i : Label B,
      0 ≤ (phaseDetF ctx H (fun j => if j = i then (1 : ℂ) else 0) 0 (11 / 1000)).re) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hEachPSD (i : Label B) :
      (Classification.partialTranspose (terminalMatter ctx (Matrix.single i i (1 : ℂ))) +
        ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
    have hMatEq :
        phaseDetMatrix ctx H (fun j => if j = i then (1 : ℂ) else 0) 0 (11 / 1000) =
          Classification.partialTranspose (terminalMatter ctx (Matrix.single i i (1 : ℂ))) +
          ((11 / 1000 : ℝ) : ℂ) • (1 : Matter) := by
      have hD : Matrix.diagonal (fun j : Label B => if j = i then (1 : ℂ) else 0) =
          Matrix.single i i (1 : ℂ) := by
        ext a b
        simp only [Matrix.diagonal_apply, Matrix.single_apply]
        by_cases ha : a = i <;> by_cases hb : b = i
        · subst ha; subst hb; simp
        · subst ha; simp [Ne.symm hb]
        · subst hb; simp [ha, Ne.symm ha]
        · by_cases hab : a = b
          · subst hab; simp [ha, Ne.symm ha]
          · simp [hab, Ne.symm ha]
      simp [phaseDetMatrix, hD]
    have hDet := hDiagDet i
    rw [phaseDetF, hMatEq] at hDet
    exact (shifted_pt_posSemidef_iff_det_nonneg
      (terminalMatter ctx (Matrix.single i i (1 : ℂ)))
      (terminalMatter_positive ctx (single_diag_posSemidef i))
      (11 / 1000) (by norm_num)).mpr hDet
  have hSumOne : ∑ i : Label B, ((ρ.matrix i i).re : ℂ) = 1 := by
    have hTr := ρ.trace_one
    rw [Matrix.trace] at hTr
    have hEq : ∑ i : Label B, ((ρ.matrix i i).re : ℂ) = ∑ i : Label B, ρ.matrix i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      apply Complex.ext
      · simp
      · simpa using (posSemidef_diag_nonneg ρ.matrix ρ.positive i).2.symm
    simpa [Matrix.diag_apply] using hEq.trans hTr
  have hDecomp :
      Classification.partialTranspose (terminalMatter ctx ρ.matrix) +
        ((11 / 1000 : ℝ) : ℂ) • (1 : Matter) =
      ∑ i : Label B, ((ρ.matrix i i).re : ℂ) •
        (Classification.partialTranspose (terminalMatter ctx (Matrix.single i i (1 : ℂ))) +
          ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)) := by
    rw [terminalMatter_eq_diag_add_phase ctx H hH hd hne hKern ρ.matrix,
      partialTranspose_add_matter, partialTranspose_smul_matter, hZeroPhase, smul_zero, add_zero,
      terminalMatter_diagonal_eq_sum, partialTranspose_sum_matter]
    simp_rw [partialTranspose_smul_matter, smul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      apply Complex.ext
      · simp [diagVec]
      · simpa [diagVec] using (posSemidef_diag_nonneg ρ.matrix ρ.positive i).2
    · rw [← Finset.sum_smul, hSumOne, one_smul]
  have hShift :
      (Classification.partialTranspose (terminalMatter ctx ρ.matrix) +
        (11 / 1000 : ℝ) • (1 : Matter)).PosSemidef := by
    rw [real_smul_eq_complex_smul, hDecomp]
    refine posSemidef_finset_sum Finset.univ _ fun i _ => ?_
    rw [← real_smul_eq_complex_smul]
    exact (hEachPSD i).smul (posSemidef_diag_nonneg ρ.matrix ρ.positive i).1
  exact ctx_not_gie_of_direct_rho_ppt_shift m ctx ρ hOut hShift

/-- Helper: every compressed population effect `D_k(T)` is PSD whenever `ω` is PSD. -/
theorem compressedEffect_posSemidef (ctx : QuantumContext B) (k : Label B) :
    (compressedEffect ctx.ω.matrix ctx.T k).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨compressedEffect_isHermitian ctx.ω.matrix ctx.ω.positive.isHermitian ctx.T k, fun x => ?_⟩
  have hRank1 : (Matrix.vecMulVec x (star x) : BusMat B).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun y => ?_⟩
    · rw [Matrix.IsHermitian]
      ext a b
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    · have hEq : star y ⬝ᵥ (Matrix.vecMulVec x (star x) *ᵥ y) =
          (Complex.normSq (star x ⬝ᵥ y) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          Complex.star_def]
        have h1 : ∑ a : Label B, (starRingEnd ℂ) (y a) * ∑ b : Label B, x a * (starRingEnd ℂ) (x b) * y b =
            (∑ a : Label B, (starRingEnd ℂ) (y a) * x a) *
              (∑ b : Label B, (starRingEnd ℂ) (x b) * y b) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [h1]
        have hConj : ∑ a : Label B, (starRingEnd ℂ) (y a) * x a =
            (starRingEnd ℂ) (∑ b : Label B, (starRingEnd ℂ) (x b) * y b) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun a _ => by simp [mul_comm]
        rw [hConj, mul_comm, Complex.mul_conj]
      rw [hEq, Complex.le_def]
      exact ⟨by simpa using Complex.normSq_nonneg (star x ⬝ᵥ y), by simp⟩
  have hQuad : star x ⬝ᵥ (compressedEffect ctx.ω.matrix ctx.T k *ᵥ x) =
      (compressedEffect ctx.ω.matrix ctx.T k * Matrix.vecMulVec x (star x)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hQuad, compressedEffect_trace_duality]
  have hProdPSD : (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec x (star x)) * ctx.Tᴴ).PosSemidef := by
    have hK : (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec x (star x)).PosSemidef :=
      ctx.ω.positive.kronecker hRank1
    have hEq : ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec x (star x)) * ctx.Tᴴ =
        (ctx.Tᴴ)ᴴ * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec x (star x)) * ctx.Tᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
    rw [hEq]
    exact hK.conjTranspose_mul_mul_same ctx.Tᴴ
  have hProjPSD : ((1 : Matter) ⊗ₖ (Matrix.single k k (1 : ℂ) : BusMat B)).PosSemidef :=
    Matrix.PosSemidef.one.kronecker (single_diag_posSemidef k)
  have hIm : (((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
      (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec x (star x)) * ctx.Tᴴ)).trace.im = 0 := by
    have hConj : star ((((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
        (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec x (star x)) * ctx.Tᴴ)).trace) =
        (((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
        (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec x (star x)) * ctx.Tᴴ)).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hProjPSD.isHermitian.eq,
        hProdPSD.isHermitian.eq, Matrix.trace_mul_comm]
    have hI := congrArg Complex.im hConj
    simp only [Complex.star_def, Complex.conj_im] at hI
    linarith
  have hRe := trace_mul_posSemidef_re_nonneg _ _ hProjPSD hProdPSD
  rw [Complex.le_def]
  exact ⟨hRe, hIm.symm⟩

/-- Helper: sum of all compressed effects equals `1` (completeness of native population POVM). -/
theorem sum_compressedEffect_eq_one (ctx : QuantumContext B) :
    ∑ k : Label B, compressedEffect ctx.ω.matrix ctx.T k = 1 := by
  ext a b
  simp only [Matrix.sum_apply, compressedEffect, Matrix.one_apply]
  have hSwap :
      ∑ k : Label B, ∑ p : Path, ∑ q : Path,
        ctx.ω.matrix p q *
          (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T) (q, a) (p, b) =
      ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
        (ctx.Tᴴ * (∑ k : Label B, ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ))) * ctx.T) (q, a) (p, b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  rw [hSwap]
  have hSumProj : ∑ k : Label B, ((1 : Matter) ⊗ₖ (Matrix.single k k (1 : ℂ) : BusMat B)) = 1 := by
    ext ⟨p₁, l₁⟩ ⟨p₂, l₂⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases hl : l₁ = l₂
    · subst hl
      rw [Finset.sum_eq_single l₁]
      · by_cases hp : p₁ = p₂ <;> simp [hp]
      · intro k _ hkl; simp [hkl]
      · intro h; exact (h (Finset.mem_univ l₁)).elim
    · have hnePair : (p₁, l₁) ≠ (p₂, l₂) := fun h => hl (congrArg Prod.snd h)
      rw [if_neg hnePair]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkl : k = l₁
      · subst hkl; simp [hl]
      · simp [hkl]
  rw [hSumProj, Matrix.mul_one, (ctx.hG_unit ctx.T ctx.hT_mem).1]
  have hTr : ∑ p : Path, ctx.ω.matrix p p = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply] using ctx.ω.trace_one
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    have hInner (p : Path) :
        ∑ q : Path, ctx.ω.matrix p q * (1 : Gate B) (q, a) (p, a) = ctx.ω.matrix p p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp]
      · intro h; exact (h (Finset.mem_univ p)).elim
    simp_rw [hInner]
    exact hTr
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    have hne : (q, a) ≠ (p, b) := fun h => hab (congrArg Prod.snd h)
    simp [hne]

/-- Helper: if a PSD matrix has zero `i`-th diagonal entry, its entire `i`-th row and column vanish. -/
theorem posSemidef_entry_zero_of_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) (hA : A.PosSemidef) (i : ι) (hi : A i i = 0) :
    (∀ j, A i j = 0) ∧ (∀ j, A j i = 0) := by
  have hAji_fn (j : ι) : A j i = star (A i j) := by
    have h := congrFun (congrFun hA.isHermitian.eq i) j
    have hs := congrArg star h
    simpa [Matrix.conjTranspose_apply] using hs
  have hRow (j : ι) : A i j = 0 := by
    by_contra hne
    let c : ℂ := A i j
    have hAji : A j i = star (A i j) := hAji_fn j
    have hNormPos : 0 < Complex.normSq (A i j) := Complex.normSq_pos.mpr hne
    have hAjjNN : 0 ≤ (A j j).re := (posSemidef_diag_nonneg A hA j).1
    let t : ℝ := ((A j j).re + 1) / (2 * Complex.normSq (A i j)) + 1
    let x : ι → ℂ := fun k => (if k = i then (-(t : ℂ)) * c else 0) + (if k = j then 1 else 0)
    have hQuad : 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
      have h := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x)).1
      simpa using h
    have hCalc : (star x ⬝ᵥ (A *ᵥ x)).re =
        (A j j).re - 2 * t * Complex.normSq (A i j) := by
      have hEval : star x ⬝ᵥ (A *ᵥ x) =
          A j j - ((2 * t : ℝ) : ℂ) * (Complex.normSq (A i j) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, x]
        have hMul (r : ι) :
            ∑ l : ι, A r l * ((if l = i then -(t : ℂ) * c else 0) + (if l = j then 1 else 0)) =
            A r i * (-(t : ℂ) * c) + A r j := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single i]
            · simp
            · intro l _ hli; simp [hli]
            · intro h; exact (h (Finset.mem_univ i)).elim
          · rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hlj; simp [hlj]
            · intro h; exact (h (Finset.mem_univ j)).elim
        simp_rw [hMul, star_add, add_mul, Finset.sum_add_distrib]
        have hS1 :
            ∑ r : ι, star (if r = i then -(t : ℂ) * c else 0) * (A r i * (-(t : ℂ) * c) + A r j) =
            star (-(t : ℂ) * c) * (A i i * (-(t : ℂ) * c) + A i j) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro r _ hri; simp [hri]
          · intro h; exact (h (Finset.mem_univ i)).elim
        have hS2 :
            ∑ r : ι, star (if r = j then (1 : ℂ) else 0) * (A r i * (-(t : ℂ) * c) + A r j) =
            A j i * (-(t : ℂ) * c) + A j j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro r _ hrj; simp [hrj]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hS1, hS2, hi, zero_mul, zero_add, hAji]
        simp only [c, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal]
        have hN : (starRingEnd ℂ) (A i j) * A i j = (Complex.normSq (A i j) : ℂ) := by
          rw [mul_comm, Complex.mul_conj]
        push_cast
        linear_combination -(2 * (t : ℂ)) * hN
      rw [hEval]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hCalc] at hQuad
    have hNeg : (A j j).re - 2 * t * Complex.normSq (A i j) < 0 := by
      dsimp [t]
      have h2pos : 0 < 2 * Complex.normSq (A i j) := by linarith
      have hMul : 2 * (((A j j).re + 1) / (2 * Complex.normSq (A i j)) + 1) * Complex.normSq (A i j) =
          ((A j j).re + 1) + 2 * Complex.normSq (A i j) := by
        field_simp [h2pos.ne']
      linarith
    linarith
  refine ⟨hRow, fun j => ?_⟩
  rw [hAji_fn j, hRow j, star_zero]

/-- **UNCONDITIONAL SUBFAMILY B (ZERO `hFaceExit`!) — Order-Pure Compressed Effects Exclusion (`False`!):**
If every compressed population effect `D_k(T)` is supported in a single physical order sector
(in particular for EVERY order-preserving terminal `T`, generalizing Codex's Instances 7 & 8!),
then `orderProj 0, orderProj 1 ∈ span{D_k(T)}`, forcing `finrank(ker) ≥ N² - N > N² - (N + 1)`
and proving **`False` UNCONDITIONALLY**! -/
theorem ctx_strict_H_false_of_orderPure_effects (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hPure : ∀ k : Label B,
      (∀ i : Label B, i.1 = 1 → compressedEffect ctx.ω.matrix ctx.T k i i = 0) ∨
      (∀ i : Label B, i.1 = 0 → compressedEffect ctx.ω.matrix ctx.T k i i = 0)) :
    False := by
  let S₀ : Finset (Label B) :=
    Finset.univ.filter fun k => ∀ i : Label B, i.1 = 1 → compressedEffect ctx.ω.matrix ctx.T k i i = 0
  let S₁ : Finset (Label B) := S₀ᶜ
  have hS0Zero : ∀ k ∈ S₀, ∀ i j : Label B, (i.1 = 1 ∨ j.1 = 1) →
      compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
    intro k hk i j hij
    have hDiag := (Finset.mem_filter.mp hk).2
    have hPSD := compressedEffect_posSemidef ctx k
    rcases hij with hi | hj
    · exact (posSemidef_entry_zero_of_diag_zero _ hPSD i (hDiag i hi)).1 j
    · exact (posSemidef_entry_zero_of_diag_zero _ hPSD j (hDiag j hj)).2 i
  have hS1Zero : ∀ k ∈ S₁, ∀ i j : Label B, (i.1 = 0 ∨ j.1 = 0) →
      compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
    intro k hk i j hij
    have hNotS0 : k ∉ S₀ := Finset.mem_compl.mp hk
    have hDiag0 : ∀ l : Label B, l.1 = 0 → compressedEffect ctx.ω.matrix ctx.T k l l = 0 := by
      rcases hPure k with h1 | h0
      · exact False.elim (hNotS0 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩))
      · exact h0
    have hPSD := compressedEffect_posSemidef ctx k
    rcases hij with hi | hj
    · exact (posSemidef_entry_zero_of_diag_zero _ hPSD i (hDiag0 i hi)).1 j
    · exact (posSemidef_entry_zero_of_diag_zero _ hPSD j (hDiag0 j hj)).2 i
  have hSumSplit :
      (∑ k ∈ S₀, compressedEffect ctx.ω.matrix ctx.T k) +
      (∑ k ∈ S₁, compressedEffect ctx.ω.matrix ctx.T k) = 1 := by
    rw [Finset.sum_add_sum_compl S₀, sum_compressedEffect_eq_one ctx]
  have hP0Eq : orderProj (B := B) 0 = ∑ k ∈ S₀, compressedEffect ctx.ω.matrix ctx.T k := by
    ext ⟨qi, bi⟩ j
    have hEntry := congrFun (congrFun hSumSplit (qi, bi)) j
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.one_apply] at hEntry
    fin_cases qi
    · have hEntry0 : (∑ k ∈ S₀, compressedEffect ctx.ω.matrix ctx.T k (0, bi) j) +
          (∑ k ∈ S₁, compressedEffect ctx.ω.matrix ctx.T k (0, bi) j) =
          if (0, bi) = j then (1 : ℂ) else 0 := hEntry
      have hS1 : ∑ k ∈ S₁, compressedEffect ctx.ω.matrix ctx.T k (0, bi) j = 0 :=
        Finset.sum_eq_zero fun k hk => hS1Zero k hk (0, bi) j (Or.inl rfl)
      rw [hS1, add_zero] at hEntry0
      change orderProj (B := B) 0 (0, bi) j =
        (∑ k ∈ S₀, compressedEffect ctx.ω.matrix ctx.T k) (0, bi) j
      simp only [orderProj, Matrix.diagonal_apply, Matrix.sum_apply]
      rw [hEntry0]
      by_cases hij : (0, bi) = j <;> simp [hij]
    · have hS0 : ∑ k ∈ S₀, compressedEffect ctx.ω.matrix ctx.T k (1, bi) j = 0 :=
        Finset.sum_eq_zero fun k hk => hS0Zero k hk (1, bi) j (Or.inl rfl)
      change orderProj (B := B) 0 (1, bi) j =
        (∑ k ∈ S₀, compressedEffect ctx.ω.matrix ctx.T k) (1, bi) j
      simp only [orderProj, Matrix.diagonal_apply, Matrix.sum_apply, hS0]
      simp
  have hP1Eq : orderProj (B := B) 1 = ∑ k ∈ S₁, compressedEffect ctx.ω.matrix ctx.T k := by
    have hP01 : orderProj (B := B) 0 + orderProj (B := B) 1 = 1 := by
      ext ⟨qi, bi⟩ j
      simp only [Matrix.add_apply, orderProj, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : (qi, bi) = j
      · subst hij
        fin_cases qi <;> simp
      · simp [hij]
    have h1 := hSumSplit
    rw [← hP0Eq] at h1
    exact add_left_cancel (hP01.trans h1.symm)
  let L : BusMat B →ₗ[ℂ] (Label B → ℂ) :=
    { toFun := fun X k => (compressedEffect ctx.ω.matrix ctx.T k * X).trace
      map_add' := fun X Y => by
        ext k; simp [Matrix.mul_add]
      map_smul' := fun c X => by
        ext k; simp }
  let LH : BusMat B →ₗ[ℂ] ((Label B → ℂ) × ℂ) :=
    { toFun := fun X => (diagVec X, phaseCoord H X)
      map_add' := fun X Y => by
        ext
        · simp [diagVec]
        · simp [phaseCoord, Matrix.mul_add]
      map_smul' := fun c X => by
        ext
        · simp [diagVec]
        · simp [phaseCoord] }
  have hKerEq : LinearMap.ker L = LinearMap.ker LH := by
    ext X
    simp only [LinearMap.mem_ker, L, LH, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero]
    constructor
    · intro hL
      have hEach : ∀ k, (compressedEffect ctx.ω.matrix ctx.T k * X).trace = 0 :=
        fun k => congrFun hL k
      have hOrd : ∀ c : Qubit, (orderProj (B := B) c * X).trace = 0 := by
        intro c
        fin_cases c
        · change (orderProj (B := B) 0 * X).trace = 0
          rw [hP0Eq, Matrix.sum_mul, Matrix.trace_sum]
          exact Finset.sum_eq_zero fun k _ => hEach k
        · change (orderProj (B := B) 1 * X).trace = 0
          rw [hP1Eq, Matrix.sum_mul, Matrix.trace_sum]
          exact Finset.sum_eq_zero fun k _ => hEach k
      have hMem : InQuantumShadowKernel ctx.ω.matrix ctx.T X := ⟨hEach, hOrd⟩
      have hOut := (hKern X).mp hMem
      exact ⟨funext hOut.1, hOut.2⟩
    · intro hLH
      have hMem : InQuantumShadowKernel ctx.ω.matrix ctx.T X :=
        (hKern X).mpr ⟨fun i => congrFun hLH.1 i, hLH.2⟩
      exact funext hMem.1
  have hLHSurj : Function.Surjective LH := by
    intro ⟨v, c⟩
    refine ⟨Matrix.diagonal v + (c / trHSq H) • H, ?_⟩
    have htrNe : trHSq H ≠ 0 := trHSq_ne_zero H hH hne
    ext
    · simp [LH, diagVec, hd]
    · simp only [LH, LinearMap.coe_mk, AddHom.coe_mk, phaseCoord, Matrix.mul_add, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, trace_mul_diagonal_zero H hd v, zero_add, smul_eq_mul]
      exact div_mul_cancel₀ c htrNe
  have hRN_L := LinearMap.finrank_range_add_finrank_ker L
  have hRN_LH := LinearMap.finrank_range_add_finrank_ker LH
  have hRange_L : Module.finrank ℂ (LinearMap.range L) ≤ Fintype.card (Label B) := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range L)
  have hRange_LH : Module.finrank ℂ (LinearMap.range LH) = Fintype.card (Label B) + 1 := by
    rw [LinearMap.range_eq_top.mpr hLHSurj, finrank_top, Module.finrank_prod,
      Module.finrank_pi, Module.finrank_self]
  rw [hKerEq] at hRN_L
  omega

/-- **Corollary (Subfamily B'): Order-Preserving Terminal Exclusion (`False`!):**
Every terminal `ctx.T` preserving physical order (`∀ k i, k.1 ≠ i.1 → matterBlock ctx.T k i = 0`)
has order-pure compressed effects and hence unconditionally contradicts strict `H` (`False`)! -/
theorem ctx_strict_H_false_of_orderPreserving (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hOrdPres : ∀ k i : Label B, k.1 ≠ i.1 → matterBlock ctx.T k i = 0) :
    False := by
  refine ctx_strict_H_false_of_orderPure_effects ctx H hH hd hne hKern fun ⟨qk, bk⟩ => ?_
  have hDiagZero (i : Label B) (hneki : qk ≠ i.1) :
      compressedEffect ctx.ω.matrix ctx.T (qk, bk) i i = 0 := by
    have hBlk := hOrdPres (qk, bk) i hneki
    have hT0 : ∀ p q : Path, ctx.T (p, (qk, bk)) (q, i) = 0 := fun p q =>
      congrFun (congrFun hBlk p) q
    simp only [compressedEffect, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    have hInner :
        ∑ x : Whole (Label B),
          (∑ y : Whole (Label B), star (ctx.T y (q, i)) *
            ((if y.1 = x.1 then (1 : ℂ) else 0) * (if (qk, bk) = y.2 ∧ (qk, bk) = x.2 then 1 else 0))) *
          ctx.T x (p, i) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxk : (qk, bk) = x.2
      · rcases x with ⟨xp, xl⟩
        simp only at hxk
        subst hxk
        rw [hT0 xp p, mul_zero]
      · have h0 : ∑ y : Whole (Label B), star (ctx.T y (q, i)) *
            ((if y.1 = x.1 then (1 : ℂ) else 0) * (if (qk, bk) = y.2 ∧ (qk, bk) = x.2 then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [hxk]
        rw [h0, zero_mul]
    rw [hInner, mul_zero]
  fin_cases qk
  · exact Or.inl fun i hi => hDiagZero i (by rw [hi]; decide)
  · exact Or.inr fun i hi => hDiagZero i (by rw [hi]; decide)

/-- **UNCONDITIONAL SUBFAMILY C (ZERO `hFaceExit`!) — Pure-Bus Terminal Exclusion on No-Cross `H` (`False`!):**
Every pure-bus terminal `ctx.T = (1 : Matter) ⊗ₖ V_bus` on strict no-cross-order `H` has
`D_k(T)_{i, j} = star (V_bus k i) * V_bus k j`; vanishing on cross-order pairs forces every row
of `V_bus` to be order-pure, immediately triggering Subfamily B (`False`)! -/
theorem ctx_strict_H_false_of_pureBus_noCross (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (V_bus : BusMat B) (hT : ctx.T = (1 : Matter) ⊗ₖ V_bus) :
    False := by
  have hEff (k i j : Label B) :
      compressedEffect ctx.ω.matrix ctx.T k i j = star (V_bus k i) * V_bus k j := by
    have hMat : ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T =
        (1 : Matter) ⊗ₖ (V_busᴴ * Matrix.single k k (1 : ℂ) * V_bus) := by
      rw [hT, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    simp only [compressedEffect, hMat, Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hInner (p : Path) :
        ∑ q : Path, ctx.ω.matrix p q *
          ((if q = p then (1 : ℂ) else 0) * (V_busᴴ * Matrix.single k k (1 : ℂ) * V_bus) i j) =
        ctx.ω.matrix p p * (V_busᴴ * Matrix.single k k (1 : ℂ) * V_bus) i j := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp]
      · intro h; exact (h (Finset.mem_univ p)).elim
    simp_rw [hInner]
    rw [← Finset.sum_mul]
    have hTr : ∑ p : Path, ctx.ω.matrix p p = 1 := by
      simpa [Matrix.trace, Matrix.diag_apply] using ctx.ω.trace_one
    rw [hTr, one_mul]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    · intro l _ hlk
      have h0 : ∑ m : Label B, star (V_bus m i) * (if k = m ∧ k = l then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun m _ => by simp [Ne.symm hlk]
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hCrossZero (k i j : Label B) (hij : i.1 ≠ j.1) :
      star (V_bus k i) * V_bus k j = 0 := by
    have hne_ji : j ≠ i := fun h => hij (congrArg Prod.fst h).symm
    have hMem : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single j i (1 : ℂ)) := by
      rw [hKern]
      refine ⟨fun l => by simp [Matrix.single_apply]; intro h1 h2; exact hne_ji (h1.trans h2.symm), ?_⟩
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [hNoCross i j hij]
        · intro l _ hlj; simp [Ne.symm hlj]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · intro r _ hri
        exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hri]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hZero := hMem.1 k
    have hTr : (compressedEffect ctx.ω.matrix ctx.T k * Matrix.single j i (1 : ℂ)).trace =
        compressedEffect ctx.ω.matrix ctx.T k i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [Ne.symm hlj]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · intro r _ hri
        exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hri]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hTr, hEff] at hZero
    exact hZero
  refine ctx_strict_H_false_of_orderPure_effects ctx H hH hd hne hKern fun k => ?_
  by_cases hEx0 : ∃ i : Label B, i.1 = 0 ∧ V_bus k i ≠ 0
  · obtain ⟨i₀, hi0, hv0⟩ := hEx0
    refine Or.inl fun j hj1 => ?_
    have hProd := hCrossZero k i₀ j (by rw [hi0, hj1]; decide)
    have hVj : V_bus k j = 0 := (mul_eq_zero.mp hProd).resolve_left (by simp [hv0])
    rw [hEff, hVj, mul_zero]
  · push_neg at hEx0
    refine Or.inr fun i hi0 => ?_
    rw [hEff, hEx0 i hi0, mul_zero]

/-- Helper: partial trace over Bob of `(L_A ⊗ₖ L_B) * F * (L_A ⊗ₖ L_B)ᴴ` equals `L_A * Tr_B(F) * L_Aᴴ`
whenever `L_B` is unitary (`L_Bᴴ * L_B = 1`). -/
theorem partialTraceB_kron_conj (LA LB : QMat) (hLB : LBᴴ * LB = 1) (F : Matter) :
    partialTraceRight ((LA ⊗ₖ LB) * F * (LA ⊗ₖ LB)ᴴ) = LA * partialTraceRight F * LAᴴ := by
  ext a₁ a₂
  have hLB_orth (p₂ q₂ : Qubit) : ∑ b : Qubit, star (LB b p₂) * LB b q₂ =
      if p₂ = q₂ then (1 : ℂ) else 0 := by
    have h := congrFun (congrFun hLB p₂) q₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hRHS : (LA * partialTraceRight F * LAᴴ) a₁ a₂ =
      ∑ q₁ : Qubit, ∑ p₁ : Qubit, ∑ q₂ : Qubit,
        LA a₁ q₁ * F (q₁, q₂) (p₁, q₂) * star (LA a₂ p₁) := by
    simp only [Matrix.mul_apply, partialTraceRight, Matrix.conjTranspose_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  have hLHS : partialTraceRight ((LA ⊗ₖ LB) * F * (LA ⊗ₖ LB)ᴴ) a₁ a₂ =
      ∑ q₁ : Qubit, ∑ p₁ : Qubit, ∑ q₂ : Qubit, ∑ p₂ : Qubit,
        LA a₁ q₁ * F (q₁, q₂) (p₁, p₂) * star (LA a₂ p₁) *
          (∑ b : Qubit, star (LB b p₂) * LB b q₂) := by
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_kronecker,
      Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    have hInner (b : Qubit) :
        ∑ p₁ : Qubit, ∑ p₂ : Qubit,
          (∑ q₁ : Qubit, ∑ q₂ : Qubit, LA a₁ q₁ * LB b q₂ * F (q₁, q₂) (p₁, p₂)) *
            (star (LA a₂ p₁) * star (LB b p₂)) =
        ∑ q₁ : Qubit, ∑ p₁ : Qubit, ∑ q₂ : Qubit, ∑ p₂ : Qubit,
          LA a₁ q₁ * F (q₁, q₂) (p₁, p₂) * star (LA a₂ p₁) * (star (LB b p₂) * LB b q₂) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext p₂
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun p₂ _ => by ring
    simp_rw [hInner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [← Finset.mul_sum]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun p₁ _ =>
    Finset.sum_congr rfl fun q₂ _ => ?_
  simp_rw [hLB_orth]
  rw [Finset.sum_eq_single q₂]
  · simp
  · intro p₂ _ hp₂; simp [hp₂]
  · intro h; exact (h (Finset.mem_univ q₂)).elim

/-- Helper: partial trace over Bob of `A ⊗ₖ B_m` equals `B_m.trace • A`. -/
theorem partialTraceB_kron (A B_m : QMat) :
    partialTraceRight (A ⊗ₖ B_m) = B_m.trace • A := by
  ext a₁ a₂
  simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- Helper: a `2 × 2` matrix commuting with `diag(1, -1)` is diagonal. -/
theorem diag_of_commute_pauliZ (R : QMat)
    (hComm : R * Matrix.diagonal (fun a : Qubit => if a = 0 then (1 : ℂ) else -1) =
      Matrix.diagonal (fun a : Qubit => if a = 0 then (1 : ℂ) else -1) * R) :
    R 0 1 = 0 ∧ R 1 0 = 0 := by
  have h01 := congrFun (congrFun hComm 0) 1
  have h10 := congrFun (congrFun hComm 1) 0
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two] at h01 h10
  have h01' : -R 0 1 = R 0 1 := by simpa using h01
  have h10' : R 1 0 = -R 1 0 := by simpa using h10
  constructor
  · have h2 : (2 : ℂ) * R 0 1 = 0 := by linear_combination -h01'
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · have h2 : (2 : ℂ) * R 1 0 = 0 := by linear_combination h10'
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **UNCONDITIONAL SUBFAMILY D (ZERO `hFaceExit`!) — `Z_A`-Block-Diagonal `T` & `ω` Order-Mixing Exclusion (`False`!):**
Suppose `H` has NO cross-order edge (`∀ i j, i.1 ≠ j.1 → H i j = 0`), `ω` is `Z_A`-block-diagonal
(`ω = |0⟩⟨0|_A ⊗ τ₀ + |1⟩⟨1|_A ⊗ τ₁` with `τ₀, τ₁ ⪰ 0` and `τ₀.trace ≠ 0`), and `T` is 1-site
`Z_A`-controlled (`T = (|0⟩⟨0|_A ⊗ 1_B) ⊗ V₀ + (|1⟩⟨1|_A ⊗ 1_B) ⊗ V₁` with `V₀, V₁` mixing orders:
`∃ i j, i.1 = 0 ∧ j.1 = 1 ∧ ∑_{r, r.1 = 0} V₀ r i * star (V₀ r j) ≠ 0`).
Then `ctx_orderResolvedReadout_laws` at `D * T` on `E_{i, j} ∈ InQuantumShadowKernel` forces
`[R_A, Z_A] = 0` via `partialTraceB_kron_conj`, making `(LA 1)ᴴ * LA 0` diagonal and directly
contradicting `ctx.hTO_not_same_ray_A` (`False`)! -/
theorem ctx_strict_H_false_of_siteA_diag_orderMixing (ctx : QuantumContext B)
    (H : BusMat B) (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : Label B, i.1 ≠ j.1 → H i j = 0)
    (τ : Qubit → QMat) (hτPSD : ∀ a, (τ a).PosSemidef)
    (hω : ctx.ω.matrix = ∑ a : Qubit, Matrix.single a a (1 : ℂ) ⊗ₖ τ a)
    (hτ0Tr : (τ 0).trace ≠ 0)
    (V : Qubit → BusMat B)
    (hT : ctx.T = ∑ a : Qubit, (Matrix.single a a (1 : ℂ) ⊗ₖ (1 : QMat)) ⊗ₖ V a)
    (i j : Label B) (hi0 : i.1 = 0) (hj1 : j.1 = 1)
    (hMix : ∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 0), V 0 r i * star (V 0 r j) ≠ 0) :
    False := by
  have hij : i ≠ j := fun h => by
    have h1 := congrArg Prod.fst h
    rw [hi0, hj1] at h1
    exact (by decide : (0 : Qubit) ≠ 1) h1
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j (1 : ℂ)) := by
    rw [hKern]
    refine ⟨fun l => by simp [Matrix.single_apply]; intro h1 h2; exact hij (h1.trans h2.symm), ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp [hNoCross j i (by rw [hj1, hi0]; decide)]
      · intro l _ hli; simp [Ne.symm hli]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro r _ hrj
      exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hrj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hLaws := ctx_orderResolvedReadout_laws ctx ctx.T ctx.hT_mem (Matrix.single i j (1 : ℂ)) hX
  let F₀ : Matter := orderResolvedReadout ctx ctx.T (Matrix.single i j (1 : ℂ)) 0
  have hF0_tr : F₀.trace = 0 := hLaws.2.1
  have hF0_conj : (ctx.LA 0 ⊗ₖ ctx.LB 0) * F₀ * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ =
      (ctx.LA 1 ⊗ₖ ctx.LB 1) * F₀ * (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ := by
    simpa [F₀] using hLaws.2.2.1 1
  let α : Qubit → ℂ := fun a =>
    ∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 0), V a r i * star (V a r j)
  have hBlk (r : Label B) :
      matterBlock (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * ctx.Tᴴ) r r =
      ∑ a : Qubit, (V a r i * star (V a r j)) • (Matrix.single a a (1 : ℂ) ⊗ₖ τ a) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hTentry (p q : Path) (l₁ l₂ : Label B) :
        ctx.T (p, l₁) (q, l₂) =
        if p.1 = q.1 ∧ p.2 = q.2 then V p.1 l₁ l₂ else 0 := by
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      rw [hT]
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply,
        Fin.sum_univ_two]
      fin_cases p1 <;> fin_cases q1 <;> by_cases hb : p2 = q2 <;> simp [hb]
    have hωentry (p q : Path) :
        ctx.ω.matrix p q = if p.1 = q.1 then τ p.1 p.2 q.2 else 0 := by
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      rw [hω]
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Fin.sum_univ_two]
      fin_cases p1 <;> fin_cases q1 <;> simp
    simp only [matterBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Fintype.sum_prod_type]
    have hInnerStep (q : Path) (l₂ : Label B) :
        ∑ x : Whole (Label B),
          ctx.T ((a₁, b₁), r) x * (ctx.ω.matrix x.1 q * (if i = x.2 ∧ j = l₂ then (1 : ℂ) else 0)) =
        ∑ p : Path, ∑ l₁ : Label B,
          ctx.T ((a₁, b₁), r) (p, l₁) * (ctx.ω.matrix p q * (if i = l₁ ∧ j = l₂ then (1 : ℂ) else 0)) :=
      Fintype.sum_prod_type _
    simp_rw [hInnerStep]
    have hOuter :
        ∑ q : Path, ∑ l₂ : Label B,
          (∑ p : Path, ∑ l₁ : Label B,
            ctx.T ((a₁, b₁), r) (p, l₁) *
              (ctx.ω.matrix p q * (if i = l₁ ∧ j = l₂ then (1 : ℂ) else 0))) *
          star (ctx.T ((a₂, b₂), r) (q, l₂)) =
        V a₁ r i * ctx.ω.matrix (a₁, b₁) (a₂, b₂) * star (V a₂ r j) := by
      rw [Finset.sum_eq_single (a₂, b₂)]
      · rw [Finset.sum_eq_single j]
        · rw [hTentry (a₂, b₂) (a₂, b₂) r j, if_pos ⟨rfl, rfl⟩]
          congr 1
          rw [Finset.sum_eq_single (a₁, b₁)]
          · rw [Finset.sum_eq_single i]
            · rw [hTentry (a₁, b₁) (a₁, b₁) r i, if_pos ⟨rfl, rfl⟩]; simp
            · intro l₁ _ hl₁; simp [Ne.symm hl₁]
            · intro h; exact (h (Finset.mem_univ i)).elim
          · intro p _ hp
            exact Finset.sum_eq_zero fun l₁ _ => by
              rw [hTentry (a₁, b₁) p r l₁, if_neg (fun h => hp (Prod.ext h.1.symm h.2.symm)),
                zero_mul]
          · intro h; exact (h (Finset.mem_univ (a₁, b₁))).elim
        · intro l₂ _ hl₂
          have h0 : ∑ p : Path, ∑ l₁ : Label B,
              ctx.T ((a₁, b₁), r) (p, l₁) *
                (ctx.ω.matrix p (a₂, b₂) * (if i = l₁ ∧ j = l₂ then (1 : ℂ) else 0)) = 0 :=
            Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun l₁ _ => by simp [Ne.symm hl₂]
          rw [h0, zero_mul]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · intro q _ hq
        exact Finset.sum_eq_zero fun l₂ _ => by
          rw [hTentry (a₂, b₂) q r l₂, if_neg (fun h => hq (Prod.ext h.1.symm h.2.symm)),
            star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ (a₂, b₂))).elim
    rw [hOuter, hωentry (a₁, b₁) (a₂, b₂)]
    by_cases ha : a₁ = a₂
    · subst ha
      rw [if_pos rfl, Finset.sum_eq_single a₁]
      · simp [mul_assoc, mul_comm]
      · intro a _ ha1; simp [ha1]
      · intro h; exact (h (Finset.mem_univ a₁)).elim
    · rw [if_neg ha, mul_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : a = a₁
      · subst h1; simp [ha]
      · simp [h1]
  have hF0_eq : F₀ = ∑ a : Qubit, α a • (Matrix.single a a (1 : ℂ) ⊗ₖ τ a) := by
    change ∑ r ∈ Finset.univ.filter (fun r : Label B => r.1 = 0),
        matterBlock (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) * ctx.Tᴴ) r r = _
    simp_rw [hBlk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul]
  have hTrB_F0 : partialTraceRight F₀ =
      (α 0 * (τ 0).trace) • Matrix.diagonal (fun a : Qubit => if a = 0 then (1 : ℂ) else -1) := by
    have hTrSum : (α 0 * (τ 0).trace) + (α 1 * (τ 1).trace) = 0 := by
      have hCalc : F₀.trace = α 0 * (τ 0).trace + α 1 * (τ 1).trace := by
        rw [hF0_eq, Fin.sum_univ_two, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
          Matrix.trace_kronecker, Matrix.trace_kronecker]
        have hS0 : (Matrix.single (0 : Qubit) 0 (1 : ℂ)).trace = 1 := by
          simp [Matrix.trace]
        have hS1 : (Matrix.single (1 : Qubit) 1 (1 : ℂ)).trace = 1 := by
          simp [Matrix.trace]
        rw [hS0, hS1, one_mul, one_mul, smul_eq_mul, smul_eq_mul]
      linear_combination -hCalc + hF0_tr
    have hNeg : α 1 * (τ 1).trace = -(α 0 * (τ 0).trace) := eq_neg_of_add_eq_zero_right hTrSum
    have hPT_add (A B_m : Matter) :
        partialTraceRight (A + B_m) = partialTraceRight A + partialTraceRight B_m := by
      ext x y; simp [partialTraceRight, Finset.sum_add_distrib]
    have hPT_smul (c : ℂ) (A : Matter) :
        partialTraceRight (c • A) = c • partialTraceRight A := by
      ext x y; simp [partialTraceRight]; ring
    rw [hF0_eq, Fin.sum_univ_two, hPT_add, hPT_smul, hPT_smul,
      partialTraceB_kron, partialTraceB_kron, smul_smul, smul_smul, hNeg]
    ext a₁ a₂
    fin_cases a₁ <;> fin_cases a₂ <;> simp [mul_comm]
  have hTrB_conj := congrArg partialTraceRight hF0_conj
  rw [partialTraceB_kron_conj (ctx.LA 0) (ctx.LB 0) (ctx.hLB_unit 0).1 F₀,
    partialTraceB_kron_conj (ctx.LA 1) (ctx.LB 1) (ctx.hLB_unit 1).1 F₀,
    hTrB_F0] at hTrB_conj
  let Z2 : QMat := Matrix.diagonal (fun a : Qubit => if a = 0 then (1 : ℂ) else -1)
  have hScalNe : α 0 * (τ 0).trace ≠ 0 := mul_ne_zero hMix hτ0Tr
  have hZConj : ctx.LA 0 * Z2 * (ctx.LA 0)ᴴ = ctx.LA 1 * Z2 * (ctx.LA 1)ᴴ := by
    have hEq : (α 0 * (τ 0).trace) • (ctx.LA 0 * Z2 * (ctx.LA 0)ᴴ) =
        (α 0 * (τ 0).trace) • (ctx.LA 1 * Z2 * (ctx.LA 1)ᴴ) := by
      simpa only [Z2, Matrix.mul_smul, Matrix.smul_mul] using hTrB_conj
    exact smul_right_injective QMat hScalNe hEq
  let RA : QMat := (ctx.LA 1)ᴴ * ctx.LA 0
  have hComm : RA * Z2 = Z2 * RA := by
    calc
      RA * Z2 = (ctx.LA 1)ᴴ * (ctx.LA 0 * Z2 * ((ctx.LA 0)ᴴ * ctx.LA 0)) := by
        rw [(ctx.hLA_unit 0).1, Matrix.mul_one]; simp only [RA, Matrix.mul_assoc]
      _ = (ctx.LA 1)ᴴ * (ctx.LA 0 * Z2 * (ctx.LA 0)ᴴ) * ctx.LA 0 := by simp only [Matrix.mul_assoc]
      _ = (ctx.LA 1)ᴴ * (ctx.LA 1 * Z2 * (ctx.LA 1)ᴴ) * ctx.LA 0 := by rw [hZConj]
      _ = ((ctx.LA 1)ᴴ * ctx.LA 1) * Z2 * ((ctx.LA 1)ᴴ * ctx.LA 0) := by simp only [Matrix.mul_assoc]
      _ = Z2 * RA := by rw [(ctx.hLA_unit 1).1, Matrix.one_mul]
  obtain ⟨hRA01, hRA10⟩ := diag_of_commute_pauliZ RA hComm
  have hLA0_eq : ctx.LA 0 = ctx.LA 1 * RA := by
    simp only [RA, ← Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.one_mul]
  let u : Qubit → Qubit → ℂ := fun a k => if k = a then (1 : ℂ) else 0
  have hω_vec : ctx.ω.matrix = ∑ a : Qubit, Matrix.vecMulVec (u a) (star (u a)) ⊗ₖ τ a := by
    rw [hω]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    ext r c
    simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, u]
    fin_cases a <;> fin_cases r <;> fin_cases c <;> simp
  have hSameRay : ∀ a : Qubit, ∃ μ : ℂ, (ctx.LA 0).mulVec (u a) = μ • (ctx.LA 1).mulVec (u a) := by
    intro a
    refine ⟨RA a a, ?_⟩
    rw [hLA0_eq, ← Matrix.mulVec_mulVec]
    have hRAu : RA.mulVec (u a) = RA a a • u a := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u]
      rw [Finset.sum_eq_single a]
      · fin_cases a <;> fin_cases r <;> simp [hRA01, hRA10]
      · intro k _ hka; simp [hka]
      · intro h; exact (h (Finset.mem_univ a)).elim
    rw [hRAu, Matrix.mulVec_smul]
  exact ctx.hTO_not_same_ray_A u τ hτPSD hω_vec hSameRay

/-- **UNCONDITIONAL SUBFAMILY E (ZERO `hFaceExit`!) — Diagonal-Majorant Signed Phase-Endpoint Closure:**
If a real diagonal PSD majorant `d : Label B → ℝ` satisfies `(diag d - H).PosSemidef ∧
(diag d + H).PosSemidef` AND for every `i : Label B`, both diagonal shifted endpoints
`Φ(E_{ii})^{Γ_B} ± (d i / tr(H^2)) Φ(H)^{Γ_B} + (11/1000) I_4` are PSD, then **`¬ GIE+` holds
UNCONDITIONALLY for EVERY density `ρ : Density (Label B)`**! -/
theorem ctx_not_gie_of_diag_majorant_endpoints
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (d : Label B → ℝ)
    (hSub : (Matrix.diagonal (fun i => (d i : ℂ)) - H).PosSemidef)
    (hAdd : (Matrix.diagonal (fun i => (d i : ℂ)) + H).PosSemidef)
    (hPosEp : ∀ i : Label B,
      (Classification.partialTranspose (terminalMatter ctx (Matrix.single i i (1 : ℂ))) +
        ((d i : ℂ) / trHSq H) • Classification.partialTranspose (terminalMatter ctx H) +
        ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef)
    (hNegEp : ∀ i : Label B,
      (Classification.partialTranspose (terminalMatter ctx (Matrix.single i i (1 : ℂ))) +
        ((-(d i) : ℂ) / trHSq H) • Classification.partialTranspose (terminalMatter ctx H) +
        ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let S : ℝ := ∑ i : Label B, d i * (ρ.matrix i i).re
  have hBound : |(phaseCoord H ρ.matrix).re| ≤ S :=
    phaseCoord_abs_le_of_diag_majorant H d hSub hAdd ρ
  have hLo : -S ≤ (phaseCoord H ρ.matrix).re := (abs_le.mp hBound).1
  have hHi : (phaseCoord H ρ.matrix).re ≤ S := (abs_le.mp hBound).2
  have hSumOne : ∑ i : Label B, ((ρ.matrix i i).re : ℂ) = 1 := by
    have hTr := ρ.trace_one
    rw [Matrix.trace] at hTr
    have hEq : ∑ i : Label B, ((ρ.matrix i i).re : ℂ) = ∑ i : Label B, ρ.matrix i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      apply Complex.ext
      · simp
      · simpa using (posSemidef_diag_nonneg ρ.matrix ρ.positive i).2.symm
    simpa [Matrix.diag_apply] using hEq.trans hTr
  have hDiagRe (i : Label B) : diagVec ρ.matrix i = ((ρ.matrix i i).re : ℂ) := by
    apply Complex.ext
    · simp [diagVec]
    · simpa [diagVec] using (posSemidef_diag_nonneg ρ.matrix ρ.positive i).2
  have hSumDelta :
      ((11 / 1000 : ℝ) : ℂ) • (1 : Matter) =
      (∑ i : Label B, ((ρ.matrix i i).re : ℂ) * ((11 / 1000 : ℝ) : ℂ)) • (1 : Matter) := by
    rw [← Finset.sum_mul, hSumOne, one_mul]
  have hPlusPSD : (phaseDetMatrix ctx H (diagVec ρ.matrix) (S : ℂ) (11 / 1000)).PosSemidef := by
    have hEq :
        phaseDetMatrix ctx H (diagVec ρ.matrix) (S : ℂ) (11 / 1000) =
        ∑ i : Label B, ((ρ.matrix i i).re : ℂ) •
          (Classification.partialTranspose (terminalMatter ctx (Matrix.single i i (1 : ℂ))) +
            ((d i : ℂ) / trHSq H) • Classification.partialTranspose (terminalMatter ctx H) +
            ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)) := by
      simp only [phaseDetMatrix, terminalMatter_diagonal_eq_sum, partialTranspose_sum_matter]
      simp_rw [partialTranspose_smul_matter, smul_add, Finset.sum_add_distrib, smul_smul, hDiagRe]
      congr 1
      · congr 1
        rw [← Finset.sum_smul]
        congr 1
        simp only [S, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      · rw [← Finset.sum_smul]
        exact hSumDelta
    rw [hEq]
    refine posSemidef_finset_sum Finset.univ _ fun i _ => ?_
    rw [← real_smul_eq_complex_smul]
    exact (hPosEp i).smul (posSemidef_diag_nonneg ρ.matrix ρ.positive i).1
  have hMinusPSD : (phaseDetMatrix ctx H (diagVec ρ.matrix) ((-S : ℝ) : ℂ) (11 / 1000)).PosSemidef := by
    have hEq :
        phaseDetMatrix ctx H (diagVec ρ.matrix) ((-S : ℝ) : ℂ) (11 / 1000) =
        ∑ i : Label B, ((ρ.matrix i i).re : ℂ) •
          (Classification.partialTranspose (terminalMatter ctx (Matrix.single i i (1 : ℂ))) +
            ((-(d i) : ℂ) / trHSq H) • Classification.partialTranspose (terminalMatter ctx H) +
            ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)) := by
      simp only [phaseDetMatrix, terminalMatter_diagonal_eq_sum, partialTranspose_sum_matter]
      simp_rw [partialTranspose_smul_matter, smul_add, Finset.sum_add_distrib, smul_smul, hDiagRe]
      congr 1
      · congr 1
        rw [← Finset.sum_smul]
        congr 1
        simp only [S, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul,
          ← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      · rw [← Finset.sum_smul]
        exact hSumDelta
    rw [hEq]
    refine posSemidef_finset_sum Finset.univ _ fun i _ => ?_
    rw [← real_smul_eq_complex_smul]
    exact (hNegEp i).smul (posSemidef_diag_nonneg ρ.matrix ρ.positive i).1
  have hMid := phaseDetMatrix_convex_in_t ctx H (diagVec ρ.matrix) (11 / 1000)
    (-S) (phaseCoord H ρ.matrix).re S hLo hHi hMinusPSD hPlusPSD
  rw [← phaseCoord_eq_ofReal_re H ρ.matrix hH ρ.positive.isHermitian,
    phaseDetMatrix_eq_shifted_partialTranspose ctx H hH hd hne hKern ρ.matrix (11 / 1000),
    ← real_smul_eq_complex_smul] at hMid
  exact ctx_not_gie_of_direct_rho_ppt_shift m ctx ρ hOut hMid

/-- **CLEAN UNIFIED FULL-ALPHABET MASTER CONSUMER FOR `V2.V.ROWS.Q.2.IGGI_NOCROSS` (ZERO `hFaceExit` WRAPPER!):**
Wires `quantum_model_to_context_full_alphabet` directly into the exact scalar determinant criterion
`0 ≤ (phaseDetF ctx H (diagVec ρ.matrix) (phaseCoord H ρ.matrix) (11 / 1000)).re` at literal
`11 / 1000` across arbitrary finite nonempty `B = Fin rest`.
Exposes transparently the exact remaining mathematical obligation on coupled multi-cut `Φ(H) ≠ 0`
instances (either a contradiction `False`, e.g. via Subfamilies B/C/D or primitive-orbit `hAnn`, OR
`0 ≤ F(p(ρ), t(ρ))` on the actual native preparation `ρ`). -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_phaseDetF
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hPhaseDet : ∀ (rest : ℕ) (hrest : 0 < rest)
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
        ∃ (H : BusMat (Fin rest)),
          H.IsHermitian ∧
          (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          (∀ i j, i.1 ≠ j.1 → H i j = 0) ∧
          0 ≤ (phaseDetF ctx H
            (diagVec (m.point.mediator.reindex e).matrix)
            (phaseCoord H (m.point.mediator.reindex e).matrix)
            (11 / 1000)).re) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, primitiveLetters, wordLetters, temporalLetters,
    hω, hPrim, hWmap, hTmap, _hWordMem, _hTempMem, hCirc, hTempCirc, hT, hOut⟩ :=
    quantum_model_to_context_full_alphabet kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, hd, hne, hKern, _hCross, hF⟩ :=
    hPhaseDet rest hrest e ctx primitiveLetters wordLetters temporalLetters
      hω hPrim hWmap hTmap hCirc hTempCirc hT
  exact ctx_not_gie_of_phaseDetF_nonneg m ctx H hH hd hne hKern
    (m.point.mediator.reindex e) hOut.symm hF

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossPhaseDet
