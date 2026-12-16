import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchZControl
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMultiFibre

/-! # Unconditional Full-Cone Native PPT (Gap C), Complete Matter-Diagonal
Local-Word Closure Including Scalar-Sign Singletons (Gap B), and Multi-Fibre
Alice Consequences (Gap A) for `V2.V.ROWS.Q.3.EQ_TILTED`.

All theorems are universally quantified over arbitrary finite nonempty buses
`{B : Type} [Fintype B] [DecidableEq B] [Nonempty B]` and arbitrary native PSD
mediator inputs `ρ : CMatrix (Qubit × B) (Qubit × B)` (`ρ.PosSemidef`), with
zero pair-support or X-state assumptions.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCloseAll

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchZControl
open HeadlineShadowGQuantumB2R3EqEqZControl HeadlineShadowGQuantumB2R3EqEqMultiFibre
open HeadlineShadowGQuantumB2R3Le2Close
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private PreservesMatterLabels preservesMatterLabels_mul embedMatrix embedMatrix_image
  embedMatrix_off_range routedEdge from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private phaseExchange from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinal
open private equatorial_blocks tilted_blocks from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchComplete
open private two_shared_fibre_consequences from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMultiFibre

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Gap C — Exact Strict-B2 Terminal PT Decomposition & Component Decoupling -/

/-- Terminal partial-transpose map `X ↦ PT(Tr_M(T (ω ⊗ X) Tᴴ))`. -/
def terminalPT (ctx : QuantumContext B) (X : CMatrix (Bus B) (Bus B)) :
    CMatrix Path Path :=
  Classification.partialTranspose (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ))

/-- Pointwise quadratic-form matrix `M_y` associated to a Strict B2 phase `H`:
`yᴴ terminalPT(ctx, ρ) y = Tr(M_y * ρ)` for every mediator matrix `ρ`. -/
def strictB2PTMatrix (ctx : QuantumContext B) (H : CMatrix (Bus B) (Bus B))
    (y : Path → ℂ) : CMatrix (Bus B) (Bus B) :=
  Matrix.diagonal (fun i => star y ⬝ᵥ (terminalPT ctx (Matrix.single i i 1) *ᵥ y)) +
    ((star y ⬝ᵥ (terminalPT ctx H *ᵥ y)) / (H * H).trace) • H

omit [Nonempty B] in
private theorem partialTraceRight_add {M : Type*} [Fintype M] [DecidableEq M]
    (A C : CMatrix (Whole M) (Whole M)) :
    partialTraceRight (A + C) = partialTraceRight A + partialTraceRight C := by
  ext p q
  simp only [partialTraceRight, Matrix.add_apply, Finset.sum_add_distrib]

omit [Nonempty B] in
private theorem partialTraceRight_smul {M : Type*} [Fintype M] [DecidableEq M]
    (c : ℂ) (A : CMatrix (Whole M) (Whole M)) :
    partialTraceRight (c • A) = c • partialTraceRight A := by
  ext p q
  simp only [partialTraceRight, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem partialTranspose_add (A C : CMatrix Path Path) :
    Classification.partialTranspose (A + C) =
      Classification.partialTranspose A + Classification.partialTranspose C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rfl

private theorem partialTranspose_smul (z : ℂ) (A : CMatrix Path Path) :
    Classification.partialTranspose (z • A) = z • Classification.partialTranspose A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rfl

private theorem partialTranspose_zero :
    Classification.partialTranspose (0 : CMatrix Path Path) = 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rfl

private theorem partialTranspose_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → CMatrix Path Path) :
    Classification.partialTranspose (∑ i ∈ s, f i) =
      ∑ i ∈ s, Classification.partialTranspose (f i) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Classification.partialTranspose, Matrix.sum_apply]

private theorem terminalPT_add (ctx : QuantumContext B)
    (X Y : CMatrix (Bus B) (Bus B)) :
    terminalPT ctx (X + Y) = terminalPT ctx X + terminalPT ctx Y := by
  simp only [terminalPT, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul,
    partialTraceRight_add, partialTranspose_add]

private theorem terminalPT_smul (ctx : QuantumContext B)
    (z : ℂ) (X : CMatrix (Bus B) (Bus B)) :
    terminalPT ctx (z • X) = z • terminalPT ctx X := by
  simp only [terminalPT, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul,
    partialTraceRight_smul, partialTranspose_smul]

private theorem terminalPT_finset_sum {ι : Type*} (ctx : QuantumContext B)
    (s : Finset ι) (f : ι → CMatrix (Bus B) (Bus B)) :
    terminalPT ctx (∑ i ∈ s, f i) = ∑ i ∈ s, terminalPT ctx (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, terminalPT, Matrix.kronecker_zero, Matrix.mul_zero,
      Matrix.zero_mul]
    have h0 : partialTraceRight (0 : Gate (Bus B)) = 0 := by
      ext p q; simp [partialTraceRight]
    rw [h0, partialTranspose_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, terminalPT_add, ih]

private theorem terminalPT_eq_zero_of_kernel (ctx : QuantumContext B)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    terminalPT ctx X = 0 := by
  rw [terminalPT, (ctx.hAnn ctx.T ctx.hT_mem X hX).1, partialTranspose_zero]

omit [Nonempty B] in
private theorem trace_hermitian_sq_ne_zero {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hNe : H ≠ 0) :
    (H * H).trace ≠ 0 := by
  have hRe : ((H * H).trace).re = ∑ i : M, ∑ j : M, Complex.normSq (H i j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : H j i = star (H i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
    rw [hji]
    change (H i j * starRingEnd ℂ (H i j)).re = Complex.normSq (H i j)
    rw [Complex.mul_conj]
    simp
  obtain ⟨i0, j0, h0⟩ : ∃ i j : M, H i j ≠ 0 := by
    by_contra h; push_neg at h; exact hNe (Matrix.ext h)
  have hPos : 0 < ((H * H).trace).re := by
    rw [hRe]
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))
      ⟨i0, Finset.mem_univ _, Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
        ⟨j0, Finset.mem_univ _, Complex.normSq_pos.mpr h0⟩⟩
  intro hZero
  rw [hZero, Complex.zero_re] at hPos
  exact lt_irrefl 0 hPos

/-- **Exact Strict-B2 Terminal PT Decomposition:**
Every mediator matrix `X` has its terminal partial transpose determined exactly by
its diagonal entries and its Hilbert–Schmidt projection onto `H`. -/
theorem strictB2_terminalPT_decomposition (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (X : CMatrix (Bus B) (Bus B)) :
    terminalPT ctx X =
      (∑ i : Bus B, X i i • terminalPT ctx (Matrix.single i i 1)) +
        ((H * X).trace / (H * H).trace) • terminalPT ctx H := by
  let D : CMatrix (Bus B) (Bus B) := ∑ i : Bus B, X i i • Matrix.single i i 1
  let c : ℂ := (H * X).trace / (H * H).trace
  let K : CMatrix (Bus B) (Bus B) := X - D - c • H
  have hD_apply (i j : Bus B) : D i j = if i = j then X i i else 0 := by
    simp only [D, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst j
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hn : ¬ (k = i ∧ k = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
      simp [hn]
  have hTrHD : (H * D).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
    rw [hD_apply k i]
    by_cases hki : k = i
    · subst k; simp [hDiag i]
    · simp [hki]
  have hK_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T K := by
    apply (hKer K).mpr
    refine ⟨fun i => ?_, ?_⟩
    · simp [K, hD_apply, hDiag i]
    · simp only [K, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        hTrHD, sub_zero, smul_eq_mul, c]
      rw [div_mul_cancel₀ _ (trace_hermitian_sq_ne_zero H hH hNe), sub_self]
  have hZero : terminalPT ctx K = 0 := terminalPT_eq_zero_of_kernel ctx K hK_ker
  have hX : X = K + D + c • H := by
    dsimp only [K]
    abel
  conv_lhs => rw [hX]
  rw [terminalPT_add, terminalPT_add, hZero, zero_add, terminalPT_smul]
  congr 1
  rw [terminalPT_finset_sum]
  refine Finset.sum_congr rfl fun i _ => terminalPT_smul ctx (X i i) _

/-- **Exact Strict-B2 Quadratic-Form Trace Representation:**
For every vector `y : Path → ℂ` and every mediator matrix `ρ`,
`yᴴ terminalPT(ctx, ρ) y = Tr(M_y * ρ)` where `M_y = strictB2PTMatrix ctx H y`. -/
theorem strictB2_terminalPT_quadForm_eq_trace (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (y : Path → ℂ) (ρ : CMatrix (Bus B) (Bus B)) :
    star y ⬝ᵥ (terminalPT ctx ρ *ᵥ y) = (strictB2PTMatrix ctx H y * ρ).trace := by
  rw [strictB2_terminalPT_decomposition ctx H hH hDiag hNe hKer ρ]
  rw [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_sum, dotProduct_smul]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [strictB2PTMatrix, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  congr 1
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  · ring

private theorem matrix_posSemidef_of_trace_mul_posSemidef {M : Type*} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (hHerm : A.IsHermitian)
    (hTr : ∀ ρ : CMatrix M M, ρ.PosSemidef → 0 ≤ (A * ρ).trace) :
    A.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x => ?_⟩
  let ρ : CMatrix M M := Matrix.vecMulVec x (star x)
  have hρ : ρ.PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
  have hEq : (A * ρ).trace = star x ⬝ᵥ (A *ᵥ x) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ρ, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [← hEq]
  exact hTr ρ hρ

private theorem trace_mul_posSemidef_nonneg {M : Type*} [Fintype M] [DecidableEq M]
    (A ρ : CMatrix M M) (hA : A.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (A * ρ).trace := by
  have hρNonneg : (0 : CMatrix M M) ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ
  have h1 : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρNonneg
  have hSqrtPos : (CFC.sqrt ρ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hS : (A * ρ).trace = (CFC.sqrt ρ * A * CFC.sqrt ρ).trace := by
    conv_lhs => rw [← h1, ← Matrix.mul_assoc]
    rw [Matrix.trace_mul_cycle]
  rw [hS]
  have hConj : (CFC.sqrt ρ * A * CFC.sqrt ρ).PosSemidef := by
    have hEq : CFC.sqrt ρ * A * CFC.sqrt ρ = CFC.sqrt ρ * A * (CFC.sqrt ρ)ᴴ := by
      rw [hSqrtPos.isHermitian.eq]
    rw [hEq]
    exact hA.mul_mul_conjTranspose_same (CFC.sqrt ρ)
  exact hConj.trace_nonneg

private theorem terminalPT_isHermitian (ctx : QuantumContext B)
    (X : CMatrix (Bus B) (Bus B)) (hX : X.IsHermitian) :
    (terminalPT ctx X).IsHermitian := by
  have hOX : (ctx.ω.matrix ⊗ₖ X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, ctx.ω.positive.isHermitian.eq, hX.eq]
  have hOut : (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext p q
    simp only [Matrix.conjTranspose_apply, partialTraceRight, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hConj : (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hOX.eq, Matrix.mul_assoc]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hConj.eq (p, k)) (q, k)
  rw [Matrix.IsHermitian]
  ext ⟨a, b⟩ ⟨c, d⟩
  simpa [terminalPT, Classification.partialTranspose, Matrix.conjTranspose_apply] using
    congrFun (congrFun hOut.eq (a, d)) (c, b)

private theorem strictB2PTMatrix_isHermitian (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (y : Path → ℂ) :
    (strictB2PTMatrix ctx H y).IsHermitian := by
  have hHermE (i : Bus B) : (Matrix.single i i (1 : ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    by_cases ha : i = a <;> by_cases hb : i = b <;>
      simp [Matrix.conjTranspose_apply, Matrix.single_apply, ha, hb]
  have hRealQuad (X : CMatrix (Bus B) (Bus B)) (hX : X.IsHermitian) :
      star (star y ⬝ᵥ (terminalPT ctx X *ᵥ y)) = star y ⬝ᵥ (terminalPT ctx X *ᵥ y) := by
    have hT := terminalPT_isHermitian ctx X hX
    calc
      star (star y ⬝ᵥ (terminalPT ctx X *ᵥ y))
          = ∑ i : Path, ∑ j : Path, y i * (star (terminalPT ctx X i j) * star (y j)) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum,
              star_mul', star_star]
      _ = ∑ j : Path, ∑ i : Path, star (y j) * (terminalPT ctx X j i * y i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have hij : star (terminalPT ctx X i j) = terminalPT ctx X j i := by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hT.eq j) i
            rw [hij]; ring
      _ = star y ⬝ᵥ (terminalPT ctx X *ᵥ y) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  have hRealTr : star (H * H).trace = (H * H).trace := by
    have hHH : (H * H).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hH.eq]
    rw [← Matrix.trace_conjTranspose, hHH.eq]
  rw [Matrix.IsHermitian, strictB2PTMatrix, Matrix.conjTranspose_add, Matrix.diagonal_conjTranspose,
    Matrix.conjTranspose_smul, hH.eq]
  congr 1
  · ext i j
    by_cases hij : i = j
    · subst j; simp [hRealQuad _ (hHermE i)]
    · simp [hij]
  · congr 1
    rw [star_div₀, hRealQuad H hH, hRealTr]

/-- **Gap C Exact Equivalence (`M_y ⪰ 0` ↔ Full-Cone Native PPT):**
For ANY Strict B2 `QuantumContext B`, the terminal channel is PPT on the entire native
PSD mediator cone `ρ ⪰ 0` if and only if `strictB2PTMatrix ctx H y` is PSD for every `y`. -/
theorem strictB2_full_cone_ppt_iff_ptMatrix_posSemidef (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    (∀ ρ : CMatrix (Bus B) (Bus B), ρ.PosSemidef → (terminalPT ctx ρ).PosSemidef) ↔
      (∀ y : Path → ℂ, (strictB2PTMatrix ctx H y).PosSemidef) := by
  constructor
  · intro hPPT y
    refine matrix_posSemidef_of_trace_mul_posSemidef _ (strictB2PTMatrix_isHermitian ctx H hH y)
      fun ρ hρ => ?_
    rw [← strictB2_terminalPT_quadForm_eq_trace ctx H hH hDiag hNe hKer y ρ]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hPPT ρ hρ)).2 y
  · intro hMy ρ hρ
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨terminalPT_isHermitian ctx ρ hρ.isHermitian, fun y => ?_⟩
    rw [strictB2_terminalPT_quadForm_eq_trace ctx H hH hDiag hNe hKer y ρ]
    exact trace_mul_posSemidef_nonneg _ _ (hMy y) hρ

private theorem posSemidef_finset_sum {ι α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (f : ι → CMatrix α α) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

omit [Nonempty B] in
private theorem componentBlock_singleton {H : CMatrix (Bus B) (Bus B)} (hH : H.IsHermitian)
    (c : GraphComp H hH) (i : Bus B) (hc : compSet H hH c = {i})
    (ρ : CMatrix (Bus B) (Bus B)) :
    componentBlock (compOf H hH) c ρ = ρ i i • Matrix.single i i 1 := by
  ext a b
  have hMem (x : Bus B) : compOf H hH x = c ↔ x = i := by
    have h1 : x ∈ compSet H hH c ↔ x ∈ ({i} : Finset (Bus B)) := by rw [hc]
    simpa [compSet] using h1
  simp only [componentBlock_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, hMem]
  by_cases ha : a = i
  · by_cases hb : b = i
    · subst ha; subst hb; simp
    · subst ha; simp [hb, Ne.symm hb]
  · simp [ha, Ne.symm ha]

omit [Nonempty B] in
private theorem componentBlock_pair {H : CMatrix (Bus B) (Bus B)} (hH : H.IsHermitian)
    (c : GraphComp H hH) (u v : Bus B) (huv : u ≠ v) (hc : compSet H hH c = {u, v})
    (ρ : CMatrix (Bus B) (Bus B)) :
    let e : Qubit ↪ Bus B :=
      ⟨fun q => if q = 0 then u else v, by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all⟩
    let ρ₂ : QMat := fun a b => ρ (e a) (e b)
    componentBlock (compOf H hH) c ρ = embedMatrix e ρ₂ := by
  intro e ρ₂
  have hMem (x : Bus B) : compOf H hH x = c ↔ x ∈ Set.range e := by
    have h1 : x ∈ compSet H hH c ↔ x ∈ ({u, v} : Finset (Bus B)) := by rw [hc]
    simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at h1
    rw [h1]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨q, rfl⟩
      fin_cases q
      · exact Or.inl rfl
      · exact Or.inr rfl
  ext a b
  rw [componentBlock_apply]
  by_cases ha : compOf H hH a = c
  · by_cases hb : compOf H hH b = c
    · obtain ⟨p, rfl⟩ := (hMem a).mp ha
      obtain ⟨q, rfl⟩ := (hMem b).mp hb
      simp only [ha, hb, and_self, ↓reduceIte, embedMatrix_image, ρ₂]
    · have hnb : b ∉ Set.range e := fun h => hb ((hMem b).mpr h)
      simp only [ha, hb, and_false, ↓reduceIte]
      exact (embedMatrix_off_range e ρ₂ a b (Or.inr hnb)).symm
  · have hna : a ∉ Set.range e := fun h => ha ((hMem a).mpr h)
    simp only [ha, false_and, ↓reduceIte]
    exact (embedMatrix_off_range e ρ₂ a b (Or.inl hna)).symm

private theorem principal_submatrix_posSemidef {M : Type*} [Fintype M] [DecidableEq M]
    (e : Qubit ↪ M) (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    Matrix.PosSemidef (fun a b : Qubit => ρ (e a) (e b)) := by
  let S : CMatrix M Qubit := fun i a => if i = e a then 1 else 0
  have hEq : (fun a b : Qubit => ρ (e a) (e b)) = Sᴴ * ρ * S := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, S]
    rw [Finset.sum_eq_single (e b)]
    · rw [Finset.sum_eq_single (e a)]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [hEq]
  exact hρ.conjTranspose_mul_mul_same S

omit [Nonempty B] in
private theorem matching_component_singleton_or_pair {H : CMatrix (Bus B) (Bus B)}
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (c : GraphComp H hH) :
    (∃ i : Bus B, compSet H hH c = {i} ∧ ∀ j, H i j = 0) ∨
      (∃ u v : Bus B, u ≠ v ∧ H u v ≠ 0 ∧ compSet H hH c = {u, v}) := by
  obtain ⟨i, hi⟩ := compSet_nonempty H hH c
  have hLe : (compSet H hH c).card ≤ 2 := hSmall c
  have hPos : 0 < (compSet H hH c).card := Finset.card_pos.mpr ⟨i, hi⟩
  have hCases : (compSet H hH c).card = 1 ∨ (compSet H hH c).card = 2 := by omega
  rcases hCases with h1 | h2
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    left
    refine ⟨x, hx, fun j => ?_⟩
    by_cases hxj : x = j
    · subst j; exact hDiag x
    · by_contra hnz
      have hxc : compOf H hH x = c := by
        have hmem : x ∈ compSet H hH c := by rw [hx]; simp
        exact (Finset.mem_filter.mp hmem).2
      have hReach : compOf H hH x = compOf H hH j :=
        (compOf_eq_iff H hH x j).mpr (Relation.ReflTransGen.single ⟨hxj, hnz⟩)
      have hjMem : j ∈ compSet H hH c := by
        simp [compSet, ← hReach, hxc]
      rw [hx, Finset.mem_singleton] at hjMem
      exact hxj hjMem.symm
  · obtain ⟨u, v, huv, hSet⟩ := Finset.card_eq_two.mp h2
    right
    have huc : compOf H hH u = c :=
      (Finset.mem_filter.mp (show u ∈ compSet H hH c by rw [hSet]; simp)).2
    have hvc : compOf H hH v = c :=
      (Finset.mem_filter.mp (show v ∈ compSet H hH c by rw [hSet]; simp)).2
    have hPath : graphReach H u v := (compOf_eq_iff H hH u v).mp (huc.trans hvc.symm)
    have hEdge : H u v ≠ 0 := by
      rcases Relation.ReflTransGen.cases_head hPath with rfl | ⟨b, hab, _⟩
      · exact (huv rfl).elim
      · have hbc : compOf H hH b = c := by
          have := (compOf_eq_iff H hH u b).mpr (Relation.ReflTransGen.single hab)
          exact this.symm.trans huc
        have hbMem : b ∈ compSet H hH c := by simp [compSet, hbc]
        rw [hSet, Finset.mem_insert, Finset.mem_singleton] at hbMem
        rcases hbMem with rfl | rfl
        · exact (hab.1 rfl).elim
        · exact hab.2
    exact ⟨u, v, huv, hEdge, hSet⟩

/-- **Gap C Main Theorem (Component-by-Component Full-Cone Native PPT):**
For ANY Strict B2 matching context (`|C| ≤ 2`, arbitrary finite nonempty `B`),
singleton PPT + 2-vertex phase-edge PPT implies full-cone native PPT for EVERY
positive semidefinite mediator input `ρ ⪰ 0`. -/
theorem strictB2_matching_full_cone_ppt_of_components (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hSing : ∀ i : Bus B, (∀ j, H i j = 0) → (terminalPT ctx (Matrix.single i i 1)).PosSemidef)
    (hEdge : ∀ (e : Qubit ↪ Bus B), H (e 0) (e 1) ≠ 0 →
      ∀ ρ₂ : QMat, ρ₂.PosSemidef → (terminalPT ctx (embedMatrix e ρ₂)).PosSemidef)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  rw [terminalPT, strictB2_componentPinch_eq ctx H hH hKer ctx.T ctx.hT_mem ρ,
    partialTranspose_finset_sum]
  refine posSemidef_finset_sum Finset.univ _ fun c _ => ?_
  change (terminalPT ctx (componentBlock (compOf H hH) c ρ)).PosSemidef
  rcases matching_component_singleton_or_pair hH hDiag hSmall c with
    ⟨i, hSet, hIso⟩ | ⟨u, v, huv, hHuv, hSet⟩
  · rw [componentBlock_singleton hH c i hSet ρ, terminalPT_smul]
    exact (hSing i hIso).smul (show (0 : ℂ) ≤ ρ i i from hρ.diag_nonneg)
  · rw [componentBlock_pair hH c u v huv hSet ρ]
    let e : Qubit ↪ Bus B :=
      ⟨fun q => if q = 0 then u else v, by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all⟩
    exact hEdge e (by simpa [e] using hHuv) _ (principal_submatrix_posSemidef e ρ hρ)

/-- **Gap C Zero-Phase Corollary:**
Whenever `terminalPT ctx H = 0` and every diagonal basis state `E_{ii}` is PPT,
the entire native PSD mediator cone `ρ ⪰ 0` is PPT. -/
theorem strictB2_full_cone_ppt_of_diag_and_phase_zero (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hPhaseZero : terminalPT ctx H = 0)
    (hDiagPPT : ∀ i : Bus B, (terminalPT ctx (Matrix.single i i 1)).PosSemidef)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  rw [strictB2_terminalPT_decomposition ctx H hH hDiag hNe hKer ρ, hPhaseZero, smul_zero, add_zero]
  refine posSemidef_finset_sum Finset.univ _ fun i _ => ?_
  exact (hDiagPPT i).smul (show (0 : ℂ) ≤ ρ i i from hρ.diag_nonneg)

/-- **Gap C Direct Lift of `EqMatchZControl` Routed-Pair PPT to Full-Cone Native `ρ ⪰ 0`:**
If every singleton is covered by an admitted off-phase routed pair (feeding
`eq_tilted_off_phase_routed_pair_word_ppt`) and every phase edge is PPT, then
every full-support native PSD input `ρ ⪰ 0` is PPT. -/
theorem eq_tilted_full_cone_ppt_of_routed_singleton_and_edge_cover
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hSingCover : ∀ i : Bus B, (∀ j, h.H i j = 0) →
      ∃ (e : Qubit ↪ Bus B), e 0 = i ∧ h.H (e 0) (e 1) = 0 ∧
        ∃ (S : Gate (Bus B)), S ∈ ctx.G ∧
          ∃ (η : Qubit → Qubit → ℂ), (∀ a m, η a m * star (η a m) = 1) ∧
            RestrictsToEdge e S (phaseExchange η) ∧
            ∃ (ws : List (Gate (Bus B))), ws.prod = ctx.T ∧
              ∀ W ∈ ws, W ∈ ctx.G ∧
                ∃ (p : Bool) (F : Qubit → Qubit → QMat),
                  (∀ a k, (F a k)ᴴ * F a k = 1) ∧ RestrictsToEdge e W (routedEdge p F))
    (hEdge : ∀ (e : Qubit ↪ Bus B), h.H (e 0) (e 1) ≠ 0 →
      ∀ ρ₂ : QMat, ρ₂.PosSemidef → (terminalPT ctx (embedMatrix e ρ₂)).PosSemidef)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  refine strictB2_matching_full_cone_ppt_of_components ctx h.H h.hermitian h.diagonal_zero
    h.kernel h.small (fun i hIso => ?_) hEdge ρ hρ
  obtain ⟨e, he0, hOff, S, hS, η, hη, hSform, ws, hProd, hWs⟩ := hSingCover i hIso
  have hE00 : (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ)).PosSemidef := by
    let v : Qubit → ℂ := ![1, 0]
    have hEq : Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) = Matrix.vecMulVec v (star v) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [v, Matrix.vecMulVec_apply]
    rw [hEq]
    exact Matrix.posSemidef_vecMulVec_self_star v
  have hEmbed : embedMatrix e (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ)) =
      Matrix.single i i 1 := by
    ext a b
    by_cases ha : a ∈ Set.range e
    · by_cases hb : b ∈ Set.range e
      · obtain ⟨p, rfl⟩ := ha
        obtain ⟨q, rfl⟩ := hb
        have hne : e 1 ≠ i := by rw [← he0]; exact e.injective.ne (by decide)
        rw [embedMatrix_image]
        fin_cases p <;> fin_cases q <;> simp [he0, hne.symm]
      · rw [embedMatrix_off_range e _ a b (Or.inr hb)]
        have hbi : b ≠ i := fun hEq => hb ⟨0, he0.trans hEq.symm⟩
        simp [hbi.symm]
    · rw [embedMatrix_off_range e _ a b (Or.inl ha)]
      have hai : a ≠ i := fun hEq => ha ⟨0, he0.trans hEq.symm⟩
      simp [hai.symm]
  have hPPT := eq_tilted_off_phase_routed_pair_word_ppt ctx h e hOff S hS η hη hSform
    ws hWs _ hE00
  rw [hProd, hEmbed] at hPPT
  exact hPPT

/-! ## Section 2: Gap B Core Algebra — `L_ℂ(H)` Symmetry⇒Commutation & `2 × 2` Simultaneous Diagonalization -/

/-- On any matching graph (`|C| ≤ 2`), `H * H` is strictly diagonal (`(H * H) i j = 0` for `i ≠ j`). -/
theorem strictB2_matching_H_sq_offdiag_zero {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (i j : M) (hij : i ≠ j) :
    (H * H) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : H i k = 0
  · rw [hik, zero_mul]
  · by_cases hkj : H k j = 0
    · rw [hkj, mul_zero]
    · exfalso
      have hne1 : i ≠ k := fun h => hik (h ▸ hDiag i)
      have hne2 : k ≠ j := fun h => hkj (h ▸ hDiag k)
      let c := compOf H hH i
      have hiM : i ∈ compSet H hH c := by simp [compSet, c]
      have hkM : k ∈ compSet H hH c := by
        have := (compOf_eq_iff H hH i k).mpr (Relation.ReflTransGen.single ⟨hne1, hik⟩)
        simp [compSet, c, this.symm]
      have hjM : j ∈ compSet H hH c := by
        have h1 := (compOf_eq_iff H hH i k).mpr (Relation.ReflTransGen.single ⟨hne1, hik⟩)
        have h2 := (compOf_eq_iff H hH k j).mpr (Relation.ReflTransGen.single ⟨hne2, hkj⟩)
        simp [compSet, c, (h1.trans h2).symm]
      have hSub : ({i, k, j} : Finset M) ⊆ compSet H hH c := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hCard3 : ({i, k, j} : Finset M).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne2]
        simp [hne1, hij]
      have hLe := Finset.card_le_card hSub
      have hS := hSmall c
      omega

/-- **6-Line Matching Symmetry⇒Commutation Law:**
On any matching `H` (`|C| ≤ 2`), if `A, B ∈ L_ℂ(H)` and `A * B ∈ L_ℂ(H)`, then `A * B = B * A`! -/
theorem strictB2_matching_commute_of_mul_mem {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    {A B : CMatrix M M} (hA : InStrictB2L H A) (hB : InStrictB2L H B)
    (hAB : InStrictB2L H (A * B)) :
    A * B = B * A := by
  rcases hA with ⟨dA, cA, rfl⟩
  rcases hB with ⟨dB, cB, rfl⟩
  rcases hAB with ⟨dAB, cAB, hEq⟩
  have hMul (d1 d2 : M → ℂ) (c1 c2 : ℂ) (i j : M) (hij : i ≠ j) :
      ((Matrix.diagonal d1 + c1 • H) * (Matrix.diagonal d2 + c2 • H)) i j =
        (c2 * d1 i + c1 * d2 j) * H i j := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij,
      strictB2_matching_H_sq_offdiag_zero H hH hDiag hSmall i j hij, smul_eq_mul,
      zero_add, mul_zero, add_zero]
    ring
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, hDiag i,
      smul_eq_mul, mul_zero, zero_mul, add_zero]
    ring
  · rw [hMul dA dB cA cB i j hij, hMul dB dA cB cA i j hij]
    by_cases hHij : H i j = 0
    · simp [hHij]
    · have hHji : H j i ≠ 0 := by
        have hSym : H j i = star (H i j) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
        rw [hSym]
        exact star_ne_zero.mpr hHij
      have h1 := congrFun (congrFun hEq i) j
      have h2 := congrFun (congrFun hEq j) i
      rw [hMul dA dB cA cB i j hij] at h1
      rw [hMul dA dB cA cB j i (Ne.symm hij)] at h2
      simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij), zero_add, Matrix.smul_apply, smul_eq_mul] at h1 h2
      have hEq1 : cB * dA i + cA * dB j = cAB := mul_right_cancel₀ hHij h1
      have hEq2 : cB * dA j + cA * dB i = cAB := mul_right_cancel₀ hHji h2
      rw [hEq1, show cA * dB i + cB * dA j = cAB by linear_combination hEq2]

/-- Adjoint variant: if `A, B ∈ L_ℂ(H)`, `Bᴴ * B = 1`, and `Bᴴ * A ∈ L_ℂ(H)`, then `A * B = B * A`. -/
theorem strictB2_matching_commute_of_adj_mul_mem {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    {A B : CMatrix M M} (hA : InStrictB2L H A) (hB : InStrictB2L H B)
    (hBU : Bᴴ * B = 1) (hBA : InStrictB2L H (Bᴴ * A)) :
    A * B = B * A := by
  have hBAdj : InStrictB2L H Bᴴ := inStrictB2L_conjTranspose hH hB
  have hCommAdj : Bᴴ * A = A * Bᴴ :=
    strictB2_matching_commute_of_mul_mem H hH hDiag hSmall hBAdj hA hBA
  have hBR : B * Bᴴ = 1 := mul_eq_one_comm.mp hBU
  calc
    A * B = (B * Bᴴ) * A * B := by rw [hBR, Matrix.one_mul]
    _ = B * (Bᴴ * A) * B := by simp only [Matrix.mul_assoc]
    _ = B * (A * Bᴴ) * B := by rw [hCommAdj]
    _ = B * A * (Bᴴ * B) := by simp only [Matrix.mul_assoc]
    _ = B * A := by rw [hBU, Matrix.mul_one]

/-- Every `2 × 2` unitary matrix is unitarily diagonalizable. -/
private theorem qubit_unitary_diag (A : QMat) (hAU : Aᴴ * A = 1) :
    ∃ (V : QMat) (d : Qubit → ℂ), Vᴴ * V = 1 ∧ Vᴴ * A * V = Matrix.diagonal d := by
  have hAR : A * Aᴴ = 1 := mul_eq_one_comm.mp hAU
  let trA : ℂ := A 0 0 + A 1 1
  let detA : ℂ := A 0 0 * A 1 1 - A 0 1 * A 1 0
  let p : Polynomial ℂ :=
    Polynomial.X ^ 2 - Polynomial.C trA * Polynomial.X + Polynomial.C detA
  have hpDeg : p.degree ≠ 0 := by
    have hX2 : (Polynomial.X ^ 2 : Polynomial ℂ).degree = 2 := by
      rw [Polynomial.degree_X_pow]; rfl
    have hCX : (Polynomial.C trA * Polynomial.X : Polynomial ℂ).degree < (2 : WithBot ℕ) := by
      have h1 : (Polynomial.C trA * Polynomial.X : Polynomial ℂ).degree ≤
          (Polynomial.C trA).degree + (Polynomial.X : Polynomial ℂ).degree :=
        Polynomial.degree_mul_le _ _
      have h2 : (Polynomial.C trA).degree + (Polynomial.X : Polynomial ℂ).degree ≤ (0 : WithBot ℕ) + 1 := by
        rw [Polynomial.degree_X]
        exact add_le_add (Polynomial.degree_C_le : (Polynomial.C trA).degree ≤ (0 : WithBot ℕ)) le_rfl
      exact (h1.trans h2).trans_lt (by decide)
    have h1 : (Polynomial.X ^ 2 - Polynomial.C trA * Polynomial.X : Polynomial ℂ).degree = 2 := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · exact hX2
      · rw [hX2]; exact hCX
    have h2 : p.degree = 2 := by
      dsimp only [p]
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact h1
      · rw [h1]; exact Polynomial.degree_C_le.trans_lt (by decide)
    rw [h2]; decide
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root p hpDeg
  have hChar : (A 0 0 - lam) * (A 1 1 - lam) - A 0 1 * A 1 0 = 0 := by
    simp only [Polynomial.IsRoot.def, p, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      trA, detA] at hlam
    linear_combination hlam
  -- Construct a nonzero eigenvector `v` of `A` with eigenvalue `lam`.
  have hEig : ∃ v : Qubit → ℂ, (v 0 ≠ 0 ∨ v 1 ≠ 0) ∧ A *ᵥ v = lam • v := by
    by_cases h01 : A 0 1 ≠ 0
    · refine ⟨![A 0 1, lam - A 0 0], Or.inl h01, ?_⟩
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination -hChar
    · push_neg at h01
      rw [h01, zero_mul, sub_zero] at hChar
      rcases mul_eq_zero.mp hChar with h0 | h1
      · have h10 : A 1 0 = 0 := by
          have hRow0 := congrFun (congrFun hAR 0) 0
          have hCol0 := congrFun (congrFun hAU 0) 0
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
            Fin.sum_univ_two, h01, star_zero, mul_zero, add_zero] at hRow0 hCol0
          have hSq : star (A 1 0) * A 1 0 = 0 := by
            linear_combination hCol0 - hRow0
          have hNS : Complex.normSq (A 1 0) = 0 := by
            have := congrArg Complex.re hSq
            rw [mul_comm] at this
            change (A 1 0 * starRingEnd ℂ (A 1 0)).re = Complex.re 0 at this
            rw [Complex.mul_conj] at this
            simpa using this
          exact Complex.normSq_eq_zero.mp hNS
        refine ⟨![1, 0], Or.inl one_ne_zero, ?_⟩
        ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
          linear_combination h0
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]
      · refine ⟨![0, 1], Or.inr one_ne_zero, ?_⟩
        ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          linear_combination h1
  obtain ⟨v, hvNe, hvEig⟩ := hEig
  let r : ℝ := Real.sqrt (Complex.normSq (v 0) + Complex.normSq (v 1))
  have hr2Pos : 0 < Complex.normSq (v 0) + Complex.normSq (v 1) := by
    rcases hvNe with h0 | h1
    · linarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (v 1)]
    · linarith [Complex.normSq_nonneg (v 0), Complex.normSq_pos.mpr h1]
  have hrPos : 0 < r := Real.sqrt_pos.mpr hr2Pos
  have hrNe : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrPos.ne'
  have hrSq : (r : ℂ) * (r : ℂ) = (Complex.normSq (v 0) + Complex.normSq (v 1) : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt hr2Pos.le
  let u : Qubit → ℂ := ((r : ℂ)⁻¹) • v
  have hNormEq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
    rw [mul_comm]
    exact Complex.mul_conj z
  have huNorm : star (u 0) * u 0 + star (u 1) * u 1 = 1 := by
    have hStarR : star (r : ℂ) = (r : ℂ) := by simp
    have h0 : star (u 0) * u 0 = ((r : ℂ) * (r : ℂ))⁻¹ * (Complex.normSq (v 0) : ℂ) := by
      calc
        star (u 0) * u 0 = ((r : ℂ) * (r : ℂ))⁻¹ * (star (v 0) * v 0) := by
          simp only [u, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀, hStarR]
          ring
        _ = ((r : ℂ) * (r : ℂ))⁻¹ * (Complex.normSq (v 0) : ℂ) := by rw [hNormEq]
    have h1 : star (u 1) * u 1 = ((r : ℂ) * (r : ℂ))⁻¹ * (Complex.normSq (v 1) : ℂ) := by
      calc
        star (u 1) * u 1 = ((r : ℂ) * (r : ℂ))⁻¹ * (star (v 1) * v 1) := by
          simp only [u, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀, hStarR]
          ring
        _ = ((r : ℂ) * (r : ℂ))⁻¹ * (Complex.normSq (v 1) : ℂ) := by rw [hNormEq]
    rw [h0, h1, ← mul_add, ← hrSq, inv_mul_cancel₀ (mul_ne_zero hrNe hrNe)]
  have huEig : A *ᵥ u = lam • u := by
    dsimp only [u]
    rw [Matrix.mulVec_smul, hvEig, smul_comm]
  let w : Qubit → ℂ := ![-star (u 1), star (u 0)]
  let V : QMat := Matrix.of ![![u 0, w 0], ![u 1, w 1]]
  have hVU : Vᴴ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, w, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · exact huNorm
    · ring
    · ring
    · change u 1 * star (u 1) + u 0 * star (u 0) = 1
      linear_combination huNorm
  let D : QMat := Vᴴ * A * V
  have hDU : Dᴴ * D = 1 := by
    calc
      Dᴴ * D = (Vᴴ * Aᴴ * V) * (Vᴴ * A * V) := by
        simp [D, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Vᴴ * Aᴴ * (V * Vᴴ) * A * V := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * (Aᴴ * A) * V := by rw [mul_eq_one_comm.mp hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAU, Matrix.mul_one, hVU]
  have hDR : D * Dᴴ = 1 := mul_eq_one_comm.mp hDU
  have hDcol0 (i : Qubit) : D i 0 = if i = 0 then lam else 0 := by
    have hAV : (A * V) 0 0 = lam * u 0 ∧ (A * V) 1 0 = lam * u 1 := by
      have h0 := congrFun huEig 0
      have h1 := congrFun huEig 1
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two] at h0 h1
      exact ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two, V] using h0,
        by simpa [Matrix.mul_apply, Fin.sum_univ_two, V] using h1⟩
    have hDmul : D = Vᴴ * (A * V) := by simp only [D, Matrix.mul_assoc]
    fin_cases i
    · rw [hDmul]
      dsimp only
      change (Vᴴ * (A * V)) 0 0 = lam
      rw [Matrix.mul_apply, Fin.sum_univ_two, hAV.1, hAV.2]
      change star (u 0) * (lam * u 0) + star (u 1) * (lam * u 1) = lam
      calc
        _ = lam * (star (u 0) * u 0 + star (u 1) * u 1) := by ring
        _ = lam := by rw [huNorm, mul_one]
    · rw [hDmul]
      dsimp only
      change (Vᴴ * (A * V)) 1 0 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hAV.1, hAV.2]
      change star (w 0) * (lam * u 0) + star (w 1) * (lam * u 1) = 0
      simp [w]; ring
  have hD01 : D 0 1 = 0 := by
    have h00 : D 0 0 = lam := by simpa using hDcol0 0
    have h10 : D 1 0 = 0 := by simpa using hDcol0 1
    have hRow0 := congrFun (congrFun hDR 0) 0
    have hCol0 := congrFun (congrFun hDU 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two, h00, h10, star_zero, mul_zero, add_zero] at hRow0 hCol0
    have hSq : D 0 1 * star (D 0 1) = 0 := by linear_combination hRow0 - hCol0
    have hNS : Complex.normSq (D 0 1) = 0 := by
      have := congrArg Complex.re hSq
      change (D 0 1 * starRingEnd ℂ (D 0 1)).re = Complex.re 0 at this
      rw [Complex.mul_conj] at this
      simpa using this
    exact Complex.normSq_eq_zero.mp hNS
  refine ⟨V, ![lam, D 1 1], hVU, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, hDcol0 0, hDcol0 1, hD01]

/-- **Simultaneous Diagonalization of Commuting `2 × 2` Unitaries:**
Any two commuting `2 × 2` unitaries `A, B : QMat` are simultaneously diagonalized by
a single `2 × 2` unitary `V : QMat`. -/
theorem qubit_commuting_unitaries_simultaneous_diag (A B : QMat)
    (hAU : Aᴴ * A = 1) (hBU : Bᴴ * B = 1) (hComm : A * B = B * A) :
    ∃ (V : QMat) (α β : Qubit → ℂ),
      Vᴴ * V = 1 ∧ Vᴴ * A * V = Matrix.diagonal α ∧ Vᴴ * B * V = Matrix.diagonal β := by
  obtain ⟨V1, α, hV1U, hV1A⟩ := qubit_unitary_diag A hAU
  have hV1R : V1 * V1ᴴ = 1 := mul_eq_one_comm.mp hV1U
  by_cases hEq : α 0 = α 1
  · have hScalar : A = α 0 • (1 : QMat) := by
      have hDiagEq : Matrix.diagonal α = α 0 • (1 : QMat) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hEq]
      rw [hDiagEq] at hV1A
      calc
        A = (V1 * V1ᴴ) * A * (V1 * V1ᴴ) := by rw [hV1R, Matrix.one_mul, Matrix.mul_one]
        _ = V1 * (V1ᴴ * A * V1) * V1ᴴ := by simp only [Matrix.mul_assoc]
        _ = V1 * (α 0 • (1 : QMat)) * V1ᴴ := by rw [hV1A]
        _ = α 0 • (V1 * V1ᴴ) := by simp
        _ = α 0 • (1 : QMat) := by rw [hV1R]
    obtain ⟨V2, β, hV2U, hV2B⟩ := qubit_unitary_diag B hBU
    refine ⟨V2, fun _ => α 0, β, hV2U, ?_, hV2B⟩
    rw [hScalar, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV2U]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · let B' : QMat := V1ᴴ * B * V1
    have hComm' : Matrix.diagonal α * B' = B' * Matrix.diagonal α := by
      rw [← hV1A]
      simp only [B']
      calc
        V1ᴴ * A * V1 * (V1ᴴ * B * V1) = V1ᴴ * A * (V1 * V1ᴴ) * B * V1 := by
          simp only [Matrix.mul_assoc]
        _ = V1ᴴ * (A * B) * V1 := by rw [hV1R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = V1ᴴ * (B * A) * V1 := by rw [hComm]
        _ = V1ᴴ * B * (V1 * V1ᴴ) * A * V1 := by
          rw [hV1R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = V1ᴴ * B * V1 * (V1ᴴ * A * V1) := by simp only [Matrix.mul_assoc]
    have hB01 : B' 0 1 = 0 := by
      have h := congrFun (congrFun hComm' 0) 1
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
      exact (mul_eq_zero.mp (show (α 0 - α 1) * B' 0 1 = 0 by linear_combination h)).resolve_left
        (sub_ne_zero.mpr hEq)
    have hB10 : B' 1 0 = 0 := by
      have h := congrFun (congrFun hComm' 1) 0
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
      exact (mul_eq_zero.mp (show (α 1 - α 0) * B' 1 0 = 0 by linear_combination h)).resolve_left
        (sub_ne_zero.mpr (Ne.symm hEq))
    refine ⟨V1, α, ![B' 0 0, B' 1 1], hV1U, hV1A, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [B', hB01, hB10]

/-! ## Section 3: Gap B — Complete Unconditional Closure of ALL Matter-Diagonal Local Words
(Including Scalar Reached Sign, Singletons, Non-X-State `ω`, Product Output Frames, & Full-Support `ρ`) -/

private def matterBlockDiag (W : Gate (Bus B)) (p : Path) : CMatrix (Bus B) (Bus B) :=
  fun i j => W (p, i) (p, j)

omit [DecidableEq B] [Nonempty B] in
private theorem matterBlockDiag_mul {W1 W2 : Gate (Bus B)}
    (h1 : PreservesMatterLabels W1) (p : Path) :
    matterBlockDiag (W1 * W2) p = matterBlockDiag W1 p * matterBlockDiag W2 p := by
  ext i j
  dsimp only [matterBlockDiag]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p]
  · rfl
  · intro q _ hqp
    exact Finset.sum_eq_zero fun k _ => by rw [h1 p q i k hqp.symm, zero_mul]
  · simp

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem matterBlockDiag_conjTranspose (W : Gate (Bus B)) (p : Path) :
    matterBlockDiag Wᴴ p = (matterBlockDiag W p)ᴴ := rfl

omit [Nonempty B] in
private theorem matterBlockDiag_unitary_left {W : Gate (Bus B)}
    (hW : PreservesMatterLabels W) (hU : Wᴴ * W = 1) (p : Path) :
    (matterBlockDiag W p)ᴴ * matterBlockDiag W p = 1 := by
  have hAdj : PreservesMatterLabels Wᴴ := by
    intro q r i j hqr
    rw [Matrix.conjTranspose_apply, hW r q j i hqr.symm, star_zero]
  rw [← matterBlockDiag_conjTranspose, ← matterBlockDiag_mul hAdj, hU]
  ext i j; simp [matterBlockDiag, Matrix.one_apply]

omit [DecidableEq B] [Nonempty B] in
private theorem partialTraceRight_matterDiag_entry (W : Gate (Bus B))
    (hW : PreservesMatterLabels W) (ω : CMatrix Path Path) (X : CMatrix (Bus B) (Bus B))
    (p q : Path) :
    partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ) p q =
      ω p q * ((matterBlockDiag W q)ᴴ * matterBlockDiag W p * X).trace := by
  have hL (r : Path) (j : Bus B) (k : Bus B) :
      (W * (ω ⊗ₖ X)) (p, k) (r, j) = ω p r * (matterBlockDiag W p * X) k j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p]
    · simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, matterBlockDiag, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    · intro s _ hsp
      exact Finset.sum_eq_zero fun l _ => by rw [hW p s k l hsp.symm, zero_mul]
    · simp
  dsimp only [partialTraceRight]
  have hInner (k : Bus B) :
      ((W * (ω ⊗ₖ X) * Wᴴ) (p, k) (q, k)) =
        ω p q * (∑ j : Bus B, (matterBlockDiag W p * X) k j * (matterBlockDiag W q)ᴴ j k) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hL q j k, mul_assoc]; rfl
    · intro r _ hrq
      exact Finset.sum_eq_zero fun j _ => by
        rw [Matrix.conjTranspose_apply, hW q r k j hrq.symm, star_zero, mul_zero]
    · simp
  simp_rw [hInner]
  rw [← Finset.mul_sum]
  congr 1
  calc
    (∑ k : Bus B, ∑ j : Bus B, (matterBlockDiag W p * X) k j * (matterBlockDiag W q)ᴴ j k)
        = (matterBlockDiag W p * X * (matterBlockDiag W q)ᴴ).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ = ((matterBlockDiag W q)ᴴ * (matterBlockDiag W p * X)).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((matterBlockDiag W q)ᴴ * matterBlockDiag W p * X).trace := by
          rw [Matrix.mul_assoc]

/-- **Gap B Case 1 (Zero Alice Single Flips):**
If `ω (0,0) (1,0) = 0` and `ω (0,1) (1,1) = 0`, then EVERY matter-diagonal unitary `T`
yields a PPT output for EVERY positive semidefinite mediator input `ρ ⪰ 0` (even for
non-commuting / CZ-like phase gates!), via the exact intertwiner `T' = diag(T_{01}, T_{00}, T_{11}, T_{10})`. -/
theorem matter_diagonal_ppt_of_zero_alice_single_flip (ctx : QuantumContext B)
    (hA0 : ctx.ω.matrix (0, 0) (1, 0) = 0) (hA1 : ctx.ω.matrix (0, 1) (1, 1) = 0)
    (W : Gate (Bus B)) (hW : PreservesMatterLabels W) (hWU : Wᴴ * W = 1)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let flipB : Path → Path := fun p => (p.1, if p.2 = 0 then 1 else 0)
  let W' : Gate (Bus B) := fun ⟨p, i⟩ ⟨q, j⟩ => if p = q then matterBlockDiag W (flipB p) i j else 0
  have hW'Pres : PreservesMatterLabels W' := by
    intro p q i j hpq; simp [W', hpq]
  have hW'Block (p : Path) : matterBlockDiag W' p = matterBlockDiag W (flipB p) := by
    ext i j; simp [matterBlockDiag, W']
  have hA0r : ctx.ω.matrix (1, 0) (0, 0) = 0 := by
    have := congrFun (congrFun ctx.ω.positive.isHermitian.eq (1, 0)) (0, 0)
    simpa [Matrix.conjTranspose_apply, hA0] using this.symm
  have hA1r : ctx.ω.matrix (1, 1) (0, 1) = 0 := by
    have := congrFun (congrFun ctx.ω.positive.isHermitian.eq (1, 1)) (0, 1)
    simpa [Matrix.conjTranspose_apply, hA1] using this.symm
  have hDiagU (p : Path) : (matterBlockDiag W p)ᴴ * matterBlockDiag W p = 1 :=
    matterBlockDiag_unitary_left hW hWU p
  have hEq :
      Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ)) =
        partialTraceRight (W' * (Classification.partialTranspose ctx.ω.matrix ⊗ₖ ρ) * W'ᴴ) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    change partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ) (a, d) (c, b) = _
    rw [partialTraceRight_matterDiag_entry W hW, partialTraceRight_matterDiag_entry W' hW'Pres,
      hW'Block, hW'Block]
    change ctx.ω.matrix (a, d) (c, b) * _ = ctx.ω.matrix (a, d) (c, b) * _
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [flipB, hA0, hA1, hA0r, hA1r, hDiagU]
  rw [hEq]
  have hωPT : (Classification.partialTranspose ctx.ω.matrix).PosSemidef :=
    Classification.separable_partialTranspose_positive ctx.ω.matrix ctx.hSep
  exact partialTraceRight_posSemidef ((hωPT.kronecker hρ).mul_mul_conjTranspose_same W')

/-- **Gap B Case 2 (Zero Bob Single Flips):**
If `ω (0,0) (0,1) = 0` and `ω (1,0) (1,1) = 0`, then EVERY matter-diagonal unitary `T`
yields a PPT output for EVERY positive semidefinite mediator input `ρ ⪰ 0`, via the
dual intertwiner `T'' = diag(T_{10}, T_{11}, T_{00}, T_{01})` on `partialTransposeA`. -/
theorem matter_diagonal_ppt_of_zero_bob_single_flip (ctx : QuantumContext B)
    (hB0 : ctx.ω.matrix (0, 0) (0, 1) = 0) (hB1 : ctx.ω.matrix (1, 0) (1, 1) = 0)
    (W : Gate (Bus B)) (hW : PreservesMatterLabels W) (hWU : Wᴴ * W = 1)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let flipA : Path → Path := fun p => (if p.1 = 0 then 1 else 0, p.2)
  let W'' : Gate (Bus B) := fun ⟨p, i⟩ ⟨q, j⟩ => if p = q then matterBlockDiag W (flipA p) i j else 0
  have hW''Pres : PreservesMatterLabels W'' := by
    intro p q i j hpq; simp [W'', hpq]
  have hW''Block (p : Path) : matterBlockDiag W'' p = matterBlockDiag W (flipA p) := by
    ext i j; simp [matterBlockDiag, W'']
  have hB0r : ctx.ω.matrix (0, 1) (0, 0) = 0 := by
    have := congrFun (congrFun ctx.ω.positive.isHermitian.eq (0, 1)) (0, 0)
    simpa [Matrix.conjTranspose_apply, hB0] using this.symm
  have hB1r : ctx.ω.matrix (1, 1) (1, 0) = 0 := by
    have := congrFun (congrFun ctx.ω.positive.isHermitian.eq (1, 1)) (1, 0)
    simpa [Matrix.conjTranspose_apply, hB1] using this.symm
  have hDiagU (p : Path) : (matterBlockDiag W p)ᴴ * matterBlockDiag W p = 1 :=
    matterBlockDiag_unitary_left hW hWU p
  have hEq :
      partialTransposeA (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ)) =
        partialTraceRight (W'' * (partialTransposeA ctx.ω.matrix ⊗ₖ ρ) * W''ᴴ) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    change partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ) (c, b) (a, d) = _
    rw [partialTraceRight_matterDiag_entry W hW, partialTraceRight_matterDiag_entry W'' hW''Pres,
      hW''Block, hW''Block]
    change ctx.ω.matrix (c, b) (a, d) * _ = ctx.ω.matrix (c, b) (a, d) * _
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [flipA, hB0, hB1, hB0r, hB1r, hDiagU]
  rw [partialTranspose_eq_transpose_partialTransposeA, hEq]
  have hωPT : (Classification.partialTranspose ctx.ω.matrix).PosSemidef :=
    Classification.separable_partialTranspose_positive ctx.ω.matrix ctx.hSep
  have hωPTA : (partialTransposeA ctx.ω.matrix).PosSemidef := by
    have hT : partialTransposeA ctx.ω.matrix = (Classification.partialTranspose ctx.ω.matrix).transpose := by
      ext ⟨a, b⟩ ⟨c, d⟩; rfl
    rw [hT]
    exact hωPT.transpose
  exact (partialTraceRight_posSemidef ((hωPTA.kronecker hρ).mul_mul_conjTranspose_same W'')).transpose

/-- Relative matter-diagonal blocks of any admitted `W ∈ ctx.G` lie in `L_ℂ(H)` whenever
the corresponding entry `ω p q` is nonzero. -/
private theorem matterBlockDiag_rel_inStrictB2L (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (W : Gate (Bus B)) (hW : W ∈ ctx.G) (hPres : PreservesMatterLabels W)
    (p q : Path) (hω : ctx.ω.matrix p q ≠ 0) :
    InStrictB2L h.H ((matterBlockDiag W q)ᴴ * matterBlockDiag W p) := by
  apply mem_L_complex_of_ann_kern h.H h.diagonal_zero h.nonzero
  intro X hXdiag hTrH
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T X := (h.kernel X).mpr ⟨hXdiag, hTrH⟩
  have hAnn := congrFun (congrFun (ctx.hAnn W hW X hKer).1 p) q
  rw [partialTraceRight_matterDiag_entry W hPres, Matrix.zero_apply] at hAnn
  exact (mul_eq_zero.mp hAnn).resolve_left hω

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem siteA_matterBlockDiag_indep_B (g : SiteGate B) (a b : Qubit) :
    matterBlockDiag (localLiftA g) (a, b) = matterBlockDiag (localLiftA g) (a, 0) := by
  ext i j
  simp [matterBlockDiag, localLiftA, agLayout]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem siteB_matterBlockDiag_indep_A (g : SiteGate B) (a b : Qubit) :
    matterBlockDiag (localLiftB g) (a, b) = matterBlockDiag (localLiftB g) (0, b) := by
  ext i j
  simp [matterBlockDiag, localLiftB, bgLayout]

/-- **Gap B Core Factorization Theorem:**
When both single flips of `ctx.ω` are nonzero, EVERY matter-diagonal `localCircuit` word
factors uniformly as `blockOf (localCircuit word) p = U * F_A^{p.1} * F_B^{p.2}` with
`U, F_A, F_B` unitaries, `F_A, F_B ∈ InStrictB2L h.H`, and `F_A * F_B = F_B * F_A`! -/
theorem eq_tilted_matter_diagonal_word_factorization (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hA0 : ctx.ω.matrix (0, 0) (1, 0) ≠ 0) (hB0 : ctx.ω.matrix (0, 0) (0, 1) ≠ 0)
    (word : List (LocalLetter B))
    (hWordG : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hWordDiag : ∀ l ∈ word, PreservesMatterLabels l.toMatrix) :
    ∃ (U FA FB : CMatrix (Bus B) (Bus B)),
      Uᴴ * U = 1 ∧ FAᴴ * FA = 1 ∧ FBᴴ * FB = 1 ∧
      InStrictB2L h.H FA ∧ InStrictB2L h.H FB ∧ FA * FB = FB * FA ∧
      ∀ p : Path,
        matterBlockDiag (localCircuit word) p =
          U * (if p.1 = 0 then 1 else FA) * (if p.2 = 0 then 1 else FB) := by
  have hCross : ctx.ω.matrix (0, 0) (1, 1) ≠ 0 ∨ ctx.ω.matrix (0, 1) (1, 0) ≠ 0 := by
    by_contra hBoth
    push_neg at hBoth
    obtain ⟨h0011, h0110⟩ := hBoth
    have h1100 : ctx.ω.matrix (1, 1) (0, 0) = 0 := by
      have hH := congrFun (congrFun ctx.ω.positive.isHermitian.eq (1, 1)) (0, 0)
      simpa [Matrix.conjTranspose_apply, h0011] using hH.symm
    have h1001 : ctx.ω.matrix (1, 0) (0, 1) = 0 := by
      have hH := congrFun (congrFun ctx.ω.positive.isHermitian.eq (1, 0)) (0, 1)
      simpa [Matrix.conjTranspose_apply, h0110] using hH.symm
    have hIn : Matrix.single (0 : Qubit) 1 (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.ω.matrix :=
      (h.sliceA _).mpr (by simp)
    obtain ⟨O, hO⟩ := hIn
    have h01 : sliceA_r3 ctx.ω.matrix O 0 1 = 1 := by
      have := congrFun (congrFun hO 0) 1
      simpa [sliceALinear_r3, Matrix.single_apply] using this
    have h10 : sliceA_r3 ctx.ω.matrix O 1 0 = 0 := by
      have := congrFun (congrFun hO 1) 0
      simpa [sliceALinear_r3, Matrix.single_apply] using this
    simp only [sliceA_r3, Fin.sum_univ_two, h0011, h0110, h1100, h1001,
      zero_mul, add_zero, zero_add] at h01 h10
    have h01' : ctx.ω.matrix (0, 1) (1, 1) * (-(h.lamB : ℂ) * O 0 0 + O 1 1) = 1 := by
      have ht := tilted_blocks ctx h 0 1
      rw [ht] at h01
      linear_combination h01
    have h10' : ctx.ω.matrix (1, 1) (0, 1) * (-(h.lamB : ℂ) * O 0 0 + O 1 1) = 0 := by
      have ht := tilted_blocks ctx h 1 0
      rw [ht] at h10
      linear_combination h10
    have hNe1 : ctx.ω.matrix (0, 1) (1, 1) ≠ 0 := fun hz => by rw [hz, zero_mul] at h01'; exact zero_ne_one h01'
    have hNe2 : -(h.lamB : ℂ) * O 0 0 + O 1 1 ≠ 0 := fun hz => by rw [hz, mul_zero] at h01'; exact zero_ne_one h01'
    have hNe1' : ctx.ω.matrix (1, 1) (0, 1) ≠ 0 := by
      have hH := congrFun (congrFun ctx.ω.positive.isHermitian.eq (1, 1)) (0, 1)
      rw [Matrix.conjTranspose_apply] at hH
      rw [← hH]
      exact star_ne_zero.mpr hNe1
    exact mul_ne_zero hNe1' hNe2 h10'
  have hMem : ∀ ws : List (LocalLetter B), (∀ l ∈ ws, l.toMatrix ∈ ctx.G) →
      localCircuit ws ∈ ctx.G := by
    intro ws hws
    induction ws using List.reverseRecOn with
    | nil => simpa [localCircuit] using ctx.hG_one
    | append_singleton pre l ih =>
      rw [localCircuit_append]
      simp only [localCircuit, Matrix.one_mul]
      exact ctx.hG_mul _ (hws l (by simp)) _ (ih fun x hx => hws x (by simp [hx]))
  have hPres : ∀ ws : List (LocalLetter B), (∀ l ∈ ws, PreservesMatterLabels l.toMatrix) →
      PreservesMatterLabels (localCircuit ws) := by
    intro ws hws
    induction ws using List.reverseRecOn with
    | nil =>
      intro p q i j hpq
      simp [localCircuit, hpq]
    | append_singleton pre l ih =>
      rw [localCircuit_append]
      simp only [localCircuit, Matrix.one_mul]
      exact preservesMatterLabels_mul _ _ (hws l (by simp)) (ih fun x hx => hws x (by simp [hx]))
  induction word using List.reverseRecOn with
  | nil =>
    refine ⟨1, 1, 1, by simp, by simp, by simp,
      ⟨fun _ => 1, 0, by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩,
      ⟨fun _ => 1, 0, by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩,
      by simp, fun p => ?_⟩
    ext i j
    by_cases h1 : p.1 = 0 <;> by_cases h2 : p.2 = 0 <;>
      simp [localCircuit, matterBlockDiag, Matrix.one_apply, h1, h2]
  | append_singleton pre l ih =>
    have hPreG : ∀ x ∈ pre, x.toMatrix ∈ ctx.G := fun x hx => hWordG x (by simp [hx])
    have hPreD : ∀ x ∈ pre, PreservesMatterLabels x.toMatrix := fun x hx => hWordDiag x (by simp [hx])
    obtain ⟨U, FA, FB, hUU, hFAU, hFBU, hFAL, hFBL, hComm, hPreBlock⟩ := ih hPreG hPreD
    have hlG : l.toMatrix ∈ ctx.G := hWordG l (by simp)
    have hlD : PreservesMatterLabels l.toMatrix := hWordDiag l (by simp)
    have hWG : localCircuit (pre ++ [l]) ∈ ctx.G := hMem _ hWordG
    have hWD : PreservesMatterLabels (localCircuit (pre ++ [l])) := hPres _ hWordDiag
    have hStepEq : localCircuit (pre ++ [l]) = l.toMatrix * localCircuit pre := by
      rw [localCircuit_append]; simp [localCircuit]
    have hStepBlock (p : Path) :
        matterBlockDiag (localCircuit (pre ++ [l])) p =
          matterBlockDiag l.toMatrix p * matterBlockDiag (localCircuit pre) p := by
      rw [hStepEq, matterBlockDiag_mul hlD]
    have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
    cases l with
    | siteA g =>
      let A0 := matterBlockDiag (localLiftA g) (0, 0)
      let A1 := matterBlockDiag (localLiftA g) (1, 0)
      have hA0U : A0ᴴ * A0 = 1 := matterBlockDiag_unitary_left hlD (ctx.hG_unit _ hlG).1 (0, 0)
      have hA1U : A1ᴴ * A1 = 1 := matterBlockDiag_unitary_left hlD (ctx.hG_unit _ hlG).1 (1, 0)
      have hA0R : A0 * A0ᴴ = 1 := mul_eq_one_comm.mp hA0U
      let U' := A0 * U
      let SA := Uᴴ * (A0ᴴ * A1) * U
      let FA' := SA * FA
      have hU'U : U'ᴴ * U' = 1 := by
        simp only [U', Matrix.conjTranspose_mul]
        calc
          Uᴴ * A0ᴴ * (A0 * U) = Uᴴ * (A0ᴴ * A0) * U := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hA0U, Matrix.mul_one, hUU]
      have hSAU : SAᴴ * SA = 1 := by
        calc
          SAᴴ * SA = Uᴴ * A1ᴴ * A0 * (U * Uᴴ) * A0ᴴ * A1 * U := by
            simp [SA, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Uᴴ * A1ᴴ * (A0 * A0ᴴ) * A1 * U := by rw [hUR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Uᴴ * (A1ᴴ * A1) * U := by rw [hA0R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hA1U, Matrix.mul_one, hUU]
      have hFA'U : FA'ᴴ * FA' = 1 := by
        simp only [FA', Matrix.conjTranspose_mul]
        calc
          FAᴴ * SAᴴ * (SA * FA) = FAᴴ * (SAᴴ * SA) * FA := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hSAU, Matrix.mul_one, hFAU]
      have hBlk (p : Path) :
          matterBlockDiag (localCircuit (pre ++ [LocalLetter.siteA g])) p =
            U' * (if p.1 = 0 then 1 else FA') * (if p.2 = 0 then 1 else FB) := by
        rw [hStepBlock p, hPreBlock p]
        change matterBlockDiag (localLiftA g) (p.1, p.2) * _ = _
        rw [siteA_matterBlockDiag_indep_B]
        rcases p with ⟨a, b⟩
        fin_cases a
        · simp [A0, U', Matrix.mul_assoc]
        · dsimp only
          change A1 * (U * FA * (if b = 0 then 1 else FB)) =
            (A0 * U * (Uᴴ * (A0ᴴ * A1) * U * FA)) * (if b = 0 then 1 else FB)
          have h1 : A0 * U * (Uᴴ * (A0ᴴ * A1) * U) = A1 * U := by
            calc
              A0 * U * (Uᴴ * (A0ᴴ * A1) * U)
                  = A0 * (U * Uᴴ) * A0ᴴ * A1 * U := by simp only [Matrix.mul_assoc]
              _ = (A0 * A0ᴴ) * A1 * U := by rw [hUR, Matrix.mul_one]
              _ = A1 * U := by rw [hA0R, Matrix.one_mul]
          calc
            A1 * (U * FA * (if b = 0 then 1 else FB))
                = (A1 * U) * FA * (if b = 0 then 1 else FB) := by simp only [Matrix.mul_assoc]
            _ = (A0 * U * (Uᴴ * (A0ᴴ * A1) * U)) * FA * (if b = 0 then 1 else FB) := by rw [h1]
            _ = (A0 * U * (Uᴴ * (A0ᴴ * A1) * U * FA)) * (if b = 0 then 1 else FB) := by
              simp only [Matrix.mul_assoc]
      have hFA'L : InStrictB2L h.H FA' := by
        have hRel := matterBlockDiag_rel_inStrictB2L ctx h _ hWG hWD (1, 0) (0, 0)
          (by
            have hH := congrFun (congrFun ctx.ω.positive.isHermitian.eq (1, 0)) (0, 0)
            rw [Matrix.conjTranspose_apply] at hH
            intro hz; apply hA0; rw [← star_star (ctx.ω.matrix (0, 0) (1, 0)), hH, hz, star_zero])
        rw [hBlk (0, 0), hBlk (1, 0)] at hRel
        simpa [Matrix.mul_one, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hU'U] using hRel
      have hComm' : FA' * FB = FB * FA' := by
        rcases hCross with h0011 | h0110
        · have hRel := matterBlockDiag_rel_inStrictB2L ctx h _ hWG hWD (1, 1) (0, 0)
            (by
              have hH := congrFun (congrFun ctx.ω.positive.isHermitian.eq (1, 1)) (0, 0)
              rw [Matrix.conjTranspose_apply] at hH
              intro hz; apply h0011
              rw [← star_star (ctx.ω.matrix (0, 0) (1, 1)), hH, hz, star_zero])
          rw [hBlk (0, 0), hBlk (1, 1)] at hRel
          have hProdL : InStrictB2L h.H (FA' * FB) := by
            simpa [Matrix.mul_one, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hU'U] using hRel
          exact strictB2_matching_commute_of_mul_mem h.H h.hermitian h.diagonal_zero h.small
            hFA'L hFBL hProdL
        · have hRel := matterBlockDiag_rel_inStrictB2L ctx h _ hWG hWD (1, 0) (0, 1)
            (by
              have hH := congrFun (congrFun ctx.ω.positive.isHermitian.eq (1, 0)) (0, 1)
              rw [Matrix.conjTranspose_apply] at hH
              intro hz; apply h0110
              rw [← star_star (ctx.ω.matrix (0, 1) (1, 0)), hH, hz, star_zero])
          rw [hBlk (0, 1), hBlk (1, 0)] at hRel
          have hAdjProdL : InStrictB2L h.H (FBᴴ * FA') := by
            have hEq : (U' * (if (0 : Qubit) = 0 then 1 else FA') * (if (1 : Qubit) = 0 then 1 else FB))ᴴ *
                (U' * (if (1 : Qubit) = 0 then 1 else FA') * (if (0 : Qubit) = 0 then 1 else FB)) =
                FBᴴ * FA' := by
              have h10 : (1 : Qubit) ≠ 0 := by decide
              simp only [↓reduceIte, h10, Matrix.mul_one, Matrix.conjTranspose_mul]
              calc
                FBᴴ * U'ᴴ * (U' * FA') = FBᴴ * (U'ᴴ * U') * FA' := by simp only [Matrix.mul_assoc]
                _ = FBᴴ * FA' := by rw [hU'U, Matrix.mul_one]
            rw [hEq] at hRel
            exact hRel
          exact strictB2_matching_commute_of_adj_mul_mem h.H h.hermitian h.diagonal_zero h.small
            hFA'L hFBL hFBU hAdjProdL
      exact ⟨U', FA', FB, hU'U, hFA'U, hFBU, hFA'L, hFBL, hComm', hBlk⟩
    | siteB g =>
      let B0 := matterBlockDiag (localLiftB g) (0, 0)
      let B1 := matterBlockDiag (localLiftB g) (0, 1)
      have hB0U : B0ᴴ * B0 = 1 := matterBlockDiag_unitary_left hlD (ctx.hG_unit _ hlG).1 (0, 0)
      have hB1U : B1ᴴ * B1 = 1 := matterBlockDiag_unitary_left hlD (ctx.hG_unit _ hlG).1 (0, 1)
      have hB0R : B0 * B0ᴴ = 1 := mul_eq_one_comm.mp hB0U
      let U' := B0 * U
      let SB := Uᴴ * (B0ᴴ * B1) * U
      let FB' := SB * FB
      have hU'U : U'ᴴ * U' = 1 := by
        simp only [U', Matrix.conjTranspose_mul]
        calc
          Uᴴ * B0ᴴ * (B0 * U) = Uᴴ * (B0ᴴ * B0) * U := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hB0U, Matrix.mul_one, hUU]
      have hSBU : SBᴴ * SB = 1 := by
        calc
          SBᴴ * SB = Uᴴ * B1ᴴ * B0 * (U * Uᴴ) * B0ᴴ * B1 * U := by
            simp [SB, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Uᴴ * B1ᴴ * (B0 * B0ᴴ) * B1 * U := by rw [hUR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Uᴴ * (B1ᴴ * B1) * U := by rw [hB0R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hB1U, Matrix.mul_one, hUU]
      have hFB'U : FB'ᴴ * FB' = 1 := by
        simp only [FB', Matrix.conjTranspose_mul]
        calc
          FBᴴ * SBᴴ * (SB * FB) = FBᴴ * (SBᴴ * SB) * FB := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hSBU, Matrix.mul_one, hFBU]
      have h1B : B0 * U * (Uᴴ * (B0ᴴ * B1) * U) = B1 * U := by
        calc
          B0 * U * (Uᴴ * (B0ᴴ * B1) * U)
              = B0 * (U * Uᴴ) * B0ᴴ * B1 * U := by simp only [Matrix.mul_assoc]
          _ = (B0 * B0ᴴ) * B1 * U := by rw [hUR, Matrix.mul_one]
          _ = B1 * U := by rw [hB0R, Matrix.one_mul]
      have hBlkRaw (p : Path) :
          matterBlockDiag (localCircuit (pre ++ [LocalLetter.siteB g])) p =
            U' * (if p.2 = 0 then 1 else FB') * (if p.1 = 0 then 1 else FA) := by
        rw [hStepBlock p, hPreBlock p]
        change matterBlockDiag (localLiftB g) (p.1, p.2) * _ = _
        rw [siteB_matterBlockDiag_indep_A]
        rcases p with ⟨a, b⟩
        fin_cases b
        · simp [B0, U', Matrix.mul_assoc]
        · fin_cases a
          · dsimp only
            change B1 * (U * 1 * FB) = (B0 * U * (Uᴴ * (B0ᴴ * B1) * U * FB)) * 1
            rw [Matrix.mul_one, Matrix.mul_one]
            calc
              B1 * (U * FB) = (B1 * U) * FB := by simp only [Matrix.mul_assoc]
              _ = (B0 * U * (Uᴴ * (B0ᴴ * B1) * U)) * FB := by rw [h1B]
              _ = B0 * U * (Uᴴ * (B0ᴴ * B1) * U * FB) := by simp only [Matrix.mul_assoc]
          · dsimp only
            change B1 * (U * FA * FB) = (B0 * U * (Uᴴ * (B0ᴴ * B1) * U * FB)) * FA
            calc
              B1 * (U * FA * FB) = (B1 * U) * (FA * FB) := by simp only [Matrix.mul_assoc]
              _ = (B0 * U * (Uᴴ * (B0ᴴ * B1) * U)) * (FB * FA) := by rw [h1B, hComm]
              _ = B0 * U * (Uᴴ * (B0ᴴ * B1) * U * FB) * FA := by simp only [Matrix.mul_assoc]
      have hFB'L : InStrictB2L h.H FB' := by
        have hRel := matterBlockDiag_rel_inStrictB2L ctx h _ hWG hWD (0, 1) (0, 0)
          (by
            have hH := congrFun (congrFun ctx.ω.positive.isHermitian.eq (0, 1)) (0, 0)
            rw [Matrix.conjTranspose_apply] at hH
            intro hz; apply hB0; rw [← star_star (ctx.ω.matrix (0, 0) (0, 1)), hH, hz, star_zero])
        rw [hBlkRaw (0, 0), hBlkRaw (0, 1)] at hRel
        simpa [Matrix.mul_one, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hU'U] using hRel
      have hComm' : FA * FB' = FB' * FA := by
        rcases hCross with h0011 | h0110
        · have hRel := matterBlockDiag_rel_inStrictB2L ctx h _ hWG hWD (1, 1) (0, 0)
            (by
              have hH := congrFun (congrFun ctx.ω.positive.isHermitian.eq (1, 1)) (0, 0)
              rw [Matrix.conjTranspose_apply] at hH
              intro hz; apply h0011
              rw [← star_star (ctx.ω.matrix (0, 0) (1, 1)), hH, hz, star_zero])
          rw [hBlkRaw (0, 0), hBlkRaw (1, 1)] at hRel
          have hProdL : InStrictB2L h.H (FB' * FA) := by
            simpa [Matrix.mul_one, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hU'U] using hRel
          exact (strictB2_matching_commute_of_mul_mem h.H h.hermitian h.diagonal_zero h.small
            hFB'L hFAL hProdL).symm
        · have hRel := matterBlockDiag_rel_inStrictB2L ctx h _ hWG hWD (1, 0) (0, 1)
            (by
              have hH := congrFun (congrFun ctx.ω.positive.isHermitian.eq (1, 0)) (0, 1)
              rw [Matrix.conjTranspose_apply] at hH
              intro hz; apply h0110
              rw [← star_star (ctx.ω.matrix (0, 1) (1, 0)), hH, hz, star_zero])
          rw [hBlkRaw (0, 1), hBlkRaw (1, 0)] at hRel
          have hAdjProdL : InStrictB2L h.H (FB'ᴴ * FA) := by
            have hEq : (U' * (if (1 : Qubit) = 0 then 1 else FB') * (if (0 : Qubit) = 0 then 1 else FA))ᴴ *
                (U' * (if (0 : Qubit) = 0 then 1 else FB') * (if (1 : Qubit) = 0 then 1 else FA)) =
                FB'ᴴ * FA := by
              have h10 : (1 : Qubit) ≠ 0 := by decide
              simp only [↓reduceIte, h10, Matrix.mul_one, Matrix.conjTranspose_mul]
              calc
                FB'ᴴ * U'ᴴ * (U' * FA) = FB'ᴴ * (U'ᴴ * U') * FA := by simp only [Matrix.mul_assoc]
                _ = FB'ᴴ * FA := by rw [hU'U, Matrix.mul_one]
            rw [hEq] at hRel
            exact hRel
          exact strictB2_matching_commute_of_adj_mul_mem h.H h.hermitian h.diagonal_zero h.small
            hFAL hFB'L hFB'U hAdjProdL
      refine ⟨U', FA, FB', hU'U, hFAU, hFB'U, hFAL, hFB'L, hComm', fun p => ?_⟩
      rw [hBlkRaw p]
      rcases p with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_assoc, hComm']

omit [Fintype B] [Nonempty B] in
private theorem inStrictB2L_singleton_offdiag_zero {H A : CMatrix (Bus B) (Bus B)}
    (hA : InStrictB2L H A) (i : Bus B) (hIso : ∀ j, H i j = 0)
    (j : Bus B) (hij : i ≠ j) : A i j = 0 := by
  rcases hA with ⟨d, c, rfl⟩
  simp [Matrix.diagonal_apply_ne _ hij, hIso j]

omit [Fintype B] [Nonempty B] in
private theorem inStrictB2L_singleton_col_zero {H A : CMatrix (Bus B) (Bus B)}
    (hH : H.IsHermitian) (hA : InStrictB2L H A) (i : Bus B) (hIso : ∀ j, H i j = 0)
    (j : Bus B) (hji : j ≠ i) : A j i = 0 := by
  rcases hA with ⟨d, c, rfl⟩
  have hji0 : H j i = 0 := by
    have hSym : H j i = star (H i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
    rw [hSym, hIso j, star_zero]
  simp [Matrix.diagonal_apply_ne _ hji, hji0]

omit [Nonempty B] in
private theorem inStrictB2L_edge_off_zero {H A : CMatrix (Bus B) (Bus B)}
    (hH : H.IsHermitian) (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2)
    (hA : InStrictB2L H A) (e : Qubit ↪ Bus B) (hEdge : H (e 0) (e 1) ≠ 0)
    (a : Qubit) (k : Bus B) (hk : k ∉ Set.range e) :
    A (e a) k = 0 ∧ A k (e a) = 0 := by
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  let c := compOf H hH (e 0)
  have h1 : compOf H hH (e 1) = c :=
    ((compOf_eq_iff H hH (e 0) (e 1)).mpr (Relation.ReflTransGen.single ⟨hne, hEdge⟩)).symm
  have hSub : ({e 0, e 1} : Finset (Bus B)) ⊆ compSet H hH c := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [compSet, c, h1]
  have hSet : compSet H hH c = {e 0, e 1} :=
    (Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_pair hne]; exact hSmall c)).symm
  have hH0 : H (e a) k = 0 := by
    by_contra hnz
    have hnea : e a ≠ k := fun hEq => hk ⟨a, hEq⟩
    have haC : compOf H hH (e a) = c := by fin_cases a <;> simp [c, h1]
    have hkC : compOf H hH k = c :=
      ((compOf_eq_iff H hH (e a) k).mpr (Relation.ReflTransGen.single ⟨hnea, hnz⟩)).symm.trans haC
    have hkMem : k ∈ compSet H hH c := by simp [compSet, hkC]
    rw [hSet, Finset.mem_insert, Finset.mem_singleton] at hkMem
    rcases hkMem with rfl | rfl
    · exact hk ⟨0, rfl⟩
    · exact hk ⟨1, rfl⟩
  have hH0' : H k (e a) = 0 := by
    have hSym : H k (e a) = star (H (e a) k) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq k) (e a)).symm
    rw [hSym, hH0, star_zero]
  have hnea : e a ≠ k := fun hEq => hk ⟨a, hEq⟩
  rcases hA with ⟨d, s, rfl⟩
  exact ⟨by simp [Matrix.diagonal_apply_ne _ hnea, hH0],
    by simp [Matrix.diagonal_apply_ne _ hnea.symm, hH0']⟩

/-- **Commuting `L_ℂ(H)` Factored Gate Full-Cone PPT:**
Combining Gap C (`strictB2_matching_full_cone_ppt_of_components`) with `2 × 2` simultaneous
diagonalization proves full-cone native PPT (`∀ ρ ⪰ 0`) for any factored commuting gate! -/
theorem eq_tilted_commuting_strictB2L_factored_ppt (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hPres : PreservesMatterLabels ctx.T)
    (U FA FB : CMatrix (Bus B) (Bus B))
    (hUU : Uᴴ * U = 1) (hFAU : FAᴴ * FA = 1) (hFBU : FBᴴ * FB = 1)
    (hFAL : InStrictB2L h.H FA) (hFBL : InStrictB2L h.H FB) (hComm : FA * FB = FB * FA)
    (hBlk : ∀ p : Path,
      matterBlockDiag ctx.T p = U * (if p.1 = 0 then 1 else FA) * (if p.2 = 0 then 1 else FB))
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  have hωPT : (Classification.partialTranspose ctx.ω.matrix).PosSemidef :=
    Classification.separable_partialTranspose_positive ctx.ω.matrix ctx.hSep
  have hRel (p q : Path) :
      (matterBlockDiag ctx.T q)ᴴ * matterBlockDiag ctx.T p =
        (if q.2 = 0 then 1 else FBᴴ) * (if q.1 = 0 then 1 else FAᴴ) *
          (if p.1 = 0 then 1 else FA) * (if p.2 = 0 then 1 else FB) := by
    have hIteConj (c : Qubit) (X : CMatrix (Bus B) (Bus B)) :
        (if c = 0 then (1 : CMatrix (Bus B) (Bus B)) else X)ᴴ = if c = 0 then 1 else Xᴴ := by
      split_ifs <;> simp
    rw [hBlk q, hBlk p, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hIteConj, hIteConj]
    calc
      (if q.2 = 0 then 1 else FBᴴ) * ((if q.1 = 0 then 1 else FAᴴ) * Uᴴ) *
          (U * (if p.1 = 0 then 1 else FA) * (if p.2 = 0 then 1 else FB))
          = (if q.2 = 0 then 1 else FBᴴ) * (if q.1 = 0 then 1 else FAᴴ) * (Uᴴ * U) *
              (if p.1 = 0 then 1 else FA) * (if p.2 = 0 then 1 else FB) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]
  refine strictB2_matching_full_cone_ppt_of_components ctx h.H h.hermitian h.diagonal_zero
    h.kernel h.small (fun i hIso => ?_) (fun e hEdge ρ₂ hρ₂ => ?_) ρ hρ
  · -- Singleton `{i}`: `FA` and `FB` act as scalars `FA i i` and `FB i i` on `|i⟩`!
    let UA : QMat := Matrix.diagonal ![1, FA i i]
    let UB : QMat := Matrix.diagonal ![1, FB i i]
    have hOut : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single i i 1) * ctx.Tᴴ) =
        (UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ := by
      ext ⟨pa, pb⟩ ⟨qa, qb⟩
      rw [partialTraceRight_matterDiag_entry ctx.T hPres, hRel (pa, pb) (qa, qb)]
      rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
      have hMulAt (X Y : CMatrix (Bus B) (Bus B))
          (hXL : InStrictB2L h.H X) : (X * Y) i i = X i i * Y i i := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · intro k _ hki
          rw [inStrictB2L_singleton_offdiag_zero hXL i hIso k hki.symm, zero_mul]
        · simp
      have hFALA : InStrictB2L h.H FAᴴ := inStrictB2L_conjTranspose h.hermitian hFAL
      have hFBLA : InStrictB2L h.H FBᴴ := inStrictB2L_conjTranspose h.hermitian hFBL
      have h1L : InStrictB2L h.H (1 : CMatrix (Bus B) (Bus B)) :=
        ⟨fun _ => 1, 0, by ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]⟩
      have hProdAt (A1 A2 A3 A4 : CMatrix (Bus B) (Bus B))
          (h1 : InStrictB2L h.H A1) (h2 : InStrictB2L h.H A2) (h3 : InStrictB2L h.H A3) :
          (A1 * A2 * A3 * A4) i i = A1 i i * A2 i i * A3 i i * A4 i i := by
        rw [Matrix.mul_assoc A1 A2, Matrix.mul_assoc A1, hMulAt A1 _ h1,
          Matrix.mul_assoc A2, hMulAt A2 _ h2, hMulAt A3 _ h3]
        ring
      have hLHS :
          ((if qb = 0 then 1 else FBᴴ) * (if qa = 0 then 1 else FAᴴ) *
            (if pa = 0 then 1 else FA) * (if pb = 0 then 1 else FB)) i i =
          (if qb = 0 then 1 else star (FB i i)) * (if qa = 0 then 1 else star (FA i i)) *
            (if pa = 0 then 1 else FA i i) * (if pb = 0 then 1 else FB i i) := by
        rw [hProdAt _ _ _ _
          (by split_ifs <;> assumption) (by split_ifs <;> assumption) (by split_ifs <;> assumption)]
        fin_cases pa <;> fin_cases pb <;> fin_cases qa <;> fin_cases qb <;>
          simp [Matrix.conjTranspose_apply]
      rw [hLHS]
      have hRHS : ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) (pa, pb) (qa, qb) =
          ctx.ω.matrix (pa, pb) (qa, qb) *
            ((if pa = 0 then 1 else FA i i) * (if pb = 0 then 1 else FB i i) *
              star (if qa = 0 then 1 else FA i i) * star (if qb = 0 then 1 else FB i i)) := by
        have hDiagK : UA ⊗ₖ UB =
            Matrix.diagonal (fun p : Path => (if p.1 = 0 then 1 else FA i i) * (if p.2 = 0 then 1 else FB i i)) := by
          ext ⟨x1, x2⟩ ⟨y1, y2⟩
          fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
            simp [UA, UB, Matrix.kroneckerMap_apply]
        rw [hDiagK, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp only [Pi.star_apply, star_mul']
        ring
      rw [hRHS]
      fin_cases pa <;> fin_cases pb <;> fin_cases qa <;> fin_cases qb <;>
        simp [star_one, mul_assoc, mul_left_comm, mul_comm]
    rw [terminalPT, hOut]
    exact HeadlineShadowGQuantumB1.partialTranspose_conj_local_posSemidef UA UB _ hωPT
  · -- Phase edge `e : Qubit ↪ Bus B` (`H (e 0) (e 1) ≠ 0`): restrict `FA, FB` to commuting `2×2` unitaries!
    let A2 : QMat := fun a b => FA (e a) (e b)
    let B2 : QMat := fun a b => FB (e a) (e b)
    have hRestrMul (X Y : CMatrix (Bus B) (Bus B)) (hXL : InStrictB2L h.H X) (a b : Qubit) :
        (X * Y) (e a) (e b) = ∑ k : Qubit, X (e a) (e k) * Y (e k) (e b) := by
      rw [Matrix.mul_apply]
      have hSub : (∑ k : Bus B, X (e a) k * Y k (e b)) =
          ∑ k ∈ (Finset.univ.map e), X (e a) k * Y k (e b) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        have hk' : k ∉ Set.range e := by
          intro ⟨q, hq⟩; exact hk (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, hq⟩)
        rw [(inStrictB2L_edge_off_zero h.hermitian h.small hXL e hEdge a k hk').1, zero_mul]
      rw [hSub, Finset.sum_map]
    have hA2U : A2ᴴ * A2 = 1 := by
      ext a b
      have h1 := congrFun (congrFun hFAU (e a)) (e b)
      rw [hRestrMul FAᴴ FA (inStrictB2L_conjTranspose h.hermitian hFAL) a b] at h1
      simpa [A2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        e.injective.eq_iff] using h1
    have hB2U : B2ᴴ * B2 = 1 := by
      ext a b
      have h1 := congrFun (congrFun hFBU (e a)) (e b)
      rw [hRestrMul FBᴴ FB (inStrictB2L_conjTranspose h.hermitian hFBL) a b] at h1
      simpa [B2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        e.injective.eq_iff] using h1
    have hComm2 : A2 * B2 = B2 * A2 := by
      ext a b
      have h1 := congrFun (congrFun hComm (e a)) (e b)
      rw [hRestrMul FA FB hFAL a b, hRestrMul FB FA hFBL a b] at h1
      exact h1
    obtain ⟨V, α, β, hVU, hVA, hVB⟩ := qubit_commuting_unitaries_simultaneous_diag A2 B2 hA2U hB2U hComm2
    let σ : QMat := Vᴴ * ρ₂ * V
    have hσ : σ.PosSemidef := hρ₂.conjTranspose_mul_mul_same V
    have hVR : V * Vᴴ = 1 := mul_eq_one_comm.mp hVU
    have hOut : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ embedMatrix e ρ₂) * ctx.Tᴴ) =
        ∑ k : Qubit, σ k k •
          ((Matrix.diagonal ![1, α k] ⊗ₖ Matrix.diagonal ![1, β k]) * ctx.ω.matrix *
            (Matrix.diagonal ![1, α k] ⊗ₖ Matrix.diagonal ![1, β k])ᴴ) := by
      ext ⟨pa, pb⟩ ⟨qa, qb⟩
      rw [partialTraceRight_matterDiag_entry ctx.T hPres, hRel (pa, pb) (qa, qb)]
      -- Restrict the full `Bus B` trace against `embedMatrix e ρ₂` to `Qubit`!
      let M : CMatrix (Bus B) (Bus B) :=
        (if qb = 0 then 1 else FBᴴ) * (if qa = 0 then 1 else FAᴴ) *
          (if pa = 0 then 1 else FA) * (if pb = 0 then 1 else FB)
      let M2 : QMat :=
        (if qb = 0 then 1 else B2ᴴ) * (if qa = 0 then 1 else A2ᴴ) *
          (if pa = 0 then 1 else A2) * (if pb = 0 then 1 else B2)
      have hM2eq (a b : Qubit) : M (e a) (e b) = M2 a b := by
        have hFALA := inStrictB2L_conjTranspose h.hermitian hFAL
        have hFBLA := inStrictB2L_conjTranspose h.hermitian hFBL
        have h1L : InStrictB2L h.H (1 : CMatrix (Bus B) (Bus B)) :=
          ⟨fun _ => 1, 0, by ext x y; by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]⟩
        have hStep1 (X Y : CMatrix (Bus B) (Bus B)) (hXL : InStrictB2L h.H X)
            (X2 Y2 : QMat) (hX2 : ∀ x y, X (e x) (e y) = X2 x y)
            (hY2 : ∀ x y, Y (e x) (e y) = Y2 x y) (x y : Qubit) :
            (X * Y) (e x) (e y) = (X2 * Y2) x y := by
          rw [hRestrMul X Y hXL x y, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => by rw [hX2 x k, hY2 k y]
        have hC1 (x y : Qubit) : ((if pa = 0 then 1 else FA) * (if pb = 0 then 1 else FB)) (e x) (e y) =
            ((if pa = 0 then 1 else A2) * (if pb = 0 then 1 else B2)) x y :=
          hStep1 _ _ (by split_ifs <;> assumption) _ _
            (fun u v => by fin_cases pa <;> simp [A2, Matrix.one_apply, e.injective.eq_iff])
            (fun u v => by fin_cases pb <;> simp [B2, Matrix.one_apply, e.injective.eq_iff]) x y
        have hC2 (x y : Qubit) :
            ((if qa = 0 then 1 else FAᴴ) * ((if pa = 0 then 1 else FA) * (if pb = 0 then 1 else FB))) (e x) (e y) =
            ((if qa = 0 then 1 else A2ᴴ) * ((if pa = 0 then 1 else A2) * (if pb = 0 then 1 else B2))) x y :=
          hStep1 _ _ (by split_ifs <;> assumption) _ _
            (fun u v => by fin_cases qa <;> simp [A2, Matrix.one_apply, Matrix.conjTranspose_apply, e.injective.eq_iff])
            hC1 x y
        have hC3 :
            ((if qb = 0 then 1 else FBᴴ) * ((if qa = 0 then 1 else FAᴴ) * ((if pa = 0 then 1 else FA) * (if pb = 0 then 1 else FB)))) (e a) (e b) =
            ((if qb = 0 then 1 else B2ᴴ) * ((if qa = 0 then 1 else A2ᴴ) * ((if pa = 0 then 1 else A2) * (if pb = 0 then 1 else B2)))) a b :=
          hStep1 _ _ (by split_ifs <;> assumption) _ _
            (fun u v => by fin_cases qb <;> simp [B2, Matrix.one_apply, Matrix.conjTranspose_apply, e.injective.eq_iff])
            hC2 a b
        simpa only [M, M2, Matrix.mul_assoc] using hC3
      have hTrEq : (M * embedMatrix e ρ₂).trace = (M2 * ρ₂).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        have hOutZero (i : Bus B) (hi : i ∉ Set.range e) :
            (∑ j : Bus B, M i j * embedMatrix e ρ₂ j i) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [embedMatrix_off_range e ρ₂ j i (Or.inr hi), mul_zero]
        have hSum1 : (∑ i : Bus B, ∑ j : Bus B, M i j * embedMatrix e ρ₂ j i) =
            ∑ i ∈ Finset.univ.map e, ∑ j : Bus B, M i j * embedMatrix e ρ₂ j i := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi
          exact hOutZero i fun ⟨q, hq⟩ => hi (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, hq⟩)
        rw [hSum1, Finset.sum_map]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hSum2 : (∑ j : Bus B, M (e a) j * embedMatrix e ρ₂ j (e a)) =
            ∑ j ∈ Finset.univ.map e, M (e a) j * embedMatrix e ρ₂ j (e a) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          have hj' : j ∉ Set.range e := fun ⟨q, hq⟩ => hj (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, hq⟩)
          rw [embedMatrix_off_range e ρ₂ j (e a) (Or.inl hj'), mul_zero]
        rw [hSum2, Finset.sum_map]
        refine Finset.sum_congr rfl fun b _ => ?_
        change M (e a) (e b) * embedMatrix e ρ₂ (e b) (e a) = M2 a b * ρ₂ b a
        rw [hM2eq a b, embedMatrix_image]
      have hTrDiag : (M2 * ρ₂).trace = ((Vᴴ * M2 * V) * σ).trace := by
        calc
          (M2 * ρ₂).trace = (M2 * ((V * Vᴴ) * ρ₂ * (V * Vᴴ))).trace := by
            rw [hVR, Matrix.one_mul, Matrix.mul_one]
          _ = ((M2 * (V * Vᴴ) * ρ₂ * V) * Vᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = (Vᴴ * (M2 * (V * Vᴴ) * ρ₂ * V)).trace := Matrix.trace_mul_comm _ _
          _ = ((Vᴴ * M2 * V) * σ).trace := by simp only [σ, Matrix.mul_assoc]
      have hDiagM2 : Vᴴ * M2 * V =
          Matrix.diagonal (fun k : Qubit =>
            (if qb = 0 then 1 else star (β k)) * (if qa = 0 then 1 else star (α k)) *
              (if pa = 0 then 1 else α k) * (if pb = 0 then 1 else β k)) := by
        have hVA' : Vᴴ * A2ᴴ * V = Matrix.diagonal (star α) := by
          have := congrArg Matrix.conjTranspose hVA
          simpa [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc] using this
        have hVB' : Vᴴ * B2ᴴ * V = Matrix.diagonal (star β) := by
          have := congrArg Matrix.conjTranspose hVB
          simpa [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc] using this
        have hStep (X : QMat) (d : Qubit → ℂ) (hX : Vᴴ * X * V = Matrix.diagonal d)
            (Y : QMat) (e' : Qubit → ℂ) (hY : Vᴴ * Y * V = Matrix.diagonal e') :
            Vᴴ * (X * Y) * V = Matrix.diagonal (fun k => d k * e' k) := by
          calc
            Vᴴ * (X * Y) * V = Vᴴ * X * (V * Vᴴ) * Y * V := by
              rw [hVR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (Vᴴ * X * V) * (Vᴴ * Y * V) := by simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal d * Matrix.diagonal e' := by rw [hX, hY]
            _ = Matrix.diagonal (fun k => d k * e' k) := Matrix.diagonal_mul_diagonal d e'
        have h1V : Vᴴ * (1 : QMat) * V = Matrix.diagonal (fun _ => (1 : ℂ)) := by
          rw [Matrix.mul_one, hVU]; ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        have hC1 : Vᴴ * ((if qb = 0 then 1 else B2ᴴ) * (if qa = 0 then 1 else A2ᴴ)) * V =
            Matrix.diagonal (fun k => (if qb = 0 then 1 else star (β k)) * (if qa = 0 then 1 else star (α k))) :=
          hStep _ _ (by split_ifs <;> [exact h1V; exact hVB']) _ _ (by split_ifs <;> [exact h1V; exact hVA'])
        have hC2 : Vᴴ * ((if pa = 0 then 1 else A2) * (if pb = 0 then 1 else B2)) * V =
            Matrix.diagonal (fun k => (if pa = 0 then 1 else α k) * (if pb = 0 then 1 else β k)) :=
          hStep _ _ (by split_ifs <;> [exact h1V; exact hVA]) _ _ (by split_ifs <;> [exact h1V; exact hVB])
        have hC3 := hStep _ _ hC1 _ _ hC2
        simpa only [M2, Matrix.mul_assoc, mul_assoc] using hC3
      change ctx.ω.matrix (pa, pb) (qa, qb) * (M * embedMatrix e ρ₂).trace = _
      rw [hTrEq, hTrDiag, hDiagM2]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hLocal :
          ((Matrix.diagonal ![1, α k] ⊗ₖ Matrix.diagonal ![1, β k]) * ctx.ω.matrix *
            (Matrix.diagonal ![1, α k] ⊗ₖ Matrix.diagonal ![1, β k])ᴴ) (pa, pb) (qa, qb) =
          ctx.ω.matrix (pa, pb) (qa, qb) *
            ((if pa = 0 then 1 else α k) * (if pb = 0 then 1 else β k) *
              (if qa = 0 then 1 else star (α k)) * (if qb = 0 then 1 else star (β k))) := by
        have hDK : Matrix.diagonal ![1, α k] ⊗ₖ Matrix.diagonal ![1, β k] =
            Matrix.diagonal (fun p : Path => (if p.1 = 0 then 1 else α k) * (if p.2 = 0 then 1 else β k)) := by
          ext ⟨x1, x2⟩ ⟨y1, y2⟩
          fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
            simp [Matrix.kroneckerMap_apply]
        rw [hDK, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
        fin_cases pa <;> fin_cases pb <;> fin_cases qa <;> fin_cases qb <;>
          simp [Pi.star_apply, star_mul'] <;> ring
      rw [hLocal]
      ring
    rw [terminalPT, hOut, partialTranspose_finset_sum]
    refine posSemidef_finset_sum Finset.univ _ fun k _ => ?_
    rw [partialTranspose_smul]
    refine (HeadlineShadowGQuantumB1.partialTranspose_conj_local_posSemidef
      (Matrix.diagonal ![1, α k]) (Matrix.diagonal ![1, β k]) _ hωPT).smul ?_
    exact hσ.diag_nonneg

/-- **Gap B Main Theorem (Unconditional Full-Cone PPT for ALL Matter-Diagonal `localCircuit` Words):**
In ANY `EquatorialTiltedMatchingContext ctx` across ANY finite nonempty bus `B`, EVERY
admitted matter-diagonal `localCircuit` word (`∀ l ∈ word, l.toMatrix ∈ ctx.G ∧ PreservesMatterLabels l.toMatrix`)
has PPT output on EVERY native PSD mediator input `ρ ⪰ 0` — covering scalar OR mixed reached
signs, singletons OR nonsingleton graphs, and arbitrary X-state OR non-X-state `ω`! -/
theorem eq_tilted_matter_diagonal_word_full_cone_ppt (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hWordG : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hWordDiag : ∀ l ∈ word, PreservesMatterLabels l.toMatrix)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  have hTPres : PreservesMatterLabels ctx.T := by
    rw [← hT]
    clear hT
    induction word using List.reverseRecOn with
    | nil =>
      intro p q i j hpq; simp [localCircuit, hpq]
    | append_singleton pre l ih =>
      rw [localCircuit_append]; simp only [localCircuit, Matrix.one_mul]
      exact preservesMatterLabels_mul _ _ (hWordDiag l (by simp))
        (ih (fun x hx => hWordG x (by simp [hx])) (fun x hx => hWordDiag x (by simp [hx])))
  by_cases hA0 : ctx.ω.matrix (0, 0) (1, 0) = 0
  · have hA1 : ctx.ω.matrix (0, 1) (1, 1) = 0 := by
      have ht := tilted_blocks ctx h 0 1
      rw [hA0] at ht
      have hl : (h.lamB : ℂ) ≠ 0 := by exact_mod_cast h.hhiB.ne
      exact (mul_eq_zero.mp ht.symm).resolve_left (neg_ne_zero.mpr hl)
    exact matter_diagonal_ppt_of_zero_alice_single_flip ctx hA0 hA1 ctx.T hTPres
      (ctx.hG_unit _ ctx.hT_mem).1 ρ hρ
  · by_cases hB0 : ctx.ω.matrix (0, 0) (0, 1) = 0
    · have hB1 : ctx.ω.matrix (1, 0) (1, 1) = 0 := (equatorial_blocks ctx h 0 1).symm.trans hB0
      exact matter_diagonal_ppt_of_zero_bob_single_flip ctx hB0 hB1 ctx.T hTPres
        (ctx.hG_unit _ ctx.hT_mem).1 ρ hρ
    · obtain ⟨U, FA, FB, hUU, hFAU, hFBU, hFAL, hFBL, hComm, hBlk⟩ :=
        eq_tilted_matter_diagonal_word_factorization ctx h hA0 hB0 word hWordG hWordDiag
      rw [hT] at hBlk
      exact eq_tilted_commuting_strictB2L_factored_ppt ctx h hTPres U FA FB
        hUU hFAU hFBU hFAL hFBL hComm hBlk ρ hρ

/-- **Product-Output-Frame Generalization of Gap B:**
Allows an arbitrary common local output rotation `UA ⊗ₖ UB` on top of any admitted
matter-diagonal `localCircuit` word, still yielding unconditional full-cone PPT for all `ρ ⪰ 0`. -/
theorem eq_tilted_product_frame_matter_diagonal_word_full_cone_ppt (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (UA UB : QMat) (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1)
    (word : List (LocalLetter B))
    (hWordG : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hWordDiag : ∀ l ∈ word, PreservesMatterLabels l.toMatrix)
    (hT : ctx.T = ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * localCircuit word)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  let W : Gate (Bus B) := localCircuit word
  have hWG : W ∈ ctx.G := by
    dsimp only [W]
    clear hT
    induction word using List.reverseRecOn with
    | nil => simpa [localCircuit] using ctx.hG_one
    | append_singleton pre l ih =>
      rw [localCircuit_append]; simp only [localCircuit, Matrix.one_mul]
      exact ctx.hG_mul _ (hWordG l (by simp)) _
        (ih (fun x hx => hWordG x (by simp [hx])) (fun x hx => hWordDiag x (by simp [hx])))
  have hWPres : PreservesMatterLabels W := by
    dsimp only [W]
    clear hT hWG
    induction word using List.reverseRecOn with
    | nil => intro p q i j hpq; simp [localCircuit, hpq]
    | append_singleton pre l ih =>
      rw [localCircuit_append]; simp only [localCircuit, Matrix.one_mul]
      exact preservesMatterLabels_mul _ _ (hWordDiag l (by simp))
        (ih (fun x hx => hWordG x (by simp [hx])) (fun x hx => hWordDiag x (by simp [hx])))
  have hWPT : (Classification.partialTranspose
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
    by_cases hA0 : ctx.ω.matrix (0, 0) (1, 0) = 0
    · have hA1 : ctx.ω.matrix (0, 1) (1, 1) = 0 := by
        have ht := tilted_blocks ctx h 0 1
        rw [hA0] at ht
        have hl : (h.lamB : ℂ) ≠ 0 := by exact_mod_cast h.hhiB.ne
        exact (mul_eq_zero.mp ht.symm).resolve_left (neg_ne_zero.mpr hl)
      exact matter_diagonal_ppt_of_zero_alice_single_flip ctx hA0 hA1 W hWPres
        (ctx.hG_unit _ hWG).1 ρ hρ
    · by_cases hB0 : ctx.ω.matrix (0, 0) (0, 1) = 0
      · have hB1 : ctx.ω.matrix (1, 0) (1, 1) = 0 := (equatorial_blocks ctx h 0 1).symm.trans hB0
        exact matter_diagonal_ppt_of_zero_bob_single_flip ctx hB0 hB1 W hWPres
          (ctx.hG_unit _ hWG).1 ρ hρ
      · obtain ⟨U, FA, FB, hUU, hFAU, hFBU, hFAL, hFBL, hComm, hBlk⟩ :=
          eq_tilted_matter_diagonal_word_factorization ctx h hA0 hB0 word hWordG hWordDiag
        -- Build a lightweight `QuantumContext` sharing `ctx` with `T := W`? Even simpler:
        -- `W` has the exact same kernel on `ctx.hAnn W hWG`!
        have hPopEq (k : Bus B) :
            compressedEffect ctx.ω.matrix ctx.T k = compressedEffect ctx.ω.matrix W k := by
          ext i j
          simp only [compressedEffect, hT, Matrix.conjTranspose_mul]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          congr 1
          have hMid :
              (((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))ᴴ *
                ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) *
                ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) =
              ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) := by
            simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hUA, hUB,
              Matrix.one_kronecker_one]
          have hWhole :
              ((Wᴴ * (((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))ᴴ *
                ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) *
                ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * W)) =
              Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) * W := by
            rw [hMid]
          simpa only [Matrix.mul_assoc] using congrFun (congrFun hWhole (q, i)) (p, j)
        let ctxW : QuantumContext B :=
          { ω := ctx.ω
            T := W
            LA := ctx.LA
            LB := ctx.LB
            G := ctx.G
            hSep := ctx.hSep
            hLA_unit := ctx.hLA_unit
            hLB_unit := ctx.hLB_unit
            hLA_sim := ctx.hLA_sim
            hLB_sim := ctx.hLB_sim
            hTO_not_prop := ctx.hTO_not_prop
            hTO_not_same_ray_A := ctx.hTO_not_same_ray_A
            hTO_not_same_ray_B := ctx.hTO_not_same_ray_B
            hG_unit := ctx.hG_unit
            hG_one := ctx.hG_one
            hG_mul := ctx.hG_mul
            hG_adj := ctx.hG_adj
            hT_mem := hWG
            hD_mem := ctx.hD_mem
            hAnn := fun V hV X hX =>
              ctx.hAnn V hV X ⟨fun k => by rw [hPopEq k]; exact hX.1 k, hX.2⟩ }
        let hCtxW : EquatorialTiltedMatchingContext ctxW :=
          { H := h.H
            hermitian := h.hermitian
            diagonal_zero := h.diagonal_zero
            nonzero := h.nonzero
            kernel := fun X => by
              have hIff : InQuantumShadowKernel ctxW.ω.matrix ctxW.T X ↔
                  InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
                constructor
                · intro hX; exact ⟨fun k => by rw [hPopEq k]; exact hX.1 k, hX.2⟩
                · intro hX; exact ⟨fun k => by rw [← hPopEq k]; exact hX.1 k, hX.2⟩
              exact hIff.trans (h.kernel X)
            small := h.small
            lamB := h.lamB
            hloB := h.hloB
            hhiB := h.hhiB
            sliceA := h.sliceA
            sliceB := h.sliceB }
        exact eq_tilted_commuting_strictB2L_factored_ppt ctxW hCtxW hWPres U FA FB
          hUU hFAU hFBU hFAL hFBL hComm hBlk ρ hρ
  have hOut : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (UA ⊗ₖ UB) * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ) * (UA ⊗ₖ UB)ᴴ := by
    rw [hT]
    calc
      partialTraceRight ((((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W) *
          (ctx.ω.matrix ⊗ₖ ρ) *
          (((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W)ᴴ)
          = partialTraceRight (((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
              (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ) *
              ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))ᴴ) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := partialTraceRight_conj_left (UA ⊗ₖ UB) _
  rw [terminalPT, hOut]
  exact HeadlineShadowGQuantumB1.partialTranspose_conj_local_posSemidef UA UB _ hWPT

/-- **Literal Headline GIE Exclusion Closing Gap B Completely (All Finite Nonempty Buses `B`):**
Every literal `.quantum` model in `EquatorialTiltedMatchingContext` whose native word
(optionally followed by a product output frame `UA ⊗ₖ UB`) preserves matter labels per letter
fails the positive GIE threshold — with ZERO X-state, nonsingleton, mixed-comparison, or
pair-support assumptions! -/
theorem quantum_strict_b2_r3_eq_tilted_matter_diagonal_word_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest)) (ctx : QuantumContext (Fin rest))
        (word : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word → localCircuit word = ctx.T →
        (∀ l ∈ word, l.toMatrix ∈ ctx.G) →
        ∃ (_h : EquatorialTiltedMatchingContext ctx) (UA UB : QMat)
          (word₀ : List (LocalLetter (Fin rest))),
          UAᴴ * UA = 1 ∧ UBᴴ * UB = 1 ∧
          (∀ l ∈ word₀, l.toMatrix ∈ ctx.G ∧ PreservesMatterLabels l.toMatrix) ∧
          ctx.T = ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) *
            localCircuit word₀) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, word, hLayout, hω, hWord, hT, hCirc, hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h, UA, UB, word₀, hUA, hUB, hW0, hFrame⟩ :=
    hBranch rest hrest e ctx word hLayout hω hCirc hT hWord
  apply not_gie_of_ppt_return m
  rw [← hOut]
  exact eq_tilted_product_frame_matter_diagonal_word_full_cone_ppt ctx h UA UB hUA hUB word₀
    (fun l hl => (hW0 l hl).1) (fun l hl => (hW0 l hl).2) hFrame _
    (m.point.mediator.reindex e).positive

/-! ## Section 4: Gap A — Multi-Fibre Two-Kraus Consequences for `EquatorialTiltedMatchingContext`
(Honoring Exact Phase 0A 4-Fibre Boundary: `Model 1` refutes `RestrictsToEdge` at `4` shared fibres) -/

/-- A surviving two-shared-fibre off-phase Alice cancellation in `EquatorialTiltedMatchingContext`
has zero unweighted Gram product on every output fibre, and both blocks on each shared fibre
are singular (`det = 0`). -/
theorem eq_tilted_localA_two_shared_fibre_consequences (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j k l : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) (hkl : k ≠ l)
    (hShared : ∀ m : Bus B, m ≠ k → m ≠ l → siteFiber g m i = 0 ∨ siteFiber g m j = 0)
    (O : QMat) (hBlock : siteHeisenbergBlock g i j O ≠ 0) :
    ∀ m : Bus B, (siteFiber g m i)ᴴ * siteFiber g m j = 0 ∧
      (siteFiber g m i ≠ 0 → siteFiber g m j ≠ 0 →
        (siteFiber g m i).det = 0 ∧ (siteFiber g m j).det = 0) := by
  obtain ⟨z, hId, hLine⟩ := eq_tilted_localA_off_phase_kraus_line ctx h g hg i j hij hOff
  exact two_shared_fibre_consequences g i j k l hkl hShared z hId hLine O hBlock

/-- A nonzero off-phase Alice block with at most two shared output fibres cannot have a
nonsingular summand block on any common fibre. -/
theorem eq_tilted_localA_two_shared_fibre_false_of_nonsingular (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j k l m : Bus B) (hij : i ≠ j) (hOff : h.H i j = 0) (hkl : k ≠ l)
    (hShared : ∀ r : Bus B, r ≠ k → r ≠ l → siteFiber g r i = 0 ∨ siteFiber g r j = 0)
    (hi : siteFiber g m i ≠ 0) (hj : siteFiber g m j ≠ 0)
    (hDet : (siteFiber g m i).det ≠ 0 ∨ (siteFiber g m j).det ≠ 0)
    (O : QMat) (hBlock : siteHeisenbergBlock g i j O ≠ 0) : False := by
  obtain ⟨hl, hr⟩ :=
    (eq_tilted_localA_two_shared_fibre_consequences ctx h g hg i j k l hij hOff hkl hShared O hBlock m).2 hi hj
  exact hDet.elim (fun h1 => h1 hl) (fun h2 => h2 hr)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCloseAll
