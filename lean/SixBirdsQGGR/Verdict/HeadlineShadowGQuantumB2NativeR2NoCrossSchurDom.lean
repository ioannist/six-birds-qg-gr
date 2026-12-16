import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder

/-!
# Direct Native-`ρ` Shifted-PPT Schur-Complement, Exact Cauchy–Binet `3 × 3` Minor Positivity,
and Arbitrary-`dim(K_ord)` Cross-Component Signed-Readout Algebra for `V2.V.ROWS.Q.2.IGGI_NOCROSS`
(`ROUTE-B2-R2-IGGI-NOCROSS-SIGNED-NATIVE-SCHUR-DOMINATION`)

This module extends frozen Module #118 (`HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder.lean`)
with 100% arbitrary-finite-bus (`{B : Type} [Fintype B] [DecidableEq B] [Nonempty B]`) uniform
theorems (zero edits to any frozen upstream module, zero fixture-specific Lean):

1. **Exact `2 × 2` Block Shifted-PPT Schur-Complement Equivalence (`§1`):**
   - For ANY PSD two-qubit matter density `M = [[A, C], [C†, B]] : CMatrix Path Path` and ANY
     strictly positive shift `δ > 0` (in particular `δ = 11 / 1000`), set `A_δ = A + δ I_2`,
     `B_δ = B + δ I_2`, `J = adj(A_δ)`:
     - `partialTranspose_eq_transpose_partialTransposeA`: `M^{Γ_B} = (M^{Γ_A})ᵀ`.
     - `partialTranspose_shift_posSemidef_iff_schur_sum_posSemidef`:
       `(M^{Γ_B} + δ I_4).PosSemidef ↔ (S_Gram + Δ).PosSemidef`,
       where `S_Gram := det(A_δ) B_δ - C† J C` and `Δ := C† J C - C J C†`!
     - `schurDefect_quadForm_eq_sub`: exact real identity
       `v† Δ v = (C v)† J (C v) - (C† v)† J (C† v)`, plus immediate corollary
       `schurDefect_eq_zero_of_isHermitian_C` (`Cᴴ = C → Δ = 0 → M^{Γ_B} + δ I_4 ⪰ 0`!).

2. **Exact Arbitrary-`Fintype` Cauchy–Binet `3 × 3` Minor Positivity (`§2`):**
   - For ANY finite index type `ι` (`[Fintype ι]`), ANY `4 × |ι|` Gram factorization
     `G : CMatrix Path ι` satisfying `G * Gᴴ = M + δ I_4`, and ANY `v : Qubit → ℂ`:
     - `cauchyBinet3_det3_gram_eq`: exact algebraic identity
       `det3 (F * Fᴴ) = (1 / 6) ∑_{i, j, k : ι} |minor3 F i j k|²` for EVERY `F : CMatrix (Fin 3) ι`!
     - `schurGram_quadForm_eq_cauchyBinet_minors`:
       `v† S_Gram v = (1 / 6) ∑_{i, j, k : ι} |minor3 (schurGramRow3 G v) i j k|² ≥ 0`!

3. **Exact Routed Unnormalized Component-Pinched Native-`ρ` Gram Factorization (`§3`):**
   - Uses `ctx_terminalMatter_componentPinch` (`NativeComponents.lean:115`), the spectral
     decomposition of `ctx.ω.matrix`, and the **unnormalized** `CFC.sqrt` of each
     `componentBlock (compOf H hH) c ρ.matrix` (preserving positive diagonal mass and
     inter-component cancellations without dividing by component weights!) plus `√δ I_4` padding:
     - `routedNativeGram_mul_conjTranspose`:
       `routedNativeGram ctx H hH ρ δ * (routedNativeGram ctx H hH ρ δ)ᴴ = terminalMatter ctx ρ.matrix + δ I_4`!
     - `terminalMatter_schurGram_eq_routed_cauchyBinet`: exact Cauchy–Binet `3 × 3` minor
       representation of `v† S_Gram v` directly on the native preparation `ρ`!
     - `reachedComparison_eigensector_route`: exact weighted reached-comparison routing of each
       positive source eigenvector (`K ψ = σ ψ`) to its allowed output order `(r.1 ↔ σ * f j)`!

4. **Arbitrary-`dim(K_ord)` `K_ord(ctx)^⊥` Orthogonality, Full Cross-Component Kernel Coupling
   `H_{ba} E_{ij} - H_{ji} E_{ab}` Propagation & Unified Master Consumer (`§4`):**
   - Never assumes `dim(K_ord) = 1` (respecting Codex's rank-2 involution clock control with
     `dim(K_ord) = 3`!). Defines `orderContrastCommutantPerp ctx` (`K_ord(ctx)^⊥` under
     Hilbert–Schmidt inner product `hsInner`) and `kernelAnchorCoupling H a b i j := H b a • E_{i,j} - H j i • E_{a,b}`.
   - `ctx_kernelAnchorCoupling_signed_readout_laws`: propagates ALL cross-component & intra-component
     anchor couplings (and non-edges `E_{i,j}`) through `D^{±s}` and EVERY signed local letter
     `g^{±1}` against BOTH individual-label populations AND `K_ord(ctx)^⊥`-projected order readouts!
   - `ctx_not_gie_of_schur_domination` & `quantum_strict_b2_r2_iggi_nocross_schurDom_not_gie`:
     direct return into `ctx_not_gie_of_direct_rho_ppt_shift` (`NoCrossSignedOrder.lean:1504`)
     delivering literal `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`!
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossSchurDom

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
open HeadlineShadowGQuantumB2NativeR2IGGIFinal
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR2NoCrossMyDom
open HeadlineShadowGQuantumB2NativeR2NoCrossClockGram
open HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder

open private matterBlock terminalMatter_positive terminalMatter_trace
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma qubit_sum_eq_add (f : Qubit → ℂ) :
    (∑ q : Qubit, f q) = f 0 + f 1 := by
  have hU : (Finset.univ : Finset Qubit) = {0, 1} := by decide
  rw [hU, Finset.sum_pair (by decide : (0 : Qubit) ≠ 1)]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma star_mulVec_dotProduct_eq {α β : Type*} [Fintype α] [Fintype β]
    (X : CMatrix α β) (u : β → ℂ) (v : α → ℂ) :
    star (X.mulVec u) ⬝ᵥ v = star u ⬝ᵥ Xᴴ.mulVec v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-! ## Section 1: Exact `2 × 2` Block Shifted-PPT Schur-Complement Equivalence (`S_Gram + Δ ⪰ 0`) -/

/-- Partial transpose on the FIRST (Alice / block) qubit: swaps `C` and `C†` while preserving `A` and `B`. -/
def partialTransposeA (M : Matter) : Matter :=
  fun p q => M (q.1, p.2) (p.1, q.2)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Exact transpose relation between Bob partial transpose (`Classification.partialTranspose`)
and Alice partial transpose (`partialTransposeA`): `M^{Γ_B} = (M^{Γ_A})ᵀ`. -/
theorem partialTranspose_eq_transpose_partialTransposeA (M : Matter) :
    Classification.partialTranspose M = (partialTransposeA M)ᵀ := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem partialTransposeA_isHermitian {M : Matter} (hM : M.IsHermitian) :
    (partialTransposeA M).IsHermitian := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have h := congrFun (congrFun hM (a2, b1)) (a1, b2)
  simpa [partialTransposeA, Matrix.conjTranspose_apply] using h

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Transpose preserves PSD on complex matrices (`Nᵀ.PosSemidef ↔ N.PosSemidef`). -/
theorem posSemidef_transpose_iff {α : Type*} [Fintype α] [DecidableEq α] (N : CMatrix α α) :
    Nᵀ.PosSemidef ↔ N.PosSemidef := by
  have hAux : ∀ X : CMatrix α α, X.PosSemidef → Xᵀ.PosSemidef := by
    intro X hX
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hX ⊢
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      have h := congrFun (congrFun hX.1 j) i
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
    · have hStar := hX.2 (star v)
      have hEq : star v ⬝ᵥ Xᵀ.mulVec v = star (star v) ⬝ᵥ X.mulVec (star v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hEq]
      exact hStar
  exact ⟨fun h => by simpa [Matrix.transpose_transpose] using hAux Nᵀ h, hAux N⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Shifted Bob partial transpose is PSD iff shifted Alice partial transpose is PSD! -/
theorem partialTranspose_shift_posSemidef_iff_partialTransposeA_shift (M : Matter) (δ : ℝ) :
    (Classification.partialTranspose M + (δ : ℂ) • (1 : Matter)).PosSemidef ↔
    (partialTransposeA M + (δ : ℂ) • (1 : Matter)).PosSemidef := by
  have hEq : Classification.partialTranspose M + (δ : ℂ) • (1 : Matter) =
      (partialTransposeA M + (δ : ℂ) • (1 : Matter))ᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      partialTranspose_eq_transpose_partialTransposeA]
  rw [hEq]
  exact posSemidef_transpose_iff _

/-- Upper-left `2 × 2` block `A` of a two-qubit matrix `M = [[A, C], [C†, B]]`. -/
def matterBlockA (M : Matter) : QMat := fun b1 b2 => M (0, b1) (0, b2)

/-- Lower-right `2 × 2` block `B` of a two-qubit matrix `M = [[A, C], [C†, B]]`. -/
def matterBlockB (M : Matter) : QMat := fun b1 b2 => M (1, b1) (1, b2)

/-- Upper-right `2 × 2` block `C` of a two-qubit matrix `M = [[A, C], [C†, B]]`. -/
def matterBlockC (M : Matter) : QMat := fun b1 b2 => M (0, b1) (1, b2)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem matterBlockA_isHermitian {M : Matter} (hM : M.IsHermitian) :
    (matterBlockA M).IsHermitian := by
  ext b1 b2
  have h := congrFun (congrFun hM (0, b1)) (0, b2)
  simpa [matterBlockA, Matrix.conjTranspose_apply] using h

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem matterBlockB_isHermitian {M : Matter} (hM : M.IsHermitian) :
    (matterBlockB M).IsHermitian := by
  ext b1 b2
  have h := congrFun (congrFun hM (1, b1)) (1, b2)
  simpa [matterBlockB, Matrix.conjTranspose_apply] using h

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem matterBlock_lowerLeft_eq_conjTranspose {M : Matter} (hM : M.IsHermitian) (b1 b2 : Qubit) :
    M (1, b1) (0, b2) = (matterBlockC M)ᴴ b1 b2 := by
  have h := congrFun (congrFun hM (1, b1)) (0, b2)
  simpa [matterBlockC, Matrix.conjTranspose_apply] using h.symm

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem matterBlockA_posSemidef {M : Matter} (hM : M.PosSemidef) :
    (matterBlockA M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨matterBlockA_isHermitian hM.1, fun u => ?_⟩
  let w : Path → ℂ := fun p => if p.1 = 0 then u p.2 else 0
  have hW := hM.2 w
  have hEq : star u ⬝ᵥ (matterBlockA M).mulVec u = star w ⬝ᵥ M.mulVec w := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, qubit_sum_eq_add,
      w, matterBlockA, ↓reduceIte, (by decide : ¬((1 : Qubit) = 0)), star_zero, zero_mul, mul_zero,
      add_zero]
  rw [hEq]; exact hW

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem matterBlockB_posSemidef {M : Matter} (hM : M.PosSemidef) :
    (matterBlockB M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨matterBlockB_isHermitian hM.1, fun v => ?_⟩
  let w : Path → ℂ := fun p => if p.1 = 1 then v p.2 else 0
  have hW := hM.2 w
  have hEq : star v ⬝ᵥ (matterBlockB M).mulVec v = star w ⬝ᵥ M.mulVec w := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, qubit_sum_eq_add,
      w, matterBlockB, ↓reduceIte, (by decide : ¬((0 : Qubit) = 1)), star_zero, zero_mul, mul_zero,
      zero_add]
  rw [hEq]; exact hW

/-- Explicit `2 × 2` determinant `det2 X = X 0 0 * X 1 1 - X 0 1 * X 1 0`. -/
def det2 (X : QMat) : ℂ := X 0 0 * X 1 1 - X 0 1 * X 1 0

/-- Explicit `2 × 2` adjugate `J = adj2 X`. -/
def adj2 (X : QMat) : QMat := fun i j =>
  match i, j with
  | 0, 0 => X 1 1
  | 0, 1 => -X 0 1
  | 1, 0 => -X 1 0
  | 1, 1 => X 0 0

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem mul_adj2 (X : QMat) : X * adj2 X = det2 X • (1 : QMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, adj2, det2] <;> ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem adj2_mul (X : QMat) : adj2 X * X = det2 X • (1 : QMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, adj2, det2] <;> ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem adj2_isHermitian {X : QMat} (hX : X.IsHermitian) : (adj2 X).IsHermitian := by
  ext i j
  have h00 := congrFun (congrFun hX 0) 0
  have h01 := congrFun (congrFun hX 0) 1
  have h10 := congrFun (congrFun hX 1) 0
  have h11 := congrFun (congrFun hX 1) 1
  simp only [Matrix.conjTranspose_apply] at h00 h01 h10 h11 ⊢
  fin_cases i <;> fin_cases j <;> simp [adj2, h00, h01, h10, h11]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- For ANY PSD `2 × 2` matrix `A`, `det2 (A + δ • 1)` is strictly positive real (`≥ δ² > 0`) for `δ > 0`. -/
theorem det2_shift_pos_real {A : QMat} (hA : A.PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    0 < (det2 (A + (δ : ℂ) • (1 : QMat))).re ∧ (det2 (A + (δ : ℂ) • (1 : QMat))).im = 0 := by
  have hHerm := hA.isHermitian
  have h01h := congrFun (congrFun hHerm 1) 0
  simp only [Matrix.conjTranspose_apply] at h01h
  have hA00 : 0 ≤ (A 0 0).re ∧ (A 0 0).im = 0 := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (fun i => if i = 0 then 1 else 0)
    have hEq : star (fun i : Qubit => if i = 0 then (1 : ℂ) else 0) ⬝ᵥ
        A.mulVec (fun i : Qubit => if i = 0 then (1 : ℂ) else 0) = A 0 0 := by
      simp [dotProduct, Matrix.mulVec]
    rw [hEq] at h
    exact ⟨(Complex.nonneg_iff.mp h).1, (Complex.nonneg_iff.mp h).2.symm⟩
  have hA11 : 0 ≤ (A 1 1).re ∧ (A 1 1).im = 0 := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (fun i => if i = 1 then 1 else 0)
    have hEq : star (fun i : Qubit => if i = 1 then (1 : ℂ) else 0) ⬝ᵥ
        A.mulVec (fun i : Qubit => if i = 1 then (1 : ℂ) else 0) = A 1 1 := by
      simp [dotProduct, Matrix.mulVec]
    rw [hEq] at h
    exact ⟨(Complex.nonneg_iff.mp h).1, (Complex.nonneg_iff.mp h).2.symm⟩
  have hA00eq : A 0 0 = ((A 0 0).re : ℂ) := Complex.ext rfl hA00.2
  have hA11eq : A 1 1 = ((A 1 1).re : ℂ) := Complex.ext rfl hA11.2
  have hA10eq : A 1 0 = (starRingEnd ℂ) (A 0 1) := h01h.symm
  have hN : A 0 1 * (starRingEnd ℂ) (A 0 1) = (Complex.normSq (A 0 1) : ℂ) := Complex.mul_conj _
  have hDetNN : Complex.normSq (A 0 1) ≤ (A 0 0).re * (A 1 1).re := by
    by_cases h0 : (A 0 0).re = 0
    · have hA00z : A 0 0 = 0 := Complex.ext h0 hA00.2
      by_cases hb : A 0 1 = 0
      · rw [hb, map_zero, h0, zero_mul]
      · exfalso
        have hbn : 0 < Complex.normSq (A 0 1) := Complex.normSq_pos.mpr hb
        let t : ℝ := ((A 1 1).re + 1) / (2 * Complex.normSq (A 0 1))
        let u : Qubit → ℂ := fun i => if i = 0 then -(t : ℂ) * A 0 1 else 1
        have hQuad := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 u)).1
        have hExp : star u ⬝ᵥ A.mulVec u =
            (((A 1 1).re - 2 * t * Complex.normSq (A 0 1) : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec, qubit_sum_eq_add, u, ↓reduceIte,
            (by decide : ¬((1 : Qubit) = 0)), Pi.star_apply, Complex.star_def,
            map_mul, map_neg, map_one, Complex.conj_ofReal]
          rw [hA00z, hA11eq, hA10eq]
          simp only [Complex.ofReal_re]
          push_cast
          linear_combination -((2 : ℂ) * (t : ℂ)) * hN
        rw [hExp, Complex.ofReal_re] at hQuad
        have h2t : 2 * t * Complex.normSq (A 0 1) = (A 1 1).re + 1 := by
          dsimp only [t]; field_simp [hbn.ne']
        linarith
    · have hA00pos : 0 < (A 0 0).re := lt_of_le_of_ne hA00.1 (Ne.symm h0)
      let u : Qubit → ℂ := fun i => if i = 0 then -A 0 1 else ((A 0 0).re : ℂ)
      have hQuad := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 u)).1
      have hExp : star u ⬝ᵥ A.mulVec u =
          (((A 0 0).re * ((A 0 0).re * (A 1 1).re - Complex.normSq (A 0 1)) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, qubit_sum_eq_add, u, ↓reduceIte,
          (by decide : ¬((1 : Qubit) = 0)), Pi.star_apply, Complex.star_def,
          map_neg, Complex.conj_ofReal]
        rw [hA00eq, hA11eq, hA10eq]
        simp only [Complex.ofReal_re]
        push_cast
        linear_combination -((A 0 0).re : ℂ) * hN
      rw [hExp, Complex.ofReal_re] at hQuad
      nlinarith
  have hDetEq : det2 (A + (δ : ℂ) • (1 : QMat)) =
      (((A 0 0).re * (A 1 1).re - Complex.normSq (A 0 1) + δ * ((A 0 0).re + (A 1 1).re) + δ ^ 2 : ℝ) : ℂ) := by
    simp only [det2, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      (by decide : ¬((0 : Qubit) = 1)), (by decide : ¬((1 : Qubit) = 0)), smul_eq_mul,
      mul_one, mul_zero, add_zero]
    rw [hA00eq, hA11eq, hA10eq]
    simp only [Complex.ofReal_re]
    push_cast
    linear_combination -hN
  rw [hDetEq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by nlinarith, rfl⟩

/-- The `det(A_δ)`-scaled Gram Schur complement `S_Gram = det(A_δ) B_δ - C† J C` (`J = adj(A_δ)`). -/
def schurGram (M : Matter) (δ : ℝ) : QMat :=
  let Ad : QMat := matterBlockA M + (δ : ℂ) • (1 : QMat)
  let Bd : QMat := matterBlockB M + (δ : ℂ) • (1 : QMat)
  let C : QMat := matterBlockC M
  det2 Ad • Bd - Cᴴ * adj2 Ad * C

/-- The signed partial-transpose Schur defect `Δ = C† J C - C J C†` (`J = adj(A_δ)`). -/
def schurDefect (M : Matter) (δ : ℝ) : QMat :=
  let Ad : QMat := matterBlockA M + (δ : ℂ) • (1 : QMat)
  let C : QMat := matterBlockC M
  Cᴴ * adj2 Ad * C - C * adj2 Ad * Cᴴ

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem schurGram_add_schurDefect (M : Matter) (δ : ℝ) :
    schurGram M δ + schurDefect M δ =
      det2 (matterBlockA M + (δ : ℂ) • (1 : QMat)) • (matterBlockB M + (δ : ℂ) • (1 : QMat)) -
        matterBlockC M * adj2 (matterBlockA M + (δ : ℂ) • (1 : QMat)) * (matterBlockC M)ᴴ := by
  dsimp only [schurGram, schurDefect]
  abel

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem schurGram_isHermitian {M : Matter} (hM : M.PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    (schurGram M δ).IsHermitian := by
  let Ad : QMat := matterBlockA M + (δ : ℂ) • (1 : QMat)
  let Bd : QMat := matterBlockB M + (δ : ℂ) • (1 : QMat)
  let C : QMat := matterBlockC M
  have hAdH : Ad.IsHermitian :=
    (matterBlockA_isHermitian hM.isHermitian).add (by simp [Matrix.IsHermitian, Matrix.conjTranspose_smul])
  have hBdH : Bd.IsHermitian :=
    (matterBlockB_isHermitian hM.isHermitian).add (by simp [Matrix.IsHermitian, Matrix.conjTranspose_smul])
  have hDetIm : (det2 Ad).im = 0 := (det2_shift_pos_real (matterBlockA_posSemidef hM) hδ).2
  have hDetStar : star (det2 Ad) = det2 Ad := Complex.ext rfl (by simp [hDetIm])
  have hJH : (adj2 Ad).IsHermitian := adj2_isHermitian hAdH
  change (det2 Ad • Bd - Cᴴ * adj2 Ad * C)ᴴ = det2 Ad • Bd - Cᴴ * adj2 Ad * C
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hDetStar, hBdH.eq,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hJH.eq, Matrix.mul_assoc]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem schurDefect_isHermitian {M : Matter} (hM : M.PosSemidef) (δ : ℝ) :
    (schurDefect M δ).IsHermitian := by
  let Ad : QMat := matterBlockA M + (δ : ℂ) • (1 : QMat)
  let C : QMat := matterBlockC M
  have hAdH : Ad.IsHermitian :=
    (matterBlockA_isHermitian hM.isHermitian).add (by simp [Matrix.IsHermitian, Matrix.conjTranspose_smul])
  have hJH : (adj2 Ad).IsHermitian := adj2_isHermitian hAdH
  change (Cᴴ * adj2 Ad * C - C * adj2 Ad * Cᴴ)ᴴ = Cᴴ * adj2 Ad * C - C * adj2 Ad * Cᴴ
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hJH.eq, Matrix.mul_assoc, Matrix.mul_assoc]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Exact Signed-Defect Quadratic Form Identity:**
`v† Δ v = (C v)† J (C v) - (C† v)† J (C† v)`. -/
theorem schurDefect_quadForm_eq_sub (M : Matter) (δ : ℝ) (v : Qubit → ℂ) :
    star v ⬝ᵥ (schurDefect M δ).mulVec v =
      star ((matterBlockC M).mulVec v) ⬝ᵥ
        (adj2 (matterBlockA M + (δ : ℂ) • (1 : QMat))).mulVec ((matterBlockC M).mulVec v) -
      star ((matterBlockC M)ᴴ.mulVec v) ⬝ᵥ
        (adj2 (matterBlockA M + (δ : ℂ) • (1 : QMat))).mulVec ((matterBlockC M)ᴴ.mulVec v) := by
  dsimp only [schurDefect]
  set J := adj2 (matterBlockA M + (δ : ℂ) • (1 : QMat))
  set C := matterBlockC M
  rw [Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← star_mulVec_dotProduct_eq]
  · exact (by rw [star_mulVec_dotProduct_eq, Matrix.conjTranspose_conjTranspose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] :
      star (Cᴴ.mulVec v) ⬝ᵥ J.mulVec (Cᴴ.mulVec v) = star v ⬝ᵥ (C * J * Cᴴ).mulVec v).symm

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Immediate vanishing control: whenever `C = C†` (`(matterBlockC M).IsHermitian`), `Δ = 0` identically! -/
theorem schurDefect_eq_zero_of_isHermitian_C (M : Matter) (δ : ℝ)
    (hC : (matterBlockC M).IsHermitian) :
    schurDefect M δ = 0 := by
  dsimp only [schurDefect]
  rw [hC.eq, sub_self]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **EXACT SHIFTED-PPT SCHUR-COMPLEMENT EQUIVALENCE (Arbitrary PSD `M`, Arbitrary `δ > 0`):**
`M^{Γ_B} + δ I_4 ⪰ 0  ↔  S_Gram + Δ ⪰ 0`! -/
theorem partialTranspose_shift_posSemidef_iff_schur_sum_posSemidef
    (M : Matter) (hM : M.PosSemidef) (δ : ℝ) (hδ : 0 < δ) :
    (Classification.partialTranspose M + (δ : ℂ) • (1 : Matter)).PosSemidef ↔
    (schurGram M δ + schurDefect M δ).PosSemidef := by
  rw [partialTranspose_shift_posSemidef_iff_partialTransposeA_shift M δ]
  let Ad : QMat := matterBlockA M + (δ : ℂ) • (1 : QMat)
  let Bd : QMat := matterBlockB M + (δ : ℂ) • (1 : QMat)
  let C : QMat := matterBlockC M
  let J : QMat := adj2 Ad
  let dC : ℂ := det2 Ad
  have hdPos : 0 < dC.re ∧ dC.im = 0 := det2_shift_pos_real (matterBlockA_posSemidef hM) hδ
  have hdEq : dC = (dC.re : ℂ) := Complex.ext rfl hdPos.2
  have hdNe0 : dC ≠ 0 := by
    intro h0; rw [h0] at hdPos; exact lt_irrefl 0 hdPos.1
  have hAdPos : Ad.PosSemidef :=
    (matterBlockA_posSemidef hM).add (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨hδ.le, rfl⟩))
  have hAdH : Ad.IsHermitian := hAdPos.isHermitian
  have hJH : J.IsHermitian := adj2_isHermitian hAdH
  have hPTHerm : (partialTransposeA M + (δ : ℂ) • (1 : Matter)).IsHermitian :=
    (partialTransposeA_isHermitian hM.isHermitian).add
      (by simp [Matrix.IsHermitian, Matrix.conjTranspose_smul])
  have hSumHerm : (schurGram M δ + schurDefect M δ).IsHermitian :=
    (schurGram_isHermitian hM hδ).add (schurDefect_isHermitian hM δ)
  -- Block quadratic form identity for `P := partialTransposeA M + δ • 1` on `w = (u, v)`:
  have hQuadBlock (u v : Qubit → ℂ) :
      let w : Path → ℂ := fun p => if p.1 = 0 then u p.2 else v p.2
      star w ⬝ᵥ (partialTransposeA M + (δ : ℂ) • (1 : Matter)).mulVec w =
        star u ⬝ᵥ Ad.mulVec u + star u ⬝ᵥ Cᴴ.mulVec v +
        star v ⬝ᵥ C.mulVec u + star v ⬝ᵥ Bd.mulVec v := by
    intro w
    simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, partialTransposeA,
      Ad, Bd, C, matterBlockA, matterBlockB, matterBlockC, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, qubit_sum_eq_add,
      w, ↓reduceIte, (by decide : ¬((1 : Qubit) = 0)), Pi.star_apply]
    have hLL00 := matterBlock_lowerLeft_eq_conjTranspose hM.isHermitian 0 0
    have hLL01 := matterBlock_lowerLeft_eq_conjTranspose hM.isHermitian 0 1
    have hLL10 := matterBlock_lowerLeft_eq_conjTranspose hM.isHermitian 1 0
    have hLL11 := matterBlock_lowerLeft_eq_conjTranspose hM.isHermitian 1 1
    simp only [matterBlockC, Matrix.conjTranspose_apply] at hLL00 hLL01 hLL10 hLL11
    simp only [Matrix.one_apply, Prod.mk.injEq, and_true, ↓reduceIte,
      (by decide : ¬((0 : Qubit) = 1)), (by decide : ¬((1 : Qubit) = 0)), and_false,
      smul_eq_mul, mul_zero, mul_one, add_zero, hLL00, hLL01, hLL10, hLL11]
    ring
  -- Key completing-the-square identity:
  -- `dC * (w† P w) = dC⁻¹ * (z† Ad z) + v† (S_Gram + Δ) v` where `z = dC • u + J (Cᴴ v)`!
  have hCompleteSq (u v : Qubit → ℂ) :
      let w : Path → ℂ := fun p => if p.1 = 0 then u p.2 else v p.2
      let z : Qubit → ℂ := dC • u + J.mulVec (Cᴴ.mulVec v)
      dC * (star w ⬝ᵥ (partialTransposeA M + (δ : ℂ) • (1 : Matter)).mulVec w) =
        dC⁻¹ * (star z ⬝ᵥ Ad.mulVec z) + star v ⬝ᵥ (schurGram M δ + schurDefect M δ).mulVec v := by
    intro w z
    rw [hQuadBlock u v, schurGram_add_schurDefect M δ]
    -- Compute `star z ⬝ᵥ Ad.mulVec z` cleanly using `Ad * J = dC • 1` and `J * Ad = dC • 1`:
    have hAdJ : Ad * J = dC • (1 : QMat) := mul_adj2 Ad
    have hJAd : J * Ad = dC • (1 : QMat) := adj2_mul Ad
    have hJAdJ : J * Ad * J = dC • J := by rw [hJAd, Matrix.smul_mul, Matrix.one_mul]
    have hStarD : star dC = dC := Complex.ext rfl (by simp [hdPos.2])
    have hZExp : star z ⬝ᵥ Ad.mulVec z =
        dC * dC * (star u ⬝ᵥ Ad.mulVec u) +
        dC * dC * (star u ⬝ᵥ Cᴴ.mulVec v) +
        dC * dC * (star v ⬝ᵥ C.mulVec u) +
        dC * (star v ⬝ᵥ (C * J * Cᴴ).mulVec v) := by
      have h1 : star u ⬝ᵥ (Ad * J * Cᴴ).mulVec v = dC * (star u ⬝ᵥ Cᴴ.mulVec v) := by
        rw [hAdJ, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have h2 : star v ⬝ᵥ (C * J * Ad).mulVec u = dC * (star v ⬝ᵥ C.mulVec u) := by
        rw [Matrix.mul_assoc, hJAd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul]
      have h3 : star v ⬝ᵥ (C * (J * Ad * J) * Cᴴ).mulVec v =
          dC * (star v ⬝ᵥ (C * J * Cᴴ).mulVec v) := by
        rw [hJAdJ, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      -- Expand `star z ⬝ᵥ Ad.mulVec z` by pure matrix bilinearity (0.01s, zero scalar blowup!):
      have hBil : star z ⬝ᵥ Ad.mulVec z =
          dC * dC * (star u ⬝ᵥ Ad.mulVec u) +
          dC * (star u ⬝ᵥ (Ad * J * Cᴴ).mulVec v) +
          dC * (star v ⬝ᵥ (C * J * Ad).mulVec u) +
          star v ⬝ᵥ (C * (J * Ad * J) * Cᴴ).mulVec v := by
        have hStarZ : star z = dC • star u + star (J.mulVec (Cᴴ.mulVec v)) := by
          ext i; simp [z, hStarD]
        rw [hStarZ, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          add_dotProduct, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have hT2 : star u ⬝ᵥ Ad.mulVec (J.mulVec (Cᴴ.mulVec v)) =
            star u ⬝ᵥ (Ad * J * Cᴴ).mulVec v := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        have hT3 : star (J.mulVec (Cᴴ.mulVec v)) ⬝ᵥ Ad.mulVec u =
            star v ⬝ᵥ (C * J * Ad).mulVec u := by
          rw [star_mulVec_dotProduct_eq J, hJH.eq, star_mulVec_dotProduct_eq Cᴴ,
            Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        have hT4 : star (J.mulVec (Cᴴ.mulVec v)) ⬝ᵥ Ad.mulVec (J.mulVec (Cᴴ.mulVec v)) =
            star v ⬝ᵥ (C * (J * Ad * J) * Cᴴ).mulVec v := by
          rw [star_mulVec_dotProduct_eq J, hJH.eq, star_mulVec_dotProduct_eq Cᴴ,
            Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          simp only [Matrix.mul_assoc]
        rw [hT2, hT3, hT4]; ring
      rw [hBil, h1, h2, h3]; ring
    rw [hZExp, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    field_simp [hdNe0]
    ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hPT⟩
    refine ⟨hSumHerm, fun v => ?_⟩
    -- Plug `u = -(dC⁻¹) • J (Cᴴ v)` so `z = 0`!
    let u : Qubit → ℂ := -(dC⁻¹) • J.mulVec (Cᴴ.mulVec v)
    let w : Path → ℂ := fun p => if p.1 = 0 then u p.2 else v p.2
    have hz0 : dC • u + J.mulVec (Cᴴ.mulVec v) = 0 := by
      ext b
      simp only [u, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul]
      field_simp [hdNe0]; ring
    have hSq := hCompleteSq u v
    dsimp only at hSq
    rw [hz0, Matrix.mulVec_zero, dotProduct_zero, mul_zero, zero_add] at hSq
    have hWnn := Complex.nonneg_iff.mp (hPT w)
    dsimp only [w] at hWnn
    rw [← hSq, hdEq, Complex.nonneg_iff]
    constructor
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hdPos.1.le hWnn.1
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hWnn.2, mul_zero]
  · intro ⟨_, hSch⟩
    refine ⟨hPTHerm, fun w => ?_⟩
    let u : Qubit → ℂ := fun b => w (0, b)
    let v : Qubit → ℂ := fun b => w (1, b)
    have hwEq : w = fun p => if p.1 = 0 then u p.2 else v p.2 := by
      funext ⟨a, b⟩; fin_cases a <;> rfl
    have hSq := hCompleteSq u v
    dsimp only at hSq
    rw [← hwEq] at hSq
    have hZnn := Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hAdPos).2
      (dC • u + J.mulVec (Cᴴ.mulVec v)))
    have hVnn := Complex.nonneg_iff.mp (hSch v)
    have hInvEq : dC⁻¹ = (((dC.re)⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv, ← hdEq]
    have hProdNN : 0 ≤ (dC * (star w ⬝ᵥ (partialTransposeA M + (δ : ℂ) • (1 : Matter)).mulVec w)).re ∧
        (dC * (star w ⬝ᵥ (partialTransposeA M + (δ : ℂ) • (1 : Matter)).mulVec w)).im = 0 := by
      rw [hSq, hInvEq]
      constructor
      · rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact add_nonneg (mul_nonneg (inv_nonneg.mpr hdPos.1.le) hZnn.1) hVnn.1
      · rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          add_zero, ← hZnn.2, mul_zero, ← hVnn.2, add_zero]
    rw [hdEq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, zero_mul, add_zero] at hProdNN
    rw [Complex.nonneg_iff]
    exact ⟨nonneg_of_mul_nonneg_right hProdNN.1 hdPos.1,
      ((mul_eq_zero.mp hProdNN.2).resolve_left hdPos.1.ne').symm⟩

/-! ## Section 2: Exact Arbitrary-`Fintype` Cauchy–Binet `3 × 3` Minor Positivity (`v† S_Gram v ≥ 0`) -/

/-- Explicit `3 × 3` determinant `det3`. -/
def det3 (M : CMatrix (Fin 3) (Fin 3)) : ℂ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

/-- The `3 × 3` minor of `F : CMatrix (Fin 3) ι` on ordered column triple `(i, j, k)`. -/
def minor3 {ι : Type*} (F : CMatrix (Fin 3) ι) (i j k : ι) : ℂ :=
  F 0 i * (F 1 j * F 2 k - F 1 k * F 2 j) -
  F 0 j * (F 1 i * F 2 k - F 1 k * F 2 i) +
  F 0 k * (F 1 i * F 2 j - F 1 j * F 2 i)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **EXACT ARBITRARY-`Fintype` CAUCHY–BINET `3 × 3` MINOR IDENTITY:**
For ANY finite index type `ι` and ANY `F : CMatrix (Fin 3) ι`:
`det3 (F * Fᴴ) = (1 / 6) * ∑_{i, j, k : ι} |minor3 F i j k|²`! -/
theorem cauchyBinet3_det3_gram_eq {ι : Type*} [Fintype ι] (F : CMatrix (Fin 3) ι) :
    det3 (F * Fᴴ) =
      ((1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, Complex.normSq (minor3 F i j k)) : ℝ) := by
  -- Step 1: Express `det3 (F * Fᴴ)` as `∑ i, ∑ j, ∑ k, (F 0 i * F 1 j * F 2 k) * star (minor3 F i j k)`!
  have hCore : det3 (F * Fᴴ) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, (F 0 i * F 1 j * F 2 k) * star (minor3 F i j k) := by
    have hMul3 (a0 a1 a2 b0 b1 b2 : Fin 3) :
        (F * Fᴴ) a0 b0 * ((F * Fᴴ) a1 b1 * (F * Fᴴ) a2 b2) =
        ∑ i : ι, ∑ j : ι, ∑ k : ι,
          F a0 i * F a1 j * F a2 k * (star (F b0 i) * star (F b1 j) * star (F b2 k)) := by
      calc
        (F * Fᴴ) a0 b0 * ((F * Fᴴ) a1 b1 * (F * Fᴴ) a2 b2)
            = ∑ i : ι, (F a0 i * star (F b0 i)) *
                ((∑ j : ι, F a1 j * star (F b1 j)) * (∑ k : ι, F a2 k * star (F b2 k))) := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        _ = ∑ i : ι, ∑ j : ι, (F a0 i * star (F b0 i)) *
                ((F a1 j * star (F b1 j)) * (∑ k : ι, F a2 k * star (F b2 k))) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ i : ι, ∑ j : ι, ∑ k : ι,
              F a0 i * F a1 j * F a2 k * (star (F b0 i) * star (F b1 j) * star (F b2 k)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
    unfold det3
    simp only [mul_sub]
    rw [hMul3 0 1 2 0 1 2, hMul3 0 1 2 0 2 1, hMul3 0 1 2 1 0 2,
      hMul3 0 1 2 1 2 0, hMul3 0 1 2 2 0 1, hMul3 0 1 2 2 1 0]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    simp only [minor3, star_add, star_sub, star_mul']
    ring
  -- Step 2: Symmetrize `hCore` over all 6 permutations of `(i, j, k)`!
  have hP012 : det3 (F * Fᴴ) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, (F 0 i * F 1 j * F 2 k) * star (minor3 F i j k) := hCore
  have hP021 : det3 (F * Fᴴ) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, (F 0 i * F 1 k * F 2 j) * star (minor3 F i k j) := by
    rw [hCore]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hP102 : det3 (F * Fᴴ) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, (F 0 j * F 1 i * F 2 k) * star (minor3 F j i k) := by
    rw [hCore]; exact Finset.sum_comm
  have hP120 : det3 (F * Fᴴ) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, (F 0 j * F 1 k * F 2 i) * star (minor3 F j k i) := by
    rw [hP021]; exact Finset.sum_comm
  have hP201 : det3 (F * Fᴴ) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, (F 0 k * F 1 i * F 2 j) * star (minor3 F k i j) := by
    rw [hP102]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hP210 : det3 (F * Fᴴ) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, (F 0 k * F 1 j * F 2 i) * star (minor3 F k j i) := by
    rw [hP120]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hSix : (6 : ℂ) * det3 (F * Fᴴ) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, (Complex.normSq (minor3 F i j k) : ℂ) := by
    have hAdd : (6 : ℂ) * det3 (F * Fᴴ) =
        det3 (F * Fᴴ) + det3 (F * Fᴴ) + det3 (F * Fᴴ) +
        det3 (F * Fᴴ) + det3 (F * Fᴴ) + det3 (F * Fᴴ) := by ring
    conv_lhs =>
      rw [hAdd]
      arg 1; arg 1; arg 1; arg 1; arg 1; rw [hP012]
    conv_lhs =>
      arg 1; arg 1; arg 1; arg 1; arg 2; rw [hP021]
    conv_lhs =>
      arg 1; arg 1; arg 1; arg 2; rw [hP102]
    conv_lhs =>
      arg 1; arg 1; arg 2; rw [hP120]
    conv_lhs =>
      arg 1; arg 2; rw [hP201]
    conv_lhs =>
      arg 2; rw [hP210]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hNorm : (Complex.normSq (minor3 F i j k) : ℂ) = minor3 F i j k * star (minor3 F i j k) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [hNorm]
    have hS021 : minor3 F i k j = -minor3 F i j k := by unfold minor3; ring
    have hS102 : minor3 F j i k = -minor3 F i j k := by unfold minor3; ring
    have hS120 : minor3 F j k i = minor3 F i j k := by unfold minor3; ring
    have hS201 : minor3 F k i j = minor3 F i j k := by unfold minor3; ring
    have hS210 : minor3 F k j i = -minor3 F i j k := by unfold minor3; ring
    rw [hS021, hS102, hS120, hS201, hS210, star_neg]
    have hMin : minor3 F i j k =
        F 0 i * F 1 j * F 2 k - F 0 i * F 1 k * F 2 j - F 0 j * F 1 i * F 2 k +
        F 0 j * F 1 k * F 2 i + F 0 k * F 1 i * F 2 j - F 0 k * F 1 j * F 2 i := by
      unfold minor3; ring
    rw [hMin]; ring
  push_cast
  rw [← hSix]
  ring

/-- The `3 × |ι|` Gram matrix `F(v)` formed from the two upper rows `G (0, 0)`, `G (0, 1)`
and the lower row selected by `v`: `v₀* G (1, 0) + v₁* G (1, 1)`. -/
def schurGramRow3 {ι : Type*} (G : CMatrix Path ι) (v : Qubit → ℂ) : CMatrix (Fin 3) ι :=
  fun r c =>
    match r with
    | 0 => G (0, 0) c
    | 1 => G (0, 1) c
    | 2 => star (v 0) * G (1, 0) c + star (v 1) * G (1, 1) c

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Exact Block-Determinant Identity Linking `F(v) F(v)ᴴ` to `v† S_Gram v`:**
Whenever `G * Gᴴ = M + δ I_4`, `det3 (F(v) * F(v)ᴴ) = v† S_Gram v`! -/
theorem det3_schurGramRow3_mul_conjTranspose {ι : Type*} [Fintype ι]
    (M : Matter) (δ : ℝ) (G : CMatrix Path ι)
    (hG : G * Gᴴ = M + (δ : ℂ) • (1 : Matter)) (v : Qubit → ℂ) :
    det3 (schurGramRow3 G v * (schurGramRow3 G v)ᴴ) =
      star v ⬝ᵥ (schurGram M δ).mulVec v := by
  have hE (p q : Path) : (∑ c : ι, G p c * star (G q c)) = (M + (δ : ℂ) • (1 : Matter)) p q := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hG p) q
  let Ad : QMat := matterBlockA M + (δ : ℂ) • (1 : QMat)
  let Bd : QMat := matterBlockB M + (δ : ℂ) • (1 : QMat)
  let C : QMat := matterBlockC M
  have hH : M.IsHermitian := by
    have hGH : (G * Gᴴ).IsHermitian := by
      simp [Matrix.IsHermitian, Matrix.conjTranspose_mul]
    rw [hG] at hGH
    ext p q
    have h := congrFun (congrFun hGH p) q
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, star_add, Complex.star_def] at h ⊢
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, smul_eq_mul, mul_one, Complex.conj_ofReal] at h ⊢
      linear_combination h
    · have hqp : q ≠ p := Ne.symm hpq
      simp only [hpq, hqp, ↓reduceIte, smul_eq_mul, mul_zero, map_zero, add_zero] at h ⊢
      exact h
  have h00 : (schurGramRow3 G v * (schurGramRow3 G v)ᴴ) 0 0 = Ad 0 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, schurGramRow3, Ad, matterBlockA] using
      hE (0, 0) (0, 0)
  have h01 : (schurGramRow3 G v * (schurGramRow3 G v)ᴴ) 0 1 = Ad 0 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, schurGramRow3, Ad, matterBlockA] using
      hE (0, 0) (0, 1)
  have h10 : (schurGramRow3 G v * (schurGramRow3 G v)ᴴ) 1 0 = Ad 1 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, schurGramRow3, Ad, matterBlockA] using
      hE (0, 1) (0, 0)
  have h11 : (schurGramRow3 G v * (schurGramRow3 G v)ᴴ) 1 1 = Ad 1 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, schurGramRow3, Ad, matterBlockA] using
      hE (0, 1) (0, 1)
  have h02 : (schurGramRow3 G v * (schurGramRow3 G v)ᴴ) 0 2 = C 0 0 * v 0 + C 0 1 * v 1 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, schurGramRow3, star_add, star_mul',
      star_star, mul_add, Finset.sum_add_distrib]
    have s0 : (∑ c : ι, G (0, 0) c * (v 0 * star (G (1, 0) c))) = C 0 0 * v 0 := by
      have h1 : (∑ c : ι, G (0, 0) c * (v 0 * star (G (1, 0) c))) =
          (∑ c : ι, G (0, 0) c * star (G (1, 0) c)) * v 0 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [h1, hE (0, 0) (1, 0)]; simp [C, matterBlockC]
    have s1 : (∑ c : ι, G (0, 0) c * (v 1 * star (G (1, 1) c))) = C 0 1 * v 1 := by
      have h1 : (∑ c : ι, G (0, 0) c * (v 1 * star (G (1, 1) c))) =
          (∑ c : ι, G (0, 0) c * star (G (1, 1) c)) * v 1 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [h1, hE (0, 0) (1, 1)]; simp [C, matterBlockC]
    rw [s0, s1]
  have h12 : (schurGramRow3 G v * (schurGramRow3 G v)ᴴ) 1 2 = C 1 0 * v 0 + C 1 1 * v 1 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, schurGramRow3, star_add, star_mul',
      star_star, mul_add, Finset.sum_add_distrib]
    have s0 : (∑ c : ι, G (0, 1) c * (v 0 * star (G (1, 0) c))) = C 1 0 * v 0 := by
      have h1 : (∑ c : ι, G (0, 1) c * (v 0 * star (G (1, 0) c))) =
          (∑ c : ι, G (0, 1) c * star (G (1, 0) c)) * v 0 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [h1, hE (0, 1) (1, 0)]; simp [C, matterBlockC]
    have s1 : (∑ c : ι, G (0, 1) c * (v 1 * star (G (1, 1) c))) = C 1 1 * v 1 := by
      have h1 : (∑ c : ι, G (0, 1) c * (v 1 * star (G (1, 1) c))) =
          (∑ c : ι, G (0, 1) c * star (G (1, 1) c)) * v 1 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [h1, hE (0, 1) (1, 1)]; simp [C, matterBlockC]
    rw [s0, s1]
  have h20 : (schurGramRow3 G v * (schurGramRow3 G v)ᴴ) 2 0 =
      star (v 0) * Cᴴ 0 0 + star (v 1) * Cᴴ 1 0 := by
    have s0 : (∑ c : ι, star (v 0) * G (1, 0) c * star (G (0, 0) c)) = star (v 0) * Cᴴ 0 0 := by
      have h1 : (∑ c : ι, star (v 0) * G (1, 0) c * star (G (0, 0) c)) =
          star (v 0) * (∑ c : ι, G (1, 0) c * star (G (0, 0) c)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [h1, hE (1, 0) (0, 0)]
      have hL := matterBlock_lowerLeft_eq_conjTranspose hH 0 0
      simp [C, hL]
    have s1 : (∑ c : ι, star (v 1) * G (1, 1) c * star (G (0, 0) c)) = star (v 1) * Cᴴ 1 0 := by
      have h1 : (∑ c : ι, star (v 1) * G (1, 1) c * star (G (0, 0) c)) =
          star (v 1) * (∑ c : ι, G (1, 1) c * star (G (0, 0) c)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [h1, hE (1, 1) (0, 0)]
      have hL := matterBlock_lowerLeft_eq_conjTranspose hH 1 0
      simp [C, hL]
    calc
      (schurGramRow3 G v * (schurGramRow3 G v)ᴴ) 2 0
          = (∑ c : ι, star (v 0) * G (1, 0) c * star (G (0, 0) c)) +
            (∑ c : ι, star (v 1) * G (1, 1) c * star (G (0, 0) c)) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, schurGramRow3, add_mul,
              Finset.sum_add_distrib]
      _ = star (v 0) * Cᴴ 0 0 + star (v 1) * Cᴴ 1 0 := by rw [s0, s1]
  have h21 : (schurGramRow3 G v * (schurGramRow3 G v)ᴴ) 2 1 =
      star (v 0) * Cᴴ 0 1 + star (v 1) * Cᴴ 1 1 := by
    have s0 : (∑ c : ι, star (v 0) * G (1, 0) c * star (G (0, 1) c)) = star (v 0) * Cᴴ 0 1 := by
      have h1 : (∑ c : ι, star (v 0) * G (1, 0) c * star (G (0, 1) c)) =
          star (v 0) * (∑ c : ι, G (1, 0) c * star (G (0, 1) c)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [h1, hE (1, 0) (0, 1)]
      have hL := matterBlock_lowerLeft_eq_conjTranspose hH 0 1
      simp [C, hL]
    have s1 : (∑ c : ι, star (v 1) * G (1, 1) c * star (G (0, 1) c)) = star (v 1) * Cᴴ 1 1 := by
      have h1 : (∑ c : ι, star (v 1) * G (1, 1) c * star (G (0, 1) c)) =
          star (v 1) * (∑ c : ι, G (1, 1) c * star (G (0, 1) c)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [h1, hE (1, 1) (0, 1)]
      have hL := matterBlock_lowerLeft_eq_conjTranspose hH 1 1
      simp [C, hL]
    calc
      (schurGramRow3 G v * (schurGramRow3 G v)ᴴ) 2 1
          = (∑ c : ι, star (v 0) * G (1, 0) c * star (G (0, 1) c)) +
            (∑ c : ι, star (v 1) * G (1, 1) c * star (G (0, 1) c)) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, schurGramRow3, add_mul,
              Finset.sum_add_distrib]
      _ = star (v 0) * Cᴴ 0 1 + star (v 1) * Cᴴ 1 1 := by rw [s0, s1]
  have h22 : (schurGramRow3 G v * (schurGramRow3 G v)ᴴ) 2 2 =
      star (v 0) * (Bd 0 0 * v 0 + Bd 0 1 * v 1) +
      star (v 1) * (Bd 1 0 * v 0 + Bd 1 1 * v 1) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, schurGramRow3, star_add, star_mul',
      star_star, add_mul, mul_add, Finset.sum_add_distrib]
    have hTerm (b1 b2 : Qubit) :
        (∑ c : ι, star (v b1) * G (1, b1) c * (v b2 * star (G (1, b2) c))) =
          star (v b1) * (Bd b1 b2 * v b2) := by
      have h1 : (∑ c : ι, star (v b1) * G (1, b1) c * (v b2 * star (G (1, b2) c))) =
          star (v b1) * ((∑ c : ι, G (1, b1) c * star (G (1, b2) c)) * v b2) := by
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [h1, hE (1, b1) (1, b2)]
      fin_cases b1 <;> fin_cases b2 <;> simp [Bd, matterBlockB]
    rw [hTerm 0 0, hTerm 0 1, hTerm 1 0, hTerm 1 1]; ring
  unfold det3 schurGram
  rw [h00, h01, h10, h11, h02, h12, h20, h21, h22]
  dsimp only [Ad, Bd, C]
  simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Pi.star_apply, smul_eq_mul, qubit_sum_eq_add, det2, adj2]
  ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **CAUCHY–BINET `3 × 3` MINOR POSITIVITY OF `v† S_Gram v` (Arbitrary Finite `ι`):** -/
theorem schurGram_quadForm_eq_cauchyBinet_minors {ι : Type*} [Fintype ι]
    (M : Matter) (δ : ℝ) (G : CMatrix Path ι)
    (hG : G * Gᴴ = M + (δ : ℂ) • (1 : Matter)) (v : Qubit → ℂ) :
    star v ⬝ᵥ (schurGram M δ).mulVec v =
      (((1 / 6 : ℝ) * ∑ i : ι, ∑ j : ι, ∑ k : ι,
        Complex.normSq (minor3 (schurGramRow3 G v) i j k) : ℝ) : ℂ) := by
  rw [← det3_schurGramRow3_mul_conjTranspose M δ G hG v, cauchyBinet3_det3_gram_eq]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Immediate nonnegativity of `v† S_Gram v` via its explicit sum of squared `3 × 3` minors! -/
theorem schurGram_quadForm_nonneg_of_gram {ι : Type*} [Fintype ι]
    (M : Matter) (δ : ℝ) (G : CMatrix Path ι)
    (hG : G * Gᴴ = M + (δ : ℂ) • (1 : Matter)) (v : Qubit → ℂ) :
    0 ≤ (star v ⬝ᵥ (schurGram M δ).mulVec v).re ∧
    (star v ⬝ᵥ (schurGram M δ).mulVec v).im = 0 := by
  rw [schurGram_quadForm_eq_cauchyBinet_minors M δ G hG v, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _), rfl⟩

/-! ## Section 3: Exact Routed Unnormalized Component-Pinched Native-`ρ` Gram Matrix Construction -/

/-- Index type for the routed unnormalized component-pinched native-`ρ` Gram matrix with `√δ I_4` padding:
- `Sum.inl (c, r, k, α)`: component `c`, output mediator label `r`, unnormalized `CFC.sqrt (ρ_c)` column `k`,
  and spectral eigenvector `α` of `ctx.ω.matrix`.
- `Sum.inr p'`: diagonal `√δ I_4` padding column `p' : Path`. -/
abbrev RoutedGramIdx (B : Type) [Fintype B] [DecidableEq B]
    (H : BusMat B) (hH : H.IsHermitian) :=
  (GraphComp H hH × Label B × Label B × Path) ⊕ Path

/-- Unnormalized matrix square root of the `c`-th `H`-component block of native `ρ` (keeps full
diagonal mass & zero-weight blocks cleanly with zero division!). -/
def componentBlockSqrt (H : BusMat B) (hH : H.IsHermitian)
    (ρ : Density (Label B)) (c : GraphComp H hH) : BusMat B :=
  CFC.sqrt (componentBlock (compOf H hH) c ρ.matrix)

omit [Nonempty B] in
theorem componentBlockSqrt_mul_conjTranspose (H : BusMat B) (hH : H.IsHermitian)
    (ρ : Density (Label B)) (c : GraphComp H hH) :
    componentBlockSqrt H hH ρ c * (componentBlockSqrt H hH ρ c)ᴴ =
      componentBlock (compOf H hH) c ρ.matrix := by
  let Yc : BusMat B := componentBlock (compOf H hH) c ρ.matrix
  have hYcPos : Yc.PosSemidef := componentBlock_posSemidef (compOf H hH) c ρ.matrix ρ.positive
  have hYcNN : (0 : BusMat B) ≤ Yc := Matrix.nonneg_iff_posSemidef.mpr hYcPos
  have hSqrtPos : (CFC.sqrt Yc).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Yc)
  change CFC.sqrt Yc * (CFC.sqrt Yc)ᴴ = Yc
  rw [hSqrtPos.isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self Yc hYcNN

/-- **Routed Unnormalized Component-Pinched Native-`ρ` Gram Matrix (`4 × |RoutedGramIdx|`):**
Combines the routed terminal amplitudes of `ctx.T` acting on `ctx.ω`'s positive eigenvectors and the
unnormalized `CFC.sqrt` of every `H`-component block of `ρ`, padded with `√δ I_4`! -/
def routedNativeGram (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (ρ : Density (Label B)) (δ : ℝ) :
    CMatrix Path (RoutedGramIdx B H hH) := fun p idx =>
  match idx with
  | Sum.inl (c, r, k, α) =>
      let hωh := ctx.ω.positive.isHermitian
      let S : Matter := hωh.eigenvectorUnitary
      let lam : Path → ℝ := hωh.eigenvalues
      let Rc : BusMat B := componentBlockSqrt H hH ρ c
      ((Real.sqrt (lam α) : ℝ) : ℂ) *
        (∑ s : Path, ∑ j : Label B, ctx.T (p, r) (s, j) * S s α * Rc j k)
  | Sum.inr p' =>
      ((Real.sqrt δ : ℝ) : ℂ) * (if p = p' then 1 else 0)

/-- **EXACT ROUTED NATIVE-`ρ` GRAM FACTORIZATION (Arbitrary Finite Nonempty `B`, Arbitrary `δ ≥ 0`):**
`routedNativeGram ctx H hH ρ δ * (routedNativeGram ctx H hH ρ δ)ᴴ = terminalMatter ctx ρ.matrix + δ I_4`! -/
theorem routedNativeGram_mul_conjTranspose (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B)) (δ : ℝ) (hδ : 0 ≤ δ) :
    routedNativeGram ctx H hH ρ δ * (routedNativeGram ctx H hH ρ δ)ᴴ =
      terminalMatter ctx ρ.matrix + (δ : ℂ) • (1 : Matter) := by
  let hωh := ctx.ω.positive.isHermitian
  let S : Matter := hωh.eigenvectorUnitary
  let lam : Path → ℝ := hωh.eigenvalues
  have hLamNN (α : Path) : 0 ≤ lam α := ctx.ω.positive.eigenvalues_nonneg α
  have hωSpec : ctx.ω.matrix = S * Matrix.diagonal (fun α => (lam α : ℂ)) * Sᴴ := by
    simpa only [S, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hωh.spectral_theorem
  have hωEntry (s1 s2 : Path) :
      ctx.ω.matrix s1 s2 = ∑ α : Path, (lam α : ℂ) * S s1 α * star (S s2 α) := by
    rw [hωSpec, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun α _ => by ring
  have hPinch := (ctx_terminalMatter_componentPinch ctx H hH hKern ρ).2
  ext p1 p2
  rw [hPinch, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  congr 1
  · -- Left sum (`Sum.inl`) equals `∑ c, terminalMatter ctx (componentBlock c ρ) p1 p2`:
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    let Rc : BusMat B := componentBlockSqrt H hH ρ c
    have hRcSq (j1 j2 : Label B) :
        (∑ k : Label B, Rc j1 k * star (Rc j2 k)) = componentBlock (compOf H hH) c ρ.matrix j1 j2 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
        congrFun (congrFun (componentBlockSqrt_mul_conjTranspose H hH ρ c) j1) j2
    rw [Fintype.sum_prod_type]
    simp only [terminalMatter, partialTraceRight]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type]
    have hSqLam (α : Path) :
        ((Real.sqrt (lam α) : ℝ) : ℂ) * star ((Real.sqrt (lam α) : ℝ) : ℂ) = (lam α : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hLamNN α)]
    have hLHS :
        (∑ k : Label B, ∑ α : Path,
          routedNativeGram ctx H hH ρ δ p1 (Sum.inl (c, r, k, α)) *
            (routedNativeGram ctx H hH ρ δ)ᴴ (Sum.inl (c, r, k, α)) p2) =
        ∑ s1 : Path, ∑ j1 : Label B, ∑ s2 : Path, ∑ j2 : Label B,
          ctx.T (p1, r) (s1, j1) * (ctx.ω.matrix s1 s2 * componentBlock (compOf H hH) c ρ.matrix j1 j2) *
            star (ctx.T (p2, r) (s2, j2)) := by
      have hTerm (k : Label B) (α : Path) :
          routedNativeGram ctx H hH ρ δ p1 (Sum.inl (c, r, k, α)) *
            (routedNativeGram ctx H hH ρ δ)ᴴ (Sum.inl (c, r, k, α)) p2 =
          ∑ s1 : Path, ∑ j1 : Label B, ∑ s2 : Path, ∑ j2 : Label B,
            ctx.T (p1, r) (s1, j1) *
              (((lam α : ℂ) * S s1 α * star (S s2 α)) * (Rc j1 k * star (Rc j2 k))) *
              star (ctx.T (p2, r) (s2, j2)) := by
        simp only [routedNativeGram, Matrix.conjTranspose_apply, star_mul, star_sum]
        change ((Real.sqrt (lam α) : ℝ) : ℂ) *
            (∑ s : Path, ∑ j : Label B, ctx.T (p1, r) (s, j) * S s α * Rc j k) *
          ((∑ x : Path, ∑ x_1 : Label B,
              star (Rc x_1 k) * (star (S x α) * star (ctx.T (p2, r) (x, x_1)))) *
            star ((Real.sqrt (lam α) : ℝ) : ℂ)) = _
        have hFactor :
            ((Real.sqrt (lam α) : ℝ) : ℂ) *
                (∑ s : Path, ∑ j : Label B, ctx.T (p1, r) (s, j) * S s α * Rc j k) *
              ((∑ x : Path, ∑ x_1 : Label B,
                  star (Rc x_1 k) * (star (S x α) * star (ctx.T (p2, r) (x, x_1)))) *
                star ((Real.sqrt (lam α) : ℝ) : ℂ)) =
            (((Real.sqrt (lam α) : ℝ) : ℂ) * star ((Real.sqrt (lam α) : ℝ) : ℂ)) *
              ((∑ s : Path, ∑ j : Label B, ctx.T (p1, r) (s, j) * S s α * Rc j k) *
                (∑ x : Path, ∑ x_1 : Label B,
                  star (Rc x_1 k) * (star (S x α) * star (ctx.T (p2, r) (x, x_1))))) := by
          ring
        rw [hFactor, hSqLam α]
        calc
          (lam α : ℂ) *
              ((∑ s : Path, ∑ j : Label B, ctx.T (p1, r) (s, j) * S s α * Rc j k) *
                (∑ x : Path, ∑ x_1 : Label B,
                  star (Rc x_1 k) * (star (S x α) * star (ctx.T (p2, r) (x, x_1)))))
              = ∑ s1 : Path, (lam α : ℂ) *
                  ((∑ j1 : Label B, ctx.T (p1, r) (s1, j1) * S s1 α * Rc j1 k) *
                    (∑ s2 : Path, ∑ j2 : Label B,
                      star (Rc j2 k) * (star (S s2 α) * star (ctx.T (p2, r) (s2, j2))))) := by
                rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ s1 : Path, ∑ j1 : Label B, (lam α : ℂ) *
                  ((ctx.T (p1, r) (s1, j1) * S s1 α * Rc j1 k) *
                    (∑ s2 : Path, ∑ j2 : Label B,
                      star (Rc j2 k) * (star (S s2 α) * star (ctx.T (p2, r) (s2, j2))))) := by
                refine Finset.sum_congr rfl fun s1 _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ s1 : Path, ∑ j1 : Label B, ∑ s2 : Path, ∑ j2 : Label B,
                ctx.T (p1, r) (s1, j1) *
                  (((lam α : ℂ) * S s1 α * star (S s2 α)) * (Rc j1 k * star (Rc j2 k))) *
                  star (ctx.T (p2, r) (s2, j2)) := by
                refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun j1 _ => ?_
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s2 _ => Finset.sum_congr rfl fun j2 _ => by ring
      simp_rw [hTerm]
      -- Swap `(k, α)` inside `(s1, j1, s2, j2)` cleanly via one `trans`!
      have hSwap :
          (∑ k : Label B, ∑ α : Path,
            ∑ s1 : Path, ∑ j1 : Label B, ∑ s2 : Path, ∑ j2 : Label B,
              ctx.T (p1, r) (s1, j1) *
                (((lam α : ℂ) * S s1 α * star (S s2 α)) * (Rc j1 k * star (Rc j2 k))) *
                star (ctx.T (p2, r) (s2, j2))) =
          ∑ s1 : Path, ∑ j1 : Label B, ∑ s2 : Path, ∑ j2 : Label B,
            ∑ k : Label B, ∑ α : Path,
              ctx.T (p1, r) (s1, j1) *
                (((lam α : ℂ) * S s1 α * star (S s2 α)) * (Rc j1 k * star (Rc j2 k))) *
                star (ctx.T (p2, r) (s2, j2)) := by
        -- Move `α` past `s1, j1, s2, j2`, then `k` past `s1, j1, s2, j2`:
        have hIn (k : Label B) :
            (∑ α : Path, ∑ s1 : Path, ∑ j1 : Label B, ∑ s2 : Path, ∑ j2 : Label B,
              ctx.T (p1, r) (s1, j1) *
                (((lam α : ℂ) * S s1 α * star (S s2 α)) * (Rc j1 k * star (Rc j2 k))) *
                star (ctx.T (p2, r) (s2, j2))) =
            ∑ s1 : Path, ∑ j1 : Label B, ∑ s2 : Path, ∑ j2 : Label B, ∑ α : Path,
              ctx.T (p1, r) (s1, j1) *
                (((lam α : ℂ) * S s1 α * star (S s2 α)) * (Rc j1 k * star (Rc j2 k))) *
                star (ctx.T (p2, r) (s2, j2)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s2 _ => ?_
          exact Finset.sum_comm
        simp_rw [hIn]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s2 _ => ?_
        exact Finset.sum_comm
      rw [hSwap]
      refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun j1 _ =>
        Finset.sum_congr rfl fun s2 _ => Finset.sum_congr rfl fun j2 _ => ?_
      rw [hωEntry s1 s2, ← hRcSq j1 j2]
      simp only [Finset.sum_mul, Finset.mul_sum]
    rw [hLHS]
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    have hR :
        (∑ s2 : Path, ∑ j2 : Label B,
          (∑ x : Whole (Label B), ctx.T (p1, r) x * (ctx.ω.matrix x.1 s2 * componentBlock (compOf H hH) c ρ.matrix x.2 j2)) *
            star (ctx.T (p2, r) (s2, j2))) =
        ∑ s1 : Path, ∑ j1 : Label B, ∑ s2 : Path, ∑ j2 : Label B,
          ctx.T (p1, r) (s1, j1) * (ctx.ω.matrix s1 s2 * componentBlock (compOf H hH) c ρ.matrix j1 j2) *
            star (ctx.T (p2, r) (s2, j2)) := by
      simp_rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_mul]
      have hIn (s2 : Path) :
          (∑ j2 : Label B, ∑ s1 : Path, ∑ j1 : Label B,
            ctx.T (p1, r) (s1, j1) * (ctx.ω.matrix s1 s2 * componentBlock (compOf H hH) c ρ.matrix j1 j2) *
              star (ctx.T (p2, r) (s2, j2))) =
          ∑ s1 : Path, ∑ j1 : Label B, ∑ j2 : Label B,
            ctx.T (p1, r) (s1, j1) * (ctx.ω.matrix s1 s2 * componentBlock (compOf H hH) c ρ.matrix j1 j2) *
              star (ctx.T (p2, r) (s2, j2)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s1 _ => Finset.sum_comm
      simp_rw [hIn]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s1 _ => Finset.sum_comm
    exact hR.symm
  · -- Right sum (`Sum.inr`) equals `(δ : ℂ) • (1 : Matter) p1 p2`:
    rw [Finset.sum_eq_single p1]
    · simp only [routedNativeGram, Matrix.conjTranspose_apply, ↓reduceIte, mul_one, star_mul',
        Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h12 : p1 = p2
      · subst h12
        simp only [↓reduceIte, map_one, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt hδ]
      · have h21 : p2 ≠ p1 := Ne.symm h12
        simp [h12, h21]
    · intro p' _ hp'; simp [routedNativeGram, Ne.symm hp']
    · simp

/-- **EXACT NATIVE-`ρ` CAUCHY–BINET `3 × 3` MINOR REPRESENTATION OF `v† S_Gram v` (Arbitrary Finite `B`):** -/
theorem terminalMatter_schurGram_eq_routed_cauchyBinet (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B)) (δ : ℝ) (hδ : 0 ≤ δ) (v : Qubit → ℂ) :
    star v ⬝ᵥ (schurGram (terminalMatter ctx ρ.matrix) δ).mulVec v =
      (((1 / 6 : ℝ) * ∑ i : RoutedGramIdx B H hH, ∑ j : RoutedGramIdx B H hH,
        ∑ k : RoutedGramIdx B H hH,
          Complex.normSq (minor3 (schurGramRow3 (routedNativeGram ctx H hH ρ δ) v) i j k) : ℝ) : ℂ) :=
  schurGram_quadForm_eq_cauchyBinet_minors (terminalMatter ctx ρ.matrix) δ
    (routedNativeGram ctx H hH ρ δ) (routedNativeGram_mul_conjTranspose ctx H hH hKern ρ δ hδ) v

/-- **EXACT WEIGHTED REACHED-COMPARISON EIGENSECTOR ROUTING (Arbitrary Finite `B`):**
Under `reachedOrderReflection ctx * (ω ⊗ 1) = (K * ω) ⊗ diag(f)`, for ANY positive source
eigenvector `ψ` (`ω ψ = λ ψ`, `λ > 0`) which is an eigenstate of `K` with sign `σ ∈ {±1}`
(`K ψ = σ • ψ`), EVERY input label `j : Label B` is routed strictly to output labels `r`
satisfying `(if r.1 = 0 then (1 : ℂ) else -1) = σ * f j` (every disallowed output order
amplitude vanishes identically: `∑ s, ctx.T (p, r) (s, j) * ψ s = 0`)! -/
theorem reachedComparison_eigensector_route (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ψ : Path → ℂ) (lam : ℝ) (hLamPos : 0 < lam) (σ : ℂ)
    (hωψ : ctx.ω.matrix.mulVec ψ = (lam : ℂ) • ψ)
    (hKψ : K.mulVec ψ = σ • ψ)
    (j : Label B) (p : Path) (r : Label B)
    (hDisallowed : (if r.1 = 0 then (1 : ℂ) else -1) ≠ σ * f j) :
    ∑ s : Path, ctx.T (p, r) (s, j) * ψ s = 0 := by
  let Z : Gate B := outputOrderSign (M := Label B) Prod.fst
  -- Apply `ctx.T` on the left of `hCompare`:
  -- `Z * ctx.T * (ω ⊗ 1) = ctx.T * ((K * ω) ⊗ diag(f))`!
  have hZT : Z * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      ctx.T * ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) := by
    have h := congrArg (fun X => ctx.T * X) hCompare
    dsimp only at h
    unfold reachedOrderReflection at h
    have hUnit : ctx.T * ctx.Tᴴ = 1 := (ctx.hG_unit ctx.T ctx.hT_mem).2
    calc
      Z * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))
          = (ctx.T * ctx.Tᴴ) * Z * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) := by
            rw [hUnit, Matrix.one_mul]
      _ = ctx.T * (ctx.Tᴴ * Z * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) := by
            simp only [Matrix.mul_assoc]
      _ = ctx.T * ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) := h
  -- Evaluate both sides on vector `ψ ⊗ e_j` at output coordinate `(p, r)`!
  let vj : Whole (Label B) → ℂ := fun x => if x.2 = j then ψ x.1 else 0
  have hEq := congrFun (congrArg (fun M => M.mulVec vj) hZT) (p, r)
  dsimp only at hEq
  have hLHS :
      (Z * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))).mulVec vj (p, r) =
      (lam : ℂ) * (if r.1 = 0 then (1 : ℂ) else -1) * (∑ s : Path, ctx.T (p, r) (s, j) * ψ s) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : (ctx.ω.matrix ⊗ₖ (1 : BusMat B)).mulVec vj = fun x => if x.2 = j then (lam : ℂ) * ψ x.1 else 0 := by
      funext ⟨s, l⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, vj]
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
      by_cases hlj : l = j
      · subst hlj
        simp only [↓reduceIte]
        have hIn (u : Path) : (∑ k : Label B, ctx.ω.matrix s u * (if l = k then (1 : ℂ) else 0) *
            (if k = l then ψ u else 0)) = ctx.ω.matrix s u * ψ u := by
          rw [Finset.sum_eq_single l]
          · simp
          · intro k _ hkl; simp [hkl]
          · simp
        simp_rw [hIn]
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hωψ s
      · simp only [hlj, ↓reduceIte]
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases hlk : l = k
        · subst hlk; simp [hlj]
        · simp [hlk]
    rw [h1]
    have hZmv : ∀ w : Whole (Label B) → ℂ, (Z.mulVec w) (p, r) =
        (if r.1 = 0 then (1 : ℂ) else -1) * w (p, r) := fun w => by
      simp only [Z, outputOrderSign, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (p, r)]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    rw [hZmv]
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    have hInner (s : Path) :
        (∑ l : Label B, ctx.T (p, r) (s, l) * (if l = j then (lam : ℂ) * ψ s else 0)) =
        (lam : ℂ) * (ctx.T (p, r) (s, j) * ψ s) := by
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro l _ hlj; simp [hlj]
      · simp
    simp_rw [hInner, ← Finset.mul_sum]
    ring
  have hRHS :
      (ctx.T * ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)).mulVec vj (p, r) =
      (lam : ℂ) * (σ * f j) * (∑ s : Path, ctx.T (p, r) (s, j) * ψ s) := by
    rw [← Matrix.mulVec_mulVec]
    have hKωψ : (K * ctx.ω.matrix).mulVec ψ = ((lam : ℂ) * σ) • ψ := by
      rw [← Matrix.mulVec_mulVec, hωψ, Matrix.mulVec_smul, hKψ, smul_smul]
    have h1 : ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f).mulVec vj =
        fun x => if x.2 = j then (lam : ℂ) * (σ * f j) * ψ x.1 else 0 := by
      funext ⟨s, l⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, vj]
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
      by_cases hlj : l = j
      · subst hlj
        simp only [↓reduceIte]
        have hIn (u : Path) : (∑ k : Label B, (K * ctx.ω.matrix) s u * (if l = k then f l else 0) *
            (if k = l then ψ u else 0)) = ((K * ctx.ω.matrix) s u * ψ u) * f l := by
          rw [Finset.sum_eq_single l]
          · simp; ring
          · intro k _ hkl; simp [hkl]
          · simp
        simp_rw [hIn, ← Finset.sum_mul]
        have hK := congrFun hKωψ s
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hK
        rw [hK]; ring
      · simp only [hlj, ↓reduceIte]
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases hlk : l = k
        · subst hlk; simp [hlj]
        · simp [hlk]
    rw [h1]
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    have hInner (s : Path) :
        (∑ l : Label B, ctx.T (p, r) (s, l) * (if l = j then (lam : ℂ) * (σ * f j) * ψ s else 0)) =
        (lam : ℂ) * (σ * f j) * (ctx.T (p, r) (s, j) * ψ s) := by
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro l _ hlj; simp [hlj]
      · simp
    simp_rw [hInner, ← Finset.mul_sum]
  rw [hLHS, hRHS] at hEq
  have hDiff : (lam : ℂ) * (((if r.1 = 0 then (1 : ℂ) else -1) - σ * f j) *
      (∑ s : Path, ctx.T (p, r) (s, j) * ψ s)) = 0 := by linear_combination hEq
  have hLamNe : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLamPos.ne'
  have hSignNe : (if r.1 = 0 then (1 : ℂ) else -1) - σ * f j ≠ 0 := sub_ne_zero.mpr hDisallowed
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left hLamNe)).resolve_left hSignNe

/-! ## Section 4: Arbitrary-`dim(K_ord)` `K_ord(ctx)^⊥` Orthogonality, Full Cross-Component Kernel Coupling
`H_{ba} E_{ij} - H_{ji} E_{ab}` Propagation & Unified Master Consumer -/

/-- Hilbert–Schmidt inner product `⟨X, Y⟩_HS = Tr(Xᴴ Y)` on two-qubit matter space `M_4(ℂ)`. -/
def hsInner (X Y : Matter) : ℂ := (Xᴴ * Y).trace

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem hsInner_add_right (X Y₁ Y₂ : Matter) :
    hsInner X (Y₁ + Y₂) = hsInner X Y₁ + hsInner X Y₂ := by
  simp [hsInner, Matrix.mul_add, Matrix.trace_add]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem hsInner_smul_right (X Y : Matter) (c : ℂ) :
    hsInner X (c • Y) = c * hsInner X Y := by
  simp [hsInner, Matrix.trace_smul, smul_eq_mul]

/-- **Hilbert–Schmidt Orthogonal Complement `K_ord(ctx)^⊥` (Arbitrary `dim(K_ord)`!):**
Works identically whether `dim(K_ord) = 1` (standard & `L_{A,0} = Z` clocks) OR `dim(K_ord) = 3`
(Codex's rank-2 involution clock control) — NEVER hardcodes `dim(K_ord) = 1`! -/
def orderContrastCommutantPerp (ctx : QuantumContext B) : Submodule ℂ Matter where
  carrier := {Z : Matter | ∀ F ∈ orderContrastCommutant ctx, hsInner Z F = 0}
  zero_mem' := fun F _ => by simp [hsInner]
  add_mem' := fun {a b} h1 h2 F hF => by
    change ((a + b)ᴴ * F).trace = 0
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]
    exact (by simpa [hsInner] using congrArg₂ (· + ·) (h1 F hF) (h2 F hF))
  smul_mem' := fun c {x} hZ F hF => by
    change ((c • x)ᴴ * F).trace = 0
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hx : (xᴴ * F).trace = 0 := hZ F hF
    rw [hx, mul_zero]

/-- Elementary mediator matrix unit `E_{i, j}` on `Label B`. -/
def kernelMatrixUnit (i j : Label B) : BusMat B :=
  fun u v => if u = i ∧ v = j then 1 else 0

/-- **Full Anchor-Coupled Kernel Basis Element `H_{ba} E_{ij} - H_{ji} E_{ab}`:**
Couples arbitrary off-diagonal edge `(i, j)` (including across DIFFERENT connected components of `H`!)
against a fixed anchor edge `(a, b)` with `H b a ≠ 0`! -/
def kernelAnchorCoupling (H : BusMat B) (a b i j : Label B) : BusMat B :=
  H b a • kernelMatrixUnit i j - H j i • kernelMatrixUnit a b

omit [Nonempty B] in
theorem trace_mul_kernelMatrixUnit (H : BusMat B) (i j : Label B) :
    (H * kernelMatrixUnit i j).trace = H j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kernelMatrixUnit]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · simp
  · intro l _ hlj
    refine Finset.sum_eq_zero fun k _ => by simp [hlj]
  · simp

/-- Every non-edge matrix unit `E_{i, j}` (`i ≠ j`, `H j i = 0`) lies in `InQuantumShadowKernel`! -/
theorem kernelMatrixUnit_mem_shadowKernel (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ l, X l l = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i ≠ j) (hNonEdge : H j i = 0) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (kernelMatrixUnit i j) := by
  rw [hKern]
  refine ⟨fun l => ?_, ?_⟩
  · simp only [kernelMatrixUnit, ite_eq_right_iff, and_imp]
    intro rfl h2; exact (hij h2).elim
  · rw [trace_mul_kernelMatrixUnit, hNonEdge]

/-- **Every Cross-Component or Intra-Component Anchor Coupling `H_{ba} E_{ij} - H_{ji} E_{ab}`
(`a ≠ b`, `i ≠ j`) Lies in `InQuantumShadowKernel` Unconditionally!** -/
theorem kernelAnchorCoupling_mem_shadowKernel (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ l, X l l = 0) ∧ (H * X).trace = 0)
    (a b i j : Label B) (hab : a ≠ b) (hij : i ≠ j) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (kernelAnchorCoupling H a b i j) := by
  rw [hKern]
  refine ⟨fun l => ?_, ?_⟩
  · have h1 : kernelMatrixUnit i j l l = 0 := by
      simp only [kernelMatrixUnit, ite_eq_right_iff, and_imp]
      intro rfl h; exact (hij h).elim
    have h2 : kernelMatrixUnit a b l l = 0 := by
      simp only [kernelMatrixUnit, ite_eq_right_iff, and_imp]
      intro rfl h; exact (hab h).elim
    simp [kernelAnchorCoupling, h1, h2]
  · simp only [kernelAnchorCoupling, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, trace_mul_kernelMatrixUnit]
    ring

/-- **FULL CROSS-COMPONENT KERNEL COUPLING & `K_ord(ctx)^⊥` SIGNED-LETTER PROPAGATION LAWS
(Arbitrary Finite Nonempty `B`, Arbitrary `dim(K_ord)`!):**
For ANY `W ∈ ctx.G`, ANY signed local letter `g ∈ ctx.G`, ANY clock power `s : ℕ`, and ANY
anchor-coupled kernel element `X = kernelAnchorCoupling H a b i j` (`a ≠ b`, `i ≠ j`):
under `U ∈ {W, g * W, gᴴ * W, D^s * W, (D^s)ᴴ * W}`:
1. Every `Z ∈ K_ord(ctx)^⊥` annihilates `orderResolvedReadout ctx U X 0` (`hsInner Z F₀ = 0`),
2. `orderResolvedReadout ctx U X 1 = -orderResolvedReadout ctx U X 0`,
3. Individual-label population silence: `∀ r : Label B, (matterBlock (U * (ω ⊗ X) * Uᴴ) r r).trace = 0`! -/
theorem ctx_kernelAnchorCoupling_signed_readout_laws (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ l, X l l = 0) ∧ (H * X).trace = 0)
    (a b i j : Label B) (hab : a ≠ b) (hij : i ≠ j)
    (U : Gate B) (hU : U ∈ ctx.G) :
    let X := kernelAnchorCoupling H a b i j
    (∀ Z ∈ orderContrastCommutantPerp ctx, hsInner Z (orderResolvedReadout ctx U X 0) = 0) ∧
    orderResolvedReadout ctx U X 1 = -orderResolvedReadout ctx U X 0 ∧
    (∀ r : Label B, (matterBlock (U * (ctx.ω.matrix ⊗ₖ X) * Uᴴ) r r).trace = 0) := by
  intro X
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X :=
    kernelAnchorCoupling_mem_shadowKernel ctx H hKern a b i j hab hij
  have hLaws := ctx_orderResolvedReadout_laws ctx U hU X hX
  exact ⟨fun Z hZ => hZ _ hLaws.2.2.2.1, hLaws.1, hLaws.2.2.2.2.2⟩

/-- Explicit signed-letter + `D^{±s}` specialization of `ctx_kernelAnchorCoupling_signed_readout_laws`. -/
theorem ctx_kernelAnchorCoupling_letter_and_clock_laws (ctx : QuantumContext B)
    (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ l, X l l = 0) ∧ (H * X).trace = 0)
    (a b i j : Label B) (hab : a ≠ b) (hij : i ≠ j)
    (g W : Gate B) (hg : g ∈ ctx.G) (hW : W ∈ ctx.G) (s : ℕ) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let X := kernelAnchorCoupling H a b i j
    (∀ Z ∈ orderContrastCommutantPerp ctx,
      hsInner Z (orderResolvedReadout ctx (g * W) X 0) = 0 ∧
      hsInner Z (orderResolvedReadout ctx (gᴴ * W) X 0) = 0 ∧
      hsInner Z (orderResolvedReadout ctx (D ^ s * W) X 0) = 0 ∧
      hsInner Z (orderResolvedReadout ctx ((D ^ s)ᴴ * W) X 0) = 0) ∧
    (∀ r : Label B,
      (matterBlock ((g * W) * (ctx.ω.matrix ⊗ₖ X) * (g * W)ᴴ) r r).trace = 0 ∧
      (matterBlock ((gᴴ * W) * (ctx.ω.matrix ⊗ₖ X) * (gᴴ * W)ᴴ) r r).trace = 0 ∧
      (matterBlock ((D ^ s * W) * (ctx.ω.matrix ⊗ₖ X) * (D ^ s * W)ᴴ) r r).trace = 0 ∧
      (matterBlock (((D ^ s)ᴴ * W) * (ctx.ω.matrix ⊗ₖ X) * ((D ^ s)ᴴ * W)ᴴ) r r).trace = 0) := by
  intro D X
  have hDpow : D ^ s ∈ ctx.G := ctx_clock_pow_mem ctx s
  have hDadjPow : (D ^ s)ᴴ ∈ ctx.G := ctx.hG_adj _ hDpow
  have h1 := ctx_kernelAnchorCoupling_signed_readout_laws ctx H hKern a b i j hab hij
    (g * W) (ctx.hG_mul _ hg _ hW)
  have h2 := ctx_kernelAnchorCoupling_signed_readout_laws ctx H hKern a b i j hab hij
    (gᴴ * W) (ctx.hG_mul _ (ctx.hG_adj _ hg) _ hW)
  have h3 := ctx_kernelAnchorCoupling_signed_readout_laws ctx H hKern a b i j hab hij
    (D ^ s * W) (ctx.hG_mul _ hDpow _ hW)
  have h4 := ctx_kernelAnchorCoupling_signed_readout_laws ctx H hKern a b i j hab hij
    ((D ^ s)ᴴ * W) (ctx.hG_mul _ hDadjPow _ hW)
  exact ⟨fun Z hZ => ⟨h1.1 Z hZ, h2.1 Z hZ, h3.1 Z hZ, h4.1 Z hZ⟩,
    fun r => ⟨h1.2.2 r, h2.2.2 r, h3.2.2 r, h4.2.2 r⟩⟩

/-- **DIRECT NATIVE-`ρ` CAUCHY–BINET SCHUR-DOMINATION RETURN (`11 / 1000`):**
If the signed Schur defect `-v† Δ v` is dominated for every `v : Qubit → ℂ` by the explicit
Cauchy–Binet `3 × 3` minor sum `(1 / 6) ∑_{i, j, k} |minor3 (schurGramRow3 (routedNativeGram ...) v) i j k|²`
on the actual component-pinched native preparation `ρ`, then
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`! -/
theorem ctx_not_gie_of_schur_domination
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (hDom : ∀ v : Qubit → ℂ,
      -((star v ⬝ᵥ (schurDefect (terminalMatter ctx ρ.matrix) (11 / 1000)).mulVec v).re) ≤
        (1 / 6 : ℝ) * ∑ i : RoutedGramIdx B H hH, ∑ j : RoutedGramIdx B H hH,
          ∑ k : RoutedGramIdx B H hH,
            Complex.normSq (minor3 (schurGramRow3 (routedNativeGram ctx H hH ρ (11 / 1000)) v) i j k)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let M : Matter := terminalMatter ctx ρ.matrix
  have hMPos : M.PosSemidef := terminalMatter_positive ctx ρ.positive
  have hδPos : (0 : ℝ) < 11 / 1000 := by norm_num
  have hSchurPos : (schurGram M (11 / 1000) + schurDefect M (11 / 1000)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(schurGram_isHermitian hMPos hδPos).add (schurDefect_isHermitian hMPos (11 / 1000)), fun v => ?_⟩
    rw [Matrix.add_mulVec, dotProduct_add]
    have hCB := terminalMatter_schurGram_eq_routed_cauchyBinet ctx H hH hKern ρ (11 / 1000) hδPos.le v
    have hDIm : (star v ⬝ᵥ (schurDefect M (11 / 1000)).mulVec v).im = 0 := by
      have hH := schurDefect_isHermitian hMPos (11 / 1000)
      have hStar : star (star v ⬝ᵥ (schurDefect M (11 / 1000)).mulVec v) =
          star v ⬝ᵥ (schurDefect M (11 / 1000)).mulVec v := by
        calc
          star (star v ⬝ᵥ (schurDefect M (11 / 1000)).mulVec v)
              = star ((schurDefect M (11 / 1000)).mulVec v) ⬝ᵥ v := by
                simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = star v ⬝ᵥ ((schurDefect M (11 / 1000))ᴴ.mulVec v) := by
                simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
                  star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = star v ⬝ᵥ (schurDefect M (11 / 1000)).mulVec v := by rw [hH.eq]
      have hConj := congrArg Complex.im hStar
      simp only [Complex.star_def, Complex.conj_im] at hConj
      linarith
    rw [Complex.nonneg_iff]
    constructor
    · rw [Complex.add_re, hCB, Complex.ofReal_re]
      linarith [hDom v]
    · rw [Complex.add_im, hCB, Complex.ofReal_im, hDIm, add_zero]
  have hShift : (Classification.partialTranspose M + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef :=
    (partialTranspose_shift_posSemidef_iff_schur_sum_posSemidef M hMPos (11 / 1000) hδPos).mpr hSchurPos
  have hShiftR : (Classification.partialTranspose M + (11 / 1000 : ℝ) • (1 : Matter)).PosSemidef := by
    convert hShift using 1
  exact ctx_not_gie_of_direct_rho_ppt_shift m ctx ρ hOut hShiftR

/-- **Immediate Hermitian-Off-Diagonal Corollary:** If `(matterBlockC (terminalMatter ctx ρ.matrix)).IsHermitian`,
then `Δ = 0` and `¬ GIE+` follows unconditionally from Cauchy–Binet positivity of `S_Gram`! -/
theorem ctx_not_gie_of_hermitian_offdiag_block
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Label B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix = terminalMatter ctx ρ.matrix)
    (hCHerm : (matterBlockC (terminalMatter ctx ρ.matrix)).IsHermitian) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine ctx_not_gie_of_schur_domination m ctx H hH hKern ρ hOut fun v => ?_
  rw [schurDefect_eq_zero_of_isHermitian_C _ _ hCHerm, Matrix.zero_mulVec, dotProduct_zero,
    Complex.zero_re, neg_zero]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

/-- **UNIFIED MASTER SCHUR-DOMINATION & ARBITRARY-`dim(K_ord)` CONSUMER FOR `V2.V.ROWS.Q.2.IGGI_NOCROSS`:**
Upgrades `quantum_strict_b2_r2_iggi_nocross_signedOrder_not_gie` by integrating:
1. Branch 1 (Module #104 — Unconditional): Output-uniform factored `ctx.T` → `False`,
2. Branches 2A/2B (Module #118 — Unconditional): Entire label-uniform `W T_opp` family (IG & GI, std & degenerate clocks) → `¬ GIE+`,
3. Branch 3 (NEW — Arbitrary-`dim(K_ord)` `K_ord(ctx)^⊥` & Full Cross-Component Anchor Coupling `H_{ba} E_{ij} - H_{ji} E_{ab}`):
   any signed word `U ∈ ctx.G` and anchor coupling (or non-edge `E_{ij}`) with nonzero `K_ord(ctx)^⊥` projection,
   order sum, or individual-label population → `False`,
4. Branch 4 (NEW — Direct Native-`ρ` Cauchy–Binet Schur Domination at `δ = 11 / 1000`):
   `-(v† Δ v).re ≤ (1 / 6) ∑ |minor3 (schurGramRow3 (routedNativeGram ctx H hH ρ (11/1000)) v) i j k|²` → `¬ GIE+`! -/
theorem quantum_strict_b2_r2_iggi_nocross_schurDom_not_gie
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hExtract : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest)) (wordLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (H : BusMat (Fin rest)) (hH : H.IsHermitian),
          (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          (∀ i j, i.1 ≠ j.1 → H i j = 0) ∧
          ( -- Branch 1: Output-uniform factored terminal (unconditionally closed via Module #104!)
            (∃ (Wout : Matter) (_ : Woutᴴ * Wout = 1)
              (V : BusMat (Fin rest)) (_ : Vᴴ * V = 1) (_ : V * Vᴴ = 1)
              (U : Label (Fin rest) → Matter) (_ : ∀ k, (U k)ᴴ * U k = 1),
              ∀ r k, matterBlock ctx.T r k = V r k • (Wout * U k)) ∨
            -- Branch 2A: Entire label-uniform `W T_opp` family (Site-A / IG)
            (∃ (u : Qubit → ℂ) (_ : ∑ a : Qubit, star (u a) * u a = 1)
              (W : Matter) (V₀ V₁ : BusMat (Fin rest)),
              IsLabelUniformControl ctx.T W (siteAProj u) V₀ V₁ ∧
              Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
              V₀ᴴ * V₀ = 1 ∧ V₀ * V₀ᴴ = 1 ∧ V₁ᴴ * V₁ = 1 ∧ V₁ * V₁ᴴ = 1 ∧
              Commute (siteAProj u) ctx.ω.matrix ∧
              (∃ (r_a r_b : Label (Fin rest)), r_a ≠ r_b ∧ r_a.1 = r_b.1 ∧ H r_a r_b = 0 ∧
                ((V₁ * V₀ᴴ) r_b r_a ≠ 0 ∨ (V₀ * V₁ᴴ) r_b r_a ≠ 0) ∧
                ∀ X : Matter, (∀ Z ∈ clockOrbitSpan ctx r_a.1 r_a.1, Commute X Z) →
                  ∃ c₀ c₁ : ℂ, X = c₀ • (1 : Matter) + c₁ • siteAProj u)) ∨
            -- Branch 2B: Entire label-uniform `W T_opp` family (Site-B / GI)
            (∃ (v : Qubit → ℂ) (_ : ∑ b : Qubit, star (v b) * v b = 1)
              (W : Matter) (V₀ V₁ : BusMat (Fin rest)),
              IsLabelUniformControl ctx.T W (siteBProj v) V₀ V₁ ∧
              Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
              V₀ᴴ * V₀ = 1 ∧ V₀ * V₀ᴴ = 1 ∧ V₁ᴴ * V₁ = 1 ∧ V₁ * V₁ᴴ = 1 ∧
              Commute (siteBProj v) ctx.ω.matrix ∧
              (∃ (r_a r_b : Label (Fin rest)), r_a ≠ r_b ∧ r_a.1 = r_b.1 ∧ H r_a r_b = 0 ∧
                ((V₁ * V₀ᴴ) r_b r_a ≠ 0 ∨ (V₀ * V₁ᴴ) r_b r_a ≠ 0) ∧
                ∀ X : Matter, (∀ Z ∈ clockOrbitSpan ctx r_a.1 r_a.1, Commute X Z) →
                  ∃ c₀ c₁ : ℂ, X = c₀ • (1 : Matter) + c₁ • siteBProj v)) ∨
            -- Branch 3: Arbitrary-`dim(K_ord)` `K_ord(ctx)^⊥` & anchor-coupling / non-edge signed-readout obstruction
            (∃ (U : Gate (Fin rest)), U ∈ ctx.G ∧
              ((∃ (a b i j : Label (Fin rest)), a ≠ b ∧ i ≠ j ∧
                let X := kernelAnchorCoupling H a b i j
                ((∃ Z ∈ orderContrastCommutantPerp ctx, hsInner Z (orderResolvedReadout ctx U X 0) ≠ 0) ∨
                 orderResolvedReadout ctx U X 1 ≠ -orderResolvedReadout ctx U X 0 ∨
                 ∃ r : Label (Fin rest), (matterBlock (U * (ctx.ω.matrix ⊗ₖ X) * Uᴴ) r r).trace ≠ 0)) ∨
               (∃ (i j : Label (Fin rest)), i ≠ j ∧ H j i = 0 ∧
                let X := kernelMatrixUnit i j
                ((∃ Z ∈ orderContrastCommutantPerp ctx, hsInner Z (orderResolvedReadout ctx U X 0) ≠ 0) ∨
                 orderResolvedReadout ctx U X 1 ≠ -orderResolvedReadout ctx U X 0 ∨
                 ∃ r : Label (Fin rest), (matterBlock (U * (ctx.ω.matrix ⊗ₖ X) * Uᴴ) r r).trace ≠ 0)))) ∨
            -- Branch 4: Direct native-`ρ` Cauchy–Binet Schur domination at `δ = 11 / 1000`
            (let ρ : Density (Label (Fin rest)) := m.point.mediator.reindex e
             ∀ v : Qubit → ℂ,
               -((star v ⬝ᵥ (schurDefect (terminalMatter ctx ρ.matrix) (11 / 1000)).mulVec v).re) ≤
                 (1 / 6 : ℝ) * ∑ i : RoutedGramIdx (Fin rest) H hH, ∑ j : RoutedGramIdx (Fin rest) H hH,
                   ∑ k : RoutedGramIdx (Fin rest) H hH,
                     Complex.normSq (minor3 (schurGramRow3 (routedNativeGram ctx H hH ρ (11 / 1000)) v) i j k)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, hOrder, hω, hWord, hCirc, hT, hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, hd, hn, hk, hCross, hExit⟩ :=
    hExtract rest hrest e ctx wordLetters hOrder hω hWord hCirc hT
  let ρ : Density (Label (Fin rest)) := m.point.mediator.reindex e
  rcases hExit with hFact | hWTA | hWTB | hObs | hDom
  · obtain ⟨Wout, hWout, V, hVl, hVr, U, hU, hF⟩ := hFact
    exact False.elim (ctx_no_strict_nocross_of_output_uniform_factored_T ctx H hH hd hn hk hCross
      Wout hWout V hVl hVr U hU hF)
  · obtain ⟨u, hu, W, V₀, V₁, hLU, hWl, hWr, hV0l, hV0r, hV1l, hV1r, hωC,
      r_a, r_b, hne, hSO, he, hCpl, hSp⟩ := hWTA
    exact (labelUniform_WT_opp_not_gie_of_span_commutant_A m ctx H hH hk ρ hOut.symm u hu W V₀ V₁
      hLU hWl hWr hV0l hV0r hV1l hV1r hωC r_a r_b hne hSO he hCpl hSp).2
  · obtain ⟨v, hv, W, V₀, V₁, hLU, hWl, hWr, hV0l, hV0r, hV1l, hV1r, hωC,
      r_a, r_b, hne, hSO, he, hCpl, hSp⟩ := hWTB
    exact (labelUniform_WT_opp_not_gie_of_span_commutant_B m ctx H hH hk ρ hOut.symm v hv W V₀ V₁
      hLU hWl hWr hV0l hV0r hV1l hV1r hωC r_a r_b hne hSO he hCpl hSp).2
  · obtain ⟨U, hU, hCase⟩ := hObs
    rcases hCase with ⟨a, b, i, j, hab, hij, hViol⟩ | ⟨i, j, hij, hNonEdge, hViol⟩
    · have hLaws := ctx_kernelAnchorCoupling_signed_readout_laws ctx H hk a b i j hab hij U hU
      rcases hViol with ⟨Z, hZ, hNz⟩ | hNeg | ⟨r, hPop⟩
      · exact False.elim (hNz (hLaws.1 Z hZ))
      · exact False.elim (hNeg hLaws.2.1)
      · exact False.elim (hPop (hLaws.2.2 r))
    · have hX := kernelMatrixUnit_mem_shadowKernel ctx H hk i j hij hNonEdge
      have hLaws := ctx_orderResolvedReadout_laws ctx U hU (kernelMatrixUnit i j) hX
      rcases hViol with ⟨Z, hZ, hNz⟩ | hNeg | ⟨r, hPop⟩
      · exact False.elim (hNz (hZ _ hLaws.2.2.2.1))
      · exact False.elim (hNeg hLaws.1)
      · exact False.elim (hPop (hLaws.2.2.2.2.2 r))
  · exact ctx_not_gie_of_schur_domination m ctx H hH hk ρ hOut.symm hDom

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossSchurDom
