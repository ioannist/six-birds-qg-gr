import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureCover
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIOrderSpan

/-! Direct signed-circuit obstructions from the reached signs and the two
occupied source slices. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureDirect

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIOrderSpan

open private matterBlock comparisonReflection_hermitian
  compressedEffect_commutes_of_reflection diagonal_commute_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private population_block_trace from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedMaster
open private orderEffectOnProbe_matUnit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIOrderSpan

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Every admitted signed circuit has all compressed populations in the
same strict phase space, with the phase taken from the terminal kernel. -/
theorem signed_compressedEffect_in_phase (ctx : QuantumContext B) (H : BusMat B)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (k : Label B) :
    InStrictB2L H (compressedEffect ctx.ω.matrix W k) :=
  mem_L_complex_of_ann_kern H hDiag hNe _
    (fun X hd ht => (ctx.hAnn W hW X ((hKer X).mpr ⟨hd, ht⟩)).2 k)

/-- The five terminal and clock continuations used in the direct test. -/
def terminalContinuations (ctx : QuantumContext B) : List (Gate B) :=
  let T := ctx.T
  let D := sharedTemporalOp ctx.LA ctx.LB
  [T, Tᴴ, T * T, T * D * T, Dᴴ * T * D]

theorem terminalContinuations_mem (ctx : QuantumContext B) (W : Gate B)
    (hW : W ∈ terminalContinuations ctx) : W ∈ ctx.G := by
  simp only [terminalContinuations, List.mem_cons, List.mem_nil_iff, or_false] at hW
  rcases hW with rfl | rfl | rfl | rfl | rfl
  · exact ctx.hT_mem
  · exact ctx.hG_adj _ ctx.hT_mem
  · exact ctx.hG_mul _ ctx.hT_mem _ ctx.hT_mem
  · exact ctx.hG_mul _ (ctx.hG_mul _ ctx.hT_mem _ ctx.hD_mem) _ ctx.hT_mem
  · exact ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ ctx.hD_mem) _ ctx.hT_mem) _ ctx.hD_mem

theorem terminalContinuations_compressedEffect_in_phase (ctx : QuantumContext B)
    (H : BusMat B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ terminalContinuations ctx) (k : Label B) :
    InStrictB2L H (compressedEffect ctx.ω.matrix W k) :=
  signed_compressedEffect_in_phase ctx H hDiag hNe hKer W
    (terminalContinuations_mem ctx W hW) k

private theorem terminal_opposite_sign_kernel (ctx : QuantumContext B)
    (K : Matter) (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSquare : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (i j : Label B) (hSigns : f i ≠ f j) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) := by
  let F := Matrix.diagonal f
  let J := reachedOrderReflection ctx
  let ω := ctx.ω.matrix
  have hF : Fᴴ = F := by
    rw [show F = Matrix.diagonal f from rfl, Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    rcases hf k with h | h <;> simp [h]
  have hJ : Jᴴ = J := (comparisonReflection_hermitian ctx).eq
  have hω : ωᴴ = ω := ctx.ω.positive.isHermitian.eq
  have hKω : (K * ω)ᴴ = K * ω := by
    rw [Matrix.conjTranspose_mul, hK.eq, hω]
    exact hComm.eq.symm
  change J * (ω ⊗ₖ (1 : BusMat B)) = (K * ω) ⊗ₖ F at hCompare
  have hRight : (ω ⊗ₖ (1 : BusMat B)) * J = (K * ω) ⊗ₖ F := by
    have h := congrArg Matrix.conjTranspose hCompare
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, hJ, hω, Matrix.conjTranspose_one, hKω, hF] at h
  have hFactor (X : BusMat B) : J * (ω ⊗ₖ X) * J = ω ⊗ₖ (F * X * F) := by
    calc
      _ = (J * (ω ⊗ₖ (1 : BusMat B))) * ((1 : Matter) ⊗ₖ X) * J := by
        have hTensor : (ω ⊗ₖ (1 : BusMat B)) * ((1 : Matter) ⊗ₖ X) = ω ⊗ₖ X := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        rw [← hTensor]
        simp only [Matrix.mul_assoc]
      _ = ((K * ω) ⊗ₖ (F * X)) * J := by
        rw [hCompare, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = (K ⊗ₖ (F * X)) * ((ω ⊗ₖ (1 : BusMat B)) * J) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = _ := by
        rw [hRight, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hSquare]
  have hPop := compressedEffect_commutes_of_reflection ctx f hf hFactor
  have hne : j ≠ i := fun h => hSigns (congrArg f h.symm)
  refine ⟨fun k => ?_, fun c => ?_⟩
  · rw [trace_mul_matUnit]
    by_contra h
    exact hSigns (diagonal_commute_entry (hPop k) h)
  · rw [trace_orderProj_mul]
    apply Finset.sum_eq_zero
    intro b _
    simp [matUnit, show ¬ ((c,b) = j ∧ (c,b) = i) from fun h => hne (h.1.symm.trans h.2)]

/-- Opposite reached labels have zero population overlap after every
signed word, including continuations that change physical order. -/
theorem signed_compressedEffect_zero_of_opposite_sign (ctx : QuantumContext B)
    (K : Matter) (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSquare : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (W : Gate B) (hW : W ∈ ctx.G) (k i j : Label B) (hSigns : f i ≠ f j) :
    compressedEffect ctx.ω.matrix W k i j = 0 := by
  have h := (ctx.hAnn W hW _ (terminal_opposite_sign_kernel ctx K hK hComm hSquare
    f hf hCompare i j hSigns)).2 k
  rwa [trace_mul_matUnit] at h

/-- If the physical reflection mixes two whole input-label columns
with a nonzero coefficient, their pulled-back order block is a scalar
identity. For opposite reached signs it supplies a positive-definite
kernel-span witness. -/
theorem ctx_opposite_sign_affine_order_columns_false (ctx : QuantumContext B)
    (K : Matter) (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSquare : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (W : Gate B) (hW : W ∈ ctx.G) (i j : Label B) (hSigns : f i ≠ f j)
    (a b : ℂ) (ha : a ≠ 0)
    (hAffine : ∀ x q, ((outputOrderSign Prod.fst : Gate B) * W) x (q,j) =
      a * W x (q,i) + b * W x (q,j)) : False := by
  let Z : Gate B := outputOrderSign Prod.fst
  have hij : i ≠ j := fun h => hSigns (congrArg f h)
  have hBlock : matterBlock (Wᴴ * Z * W) i j = a • (1 : Matter) := by
    ext p q
    change (Wᴴ * Z * W) (p,i) (q,j) = _
    rw [Matrix.mul_assoc]
    calc
      _ = a * (Wᴴ * W) (p,i) (q,i) + b * (Wᴴ * W) (p,i) (q,j) := by
        have hEntry (x : Whole (Label B)) :
            Wᴴ (p,i) x * (Z * W) x (q,j) =
              a * (Wᴴ (p,i) x * W x (q,i)) + b * (Wᴴ (p,i) x * W x (q,j)) := by
          rw [show (Z * W) x (q,j) = _ from hAffine x q]
          ring
        change (∑ x, Wᴴ (p,i) x * (Z * W) x (q,j)) = _
        simp_rw [hEntry]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rfl
      _ = _ := by
        rw [(ctx.hG_unit W hW).1]
        simp [Matrix.one_apply, hij]
  have hProbe := terminal_opposite_sign_kernel ctx K hK hComm hSquare f hf hCompare i j hSigns
  have hMem : orderEffectOnProbe W (matUnit j i) ∈ orderKernelSpan ctx :=
    Submodule.subset_span ⟨(⟨W, hW⟩, ⟨matUnit j i, hProbe⟩), rfl⟩
  rw [orderEffectOnProbe_matUnit, show matterBlock (Wᴴ * outputOrderSign Prod.fst * W) i j =
    a • (1 : Matter) from hBlock] at hMem
  have hOne := (orderKernelSpan ctx).smul_mem a⁻¹ hMem
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at hOne
  exact ctx_orderKernelSpan_excludes_posDef ctx hOne Matrix.PosDef.one

/-- Native threshold exclusion for the affine order-column family. -/
theorem quantum_strict_b2_r1_1b_not_gie_of_affine_order_columns
    (m : Model) (ctx : QuantumContext B)
    (K : Matter) (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSquare : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (W : Gate B) (hW : W ∈ ctx.G) (i j : Label B) (hSigns : f i ≠ f j)
    (a b : ℂ) (ha : a ≠ 0)
    (hAffine : ∀ x q, ((outputOrderSign Prod.fst : Gate B) * W) x (q,j) =
      a * W x (q,i) + b * W x (q,j)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_opposite_sign_affine_order_columns_false ctx K hK hComm hSquare
    f hf hCompare W hW i j hSigns a b ha hAffine).elim

/-- Output matter amplitudes at one mediator label for an input ket and
one input mediator label. -/
def rowAmplitude (W : Gate B) (k i : Label B) (v : Path → ℂ) : Path → ℂ :=
  (matterBlock W k i).mulVec v

private abbrev ray (v : Path → ℂ) : Matter := Matrix.vecMulVec v (star v)

omit [Nonempty B] in
private theorem compressedEffect_two_slice_gram (ω : Matter) (W : Gate B)
    (k i j : Label B) (v : Qubit → Path → ℂ) (w : Qubit → ℝ)
    (hω : ω = ∑ b, (w b : ℂ) • ray (v b)) :
    compressedEffect ω W k i j =
      ∑ b, (w b : ℂ) * ∑ q, star (rowAmplitude W k i (v b) q) *
        rowAmplitude W k j (v b) q := by
  rw [population_block_trace, hω]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.trace_vecMulVec]
  simp only [dotProduct, rowAmplitude, Pi.star_apply, mul_comm]

/-- With both source weights positive, a signed continuation cannot have
aligned path overlaps at two opposite reached signs and at one common
output label. A single strict inequality among the paths suffices. -/
theorem ctx_opposite_sign_path_halfplane_false (ctx : QuantumContext B)
    (K : Matter) (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSquare : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (v : Qubit → Path → ℂ) (w : Qubit → ℝ) (hw : ∀ b, 0 < w b)
    (hω : ctx.ω.matrix = ∑ b, (w b : ℂ) • ray (v b))
    (W : Gate B) (hW : W ∈ ctx.G) (k i j : Label B) (hSigns : f i ≠ f j) (η : ℂ)
    (hPath : ∀ b q, 0 ≤ (η * (star (rowAmplitude W k i (v b) q) *
      rowAmplitude W k j (v b) q)).re)
    (hStrict : ∃ b q, 0 < (η * (star (rowAmplitude W k i (v b) q) *
      rowAmplitude W k j (v b) q)).re) : False := by
  have hZero := signed_compressedEffect_zero_of_opposite_sign ctx K hK hComm hSquare f hf
    hCompare W hW k i j hSigns
  let term (b : Qubit) (q : Path) :=
    (η * (star (rowAmplitude W k i (v b) q) * rowAmplitude W k j (v b) q)).re
  have hSum :
      (η * compressedEffect ctx.ω.matrix W k i j).re = ∑ b, w b * ∑ q, term b q := by
    rw [compressedEffect_two_slice_gram _ _ _ _ _ _ _ hω, Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_left_comm, Complex.re_ofReal_mul, Finset.mul_sum, Complex.re_sum]
  obtain ⟨b, q, hbq⟩ := hStrict
  have hRow (a : Qubit) : 0 ≤ w a * ∑ r, term a r :=
    mul_nonneg (hw a).le (Finset.sum_nonneg fun r _ => hPath a r)
  have hPos : 0 < ∑ a, w a * ∑ r, term a r := by
    apply lt_of_lt_of_le (b := w b * ∑ r, term b r)
    · apply mul_pos (hw b)
      exact lt_of_lt_of_le hbq (Finset.single_le_sum (fun r _ => hPath b r) (Finset.mem_univ q))
    · exact Finset.single_le_sum (fun a _ => hRow a) (Finset.mem_univ b)
  rw [← hSum, hZero, mul_zero, Complex.zero_re] at hPos
  exact (lt_irrefl _ hPos)

/-- Native threshold exclusion for the direct half-plane circuit family.
The two kets can be the product eigenrays of either one-pure orientation. -/
theorem quantum_strict_b2_r1_1b_not_gie_of_signed_population_halfplane
    (m : Model) (ctx : QuantumContext B)
    (K : Matter) (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSquare : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (v : Qubit → Path → ℂ) (w : Qubit → ℝ) (hw : ∀ b, 0 < w b)
    (hω : ctx.ω.matrix = ∑ b, (w b : ℂ) • ray (v b))
    (W : Gate B) (hW : W ∈ terminalContinuations ctx) (k i j : Label B)
    (hSigns : f i ≠ f j) (η : ℂ)
    (hPath : ∀ b q, 0 ≤ (η * (star (rowAmplitude W k i (v b) q) *
      rowAmplitude W k j (v b) q)).re)
    (hStrict : ∃ b q, 0 < (η * (star (rowAmplitude W k i (v b) q) *
      rowAmplitude W k j (v b) q)).re) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (ctx_opposite_sign_path_halfplane_false ctx K hK hComm hSquare f hf hCompare
    v w hw hω W (terminalContinuations_mem ctx W hW) k i j hSigns η hPath hStrict).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureDirect
