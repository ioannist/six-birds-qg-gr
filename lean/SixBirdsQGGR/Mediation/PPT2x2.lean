import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.ControlledSchur
import SixBirdsQGGR.Foundation.BasisStates
import SixBirdsQGGR.Foundation.TwoQubit
import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.Foundation.PartialTrace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import SixBirdsQGGR.Mediation.Classification

/-! P2446 SOURCE ONLY: required constructive PPT core with checked-original
Classification import in place of the duplicate P2339 segment1 and its legacy
locality audit. The actual P2339 tail BEGIN2 through EOF is byte-preserved:
all22 remaining scientific bodies, scope/option glue and original owner checks.
No accepted LMM/PPT proof, successful current typing or runtime authority is
assumed. The original Classification source/object must be selected honestly.
-/

/- P2339 BEGIN 2 LMMFiniteProducts source-sha256=8ebad5650916f51f62cb157dae202d0cd66f1b3afa1dd90c1250101338c5ff90 -/
section P2339_Segment_02

/-! P523 SOURCE ONLY. No compiler or axiom audit has been run on this epoch.
Native complex matrices, ordinary trace, right-register partial transpose.
The output is an exact finite convex sum of normalized pure product vectors.
No Peres--Horodecki theorem, SVD, or separability witness is an input.
-/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
open Matrix

namespace SixBirdsQGGR.P523

abbrev Qubit := Fin 2
abbrev Pair := Qubit × Qubit
abbrev Axis := Fin 3 → ℝ

def UnitAxis (a : Axis) : Prop := a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1

def negAxis (a : Axis) : Axis := fun j => -a j

theorem unitAxis_neg {a : Axis} (ha : UnitAxis a) : UnitAxis (negAxis a) := by
  simpa only [UnitAxis, negAxis, neg_sq] using ha

def pauli (a : Axis) : CMatrix Qubit Qubit :=
  !![(a 2 : ℂ), (a 0 : ℂ) - (a 1 : ℂ) * Complex.I;
     (a 0 : ℂ) + (a 1 : ℂ) * Complex.I, -(a 2 : ℂ)]

def bloch (a : Axis) : CMatrix Qubit Qubit :=
  !![((1 + a 2) / 2 : ℝ), ((a 0 : ℂ) - (a 1 : ℂ) * Complex.I) / 2;
     ((a 0 : ℂ) + (a 1 : ℂ) * Complex.I) / 2, ((1 - a 2) / 2 : ℝ)]

theorem bloch_pauli (a : Axis) :
    bloch a = (1 / 2 : ℝ) • (1 + pauli a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bloch, pauli, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div] <;> ring

theorem trace_bloch (a : Axis) : Matrix.trace (bloch a) = 1 := by
  simp [Matrix.trace, bloch, Fin.sum_univ_two, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_div]
  ring

def projector (v : Qubit → ℂ) : CMatrix Qubit Qubit :=
  Matrix.vecMulVec v (star v)

def spinor (a : Axis) : Qubit → ℂ :=
  if a 2 = -1 then ![0, 1]
  else let d : ℝ := Real.sqrt (2 * (1 + a 2))
       ![((1 + a 2) / d : ℝ), ((a 0 : ℂ) + (a 1 : ℂ) * Complex.I) / (d : ℂ)]

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 4096 in
/-- The south pole is explicit; there is no division by a vanishing chart coordinate. -/
theorem spinor_projector (a : Axis) (ha : UnitAxis a) :
    projector (spinor a) = bloch a := by
  have hs : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := ha
  have hz : -1 ≤ a 2 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  by_cases hp : a 2 = -1
  · have hx : a 0 = 0 := by nlinarith [sq_nonneg (a 1)]
    have hy : a 1 = 0 := by nlinarith [sq_nonneg (a 0)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [projector, spinor, hp, hx, hy, bloch, Matrix.vecMulVec, Pi.star_apply]
  · let d : ℝ := Real.sqrt (2 * (1 + a 2))
    have hzp : 0 < 1 + a 2 := by
      have hz' : -1 < a 2 := lt_of_le_of_ne hz (Ne.symm hp)
      linarith
    have hdpos : 0 < d := Real.sqrt_pos.2 (by linarith)
    have hd : d ≠ 0 := ne_of_gt hdpos
    have hdsq : d ^ 2 = 2 * (1 + a 2) := Real.sq_sqrt (by linarith)
    have hquot : (1 + a 2) / d ^ 2 = (1 / 2 : ℝ) := by
      apply (div_eq_iff (pow_ne_zero 2 hd)).2
      rw [hdsq]
      ring
    have h00 : ((1 + a 2) / d) * ((1 + a 2) / d) = (1 + a 2) / 2 := by
      calc
        _ = (1 + a 2) * ((1 + a 2) / d ^ 2) := by
          simp only [div_eq_mul_inv, inv_pow]; ring
        _ = _ := by rw [hquot]; ring
    have h01 : ((1 + a 2) / d) * (a 0 / d) = a 0 / 2 := by
      calc
        _ = a 0 * ((1 + a 2) / d ^ 2) := by
          simp only [div_eq_mul_inv, inv_pow]; ring
        _ = _ := by rw [hquot]; ring
    have h02 : ((1 + a 2) / d) * (a 1 / d) = a 1 / 2 := by
      calc
        _ = a 1 * ((1 + a 2) / d ^ 2) := by
          simp only [div_eq_mul_inv, inv_pow]; ring
        _ = _ := by rw [hquot]; ring
    have hxy : a 0 ^ 2 + a 1 ^ 2 = (1 - a 2) * (1 + a 2) := by nlinarith [hs]
    have h11 : (a 0 / d) ^ 2 + (a 1 / d) ^ 2 = (1 - a 2) / 2 := by
      calc
        _ = (a 0 ^ 2 + a 1 ^ 2) / d ^ 2 := by
          simp only [div_eq_mul_inv, inv_pow]; ring
        _ = (1 - a 2) * ((1 + a 2) / d ^ 2) := by rw [hxy]; ring
        _ = _ := by rw [hquot]; ring
    have hmatrix (p q r : ℝ) (hpq : p * p = (1 + a 2) / 2)
        (hqx : p * q = a 0 / 2) (hry : p * r = a 1 / 2)
        (hqr : q ^ 2 + r ^ 2 = (1 - a 2) / 2) :
        projector ![(p : ℂ), (q : ℂ) + (r : ℂ) * Complex.I] = bloch a := by
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        norm_num [projector, bloch, Matrix.vecMulVec, Pi.star_apply,
          Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re,
          Complex.add_im, Complex.sub_re, Complex.sub_im] <;>
        nlinarith [hpq, hqx, hry, hqr]
    have hspin : spinor a = ![(((1 + a 2) / d : ℝ) : ℂ),
        ((a 0 / d : ℝ) : ℂ) + ((a 1 / d : ℝ) : ℂ) * Complex.I] := by
      rw [spinor, if_neg hp]
      ext j
      fin_cases j
      · rfl
      · change ((a 0 : ℂ) + (a 1 : ℂ) * Complex.I) / (d : ℂ) =
          ((a 0 / d : ℝ) : ℂ) + ((a 1 / d : ℝ) : ℂ) * Complex.I
        rw [Complex.ofReal_div, Complex.ofReal_div]
        ring
    rw [hspin]
    exact hmatrix _ _ _ h00 h01 h02 h11

theorem spinor_normalized (a : Axis) (ha : UnitAxis a) :
    ∑ j, spinor a j * star (spinor a j) = 1 := by
  have h := congrArg Matrix.trace (spinor_projector a ha)
  simpa only [projector, Matrix.trace_vecMulVec, dotProduct, trace_bloch] using h

theorem bloch_positive (a : Axis) (ha : UnitAxis a) : (bloch a).PosSemidef := by
  rw [← spinor_projector a ha]
  exact Matrix.posSemidef_vecMulVec_self_star _

def ptRight (M : CMatrix Pair Pair) : CMatrix Pair Pair :=
  fun i j => M (i.1, j.2) (j.1, i.2)

theorem ptRight_tensor (A B : CMatrix Qubit Qubit) :
    ptRight (A ⊗ₖ B) = A ⊗ₖ B.transpose := by
  rfl

theorem ptRight_flat (M : CMatrix Pair Pair) :
    TwoQubit.partialTranspose (M.submatrix
      (finProdFinEquiv (m := 2) (n := 2)).symm
      (finProdFinEquiv (m := 2) (n := 2)).symm) =
      (ptRight M).submatrix (finProdFinEquiv (m := 2) (n := 2)).symm
        (finProdFinEquiv (m := 2) (n := 2)).symm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem pair_average (a b : Axis) :
    (1 / 2 : ℝ) • (bloch a ⊗ₖ bloch b + bloch (negAxis a) ⊗ₖ bloch (negAxis b)) =
      (1 / 4 : ℝ) • (1 + pauli a ⊗ₖ pauli b) := by
  have hneg (x : Axis) : pauli (negAxis x) = -pauli x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauli, negAxis, Matrix.neg_apply] <;> ring
  have hid : (1 : CMatrix Pair Pair) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit) :=
    Matrix.one_kronecker_one.symm
  rw [bloch_pauli a, bloch_pauli b, bloch_pauli (negAxis a),
    bloch_pauli (negAxis b), hneg a, hneg b, hid]
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.neg_apply, Complex.real_smul, smul_eq_mul]
  norm_num <;> ring

/-- Primitive finite preparation data. The output matrix is computed, never assumed. -/
structure ProductEnsemble (α : Type*) [Fintype α] where
  weight : α → ℝ
  left : α → Qubit → ℂ
  right : α → Qubit → ℂ
  weight_nonneg : ∀ k, 0 ≤ weight k
  weight_sum : ∑ k, weight k = 1
  left_unit : ∀ k, ∑ j, left k j * star (left k j) = 1
  right_unit : ∀ k, ∑ j, right k j * star (right k j) = 1

def ProductEnsemble.matrix {α : Type*} [Fintype α] (E : ProductEnsemble α) :
    CMatrix Pair Pair :=
  ∑ k, E.weight k • (projector (E.left k) ⊗ₖ projector (E.right k))

def ProductEnsemble.reindex {α β : Type*} [Fintype α] [Fintype β]
    (E : ProductEnsemble α) (e : β ≃ α) : ProductEnsemble β where
  weight := E.weight ∘ e
  left := E.left ∘ e
  right := E.right ∘ e
  weight_nonneg k := E.weight_nonneg (e k)
  weight_sum := (Equiv.sum_comp e E.weight).trans E.weight_sum
  left_unit k := E.left_unit (e k)
  right_unit k := E.right_unit (e k)

theorem ProductEnsemble.reindex_matrix {α β : Type*} [Fintype α] [Fintype β]
    (E : ProductEnsemble α) (e : β ≃ α) : (E.reindex e).matrix = E.matrix := by
  exact Equiv.sum_comp e (fun k =>
    E.weight k • (projector (E.left k) ⊗ₖ projector (E.right k)))

/-- Exact finite convex semantics on normalized pure product vectors. -/
def FiniteSeparable (M : CMatrix Pair Pair) : Prop :=
  ∃ n : ℕ, ∃ E : ProductEnsemble (Fin n), E.matrix = M

theorem ProductEnsemble.positive {α : Type*} [Fintype α] (E : ProductEnsemble α) :
    E.matrix.PosSemidef := by
  exact Matrix.posSemidef_sum _ fun k _ =>
    ((Matrix.posSemidef_vecMulVec_self_star (E.left k)).kronecker
      (Matrix.posSemidef_vecMulVec_self_star (E.right k))).smul (E.weight_nonneg k)

theorem ProductEnsemble.trace_one {α : Type*} [Fintype α] (E : ProductEnsemble α) :
    Matrix.trace E.matrix = 1 := by
  have hleft (k : α) : Matrix.trace (projector (E.left k)) = 1 := by
    simpa only [projector, Matrix.trace_vecMulVec, dotProduct, mul_comm] using E.left_unit k
  have hright (k : α) : Matrix.trace (projector (E.right k)) = 1 := by
    simpa only [projector, Matrix.trace_vecMulVec, dotProduct, mul_comm] using E.right_unit k
  calc
    _ = ∑ k, (E.weight k : ℂ) := by
      simp only [ProductEnsemble.matrix, Matrix.trace_sum, Matrix.trace_smul,
        Matrix.trace_kronecker, hleft, hright, mul_one, Complex.real_smul]
    _ = 1 := by exact_mod_cast E.weight_sum

theorem ProductEnsemble.ppt {α : Type*} [Fintype α] (E : ProductEnsemble α) :
    (ptRight E.matrix).PosSemidef := by
  have he : ptRight E.matrix = ∑ k,
      E.weight k • (projector (E.left k) ⊗ₖ (projector (E.right k)).transpose) := by
    ext i j
    simp [ptRight, ProductEnsemble.matrix, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kronecker_apply, Matrix.transpose_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ fun k _ =>
    ((Matrix.posSemidef_vecMulVec_self_star (E.left k)).kronecker
      (Matrix.posSemidef_vecMulVec_self_star (E.right k)).transpose).smul
        (E.weight_nonneg k)

theorem finiteSeparable_positive {M : CMatrix Pair Pair} (h : FiniteSeparable M) :
    M.PosSemidef := by
  obtain ⟨n, E, rfl⟩ := h
  exact E.positive

theorem finiteSeparable_ppt {M : CMatrix Pair Pair} (h : FiniteSeparable M) :
    (ptRight M).PosSemidef := by
  obtain ⟨n, E, rfl⟩ := h
  exact E.ppt

def basisVector (j : Qubit) : Qubit → ℂ := Pi.single j 1

theorem basisVector_unit (j : Qubit) :
    ∑ i, basisVector j i * star (basisVector j i) = 1 := by
  simp [basisVector, Pi.single_apply]

theorem basis_product_sum :
    ∑ k : Pair, projector (basisVector k.1) ⊗ₖ projector (basisVector k.2) = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, projector, basisVector,
      Matrix.vecMulVec, Pi.star_apply, Pi.single_apply, Matrix.kronecker_apply,
      Matrix.one_apply]

abbrev TenLabels := Pair ⊕ (Fin 3 × Qubit)

theorem tenLabels_card : Fintype.card TenLabels = 10 := by decide

def tenEquiv : Fin 10 ≃ TenLabels :=
  (finCongr tenLabels_card.symm).trans (Fintype.equivFin TenLabels).symm

def correlationState (s : Fin 3 → ℝ) (a b : Fin 3 → Axis) : CMatrix Pair Pair :=
  (1 / 4 : ℝ) • (1 + ∑ k, s k • (pauli (a k) ⊗ₖ pauli (b k)))

def tenWeight (s : Fin 3 → ℝ) : TenLabels → ℝ
  | Sum.inl _ => (1 - ∑ k, s k) / 4
  | Sum.inr k => s k.1 / 2

def tenLeft (a : Fin 3 → Axis) : TenLabels → Qubit → ℂ
  | Sum.inl k => basisVector k.1
  | Sum.inr k => spinor (if k.2 = 0 then a k.1 else negAxis (a k.1))

def tenRight (b : Fin 3 → Axis) : TenLabels → Qubit → ℂ
  | Sum.inl k => basisVector k.2
  | Sum.inr k => spinor (if k.2 = 0 then b k.1 else negAxis (b k.1))

def tenEnsemble (s : Fin 3 → ℝ) (a b : Fin 3 → Axis)
    (hs : ∀ k, 0 ≤ s k) (hbound : ∑ k, s k ≤ 1)
    (ha : ∀ k, UnitAxis (a k)) (hb : ∀ k, UnitAxis (b k)) : ProductEnsemble TenLabels where
  weight := tenWeight s
  left := tenLeft a
  right := tenRight b
  weight_nonneg := by
    intro k
    cases k with
    | inl k => exact div_nonneg (sub_nonneg.mpr hbound) (by norm_num)
    | inr k => exact div_nonneg (hs k.1) (by norm_num)
  weight_sum := by
    simp [tenWeight, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_succ]
    ring
  left_unit := by
    intro k
    cases k with
    | inl k => exact basisVector_unit k.1
    | inr k =>
      apply spinor_normalized
      split_ifs <;> first | exact ha _ | exact unitAxis_neg (ha _)
  right_unit := by
    intro k
    cases k with
    | inl k => exact basisVector_unit k.2
    | inr k =>
      apply spinor_normalized
      split_ifs <;> first | exact hb _ | exact unitAxis_neg (hb _)

/-- Ten normalized pure product terms, including zero weights and boundary cases.
The hypothesis is a scalar upper bound, NOT an assumed finite-separability witness.
Deriving it from arbitrary locally maximally mixed PPT remains outside this theorem. -/
theorem tenEnsemble_returns (s : Fin 3 → ℝ) (a b : Fin 3 → Axis)
    (hs : ∀ k, 0 ≤ s k) (hbound : ∑ k, s k ≤ 1)
    (ha : ∀ k, UnitAxis (a k)) (hb : ∀ k, UnitAxis (b k)) :
    (tenEnsemble s a b hs hbound ha hb).matrix = correlationState s a b := by
  have hpair (k : Fin 3) := pair_average (a k) (b k)
  have hbase : (∑ k : Pair, ((1 - ∑ k, s k) / 4 : ℝ) •
      (projector (basisVector k.1) ⊗ₖ projector (basisVector k.2))) =
      ((1 - ∑ k, s k) / 4 : ℝ) • (1 : CMatrix Pair Pair) := by
    rw [← Finset.smul_sum, basis_product_sum]
  have hp : (tenEnsemble s a b hs hbound ha hb).matrix =
      ((1 - ∑ k, s k) / 4 : ℝ) • (1 : CMatrix Pair Pair) +
      ∑ k, (s k / 2 : ℝ) • (bloch (a k) ⊗ₖ bloch (b k) +
        bloch (negAxis (a k)) ⊗ₖ bloch (negAxis (b k))) := by
    simp only [ProductEnsemble.matrix, tenEnsemble, Fintype.sum_sum_type,
      tenWeight, tenLeft, tenRight]
    rw [hbase]
    congr 1
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false,
      spinor_projector _ (ha _), spinor_projector _ (hb _),
      spinor_projector _ (unitAxis_neg (ha _)),
      spinor_projector _ (unitAxis_neg (hb _)), ← smul_add]
  rw [hp]
  have hp' (k : Fin 3) :
      (s k / 2 : ℝ) • (bloch (a k) ⊗ₖ bloch (b k) +
        bloch (negAxis (a k)) ⊗ₖ bloch (negAxis (b k))) =
      (s k / 4 : ℝ) • (1 + pauli (a k) ⊗ₖ pauli (b k)) := by
    calc
      _ = s k • ((1 / 2 : ℝ) • (bloch (a k) ⊗ₖ bloch (b k) +
          bloch (negAxis (a k)) ⊗ₖ bloch (negAxis (b k)))) := by
        rw [smul_smul]; congr 1; ring
      _ = _ := by rw [hpair, smul_smul]; congr 1; ring
  simp_rw [hp']
  ext i j
  apply Complex.ext <;>
    norm_num [correlationState, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Fin.sum_univ_succ, Complex.real_smul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_div, smul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.re_sum, Complex.im_sum] <;> ring

/-- A literal Fin 10 return, avoiding any appeal to convex-hull closure. -/
theorem tenEnsemble_finite_separable (s : Fin 3 → ℝ) (a b : Fin 3 → Axis)
    (hs : ∀ k, 0 ≤ s k) (hbound : ∑ k, s k ≤ 1)
    (ha : ∀ k, UnitAxis (a k)) (hb : ∀ k, UnitAxis (b k)) :
    FiniteSeparable (correlationState s a b) := by
  refine ⟨10, (tenEnsemble s a b hs hbound ha hb).reindex tenEquiv, ?_⟩
  rw [ProductEnsemble.reindex_matrix]
  exact tenEnsemble_returns s a b hs hbound ha hb

end SixBirdsQGGR.P523

end

end P2339_Segment_02
/- P2339 END 2 LMMFiniteProducts -/

/- P2339 restore from actual OUTER Scope.opts, no hardcoded value. -/
run_cmd do
  modify fun s : Lean.Elab.Command.State =>
    { s with maxRecDepth := Lean.maxRecDepth.get s.scopes.head!.opts }

/- P2339 BEGIN 3 BellDiagonalPPT source-sha256=3e9946f06ce489627313584d18c4c3c2578e095f687ed35b787d8a2917aabf6c -/
section P2339_Segment_03

/-! P523 SOURCE ONLY: actual complex PSD/PPT gives the octahedral bound.
No positivity inequalities are fields of an input record. The Bell vectors below
are unnormalized: the quadratic readout equals the indicated numerator / 2.
This is a restricted bridge; arbitrary locally maximally mixed applicability
requires the independent SVD and oriented Pauli-axis construction.
-/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
open Matrix
namespace SixBirdsQGGR.P523

def standardAxis (k : Fin 3) : Axis := fun j => if j = k then 1 else 0

theorem standardAxis_unit (k : Fin 3) : UnitAxis (standardAxis k) := by
  fin_cases k <;> norm_num [UnitAxis, standardAxis, Fin.ext_iff]

def bellDiagonal (t : Fin 3 → ℝ) : CMatrix Pair Pair :=
  correlationState t standardAxis standardAxis

def bellVector (k : Fin 4) : Pair → ℂ :=
  fun i => (![![1, 0, 0, 1], ![1, 0, 0, -1], ![0, 1, 1, 0], ![0, 1, -1, 0]] k)
    (TwoQubit.index i.1 i.2)

def bellNumerator (t : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![1 + t 0 - t 1 + t 2, 1 - t 0 + t 1 + t 2,
    1 + t 0 + t 1 - t 2, 1 - t 0 - t 1 - t 2]

def flipY (t : Fin 3 → ℝ) : Fin 3 → ℝ := ![t 0, -t 1, t 2]

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 4096 in
theorem ptRight_bellDiagonal (t : Fin 3 → ℝ) :
    ptRight (bellDiagonal t) = bellDiagonal (flipY t) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    apply Complex.ext <;>
    norm_num [ptRight, bellDiagonal, correlationState, standardAxis, pauli, Fin.ext_iff,
      flipY, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.one_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Complex.real_smul, Complex.ofReal_neg, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.re_sum, Complex.im_sum] <;> ring

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 4096 in
theorem bell_quadratic (t : Fin 3 → ℝ) (k : Fin 4) :
    star (bellVector k) ⬝ᵥ (bellDiagonal t *ᵥ bellVector k) =
      ((bellNumerator t k / 2 : ℝ) : ℂ) := by
  have index00 : TwoQubit.index 0 0 = 0 := rfl
  have index01 : TwoQubit.index 0 1 = 1 := rfl
  have index10 : TwoQubit.index 1 0 = 2 := rfl
  have index11 : TwoQubit.index 1 1 = 3 := rfl
  let D : CMatrix (Fin 4) (Fin 4) := (1 / 4 : ℝ) •
    !![1 + (t 2 : ℂ), 0, 0, (t 0 : ℂ) - (t 1 : ℂ);
       0, 1 - (t 2 : ℂ), (t 0 : ℂ) + (t 1 : ℂ), 0;
       0, (t 0 : ℂ) + (t 1 : ℂ), 1 - (t 2 : ℂ), 0;
       (t 0 : ℂ) - (t 1 : ℂ), 0, 0, 1 + (t 2 : ℂ)]
  have hentry (i j : Pair) : bellDiagonal t i j =
      D (TwoQubit.index i.1 i.2) (TwoQubit.index j.1 j.2) := by
    rcases i with ⟨a,b⟩
    rcases j with ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      apply Complex.ext <;>
      norm_num [D, bellDiagonal, correlationState, standardAxis, pauli,
        index00, index01, index10, index11,
        Matrix.one_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, Fin.sum_univ_three, Fin.ext_iff,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Complex.real_smul, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.re_sum, Complex.im_sum] <;> ring
  fin_cases k <;>
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      Fin.sum_univ_two, Pi.star_apply, hentry] <;>
    apply Complex.ext <;>
    norm_num [D, bellVector, bellNumerator, index00, index01, index10, index11, Matrix.smul_apply,
      Complex.real_smul, Complex.star_def, Complex.conj_ofNat,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.re_sum, Complex.im_sum] <;> ring

theorem bellNumerator_nonneg (t : Fin 3 → ℝ)
    (h : (bellDiagonal t).PosSemidef) (k : Fin 4) : 0 ≤ bellNumerator t k := by
  have hn := h.dotProduct_mulVec_nonneg (bellVector k)
  rw [bell_quadratic] at hn
  have hr : 0 ≤ bellNumerator t k / 2 := by exact_mod_cast hn
  linarith

/-- All eight inequalities come from the two native PSD hypotheses. -/
theorem bellDiagonal_ppt_l1 (t : Fin 3 → ℝ)
    (h : (bellDiagonal t).PosSemidef)
    (hpt : (ptRight (bellDiagonal t)).PosSemidef) :
    ∑ k, |t k| ≤ 1 := by
  rw [ptRight_bellDiagonal] at hpt
  have h0 := bellNumerator_nonneg t h 0
  have h1 := bellNumerator_nonneg t h 1
  have h2 := bellNumerator_nonneg t h 2
  have h3 := bellNumerator_nonneg t h 3
  have p0 := bellNumerator_nonneg (flipY t) hpt 0
  have p1 := bellNumerator_nonneg (flipY t) hpt 1
  have p2 := bellNumerator_nonneg (flipY t) hpt 2
  have p3 := bellNumerator_nonneg (flipY t) hpt 3
  norm_num [bellNumerator, flipY, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3 p0 p1 p2 p3
  simp only [Fin.sum_univ_three]
  by_cases hx : 0 ≤ t 0 <;> by_cases hy : 0 ≤ t 1 <;> by_cases hz : 0 ≤ t 2 <;>
    (first | rw [abs_of_nonneg hx] | rw [abs_of_neg (lt_of_not_ge hx)]) <;>
    (first | rw [abs_of_nonneg hy] | rw [abs_of_neg (lt_of_not_ge hy)]) <;>
    (first | rw [abs_of_nonneg hz] | rw [abs_of_neg (lt_of_not_ge hz)]) <;> linarith

def signedStandardAxis (t : Fin 3 → ℝ) (k : Fin 3) : Axis :=
  if 0 ≤ t k then standardAxis k else negAxis (standardAxis k)

theorem signedStandardAxis_unit (t : Fin 3 → ℝ) (k : Fin 3) :
    UnitAxis (signedStandardAxis t k) := by
  unfold signedStandardAxis
  split_ifs
  · exact standardAxis_unit k
  · exact unitAxis_neg (standardAxis_unit k)

theorem bellDiagonal_abs_returns (t : Fin 3 → ℝ) :
    correlationState (fun k => |t k|) standardAxis (signedStandardAxis t) =
      bellDiagonal t := by
  have hc (k : Fin 3) :
      |t k| • (pauli (standardAxis k) ⊗ₖ pauli (signedStandardAxis t k)) =
        t k • (pauli (standardAxis k) ⊗ₖ pauli (standardAxis k)) := by
    by_cases ht : 0 ≤ t k
    · simp [signedStandardAxis, ht, abs_of_nonneg ht]
    · ext ⟨i,j⟩ ⟨l,m⟩
      fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
        apply Complex.ext <;>
        norm_num [signedStandardAxis, ht, abs_of_neg (lt_of_not_ge ht), negAxis,
          pauli, Matrix.kronecker_apply, Matrix.smul_apply, Complex.real_smul,
          Complex.ofReal_neg, smul_eq_mul,
          Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im] <;> ring
  simp only [correlationState, bellDiagonal, hc]

/-- An actual ten-term witness is constructed from native Bell-diagonal PSD/PPT.
No strict positivity, nonzero singular values, or interior assumption is used. -/
theorem bellDiagonal_ppt_ten_terms (t : Fin 3 → ℝ)
    (h : (bellDiagonal t).PosSemidef)
    (hpt : (ptRight (bellDiagonal t)).PosSemidef) :
    ∃ E : ProductEnsemble TenLabels, E.matrix = bellDiagonal t := by
  let E := tenEnsemble (fun k => |t k|) standardAxis (signedStandardAxis t)
    (fun k => abs_nonneg _) (bellDiagonal_ppt_l1 t h hpt)
    standardAxis_unit (signedStandardAxis_unit t)
  refine ⟨E, ?_⟩
  exact (tenEnsemble_returns _ _ _ _ _ _ _).trans (bellDiagonal_abs_returns t)

theorem bellDiagonal_ppt_finite_separable (t : Fin 3 → ℝ)
    (h : (bellDiagonal t).PosSemidef)
    (hpt : (ptRight (bellDiagonal t)).PosSemidef) :
    FiniteSeparable (bellDiagonal t) := by
  obtain ⟨E, hE⟩ := bellDiagonal_ppt_ten_terms t h hpt
  refine ⟨10, E.reindex tenEquiv, ?_⟩
  exact (ProductEnsemble.reindex_matrix E tenEquiv).trans hE

theorem bellDiagonal_ppt_iff_finite_separable (t : Fin 3 → ℝ)
    (h : (bellDiagonal t).PosSemidef) :
    (ptRight (bellDiagonal t)).PosSemidef ↔ FiniteSeparable (bellDiagonal t) := by
  exact ⟨bellDiagonal_ppt_finite_separable t h, finiteSeparable_ppt⟩

end SixBirdsQGGR.P523

end

end P2339_Segment_03
/- P2339 END 3 BellDiagonalPPT -/

/- P2339 restore from actual OUTER Scope.opts, no hardcoded value. -/
run_cmd do
  modify fun s : Lean.Elab.Command.State =>
    { s with maxRecDepth := Lean.maxRecDepth.get s.scopes.head!.opts }

/- P2339 BEGIN 4 PauliJointProjector source-sha256=a888ecb5879458a17806c75ebfb4edd501094def15b9624b78a289d07d7ecf26 -/
section P2339_Segment_04

/-! P523 SOURCE ONLY. Concrete Pauli algebra and a constructed joint projector.
The generic matrix lemma consumes primitive commuting involutions, trace-zero
identities, and the negative orientation product relation E = -C*D. It does NOT
consume a spectral bound, a joint-projector witness, or separability.
The connection of arbitrary SVD axes to one of rho/rho^{T_B} is still unpaid.
-/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
open Matrix
namespace SixBirdsQGGR.P523

def axisDot (a b : Axis) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def axisCross (a b : Axis) : Axis :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

theorem pauli_hermitian (a : Axis) : (pauli a).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.conjTranspose_apply, Complex.star_def] <;> ring

theorem trace_pauli (a : Axis) : Matrix.trace (pauli a) = 0 := by
  simp [pauli, Matrix.trace, Fin.sum_univ_two]

theorem pauli_product (a b : Axis) :
    pauli a * pauli b = (axisDot a b) • (1 : CMatrix Qubit Qubit) +
      Complex.I • pauli (axisCross a b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [pauli, axisDot, axisCross, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.re_sum, Complex.im_sum] <;> ring

theorem pauli_involution (a : Axis) (ha : UnitAxis a) : pauli a * pauli a = 1 := by
  have hd : axisDot a a = 1 := by simpa only [axisDot, UnitAxis, pow_two] using ha
  have hc : axisCross a a = 0 := by
    funext i
    fin_cases i <;> simp [axisCross] <;> ring
  have hz : pauli (0 : Axis) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pauli]
  rw [pauli_product, hd, hc, hz]
  simp

theorem pauli_anticommute (a b : Axis) (hab : axisDot a b = 0) :
    pauli a * pauli b = -(pauli b * pauli a) := by
  have hba : axisDot b a = 0 := by simpa [axisDot, mul_comm] using hab
  rw [pauli_product, pauli_product, hab, hba]
  simp only [zero_smul, zero_add]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [axisCross, pauli, Matrix.smul_apply, Matrix.neg_apply, Complex.ofReal_sub,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Complex.ofReal_mul, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im] <;> ring

theorem pauliTensor_hermitian (a b : Axis) :
    (pauli a ⊗ₖ pauli b).IsHermitian := by
  change (pauli a ⊗ₖ pauli b)ᴴ = pauli a ⊗ₖ pauli b
  rw [Matrix.conjTranspose_kronecker, (pauli_hermitian a).eq,
    (pauli_hermitian b).eq]

theorem pauliTensor_involution (a b : Axis) (ha : UnitAxis a) (hb : UnitAxis b) :
    (pauli a ⊗ₖ pauli b) * (pauli a ⊗ₖ pauli b) = 1 := by
  rw [← Matrix.mul_kronecker_mul, pauli_involution a ha, pauli_involution b hb,
    Matrix.one_kronecker_one]

theorem trace_pauliTensor (a b : Axis) :
    Matrix.trace (pauli a ⊗ₖ pauli b) = 0 := by
  rw [Matrix.trace_kronecker, trace_pauli, zero_mul]

theorem pauliTensor_commute (a c b d : Axis)
    (hac : axisDot a c = 0) (hbd : axisDot b d = 0) :
    (pauli a ⊗ₖ pauli b) * (pauli c ⊗ₖ pauli d) =
      (pauli c ⊗ₖ pauli d) * (pauli a ⊗ₖ pauli b) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    pauli_anticommute a c hac, pauli_anticommute b d hbd]
  ext i j
  simp [Matrix.kronecker_apply]

def jointBlock (C D : CMatrix Pair Pair) : CMatrix Pair Pair := (1 - C) * (1 - D)

def jointProjector (C D : CMatrix Pair Pair) : CMatrix Pair Pair :=
  (1 / 4 : ℝ) • jointBlock C D

theorem jointBlock_left (C D : CMatrix Pair Pair) (hC : C * C = 1) :
    C * jointBlock C D = -jointBlock C D := by
  have he : C * jointBlock C D = (C - C * C) * (1 - D) := by
    unfold jointBlock
    noncomm_ring
  rw [he, hC]
  unfold jointBlock
  noncomm_ring

theorem jointBlock_right (C D : CMatrix Pair Pair)
    (hD : D * D = 1) (hcomm : C * D = D * C) :
    D * jointBlock C D = -jointBlock C D := by
  have hc : jointBlock C D = jointBlock D C := by
    unfold jointBlock
    noncomm_ring [hcomm]
  rw [hc]
  exact jointBlock_left D C hD

theorem jointBlock_hermitian (C D : CMatrix Pair Pair)
    (hC : C.IsHermitian) (hD : D.IsHermitian) (hcomm : C * D = D * C) :
    (jointBlock C D).IsHermitian := by
  change ((1 - C) * (1 - D))ᴴ = (1 - C) * (1 - D)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, hC.eq, hD.eq]
  noncomm_ring [hcomm]

theorem jointBlock_square (C D : CMatrix Pair Pair)
    (hC : C * C = 1) (hD : D * D = 1) (hcomm : C * D = D * C) :
    jointBlock C D * jointBlock C D = (4 : ℝ) • jointBlock C D := by
  have hc := jointBlock_left C D hC
  have hd := jointBlock_right C D hD hcomm
  have he : jointBlock C D * jointBlock C D =
      jointBlock C D + jointBlock C D + jointBlock C D + jointBlock C D := by
    change ((1 - C) * (1 - D)) * jointBlock C D = _
    noncomm_ring [hc, hd]
  rw [he]
  module

theorem jointProjector_positive (C D : CMatrix Pair Pair)
    (hCh : C.IsHermitian) (hDh : D.IsHermitian)
    (hC : C * C = 1) (hD : D * D = 1) (hcomm : C * D = D * C) :
    (jointProjector C D).PosSemidef := by
  have hh : (jointBlock C D)ᴴ * jointBlock C D = (4 : ℝ) • jointBlock C D := by
    rw [(jointBlock_hermitian C D hCh hDh hcomm).eq]
    exact jointBlock_square C D hC hD hcomm
  have he : jointProjector C D = (1 / 16 : ℝ) •
      ((jointBlock C D)ᴴ * jointBlock C D) := by
    rw [hh, smul_smul]
    norm_num [jointProjector]
  rw [he]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num)

theorem jointProjector_idempotent (C D : CMatrix Pair Pair)
    (hC : C * C = 1) (hD : D * D = 1) (hcomm : C * D = D * C) :
    jointProjector C D * jointProjector C D = jointProjector C D := by
  simp only [jointProjector, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    jointBlock_square C D hC hD hcomm]
  module

theorem trace_jointBlock (C D E : CMatrix Pair Pair)
    (htC : Matrix.trace C = 0) (htD : Matrix.trace D = 0)
    (htE : Matrix.trace E = 0) (hE : E = -(C * D)) :
    Matrix.trace (jointBlock C D) = 4 := by
  have hCD : Matrix.trace (C * D) = 0 := by
    have he := congrArg Matrix.trace hE
    rw [htE, Matrix.trace_neg] at he
    exact neg_eq_zero.mp he.symm
  have he : jointBlock C D = 1 - C - D + C * D := by
    unfold jointBlock
    noncomm_ring
  rw [he, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, htC, htD, hCD]
  norm_num [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem trace_jointProjector (C D E : CMatrix Pair Pair)
    (htC : Matrix.trace C = 0) (htD : Matrix.trace D = 0)
    (htE : Matrix.trace E = 0) (hE : E = -(C * D)) :
    Matrix.trace (jointProjector C D) = 1 := by
  rw [jointProjector, Matrix.trace_smul, trace_jointBlock C D E htC htD htE hE]
  norm_num

/-- Constructive negative-orientation branch: positivity of the actual complex
matrix forces the singular-value sum bound. No Q, eigenvalue or bound is supplied. -/
theorem negative_orientation_bound (C D E : CMatrix Pair Pair)
    (hCh : C.IsHermitian) (hDh : D.IsHermitian)
    (hC : C * C = 1) (hD : D * D = 1) (hcomm : C * D = D * C)
    (htC : Matrix.trace C = 0) (htD : Matrix.trace D = 0)
    (htE : Matrix.trace E = 0) (hE : E = -(C * D))
    (s : Fin 3 → ℝ)
    (hpos : ((1 / 4 : ℝ) • (1 + s 0 • C + s 1 • D + s 2 • E)).PosSemidef) :
    s 0 + s 1 + s 2 ≤ 1 := by
  let H := jointBlock C D
  have hCH : C * H = -H := jointBlock_left C D hC
  have hDH : D * H = -H := jointBlock_right C D hD hcomm
  have hEH : E * H = -H := by
    rw [hE, Matrix.neg_mul, Matrix.mul_assoc, hDH, Matrix.mul_neg, hCH]
    simp
  have hHH : H * H = (4 : ℝ) • H := jointBlock_square C D hC hD hcomm
  have hHh : Hᴴ = H := (jointBlock_hermitian C D hCh hDh hcomm).eq
  have he : Hᴴ * ((1 / 4 : ℝ) • (1 + s 0 • C + s 1 • D + s 2 • E)) * H =
      (1 - s 0 - s 1 - s 2) • H := by
    rw [hHh, Matrix.mul_assoc]
    simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hCH, hDH, hEH,
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_neg, hHH, smul_smul, smul_neg]
    module
  have hn := (hpos.conjTranspose_mul_mul_same H).trace_nonneg
  rw [he, Matrix.trace_smul] at hn
  have htH : Matrix.trace H = 4 := trace_jointBlock C D E htC htD htE hE
  rw [htH] at hn
  have hr := (Complex.nonneg_iff.mp hn).1
  norm_num [Complex.real_smul] at hr
  linarith

/-- The first two orthogonal unit axes and their oriented cross product are
primitive real input data. No joint eigenprojector or spectral inequality is input. -/
def ProperAxes (a : Fin 3 → Axis) : Prop :=
  (∀ k, UnitAxis (a k)) ∧ axisDot (a 0) (a 1) = 0 ∧ axisCross (a 0) (a 1) = a 2

theorem properAxes_tensor_product (a b : Fin 3 → Axis)
    (ha : ProperAxes a) (hb : ProperAxes b) :
    (pauli (a 0) ⊗ₖ pauli (b 0)) * (pauli (a 1) ⊗ₖ pauli (b 1)) =
      -(pauli (a 2) ⊗ₖ pauli (b 2)) := by
  have hA : pauli (a 0) * pauli (a 1) = Complex.I • pauli (a 2) := by
    rw [pauli_product, ha.2.1, ha.2.2, zero_smul, zero_add]
  have hB : pauli (b 0) * pauli (b 1) = Complex.I • pauli (b 2) := by
    rw [pauli_product, hb.2.1, hb.2.2, zero_smul, zero_add]
  rw [← Matrix.mul_kronecker_mul, hA, hB]
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
  linear_combination (pauli (a 2) i.1 j.1 * pauli (b 2) i.2 j.2) * Complex.I_mul_I

theorem properAxes_positive_bound (s : Fin 3 → ℝ) (a b : Fin 3 → Axis)
    (ha : ProperAxes a) (hb : ProperAxes b)
    (hpos : (correlationState s a b).PosSemidef) : ∑ k, s k ≤ 1 := by
  have hE : pauli (a 2) ⊗ₖ pauli (b 2) =
      -((pauli (a 0) ⊗ₖ pauli (b 0)) * (pauli (a 1) ⊗ₖ pauli (b 1))) := by
    rw [properAxes_tensor_product a b ha hb, neg_neg]
  have hn := negative_orientation_bound
    (pauli (a 0) ⊗ₖ pauli (b 0)) (pauli (a 1) ⊗ₖ pauli (b 1))
    (pauli (a 2) ⊗ₖ pauli (b 2))
    (pauliTensor_hermitian _ _) (pauliTensor_hermitian _ _)
    (pauliTensor_involution _ _ (ha.1 0) (hb.1 0))
    (pauliTensor_involution _ _ (ha.1 1) (hb.1 1))
    (pauliTensor_commute _ _ _ _ ha.2.1 hb.2.1)
    (trace_pauliTensor _ _) (trace_pauliTensor _ _) (trace_pauliTensor _ _) hE s
    (by simpa only [correlationState, Fin.sum_univ_three, add_assoc] using hpos)
  simpa only [Fin.sum_univ_three] using hn

theorem properAxes_positive_finiteSeparable (s : Fin 3 → ℝ) (a b : Fin 3 → Axis)
    (hs : ∀ k, 0 ≤ s k) (ha : ProperAxes a) (hb : ProperAxes b)
    (hpos : (correlationState s a b).PosSemidef) :
    FiniteSeparable (correlationState s a b) := by
  exact tenEnsemble_finite_separable s a b hs
    (properAxes_positive_bound s a b ha hb hpos) ha.1 hb.1

def reflectY (a : Axis) : Axis := ![a 0, -a 1, a 2]

theorem reflectY_unit (a : Axis) (ha : UnitAxis a) : UnitAxis (reflectY a) := by
  simpa [UnitAxis, reflectY] using ha

theorem reflectY_dot (a b : Axis) : axisDot (reflectY a) (reflectY b) = axisDot a b := by
  simp [axisDot, reflectY]

theorem reflectY_cross (a b : Axis) :
    axisCross (reflectY a) (reflectY b) = negAxis (reflectY (axisCross a b)) := by
  funext i
  fin_cases i <;> simp [axisCross, reflectY, negAxis] <;> ring

theorem reflectY_neg (a : Axis) : reflectY (negAxis a) = negAxis (reflectY a) := by
  funext i
  fin_cases i <;> simp [reflectY, negAxis]

theorem pauli_reflectY (a : Axis) : pauli (reflectY a) = (pauli a).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, reflectY, Matrix.transpose_apply,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

theorem ptRight_correlationState (s : Fin 3 → ℝ) (a b : Fin 3 → Axis) :
    ptRight (correlationState s a b) = correlationState s a (fun k => reflectY (b k)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [ptRight, correlationState, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.kronecker_apply, pauli_reflectY, Matrix.transpose_apply]
  congr 2
  simp [Matrix.one_apply, and_comm, eq_comm]

def ImproperAxes (b : Fin 3 → Axis) : Prop :=
  (∀ k, UnitAxis (b k)) ∧ axisDot (b 0) (b 1) = 0 ∧
    axisCross (b 0) (b 1) = negAxis (b 2)

theorem reflected_improper_is_proper (b : Fin 3 → Axis) (hb : ImproperAxes b) :
    ProperAxes (fun k => reflectY (b k)) := by
  refine ⟨fun k => reflectY_unit _ (hb.1 k), ?_, ?_⟩
  · rw [reflectY_dot, hb.2.1]
  · rw [reflectY_cross, hb.2.2, reflectY_neg]
    funext i
    simp [negAxis]

/-- Both possible right-frame orientations are covered. The SVD existence and
conversion of arbitrary LMM inputs into these concrete axes remain separate. -/
theorem framed_ppt_bound (s : Fin 3 → ℝ) (a b : Fin 3 → Axis)
    (ha : ProperAxes a) (hb : ProperAxes b ∨ ImproperAxes b)
    (hpos : (correlationState s a b).PosSemidef)
    (hpt : (ptRight (correlationState s a b)).PosSemidef) : ∑ k, s k ≤ 1 := by
  rcases hb with hb | hb
  · exact properAxes_positive_bound s a b ha hb hpos
  · rw [ptRight_correlationState] at hpt
    exact properAxes_positive_bound s a (fun k => reflectY (b k)) ha
      (reflected_improper_is_proper b hb) hpt

theorem framed_ppt_finiteSeparable (s : Fin 3 → ℝ) (a b : Fin 3 → Axis)
    (hs : ∀ k, 0 ≤ s k) (ha : ProperAxes a) (hb : ProperAxes b ∨ ImproperAxes b)
    (hpos : (correlationState s a b).PosSemidef)
    (hpt : (ptRight (correlationState s a b)).PosSemidef) :
    FiniteSeparable (correlationState s a b) := by
  have hbunit : ∀ k, UnitAxis (b k) := by
    rcases hb with hb | hb
    · exact hb.1
    · exact hb.1
  exact tenEnsemble_finite_separable s a b hs
    (framed_ppt_bound s a b ha hb hpos hpt) ha.1 hbunit

end SixBirdsQGGR.P523

end

end P2339_Segment_04
/- P2339 END 4 PauliJointProjector -/

/- P2339 BEGIN 5 PauliCorrelation source-sha256=e2903f358e65145378e7291d01e885b817ae45edb652bb3d596937bc15568851 -/
section P2339_Segment_05

/-! P523 SOURCE ONLY. Native real correlation matrices and their two marginals.
This file supplies the exact polynomial return from a real rank-one expansion.
It does not supply the real SVD existence theorem, or infer it from a record.
-/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
open Matrix
namespace SixBirdsQGGR.P523

def rhoT (T : Matrix (Fin 3) (Fin 3) ℝ) : CMatrix Pair Pair :=
  (1 / 4 : ℝ) • (1 + ∑ i, ∑ j,
    T i j • (pauli (standardAxis i) ⊗ₖ pauli (standardAxis j)))

def partialTraceLeft (M : CMatrix Pair Pair) : CMatrix Qubit Qubit :=
  fun i j => ∑ a, M (a, i) (a, j)

theorem rhoT_marginalRight (T : Matrix (Fin 3) (Fin 3) ℝ) :
    partialTraceRight (rhoT T) = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit) := by
  have hadd (A B : CMatrix Pair Pair) :
      partialTraceRight (A + B) = partialTraceRight A + partialTraceRight B := by
    ext i j
    simp [partialTraceRight, Matrix.add_apply, Finset.sum_add_distrib]
  have hsmul (r : ℝ) (A : CMatrix Pair Pair) :
      partialTraceRight (r • A) = r • partialTraceRight A := by
    ext i j
    simp [partialTraceRight, Matrix.smul_apply, Finset.smul_sum]
  have hsum (A : Fin 3 → CMatrix Pair Pair) :
      partialTraceRight (∑ k, A k) = ∑ k, partialTraceRight (A k) := by
    ext i j
    simp [partialTraceRight, Matrix.sum_apply, Finset.sum_comm]
  have hid : partialTraceRight (1 : CMatrix Pair Pair) =
      (2 : ℝ) • (1 : CMatrix Qubit Qubit) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [partialTraceRight, Matrix.one_apply, Matrix.smul_apply,
        Fin.sum_univ_two, Complex.real_smul]
  have htensor (a b : Axis) : partialTraceRight (pauli a ⊗ₖ pauli b) = 0 := by
    ext i j
    change (∑ m, pauli a i j * pauli b m m) = 0
    rw [← Finset.mul_sum]
    change pauli a i j * Matrix.trace (pauli b) = 0
    rw [trace_pauli, mul_zero]
  rw [rhoT, hsmul, hadd, hsum]
  simp_rw [hsum, hsmul, htensor]
  simp only [smul_zero, Finset.sum_const_zero, add_zero, hid, smul_smul]
  norm_num

theorem rhoT_marginalLeft (T : Matrix (Fin 3) (Fin 3) ℝ) :
    partialTraceLeft (rhoT T) = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit) := by
  have hadd (A B : CMatrix Pair Pair) :
      partialTraceLeft (A + B) = partialTraceLeft A + partialTraceLeft B := by
    ext i j
    simp [partialTraceLeft, Matrix.add_apply, Finset.sum_add_distrib]
  have hsmul (r : ℝ) (A : CMatrix Pair Pair) :
      partialTraceLeft (r • A) = r • partialTraceLeft A := by
    ext i j
    simp [partialTraceLeft, Matrix.smul_apply, Finset.smul_sum]
  have hsum (A : Fin 3 → CMatrix Pair Pair) :
      partialTraceLeft (∑ k, A k) = ∑ k, partialTraceLeft (A k) := by
    ext i j
    simp [partialTraceLeft, Matrix.sum_apply, Finset.sum_comm]
  have hid : partialTraceLeft (1 : CMatrix Pair Pair) =
      (2 : ℝ) • (1 : CMatrix Qubit Qubit) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [partialTraceLeft, Matrix.one_apply, Matrix.smul_apply,
        Fin.sum_univ_two, Complex.real_smul]
  have htensor (a b : Axis) : partialTraceLeft (pauli a ⊗ₖ pauli b) = 0 := by
    ext i j
    change (∑ m, pauli a m m * pauli b i j) = 0
    rw [← Finset.sum_mul]
    change Matrix.trace (pauli a) * pauli b i j = 0
    rw [trace_pauli, zero_mul]
  rw [rhoT, hsmul, hadd, hsum]
  simp_rw [hsum, hsmul, htensor]
  simp only [smul_zero, Finset.sum_const_zero, add_zero, hid, smul_smul]
  norm_num

theorem trace_rhoT (T : Matrix (Fin 3) (Fin 3) ℝ) : Matrix.trace (rhoT T) = 1 := by
  rw [← trace_partialTraceRight, rhoT_marginalRight, Matrix.trace_smul]
  norm_num [Matrix.trace, Fin.sum_univ_two]

theorem rhoT_rank_sum (T : Matrix (Fin 3) (Fin 3) ℝ)
    (s : Fin 3 → ℝ) (a b : Fin 3 → Axis)
    (hT : ∀ i j, T i j = ∑ k, s k * a k i * b k j) :
    rhoT T = correlationState s a b := by
  have hpauli (v : Axis) (i j : Qubit) :
      pauli v i j = ∑ m, (v m : ℂ) * pauli (standardAxis m) i j := by
    fin_cases i <;> fin_cases j <;>
      norm_num [pauli, standardAxis, Fin.sum_univ_three, Fin.ext_iff,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  have hc : (∑ m, s m • (pauli (a m) ⊗ₖ pauli (b m))) =
      ∑ u, ∑ v, T u v • (pauli (standardAxis u) ⊗ₖ pauli (standardAxis v)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    have hpa (m : Fin 3) := hpauli (a m) i k
    have hpb (m : Fin 3) := hpauli (b m) j l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Complex.real_smul, smul_eq_mul]
    simp_rw [hpa, hpb, hT]
    norm_num [Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul] <;> ring
  simp only [rhoT, correlationState, hc]

/-- A conditional applicability adapter over primitive REAL axis equations.
It does not prove that such axes exist for every real T. The scalar bound and
the finite product witness are conclusions, supplied by the matrix construction. -/
theorem rhoT_framed_ppt_finiteSeparable (T : Matrix (Fin 3) (Fin 3) ℝ)
    (s : Fin 3 → ℝ) (a b : Fin 3 → Axis)
    (hT : ∀ i j, T i j = ∑ k, s k * a k i * b k j)
    (hs : ∀ k, 0 ≤ s k) (ha : ProperAxes a) (hb : ProperAxes b ∨ ImproperAxes b)
    (hpos : (rhoT T).PosSemidef) (hpt : (ptRight (rhoT T)).PosSemidef) :
    FiniteSeparable (rhoT T) := by
  rw [rhoT_rank_sum T s a b hT] at hpos hpt ⊢
  exact framed_ppt_finiteSeparable s a b hs ha hb hpos hpt

/-- Original LMM formal target: deliberately a proposition, with NO theorem
inhabiting it in this source packet. Full original T9.PPT is broader still. -/
def UnrestrictedLMMTarget : Prop :=
  ∀ T : Matrix (Fin 3) (Fin 3) ℝ,
    (rhoT T).PosSemidef → (ptRight (rhoT T)).PosSemidef → FiniteSeparable (rhoT T)

end SixBirdsQGGR.P523

end

end P2339_Segment_05
/- P2339 END 5 PauliCorrelation -/

/- P2339 BEGIN 6 RealSingularFrames source-sha256=3ef7a3c2a986d0c3cf019ce63d16b452127ea6507b8a69ee1d550ff6175c2362 -/
section P2339_Segment_06

/-! P527 SOURCE ONLY, not compiler/audit accepted.
Actual real spectral construction, indexed zero-mode completion and orientation.
P523 is imported unchanged from its sealed private source epoch.
-/
noncomputable section
open scoped BigOperators InnerProductSpace
open Matrix WithLp
namespace SixBirdsQGGR.P527
open P523

abbrev RealThree := EuclideanSpace ℝ (Fin 3)

def gram (T : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := T.transpose * T

theorem gram_positive (T : Matrix (Fin 3) (Fin 3) ℝ) : (gram T).PosSemidef := by
  simpa only [gram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self T

def rightBasis (T : Matrix (Fin 3) (Fin 3) ℝ) : OrthonormalBasis (Fin 3) ℝ RealThree :=
  (gram_positive T).isHermitian.eigenvectorBasis

def eigenValue (T : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) : ℝ :=
  (gram_positive T).isHermitian.eigenvalues k

def singularValue (T : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) : ℝ :=
  Real.sqrt (eigenValue T k)

def image (T : Matrix (Fin 3) (Fin 3) ℝ) (v : RealThree) : RealThree :=
  WithLp.toLp 2 (T *ᵥ (fun j => v j))

def leftCandidate (T : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) : RealThree :=
  (singularValue T k)⁻¹ • image T (rightBasis T k)

theorem eigenValue_nonneg (T : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    0 ≤ eigenValue T k := (gram_positive T).eigenvalues_nonneg k

theorem singularValue_nonneg (T : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    0 ≤ singularValue T k := Real.sqrt_nonneg _

theorem singularValue_sq (T : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    singularValue T k ^ 2 = eigenValue T k := Real.sq_sqrt (eigenValue_nonneg T k)

theorem image_inner (T : Matrix (Fin 3) (Fin 3) ℝ) (x y : RealThree) :
    inner ℝ (image T x) (image T y) =
      inner ℝ x (WithLp.toLp 2 (gram T *ᵥ (fun j => y j))) := by
  simp [image, gram, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

theorem rightBasis_eigen (T : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    WithLp.toLp 2 (gram T *ᵥ (fun j => rightBasis T k j)) =
      eigenValue T k • rightBasis T k := by
  have h := (gram_positive T).isHermitian.mulVec_eigenvectorBasis k
  apply PiLp.ext
  intro j
  exact congrFun h j

theorem eigen_images_inner (T : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    inner ℝ (image T (rightBasis T i)) (image T (rightBasis T j)) =
      eigenValue T j * (if i = j then 1 else 0) := by
  rw [image_inner, rightBasis_eigen, inner_smul_right,
    orthonormal_iff_ite.mp (rightBasis T).orthonormal]

theorem positive_left_orthonormal (T : Matrix (Fin 3) (Fin 3) ℝ) :
    Orthonormal ℝ (({k : Fin 3 | 0 < eigenValue T k} : Set (Fin 3)).restrict
      (leftCandidate T)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  change inner ℝ (leftCandidate T i.1) (leftCandidate T j.1) =
    if i = j then 1 else 0
  by_cases hij : i = j
  · subst j
    have hs : singularValue T i.1 ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 i.2)
    simp only [if_pos rfl]
    calc
      inner ℝ (leftCandidate T i.1) (leftCandidate T i.1) =
          (singularValue T i.1)⁻¹ *
            ((singularValue T i.1)⁻¹ * eigenValue T i.1) := by
        simp only [leftCandidate, real_inner_smul_left, inner_smul_right,
          eigen_images_inner, if_pos rfl, ite_true, mul_one]
      _ = ((singularValue T i.1)⁻¹ * singularValue T i.1) *
          ((singularValue T i.1)⁻¹ * singularValue T i.1) := by
        rw [← singularValue_sq T i.1]
        ring
      _ = 1 := by rw [inv_mul_cancel₀ hs]; norm_num
  · have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    simp [leftCandidate, inner_smul_left, inner_smul_right, eigen_images_inner, hij, hij']

def leftBasis (T : Matrix (Fin 3) (Fin 3) ℝ) : OrthonormalBasis (Fin 3) ℝ RealThree :=
  ((positive_left_orthonormal T).exists_orthonormalBasis_extension_of_card_eq
    (v := leftCandidate T) (by simp [RealThree])).choose

theorem leftBasis_positive (T : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3)
    (hk : 0 < eigenValue T k) : leftBasis T k = leftCandidate T k :=
  ((positive_left_orthonormal T).exists_orthonormalBasis_extension_of_card_eq
    (v := leftCandidate T) (by simp [RealThree])).choose_spec k hk

theorem zero_mode_image (T : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3)
    (hk : eigenValue T k = 0) : image T (rightBasis T k) = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [eigen_images_inner, hk]
  simp

/-- Every mode, including every null mode, satisfies the actual singular pair equation. -/
theorem singular_pair (T : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    image T (rightBasis T k) = singularValue T k • leftBasis T k := by
  by_cases hk : 0 < eigenValue T k
  · rw [leftBasis_positive T k hk, leftCandidate, smul_smul]
    have hs : singularValue T k ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hk)
    rw [mul_inv_cancel₀ hs, one_smul]
  · have hz : eigenValue T k = 0 :=
      le_antisymm (not_lt.mp hk) (eigenValue_nonneg T k)
    rw [zero_mode_image T k hz]
    simp [singularValue, hz]

/-- Full real 3x3 SVD entry identity, obtained from the two constructed bases. -/
theorem singular_reconstruction (T : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    T i j = ∑ k, singularValue T k * leftBasis T k i * rightBasis T k j := by
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    (gram_positive T).isHermitian.eigenvectorUnitary
  have hv (p q : Fin 3) : V p q = rightBasis T q p := rfl
  have hV : V * V.transpose = 1 := by
    simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self (gram_positive T).isHermitian.eigenvectorUnitary
  have hcol (p k : Fin 3) : (T * V) p k = singularValue T k * leftBasis T k p := by
    have h := congrArg (fun v : RealThree => v p) (singular_pair T k)
    change (∑ q, T p q * rightBasis T k q) = singularValue T k * leftBasis T k p at h
    simpa only [Matrix.mul_apply, hv] using h
  have he : T = (T * V) * V.transpose := by
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hij := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) he
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, hcol, hv] using hij

def basisAxes (B : OrthonormalBasis (Fin 3) ℝ RealThree) : Fin 3 → Axis :=
  fun k j => B k j

theorem basisAxes_dot (B : OrthonormalBasis (Fin 3) ℝ RealThree) (i j : Fin 3) :
    axisDot (basisAxes B i) (basisAxes B j) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp B.orthonormal i j
  simpa [basisAxes, axisDot, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_three, mul_comm] using h

theorem basisAxes_unit (B : OrthonormalBasis (Fin 3) ℝ RealThree) (i : Fin 3) :
    UnitAxis (basisAxes B i) := by
  simpa only [axisDot, UnitAxis, pow_two, if_pos rfl] using basisAxes_dot B i i

theorem axisCross_dot_left (a b : Axis) : axisDot (axisCross a b) a = 0 := by
  simp [axisCross, axisDot]
  ring

theorem axisCross_dot_right (a b : Axis) : axisDot (axisCross a b) b = 0 := by
  simp [axisCross, axisDot]
  ring

theorem axisCross_norm (a b : Axis) :
    axisDot (axisCross a b) (axisCross a b) =
      axisDot a a * axisDot b b - axisDot a b ^ 2 := by
  simp [axisCross, axisDot]
  ring

theorem axisDot_smul_self (r : ℝ) (a : Axis) :
    axisDot (r • a) (r • a) = r ^ 2 * axisDot a a := by
  simp [axisDot, Pi.smul_apply, smul_eq_mul]
  ring

def orientation (B : OrthonormalBasis (Fin 3) ℝ RealThree) : ℝ :=
  axisDot (axisCross (basisAxes B 0) (basisAxes B 1)) (basisAxes B 2)

theorem basis_cross_orientation (B : OrthonormalBasis (Fin 3) ℝ RealThree) :
    axisCross (basisAxes B 0) (basisAxes B 1) = orientation B • basisAxes B 2 := by
  let c := axisCross (basisAxes B 0) (basisAxes B 1)
  let v : RealThree := WithLp.toLp 2 c
  have hc0 : inner ℝ (B 0) v = 0 := by
    simpa [v, c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      basisAxes, axisDot, Fin.sum_univ_three, mul_comm] using
      axisCross_dot_left (basisAxes B 0) (basisAxes B 1)
  have hc1 : inner ℝ (B 1) v = 0 := by
    simpa [v, c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      basisAxes, axisDot, Fin.sum_univ_three, mul_comm] using
      axisCross_dot_right (basisAxes B 0) (basisAxes B 1)
  have hc2 : inner ℝ (B 2) v = orientation B := by
    simp [v, c, orientation, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, basisAxes, axisDot, Fin.sum_univ_three, mul_comm]
  have he := B.sum_repr' v
  simp only [Fin.sum_univ_three, hc0, hc1, hc2, zero_smul, zero_add] at he
  funext j
  have hj := congrArg (fun x : RealThree => x j) he
  simpa [v, c, basisAxes] using hj.symm

theorem orientation_sq (B : OrthonormalBasis (Fin 3) ℝ RealThree) :
    orientation B ^ 2 = 1 := by
  have hn := axisCross_norm (basisAxes B 0) (basisAxes B 1)
  rw [basisAxes_dot, basisAxes_dot, basisAxes_dot] at hn
  norm_num at hn
  rw [basis_cross_orientation] at hn
  rw [axisDot_smul_self, basisAxes_dot] at hn
  simpa using hn

theorem basisAxes_oriented (B : OrthonormalBasis (Fin 3) ℝ RealThree) :
    ProperAxes (basisAxes B) ∨ ImproperAxes (basisAxes B) := by
  have hcross := basis_cross_orientation B
  have hz : axisDot (basisAxes B 0) (basisAxes B 1) = 0 := by
    simpa using basisAxes_dot B 0 1
  rcases sq_eq_one_iff.mp (orientation_sq B) with hp | hn
  · left
    refine ⟨basisAxes_unit B, hz, ?_⟩
    simpa [hp] using hcross
  · right
    refine ⟨basisAxes_unit B, hz, ?_⟩
    simpa [hn, negAxis] using hcross

def axisMatrix (a : Fin 3 → Axis) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => a j i

theorem basisAxes_det (B : OrthonormalBasis (Fin 3) ℝ RealThree) :
    (axisMatrix (basisAxes B)).det = orientation B := by
  simp [axisMatrix, orientation, axisDot, axisCross, Matrix.det_fin_three]
  ring

theorem basisAxes_det_sign (B : OrthonormalBasis (Fin 3) ℝ RealThree) :
    (axisMatrix (basisAxes B)).det = 1 ∨ (axisMatrix (basisAxes B)).det = -1 := by
  rw [basisAxes_det]
  exact sq_eq_one_iff.mp (orientation_sq B)

def flipThird (a : Fin 3 → Axis) : Fin 3 → Axis :=
  fun k => if k = 2 then negAxis (a k) else a k

theorem flipThird_improper (a : Fin 3 → Axis) (ha : ImproperAxes a) :
    ProperAxes (flipThird a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    unfold flipThird
    split_ifs
    · exact unitAxis_neg (ha.1 k)
    · exact ha.1 k
  · simpa [flipThird] using ha.2.1
  · simpa [flipThird] using ha.2.2

theorem flipThird_proper (a : Fin 3 → Axis) (ha : ProperAxes a) :
    ImproperAxes (flipThird a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    unfold flipThird
    split_ifs
    · exact unitAxis_neg (ha.1 k)
    · exact ha.1 k
  · simpa [flipThird] using ha.2.1
  · change axisCross (a 0) (a 1) = negAxis (negAxis (a 2))
    rw [ha.2.2]
    funext j
    simp only [negAxis, neg_neg]

theorem flipThird_rank_sum (s : Fin 3 → ℝ) (a b : Fin 3 → Axis) (i j : Fin 3) :
    (∑ k, s k * flipThird a k i * flipThird b k j) = ∑ k, s k * a k i * b k j := by
  simp [Fin.sum_univ_three, flipThird, negAxis]

/-- Actual existential singular frame theorem for ALL real 3x3 matrices.
No rank restriction, SVD payload, target bound or separability premise. -/
theorem real_singular_frames (T : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ (s : Fin 3 → ℝ) (a b : Fin 3 → Axis),
      (∀ k, 0 ≤ s k) ∧ ProperAxes a ∧ (ProperAxes b ∨ ImproperAxes b) ∧
      (∀ i j, T i j = ∑ k, s k * a k i * b k j) := by
  let a := basisAxes (leftBasis T)
  let b := basisAxes (rightBasis T)
  have hr (i j : Fin 3) : T i j = ∑ k, singularValue T k * a k i * b k j :=
    singular_reconstruction T i j
  have ha := basisAxes_oriented (leftBasis T)
  have hb := basisAxes_oriented (rightBasis T)
  rcases ha with ha | ha
  · exact ⟨singularValue T, a, b, singularValue_nonneg T, ha, hb, hr⟩
  · refine ⟨singularValue T, flipThird a, flipThird b, singularValue_nonneg T,
      flipThird_improper a ha, ?_, ?_⟩
    · rcases hb with hb | hb
      · exact Or.inr (flipThird_proper b hb)
      · exact Or.inl (flipThird_improper b hb)
    · intro i j
      rw [flipThird_rank_sum]
      exact hr i j

end SixBirdsQGGR.P527

end

end P2339_Segment_06
/- P2339 END 6 RealSingularFrames -/

/- P2339 BEGIN 7 NativeLMMExpansion source-sha256=f5d1c0251a95c647d5d2add32d9a31bb29ddfd16776b05d7dff129a0ee86da5e -/
section P2339_Segment_07

/-! P527 SOURCE ONLY. Actual complex trace-pair coefficients and Pauli expansion.
No density reconstruction, correlation coefficients, or spectral bound are
input fields. All right/left partial traces are the actual pair-index sums.
-/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
open Matrix
namespace SixBirdsQGGR.P527
open P523

def pauliFour (k : Fin 4) : CMatrix Qubit Qubit :=
  ![1, pauli (standardAxis 0), pauli (standardAxis 1), pauli (standardAxis 2)] k

def tensorPauli (i j : Fin 4) : CMatrix Pair Pair := pauliFour i ⊗ₖ pauliFour j

def complexCoefficient (M : CMatrix Pair Pair) (i j : Fin 4) : ℂ :=
  Matrix.trace (M * tensorPauli i j)

def realCorrelation (M : CMatrix Pair Pair) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (complexCoefficient M i.succ j.succ).re

theorem pauliFour_zero : pauliFour 0 = 1 := rfl

theorem pauliFour_succ (k : Fin 3) : pauliFour k.succ = pauli (standardAxis k) := by
  fin_cases k <;> rfl

theorem pauliFour_hermitian (k : Fin 4) : (pauliFour k).IsHermitian := by
  fin_cases k
  · exact Matrix.isHermitian_one
  all_goals exact pauli_hermitian _

theorem tensorPauli_hermitian (i j : Fin 4) : (tensorPauli i j).IsHermitian := by
  change (pauliFour i ⊗ₖ pauliFour j)ᴴ = pauliFour i ⊗ₖ pauliFour j
  rw [Matrix.conjTranspose_kronecker, (pauliFour_hermitian i).eq,
    (pauliFour_hermitian j).eq]

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 4096 in
/-- Exact complex matrix identity; no Hermiticity/normalization is required. -/
theorem full_pauli_expansion (M : CMatrix Pair Pair) :
    M = (1 / 4 : ℝ) • ∑ i : Fin 4, ∑ j : Fin 4,
      complexCoefficient M i j • tensorPauli i j := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [complexCoefficient, tensorPauli, pauliFour, standardAxis, pauli,
      Matrix.trace, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_four,
      Fin.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.sum_univ_three, Fin.sum_univ_two,
      Fintype.sum_prod_type, Complex.real_smul, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.re_sum, Complex.im_sum] <;> ring

theorem trace_pair_real (M K : CMatrix Pair Pair)
    (hM : M.IsHermitian) (hK : K.IsHermitian) : (Matrix.trace (M * K)).im = 0 := by
  have he : star (Matrix.trace (M * K)) = Matrix.trace (M * K) := by
    calc
      _ = Matrix.trace ((M * K)ᴴ) := (Matrix.trace_conjTranspose _).symm
      _ = Matrix.trace (K * M) := by rw [Matrix.conjTranspose_mul, hM.eq, hK.eq]
      _ = _ := Matrix.trace_mul_comm _ _
  have hi := congrArg Complex.im he
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

theorem complexCoefficient_real (M : CMatrix Pair Pair) (hM : M.IsHermitian)
    (i j : Fin 4) : ((complexCoefficient M i j).re : ℂ) = complexCoefficient M i j := by
  have hi := trace_pair_real M (tensorPauli i j) hM (tensorPauli_hermitian i j)
  apply Complex.ext
  · simp
  · simpa only [Complex.ofReal_im, complexCoefficient] using hi.symm

theorem realCorrelation_exact (M : CMatrix Pair Pair) (hM : M.IsHermitian)
    (i j : Fin 3) : (realCorrelation M i j : ℂ) =
      Matrix.trace (M * (pauli (standardAxis i) ⊗ₖ pauli (standardAxis j))) := by
  simpa only [realCorrelation, complexCoefficient, tensorPauli, pauliFour_succ] using
    complexCoefficient_real M hM i.succ j.succ

theorem trace_pair_left (M : CMatrix Pair Pair) (A : CMatrix Qubit Qubit) :
    Matrix.trace (M * (A ⊗ₖ (1 : CMatrix Qubit Qubit))) =
      Matrix.trace (partialTraceRight M * A) := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply,
    partialTraceRight, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem trace_pair_right (M : CMatrix Pair Pair) (A : CMatrix Qubit Qubit) :
    Matrix.trace (M * ((1 : CMatrix Qubit Qubit) ⊗ₖ A)) =
      Matrix.trace (partialTraceLeft M * A) := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply,
    partialTraceLeft, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem coefficient_zero_zero (M : CMatrix Pair Pair) :
    complexCoefficient M 0 0 = Matrix.trace M := by
  simp [complexCoefficient, tensorPauli, pauliFour_zero, Matrix.one_kronecker_one]

theorem left_coefficient_zero (M : CMatrix Pair Pair)
    (hR : partialTraceRight M = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit)) (i : Fin 3) :
    complexCoefficient M i.succ 0 = 0 := by
  rw [complexCoefficient, tensorPauli, pauliFour_succ, pauliFour_zero,
    trace_pair_left, hR, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, trace_pauli, smul_zero]

theorem right_coefficient_zero (M : CMatrix Pair Pair)
    (hL : partialTraceLeft M = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit)) (j : Fin 3) :
    complexCoefficient M 0 j.succ = 0 := by
  rw [complexCoefficient, tensorPauli, pauliFour_zero, pauliFour_succ,
    trace_pair_right, hL, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, trace_pauli, smul_zero]

/-- General native LMM reconstruction from actual marginals and ordinary trace.
The correlation coefficients are computed by Re Tr(M sigma_i tensor sigma_j).
No matrix expansion or locally maximally mixed certificate is supplied. -/
theorem native_lmm_expansion (M : CMatrix Pair Pair) (hM : M.IsHermitian)
    (ht : Matrix.trace M = 1)
    (hR : partialTraceRight M = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit))
    (hL : partialTraceLeft M = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit)) :
    M = rhoT (realCorrelation M) := by
  have h00 : complexCoefficient M 0 0 = 1 := (coefficient_zero_zero M).trans ht
  have hl := left_coefficient_zero M hR
  have hr := right_coefficient_zero M hL
  have hc (i j : Fin 3) : (realCorrelation M i j : ℂ) = complexCoefficient M i.succ j.succ :=
    complexCoefficient_real M hM i.succ j.succ
  have hsplit (f : Fin 4 → CMatrix Pair Pair) :
      (∑ i : Fin 4, f i) = f 0 + ∑ i : Fin 3, f i.succ := Fin.sum_univ_succ f
  have hs : (∑ i : Fin 4, ∑ j : Fin 4,
      complexCoefficient M i j • tensorPauli i j) =
      (1 : CMatrix Pair Pair) + ∑ i : Fin 3, ∑ j : Fin 3,
        (realCorrelation M i j : ℂ) • (pauli (standardAxis i) ⊗ₖ pauli (standardAxis j)) := by
    simp only [hsplit, h00, hl, hr, zero_smul, one_smul, Finset.sum_const_zero,
      zero_add, add_zero, tensorPauli, pauliFour_zero, pauliFour_succ,
      Matrix.one_kronecker_one]
    simp_rw [hc]
  calc
    M = (1 / 4 : ℝ) • ∑ i : Fin 4, ∑ j : Fin 4,
        complexCoefficient M i j • tensorPauli i j := full_pauli_expansion M
    _ = rhoT (realCorrelation M) := by
      rw [hs]
      ext i j
      simp [rhoT, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply,
        Complex.real_smul, smul_eq_mul]

end SixBirdsQGGR.P527

end

end P2339_Segment_07
/- P2339 END 7 NativeLMMExpansion -/

/- P2339 restore from actual OUTER Scope.opts, no hardcoded value. -/
run_cmd do
  modify fun s : Lean.Elab.Command.State =>
    { s with maxRecDepth := Lean.maxRecDepth.get s.scopes.head!.opts }

/- P2339 BEGIN 8 UnrestrictedLMM source-sha256=bb4828cd5761b939cc74ac2754148f410f70a958b129ba4aefcc20b866730777 -/
section P2339_Segment_08

/-! P527 SOURCE ONLY. Unrestricted LMM composition over actual constructed
singular frames and the exact P523 framed/PPT/finite-product interfaces.
This source theorem is not a compiler receipt or a full original T9.PPT result.
-/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
open Matrix
namespace SixBirdsQGGR.P527
open P523

theorem unrestricted_rhoT_ppt (T : Matrix (Fin 3) (Fin 3) ℝ)
    (hpos : (rhoT T).PosSemidef) (hpt : (ptRight (rhoT T)).PosSemidef) :
    FiniteSeparable (rhoT T) := by
  obtain ⟨s, a, b, hs, ha, hb, hT⟩ := real_singular_frames T
  exact rhoT_framed_ppt_finiteSeparable T s a b hT hs ha hb hpos hpt

theorem unrestricted_lmm_target : UnrestrictedLMMTarget := unrestricted_rhoT_ppt

/-- The finite witness has a literal ten-element carrier, including every boundary. -/
theorem unrestricted_rhoT_ten_terms (T : Matrix (Fin 3) (Fin 3) ℝ)
    (hpos : (rhoT T).PosSemidef) (hpt : (ptRight (rhoT T)).PosSemidef) :
    ∃ E : ProductEnsemble (Fin 10), E.matrix = rhoT T := by
  obtain ⟨s, a, b, hs, ha, hb, hT⟩ := real_singular_frames T
  have he : rhoT T = correlationState s a b := rhoT_rank_sum T s a b hT
  have hp : (correlationState s a b).PosSemidef := he ▸ hpos
  have hq : (ptRight (correlationState s a b)).PosSemidef := he ▸ hpt
  have hbound := framed_ppt_bound s a b ha hb hp hq
  have hbunit : ∀ k, UnitAxis (b k) := by
    rcases hb with hb | hb
    · exact hb.1
    · exact hb.1
  let E := tenEnsemble s a b hs hbound ha.1 hbunit
  refine ⟨E.reindex tenEquiv, ?_⟩
  exact (ProductEnsemble.reindex_matrix E tenEquiv).trans
    ((tenEnsemble_returns s a b hs hbound ha.1 hbunit).trans he.symm)

theorem native_lmm_ppt_ten_terms (M : CMatrix Pair Pair)
    (hpos : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hR : partialTraceRight M = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit))
    (hL : partialTraceLeft M = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit))
    (hpt : (ptRight M).PosSemidef) :
    ∃ E : ProductEnsemble (Fin 10), E.matrix = M := by
  have he := native_lmm_expansion M hpos.isHermitian ht hR hL
  rw [he] at hpos hpt ⊢
  exact unrestricted_rhoT_ten_terms (realCorrelation M) hpos hpt

theorem native_lmm_ppt_iff_separable (M : CMatrix Pair Pair)
    (hpos : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hR : partialTraceRight M = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit))
    (hL : partialTraceLeft M = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit)) :
    (ptRight M).PosSemidef ↔ FiniteSeparable M := by
  constructor
  · intro hpt
    obtain ⟨E, hE⟩ := native_lmm_ppt_ten_terms M hpos ht hR hL hpt
    exact ⟨10, E, hE⟩
  · exact finiteSeparable_ppt

theorem density_lmm_ppt_ten_terms (ρ : Density Pair)
    (hR : partialTraceRight ρ.matrix = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit))
    (hL : partialTraceLeft ρ.matrix = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit))
    (hpt : (ptRight ρ.matrix).PosSemidef) :
    ∃ E : ProductEnsemble (Fin 10), E.matrix = ρ.matrix := by
  exact native_lmm_ppt_ten_terms ρ.matrix ρ.positive ρ.trace_one hR hL hpt

end SixBirdsQGGR.P527

end

end P2339_Segment_08
/- P2339 END 8 UnrestrictedLMM -/

/- P2339 BEGIN 9 DetOneQubitChart source-sha256=4ac7acc7e7a41f23ee781188339dd746f651758f5570677dab12a2d0959ad546 -/
section P2339_Segment_09

/-! P539 SOURCE ONLY. Actual determinant-one positive qubit chart and explicit
invertible Hermitian square-root filters, for every real three-vector.
No minimizer, normal form, target filter or PPT theorem is an input.
-/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open Matrix
namespace SixBirdsQGGR.P539
open P523

def chartScale (x : Axis) : ℝ := Real.sqrt (1 + axisDot x x)

def chart (x : Axis) : CMatrix Qubit Qubit := chartScale x • 1 + pauli x

def rootDenominator (x : Axis) : ℝ := Real.sqrt (2 * (chartScale x + 1))

def rootFilter (x : Axis) : CMatrix Qubit Qubit :=
  (1 / rootDenominator x : ℝ) • (chart x + 1)

theorem axisDot_self_nonneg (x : Axis) : 0 ≤ axisDot x x := by
  simp only [axisDot]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem chartScale_sq (x : Axis) : chartScale x ^ 2 = 1 + axisDot x x :=
  Real.sq_sqrt (by linarith [axisDot_self_nonneg x])

theorem chartScale_nonneg (x : Axis) : 0 ≤ chartScale x := Real.sqrt_nonneg _

theorem chartScale_ge_one (x : Axis) : 1 ≤ chartScale x := by
  have hs := chartScale_sq x
  have hn := chartScale_nonneg x
  nlinarith [axisDot_self_nonneg x]

theorem coordinate_le_chartScale (x : Axis) (j : Fin 3) : |x j| ≤ chartScale x := by
  have hs := chartScale_sq x
  have he : axisDot x x = ∑ i : Fin 3, (x i) ^ 2 := by
    simp [axisDot, Fin.sum_univ_three, pow_two, add_assoc]
  have hj : (x j) ^ 2 ≤ axisDot x x := by
    rw [he]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
  exact abs_le_of_sq_le_sq (by linarith) (chartScale_nonneg x)

theorem chartScale_neg (x : Axis) : chartScale (negAxis x) = chartScale x := by
  simp [chartScale, axisDot, negAxis]

theorem chartScale_zero : chartScale (0 : Axis) = 1 := by simp [chartScale, axisDot]

@[fun_prop] theorem chartScale_continuous : Continuous chartScale := by
  unfold chartScale axisDot
  fun_prop

theorem chart_hermitian (x : Axis) : (chart x).IsHermitian := by
  change (chartScale x • (1 : CMatrix Qubit Qubit) + pauli x)ᴴ = _
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    (pauli_hermitian x).eq]
  simp only [star_trivial, chart]

theorem trace_chart (x : Axis) : Matrix.trace (chart x) = ((2 * chartScale x : ℝ) : ℂ) := by
  rw [chart, Matrix.trace_add, Matrix.trace_smul, trace_pauli]
  norm_num [Matrix.trace, Fin.sum_univ_two, Complex.real_smul] <;> ring

theorem chart_det_one (x : Axis) : (chart x).det = 1 := by
  have hs := chartScale_sq x
  simp only [axisDot] at hs
  apply Complex.ext <;>
    norm_num [chart, pauli, Matrix.det_fin_two, Matrix.one_apply,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, axisDot] <;>
    nlinarith [hs]

theorem chart_inverse (x : Axis) : chart x * chart (negAxis x) = 1 := by
  have hs := chartScale_sq x
  simp only [axisDot] at hs
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [chart, chartScale_neg, pauli, negAxis, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, axisDot] <;> nlinarith [hs]

theorem chart_isUnit (x : Axis) : IsUnit (chart x) := by
  have hneg : negAxis (negAxis x) = x := by funext j; simp [negAxis]
  have hb := chart_inverse (negAxis x)
  rw [hneg] at hb
  exact ⟨⟨chart x, chart (negAxis x), chart_inverse x, hb⟩, rfl⟩

theorem chart_cayley (x : Axis) :
    chart x * chart x = (2 * chartScale x : ℝ) • chart x - 1 := by
  have hs := chartScale_sq x
  simp only [axisDot] at hs
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [chart, pauli, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, axisDot] <;> nlinarith [hs]

theorem rootDenominator_pos (x : Axis) : 0 < rootDenominator x :=
  Real.sqrt_pos.2 (by linarith [chartScale_ge_one x])

theorem rootDenominator_sq (x : Axis) :
    rootDenominator x ^ 2 = 2 * (chartScale x + 1) :=
  Real.sq_sqrt (by linarith [chartScale_ge_one x])

theorem rootFilter_hermitian (x : Axis) : (rootFilter x).IsHermitian := by
  change ((1 / rootDenominator x : ℝ) • (chart x + 1))ᴴ = _
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    (chart_hermitian x).eq]
  simp only [star_trivial, rootFilter]

theorem rootFilter_square (x : Axis) : rootFilter x * rootFilter x = chart x := by
  have hplus : (chart x + 1) * (chart x + 1) =
      (2 * (chartScale x + 1) : ℝ) • chart x := by
    calc
      _ = chart x * chart x + chart x + chart x + 1 := by noncomm_ring
      _ = _ := by rw [chart_cayley]; module
  have hc : (1 / rootDenominator x : ℝ) * (1 / rootDenominator x) *
      (2 * (chartScale x + 1)) = 1 := by
    rw [← rootDenominator_sq]
    field_simp [ne_of_gt (rootDenominator_pos x)] <;> ring
  calc
    _ = ((1 / rootDenominator x : ℝ) * (1 / rootDenominator x)) •
        ((chart x + 1) * (chart x + 1)) := by
      simp only [rootFilter, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = _ := by rw [hplus, smul_smul, hc, one_smul]

theorem rootFilter_gram (x : Axis) : (rootFilter x)ᴴ * rootFilter x = chart x := by
  rw [(rootFilter_hermitian x).eq, rootFilter_square]

theorem chart_positive (x : Axis) : (chart x).PosSemidef := by
  rw [← rootFilter_gram]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem chart_posDef (x : Axis) : (chart x).PosDef :=
  (chart_positive x).posDef_iff_isUnit.mpr (chart_isUnit x)

theorem rootFilter_isUnit (x : Axis) : IsUnit (rootFilter x) := by
  apply (isUnit_pow_iff (show (2 : ℕ) ≠ 0 by decide)).mp
  rw [pow_two, rootFilter_square]
  exact chart_isUnit x

theorem rootFilter_positive (x : Axis) : (rootFilter x).PosSemidef := by
  exact ((chart_positive x).add Matrix.PosSemidef.one).smul
    (div_nonneg (by norm_num) (le_of_lt (rootDenominator_pos x)))

theorem rootFilter_posDef (x : Axis) : (rootFilter x).PosDef :=
  (rootFilter_positive x).posDef_iff_isUnit.mpr (rootFilter_isUnit x)

@[fun_prop] theorem chart_continuous : Continuous chart := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [chart, pauli, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul] <;> fun_prop

theorem chart_zero : chart (0 : Axis) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chart, chartScale_zero, pauli, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply]

theorem rootFilter_zero : rootFilter (0 : Axis) = 1 := by
  have hd : rootDenominator (0 : Axis) = 2 := by
    norm_num [rootDenominator, chartScale_zero]
  rw [rootFilter, hd, chart_zero, smul_add, ← add_smul]
  norm_num

end SixBirdsQGGR.P539

end

end P2339_Segment_09
/- P2339 END 9 DetOneQubitChart -/

/- P2339 BEGIN 10 CoerciveFilterMinimum source-sha256=d3b6163186dd96e319164597750c8856b85356c7d9c4fd1f4d4b5239f5ca855b -/
section P2339_Segment_10

/-! P539 SOURCE ONLY. Native strict positive rho supplies a spectral gap,
an actual trace/coercivity estimate, and a constructed global minimizer over
the real chart. No minimizer or filter normal form is an input record field.
The first-variation/marginal return remains unpaid beyond this packet.
-/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open Matrix
namespace SixBirdsQGGR.P539
open P523

def objective (ρ : CMatrix Pair Pair) (p : Axis × Axis) : ℝ :=
  (Matrix.trace (ρ * (chart p.1 ⊗ₖ chart p.2))).re

def objectiveSublevel (ρ : CMatrix Pair Pair) : Set (Axis × Axis) :=
  {p | objective ρ p ≤ objective ρ (0, 0)}

def coordinateBox (R : ℝ) : Set Axis := Set.pi Set.univ (fun _ => Set.Icc (-R) R)

theorem positive_trace_product (A B : CMatrix Pair Pair)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ Matrix.trace (A * B) := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have he : A = Rᴴ * R := by simpa only [Matrix.star_eq_conjTranspose] using hR
  have hn := (hB.mul_mul_conjTranspose_same R).trace_nonneg
  have ht : Matrix.trace (R * B * Rᴴ) = Matrix.trace (A * B) := by
    rw [Matrix.trace_mul_cycle, ← he]
  rw [ht] at hn
  exact hn

theorem native_positive_gap (ρ : CMatrix Pair Pair) (hρ : ρ.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ (ρ - δ • (1 : CMatrix Pair Pair)).PosSemidef := by
  have hs : ∀ r ∈ spectrum ℝ ρ, 0 < r := by
    intro r hr
    rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at hr
    obtain ⟨i, rfl⟩ := hr
    exact hρ.eigenvalues_pos i
  have hself : IsSelfAdjoint ρ :=
    Matrix.isHermitian_iff_isSelfAdjoint.mp hρ.isHermitian
  obtain ⟨δ, hδ, hgap⟩ := (CFC.exists_pos_algebraMap_le_iff hself).mpr hs
  refine ⟨δ, hδ, ?_⟩
  simpa only [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] using hgap

theorem objective_coercive_bound (ρ : CMatrix Pair Pair) (δ : ℝ)
    (hgap : (ρ - δ • (1 : CMatrix Pair Pair)).PosSemidef) (p : Axis × Axis) :
    4 * δ * chartScale p.1 * chartScale p.2 ≤ objective ρ p := by
  have hn := positive_trace_product _ _ hgap
    ((chart_positive p.1).kronecker (chart_positive p.2))
  have he : Matrix.trace ((ρ - δ • (1 : CMatrix Pair Pair)) *
      (chart p.1 ⊗ₖ chart p.2)) =
      Matrix.trace (ρ * (chart p.1 ⊗ₖ chart p.2)) -
        ((4 * δ * chartScale p.1 * chartScale p.2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_kronecker, trace_chart, trace_chart]
    simp [Complex.real_smul, Complex.ofReal_mul] <;> ring
  rw [he] at hn
  have hr := (Complex.nonneg_iff.mp hn).1
  simpa only [Complex.sub_re, Complex.ofReal_re, sub_nonneg, objective] using hr

@[fun_prop] theorem objective_continuous (ρ : CMatrix Pair Pair) : Continuous (objective ρ) := by
  have hC : Continuous (fun p : Axis × Axis => chart p.1 ⊗ₖ chart p.2) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun p : Axis × Axis => chart p.1 i.1 j.1 * chart p.2 i.2 j.2)
    exact ((chart_continuous.comp continuous_fst).matrix_elem i.1 j.1).mul
      ((chart_continuous.comp continuous_snd).matrix_elem i.2 j.2)
  change Continuous (fun p : Axis × Axis => (Matrix.trace (ρ * (chart p.1 ⊗ₖ chart p.2))).re)
  exact Complex.continuous_re.comp
    (((continuous_const : Continuous (fun _ : Axis × Axis => ρ)).matrix_mul hC).matrix_trace)

theorem sublevel_coordinate_bound (ρ : CMatrix Pair Pair) (δ : ℝ) (hδ : 0 < δ)
    (hgap : (ρ - δ • (1 : CMatrix Pair Pair)).PosSemidef)
    (p : Axis × Axis) (hp : p ∈ objectiveSublevel ρ) (j : Fin 3) :
    |p.1 j| ≤ objective ρ (0, 0) / (4 * δ) ∧
      |p.2 j| ≤ objective ρ (0, 0) / (4 * δ) := by
  have hg := objective_coercive_bound ρ δ hgap p
  have hleft : 4 * δ * chartScale p.1 ≤ 4 * δ * chartScale p.1 * chartScale p.2 :=
    le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg (by norm_num) hδ.le) (chartScale_nonneg p.1))
      (chartScale_ge_one p.2)
  have hright : 4 * δ * chartScale p.2 ≤ 4 * δ * chartScale p.1 * chartScale p.2 := by
    calc
      _ ≤ (4 * δ * chartScale p.2) * chartScale p.1 :=
        le_mul_of_one_le_right
          (mul_nonneg (mul_nonneg (by norm_num) hδ.le) (chartScale_nonneg p.2))
          (chartScale_ge_one p.1)
      _ = _ := by ring
  have hl : chartScale p.1 ≤ objective ρ (0, 0) / (4 * δ) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * δ)).mpr
    simpa only [mul_comm] using hleft.trans (hg.trans hp)
  have hr : chartScale p.2 ≤ objective ρ (0, 0) / (4 * δ) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * δ)).mpr
    simpa only [mul_comm] using hright.trans (hg.trans hp)
  exact ⟨(coordinate_le_chartScale p.1 j).trans hl, (coordinate_le_chartScale p.2 j).trans hr⟩

theorem coordinateBox_compact (R : ℝ) : IsCompact (coordinateBox R) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem objectiveSublevel_compact (ρ : CMatrix Pair Pair) (hρ : ρ.PosDef) :
    IsCompact (objectiveSublevel ρ) := by
  obtain ⟨δ, hδ, hgap⟩ := native_positive_gap ρ hρ
  let R := objective ρ (0, 0) / (4 * δ)
  have hc : IsCompact ((coordinateBox R).prod (coordinateBox R)) :=
    (coordinateBox_compact R).prod (coordinateBox_compact R)
  have hs : IsClosed (objectiveSublevel ρ) :=
    isClosed_le (objective_continuous ρ) continuous_const
  apply hc.of_isClosed_subset hs
  intro p hp
  constructor
  · intro j _
    exact abs_le.mp (sublevel_coordinate_bound ρ δ hδ hgap p hp j).1
  · intro j _
    exact abs_le.mp (sublevel_coordinate_bound ρ δ hδ hgap p hp j).2

theorem objectiveSublevel_nonempty (ρ : CMatrix Pair Pair) : (objectiveSublevel ρ).Nonempty :=
  ⟨(0, 0), by change objective ρ (0, 0) ≤ objective ρ (0, 0); exact le_rfl⟩

/-- Actual global minimum for every native complex strictly positive matrix.
No local maximally mixed output or first-variation equation is claimed here. -/
theorem exists_global_chart_minimum (ρ : CMatrix Pair Pair) (hρ : ρ.PosDef) :
    ∃ p : Axis × Axis, ∀ q : Axis × Axis, objective ρ p ≤ objective ρ q := by
  obtain ⟨p, hp, hmin⟩ := (objectiveSublevel_compact ρ hρ).exists_isMinOn
    (objectiveSublevel_nonempty ρ) (objective_continuous ρ).continuousOn
  refine ⟨p, ?_⟩
  intro q
  by_cases hq : q ∈ objectiveSublevel ρ
  · exact hmin hq
  · have hq' : objective ρ (0, 0) < objective ρ q := lt_of_not_ge hq
    exact hp.trans hq'.le

theorem exists_minimizing_invertible_filters (ρ : CMatrix Pair Pair) (hρ : ρ.PosDef) :
    ∃ p : Axis × Axis, IsUnit (rootFilter p.1) ∧ IsUnit (rootFilter p.2) ∧
      (rootFilter p.1)ᴴ * rootFilter p.1 = chart p.1 ∧
      (rootFilter p.2)ᴴ * rootFilter p.2 = chart p.2 ∧
      (∀ q : Axis × Axis, objective ρ p ≤ objective ρ q) := by
  obtain ⟨p, hp⟩ := exists_global_chart_minimum ρ hρ
  exact ⟨p, rootFilter_isUnit p.1, rootFilter_isUnit p.2,
    rootFilter_gram p.1, rootFilter_gram p.2, hp⟩

theorem objective_origin (ρ : CMatrix Pair Pair) : objective ρ (0, 0) = (Matrix.trace ρ).re := by
  simp [objective, chart_zero, Matrix.one_kronecker_one]

theorem zero_has_no_positive_gap :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ((0 : CMatrix Pair Pair) - δ • (1 : CMatrix Pair Pair)).PosSemidef := by
  rintro ⟨δ, hδ, hgap⟩
  have hd : 0 ≤ ((0 : CMatrix Pair Pair) - δ • (1 : CMatrix Pair Pair)) (0, 0) (0, 0) :=
    hgap.diag_nonneg
  have hr := (Complex.nonneg_iff.mp hd).1
  norm_num [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul] at hr
  linarith

end SixBirdsQGGR.P539

end

end P2339_Segment_10
/- P2339 END 10 CoerciveFilterMinimum -/

/- P2339 BEGIN 11 NativeFilterAlgebra source-sha256=f7518f483f944b8018096dbc91d7c958e13721fdb5e52599bdf6403079545633 -/
section P2339_Segment_11

/-! SOURCE ONLY. Native complex filter/reduced-matrix identities. No LMM,
stationarity, PPT criterion or separability premise is an input field. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open Matrix
namespace SixBirdsQGGR.P560
open P523 P539

def sandwich (ρ : CMatrix Pair Pair) (A B : CMatrix Qubit Qubit) : CMatrix Pair Pair :=
  (A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ

def reducedA (ρ : CMatrix Pair Pair) (y : Axis) : CMatrix Qubit Qubit :=
  partialTraceRight (ρ * ((1 : CMatrix Qubit Qubit) ⊗ₖ chart y))

def reducedB (ρ : CMatrix Pair Pair) (x : Axis) : CMatrix Qubit Qubit :=
  partialTraceLeft (ρ * (chart x ⊗ₖ (1 : CMatrix Qubit Qubit)))

def halfTrace (M : CMatrix Qubit Qubit) : ℝ := (Matrix.trace M).re / 2

def pauliCoordinates (M : CMatrix Qubit Qubit) : Axis :=
  fun j => (Matrix.trace (M * pauli (standardAxis j))).re / 2

def potential (M : CMatrix Qubit Qubit) (x : Axis) : ℝ :=
  (Matrix.trace (M * chart x)).re

theorem partialTraceLeft_positive (M : CMatrix Pair Pair) (hM : M.PosSemidef) :
    (partialTraceLeft M).PosSemidef := by
  have he : partialTraceLeft M = ∑ a : Qubit,
      M.submatrix (fun i => (a, i)) (fun i => (a, i)) := by
    ext i j
    simp [partialTraceLeft, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun a _ => hM.submatrix (fun i => (a, i)))

theorem trace_partialTraceLeft (M : CMatrix Pair Pair) :
    Matrix.trace (partialTraceLeft M) = Matrix.trace M := by
  simpa only [Matrix.trace, Matrix.diag_apply, partialTraceLeft, Fintype.sum_prod_type] using
    (Finset.sum_comm :
      (∑ i : Qubit, ∑ a : Qubit, M (a, i) (a, i)) =
        ∑ a : Qubit, ∑ i : Qubit, M (a, i) (a, i))

theorem traceRight_smul (r : ℝ) (M : CMatrix Pair Pair) :
    partialTraceRight (r • M) = r • partialTraceRight M := by
  ext i j
  simp [partialTraceRight, Matrix.smul_apply, Finset.smul_sum]

theorem traceLeft_smul (r : ℝ) (M : CMatrix Pair Pair) :
    partialTraceLeft (r • M) = r • partialTraceLeft M := by
  ext i j
  simp [partialTraceLeft, Matrix.smul_apply, Finset.smul_sum]

theorem sandwich_positive (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (A B : CMatrix Qubit Qubit) : (sandwich ρ A B).PosSemidef :=
  hρ.mul_mul_conjTranspose_same (A ⊗ₖ B)

/-- Full native pull-through, including cyclicity on the discarded register. -/
theorem pullthroughA (ρ : CMatrix Pair Pair) (A B : CMatrix Qubit Qubit) :
    partialTraceRight (sandwich ρ A B) =
      A * partialTraceRight (ρ * ((1 : CMatrix Qubit Qubit) ⊗ₖ (Bᴴ * B))) * Aᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sandwich, partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
      Matrix.one_apply] <;> ring

theorem pullthroughB (ρ : CMatrix Pair Pair) (A B : CMatrix Qubit Qubit) :
    partialTraceLeft (sandwich ρ A B) =
      B * partialTraceLeft (ρ * ((Aᴴ * A) ⊗ₖ (1 : CMatrix Qubit Qubit))) * Bᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sandwich, partialTraceLeft, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
      Matrix.one_apply] <;> ring

theorem reducedA_positive (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef) (y : Axis) :
    (reducedA ρ y).PosSemidef := by
  have h := partialTraceRight_positive _ (sandwich_positive ρ hρ 1 (rootFilter y))
  rw [pullthroughA, rootFilter_gram] at h
  simpa only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, reducedA] using h

theorem reducedB_positive (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef) (x : Axis) :
    (reducedB ρ x).PosSemidef := by
  have h := partialTraceLeft_positive _ (sandwich_positive ρ hρ (rootFilter x) 1)
  rw [pullthroughB, rootFilter_gram] at h
  simpa only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, reducedB] using h

/-- Actual real half-trace coefficients of an arbitrary Hermitian complex2×2 matrix. -/
theorem qubit_pauli_expansion (M : CMatrix Qubit Qubit) (hM : M.IsHermitian) :
    M = halfTrace M • (1 : CMatrix Qubit Qubit) + pauli (pauliCoordinates M) := by
  have hh (i j : Qubit) : star (M j i) = M i j := by
    simpa only [Matrix.conjTranspose_apply] using congrArg (fun N => N i j) hM.eq
  have h00 := congrArg Complex.im (hh 0 0)
  have h11 := congrArg Complex.im (hh 1 1)
  have h01r := congrArg Complex.re (hh 0 1)
  have h01i := congrArg Complex.im (hh 0 1)
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] at h00 h11 h01r h01i
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [halfTrace, pauliCoordinates, pauli, standardAxis, Fin.ext_iff,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    linarith [h00, h11, h01r, h01i]

theorem potential_formula (M : CMatrix Qubit Qubit) (hM : M.IsHermitian) (x : Axis) :
    potential M x = 2 * (halfTrace M * chartScale x + axisDot (pauliCoordinates M) x) := by
  have hcalc (c : ℝ) (v : Axis) :
      potential (c • (1 : CMatrix Qubit Qubit) + pauli v) x =
        2 * (c * chartScale x + axisDot v x) := by
    norm_num [potential, chart, pauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul, axisDot, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im] <;> ring
  calc
    _ = potential (halfTrace M • (1 : CMatrix Qubit Qubit) + pauli (pauliCoordinates M)) x :=
      congrArg (fun N => potential N x) (qubit_pauli_expansion M hM)
    _ = _ := hcalc _ _

theorem trace_pairingA (ρ : CMatrix Pair Pair) (A B : CMatrix Qubit Qubit) :
    Matrix.trace (ρ * (A ⊗ₖ B)) =
      Matrix.trace (partialTraceRight (ρ * ((1 : CMatrix Qubit Qubit) ⊗ₖ B)) * A) := by
  simp [Matrix.trace, Matrix.mul_apply, partialTraceRight, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.one_apply] <;> ring

theorem trace_pairingB (ρ : CMatrix Pair Pair) (A B : CMatrix Qubit Qubit) :
    Matrix.trace (ρ * (A ⊗ₖ B)) =
      Matrix.trace (partialTraceLeft (ρ * (A ⊗ₖ (1 : CMatrix Qubit Qubit))) * B) := by
  simp [Matrix.trace, Matrix.mul_apply, partialTraceLeft, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.one_apply] <;> ring

theorem objective_A (ρ : CMatrix Pair Pair) (x y : Axis) :
    objective ρ (x, y) = potential (reducedA ρ y) x := by
  unfold objective potential reducedA
  rw [trace_pairingA]

theorem objective_B (ρ : CMatrix Pair Pair) (x y : Axis) :
    objective ρ (x, y) = potential (reducedB ρ x) y := by
  unfold objective potential reducedB
  rw [trace_pairingB]

theorem rootFilter_inverse_chart (x : Axis) :
    rootFilter x * chart (negAxis x) * (rootFilter x)ᴴ = 1 := by
  rw [(rootFilter_hermitian x).eq]
  apply (rootFilter_isUnit x).mul_left_cancel
  calc
    _ = (rootFilter x * rootFilter x) * chart (negAxis x) * rootFilter x := by noncomm_ring
    _ = rootFilter x := by rw [rootFilter_square, chart_inverse, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_one]

theorem sandwich_trace_chart (ρ : CMatrix Pair Pair) (x y : Axis) :
    Matrix.trace (sandwich ρ (rootFilter x) (rootFilter y)) =
      Matrix.trace (ρ * (chart x ⊗ₖ chart y)) := by
  unfold sandwich
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    rootFilter_gram, rootFilter_gram]

theorem objective_positive (ρ : CMatrix Pair Pair) (hρ : ρ.PosDef) (p : Axis × Axis) :
    0 < objective ρ p := by
  obtain ⟨δ, hδ, hgap⟩ := native_positive_gap ρ hρ
  have hb := objective_coercive_bound ρ δ hgap p
  have hs : 0 < 4 * δ * chartScale p.1 * chartScale p.2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) hδ)
      (lt_of_lt_of_le zero_lt_one (chartScale_ge_one p.1)))
      (lt_of_lt_of_le zero_lt_one (chartScale_ge_one p.2))
  exact hs.trans_le hb

end SixBirdsQGGR.P560

end

end P2339_Segment_11
/- P2339 END 11 NativeFilterAlgebra -/

/- P2339 BEGIN 12 CoordinateStationarity source-sha256=727efe66f6c74f0a21629f452b7cb97632a2aca75b3e8946d9d95ea2bb45b555 -/
section P2339_Segment_12

/-! SOURCE ONLY. Actual coordinate derivatives and Fermat return, with no
stationarity equation, derivative value or inverse-marginal relation assumed. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Topology
open Matrix
namespace SixBirdsQGGR.P560
open P523 P539

def vary (x : Axis) (j : Fin 3) (t : ℝ) : Axis :=
  fun k => x k + if k = j then t else 0

@[fun_prop] theorem chartScale_differentiable : Differentiable ℝ chartScale := by
  have hp : Differentiable ℝ (fun x : Axis => 1 + axisDot x x) := by
    unfold axisDot
    fun_prop
  exact hp.sqrt (fun x => ne_of_gt (by linarith [axisDot_self_nonneg x]))

@[fun_prop] theorem chart_entry_differentiable (i j : Qubit) :
    Differentiable ℝ (fun x : Axis => chart x i j) := by
  have hs : Differentiable ℝ (fun x : Axis => (chartScale x : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.differentiable.comp chartScale_differentiable
  have hx (k : Fin 3) : Differentiable ℝ (fun x : Axis => (x k : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.differentiable.comp
        (differentiable_apply k : Differentiable ℝ (fun x : Axis => x k))
  fin_cases i <;> fin_cases j
  · simpa [chart, pauli, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Complex.real_smul] using hs.add (hx 2)
  · simpa [chart, pauli, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Complex.real_smul] using (hx 0).sub ((hx 1).mul_const Complex.I)
  · simpa [chart, pauli, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Complex.real_smul] using (hx 0).add ((hx 1).mul_const Complex.I)
  · simpa [chart, pauli, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Complex.real_smul] using hs.add (hx 2).neg

@[fun_prop] theorem objective_differentiable (ρ : CMatrix Pair Pair) :
    Differentiable ℝ (objective ρ) := by
  have hz : Differentiable ℝ (fun p : Axis × Axis =>
      ∑ i : Pair, ∑ j : Pair,
        ρ i j * (chart p.1 j.1 i.1 * chart p.2 j.2 i.2)) := by
    apply Differentiable.fun_sum
    intro i hi
    apply Differentiable.fun_sum
    intro j hj
    exact (((chart_entry_differentiable j.1 i.1).comp differentiable_fst).mul
      ((chart_entry_differentiable j.2 i.2).comp differentiable_snd)).const_mul (ρ i j)
  unfold objective
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply]
  simpa only [Function.comp_def, Complex.reCLM_apply] using
    Complex.reCLM.differentiable.comp hz

theorem vary_zero (x : Axis) (j : Fin 3) : vary x j 0 = x := by
  funext k
  simp [vary]

theorem axisDot_vary (a x : Axis) (j : Fin 3) (t : ℝ) :
    axisDot a (vary x j t) = axisDot a x + a j * t := by
  fin_cases j
  · change axisDot a (vary x 0 t) = axisDot a x + a 0 * t
    norm_num [axisDot, vary, Fin.ext_iff] <;> ring
  · change axisDot a (vary x 1 t) = axisDot a x + a 1 * t
    norm_num [axisDot, vary, Fin.ext_iff] <;> ring
  · change axisDot a (vary x 2 t) = axisDot a x + a 2 * t
    norm_num [axisDot, vary, Fin.ext_iff] <;> ring

theorem axisDot_vary_self (x : Axis) (j : Fin 3) (t : ℝ) :
    axisDot (vary x j t) (vary x j t) = axisDot x x + 2 * x j * t + t ^ 2 := by
  fin_cases j
  · change axisDot (vary x 0 t) (vary x 0 t) = axisDot x x + 2 * x 0 * t + t ^ 2
    norm_num [axisDot, vary, Fin.ext_iff] <;> ring
  · change axisDot (vary x 1 t) (vary x 1 t) = axisDot x x + 2 * x 1 * t + t ^ 2
    norm_num [axisDot, vary, Fin.ext_iff] <;> ring
  · change axisDot (vary x 2 t) (vary x 2 t) = axisDot x x + 2 * x 2 * t + t ^ 2
    norm_num [axisDot, vary, Fin.ext_iff] <;> ring

theorem chartScale_coordinate_hasDerivAt (x : Axis) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => chartScale (vary x j t)) (x j / chartScale x) 0 := by
  have hp : HasDerivAt
      (fun t : ℝ => 1 + axisDot x x + 2 * x j * t + t ^ 2) (2 * x j) 0 := by
    simpa using (((hasDerivAt_const (0 : ℝ) (1 + axisDot x x)).add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * x j))).add
      ((hasDerivAt_id' (0 : ℝ)).fun_pow 2))
  have hn : 1 + axisDot x x ≠ 0 := ne_of_gt (by linarith [axisDot_self_nonneg x])
  have hs := hp.sqrt (by simpa using hn)
  have hf : (fun t : ℝ => chartScale (vary x j t)) =
      (fun t : ℝ => Real.sqrt (1 + axisDot x x + 2 * x j * t + t ^ 2)) := by
    funext t
    unfold chartScale
    rw [axisDot_vary_self]
    congr 1
    ring
  rw [hf]
  have hsn : Real.sqrt (1 + axisDot x x) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by linarith [axisDot_self_nonneg x])
  convert hs using 1 <;>
    simp only [mul_zero, zero_pow, add_zero, chartScale] <;>
    field_simp [hsn] <;> ring

theorem potential_coordinate_hasDerivAt (M : CMatrix Qubit Qubit)
    (hM : M.IsHermitian) (x : Axis) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => potential M (vary x j t))
      (2 * (halfTrace M / chartScale x * x j + pauliCoordinates M j)) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => axisDot (pauliCoordinates M) (vary x j t))
      (pauliCoordinates M j) 0 := by
    simpa only [axisDot_vary, zero_add, mul_one] using
      ((hasDerivAt_const (0 : ℝ) (axisDot (pauliCoordinates M) x)).add
        ((hasDerivAt_id' (0 : ℝ)).const_mul (pauliCoordinates M j)))
  have h := (((chartScale_coordinate_hasDerivAt x j).const_mul (halfTrace M)).add hlin).const_mul 2
  convert h using 1
  · funext t
    exact potential_formula M hM (vary x j t)
  · ring

theorem objective_coordinate_hasDerivAtA (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (p : Axis × Axis) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => objective ρ (vary p.1 j t, p.2))
      (2 * (halfTrace (reducedA ρ p.2) / chartScale p.1 * p.1 j +
        pauliCoordinates (reducedA ρ p.2) j)) 0 := by
  simpa only [objective_A] using potential_coordinate_hasDerivAt _
    (reducedA_positive ρ hρ p.2).isHermitian p.1 j

theorem objective_coordinate_hasDerivAtB (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (p : Axis × Axis) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => objective ρ (p.1, vary p.2 j t))
      (2 * (halfTrace (reducedB ρ p.1) / chartScale p.2 * p.2 j +
        pauliCoordinates (reducedB ρ p.1) j)) 0 := by
  simpa only [objective_B] using potential_coordinate_hasDerivAt _
    (reducedB_positive ρ hρ p.1).isHermitian p.2 j

theorem potential_stationary_coordinates (M : CMatrix Qubit Qubit)
    (hM : M.IsHermitian) (x : Axis) (hmin : ∀ u, potential M x ≤ potential M u) :
    ∀ j, pauliCoordinates M j = -(halfTrace M / chartScale x) * x j := by
  intro j
  have hl : IsLocalMin (fun t : ℝ => potential M (vary x j t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [vary_zero] using hmin (vary x j t)
  have hz := hl.hasDerivAt_eq_zero (potential_coordinate_hasDerivAt M hM x j)
  linarith

theorem potential_stationary_inverse (M : CMatrix Qubit Qubit)
    (hM : M.IsHermitian) (x : Axis) (hmin : ∀ u, potential M x ≤ potential M u) :
    M = (halfTrace M / chartScale x) • chart (negAxis x) := by
  have hc := potential_stationary_coordinates M hM x hmin
  have hs : chartScale x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (chartScale_ge_one x))
  calc
    M = halfTrace M • (1 : CMatrix Qubit Qubit) + pauli (pauliCoordinates M) :=
      qubit_pauli_expansion M hM
    _ = _ := by
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        norm_num [chart, chartScale_neg, pauli, negAxis, hc, Matrix.one_apply,
          Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
          Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im] <;>
        field_simp [hs] <;> ring

theorem minimum_reducedA (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef) (p : Axis × Axis)
    (hmin : ∀ q, objective ρ p ≤ objective ρ q) :
    reducedA ρ p.2 = (halfTrace (reducedA ρ p.2) / chartScale p.1) • chart (negAxis p.1) := by
  apply potential_stationary_inverse _ (reducedA_positive ρ hρ p.2).isHermitian
  intro u
  have hm := hmin (u, p.2)
  change objective ρ (p.1, p.2) ≤ objective ρ (u, p.2) at hm
  simpa only [objective_A] using hm

theorem minimum_reducedB (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef) (p : Axis × Axis)
    (hmin : ∀ q, objective ρ p ≤ objective ρ q) :
    reducedB ρ p.1 = (halfTrace (reducedB ρ p.1) / chartScale p.2) • chart (negAxis p.2) := by
  apply potential_stationary_inverse _ (reducedB_positive ρ hρ p.1).isHermitian
  intro u
  have hm := hmin (p.1, u)
  change objective ρ (p.1, p.2) ≤ objective ρ (p.1, u) at hm
  simpa only [objective_B] using hm

theorem minimum_first_variationA (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (p : Axis × Axis) (hmin : ∀ q, objective ρ p ≤ objective ρ q) (j : Fin 3) :
    2 * (halfTrace (reducedA ρ p.2) / chartScale p.1 * p.1 j +
      pauliCoordinates (reducedA ρ p.2) j) = 0 := by
  have hc := potential_stationary_coordinates _ (reducedA_positive ρ hρ p.2).isHermitian p.1
    (fun u => by
      have hm := hmin (u, p.2)
      change objective ρ (p.1, p.2) ≤ objective ρ (u, p.2) at hm
      simpa only [objective_A] using hm) j
  rw [hc]
  ring

theorem minimum_first_variationB (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (p : Axis × Axis) (hmin : ∀ q, objective ρ p ≤ objective ρ q) (j : Fin 3) :
    2 * (halfTrace (reducedB ρ p.1) / chartScale p.2 * p.2 j +
      pauliCoordinates (reducedB ρ p.1) j) = 0 := by
  have hc := potential_stationary_coordinates _ (reducedB_positive ρ hρ p.1).isHermitian p.2
    (fun u => by
      have hm := hmin (p.1, u)
      change objective ρ (p.1, p.2) ≤ objective ρ (p.1, u) at hm
      simpa only [objective_B] using hm) j
  rw [hc]
  ring

end SixBirdsQGGR.P560

end

end P2339_Segment_12
/- P2339 END 12 CoordinateStationarity -/

/- P2339 BEGIN 13 NormalizedFilterReturn source-sha256=6ab942e1960edc1a89c946493f95a270f0977d71615c280d3de72f2b05c3d920 -/
section P2339_Segment_13

/-! SOURCE ONLY. The actual coercive minimizer yields invertible filters and
a normalized native density with both marginals I2/2. No normal form is assumed. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open Matrix
namespace SixBirdsQGGR.P560
open P523 P539

def filtered (ρ : CMatrix Pair Pair) (p : Axis × Axis) : CMatrix Pair Pair :=
  sandwich ρ (rootFilter p.1) (rootFilter p.2)

def normalized (ρ : CMatrix Pair Pair) (p : Axis × Axis) : CMatrix Pair Pair :=
  (1 / objective ρ p : ℝ) • filtered ρ p

def coefficientA (ρ : CMatrix Pair Pair) (p : Axis × Axis) : ℝ :=
  halfTrace (reducedA ρ p.2) / chartScale p.1

def coefficientB (ρ : CMatrix Pair Pair) (p : Axis × Axis) : ℝ :=
  halfTrace (reducedB ρ p.1) / chartScale p.2

theorem minimum_marginalA (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (p : Axis × Axis) (hmin : ∀ q, objective ρ p ≤ objective ρ q) :
    partialTraceRight (filtered ρ p) = coefficientA ρ p • (1 : CMatrix Qubit Qubit) := by
  calc
    _ = rootFilter p.1 * reducedA ρ p.2 * (rootFilter p.1)ᴴ := by
      rw [filtered, pullthroughA, rootFilter_gram]
      rfl
    _ = rootFilter p.1 * (coefficientA ρ p • chart (negAxis p.1)) * (rootFilter p.1)ᴴ :=
      congrArg (fun M => rootFilter p.1 * M * (rootFilter p.1)ᴴ)
        (minimum_reducedA ρ hρ p hmin)
    _ = _ := by rw [Matrix.mul_smul, Matrix.smul_mul, rootFilter_inverse_chart]

theorem minimum_marginalB (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (p : Axis × Axis) (hmin : ∀ q, objective ρ p ≤ objective ρ q) :
    partialTraceLeft (filtered ρ p) = coefficientB ρ p • (1 : CMatrix Qubit Qubit) := by
  calc
    _ = rootFilter p.2 * reducedB ρ p.1 * (rootFilter p.2)ᴴ := by
      rw [filtered, pullthroughB, rootFilter_gram]
      rfl
    _ = rootFilter p.2 * (coefficientB ρ p • chart (negAxis p.2)) * (rootFilter p.2)ᴴ :=
      congrArg (fun M => rootFilter p.2 * M * (rootFilter p.2)ᴴ)
        (minimum_reducedB ρ hρ p hmin)
    _ = _ := by rw [Matrix.mul_smul, Matrix.smul_mul, rootFilter_inverse_chart]

theorem minimum_traceA (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (p : Axis × Axis) (hmin : ∀ q, objective ρ p ≤ objective ρ q) :
    Matrix.trace (filtered ρ p) = ((2 * coefficientA ρ p : ℝ) : ℂ) := by
  rw [← trace_partialTraceRight, minimum_marginalA ρ hρ p hmin, Matrix.trace_smul]
  norm_num [Matrix.trace, Fin.sum_univ_two, Complex.real_smul] <;> ring

theorem minimum_traceB (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (p : Axis × Axis) (hmin : ∀ q, objective ρ p ≤ objective ρ q) :
    Matrix.trace (filtered ρ p) = ((2 * coefficientB ρ p : ℝ) : ℂ) := by
  rw [← trace_partialTraceLeft, minimum_marginalB ρ hρ p hmin, Matrix.trace_smul]
  norm_num [Matrix.trace, Fin.sum_univ_two, Complex.real_smul] <;> ring

theorem minimum_objectiveA (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (p : Axis × Axis) (hmin : ∀ q, objective ρ p ≤ objective ρ q) :
    objective ρ p = 2 * coefficientA ρ p := by
  have h := congrArg Complex.re (minimum_traceA ρ hρ p hmin)
  simpa only [filtered, sandwich_trace_chart, objective, Complex.ofReal_re] using h

theorem minimum_objectiveB (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (p : Axis × Axis) (hmin : ∀ q, objective ρ p ≤ objective ρ q) :
    objective ρ p = 2 * coefficientB ρ p := by
  have h := congrArg Complex.re (minimum_traceB ρ hρ p hmin)
  simpa only [filtered, sandwich_trace_chart, objective, Complex.ofReal_re] using h

theorem normalized_positive (ρ : CMatrix Pair Pair) (hρ : ρ.PosDef) (p : Axis × Axis) :
    (normalized ρ p).PosSemidef :=
  (sandwich_positive ρ hρ.posSemidef (rootFilter p.1) (rootFilter p.2)).smul
    (div_nonneg (by norm_num) (objective_positive ρ hρ p).le)

theorem minimum_normalized_trace (ρ : CMatrix Pair Pair) (hρ : ρ.PosDef)
    (p : Axis × Axis) (hmin : ∀ q, objective ρ p ≤ objective ρ q) :
    Matrix.trace (normalized ρ p) = 1 := by
  have he := minimum_objectiveA ρ hρ.posSemidef p hmin
  have hn := ne_of_gt (objective_positive ρ hρ p)
  have hc : (1 / objective ρ p) * (2 * coefficientA ρ p) = (1 : ℝ) := by
    rw [← he]
    field_simp [hn]
  rw [normalized, Matrix.trace_smul, minimum_traceA ρ hρ.posSemidef p hmin]
  simpa only [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_one] using
    congrArg Complex.ofReal hc

theorem minimum_normalized_marginalA (ρ : CMatrix Pair Pair) (hρ : ρ.PosDef)
    (p : Axis × Axis) (hmin : ∀ q, objective ρ p ≤ objective ρ q) :
    partialTraceRight (normalized ρ p) = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit) := by
  rw [normalized, traceRight_smul, minimum_marginalA ρ hρ.posSemidef p hmin, smul_smul]
  congr 1
  have he := minimum_objectiveA ρ hρ.posSemidef p hmin
  field_simp [ne_of_gt (objective_positive ρ hρ p)] <;> linarith [he]

theorem minimum_normalized_marginalB (ρ : CMatrix Pair Pair) (hρ : ρ.PosDef)
    (p : Axis × Axis) (hmin : ∀ q, objective ρ p ≤ objective ρ q) :
    partialTraceLeft (normalized ρ p) = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit) := by
  rw [normalized, traceLeft_smul, minimum_marginalB ρ hρ.posSemidef p hmin, smul_smul]
  congr 1
  have he := minimum_objectiveB ρ hρ.posSemidef p hmin
  field_simp [ne_of_gt (objective_positive ρ hρ p)] <;> linarith [he]

/-- Actual existence over arbitrary native complex PD rho, even unnormalized.
The global minimizer is obtained from the previously constructed coercive return. -/
theorem exists_normalized_lmm_filters (ρ : CMatrix Pair Pair) (hρ : ρ.PosDef) :
    ∃ p : Axis × Axis,
      IsUnit (rootFilter p.1) ∧ IsUnit (rootFilter p.2) ∧ 0 < objective ρ p ∧
      (normalized ρ p).PosSemidef ∧ Matrix.trace (normalized ρ p) = 1 ∧
      partialTraceRight (normalized ρ p) = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit) ∧
      partialTraceLeft (normalized ρ p) = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit) := by
  obtain ⟨p, hmin⟩ := exists_global_chart_minimum ρ hρ
  exact ⟨p, rootFilter_isUnit _, rootFilter_isUnit _, objective_positive ρ hρ p,
    normalized_positive ρ hρ p, minimum_normalized_trace ρ hρ p hmin,
    minimum_normalized_marginalA ρ hρ p hmin, minimum_normalized_marginalB ρ hρ p hmin⟩

theorem exists_lmm_density (ρ : CMatrix Pair Pair) (hρ : ρ.PosDef) :
    ∃ p : Axis × Axis, ∃ ν : Density Pair,
      ν.matrix = normalized ρ p ∧ IsUnit (rootFilter p.1) ∧ IsUnit (rootFilter p.2) ∧
      partialTraceRight ν.matrix = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit) ∧
      partialTraceLeft ν.matrix = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit) := by
  obtain ⟨p, hu, hv, hp, hpos, htrace, hA, hB⟩ := exists_normalized_lmm_filters ρ hρ
  exact ⟨p, ⟨normalized ρ p, hpos, htrace⟩, rfl, hu, hv, hA, hB⟩

end SixBirdsQGGR.P560

end

end P2339_Segment_13
/- P2339 END 13 NormalizedFilterReturn -/

/- P2339 BEGIN 14 FilterPPTCongruence source-sha256=70e9f2b81ae8c255dac57ec6239833ebbacdd1cd11543319e0c193ef8344818a -/
section P2339_Segment_14

/-! SOURCE ONLY. Necessary PPT preservation of the actual native local filter.
No separability criterion, inverse ensemble pullback or boundary return is used. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open Matrix
namespace SixBirdsQGGR.P560
open P523 P539

def conjugateLocal (B : CMatrix Qubit Qubit) : CMatrix Qubit Qubit :=
  fun i j => star (B i j)

theorem ptRight_smul (r : ℝ) (ρ : CMatrix Pair Pair) :
    ptRight (r • ρ) = r • ptRight ρ := rfl

/-- The right factor is entrywise conjugated, with the same native PT convention. -/
theorem ptRight_sandwich (ρ : CMatrix Pair Pair) (A B : CMatrix Qubit Qubit) :
    ptRight (sandwich ρ A B) = sandwich (ptRight ρ) A (conjugateLocal B) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [ptRight, sandwich, conjugateLocal, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply] <;> ring

theorem normalized_ppt (ρ : CMatrix Pair Pair) (hρ : ρ.PosDef)
    (hpt : (ptRight ρ).PosSemidef) (p : Axis × Axis) :
    (ptRight (normalized ρ p)).PosSemidef := by
  rw [normalized, ptRight_smul, filtered, ptRight_sandwich]
  exact (sandwich_positive (ptRight ρ) hpt (rootFilter p.1)
    (conjugateLocal (rootFilter p.2))).smul
      (div_nonneg (by norm_num) (objective_positive ρ hρ p).le)

theorem exists_lmm_ppt_density (ρ : CMatrix Pair Pair) (hρ : ρ.PosDef)
    (hpt : (ptRight ρ).PosSemidef) :
    ∃ p : Axis × Axis, ∃ ν : Density Pair,
      ν.matrix = normalized ρ p ∧ IsUnit (rootFilter p.1) ∧ IsUnit (rootFilter p.2) ∧
      partialTraceRight ν.matrix = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit) ∧
      partialTraceLeft ν.matrix = (1 / 2 : ℝ) • (1 : CMatrix Qubit Qubit) ∧
      (ptRight ν.matrix).PosSemidef := by
  obtain ⟨p, ν, he, hu, hv, hA, hB⟩ := exists_lmm_density ρ hρ
  refine ⟨p, ν, he, hu, hv, hA, hB, ?_⟩
  rw [he]
  exact normalized_ppt ρ hρ hpt p

theorem filtered_origin (ρ : CMatrix Pair Pair) : filtered ρ (0, 0) = ρ := by
  simp [filtered, sandwich, rootFilter_zero, Matrix.one_kronecker_one]

theorem normalized_identity_origin :
    normalized (1 : CMatrix Pair Pair) (0, 0) = (1 / 4 : ℝ) • (1 : CMatrix Pair Pair) := by
  rw [normalized, filtered_origin, objective_origin]
  norm_num [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem normalized_zero (p : Axis × Axis) : normalized (0 : CMatrix Pair Pair) p = 0 := by
  simp [normalized, filtered, sandwich, objective]

end SixBirdsQGGR.P560

end

end P2339_Segment_14
/- P2339 END 14 FilterPPTCongruence -/

/- P2339 BEGIN 15 FiniteTenCompactness source-sha256=1ee204c2a3f28a9189a19cb6cc053ef0d429d91b4aecead28cb092c470c931e7 -/
section P2339_Segment_15

/-! P533 SOURCE ONLY. Compact image of literal fixed-ten pure-product data.
No separable-set closure, PPT criterion, filter theorem or reconstruction is an
input. The topology is the ordinary finite complex matrix topology.
-/
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder Kronecker
open Matrix
namespace SixBirdsQGGR.P533
open P523

abbrev LocalEuclidean := EuclideanSpace ℂ Qubit
abbrev WeightSimplex := ↥(stdSimplex ℝ (Fin 10))
abbrev UnitSpinor := ↥(Metric.sphere (0 : LocalEuclidean) 1)
abbrev PreparationParameters := WeightSimplex × ((Fin 10 → UnitSpinor) × (Fin 10 → UnitSpinor))

theorem euclidean_normalization (v : LocalEuclidean) :
    (∑ j, v j * star (v j)) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.ofReal_pow] using
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v)

theorem normalization_iff_norm_one (v : LocalEuclidean) :
    (∑ j, v j * star (v j)) = 1 ↔ ‖v‖ = 1 := by
  rw [euclidean_normalization]
  constructor
  · intro h
    have hr : ‖v‖ ^ 2 = 1 := by
      simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h
    nlinarith [norm_nonneg v]
  · intro h
    rw [h]
    norm_num

theorem unitSpinor_normalized (v : UnitSpinor) :
    (∑ j, v.1 j * star (v.1 j)) = 1 := by
  apply (normalization_iff_norm_one v.1).mpr
  simpa only [Metric.mem_sphere, dist_zero_right] using v.2

def parameterEnsemble (p : PreparationParameters) : ProductEnsemble (Fin 10) where
  weight := p.1.1
  left := fun k j => (p.2.1 k).1 j
  right := fun k j => (p.2.2 k).1 j
  weight_nonneg := p.1.2.1
  weight_sum := p.1.2.2
  left_unit k := unitSpinor_normalized (p.2.1 k)
  right_unit k := unitSpinor_normalized (p.2.2 k)

def parameterMatrix (p : PreparationParameters) : CMatrix Pair Pair :=
  ∑ k : Fin 10, p.1.1 k •
    (projector (fun j => (p.2.1 k).1 j) ⊗ₖ projector (fun j => (p.2.2 k).1 j))

theorem parameterMatrix_eq_ensemble (p : PreparationParameters) :
    parameterMatrix p = (parameterEnsemble p).matrix := rfl

def parametersOfEnsemble (E : ProductEnsemble (Fin 10)) : PreparationParameters :=
  (⟨E.weight, E.weight_nonneg, E.weight_sum⟩,
    (fun k => ⟨WithLp.toLp 2 (E.left k), by
      apply Metric.mem_sphere.mpr
      rw [dist_zero_right]
      exact (normalization_iff_norm_one _).mp (E.left_unit k)⟩,
     fun k => ⟨WithLp.toLp 2 (E.right k), by
      apply Metric.mem_sphere.mpr
      rw [dist_zero_right]
      exact (normalization_iff_norm_one _).mp (E.right_unit k)⟩))

theorem parametersOfEnsemble_return (E : ProductEnsemble (Fin 10)) :
    parameterMatrix (parametersOfEnsemble E) = E.matrix := rfl

def TenTermSet : Set (CMatrix Pair Pair) := Set.range parameterMatrix

theorem mem_TenTermSet_iff (M : CMatrix Pair Pair) :
    M ∈ TenTermSet ↔ ∃ E : ProductEnsemble (Fin 10), E.matrix = M := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨parameterEnsemble p, (parameterMatrix_eq_ensemble p).symm⟩
  · rintro ⟨E, hE⟩
    exact ⟨parametersOfEnsemble E, (parametersOfEnsemble_return E).trans hE⟩

theorem preparationParameters_compact : IsCompact (Set.univ : Set PreparationParameters) := by
  letI : ProperSpace LocalEuclidean := FiniteDimensional.proper ℂ LocalEuclidean
  letI : CompactSpace WeightSimplex :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex (Fin 10))
  letI : CompactSpace UnitSpinor :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : LocalEuclidean) 1)
  exact isCompact_univ

theorem parameterMatrix_continuous : Continuous parameterMatrix := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [parameterMatrix, Matrix.sum_apply, Matrix.smul_apply, projector,
    Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, Pi.star_apply]
  refine continuous_finset_sum Finset.univ ?_
  intro k _
  have hw : Continuous (fun p : PreparationParameters => p.1.1 k) :=
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)
  have hl (a : Qubit) : Continuous (fun p : PreparationParameters => (p.2.1 k).1 a) :=
    (PiLp.continuous_apply 2 (fun _ : Qubit => ℂ) a).comp (continuous_subtype_val.comp
      ((continuous_apply k).comp (continuous_fst.comp continuous_snd)))
  have hr (a : Qubit) : Continuous (fun p : PreparationParameters => (p.2.2 k).1 a) :=
    (PiLp.continuous_apply 2 (fun _ : Qubit => ℂ) a).comp (continuous_subtype_val.comp
      ((continuous_apply k).comp (continuous_snd.comp continuous_snd)))
  exact hw.smul (((hl i.1).mul (hl j.1).star).mul ((hr i.2).mul (hr j.2).star))

theorem TenTermSet_compact : IsCompact TenTermSet := by
  simpa only [Set.image_univ, TenTermSet] using
    preparationParameters_compact.image parameterMatrix_continuous

theorem TenTermSet_closed : IsClosed TenTermSet := TenTermSet_compact.isClosed

theorem TenTermSet_trace_one (M : CMatrix Pair Pair) (hM : M ∈ TenTermSet) :
    Matrix.trace M = 1 := by
  obtain ⟨E, rfl⟩ := (mem_TenTermSet_iff M).mp hM
  exact E.trace_one

theorem TenTermSet_positive (M : CMatrix Pair Pair) (hM : M ∈ TenTermSet) :
    M.PosSemidef := by
  obtain ⟨E, rfl⟩ := (mem_TenTermSet_iff M).mp hM
  exact E.positive

theorem TenTermSet_ppt (M : CMatrix Pair Pair) (hM : M ∈ TenTermSet) :
    (ptRight M).PosSemidef := by
  obtain ⟨E, rfl⟩ := (mem_TenTermSet_iff M).mp hM
  exact E.ppt

end SixBirdsQGGR.P533

end

end P2339_Segment_15
/- P2339 END 15 FiniteTenCompactness -/

/- P2339 BEGIN 16 FiniteTenBoundary source-sha256=9091d8fd54c49b5c3b22e327b6eddcb387d3ef118f737d82a1048215c8243807 -/
section P2339_Segment_16

/-! P533 SOURCE ONLY. Analytic regularization limit in the same complex matrix
topology, followed by the constructed fixed-ten closed-image return.
No filter existence theorem, PPT sufficiency, closure hypothesis or limit
convergence is supplied as a field/premise.
-/
noncomputable section
open scoped BigOperators Topology ComplexOrder Kronecker
open Matrix Filter
namespace SixBirdsQGGR.P533
open P523

def regularize (M : CMatrix Pair Pair) (ε : ℝ) : CMatrix Pair Pair :=
  (1 / (1 + 4 * ε) : ℝ) • (M + ε • (1 : CMatrix Pair Pair))

def epsilonSequence (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem epsilonSequence_positive (n : ℕ) : 0 < epsilonSequence n := by
  unfold epsilonSequence
  positivity

theorem epsilonSequence_tendsto : Tendsto epsilonSequence atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem regularize_zero (M : CMatrix Pair Pair) : regularize M 0 = M := by
  simp [regularize]

theorem regularize_continuousAt_zero (M : CMatrix Pair Pair) :
    ContinuousAt (regularize M) 0 := by
  have hs : ContinuousAt (fun ε : ℝ => (1 : ℝ) / (1 + 4 * ε)) 0 :=
    continuousAt_const.div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by norm_num)
  have hm : ContinuousAt (fun ε : ℝ => M + ε • (1 : CMatrix Pair Pair)) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  exact hs.smul hm

theorem regularization_tendsto (M : CMatrix Pair Pair) :
    Tendsto (fun n : ℕ => regularize M (epsilonSequence n)) atTop (𝓝 M) := by
  have h := (regularize_continuousAt_zero M).tendsto.comp epsilonSequence_tendsto
  simpa only [Function.comp_def, regularize_zero] using h

/-- Boundary return is proved from the actual regularization formula and the
previously constructed compact image. No positivity/rank restriction on M is
needed for this topological implication. -/
theorem regularization_boundary_mem (M : CMatrix Pair Pair)
    (h : ∀ ε : ℝ, 0 < ε → regularize M ε ∈ TenTermSet) : M ∈ TenTermSet := by
  exact TenTermSet_closed.mem_of_tendsto (regularization_tendsto M)
    (Filter.Eventually.of_forall fun n => h (epsilonSequence n) (epsilonSequence_positive n))

theorem regularization_boundary_ten_terms (M : CMatrix Pair Pair)
    (h : ∀ ε : ℝ, 0 < ε → ∃ E : ProductEnsemble (Fin 10), E.matrix = regularize M ε) :
    ∃ E : ProductEnsemble (Fin 10), E.matrix = M := by
  apply (mem_TenTermSet_iff M).mp
  apply regularization_boundary_mem M
  intro ε hε
  exact (mem_TenTermSet_iff (regularize M ε)).mpr (h ε hε)

theorem regularization_boundary_finiteSeparable (M : CMatrix Pair Pair)
    (h : ∀ ε : ℝ, 0 < ε → ∃ E : ProductEnsemble (Fin 10), E.matrix = regularize M ε) :
    FiniteSeparable M := by
  obtain ⟨E, hE⟩ := regularization_boundary_ten_terms M h
  exact ⟨10, E, hE⟩

end SixBirdsQGGR.P533

end

end P2339_Segment_16
/- P2339 END 16 FiniteTenBoundary -/

/- P2339 BEGIN 17 FiniteTenControls source-sha256=756fadd3298b2ffb31d0c85617b18d70a89adb94fc71f26e27fd91507c3269d1 -/
section P2339_Segment_17

/-! P533 SOURCE ONLY exact controls. Zero matrix is excluded by trace; pure
computational products are actual boundary members with nine zero weights.
These are theorem candidates, not reported executed numerical/model checks.
-/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
open Matrix
namespace SixBirdsQGGR.P533
open P523

def basisEnsemble (a b : Qubit) : ProductEnsemble (Fin 10) where
  weight k := if k = 0 then 1 else 0
  left _ := basisVector a
  right _ := basisVector b
  weight_nonneg := by intro k; split_ifs <;> norm_num
  weight_sum := by simp
  left_unit _ := basisVector_unit a
  right_unit _ := basisVector_unit b

def basisProduct (a b : Qubit) : CMatrix Pair Pair :=
  projector (basisVector a) ⊗ₖ projector (basisVector b)

theorem basisEnsemble_return (a b : Qubit) : (basisEnsemble a b).matrix = basisProduct a b := by
  simp [ProductEnsemble.matrix, basisEnsemble, basisProduct, ite_smul]

theorem basisProduct_mem (a b : Qubit) : basisProduct a b ∈ TenTermSet := by
  exact (mem_TenTermSet_iff _).mpr ⟨basisEnsemble a b, basisEnsemble_return a b⟩

theorem TenTermSet_nonempty : TenTermSet.Nonempty := ⟨basisProduct 0 0, basisProduct_mem 0 0⟩

theorem zero_not_mem : (0 : CMatrix Pair Pair) ∉ TenTermSet := by
  intro h
  have ht := TenTermSet_trace_one 0 h
  norm_num at ht

theorem basisProduct_zero_not_posDef : ¬ (basisProduct 0 0).PosDef := by
  intro h
  have hd := h.diag_pos (i := ((1 : Qubit), (1 : Qubit)))
  norm_num [basisProduct, projector, basisVector, Matrix.kronecker_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply] at hd

end SixBirdsQGGR.P533

end

end P2339_Segment_17
/- P2339 END 17 FiniteTenControls -/

/- P2339 BEGIN 18 InverseImages source-sha256=e2c843849fa34373eca3f2b60a3369d0eb8f5efc0c44a8da29b7185ccc194197 -/
section P2339_Segment_18

/-! SOURCE ONLY. Native nonsingular inverse images and exact local normalization.
No weight, separability, pullback matrix return or nonzero image is assumed. -/
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder Kronecker MatrixOrder
open Matrix
namespace SixBirdsQGGR.P567
open P523 P560

def vectorLength (v : Qubit → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ Qubit)‖

def unitize (v : Qubit → ℂ) : Qubit → ℂ := fun j => (1 / vectorLength v : ℝ) • v j

def inverseImage (A : CMatrix Qubit Qubit) (v : Qubit → ℂ) : Qubit → ℂ := A⁻¹ *ᵥ v

theorem inverse_left (A : CMatrix Qubit Qubit) (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)

theorem inverse_right (A : CMatrix Qubit Qubit) (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)

theorem normalized_nonzero (v : Qubit → ℂ) (hv : ∑ j, v j * star (v j) = 1) : v ≠ 0 := by
  intro hz
  rw [hz] at hv
  simpa using hv

theorem inverseImage_nonzero (A : CMatrix Qubit Qubit) (hA : IsUnit A)
    (v : Qubit → ℂ) (hv : ∑ j, v j * star (v j) = 1) : inverseImage A v ≠ 0 := by
  intro hz
  have hback : A *ᵥ inverseImage A v = v := by
    rw [inverseImage, Matrix.mulVec_mulVec, inverse_right A hA, Matrix.one_mulVec]
  have h := congrArg (fun w => A *ᵥ w) hz
  change A *ᵥ inverseImage A v = A *ᵥ 0 at h
  rw [hback, Matrix.mulVec_zero] at h
  exact normalized_nonzero v hv h

theorem vectorLength_positive (v : Qubit → ℂ) (hv : v ≠ 0) : 0 < vectorLength v := by
  apply norm_pos_iff.mpr
  intro hz
  apply hv
  funext j
  exact congrArg (fun w : EuclideanSpace ℂ Qubit => w j) hz

theorem vectorLength_square (v : Qubit → ℂ) :
    (∑ j, v j * star (v j)) = ((vectorLength v ^ 2 : ℝ) : ℂ) := by
  simpa only [vectorLength, WithLp.ofLp_toLp] using
    P533.euclidean_normalization (WithLp.toLp 2 v)

theorem scaled_normalization (r : ℝ) (v : Qubit → ℂ) :
    (∑ j, (r • v j) * star (r • v j)) = r ^ 2 • (∑ j, v j * star (v j)) := by
  simp [Fin.sum_univ_two, Complex.real_smul, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_pow] <;> ring

theorem unitize_normalized (v : Qubit → ℂ) (hv : v ≠ 0) :
    ∑ j, unitize v j * star (unitize v j) = 1 := by
  have hn := ne_of_gt (vectorLength_positive v hv)
  have hr : (1 / vectorLength v) ^ 2 * vectorLength v ^ 2 = (1 : ℝ) := by
    field_simp [hn]
  simp only [unitize, scaled_normalization, vectorLength_square]
  simpa only [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_one] using
    congrArg Complex.ofReal hr

theorem unnormalize_projector (v : Qubit → ℂ) (hv : v ≠ 0) :
    vectorLength v ^ 2 • projector (unitize v) = projector v := by
  have hn : (vectorLength v : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (vectorLength_positive v hv)
  ext i j
  simp only [projector, unitize, Matrix.vecMulVec_apply, Matrix.smul_apply,
    Pi.star_apply, Complex.real_smul, StarMul.star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hn]
  rw [map_div₀, map_one, Complex.conj_ofReal]
  field_simp [hn] <;> ring

theorem projector_congruence (A : CMatrix Qubit Qubit) (v : Qubit → ℂ) :
    A * projector v * Aᴴ = projector (A *ᵥ v) := by
  rw [projector, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  rfl

theorem tensor_projector_congruence (A B : CMatrix Qubit Qubit) (u v : Qubit → ℂ) :
    sandwich (projector u ⊗ₖ projector v) A B =
      projector (A *ᵥ u) ⊗ₖ projector (B *ᵥ v) := by
  unfold sandwich
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, projector_congruence, projector_congruence]

theorem sandwich_smul (r : ℝ) (ρ : CMatrix Pair Pair) (A B : CMatrix Qubit Qubit) :
    sandwich (r • ρ) A B = r • sandwich ρ A B := by
  simp only [sandwich, Matrix.mul_smul, Matrix.smul_mul]

theorem sandwich_sum (M : Fin 10 → CMatrix Pair Pair) (A B : CMatrix Qubit Qubit) :
    sandwich (∑ k, M k) A B = ∑ k, sandwich (M k) A B := by
  simp only [sandwich, Finset.mul_sum, Finset.sum_mul]

theorem sandwich_compose (ρ : CMatrix Pair Pair) (A B C D : CMatrix Qubit Qubit) :
    sandwich (sandwich ρ A B) C D = sandwich ρ (C * A) (D * B) := by
  have hK : (C ⊗ₖ D) * (A ⊗ₖ B) = (C * A) ⊗ₖ (D * B) :=
    (Matrix.mul_kronecker_mul C A D B).symm
  unfold sandwich
  rw [← hK, Matrix.conjTranspose_mul]
  noncomm_ring

theorem inverse_sandwich (ρ : CMatrix Pair Pair) (A B : CMatrix Qubit Qubit)
    (hA : IsUnit A) (hB : IsUnit B) : sandwich (sandwich ρ A B) A⁻¹ B⁻¹ = ρ := by
  rw [sandwich_compose, inverse_left A hA, inverse_left B hB]
  simp [sandwich, Matrix.one_kronecker_one]

end SixBirdsQGGR.P567

end

end P2339_Segment_18
/- P2339 END 18 InverseImages -/

/- P2339 BEGIN 19 InverseEnsemble source-sha256=c4eac0a104e8f2875e2b2fa55877a9e75cfb3c0b697c319c36b3599c7133da26 -/
section P2339_Segment_19

/-! SOURCE ONLY. Fixed-ten inverse-filter construction. The weight sum and
same-rho matrix return are derived before the native ensemble is constructed. -/
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder Kronecker MatrixOrder
open Matrix
namespace SixBirdsQGGR.P567
open P523 P560

def pullLeft (A : CMatrix Qubit Qubit) (E : ProductEnsemble (Fin 10)) : Fin 10 → Qubit → ℂ :=
  fun k => unitize (inverseImage A (E.left k))

def pullRight (B : CMatrix Qubit Qubit) (E : ProductEnsemble (Fin 10)) : Fin 10 → Qubit → ℂ :=
  fun k => unitize (inverseImage B (E.right k))

def pullWeight (c : ℝ) (A B : CMatrix Qubit Qubit) (E : ProductEnsemble (Fin 10)) : Fin 10 → ℝ :=
  fun k => c * E.weight k * vectorLength (inverseImage A (E.left k)) ^ 2 *
    vectorLength (inverseImage B (E.right k)) ^ 2

def pullMatrix (c : ℝ) (A B : CMatrix Qubit Qubit) (E : ProductEnsemble (Fin 10)) : CMatrix Pair Pair :=
  ∑ k, pullWeight c A B E k • (projector (pullLeft A E k) ⊗ₖ projector (pullRight B E k))

/-- No positive-weight restriction: every label has a strictly positive inverse-image norm. -/
theorem pullLeft_length_positive (A : CMatrix Qubit Qubit) (hA : IsUnit A)
    (E : ProductEnsemble (Fin 10)) (k : Fin 10) :
    0 < vectorLength (inverseImage A (E.left k)) :=
  vectorLength_positive _ (inverseImage_nonzero A hA _ (E.left_unit k))

theorem pullRight_length_positive (B : CMatrix Qubit Qubit) (hB : IsUnit B)
    (E : ProductEnsemble (Fin 10)) (k : Fin 10) :
    0 < vectorLength (inverseImage B (E.right k)) :=
  vectorLength_positive _ (inverseImage_nonzero B hB _ (E.right_unit k))

theorem pullLeft_normalized (A : CMatrix Qubit Qubit) (hA : IsUnit A)
    (E : ProductEnsemble (Fin 10)) (k : Fin 10) :
    ∑ j, pullLeft A E k j * star (pullLeft A E k j) = 1 :=
  unitize_normalized _ (inverseImage_nonzero A hA _ (E.left_unit k))

theorem pullRight_normalized (B : CMatrix Qubit Qubit) (hB : IsUnit B)
    (E : ProductEnsemble (Fin 10)) (k : Fin 10) :
    ∑ j, pullRight B E k j * star (pullRight B E k j) = 1 :=
  unitize_normalized _ (inverseImage_nonzero B hB _ (E.right_unit k))

theorem pullWeight_nonnegative (c : ℝ) (hc : 0 < c) (A B : CMatrix Qubit Qubit)
    (E : ProductEnsemble (Fin 10)) (k : Fin 10) : 0 ≤ pullWeight c A B E k :=
  mul_nonneg (mul_nonneg (mul_nonneg hc.le (E.weight_nonneg k)) (sq_nonneg _)) (sq_nonneg _)

theorem pull_term_return (c : ℝ) (A B : CMatrix Qubit Qubit) (hA : IsUnit A) (hB : IsUnit B)
    (E : ProductEnsemble (Fin 10)) (k : Fin 10) :
    pullWeight c A B E k • (projector (pullLeft A E k) ⊗ₖ projector (pullRight B E k)) =
      (c * E.weight k) • (projector (inverseImage A (E.left k)) ⊗ₖ
        projector (inverseImage B (E.right k))) := by
  calc
    _ = (c * E.weight k) •
        ((vectorLength (inverseImage A (E.left k)) ^ 2 • projector (pullLeft A E k)) ⊗ₖ
          (vectorLength (inverseImage B (E.right k)) ^ 2 • projector (pullRight B E k))) := by
      simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, pullWeight]
      congr 1
      ring
    _ = _ := by
      rw [pullLeft, pullRight, unnormalize_projector _ (inverseImage_nonzero A hA _ (E.left_unit k)),
        unnormalize_projector _ (inverseImage_nonzero B hB _ (E.right_unit k))]

theorem pullMatrix_congruence (c : ℝ) (A B : CMatrix Qubit Qubit)
    (hA : IsUnit A) (hB : IsUnit B) (E : ProductEnsemble (Fin 10)) :
    pullMatrix c A B E = c • sandwich E.matrix A⁻¹ B⁻¹ := by
  unfold pullMatrix
  simp_rw [pull_term_return c A B hA hB E]
  rw [ProductEnsemble.matrix, sandwich_sum]
  simp only [sandwich_smul, tensor_projector_congruence, Finset.smul_sum, smul_smul, inverseImage]

theorem pullMatrix_returns (ρ : CMatrix Pair Pair) (c : ℝ) (hc : 0 < c)
    (A B : CMatrix Qubit Qubit) (hA : IsUnit A) (hB : IsUnit B)
    (E : ProductEnsemble (Fin 10)) (hE : E.matrix = (1 / c : ℝ) • sandwich ρ A B) :
    pullMatrix c A B E = ρ := by
  rw [pullMatrix_congruence c A B hA hB E, hE, sandwich_smul, inverse_sandwich ρ A B hA hB,
    smul_smul, mul_one_div_cancel (ne_of_gt hc), one_smul]

theorem trace_pullMatrix (c : ℝ) (A B : CMatrix Qubit Qubit)
    (hA : IsUnit A) (hB : IsUnit B) (E : ProductEnsemble (Fin 10)) :
    Matrix.trace (pullMatrix c A B E) = ((∑ k, pullWeight c A B E k : ℝ) : ℂ) := by
  have hleft (k : Fin 10) : Matrix.trace (projector (pullLeft A E k)) = 1 := by
    simpa only [projector, Matrix.trace_vecMulVec, dotProduct] using pullLeft_normalized A hA E k
  have hright (k : Fin 10) : Matrix.trace (projector (pullRight B E k)) = 1 := by
    simpa only [projector, Matrix.trace_vecMulVec, dotProduct] using pullRight_normalized B hB E k
  simp only [pullMatrix, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker,
    hleft, hright, mul_one, Complex.real_smul]
  push_cast <;> rfl

/-- The weight sum is recovered from the already proved SAME-matrix return and ordinary trace1. -/
theorem pullWeight_sum (ρ : CMatrix Pair Pair) (htrace : Matrix.trace ρ = 1)
    (c : ℝ) (hc : 0 < c) (A B : CMatrix Qubit Qubit) (hA : IsUnit A) (hB : IsUnit B)
    (E : ProductEnsemble (Fin 10)) (hE : E.matrix = (1 / c : ℝ) • sandwich ρ A B) :
    ∑ k, pullWeight c A B E k = 1 := by
  have h : ((∑ k, pullWeight c A B E k : ℝ) : ℂ) = 1 := by
    rw [← trace_pullMatrix c A B hA hB E, pullMatrix_returns ρ c hc A B hA hB E hE, htrace]
  simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h

def pullEnsemble (ρ : CMatrix Pair Pair) (htrace : Matrix.trace ρ = 1)
    (c : ℝ) (hc : 0 < c) (A B : CMatrix Qubit Qubit) (hA : IsUnit A) (hB : IsUnit B)
    (E : ProductEnsemble (Fin 10)) (hE : E.matrix = (1 / c : ℝ) • sandwich ρ A B) :
    ProductEnsemble (Fin 10) where
  weight := pullWeight c A B E
  left := pullLeft A E
  right := pullRight B E
  weight_nonneg := pullWeight_nonnegative c hc A B E
  weight_sum := pullWeight_sum ρ htrace c hc A B hA hB E hE
  left_unit := pullLeft_normalized A hA E
  right_unit := pullRight_normalized B hB E

theorem pullEnsemble_returns (ρ : CMatrix Pair Pair) (htrace : Matrix.trace ρ = 1)
    (c : ℝ) (hc : 0 < c) (A B : CMatrix Qubit Qubit) (hA : IsUnit A) (hB : IsUnit B)
    (E : ProductEnsemble (Fin 10)) (hE : E.matrix = (1 / c : ℝ) • sandwich ρ A B) :
    (pullEnsemble ρ htrace c hc A B hA hB E hE).matrix = ρ :=
  pullMatrix_returns ρ c hc A B hA hB E hE

theorem inverse_filter_ten_terms (ρ : CMatrix Pair Pair) (htrace : Matrix.trace ρ = 1)
    (c : ℝ) (hc : 0 < c) (A B : CMatrix Qubit Qubit) (hA : IsUnit A) (hB : IsUnit B)
    (E : ProductEnsemble (Fin 10)) (hE : E.matrix = (1 / c : ℝ) • sandwich ρ A B) :
    ∃ F : ProductEnsemble (Fin 10), F.matrix = ρ :=
  ⟨pullEnsemble ρ htrace c hc A B hA hB E hE,
    pullEnsemble_returns ρ htrace c hc A B hA hB E hE⟩

end SixBirdsQGGR.P567

end

end P2339_Segment_19
/- P2339 END 19 InverseEnsemble -/

/- P2339 BEGIN 20 RegularizationReturn source-sha256=697bcf2f47ed07d77839aca94c12c562b8131cfa0bf473c8dbaca58509a131ec -/
section P2339_Segment_20

/-! SOURCE ONLY. Native positivity, ordinary trace1 and actual right-PT of
the original P533 positive-epsilon regularization. No ensemble family assumed. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open Matrix
namespace SixBirdsQGGR.P567
open P523 P533 P560

theorem regularize_denominator_positive (ε : ℝ) (hε : 0 < ε) : 0 < 1 + 4 * ε := by linarith

theorem regularize_posDef (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (ε : ℝ) (hε : 0 < ε) : (regularize ρ ε).PosDef := by
  have hI : (ε • (1 : CMatrix Pair Pair)).PosDef := Matrix.PosDef.one.smul hε
  exact (Matrix.PosDef.posSemidef_add hρ hI).smul
    (div_pos (by norm_num) (regularize_denominator_positive ε hε))

theorem regularize_trace_one (ρ : CMatrix Pair Pair) (htrace : Matrix.trace ρ = 1)
    (ε : ℝ) (hε : 0 < ε) : Matrix.trace (regularize ρ ε) = 1 := by
  have hd : (1 + 4 * ε : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (regularize_denominator_positive ε hε)
  rw [regularize, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, htrace]
  norm_num [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul] <;>
    field_simp [hd] <;> ring

theorem ptRight_add (M N : CMatrix Pair Pair) : ptRight (M + N) = ptRight M + ptRight N := rfl

theorem ptRight_one : ptRight (1 : CMatrix Pair Pair) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [ptRight, Matrix.one_apply]

theorem regularize_ppt (ρ : CMatrix Pair Pair) (hpt : (ptRight ρ).PosSemidef)
    (ε : ℝ) (hε : 0 < ε) : (ptRight (regularize ρ ε)).PosSemidef := by
  rw [regularize, ptRight_smul, ptRight_add, ptRight_smul, ptRight_one]
  exact (hpt.add (Matrix.PosSemidef.one.smul hε.le)).smul
    (div_nonneg (by norm_num) (regularize_denominator_positive ε hε).le)

end SixBirdsQGGR.P567

end

end P2339_Segment_20
/- P2339 END 20 RegularizationReturn -/

/- P2339 BEGIN 21 NativePPTComposition source-sha256=8f32db6681ce921761fd7aaf2ff96f56a14351631fac34365e98d1117ab3f545 -/
section P2339_Segment_21

/-! SOURCE ONLY. Exact native two-qubit PPT return assembled from actual
filter construction, actual LMM Fin10 theorem, inverse ensemble, and the proved
fixed-ten boundary. No Peres--Horodecki theorem or epsilon ensemble family is input. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open Matrix
namespace SixBirdsQGGR.P567
open P523 P533 P539 P560

theorem positiveDefinite_ppt_ten_terms (ρ : CMatrix Pair Pair) (hρ : ρ.PosDef)
    (htrace : Matrix.trace ρ = 1) (hpt : (ptRight ρ).PosSemidef) :
    ∃ E : ProductEnsemble (Fin 10), E.matrix = ρ := by
  obtain ⟨p, ν, he, hA, hB, hR, hL, hνpt⟩ := exists_lmm_ppt_density ρ hρ hpt
  obtain ⟨E, hE⟩ := P527.density_lmm_ppt_ten_terms ν hR hL hνpt
  apply inverse_filter_ten_terms ρ htrace (objective ρ p) (objective_positive ρ hρ p)
    (rootFilter p.1) (rootFilter p.2) hA hB E
  simpa only [normalized, filtered] using hE.trans he

/-- Every positive epsilon witness is actually constructed; singular/degenerate
native rho is covered by the separately proved exact fixed-ten boundary. -/
theorem ppt_ten_terms (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (htrace : Matrix.trace ρ = 1) (hpt : (ptRight ρ).PosSemidef) :
    ∃ E : ProductEnsemble (Fin 10), E.matrix = ρ := by
  apply regularization_boundary_ten_terms ρ
  intro ε hε
  exact positiveDefinite_ppt_ten_terms (regularize ρ ε) (regularize_posDef ρ hρ ε hε)
    (regularize_trace_one ρ htrace ε hε) (regularize_ppt ρ hpt ε hε)

theorem native_ppt_iff_ten_terms (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (htrace : Matrix.trace ρ = 1) :
    (ptRight ρ).PosSemidef ↔ ∃ E : ProductEnsemble (Fin 10), E.matrix = ρ := by
  constructor
  · exact ppt_ten_terms ρ hρ htrace
  · rintro ⟨E, rfl⟩
    exact E.ppt

theorem native_ppt_iff_finiteSeparable (ρ : CMatrix Pair Pair) (hρ : ρ.PosSemidef)
    (htrace : Matrix.trace ρ = 1) :
    (ptRight ρ).PosSemidef ↔ FiniteSeparable ρ := by
  constructor
  · intro hpt
    obtain ⟨E, hE⟩ := ppt_ten_terms ρ hρ htrace hpt
    exact ⟨10, E, hE⟩
  · exact finiteSeparable_ppt

theorem density_ppt_ten_terms (ρ : Density Pair) (hpt : (ptRight ρ.matrix).PosSemidef) :
    ∃ E : ProductEnsemble (Fin 10), E.matrix = ρ.matrix :=
  ppt_ten_terms ρ.matrix ρ.positive ρ.trace_one hpt

end SixBirdsQGGR.P567

end

end P2339_Segment_21
/- P2339 END 21 NativePPTComposition -/

/- P2339 BEGIN 22 FinFourPPT source-sha256=01a493aac8c85c6f4e1ed3be33af061323fc38e1ba6f830d39c5542f634a368a -/
section P2339_Segment_22

/-! SOURCE ONLY. Explicit canonical Pair↔Fin4 return, using the owning
TwoQubit.partialTranspose and the same ten native normalized product vectors. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open Matrix
namespace SixBirdsQGGR.P567
open P523

def flattenNative (M : CMatrix Pair Pair) : CMatrix (Fin 4) (Fin 4) :=
  M.submatrix (finProdFinEquiv (m := 2) (n := 2)).symm
    (finProdFinEquiv (m := 2) (n := 2)).symm

def pairNative (M : CMatrix (Fin 4) (Fin 4)) : CMatrix Pair Pair :=
  M.submatrix (finProdFinEquiv (m := 2) (n := 2))
    (finProdFinEquiv (m := 2) (n := 2))

theorem flatten_pairNative (M : CMatrix (Fin 4) (Fin 4)) : flattenNative (pairNative M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem pairNative_flatten (M : CMatrix Pair Pair) : pairNative (flattenNative M) = M := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl

theorem trace_pairNative (M : CMatrix (Fin 4) (Fin 4)) :
    Matrix.trace (pairNative M) = Matrix.trace M := by
  simpa only [pairNative, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply] using
    (Equiv.sum_comp (finProdFinEquiv (m := 2) (n := 2)) (fun i : Fin 4 => M i i))

theorem pt_pairNative (M : CMatrix (Fin 4) (Fin 4)) :
    ptRight (pairNative M) = pairNative (TwoQubit.partialTranspose M) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl

theorem finFour_ppt_ten_terms (M : CMatrix (Fin 4) (Fin 4)) (hM : M.PosSemidef)
    (htrace : Matrix.trace M = 1) (hpt : (TwoQubit.partialTranspose M).PosSemidef) :
    ∃ E : ProductEnsemble (Fin 10), flattenNative E.matrix = M := by
  have hp : (pairNative M).PosSemidef :=
    hM.submatrix (finProdFinEquiv (m := 2) (n := 2))
  have ht : Matrix.trace (pairNative M) = 1 := (trace_pairNative M).trans htrace
  have hq : (ptRight (pairNative M)).PosSemidef := by
    rw [pt_pairNative]
    exact hpt.submatrix (finProdFinEquiv (m := 2) (n := 2))
  obtain ⟨E, hE⟩ := ppt_ten_terms (pairNative M) hp ht hq
  exact ⟨E, by rw [hE, flatten_pairNative]⟩

theorem finFour_ppt_iff_ten_terms (M : CMatrix (Fin 4) (Fin 4)) (hM : M.PosSemidef)
    (htrace : Matrix.trace M = 1) :
    (TwoQubit.partialTranspose M).PosSemidef ↔
      ∃ E : ProductEnsemble (Fin 10), flattenNative E.matrix = M := by
  constructor
  · exact finFour_ppt_ten_terms M hM htrace
  · rintro ⟨E, rfl⟩
    change (TwoQubit.partialTranspose (E.matrix.submatrix
      (finProdFinEquiv (m := 2) (n := 2)).symm
      (finProdFinEquiv (m := 2) (n := 2)).symm)).PosSemidef
    rw [ptRight_flat]
    exact E.ppt.submatrix (finProdFinEquiv (m := 2) (n := 2)).symm

end SixBirdsQGGR.P567

end

end P2339_Segment_22
/- P2339 END 22 FinFourPPT -/

/- P2339 BEGIN 23 PPT2x2 source-sha256=0ad10f830a8a378bda16c78891e393fa0696b5767e5dd58b4b5eeb4fc5dd6960 -/
section P2339_Segment_23

/-! P2311 SOURCE ONLY. Intended original owner:
SixBirdsQGGR.Mediation.PPT2x2. FinFourPPT is the exact P567 E002 Source
dependency, not an asserted accepted object. Root must first check/import its
complete coherent constructive dependency graph by an honest Source route.

The target predicate is the ORIGINAL Classification.SeparableMatrix on native
Fin2 x Fin2. Every complex PSD trace-one matrix, including singular states, is
covered. Flattening uses the actual TwoQubit.partialTranspose and canonical
00,01,10,11 basis. No PPT/SEP operation or higher-dimensional theorem follows.
No external PPT axiom, target-bearing record or closure premise is introduced.
-/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker MatrixOrder
namespace SixBirdsQGGR.Mediation.PPT2x2

abbrev Qubit := Fin 2
abbrev Pair := Qubit × Qubit

/-- Literal copying of primitive weights/kets/normalization proofs; the output
matrix and separability proposition are never fields of this conversion. -/
def toOwnerEnsemble {I : Type*} [Fintype I] (E : P523.ProductEnsemble I) :
    Classification.PureProductEnsemble Qubit Qubit I where
  weight := E.weight
  left := E.left
  right := E.right
  weight_nonneg := E.weight_nonneg
  weight_sum := E.weight_sum
  left_unit := E.left_unit
  right_unit := E.right_unit

def fromOwnerEnsemble {I : Type*} [Fintype I]
    (E : Classification.PureProductEnsemble Qubit Qubit I) : P523.ProductEnsemble I where
  weight := E.weight
  left := E.left
  right := E.right
  weight_nonneg := E.weight_nonneg
  weight_sum := E.weight_sum
  left_unit := E.left_unit
  right_unit := E.right_unit

theorem from_to_ensemble {I : Type*} [Fintype I] (E : P523.ProductEnsemble I) :
    fromOwnerEnsemble (toOwnerEnsemble E)=E := by cases E; rfl

theorem to_from_ensemble {I : Type*} [Fintype I]
    (E : Classification.PureProductEnsemble Qubit Qubit I) :
    toOwnerEnsemble (fromOwnerEnsemble E)=E := by cases E; rfl

theorem to_owner_matrix {I : Type*} [Fintype I] (E : P523.ProductEnsemble I) :
    (toOwnerEnsemble E).matrix=E.matrix := rfl

theorem from_owner_matrix {I : Type*} [Fintype I]
    (E : Classification.PureProductEnsemble Qubit Qubit I) :
    (fromOwnerEnsemble E).matrix=E.matrix := rfl

/-- The local factors are ACTUAL repository densities constructed from the
original normalized complex kets, including labels whose weight is zero. -/
def leftDensity {I : Type*} [Fintype I] (E : P523.ProductEnsemble I) (i : I) :
    Density Qubit := Density.pure (E.left i) (E.left_unit i)

def rightDensity {I : Type*} [Fintype I] (E : P523.ProductEnsemble I) (i : I) :
    Density Qubit := Density.pure (E.right i) (E.right_unit i)

theorem left_density_matrix {I : Type*} [Fintype I] (E : P523.ProductEnsemble I) (i : I) :
    (leftDensity E i).matrix=P523.projector (E.left i) := rfl

theorem right_density_matrix {I : Type*} [Fintype I] (E : P523.ProductEnsemble I) (i : I) :
    (rightDensity E i).matrix=P523.projector (E.right i) := rfl

theorem ensemble_density_return {I : Type*} [Fintype I] (E : P523.ProductEnsemble I) :
    E.matrix=∑ i,E.weight i • ((leftDensity E i).matrix ⊗ₖ (rightDensity E i).matrix) := rfl

theorem finite_separable_iff_owner_pure (R : CMatrix Pair Pair) :
    P523.FiniteSeparable R ↔ Classification.PureFiniteSeparable R := by
  constructor
  · rintro ⟨n,E,hE⟩
    exact ⟨n,toOwnerEnsemble E,(to_owner_matrix E).trans hE⟩
  · rintro ⟨n,E,hE⟩
    exact ⟨n,fromOwnerEnsemble E,(from_owner_matrix E).trans hE⟩

/-- Explicit finite local-density return, with length10 and the SAME state.
The only input E here is the constructed primitive ket ensemble. -/
theorem ten_product_ensemble_owner_return (R : CMatrix Pair Pair)
    (E : P523.ProductEnsemble (Fin 10)) (hE : E.matrix=R) :
    ∃ (p : Fin 10 → ℝ) (α β : Fin 10 → Density Qubit),
      (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧
      R=∑ i,p i • ((α i).matrix ⊗ₖ (β i).matrix) := by
  exact ⟨E.weight,leftDensity E,rightDensity E,E.weight_nonneg,E.weight_sum,
    hE.symm.trans (ensemble_density_return E)⟩

theorem finite_separable_owner_return (R : CMatrix Pair Pair)
    (hR : P523.FiniteSeparable R) : Classification.SeparableMatrix R :=
  Classification.pureFiniteSeparable_separable R
    ((finite_separable_iff_owner_pure R).mp hR)

/-- These two native operations have exactly the same right-register roles. -/
theorem native_partialTranspose (R : CMatrix Pair Pair) :
    Classification.partialTranspose R=P523.ptRight R := rfl

/-- Arbitrary native two-qubit state, with no full-rank/real-entry/LMM premise. -/
theorem native_ppt_ten_local_densities (R : CMatrix Pair Pair)
    (hR : R.PosSemidef) (htrace : Matrix.trace R=1)
    (hpt : (Classification.partialTranspose R).PosSemidef) :
    ∃ (p : Fin 10 → ℝ) (α β : Fin 10 → Density Qubit),
      (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧
      R=∑ i,p i • ((α i).matrix ⊗ₖ (β i).matrix) := by
  have hp : (P523.ptRight R).PosSemidef := by
    simpa only [native_partialTranspose] using hpt
  obtain ⟨E,hE⟩ := P567.ppt_ten_terms R hR htrace hp
  exact ten_product_ensemble_owner_return R E hE

/-- Original-owner target: exact Classification finite convex separability. -/
theorem native_ppt_iff_separable (R : CMatrix Pair Pair)
    (hR : R.PosSemidef) (htrace : Matrix.trace R=1) :
    (Classification.partialTranspose R).PosSemidef ↔ Classification.SeparableMatrix R := by
  constructor
  · intro hpt
    obtain ⟨p,α,β,hp,hs,hr⟩ := native_ppt_ten_local_densities R hR htrace hpt
    exact ⟨10,p,α,β,hp,hs,hr⟩
  · exact Classification.separable_partialTranspose_positive R

theorem density_ppt_iff_separable (ρ : Density Pair) :
    (Classification.partialTranspose ρ.matrix).PosSemidef ↔
      Classification.SeparableMatrix ρ.matrix :=
  native_ppt_iff_separable ρ.matrix ρ.positive ρ.trace_one

/-- Actual basis convention: first factor is most significant. -/
theorem canonical_basis_order :
    TwoQubit.index 0 0=0 ∧ TwoQubit.index 0 1=1 ∧
    TwoQubit.index 1 0=2 ∧ TwoQubit.index 1 1=3 := ⟨rfl,rfl,rfl,rfl⟩

def flattenDensity (ρ : Density Pair) : Density (Fin 4) :=
  ρ.reindex (finProdFinEquiv (m := 2) (n := 2))

def pairDensity (ρ : Density (Fin 4)) : Density Pair :=
  ρ.reindex (finProdFinEquiv (m := 2) (n := 2)).symm

theorem flatten_density_matrix (ρ : Density Pair) :
    (flattenDensity ρ).matrix=P567.flattenNative ρ.matrix := rfl

theorem pair_density_matrix (ρ : Density (Fin 4)) :
    (pairDensity ρ).matrix=P567.pairNative ρ.matrix := rfl

theorem flatten_native_trace (R : CMatrix Pair Pair) :
    Matrix.trace (P567.flattenNative R)=Matrix.trace R := by
  have he := P567.trace_pairNative (P567.flattenNative R)
  rw [P567.pairNative_flatten] at he
  exact he.symm

theorem pair_native_positive_iff (M : CMatrix (Fin 4) (Fin 4)) :
    (P567.pairNative M).PosSemidef ↔ M.PosSemidef := by
  constructor
  · intro hM
    have h := hM.submatrix (finProdFinEquiv (m := 2) (n := 2)).symm
    change (P567.flattenNative (P567.pairNative M)).PosSemidef at h
    simpa only [P567.flatten_pairNative] using h
  · intro hM
    exact hM.submatrix (finProdFinEquiv (m := 2) (n := 2))

theorem flatten_partialTranspose (R : CMatrix Pair Pair) :
    TwoQubit.partialTranspose (P567.flattenNative R)=
      P567.flattenNative (Classification.partialTranspose R) :=
  P523.ptRight_flat R

theorem pair_partialTranspose (M : CMatrix (Fin 4) (Fin 4)) :
    Classification.partialTranspose (P567.pairNative M)=
      P567.pairNative (TwoQubit.partialTranspose M) :=
  P567.pt_pairNative M

/-- Flat predicate is just the exact original predicate under the proved basis
identification. The next iff also exposes its literal flattened convex form. -/
def FlatSeparableMatrix (M : CMatrix (Fin 4) (Fin 4)) : Prop :=
  Classification.SeparableMatrix (P567.pairNative M)

theorem flat_separable_iff_convex (M : CMatrix (Fin 4) (Fin 4)) :
    FlatSeparableMatrix M ↔
      ∃ (n : ℕ) (p : Fin n → ℝ) (α β : Fin n → Density Qubit),
        (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧
        M=∑ i,p i • P567.flattenNative ((α i).matrix ⊗ₖ (β i).matrix) := by
  constructor
  · rintro ⟨n,p,α,β,hp,hs,hr⟩
    refine ⟨n,p,α,β,hp,hs,?_⟩
    have he := congrArg P567.flattenNative hr
    rw [P567.flatten_pairNative] at he
    exact he.trans (by
      ext a b
      simp [P567.flattenNative,Matrix.sum_apply,Matrix.smul_apply])
  · rintro ⟨n,p,α,β,hp,hs,hr⟩
    refine ⟨n,p,α,β,hp,hs,?_⟩
    rw [hr]
    ext a b
    simp [P567.pairNative,P567.flattenNative,Matrix.sum_apply,Matrix.smul_apply]

/-- The actual flattened density is returned by ten local density products,
with precisely the same canonical first/second-register convention. -/
theorem finFour_ppt_ten_local_densities (M : CMatrix (Fin 4) (Fin 4))
    (hM : M.PosSemidef) (htrace : Matrix.trace M=1)
    (hpt : (TwoQubit.partialTranspose M).PosSemidef) :
    ∃ (p : Fin 10 → ℝ) (α β : Fin 10 → Density Qubit),
      (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧
      M=∑ i,p i • P567.flattenNative ((α i).matrix ⊗ₖ (β i).matrix) := by
  obtain ⟨E,hE⟩ := P567.finFour_ppt_ten_terms M hM htrace hpt
  refine ⟨E.weight,leftDensity E,rightDensity E,E.weight_nonneg,E.weight_sum,?_⟩
  rw [← hE]
  ext a b
  simp [ensemble_density_return E,P567.flattenNative,
    Matrix.sum_apply,Matrix.smul_apply]

theorem finFour_ppt_iff_separable (M : CMatrix (Fin 4) (Fin 4))
    (hM : M.PosSemidef) (htrace : Matrix.trace M=1) :
    (TwoQubit.partialTranspose M).PosSemidef ↔ FlatSeparableMatrix M := by
  have hp : (P567.pairNative M).PosSemidef := (pair_native_positive_iff M).mpr hM
  have ht : Matrix.trace (P567.pairNative M)=1 := (P567.trace_pairNative M).trans htrace
  rw [FlatSeparableMatrix,← native_ppt_iff_separable _ hp ht,pair_partialTranspose]
  exact (pair_native_positive_iff (TwoQubit.partialTranspose M)).symm

theorem finFour_density_ppt_iff_original_separable (ρ : Density (Fin 4)) :
    (TwoQubit.partialTranspose ρ.matrix).PosSemidef ↔
      Classification.SeparableMatrix (pairDensity ρ).matrix :=
  finFour_ppt_iff_separable ρ.matrix ρ.positive ρ.trace_one

end SixBirdsQGGR.Mediation.PPT2x2
end

end P2339_Segment_23
/- P2339 END 23 PPT2x2 -/

/- P2339 literal original-owner convenience requests; not a census. -/
section P2339_OwnerRequests

/- Source-only convenience requests. These have NOT run and do not replace
Root's actual complete declaration census, transitive TYPE+VALUE audit,
provider selection or independent review. -/
#check @SixBirdsQGGR.Mediation.PPT2x2.toOwnerEnsemble
#check @SixBirdsQGGR.Mediation.PPT2x2.fromOwnerEnsemble
#check @SixBirdsQGGR.Mediation.PPT2x2.from_to_ensemble
#check @SixBirdsQGGR.Mediation.PPT2x2.to_from_ensemble
#check @SixBirdsQGGR.Mediation.PPT2x2.to_owner_matrix
#check @SixBirdsQGGR.Mediation.PPT2x2.from_owner_matrix
#check @SixBirdsQGGR.Mediation.PPT2x2.ensemble_density_return
#check @SixBirdsQGGR.Mediation.PPT2x2.finite_separable_iff_owner_pure
#check @SixBirdsQGGR.Mediation.PPT2x2.ten_product_ensemble_owner_return
#check @SixBirdsQGGR.Mediation.PPT2x2.native_partialTranspose
#check @SixBirdsQGGR.Mediation.PPT2x2.native_ppt_ten_local_densities
#check @SixBirdsQGGR.Mediation.PPT2x2.native_ppt_iff_separable
#check @SixBirdsQGGR.Mediation.PPT2x2.density_ppt_iff_separable
#check @SixBirdsQGGR.Mediation.PPT2x2.canonical_basis_order
#check @SixBirdsQGGR.Mediation.PPT2x2.flatten_density_matrix
#check @SixBirdsQGGR.Mediation.PPT2x2.pair_density_matrix
#check @SixBirdsQGGR.Mediation.PPT2x2.flatten_native_trace
#check @SixBirdsQGGR.Mediation.PPT2x2.pair_native_positive_iff
#check @SixBirdsQGGR.Mediation.PPT2x2.flatten_partialTranspose
#check @SixBirdsQGGR.Mediation.PPT2x2.pair_partialTranspose
#check @SixBirdsQGGR.Mediation.PPT2x2.flat_separable_iff_convex
#check @SixBirdsQGGR.Mediation.PPT2x2.finFour_ppt_ten_local_densities
#check @SixBirdsQGGR.Mediation.PPT2x2.finFour_ppt_iff_separable
#check @SixBirdsQGGR.Mediation.PPT2x2.finFour_density_ppt_iff_original_separable
#print axioms SixBirdsQGGR.Mediation.PPT2x2.native_ppt_ten_local_densities
#print axioms SixBirdsQGGR.Mediation.PPT2x2.native_ppt_iff_separable
#print axioms SixBirdsQGGR.Mediation.PPT2x2.density_ppt_iff_separable
#print axioms SixBirdsQGGR.Mediation.PPT2x2.finFour_ppt_ten_local_densities
#print axioms SixBirdsQGGR.Mediation.PPT2x2.finFour_ppt_iff_separable
#print axioms SixBirdsQGGR.Mediation.PPT2x2.finFour_density_ppt_iff_original_separable

end P2339_OwnerRequests
