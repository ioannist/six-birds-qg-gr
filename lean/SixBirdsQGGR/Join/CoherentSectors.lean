import SixBirdsQGGR.Join.Strictness

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.CoherentSectors

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The source inputs: one normalized vector inside each declared orthogonal sector.
Isometry, states, pinching and return formulas are derived below. -/
structure SectorVectors (labels : ι → α) where
  matrix : CMatrix ι α
  supported : ∀ i a, labels i ≠ a → matrix i a = 0
  normalized : ∀ a, ∑ i, matrix i a * star (matrix i a) = 1

namespace SectorVectors
variable {labels : ι → α} (V : SectorVectors labels)

theorem isometry : IsEncoding V.matrix := by
  ext a b
  by_cases hab : a=b
  · subst b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using V.normalized a
  · change (∑ i, star (V.matrix i a)*V.matrix i b) = (1 : CMatrix α α) a b
    rw [Matrix.one_apply_ne hab]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hia : labels i=a
    · have hib : labels i ≠ b := fun h => hab (hia.symm.trans h)
      rw [V.supported i b hib, mul_zero]
    · rw [V.supported i a hia, star_zero, zero_mul]

theorem mul_entry {κ : Type*} (A : CMatrix α κ) (i : ι) (j : κ) :
    (V.matrix*A) i j = V.matrix i (labels i)*A (labels i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (labels i)]
  · intro a _ ha
    rw [V.supported i a (Ne.symm ha), zero_mul]
  · simp

theorem encode_entry (A : CMatrix α α) (i j : ι) :
    (V.matrix*A*V.matrix.conjTranspose) i j =
      V.matrix i (labels i)*A (labels i) (labels j)*star (V.matrix j (labels j)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (labels j)]
  · rw [V.mul_entry]
    rfl
  · intro a _ ha
    simp [Matrix.conjTranspose_apply, V.supported j a (Ne.symm ha)]
  · simp

theorem pinching_encode (A : CMatrix α α) :
    pinching labels (V.matrix*A*V.matrix.conjTranspose) =
      V.matrix*pinching (fun a : α => a) A*V.matrix.conjTranspose := by
  ext i j
  change (if labels i=labels j then _ else 0) = _
  rw [V.encode_entry, V.encode_entry]
  by_cases h : labels i=labels j <;> simp [pinching, Sbtq.recordPinch, h]

theorem trace_encoded_pair (A B : CMatrix α α) :
    Matrix.trace ((V.matrix*A*V.matrix.conjTranspose)*(V.matrix*B*V.matrix.conjTranspose)) =
      Matrix.trace (A*B) := by
  have hv : V.matrix.conjTranspose*V.matrix=1 := V.isometry
  have hc : V.matrix.conjTranspose*(V.matrix*B*V.matrix.conjTranspose)*V.matrix = B := by
    calc
      _ = (V.matrix.conjTranspose*V.matrix)*B*(V.matrix.conjTranspose*V.matrix) := by
        simp only [Matrix.mul_assoc]
      _ = B := by rw [hv]; simp
  rw [Matrix.trace_mul_comm, trace_encoded_pairing, hc, Matrix.trace_mul_comm]

end SectorVectors

def amplitude (p : α → ℝ) (a : α) : ℂ := (Real.sqrt (p a) : ℂ)

theorem amplitude_square (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (a : α) :
    amplitude p a * star (amplitude p a) = (p a : ℂ) := by
  simp only [amplitude, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (Real.mul_self_sqrt (hp a))

theorem amplitude_normalized (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1) :
    ∑ a, amplitude p a*star (amplitude p a) = 1 := by
  simp_rw [amplitude_square p hp]
  simpa only [← Complex.ofReal_sum, hs, Complex.ofReal_one]

def logicalPure (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1) : Density α :=
  Density.pure (amplitude p) (amplitude_normalized p hp hs)

def logicalDephased (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1) : Density α :=
  (logicalPure p hp hs).pinch (fun a => a)

theorem logicalDephased_matrix (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1) :
    (logicalDephased p hp hs).matrix = Matrix.diagonal (fun a => (p a : ℂ)) := by
  ext a b
  change (if a=b then amplitude p a*star (amplitude p b) else 0) = _
  by_cases h : a=b
  · subst b
    simpa only [if_true, Matrix.diagonal_apply_eq] using amplitude_square p hp a
  · simp [Matrix.diagonal_apply, h]

namespace SectorVectors
variable {labels : ι → α} (V : SectorVectors labels)

def coherent (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1) : Density ι :=
  (logicalPure p hp hs).encode V.matrix V.isometry

def dephased (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1) : Density ι :=
  (logicalDephased p hp hs).encode V.matrix V.isometry

def superposition (p : α → ℝ) : ι → ℂ := fun i => ∑ a, amplitude p a*V.matrix i a

/-- The encoded density is the source's pure coherent superposition, with every sector present. -/
theorem coherent_outer (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1) :
    (V.coherent p hp hs).matrix = Matrix.vecMulVec (V.superposition p) (star (V.superposition p)) := by
  change V.matrix*Matrix.vecMulVec (amplitude p) (star (amplitude p))*V.matrix.conjTranspose = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  ext i j
  simp [Matrix.vecMulVec, Matrix.mulVec, Matrix.vecMul, dotProduct, superposition,
    Matrix.conjTranspose_apply, mul_comm]

theorem pinching_coherent (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1) :
    pinching labels (V.coherent p hp hs).matrix = (V.dephased p hp hs).matrix :=
  V.pinching_encode (logicalPure p hp hs).matrix

theorem same_readout (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1) :
    pinching labels (V.coherent p hp hs).matrix = pinching labels (V.dephased p hp hs).matrix := by
  rw [← V.pinching_coherent p hp hs]
  exact (Sbtq.recordPinch_idem labels (V.coherent p hp hs).matrix).symm

/-- This is exactly the source's weighted mixture of the sector pure states. -/
theorem dephased_sum (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1) :
    (V.dephased p hp hs).matrix =
      ∑ a, (p a : ℂ) • Matrix.vecMulVec (fun i => V.matrix i a) (fun j => star (V.matrix j a)) := by
  change V.matrix*(logicalDephased p hp hs).matrix*V.matrix.conjTranspose = _
  rw [logicalDephased_matrix]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec, Matrix.of_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

def observable (a b : α) : CMatrix ι ι :=
  V.matrix*Strictness.exchange a b*V.matrix.conjTranspose

theorem observable_outer (a b : α) :
    V.observable a b =
      Matrix.vecMulVec (fun i => V.matrix i a) (fun j => star (V.matrix j b)) +
      Matrix.vecMulVec (fun i => V.matrix i b) (fun j => star (V.matrix j a)) := by
  change (V.matrix*(Matrix.single a b 1+Matrix.single b a 1))*V.matrix.conjTranspose = _
  rw [Matrix.mul_add, Matrix.add_mul]
  ext i j
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec,
    ite_and, eq_comm]

theorem observable_hermitian (a b : α) : (V.observable a b).IsHermitian := by
  change (V.matrix*Strictness.exchange a b*V.matrix.conjTranspose).conjTranspose =
    V.matrix*Strictness.exchange a b*V.matrix.conjTranspose
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (Strictness.exchange_hermitian (ι := α) a b)]
  exact (Matrix.mul_assoc V.matrix (Strictness.exchange a b) V.matrix.conjTranspose).symm

theorem canonical_complex_gap (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1)
    (a b : α) (hab : a ≠ b) :
    Matrix.trace ((V.coherent p hp hs).matrix*V.observable a b) -
      Matrix.trace ((V.dephased p hp hs).matrix*V.observable a b) =
        (2*Real.sqrt (p a*p b) : ℝ) := by
  change Matrix.trace ((V.matrix*(logicalPure p hp hs).matrix*V.matrix.conjTranspose)*
      (V.matrix*Strictness.exchange a b*V.matrix.conjTranspose)) -
    Matrix.trace ((V.matrix*(logicalDephased p hp hs).matrix*V.matrix.conjTranspose)*
      (V.matrix*Strictness.exchange a b*V.matrix.conjTranspose)) = _
  rw [V.trace_encoded_pair, V.trace_encoded_pair, logicalDephased_matrix]
  simp [Strictness.exchange, Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_single,
    logicalPure, Density.pure, Matrix.vecMulVec, amplitude, hab, Ne.symm hab,
    Complex.star_def, Real.sqrt_mul (hp a)]
  push_cast
  ring

theorem canonical_gap (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1)
    (a b : α) (hab : a ≠ b) :
    Strictness.expectation (V.observable a b) (V.coherent p hp hs) -
      Strictness.expectation (V.observable a b) (V.dephased p hp hs) =
        2*Real.sqrt (p a*p b) := by
  exact congrArg Complex.re (V.canonical_complex_gap p hp hs a b hab)

theorem canonical_gap_positive (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1)
    (a b : α) (hab : a ≠ b) (ha : 0 < p a) (hb : 0 < p b) :
    0 < Strictness.expectation (V.observable a b) (V.coherent p hp hs) -
      Strictness.expectation (V.observable a b) (V.dephased p hp hs) := by
  rw [V.canonical_gap p hp hs a b hab]
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos ha hb))

theorem canonical_observable_strict (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a=1)
    (a b : α) (hab : a ≠ b) (ha : 0 < p a) (hb : 0 < p b) :
    ¬ Strictness.Factors labels (V.observable a b) := by
  intro hf
  have he := Strictness.fiberConstant_of_factors labels _ hf
    (V.coherent p hp hs) (V.dephased p hp hs) (V.same_readout p hp hs)
  have hg := V.canonical_gap_positive p hp hs a b hab ha hb
  rw [he, sub_self] at hg
  exact (lt_irrefl 0 hg)

end SectorVectors
end SixBirdsQGGR.CoherentSectors
