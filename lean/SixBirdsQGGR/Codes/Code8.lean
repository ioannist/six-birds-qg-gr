import SixBirdsQGGR.Foundation.Quantum

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Code8

/-- Flatten physical sides as 6*left+right and logical indices as 4*g+2*a+b. -/
def firstRow : Fin 8 → Fin 36 := ![0, 1, 6, 7, 14, 16, 26, 28]
def secondRow : Fin 8 → Fin 36 := ![0, 1, 6, 7, 21, 23, 33, 35]

/-- The complete 36 by 8 edge-state encoding, retaining its algebraic coefficient. -/
def encoding (r : ℂ) : CMatrix (Fin 36) (Fin 8) := fun p j =>
  (if p = firstRow j then (if j.val < 4 then 1 else r) else 0) +
    (if p = secondRow j then (if j.val < 4 then 0 else r) else 0)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem encoding_isometry (r : ℂ) (hr : star r * r = (1 / 2 : ℂ)) :
    IsEncoding (encoding r) := by
  have hr' : (starRingEnd ℂ) r * r = (1 / 2 : ℂ) := hr
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, encoding,
    map_add, map_zero, add_mul, mul_add, Finset.sum_add_distrib,
    ite_mul, mul_ite, zero_mul, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  fin_cases i <;> fin_cases j <;>
    norm_num [firstRow, secondRow, Fin.ext_iff, hr']

def edgeCoefficient : ℂ := (Real.sqrt 2 : ℂ) / 2

theorem edgeCoefficient_norm : star edgeCoefficient * edgeCoefficient = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = (2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [edgeCoefficient, star_div₀, star_ofNat, Complex.star_def, Complex.conj_ofReal]
  linear_combination (1 / 4 : ℂ) * hs

theorem actual_encoding_isometry : IsEncoding (encoding edgeCoefficient) :=
  encoding_isometry _ edgeCoefficient_norm

/-- The specified code sends every density operator to a physical density operator. -/
def encodeDensity (ρ : Density (Fin 8)) : Density (Fin 36) :=
  ρ.encode (encoding edgeCoefficient) actual_encoding_isometry

def firstWeight (r : ℂ) (j : Fin 8) : ℂ := if j.val < 4 then 1 else r
def secondWeight (r : ℂ) (j : Fin 8) : ℂ := if j.val < 4 then 0 else r

/-- Sparse multiplication retains the two edge branches, without expanding a 36-term sum. -/
theorem mul_encoding {κ : Type*} (r : ℂ) (M : CMatrix κ (Fin 36)) (i : κ) (j : Fin 8) :
    (M * encoding r) i j =
      M i (firstRow j) * firstWeight r j + M i (secondRow j) * secondWeight r j := by
  simp [Matrix.mul_apply, encoding, firstWeight, secondWeight, mul_add, mul_ite,
    Finset.sum_add_distrib]

theorem encoding_adjoint_mul {κ : Type*} (r : ℂ) (M : CMatrix (Fin 36) κ)
    (i : Fin 8) (j : κ) :
    ((encoding r).conjTranspose * M) i j =
      star (firstWeight r i) * M (firstRow i) j +
        star (secondWeight r i) * M (secondRow i) j := by
  have h := congrArg star (mul_encoding r M.conjTranspose j i)
  have hleft : star ((M.conjTranspose * encoding r) j i) =
      ((encoding r).conjTranspose * M) i j := by
    change (M.conjTranspose * encoding r).conjTranspose i j = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hleft] at h
  simpa only [star_add, star_mul, Matrix.conjTranspose_apply, star_star] using h

theorem compression_entry (r : ℂ) (M : CMatrix (Fin 36) (Fin 36)) (i j : Fin 8) :
    ((encoding r).conjTranspose * M * encoding r) i j =
      star (firstWeight r i) *
        (M (firstRow i) (firstRow j) * firstWeight r j +
          M (firstRow i) (secondRow j) * secondWeight r j) +
      star (secondWeight r i) *
        (M (secondRow i) (firstRow j) * firstWeight r j +
          M (secondRow i) (secondRow j) * secondWeight r j) := by
  rw [Matrix.mul_assoc, encoding_adjoint_mul, mul_encoding, mul_encoding]

def bit (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩
def leftIndex (p : Fin 36) : Fin 6 := ⟨p.val / 6, by omega⟩
def rightIndex (p : Fin 36) : Fin 6 := ⟨p.val % 6, Nat.mod_lt _ (by decide)⟩

/-- On each physical side, sector 0 has basis a; sector 1 has basis (a,edge). -/
def physicalBlock (O : Fin 2 → CMatrix (Fin 2) (Fin 2)) : CMatrix (Fin 6) (Fin 6) :=
  fun i j =>
    if i.val < 2 ∧ j.val < 2 then O 0 (bit i.val) (bit j.val)
    else if 2 ≤ i.val ∧ 2 ≤ j.val ∧ i.val % 2 = j.val % 2 then
      O 1 (bit ((i.val - 2) / 2)) (bit ((j.val - 2) / 2)) else 0

/-- Tensor with the identity on the spectator side, in the declared flat indexing. -/
def liftLeft (M : CMatrix (Fin 6) (Fin 6)) : CMatrix (Fin 36) (Fin 36) :=
  fun p q => if rightIndex p = rightIndex q then M (leftIndex p) (leftIndex q) else 0

def liftRight (M : CMatrix (Fin 6) (Fin 6)) : CMatrix (Fin 36) (Fin 36) :=
  fun p q => if leftIndex p = leftIndex q then M (rightIndex p) (rightIndex q) else 0

/-- The left logical wedge is the direct sum of M₂ acting on a, with b a spectator. -/
def logicalLeft (O : Fin 2 → CMatrix (Fin 2) (Fin 2)) : CMatrix (Fin 8) (Fin 8) :=
  fun i j => if bit (i.val / 4) = bit (j.val / 4) ∧ bit i.val = bit j.val
    then O (bit (i.val / 4)) (bit (i.val / 2)) (bit (j.val / 2)) else 0

def logicalRight (O : Fin 2 → CMatrix (Fin 2) (Fin 2)) : CMatrix (Fin 8) (Fin 8) :=
  fun i j => if bit (i.val / 4) = bit (j.val / 4) ∧ bit (i.val / 2) = bit (j.val / 2)
    then O (bit (i.val / 4)) (bit i.val) (bit j.val) else 0

private theorem edge_contract_twice (r z : ℂ) (hr : star r * r = (1 / 2 : ℂ)) :
    (starRingEnd ℂ) r * z * r * 2 = z := by
  have hr' : (starRingEnd ℂ) r * r = (1 / 2 : ℂ) := hr
  calc
    _ = ((starRingEnd ℂ) r * r) * z * 2 := by ring
    _ = z := by rw [hr']; ring

set_option maxHeartbeats 1600000 in
theorem recovery_left (r : ℂ) (hr : star r * r = (1 / 2 : ℂ))
    (O : Fin 2 → CMatrix (Fin 2) (Fin 2)) :
    (encoding r).conjTranspose * liftLeft (physicalBlock O) * encoding r = logicalLeft O := by
  ext i j
  rw [compression_entry]
  fin_cases i <;> fin_cases j <;>
    norm_num [firstRow, secondRow, firstWeight, secondWeight, liftLeft, physicalBlock,
      logicalLeft, leftIndex, rightIndex, bit, Fin.ext_iff] <;>
    ring_nf <;> exact edge_contract_twice r _ hr

set_option maxHeartbeats 1600000 in
theorem recovery_right (r : ℂ) (hr : star r * r = (1 / 2 : ℂ))
    (O : Fin 2 → CMatrix (Fin 2) (Fin 2)) :
    (encoding r).conjTranspose * liftRight (physicalBlock O) * encoding r = logicalRight O := by
  ext i j
  rw [compression_entry]
  fin_cases i <;> fin_cases j <;>
    norm_num [firstRow, secondRow, firstWeight, secondWeight, liftRight, physicalBlock,
      logicalRight, leftIndex, rightIndex, bit, Fin.ext_iff] <;>
    ring_nf <;> exact edge_contract_twice r _ hr

theorem actual_recovery_left (O : Fin 2 → CMatrix (Fin 2) (Fin 2)) :
    (encoding edgeCoefficient).conjTranspose * liftLeft (physicalBlock O) *
      encoding edgeCoefficient = logicalLeft O := recovery_left _ edgeCoefficient_norm O

theorem actual_recovery_right (O : Fin 2 → CMatrix (Fin 2) (Fin 2)) :
    (encoding edgeCoefficient).conjTranspose * liftRight (physicalBlock O) *
      encoding edgeCoefficient = logicalRight O := recovery_right _ edgeCoefficient_norm O

/-- Every left wedge expectation is recovered, for every logical input matrix. -/
theorem expectation_recovery_left (O : Fin 2 → CMatrix (Fin 2) (Fin 2))
    (A : CMatrix (Fin 8) (Fin 8)) :
    Matrix.trace (liftLeft (physicalBlock O) *
      (encoding edgeCoefficient * A * (encoding edgeCoefficient).conjTranspose)) =
      Matrix.trace (logicalLeft O * A) := by
  rw [trace_encoded_pairing, actual_recovery_left]

theorem expectation_recovery_right (O : Fin 2 → CMatrix (Fin 2) (Fin 2))
    (A : CMatrix (Fin 8) (Fin 8)) :
    Matrix.trace (liftRight (physicalBlock O) *
      (encoding edgeCoefficient * A * (encoding edgeCoefficient).conjTranspose)) =
      Matrix.trace (logicalRight O * A) := by
  rw [trace_encoded_pairing, actual_recovery_right]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
/-- Strong recovery preserves the code range, for every operator family.
It is algebraic in the edge coefficient and does not require its normalization. -/
theorem intertwine_left (r : ℂ) (O : Fin 2 → CMatrix (Fin 2) (Fin 2)) :
    liftLeft (physicalBlock O)*encoding r=encoding r*logicalLeft O := by
  ext p j
  rw [mul_encoding]
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases j <;>
    simp only [logicalLeft, bit] <;>
    norm_num only [Fin.reduceFinMk, Fin.isValue, Fin.val_zero, Fin.val_one,
      Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, reduceCtorEq,
      ite_true, ite_false, mul_zero, add_zero, zero_add] <;>
    fin_cases p <;>
    simp [encoding, firstRow, secondRow,
      firstWeight, secondWeight, liftLeft, physicalBlock, logicalLeft,
      leftIndex, rightIndex, bit] <;> ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem intertwine_right (r : ℂ) (O : Fin 2 → CMatrix (Fin 2) (Fin 2)) :
    liftRight (physicalBlock O)*encoding r=encoding r*logicalRight O := by
  ext p j
  rw [mul_encoding]
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases j <;>
    simp only [logicalRight, bit] <;>
    norm_num only [Fin.reduceFinMk, Fin.isValue, Fin.val_zero, Fin.val_one,
      Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, reduceCtorEq,
      ite_true, ite_false, mul_zero, add_zero, zero_add] <;>
    fin_cases p <;>
    simp [encoding, firstRow, secondRow,
      firstWeight, secondWeight, liftRight, physicalBlock, logicalRight,
      leftIndex, rightIndex, bit] <;> ring

end SixBirdsQGGR.Code8
