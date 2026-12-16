import Mathlib

/-! Exact supplied-certificate soundness for rational affine rows over REAL
solutions. No certificate completeness or original graph-cell encoder is assumed.
All dimensions may be zero. Algorithms precede the noncomputable proof section. -/
namespace SixBirdsQGGR.Moves.Motzkin
open scoped BigOperators

structure Cell (n m k e : ℕ) where
  weakCoeffs : Fin m → Fin n → ℚ
  weakBounds : Fin m → ℚ
  strictCoeffs : Fin k → Fin n → ℚ
  strictBounds : Fin k → ℚ
  eqCoeffs : Fin e → Fin n → ℚ
  eqBounds : Fin e → ℚ

/-- Data only: equality multipliers have no sign restriction. -/
structure Multipliers (m k e : ℕ) where
  y : Fin m → ℚ
  z : Fin k → ℚ
  w : Fin e → ℚ

structure SlackWitness (n : ℕ) where
  point : Fin n → ℚ
  delta : ℚ

def rowValueQ {n : ℕ} (row point : Fin n → ℚ) : ℚ :=
  ∑ l, row l * point l

def balance {n m k e : ℕ} (C : Cell n m k e) (M : Multipliers m k e)
    (l : Fin n) : ℚ :=
  (∑ i, M.y i * C.weakCoeffs i l) +
    (∑ j, M.z j * C.strictCoeffs j l) + (∑ h, M.w h * C.eqCoeffs h l)

def boundary {n m k e : ℕ} (C : Cell n m k e) (M : Multipliers m k e) : ℚ :=
  (∑ i, M.y i * C.weakBounds i) +
    (∑ j, M.z j * C.strictBounds j) + (∑ h, M.w h * C.eqBounds h)

def strictMass {m k e : ℕ} (M : Multipliers m k e) : ℚ := ∑ j, M.z j

def CertificateCondition {n m k e : ℕ} (C : Cell n m k e)
    (M : Multipliers m k e) : Prop :=
  (∀ i, 0 ≤ M.y i) ∧ (∀ j, 0 ≤ M.z j) ∧
    (∀ l, balance C M l = 0) ∧ boundary C M ≤ 0 ∧
      (boundary C M < 0 ∨ 0 < strictMass M)

/-- Finite rational arithmetic only. This Bool never asks for real feasibility. -/
def certificateCheck {n m k e : ℕ} (C : Cell n m k e)
    (M : Multipliers m k e) : Bool :=
  decide ((∀ i, 0 ≤ M.y i) ∧ (∀ j, 0 ≤ M.z j) ∧
    (∀ l, balance C M l = 0) ∧ boundary C M ≤ 0 ∧
      (boundary C M < 0 ∨ 0 < strictMass M))

def WitnessCondition {n m k e : ℕ} (C : Cell n m k e)
    (q : SlackWitness n) : Prop :=
  0 < q.delta ∧ q.delta ≤ 1 ∧
    (∀ i, rowValueQ (C.weakCoeffs i) q.point ≤ C.weakBounds i) ∧
    (∀ j, rowValueQ (C.strictCoeffs j) q.point + q.delta ≤ C.strictBounds j) ∧
    (∀ h, rowValueQ (C.eqCoeffs h) q.point = C.eqBounds h)

def witnessCheck {n m k e : ℕ} (C : Cell n m k e)
    (q : SlackWitness n) : Bool :=
  decide (0 < q.delta ∧ q.delta ≤ 1 ∧
    (∀ i, rowValueQ (C.weakCoeffs i) q.point ≤ C.weakBounds i) ∧
    (∀ j, rowValueQ (C.strictCoeffs j) q.point + q.delta ≤ C.strictBounds j) ∧
    (∀ h, rowValueQ (C.eqCoeffs h) q.point = C.eqBounds h))

def zeroMultipliers (m k e : ℕ) : Multipliers m k e :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- 0 < x ≤ 1, witnessed by x=1/2 and common slack1/4. -/
def feasibleCell : Cell 1 1 1 0 where
  weakCoeffs := fun _ _ => 1
  weakBounds := fun _ => 1
  strictCoeffs := fun _ _ => -1
  strictBounds := fun _ => 0
  eqCoeffs := fun h => Fin.elim0 h
  eqBounds := fun h => Fin.elim0 h

def feasibleWitness : SlackWitness 1 := ⟨fun _ => 1/2, 1/4⟩
def zeroSlackWitness : SlackWitness 1 := ⟨fun _ => 1/2, 0⟩

/-- Empty variable space; the single equality is0=1. -/
def equalityCell : Cell 0 0 0 1 where
  weakCoeffs := fun h => Fin.elim0 h
  weakBounds := fun h => Fin.elim0 h
  strictCoeffs := fun h => Fin.elim0 h
  strictBounds := fun h => Fin.elim0 h
  eqCoeffs := fun _ l => Fin.elim0 l
  eqBounds := fun _ => 1

def equalityCertificate : Multipliers 0 0 1 :=
  ⟨fun h => Fin.elim0 h, fun h => Fin.elim0 h, fun _ => -1⟩

/-- Empty variable/weak/equality spaces; the single strict row is0<0. -/
def strictZeroCell : Cell 0 0 1 0 where
  weakCoeffs := fun h => Fin.elim0 h
  weakBounds := fun h => Fin.elim0 h
  strictCoeffs := fun _ l => Fin.elim0 l
  strictBounds := fun _ => 0
  eqCoeffs := fun h => Fin.elim0 h
  eqBounds := fun h => Fin.elim0 h

def strictCertificate : Multipliers 0 1 0 :=
  ⟨fun h => Fin.elim0 h, fun _ => 1, fun h => Fin.elim0 h⟩
def negativeStrictMutation : Multipliers 0 1 0 :=
  ⟨fun h => Fin.elim0 h, fun _ => -1, fun h => Fin.elim0 h⟩

/-- x≤0 and -x≤-1. Mutation keeps only the second multiplier: S<0
still holds, but the variable coefficient no longer cancels. -/
def weakCell : Cell 1 2 0 0 where
  weakCoeffs := fun i _ => ![1, -1] i
  weakBounds := ![0, -1]
  strictCoeffs := fun h => Fin.elim0 h
  strictBounds := fun h => Fin.elim0 h
  eqCoeffs := fun h => Fin.elim0 h
  eqBounds := fun h => Fin.elim0 h

def weakCertificate : Multipliers 2 0 0 :=
  ⟨![1,1], fun h => Fin.elim0 h, fun h => Fin.elim0 h⟩
def unbalancedMutation : Multipliers 2 0 0 :=
  ⟨![0,1], fun h => Fin.elim0 h, fun h => Fin.elim0 h⟩

/-- Entirely empty row and variable spaces: a feasible system, not an error. -/
def emptyCell : Cell 0 0 0 0 where
  weakCoeffs := fun h => Fin.elim0 h
  weakBounds := fun h => Fin.elim0 h
  strictCoeffs := fun h => Fin.elim0 h
  strictBounds := fun h => Fin.elim0 h
  eqCoeffs := fun h => Fin.elim0 h
  eqBounds := fun h => Fin.elim0 h

def emptyWitness : SlackWitness 0 := ⟨fun l => Fin.elim0 l, 1⟩

noncomputable section
variable {n m k e : ℕ}

def rowValue (row : Fin n → ℚ) (x : Fin n → ℝ) : ℝ :=
  ∑ l, (row l : ℝ) * x l

def RealSolution (C : Cell n m k e) (x : Fin n → ℝ) : Prop :=
  (∀ i, rowValue (C.weakCoeffs i) x ≤ (C.weakBounds i : ℝ)) ∧
    (∀ j, rowValue (C.strictCoeffs j) x < (C.strictBounds j : ℝ)) ∧
    (∀ h, rowValue (C.eqCoeffs h) x = (C.eqBounds h : ℝ))

theorem certificateCheck_iff (C : Cell n m k e) (M : Multipliers m k e) :
    certificateCheck C M = true ↔ CertificateCondition C M := by
  simp only [certificateCheck, CertificateCondition, decide_eq_true_eq]

theorem witnessCheck_iff (C : Cell n m k e) (q : SlackWitness n) :
    witnessCheck C q = true ↔ WitnessCondition C q := by
  simp only [witnessCheck, WitnessCondition, decide_eq_true_eq]

/-- Nonzero strict-row vector is exactly positive mass, provided its entries
are nonnegative. This includes k=0, where both sides are false. -/
theorem sum_pos_iff_ne_zero {k : ℕ} (z : Fin k → ℚ) (hz : ∀ j, 0 ≤ z j) :
    0 < ∑ j, z j ↔ z ≠ 0 := by
  constructor
  · intro hp hzero
    rw [hzero] at hp
    simpa using hp
  · intro hne
    by_contra hnot
    have hs : (∑ j, z j) = 0 :=
      le_antisymm (le_of_not_gt hnot) (Finset.sum_nonneg (fun j _ => hz j))
    apply hne
    funext j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hz i)).mp hs j (Finset.mem_univ j)

theorem strictMass_pos_iff (M : Multipliers m k e) (hz : ∀ j, 0 ≤ M.z j) :
    0 < strictMass M ↔ M.z ≠ 0 := by
  exact sum_pos_iff_ne_zero M.z hz

theorem strictMass_empty (M : Multipliers m 0 e) : strictMass M = 0 := by
  simp [strictMass]

theorem row_cast (row point : Fin n → ℚ) :
    rowValue row (fun l => (point l : ℝ)) = (rowValueQ row point : ℝ) := by
  simp only [rowValue, rowValueQ, Rat.cast_sum, Rat.cast_mul]

/-- Actual finite bilinear rearrangement; x remains arbitrary REAL. -/
theorem weighted_rowswap {r : ℕ} (C : Fin r → Fin n → ℚ)
    (u : Fin r → ℚ) (x : Fin n → ℝ) :
    (∑ i, (u i : ℝ) * rowValue (C i) x) =
      ∑ l, ((∑ i, u i * C i l : ℚ) : ℝ) * x l := by
  simp only [rowValue, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

theorem weighted_le {r : ℕ} (C : Fin r → Fin n → ℚ)
    (b u : Fin r → ℚ) (x : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hx : ∀ i, rowValue (C i) x ≤ (b i : ℝ)) :
    (∑ i, (u i : ℝ) * rowValue (C i) x) ≤ ((∑ i, u i * b i : ℚ) : ℝ) := by
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Rat.cast_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (Rat.cast_nonneg.mpr (hu i))

theorem weighted_lt {r : ℕ} (C : Fin r → Fin n → ℚ)
    (b u : Fin r → ℚ) (x : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hmass : 0 < ∑ i, u i) (hx : ∀ i, rowValue (C i) x < (b i : ℝ)) :
    (∑ i, (u i : ℝ) * rowValue (C i) x) < ((∑ i, u i * b i : ℚ) : ℝ) := by
  obtain ⟨j, hj, hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hu i)).mp hmass
  rw [Rat.cast_sum]
  apply Finset.sum_lt_sum
  · intro i _
    rw [Rat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hx i).le (Rat.cast_nonneg.mpr (hu i))
  · refine ⟨j, hj, ?_⟩
    rw [Rat.cast_mul]
    exact mul_lt_mul_of_pos_left (hx j) (Rat.cast_pos.mpr hpos)

theorem weighted_eq {r : ℕ} (C : Fin r → Fin n → ℚ)
    (b u : Fin r → ℚ) (x : Fin n → ℝ)
    (hx : ∀ i, rowValue (C i) x = (b i : ℝ)) :
    (∑ i, (u i : ℝ) * rowValue (C i) x) = ((∑ i, u i * b i : ℚ) : ℝ) := by
  simp only [Rat.cast_sum, Rat.cast_mul]
  exact Finset.sum_congr rfl (fun i _ => congrArg ((u i : ℝ) * ·) (hx i))

theorem weighted_lhs_zero (C : Cell n m k e) (M : Multipliers m k e)
    (hbal : ∀ l, balance C M l = 0) (x : Fin n → ℝ) :
    (∑ i, (M.y i : ℝ) * rowValue (C.weakCoeffs i) x) +
      (∑ j, (M.z j : ℝ) * rowValue (C.strictCoeffs j) x) +
      (∑ h, (M.w h : ℝ) * rowValue (C.eqCoeffs h) x) = 0 := by
  rw [weighted_rowswap, weighted_rowswap, weighted_rowswap]
  have hsum :
      (∑ l, ((∑ i, M.y i * C.weakCoeffs i l : ℚ) : ℝ) * x l) +
        (∑ l, ((∑ j, M.z j * C.strictCoeffs j l : ℚ) : ℝ) * x l) +
        (∑ l, ((∑ h, M.w h * C.eqCoeffs h l : ℚ) : ℝ) * x l) =
      ∑ l, (balance C M l : ℝ) * x l := by
    simp only [balance, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [hsum]
  have hz : ∀ l, (balance C M l : ℝ) = 0 := by
    intro l
    rw [hbal l, Rat.cast_zero]
  simp only [hz, zero_mul, Finset.sum_const_zero]

/-- Supplied rational certificates exclude EVERY real solution. Equality
multipliers are unrestricted; positivity is required only for y and z. -/
theorem certificate_sound (C : Cell n m k e) (M : Multipliers m k e)
    (h : CertificateCondition C M) : ¬ ∃ x : Fin n → ℝ, RealSolution C x := by
  rintro ⟨x, hx⟩
  rcases h with ⟨hy, hz, hbal, hS, hbranch⟩
  rcases hx with ⟨hxw, hxs, hxe⟩
  have hw := weighted_le C.weakCoeffs C.weakBounds M.y x hy hxw
  have hs := weighted_le C.strictCoeffs C.strictBounds M.z x hz (fun j => (hxs j).le)
  have he := weighted_eq C.eqCoeffs C.eqBounds M.w x hxe
  have hzero := weighted_lhs_zero C M hbal x
  have hSreal : (boundary C M : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hS
  have hboundary : (boundary C M : ℝ) =
      ((∑ i, M.y i * C.weakBounds i : ℚ) : ℝ) +
      ((∑ j, M.z j * C.strictBounds j : ℚ) : ℝ) +
      ((∑ h, M.w h * C.eqBounds h : ℚ) : ℝ) := by
    simp only [boundary, Rat.cast_add]
  rcases hbranch with hnegative | hmass
  · have hnegativeReal : (boundary C M : ℝ) < 0 := Rat.cast_lt_zero.mpr hnegative
    rw [hboundary] at hnegativeReal
    linarith
  · have hsStrict := weighted_lt C.strictCoeffs C.strictBounds M.z x hz hmass hxs
    rw [hboundary] at hSreal
    linarith

theorem checked_excludes_real_solution (C : Cell n m k e) (M : Multipliers m k e)
    (hcheck : certificateCheck C M = true) : ¬ ∃ x : Fin n → ℝ, RealSolution C x := by
  exact certificate_sound C M ((certificateCheck_iff C M).mp hcheck)

/-- A constructive finite lower bound, including the empty family. -/
theorem finite_positive_margin {k : ℕ} (g : Fin k → ℝ) (hg : ∀ j, 0 < g j) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧ ∀ j, delta ≤ g j := by
  classical
  have aux : ∀ s : Finset (Fin k),
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧ ∀ j ∈ s, delta ≤ g j := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, le_rfl, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨delta, hp, hb, hs⟩ := ih
      refine ⟨min delta (g j), lt_min_iff.mpr ⟨hp, hg j⟩,
        (min_le_left _ _).trans hb, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with hji | his
      · subst i
        exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs i his)
  obtain ⟨delta, hp, hb, hs⟩ := aux Finset.univ
  exact ⟨delta, hp, hb, fun j => hs j (Finset.mem_univ j)⟩

/-- Exact bounded slack at the SAME real point, with normalization delta≤1. -/
theorem strict_rows_iff_bounded_slack (C : Cell n m k e) (x : Fin n → ℝ) :
    (∀ j, rowValue (C.strictCoeffs j) x < (C.strictBounds j : ℝ)) ↔
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
        ∀ j, rowValue (C.strictCoeffs j) x + delta ≤ (C.strictBounds j : ℝ) := by
  constructor
  · intro hx
    have hg : ∀ j, 0 < (C.strictBounds j : ℝ) - rowValue (C.strictCoeffs j) x := by
      intro j
      exact sub_pos.mpr (hx j)
    obtain ⟨delta, hp, hb, hs⟩ := finite_positive_margin _ hg
    refine ⟨delta, hp, hb, ?_⟩
    intro j
    have hgap := hs j
    linarith
  · rintro ⟨delta, hp, _, hs⟩ j
    have hj := hs j
    linarith

theorem realSolution_iff_bounded_slack (C : Cell n m k e) (x : Fin n → ℝ) :
    RealSolution C x ↔
      (∀ i, rowValue (C.weakCoeffs i) x ≤ (C.weakBounds i : ℝ)) ∧
      (∀ h, rowValue (C.eqCoeffs h) x = (C.eqBounds h : ℝ)) ∧
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
        ∀ j, rowValue (C.strictCoeffs j) x + delta ≤ (C.strictBounds j : ℝ) := by
  constructor
  · rintro ⟨hw, hs, he⟩
    exact ⟨hw, he, (strict_rows_iff_bounded_slack C x).mp hs⟩
  · rintro ⟨hw, he, hs⟩
    exact ⟨hw, (strict_rows_iff_bounded_slack C x).mpr hs, he⟩

theorem bounded_slack_empty_strict (C : Cell n m 0 e) (x : Fin n → ℝ) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
      ∀ j, rowValue (C.strictCoeffs j) x + delta ≤ (C.strictBounds j : ℝ) := by
  refine ⟨1, by norm_num, le_rfl, ?_⟩
  intro j
  exact Fin.elim0 j

/-- A checked rational positive-slack point casts to a real feasible point.
There is deliberately no converse asserting rational-witness completeness. -/
theorem checked_witness_real_solution (C : Cell n m k e) (q : SlackWitness n)
    (hcheck : witnessCheck C q = true) :
    RealSolution C (fun l => (q.point l : ℝ)) := by
  rcases (witnessCheck_iff C q).mp hcheck with ⟨hp, _, hw, hs, he⟩
  have hpositive : (0 : ℝ) < (q.delta : ℝ) := Rat.cast_pos.mpr hp
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [row_cast]
    exact Rat.cast_le.mpr (hw i)
  · intro j
    have hslack : (rowValueQ (C.strictCoeffs j) q.point : ℝ) + (q.delta : ℝ) ≤
        (C.strictBounds j : ℝ) := by
      exact_mod_cast hs j
    rw [row_cast]
    linarith
  · intro h
    rw [row_cast]
    exact_mod_cast he h

theorem zero_multipliers_rejected (C : Cell n m k e) :
    certificateCheck C (zeroMultipliers m k e) = false := by
  simp [certificateCheck, zeroMultipliers, boundary, strictMass]

-- Ordinary kernel finite decision controls: none has been run in this packet.
theorem feasible_witness_accepted : witnessCheck feasibleCell feasibleWitness = true := by
  apply (witnessCheck_iff feasibleCell feasibleWitness).mpr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [feasibleWitness]
  · norm_num [feasibleWitness]
  · intro i
    fin_cases i
    norm_num [rowValueQ, feasibleCell, feasibleWitness, Fin.sum_univ_succ]
  · intro j
    fin_cases j
    norm_num [rowValueQ, feasibleCell, feasibleWitness, Fin.sum_univ_succ]
  · intro h
    exact Fin.elim0 h

theorem feasible_real_control :
    RealSolution feasibleCell (fun _ => ((1/2 : ℚ) : ℝ)) := by
  exact checked_witness_real_solution feasibleCell feasibleWitness feasible_witness_accepted

theorem zero_slack_rejected : witnessCheck feasibleCell zeroSlackWitness = false := by decide

theorem equality_certificate_accepted : certificateCheck equalityCell equalityCertificate = true := by
  apply (certificateCheck_iff equalityCell equalityCertificate).mpr
  refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro j
    exact Fin.elim0 j
  · intro l
    exact Fin.elim0 l
  · norm_num [boundary, equalityCell, equalityCertificate, Fin.sum_univ_succ]
  · norm_num [boundary, equalityCell, equalityCertificate, Fin.sum_univ_succ]

theorem inconsistent_equality_real_control :
    ¬ ∃ x : Fin 0 → ℝ, RealSolution equalityCell x := by
  exact checked_excludes_real_solution equalityCell equalityCertificate equality_certificate_accepted

theorem strict_only_certificate_accepted : certificateCheck strictZeroCell strictCertificate = true := by
  apply (certificateCheck_iff strictZeroCell strictCertificate).mpr
  refine ⟨?_, ?_, ?_, ?_, Or.inr ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro j
    fin_cases j
    norm_num [strictCertificate]
  · intro l
    exact Fin.elim0 l
  · norm_num [boundary, strictZeroCell, strictCertificate, Fin.sum_univ_succ]
  · norm_num [strictMass, strictCertificate, Fin.sum_univ_succ]

theorem strict_only_real_control : ¬ ∃ x : Fin 0 → ℝ, RealSolution strictZeroCell x := by
  exact checked_excludes_real_solution strictZeroCell strictCertificate strict_only_certificate_accepted

theorem zero_strict_mass_rejected : certificateCheck strictZeroCell (zeroMultipliers 0 1 0) = false := by
  exact zero_multipliers_rejected strictZeroCell

theorem negative_strict_mutation_rejected : certificateCheck strictZeroCell negativeStrictMutation = false := by decide

theorem weak_certificate_accepted : certificateCheck weakCell weakCertificate = true := by
  apply (certificateCheck_iff weakCell weakCertificate).mpr
  refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩
  · intro i
    fin_cases i <;> norm_num [weakCertificate, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_one]
  · intro j
    exact Fin.elim0 j
  · intro l
    fin_cases l
    norm_num [balance, weakCell, weakCertificate, Fin.sum_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one]
  · norm_num [boundary, weakCell, weakCertificate, Fin.sum_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one]
  · norm_num [boundary, weakCell, weakCertificate, Fin.sum_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one]

theorem unbalanced_mutation_has_negative_boundary : boundary weakCell unbalancedMutation < 0 := by
  norm_num [boundary, weakCell, unbalancedMutation, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one]

theorem unbalanced_mutation_rejected : certificateCheck weakCell unbalancedMutation = false := by
  cases hcheck : certificateCheck weakCell unbalancedMutation with
  | false => rfl
  | true =>
    have hbal := ((certificateCheck_iff weakCell unbalancedMutation).mp hcheck).2.2.1 (0 : Fin 1)
    norm_num [balance, weakCell, unbalancedMutation, Fin.sum_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one] at hbal

theorem feasible_no_certificate (M : Multipliers 1 1 0) :
    certificateCheck feasibleCell M = false := by
  cases hcheck : certificateCheck feasibleCell M with
  | false => rfl
  | true =>
    exact False.elim ((checked_excludes_real_solution feasibleCell M hcheck)
      ⟨_, feasible_real_control⟩)

theorem empty_witness_accepted : witnessCheck emptyCell emptyWitness = true := by decide

theorem empty_real_control : ∃ x : Fin 0 → ℝ, RealSolution emptyCell x := by
  exact ⟨_, checked_witness_real_solution emptyCell emptyWitness empty_witness_accepted⟩

end
end SixBirdsQGGR.Moves.Motzkin
