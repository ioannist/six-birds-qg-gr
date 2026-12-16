import SixBirdsQGGR.Process.Switch

/-! Partial-trace reduction and normalized lab replacement maps. All maps retain
canonical tensor order A_I,A_O,B_I,B_O. No positivity/normalization is included
as an input field of the switch construction. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process

/-- A→B comb after discarding both final systems. -/
def labAB (ψ : Qubit → ℂ) : CMatrix Lab Lab := fun i j =>
  if i.2.1 = i.2.2.1 ∧ j.2.1 = j.2.2.1 ∧ i.2.2.2 = j.2.2.2
  then ψ i.1 * star (ψ j.1) else 0

/-- B→A comb in the same tensor order. -/
def labBA (ψ : Qubit → ℂ) : CMatrix Lab Lab := fun i j =>
  if i.2.2.2 = i.1 ∧ j.2.2.2 = j.1 ∧ i.2.1 = j.2.1
  then ψ i.2.2.1 * star (ψ j.2.2.1) else 0

/-- Orthogonal final-target contractions give the two actual lab combs. -/
theorem branch_reduction (ψ : Qubit → ℂ) (i j : Lab) (c : Qubit) :
    (∑ t : Qubit,
      amplitude ψ (i.1,i.2.1,i.2.2.1,i.2.2.2,t,c) *
        star (amplitude ψ (j.1,j.2.1,j.2.2.1,j.2.2.2,t,c))) =
      if c = 0 then labAB ψ i j else labBA ψ i j := by
  fin_cases c
  · by_cases hi : i.2.1 = i.2.2.1 <;> by_cases hj : j.2.1 = j.2.2.1 <;>
      by_cases ho : i.2.2.2 = j.2.2.2 <;>
      simp [amplitude, gamma, hi, hj, ho, labAB, ite_mul, apply_ite, eq_comm]
  · by_cases hi : i.2.2.2 = i.1 <;> by_cases hj : j.2.2.2 = j.1 <;>
      by_cases ho : i.2.1 = j.2.1 <;>
      simp [amplitude, gamma, hi, hj, ho, labBA, ite_mul, apply_ite, eq_comm]

/-- Full parameter-family reduction; off-diagonal control entries disappear. -/
theorem discardFinal_switch (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit) :
    discardFinal (switch ψ ρ) = ρ 0 0 • labAB ψ + ρ 1 1 • labBA ψ := by
  ext i j
  simp only [discardFinal, switch_entry]
  rw [Finset.sum_comm]
  have h (c : Qubit) :
      (∑ t : Qubit, amplitude ψ (i.1,i.2.1,i.2.2.1,i.2.2.2,t,c) * ρ c c *
        star (amplitude ψ (j.1,j.2.1,j.2.2.1,j.2.2.2,t,c))) =
      ρ c c * (if c = 0 then labAB ψ i j else labBA ψ i j) := by
    rw [← branch_reduction ψ i j c, Finset.mul_sum]
    congr 1
    funext t
    ring
  simp_rw [h]
  simp [Fin.sum_univ_two]

/-- Normalized replacement of the A output. -/
def replaceAO (M : CMatrix Lab Lab) : CMatrix Lab Lab := fun i j =>
  if i.2.1 = j.2.1 then
    (∑ x : Qubit, M (i.1,x,i.2.2.1,i.2.2.2) (j.1,x,j.2.2.1,j.2.2.2)) / 2
  else 0

/-- Normalized replacement of the B output. -/
def replaceBO (M : CMatrix Lab Lab) : CMatrix Lab Lab := fun i j =>
  if i.2.2.2 = j.2.2.2 then
    (∑ x : Qubit, M (i.1,i.2.1,i.2.2.1,x) (j.1,j.2.1,j.2.2.1,x)) / 2
  else 0

/-- Normalized replacement of both B systems. -/
def replaceB (M : CMatrix Lab Lab) : CMatrix Lab Lab := fun i j =>
  if i.2.2 = j.2.2 then
    (∑ x : Qubit, ∑ y : Qubit, M (i.1,i.2.1,x,y) (j.1,j.2.1,x,y)) / 4
  else 0

/-- Normalized replacement of both A systems. -/
def replaceA (M : CMatrix Lab Lab) : CMatrix Lab Lab := fun i j =>
  if (i.1,i.2.1) = (j.1,j.2.1) then
    (∑ x : Qubit, ∑ y : Qubit, M (x,y,i.2.2.1,i.2.2.2) (x,y,j.2.2.1,j.2.2.2)) / 4
  else 0

theorem labAB_replaceBO (ψ : Qubit → ℂ) : replaceBO (labAB ψ) = labAB ψ := by
  ext i j
  simp only [replaceBO, labAB, Fin.sum_univ_two]
  split_ifs <;> simp_all

theorem labBA_replaceAO (ψ : Qubit → ℂ) : replaceAO (labBA ψ) = labBA ψ := by
  ext i j
  simp only [replaceAO, labBA, Fin.sum_univ_two]
  split_ifs <;> simp_all

theorem labAB_replaceB_formula (ψ : Qubit → ℂ) (i j : Lab) :
    replaceB (labAB ψ) i j =
      if i.2.2 = j.2.2 ∧ i.2.1 = j.2.1 then ψ i.1 * star (ψ j.1) / 2 else 0 := by
  by_cases hb : i.2.2 = j.2.2 <;> by_cases ha : i.2.1 = j.2.1 <;>
    simp [replaceB, labAB, hb, ha, ite_and, eq_comm] <;> ring

theorem labBA_replaceA_formula (ψ : Qubit → ℂ) (i j : Lab) :
    replaceA (labBA ψ) i j =
      if (i.1,i.2.1) = (j.1,j.2.1) ∧ i.2.2.2 = j.2.2.2
      then ψ i.2.2.1 * star (ψ j.2.2.1) / 2 else 0 := by
  by_cases ha : (i.1,i.2.1) = (j.1,j.2.1) <;>
    by_cases hb : i.2.2.2 = j.2.2.2 <;>
    simp [replaceA, labBA, ha, hb, ite_and, eq_comm] <;> ring

theorem labAB_ordered_second (ψ : Qubit → ℂ) :
    replaceAO (replaceB (labAB ψ)) = replaceB (labAB ψ) := by
  ext i j
  simp only [replaceAO, labAB_replaceB_formula]
  split_ifs <;> simp_all

theorem labBA_ordered_second (ψ : Qubit → ℂ) :
    replaceBO (replaceA (labBA ψ)) = replaceA (labBA ψ) := by
  ext i j
  simp only [replaceBO, labBA_replaceA_formula]
  split_ifs <;> simp_all

/-- Disjoint normalized replacements commute on every matrix. -/
theorem replaceBO_replaceA (M : CMatrix Lab Lab) :
    replaceBO (replaceA M) = replaceA (replaceBO M) := by
  ext i j
  by_cases ha : (i.1,i.2.1) = (j.1,j.2.1) <;>
    by_cases hb : i.2.2.2 = j.2.2.2 <;>
    simp [replaceBO, replaceA, ha, hb, Fin.sum_univ_two] <;> ring

theorem replaceAO_replaceB (M : CMatrix Lab Lab) :
    replaceAO (replaceB M) = replaceB (replaceAO M) := by
  ext i j
  by_cases ha : i.2.1 = j.2.1 <;> by_cases hb : i.2.2 = j.2.2 <;>
    simp [replaceAO, replaceB, ha, hb, Fin.sum_univ_two] <;> ring

/-- Exactly the three nontrivial constraints when final output is trivial,
expressed on the ordinary final partial trace. -/
def LabConstraints (M : CMatrix Lab Lab) : Prop :=
  replaceAO (replaceB M) = replaceB M ∧
  replaceBO (replaceA M) = replaceA M ∧
  M = replaceAO M + replaceBO M - replaceAO (replaceBO M)

theorem labAB_constraints (ψ : Qubit → ℂ) : LabConstraints (labAB ψ) := by
  refine ⟨labAB_ordered_second ψ, ?_, ?_⟩
  · rw [replaceBO_replaceA, labAB_replaceBO]
  · rw [labAB_replaceBO]
    abel

theorem labBA_constraints (ψ : Qubit → ℂ) : LabConstraints (labBA ψ) := by
  refine ⟨?_, labBA_ordered_second ψ, ?_⟩
  · rw [replaceAO_replaceB, labBA_replaceAO]
  · have hc : replaceAO (replaceBO (labBA ψ)) = replaceBO (replaceAO (labBA ψ)) := by
      ext i j
      by_cases ha : i.2.1 = j.2.1 <;> by_cases hb : i.2.2.2 = j.2.2.2 <;>
        simp [replaceAO, replaceBO, ha, hb, Fin.sum_univ_two] <;> ring
    rw [hc, labBA_replaceAO]
    abel

theorem replaceAO_linear (a b : ℂ) (M N : CMatrix Lab Lab) :
    replaceAO (a • M + b • N) = a • replaceAO M + b • replaceAO N := by
  ext i j
  by_cases h : i.2.1 = j.2.1 <;>
    simp [replaceAO, h, Fin.sum_univ_two] <;> ring

theorem replaceBO_linear (a b : ℂ) (M N : CMatrix Lab Lab) :
    replaceBO (a • M + b • N) = a • replaceBO M + b • replaceBO N := by
  ext i j
  by_cases h : i.2.2.2 = j.2.2.2 <;>
    simp [replaceBO, h, Fin.sum_univ_two] <;> ring

theorem replaceA_linear (a b : ℂ) (M N : CMatrix Lab Lab) :
    replaceA (a • M + b • N) = a • replaceA M + b • replaceA N := by
  ext i j
  by_cases h : (i.1,i.2.1) = (j.1,j.2.1) <;>
    simp [replaceA, h, Fin.sum_univ_two] <;> ring

theorem replaceB_linear (a b : ℂ) (M N : CMatrix Lab Lab) :
    replaceB (a • M + b • N) = a • replaceB M + b • replaceB N := by
  ext i j
  by_cases h : i.2.2 = j.2.2 <;>
    simp [replaceB, h, Fin.sum_univ_two] <;> ring

theorem labConstraints_linear (a b : ℂ) (M N : CMatrix Lab Lab)
    (hM : LabConstraints M) (hN : LabConstraints N) : LabConstraints (a • M + b • N) := by
  rcases hM with ⟨hm1,hm2,hm3⟩
  rcases hN with ⟨hn1,hn2,hn3⟩
  refine ⟨?_,?_,?_⟩
  · simp only [replaceB_linear, replaceAO_linear, hm1, hn1]
  · simp only [replaceA_linear, replaceBO_linear, hm2, hn2]
  · simp only [replaceAO_linear, replaceBO_linear]
    calc
      a • M + b • N = a • (replaceAO M + replaceBO M - replaceAO (replaceBO M)) +
        b • (replaceAO N + replaceBO N - replaceAO (replaceBO N)) := by rw [← hm3, ← hn3]
      _ = _ := by simp only [smul_add, smul_sub]; abel

/-- All three reduced validity constraints hold for every control matrix,
without restrictions on its off-diagonal entries or target normalization. -/
theorem switch_lab_constraints (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit) :
    LabConstraints (discardFinal (switch ψ ρ)) := by
  rw [discardFinal_switch]
  exact labConstraints_linear _ _ _ _ (labAB_constraints ψ) (labBA_constraints ψ)

end SixBirdsQGGR.Process
