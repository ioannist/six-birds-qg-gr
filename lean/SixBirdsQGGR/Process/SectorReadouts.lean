import SixBirdsQGGR.Process.Born
import SixBirdsQGGR.Process.Branches

/-! Matrix-defined parent readouts on the nominal family. Sector weights are
ordinary sector traces divided by four. Conditional combs are unweighted;
an absent sector returns the zero matrix by convention. Nothing here identifies
an independent operational geometry cone. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process

def branch (ψ : Qubit → ℂ) (c : Qubit) : CMatrix Wire Wire :=
  switch ψ (sectorDensity c).matrix

def sectorBlock (W : CMatrix Wire Wire) (c : Qubit) : CMatrix Wire Wire :=
  fun i j => if i.2.2.2.2.2 = c ∧ j.2.2.2.2.2 = c then W i j else 0

def sectorWeight (W : CMatrix Wire Wire) (c : Qubit) : ℂ :=
  Matrix.trace (sectorBlock W c) / 4

def conditionalComb (W : CMatrix Wire Wire) (c : Qubit) : CMatrix Wire Wire :=
  if sectorWeight W c = 0 then 0 else (sectorWeight W c)⁻¹ • sectorBlock W c

theorem sectorBlock_switch (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit) (c : Qubit) :
    sectorBlock (switch ψ ρ) c = ρ c c • branch ψ c := by
  ext i j
  simp only [sectorBlock, branch, switch_entry, sectorDensity_entry,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hi : i.2.2.2.2.2 = c <;>
    by_cases hj : j.2.2.2.2.2 = c <;>
    by_cases hij : i.2.2.2.2.2 = j.2.2.2.2.2 <;>
    simp_all <;> ring

theorem branch_trace (ψ : Qubit → ℂ) (hψ : Normalized ψ) (c : Qubit) :
    Matrix.trace (branch ψ c) = 4 := switch_trace ψ hψ _

theorem branch_positive (ψ : Qubit → ℂ) (c : Qubit) :
    (branch ψ c).PosSemidef := switch_positive ψ _

theorem sectorWeight_switch (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : CMatrix Qubit Qubit) (c : Qubit) :
    sectorWeight (switch ψ ρ) c = ρ c c := by
  rw [sectorWeight, sectorBlock_switch, Matrix.trace_smul, branch_trace ψ hψ]
  simp

theorem conditionalComb_switch (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : CMatrix Qubit Qubit) (c : Qubit) :
    conditionalComb (switch ψ ρ) c = if ρ c c = 0 then 0 else branch ψ c := by
  simp only [conditionalComb, sectorWeight_switch ψ hψ, sectorBlock_switch]
  split_ifs with h
  · rfl
  · rw [smul_smul, inv_mul_cancel₀ h, one_smul]

theorem conditionalComb_switch_nonzero (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : CMatrix Qubit Qubit) (c : Qubit) (hc : ρ c c ≠ 0) :
    conditionalComb (switch ψ ρ) c = branch ψ c := by
  rw [conditionalComb_switch ψ hψ, if_neg hc]

theorem conditionalComb_zero_weight (W : CMatrix Wire Wire) (c : Qubit)
    (hc : sectorWeight W c = 0) : conditionalComb W c = 0 := by
  simp [conditionalComb, hc]

/-- Computational final-control outcome, with the target ignored. -/
def sectorEffect (c : Qubit) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  Matrix.diagonal (fun p => if p.2 = c then 1 else 0)

def bornFinal (M N : Choi) (E : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (W : CMatrix Wire Wire) : ℂ :=
  Matrix.trace ((labTest M N ⊗ₖ E) * W.submatrix splitWire.symm splitWire.symm)

theorem bornFinal_sector (M N : Choi) (W : CMatrix Wire Wire) (c : Qubit) :
    bornFinal M N (sectorEffect c) W = born M N (sectorBlock W c) := by
  unfold bornFinal born
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.kroneckerMap_apply, sectorEffect, Matrix.diagonal_apply,
    Matrix.one_apply, Matrix.submatrix_apply, sectorBlock, splitWire,
    Equiv.coe_fn_symm_mk, attach]
  by_cases h : p.2 = r.2
  · simp only [h, ite_true]
    by_cases hg : r.2.2 = c <;> simp [hg]
  · simp [h]

theorem born_smul_process (a : ℂ) (M N : Choi) (W : CMatrix Wire Wire) :
    born M N (a • W) = a * born M N W := by
  simp [born, Matrix.submatrix_smul, Matrix.trace_smul]

/-- Actual Born return for every TP lab pair. Identity labs are a special case;
no positivity, unitary restriction or finite channel sampling enters this proof. -/
theorem bornFinal_sector_switch (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (M N : Choi) (hM : ChoiTP M) (hN : ChoiTP N) (c : Qubit) :
    bornFinal M N (sectorEffect c) (switch ψ ρ.matrix) = ρ.matrix c c := by
  rw [bornFinal_sector, sectorBlock_switch, born_smul_process]
  rw [branch, born_switch_normalized ψ hψ _ M N hM hN, mul_one]

def identityChoi : Choi :=
  Matrix.vecMulVec (fun p => if p.1 = p.2 then 1 else 0)
    (star (fun p => if p.1 = p.2 then 1 else 0))

theorem identityChoi_positive : identityChoi.PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem identityChoi_tp : ChoiTP identityChoi := by
  intro a b
  simp [identityChoi, Matrix.vecMulVec, mul_ite]

theorem sectorEffect_positive (c : Qubit) : (sectorEffect c).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro p
  change 0 ≤ (if p.2 = c then (1 : ℂ) else 0)
  split_ifs <;> simp

theorem sectorEffects_complete : ∑ c : Qubit, sectorEffect c = 1 := by
  ext ⟨t,c⟩ ⟨u,d⟩
  fin_cases c <;> fin_cases d <;>
    simp [sectorEffect, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.one_apply]

/-- The declared q_G protocol is exactly identity A/B plus this final POVM. -/
theorem identity_labs_sector_readout (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (c : Qubit) :
    bornFinal identityChoi identityChoi (sectorEffect c) (switch ψ ρ.matrix) =
      sectorWeight (switch ψ ρ.matrix) c := by
  rw [bornFinal_sector_switch ψ hψ ρ _ _ identityChoi_tp identityChoi_tp,
    sectorWeight_switch ψ hψ]

theorem conditionalComb_trace (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : CMatrix Qubit Qubit) (c : Qubit) (hc : ρ c c ≠ 0) :
    Matrix.trace (conditionalComb (switch ψ ρ) c) = 4 := by
  rw [conditionalComb_switch_nonzero ψ hψ ρ c hc, branch_trace ψ hψ]

theorem conditionalComb_positive (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : CMatrix Qubit Qubit) (c : Qubit) :
    (conditionalComb (switch ψ ρ) c).PosSemidef := by
  rw [conditionalComb_switch ψ hψ]
  split_ifs
  · exact Matrix.PosSemidef.zero
  · exact branch_positive ψ c

theorem zero_weight_sector_absent (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit)
    (c : Qubit) (hc : ρ c c = 0) : sectorBlock (switch ψ ρ) c = 0 := by
  rw [sectorBlock_switch, hc, zero_smul]

end SixBirdsQGGR.Process
