import SixBirdsQGGR.Process.ProbabilityValidity
import SixBirdsQGGR.Process.Choi
import SixBirdsQGGR.Process.SwitchControls
import SixBirdsQGGR.Foundation.States

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Controls

/-- A normalized pure state with coherence across all three ancillary inputs. -/
def ghz (p : (Qubit × Qubit) × Qubit) : ℂ :=
  if p.1.1 = 0 ∧ p.1.2 = 0 ∧ p.2 = 0 then 3/5
  else if p.1.1 = 1 ∧ p.1.2 = 1 ∧ p.2 = 1 then 4/5 else 0

def sharedGHZ : Density ((Qubit × Qubit) × Qubit) := Density.pure ghz (by
  norm_num [ghz,Fintype.sum_prod_type,Fin.sum_univ_two,map_mul,map_ofNat])

theorem shared_GHZ_coherence : sharedGHZ.matrix ((0,0),0) ((1,1),1) = 12/25 := by
  norm_num [sharedGHZ,Density.pure,Matrix.vecMulVec,ghz,map_mul,map_ofNat]

/-- The pure ancillary ket cannot factor across A′B′ | F′. -/
theorem ghz_not_product : ¬ ∃ (u : Qubit × Qubit → ℂ) (v : Qubit → ℂ),
    ∀ a b, ghz (a,b) = u a * v b := by
  rintro ⟨u,v,h⟩
  have hu : u (0,0) ≠ 0 := by
    intro hz
    have he := h (0,0) 0
    norm_num [ghz,hz] at he
  have hv : v 1 ≠ 0 := by
    intro hz
    have he := h (1,1) 1
    norm_num [ghz,hz] at he
  have he := h (0,0) 1
  have hz : u (0,0) * v 1 = 0 := by simpa [ghz] using he.symm
  exact mul_ne_zero hu hv hz

def conditionalFlip (a i : Qubit) : Qubit := if a = 0 then i else 1-i

/-- The channel couples its ancillary input to the process qubit, then traces
its ancillary output. It is not a passive spectator extension. -/
def coupledKraus (r : Qubit) : CMatrix Qubit (Qubit × Qubit) := fun o i =>
  if i.1 = r ∧ o = conditionalFlip i.1 i.2 then 1 else 0

theorem coupled_complete : (∑ r, (coupledKraus r).conjTranspose * coupledKraus r) = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;>
    norm_num [coupledKraus,conditionalFlip,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.sum_apply,Fin.sum_univ_two,Matrix.one_apply]

def coupledChoi : AncChoi Qubit := sourceChoi coupledKraus

theorem coupled_positive : coupledChoi.PosSemidef := sourceChoi_positive _
theorem coupled_tp : AncTP coupledChoi := by
  intro a b
  change (∑ x : Qubit, sourceChoi coupledKraus (a,x) (b,x)) = _
  rw [sourceChoi_partialTrace]
  have he := congrArg (fun Z : CMatrix (Qubit × Qubit) (Qubit × Qubit) => Z a b) coupled_complete
  by_cases h : a = b
  · simpa only [Matrix.one_apply,if_pos h] using he
  · simpa only [Matrix.one_apply,if_neg h] using he

theorem coupled_zero_block : choiBlock coupledChoi 0 0 (0,0) (0,0) = 1 := by
  norm_num [choiBlock,coupledChoi,sourceChoi_entry,coupledKraus,conditionalFlip,Fin.sum_univ_two]

theorem coupled_one_block : choiBlock coupledChoi 1 1 (0,0) (0,0) = 0 := by
  norm_num [choiBlock,coupledChoi,sourceChoi_entry,coupledKraus,conditionalFlip,Fin.sum_univ_two]

theorem coupled_not_passive : choiBlock coupledChoi 0 0 ≠ choiBlock coupledChoi 1 1 := by
  intro h
  have he := congrFun (congrFun h (0,0)) (0,0)
  rw [coupled_zero_block,coupled_one_block] at he
  norm_num at he

/-- Complete final measurement of the F′ ancilla, retaining target/control. -/
def finalAncillaEffect (c : Qubit) : CMatrix (Qubit × Final) (Qubit × Final) :=
  Matrix.diagonal (fun i => if i.1 = c then 1 else 0)

theorem final_effect_positive (c : Qubit) : (finalAncillaEffect c).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  change 0 ≤ (if i.1 = c then (1:ℂ) else 0)
  split_ifs <;> simp

theorem final_effects_complete : (∑ c, finalAncillaEffect c) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    rcases i with ⟨a,f⟩
    fin_cases a <;> simp [finalAncillaEffect,Matrix.sum_apply,Fin.sum_univ_two]
  · simp [finalAncillaEffect,Matrix.sum_apply,Matrix.diagonal_apply,h]

theorem one_final_outcome_incomplete : finalAncillaEffect 0 ≠ 1 := by
  intro h
  have he := congrFun (congrFun h (1,(0,0))) (1,(0,0))
  norm_num [finalAncillaEffect] at he

theorem shared_coupled_normalization :
    outcomeProbability coupledChoi coupledChoi 1 sharedGHZ.matrix
      (switch complexTarget coherentControl.matrix) = 1 :=
  outcomeProbability_switch_identity_normalized _ complexTarget_normalized _ _ _ _ coupled_tp coupled_tp

theorem shared_final_measurement_normalized :
    (∑ c, outcomeProbability coupledChoi coupledChoi (finalAncillaEffect c) sharedGHZ.matrix
      (switch complexTarget coherentControl.matrix)) = 1 := by
  rw [← outcomeProbability_sum_final,final_effects_complete]
  exact shared_coupled_normalization

theorem final_positivity_is_required :
    outcomeProbability coupledChoi coupledChoi ((-1:ℂ) • 1) sharedGHZ.matrix
      (switch complexTarget coherentControl.matrix) = -1 := by
  rw [outcomeProbability_smul_final,shared_coupled_normalization,mul_one]

theorem final_completeness_is_required :
    outcomeProbability coupledChoi coupledChoi ((2:ℂ) • 1) sharedGHZ.matrix
      (switch complexTarget coherentControl.matrix) = 2 := by
  rw [outcomeProbability_smul_final,shared_coupled_normalization,mul_one]

end SixBirdsQGGR.Process.Controls
