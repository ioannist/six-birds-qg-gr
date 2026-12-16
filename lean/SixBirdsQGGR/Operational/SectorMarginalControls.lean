import SixBirdsQGGR.Operational.SectorMarginal
import SixBirdsQGGR.Process.RecombinationReadout

/-! Original can-fail controls use actual primitive CPTP data and a fixed
prepared source. Postselection changes weights; changing the preparation with
the tested setting is a separate source change. Neither contradicts L3(d). -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Operational.History.SectorMarginal.Controls
open Process Experiments Experiments.Physical Experiments.Physical.Nominal

def zKraus (a : Qubit) : CMatrix Qubit Qubit := Matrix.diagonal (fun i => if i=a then 1 else 0)
def zOutcome (a : Qubit) : Choi := Wiring.singleChoi (zKraus a)
def xOutcome (_ : Unit) : Choi := FilterControl.flipChoi

theorem z_complete : (∑ a, (zKraus a).conjTranspose * zKraus a) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [zKraus,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
      Matrix.diagonal_apply,Matrix.one_apply]

theorem z_positive (a : Qubit) : (zOutcome a).PosSemidef := sourceChoi_positive _
theorem z_total_tp : ChoiTP (∑ a, zOutcome a) := by
  apply Process.SectorMarginal.kraus_report_total_tp (fun a (_ : Unit) => zKraus a)
  simpa using z_complete

theorem x_positive (b : Unit) : (xOutcome b).PosSemidef := FilterControl.flip_positive
theorem x_total_tp : ChoiTP (∑ b, xOutcome b) := by simpa [xOutcome] using FilterControl.flip_tp

def halfData : Data := (fun _ => 1/2,1/2)
def sourcePoint : Carrier := realize WitnessModel.target WitnessModel.target_normalized WitnessModel.control

def joint (a c : Qubit) : ℂ := Wiring.response halfData WitnessModel.target
  (zOutcome a) FilterControl.flipChoi 1 .sector c

theorem joint_exact (a c : Qubit) : joint a c = if a=c then 1/2 else 0 := by
  change Wiring.response halfData WitnessModel.target (Wiring.singleChoi (zKraus a))
    (Wiring.singleChoi FilterControl.flip) 1 .sector c = _
  rw [Wiring.response_sector,Wiring.kernel_identity_target]
  fin_cases a <;> fin_cases c <;>
    norm_num [halfData,Wiring.weight,Fin.sum_univ_two,Wiring.path_zero,Wiring.path_one,
      Matrix.mulVec,dotProduct,zKraus,Matrix.diagonal_apply,FilterControl.flip,WitnessModel.target]

theorem half_data_matrix : History.matrix halfData = WitnessModel.control.matrix := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [History.matrix,halfData,WitnessModel.control_entry]

theorem joint_operational_return (a c : Qubit) :
    event sourcePoint (zOutcome a) FilterControl.flipChoi c = joint a c := by
  rw [event_return]
  change bornFinal _ _ _ (Physical.matrix sourcePoint.val) = _
  rw [sourcePoint,realize_matrix]
  rw [joint,Wiring.response_born_return,half_data_matrix]
  congr 1
  ext ⟨t,g⟩ ⟨u,h⟩
  simp only [Matrix.kroneckerMap_apply,Matrix.one_apply,Wiring.readingEffect,
    Wiring.readingCoefficient,sectorEffect,Matrix.diagonal_apply,Prod.mk.injEq]
  by_cases htu : t=u <;> by_cases hgc : g=c <;> by_cases hhc : h=c <;> simp_all [eq_comm]

theorem nonselective_half (c : Qubit) : marginal sourcePoint zOutcome xOutcome c = 1/2 := by
  rw [sourcePoint,realize_all_sources _ _ _ zOutcome xOutcome z_total_tp x_total_tp]
  exact WitnessModel.control_entry c c

/-- Genuine selected local report, with the target still fully traced. -/
def posterior (c : Qubit) : ℂ := joint 0 c / (∑ d : Qubit, joint 0 d)

theorem selected_report_mass : (∑ c : Qubit, joint 0 c) = 1/2 := by
  norm_num [joint_exact,Fin.sum_univ_two]

theorem posterior_exact (c : Qubit) : posterior c = if c=0 then 1 else 0 := by
  rw [posterior,selected_report_mass,joint_exact]
  fin_cases c <;> norm_num

theorem postselection_changes_weight : posterior 0 ≠ marginal sourcePoint zOutcome xOutcome 0 := by
  rw [posterior_exact,nonselective_half]
  norm_num

/-- Native proof of the original two-report Z / one-report X valid instance. -/
theorem constructed_cptp_instance :
    (∀ a, (zOutcome a).PosSemidef) ∧ (∀ b, (xOutcome b).PosSemidef) ∧
    ChoiTP (∑ a, zOutcome a) ∧ ChoiTP (∑ b, xOutcome b) ∧
    (∀ c, marginal sourcePoint zOutcome xOutcome c = 1/2) ∧
    posterior 0 = 1 ∧ posterior 1 = 0 :=
  ⟨z_positive,x_positive,z_total_tp,x_total_tp,nonselective_half,
    by norm_num [posterior_exact],by norm_num [posterior_exact]⟩

def correlatedSource (setting : Qubit) : Carrier :=
  realize WitnessModel.target WitnessModel.target_normalized (sectorDensity setting)
def identityOutcome (_ : Unit) : Choi := identityChoi

theorem identity_total_tp : ChoiTP (∑ a, identityOutcome a) := by
  simpa [identityOutcome] using identityChoi_tp

theorem correlated_source_value (setting c : Qubit) :
    marginal (correlatedSource setting) identityOutcome identityOutcome c =
      if c=setting then 1 else 0 := by
  rw [correlatedSource,realize_all_sources _ _ _ _ _ identity_total_tp identity_total_tp,
    sectorDensity_entry]
  by_cases hc : c=setting <;> simp [hc]

/-- A physical classical setting/control correlation, prepared before either
local operation: P(x,c)=delta(x,c)/2. Conditioning on a setting is a source
selection; the unconditioned control marginal remains half/half. -/
def settingCorrelation : Density (Qubit × Qubit) where
  matrix := Matrix.diagonal (fun p => if p.1=p.2 then (1/2 : ℂ) else 0)
  positive := Matrix.PosSemidef.diagonal (by
    intro p
    change (0 : ℂ) ≤ if p.1=p.2 then 1/2 else 0
    split_ifs <;> norm_num [Complex.nonneg_iff])
  trace_one := by
    norm_num [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      Matrix.diagonal_apply]

def settingMass (x : Qubit) : ℂ := ∑ c, settingCorrelation.matrix (x,c) (x,c)
def correlatedConditional (x c : Qubit) : ℂ := settingCorrelation.matrix (x,c) (x,c) / settingMass x

theorem setting_mass_half (x : Qubit) : settingMass x=1/2 := by
  fin_cases x <;> norm_num [settingMass,settingCorrelation,Matrix.diagonal_apply,Fin.sum_univ_two]

theorem correlated_conditional_exact (x c : Qubit) :
    correlatedConditional x c = if c=x then 1 else 0 := by
  rw [correlatedConditional,setting_mass_half]
  fin_cases x <;> fin_cases c <;> norm_num [settingCorrelation,Matrix.diagonal_apply]

theorem unconditioned_correlated_half (c : Qubit) :
    (∑ x, settingCorrelation.matrix (x,c) (x,c)) = 1/2 := by
  fin_cases c <;> norm_num [settingCorrelation,Matrix.diagonal_apply,Fin.sum_univ_two]

theorem correlated_source_is_conditional_preparation (x c : Qubit) :
    marginal (correlatedSource x) identityOutcome identityOutcome c = correlatedConditional x c := by
  rw [correlated_source_value,correlated_conditional_exact]

/-- Lab operations are identical in both settings; only the source changes.
Thus dropping fixed preparation is genuinely outside the theorem's scope. -/
theorem correlated_preparations_change_weight :
    marginal (correlatedSource 0) identityOutcome identityOutcome 0 = 1 ∧
    marginal (correlatedSource 1) identityOutcome identityOutcome 0 = 0 := by
  norm_num [correlated_source_value]

theorem no_source_free_setting_independence :
    ¬ ∀ n m : Carrier, marginal n identityOutcome identityOutcome 0 =
      marginal m identityOutcome identityOutcome 0 := by
  intro h
  have he := h (correlatedSource 0) (correlatedSource 1)
  rw [correlated_preparations_change_weight.1,correlated_preparations_change_weight.2] at he
  norm_num at he

/-- Final flag mixing is a lawful continuation, and is not a local CPTP lab
operation covered by nominal L3(d). Its identity-lab flag marginal is one. -/
theorem final_recombination_not_nominal_invariance :
    bornFinal identityChoi identityChoi (sectorEffect 0)
      (Recombination.update WitnessModel.coherent) ≠ WitnessModel.control.matrix 0 0 := by
  rw [Recombination.coherent_future_one,WitnessModel.control_entry]
  norm_num

end SixBirdsQGGR.Operational.History.SectorMarginal.Controls
