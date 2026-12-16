import SixBirdsQGGR.Process.ControllerReportOrder

/-! Four complete public alternatives with equal actual subnormalized
processes. Each branch has trace one while the complete process has trace
four. Forgetting or grouping is a sum, never selected-branch normalization. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.ControllerNetwork.ReportControls
open LocalOperation Comb

def quarter : Reported (Qubit×Qubit) (Qubit×Qubit) (Fin 4) :=
  fun _ => ofFamily (fun _ : Unit => (1/2:ℂ) • (1:CMatrix (Qubit×Qubit) (Qubit×Qubit)))

theorem quarter_complete : (forget quarter).complete := by
  change (forget quarter).effect=1
  rw [forget_effect]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [quarter,ofFamily_effect,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,Fin.sum_univ_succ,Matrix.one_apply]

def data : Data Qubit Qubit where
  source := forwardCircuit.sourceDensity
  link := .step quarter quarter_complete (fun _ =>
    .halt (ofFamily forwardCircuit.link) (by
      change (ofFamily forwardCircuit.link).effect=1
      rw [ofFamily_effect]
      exact forwardCircuit.link_complete))
  last := .halt (ofFamily forwardCircuit.last) (by
    change (ofFamily forwardCircuit.last).effect=1
    rw [ofFamily_effect]
    exact forwardCircuit.last_complete)

def first : CMatrix Wire Wire := reportMatrix data ⟨0,()⟩ ()

theorem all_reports_same (l : LinkReports data) (m : LastReports data) : reportMatrix data l m=first := by
  rcases l with ⟨a,⟨⟩⟩
  cases m
  rfl

theorem total_four : Matrix.trace (matrix data)=4 := trace_four data

theorem first_trace : Matrix.trace first=1 := by
  have h := congrArg Matrix.trace (report_forget data)
  simp only [Matrix.trace_sum,all_reports_same,total_four] at h
  change (∑ _ : Fin 4,∑ _ : Unit,Matrix.trace first)=4 at h
  norm_num [Fin.sum_univ_succ] at h
  exact h

theorem first_not_normalized : Matrix.trace first≠4 := by rw [first_trace]; norm_num

theorem first_nonzero : first≠0 := by
  intro h
  have ht := first_trace
  rw [h,Matrix.trace_zero] at ht
  norm_num at ht

theorem reports_are_essential : (∑ m : LastReports data,reportMatrix data ⟨0,()⟩ m)≠matrix data := by
  intro h
  have ht := congrArg Matrix.trace h
  simp only [Matrix.trace_sum,all_reports_same] at ht
  change (∑ _ : Unit,Matrix.trace first)=Matrix.trace (matrix data) at ht
  apply first_not_normalized
  simpa only [Fintype.sum_unique,total_four] using ht

theorem complete_group_trace :
    Matrix.trace (groupedMatrix data (fun _ => ()) ())=4 := by
  have h := grouped_forget data (fun _ => ())
  change (∑ _ : Unit,groupedMatrix data (fun _ => ()) ())=matrix data at h
  have he : groupedMatrix data (fun _ => ()) ()=matrix data := by
    simpa only [Fintype.sum_unique] using h
  rw [he,total_four]

end SixBirdsQGGR.Process.ControllerNetwork.ReportControls
