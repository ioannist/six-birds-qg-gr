import SixBirdsQGGR.Routes.ConditioningReadout
import SixBirdsQGGR.Routes.JensenQuantumControls

noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Routes.Conditioning
open Jensen

def binaryPrior : Law (Fin 2) where
 mass _ := 1/2
 nonneg _ := by norm_num
 total := by norm_num [Fin.sum_univ_two]
def binarySource (a : Fin 2) : ℝ := if a=0 then 0 else 1

/-- Two correct reports plus a rare, ambiguous report. All three are retained. -/
def rareRecord : RecordChannel (Fin 2) (Fin 3) where
 likelihood b a := if b=2 then 1/4 else if b.val=a.val then 3/4 else 0
 nonneg b a := by split_ifs <;> norm_num
 complete a := by fin_cases a <;> norm_num [Fin.sum_univ_three,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide]
def rareDecoder (b : Fin 3) : ℝ := if b=1 then 1 else 0

theorem rare_report_mass : reportMass binaryPrior rareRecord 2=1/4 := by
 norm_num [reportMass,joint,binaryPrior,rareRecord,Fin.sum_univ_two]
theorem rare_report_positive : 0<reportMass binaryPrior rareRecord 2 := by rw [rare_report_mass]; norm_num
theorem rare_global_error : globalError binaryPrior rareRecord binarySource rareDecoder=1/8 := by
 norm_num [globalError,badMass,joint,binaryPrior,rareRecord,binarySource,rareDecoder,
  Fin.sum_univ_three,Fin.sum_univ_two,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠1 by decide]
theorem rare_posterior_variance : variance (posterior binaryPrior rareRecord 2 rare_report_positive) binarySource=1/4 := by
 simp only [variance,mean,posterior]
 rw [rare_report_mass]
 norm_num [joint,binaryPrior,rareRecord,binarySource,Fin.sum_univ_two]

/-- Global error alone cannot replace posterior error in every branch. -/
theorem uniform_global_conditional_bound_false :
 ¬ (variance (posterior binaryPrior rareRecord 2 rare_report_positive) binarySource≤
  (1-0)^2*globalError binaryPrior rareRecord binarySource rareDecoder) := by
 rw [rare_posterior_variance,rare_global_error]
 norm_num

theorem rare_actual_density_control :
 variance (sectorLaw id (conditionedDensity id rareRecord 2 (lawDensity binaryPrior)
  (by rw [lawDensity_return]; exact rare_report_positive))) binarySource=1/4 := by
 rw [conditioned_posterior_return]
 simpa only [lawDensity_return] using rare_posterior_variance

/-- Source classes group sectors 0 and 1, while retaining an absent report 2. -/
def groupedRecord : RecordChannel (Fin 3) (Fin 3) :=
 deterministicRecord (fun a=>if a=2 then 1 else 0)
def groupedDecoder (b : Fin 3) : ℝ := if b=0 then 3 else 7

theorem grouped_resolution (b a : Fin 3) (h : 0<joint degenerateLaw groupedRecord b a) :
 degenerateSource a=groupedDecoder b := by
 apply deterministic_source_resolution degenerateLaw (fun a:Fin 3=>if a=2 then 1 else 0)
  degenerateSource groupedDecoder _ b a h
 intro a
 fin_cases a <;> norm_num [degenerateSource,groupedDecoder,Fin.ext_iff]

theorem grouped_positive : 0<reportMass degenerateLaw groupedRecord 0 := by
 norm_num [reportMass,joint,degenerateLaw,groupedRecord,deterministicRecord,Fin.sum_univ_succ,Fin.ext_iff]

theorem grouped_posterior : posterior degenerateLaw groupedRecord 0 grouped_positive=degenerateLaw := by
 apply law_ext
 funext a
 fin_cases a <;> norm_num [posterior,reportMass,joint,degenerateLaw,groupedRecord,deterministicRecord,
  Fin.sum_univ_succ,Fin.ext_iff]

theorem grouped_not_centerPure :
 variance (posterior degenerateLaw groupedRecord 0 grouped_positive) degenerateSource=0 ∧
 ¬ CenterPure (posterior degenerateLaw groupedRecord 0 grouped_positive) := by
 rw [grouped_posterior]
 exact ⟨degenerate_zero_variance,degenerate_not_centerPure⟩

theorem grouped_absent_mass : reportMass degenerateLaw groupedRecord 2=0 := by
 norm_num [reportMass,joint,degenerateLaw,groupedRecord,deterministicRecord,Fin.sum_univ_succ,Fin.ext_iff]

theorem grouped_absent_raw_zero : rawBranch id groupedRecord 2 (lawDensity degenerateLaw).matrix=0 := by
 apply zero_report_raw_zero
 rw [lawDensity_return]
 exact grouped_absent_mass

theorem grouped_actual_branch_exact :
 branchGap id groupedRecord 0 (lawDensity degenerateLaw)
  (by rw [lawDensity_return]; exact grouped_positive)
  zeroProbe degenerateSource finiteProbe oneEffect=0 := by
 apply resolved_branch_exact id groupedRecord 0 (lawDensity degenerateLaw) _ zeroProbe degenerateSource groupedDecoder
 intro b a h
 rw [lawDensity_return] at h
 exact grouped_resolution b a h

end SixBirdsQGGR.Routes.Conditioning
