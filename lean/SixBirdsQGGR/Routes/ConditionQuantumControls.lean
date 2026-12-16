import SixBirdsQGGR.Routes.Conditioning

noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Routes.Conditioning
open Jensen

/-- Every abstract prior and stochastic record channel has this actual
complex matrix realization; no full-support assumption is needed. -/
theorem every_law_actual_posterior {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
 (p : Law A) (R : RecordChannel A B) (b : B) (hb : 0<reportMass p R b) :
 sectorLaw id (conditionedDensity id R b (lawDensity p) (by rw [lawDensity_return]; exact hb))=
 posterior p R b hb := by
 rw [conditioned_posterior_return]
 simp only [lawDensity_return]

theorem coherent_report_mass (a : Fin 2) :
 reportMass (sectorLaw id coherentDensity) (deterministicRecord id) a=1/2 := by
 fin_cases a <;>
 norm_num [reportMass,joint,sectorLaw,sectorMass,coherentDensity,deterministicRecord,Fin.sum_univ_two]

theorem coherent_report_positive (a : Fin 2) :
 0<reportMass (sectorLaw id coherentDensity) (deterministicRecord id) a := by
 rw [coherent_report_mass]
 norm_num

/-- Selection of an actual coherent input, not a stipulated point-law fixture. -/
theorem coherent_selected_gap (a : Fin 2) :
 branchGap id (deterministicRecord id) a coherentDensity (coherent_report_positive a)
  zeroProbe oppositeSource finiteProbe oneEffect=0 := by
 apply resolved_branch_exact id (deterministicRecord id) a coherentDensity _ zeroProbe oppositeSource oppositeSource
 intro b c h
 exact deterministic_source_resolution (sectorLaw id coherentDensity) id oppositeSource oppositeSource (fun _=>rfl) b c h

theorem coherent_nonselective_gap :
 actualReadout (recordOutput id (deterministicRecord id) coherentDensity) zeroProbe
  (fun i=>finiteProbe (oppositeSource i)) oneEffect-
 response zeroProbe finiteProbe oneEffect
  (mean (sectorLaw id (recordOutput id (deterministicRecord id) coherentDensity)) oppositeSource)=1 := by
 have hm : actualReadout (recordOutput id (deterministicRecord id) coherentDensity) zeroProbe
  (fun i=>finiteProbe (oppositeSource i)) oneEffect=
  ∑ a,(sectorLaw id (recordOutput id (deterministicRecord id) coherentDensity)).mass a*
   response zeroProbe finiteProbe oneEffect (oppositeSource a) := by
  simpa only [id_eq] using actual_sector_mixture id
   (recordOutput id (deterministicRecord id) coherentDensity) zeroProbe oppositeSource finiteProbe oneEffect
 rw [hm]
 simp only [recordOutput_prior]
 have hc := coherent_quantum_gap
 have hm0 : actualReadout coherentDensity zeroProbe (fun i=>finiteProbe (oppositeSource i)) oneEffect=
  ∑ a,(sectorLaw id coherentDensity).mass a*response zeroProbe finiteProbe oneEffect (oppositeSource a) := by
  simpa only [id_eq] using actual_sector_mixture id coherentDensity zeroProbe oppositeSource finiteProbe oneEffect
 rw [hm0] at hc
 exact hc

/-- Exact conditioning uses a report-dependent comparator. The fixed global
mean-field prediction is different even on a perfectly resolved branch. -/
theorem wrong_global_comparator_control :
 response zeroProbe rotationProbe oneEffect (binarySource 0)-
 response zeroProbe rotationProbe oneEffect (mean binaryPrior binarySource)=-(1/4:ℝ) := by
 rw [rotation_response,rotation_response]
 norm_num [mean,binaryPrior,binarySource,Fin.sum_univ_two]

/-- The repeated-source counterexample is an actual selected quantum density. -/
theorem grouped_actual_mixed_center :
 variance (sectorLaw id (conditionedDensity id groupedRecord 0 (lawDensity degenerateLaw)
  (by rw [lawDensity_return]; exact grouped_positive))) degenerateSource=0 ∧
 ¬ CenterPure (sectorLaw id (conditionedDensity id groupedRecord 0 (lawDensity degenerateLaw)
  (by rw [lawDensity_return]; exact grouped_positive))) := by
 rw [every_law_actual_posterior]
 exact grouped_not_centerPure

/-- A false branchwise error estimate fails on the actual Born-selected density. -/
theorem actual_uniform_global_bound_false :
 ¬ (variance (sectorLaw id (conditionedDensity id rareRecord 2 (lawDensity binaryPrior)
  (by rw [lawDensity_return]; exact rare_report_positive))) binarySource≤
  (1-0)^2*globalError binaryPrior rareRecord binarySource rareDecoder) := by
 rw [rare_actual_density_control,rare_global_error]
 norm_num

/-- Exact return on the owned arbitrary dependent block-center carrier. -/
theorem dependent_conditioned_weight {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
 (H : A → Type*) [∀ a,Fintype (H a)] [∀ a,DecidableEq (H a)]
 (ρ : Density (SectorExpectations.Space H)) (R : RecordChannel A B) (b : B)
 (hb : 0<reportMass (sectorLaw Sigma.fst ρ) R b) (a : A) :
 (SectorExpectations.weights H (conditionedDensity Sigma.fst R b ρ hb).matrix a).re=
 (posterior (sectorLaw Sigma.fst ρ) R b hb).mass a := by
 rw [← dependent_weight_return]
 change (sectorLaw Sigma.fst (conditionedDensity Sigma.fst R b ρ hb)).mass a=_
 rw [conditioned_posterior_return]

theorem conditioned_source_mean {I A B : Type*} [Fintype I] [DecidableEq I]
 [Fintype A] [DecidableEq A] [Fintype B] (labels : I → A) (R : RecordChannel A B)
 (b : B) (ρ : Density I) (hb : 0<reportMass (sectorLaw labels ρ) R b) (s : A → ℝ) :
 Matrix.trace ((conditionedDensity labels R b ρ hb).matrix*sourceObservable labels s)=
 (mean (posterior (sectorLaw labels ρ) R b hb) s:ℂ) := by
 rw [← source_mean_complex,conditioned_posterior_return]

end SixBirdsQGGR.Routes.Conditioning
