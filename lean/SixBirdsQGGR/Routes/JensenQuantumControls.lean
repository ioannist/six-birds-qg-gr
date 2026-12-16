import SixBirdsQGGR.Routes.JensenRotation

noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Routes.Jensen

theorem degenerate_density_counterexample :
 variance (sectorLaw id (lawDensity degenerateLaw)) degenerateSource=0 ∧
 ¬ CenterPure (sectorLaw id (lawDensity degenerateLaw)) := by
 rw [lawDensity_return]
 exact ⟨degenerate_zero_variance,degenerate_not_centerPure⟩

theorem finiteProbe_nonzero_response (z : ℝ) (hz : z≠0) :
 response zeroProbe finiteProbe oneEffect z=1 := by
 norm_num [response,zeroProbe,Density.pure,finiteProbe,hz,flipProbe,oneEffect,
  Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
  Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,Matrix.diagonal_apply]

theorem degenerate_mean : mean degenerateLaw degenerateSource=3 := by
 norm_num [mean,degenerateLaw,degenerateSource,Fin.sum_univ_succ,Fin.ext_iff]

theorem degenerate_probe_calibration (a : Fin 3) :
 response zeroProbe finiteProbe oneEffect (degenerateSource a)=
 quadratic 22 (-10) 2 (degenerateSource a) := by
 have hn : degenerateSource a≠0 := by unfold degenerateSource; split_ifs <;> norm_num
 rw [finiteProbe_nonzero_response _ hn]
 fin_cases a <;> norm_num [degenerateSource,quadratic,Fin.ext_iff]

theorem degenerate_quantum_gap :
 actualReadout (lawDensity degenerateLaw) zeroProbe (fun i=>finiteProbe (degenerateSource i)) oneEffect-
 response zeroProbe finiteProbe oneEffect (mean (sectorLaw id (lawDensity degenerateLaw)) degenerateSource)=0 := by
 have hm : response zeroProbe finiteProbe oneEffect (mean (sectorLaw id (lawDensity degenerateLaw)) degenerateSource)=
   quadratic 22 (-10) 2 (mean (sectorLaw id (lawDensity degenerateLaw)) degenerateSource) := by
  rw [lawDensity_return,degenerate_mean,finiteProbe_nonzero_response 3 (by norm_num)]
  norm_num [quadratic]
 have h := quantum_quadratic_defect id (lawDensity degenerateLaw) zeroProbe degenerateSource
  finiteProbe oneEffect 22 (-10) 2 degenerate_probe_calibration hm
 have hv : variance (sectorLaw id (lawDensity degenerateLaw)) degenerateSource=0 := by
  rw [lawDensity_return,degenerate_zero_variance]
 rw [hv,mul_zero] at h
 rw [lawDensity_return]
 simpa only [lawDensity_return,id_eq] using h

end SixBirdsQGGR.Routes.Jensen
