import SixBirdsQGGR.Routes.JensenProbe

noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Routes.Jensen

def degenerateLaw : Law (Fin 3) where
 mass a := if a=2 then 0 else 1/2
 nonneg a := by split_ifs <;> norm_num
 total := by norm_num [Fin.ext_iff,Fin.sum_univ_succ]

def degenerateSource (a : Fin 3) : ℝ := if a=2 then 7 else 3

theorem degenerate_zero_variance : variance degenerateLaw degenerateSource=0 := by
 norm_num [Fin.ext_iff,variance,mean,degenerateLaw,degenerateSource,Fin.sum_univ_succ]

theorem degenerate_not_centerPure : ¬ CenterPure degenerateLaw := by
 rintro ⟨a,ha⟩
 fin_cases a <;> norm_num [Fin.ext_iff,degenerateLaw] at ha

theorem degenerate_quadratic_counterexample :
 defect degenerateLaw degenerateSource (quadratic 0 0 2)=0 ∧ ¬ CenterPure degenerateLaw := by
 rw [quadratic_defect,degenerate_zero_variance]
 exact ⟨by ring,degenerate_not_centerPure⟩

theorem affine_not_variance_iff :
 defect degenerateLaw (fun a=>(a.val:ℝ)) (quadratic 5 7 0)=0 ∧
 variance degenerateLaw (fun a=>(a.val:ℝ))≠0 := by
 refine ⟨affine_defect_zero _ _ _ _,?_⟩
 norm_num [Fin.ext_iff,variance,mean,degenerateLaw,Fin.sum_univ_succ]

/-- Rational coherent density; it is its own actual Gram matrix. -/
def coherentDensity : Density (Fin 2) where
 matrix := fun _ _=>1/2
 positive := by
  let M : CMatrix (Fin 2) (Fin 2) := fun _ _=>1/2
  have h := Matrix.posSemidef_conjTranspose_mul_self M
  have he : Mᴴ*M=M := by
   ext i j
   norm_num [M,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]
  rwa [he] at h

 trace_one := by norm_num [Matrix.trace,Fin.sum_univ_two]

def zeroProbe : Density (Fin 2) := Density.pure (fun i=>if i=0 then 1 else 0) (by simp)
def flipProbe : CMatrix (Fin 2) (Fin 2) := !![0,1;1,0]
def finiteProbe (z : ℝ) : CMatrix (Fin 2) (Fin 2) := if z=0 then 1 else flipProbe
def oneEffect : CMatrix (Fin 2) (Fin 2) := Matrix.diagonal (fun i=>if i=1 then 1 else 0)
def oppositeSource (a : Fin 2) : ℝ := if a=0 then -1 else 1

theorem finiteProbe_isometry (z : ℝ) : IsEncoding (finiteProbe z) := by
 unfold finiteProbe
 split_ifs
 · simp [IsEncoding]
 · change flipProbeᴴ*flipProbe=1
   ext i j
   fin_cases i <;> fin_cases j <;>
    norm_num [flipProbe,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem oneEffect_hermitian : oneEffect.IsHermitian := by
 change oneEffectᴴ=oneEffect
 ext i j
 fin_cases i <;> fin_cases j <;>
   norm_num [oneEffect,Matrix.conjTranspose_apply,Matrix.diagonal_apply]

theorem opposite_mean : mean (sectorLaw id coherentDensity) oppositeSource=0 := by
 norm_num [mean,sectorLaw,sectorMass,coherentDensity,oppositeSource,Fin.sum_univ_two]

theorem finite_sector_calibration (a : Fin 2) :
 response zeroProbe finiteProbe oneEffect (oppositeSource a)=quadratic 0 0 2 (oppositeSource a) := by
 fin_cases a <;>
 norm_num [response,zeroProbe,Density.pure,finiteProbe,oneEffect,oppositeSource,quadratic,
   flipProbe,Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
   Matrix.vecMulVec,Matrix.diagonal_apply,Matrix.one_apply]

theorem finite_mean_calibration :
 response zeroProbe finiteProbe oneEffect (mean (sectorLaw id coherentDensity) oppositeSource)=
 quadratic 0 0 2 (mean (sectorLaw id coherentDensity) oppositeSource) := by
 rw [opposite_mean]
 norm_num [response,zeroProbe,Density.pure,finiteProbe,oneEffect,quadratic,
   Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
   Matrix.vecMulVec,Matrix.diagonal_apply,Matrix.one_apply]

theorem opposite_variance : variance (sectorLaw id coherentDensity) oppositeSource=1 := by
 unfold variance
 rw [opposite_mean]
 norm_num [sectorLaw,sectorMass,coherentDensity,oppositeSource,Fin.sum_univ_two]

theorem coherent_quantum_gap :
 actualReadout coherentDensity zeroProbe (fun i=>finiteProbe (oppositeSource i)) oneEffect-
 response zeroProbe finiteProbe oneEffect (mean (sectorLaw id coherentDensity) oppositeSource)=1 := by
 have h := quantum_quadratic_defect id coherentDensity zeroProbe oppositeSource finiteProbe oneEffect
  0 0 2 finite_sector_calibration finite_mean_calibration
 norm_num [opposite_variance] at h
 exact h

theorem unconditional_dephasing_gap :
 actualReadout (coherentDensity.pinch id) zeroProbe (fun i=>finiteProbe (oppositeSource i)) oneEffect-
 response zeroProbe finiteProbe oneEffect (mean (sectorLaw id (coherentDensity.pinch id)) oppositeSource)=1 := by
 have he : actualReadout (coherentDensity.pinch id) zeroProbe (fun i=>finiteProbe (oppositeSource i)) oneEffect =
   actualReadout coherentDensity zeroProbe (fun i=>finiteProbe (oppositeSource i)) oneEffect := by
  simpa only [id_eq] using actual_readout_dephasing id coherentDensity zeroProbe oppositeSource finiteProbe oneEffect
 rw [he,sectorLaw_dephasing]
 exact coherent_quantum_gap

end SixBirdsQGGR.Routes.Jensen
