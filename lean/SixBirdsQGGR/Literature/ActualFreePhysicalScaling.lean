import SixBirdsQGGR.Literature.ActualFreeSourceSymmetry
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
P6278 source intake. Qualification is recorded by the ROOT owner receipt.
Fixed G = hbar = c = 1. Physical mass is m, dimensionless mass is 1.
Actual sharp normalized source balls and the accepted Fourier2pi free/Fock carrier.
No dilation record, generator-domain premise, smoothed source, occupation cap,
heat/nonzero-witness premise, or interacting-output conclusion is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set FourierTransform
open scoped Topology InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.ActualFreePhysicalScaling
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn
open SixBirdsQGGR.Literature.ActualFreeSourceSymmetry

/-- The physical center corresponding to a dimensionless center. -/
def physicalPoint (m : ℝ) (A : Source.Space) : Source.Space := m⁻¹ • A

theorem physical_point_sub (m : ℝ) (A B : Source.Space) :
    physicalPoint m (B-A)=physicalPoint m B-physicalPoint m A := by
  exact smul_sub _ _ _

theorem physical_distance {m : ℝ} (hm : 0 < m) (A B : Source.Space) :
    dist (physicalPoint m A) (physicalPoint m B)=dist A B/m := by
  simp only [physicalPoint,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hm)]
  ring

theorem physical_separation_iff {m : ℝ} (hm : 0 < m)
    (rho : ℝ) (A B : Source.Space) :
    2*(rho/m)<dist (physicalPoint m A) (physicalPoint m B) ↔ 2*rho<dist A B := by
  rw [physical_distance hm]
  convert (div_lt_div_iff_of_pos_right hm : (2*rho)/m<dist A B/m ↔ 2*rho<dist A B) using 1 <;> ring

theorem ball_volume_scaling {m : ℝ} (hm : 0 < m) (rho : ℝ) :
    Source.ballVolume (rho/m)=Source.ballVolume rho/m^3 := by
  unfold Source.ballVolume
  field_simp [hm.ne']
  <;> ring

/-- Actual pointwise ball membership, including its sharp boundary. -/
theorem physical_ball_iff {m : ℝ} (hm : 0 < m)
    (rho : ℝ) (A x : Source.Space) :
    physicalPoint m x ∈ Metric.ball (physicalPoint m A) (rho/m) ↔
      x ∈ Metric.ball A rho := by
  simp only [Metric.mem_ball,physical_distance hm]
  exact div_lt_div_iff_of_pos_right hm

/-- Derived for the ACTUAL normalized indicator source; no abstract
unitary dilation is postulated. Positive rho is the source radius condition. -/
theorem packet_raw_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (A x : Source.Space) :
    Source.packetRaw (rho/m) (physicalPoint m A) (physicalPoint m x)=
      (Real.sqrt (m^3):ℂ)*Source.packetRaw rho A x := by
  classical
  have hV : 0 < Source.ballVolume rho := Source.ballVolume_positive hrho
  have hs : (Real.sqrt (m^3):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (pow_pos hm 3)).ne'
  have hv : (Real.sqrt (Source.ballVolume rho):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hV).ne'
  have hnorm : (Real.sqrt (Source.ballVolume (rho/m)):ℂ)=
      (Real.sqrt (Source.ballVolume rho):ℂ)/(Real.sqrt (m^3):ℂ) := by
    rw [ball_volume_scaling hm,Real.sqrt_div hV.le,Complex.ofReal_div]
  by_cases hx : x ∈ Metric.ball A rho
  · have hy := (physical_ball_iff hm rho A x).mpr hx
    simp only [Source.packetRaw,Set.indicator_of_mem hx,Set.indicator_of_mem hy,hnorm]
    field_simp [hs,hv]
  · have hy := mt (physical_ball_iff hm rho A x).mp hx
    simp only [Source.packetRaw,Set.indicator_of_notMem hx,Set.indicator_of_notMem hy,mul_zero]

/-- Ordinary R3 Haar substitution with its dimension-three Jacobian.
This law is valid for Bochner integrals directly, without an L2-dilation API. -/
theorem r3_integral_inverse_scale {m : ℝ} (hm : 0 < m) (f : Source.Space → ℂ) :
    (∫ x,f x)=(1/(m^3:ℂ))*(∫ x,f (physicalPoint m x)) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure Source.Space) f hm.le
  have he : (∫ x,f (physicalPoint m x))=(m^3:ℂ)*(∫ x,f x) := by
    simpa [physicalPoint,finrank_euclideanSpace,Complex.real_smul] using h
  rw [he]
  have hj : (m^3:ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero 3 hm.ne')
  field_simp [show (m:ℂ) ≠ 0 by exact_mod_cast hm.ne']

theorem r3_integral_scale {m : ℝ} (hm : 0 < m) (f : Source.Space → ℂ) :
    (∫ x,f x)=(m^3:ℂ)*(∫ x,f (m • x)) := by
  have h := Measure.integral_comp_smul_of_nonneg
    (volume : Measure Source.Space) f m (hR:=hm.le)
  have he : (∫ x,f (m • x))=(1/(m^3:ℂ))*(∫ x,f x) := by
    simpa [finrank_euclideanSpace,Complex.real_smul,one_div] using h
  rw [he]
  have hj : (m^3:ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero 3 hm.ne')
  field_simp [show (m:ℂ) ≠ 0 by exact_mod_cast hm.ne']

theorem packet_wave_scaling {m : ℝ} (hm : 0 < m) (xi x : Kernel.E) :
    packetWave (m • xi) (physicalPoint m x)=packetWave xi x := by
  have hi : inner ℝ (physicalPoint m x) (m • xi)=inner ℝ x xi := by
    simp [physicalPoint,inner_smul_left,inner_smul_right,hm.ne',mul_assoc]
  simp only [packetWave,hi]

/-- ACTUAL source Fourier2pi transform, derived from its L1 integral.
In the paper's physical momentum q=2pi*xi, this is exactly q=m*q_dim. -/
theorem packet_transform_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (A : Source.Space) (xi : Kernel.E) :
    packetTransform (rho/m) (physicalPoint m A) (m • xi)=
      packetTransform rho A xi/(Real.sqrt (m^3):ℂ) := by
  have hj : (m^3:ℂ)=(Real.sqrt (m^3):ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (pow_nonneg hm.le 3)).symm
  have hs : (Real.sqrt (m^3):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (pow_pos hm 3)).ne'
  calc
    _ = (1/(m^3:ℂ))*(∫ x,packetWave (m • xi) (physicalPoint m x)*
          Source.packetRaw (rho/m) (physicalPoint m A) (physicalPoint m x)) := by
      rw [packet_transform_integral]
      exact r3_integral_inverse_scale hm _
    _ = (1/(m^3:ℂ))*(∫ x,(Real.sqrt (m^3):ℂ)*
          (packetWave xi x*Source.packetRaw rho A x)) := by
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun x =>by
        change packetWave (m • xi) (physicalPoint m x)*
          Source.packetRaw (rho/m) (physicalPoint m A) (physicalPoint m x)=
            (Real.sqrt (m^3):ℂ)*(packetWave xi x*Source.packetRaw rho A x)
        rw [packet_wave_scaling hm,packet_raw_scaling hm hrho]
        ring
    _ = (1/(m^3:ℂ))*((Real.sqrt (m^3):ℂ)*packetTransform rho A xi) := by
      rw [integral_const_mul,← packet_transform_integral]
    _ = _ := by rw [hj]; field_simp [hs]; <;> ring

theorem centered_density_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (xi : Kernel.E) :
    centeredDensity (rho/m) (m • xi)=centeredDensity rho xi/(m^3:ℂ) := by
  have hz : physicalPoint m (0:Source.Space)=0 := by simp [physicalPoint]
  have ht := packet_transform_scaling hm hrho (0:Source.Space) xi
  rw [hz] at ht
  have hj : (m^3:ℂ)=(Real.sqrt (m^3):ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (pow_nonneg hm.le 3)).symm
  have hs : (Real.sqrt (m^3):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (pow_pos hm 3)).ne'
  have hstar : star (Real.sqrt (m^3):ℂ)=(Real.sqrt (m^3):ℂ) := by
    simp [Complex.star_def]
  change star (packetTransform (rho/m) 0 (m • xi))*packetTransform (rho/m) 0 (m • xi)=
    (star (packetTransform rho 0 xi)*packetTransform rho 0 xi)/(m^3:ℂ)
  rw [ht]
  simp only [star_div₀,hstar]
  rw [hj]
  field_simp [hs]
  <;> ring

/-- Retains the source's (2pi)^2 and the actual MASSIVE dispersion. -/
theorem massive_frequency_scaling {m : ℝ} (hm : 0 < m) (xi : Kernel.E) :
    Kernel.massiveFrequency m (m • xi)=m*Kernel.massiveFrequency 1 xi := by
  have he : (2*Real.pi)^2*‖m • xi‖^2+m^2=
      m^2*((2*Real.pi)^2*‖xi‖^2+1^2) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hm]
    ring
  change Real.sqrt ((2*Real.pi)^2*‖m • xi‖^2+m^2)=
    m*Real.sqrt ((2*Real.pi)^2*‖xi‖^2+1^2)
  rw [he,Real.sqrt_mul (sq_nonneg m),Real.sqrt_sq hm.le]

theorem free_phase_scaling {m : ℝ} (hm : 0 < m) (theta : ℝ) (xi : Kernel.E) :
    freePhase m (theta/m) (m • xi)=freePhase 1 theta xi := by
  have ht : theta/m*(m*Kernel.massiveFrequency 1 xi)=theta*Kernel.massiveFrequency 1 xi := by
    field_simp [hm.ne']
  simp only [freePhase,massive_frequency_scaling hm,ht]

/-- Main actual-source law, all real theta and all centers; m is variable.
Only positivity of the physical mass and of the source radius is used. -/
theorem actual_kernel_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta : ℝ) (A B : Source.Space) :
    packetKernel m (theta/m) (rho/m) (physicalPoint m A) (physicalPoint m B)=
      packetKernel 1 theta rho A B := by
  rw [packet_kernel_integral,packet_kernel_integral]
  calc
    _ = (m^3:ℂ)*(∫ xi,freePhase m (theta/m) (m • xi)*
          packetWave (m • xi) (physicalPoint m B-physicalPoint m A)*
          centeredDensity (rho/m) (m • xi)) := r3_integral_scale hm _
    _ = (m^3:ℂ)*(∫ xi,(1/(m^3:ℂ))*
          (freePhase 1 theta xi*packetWave xi (B-A)*centeredDensity rho xi)) := by
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun xi =>by
        change freePhase m (theta/m) (m • xi)*
          packetWave (m • xi) (physicalPoint m B-physicalPoint m A)*
          centeredDensity (rho/m) (m • xi)=
            (1/(m^3:ℂ))*(freePhase 1 theta xi*packetWave xi (B-A)*centeredDensity rho xi)
        rw [← physical_point_sub,free_phase_scaling hm,packet_wave_scaling hm,
          centered_density_scaling hm hrho]
        ring
    _ = (m^3:ℂ)*((1/(m^3:ℂ))*(∫ xi,
          freePhase 1 theta xi*packetWave xi (B-A)*centeredDensity rho xi)) := by
      rw [integral_const_mul]
    _ = _ := by
      have hj : (m^3:ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero 3 hm.ne')
      field_simp [show (m:ℂ) ≠ 0 by exact_mod_cast hm.ne']

theorem actual_diagonal_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta : ℝ) : diagonalAmplitude m (theta/m) (rho/m)=diagonalAmplitude 1 theta rho := by
  change packetKernel m (theta/m) (rho/m) 0 0=packetKernel 1 theta rho 0 0
  have h := actual_kernel_physical_scaling hm hrho theta 0 0
  simpa only [physicalPoint,smul_zero] using h

theorem actual_displacement_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta : ℝ) (h : Source.Space) :
    displacementAmplitude m (theta/m) (rho/m) (physicalPoint m h)=
      displacementAmplitude 1 theta rho h := by
  have he := actual_kernel_physical_scaling hm hrho theta 0 h
  simpa [displacementAmplitude,physicalPoint] using he

theorem physical_axis (m r : ℝ) : physicalPoint m (Counterexample.axis r)=
    Counterexample.axis (r/m) := by
  ext i
  by_cases hi : i=0 <;>
    simp [physicalPoint,Counterexample.axis,EuclideanSpace.single_apply,hi,div_eq_mul_inv,mul_comm]

theorem actual_cross_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta r : ℝ) : crossAmplitude m (theta/m) (rho/m) (r/m)=crossAmplitude 1 theta rho r := by
  simpa [crossAmplitude,physical_axis] using actual_displacement_physical_scaling hm hrho
    theta (Counterexample.axis r)

/-- Genuine source-Fock C_N, by the ACCEPTED actual polynomial return.
The left coefficient remains an actual Fock matrix element, not a definition
as a polynomial. Valid also for N=0, N=1 and zero one-particle overlaps. -/
theorem actual_pair_coefficient_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta : ℝ) (N : ℕ) (A B : Source.Space) :
    pairCoefficient m (theta/m) (rho/m) N (physicalPoint m A) (physicalPoint m B)=
      pairCoefficient 1 theta rho N A B := by
  rw [actual_pair_coefficient_polynomial,actual_pair_coefficient_polynomial]
  rw [← physical_point_sub]
  simp_rw [actual_diagonal_physical_scaling hm hrho,actual_displacement_physical_scaling hm hrho]

theorem actual_separation_coefficient_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta : ℝ) (N : ℕ) (r : ℝ) :
    separationCoefficient m (theta/m) (rho/m) N (r/m)=separationCoefficient 1 theta rho N r := by
  have h := actual_pair_coefficient_physical_scaling hm hrho theta N 0 (Counterexample.axis r)
  rw [physical_axis] at h
  simpa only [separationCoefficient,physicalPoint,smul_zero] using h

/-- Exact return to the sourceIsometry interpretation for every physically
separated pair. Its isometries have distinct radii but the SAME source hket. -/
theorem actual_source_isometry_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta : ℝ) (N : ℕ) (A B : Source.Space) (hsep : 2*rho<dist A B) :
    inner ℂ
      (sourceIsometry (physicalPoint m A) (physicalPoint m B) (div_pos hrho hm)
        ((physical_separation_iff hm rho A B).mpr hsep) (ActualOccupationWickReturn.hket N N))
      (gravityOffW m (theta/m)
        (sourceIsometry (physicalPoint m A) (physicalPoint m B) (div_pos hrho hm)
          ((physical_separation_iff hm rho A B).mpr hsep) (ActualOccupationWickReturn.hket N N)))=
    inner ℂ (sourceIsometry A B hrho hsep (ActualOccupationWickReturn.hket N N))
      (gravityOffW 1 theta (sourceIsometry A B hrho hsep (ActualOccupationWickReturn.hket N N))) := by
  rw [actual_pair_source_matrix,actual_pair_source_matrix]
  exact actual_pair_coefficient_physical_scaling hm hrho theta N A B

theorem original_centers_physical_scaling (m Delta d : ℝ) :
    (∀ i,leftSourceCenters (Delta/m) i=physicalPoint m (leftSourceCenters Delta i)) ∧
    (∀ j,rightSourceCenters (Delta/m) (d/m) j=
      physicalPoint m (rightSourceCenters Delta d j)) := by
  constructor
  · intro i
    fin_cases i <;> simp [leftSourceCenters,physical_axis]
  · intro j
    fin_cases j
    · change Counterexample.axis (Delta/m+d/m)=physicalPoint m (Counterexample.axis (Delta+d))
      rw [physical_axis]
      congr 1
      ring
    · change Counterexample.axis (2*(Delta/m)+d/m)=physicalPoint m (Counterexample.axis (2*Delta+d))
      rw [physical_axis]
      congr 1
      ring

/-- Physical scaling of the original Delta,d geometry, without restricting
the real geometry parameters. Positivity/separation enter only the physical
source interpretations below. -/
theorem source_separation_physical_scaling (m Delta d : ℝ) (b : Branch) :
    sourceSeparation (Delta/m) (d/m) b=sourceSeparation Delta d b/m := by
  rcases b with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [sourceSeparation] <;> ring

theorem actual_branch_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta : ℝ) (N : ℕ) (Delta d : ℝ) (b : Branch) :
    actualBranchCoefficient m (theta/m) (rho/m) N (Delta/m) (d/m) b=
      actualBranchCoefficient 1 theta rho N Delta d b := by
  rw [actual_branch_separation_return,actual_branch_separation_return,
    source_separation_physical_scaling,actual_separation_coefficient_physical_scaling hm hrho]

/-- The entire four-amplitude function agrees; this pays every original
LL/RR/LR/RL ordering before determinant, norm, and normalization. -/
theorem actual_four_amplitudes_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta : ℝ) (N : ℕ) (Delta d : ℝ) :
    actualBranchCoefficient m (theta/m) (rho/m) N (Delta/m) (d/m)=
      actualBranchCoefficient 1 theta rho N Delta d := by
  funext b
  exact actual_branch_physical_scaling hm hrho theta N Delta d b

theorem actual_determinant_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta : ℝ) (N : ℕ) (Delta d : ℝ) :
    coefficientDet (actualBranchCoefficient m (theta/m) (rho/m) N (Delta/m) (d/m))=
      coefficientDet (actualBranchCoefficient 1 theta rho N Delta d) := by
  rw [actual_four_amplitudes_physical_scaling hm hrho]

theorem actual_norm_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta : ℝ) (N : ℕ) (Delta d : ℝ) :
    coefficientNorm (actualBranchCoefficient m (theta/m) (rho/m) N (Delta/m) (d/m))=
      coefficientNorm (actualBranchCoefficient 1 theta rho N Delta d) := by
  rw [actual_four_amplitudes_physical_scaling hm hrho]

/-- The original physical source family. These are actual L2 packets. -/
def originalBranchPairs (R Delta d : ℝ) : Branch → Fin 2 → OneParticle :=
  branchPair R (leftSourceCenters Delta) (rightSourceCenters Delta d)

theorem physical_original_pairs_orthonormal {m rho Delta d : ℝ}
    (hm : 0 < m) (hrho : 0 < rho) (hDelta : 2*rho<Delta) (hd : 2*rho<d) :
    ∀ b,Orthonormal ℂ (originalBranchPairs (rho/m) (Delta/m) (d/m) b) := by
  have hD : 2*(rho/m)<Delta/m := by
    convert (div_lt_div_iff_of_pos_right hm).mpr hDelta using 1 <;> ring
  have hd' : 2*(rho/m)<d/m := by
    convert (div_lt_div_iff_of_pos_right hm).mpr hd using 1 <;> ring
  exact (actual_four_source_geometry (div_pos hrho hm) hD hd' m 0 0).1

theorem actual_successful_spin_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta : ℝ) (N : ℕ) (Delta d : ℝ) :
    successfulSpin (freeUnitary m (theta/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m)) N=
    successfulSpin (freeUnitary 1 theta)
      (originalBranchPairs rho Delta d) (originalBranchPairs rho Delta d) N := by
  ext b
  simp only [successful_spin_apply]
  change actualBranchCoefficient m (theta/m) (rho/m) N (Delta/m) (d/m) b/2=
    actualBranchCoefficient 1 theta rho N Delta d b/2
  rw [actual_branch_physical_scaling hm hrho]

theorem actual_success_probability_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta : ℝ) (N : ℕ) (Delta d : ℝ) :
    successProbability (freeUnitary m (theta/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m)) N=
    successProbability (freeUnitary 1 theta)
      (originalBranchPairs rho Delta d) (originalBranchPairs rho Delta d) N := by
  unfold successProbability
  rw [actual_successful_spin_physical_scaling hm hrho]

/-- Equality as vectors, even under the definition's zero-success convention.
The physical normalized interpretation additionally requires positive success. -/
theorem actual_conditional_spin_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta : ℝ) (N : ℕ) (Delta d : ℝ) :
    conditionalSpin (freeUnitary m (theta/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m)) N=
    conditionalSpin (freeUnitary 1 theta)
      (originalBranchPairs rho Delta d) (originalBranchPairs rho Delta d) N := by
  unfold conditionalSpin
  rw [actual_successful_spin_physical_scaling hm hrho]

theorem actual_conditional_readout_physical_scaling {m rho : ℝ} (hm : 0 < m) (hrho : 0 < rho)
    (theta : ℝ) (N : ℕ) (Delta d : ℝ) :
    conditionalDeterminantReadout (freeUnitary m (theta/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m)) N=
    conditionalDeterminantReadout (freeUnitary 1 theta)
      (originalBranchPairs rho Delta d) (originalBranchPairs rho Delta d) N := by
  unfold conditionalDeterminantReadout
  rw [actual_conditional_spin_physical_scaling hm hrho]

/-- Positive success supplies the actual normalized-state interpretation.
The determinant/readout on the physical mass m returns to the original
DIMENSIONLESS D/S, so an independently earned size cannot change with m. -/
theorem actual_normalized_readout_physical_return {m rho : ℝ}
    (hm : 0 < m) (hrho : 0 < rho) (theta : ℝ) (N : ℕ) (Delta d : ℝ)
    (hp : 0 < successProbability (freeUnitary 1 theta)
      (originalBranchPairs rho Delta d) (originalBranchPairs rho Delta d) N) :
    ‖conditionalSpin (freeUnitary m (theta/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m)) N‖=1 ∧
    spinDet (conditionalSpin (freeUnitary m (theta/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m)) N)=
      coefficientDet (actualBranchCoefficient 1 theta rho N Delta d)/
        (coefficientNorm (actualBranchCoefficient 1 theta rho N Delta d):ℂ) ∧
    conditionalDeterminantReadout (freeUnitary m (theta/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m)) N=
      ‖coefficientDet (actualBranchCoefficient 1 theta rho N Delta d)‖/
        coefficientNorm (actualBranchCoefficient 1 theta rho N Delta d) := by
  simp_rw [actual_conditional_spin_physical_scaling hm hrho,
    actual_conditional_readout_physical_scaling hm hrho]
  exact ⟨conditional_spin_normalized _ _ _ N hp,
    conditional_spin_determinant _ _ _ N hp,actual_conditional_readout _ _ _ N hp⟩

/-- A later independently earned dimensionless witness returns to EVERY
physical mass, at exactly the same normalized readout and success. This
conditional transfer does not manufacture that witness or its positivity. -/
theorem positive_readout_bound_returns_to_every_mass {rho : ℝ} (hrho : 0 < rho)
    (theta : ℝ) (N : ℕ) (Delta d epsilon p : ℝ)
    (hp : 0 < successProbability (freeUnitary 1 theta)
      (originalBranchPairs rho Delta d) (originalBranchPairs rho Delta d) N)
    (hread : epsilon ≤ conditionalDeterminantReadout (freeUnitary 1 theta)
      (originalBranchPairs rho Delta d) (originalBranchPairs rho Delta d) N)
    (hsuccess : p ≤ successProbability (freeUnitary 1 theta)
      (originalBranchPairs rho Delta d) (originalBranchPairs rho Delta d) N)
    {m : ℝ} (hm : 0 < m) :
    0 < successProbability (freeUnitary m (theta/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m)) N ∧
    epsilon ≤ conditionalDeterminantReadout (freeUnitary m (theta/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m)) N ∧
    p ≤ successProbability (freeUnitary m (theta/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m))
      (originalBranchPairs (rho/m) (Delta/m) (d/m)) N := by
  simp_rw [actual_success_probability_physical_scaling hm hrho,
    actual_conditional_readout_physical_scaling hm hrho]
  exact ⟨hp,hread,hsuccess⟩

end SixBirdsQGGR.Literature.ActualFreePhysicalScaling
end
