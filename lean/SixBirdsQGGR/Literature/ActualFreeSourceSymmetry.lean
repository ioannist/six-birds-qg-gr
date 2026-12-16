import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.ActualFreeOccupationReturn
import SixBirdsQGGR.Literature.CompleteStationaryExchange

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set FourierTransform
open scoped Topology InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeSourceSymmetry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange
open SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn

def packetWave (xi x : Kernel.E) : ℂ :=
  Complex.exp (((-2*Real.pi*inner ℝ x xi:ℝ):ℂ)*Complex.I)

theorem packet_wave_norm (xi x : Kernel.E) : ‖packetWave xi x‖=1 := by
  simp [packetWave,Complex.norm_exp]

theorem packet_wave_continuous (x : Kernel.E) : Continuous (fun xi =>packetWave xi x) := by
  unfold packetWave
  fun_prop

theorem packet_wave_add (xi x y : Kernel.E) :
    packetWave xi (x+y)=packetWave xi x*packetWave xi y := by
  unfold packetWave
  rw [← Complex.exp_add,inner_add_left]
  congr 1
  push_cast
  ring

theorem packet_wave_neg (xi x : Kernel.E) : packetWave (-xi) x=packetWave xi (-x) := by
  unfold packetWave
  rw [inner_neg_right,inner_neg_left]

theorem packet_wave_star (xi x : Kernel.E) : star (packetWave xi x)=packetWave xi (-x) := by
  unfold packetWave
  simp only [Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,inner_neg_left]
  congr 1
  push_cast
  ring

theorem packet_raw_translate (R : ℝ) (A x : Source.Space) :
    Source.packetRaw R A (x+A)=Source.packetRaw R 0 x := by
  classical
  simp [Source.packetRaw,Set.indicator_apply,Metric.mem_ball,dist_eq_norm]

theorem packet_raw_centered_even (R : ℝ) (x : Source.Space) :
    Source.packetRaw R 0 (-x)=Source.packetRaw R 0 x := by
  classical
  simp [Source.packetRaw,Set.indicator_apply,Metric.mem_ball,dist_eq_norm]

theorem packet_raw_integrable (R : ℝ) (A : Source.Space) :
    Integrable (Source.packetRaw R A) volume := by
  have hs : Function.support (Source.packetRaw R A) ⊆ Metric.closedBall A R := by
    intro x hx
    by_contra hnot
    have hb : x ∉ Metric.ball A R := fun h =>hnot (Metric.ball_subset_closedBall h)
    exact hx (by simp [Source.packetRaw,hb])
  have hi := ((Source.packetRaw_memLp R A).locallyIntegrable
    (by norm_num : (1:ENNReal) ≤ 2)).integrableOn_isCompact (isCompact_closedBall A R)
  exact (integrableOn_iff_integrable_of_support_subset hs).mp hi

def packetTransform (R : ℝ) (A : Source.Space) : Kernel.E → ℂ :=
  𝓕 (Source.packetRaw R A)

theorem packet_transform_integral (R : ℝ) (A : Source.Space) (xi : Kernel.E) :
    packetTransform R A xi=∫ x,packetWave xi x*Source.packetRaw R A x := by
  simp only [packetTransform,Real.fourier_eq',smul_eq_mul,packetWave]

/-- Actual sharp-ball source ordinary Fourier transform agrees a.e. with
the accepted L2 Plancherel representative; no packet weight is changed. -/
theorem packet_transform_ae (R : ℝ) (A : Source.Space) :
    (Kernel.fourier (Source.packet R A):Kernel.E → ℂ)=ᵐ[volume] packetTransform R A := by
  have hi : Integrable (Source.packet R A:Kernel.E → ℂ) volume :=
    (packet_raw_integrable R A).congr (Source.packet_coe R A).symm
  apply (FourierReturn.integralFourier_ae _ hi).trans
  apply ae_of_all
  intro xi
  simp only [packetTransform,Real.fourier_eq,VectorFourier.fourierIntegral]
  apply integral_congr_ae
  filter_upwards [Source.packet_coe R A] with x hx
  rw [hx]

/-- Exact source packet translation under ACTUAL Lebesgue R3 Fourier
integration. The phase retains the source/mathlib2pi convention. -/
theorem packet_transform_translate (R : ℝ) (A : Source.Space) (xi : Kernel.E) :
    packetTransform R A xi=packetWave xi A*packetTransform R 0 xi := by
  rw [packet_transform_integral]
  rw [← integral_add_right_eq_self (fun x =>packetWave xi x*Source.packetRaw R A x) A]
  simp_rw [packet_raw_translate,packet_wave_add]
  rw [packet_transform_integral,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x =>by ring

/-- Reflection is proved from the centered ball, not assumed as a real
Fourier-density condition. No arbitrary rotation library is needed. -/
theorem packet_transform_centered_even (R : ℝ) (xi : Kernel.E) :
    packetTransform R 0 (-xi)=packetTransform R 0 xi := by
  rw [packet_transform_integral,packet_transform_integral]
  calc
    (∫ x,packetWave (-xi) x*Source.packetRaw R 0 x)=
        ∫ x,packetWave xi (-x)*Source.packetRaw R 0 (-x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x =>by
        change packetWave (-xi) x*Source.packetRaw R 0 x=
          packetWave xi (-x)*Source.packetRaw R 0 (-x)
        rw [packet_wave_neg,packet_raw_centered_even]
    _ = _ := integral_neg_eq_self
      (fun x =>packetWave xi x*Source.packetRaw R 0 x) volume

def centeredDensity (R : ℝ) (xi : Kernel.E) : ℂ :=
  star (packetTransform R 0 xi)*packetTransform R 0 xi

theorem centered_density_even (R : ℝ) (xi : Kernel.E) :
    centeredDensity R (-xi)=centeredDensity R xi := by
  simp only [centeredDensity,packet_transform_centered_even]

theorem centered_density_integrable (R : ℝ) : Integrable (centeredDensity R) volume := by
  have hi := L2.integrable_inner (𝕜:=ℂ) (Kernel.fourier (Source.packet R 0))
    (Kernel.fourier (Source.packet R 0))
  apply hi.congr
  filter_upwards [packet_transform_ae R 0] with xi hxi
  simp only [centeredDensity,RCLike.inner_apply',← Complex.star_def,hxi]

theorem free_phase_even (gamma T : ℝ) (xi : Kernel.E) :
    freePhase gamma T (-xi)=freePhase gamma T xi := by
  change Complex.exp (((T*Real.sqrt ((2*Real.pi)^2*‖-xi‖^2+gamma^2):ℝ):ℂ)*Complex.I)=
    Complex.exp (((T*Real.sqrt ((2*Real.pi)^2*‖xi‖^2+gamma^2):ℝ):ℂ)*Complex.I)
  rw [norm_neg]

theorem source_spectral_pair_integrable (gamma T R : ℝ) (h : Source.Space) :
    Integrable (fun xi =>freePhase gamma T xi*packetWave xi h*centeredDensity R xi) volume := by
  apply (centered_density_integrable R).bdd_mul (c:=1)
    (((free_phase_continuous gamma T).mul (packet_wave_continuous h)).aestronglyMeasurable)
  exact ae_of_all _ fun xi =>by
    change ‖freePhase gamma T xi*packetWave xi h‖ ≤ (1:ℝ)
    simpa only [norm_mul,free_phase_norm,packet_wave_norm,one_mul] using
      (le_rfl : (1:ℝ) ≤ 1)

end SixBirdsQGGR.Literature.ActualFreeSourceSymmetry
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped Topology InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeSourceSymmetry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn

/-- Actual one-particle source matrix element, not an inserted radial
function or an assumed symmetry package. Bra centerA, ket centerB. -/
def packetKernel (gamma T R : ℝ) (A B : Source.Space) : ℂ :=
  inner ℂ (Source.packet R A) (freeUnitary gamma T (Source.packet R B))

theorem packet_kernel_integral (gamma T R : ℝ) (A B : Source.Space) :
    packetKernel gamma T R A B=
      ∫ xi,freePhase gamma T xi*packetWave xi (B-A)*centeredDensity R xi := by
  unfold packetKernel
  rw [actual_free_pairing]
  apply integral_congr_ae
  filter_upwards [packet_transform_ae R A,packet_transform_ae R B] with xi hA hB
  rw [hA,hB,packet_transform_translate R A,packet_transform_translate R B]
  simp only [RCLike.inner_apply',← Complex.star_def,star_mul]
  have hw : star (packetWave xi A)*packetWave xi B=packetWave xi (B-A) := by
    rw [packet_wave_star,show B-A=(-A)+B by abel,packet_wave_add]
  calc
    _ = freePhase gamma T xi*(star (packetWave xi A)*packetWave xi B)*
        (star (packetTransform R 0 xi)*packetTransform R 0 xi) := by ring
    _ = _ := by rw [hw]; rfl

/-- Defined as the ACTUAL source packet matrix element at displacementh.
The spectral formula and translation invariance are proved, not fields. -/
def displacementAmplitude (gamma T R : ℝ) (h : Source.Space) : ℂ :=
  packetKernel gamma T R 0 h

theorem actual_kernel_translation (gamma T R : ℝ) (A B : Source.Space) :
    packetKernel gamma T R A B=displacementAmplitude gamma T R (B-A) := by
  rw [packet_kernel_integral,displacementAmplitude,packet_kernel_integral]
  simp only [sub_zero]

theorem displacement_amplitude_even (gamma T R : ℝ) (h : Source.Space) :
    displacementAmplitude gamma T R (-h)=displacementAmplitude gamma T R h := by
  unfold displacementAmplitude
  rw [packet_kernel_integral,packet_kernel_integral]
  simp only [sub_zero]
  rw [← integral_neg_eq_self (fun xi =>
    freePhase gamma T xi*packetWave xi (-h)*centeredDensity R xi) volume]
  apply integral_congr_ae
  exact ae_of_all _ fun xi =>by
    change freePhase gamma T (-xi)*packetWave (-xi) (-h)*centeredDensity R (-xi)=
      freePhase gamma T xi*packetWave xi h*centeredDensity R xi
    rw [free_phase_even,packet_wave_neg,neg_neg,centered_density_even]

/-- TRANSPOSE reciprocity at fixed T, not conjugate/Hermitian symmetry.
Its proof retains the actual complex free phase throughout reflection. -/
theorem actual_kernel_transpose (gamma T R : ℝ) (A B : Source.Space) :
    packetKernel gamma T R A B=packetKernel gamma T R B A := by
  rw [actual_kernel_translation,actual_kernel_translation,
    show A-B= -(B-A) by abel,displacement_amplitude_even]

def diagonalAmplitude (gamma T R : ℝ) : ℂ := packetKernel gamma T R 0 0

theorem actual_common_diagonal (gamma T R : ℝ) (A : Source.Space) :
    packetKernel gamma T R A A=diagonalAmplitude gamma T R := by
  rw [actual_kernel_translation,sub_self]
  rfl

theorem axis_sub (s t : ℝ) : Counterexample.axis (s-t)=Counterexample.axis s-Counterexample.axis t := by
  ext i
  by_cases h : i=0 <;> simp [Counterexample.axis,EuclideanSpace.single_apply,h]

theorem axis_zero : Counterexample.axis 0=0 := by ext i; simp [Counterexample.axis]

theorem axis_neg (r : ℝ) : Counterexample.axis (-r)= -Counterexample.axis r := by
  simpa only [zero_sub,axis_zero] using axis_sub 0 r

def crossAmplitude (gamma T R r : ℝ) : ℂ :=
  displacementAmplitude gamma T R (Counterexample.axis r)

theorem actual_cross_even (gamma T R r : ℝ) :
    crossAmplitude gamma T R (-r)=crossAmplitude gamma T R r := by
  rw [crossAmplitude,axis_neg,displacement_amplitude_even]
  rfl

theorem actual_cross_abs (gamma T R r : ℝ) :
    crossAmplitude gamma T R |r|=crossAmplitude gamma T R r := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
  · rw [abs_of_neg (lt_of_not_ge hr),actual_cross_even]

/-- Actual translated sharp-ball free kernel depends on collinear
SEPARATION. No arbitrary-rotation or point-source approximation used. -/
theorem actual_collinear_kernel (gamma T R s t : ℝ) :
    packetKernel gamma T R (Counterexample.axis s) (Counterexample.axis t)=
      crossAmplitude gamma T R (t-s) := by
  rw [actual_kernel_translation,← axis_sub]
  rfl

theorem actual_collinear_kernel_distance (gamma T R s t : ℝ) :
    packetKernel gamma T R (Counterexample.axis s) (Counterexample.axis t)=
      crossAmplitude gamma T R (dist (Counterexample.axis s) (Counterexample.axis t)) := by
  rw [actual_collinear_kernel,Counterexample.axis_dist,abs_sub_comm]
  exact (actual_cross_abs gamma T R (t-s)).symm

end SixBirdsQGGR.Literature.ActualFreeSourceSymmetry
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped Topology InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeSourceSymmetry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn.PermanentBinomialGrouping

/-- Genuine actual source-Fock matrix element. Neither this coefficient
nor the separation coefficient below is defined as a polynomial. -/
def pairCoefficient (gamma T R : ℝ) (N : ℕ) (A B : Source.Space) : ℂ :=
  occupationCoefficient (freeUnitary gamma T) (actualPair R A B) (actualPair R A B) N

def separationCoefficient (gamma T R : ℝ) (N : ℕ) (r : ℝ) : ℂ :=
  pairCoefficient gamma T R N 0 (Counterexample.axis r)

theorem actual_pair_source_matrix {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) (gamma T : ℝ) (N : ℕ) :
    inner ℂ (sourceIsometry A B hR hsep (ActualOccupationWickReturn.hket N N))
      (gravityOffW gamma T
        (sourceIsometry A B hR hsep (ActualOccupationWickReturn.hket N N)))=
      pairCoefficient gamma T R N A B := by
  rw [source_isometry_hket]
  rfl

/-- Actual independently earned common diagonal and transpose cross
entries are inserted into the genuine P6270 grouped-Fock theorem. -/
theorem actual_pair_coefficient_polynomial (gamma T R : ℝ) (N : ℕ) (A B : Source.Space) :
    pairCoefficient gamma T R N A B=
      ∑ k ∈ Finset.range (N+1),(Nat.choose N k:ℂ)^2*
        diagonalAmplitude gamma T R^(2*(N-k))*
        displacementAmplitude gamma T R (B-A)^(2*k) := by
  let U := freeUnitary gamma T
  let q := actualPair R A B
  have h00 : modeOverlap U q q 0 0=diagonalAmplitude gamma T R := by
    change packetKernel gamma T R A A=_
    exact actual_common_diagonal gamma T R A
  have h11 : modeOverlap U q q 1 1=diagonalAmplitude gamma T R := by
    change packetKernel gamma T R B B=_
    exact actual_common_diagonal gamma T R B
  have h01 : modeOverlap U q q 0 1=displacementAmplitude gamma T R (B-A) := by
    change packetKernel gamma T R A B=_
    exact actual_kernel_translation gamma T R A B
  have h10 : modeOverlap U q q 1 0=displacementAmplitude gamma T R (B-A) := by
    change packetKernel gamma T R B A=_
    rw [← actual_kernel_transpose gamma T R A B,actual_kernel_translation]
  change occupationCoefficient U q q N=_
  rw [occupation_grouped_binomial]
  simp_rw [h00,h11,h01,h10]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← pow_two (diagonalAmplitude gamma T R),
    ← pow_two (displacementAmplitude gamma T R (B-A)),pow_mul,pow_mul]

/-- P6227's full polynomial follows from the ACTUAL free Fock matrix
element, valid even at zeros of a or u. No ratio by a is introduced. -/
theorem actual_separation_polynomial (gamma T R : ℝ) (N : ℕ) (r : ℝ) :
    separationCoefficient gamma T R N r=
      ∑ k ∈ Finset.range (N+1),(Nat.choose N k:ℂ)^2*
        diagonalAmplitude gamma T R^(2*(N-k))*crossAmplitude gamma T R r^(2*k) := by
  rw [separationCoefficient,actual_pair_coefficient_polynomial]
  simp only [sub_zero,crossAmplitude]

theorem separation_N_zero (gamma T R r : ℝ) : separationCoefficient gamma T R 0 r=1 := by
  unfold separationCoefficient pairCoefficient
  exact occupation_vacuum _ _ _

theorem separation_N_one (gamma T R r : ℝ) :
    separationCoefficient gamma T R 1 r=
      diagonalAmplitude gamma T R^2+crossAmplitude gamma T R r^2 := by
  rw [actual_separation_polynomial]
  simp [Finset.sum_range_succ]

theorem actual_collinear_pair_coefficient (gamma T R : ℝ) (N : ℕ) (s t : ℝ) :
    pairCoefficient gamma T R N (Counterexample.axis s) (Counterexample.axis t)=
      separationCoefficient gamma T R N (t-s) := by
  rw [actual_pair_coefficient_polynomial,actual_separation_polynomial]
  rw [← axis_sub]
  rfl

theorem actual_separation_even (gamma T R : ℝ) (N : ℕ) (r : ℝ) :
    separationCoefficient gamma T R N (-r)=separationCoefficient gamma T R N r := by
  rw [actual_separation_polynomial,actual_separation_polynomial]
  simp_rw [actual_cross_even]

def leftSourceCenters (Delta : ℝ) (i : Fin 2) : Source.Space :=
  if i=0 then Counterexample.axis 0 else Counterexample.axis Delta
def rightSourceCenters (Delta d : ℝ) (j : Fin 2) : Source.Space :=
  if j=0 then Counterexample.axis (Delta+d) else Counterexample.axis (2*Delta+d)

theorem arrays_are_original_centers (Delta d : ℝ) :
    leftSourceCenters Delta 0=Counterexample.collinearCenters Delta d 0 ∧
    leftSourceCenters Delta 1=Counterexample.collinearCenters Delta d 1 ∧
    rightSourceCenters Delta d 0=Counterexample.collinearCenters Delta d 2 ∧
    rightSourceCenters Delta d 1=Counterexample.collinearCenters Delta d 3 := by
  simp [leftSourceCenters,rightSourceCenters,Counterexample.collinearCenters,
    Counterexample.centerCoordinate]

theorem actual_branch_separated {R Delta d : ℝ} (hR : 0 < R)
    (hDelta : 2*R < Delta) (hd : 2*R < d) (b : Branch) :
    2*R < dist (leftSourceCenters Delta b.1) (rightSourceCenters Delta d b.2) := by
  rcases b with ⟨i,j⟩
  fin_cases i <;> fin_cases j
  all_goals change 2*R < dist (Counterexample.axis _) (Counterexample.axis _)
  all_goals rw [Counterexample.axis_dist,abs_of_nonpos (by linarith)]
  all_goals linarith

def actualBranchCoefficient (gamma T R : ℝ) (N : ℕ) (Delta d : ℝ) (b : Branch) : ℂ :=
  branchCoefficient (freeUnitary gamma T)
    (branchPair R (leftSourceCenters Delta) (rightSourceCenters Delta d))
    (branchPair R (leftSourceCenters Delta) (rightSourceCenters Delta d)) N b

def sourceSeparation (Delta d : ℝ) (b : Branch) : ℝ :=
  if b.1=0 then (if b.2=0 then Delta+d else 2*Delta+d)
    else (if b.2=0 then d else Delta+d)

theorem actual_branch_separation_return (gamma T R : ℝ) (N : ℕ) (Delta d : ℝ) (b : Branch) :
    actualBranchCoefficient gamma T R N Delta d b=
      separationCoefficient gamma T R N (sourceSeparation Delta d b) := by
  rcases b with ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · change pairCoefficient gamma T R N (Counterexample.axis 0) (Counterexample.axis (Delta+d))=
      separationCoefficient gamma T R N (Delta+d)
    rw [actual_collinear_pair_coefficient,sub_zero]
  · change pairCoefficient gamma T R N (Counterexample.axis 0) (Counterexample.axis (2*Delta+d))=
      separationCoefficient gamma T R N (2*Delta+d)
    rw [actual_collinear_pair_coefficient,sub_zero]
  · change pairCoefficient gamma T R N (Counterexample.axis Delta) (Counterexample.axis (Delta+d))=
      separationCoefficient gamma T R N d
    rw [actual_collinear_pair_coefficient]
    congr 1
    ring
  · change pairCoefficient gamma T R N (Counterexample.axis Delta) (Counterexample.axis (2*Delta+d))=
      separationCoefficient gamma T R N (Delta+d)
    rw [actual_collinear_pair_coefficient]
    congr 1
    ring

/-- Exact original four-source geometry and normalized source modes.
All natural occupations are included; no extra radius/time estimate. -/
theorem actual_four_source_geometry {R Delta d : ℝ} (hR : 0 < R)
    (hDelta : 2*R < Delta) (hd : 2*R < d) (gamma T : ℝ) (N : ℕ) :
    (∀ b : Branch,Orthonormal ℂ
      (branchPair R (leftSourceCenters Delta) (rightSourceCenters Delta d) b)) ∧
    actualBranchCoefficient gamma T R N Delta d (0,0)=separationCoefficient gamma T R N (Delta+d) ∧
    actualBranchCoefficient gamma T R N Delta d (1,1)=separationCoefficient gamma T R N (Delta+d) ∧
    actualBranchCoefficient gamma T R N Delta d (0,1)=separationCoefficient gamma T R N (2*Delta+d) ∧
    actualBranchCoefficient gamma T R N Delta d (1,0)=separationCoefficient gamma T R N d := by
  have h00 := actual_branch_separation_return gamma T R N Delta d (0,0)
  have h11 := actual_branch_separation_return gamma T R N Delta d (1,1)
  have h01 := actual_branch_separation_return gamma T R N Delta d (0,1)
  have h10 := actual_branch_separation_return gamma T R N Delta d (1,0)
  simp only [sourceSeparation,Prod.fst,Prod.snd,ite_true,
    show (1:Fin 2)≠0 by decide,ite_false] at h00 h11 h01 h10
  exact ⟨fun b =>actual_pair_orthonormal _ _ hR (actual_branch_separated hR hDelta hd b),
    h00,h11,h01,h10⟩

/-- The determinant and norm consumed by the P6227 heat/readout argument
are now the ACTUAL source four amplitudes, before any heat claim. -/
theorem actual_source_determinant_geometry (gamma T R : ℝ) (N : ℕ) (Delta d : ℝ) :
    coefficientDet (actualBranchCoefficient gamma T R N Delta d)=
      separationCoefficient gamma T R N (Delta+d)^2-
        separationCoefficient gamma T R N (2*Delta+d)*separationCoefficient gamma T R N d := by
  unfold coefficientDet
  simp only [actual_branch_separation_return,sourceSeparation,Prod.fst,Prod.snd,ite_true,
    show (1:Fin 2)≠0 by decide,ite_false]
  ring

theorem actual_source_norm_geometry (gamma T R : ℝ) (N : ℕ) (Delta d : ℝ) :
    coefficientNorm (actualBranchCoefficient gamma T R N Delta d)=
      2*‖separationCoefficient gamma T R N (Delta+d)‖^2+
        ‖separationCoefficient gamma T R N (2*Delta+d)‖^2+
        ‖separationCoefficient gamma T R N d‖^2 := by
  rw [coefficient_norm_four]
  simp only [actual_branch_separation_return,sourceSeparation,Prod.fst,Prod.snd,ite_true,
    show (1:Fin 2)≠0 by decide,ite_false]
  ring

end SixBirdsQGGR.Literature.ActualFreeSourceSymmetry
end
