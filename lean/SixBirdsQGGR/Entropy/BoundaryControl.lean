import SixBirdsQGGR.Entropy.DiagonalCurve
import SixBirdsQGGR.Foundation.MatrixRank
import SixBirdsQGGR.Entropy.SupportedLog
import SixBirdsQGGR.Entropy.DiagonalCalculus

/-! The original changing-support boundary diag(1-t,t). Its intrinsic
entropy has no finite right derivative at zero, despite a zero endpoint
supported-log pairing. No fixed positive support hypothesis is asserted. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open Filter Topology Set
namespace SixBirdsQGGR.EntropyControl

def boundaryProbability (t : ℝ) : Fin 2 → ℝ := ![1-t,t]
def boundaryMatrix (t : ℝ) : CMatrix (Fin 2) (Fin 2) :=
  Matrix.diagonal (fun i => (boundaryProbability t i:ℂ))
def boundaryTangent : CMatrix (Fin 2) (Fin 2) := Matrix.diagonal ![-1,1]
def boundaryEntropy (t : ℝ) : ℝ := vonNeumannEntropy (boundaryMatrix t)

def boundaryState (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : Density (Fin 2) :=
  Density.diagonal (boundaryProbability t)
    (by intro i; fin_cases i <;> simp [boundaryProbability] <;> linarith [ht.1,ht.2])
    (by simp [boundaryProbability,Fin.sum_univ_succ])

theorem boundaryState_matrix (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    (boundaryState t ht).matrix=boundaryMatrix t := rfl

theorem boundaryMatrix_affine (t : ℝ) : boundaryMatrix t=boundaryMatrix 0+t • boundaryTangent := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boundaryMatrix,boundaryProbability,boundaryTangent,Complex.real_smul] <;> push_cast <;> ring

theorem boundaryEntropy_eq (t : ℝ) :
    boundaryEntropy t=Real.negMulLog (1-t)+Real.negMulLog t := by
  simp [boundaryEntropy,boundaryMatrix,diagonal_entropy_sum,boundaryProbability,Fin.sum_univ_succ]

theorem boundaryEntropy_zero : boundaryEntropy 0=0 := by simp [boundaryEntropy_eq]

theorem boundaryEntropy_continuous : Continuous boundaryEntropy := by
  have he : boundaryEntropy=fun t => Real.negMulLog (1-t)+Real.negMulLog t :=
    funext boundaryEntropy_eq
  rw [he]
  exact (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).add
    Real.continuous_negMulLog

theorem boundaryEntropy_hasDerivAt (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt boundaryEntropy (Real.log (1-t)-Real.log t) t := by
  have h := ((Real.hasDerivAt_negMulLog (show 1-t≠0 by linarith [ht.2])).comp t
    ((hasDerivAt_id t).const_sub 1)).add (Real.hasDerivAt_negMulLog (ne_of_gt ht.1))
  convert h using 1
  · exact funext boundaryEntropy_eq
  · ring

theorem boundaryEntropy_deriv_tendsto_atTop :
    Tendsto (deriv boundaryEntropy) (𝓝[>] 0) atTop := by
  have hc : Tendsto (fun t : ℝ => Real.log (1-t)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => Real.log (1-t)) 0 :=
      (continuous_const.sub continuous_id).continuousAt.log (by norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun t : ℝ => Real.log (1-t)-Real.log t) (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg] using
      hc.add_atTop (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  apply hl.congr'
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0,t<1 :=
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin,hu] with t ht hu
  exact (boundaryEntropy_hasDerivAt t ⟨ht,hu⟩).deriv.symm

theorem boundaryEntropy_not_differentiableWithinAt :
    ¬ DifferentiableWithinAt ℝ boundaryEntropy (Ioi 0) 0 :=
  not_differentiableWithinAt_of_deriv_tendsto_atTop_Ioi boundaryEntropy
    boundaryEntropy_deriv_tendsto_atTop

theorem boundaryEntropy_no_finite_right_derivative (d : ℝ) :
    ¬ HasDerivWithinAt boundaryEntropy d (Ioi 0) 0 :=
  fun h => boundaryEntropy_not_differentiableWithinAt h.differentiableWithinAt

theorem boundary_endpoint_supportedLog : supportedLog (boundaryMatrix 0)=0 := by
  simp only [boundaryMatrix,supportedLog,cfc_real_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [boundaryProbability]

theorem boundary_endpoint_modular_pairing :
    (Matrix.trace (boundaryTangent*(-supportedLog (boundaryMatrix 0)))).re=0 := by
  simp [boundary_endpoint_supportedLog]

theorem boundary_rank_zero : (boundaryMatrix 0).rank=1 := by
  rw [boundaryMatrix,Matrix.rank_diagonal]
  have he : {i : Fin 2 | (boundaryProbability 0 i:ℂ)≠0}=({0} : Set (Fin 2)) := by
    ext i
    fin_cases i <;> norm_num [boundaryProbability]
  calc
    _ = Fintype.card ({0} : Set (Fin 2)) := Fintype.card_congr (Equiv.setCongr he)
    _ = 1 := by simp

theorem boundary_rank_interior (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : (boundaryMatrix t).rank=2 := by
  have hp : ∀ i,0<boundaryProbability t i := by
    intro i
    fin_cases i <;> simp [boundaryProbability] <;> linarith [ht.1,ht.2]
  exact matrix_rank_positive_diagonal _ hp

theorem boundary_rank_jump (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    (boundaryMatrix 0).rank=1 ∧ (boundaryMatrix t).rank=2 :=
  ⟨boundary_rank_zero,boundary_rank_interior t ht⟩

/-- Even allowing the embedding to move, one carrier with positive base
coordinate matrix cannot factor both the endpoint and an interior state.
The second embedding need not be isometric for this obstruction. -/
theorem boundary_no_same_positive_support {I : Type*} [Fintype I] [DecidableEq I]
    (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) (E₀ Eₜ : CMatrix (Fin 2) I) (M₀ Mₜ : CMatrix I I)
    (hE : IsEncoding E₀) (hM : M₀.PosDef)
    (h₀ : boundaryMatrix 0=E₀*M₀*E₀ᴴ) (hₜ : boundaryMatrix t=Eₜ*Mₜ*Eₜᴴ) : False := by
  have hc : Fintype.card I=1 := by
    have h := boundary_rank_zero
    rw [h₀,matrix_rank_isometric_sandwich E₀ hE M₀,Matrix.rank_of_isUnit M₀ hM.isUnit] at h
    exact h
  have hb : (Eₜ*Mₜ*Eₜᴴ).rank≤Fintype.card I :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  rw [← hₜ,boundary_rank_interior t ht,hc] at hb
  norm_num at hb

end SixBirdsQGGR.EntropyControl
