import SixBirdsQGGR.Entropy.VonNeumann

/-! Actual diagonal densities and their intrinsic entropy derivative. The
local normalization law derives the trace correction's cancellation; the
probability derivatives and nonzero reference entries are supplied separately. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR
variable {I : Type*} [Fintype I] [DecidableEq I]

def Density.diagonal (p : I → ℝ) (hp : ∀ i,0≤p i) (hn : ∑ i,p i=1) : Density I where
  matrix := Matrix.diagonal (fun i => (p i:ℂ))
  positive := Matrix.posSemidef_diagonal_iff.mpr (fun i => Complex.zero_le_real.mpr (hp i))
  trace_one := by
    rw [Matrix.trace_diagonal,← Complex.ofReal_sum,hn]
    rfl

theorem diagonal_entropy_sum (p : I → ℝ) :
    vonNeumannEntropy (Matrix.diagonal (fun i => (p i:ℂ)))=∑ i,Real.negMulLog (p i) := by
  rw [vonNeumannEntropy_diagonal]
  simp only [Real.negMulLog,neg_mul,Finset.sum_neg_distrib]

theorem diagonal_entropy_hasDerivAt (p : ℝ → I → ℝ) (dp : I → ℝ) (t : ℝ)
    (hd : ∀ i,HasDerivAt (fun s => p s i) (dp i) t)
    (hp : ∀ i,p t i≠0) (hn : ∀ᶠ s in nhds t,∑ i,p s i=1) :
    HasDerivAt (fun s => vonNeumannEntropy (Matrix.diagonal (fun i => (p s i:ℂ))))
      (-∑ i,dp i*Real.log (p t i)) t := by
  have hz : ∑ i,dp i=0 := by
    have h := HasDerivAt.fun_sum (fun i (_ : i∈(Finset.univ : Finset I)) => hd i)
    have hc : HasDerivAt (fun s => ∑ i,p s i) 0 t := by
      apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
      exact hn
    exact h.unique hc
  have h := HasDerivAt.fun_sum (fun i (_ : i∈(Finset.univ : Finset I)) =>
    (Real.hasDerivAt_negMulLog (hp i)).comp t (hd i))
  have he : (∑ i,(-Real.log (p t i)-1)*dp i)= -∑ i,dp i*Real.log (p t i) := by
    calc
      _ = ∑ i,(-(dp i*Real.log (p t i))-dp i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,hz,sub_zero]
  rw [he] at h
  simpa only [diagonal_entropy_sum] using h

end SixBirdsQGGR
