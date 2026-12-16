import SixBirdsQGGR.Replica.Gradient.Weights
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The Gibbs vector is identified with the derivative of the actual original
logsumexp. Ambient capacities range over all R^E, including orthant boundary
points. No incidence/boundary assumption is needed for differentiability. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.SoftMinGradient
open Real
variable {J E : Type*} [Fintype J] [Nonempty J] [Fintype E]
local instance : DecidableEq E := Classical.decEq E

/-- Candidate coefficient vector; the derivative identification is proved below. -/
def gibbsVector (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) : E → ℝ :=
  fun e => ∑ j,weight (IncidenceSoftMin.costs Y c) ε j*Y j e

def partitionDerivative (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) : (E → ℝ) →L[ℝ] ℝ :=
  ∑ j, exp (-IncidenceSoftMin.costs Y c j/ε) • (-(ε⁻¹) • FiniteCuts.cost (Y j))

theorem exponential_cost_hasFDerivAt (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (j : J) :
    HasFDerivAt (fun d => exp (-IncidenceSoftMin.costs Y d j/ε))
      (exp (-IncidenceSoftMin.costs Y c j/ε) • (-(ε⁻¹) • FiniteCuts.cost (Y j))) c := by
  have h := (((FiniteCuts.cost (Y j)).hasFDerivAt (x := c)).const_mul (-(ε⁻¹))).exp
  simpa only [IncidenceSoftMin.costs,FiniteCuts.cost_apply,div_eq_mul_inv,neg_mul,mul_neg,mul_comm] using h

theorem partition_hasFDerivAt (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) :
    HasFDerivAt (fun d => IncidenceSoftMin.partition Y d ε) (partitionDerivative Y c ε) c := by
  exact HasFDerivAt.fun_sum (fun j _ => exponential_cost_hasFDerivAt Y c ε j)

theorem derivative_map_identity (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (hε : ε ≠ 0) :
    (-ε) • ((IncidenceSoftMin.partition Y c ε)⁻¹ • partitionDerivative Y c ε) =
      FiniteCuts.cost (gibbsVector Y c ε) := by
  ext h
  simp only [ContinuousLinearMap.smul_apply,partitionDerivative,ContinuousLinearMap.sum_apply,
    smul_eq_mul,FiniteCuts.cost_apply,gibbsVector]
  rw [Finset.mul_sum,Finset.mul_sum]
  calc
    (∑ j,-ε*((IncidenceSoftMin.partition Y c ε)⁻¹*
      (exp (-IncidenceSoftMin.costs Y c j/ε)*(-(ε⁻¹)*(∑ e,Y j e*h e))))) =
      ∑ j,weight (IncidenceSoftMin.costs Y c) ε j*(∑ e,Y j e*h e) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold weight
        change _ = exp (-IncidenceSoftMin.costs Y c j/ε)/IncidenceSoftMin.partition Y c ε*(∑ e,Y j e*h e)
        field_simp [hε]
    _ = _ := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Actual full real Frechet derivative, not a definition of a desired gradient. -/
theorem freeEnergy_hasFDerivAt (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (hε : 0 < ε) :
    HasFDerivAt (fun d => IncidenceSoftMin.freeEnergy Y d ε)
      (FiniteCuts.cost (gibbsVector Y c ε)) c := by
  have hp : 0 < IncidenceSoftMin.partition Y c ε :=
    FiniteSoftMin.partition_positive (IncidenceSoftMin.costs Y c) ε
  have hd := ((partition_hasFDerivAt Y c ε).log hp.ne').const_mul (-ε)
  rw [derivative_map_identity Y c ε hε.ne'] at hd
  exact hd

theorem actual_fderiv_return (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (hε : 0 < ε) :
    fderiv ℝ (fun d => IncidenceSoftMin.freeEnergy Y d ε) c =
      FiniteCuts.cost (gibbsVector Y c ε) := (freeEnergy_hasFDerivAt Y c ε hε).fderiv

theorem line_hasDerivAt (Y : J → E → ℝ) (c h : E → ℝ) (ε : ℝ) (hε : 0 < ε) :
    HasDerivAt (fun t : ℝ => IncidenceSoftMin.freeEnergy Y (c+t • h) ε)
      (∑ e,gibbsVector Y c ε e*h e) 0 := by
  have hf : HasDerivAt (fun t : ℝ => c+t • h) h 0 := by
    simpa only [Pi.add_apply,zero_add,one_smul] using (hasDerivAt_const (0 : ℝ) c).add ((hasDerivAt_id (0 : ℝ)).smul_const h)
  exact (freeEnergy_hasFDerivAt Y c ε hε).comp_hasDerivAt_of_eq 0 hf (by simp)

def coordinateVector (e : E) : E → ℝ := fun d => if d=e then 1 else 0

/-- Each actual coordinate derivative equals the corresponding Gibbs average. -/
theorem coordinate_derivative (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (hε : 0 < ε) (e : E) :
    deriv (fun t : ℝ => IncidenceSoftMin.freeEnergy Y (c+t • coordinateVector e) ε) 0 =
      gibbsVector Y c ε e := by
  classical
  rw [(line_hasDerivAt Y c (coordinateVector e) ε hε).deriv]
  simp [coordinateVector,mul_ite]

end SixBirdsQGGR.Replica.SoftMinGradient
