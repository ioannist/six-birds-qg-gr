import Mathlib

noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.ModularCut

variable {T A E : Type*} [Fintype T] [DecidableEq T] [Fintype E]

def coordinates (f : (T → ℝ) →L[ℝ] ℝ) : T → ℝ := fun i => f (Pi.single i 1)

theorem covector_coordinates (f : (T → ℝ) →L[ℝ] ℝ) (v : T → ℝ) :
    f v=∑ i, coordinates f i*v i := by
  have hv : (∑ i : T, v i • (Pi.single i (1 : ℝ) : T → ℝ))=v := by
    ext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  calc
    f v=f (∑ i : T, v i • (Pi.single i (1 : ℝ) : T → ℝ)) := congrArg f hv.symm
    _ = _ := by simp [coordinates,map_sum,mul_comm]

def capacityCoordinates (B : (T → ℝ) →L[ℝ] (E → ℝ)) : Matrix E T ℝ :=
  fun e i => B (Pi.single i 1) e

theorem capacity_coordinates (B : (T → ℝ) →L[ℝ] (E → ℝ)) (v : T → ℝ) (e : E) :
    B v e=∑ i, capacityCoordinates B e i*v i := by
  simpa [coordinates,capacityCoordinates] using
    covector_coordinates ((ContinuousLinearMap.proj e).comp B) v

theorem coordinate_compatibility (K : A → (T → ℝ) →L[ℝ] ℝ)
    (Y : Matrix A E ℝ) (B : (T → ℝ) →L[ℝ] (E → ℝ)) :
    (∀ a v, K a v=∑ e, Y a e*B v e) ↔
      (fun a i => coordinates (K a) i)=Y*capacityCoordinates B := by
  constructor
  · intro h
    ext a i
    exact h a (Pi.single i 1)
  · intro h a v
    rw [covector_coordinates]
    simp_rw [capacity_coordinates B v]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hi := congrFun (congrFun h a) i
    change coordinates (K a) i=∑ e, Y a e*capacityCoordinates B e i at hi
    rw [hi,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    ring

theorem coordinate_compatibility_equiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (basis : (T → ℝ) ≃L[ℝ] X) (K : A → X →L[ℝ] ℝ)
    (Y : Matrix A E ℝ) (B : X →L[ℝ] (E → ℝ)) :
    (∀ a v, K a v=∑ e, Y a e*B v e) ↔
      (fun a i => coordinates ((K a).comp basis.toContinuousLinearMap) i)=
        Y*capacityCoordinates (B.comp basis.toContinuousLinearMap) := by
  have hc := coordinate_compatibility (fun a => (K a).comp basis.toContinuousLinearMap)
    Y (B.comp basis.toContinuousLinearMap)
  constructor
  · intro h
    exact hc.mp (fun a v => h a (basis v))
  · intro h a v
    obtain ⟨w,rfl⟩ := basis.surjective v
    exact (hc.mpr h) a w

end SixBirdsQGGR.ModularCut
