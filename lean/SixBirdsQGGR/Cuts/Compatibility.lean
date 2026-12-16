import SixBirdsQGGR.Cuts.Derivative
import SixBirdsQGGR.Cuts.Coordinates
import SixBirdsQGGR.Cuts.Response

/-! Modular-cut compatibility on every declared finite region and tangent.
B is an independently supplied capacity derivative map. The rows below are
derived from actual entropy and all-cut min-cut derivatives. -/

noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixBirdsQGGR.ModularCut

variable {A T E V : Type*} [Fintype A] [Fintype T] [DecidableEq T]
  [Fintype E] [Fintype V] [DecidableEq V]
variable {ι : A → Type*} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]

def cutMatrix (G : CutGraph.Graph V E) (boundary : Finset V)
    (region : A → Finset V) (active : ∀ a, CutGraph.Cut boundary (region a)) : Matrix A E ℝ :=
  fun a e => CutGraph.incidence G boundary (region a) (active a) e

def modularMatrix (σ : ∀ a, Density (ι a))
    (R : ∀ a, (T → ℝ) →L[ℝ] EntropyVariation.SelfAdjointMatrix (ι a)) : Matrix A T ℝ :=
  fun a i => coordinates (modularCovector (σ a) (R a)) i

theorem compatibility_iff (G : CutGraph.Graph V E) (boundary : Finset V)
    (region : A → Finset V) (active : ∀ a, CutGraph.Cut boundary (region a))
    (c : E → ℝ)
    (hc : ∀ a, c ∈ FiniteCuts.rowChamber (CutGraph.incidence G boundary (region a)) (active a))
    (σ : ∀ a, Density (ι a)) (hσ : ∀ a, (σ a).matrix.PosDef)
    (R : ∀ a, (T → ℝ) →L[ℝ] EntropyVariation.SelfAdjointMatrix (ι a))
    (hR : ∀ a v, Matrix.trace (R a v : CMatrix (ι a) (ι a))=0)
    (B : (T → ℝ) →L[ℝ] (E → ℝ)) :
    (∀ a v, deriv (entropyAlong (σ a) (R a) v) 0=
      deriv (fun t : ℝ => CutGraph.minCut G boundary (region a) (c+t • B v)) 0) ↔
    modularMatrix σ R=cutMatrix G boundary region active*
      capacityCoordinates B := by
  have hs : ∀ a v, deriv (entropyAlong (σ a) (R a) v) 0=
      modularCovector (σ a) (R a) v := fun a v =>
    (entropyAlong_hasDerivAt (σ a) (hσ a) (R a) (hR a) v).deriv
  have hf : ∀ a v,
      deriv (fun t : ℝ => CutGraph.minCut G boundary (region a) (c+t • B v)) 0=
        ∑ e, CutGraph.incidence G boundary (region a) (active a) e*B v e := fun a v =>
    (CutGraph.minCut_capacity_derivative G boundary (region a) (active a) c (hc a) B v).deriv
  simp_rw [hs,hf]
  exact coordinate_compatibility _ _ B

theorem compatibility_residual (G : CutGraph.Graph V E) (boundary : Finset V)
    (region : A → Finset V) (active : ∀ a, CutGraph.Cut boundary (region a))
    (c : E → ℝ)
    (hc : ∀ a, c ∈ FiniteCuts.rowChamber (CutGraph.incidence G boundary (region a)) (active a))
    (σ : ∀ a, Density (ι a)) (hσ : ∀ a, (σ a).matrix.PosDef)
    (R : ∀ a, (T → ℝ) →L[ℝ] EntropyVariation.SelfAdjointMatrix (ι a))
    (hR : ∀ a v, Matrix.trace (R a v : CMatrix (ι a) (ι a))=0)
    (B : (T → ℝ) →L[ℝ] (E → ℝ)) (a : A) (v : T → ℝ) :
    deriv (entropyAlong (σ a) (R a) v) 0-
      deriv (fun t : ℝ => CutGraph.minCut G boundary (region a) (c+t • B v)) 0=
    ∑ i, (modularMatrix σ R-
      cutMatrix G boundary region active*capacityCoordinates B) a i*v i := by
  rw [(entropyAlong_hasDerivAt (σ a) (hσ a) (R a) (hR a) v).deriv,
    (CutGraph.minCut_capacity_derivative G boundary (region a) (active a) c (hc a) B v).deriv,
    covector_coordinates]
  simp only [modularMatrix,Matrix.sub_apply,Matrix.mul_apply,sub_mul,Finset.sum_sub_distrib]
  congr 1
  simp_rw [capacity_coordinates B v,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro i _
  simp [cutMatrix,mul_comm,mul_left_comm]

/-- A failed row has an actual basis tangent witnessing unequal derivatives.
The corresponding affine state family is lawful locally by entropyAlong_admissible. -/
theorem incompatibility_witness (G : CutGraph.Graph V E) (boundary : Finset V)
    (region : A → Finset V) (active : ∀ a, CutGraph.Cut boundary (region a))
    (c : E → ℝ)
    (hc : ∀ a, c ∈ FiniteCuts.rowChamber (CutGraph.incidence G boundary (region a)) (active a))
    (σ : ∀ a, Density (ι a)) (hσ : ∀ a, (σ a).matrix.PosDef)
    (R : ∀ a, (T → ℝ) →L[ℝ] EntropyVariation.SelfAdjointMatrix (ι a))
    (hR : ∀ a v, Matrix.trace (R a v : CMatrix (ι a) (ι a))=0)
    (B : (T → ℝ) →L[ℝ] (E → ℝ))
    (hne : modularMatrix σ R≠
      cutMatrix G boundary region active*capacityCoordinates B) :
    ∃ a i, deriv (entropyAlong (σ a) (R a) (Pi.single i 1)) 0≠
      deriv (fun t : ℝ => CutGraph.minCut G boundary (region a) (c+t • B (Pi.single i 1))) 0 := by
  classical
  by_contra h
  push_neg at h
  apply hne
  ext a i
  have hi := h a i
  rw [(entropyAlong_hasDerivAt (σ a) (hσ a) (R a) (hR a) (Pi.single i 1)).deriv,
    (CutGraph.minCut_capacity_derivative G boundary (region a) (active a) c (hc a) B
      (Pi.single i 1)).deriv] at hi
  exact hi

variable {κ : A → Type*} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]

/-- The same iff for actual rank-deficient regional states on declared fixed supports. -/
theorem supported_compatibility_iff (G : CutGraph.Graph V E) (boundary : Finset V)
    (region : A → Finset V) (active : ∀ a, CutGraph.Cut boundary (region a))
    (c : E → ℝ)
    (hc : ∀ a, c ∈ FiniteCuts.rowChamber (CutGraph.incidence G boundary (region a)) (active a))
    (σ : ∀ a, Density (ι a)) (hσ : ∀ a, (σ a).matrix.PosDef)
    (R : ∀ a, (T → ℝ) →L[ℝ] EntropyVariation.SelfAdjointMatrix (ι a))
    (hR : ∀ a v, Matrix.trace (R a v : CMatrix (ι a) (ι a))=0)
    (W : ∀ a, CMatrix (κ a) (ι a)) (hW : ∀ a, IsEncoding (W a))
    (B : (T → ℝ) →L[ℝ] (E → ℝ)) :
    (∀ a v, deriv (supportedEntropyAlong (W a) (σ a) (R a) v) 0=
      deriv (fun t : ℝ => CutGraph.minCut G boundary (region a) (c+t • B v)) 0) ↔
    modularMatrix σ R=cutMatrix G boundary region active*
      capacityCoordinates B := by
  have hs : ∀ a v, deriv (supportedEntropyAlong (W a) (σ a) (R a) v) 0=
      modularCovector (σ a) (R a) v := fun a v =>
    (supportedEntropyAlong_hasDerivAt (W a) (hW a) (σ a) (hσ a) (R a) (hR a) v).deriv
  have hf : ∀ a v,
      deriv (fun t : ℝ => CutGraph.minCut G boundary (region a) (c+t • B v)) 0=
        ∑ e, CutGraph.incidence G boundary (region a) (active a) e*B v e := fun a v =>
    (CutGraph.minCut_capacity_derivative G boundary (region a) (active a) c (hc a) B v).deriv
  simp_rw [hs,hf]
  exact coordinate_compatibility _ _ B

end SixBirdsQGGR.ModularCut
