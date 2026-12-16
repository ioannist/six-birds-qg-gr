import SixBirdsQGGR.Cuts.Compatibility
import SixBirdsQGGR.Foundation.Traceless

noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace SixBirdsQGGR.ModularCut

variable {ι κ E : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype E]

def hsOne : HS.HermitianSpace κ :=
  HS.hermitianEquiv κ ⟨1,by change (1 : CMatrix κ κ)ᴴ=1; simp⟩

theorem inner_hsOne (v : HS.HermitianSpace κ) :
    inner ℝ v hsOne=HS.realTrace κ v := by
  rw [HS.inner_eq_trace]
  change (Matrix.trace (HS.toMatrix v*1)).re=_
  rw [Matrix.mul_one]
  rfl

theorem modularCovector_inner (σ : Density ι)
    (R : HS.HermitianSpace κ →L[ℝ] HS.HermitianSpace ι) (v : HS.HermitianSpace κ) :
    modularCovector σ (hsToSelfAdjoint.comp R) v=inner ℝ (R v) (hsModular σ) := by
  rw [modularCovector_apply,HS.inner_eq_trace,hsModular_matrix]
  rfl

/-- The sufficient operator decomposition is an explicit hypothesis. It is not
asserted necessary, and the identity and tangent-annihilator terms are retained. -/
theorem sufficient_operator_bridge (σ : Density ι)
    (R : HS.HermitianSpace κ →L[ℝ] HS.HermitianSpace ι)
    (y : E → ℝ) (C : E → HS.HermitianSpace κ) (ell : ℝ) (N : HS.HermitianSpace κ)
    (hoperator : R.adjoint (hsModular σ)=(∑ e, y e • C e)+ell • hsOne+N)
    (v : HS.HermitianSpace κ) (htrace : HS.realTrace κ v=0)
    (hannihilator : inner ℝ v N=0) :
    modularCovector σ (hsToSelfAdjoint.comp R) v=∑ e, y e*inner ℝ v (C e) := by
  rw [modularCovector_inner,← ContinuousLinearMap.adjoint_inner_right,hoperator]
  rw [inner_add_right,inner_add_right,inner_smul_right,inner_hsOne,htrace,hannihilator]
  simp only [inner_sum,inner_smul_right,mul_zero,add_zero]

variable {A T V : Type*} [Fintype A] [Fintype T] [DecidableEq T]
  [Fintype V] [DecidableEq V]
variable {δ : A → Type*} [∀ a, Fintype (δ a)] [∀ a, DecidableEq (δ a)]

theorem operator_bridge_compatibility (G : CutGraph.Graph V E) (boundary : Finset V)
    (region : A → Finset V) (active : ∀ a, CutGraph.Cut boundary (region a))
    (c : E → ℝ)
    (hc : ∀ a, c ∈ FiniteCuts.rowChamber (CutGraph.incidence G boundary (region a)) (active a))
    (σ : ∀ a, Density (δ a)) (hσ : ∀ a, (σ a).matrix.PosDef)
    (R : ∀ a, HS.HermitianSpace κ →L[ℝ] HS.HermitianSpace (δ a))
    (J : (T → ℝ) →L[ℝ] HS.HermitianSpace κ)
    (hJ : ∀ v, HS.realTrace κ (J v)=0)
    (hR : ∀ a v, Matrix.trace (HS.toMatrix (R a (J v)))=0)
    (B : (T → ℝ) →L[ℝ] (E → ℝ))
    (C : E → HS.HermitianSpace κ) (ell : A → ℝ) (N : A → HS.HermitianSpace κ)
    (hB : ∀ v e, B v e=inner ℝ (J v) (C e))
    (hoperator : ∀ a, (R a).adjoint (hsModular (σ a))=
      (∑ e, CutGraph.incidence G boundary (region a) (active a) e • C e)+ell a • hsOne+N a)
    (hN : ∀ a v, inner ℝ (J v) (N a)=0) :
    ∀ a v, deriv (entropyAlong (σ a) (hsToSelfAdjoint.comp ((R a).comp J)) v) 0=
      deriv (fun t : ℝ => CutGraph.minCut G boundary (region a) (c+t • B v)) 0 := by
  let S := fun a => hsToSelfAdjoint.comp ((R a).comp J)
  have hS : ∀ a v, Matrix.trace (S a v : CMatrix (δ a) (δ a))=0 := hR
  have hrows : ∀ a v, modularCovector (σ a) (S a) v=
      ∑ e, CutGraph.incidence G boundary (region a) (active a) e*B v e := by
    intro a v
    have h := sufficient_operator_bridge (σ a) (R a)
      (CutGraph.incidence G boundary (region a) (active a)) C (ell a) (N a)
      (hoperator a) (J v) (hJ v) (hN a v)
    simpa only [S,modularCovector,ContinuousLinearMap.comp_apply,hB] using h
  apply (compatibility_iff G boundary region active c hc σ hσ S hS B).mpr
  exact (coordinate_compatibility _ _ B).mp hrows

end SixBirdsQGGR.ModularCut
