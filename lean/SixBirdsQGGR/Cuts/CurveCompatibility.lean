import SixBirdsQGGR.Cuts.Compatibility

/-! Return to arbitrary differentiable state and capacity families on an
original tangent space. The declared coordinate equivalence is used in both
directions; no affine-family restriction or entropy-fitted B is imposed. -/

noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology

namespace SixBirdsQGGR.ModularCut

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem state_curve_derivative (W : CMatrix κ ι) (hW : IsEncoding W)
    (σ : Density ι) (hσ : σ.matrix.PosDef)
    (R : X →L[ℝ] EntropyVariation.SelfAdjointMatrix ι) (v : X)
    (ρ : ℝ → EntropyVariation.SelfAdjointMatrix ι)
    (hρ : HasDerivAt ρ (R v) 0) (hbase : ρ 0=densitySelfAdjoint σ)
    (hnorm : ∀ᶠ t in 𝓝 0, Matrix.trace (ρ t : CMatrix ι ι)=1) :
    HasDerivAt (fun t => vonNeumannEntropy (W*(ρ t : CMatrix ι ι)*Wᴴ))
      (modularCovector σ R v) 0 := by
  have hpos : (ρ 0 : CMatrix ι ι).PosDef := by simpa [hbase,densitySelfAdjoint] using hσ
  have hd := EntropyVariation.supported_entropy_hasDerivAt W hW ρ (R v) 0 hρ hpos hnorm
  rw [EntropyVariation.encoded_modular_pair W hW _ _
    (EntropyVariation.selfAdjoint_isHermitian (ρ 0)),hbase] at hd
  simpa only [modularCovector_apply,densitySelfAdjoint] using hd

variable {A E T V : Type*} [Fintype A] [Fintype E] [Fintype T] [DecidableEq T]
  [Fintype V] [DecidableEq V]
variable {δ η : A → Type*} [∀ a, Fintype (δ a)] [∀ a, DecidableEq (δ a)]
  [∀ a, Fintype (η a)] [∀ a, DecidableEq (η a)]

theorem curve_compatibility_iff (G : CutGraph.Graph V E) (boundary : Finset V)
    (region : A → Finset V) (active : ∀ a, CutGraph.Cut boundary (region a))
    (c : E → ℝ)
    (hc : ∀ a, c ∈ FiniteCuts.rowChamber (CutGraph.incidence G boundary (region a)) (active a))
    (σ : ∀ a, Density (δ a)) (hσ : ∀ a, (σ a).matrix.PosDef)
    (R : ∀ a, X →L[ℝ] EntropyVariation.SelfAdjointMatrix (δ a))
    (W : ∀ a, CMatrix (η a) (δ a)) (hW : ∀ a, IsEncoding (W a))
    (ρ : ∀ a, X → ℝ → EntropyVariation.SelfAdjointMatrix (δ a))
    (hρ : ∀ a v, HasDerivAt (ρ a v) (R a v) 0)
    (hbase : ∀ a v, ρ a v 0=densitySelfAdjoint (σ a))
    (hnorm : ∀ a v, ∀ᶠ t in 𝓝 0, Matrix.trace (ρ a v t : CMatrix (δ a) (δ a))=1)
    (B : X →L[ℝ] (E → ℝ)) (capacity : X → ℝ → (E → ℝ))
    (hcapacity : ∀ v, HasDerivAt (capacity v) (B v) 0)
    (hcapacity0 : ∀ v, capacity v 0=c) (basis : (T → ℝ) ≃L[ℝ] X) :
    (∀ a v, deriv (fun t => vonNeumannEntropy
        (W a*(ρ a v t : CMatrix (δ a) (δ a))*(W a)ᴴ)) 0=
      deriv (fun t => CutGraph.minCut G boundary (region a) (capacity v t)) 0) ↔
    (fun a i => coordinates ((modularCovector (σ a) (R a)).comp basis.toContinuousLinearMap) i)=
      cutMatrix G boundary region active*capacityCoordinates (B.comp basis.toContinuousLinearMap) := by
  have hs : ∀ a v, deriv (fun t => vonNeumannEntropy
      (W a*(ρ a v t : CMatrix (δ a) (δ a))*(W a)ᴴ)) 0=
      modularCovector (σ a) (R a) v := fun a v =>
    (state_curve_derivative (W a) (hW a) (σ a) (hσ a) (R a) v (ρ a v)
      (hρ a v) (hbase a v) (hnorm a v)).deriv
  have hf : ∀ a v, deriv (fun t => CutGraph.minCut G boundary (region a) (capacity v t)) 0=
      ∑ e, CutGraph.incidence G boundary (region a) (active a) e*B v e := by
    intro a v
    have hd := (CutGraph.minCut_hasFDerivAt G boundary (region a) (active a) c (hc a)).comp_hasDerivAt_of_eq
       0 (hcapacity v) (hcapacity0 v).symm
    exact hd.deriv
  simp_rw [hs,hf]
  exact coordinate_compatibility_equiv basis _ _ B

end SixBirdsQGGR.ModularCut
