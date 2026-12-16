import SixBirdsQGGR.Foundation.BasisEncoding
import SixBirdsQGGR.Tensors.FirstLaw
import SixBirdsQGGR.Entropy.GramProducts

/-! An explicit algebraic replacement for the Q5 bridge. This sparse parity
map is separate from the archived Gaussian/QR experiment. Its actual two
81-by-27 wedges are constructed and proved isometric; no all-region claim. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.Q5

abbrev Bridge := Fin 3 → Fin 3
abbrev HalfBoundary := Bridge × Fin 3

def parity (u : Bridge) : Fin 3 := u 0+u 1+u 2
def placement (u : Bridge) : HalfBoundary := (u,parity u)
def wedge : CMatrix HalfBoundary Bridge := basisEncoding placement

theorem placement_injective : Function.Injective placement := by
  intro u v h
  exact congrArg Prod.fst h

theorem wedge_isometry : IsEncoding wedge := basisEncoding_isometry placement placement_injective

theorem bridge_card : Fintype.card Bridge=27 := by decide
theorem halfBoundary_card : Fintype.card HalfBoundary=81 := by decide

/-- The original full physical ket coefficient matrix, before any reduction. -/
def ket (bond : Fin 3 → CMatrix (Fin 3) (Fin 3)) : CMatrix HalfBoundary HalfBoundary :=
  wedge*FiniteTensor.matrix bond*wedgeᵀ

def boundary (bond : Fin 3 → CMatrix (Fin 3) (Fin 3)) (τ : Fin 3 → Density (Fin 3))
    (hτ : ∀ e, (τ e).matrix=bond e*(bond e)ᴴ) : Density (HalfBoundary × HalfBoundary) :=
  IsometricCut.boundaryDensity wedge wedge_isometry wedge wedge_isometry bond τ hτ

theorem boundary_matrix (bond : Fin 3 → CMatrix (Fin 3) (Fin 3)) (τ : Fin 3 → Density (Fin 3))
    (hτ : ∀ e, (τ e).matrix=bond e*(bond e)ᴴ) :
    (boundary bond τ hτ).matrix=IsometricCut.pureMatrix (ket bond) := rfl

theorem bridge_reduction (bond : Fin 3 → CMatrix (Fin 3) (Fin 3)) (τ : Fin 3 → Density (Fin 3))
    (hτ : ∀ e, (τ e).matrix=bond e*(bond e)ᴴ) :
    partialTraceRight (IsometricCut.pureMatrix (ket bond))=
      wedge*(FiniteTensor.density τ).matrix*wedgeᴴ :=
  IsometricCut.cut_gram wedge wedge wedge_isometry bond τ hτ

theorem bridge_renyi (bond : Fin 3 → CMatrix (Fin 3) (Fin 3)) (τ : Fin 3 → Density (Fin 3))
    (hτ : ∀ e, (τ e).matrix=bond e*(bond e)ᴴ) (hp : ∀ e, (τ e).matrix.PosDef)
    (n : ℝ) (hn : 0<n) :
    renyiEntropy n (partialTraceRight (IsometricCut.pureMatrix (ket bond)))=
      ∑ e, renyiEntropy n (τ e).matrix :=
  IsometricCut.reduced_renyi wedge wedge_isometry wedge wedge_isometry bond τ hτ hp
    (boundary bond τ hτ) rfl n hn

theorem bridge_entropy (bond : Fin 3 → CMatrix (Fin 3) (Fin 3)) (τ : Fin 3 → Density (Fin 3))
    (hτ : ∀ e, (τ e).matrix=bond e*(bond e)ᴴ) (hp : ∀ e, (τ e).matrix.PosDef) :
    vonNeumannEntropy (partialTraceRight (IsometricCut.pureMatrix (ket bond)))=
      ∑ e, vonNeumannEntropy (τ e).matrix := by
  simpa only [renyiEntropy_one] using bridge_renyi bond τ hτ hp 1 (by norm_num)

/-- Exact return for coherent regional reductions represented by orthogonal
unnormalized columns. The Gram and density identities are matrix certificates,
not entropy fields. Q5's remaining graph/region instantiations are separate. -/
theorem orthogonal_block_entropy {P : Type*} [Fintype P] [DecidableEq P]
    (A : CMatrix P (Fin 3)) (q : Fin 3 → ℝ)
    (hg : Aᴴ*A=Matrix.diagonal (fun h => (q h : ℂ))) :
    vonNeumannEntropy (A*Aᴴ)=∑ h, Real.negMulLog (q h) := by
  rw [vonNeumannEntropy_gram_products,hg,vonNeumannEntropy_diagonal]
  simp [Real.negMulLog,Finset.sum_neg_distrib]

/-- Derivative of the actual original parity-code boundary, derived from
primitive bond matrix curves. A minimum-cut identification is separate. -/
theorem bridge_firstLaw
    (bond : ℝ → Fin 3 → CMatrix (Fin 3) (Fin 3)) (τ : ℝ → Fin 3 → Density (Fin 3))
    (H : Fin 3 → EntropyVariation.SelfAdjointMatrix (Fin 3)) (t : ℝ)
    (hd : ∀ e, HasDerivAt (fun s => ModularCut.densitySelfAdjoint (τ s e)) (H e) t)
    (hp : ∀ e, (τ t e).matrix.PosDef)
    (hc : ∀ᶠ s in 𝓝 t, ∀ e, (τ s e).matrix=bond s e*(bond s e)ᴴ) :
    HasDerivAt (fun s => vonNeumannEntropy (partialTraceRight (IsometricCut.pureMatrix (ket (bond s)))))
      (∑ e, IsometricCut.entropySlope (τ t e) (H e)) t := by
  have hs : HasDerivAt (fun s => ∑ e, vonNeumannEntropy (τ s e).matrix)
      (∑ e, IsometricCut.entropySlope (τ t e) (H e)) t := by
    apply HasDerivAt.fun_sum
    intro e _
    exact EntropyVariation.normalized_entropy_hasDerivAt
      (fun s => ModularCut.densitySelfAdjoint (τ s e)) (H e) t (hd e) (hp e)
      (Filter.Eventually.of_forall fun s => (τ s e).trace_one)
  have hpos : ∀ᶠ s in 𝓝 t, ∀ e, (τ s e).matrix.PosDef :=
    Filter.eventually_all.mpr fun e => (hd e).continuousAt.eventually
      (EntropyVariation.positiveCone_open.mem_nhds (hp e))
  apply hs.congr_of_eventuallyEq
  filter_upwards [hc,hpos] with s hcs hps
  exact bridge_entropy (bond s) (τ s) hcs hps

end SixBirdsQGGR.Q5
