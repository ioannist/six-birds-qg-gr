import SixBirdsQGGR.Tensors.SupportTransport
import SixBirdsQGGR.Entropy.MovingIsometry
import SixBirdsQGGR.Cuts.Edges
import SixBirdsQGGR.Cuts.Derivative
import SixBirdsQGGR.Cuts.Response

/-! Local and interval first laws for actual cut kets. Capacities are explicitly
the entropies of the original full bond Gram matrices. This is the T5.B physical
capacity convention, rather than the freely supplied response B of T5.A. -/
noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.IsometricCut

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {δ η μ ν : E → Type*} [∀ e, Fintype (δ e)] [∀ e, Fintype (η e)]
  [∀ e, Fintype (μ e)] [∀ e, Fintype (ν e)]
  [∀ e, DecidableEq (δ e)] [∀ e, DecidableEq (η e)]
  [∀ e, DecidableEq (μ e)] [∀ e, DecidableEq (ν e)]

def entropySlope (σ : Density (δ e)) (H : EntropyVariation.SelfAdjointMatrix (δ e)) : ℝ :=
  (Matrix.trace ((H : CMatrix (δ e) (δ e))*(-supportedLog σ.matrix))).re

theorem bond_entropy_hasDerivAt (e : E)
    (τ : ℝ → Density (δ e)) (H : EntropyVariation.SelfAdjointMatrix (δ e)) (t : ℝ)
    (hτ : HasDerivAt (fun s => ModularCut.densitySelfAdjoint (τ s)) H t)
    (hpos : (τ t).matrix.PosDef)
    (J : ℝ → CMatrix (μ e) (δ e)) (K : ℝ → CMatrix (ν e) (η e))
    (small : ℝ → CMatrix (δ e) (η e)) (bond : ℝ → CMatrix (μ e) (ν e))
    (hdata : ∀ᶠ s in 𝓝 t, IsEncoding (J s) ∧ IsEncoding (K s) ∧
      bond s=J s*small s*(K s).transpose ∧ (τ s).matrix=small s*(small s)ᴴ) :
    HasDerivAt (fun s => vonNeumannEntropy (bond s*(bond s)ᴴ)) (entropySlope (τ t) H) t := by
  have hd := EntropyVariation.normalized_entropy_hasDerivAt
    (fun s => ModularCut.densitySelfAdjoint (τ s)) H t hτ hpos
    (Filter.Eventually.of_forall fun s => (τ s).trace_one)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hdata] with s hs
  rw [bond_support_gram (J s) (K s) hs.2.1 (small s) (bond s) hs.2.2.1,
    ← hs.2.2.2,vonNeumannEntropy_isometry (J s) hs.1 _ (τ s).positive.isHermitian]
  rfl

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Both wedges and both full bond support legs are checked in a neighborhood.
The boundary curve is its actual partial trace; its entropy derivative is derived. -/
theorem cut_entropy_hasDerivAt
    (τ : ℝ → ∀ e, Density (δ e)) (H : ∀ e, EntropyVariation.SelfAdjointMatrix (δ e)) (t : ℝ)
    (hτ : ∀ e, HasDerivAt (fun s => ModularCut.densitySelfAdjoint (τ s e)) (H e) t)
    (hpos : ∀ e, (τ t e).matrix.PosDef)
    (L : ℝ → CMatrix α (∀ e, μ e)) (R : ℝ → CMatrix β (∀ e, ν e))
    (J : ℝ → ∀ e, CMatrix (μ e) (δ e)) (K : ℝ → ∀ e, CMatrix (ν e) (η e))
    (small : ℝ → ∀ e, CMatrix (δ e) (η e)) (bond : ℝ → ∀ e, CMatrix (μ e) (ν e))
    (ρ : ℝ → Density (α × β))
    (hdata : ∀ᶠ s in 𝓝 t, IsEncoding (L s) ∧ IsEncoding (R s) ∧
      (∀ e, IsEncoding (J s e)) ∧ (∀ e, IsEncoding (K s e)) ∧
      (∀ e, bond s e=J s e*small s e*(K s e).transpose) ∧
      (∀ e, (τ s e).matrix=small s e*(small s e)ᴴ) ∧
      (ρ s).matrix=pureMatrix (L s*FiniteTensor.matrix (bond s)*(R s).transpose)) :
    HasDerivAt (fun s => vonNeumannEntropy (ρ s).marginalRight.matrix)
      (∑ e, entropySlope (τ t e) (H e)) t := by
  have hp : ∀ᶠ s in 𝓝 t, ∀ e, (τ s e).matrix.PosDef :=
    Filter.eventually_all.mpr fun e => (hτ e).continuousAt.eventually
      (EntropyVariation.positiveCone_open.mem_nhds (hpos e))
  have hd : HasDerivAt (fun s => ∑ e, vonNeumannEntropy (bond s e*(bond s e)ᴴ))
      (∑ e, entropySlope (τ t e) (H e)) t := by
    apply HasDerivAt.fun_sum
    intro e _
    apply bond_entropy_hasDerivAt e (fun s => τ s e) (H e) t (hτ e) (hpos e)
      (fun s => J s e) (fun s => K s e) (fun s => small s e) (fun s => bond s e)
    filter_upwards [hdata] with s hs
    exact ⟨hs.2.2.1 e,hs.2.2.2.1 e,hs.2.2.2.2.1 e,hs.2.2.2.2.2.1 e⟩
  apply hd.congr_of_eventuallyEq
  filter_upwards [hdata,hp] with s hs hps
  simpa only [renyiEntropy_one] using
    support_reduced_renyi (L s) hs.1 (R s) hs.2.1 (J s) hs.2.2.1
      (K s) hs.2.2.2.1 (small s) (bond s) hs.2.2.2.2.1 (τ s) hs.2.2.2.2.2.1
      hps (ρ s) hs.2.2.2.2.2.2 1 (by norm_num)

/-- Differentiate the composed wedge/support map itself. Both the ambient
wedge and the support embedding may move, and both derivative contributions
enter the full density tangent paired with the actual ambient modular matrix. -/
theorem moving_support_entropy_hasDerivAt {ι κ ω : Type*}
    [Fintype ι] [Fintype κ] [Fintype ω] [DecidableEq ι] [DecidableEq κ] [DecidableEq ω]
    (L : ℝ → CMatrix ω κ) (dL : CMatrix ω κ)
    (J : ℝ → CMatrix κ ι) (dJ : CMatrix κ ι)
    (σ : ℝ → EntropyVariation.SelfAdjointMatrix ι) (H : EntropyVariation.SelfAdjointMatrix ι)
    (t : ℝ) (hL : HasDerivAt L dL t) (hJ : HasDerivAt J dJ t)
    (hIso : ∀ᶠ s in 𝓝 t, IsEncoding (L s) ∧ IsEncoding (J s))
    (hσ : HasDerivAt σ H t) (hpos : (σ t : CMatrix ι ι).PosDef)
    (hnorm : ∀ᶠ s in 𝓝 t, Matrix.trace (σ s : CMatrix ι ι)=1) :
    HasDerivAt (fun s => vonNeumannEntropy
      ((L s*J s)*(σ s : CMatrix ι ι)*(L s*J s)ᴴ))
      (Matrix.trace (EntropyVariation.movingTangent (L t*J t) (dL*J t+L t*dJ)
        (σ t : CMatrix ι ι) (H : CMatrix ι ι)*
        (-supportedLog ((L t*J t)*(σ t : CMatrix ι ι)*(L t*J t)ᴴ)))).re t := by
  apply EntropyVariation.moving_entropy_hasDerivAt
    (fun s => L s*J s) (dL*J t+L t*dJ) σ H t
    (MatrixCalculus.hasDerivAt_mul L J dL dJ t hL hJ) _ hσ hpos hnorm
  filter_upwards [hIso] with s hs
  exact isometry_mul (L s) (J s) hs.1 hs.2

end SixBirdsQGGR.IsometricCut

namespace SixBirdsQGGR.CutFirstLaw
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {δ η μ ν : E → Type*} [∀ e, Fintype (δ e)] [∀ e, Fintype (η e)]
  [∀ e, Fintype (μ e)] [∀ e, Fintype (ν e)]
  [∀ e, DecidableEq (δ e)] [∀ e, DecidableEq (η e)]
  [∀ e, DecidableEq (μ e)] [∀ e, DecidableEq (ν e)]
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Supplied tensor data for an actual graph cut. The carrier is the graph's
incidence-one edge subtype, rather than a separately chosen collection of bonds.
All fields are concrete curves; certification below checks their identities. -/
structure Family (G : CutGraph.Graph V E) (T A : Finset V) (active : CutGraph.Cut T A)
    (δ η μ ν : E → Type*) [∀ e, Fintype (δ e)]
    (α β : Type*) [Fintype α] [Fintype β] where
  τ : ℝ → ∀ e, Density (δ e)
  J : ℝ → ∀ e, CMatrix (μ e) (δ e)
  K : ℝ → ∀ e, CMatrix (ν e) (η e)
  small : ℝ → ∀ e, CMatrix (δ e) (η e)
  bond : ℝ → ∀ e, CMatrix (μ e) (ν e)
  left : ℝ → CMatrix α (∀ b : CutGraph.Edges G T A active, μ b.val)
  right : ℝ → CMatrix β (∀ b : CutGraph.Edges G T A active, ν b.val)
  boundary : ℝ → Density (α × β)

namespace Family
variable {G : CutGraph.Graph V E} {T A : Finset V} {active : CutGraph.Cut T A}
variable (F : Family G T A active δ η μ ν α β)

def capacity (t : ℝ) (e : E) : ℝ := vonNeumannEntropy (F.bond t e*(F.bond t e)ᴴ)
def entropy (t : ℝ) : ℝ := vonNeumannEntropy (F.boundary t).marginalRight.matrix

/-- Both wedges, both support legs, actual Gram normalization and actual full
boundary factorization. No entropy or derivative conclusion is a field. -/
def Certified (t : ℝ) : Prop :=
  IsEncoding (F.left t) ∧ IsEncoding (F.right t) ∧
  (∀ e, IsEncoding (F.J t e)) ∧ (∀ e, IsEncoding (F.K t e)) ∧
  (∀ e, F.bond t e=F.J t e*F.small t e*(F.K t e).transpose) ∧
  (∀ e, (F.τ t e).matrix=F.small t e*(F.small t e)ᴴ) ∧
  (F.boundary t).matrix=IsometricCut.pureMatrix (F.left t*
    FiniteTensor.matrix (fun b : CutGraph.Edges G T A active => F.bond t b.val)*
    (F.right t).transpose)

theorem capacity_hasDerivAt (t : ℝ) (H : ∀ e, EntropyVariation.SelfAdjointMatrix (δ e))
    (hτ : ∀ e, HasDerivAt (fun s => ModularCut.densitySelfAdjoint (F.τ s e)) (H e) t)
    (hpos : ∀ e, (F.τ t e).matrix.PosDef) (hcert : ∀ᶠ s in 𝓝 t, F.Certified s) :
    HasDerivAt F.capacity (fun e => IsometricCut.entropySlope (F.τ t e) (H e)) t := by
  apply hasDerivAt_pi.mpr
  intro e
  apply IsometricCut.bond_entropy_hasDerivAt e (fun s => F.τ s e) (H e) t (hτ e)
    (hpos e) (fun s => F.J s e) (fun s => F.K s e) (fun s => F.small s e)
    (fun s => F.bond s e)
  filter_upwards [hcert] with s hs
  exact ⟨hs.2.2.1 e,hs.2.2.2.1 e,hs.2.2.2.2.1 e,hs.2.2.2.2.2.1 e⟩

theorem firstLaw (t : ℝ) (H : ∀ e, EntropyVariation.SelfAdjointMatrix (δ e))
    (hτ : ∀ e, HasDerivAt (fun s => ModularCut.densitySelfAdjoint (F.τ s e)) (H e) t)
    (hpos : ∀ e, (F.τ t e).matrix.PosDef) (hcert : ∀ᶠ s in 𝓝 t, F.Certified s)
    (hc : F.capacity t ∈ FiniteCuts.rowChamber (CutGraph.incidence G T A) active) :
    let slope := ∑ e, CutGraph.incidence G T A active e*
      IsometricCut.entropySlope (F.τ t e) (H e)
    HasDerivAt F.entropy slope t ∧
    HasDerivAt (fun s => CutGraph.minCut G T A (F.capacity s)) slope t ∧
    deriv F.entropy t=deriv (fun s => CutGraph.minCut G T A (F.capacity s)) t := by
  let d : E → ℝ := fun e => IsometricCut.entropySlope (F.τ t e) (H e)
  have hb : HasDerivAt F.capacity d t := capacity_hasDerivAt F t H hτ hpos hcert
  have hs := IsometricCut.cut_entropy_hasDerivAt
    (fun s (b : CutGraph.Edges G T A active) => F.τ s b.val)
    (fun b => H b.val) t (fun b => hτ b.val) (fun b => hpos b.val)
    F.left F.right (fun s b => F.J s b.val) (fun s b => F.K s b.val)
    (fun s b => F.small s b.val) (fun s b => F.bond s b.val) F.boundary (by
      filter_upwards [hcert] with s hh
      exact ⟨hh.1,hh.2.1,(fun b => hh.2.2.1 b.val),(fun b => hh.2.2.2.1 b.val),
        (fun b => hh.2.2.2.2.1 b.val),(fun b => hh.2.2.2.2.2.1 b.val),hh.2.2.2.2.2.2⟩)
  change HasDerivAt F.entropy (∑ b : CutGraph.Edges G T A active, d b.val) t at hs
  rw [CutGraph.sum_edges G T A active d] at hs
  have hm := (CutGraph.minCut_hasFDerivAt G T A active (F.capacity t) hc).comp_hasDerivAt t hb
  exact ⟨hs,hm,hs.deriv.trans hm.deriv.symm⟩

/-- The edge derivatives here are those of the original full bond capacities,
including ambient kernels, rather than slopes assigned to a surrogate response. -/
theorem firstLaw_actual_capacity (t : ℝ) (H : ∀ e, EntropyVariation.SelfAdjointMatrix (δ e))
    (hτ : ∀ e, HasDerivAt (fun s => ModularCut.densitySelfAdjoint (F.τ s e)) (H e) t)
    (hpos : ∀ e, (F.τ t e).matrix.PosDef) (hcert : ∀ᶠ s in 𝓝 t, F.Certified s)
    (hc : F.capacity t ∈ FiniteCuts.rowChamber (CutGraph.incidence G T A) active) :
    deriv F.entropy t=∑ e, CutGraph.incidence G T A active e*
      deriv (fun s => F.capacity s e) t := by
  have hb := capacity_hasDerivAt F t H hτ hpos hcert
  have hs := (firstLaw F t H hτ hpos hcert hc).1.deriv
  simpa only [(hasDerivAt_pi.mp hb _).deriv] using hs

/-- A certified open interval (or any open parameter set) yields the first law
at every point. Region families are obtained by supplying one Family per region. -/
theorem firstLaw_on (U : Set ℝ) (hU : IsOpen U)
    (H : ℝ → ∀ e, EntropyVariation.SelfAdjointMatrix (δ e))
    (hτ : ∀ t ∈ U, ∀ e,
      HasDerivAt (fun s => ModularCut.densitySelfAdjoint (F.τ s e)) (H t e) t)
    (hpos : ∀ t ∈ U, ∀ e, (F.τ t e).matrix.PosDef)
    (hcert : ∀ t ∈ U, F.Certified t)
    (hc : ∀ t ∈ U, F.capacity t ∈ FiniteCuts.rowChamber (CutGraph.incidence G T A) active) :
    ∀ t ∈ U, deriv F.entropy t=deriv (fun s => CutGraph.minCut G T A (F.capacity s)) t := by
  intro t ht
  have he : ∀ᶠ s in 𝓝 t, F.Certified s := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact hcert s hs
  exact (firstLaw F t (H t) (hτ t ht) (hpos t ht) he (hc t ht)).2.2

end Family
end SixBirdsQGGR.CutFirstLaw
