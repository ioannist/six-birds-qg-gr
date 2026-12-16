import SixBirdsQGGR.Tensors.FirstLaw
import SixBirdsQGGR.Replica.Gradient.Bounds
import SixBirdsQGGR.Replica.CapacityBridge.Cuts
import SixBirdsQGGR.Replica.Normalization
import SixBirdsQGGR.Replica.Normalization.Gap
import SixBirdsQGGR.Certificates.Census4314
import SixBirdsQGGR.Cuts.MoveControls
import SixBirdsQGGR.Moves.FrozenTierOutputs

/-!
Original INT.THEOREM component 2, proposal §3.1(2), SOURCE ONLY.
The input contains genuine matrix factorizations, spectral regularity, strict
cut chambers, and a separate normalized ensemble adapter. Neither M=YB nor an
entropy derivative identity nor a replica valuation limit is an input field.
The tangent carrier X is arbitrary; the matrix equality below is equality on
EVERY declared tangent v:X, hence also on any chosen coordinate basis.

The P1 census is formal polynomial/rational-function nonidentity on the full
original cut carriers, not numerical inequality at every q. T7's alphabet is
the accepted six-family, both-orientation physical Span protocol, with independent
length/vertex/edge bounds. Its four outcomes retain their distinct meanings.
No common all-component network, positive-depth exhaustive census, continuum
limit, or unrestricted Q5 compatibility is constructed here.
-/
noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.Integration.ModularReplica

section Modular
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {A V E : Type*} [Fintype A] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]
variable {δ η μ ν : E → Type*}
  [∀ e, Fintype (δ e)] [∀ e, Fintype (η e)]
  [∀ e, Fintype (μ e)] [∀ e, Fintype (ν e)]
  [∀ e, DecidableEq (δ e)] [∀ e, DecidableEq (η e)]
  [∀ e, DecidableEq (μ e)] [∀ e, DecidableEq (ν e)]
variable {α β ι : A → Type*}
  [∀ a, Fintype (α a)] [∀ a, Fintype (β a)] [∀ a, Fintype (ι a)]
  [∀ a, DecidableEq (α a)] [∀ a, DecidableEq (β a)] [∀ a, DecidableEq (ι a)]

/-- Primitive local network/support adapter. Shared bond base spectra and
linear spectral tangents identify the capacity response across regions.
All spectral spaces are positive supports; the actual bond and boundary
carriers may have kernels. `factor` is equality of matrices, not of entropies. -/
structure ModularInput (G : CutGraph.Graph V E) (T : Finset V)
    (region : A → Finset V) (active : ∀ a, CutGraph.Cut T (region a)) where
  cut : ∀ a, X → CutFirstLaw.Family G T (region a) (active a) δ η μ ν (α a) (β a)
  bondBase : ∀ e, Density (δ e)
  bondTangent : ∀ e, X →L[ℝ] EntropyVariation.SelfAdjointMatrix (δ e)
  bondBase_eq : ∀ a v e, (cut a v).τ 0 e = bondBase e
  bondDerivative : ∀ a v e,
    HasDerivAt (fun s => ModularCut.densitySelfAdjoint ((cut a v).τ s e))
      (bondTangent e v) 0
  bondPositive : ∀ e, (bondBase e).matrix.PosDef
  certified : ∀ a v, ∀ᶠ s in 𝓝 0, (cut a v).Certified s
  chamber : ∀ a v, (cut a v).capacity 0 ∈
    FiniteCuts.rowChamber (CutGraph.incidence G T (region a)) (active a)
  sourceBase : ∀ a, Density (ι a)
  sourceTangent : ∀ a, X →L[ℝ] EntropyVariation.SelfAdjointMatrix (ι a)
  source : ∀ a, X → ℝ → EntropyVariation.SelfAdjointMatrix (ι a)
  sourceBase_eq : ∀ a v, source a v 0 = ModularCut.densitySelfAdjoint (sourceBase a)
  sourceDerivative : ∀ a v, HasDerivAt (source a v) (sourceTangent a v) 0
  sourcePositive : ∀ a, (sourceBase a).matrix.PosDef
  sourceNormalized : ∀ a v, ∀ᶠ s in 𝓝 0,
    Matrix.trace (source a v s : CMatrix (ι a) (ι a)) = 1
  wedge : ∀ a, X → ℝ → CMatrix (α a) (ι a)
  wedgeTangent : ∀ a, X → CMatrix (α a) (ι a)
  wedgeDerivative : ∀ a v, HasDerivAt (wedge a v) (wedgeTangent a v) 0
  wedgeIsometry : ∀ a v, ∀ᶠ s in 𝓝 0, IsEncoding (wedge a v s)
  factor : ∀ a v, ∀ᶠ s in 𝓝 0, ((cut a v).boundary s).marginalRight.matrix =
    wedge a v s * (source a v s : CMatrix (ι a) (ι a)) * (wedge a v s)ᴴ

variable {G : CutGraph.Graph V E} {T : Finset V}
variable {region : A → Finset V} {active : ∀ a, CutGraph.Cut T (region a)}
variable (D : ModularInput (X := X) (δ := δ) (η := η) (μ := μ) (ν := ν)
  (α := α) (β := β) (ι := ι) G T region active)

/-- M and B are actual modular covectors of regional/support and edge spectra.
In particular B is not fitted to the regional entropy response. -/
def M : Matrix A X ℝ := fun a v => ModularCut.modularCovector (D.sourceBase a) (D.sourceTangent a) v
def B : Matrix E X ℝ := fun e v => ModularCut.modularCovector (D.bondBase e) (D.bondTangent e) v

def ambientM (a : A) (v : X) : ℝ :=
  (Matrix.trace (EntropyVariation.movingTangent (D.wedge a v 0) (D.wedgeTangent a v)
    (D.source a v 0 : CMatrix (ι a) (ι a)) (D.sourceTangent a v : CMatrix (ι a) (ι a)) *
    (-supportedLog (D.wedge a v 0 * (D.source a v 0 : CMatrix (ι a) (ι a)) *
      (D.wedge a v 0)ᴴ)))).re

theorem ambientM_eq (a : A) (v : X) : (ambientM D) a v = (M D) a v := by
  unfold ambientM
  rw [EntropyVariation.moving_modular_pair _ _ (D.wedgeIsometry a v).self_of_nhds
    (EntropyVariation.moving_isometry_tangent _ _ 0 (D.wedgeDerivative a v)
      (D.wedgeIsometry a v)) _ _ (EntropyVariation.selfAdjoint_isHermitian _)]
  rw [D.sourceBase_eq a v]
  change (Matrix.trace ((D.sourceTangent a v : CMatrix (ι a) (ι a)) *
    (-supportedLog (D.sourceBase a).matrix))).re =
      ModularCut.modularCovector (D.sourceBase a) (D.sourceTangent a) v
  exact (ModularCut.modularCovector_apply _ _ _).symm

theorem modular_entropy_hasDerivAt (a : A) (v : X) :
    HasDerivAt (D.cut a v).entropy ((M D) a v) 0 := by
  have hp : (D.source a v 0 : CMatrix (ι a) (ι a)).PosDef := by
    rw [D.sourceBase_eq a v]
    change (D.sourceBase a).matrix.PosDef
    exact D.sourcePositive a
  have hd := EntropyVariation.moving_entropy_hasDerivAt (D.wedge a v) (D.wedgeTangent a v)
    (D.source a v) (D.sourceTangent a v) 0 (D.wedgeDerivative a v)
    (D.wedgeIsometry a v) (D.sourceDerivative a v) hp (D.sourceNormalized a v)
  change HasDerivAt _ ((ambientM D) a v) 0 at hd
  rw [(ambientM_eq D) a v] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [D.factor a v] with s hs
  change vonNeumannEntropy ((D.cut a v).boundary s).marginalRight.matrix = _
  rw [hs]

/-- Actual full bond capacity derivatives, including moving support embeddings.
The scalar on the right is independently obtained from the bond spectrum. -/
theorem capacity_hasDerivAt (a : A) (v : X) (e : E) :
    HasDerivAt (fun s => (D.cut a v).capacity s e) ((B D) e v) 0 := by
  have hp : ∀ e, ((D.cut a v).τ 0 e).matrix.PosDef := by
    intro e
    rw [D.bondBase_eq]
    exact D.bondPositive e
  have hd := hasDerivAt_pi.mp (CutFirstLaw.Family.capacity_hasDerivAt (D.cut a v) 0
    (fun e => D.bondTangent e v) (D.bondDerivative a v) hp (D.certified a v)) e
  change HasDerivAt (fun s => (D.cut a v).capacity s e)
    ((Matrix.trace ((D.bondTangent e v : CMatrix (δ e) (δ e)) *
      (-supportedLog ((D.cut a v).τ 0 e).matrix))).re) 0 at hd
  rw [D.bondBase_eq a v e] at hd
  change HasDerivAt (fun s => (D.cut a v).capacity s e)
    (ModularCut.modularCovector (D.bondBase e) (D.bondTangent e) v) 0
  rw [ModularCut.modularCovector_apply]
  exact hd

/-- The actual full bond Gram entropy equals c1 of its supported density,
not c2. Its ambient kernels contribute zero to the supported logarithm. -/
theorem capacity_c1 (a : A) (v : X) : ∀ᶠ s in 𝓝 0,
    ∀ e, (D.cut a v).capacity s e = Capacity.c1 ((D.cut a v).τ s e) := by
  filter_upwards [D.certified a v] with s hs
  intro e
  change vonNeumannEntropy ((D.cut a v).bond s e * ((D.cut a v).bond s e)ᴴ) =
    vonNeumannEntropy ((D.cut a v).τ s e).matrix
  rw [IsometricCut.bond_support_gram _ _ (hs.2.2.2.1 e) _ _ (hs.2.2.2.2.1 e),
    ← hs.2.2.2.2.2.1 e,
    vonNeumannEntropy_isometry _ (hs.2.2.1 e) _ ((D.cut a v).τ s e).positive.isHermitian]

/-- The von Neumann capacity is differentiated from its actual density
curve; equality with the original full-bond readout was proved above. -/
theorem c1_hasDerivAt (a : A) (v : X) (e : E) :
    HasDerivAt (fun s => Capacity.c1 ((D.cut a v).τ s e)) ((B D) e v) 0 := by
  apply ((capacity_hasDerivAt D) a v e).congr_of_eventuallyEq
  filter_upwards [(capacity_c1 D) a v] with s hs
  exact (hs e).symm

theorem capacity_base (a : A) (v : X) (e : E) :
    (D.cut a v).capacity 0 e = Capacity.c1 (D.bondBase e) := by
  have h := ((capacity_c1 D) a v).self_of_nhds e
  rw [D.bondBase_eq a v e] at h
  exact h

theorem firstLaw (a : A) (v : X) :
    deriv (D.cut a v).entropy 0 =
      ∑ e, CutGraph.incidence G T (region a) (active a) e *
        deriv (fun s => (D.cut a v).capacity s e) 0 ∧
    deriv (D.cut a v).entropy 0 =
      deriv (fun s => CutGraph.minCut G T (region a) ((D.cut a v).capacity s)) 0 := by
  have hp : ∀ e, ((D.cut a v).τ 0 e).matrix.PosDef := by
    intro e
    rw [D.bondBase_eq]
    exact D.bondPositive e
  exact ⟨CutFirstLaw.Family.firstLaw_actual_capacity (D.cut a v) 0
    (fun e => D.bondTangent e v) (D.bondDerivative a v) hp (D.certified a v) (D.chamber a v),
    (CutFirstLaw.Family.firstLaw (D.cut a v) 0
      (fun e => D.bondTangent e v) (D.bondDerivative a v) hp
      (D.certified a v) (D.chamber a v)).2.2⟩

/-- The literal original dS_A=sum_e y_Ae dc_e^(1) on every declared
tangent; the c1 readout is the von Neumann entropy, not a fitted capacity. -/
theorem firstLaw_c1 (a : A) (v : X) :
    deriv (D.cut a v).entropy 0 =
      ∑ e, CutGraph.incidence G T (region a) (active a) e *
        deriv (fun s => Capacity.c1 ((D.cut a v).τ s e)) 0 := by
  rw [((firstLaw D) a v).1]
  apply Finset.sum_congr rfl
  intro e _
  rw [((capacity_hasDerivAt D) a v e).deriv,((c1_hasDerivAt D) a v e).deriv]

/-- Equality on the whole declared tangent space. Specializing its columns to
any basis is the usual finite coordinate M=YB. Both sides are linear covectors. -/
theorem compatibility : (M D) =
    (Matrix.of (fun a e => CutGraph.incidence G T (region a) (active a) e)) * (B D) := by
  ext a v
  change (M D) a v = ∑ e, CutGraph.incidence G T (region a) (active a) e * (B D) e v
  rw [← ((modular_entropy_hasDerivAt D) a v).deriv, ((firstLaw D) a v).1]
  apply Finset.sum_congr rfl
  intro e _
  rw [((capacity_hasDerivAt D) a v e).deriv]

/-- The matrix equality and original-domain first laws, plus the ambient
supported modular pairing. All conclusions are derived from matrix data. -/
theorem modular_component :
    (M D) = (Matrix.of (fun a e => CutGraph.incidence G T (region a) (active a) e)) * (B D) ∧
    (∀ a v, (ambientM D) a v = (M D) a v) ∧
    (∀ a v, deriv (D.cut a v).entropy 0 =
      ∑ e, CutGraph.incidence G T (region a) (active a) e *
        deriv (fun s => (D.cut a v).capacity s e) 0) ∧
    (∀ a v, deriv (D.cut a v).entropy 0 =
      deriv (fun s => CutGraph.minCut G T (region a) ((D.cut a v).capacity s)) 0) ∧
    (∀ a v, deriv (D.cut a v).entropy 0 =
      ∑ e, CutGraph.incidence G T (region a) (active a) e *
        deriv (fun s => Capacity.c1 ((D.cut a v).τ s e)) 0) :=
  ⟨(compatibility D), (ambientM_eq D), fun a v => ((firstLaw D) a v).1,
    (fun a v => ((firstLaw D) a v).2),(firstLaw_c1 D)⟩
end Modular

section Replica
open Replica Replica.FiniteSoftMin Replica.IncidenceSoftMin Replica.SoftMinGradient
variable {J E : Type*} [Fintype J] [Nonempty J] [Fintype E]
variable {δ : E → Type*} [∀ e, Fintype (δ e)] [∀ e, DecidableEq (δ e)]

/-- Positive full-cut soft minimum, both unique-gap estimates, the corrected
l-infinity / l1 derivative estimates with H<=|E|, and the distinct capacities.
There is no assertion that c1=c2 for general spectra. Singleton cut families
are handled by the separate unconditional sandwich/exact endpoint below. -/
theorem softmin_component (Y : J → E → ℝ) (hY : ∀ j e, Y j e=0 ∨ Y j e=1)
    (τ : ∀ e, Density (δ e)) (ε : ℝ) (hε : 0<ε) (i : J)
    (hN : 1<Fintype.card J)
    (hu : (fun e => Capacity.c2 (τ e)) ∈ FiniteCuts.chamber Y i) :
    let c := fun e => Capacity.c2 (τ e)
    0 < IncidenceSoftMin.partition Y c ε ∧
    (FiniteCuts.value Y c-ε*Real.log (Fintype.card J) ≤ IncidenceSoftMin.freeEnergy Y c ε ∧
      IncidenceSoftMin.freeEnergy Y c ε ≤ FiniteCuts.value Y c) ∧
    (0 < gap (costs Y c) i hN ∧
      0 ≤ FiniteCuts.value Y c-IncidenceSoftMin.freeEnergy Y c ε ∧
      FiniteCuts.value Y c-IncidenceSoftMin.freeEnergy Y c ε ≤
        ε*Real.log (1+((Fintype.card J : ℝ)-1)*Real.exp (-gap (costs Y c) i hN/ε)) ∧
      FiniteCuts.value Y c-IncidenceSoftMin.freeEnergy Y c ε ≤
        ε*((Fintype.card J : ℝ)-1)*Real.exp (-gap (costs Y c) i hN/ε)) ∧
    (HasFDerivAt (fun d => IncidenceSoftMin.freeEnergy Y d ε)
        (FiniteCuts.cost (gibbsVector Y c ε)) c ∧
      HasFDerivAt (FiniteCuts.value Y) (FiniteCuts.cost (Y i)) c ∧
      0 < gap (costs Y c) i hN ∧
      ‖gibbsVector Y c ε-Y i‖ ≤
        ((Fintype.card J-1 : ℕ) : ℝ)*Real.exp (-gap (costs Y c) i hN/ε) ∧
      l1 (gibbsVector Y c ε-Y i) ≤ radius Y i*
        ((Fintype.card J-1 : ℕ) : ℝ)*Real.exp (-gap (costs Y c) i hN/ε) ∧
      radius Y i ≤ Fintype.card E) ∧
    |FiniteCuts.value Y (fun e => Capacity.c1 (τ e))-FiniteCuts.value Y c| ≤
      ∑ e, |Capacity.c1 (τ e)-Capacity.c2 (τ e)| := by
  dsimp only
  exact ⟨FiniteSoftMin.partition_positive _ _,
    IncidenceSoftMin.global_cut_family_sandwich Y _ ε hε,
    IncidenceSoftMin.unique_gap_cut_family Y _ ε hε i hN hu,
    SoftMinGradient.unique_gap_gradient Y _ ε hε hY i hN hu,
    (Capacity.density_cut_bridge Y hY τ).2⟩

/-- Includes N=1 and tied cuts. No fictitious positive competitor gap is used. -/
theorem softmin_all_regimes (Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (hε : 0<ε) :
    (FiniteCuts.value Y c-ε*Real.log (Fintype.card J) ≤ IncidenceSoftMin.freeEnergy Y c ε ∧
      IncidenceSoftMin.freeEnergy Y c ε ≤ FiniteCuts.value Y c) ∧
    (Fintype.card J=1 → IncidenceSoftMin.freeEnergy Y c ε=FiniteCuts.value Y c) :=
  ⟨IncidenceSoftMin.global_cut_family_sandwich Y c ε hε,
    IncidenceSoftMin.singleton_cut_family Y c ε hε⟩
end Replica

section Normalized
open Replica Replica.PositiveGluing Replica.Normalization
variable {A V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {δ : E → Type*} [∀ e, Fintype (δ e)] [∀ e, DecidableEq (δ e)]

/-- A separately supplied annealed replica-2 ensemble interface. `numerator`
and `denominator` are the actual averaged unnormalized swapped and unswapped
second moments of that ensemble. The SAME positive prefactor and denominator
are used for every region. These moment identities are legitimate independent
conditional ensemble hypotheses, not the final entropy/valuation equation. -/
structure EnsembleAdapter (G : CutGraph.Graph V E) (T : Finset V)
    (region : A → Finset V) (τ : ∀ e, Density (δ e)) where
  prefactor : ℝ → ℝ
  numerator : A → ℝ → ℝ
  denominator : ℝ → ℝ
  positive : ∀ q, 1<q → 0<prefactor q
  numerator_eq : ∀ a q, 1<q → numerator a q = prefactor q *
    partitionQ G T (region a) (fun e => Capacity.c2 (τ e)) q
  denominator_eq : ∀ q, 1<q → denominator q = prefactor q *
    partitionQ G T ∅ (fun e => Capacity.c2 (τ e)) q

variable {G : CutGraph.Graph V E} {T : Finset V} {region : A → Finset V}
variable {τ : ∀ e, Density (δ e)}
variable (N : EnsembleAdapter G T region τ)

/-- Cancel the common factor ONLY after keeping both actual moments. The
finite-q empty-region denominator remains; only its HARD minimum is zero. -/
theorem normalized_component (a : A) :
    (∀ q, 1<q → 0<N.numerator a q ∧ 0<N.denominator q ∧
      N.numerator a q/N.denominator q =
        partitionQ G T (region a) (fun e => Capacity.c2 (τ e)) q /
          partitionQ G T ∅ (fun e => Capacity.c2 (τ e)) q) ∧
    (∀ q, 1<q → annealed q (N.numerator a q) (N.denominator q) =
      normalizedPartition G T (region a) (fun e => Capacity.c2 (τ e)) q) ∧
    (∀ q, 1<q →
      -(Real.log (Fintype.card (CutGraph.Cut T (region a)))/Real.log q) ≤
        annealed q (N.numerator a q) (N.denominator q)-
          CutGraph.minCut G T (region a) (fun e => Capacity.c2 (τ e)) ∧
      annealed q (N.numerator a q) (N.denominator q)-
          CutGraph.minCut G T (region a) (fun e => Capacity.c2 (τ e)) ≤
        Real.log (Fintype.card (CutGraph.Cut T ∅))/Real.log q) ∧
    Tendsto (fun q => annealed q (N.numerator a q) (N.denominator q)) atTop
      (𝓝 (CutGraph.minCut G T (region a) (fun e => Capacity.c2 (τ e)))) ∧
    |CutGraph.minCut G T (region a) (fun e => Capacity.c1 (τ e))-
      CutGraph.minCut G T (region a) (fun e => Capacity.c2 (τ e))| ≤
        ∑ e, |Capacity.c1 (τ e)-Capacity.c2 (τ e)| := by
  have hc : ∀ e, 0≤Capacity.c2 (τ e) := fun e => (Capacity.capacities_nonnegative (τ e)).2
  have he : ∀ q, 1<q → annealed q (N.numerator a q) (N.denominator q) =
      normalizedPartition G T (region a) (fun e => Capacity.c2 (τ e)) q := by
    intro q hq
    exact conditional_graph_return G T (region a) _ q (N.prefactor q)
      (N.numerator a q) (N.denominator q) hq (N.positive q hq)
      (N.numerator_eq a q hq) (N.denominator_eq q hq)
  refine ⟨?_,he,?_,?_,Capacity.density_graph_bridge G T (region a) τ⟩
  · intro q hq
    exact conditional_ratio _ _ _ _ _ (N.positive q hq)
      (partitionQ_positive G T (region a) _ q) (partitionQ_positive G T ∅ _ q)
      (N.numerator_eq a q hq) (N.denominator_eq q hq)
  · intro q hq
    rw [he q hq]
    simpa only [empty_region_minimum G T _ hc,sub_zero] using
      normalized_two_sided G T (region a) (fun e => Capacity.c2 (τ e)) q hq
  · simpa only [empty_region_minimum G T _ hc,sub_zero] using
      conditional_family_limit G T (region a) (fun e => Capacity.c2 (τ e))
        N.prefactor (N.numerator a) N.denominator N.positive (N.numerator_eq a) N.denominator_eq

/-- Sharper normalized error needs separate strict gaps for the ACTUAL
numerator and empty-region denominator carriers. It is not inferred from a
unique c1 cut, nor from a numerator-only gap. -/
theorem normalized_gap_component (a : A) (q : ℝ) (hq : 1<q)
    (sA : CutGraph.Cut T (region a)) (s₀ : CutGraph.Cut T ∅)
    (hNA : 1<Fintype.card (CutGraph.Cut T (region a)))
    (hN₀ : 1<Fintype.card (CutGraph.Cut T ∅))
    (huA : ∀ t, t≠sA →
      GraphSoftMin.cost G T (region a) (fun e => Capacity.c2 (τ e)) sA <
        GraphSoftMin.cost G T (region a) (fun e => Capacity.c2 (τ e)) t)
    (hu₀ : ∀ t, t≠s₀ →
      GraphSoftMin.cost G T ∅ (fun e => Capacity.c2 (τ e)) s₀ <
        GraphSoftMin.cost G T ∅ (fun e => Capacity.c2 (τ e)) t) :
    -((Real.log q)⁻¹*Real.log (1+((Fintype.card (CutGraph.Cut T (region a)) : ℝ)-1)*
      Real.exp (-FiniteSoftMin.gap (GraphSoftMin.cost G T (region a)
        (fun e => Capacity.c2 (τ e))) sA hNA/(Real.log q)⁻¹))) ≤
      annealed q (N.numerator a q) (N.denominator q)-
        CutGraph.minCut G T (region a) (fun e => Capacity.c2 (τ e)) ∧
    annealed q (N.numerator a q) (N.denominator q)-
        CutGraph.minCut G T (region a) (fun e => Capacity.c2 (τ e)) ≤
      (Real.log q)⁻¹*Real.log (1+((Fintype.card (CutGraph.Cut T ∅) : ℝ)-1)*
        Real.exp (-FiniteSoftMin.gap (GraphSoftMin.cost G T ∅
          (fun e => Capacity.c2 (τ e))) s₀ hN₀/(Real.log q)⁻¹)) := by
  rw [conditional_graph_return G T (region a) _ q (N.prefactor q)
    (N.numerator a q) (N.denominator q) hq (N.positive q hq)
    (N.numerator_eq a q hq) (N.denominator_eq q hq)]
  have hc : ∀ e, 0≤Capacity.c2 (τ e) := fun e => (Capacity.capacities_nonnegative (τ e)).2
  simpa only [empty_region_minimum G T _ hc,sub_zero] using
    normalized_gap_two_sided G T (region a) (fun e => Capacity.c2 (τ e)) q hq
      sA s₀ hNA hN₀ huA hu₀
end Normalized

section TropicalGluing
open Replica Replica.PositiveGluing
variable {X H I K Y E F : Type*}
  [Fintype X] [Fintype H] [Fintype I] [Fintype K] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq X] [DecidableEq H] [DecidableEq I] [DecidableEq K] [DecidableEq Y]

/-- The actual positive partition contraction lands in min-plus gluing.
Normalization of an ensemble is supplied separately above, never inferred
from a raw partition identity or from a deterministic T5 network. -/
theorem tropical_gluing_component (G : CutGraph.Graph (X ⊕ (H ⊕ I)) E)
    (Q : CutGraph.Graph (I ⊕ (K ⊕ Y)) F) (c : E→ℝ) (d : F→ℝ)
    (x : X→Bool) (y : Y→Bool) :
    hardTable (glue G Q) (Sum.elim c d) x y =
      FiniteSoftMin.minimum (fun i : I→Bool => hardTable G c x i+hardTable Q d i y) ∧
    Tendsto (fun q : ℝ => -Real.log (∑ i : I→Bool,
      table G (fun e => Real.exp (-c e*Real.log q)) x i *
      table Q (fun f => Real.exp (-d f*Real.log q)) i y)/Real.log q) atTop
      (𝓝 (FiniteSoftMin.minimum (fun i : I→Bool => hardTable G c x i+hardTable Q d i y))) :=
  ⟨hard_table_glue G Q c d x y,glued_valuation_limit G Q c d x y⟩
end TropicalGluing

section Census
open CutPartition CutPartition.Exported.Union19

/-- The literal accepted 19-pair census, including complete proper-mask
coverage, 4314 formal raw/normalized witnesses and 4352 shared leading minima.
Leading multiplicity is exactly one at BOTH endpoints for EVERY mask. -/
def CensusConclusion : Prop :=
  Fintype.card Case=19 ∧ Fintype.card ProperWitness=4314 ∧
  Fintype.card AllMaskWitness=4352 ∧
  (∀ (c : Case) (b : Fin (2^terminalCount c)),
    0<b.val → b.val<2^terminalCount c-1 →
      ∃ r, (input c).properMasks.get r=b) ∧
  (∀ (c : Case) (r : Fin (properCount c)),
    polynomial (input c).originalGraph (input c).originalTerminals
      ((input c).originalRegion ((input c).properMasks.get r)) (input c).left.get ≠
    polynomial (input c).originalGraph (input c).originalTerminals
      ((input c).originalRegion ((input c).properMasks.get r)) (input c).right.get) ∧
  (∀ (c : Case) (r : Fin (properCount c)),
    Ratio.normalized (input c).originalGraph (input c).originalTerminals
      ((input c).originalRegion ((input c).properMasks.get r)) (input c).left.get ≠
    Ratio.normalized (input c).originalGraph (input c).originalTerminals
      ((input c).originalRegion ((input c).properMasks.get r)) (input c).right.get) ∧
  (∀ (c : Case) (b : Fin (2^terminalCount c)),
    CutGraph.minCut (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b)
      (fun e => ((input c).capacityLeft e : ℝ)) =
        (((input c).leadingRecords.get b).exponent : ℝ)/(input c).denominator ∧
    CutGraph.minCut (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b)
      (fun e => ((input c).capacityRight e : ℝ)) =
        (((input c).leadingRecords.get b).exponent : ℝ)/(input c).denominator) ∧
  (∀ (c : Case) (b : Fin (2^terminalCount c)),
    (Finset.univ.filter (fun s : CutGraph.Cut (input c).originalTerminals ((input c).originalRegion b) =>
      exponent (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b)
        (input c).left.get s = ((input c).leadingRecords.get b).exponent)).card=1) ∧
  (∀ (c : Case) (b : Fin (2^terminalCount c)),
    (Finset.univ.filter (fun s : CutGraph.Cut (input c).originalTerminals ((input c).originalRegion b) =>
      exponent (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b)
        (input c).right.get s = ((input c).leadingRecords.get b).exponent)).card=1)

/-- No new finite enumeration and no symbolic/numeric change of claim. -/
theorem census_component : CensusConclusion :=
  ⟨CanonicalCensus.case_card,CanonicalCensus.proper_witness_card,
    CanonicalCensus.all_mask_witness_card,CanonicalCensus.proper_masks_complete,
    CanonicalCensus.all_raw_splits,CanonicalCensus.all_normalized_splits,
    CanonicalCensus.all_shared_leading_minCut,CanonicalCensus.all_leading_left_unique_card,
    CanonicalCensus.all_leading_right_unique_card⟩

/-- Concrete lawful series reduction with unequal normalized full-cut ratios.
Thus T8's extra readout is not a T7 orbit obstruction. -/
theorem split_does_not_exclude_move :
    ¬ (Ratio.normalized Moves.Counterexamples.pathGraph Moves.Counterexamples.pathBoundary
        ({0} : Finset (Fin 3)) MoveControls.pathWeights ≠
      Ratio.normalized Moves.Counterexamples.edgeGraph Finset.univ
        ({0} : Finset (Fin 2)) MoveControls.edgeWeights →
      ¬ Moves.Counterexamples.SeriesMoveAtTwo Moves.Counterexamples.pathGraph
        Moves.Counterexamples.edgeGraph Moves.Counterexamples.pathCapacity
        Moves.Counterexamples.edgeCapacity) :=
  MoveControls.normalized_split_does_not_exclude_series
end Census

section Moves
open Moves Moves.PhysicalBoundedDecision

/-- All four original meanings, earned by the corresponding evidence: checked
physical CONNECT, locally invariant global SEPARATE, complete actual-cell
Motzkin SEPARATE_WITHIN_BOUNDS, and claim-free reason-carrying UNRESOLVED.
In particular a formal partition split is absent from the premises. -/
theorem decision_component {g h : SourceGraphDecoding.Data} (d : Decision g h) :
    Sound d := sound d

/-- These are the actual accepted frozen attempts: 19 earned zero-depth
bounded exclusions at K=0,V=13,E=14; 38 depth1/2 outputs remain UNRESOLVED.
The latter do not assert bounded or global separation. -/
def FrozenMoveConclusion : Prop :=
  ∀ (i : FrozenTierOutputs.Pair) (bn bf tn tf : String),
    (FrozenTierOutputs.zeroOutput.{0} i bn bf tn tf).tag=Tag.SEPARATE_WITHIN_BOUNDS ∧
    BoundedSeparation (FrozenTierOutputs.initial i bn bf) (FrozenTierOutputs.target i tn tf) 0 13 14 ∧
    (∀ depth : Fin 2,
      (FrozenTierOutputs.positiveOutput i depth bn bf tn tf).tag=Tag.UNRESOLVED ∧
      Sound (FrozenTierOutputs.positiveOutput i depth bn bf tn tf))

theorem frozen_moves_component : FrozenMoveConclusion := by
  intro i bn bf tn tf
  exact ⟨FrozenTierOutputs.zeroOutput_tag i bn bf tn tf,
    FrozenTierOutputs.zeroOutput_sound i bn bf tn tf,
    fun depth => ⟨FrozenTierOutputs.positiveOutput_tag i depth bn bf tn tf,
      FrozenTierOutputs.positiveOutput_sound i depth bn bf tn tf⟩⟩
end Moves

/-- The fixed finite T8/T7 portion is an unconditional theorem over accepted
original inputs. The modular/replica endpoints above quantify their independent
matrix, spectral, incidence and ensemble inputs; they combine without asserting
that any single model realizes all these input adapters simultaneously. -/
theorem finite_census_and_move_outputs : CensusConclusion ∧ FrozenMoveConclusion :=
  ⟨census_component,frozen_moves_component⟩

end SixBirdsQGGR.Integration.ModularReplica
