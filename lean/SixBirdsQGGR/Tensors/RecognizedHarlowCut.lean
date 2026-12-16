import SixBirdsQGGR.Tensors.FirstLaw
import SixBirdsQGGR.Entropy.RecognizedFamily

/-! Return an arbitrary complementary-recovered code's three-term first law to
original full-bond capacities and the certified unique graph-cut minimum. -/
noncomputable section
open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.CutFirstLaw.Family
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {δ η μ ν : E → Type*}
  [∀ e, Fintype (δ e)] [∀ e, Fintype (η e)] [∀ e, Fintype (μ e)] [∀ e, Fintype (ν e)]
  [∀ e, DecidableEq (δ e)] [∀ e, DecidableEq (η e)]
  [∀ e, DecidableEq (μ e)] [∀ e, DecidableEq (ν e)]
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
variable {Gph : CutGraph.Graph V E} {T Rgn : Finset V} {active : CutGraph.Cut T Rgn}
variable (Fcut : Family Gph T Rgn active δ η μ ν P Q)
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B D K : S → Type*}
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (D a)] [∀ a, Fintype (K a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)] [∀ a, DecidableEq (D a)] [∀ a, DecidableEq (K a)]
  [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]
variable (Code : AbstractRecovery.RecognizedFamily A B D K P Q)

theorem recognized_harlow_hasDerivAt (Δ : AbstractRecovery.RecognizedTangent A B D K P Q) (t : ℝ)
    (hd : Code.Differentiates Δ t) (hp : Code.Regular t) (hc : ∀ᶠ s in 𝓝 t, Code.Certified s)
    (he : ∀ᶠ s in 𝓝 t, (Fcut.boundary s).matrix=Code.encoding s*
      (Code.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*(Code.encoding s)ᴴ) :
    HasDerivAt Fcut.entropy (Code.stateTerm Δ t+Code.areaTerm Δ t+Code.bulkSlope Δ t) t := by
  apply (Code.firstLaw Δ t hd hp hc).congr_of_eventuallyEq
  filter_upwards [he] with s hs
  change vonNeumannEntropy (partialTraceRight (Fcut.boundary s).matrix)=_
  rw [hs]
  rfl

theorem recognized_harlow_cut_firstLaw (Δ : AbstractRecovery.RecognizedTangent A B D K P Q) (t : ℝ)
    (hd : Code.Differentiates Δ t) (hp : Code.Regular t) (hc : ∀ᶠ s in 𝓝 t, Code.Certified s)
    (he : ∀ᶠ s in 𝓝 t, (Fcut.boundary s).matrix=Code.encoding s*
      (Code.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*(Code.encoding s)ᴴ)
    (H : ∀ e, EntropyVariation.SelfAdjointMatrix (δ e))
    (hτ : ∀ e, HasDerivAt (fun s => ModularCut.densitySelfAdjoint (Fcut.τ s e)) (H e) t)
    (hpos : ∀ e, (Fcut.τ t e).matrix.PosDef)
    (hcert : ∀ᶠ s in 𝓝 t, Fcut.Certified s)
    (hchamber : Fcut.capacity t ∈ FiniteCuts.rowChamber (CutGraph.incidence Gph T Rgn) active) :
    deriv Fcut.entropy t=Code.stateTerm Δ t+Code.areaTerm Δ t+Code.bulkSlope Δ t ∧
      Code.stateTerm Δ t+Code.areaTerm Δ t+Code.bulkSlope Δ t=
        ∑ e, CutGraph.incidence Gph T Rgn active e*deriv (fun s => Fcut.capacity s e) t ∧
      deriv Fcut.entropy t=deriv (fun s => CutGraph.minCut Gph T Rgn (Fcut.capacity s)) t := by
  have hs := (recognized_harlow_hasDerivAt Fcut Code Δ t hd hp hc he).deriv
  exact ⟨hs,hs.symm.trans (firstLaw_actual_capacity Fcut t H hτ hpos hcert hchamber),
    (firstLaw Fcut t H hτ hpos hcert hchamber).2.2⟩

theorem recognized_harlow_cut_firstLaw_on (U : Set ℝ) (hU : IsOpen U)
    (Δ : ℝ → AbstractRecovery.RecognizedTangent A B D K P Q)
    (hd : ∀ t ∈ U, Code.Differentiates (Δ t) t) (hp : ∀ t ∈ U, Code.Regular t)
    (hc : ∀ t ∈ U, Code.Certified t)
    (he : ∀ t ∈ U, (Fcut.boundary t).matrix=Code.encoding t*
      (Code.logical t : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*(Code.encoding t)ᴴ)
    (H : ℝ → ∀ e, EntropyVariation.SelfAdjointMatrix (δ e))
    (hτ : ∀ t ∈ U, ∀ e, HasDerivAt (fun s => ModularCut.densitySelfAdjoint (Fcut.τ s e)) (H t e) t)
    (hpos : ∀ t ∈ U, ∀ e, (Fcut.τ t e).matrix.PosDef)
    (hcert : ∀ t ∈ U, Fcut.Certified t)
    (hchamber : ∀ t ∈ U, Fcut.capacity t ∈ FiniteCuts.rowChamber (CutGraph.incidence Gph T Rgn) active) :
    ∀ t ∈ U,
      deriv Fcut.entropy t=Code.stateTerm (Δ t) t+Code.areaTerm (Δ t) t+Code.bulkSlope (Δ t) t ∧
      Code.stateTerm (Δ t) t+Code.areaTerm (Δ t) t+Code.bulkSlope (Δ t) t=
        ∑ e, CutGraph.incidence Gph T Rgn active e*deriv (fun s => Fcut.capacity s e) t ∧
      deriv Fcut.entropy t=deriv (fun s => CutGraph.minCut Gph T Rgn (Fcut.capacity s)) t := by
  intro t ht
  have germ (p : ℝ → Prop) (h : ∀ s ∈ U, p s) : ∀ᶠ s in 𝓝 t, p s := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact h s hs
  exact recognized_harlow_cut_firstLaw Fcut Code (Δ t) t (hd t ht) (hp t ht) (germ _ hc) (germ _ he)
    (H t) (hτ t ht) (hpos t ht) (germ _ hcert) (hchamber t ht)

end SixBirdsQGGR.CutFirstLaw.Family
