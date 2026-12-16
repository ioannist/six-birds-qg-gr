import SixBirdsQGGR.Tensors.FirstLaw
import SixBirdsQGGR.Entropy.OAQECStratumAmbient

/-! Return all three local Harlow terms to the original graph-cut interface
when both certified matrix factorizations describe the same boundary family.
No entropy equality or derivative equality is supplied as a premise. -/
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
variable {A B C D K L : S → Type*}
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (C a)] [∀ a, Fintype (D a)]
  [∀ a, Fintype (K a)] [∀ a, Fintype (L a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, DecidableEq (C a)] [∀ a, DecidableEq (D a)]
  [∀ a, DecidableEq (K a)] [∀ a, DecidableEq (L a)]
variable (Code : OAQEC.StratumFamily A B C D K L)

/-- The actual boundary density matrix identifies the tensor network and code.
All code normalization and both physical isometries are local hypotheses. -/
theorem harlow_hasDerivAt
    (U : ℝ → CMatrix P (OAQEC.Left A C)) (W : ℝ → CMatrix Q (OAQEC.Right B D))
    (Δ : OAQEC.StratumTangent A B C D K L) (t : ℝ)
    (hd : Code.Differentiates Δ t) (hp : Code.Regular t)
    (hc : ∀ᶠ s in 𝓝 t, Code.Certified s)
    (hi : ∀ᶠ s in 𝓝 t, IsEncoding (U s) ∧ IsEncoding (W s))
    (he : ∀ᶠ s in 𝓝 t, (Fcut.boundary s).matrix=
      OAQEC.ambientEncoding (Code.ket s) (U s) (W s)*
        (Code.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*
        (OAQEC.ambientEncoding (Code.ket s) (U s) (W s))ᴴ) :
    HasDerivAt Fcut.entropy (Code.stateTerm Δ t+Code.areaTerm Δ t+Code.bulkSlope Δ t) t := by
  apply (Code.ambient_firstLaw U W Δ t hd hp hc hi).congr_of_eventuallyEq
  filter_upwards [he] with s hs
  change vonNeumannEntropy (partialTraceRight (Fcut.boundary s).matrix)=_
  rw [hs]
  rfl

/-- Both original-domain derivative returns are derived, then identified by
uniqueness. The RHS uses derivatives of the original full bond capacities. -/
theorem harlow_cut_firstLaw
    (U : ℝ → CMatrix P (OAQEC.Left A C)) (W : ℝ → CMatrix Q (OAQEC.Right B D))
    (Δ : OAQEC.StratumTangent A B C D K L) (t : ℝ)
    (hd : Code.Differentiates Δ t) (hp : Code.Regular t)
    (hc : ∀ᶠ s in 𝓝 t, Code.Certified s)
    (hi : ∀ᶠ s in 𝓝 t, IsEncoding (U s) ∧ IsEncoding (W s))
    (he : ∀ᶠ s in 𝓝 t, (Fcut.boundary s).matrix=
      OAQEC.ambientEncoding (Code.ket s) (U s) (W s)*
        (Code.logical s : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*
        (OAQEC.ambientEncoding (Code.ket s) (U s) (W s))ᴴ)
    (H : ∀ e, EntropyVariation.SelfAdjointMatrix (δ e))
    (hτ : ∀ e, HasDerivAt (fun s => ModularCut.densitySelfAdjoint (Fcut.τ s e)) (H e) t)
    (hpos : ∀ e, (Fcut.τ t e).matrix.PosDef)
    (hcert : ∀ᶠ s in 𝓝 t, Fcut.Certified s)
    (hchamber : Fcut.capacity t ∈ FiniteCuts.rowChamber (CutGraph.incidence Gph T Rgn) active) :
    deriv Fcut.entropy t=Code.stateTerm Δ t+Code.areaTerm Δ t+Code.bulkSlope Δ t ∧
      Code.stateTerm Δ t+Code.areaTerm Δ t+Code.bulkSlope Δ t=
        ∑ e, CutGraph.incidence Gph T Rgn active e*deriv (fun s => Fcut.capacity s e) t ∧
      deriv Fcut.entropy t=deriv (fun s => CutGraph.minCut Gph T Rgn (Fcut.capacity s)) t := by
  have hs := (harlow_hasDerivAt Fcut Code U W Δ t hd hp hc hi he).deriv
  exact ⟨hs,hs.symm.trans (firstLaw_actual_capacity Fcut t H hτ hpos hcert hchamber),
    (firstLaw Fcut t H hτ hpos hcert hchamber).2.2⟩

/-- On any certified open interval, the original boundary entropy, all three
Harlow terms, original full-bond capacity derivatives and actual min-cut
derivative agree at every point. One such package may be supplied per region. -/
theorem harlow_cut_firstLaw_on
    (U : ℝ → CMatrix P (OAQEC.Left A C)) (W : ℝ → CMatrix Q (OAQEC.Right B D))
    (I : Set ℝ) (hI : IsOpen I) (Δ : ℝ → OAQEC.StratumTangent A B C D K L)
    (hd : ∀ t ∈ I, Code.Differentiates (Δ t) t) (hp : ∀ t ∈ I, Code.Regular t)
    (hc : ∀ t ∈ I, Code.Certified t)
    (hi : ∀ t ∈ I, IsEncoding (U t) ∧ IsEncoding (W t))
    (he : ∀ t ∈ I, (Fcut.boundary t).matrix=
      OAQEC.ambientEncoding (Code.ket t) (U t) (W t)*
        (Code.logical t : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B))*
        (OAQEC.ambientEncoding (Code.ket t) (U t) (W t))ᴴ)
    (H : ℝ → ∀ e, EntropyVariation.SelfAdjointMatrix (δ e))
    (hτ : ∀ t ∈ I, ∀ e, HasDerivAt (fun s => ModularCut.densitySelfAdjoint (Fcut.τ s e)) (H t e) t)
    (hpos : ∀ t ∈ I, ∀ e, (Fcut.τ t e).matrix.PosDef)
    (hcert : ∀ t ∈ I, Fcut.Certified t)
    (hchamber : ∀ t ∈ I,
      Fcut.capacity t ∈ FiniteCuts.rowChamber (CutGraph.incidence Gph T Rgn) active) :
    ∀ t ∈ I,
      deriv Fcut.entropy t=Code.stateTerm (Δ t) t+Code.areaTerm (Δ t) t+Code.bulkSlope (Δ t) t ∧
      Code.stateTerm (Δ t) t+Code.areaTerm (Δ t) t+Code.bulkSlope (Δ t) t=
        ∑ e, CutGraph.incidence Gph T Rgn active e*deriv (fun s => Fcut.capacity s e) t ∧
      deriv Fcut.entropy t=deriv (fun s => CutGraph.minCut Gph T Rgn (Fcut.capacity s)) t := by
  intro t ht
  have germ (p : ℝ → Prop) (h : ∀ s ∈ I, p s) : ∀ᶠ s in 𝓝 t, p s := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact h s hs
  exact harlow_cut_firstLaw Fcut Code U W (Δ t) t (hd t ht) (hp t ht)
    (germ _ hc) (germ _ hi) (germ _ he) (H t) (hτ t ht) (hpos t ht)
    (germ _ hcert) (hchamber t ht)

end SixBirdsQGGR.CutFirstLaw.Family
