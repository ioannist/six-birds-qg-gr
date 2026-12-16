import SixBirdsQGGR.Entropy.OAQECStratum

/-! Local support-stratum return to the original ambient physical matrices.
All normalizations and both rectangular isometries are local interval laws. -/
noncomputable section
open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.OAQEC.StratumFamily
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B E F D G : S → Type*}
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
  [∀ a, Fintype (D a)] [∀ a, Fintype (G a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, DecidableEq (E a)] [∀ a, DecidableEq (F a)]
  [∀ a, DecidableEq (D a)] [∀ a, DecidableEq (G a)]
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
variable (C : StratumFamily A B E F D G)

def ambientEntropy (L : ℝ → CMatrix P (Left A E)) (R : ℝ → CMatrix Q (Right B F)) (t : ℝ) : ℝ :=
  vonNeumannEntropy (partialTraceRight (ambientEncoding (C.ket t) (L t) (R t)*
    (C.logical t : CMatrix (Logical A B) (Logical A B))*(ambientEncoding (C.ket t) (L t) (R t))ᴴ))

def ambientState (L : ℝ → CMatrix P (Left A E)) (R : ℝ → CMatrix Q (Right B F))
    (t : ℝ) (hc : C.Certified t) (hL : IsEncoding (L t)) (hR : IsEncoding (R t)) : Density (P × Q) :=
  ambientEncode (C.ket t) hc.edgeNormalized (L t) (R t) hL hR
    ⟨C.logical t,hc.logicalPositive,hc.logicalTrace⟩

theorem ambientEntropy_eq_state (L : ℝ → CMatrix P (Left A E)) (R : ℝ → CMatrix Q (Right B F))
    (t : ℝ) (hc : C.Certified t) (hL : IsEncoding (L t)) (hR : IsEncoding (R t)) :
    C.ambientEntropy L R t=vonNeumannEntropy (C.ambientState L R t hc hL hR).marginalRight.matrix := rfl

theorem ambientEntropy_eq (L : ℝ → CMatrix P (Left A E)) (R : ℝ → CMatrix Q (Right B F))
    (t : ℝ) (hc : C.Certified t) (hL : IsEncoding (L t)) (hR : IsEncoding (R t)) :
    C.ambientEntropy L R t=C.entropy t :=
  ambient_entropy (C.ket t) hc.edgeNormalized (L t) (R t) hL hR
    ⟨C.logical t,hc.logicalPositive,hc.logicalTrace⟩

/-- Actual ambient entropy with all three terms on a local support stratum.
The physical embedding's entropy contribution is handled by its actual
rectangular isometric spectrum, including every unused ambient coordinate. -/
theorem ambient_firstLaw (L : ℝ → CMatrix P (Left A E)) (R : ℝ → CMatrix Q (Right B F))
    (Δ : StratumTangent A B E F D G) (t : ℝ)
    (hd : C.Differentiates Δ t) (hp : C.Regular t) (hc : ∀ᶠ s in 𝓝 t, C.Certified s)
    (hi : ∀ᶠ s in 𝓝 t, IsEncoding (L s) ∧ IsEncoding (R s)) :
    HasDerivAt (C.ambientEntropy L R) (C.stateTerm Δ t+C.areaTerm Δ t+C.bulkSlope Δ t) t := by
  apply (C.firstLaw Δ t hd hp hc).congr_of_eventuallyEq
  filter_upwards [hc,hi] with s hs hls
  exact C.ambientEntropy_eq L R s hs hls.1 hls.2

theorem ambient_firstLaw_on (L : ℝ → CMatrix P (Left A E)) (R : ℝ → CMatrix Q (Right B F))
    (U : Set ℝ) (hU : IsOpen U) (Δ : ℝ → StratumTangent A B E F D G)
    (hd : ∀ t ∈ U, C.Differentiates (Δ t) t) (hp : ∀ t ∈ U, C.Regular t)
    (hc : ∀ t ∈ U, C.Certified t)
    (hi : ∀ t ∈ U, IsEncoding (L t) ∧ IsEncoding (R t)) :
    ∀ t ∈ U, deriv (C.ambientEntropy L R) t=
      C.stateTerm (Δ t) t+C.areaTerm (Δ t) t+C.bulkSlope (Δ t) t := by
  intro t ht
  apply (C.ambient_firstLaw L R (Δ t) t (hd t ht) (hp t ht) _ _).deriv
  · filter_upwards [hU.mem_nhds ht] with s hs
    exact hc s hs
  · filter_upwards [hU.mem_nhds ht] with s hs
    exact hi s hs

end SixBirdsQGGR.OAQEC.StratumFamily
