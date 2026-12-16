import SixBirdsQGGR.Entropy.SupportedLog

/-! Logarithm continuity on the open positive cone of self-adjoint matrices.
The L2 operator norm is explicit; its topology is the usual matrix topology. -/

noncomputable section
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Filter Topology

namespace SixBirdsQGGR.EntropyVariation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance matrixCStar : CStarAlgebra (CMatrix ι ι) where
  toCompleteSpace := FiniteDimensional.complete ℂ _

abbrev SelfAdjointMatrix (ι : Type*) [Fintype ι] := selfAdjoint (CMatrix ι ι)

def positiveCone : Set (SelfAdjointMatrix ι) := {A | (A : CMatrix ι ι).PosDef}

theorem selfAdjoint_isHermitian (A : SelfAdjointMatrix ι) :
    (A : CMatrix ι ι).IsHermitian := A.property

theorem positiveCone_spectrum (A : SelfAdjointMatrix ι) :
    A ∈ positiveCone ↔ spectrum ℝ (A : CMatrix ι ι) ⊆ Set.Ioi 0 := by
  rw [positiveCone, Set.mem_setOf_eq,
    (selfAdjoint_isHermitian A).posDef_iff_eigenvalues_pos,
    (selfAdjoint_isHermitian A).spectrum_real_eq_range_eigenvalues]
  simp only [Set.range_subset_iff, Set.mem_Ioi]

theorem positiveCone_open : IsOpen (positiveCone (ι := ι)) := by
  apply isOpen_iff_mem_nhds.mpr
  intro A hA
  have h := (upperHemicontinuous_spectrum ℝ (CMatrix ι ι)).upperHemicontinuousAt
    (A : CMatrix ι ι)
  have he := h.forall_isOpen (Set.Ioi 0) isOpen_Ioi ((positiveCone_spectrum A).mp hA)
  have hc := (continuous_subtype_val :
    Continuous (fun A : SelfAdjointMatrix ι => (A : CMatrix ι ι))).continuousAt (x := A)
  filter_upwards [hc.eventually he] with B hB
  exact (positiveCone_spectrum B).mpr hB

theorem supportedLog_continuousOn :
    ContinuousOn (fun A : SelfAdjointMatrix ι => supportedLog (A : CMatrix ι ι))
      positiveCone := by
  change ContinuousOn (fun A : SelfAdjointMatrix ι => cfc Real.log (A : CMatrix ι ι)) _
  apply ContinuousOn.cfc_of_mem_nhdsSet (s := Set.Ioi 0) Real.log
  · apply isOpen_Ioi.mem_nhdsSet.mpr
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨A,hA,hx⟩
    exact (positiveCone_spectrum A).mp hA hx
  · exact continuous_subtype_val.continuousOn

theorem supportedLog_continuousAt (A : SelfAdjointMatrix ι)
    (hA : (A : CMatrix ι ι).PosDef) :
    ContinuousAt (fun B : SelfAdjointMatrix ι => supportedLog (B : CMatrix ι ι)) A :=
  supportedLog_continuousOn.continuousAt (positiveCone_open.mem_nhds hA)

end SixBirdsQGGR.EntropyVariation
