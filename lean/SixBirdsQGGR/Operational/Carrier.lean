import SixBirdsQGGR.Operational.L0.TotalDomain
import SixBirdsQGGR.Operational.L0.ContinuationAssembly
import SixBirdsQGGR.Operational.Cone

/-! Typed links between initial nominal sources, complete continuation states,
selected events and retained histories. The matrix identifications are proved
from actual native generation; none defines operational validity as an image. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.DomainEmbeddings
open Process InstrumentTrees Experiments Experiments.Physical

def nominalProcess (W : Nominal.ProcessPoint) : RecognizedPoint := by
  refine ⟨W.val,?_⟩
  obtain ⟨ψ,hψ,ρ,h⟩ := W.property
  rw [h]
  simpa only [branch_stop] using ContinuationImage.tree_recognized ψ hψ ρ .stop ()

theorem nominal_event_square (n : Nominal.Carrier) :
    recognizedRepresentation n.val = nominalProcess (Nominal.represent n) := Subtype.ext rfl

theorem nominal_contextual_parent_square (n : Nominal.Carrier) :
    ContinuationAssembly.representedGeometry (nominalProcess (Nominal.represent n)) = Nominal.geometry n ∧
    ContinuationAssembly.representedQuantum (nominalProcess (Nominal.represent n)) = Nominal.quantum n := by
  rw [← nominal_event_square,← ContinuationAssembly.geometry_square,← ContinuationAssembly.quantum_square]
  exact ⟨ContinuationReadouts.nominal_geometry n,ContinuationReadouts.nominal_quantum n⟩

def nominalTotal (n : Nominal.Carrier) : ContinuationDomains.TotalCarrier := by
  refine ⟨n.val,?_⟩
  refine ⟨Nominal.source n,[],?_⟩
  change Nominal.prepared (Nominal.source n) = n.val
  exact Nominal.source_state n

theorem nominal_total_square (n : Nominal.Carrier) :
    (ContinuationDomains.representTotal (nominalTotal n)).val = (Nominal.represent n).val := rfl

theorem total_event_square (n : ContinuationDomains.TotalCarrier) :
    (recognizedRepresentation n.val).val = (ContinuationDomains.representTotal n).val := rfl

/-- The continuation parent comparison is made to queried event tables, while
the nominal parent comparison also admits its fixed-order comb interpretation. -/
theorem nominal_fixed_comb_embedding (n : Nominal.Carrier) (c : Qubit)
    (P Q : List TrustedLab.Symbol) (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
    (r : LocalFrame.Setting) (o : Qubit) :
    ContinuationReadouts.quantum n.val c P Q w v r o =
      (bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v) (LocalFrame.finalEffect r o)
        (Nominal.quantumMatrix n c)).re := by
  rw [ContinuationReadouts.nominal_quantum]
  exact Nominal.quantum_return n c P Q w v r o

/-- Existing all-word tomography stays the faithfulness criterion on selected
continuation events, separately from the nominal rank-three geometry test. -/
theorem event_tomography_faithful (s t : State) :
    (∀ (P Q : List TrustedLab.Symbol) (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
      (r : LocalFrame.Setting) (o : Qubit),event s P Q w v r o = event t P Q w v r o) ↔ s=t := events_faithful s t

end SixBirdsQGGR.Operational.History.DomainEmbeddings
