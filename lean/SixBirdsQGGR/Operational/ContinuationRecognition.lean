import SixBirdsQGGR.Process.ContinuationImage
import SixBirdsQGGR.Operational.NominalPreparation

/-! Exact intrinsic image of the physical continuation-behaviour quotient.
The operational carrier precedes recognition. Surjectivity uses the actual
canonical preparation theorem and an actual complete reported instrument.
Raw schedules remain on labelled histories, not on this quotient. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments.Physical
open Process InstrumentTrees FinalOperations

theorem public_recognized (x : PublicState) : ContinuationImage.Recognized x.raw :=
  ContinuationImage.tree_recognized x.experiment.preparation.target
    x.experiment.preparation.normalized x.experiment.preparation.control
    x.experiment.schedule.final x.report

theorem matrix_recognized (s : State) : ContinuationImage.Recognized (matrix s) := by
  induction s using Quotient.inductionOn with | h x => exact public_recognized x

theorem recognized_public_realization (W : CMatrix Wire Wire)
    (hW : ContinuationImage.Recognized W) : ∃ x : PublicState, x.raw=W := by
  obtain ⟨ψ,hψ,ρ,I,o,he⟩ := (ContinuationImage.recognized_iff_instrument W).mp hW
  let p := Preparation.ofDensity ρ ψ hψ
  let e : Experiment := ⟨p,⟨[],[],.step I (fun _ => .stop)⟩⟩
  refine ⟨⟨e,⟨o,()⟩⟩,?_⟩
  have hp : p.seed=switch ψ ρ.matrix := by
    change switch ψ p.control.matrix=_
    rw [Preparation.of_density_control]
  change InstrumentTrees.branch (.step I (fun _ => .stop)) ⟨o,()⟩ p.seed=W
  rw [hp,he]
  ext i j
  simp [InstrumentTrees.branch,operator,Hidden,Instrument.branch,apply,krausMap,
    Fintype.sum_prod_type,Matrix.sum_apply]

theorem matrix_image_iff (W : CMatrix Wire Wire) :
    (∃ s : State, matrix s=W) ↔ ContinuationImage.Recognized W := by
  constructor
  · rintro ⟨s,rfl⟩
    exact matrix_recognized s
  · intro h
    obtain ⟨x,hx⟩ := recognized_public_realization W h
    exact ⟨state x,hx⟩

def RecognizedPoint := {W : CMatrix Wire Wire // ContinuationImage.Recognized W}

def recognizedRepresentation (s : State) : RecognizedPoint := ⟨matrix s,matrix_recognized s⟩

theorem recognizedRepresentation_bijective : Function.Bijective recognizedRepresentation := by
  constructor
  · intro s t h
    exact matrix_injective (congrArg Subtype.val h)
  · rintro ⟨W,hW⟩
    obtain ⟨s,hs⟩ := (matrix_image_iff W).mpr hW
    exact ⟨s,Subtype.ext hs⟩

def recognizedEquiv : State ≃ RecognizedPoint :=
  Equiv.ofBijective recognizedRepresentation recognizedRepresentation_bijective

theorem recognizedEquiv_matrix (s : State) : (recognizedEquiv s).val=matrix s := rfl

end SixBirdsQGGR.Operational.Experiments.Physical
