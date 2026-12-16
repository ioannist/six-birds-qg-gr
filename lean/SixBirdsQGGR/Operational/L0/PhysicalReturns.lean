import SixBirdsQGGR.Operational.L0.FutureProtocols
import SixBirdsQGGR.Operational.ContinuationRecognition

/-! Native continuation outputs are defined on actual prepared public histories
before being descended to the original behavioral quotient. Existing complete
lab/final tomography tests remain in the alphabet. New exported-memory tests
preserve exactly that equivalence, and actual reported updates descend. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.ExportedFuture
open Process InstrumentTrees Experiments
open History.ExportedMemory
variable {A B : LocalMemory.Alphabet} {i : Fin A.states} {j : Fin B.states}
  {γ : Type*} [Fintype γ]

def publicOutput (x : PublicState) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :=
  ExportedFuture.treeLeaf x.experiment.schedule.final x.report
    (LocalMemory.Exported.output x.experiment.preparation.data x.experiment.preparation.target T U l m σ)

theorem public_output_return (x : PublicState) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    publicOutput x T U l m σ = processOutput x.raw
      (LocalMemory.Exported.choi T l) (LocalMemory.Exported.choi U m) σ := by
  rw [publicOutput,LocalMemory.Exported.native_output_return,← process_tree_leaf_return]
  rfl

theorem public_output_positive (x : PublicState) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (hσ : σ.PosSemidef) : (publicOutput x T U l m σ).PosSemidef :=
  tree_leaf_positive _ _ _ (LocalMemory.Exported.output_positive _
    (canonical_native_positive x.experiment.preparation.geometry) _ _ _ _ _ σ hσ)

theorem public_output_constant (x y : PublicState) (h : Physical.Equivalent x y)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    publicOutput x T U l m σ = publicOutput y T U l m σ := by
  rw [public_output_return,public_output_return,(Physical.equivalent_iff_raw x y).mp h]

def physicalOutput (x : Physical.State) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :=
  Quotient.lift (fun x => publicOutput x T U l m σ)
    (fun x y h => public_output_constant x y h T U l m σ) x

theorem physical_output_state (x : PublicState) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    physicalOutput (Physical.state x) T U l m σ = publicOutput x T U l m σ := rfl

theorem physical_output_return (x : Physical.State) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    physicalOutput x T U l m σ = processOutput (Physical.matrix x)
      (LocalMemory.Exported.choi T l) (LocalMemory.Exported.choi U m) σ := by
  induction x using Quotient.inductionOn with
  | h x => exact public_output_return x T U l m σ

theorem physical_output_positive (x : Physical.State) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ))
    (hσ : σ.PosSemidef) : (physicalOutput x T U l m σ).PosSemidef := by
  induction x using Quotient.inductionOn with
  | h x => exact public_output_positive x T U l m σ hσ

/-- Actual selected update square on the unchanged operational quotient;
the old public leaf and every new final leaf are kept verbatim. -/
theorem physical_advance_return (x : Physical.State) (V : Protocol) (n : Leaves V)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    physicalOutput (Physical.advance x V n) T U l m σ =
      treeLeaf V n (physicalOutput x T U l m σ) := by
  rw [physical_output_return,Physical.advance_return,process_tree_leaf_return,← physical_output_return]

universe u
def AllExportsEqual (x y : PublicState) : Prop :=
  ∀ (A B : LocalMemory.Alphabet) (i : Fin A.states) (j : Fin B.states)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (γ : Type u) [Fintype γ]
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)),
    publicOutput x T U l m σ = publicOutput y T U l m σ

def ExpandedEquivalent (x y : PublicState) : Prop := Physical.Equivalent x y ∧ AllExportsEqual.{u} x y

theorem expanded_equivalent_iff (x y : PublicState) :
    ExpandedEquivalent.{u} x y ↔ Physical.Equivalent x y := by
  constructor
  · exact And.left
  · intro h
    refine ⟨h,?_⟩
    intro A B i j T U l m γ _ σ
    exact public_output_constant x y h T U l m σ

theorem expanded_equivalent_iff_matrix (x y : PublicState) :
    ExpandedEquivalent.{u} x y ↔ x.raw = y.raw := by
  rw [expanded_equivalent_iff,Physical.equivalent_iff_raw]

theorem expanded_future_equivalence (x y : PublicState) (h : ExpandedEquivalent.{u} x y)
    (V : Protocol) (n : Leaves V) :
    ExpandedEquivalent.{u} (x.advance (fun _ => V) n) (y.advance (fun _ => V) n) :=
  (expanded_equivalent_iff _ _).mpr (Physical.future_equivalent x y h.1 V n)

/-- Exact continuation image recognition is unchanged by these added tests.
The generated native procedure carrier was defined before this identification. -/
theorem continuation_representation_bijective : Function.Bijective Physical.recognizedRepresentation :=
  Physical.recognizedRepresentation_bijective

end SixBirdsQGGR.Operational.History.ExportedFuture
