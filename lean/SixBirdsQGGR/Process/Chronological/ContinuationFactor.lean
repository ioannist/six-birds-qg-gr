import SixBirdsQGGR.Process.Chronological.FinalReturns

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Chronological.Fixed
open LocalOperation Operational.History.Output

def futureBehavior (ψ:Qubit→ℂ) (ρ:CMatrix Qubit Qubit) (u:List (KrausChannel Final))
 (r:ProductFrame.Settings) (a b f:Qubit) : ℂ :=
 Matrix.trace (LocalFrame.finalEffect r.2.2 f * evolveWord
  (qprime (frameReports r.1) (frameReports r.2.1) 0 (targetOuter ψ ⊗ₖ ρ) a b) u)

theorem future_behavior_return (ψ:Qubit→ℂ) (ρ:Density Qubit) (u:List (KrausChannel Final))
 (r:ProductFrame.Settings) (a b f:Qubit) :
 futureBehavior ψ ρ.matrix u r a b f=MeasurementReturn.probability r a b f
  (Continuation.run (switch ψ ρ.matrix) u) := by
 rw [futureBehavior,future_word_return,frame_signature,frame_signature]
 exact (process_output_pairing _ _ _ _).symm

theorem named_fS_future_factor (ψ:Qubit→ℂ) (ρ:Density Qubit) (u:List (KrausChannel Final)) :
 witnessFunctional (futureBehavior ψ ρ.matrix u)=
 Matrix.trace (WitnessModel.witness*Continuation.run (switch ψ ρ.matrix) u) := by
 have he : witnessFunctional (futureBehavior ψ ρ.matrix u)=
  WitnessMeasurement.measured (Continuation.run (switch ψ ρ.matrix) u) := by
   simp only [witnessFunctional,WitnessMeasurement.measured,future_behavior_return]
 rw [he,WitnessMeasurement.measured_trace]

def treeBehavior (ψ:Qubit→ℂ) (ρ:CMatrix Qubit Qubit) (T:InstrumentTrees.Protocol)
 (l:InstrumentTrees.Leaves T) (r:ProductFrame.Settings) (a b f:Qubit) : ℂ :=
 Matrix.trace (LocalFrame.finalEffect r.2.2 f * treeLeaf T l
  (qprime (frameReports r.1) (frameReports r.2.1) 0 (targetOuter ψ ⊗ₖ ρ) a b))

theorem tree_behavior_return (ψ:Qubit→ℂ) (ρ:Density Qubit) (T:InstrumentTrees.Protocol)
 (l:InstrumentTrees.Leaves T) (r:ProductFrame.Settings) (a b f:Qubit) :
 treeBehavior ψ ρ.matrix T l r a b f=MeasurementReturn.probability r a b f
  (InstrumentTrees.branch T l (switch ψ ρ.matrix)) := by
 rw [treeBehavior,future_tree_return,frame_signature,frame_signature]
 exact (process_output_pairing _ _ _ _).symm

/-- Selected leaves retain their raw mass; no division or postselection occurs. -/
theorem named_fS_tree_factor (ψ:Qubit→ℂ) (ρ:Density Qubit) (T:InstrumentTrees.Protocol)
 (l:InstrumentTrees.Leaves T) :
 witnessFunctional (treeBehavior ψ ρ.matrix T l)=
 Matrix.trace (WitnessModel.witness*InstrumentTrees.branch T l (switch ψ ρ.matrix)) := by
 have he : witnessFunctional (treeBehavior ψ ρ.matrix T l)=
  WitnessMeasurement.measured (InstrumentTrees.branch T l (switch ψ ρ.matrix)) := by
   simp only [witnessFunctional,WitnessMeasurement.measured,tree_behavior_return]
 rw [he,WitnessMeasurement.measured_trace]

end SixBirdsQGGR.Process.Chronological.Fixed
