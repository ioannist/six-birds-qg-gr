import SixBirdsQGGR.Process.Chronological.NativeReturn

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Chronological
open LocalOperation Operational.History.Output

/-- Actual fixed-chronology outcome behavior at the unchanged named witness settings. -/
def witnessBehavior (ψ:Qubit→ℂ) (ρ:CMatrix Qubit Qubit)
 (r:ProductFrame.Settings) (a b f:Qubit) : ℂ :=
 Matrix.trace (LocalFrame.finalEffect r.2.2 f *
  qprime frameReports frameReports 0 ψ ρ r.1 r.2.1 a b)

/-- Independently supplied weight table; the chronological readout does not store this. -/
def witnessFunctional (p:ProductFrame.Settings→Qubit→Qubit→Qubit→ℂ) : ℂ :=
 ∑r,∑a,∑b,∑f,(WitnessMeasurement.outcomeWeight r a b f:ℂ)*p r a b f

theorem witness_behavior_return (ψ:Qubit→ℂ) (ρ:Density Qubit)
 (r:ProductFrame.Settings) (a b f:Qubit) :
 witnessBehavior ψ ρ.matrix r a b f = MeasurementReturn.probability r a b f (switch ψ ρ.matrix) := by
 rw [witnessBehavior,qprime_return,frame_signature,frame_signature]
 exact (process_output_pairing _ _ _ _).symm

/-- Named f_S factorization through the actual changed-alphabet chronological behavior. -/
theorem named_witness_factor (ψ:Qubit→ℂ) (ρ:Density Qubit) :
 witnessFunctional (witnessBehavior ψ ρ.matrix) = Matrix.trace (WitnessModel.witness*switch ψ ρ.matrix) := by
 have he : witnessFunctional (witnessBehavior ψ ρ.matrix)=WitnessMeasurement.measured (switch ψ ρ.matrix) := by
  simp only [witnessFunctional,WitnessMeasurement.measured,witness_behavior_return]
 rw [he,WitnessMeasurement.measured_trace]

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
 [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

theorem future_word_return (h:X→Reported Qubit Qubit A) (g:Y→Reported Qubit Qubit B)
 (fallback:A) (ψ:Qubit→ℂ) (ρ:Density Qubit) (x:X) (y:Y) (a:A) (b:B)
 (u:List (KrausChannel Final)) :
 evolveWord (qprime h g fallback ψ ρ.matrix x y a b) u =
 processOutput (h x a).signature.val (g y b).signature.val (Continuation.run (switch ψ ρ.matrix) u) := by
 rw [qprime_return,process_output_future]

theorem future_tree_return (h:X→Reported Qubit Qubit A) (g:Y→Reported Qubit Qubit B)
 (fallback:A) (ψ:Qubit→ℂ) (ρ:Density Qubit) (x:X) (y:Y) (a:A) (b:B)
 (T:InstrumentTrees.Protocol) (l:InstrumentTrees.Leaves T) :
 treeLeaf T l (qprime h g fallback ψ ρ.matrix x y a b) =
 processOutput (h x a).signature.val (g y b).signature.val (InstrumentTrees.branch T l (switch ψ ρ.matrix)) := by
 rw [qprime_return,tree_leaf_return]

end SixBirdsQGGR.Process.Chronological
