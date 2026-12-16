import SixBirdsQGGR.Process.Chronological.FixedEnvironment
import SixBirdsQGGR.Process.Chronological.WitnessFactor

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Chronological.Fixed
open LocalOperation Operational.History Operational.History.Output
variable {A B:Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem same_process_same_readout (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (ψ χ:Qubit→ℂ) (ρ σ:Density Qubit)
 (he:switch ψ ρ.matrix=switch χ σ.matrix) (a:A) (b:B) :
 qprime h g fallback (targetOuter ψ ⊗ₖ ρ.matrix) a b =
 qprime h g fallback (targetOuter χ ⊗ₖ σ.matrix) a b := by
 rw [qprime_density_return,qprime_density_return,he]

theorem future_tree_return (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (ψ:Qubit→ℂ) (ρ:Density Qubit) (a:A) (b:B)
 (T:InstrumentTrees.Protocol) (l:InstrumentTrees.Leaves T) :
 treeLeaf T l (qprime h g fallback (targetOuter ψ ⊗ₖ ρ.matrix) a b)=
 processOutput (h a).signature.val (g b).signature.val (InstrumentTrees.branch T l (switch ψ ρ.matrix)) := by
 rw [qprime_density_return,tree_leaf_return]

theorem future_word_return (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (ψ:Qubit→ℂ) (ρ:Density Qubit) (a:A) (b:B)
 (u:List (KrausChannel Final)) :
 evolveWord (qprime h g fallback (targetOuter ψ ⊗ₖ ρ.matrix) a b) u=
 processOutput (h a).signature.val (g b).signature.val (Continuation.run (switch ψ ρ.matrix) u) := by
 rw [qprime_density_return,process_output_future]

theorem rectangular_return {J U:Type} [Fintype J] [Fintype U]
 (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (ψ:Qubit→ℂ) (ρ:Density Qubit) (a:A) (b:B) (M:U→CMatrix J Final) :
 krausMap M (qprime h g fallback (targetOuter ψ ⊗ₖ ρ.matrix) a b)=
 krausMap M (processOutput (h a).signature.val (g b).signature.val (switch ψ ρ.matrix)) := by
 rw [qprime_density_return]

open Operational.TrustedLab

def wordReports (P:List Symbol) : Reported Qubit Qubit (Outcomes P) := fun w=>ofFamily (wordKraus P w)

def wordFallback : (P:List Symbol)→Outcomes P
 | [] => ()
 | _::P => (0,wordFallback P)

theorem word_reports_signature (P:List Symbol) (w:Outcomes P) :
 (wordReports P w).signature.val=wordChoi P w := ofFamily_choi _

theorem word_reports_complete (P:List Symbol) : (forget (wordReports P)).complete := by
 change (forget (wordReports P)).effect=1
 rw [forget_effect]
 simp only [wordReports,ofFamily_effect]
 exact word_complete P

/-- Every finite original word uses the same actual quantum carrier, regardless
of its number of reported or hidden paths. All original report labels persist. -/
theorem all_original_words_return (P Q:List Symbol) (ψ:Qubit→ℂ) (ρ:Density Qubit)
 (w:Outcomes P) (v:Outcomes Q) :
 qprime (wordReports P) (wordReports Q) (wordFallback P)
  (targetOuter ψ ⊗ₖ ρ.matrix) w v =
 processOutput (wordChoi P w) (wordChoi Q v) (switch ψ ρ.matrix) := by
 rw [qprime_density_return,word_reports_signature,word_reports_signature]

/-- Settings and original reports are arguments to actual primitive matrices;
no quantum carrier has a setting, word or report-alphabet parameter. -/
theorem arbitrary_settings_return {X Y:Type}
 (h:X→Reported Qubit Qubit A) (g:Y→Reported Qubit Qubit B) (fallback:A)
 (x:X) (y:Y) (ψ:Qubit→ℂ) (ρ:Density Qubit) (a:A) (b:B) :
 qprime (h x) (g y) fallback (targetOuter ψ ⊗ₖ ρ.matrix) a b=
 processOutput (h x a).signature.val (g y b).signature.val (switch ψ ρ.matrix) :=
 qprime_density_return _ _ _ _ _ _ _

def witnessBehavior (ψ:Qubit→ℂ) (ρ:CMatrix Qubit Qubit)
 (r:ProductFrame.Settings) (a b f:Qubit) : ℂ :=
 Matrix.trace (LocalFrame.finalEffect r.2.2 f *
  qprime (frameReports r.1) (frameReports r.2.1) 0 (targetOuter ψ ⊗ₖ ρ) a b)

theorem witness_behavior_return (ψ:Qubit→ℂ) (ρ:Density Qubit)
 (r:ProductFrame.Settings) (a b f:Qubit) :
 witnessBehavior ψ ρ.matrix r a b f=MeasurementReturn.probability r a b f (switch ψ ρ.matrix) := by
 rw [witnessBehavior,qprime_density_return,frame_signature,frame_signature]
 exact (process_output_pairing _ _ _ _).symm

/-- Original named f_S, with the previously checked independently supplied
witness decomposition and every zero-scored original event retained. -/
theorem named_fS_factor (ψ:Qubit→ℂ) (ρ:Density Qubit) :
 witnessFunctional (witnessBehavior ψ ρ.matrix)=Matrix.trace (WitnessModel.witness*switch ψ ρ.matrix) := by
 have he : witnessFunctional (witnessBehavior ψ ρ.matrix)=WitnessMeasurement.measured (switch ψ ρ.matrix) := by
  simp only [witnessFunctional,WitnessMeasurement.measured,witness_behavior_return]
 rw [he,WitnessMeasurement.measured_trace]

end SixBirdsQGGR.Process.Chronological.Fixed
