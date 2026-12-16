import SixBirdsQGGR.Process.Chronological.PublicCircuit

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Chronological.Fixed
open LocalOperation AssignedPorts
variable {A B E:Type} [Fintype A] [Fintype B] [Fintype E]
 [DecidableEq A] [DecidableEq B] [DecidableEq E]

def reportedHistory (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback a:A) (b:B) : History Final Final :=
 ofFamily (fun p:R×Fin (g b).count=>
  controlled ((g b).operator p.2*conditional h fallback a p.1)
   (conditional h fallback a p.1*(g b).operator p.2))

theorem history_return (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback a:A) (b:B) (X:CMatrix Final Final) :
 (reportedHistory h g fallback a b).output X=qprime h g fallback X a b := by
 rw [reportedHistory,ofFamily_output,qprime_kraus_return]

/-- Extension of the actual CP return to every external-memory block, with
cross-memory coherences retained; no product-state assumption on X. -/
theorem external_memory_return (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback a:A) (b:B) (X:CMatrix (Final×E) (Final×E)) (p q:Final) (e f:E) :
 (withMemory (E:=E) (reportedHistory h g fallback a b)).output X (p,e) (q,f)=
 qprime h g fallback (block X e f) a b p q := by
 rw [memory_output_entry,history_return]

end SixBirdsQGGR.Process.Chronological.Fixed
