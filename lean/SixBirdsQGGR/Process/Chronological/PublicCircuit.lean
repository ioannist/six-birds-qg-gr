import SixBirdsQGGR.Process.Chronological.FixedCircuit

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Chronological.Fixed
open LocalOperation
variable {A B:Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem physical_circuit_report_output (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (X:CMatrix Final Final) :
 (physicalCircuit h g fallback).output X =
 (∑a,∑k:R,∑s:BobLabels g,∑t:StageLabels,
  selectedPath h g fallback a s.1 k s.2 t*X*(selectedPath h g fallback a s.1 k s.2 t).conjTranspose) +
 (∑s:BobLabels g,∑t:StageLabels,
  path (kernel h) ((g s.1).operator s.2) t none*X*
   (path (kernel h) ((g s.1).operator s.2) t none).conjTranspose) := by
 rw [physical_circuit_output,Fintype.sum_sum_type,Fintype.sum_prod_type]
 simp only [Fintype.sum_unique,circuit_path_selected]
 simp only [show (default:Unit)=() from rfl,circuit_path_none]

theorem public_report_total (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (X:CMatrix Final Final) :
 (∑a,∑b,qprime h g fallback X a b)=(physicalCircuit h g fallback).output X := by
 rw [physical_circuit_report_output]
 simp only [qprime,Finset.sum_add_distrib]
 apply congrArg₂ (·+·)
 · simp only [Fintype.sum_sigma]
   apply Finset.sum_congr rfl
   intro a _
   exact Finset.sum_comm
 · have he (a:A) (v:B→CMatrix Final Final) :
     (∑b,if a=fallback then v b else 0)=if a=fallback then ∑b,v b else 0 := by
      by_cases ha:a=fallback <;> simp [ha]
   simp_rw [he]
   simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Fintype.sum_sigma]

theorem public_report_normalized (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (hh:(forget h).complete) (hg:(forget g).complete) (X:CMatrix Final Final) :
 Matrix.trace (∑a,∑b,qprime h g fallback X a b)=Matrix.trace X := by
 rw [public_report_total]
 exact trace_krausMap (physicalCircuit h g fallback).operator
  (physical_circuit_complete h g fallback hh hg) X

theorem selected_output_positive (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (X:CMatrix Final Final) (hX:X.PosSemidef) (a:A) (b:B) :
 (qprime h g fallback X a b).PosSemidef := by
 rw [qprime_kraus_return]
 exact krausMap_positive _ X hX

/-- Full retained quantum/public register, with no conditioning or deletion. -/
def publicRegister (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (X:CMatrix Final Final) : CMatrix (Final×A×B) (Final×A×B) :=
 fun p q=>if p.2=q.2 then qprime h g fallback X p.2.1 p.2.2 p.1 q.1 else 0

end SixBirdsQGGR.Process.Chronological.Fixed
