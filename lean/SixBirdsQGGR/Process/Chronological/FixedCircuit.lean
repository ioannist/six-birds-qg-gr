import SixBirdsQGGR.Process.Chronological.FixedEnvironment
import SixBirdsQGGR.Process.Chronological.Circuit
import SixBirdsQGGR.Process.InstrumentOptionReadout

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Chronological.Fixed
open LocalOperation SixBirdsQGGR.InstrumentEnvironment
variable {A B:Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem functional_matrix_row (W:CMatrix R R) (k:R) :
 readFunctional (D:=Qubit) (fun r=>W k r)=readRow (D:=Qubit) W k := by
 ext t ⟨i,e⟩
 cases e <;> simp [readFunctional,readEnvironment,readRow,Matrix.sum_apply,Matrix.smul_apply,
  smul_eq_mul,ite_and,apply_ite,eq_comm] <;> split_ifs <;> simp_all

theorem none_reader_eq : readEnvironment (D:=Qubit) (R:=R) none=readNone := by
 ext t ⟨i,e⟩
 cases e <;> simp [readEnvironment,readNone,ite_and]

abbrev FinalLabels (A:Type) := (A×R)⊕Unit

def finalReader (h:Reported Qubit Qubit A) (fallback:A) : FinalLabels A→CMatrix Final QuantumMemory
 | .inl p => controlled (readRow (environmentRoot (choi h) (fun a=>(h a).signature.property) fallback p.1) p.2)
   (readRow (environmentRoot (choi h) (fun a=>(h a).signature.property) fallback p.1) p.2)
 | .inr _ => controlled readNone readNone

theorem final_reader_complete (h:Reported Qubit Qubit A) (fallback:A) :
 (∑e,(finalReader h fallback e).conjTranspose*finalReader h fallback e)=1 := by
 have hc (V:CMatrix Qubit (EnvSpace Qubit R)) :
  (controlled V V).conjTranspose*controlled V V=controlled (V.conjTranspose*V) (V.conjTranspose*V) := by
   rw [controlled_adjoint,controlled_mul]
 simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_unique,finalReader]
 simp_rw [hc]
 simp_rw [controlled_sum]
 rw [controlled_add]
 have he := read_complete (D:=Qubit)
  (environmentRoot (choi h) (fun a=>(h a).signature.property) fallback)
  (environmentRoot_complete (choi h) (fun a=>(h a).signature.property) fallback)
 simp only [Fintype.sum_prod_type] at he
 rw [he,controlled_one]

abbrev BobLabels (g:Reported Qubit Qubit B) := (b:B)×Fin (g b).count

def bobOperators (g:Reported Qubit Qubit B) (s:BobLabels g) : CMatrix QuantumMemory QuantumMemory :=
 bob (R:=R) ((g s.1).operator s.2)

theorem bob_instrument_complete (g:Reported Qubit Qubit B) (hg:(forget g).complete) :
 (∑s,(bobOperators g s).conjTranspose*bobOperators g s)=1 := by
 apply bob_complete (R:=R) (fun s:BobLabels g=>(g s.1).operator s.2)
 have he : (∑s:BobLabels g,((g s.1).operator s.2).conjTranspose*(g s.1).operator s.2)=(forget g).effect := by
  rw [forget_effect]
  simp only [History.effect,Fintype.sum_sigma]
 rw [he,hg]

def physicalCircuit (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B) (fallback:A) : History Final Final :=
 compose (ofFamily (finalReader h fallback)) (compose (ofFamily (secondOperators (kernel h)))
  (compose (ofFamily (bobOperators g)) (ofFamily (fun _:Unit=>first (kernel h)))))

theorem physical_circuit_complete (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (hh:(forget h).complete) (hg:(forget g).complete) : (physicalCircuit h g fallback).complete := by
 apply compose_complete
 · change (ofFamily _).effect=1
   rw [ofFamily_effect]
   exact final_reader_complete h fallback
 · apply compose_complete
   · change (ofFamily _).effect=1
     rw [ofFamily_effect]
     exact second_complete _ (kernel_complete h hh)
   · apply compose_complete
     · change (ofFamily _).effect=1
       rw [ofFamily_effect]
       exact bob_instrument_complete g hg
     · change (ofFamily _).effect=1
       rw [ofFamily_effect]
       simpa only [Fintype.sum_unique] using first_isometry _ (kernel_complete h hh)

def circuitPath (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B) (fallback:A)
 (e:FinalLabels A) (s:BobLabels g) (t:StageLabels) : CMatrix Final Final :=
 finalReader h fallback e * (secondOperators (kernel h) t * bobOperators g s * first (kernel h))

theorem circuit_path_selected (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B) (fallback a:A)
 (k:R) (s:BobLabels g) (t:StageLabels) :
 circuitPath h g fallback (.inl (a,k)) s t=selectedPath h g fallback a s.1 k s.2 t := by
 unfold circuitPath finalReader selectedPath functionalPath bobOperators weights
 rw [functional_matrix_row]

theorem circuit_path_none (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B) (fallback:A)
 (s:BobLabels g) (t:StageLabels) :
 circuitPath h g fallback (.inr ()) s t=path (kernel h) ((g s.1).operator s.2) t none := by
 unfold circuitPath finalReader path readOutput bobOperators
 rw [none_reader_eq]

theorem physical_circuit_output (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B) (fallback:A)
 (X:CMatrix Final Final) :
 (physicalCircuit h g fallback).output X=∑e,∑s:BobLabels g,∑t:StageLabels,
  circuitPath h g fallback e s t*X*(circuitPath h g fallback e s t).conjTranspose := by
 simp only [physicalCircuit,compose_output,ofFamily_output,krausMap,Fintype.sum_unique,
  Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
 apply Finset.sum_congr rfl
 intro e _
 rw [Finset.sum_comm]
 simp only [circuitPath,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end SixBirdsQGGR.Process.Chronological.Fixed
