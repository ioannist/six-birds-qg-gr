import SixBirdsQGGR.Process.Chronological.NativeReturn
import SixBirdsQGGR.Process.Chronological.EnvironmentReadout
import SixBirdsQGGR.Process.InstrumentEnvironmentCP

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Chronological.Fixed
open LocalOperation Operational.History Operational.History.Output
open SixBirdsQGGR.InstrumentEnvironment
abbrev R := Qubit×Qubit
abbrev QuantumMemory := StageSpace Qubit R
abbrev StageLabels := Unit⊕QuantumMemory
variable {A B:Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def choi (h:Reported Qubit Qubit A) (a:A) : Choi := (h a).signature.val

def kernel (h:Reported Qubit Qubit A) : R→CMatrix Qubit Qubit := totalKraus (choi h)

def weights (h:Reported Qubit Qubit A) (fallback a:A) (k:R) : R→ℂ :=
 fun r=>environmentRoot (choi h) (fun a=>(h a).signature.property) fallback a k r

def conditional (h:Reported Qubit Qubit A) (fallback a:A) : R→CMatrix Qubit Qubit :=
 conditionalKraus (choi h) (fun a=>(h a).signature.property) fallback a

theorem conditional_operator (h:Reported Qubit Qubit A) (fallback a:A) (k:R) :
 conditionalOperator (kernel h) (weights h fallback a k)=conditional h fallback a k := by
 ext x i
 simp only [conditionalOperator,kernel,weights,conditional,conditionalKraus,totalKraus,
  unvec,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem kernel_complete (h:Reported Qubit Qubit A) (hh:(forget h).complete) :
 (∑r,(kernel h r).conjTranspose*kernel h r)=1 := by
 apply totalKraus_complete (choi h) (fun a=>(h a).signature.property)
 exact (reports_complete_iff h).mp hh

def selectedPath (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback a:A) (b:B) (k:R) (s:Fin (g b).count) (t:StageLabels) : CMatrix Final Final :=
 functionalPath (kernel h) ((g b).operator s) (weights h fallback a k) t

theorem selected_primary (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback a:A) (b:B) (k:R) (s:Fin (g b).count) :
 selectedPath h g fallback a b k s (.inl ()) =
 controlled ((g b).operator s*conditional h fallback a k)
  (conditional h fallback a k*(g b).operator s) := by
 rw [selectedPath,functional_primary,conditional_operator]

theorem selected_filler (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback a:A) (b:B) (k:R) (s:Fin (g b).count) (z:QuantumMemory) :
 selectedPath h g fallback a b k s (.inr z)=0 := by
 rw [selectedPath,functional_filler]

theorem none_path_zero (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (b:B) (s:Fin (g b).count) (t:StageLabels) : path (kernel h) ((g b).operator s) t none=0 := by
 cases t with
 | inl u => cases u; exact path_none _ _
 | inr z => exact path_filler _ _ _ _

/-- One fixed 20-dimensional quantum memory for every finite instrument, report
alphabet and word length. Only primitive matrices and classical labels vary. -/
def qprime (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B) (fallback:A)
 (X:CMatrix Final Final) (a:A) (b:B) : CMatrix Final Final :=
 (∑k:R,∑s:Fin (g b).count,∑t:StageLabels,
  selectedPath h g fallback a b k s t * X * (selectedPath h g fallback a b k s t).conjTranspose) +
 if a=fallback then ∑s:Fin (g b).count,∑t:StageLabels,
  path (kernel h) ((g b).operator s) t none*X*
   (path (kernel h) ((g b).operator s) t none).conjTranspose else 0

theorem quantum_memory_fixed : Fintype.card QuantumMemory=20 := by decide

theorem qprime_kraus_return (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (X:CMatrix Final Final) (a:A) (b:B) :
 qprime h g fallback X a b = krausMap (fun p:R×Fin (g b).count=>
  controlled ((g b).operator p.2*conditional h fallback a p.1)
   (conditional h fallback a p.1*(g b).operator p.2)) X := by
 simp [qprime,krausMap,Fintype.sum_prod_type,Fintype.sum_sum_type,
  selected_primary,selected_filler,none_path_zero]

theorem qprime_native_return (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (s:Data) (ψ:Qubit→ℂ) (a:A) (b:B) :
 qprime h g fallback (targetOuter ψ ⊗ₖ matrix s) a b =
 processOutput (h a).signature.val (g b).signature.val (switch ψ (matrix s)) := by
 rw [qprime_kraus_return]
 have he : krausMap (fun p:R×Fin (g b).count=>
  controlled ((g b).operator p.2*conditional h fallback a p.1)
   (conditional h fallback a p.1*(g b).operator p.2)) (targetOuter ψ ⊗ₖ matrix s) =
  processOutput (sourceChoi (conditional h fallback a)) (g b).signature.val (switch ψ (matrix s)) := by
   change _ = processOutput (sourceChoi (conditional h fallback a))
    (sourceChoi (g b).operator) (switch ψ (matrix s))
   rw [process_output_family]
   simp only [krausMap,Fintype.sum_prod_type]
   simp_rw [routed_single]
   ext p q
   simp only [Matrix.sum_apply,family,Fintype.sum_prod_type]
 rw [he]
 change processOutput (sourceChoi (conditionalKraus (choi h) _ fallback a)) _ _ = _
 rw [conditionalKraus_choi]
 rfl

theorem qprime_density_return (h:Reported Qubit Qubit A) (g:Reported Qubit Qubit B)
 (fallback:A) (ψ:Qubit→ℂ) (ρ:Density Qubit) (a:A) (b:B) :
 qprime h g fallback (targetOuter ψ ⊗ₖ ρ.matrix) a b =
 processOutput (h a).signature.val (g b).signature.val (switch ψ ρ.matrix) := by
 have hρ := matrix_from_hermitian ρ.matrix ρ.positive.isHermitian
 simpa only [hρ] using qprime_native_return h g fallback (fromMatrix ρ.matrix) ψ a b

end SixBirdsQGGR.Process.Chronological.Fixed
