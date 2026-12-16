import SixBirdsQGGR.Process.Chronological.Readout
import SixBirdsQGGR.Process.Chronological.Padding

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Chronological
open LocalOperation Operational.History Operational.History.Output Operational.History.Wiring

/-- Actual source preparation: the independently supplied target and control. -/
def targetEncoding (ψ:Qubit→ℂ) : CMatrix Final Qubit :=
 fun p c=>if p.2=c then ψ p.1 else 0

theorem source_encoding (ψ:Qubit→ℂ) (ρ:CMatrix Qubit Qubit) :
 targetOuter ψ ⊗ₖ ρ = targetEncoding ψ * ρ * (targetEncoding ψ).conjTranspose := by
 ext ⟨t,c⟩ ⟨u,d⟩
 fin_cases c <;> fin_cases d <;>
  simp [targetOuter,targetEncoding,Matrix.mul_apply,Matrix.conjTranspose_apply,
   Matrix.kroneckerMap_apply,Fin.sum_univ_two] <;> ring

theorem routed_encoding (ψ:Qubit→ℂ) (K L:CMatrix Qubit Qubit) :
 controlled (L*K) (K*L)*targetEncoding ψ = Operational.History.Output.encoding ψ K L := by
 ext ⟨t,c⟩ d
 fin_cases c <;> fin_cases d <;>
  simp [controlled,targetEncoding,Operational.History.Output.encoding,Matrix.mul_apply,Fintype.sum_prod_type,
   Fin.sum_univ_two,path_zero,path_one,← Matrix.mulVec_mulVec,Matrix.mulVec,dotProduct] <;> ring

theorem routed_single (s:Data) (ψ:Qubit→ℂ) (K L:CMatrix Qubit Qubit) :
 controlled (L*K) (K*L) * (targetOuter ψ ⊗ₖ matrix s) *
   (controlled (L*K) (K*L)).conjTranspose = single s ψ K L := by
 rw [source_encoding,single_representation]
 calc
  _ = (controlled (L*K) (K*L)*targetEncoding ψ)*matrix s*
    (controlled (L*K) (K*L)*targetEncoding ψ).conjTranspose := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  _ = _ := by rw [routed_encoding]

variable {R S A B : Type} [Fintype R] [Fintype S]
 [DecidableEq R] [DecidableEq S] [DecidableEq A] [DecidableEq B]

theorem actual_native_return (s:Data) (ψ:Qubit→ℂ)
 (K:R→CMatrix Qubit Qubit) (L:S→CMatrix Qubit Qubit)
 (labelR:R→A) (labelS:S→B) (fallback:A) (a:A) (b:B) :
 actual K L labelR labelS fallback a b (targetOuter ψ ⊗ₖ matrix s) =
 processOutput (sourceChoi (selectedOperator K labelR a))
   (sourceChoi (selectedOperator L labelS b)) (switch ψ (matrix s)) := by
 rw [actual_kraus_return,process_output_family]
 simp only [krausMap,Fintype.sum_prod_type]
 simp_rw [routed_single]
 ext p q
 simp only [Matrix.sum_apply,family]
 exact Finset.sum_comm

/-- Full matrix equality for every complex normalized source, not a witness-only match. -/
theorem actual_density_return (ψ:Qubit→ℂ) (ρ:Density Qubit)
 (K:R→CMatrix Qubit Qubit) (L:S→CMatrix Qubit Qubit)
 (labelR:R→A) (labelS:S→B) (fallback:A) (a:A) (b:B) :
 actual K L labelR labelS fallback a b (targetOuter ψ ⊗ₖ ρ.matrix) =
 processOutput (sourceChoi (selectedOperator K labelR a))
   (sourceChoi (selectedOperator L labelS b)) (switch ψ ρ.matrix) := by
 have hρ := matrix_from_hermitian ρ.matrix ρ.positive.isHermitian
 simpa only [hρ] using actual_native_return (fromMatrix ρ.matrix) ψ K L labelR labelS fallback a b

variable {X Y : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
 [DecidableEq X] [DecidableEq Y]

def qprime (h:X→Reported Qubit Qubit A) (g:Y→Reported Qubit Qubit B)
 (fallback:A) (ψ:Qubit→ℂ) (ρ:CMatrix Qubit Qubit)
 (x:X) (y:Y) (a:A) (b:B) : CMatrix Final Final :=
 actual (Padding.operator h x) (Padding.operator g y) (fun r=>r.2.1) (fun r=>r.2.1)
  fallback a b (targetOuter ψ ⊗ₖ ρ)

theorem qprime_return (h:X→Reported Qubit Qubit A) (g:Y→Reported Qubit Qubit B)
 (fallback:A) (ψ:Qubit→ℂ) (ρ:Density Qubit) (x:X) (y:Y) (a:A) (b:B) :
 qprime h g fallback ψ ρ.matrix x y a b =
 processOutput (h x a).signature.val (g y b).signature.val (switch ψ ρ.matrix) := by
 rw [qprime,actual_density_return]
 change processOutput (sourceChoi (Padding.selected h x a))
  (sourceChoi (Padding.selected g y b)) _ = _
 rw [Padding.selected_choi,Padding.selected_choi]

/-- Every later rectangular CP readout sees the same returned matrix. -/
theorem qprime_rectangular_return {J U : Type} [Fintype J] [Fintype U]
 (h:X→Reported Qubit Qubit A) (g:Y→Reported Qubit Qubit B)
 (fallback:A) (ψ:Qubit→ℂ) (ρ:Density Qubit) (x:X) (y:Y) (a:A) (b:B)
 (M:U→CMatrix J Final) :
 krausMap M (qprime h g fallback ψ ρ.matrix x y a b) =
 krausMap M (processOutput (h x a).signature.val (g y b).signature.val (switch ψ ρ.matrix)) := by
 rw [qprime_return]

end SixBirdsQGGR.Process.Chronological
