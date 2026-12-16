import SixBirdsQGGR.Process.WitnessMeasurement
import SixBirdsQGGR.Process.PreparedSwitch

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Chronological
open LocalOperation
variable {I O P : Type} [Fintype I] [Fintype O] [Fintype P]
 [DecidableEq I] [DecidableEq O] [DecidableEq P]

def controlled (K L : CMatrix O I) : CMatrix (O×Qubit) (I×Qubit) :=
 fun p q => if p.2=q.2 then if p.2=0 then K p.1 q.1 else L p.1 q.1 else 0

theorem controlled_adjoint (K L : CMatrix O I) :
 (controlled K L).conjTranspose=controlled K.conjTranspose L.conjTranspose := by
 ext ⟨i,c⟩ ⟨o,d⟩
 fin_cases c <;> fin_cases d <;> simp [controlled,Matrix.conjTranspose_apply]

theorem controlled_mul (K L : CMatrix P O) (M N : CMatrix O I) :
 controlled K L * controlled M N = controlled (K*M) (L*N) := by
 ext ⟨p,c⟩ ⟨i,d⟩
 fin_cases c <;> fin_cases d <;>
  simp [controlled,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem controlled_one : controlled (1:CMatrix I I) 1=1 := by
 ext ⟨i,c⟩ ⟨j,d⟩
 fin_cases c <;> fin_cases d <;> simp [controlled,Matrix.one_apply,Prod.mk.injEq]

theorem controlled_add (K L M N : CMatrix O I) :
 controlled K L + controlled M N = controlled (K+M) (L+N) := by
 ext ⟨o,c⟩ ⟨i,d⟩
 fin_cases c <;> fin_cases d <;> simp [controlled]

theorem controlled_sum {R : Type} [Fintype R] (K L : R→CMatrix O I) :
 (∑r,controlled (K r) (L r))=controlled (∑r,K r) (∑r,L r) := by
 ext ⟨o,c⟩ ⟨i,d⟩
 fin_cases c <;> fin_cases d <;> simp [controlled,Matrix.sum_apply]

theorem controlled_zero : controlled (0:CMatrix O I) 0=0 := by
 ext ⟨o,c⟩ ⟨i,d⟩
 fin_cases c <;> fin_cases d <;> simp [controlled]

end SixBirdsQGGR.Process.Chronological
