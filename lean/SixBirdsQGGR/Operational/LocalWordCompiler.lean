import SixBirdsQGGR.Operational.PhysicalContinuation
import SixBirdsQGGR.Process.OperationReports

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.ProtocolTransport
open Process TrustedLab LocalOperation

/-- Exact public report transport for chronological concatenation. In particular,
no common arity is imposed on the report types of different words. -/
def outcomeAppendEquiv : (P Q : List Symbol) → Outcomes P × Outcomes Q ≃ Outcomes (P++Q)
  | [], Q => {
      toFun := fun p => p.2
      invFun := fun q => ((),q)
      left_inv := by rintro ⟨⟨⟩,q⟩; rfl
      right_inv := fun _ => rfl }
  | _::P, Q => {
      toFun := fun p => (p.1.1,outcomeAppendEquiv P Q (p.1.2,p.2))
      invFun := fun q => let p := (outcomeAppendEquiv P Q).symm q.2; ((q.1,p.1),p.2)
      left_inv := by
        rintro ⟨⟨o,p⟩,q⟩
        simp only [Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨o,p⟩
        simpa using congrArg (Prod.mk o) ((outcomeAppendEquiv P Q).apply_symm_apply p) }

theorem outcomeAppendEquiv_apply (P Q : List Symbol) (p : Outcomes P) (q : Outcomes Q) :
    outcomeAppendEquiv P Q (p,q) = appendOutcome p q := by
  induction P with
  | nil => rfl
  | cons s P ih => exact congrArg (Prod.mk p.1) (ih p.2)

def hiddenAppendEquiv : (P Q : List Symbol) → Hidden P × Hidden Q ≃ Hidden (P++Q)
  | [], Q => {
      toFun := fun p => p.2
      invFun := fun q => ((),q)
      left_inv := by rintro ⟨⟨⟩,q⟩; rfl
      right_inv := fun _ => rfl }
  | _::P, Q => {
      toFun := fun p => (p.1.1,hiddenAppendEquiv P Q (p.1.2,p.2))
      invFun := fun q => let p := (hiddenAppendEquiv P Q).symm q.2; ((q.1,p.1),p.2)
      left_inv := by
        rintro ⟨⟨o,p⟩,q⟩
        simp only [Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨o,p⟩
        simpa using congrArg (Prod.mk o) ((hiddenAppendEquiv P Q).apply_symm_apply p) }

theorem hiddenAppendEquiv_apply (P Q : List Symbol) (p : Hidden P) (q : Hidden Q) :
    hiddenAppendEquiv P Q (p,q) = appendHidden p q := by
  induction P with
  | nil => rfl
  | cons s P ih => exact congrArg (Prod.mk p.1) (ih p.2)

def wordHistory (P : List Symbol) (w : Outcomes P) : History Qubit Qubit :=
  ofFamily (wordKraus P w)

theorem wordHistory_signature (P : List Symbol) (w : Outcomes P) :
    (wordHistory P w).signature.val = wordChoi P w := ofFamily_choi _

theorem wordHistory_positive (P : List Symbol) (w : Outcomes P) :
    (wordHistory P w).signature.val.PosSemidef := (wordHistory P w).signature.property

theorem wordHistory_complete (P : List Symbol) : (forget (wordHistory P)).complete := by
  apply (complete_iff_tp _).mpr
  rw [forget_signature]
  simpa only [wordHistory_signature] using word_total_tp P

/-- Compiling two local words composes the actual selected CP histories in
chronological order, preserving both public and hidden label bijections. -/
theorem wordHistory_concat_output (P Q : List Symbol) (p : Outcomes P) (q : Outcomes Q)
    (X : CMatrix Qubit Qubit) :
    (wordHistory (P++Q) (appendOutcome p q)).output X =
      (wordHistory Q q).output ((wordHistory P p).output X) := by
  simp only [wordHistory,ofFamily_output,krausMap,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← (hiddenAppendEquiv P Q).sum_comp]
  simp only [Fintype.sum_prod_type,hiddenAppendEquiv_apply,word_concat,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]
  exact Finset.sum_comm

/-- One lab slot receives one complete finite Choi instrument, regardless of
how many primitive letters the trusted local compilation contains. -/
theorem compiled_word_one_instrument (P : List Symbol) :
    (∀ w : Outcomes P, (wordHistory P w).signature.val.PosSemidef) ∧
      ChoiTP (∑ w : Outcomes P, (wordHistory P w).signature.val) := by
  exact ⟨wordHistory_positive P,by simpa only [wordHistory_signature] using word_total_tp P⟩

end SixBirdsQGGR.Operational.ProtocolTransport
