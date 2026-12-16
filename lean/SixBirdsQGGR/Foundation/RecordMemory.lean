import SixBirdsQGGR.Process.ObservationControls
import SixBirdsQGGR.Operational.ControllerUpdates

/-! A public record is transported through an external operation as a separate
memory factor. It is never a hidden Kraus index. All matrix returns hold on
arbitrary complex inputs, before normalization or outcome selection. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.RecordMemory
open Process Process.LocalOperation
variable {I O R S P : Type} [Fintype I] [Fintype O] [Fintype R] [Fintype S] [Fintype P]
  [DecidableEq I] [DecidableEq O] [DecidableEq R] [DecidableEq P]

def operator (K : CMatrix O I) : CMatrix (O×R) (I×R) :=
  K ⊗ₖ (1:CMatrix R R)

def lift (h : History I O) : History (I×R) (O×R) := AssignedPorts.withMemory h

theorem operator_tag (K : CMatrix O I) (r : R) :
    operator (R:=R) K*PublicRecord.tag (O:=I) r=PublicRecord.tag (O:=O) r*K := by
  ext ⟨o,s⟩ i
  simp [operator,Matrix.kroneckerMap_apply,Matrix.one_apply,PublicRecord.tag,Matrix.mul_apply,Fintype.sum_prod_type,
    Prod.ext_iff,ite_and,ite_mul,mul_ite,eq_comm]

theorem lift_tagged (h : History I O) (r : R) (X : CMatrix I I) :
    (lift (R:=R) h).output (PublicRecord.tag (O:=I) r*X*(PublicRecord.tag (O:=I) r).conjTranspose)=
      PublicRecord.tag (O:=O) r*h.output X*(PublicRecord.tag (O:=O) r).conjTranspose := by
  rw [lift,AssignedPorts.withMemory,ofFamily_output]
  simp only [History.output,krausMap,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  change operator (h.operator k)*(PublicRecord.tag (O:=I) r*X*(PublicRecord.tag (O:=I) r).conjTranspose)*(operator (h.operator k)).conjTranspose=_
  have he := congrArg Matrix.conjTranspose (operator_tag (h.operator k) r)
  simp only [Matrix.conjTranspose_mul] at he
  calc
    _ = (operator (R:=R) (h.operator k)*PublicRecord.tag (O:=I) r)*X*
        ((PublicRecord.tag (O:=I) r).conjTranspose*(operator (R:=R) (h.operator k)).conjTranspose) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [operator_tag,he]; simp only [Matrix.mul_assoc]

theorem lift_complete (h : History I O) (hc : h.complete) : (lift (R:=R) h).complete :=
  AssignedPorts.memory_complete h hc

/-- The declared label may depend on the report; hidden indices remain summed. -/
def retain (h : Reported I O S) (label : S → R) : History I (O×R) :=
  forget (fun s => compose (PublicRecord.tagged (label s)) (h s))

theorem retain_effect (h : Reported I O S) (label : S → R) :
    (retain h label).effect=(forget h).effect := by
  rw [retain,forget_effect,forget_effect]
  apply Finset.sum_congr rfl
  intro s _
  exact compose_effect _ _ (PublicRecord.tagged_complete _)

theorem retain_complete (h : Reported I O S) (label : S → R) (hc : (forget h).complete) :
    (retain h label).complete := (retain_effect h label).trans hc

theorem retain_output (h : Reported I O S) (label : S → R) (X : CMatrix I I) :
    (retain h label).output X=∑ s,PublicRecord.tag (O:=O) (label s)*(h s).output X*(PublicRecord.tag (O:=O) (label s)).conjTranspose := by
  simp only [retain,forget_output,compose_output,PublicRecord.tagged_output]

theorem controlled_retain (h : Reported I O S) (label : S → R)
    (g : R → History O P) (X : CMatrix I I) :
    (PublicRecord.controlled g).output ((retain h label).output X)=
      ∑ s,(g (label s)).output ((h s).output X) := by
  classical
  rw [retain_output,PublicRecord.output_sum]
  simp only [PublicRecord.controlled_tagged]

end SixBirdsQGGR.RecordMemory
