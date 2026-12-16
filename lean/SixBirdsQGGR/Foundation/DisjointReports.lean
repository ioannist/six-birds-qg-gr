import SixBirdsQGGR.Foundation.DisjointOperations

/-! A disjoint swap preserves original public outcomes as well as the quantum
output. Public pairs use their original `(a,b)` identities in both schedules;
hidden Kraus labels remain incoherent and separate. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.DisjointOperations
open Process Process.LocalOperation
variable {I J O P A B:Type} [Fintype I] [Fintype J] [Fintype O] [Fintype P]
  [DecidableEq I] [DecidableEq J] [DecidableEq O] [DecidableEq P]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def reportedParallel (hs:Reported I O A) (ks:Reported J P B) : History (I×J) ((O×P)×(A×B)) :=
  RecordMemory.retain (fun p:A×B => parallel (hs p.1) (ks p.2)) id

theorem reported_parallel_complete (hs:Reported I O A) (ks:Reported J P B)
    (hh:(forget hs).complete) (hk:(forget ks).complete) : (reportedParallel hs ks).complete := by
  apply RecordMemory.retain_complete
  change (forget (fun p:A×B => parallel (hs p.1) (ks p.2))).effect=1
  rw [forget_effect]
  simp only [Fintype.sum_prod_type,parallel_effect]
  calc
    _ = (forget hs).effect ⊗ₖ (forget ks).effect := by
      ext ⟨i,j⟩ ⟨o,p⟩
      simp only [forget_effect,Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    _ = 1 := by rw [hh,hk,Matrix.one_kronecker_one]

def recordedLeftFirst (hs:Reported I O A) (ks:Reported J P B) (X:CMatrix (I×J) (I×J)) :
    CMatrix ((O×P)×(A×B)) ((O×P)×(A×B)) :=
  ∑ a,∑ b,PublicRecord.tag (O:=O×P) (a,b)*
    (right (I:=O) (ks b)).output ((left (J:=J) (hs a)).output X)*
      (PublicRecord.tag (O:=O×P) (a,b)).conjTranspose

def recordedRightFirst (hs:Reported I O A) (ks:Reported J P B) (X:CMatrix (I×J) (I×J)) :
    CMatrix ((O×P)×(A×B)) ((O×P)×(A×B)) :=
  ∑ b,∑ a,PublicRecord.tag (O:=O×P) (a,b)*
    (left (J:=P) (hs a)).output ((right (I:=I) (ks b)).output X)*
      (PublicRecord.tag (O:=O×P) (a,b)).conjTranspose

theorem recorded_left_return (hs:Reported I O A) (ks:Reported J P B) (X:CMatrix (I×J) (I×J)) :
    (reportedParallel hs ks).output X=recordedLeftFirst hs ks X := by
  simp only [reportedParallel,RecordMemory.retain_output,Fintype.sum_prod_type,
    recordedLeftFirst,right_after_left,id_eq]

theorem recorded_right_return (hs:Reported I O A) (ks:Reported J P B) (X:CMatrix (I×J) (I×J)) :
    (reportedParallel hs ks).output X=recordedRightFirst hs ks X := by
  rw [recorded_left_return]
  simp only [recordedLeftFirst,recordedRightFirst,interchange]
  exact Finset.sum_comm

theorem recorded_interchange (hs:Reported I O A) (ks:Reported J P B) (X:CMatrix (I×J) (I×J)) :
    recordedLeftFirst hs ks X=recordedRightFirst hs ks X :=
  (recorded_left_return hs ks X).symm.trans (recorded_right_return hs ks X)

theorem recorded_future_return {F:Type} [Fintype F] [DecidableEq F]
    (g:History ((O×P)×(A×B)) F) (hs:Reported I O A) (ks:Reported J P B)
    (X:CMatrix (I×J) (I×J)) :
    g.output (recordedLeftFirst hs ks X)=g.output (recordedRightFirst hs ks X) := by
  rw [recorded_interchange]

end SixBirdsQGGR.DisjointOperations
