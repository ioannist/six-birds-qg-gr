import SixBirdsQGGR.Process.Chronological.Readout
import SixBirdsQGGR.Process.InstrumentOptionReadout

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Chronological
open LocalOperation
variable {D R S : Type} [Fintype D] [Fintype R] [Fintype S]
 [DecidableEq D] [DecidableEq R] [DecidableEq S]

theorem bob_complete (L:S→CMatrix D D) (hL:∑s,(L s).conjTranspose*L s=1) :
 (∑s,(bob (R:=R) (L s)).conjTranspose*bob (L s))=1 := by
 have he : (∑s,(environmentAction (R:=R) (L s)).conjTranspose*environmentAction (L s))=1 := by
  simp only [environmentAction,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
   ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  calc
   _ = (∑s,(L s).conjTranspose*L s) ⊗ₖ (1:CMatrix (Option R) (Option R)) := by
    ext ⟨i,e⟩ ⟨j,f⟩
    simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]
   _ = 1 := by rw [hL,Matrix.one_kronecker_one]
 simp only [bob,controlled_adjoint,controlled_mul]
 rw [controlled_sum,he,controlled_one]

theorem environment_read_complete :
 (∑e:Option R,(readEnvironment (D:=D) e).conjTranspose*readEnvironment e)=1 := by
 have hr (r:R) : SixBirdsQGGR.InstrumentEnvironment.readRow (D:=D) (1:CMatrix R R) r =
   readEnvironment (D:=D) (some r) := by
    ext t ⟨i,e⟩
    cases e <;> simp [SixBirdsQGGR.InstrumentEnvironment.readRow,readEnvironment,Matrix.one_apply,ite_and,eq_comm] <;> split_ifs <;> rfl
 have hn : SixBirdsQGGR.InstrumentEnvironment.readNone (D:=D) (R:=R)=readEnvironment none := by
  ext t ⟨i,e⟩
  cases e <;> simp [SixBirdsQGGR.InstrumentEnvironment.readNone,readEnvironment,ite_and]
 have he := SixBirdsQGGR.InstrumentEnvironment.read_complete (D:=D) (R:=R) (A:=Unit)
  (fun _=> (1:CMatrix R R)) (by simp)
 calc
  _ = (∑r:R,(readEnvironment (D:=D) (some r)).conjTranspose*readEnvironment (some r)) +
    (readEnvironment (D:=D) (R:=R) none).conjTranspose*readEnvironment none := by
      rw [Fintype.sum_option,add_comm]
  _ = 1 := by simpa only [Fintype.sum_unique,hr,hn] using he

theorem readout_complete :
 (∑e:Option R,(readOutput (D:=D) e).conjTranspose*readOutput e)=1 := by
 have he (e:Option R) :
  (readOutput (D:=D) e).conjTranspose*readOutput (D:=D) e =
  controlled ((readEnvironment (D:=D) e).conjTranspose*readEnvironment (D:=D) e)
   ((readEnvironment (D:=D) e).conjTranspose*readEnvironment (D:=D) e) := by
    rw [readOutput,controlled_adjoint,controlled_mul]
 simp_rw [he]
 rw [controlled_sum,environment_read_complete,controlled_one]

/-- Four actual, finite, time-local primitive stages; allocated before x/y. -/
def circuit (K:R→CMatrix D D) (L:S→CMatrix D D) : History (D×Qubit) (D×Qubit) :=
 compose (ofFamily (readOutput (D:=D) (R:=R)))
  (compose (ofFamily (secondOperators K))
   (compose (ofFamily (fun s=>bob (R:=R) (L s))) (ofFamily (fun _:Unit=>first K))))

theorem circuit_complete (K:R→CMatrix D D) (L:S→CMatrix D D)
 (hK:∑r,(K r).conjTranspose*K r=1) (hL:∑s,(L s).conjTranspose*L s=1) :
 (circuit K L).complete := by
 apply compose_complete
 · change (ofFamily _).effect=1
   rw [ofFamily_effect]
   exact readout_complete
 · apply compose_complete
   · change (ofFamily _).effect=1
     rw [ofFamily_effect]
     exact second_complete K hK
   · apply compose_complete
     · change (ofFamily _).effect=1
       rw [ofFamily_effect]
       exact bob_complete L hL
     · change (ofFamily _).effect=1
       rw [ofFamily_effect]
       simpa only [Fintype.sum_unique] using first_isometry K hK

theorem circuit_output (K:R→CMatrix D D) (L:S→CMatrix D D)
 (X:CMatrix (D×Qubit) (D×Qubit)) :
 (circuit K L).output X = ∑s,∑t:Unit⊕StageSpace D R,∑e:Option R,
  path K (L s) t e * X * (path K (L s) t e).conjTranspose := by
 simp only [circuit,compose_output,ofFamily_output,krausMap,Fintype.sum_unique,
  Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,path,Matrix.mul_assoc]
 ext p q
 simp only [Matrix.sum_apply]
 exact Comb.sum_three_reverse _

variable {A B:Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem complete_report_sum (K:R→CMatrix D D) (L:S→CMatrix D D)
 (labelR:R→A) (labelS:S→B) (fallback:A)
 (X:CMatrix (D×Qubit) (D×Qubit)) :
 (∑a,∑b,actual K L labelR labelS fallback a b X)=(circuit K L).output X := by
 rw [circuit_output]
 unfold actual
 calc
  _ = ∑s,∑t:Unit⊕StageSpace D R,∑e:Option R,∑a,∑b,
   if publicLabel labelR fallback e=a ∧ labelS s=b then
    path K (L s) t e*X*(path K (L s) t e).conjTranspose else 0 := by
    have he := Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
     (f:=fun (p:A×B) (q:S×(Unit⊕StageSpace D R)×Option R)=>
      if publicLabel labelR fallback q.2.2=p.1 ∧ labelS q.1=p.2 then
       path K (L q.1) q.2.1 q.2.2*X*(path K (L q.1) q.2.1 q.2.2).conjTranspose else 0)
    simpa only [Fintype.sum_prod_type] using he
  _ = _ := by simp [ite_and]

theorem normalized_report_sum (K:R→CMatrix D D) (L:S→CMatrix D D)
 (hK:∑r,(K r).conjTranspose*K r=1) (hL:∑s,(L s).conjTranspose*L s=1)
 (labelR:R→A) (labelS:S→B) (fallback:A)
 (X:CMatrix (D×Qubit) (D×Qubit)) :
 Matrix.trace (∑a,∑b,actual K L labelR labelS fallback a b X)=Matrix.trace X := by
 rw [complete_report_sum]
 exact trace_krausMap (circuit K L).operator (circuit_complete K L hK hL) X

end SixBirdsQGGR.Process.Chronological
