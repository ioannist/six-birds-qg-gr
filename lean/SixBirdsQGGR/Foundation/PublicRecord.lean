import SixBirdsQGGR.Process.OperationLocalityControls

/-! An explicit classical report output wire. Conditional complete channels
are compiled into one fixed complete controller on quantum-output × report.
No public label is identified with a discarded hidden Kraus label. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.PublicRecord
open Process Process.LocalOperation
variable {I O A P : Type*} [Fintype I] [Fintype O] [Fintype A] [Fintype P]
  [DecidableEq I] [DecidableEq O] [DecidableEq A] [DecidableEq P]

def tag (a : A) : CMatrix (O×A) O := fun p i => if p=(i,a) then 1 else 0

def untag (a : A) : CMatrix O (O×A) := (tag (O:=O) a).conjTranspose

theorem untag_tag (a b : A) : untag (O:=O) a*tag (O:=O) b=if a=b then 1 else 0 := by
  ext i j
  by_cases h : a=b <;>
    simp [untag,tag,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
      Matrix.one_apply,Prod.ext_iff,ite_and,ite_mul,mul_ite,h,eq_comm]

theorem tag_complete (a : A) : (tag (O:=O) a).conjTranspose*tag (O:=O) a=1 := by
  simpa only [if_pos rfl] using untag_tag (O:=O) a a

theorem untag_complete : (∑ a:A,(untag (O:=O) a).conjTranspose*untag (O:=O) a)=1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a=b <;>
    simp [untag,tag,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,Prod.ext_iff,ite_and,ite_mul,mul_ite,h,eq_comm]

def tagged (a : A) : History O (O×A) := ofFamily (fun _:Unit => tag (O:=O) a)
def erase : History (O×A) O := ofFamily (untag (O:=O) (A:=A))

theorem tagged_complete (a : A) : (tagged (O:=O) a).complete := by
  change (tagged a).effect=1
  rw [tagged,ofFamily_effect]
  simpa using tag_complete (O:=O) a

theorem erase_complete : (erase (O:=O) (A:=A)).complete := by
  change (erase (O:=O) (A:=A)).effect=1
  rw [erase,ofFamily_effect]
  exact untag_complete

def recorded (h : Reported I O A) (a : A) : History I (O×A) := compose (tagged a) (h a)

theorem tagged_output (a : A) (Y : CMatrix O O) :
    (tagged a).output Y=tag (O:=O) a*Y*(tag (O:=O) a).conjTranspose := by
  rw [tagged,ofFamily_output]
  simp [krausMap]

theorem recorded_output (h : Reported I O A) (a : A) (X : CMatrix I I) :
    (recorded h a).output X=tag (O:=O) a*(h a).output X*(tag (O:=O) a).conjTranspose := by
  rw [recorded,compose_output,tagged_output]

theorem recorded_complete (h : Reported I O A) (hc : (forget h).complete) :
    (forget (recorded h)).complete := by
  change (forget (recorded h)).effect=1
  rw [forget_effect]
  simp only [recorded,compose_effect _ _ (tagged_complete _)]
  rw [← forget_effect]
  exact hc

def controlled (g : A → History O P) : History (O×A) P :=
  ofFamily (fun r : (a:A) × Fin (g a).count => (g r.1).operator r.2*untag r.1)

theorem controlled_complete (g : A → History O P) (hc : ∀ a,(g a).complete) :
    (controlled g).complete := by
  change (controlled g).effect=1
  rw [controlled,ofFamily_effect]
  simp only [Fintype.sum_sigma,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  calc
    _ = ∑ a:A,(untag (O:=O) a).conjTranspose*(g a).effect*untag (O:=O) a := by
      simp only [History.effect,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    _ = 1 := by
      have he (a:A) : (g a).effect=1 := hc a
      simp_rw [he,Matrix.mul_one]
      exact untag_complete

theorem controlled_tagged (g : A → History O P) (a : A) (Y : CMatrix O O) :
    (controlled g).output (tag (O:=O) a*Y*(tag (O:=O) a).conjTranspose)=(g a).output Y := by
  rw [controlled,ofFamily_output]
  simp only [krausMap,Fintype.sum_sigma,Matrix.conjTranspose_mul]
  have he (b : A) (r : Fin (g b).count) :
      (g b).operator r*untag (O:=O) b*(tag (O:=O) a*Y*(tag (O:=O) a).conjTranspose)*
        ((untag (O:=O) b).conjTranspose*((g b).operator r).conjTranspose)=
      if b=a then (g b).operator r*Y*((g b).operator r).conjTranspose else 0 := by
    have ht : (tag (O:=O) a).conjTranspose*(untag (O:=O) b).conjTranspose=if b=a then 1 else 0 := by
      have h := congrArg Matrix.conjTranspose (untag_tag (O:=O) b a)
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one,Matrix.conjTranspose_zero,
        apply_ite] using h
    calc
      _ = (g b).operator r*(untag (O:=O) b*tag (O:=O) a)*Y*
        ((tag (O:=O) a).conjTranspose*(untag (O:=O) b).conjTranspose)*((g b).operator r).conjTranspose := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [untag_tag,ht]; split_ifs <;> simp
  simp_rw [he]
  simpa [History.output,krausMap]

theorem controlled_recorded (h : Reported I O A) (g : A → History O P) (a : A) (X : CMatrix I I) :
    (controlled g).output ((recorded h a).output X)=(g a).output ((h a).output X) := by
  rw [recorded_output,controlled_tagged]

theorem erase_tagged (a : A) (Y : CMatrix O O) :
    (erase (O:=O) (A:=A)).output (tag (O:=O) a*Y*(tag (O:=O) a).conjTranspose)=Y := by
  have h := controlled_tagged (fun _:A => ofFamily (fun _:Unit => (1:CMatrix O O))) a Y
  rw [controlled,ofFamily_output,ofFamily_output] at h
  rw [erase,ofFamily_output]
  simpa [krausMap,Fintype.sum_sigma,ofFamily] using h

theorem erase_recorded (h : Reported I O A) (a : A) (X : CMatrix I I) :
    (erase (O:=O) (A:=A)).output ((recorded h a).output X)=(h a).output X := by
  rw [recorded_output,erase_tagged]

theorem erased_signature (h : Reported I O A) (a : A) :
    (compose (erase (O:=O) (A:=A)) (recorded h a)).signature=(h a).signature := by
  apply (signature_eq_iff_output _ _).mpr
  intro X
  rw [compose_output,erase_recorded]


theorem output_sum (h : History I O) (Xs : A → CMatrix I I) :
    h.output (∑ a,Xs a)=∑ a,h.output (Xs a) := by
  simp only [History.output,krausMap,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_comm

theorem erase_forget_recorded (h : Reported I O A) (X : CMatrix I I) :
    (erase (O:=O) (A:=A)).output ((forget (recorded h)).output X)=(forget h).output X := by
  rw [forget_output,output_sum,forget_output]
  simp only [erase_recorded]

end SixBirdsQGGR.PublicRecord
