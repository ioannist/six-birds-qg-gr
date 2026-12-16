import SixBirdsQGGR.Process.Chronological.Environment

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Chronological
open LocalOperation
variable {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
abbrev StageSpace (D R : Type) := EnvSpace D R × Qubit

def first (K : R→CMatrix D D) : CMatrix (StageSpace D R) (D×Qubit) := controlled (write K) ready

def second (K : R→CMatrix D D) : CMatrix (StageSpace D R) (StageSpace D R) :=
 controlled writtenProjector (write K * ready.conjTranspose)

def support : CMatrix (StageSpace D R) (StageSpace D R) :=
 controlled writtenProjector readyProjector

def bob (B : CMatrix D D) : CMatrix (StageSpace D R) (StageSpace D R) :=
 controlled (environmentAction B) (environmentAction B)

theorem first_isometry (K : R→CMatrix D D) (hK : ∑r,(K r).conjTranspose*K r=1) :
 (first K).conjTranspose*first K=1 := by
 rw [first,controlled_adjoint,controlled_mul,write_effect,hK,ready_effect,controlled_one]

theorem second_effect (K : R→CMatrix D D) (hK : ∑r,(K r).conjTranspose*K r=1) :
 (second K).conjTranspose*second K=support := by
 rw [second,controlled_adjoint,controlled_mul,written_projector_adjoint,written_projector_mul]
 simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
 have he : ready * (write K).conjTranspose * (write K * ready.conjTranspose)=readyProjector := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (write K).conjTranspose,write_effect,hK,
    Matrix.one_mul,ready_range]
 rw [he]
 rfl

theorem reached_support (K : R→CMatrix D D) (B : CMatrix D D) :
 (support (D:=D) (R:=R)) * (bob (R:=R) B * first K)=bob (R:=R) B * first K := by
 rw [support,bob,first,controlled_mul,controlled_mul,environment_write,environment_ready,
  written_write,← Matrix.mul_assoc,ready_projector_ready]

theorem write_right (K : R→CMatrix D D) (B : CMatrix D D) :
 write K * B = write (fun r=>K r*B) := by
 ext ⟨t,e⟩ s
 cases e <;> simp [write,Matrix.mul_apply]

theorem primary_composite (K : R→CMatrix D D) (B : CMatrix D D) :
 second K * bob (R:=R) B * first K = controlled (write (fun r=>B*K r)) (write (fun r=>K r*B)) := by
 rw [Matrix.mul_assoc,second,bob,first,controlled_mul,controlled_mul,
  environment_write,environment_ready,written_write]
 rw [← Matrix.mul_assoc (write K * ready.conjTranspose),
  Matrix.mul_assoc (write K),ready_effect,Matrix.mul_one,write_right]

/-- Rank-one diagonal filler for every basis state outside reached support. -/
def bad (z : StageSpace D R) : Prop := if z.2=0 then z.1.2=none else z.1.2≠none
instance (z : StageSpace D R) : Decidable (bad z) := inferInstanceAs (Decidable (if z.2=0 then z.1.2=none else z.1.2≠none))

def filler (z : StageSpace D R) : CMatrix (StageSpace D R) (StageSpace D R) :=
 fun p q => if p=z ∧ q=z ∧ bad z then 1 else 0

def badProjector : CMatrix (StageSpace D R) (StageSpace D R) :=
 fun p q => if p=q ∧ bad p then 1 else 0

theorem filler_effect (z : StageSpace D R) : (filler z).conjTranspose*filler z=filler z := by
 ext p q
 by_cases hp : p=z <;> by_cases hq : q=z <;> by_cases hb : bad z <;>
  simp [filler,Matrix.mul_apply,Matrix.conjTranspose_apply,ite_and,hp,hq,hb,eq_comm]

theorem fillers_sum : (∑z : StageSpace D R,filler z)=badProjector := by
 ext p q
 simp [filler,badProjector,Matrix.sum_apply,ite_and,eq_comm]

theorem support_and_bad : support (D:=D) (R:=R)+badProjector=1 := by
 ext ⟨⟨i,e⟩,c⟩ ⟨⟨j,f⟩,d⟩
 by_cases hcd : c=d
 · subst d
   by_cases hp : (i,e)=(j,f)
   · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
     fin_cases c <;> by_cases he : e=none <;>
      simp [support,controlled,writtenProjector,readyProjector,badProjector,bad,Matrix.one_apply,he]
   · simp [support,controlled,writtenProjector,readyProjector,badProjector,bad,Matrix.one_apply,hp]
 · simp [support,controlled,writtenProjector,readyProjector,badProjector,bad,Matrix.one_apply,hcd,Prod.mk.injEq]

theorem filler_support_zero (z : StageSpace D R) : filler z * support=0 := by
 ext p q
 by_cases hp : p=z
 · subst p
   by_cases hb : bad z
   · have he : ((filler z * (support (D:=D) (R:=R))) : CMatrix (StageSpace D R) (StageSpace D R)) z q = (support (D:=D) (R:=R)) z q := by
      simp [Matrix.mul_apply,filler,hb,ite_and]
     rw [he]
     obtain ⟨⟨i,e⟩,c⟩ := z
     fin_cases c
     · have he : e=none := by simpa [bad] using hb
       subst e
       simp [support,controlled,writtenProjector]
     · have he : e≠none := by simpa [bad] using hb
       simp [support,controlled,readyProjector,he]
   · simp [Matrix.mul_apply,filler,hb]
 · simp [filler,Matrix.mul_apply,hp]

theorem filler_unreachable (K : R→CMatrix D D) (B : CMatrix D D) (z : StageSpace D R) :
 filler z * bob (R:=R) B * first K=0 := by
 rw [Matrix.mul_assoc,← reached_support K B,← Matrix.mul_assoc,filler_support_zero,Matrix.zero_mul]

def secondOperators (K : R→CMatrix D D) : Unit ⊕ StageSpace D R → CMatrix (StageSpace D R) (StageSpace D R)
 | .inl _ => second K
 | .inr z => filler z

theorem second_complete (K : R→CMatrix D D) (hK : ∑r,(K r).conjTranspose*K r=1) :
 (∑r,(secondOperators K r).conjTranspose*secondOperators K r)=1 := by
 simp only [Fintype.sum_sum_type,Fintype.sum_unique,secondOperators]
 rw [second_effect K hK]
 simp_rw [filler_effect]
 rw [fillers_sum,support_and_bad]

end SixBirdsQGGR.Process.Chronological
