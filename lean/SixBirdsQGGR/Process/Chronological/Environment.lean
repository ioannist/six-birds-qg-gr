import SixBirdsQGGR.Process.Chronological.Controlled

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Chronological
variable {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
abbrev EnvSpace (D R : Type) := D × Option R

def write (K : R→CMatrix D D) : CMatrix (EnvSpace D R) D :=
 fun p s => match p.2 with | none => 0 | some r => K r p.1 s

def ready : CMatrix (EnvSpace D R) D :=
 fun p s => if p.2=none then (if p.1=s then 1 else 0) else 0

def readyProjector : CMatrix (EnvSpace D R) (EnvSpace D R) :=
 fun p q => if p=q ∧ p.2=none then 1 else 0

def writtenProjector : CMatrix (EnvSpace D R) (EnvSpace D R) :=
 fun p q => if p=q ∧ p.2≠none then 1 else 0

theorem write_effect (K : R→CMatrix D D) :
 (write K).conjTranspose * write K = ∑r,(K r).conjTranspose*K r := by
 ext i j
 simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,Fintype.sum_prod_type]
 simp only [write,Fintype.sum_option,zero_mul,mul_zero,add_zero,zero_add]
 rw [Finset.sum_comm]

theorem ready_effect : (ready (D:=D) (R:=R)).conjTranspose * (ready (D:=D) (R:=R))=(1:CMatrix D D) := by
 ext i j
 simp [ready,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Fintype.sum_option,
  Matrix.one_apply,apply_ite,eq_comm]

theorem ready_range : (ready (D:=D) (R:=R)) * ready.conjTranspose=readyProjector := by
 ext ⟨i,e⟩ ⟨j,f⟩
 cases e <;> cases f <;>
  simp [ready,readyProjector,Matrix.mul_apply,Matrix.conjTranspose_apply,apply_ite,eq_comm]

theorem projector_sum : readyProjector (D:=D) (R:=R) + writtenProjector=1 := by
 ext ⟨i,e⟩ ⟨j,f⟩
 by_cases h : (i,e)=(j,f)
 · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
   by_cases he : e=none <;> simp [readyProjector,writtenProjector,Matrix.one_apply,he]
 · simp [readyProjector,writtenProjector,Matrix.one_apply,h]

theorem ready_projector_adjoint : (readyProjector (D:=D) (R:=R)).conjTranspose=readyProjector := by
 ext p q
 simp only [readyProjector,Matrix.conjTranspose_apply]
 by_cases h : p=q
 · subst q; simp
 · simp [h,Ne.symm h]

theorem written_projector_adjoint : (writtenProjector (D:=D) (R:=R)).conjTranspose=writtenProjector := by
 ext p q
 simp only [writtenProjector,Matrix.conjTranspose_apply]
 by_cases h : p=q
 · subst q; simp
 · simp [h,Ne.symm h]

theorem ready_projector_mul : (readyProjector (D:=D) (R:=R))*readyProjector=readyProjector := by
 ext p q
 simp [readyProjector,Matrix.mul_apply,ite_and]
 aesop

theorem written_projector_mul : (writtenProjector (D:=D) (R:=R))*writtenProjector=writtenProjector := by
 ext p q
 simp [writtenProjector,Matrix.mul_apply,ite_and]
 aesop

theorem written_write (K : R→CMatrix D D) : writtenProjector * write K=write K := by
 ext ⟨i,e⟩ j
 cases e <;> simp [writtenProjector,write,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_option,apply_ite]

theorem ready_projector_ready : readyProjector * (ready (D:=D) (R:=R))=ready := by
 rw [← ready_range,Matrix.mul_assoc,ready_effect,Matrix.mul_one]

theorem ready_adjoint_write (K : R→CMatrix D D) : (ready (D:=D) (R:=R)).conjTranspose * write K=0 := by
 ext i j
 simp [ready,write,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Fintype.sum_option]

/-- Ordinary Bob action leaves the shared environment untouched. -/
def environmentAction (B : CMatrix D D) : CMatrix (EnvSpace D R) (EnvSpace D R) :=
 B ⊗ₖ (1:CMatrix (Option R) (Option R))

theorem environment_write (B : CMatrix D D) (K : R→CMatrix D D) :
 environmentAction B * write K = write (fun r=>B*K r) := by
 ext ⟨t,e⟩ s
 cases e <;> simp [environmentAction,write,Matrix.mul_apply,Fintype.sum_prod_type,
  Matrix.kroneckerMap_apply,Matrix.one_apply,apply_ite]

theorem environment_ready (B : CMatrix D D) :
 environmentAction (R:=R) B * (ready (D:=D) (R:=R)) = (ready (D:=D) (R:=R)) * B := by
 ext ⟨t,e⟩ s
 cases e <;> simp [environmentAction,ready,Matrix.mul_apply,Fintype.sum_prod_type,
  Matrix.kroneckerMap_apply,Matrix.one_apply,apply_ite]

end SixBirdsQGGR.Process.Chronological
