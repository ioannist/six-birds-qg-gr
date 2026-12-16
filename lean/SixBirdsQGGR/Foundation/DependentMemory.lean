import SixBirdsQGGR.Foundation.RecordFrames

/-! Finite direct-sum carriers for already public branches. The embedding of
each fibre is an isometry, including on empty fibres. This does not declare
unobserved quantum sectors to be classical. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.DependentMemory
open Process Process.LocalOperation
variable {R : Type} [Fintype R] [DecidableEq R]
  (E : R → Type) [∀ r, Fintype (E r)] [∀ r, DecidableEq (E r)]

def tag (r : R) : CMatrix (Sigma E) (E r) := fun x e => if x=⟨r,e⟩ then 1 else 0

theorem tag_left (r : R) : (tag E r).conjTranspose*tag E r=1 := by
  ext e f
  simp [tag,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    ite_mul,mul_ite,eq_comm]

theorem tag_orthogonal (r s : R) (h : r≠s) :
    (tag E r).conjTranspose*tag E s=0 := by
  ext e f
  simp [tag,Matrix.mul_apply,Matrix.conjTranspose_apply,ite_mul,mul_ite,
    Sigma.mk.inj_iff,h,Ne.symm h]

theorem tag_resolution : (∑ r,tag E r*(tag E r).conjTranspose)=1 := by
  ext x y
  simp only [tag,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  calc
    _ = ∑ z:Sigma E,(if x=z then (1:ℂ) else 0)*star (if y=z then (1:ℂ) else 0) :=
      (Fintype.sum_sigma _).symm
    _ = _ := by simp [Matrix.one_apply,ite_mul,mul_ite,eq_comm]

def embed (r : R) (X : CMatrix (E r) (E r)) : CMatrix (Sigma E) (Sigma E) :=
  tag E r*X*(tag E r).conjTranspose

theorem embed_injective (r : R) : Function.Injective (embed E r) := by
  intro X Y he
  have hh := congrArg (fun Z => (tag E r).conjTranspose*Z*tag E r) he
  have cancel (Z : CMatrix (E r) (E r)) :
      (tag E r).conjTranspose*embed E r Z*tag E r=Z := by
    calc
      _ = ((tag E r).conjTranspose*tag E r)*Z*((tag E r).conjTranspose*tag E r) := by
        simp only [embed,Matrix.mul_assoc]
      _ = Z := by rw [tag_left]; simp
  simpa only [cancel] using hh

def tagged (r : R) : History (E r) (Sigma E) := ofFamily (fun _:Unit => tag E r)

theorem tagged_complete (r : R) : (tagged E r).complete := by
  change (tagged E r).effect=1
  rw [tagged,ofFamily_effect]
  simpa using tag_left E r

theorem tagged_output (r : R) (X : CMatrix (E r) (E r)) :
    (tagged E r).output X=embed E r X := by
  simp [tagged,ofFamily_output,krausMap,embed]

end SixBirdsQGGR.DependentMemory
