import SixBirdsQGGR.Process.DependentCutExperiment

/-! The classical public-branch interface has a real coherence boundary.
Controlled channels discard off-diagonal branch blocks; the external slot
does not. An unequal-dimensional concrete carrier distinguishes them. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.DependentMemory
open Process Process.LocalOperation
variable {R O : Type} [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
  (E:R → Type) [∀ r,Fintype (E r)] [∀ r,DecidableEq (E r)]

theorem controlled_cross (g:(r:R) → History (E r) O) (r s:R) (hrs:r≠s)
    (X:CMatrix (E r) (E s)) :
    (controlled E g).output (tag E r*X*(tag E s).conjTranspose)=0 := by
  rw [controlled,ofFamily_output]
  simp only [krausMap,Fintype.sum_sigma]
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro j _
  have ht : (g t).operator j*(tag E t).conjTranspose*(tag E r*X*(tag E s).conjTranspose)*
      ((g t).operator j*(tag E t).conjTranspose).conjTranspose=
      (g t).operator j*((tag E t).conjTranspose*tag E r)*X*
        ((tag E s).conjTranspose*tag E t)*((g t).operator j).conjTranspose := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [ht]
  by_cases hr:t=r
  · subst t
    rw [tag_orthogonal E s r (Ne.symm hrs)]
    simp
  · rw [tag_orthogonal E t r hr]
    simp

theorem slot_identity (X:CMatrix (port E) (port E)) :
    (slot E (ofFamily (fun _:Unit => (1:CMatrix Qubit Qubit)))).output X=X := by
  have hop : operator E (1:CMatrix Qubit Qubit)=1 := by
    simp only [operator,Matrix.one_kronecker_one]
    exact Matrix.blockDiagonal'_one
  rw [slot,ofFamily_output]
  simp [ofFamily,krausMap,hop]

namespace Controls
abbrev memory (r:Bool) := Fin (if r then 2 else 1)
instance (r:Bool) : Fintype (memory r) := inferInstanceAs (Fintype (Fin _))
instance (r:Bool) : DecidableEq (memory r) := inferInstanceAs (DecidableEq (Fin _))
abbrev fibre (r:Bool) := Qubit×memory r
instance (r:Bool) : Fintype (fibre r) := inferInstanceAs (Fintype (_×_))
instance (r:Bool) : DecidableEq (fibre r) := inferInstanceAs (DecidableEq (_×_))
def left : Sigma fibre := ⟨false,0,0⟩
def right : Sigma fibre := ⟨true,0,0⟩
def between : CMatrix (fibre false) (fibre true) := fun _ _ => 1
def cross : CMatrix (Sigma fibre) (Sigma fibre) :=
  tag fibre false*between*(tag fibre true).conjTranspose
def dephase : History (Sigma fibre) (Sigma fibre) := controlled fibre (tagged fibre)

theorem unequal_dimensions : Fintype.card (memory false)≠Fintype.card (memory true) := by decide

theorem cross_entry : cross left right=1 := by
  simp [cross,between,left,right,tag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,ite_mul,mul_ite,eq_comm]

theorem cross_ne_zero : cross≠0 := by
  intro he
  have hh := congrArg (fun X => X left right) he
  change cross left right=(0:ℂ) at hh
  rw [cross_entry] at hh
  norm_num at hh

theorem dephase_complete : dephase.complete := controlled_complete fibre (tagged fibre) (tagged_complete fibre)

theorem dephase_cross : dephase.output cross=0 := by
  unfold dephase cross
  exact controlled_cross fibre (tagged fibre) false true (by decide)
    between

theorem slot_preserves_cross :
    (slot memory (ofFamily (fun _:Unit => (1:CMatrix Qubit Qubit)))).output cross=cross :=
  slot_identity memory cross

theorem slot_ne_dephase :
    (slot memory (ofFamily (fun _:Unit => (1:CMatrix Qubit Qubit)))).output≠dephase.output := by
  intro he
  have hh := congrFun he cross
  rw [slot_preserves_cross,dephase_cross] at hh
  exact cross_ne_zero hh

end Controls
end SixBirdsQGGR.DependentMemory
