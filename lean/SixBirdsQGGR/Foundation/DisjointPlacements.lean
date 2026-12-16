import SixBirdsQGGR.Foundation.DisjointOperations

/-! An actual common tensor placement constructs commuting quantum maps.
The separation witness supplies local histories and a unitary wiring frame, with full CP-signature calibration,
not a commuting diamond or a desired graph-execution conclusion. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.DisjointOperations
open Process Process.LocalOperation Process.UnitaryPorts
variable {H I J:Type} [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def placedLeft (U:Frame H (I×J)) (h:History I I) : History H H :=
  transport (left (J:=J) h) U.symm U.symm
def placedRight (U:Frame H (I×J)) (k:History J J) : History H H :=
  transport (right (I:=I) k) U.symm U.symm

theorem placed_left_return (U:Frame H (I×J)) (h:History I I) (X:CMatrix H H) :
    U.action ((placedLeft U h).output X)=(left (J:=J) h).output (U.action X) := by
  rw [placedLeft,transport_output,inverse_action]
  simp only [Frame.symm,Frame.action,Matrix.conjTranspose_conjTranspose]

theorem placed_right_return (U:Frame H (I×J)) (k:History J J) (X:CMatrix H H) :
    U.action ((placedRight U k).output X)=(right (I:=I) k).output (U.action X) := by
  rw [placedRight,transport_output,inverse_action]
  simp only [Frame.symm,Frame.action,Matrix.conjTranspose_conjTranspose]

theorem placed_interchange (U:Frame H (I×J)) (h:History I I) (k:History J J) (X:CMatrix H H) :
    (placedRight U k).output ((placedLeft U h).output X)=
      (placedLeft U h).output ((placedRight U k).output X) :=
  framed_interchange U h k _ _ (placed_left_return U h) (placed_right_return U k) X

structure Separation (g f:History H H) where
  L : Type
  R : Type
  finiteL : Fintype L
  finiteR : Fintype R
  decL : DecidableEq L
  decR : DecidableEq R
  wiring : letI := finiteL; letI := finiteR; letI := decL; letI := decR; Frame H (L×R)
  localLeft : History L L
  localRight : History R R
  left_eq : g.signature=(@placedLeft H L R _ _ finiteL decL finiteR decR wiring localLeft).signature
  right_eq : f.signature=(@placedRight H L R _ _ finiteL decL finiteR decR wiring localRight).signature

def separation (U:Frame H (I×J)) (h:History I I) (k:History J J) :
    Separation (placedLeft U h) (placedRight U k) where
  L := I
  R := J
  finiteL := inferInstance
  finiteR := inferInstance
  decL := inferInstance
  decR := inferInstance
  wiring := U
  localLeft := h
  localRight := k
  left_eq := rfl
  right_eq := rfl

theorem separated_interchange (g f:History H H) (P:Separation g f) (X:CMatrix H H) :
    f.output (g.output X)=g.output (f.output X) := by
  letI := P.finiteL
  letI := P.finiteR
  letI := P.decL
  letI := P.decR
  have hg := (signature_eq_iff_output _ _).mp P.left_eq
  have hf := (signature_eq_iff_output _ _).mp P.right_eq
  calc
    _ = (placedRight P.wiring P.localRight).output ((placedLeft P.wiring P.localLeft).output X) := by rw [hf,hg]
    _ = (placedLeft P.wiring P.localLeft).output ((placedRight P.wiring P.localRight).output X) :=
      placed_interchange P.wiring P.localLeft P.localRight X
    _ = _ := by rw [hg,hf]

end SixBirdsQGGR.DisjointOperations
