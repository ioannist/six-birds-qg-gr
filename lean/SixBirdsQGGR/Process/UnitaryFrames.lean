import SixBirdsQGGR.Process.Trilemma

/-! General finite unitary coordinate frames. The two inverse equations are
the apparatus coordinate hypothesis, not an assumed output or cone return.
All density and channel operations are transported on their actual matrices. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.UnitaryPorts
open LocalOperation

structure Frame (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] where
  matrix : CMatrix J I
  left_inverse : matrix.conjTranspose*matrix=1
  right_inverse : matrix*matrix.conjTranspose=1

variable {I J O P : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype P]
  [DecidableEq I] [DecidableEq J] [DecidableEq O] [DecidableEq P]

def Frame.symm (U : Frame I J) : Frame J I where
  matrix := U.matrix.conjTranspose
  left_inverse := by simpa using U.right_inverse
  right_inverse := by simpa using U.left_inverse

def Frame.refl (I : Type) [Fintype I] [DecidableEq I] : Frame I I where
  matrix := 1
  left_inverse := by simp
  right_inverse := by simp

def Frame.action (U : Frame I J) (X : CMatrix I I) : CMatrix J J :=
  U.matrix*X*U.matrix.conjTranspose

theorem action_inverse (U : Frame I J) (X : CMatrix I I) : U.symm.action (U.action X)=X := by
  simp only [Frame.action,Frame.symm,Matrix.conjTranspose_conjTranspose]
  calc
    _ = (U.matrix.conjTranspose*U.matrix)*X*(U.matrix.conjTranspose*U.matrix) := by
      simp only [Matrix.mul_assoc]
    _ = X := by rw [U.left_inverse,Matrix.one_mul,Matrix.mul_one]

theorem inverse_action (U : Frame I J) (X : CMatrix J J) : U.action (U.symm.action X)=X := by
  simpa only [Frame.symm,Matrix.conjTranspose_conjTranspose] using action_inverse U.symm X

theorem action_trace (U : Frame I J) (X : CMatrix I I) : Matrix.trace (U.action X)=Matrix.trace X :=
  encoding_trace U.matrix U.left_inverse X

theorem action_positive (U : Frame I J) (X : CMatrix I I) (hX : X.PosSemidef) :
    (U.action X).PosSemidef := hX.mul_mul_conjTranspose_same U.matrix

theorem action_injective (U : Frame I J) : Function.Injective U.action := by
  intro X Y h
  have hh := congrArg U.symm.action h
  simpa only [action_inverse] using hh

theorem action_pairing (U : Frame I J) (G X : CMatrix I I) :
    Matrix.trace (U.action G*U.action X)=Matrix.trace (G*X) := by
  have he : U.action G*U.action X=U.action (G*X) := by
    unfold Frame.action
    calc
      _ = U.matrix*G*(U.matrix.conjTranspose*U.matrix)*X*U.matrix.conjTranspose := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [U.left_inverse,Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [he,action_trace]

def density (ρ : Density I) (U : Frame I J) : Density J := ρ.encode U.matrix U.left_inverse

def transport (h : History I O) (Ui : Frame I J) (Uo : Frame O P) : History J P :=
  ofFamily (fun r => Uo.matrix*h.operator r*Ui.matrix.conjTranspose)

theorem transport_output (h : History I O) (Ui : Frame I J) (Uo : Frame O P)
    (X : CMatrix J J) : (transport h Ui Uo).output X=Uo.action (h.output (Ui.symm.action X)) := by
  rw [transport,ofFamily_output]
  simp only [History.output,krausMap,Frame.action,Frame.symm,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.mul_assoc]

theorem transport_forward (h : History I O) (Ui : Frame I J) (Uo : Frame O P)
    (X : CMatrix I I) : (transport h Ui Uo).output (Ui.action X)=Uo.action (h.output X) := by
  rw [transport_output,action_inverse]

theorem transport_complete (h : History I O) (Ui : Frame I J) (Uo : Frame O P)
    (hc : h.complete) : (transport h Ui Uo).complete := by
  change (transport h Ui Uo).effect=1
  rw [transport,ofFamily_effect]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have he (r : Fin h.count) :
      Ui.matrix*((h.operator r).conjTranspose*Uo.matrix.conjTranspose)*
        (Uo.matrix*h.operator r*Ui.matrix.conjTranspose)=
      Ui.matrix*((h.operator r).conjTranspose*h.operator r)*Ui.matrix.conjTranspose := by
    calc
      _ = Ui.matrix*(h.operator r).conjTranspose*(Uo.matrix.conjTranspose*Uo.matrix)*
          h.operator r*Ui.matrix.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Uo.left_inverse,Matrix.mul_one]; simp only [Matrix.mul_assoc]
  simp only [he]
  rw [← Matrix.sum_mul,← Matrix.mul_sum]
  change Ui.matrix*h.effect*Ui.matrix.conjTranspose=1
  rw [hc,Matrix.mul_one,Ui.right_inverse]

theorem transport_signature_congr (h k : History I O) (Ui : Frame I J) (Uo : Frame O P)
    (he : h.signature=k.signature) : (transport h Ui Uo).signature=(transport k Ui Uo).signature := by
  apply (signature_eq_iff_output _ _).mpr
  intro X
  rw [transport_output,transport_output,(signature_eq_iff_output _ _).mp he]

end SixBirdsQGGR.Process.UnitaryPorts
