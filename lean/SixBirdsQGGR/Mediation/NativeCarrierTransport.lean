import SixBirdsQGGR.Mediation.ProcessEmbedding

/-! P2783 UNEXECUTED SOURCE. Exact basis transport of an actual native
alphabet/schedule from N to the SAME original M along e:M equiv N. No extra
register, prescribed composite circuit/channel, CNOT or target field appears.
Primitive isometries and locality are inherited through proved reindex laws;
all joint matrix and native state returns are derived on the original carrier.
Physical external admission and full D2 remain separate. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.NativeCarrierTransport
open FixedMediatorWords ProcessEmbedding

universe u v w
variable {M : Type u} {N : Type v} {Code : Type w}
  [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]

def localCoordinates (e : M ≃ N) : (Qubit × M) ≃ (Qubit × N) :=
  Equiv.prodCongr (Equiv.refl Qubit) e

def wholeCoordinates (e : M ≃ N) : Whole M ≃ Whole N :=
  Equiv.prodCongr (Equiv.refl Path) e

theorem reindex_valid (e : M ≃ N) (T : CMatrix N N) (hT : IsEncoding T) :
    IsEncoding (T.submatrix e e) := by
  change (T.submatrix e e)ᴴ*T.submatrix e e=1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    show Tᴴ*T=1 from hT, Matrix.submatrix_one_equiv]

def alphabet (e : M ≃ N) (A : NativeAlphabet Code N) : NativeAlphabet Code M where
  lab := A.lab
  operation c := (A.operation c).submatrix (localCoordinates e) (localCoordinates e)
  unitary c := reindex_valid (localCoordinates e) (A.operation c) (A.unitary c)

theorem lab_dictionary (e : M ≃ N) (A : NativeAlphabet Code N) (c : Code) :
    (alphabet e A).lab c=A.lab c := rfl

theorem operation_dictionary (e : M ≃ N) (A : NativeAlphabet Code N) (c : Code) :
    (alphabet e A).operation c=(A.operation c).submatrix (localCoordinates e) (localCoordinates e) := rfl

theorem ag_lift_dictionary (e : M ≃ N)
    (T : CMatrix (Qubit × N) (Qubit × N)) :
    ((1 : CMatrix Qubit Qubit) ⊗ₖ T.submatrix (localCoordinates e) (localCoordinates e)).submatrix
      (agLayout (M := M)) (agLayout (M := M)) =
    (((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix
      (agLayout (M := N)) (agLayout (M := N))).submatrix (wholeCoordinates e) (wholeCoordinates e) := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,d⟩,n⟩
  rfl

theorem bg_lift_dictionary (e : M ≃ N)
    (T : CMatrix (Qubit × N) (Qubit × N)) :
    ((1 : CMatrix Qubit Qubit) ⊗ₖ T.submatrix (localCoordinates e) (localCoordinates e)).submatrix
      (bgLayout (M := M)) (bgLayout (M := M)) =
    (((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix
      (bgLayout (M := N)) (bgLayout (M := N))).submatrix (wholeCoordinates e) (wholeCoordinates e) := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,d⟩,n⟩
  rfl

theorem globalOperation_dictionary (e : M ≃ N) (A : NativeAlphabet Code N) (c : Code) :
    globalOperation (alphabet e A) c=
      (globalOperation A c).submatrix (wholeCoordinates e) (wholeCoordinates e) := by
  change (match A.lab c with
    | .a => ((1 : CMatrix Qubit Qubit) ⊗ₖ (A.operation c).submatrix
        (localCoordinates e) (localCoordinates e)).submatrix agLayout agLayout
    | .b => ((1 : CMatrix Qubit Qubit) ⊗ₖ (A.operation c).submatrix
        (localCoordinates e) (localCoordinates e)).submatrix bgLayout bgLayout) = _
  delta ProcessEmbedding.globalOperation
  cases A.lab c
  · exact ag_lift_dictionary e (A.operation c)
  · exact bg_lift_dictionary e (A.operation c)

theorem primitive_local (e : M ≃ N) (A : NativeAlphabet Code N) (c : Code) :
    globalOperation (alphabet e A) c=
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (alphabet e A).operation c).submatrix agLayout agLayout ∨
    globalOperation (alphabet e A) c=
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (alphabet e A).operation c).submatrix bgLayout bgLayout :=
  globalOperation_local (alphabet e A) c

theorem circuit_dictionary (e : M ≃ N) (A : NativeAlphabet Code N) (s : List Code) :
    circuit (alphabet e A) s=(circuit A s).submatrix (wholeCoordinates e) (wholeCoordinates e) := by
  induction s with
  | nil =>
    change (1 : CMatrix (Whole M) (Whole M))=
      (1 : CMatrix (Whole N) (Whole N)).submatrix (wholeCoordinates e) (wholeCoordinates e)
    exact (Matrix.submatrix_one_equiv (wholeCoordinates e)).symm
  | cons c s ih =>
    change circuit (alphabet e A) s*globalOperation (alphabet e A) c=
      (circuit A s*globalOperation A c).submatrix (wholeCoordinates e) (wholeCoordinates e)
    rw [ih, globalOperation_dictionary, Matrix.submatrix_mul_equiv]

theorem tensor_dictionary (e : M ≃ N) (T : CMatrix Path Path) (S : CMatrix N N) :
    (T ⊗ₖ S).submatrix (wholeCoordinates e) (wholeCoordinates e)=T ⊗ₖ S.submatrix e e := by
  ext ⟨x,m⟩ ⟨y,n⟩
  rfl

theorem tensor_identity_dictionary (e : M ≃ N) (T : CMatrix Path Path) :
    (T ⊗ₖ (1 : CMatrix N N)).submatrix (wholeCoordinates e) (wholeCoordinates e)=
      T ⊗ₖ (1 : CMatrix M M) := by
  rw [tensor_dictionary, Matrix.submatrix_one_equiv]

theorem matrix_conjugation_dictionary (e : M ≃ N) (A : NativeAlphabet Code N) (s : List Code)
    (T : CMatrix (Whole N) (Whole N)) :
    circuit (alphabet e A) s*T.submatrix (wholeCoordinates e) (wholeCoordinates e)*
      (circuit (alphabet e A) s)ᴴ =
    (circuit A s*T*(circuit A s)ᴴ).submatrix (wholeCoordinates e) (wholeCoordinates e) := by
  rw [circuit_dictionary, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem matrix_roundtrip (e : M ≃ N) (T : CMatrix (Whole M) (Whole M)) :
    (T.submatrix (wholeCoordinates e).symm (wholeCoordinates e).symm).submatrix
      (wholeCoordinates e) (wholeCoordinates e)=T := by
  ext i j
  change T ((wholeCoordinates e).symm (wholeCoordinates e i))
    ((wholeCoordinates e).symm (wholeCoordinates e j))=T i j
  simp only [Equiv.symm_apply_apply]

/-- Every original-M joint input is transported, not just an imported state family. -/
theorem original_joint_matrix_return (e : M ≃ N) (A : NativeAlphabet Code N) (s : List Code)
    (T : CMatrix (Whole M) (Whole M)) :
    circuit (alphabet e A) s*T*(circuit (alphabet e A) s)ᴴ =
      (circuit A s*T.submatrix (wholeCoordinates e).symm (wholeCoordinates e).symm*
        (circuit A s)ᴴ).submatrix (wholeCoordinates e) (wholeCoordinates e) := by
  have h := matrix_conjugation_dictionary e A s
    (T.submatrix (wholeCoordinates e).symm (wholeCoordinates e).symm)
  rw [matrix_roundtrip] at h
  exact h

theorem native_reindex_return (e : M ≃ N) (A : NativeAlphabet Code N) (s : List Code)
    (tau : Density (Whole N)) :
    (nativeState (alphabet e A) s (tau.reindex (wholeCoordinates e).symm)).matrix=
      ((nativeState A s tau).reindex (wholeCoordinates e).symm).matrix := by
  change circuit (alphabet e A) s*tau.matrix.submatrix (wholeCoordinates e) (wholeCoordinates e)*
    (circuit (alphabet e A) s)ᴴ =
      (circuit A s*tau.matrix*(circuit A s)ᴴ).submatrix (wholeCoordinates e) (wholeCoordinates e)
  exact matrix_conjugation_dictionary e A s tau.matrix

theorem native_original_return (e : M ≃ N) (A : NativeAlphabet Code N) (s : List Code)
    (tau : Density (Whole M)) :
    (nativeState (alphabet e A) s tau).matrix=
      ((nativeState A s (tau.reindex (wholeCoordinates e))).reindex (wholeCoordinates e).symm).matrix := by
  change circuit (alphabet e A) s*tau.matrix*(circuit (alphabet e A) s)ᴴ =
      (circuit A s*tau.matrix.submatrix (wholeCoordinates e).symm (wholeCoordinates e).symm*
        (circuit A s)ᴴ).submatrix (wholeCoordinates e) (wholeCoordinates e)
  exact original_joint_matrix_return e A s tau.matrix

end SixBirdsQGGR.Mediation.NativeCarrierTransport

#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.reindex_valid
#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.lab_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.operation_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.ag_lift_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.bg_lift_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.globalOperation_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.primitive_local
#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.circuit_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.tensor_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.tensor_identity_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.matrix_conjugation_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.matrix_roundtrip
#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.original_joint_matrix_return
#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.native_reindex_return
#print axioms SixBirdsQGGR.Mediation.NativeCarrierTransport.native_original_return
end
