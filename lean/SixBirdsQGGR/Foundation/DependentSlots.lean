import SixBirdsQGGR.Foundation.DependentChannels

/-! The shared external operation acts coherently on the whole direct sum.
Its hidden Kraus label is shared across fibres: no branch measurement is
inserted by the slot. A basis frame identifies its actual complementary
memory as the dependent sum of the branch memories. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.DependentMemory
open Process Process.LocalOperation
variable {R : Type} [Fintype R] [DecidableEq R]
  (E : R → Type) [∀ r,Fintype (E r)] [∀ r,DecidableEq (E r)]

abbrev port := (r:R) × (Qubit×E r)
instance : Fintype (port E) := inferInstanceAs (Fintype (Sigma _))
instance : DecidableEq (port E) := inferInstanceAs (DecidableEq (Sigma _))

def portEquiv : port E ≃ Qubit×Sigma E where
  toFun x := (x.2.1,⟨x.1,x.2.2⟩)
  invFun x := ⟨x.2.1,x.1,x.2.2⟩
  left_inv := fun ⟨_,_,_⟩ => rfl
  right_inv := fun ⟨_,_,_⟩ => rfl

def frame := RecordMemory.basisFrame (portEquiv E)

def operator (K:CMatrix Qubit Qubit) : CMatrix (port E) (port E) :=
  Matrix.blockDiagonal' (fun r => K ⊗ₖ (1:CMatrix (E r) (E r)))

theorem operator_tag (K:CMatrix Qubit Qubit) (r:R) :
    operator E K*tag (fun r => Qubit×E r) r=
      tag (fun r => Qubit×E r) r*(K ⊗ₖ (1:CMatrix (E r) (E r))) := by
  ext ⟨s,o,e⟩ i
  by_cases hs:s=r
  · subst s
    simp [operator,tag,Matrix.mul_apply,Matrix.blockDiagonal'_apply_eq,
      ite_mul,mul_ite,eq_comm]
  · simp [operator,tag,Matrix.mul_apply,Matrix.blockDiagonal'_apply,
      ite_mul,mul_ite,hs,Ne.symm hs]

def slot (h:History Qubit Qubit) : History (port E) (port E) :=
  ofFamily (fun j => operator E (h.operator j))

theorem slot_embed (h:History Qubit Qubit) (r:R)
    (X:CMatrix (Qubit×E r) (Qubit×E r)) :
    (slot E h).output (embed (fun r => Qubit×E r) r X)=
      embed (fun r => Qubit×E r) r ((AssignedPorts.withMemory h).output X) := by
  rw [slot,ofFamily_output,AssignedPorts.withMemory,ofFamily_output]
  simp only [krausMap,embed,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have ht := congrArg Matrix.conjTranspose (operator_tag E (h.operator j) r)
  simp only [Matrix.conjTranspose_mul] at ht
  calc
    _ = (operator E (h.operator j)*tag (fun r => Qubit×E r) r)*X*
        ((tag (fun r => Qubit×E r) r).conjTranspose*(operator E (h.operator j)).conjTranspose) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [operator_tag,ht]; simp only [Matrix.mul_assoc]

theorem operator_reindex (K:CMatrix Qubit Qubit) :
    (operator E K).submatrix (portEquiv E).symm (portEquiv E).symm=
      K ⊗ₖ (1:CMatrix (Sigma E) (Sigma E)) := by
  ext ⟨q,r,e⟩ ⟨p,s,f⟩
  by_cases hs:r=s
  · subst s
    simp [operator,portEquiv,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply]
  · simp [operator,portEquiv,Matrix.submatrix_apply,Matrix.blockDiagonal'_apply_ne _ _ _ hs,
      Matrix.kroneckerMap_apply,Matrix.one_apply,Sigma.mk.inj_iff,hs]

theorem slot_frame (h:History Qubit Qubit) (X:CMatrix (port E) (port E)) :
    (frame E).action ((slot E h).output X)=
      (AssignedPorts.withMemory (E:=Sigma E) h).output ((frame E).action X) := by
  calc
    _ = krausMap (fun j => (operator E (h.operator j)).submatrix
        (portEquiv E).symm (portEquiv E).symm)
        (X.submatrix (portEquiv E).symm (portEquiv E).symm) := by
      ext i j
      simp only [slot,ofFamily_output,frame,RecordMemory.basis_action,krausMap,
        Matrix.submatrix_mul_equiv,Matrix.conjTranspose_submatrix,
        Matrix.submatrix_apply,Matrix.sum_apply]
    _ = _ := by
      simp only [operator_reindex,AssignedPorts.withMemory,ofFamily_output,
        frame,RecordMemory.basis_action]

theorem slot_return (h:History Qubit Qubit) :
    (slot E h).output=(UnitaryPorts.physicalLift (frame E) (frame E) h).output := by
  funext X
  apply UnitaryPorts.action_injective (frame E)
  rw [slot_frame,UnitaryPorts.lift_return]

theorem slot_trusted : UnitaryPorts.DeclaredTrusted (frame E) (frame E) (slot E) :=
  fun _ _ => slot_return E _

theorem slot_complete (h:History Qubit Qubit) (hc:h.complete) : (slot E h).complete := by
  rw [complete_iff_tp]
  have he : (slot E h).signature=(UnitaryPorts.physicalLift (frame E) (frame E) h).signature :=
    (signature_eq_iff_output _ _).mpr (congrFun (slot_return E h))
  rw [he,← complete_iff_tp]
  exact UnitaryPorts.lift_complete _ _ _ hc

end SixBirdsQGGR.DependentMemory
