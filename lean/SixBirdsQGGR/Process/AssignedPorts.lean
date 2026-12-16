import SixBirdsQGGR.Process.ControllerReportControls

/-! Actual finite physical subsystem assignments. Carrier equivalences are
data; they transport sources and channels without assuming any process or
causal-cone conclusion. The trusted local operation is tensored with identity
on its declared complementary memory. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.AssignedPorts
open LocalOperation
variable {I O I' O' E PI PO : Type}
  [Fintype I] [Fintype O] [Fintype I'] [Fintype O'] [Fintype E]
  [Fintype PI] [Fintype PO]
  [DecidableEq I] [DecidableEq O] [DecidableEq I'] [DecidableEq O'] [DecidableEq E]
  [DecidableEq PI] [DecidableEq PO]

def changeBasis (h : History I O) (ei : I ≃ I') (eo : O ≃ O') : History I' O' :=
  ofFamily (fun r => (h.operator r).submatrix eo.symm ei.symm)

theorem change_basis_output (h : History I O) (ei : I ≃ I') (eo : O ≃ O') (X : CMatrix I I) :
    (changeBasis h ei eo).output (X.submatrix ei.symm ei.symm)=
      (h.output X).submatrix eo.symm eo.symm := by
  rw [changeBasis,ofFamily_output]
  simp only [History.output,krausMap,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  ext i j
  simp only [Matrix.sum_apply,Matrix.submatrix_apply]

theorem change_basis_complete (h : History I O) (ei : I ≃ I') (eo : O ≃ O')
    (hc : h.complete) : (changeBasis h ei eo).complete := by
  change (changeBasis h ei eo).effect=1
  rw [changeBasis,ofFamily_effect]
  exact Comb.transport_complete h.operator hc (Equiv.refl _) ei.symm eo.symm

def density (ρ : Density I) (e : I ≃ I') : Density I' where
  matrix := ρ.matrix.submatrix e.symm e.symm
  positive := ρ.positive.submatrix e.symm
  trace_one := by
    change (∑ i,ρ.matrix (e.symm i) (e.symm i))=1
    rw [e.symm.sum_comp (fun i => ρ.matrix i i)]
    exact ρ.trace_one

theorem basis_inverse (X : CMatrix I I) (e : I ≃ I') :
    (X.submatrix e.symm e.symm).submatrix e e=X := by
  ext i j
  simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply]

def withMemory (h : History I O) : History (I×E) (O×E) :=
  ofFamily (fun r => h.operator r ⊗ₖ (1:CMatrix E E))

def block (X : CMatrix (I×E) (I×E)) (e f : E) : CMatrix I I :=
  fun i j => X (i,e) (j,f)

theorem memory_output_entry (h : History I O) (X : CMatrix (I×E) (I×E))
    (o p : O) (e f : E) : (withMemory h).output X (o,e) (p,f)=h.output (block X e f) o p := by
  rw [withMemory,ofFamily_output]
  simp [History.output,krausMap,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply,Fintype.sum_prod_type,block,apply_ite]

theorem memory_signature_congr (h k : History I O) (he : h.signature=k.signature) :
    (withMemory (E:=E) h).signature=(withMemory k).signature := by
  apply (signature_eq_iff_output _ _).mpr
  intro X
  ext ⟨o,e⟩ ⟨p,f⟩
  rw [memory_output_entry,memory_output_entry]
  exact congrArg (fun Y => Y o p) ((signature_eq_iff_output _ _).mp he (block X e f))

theorem memory_complete (h : History I O) (hc : h.complete) : (withMemory (E:=E) h).complete := by
  change (withMemory h).effect=1
  rw [withMemory,ofFamily_effect]
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  calc
    _ = (∑ r,(h.operator r).conjTranspose*h.operator r) ⊗ₖ (1:CMatrix E E) := by
      ext ⟨i,e⟩ ⟨j,f⟩
      simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]
    _ = 1 := by
      change h.effect ⊗ₖ (1:CMatrix E E)=1
      rw [hc,Matrix.one_kronecker_one]

def physicalLift (pin : PI ≃ I×E) (pout : PO ≃ O×E) (h : History I O) : History PI PO :=
  changeBasis (withMemory h) pin.symm pout.symm

theorem physical_signature_congr (pin : PI ≃ I×E) (pout : PO ≃ O×E)
    (h k : History I O) (he : h.signature=k.signature) :
    (physicalLift pin pout h).signature=(physicalLift pin pout k).signature := by
  apply (signature_eq_iff_output _ _).mpr
  intro X
  have hh := change_basis_output (withMemory (E:=E) h) pin.symm pout.symm (X.submatrix pin.symm pin.symm)
  have hk := change_basis_output (withMemory (E:=E) k) pin.symm pout.symm (X.submatrix pin.symm pin.symm)
  simp only [Equiv.symm_symm,basis_inverse] at hh hk
  rw [physicalLift,hh,physicalLift,hk]
  rw [(signature_eq_iff_output _ _).mp (memory_signature_congr h k he)]

theorem physical_complete (pin : PI ≃ I×E) (pout : PO ≃ O×E)
    (h : History I O) (hc : h.complete) : (physicalLift pin pout h).complete :=
  change_basis_complete _ _ _ (memory_complete h hc)

end SixBirdsQGGR.Process.AssignedPorts
