import SixBirdsQGGR.Codes.Code16

noncomputable section
namespace SixBirdsQGGR.Code16Flat

/-- Logical order: sector, left matter, right matter; the first register is most significant. -/
def logicalEquiv : (Fin 4 × (Fin 2 × Fin 2)) ≃ Fin 16 :=
  (Equiv.prodCongr (Equiv.refl (Fin 4)) finProdFinEquiv).trans finProdFinEquiv

/-- Physical order: left 8D side, then right 8D side. -/
def physicalEquiv : ((Fin 4 × Fin 2) × (Fin 4 × Fin 2)) ≃ Fin 64 :=
  (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

/-- The two mass path bits are declared coordinates on the four-valued sector label. -/
def massLabelEquiv : (Fin 2 × Fin 2) ≃ Fin 4 := finProdFinEquiv

def massMatterEquiv : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ≃ Fin 16 :=
  (Equiv.prodCongr massLabelEquiv (Equiv.refl (Fin 2 × Fin 2))).trans logicalEquiv

theorem logicalEquiv_val (x : Fin 4 × (Fin 2 × Fin 2)) :
    (logicalEquiv x).val=4*x.1.val+2*x.2.1.val+x.2.2.val := by
  simp [logicalEquiv, finProdFinEquiv, Nat.add_assoc, Nat.mul_add] <;> omega

theorem physicalEquiv_val (x : (Fin 4 × Fin 2) × (Fin 4 × Fin 2)) :
    (physicalEquiv x).val=8*(2*x.1.1.val+x.1.2.val)+(2*x.2.1.val+x.2.2.val) := by
  simp [physicalEquiv, finProdFinEquiv] <;> omega

theorem massMatterEquiv_val (x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    (massMatterEquiv x).val=4*(2*x.1.1.val+x.1.2.val)+2*x.2.1.val+x.2.2.val := by
  simp [massMatterEquiv, logicalEquiv, massLabelEquiv, finProdFinEquiv,
    Nat.add_assoc, Nat.mul_add] <;> omega

def row (j : Fin 16) : Fin 64 := physicalEquiv (CopyCode.indices (logicalEquiv.symm j))

theorem row_injective : Function.Injective row :=
  physicalEquiv.injective.comp (CopyCode.indices_injective.comp logicalEquiv.symm.injective)

def encoding : CMatrix (Fin 64) (Fin 16) := basisEncoding row

theorem encoding_isometry : IsEncoding encoding := basisEncoding_isometry row row_injective

theorem encoding_entries (p : Fin 64) (j : Fin 16) : encoding p j=0 ∨ encoding p j=1 := by
  by_cases h : p=row j <;> simp [encoding, basisEncoding, h]

def encodeDensity (ρ : Density (Fin 16)) : Density (Fin 64) :=
  ρ.encode encoding encoding_isometry

/-- The flat matrix is exactly the reindexed general copy code, with no changed roles. -/
theorem encoding_eq_reindex : encoding=
    CopyCode.code16.submatrix physicalEquiv.symm logicalEquiv.symm := by
  ext p j
  simp [encoding, basisEncoding, CopyCode.code16, CopyCode.encoding, row,
    Equiv.symm_apply_eq]

theorem row_val (j : Fin 16) :
    (row j).val=8*(2*(j.val/4)+(j.val/2)%2)+(2*(j.val/4)+j.val%2) := by
  let x := logicalEquiv.symm j
  have hj : 4*x.1.val+2*x.2.1.val+x.2.2.val=j.val :=
    (logicalEquiv_val x).symm.trans (congrArg Fin.val (logicalEquiv.apply_symm_apply j))
  have h0 := x.1.isLt
  have h1 := x.2.1.isLt
  have h2 := x.2.2.isLt
  change (physicalEquiv (CopyCode.indices x)).val=_
  rw [physicalEquiv_val]
  simp only [CopyCode.indices]
  have hg : x.1.val=j.val/4 := by omega
  have ha : x.2.1.val=(j.val/2)%2 := by omega
  have hb : x.2.2.val=j.val%2 := by omega
  rw [hg,ha,hb]

def leftWedge (O : Fin 4 → CMatrix (Fin 2) (Fin 2)) : CMatrix (Fin 16) (Fin 16) :=
  (CopyCode.logicalLeft (B := Fin 2) O).submatrix logicalEquiv.symm logicalEquiv.symm

def rightWedge (O : Fin 4 → CMatrix (Fin 2) (Fin 2)) : CMatrix (Fin 16) (Fin 16) :=
  (CopyCode.logicalRight (A := Fin 2) O).submatrix logicalEquiv.symm logicalEquiv.symm

def leftPhysical (O : Fin 4 → CMatrix (Fin 2) (Fin 2)) : CMatrix (Fin 64) (Fin 64) :=
  (Matrix.kronecker (CopyCode.blockLift O) (1 : CMatrix (Fin 4 × Fin 2) (Fin 4 × Fin 2))).submatrix
    physicalEquiv.symm physicalEquiv.symm

def rightPhysical (O : Fin 4 → CMatrix (Fin 2) (Fin 2)) : CMatrix (Fin 64) (Fin 64) :=
  (Matrix.kronecker (1 : CMatrix (Fin 4 × Fin 2) (Fin 4 × Fin 2)) (CopyCode.blockLift O)).submatrix
    physicalEquiv.symm physicalEquiv.symm

theorem intertwine_left (O : Fin 4 → CMatrix (Fin 2) (Fin 2)) :
    leftPhysical O*encoding=encoding*leftWedge O := by
  rw [encoding_eq_reindex]
  simp only [leftPhysical, leftWedge, Matrix.submatrix_mul_equiv]
  rw [CopyCode.intertwine_left]

theorem intertwine_right (O : Fin 4 → CMatrix (Fin 2) (Fin 2)) :
    rightPhysical O*encoding=encoding*rightWedge O := by
  rw [encoding_eq_reindex]
  simp only [rightPhysical, rightWedge, Matrix.submatrix_mul_equiv]
  rw [CopyCode.intertwine_right]

end SixBirdsQGGR.Code16Flat
