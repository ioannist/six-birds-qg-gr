import SixBirdsQGGR.Codes.Code8Recovery
import SixBirdsQGGR.OperatorAlgebra.WedgeCommutants

noncomputable section
namespace SixBirdsQGGR.Code8

abbrev Factor (_ : Fin 2) := Fin 2
abbrev SectorCarrier := NormalForm.Carrier Factor Factor

/-- Exactly the declared logical order `4*g+2*a+b`. -/
def sectorEquiv : SectorCarrier ≃ Fin 8 :=
  (Equiv.sigmaEquivProd (Fin 2) (Fin 2 × Fin 2)).trans
    ((Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finProdFinEquiv)

theorem sectorEquiv_val (x : SectorCarrier) :
    (sectorEquiv x).val=4*x.1.val+2*x.2.1.val+x.2.2.val := by
  simp [sectorEquiv, Equiv.sigmaEquivProd, finProdFinEquiv, Nat.add_assoc, Nat.mul_add] <;> omega

def matrixEquiv : CMatrix SectorCarrier SectorCarrier ≃ₐ[ℂ] CMatrix (Fin 8) (Fin 8) :=
  Matrix.reindexAlgEquiv ℂ ℂ sectorEquiv

set_option maxHeartbeats 800000 in
theorem logicalLeft_eq_transport (O : Fin 2 → CMatrix (Fin 2) (Fin 2)) :
    matrixEquiv (NormalForm.leftHom Factor Factor O)=logicalLeft O := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matrixEquiv, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
      sectorEquiv, Equiv.sigmaEquivProd, finProdFinEquiv, NormalForm.leftHom_apply,
      Matrix.blockDiagonal'_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fin.divNat, Fin.modNat, logicalLeft, bit, Fin.ext_iff]

set_option maxHeartbeats 800000 in
theorem logicalRight_eq_transport (O : Fin 2 → CMatrix (Fin 2) (Fin 2)) :
    matrixEquiv (NormalForm.rightHom Factor Factor O)=logicalRight O := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matrixEquiv, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
      sectorEquiv, Equiv.sigmaEquivProd, finProdFinEquiv, NormalForm.rightHom_apply,
      Matrix.blockDiagonal'_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fin.divNat, Fin.modNat, logicalRight, bit, Fin.ext_iff]

theorem commutes_logicalLeft_iff (H : CMatrix (Fin 8) (Fin 8)) :
    (∀ O, logicalLeft O*H=H*logicalLeft O) ↔
      ∃ P : Fin 2 → CMatrix (Fin 2) (Fin 2), H=logicalRight P := by
  constructor
  · intro hc
    have ht : ∀ O, NormalForm.leftHom Factor Factor O*matrixEquiv.symm H=
        matrixEquiv.symm H*NormalForm.leftHom Factor Factor O := by
      intro O
      apply matrixEquiv.injective
      simpa only [map_mul, logicalLeft_eq_transport, AlgEquiv.apply_symm_apply] using hc O
    obtain ⟨P,hP⟩ := (NormalForm.commutant_leftHom_iff Factor Factor (matrixEquiv.symm H)).mp ht
    change NormalForm.rightHom Factor Factor P=matrixEquiv.symm H at hP
    refine ⟨P, ?_⟩
    have he := congrArg matrixEquiv hP
    simpa only [logicalRight_eq_transport, AlgEquiv.apply_symm_apply] using he.symm
  · rintro ⟨P,rfl⟩ O
    have he := congrArg matrixEquiv (NormalForm.left_right_commute Factor Factor O P)
    simpa only [map_mul, logicalLeft_eq_transport, logicalRight_eq_transport] using he

theorem commutes_logicalRight_iff (H : CMatrix (Fin 8) (Fin 8)) :
    (∀ O, logicalRight O*H=H*logicalRight O) ↔
      ∃ P : Fin 2 → CMatrix (Fin 2) (Fin 2), H=logicalLeft P := by
  constructor
  · intro hc
    have ht : ∀ O, NormalForm.rightHom Factor Factor O*matrixEquiv.symm H=
        matrixEquiv.symm H*NormalForm.rightHom Factor Factor O := by
      intro O
      apply matrixEquiv.injective
      simpa only [map_mul, logicalRight_eq_transport, AlgEquiv.apply_symm_apply] using hc O
    obtain ⟨P,hP⟩ := (NormalForm.commutant_rightHom_iff Factor Factor (matrixEquiv.symm H)).mp ht
    change NormalForm.leftHom Factor Factor P=matrixEquiv.symm H at hP
    refine ⟨P, ?_⟩
    have he := congrArg matrixEquiv hP
    simpa only [logicalLeft_eq_transport, AlgEquiv.apply_symm_apply] using he.symm
  · rintro ⟨P,rfl⟩ O
    have he := congrArg matrixEquiv (NormalForm.left_right_commute Factor Factor P O)
    simpa only [map_mul, logicalLeft_eq_transport, logicalRight_eq_transport] using he.symm

/-- The full commutant of all strongly left-recoverable operators is exactly
the set of strongly right-recoverable operators for the actual edge code. -/
theorem complementary_recovery_right (H : CMatrix (Fin 8) (Fin 8)) :
    (∀ O : CMatrix (Fin 8) (Fin 8),
      (∃ M : CMatrix (Fin 6) (Fin 6), liftLeft M*encoding edgeCoefficient=encoding edgeCoefficient*O) →
        O*H=H*O) ↔
      ∃ N : CMatrix (Fin 6) (Fin 6), liftRight N*encoding edgeCoefficient=encoding edgeCoefficient*H := by
  rw [recoverable_right_iff, ← commutes_logicalLeft_iff]
  constructor
  · intro h O
    exact h _ ((recoverable_left_iff _).mpr ⟨O,rfl⟩)
  · intro h O hO
    obtain ⟨P,rfl⟩ := (recoverable_left_iff O).mp hO
    exact h P

theorem complementary_recovery_left (H : CMatrix (Fin 8) (Fin 8)) :
    (∀ O : CMatrix (Fin 8) (Fin 8),
      (∃ M : CMatrix (Fin 6) (Fin 6), liftRight M*encoding edgeCoefficient=encoding edgeCoefficient*O) →
        O*H=H*O) ↔
      ∃ N : CMatrix (Fin 6) (Fin 6), liftLeft N*encoding edgeCoefficient=encoding edgeCoefficient*H := by
  rw [recoverable_left_iff, ← commutes_logicalRight_iff]
  constructor
  · intro h O
    exact h _ ((recoverable_right_iff _).mpr ⟨O,rfl⟩)
  · intro h O hO
    obtain ⟨P,rfl⟩ := (recoverable_right_iff O).mp hO
    exact h P

end SixBirdsQGGR.Code8
