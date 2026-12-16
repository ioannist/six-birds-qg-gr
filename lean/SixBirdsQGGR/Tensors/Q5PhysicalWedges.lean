import SixBirdsQGGR.Tensors.Q5TerminalFailures

/-! Both physical orientations of the original terminal-cut factorization.
The reverse wedge returns its row carrier to the original region, rather
than leaving a double-complement coordinate type implicit. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5

def physicalReverseWedge (A : Finset (Fin 8)) (lam : Fin 3 → Fin 3 → ℂ) :
    CMatrix (MaskCoordinates A) (MaskCoordinates Aᶜ) :=
  (openTerminalWedge Aᶜ lam).submatrix (maskCoordinateCast (compl_compl A)).symm id

theorem physicalReverseWedge_return (A : Finset (Fin 8)) (lam : Fin 3 → Fin 3 → ℂ) :
    physicalReverseWedge A lam=cutScale Aᶜ • regionalKet (maskRegion A) lam := by
  rw [physicalReverseWedge,openTerminalWedge_return,Matrix.submatrix_smul]
  congr 1
  rw [complement_regionalKet A lam]
  rfl

theorem reverse_original_cut_factorization (A : Finset (Fin 8)) (lam : Fin 3 → Fin 3 → ℂ) (t : ℝ) :
    physicalReverseWedge A lam*boundaryCutBond Aᶜ t*
      (1 : CMatrix (MaskCoordinates Aᶜ) (MaskCoordinates Aᶜ))ᵀ=regionalKet (maskRegion A) lam := by
  rw [physicalReverseWedge_return,boundaryCutBond_eq]
  simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,ne_of_gt (cutScale_pos Aᶜ)]

theorem physicalReverseWedge_gram (A : Finset (Fin 8)) (lam : Fin 3 → Fin 3 → ℂ) :
    (physicalReverseWedge A lam)ᴴ*physicalReverseWedge A lam=
      (openTerminalWedge Aᶜ lam)ᴴ*openTerminalWedge Aᶜ lam := by
  rw [physicalReverseWedge,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  rfl

theorem reverse_cut_full_defect (A : Finset (Fin 8)) (t : ℝ) :
    frobeniusSq ((physicalReverseWedge A (complexAmplitude t))ᴴ*physicalReverseWedge A (complexAmplitude t)-1)=
      ((3 : ℝ)^Aᶜ.card)^2*matrixPurity (regionalState (maskRegion A) t).marginalRight.matrix-(3 : ℝ)^Aᶜ.card := by
  rw [physicalReverseWedge_gram,terminal_wedge_frobenius_defect,← actual_complement_purity A t]

theorem reverse_physical_wedge_not_isometry (A : Finset (Fin 8))
    (hne : Aᶜ≠∅) (hsmall : Aᶜ.card ≤ 4) :
    ¬IsEncoding (physicalReverseWedge A (complexAmplitude 0)) := by
  intro he
  apply terminal_small_wedge_not_isometry Aᶜ hne hsmall
  change (openTerminalWedge Aᶜ (complexAmplitude 0))ᴴ*openTerminalWedge Aᶜ (complexAmplitude 0)=1
  rw [← physicalReverseWedge_gram]
  exact he

end SixBirdsQGGR.Q5
