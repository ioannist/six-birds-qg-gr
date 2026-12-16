import SixBirdsQGGR.Operational.L0.DeclaredProtocolCoverage
import SixBirdsQGGR.Operational.L0.ReadoutControls

/-! Optional direct-Y alternative as an explicit complete scalar apparatus.
Its raw coefficients and scalar conservation are supplied before its matrix
identification. This is one constructed alternative, not maximal PSD-effect
availability and not required by the successful original ZX/context alphabet. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.Operational.History.DeclaredYAlternative
open Process DeclaredFinal OriginalReadoutControls

def amplitude (o c : Qubit) : ℂ := if c=0 then 1 else if o=0 then Complex.I else -Complex.I

def coefficient (o : Fin 2) (_ : Fin 1) (p q : Final) : ℂ :=
  if p.1=q.1 then (1/2 : ℝ) • (amplitude o p.2*star (amplitude o q.2)) else 0

theorem scalar_conservation (i j : Final) :
    (∑ o : Fin 2,∑ h : Fin 1,∑ f : Final,star (coefficient o h f i)*coefficient o h f j) =
      if i=j then 1 else 0 := by
  rcases i with ⟨i,c⟩
  rcases j with ⟨j,d⟩
  fin_cases i <;> fin_cases c <;> fin_cases j <;> fin_cases d <;>
    norm_num [coefficient,amplitude,Fintype.sum_prod_type,Fin.sum_univ_two,
      Fin.sum_univ_succ,Complex.ext_iff,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.real_smul,map_ofNat]

def letter : DeclaredFinal.Letter where
  reports := 2
  noise := 1
  coefficient := coefficient
  conservative := scalar_conservation

theorem operator_return (o : Fin 2) (h : Fin 1) :
    (DeclaredFinal.compileLetter letter).operator o h =
      (1 : CMatrix Qubit Qubit) ⊗ₖ yEffect o := by
  change coefficient o h = (1 : CMatrix Qubit Qubit) ⊗ₖ yEffect o
  ext p q
  rcases p with ⟨p,c⟩
  rcases q with ⟨q,d⟩
  fin_cases p <;> fin_cases c <;> fin_cases q <;> fin_cases d <;> fin_cases o <;>
    norm_num [DeclaredFinal.compileLetter,letter,coefficient,amplitude,yEffect,yVector,
      yAmplitude,Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.vecMulVec,
      Complex.real_smul,Complex.ext_iff,Complex.star_def]

theorem y_effect_idempotent (o : Qubit) : yEffect o*yEffect o=yEffect o := by
  ext c d
  fin_cases c <;> fin_cases d <;> fin_cases o <;>
    norm_num [yEffect,yVector,yAmplitude,Matrix.mul_apply,Matrix.vecMulVec,
      Fin.sum_univ_two,Complex.real_smul,Complex.ext_iff,Complex.star_def]

theorem y_effect_self_adjoint (o : Qubit) : (yEffect o).conjTranspose=yEffect o :=
  (y_effect_positive o).isHermitian.eq

theorem actual_effect_return (o : Fin 2) (h : Fin 1) :
    ((DeclaredFinal.compileLetter letter).operator o h).conjTranspose *
      (DeclaredFinal.compileLetter letter).operator o h =
        (1 : CMatrix Qubit Qubit) ⊗ₖ yEffect o := by
  rw [operator_return,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    y_effect_self_adjoint,← Matrix.mul_kronecker_mul,Matrix.one_mul,y_effect_idempotent]

theorem actual_alternative_readout (s : Data) (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (o : Fin 2) (h : Fin 1) :
    bornFinal identityChoi identityChoi
      (((DeclaredFinal.compileLetter letter).operator o h).conjTranspose *
        (DeclaredFinal.compileLetter letter).operator o h) (switch ψ (History.matrix s)) =
      (yProbability s o : ℂ) := by
  rw [actual_effect_return]
  exact (y_identity_born_return s ψ hψ o).symm

end SixBirdsQGGR.Operational.History.DeclaredYAlternative
