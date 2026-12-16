import SixBirdsQGGR.Tensors.Q5

/-! Original coefficient and local normalization returns for the fourteen-edge
parity replacement. Boundary transfer is four independent flat delta legs;
each subdivided bridge has its explicit middle connector and flat half-ket. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Q5

def diagonalAmplitude (lam : Fin 3 → Fin 3 → ℂ) (u : Bridge) : ℂ := ∏ e, lam e (u e)
def diagonalBonds (lam : Fin 3 → Fin 3 → ℂ) (e : Fin 3) : CMatrix (Fin 3) (Fin 3) :=
  Matrix.diagonal (lam e)

theorem wedge_left_mul {J : Type*} [Fintype J] (M : CMatrix Bridge J)
    (u : Bridge) (p : Fin 3) (j : J) :
    (wedge*M) (u,p) j=if p=parity u then M u j else 0 := by
  simp [wedge,basisEncoding,placement,Matrix.mul_apply,Prod.mk.injEq,ite_and,ite_mul]

theorem wedge_right_mul {J : Type*} [Fintype J] (M : CMatrix J Bridge)
    (u : Bridge) (p : Fin 3) (j : J) :
    (M*wedgeᵀ) j (u,p)=if p=parity u then M j u else 0 := by
  simp [wedge,basisEncoding,placement,Matrix.mul_apply,Matrix.transpose_apply,
    Prod.mk.injEq,ite_and,mul_ite]

theorem diagonal_ket_apply (lam : Fin 3 → Fin 3 → ℂ) (u v : Bridge) (p q : Fin 3) :
    ket (diagonalBonds lam) (u,p) (v,q)=
      if p=parity u ∧ q=parity v ∧ u=v then diagonalAmplitude lam u else 0 := by
  change (wedge*FiniteTensor.matrix (fun e => Matrix.diagonal (lam e))*wedgeᵀ) (u,p) (v,q)=_
  rw [FiniteTensor.matrix_diagonal,wedge_right_mul,wedge_left_mul]
  by_cases hp : p=parity u <;> by_cases hq : q=parity v <;> by_cases huv : u=v <;>
    simp [hp,hq,huv,Matrix.diagonal_apply,diagonalAmplitude]

def flatHalf : CMatrix (Fin 3) (Fin 3) := (Real.sqrt 3)⁻¹ • (1 : CMatrix (Fin 3) (Fin 3))
def middle : CMatrix (Fin 3) (Fin 3) := Real.sqrt 3 • (1 : CMatrix (Fin 3) (Fin 3))
def expandedBond (B : CMatrix (Fin 3) (Fin 3)) : CMatrix (Fin 3) (Fin 3) := B*middle*flatHalf

theorem middle_flat : middle*flatHalf=1 := by
  have hs : Real.sqrt (3 : ℝ)≠0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp [middle,flatHalf,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hs]

theorem expandedBond_return (B : CMatrix (Fin 3) (Fin 3)) : expandedBond B=B := by
  rw [expandedBond,Matrix.mul_assoc,middle_flat,Matrix.mul_one]

def boundaryTransfer : CMatrix HalfBoundary HalfBoundary :=
  ((Real.sqrt 3)⁻¹)^4 • (1 : CMatrix HalfBoundary HalfBoundary)
def dressedBulk : CMatrix HalfBoundary Bridge := boundaryTransfer*((9 : ℝ) • wedge)

theorem dressedBulk_return : dressedBulk=wedge := by
  have h4 : (Real.sqrt (3 : ℝ))^4=9 := by
    calc
      _ = ((Real.sqrt (3 : ℝ))^2)^2 := by ring
      _ = 9 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ)≤3)]; norm_num
  have hc : ((Real.sqrt (3 : ℝ))⁻¹)^4*9=1 := by rw [inv_pow,h4]; norm_num
  simp only [dressedBulk,boundaryTransfer,Matrix.smul_mul,Matrix.one_mul,smul_smul,hc,one_smul]

def expandedKet (B : Fin 3 → CMatrix (Fin 3) (Fin 3)) : CMatrix HalfBoundary HalfBoundary :=
  dressedBulk*FiniteTensor.matrix (fun e => expandedBond (B e))*dressedBulkᵀ

theorem expandedKet_return (B : Fin 3 → CMatrix (Fin 3) (Fin 3)) : expandedKet B=ket B := by
  simp only [expandedKet,dressedBulk_return,expandedBond_return,ket]

end SixBirdsQGGR.Q5
