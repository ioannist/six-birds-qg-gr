import SixBirdsQGGR.Tensors.Q5Coherent
import SixBirdsQGGR.Tensors.Q5Coordinates

/-! Coordinate permutations and complementary orientations of the actual
eight-qutrit Q5 boundary. They supply all six coherent terminal regions. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Q5

theorem parity_eq_sum (u : Bridge) : parity u=∑ i,u i := by
  simp [parity,Fin.sum_univ_succ,add_assoc]

theorem parity_permute (s : Equiv.Perm (Fin 3)) (u : Bridge) :
    parity (fun i => u (s i))=parity u := by
  rw [parity_eq_sum,parity_eq_sum]
  exact Equiv.sum_comp s u

def permutePhysical (s : Equiv.Perm (Fin 3)) : (HalfBoundary × HalfBoundary) ≃
    (HalfBoundary × HalfBoundary) where
  toFun b := ((fun i => b.1.1 (s i),b.1.2),(fun i => b.2.1 (s i),b.2.2))
  invFun b := ((fun i => b.1.1 (s.symm i),b.1.2),(fun i => b.2.1 (s.symm i),b.2.2))
  left_inv b := by simp
  right_inv b := by simp

theorem diagonal_ket_permute (s : Equiv.Perm (Fin 3)) (lam : Fin 3 → Fin 3 → ℂ)
    (u v : Bridge) (p q : Fin 3) :
    ket (diagonalBonds (fun e => lam (s e))) (fun i => u (s i),p) (fun i => v (s i),q)=
      ket (diagonalBonds lam) (u,p) (v,q) := by
  have he : (fun i => u (s i))=(fun i => v (s i)) ↔ u=v := by
    constructor
    · intro h; funext i; simpa using congrFun h (s.symm i)
    · rintro rfl; rfl
  have hp : diagonalAmplitude (fun e => lam (s e)) (fun i => u (s i))=diagonalAmplitude lam u :=
    Equiv.prod_comp s (fun i => lam i (u i))
  simp only [diagonal_ket_apply,parity_permute,he,hp]

def coherentRegion (s : Equiv.Perm (Fin 3)) :
    (HalfBoundary × HalfBoundary) ≃ PairCopy × PairCopy :=
  (permutePhysical s).trans regionPair

def coherentComplement (s : Equiv.Perm (Fin 3)) :
    (HalfBoundary × HalfBoundary) ≃ PairCopy × PairCopy :=
  (coherentRegion s).trans (Equiv.prodComm _ _)

theorem coherent_regionalKet (s : Equiv.Perm (Fin 3)) (lam : Fin 3 → Fin 3 → ℂ) :
    regionalKet (coherentRegion s) lam=regionalKet regionPair (fun e => lam (s e)) := by
  ext a b
  let c := regionPair.symm (a,b)
  change ket (diagonalBonds lam) ((permutePhysical s).symm c).1 ((permutePhysical s).symm c).2=_
  symm
  simpa [c,regionalKet,permutePhysical] using
    diagonal_ket_permute s lam ((permutePhysical s).symm c).1.1
      ((permutePhysical s).symm c).2.1 c.1.2 c.2.2

theorem coherent_factorization (s : Equiv.Perm (Fin 3)) (lam : Fin 3 → Fin 3 → ℂ) :
    regionalKet (coherentRegion s) lam=
      pairColumns (fun e => lam (s e))*(parityColumns (fun e => lam (s e)))ᵀ := by
  rw [coherent_regionalKet,regionPair_factorization]

theorem coherentComplement_regionalKet (s : Equiv.Perm (Fin 3)) (lam : Fin 3 → Fin 3 → ℂ) :
    regionalKet (coherentComplement s) lam=(regionalKet (coherentRegion s) lam)ᵀ := rfl

theorem coherent_reduction (s : Equiv.Perm (Fin 3)) (lam : Fin 3 → Fin 3 → ℂ)
    (hn : ∀ e, ∑ i,star (lam e i)*lam e i=1) :
    regionalReduction (coherentRegion s) lam=
      pairColumns (fun e => lam (s e))*(pairColumns (fun e => lam (s e)))ᴴ := by
  rw [regional_reduction_return,coherent_factorization,
    row_synthesis_gram _ _ (parityColumns_isometry _ (hn (s 2)))]

theorem coherent_charpoly (s : Equiv.Perm (Fin 3)) (lam : Fin 3 → Fin 3 → ℂ)
    (hn : ∀ e, ∑ i,star (lam e i)*lam e i=1) :
    (regionalReduction (coherentRegion s) lam).charpoly=Polynomial.X^78*
      ∏ h, (Polynomial.X-Polynomial.C (pairGramWeight (fun e => lam (s e)) h)) := by
  rw [regional_reduction_return,coherent_regionalKet,← regional_reduction_return]
  exact regionPair_charpoly _ (hn (s 2))

theorem coherentComplement_reduction (s : Equiv.Perm (Fin 3)) (lam : Fin 3 → Fin 3 → ℂ) :
    regionalReduction (coherentComplement s) lam=
      parityColumns (fun e => lam (s e))*Matrix.diagonal (pairGramWeight (fun e => lam (s e)))*
        (parityColumns (fun e => lam (s e)))ᴴ := by
  rw [regional_reduction_return,coherentComplement_regionalKet,coherent_factorization,
    Matrix.transpose_mul,Matrix.transpose_transpose]
  calc
    _ = parityColumns (fun e => lam (s e))*
        (((pairColumns (fun e => lam (s e)))ᴴ*pairColumns (fun e => lam (s e)))ᵀ)*
          (parityColumns (fun e => lam (s e)))ᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.transpose_mul,
        Matrix.transpose_conjTranspose,Matrix.conjTranspose_transpose,Matrix.mul_assoc]
    _ = _ := by rw [pairColumns_gram]; simp

theorem coherentComplement_charpoly (s : Equiv.Perm (Fin 3)) (lam : Fin 3 → Fin 3 → ℂ)
    (hn : ∀ e, ∑ i,star (lam e i)*lam e i=1) :
    (regionalReduction (coherentComplement s) lam).charpoly=Polynomial.X^78*
      ∏ h, (Polynomial.X-Polynomial.C (pairGramWeight (fun e => lam (s e)) h)) := by
  rw [coherentComplement_reduction,charpoly_encoding _ (parityColumns_isometry _ (hn (s 2))),
    Matrix.charpoly_diagonal]
  rfl

def pairPermutation : Fin 3 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _,Equiv.swap 1 2,(Equiv.swap 0 1).trans (Equiv.swap 0 2)]

def coherentMask : Fin 3 → Finset (Fin 8) := ![{0,1,4,5},{0,2,4,6},{1,2,5,6}]

def leftTerminal (i : Fin 3) : Fin 8 := ⟨i.val,by omega⟩
def rightTerminal (i : Fin 3) : Fin 8 := ⟨4+i.val,by omega⟩

theorem coherent_physical_projections (j : Fin 3) (b : HalfBoundary × HalfBoundary) :
    ((coherentRegion (pairPermutation j)) b).1=
      ((physicalCoordinates b (leftTerminal ((pairPermutation j) 0)),
        physicalCoordinates b (leftTerminal ((pairPermutation j) 1))),
       (physicalCoordinates b (rightTerminal ((pairPermutation j) 0)),
        physicalCoordinates b (rightTerminal ((pairPermutation j) 1)))) := by
  fin_cases j <;> rfl

theorem coherentComplement_physical_projections (j : Fin 3) (b : HalfBoundary × HalfBoundary) :
    ((coherentComplement (pairPermutation j)) b).1=
      ((physicalCoordinates b (leftTerminal ((pairPermutation j) 2)),physicalCoordinates b 3),
       (physicalCoordinates b (rightTerminal ((pairPermutation j) 2)),physicalCoordinates b 7)) := by
  fin_cases j <;> rfl

theorem coherentMask_eq (j : Fin 3) : coherentMask j=
    {leftTerminal ((pairPermutation j) 0),leftTerminal ((pairPermutation j) 1),
      rightTerminal ((pairPermutation j) 0),rightTerminal ((pairPermutation j) 1)} := by
  fin_cases j <;> decide

theorem coherentMask_complement (j : Fin 3) : (coherentMask j)ᶜ=
    {leftTerminal ((pairPermutation j) 2),3,rightTerminal ((pairPermutation j) 2),7} := by
  ext i
  fin_cases j <;> fin_cases i <;> decide

def sixCoherentRegion (j : Fin 3) (opposite : Bool) :
    (HalfBoundary × HalfBoundary) ≃ PairCopy × PairCopy :=
  if opposite then coherentComplement (pairPermutation j) else coherentRegion (pairPermutation j)

def sixCoherentTerminals (j : Fin 3) (opposite : Bool) : Finset (Fin 8) :=
  if opposite then (coherentMask j)ᶜ else coherentMask j

theorem sixCoherent_mask_values :
    (Finset.univ.image (fun p : Fin 3 × Bool =>
      ∑ i∈sixCoherentTerminals p.1 p.2,2^i.val))={51,85,102,153,170,204} := by
  decide

end SixBirdsQGGR.Q5
