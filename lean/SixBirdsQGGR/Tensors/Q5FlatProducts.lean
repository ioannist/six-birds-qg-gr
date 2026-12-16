import SixBirdsQGGR.Tensors.Q5TerminalEdges

/-! Exact normalization of every original terminal-cut bond product. The
normalizing square is the dimension of the full physical cut carrier. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.FiniteTensor
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {I J : E → Type*} [∀ e,Fintype (I e)] [∀ e,Fintype (J e)]

theorem matrix_real_smul (r : E → ℝ) (A : ∀ e,CMatrix (I e) (J e)) :
    matrix (fun e => r e • A e)=(∏ e,r e) • matrix A := by
  ext a b
  simp only [matrix,Matrix.smul_apply,Complex.real_smul,Finset.prod_mul_distrib,Complex.ofReal_prod]

end SixBirdsQGGR.FiniteTensor
namespace SixBirdsQGGR.Q5

def cutScale (T : Finset (Fin 8)) : ℝ := (Real.sqrt 3)^T.card

theorem cutScale_pos (T : Finset (Fin 8)) : 0 < cutScale T :=
  pow_pos (Real.sqrt_pos.mpr (by norm_num)) _

theorem cutScale_sq (T : Finset (Fin 8)) : cutScale T^2=(3 : ℝ)^T.card := by
  have hp : ((Real.sqrt (3 : ℝ))^T.card)^2=((Real.sqrt 3)^2)^T.card := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [cutScale,hp,Real.sq_sqrt (by norm_num)]

theorem boundaryCutBond_eq (T : Finset (Fin 8)) (t : ℝ) :
    boundaryCutBond T t=(cutScale T)⁻¹ • (1 : CMatrix (MaskCoordinates T) (MaskCoordinates T)) := by
  unfold boundaryCutBond
  simp_rw [boundaryEdge_bond]
  change FiniteTensor.matrix (fun _ : MaskIndex T => (Real.sqrt 3)⁻¹ • (1 : CMatrix (Fin 3) (Fin 3)))=_
  rw [FiniteTensor.matrix_real_smul,FiniteTensor.matrix_one]
  simp [cutScale,inv_pow]

theorem cutScale_complement_product (T : Finset (Fin 8)) : cutScale T*cutScale Tᶜ=81 := by
  have hc : T.card+Tᶜ.card=8 := by
    have he := Finset.card_add_card_compl T
    simpa using he
  rw [cutScale,cutScale,← pow_add,hc]
  calc
    (Real.sqrt (3 : ℝ))^8=((Real.sqrt 3)^2)^4 := by ring
    _ = 81 := by rw [Real.sq_sqrt (by norm_num)]; norm_num

theorem complement_transfer_scale (T : Finset (Fin 8)) : (cutScale Tᶜ)⁻¹*81=cutScale T := by
  rw [← cutScale_complement_product T]
  field_simp [ne_of_gt (cutScale_pos Tᶜ)]

end SixBirdsQGGR.Q5
