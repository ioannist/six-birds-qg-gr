import SixBirdsQGGR.Operational.L0.OriginalRows

/-! Exact original L0 readout controls on the same calibrated target and
native scalar data. Direct Y is an explicitly supplied alternative complete
identity-lab readout, not part of the successful original ZX/context alphabet. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.Operational.History.OriginalReadoutControls
open Process Wiring

def coords (s : Data) : Fin 3 → ℝ := ![blochX s,blochY s,blochZ s]
def zJacobian : Matrix (Fin 1) (Fin 3) ℝ := ![![0,0,1/2]]
def zxJacobian : Matrix (Fin 2) (Fin 3) ℝ := !![0,0,1/2;1/2,0,0]
def zRight : Matrix (Fin 3) (Fin 1) ℝ := ![![0],![0],![2]]
def zxRight : Matrix (Fin 3) (Fin 2) ℝ := !![0,2;0,0;2,0]

theorem z_affine_return (s : Data) (hn : History.Normalized s) :
    zReadout s = 1/2 + (zJacobian *ᵥ coords s) 0 := by
  rw [(canonical_bloch_readouts s hn).1]
  simp [zJacobian,coords,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem zx_affine_return (s : Data) (hn : History.Normalized s) (i : Fin 2) :
    ![zReadout s,xReadout s] i = 1/2 + (zxJacobian *ᵥ coords s) i := by
  obtain ⟨hz,hx,_⟩ := canonical_bloch_readouts s hn
  fin_cases i <;> simp [zxJacobian,coords,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hz,hx] <;> ring

theorem rank_of_right_inverse {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : A*B=1) : A.rank=m := by
  apply le_antisymm A.rank_le_height
  have hl := Matrix.rank_mul_le_left A B
  simpa only [h,Matrix.rank_one,Fintype.card_fin] using hl

theorem z_rank_one : zJacobian.rank = 1 := by
  apply rank_of_right_inverse zJacobian zRight
  ext i j
  fin_cases i
  fin_cases j
  norm_num [zJacobian,zRight,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem zx_rank_two : zxJacobian.rank = 2 := by
  apply rank_of_right_inverse zxJacobian zxRight
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [zxJacobian,zxRight,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem contextual_rank_three : canonicalJacobian.rank = 3 := by
  have hu : IsUnit canonicalJacobian := (canonicalJacobian.isUnit_iff_isUnit_det).mpr (by
    rw [canonical_jacobian_det]
    norm_num)
  simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit canonicalJacobian hu

/-- Direct alternative Y outcome at identity laboratories, from the original
scalar response rule and its explicit complementary report. -/
def yAmplitude (o i : Qubit) : ℂ := if i=0 then 1 else if o=0 then -Complex.I else Complex.I

def yProbability (s : Data) (o : Qubit) : ℝ := response s (yAmplitude o)
def yReadout (s : Data) : ℝ := yProbability s 0

def yVector (o i : Qubit) : ℂ := star (yAmplitude o i)
def yEffect (o : Qubit) : CMatrix Qubit Qubit :=
  (1/2 : ℝ) • Matrix.vecMulVec (yVector o) (star (yVector o))

theorem y_effect_positive (o : Qubit) : (yEffect o).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star (yVector o)).smul (by norm_num)

theorem y_effect_complete : (∑ o : Qubit,yEffect o) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [yEffect,yVector,yAmplitude,Fin.sum_univ_two,Matrix.sum_apply,
      Matrix.vecMulVec,Matrix.one_apply,Complex.real_smul,Complex.ext_iff,Complex.star_def]

theorem y_identity_born_return (s : Data) (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (o : Qubit) :
    (yProbability s o : ℂ) = bornFinal identityChoi identityChoi
      ((1 : CMatrix Qubit Qubit) ⊗ₖ yEffect o) (switch ψ (History.matrix s)) := by
  rw [History.Output.process_output_pairing,History.Output.identity_output,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.trace_kronecker,
    History.Output.target_outer_trace ψ hψ,one_mul]
  fin_cases o <;> apply Complex.ext <;>
    norm_num [yProbability,response,diagonalMass,yEffect,yVector,yAmplitude,
      Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.vecMulVec,History.matrix,
      Fin.sum_univ_two,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.normSq_apply,
      Complex.star_def] <;> ring

theorem y_complete_native (s : Data) : (∑ o : Qubit,yProbability s o) = mass s := by
  norm_num [yProbability,response,diagonalMass,yAmplitude,mass,Fin.sum_univ_two,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem y_positive_native (s : Data) (hs : Positive s) (o : Qubit) : 0 ≤ yProbability s o := by
  have h : 0 ≤ (yProbability s o : ℂ) := by
    rw [yProbability,response_quadratic]
    exact mul_nonneg (by norm_num [Complex.nonneg_iff]) (((positive_iff_matrix s).mp hs).dotProduct_mulVec_nonneg _)
  exact (Complex.nonneg_iff.mp h).1

theorem y_readout (s : Data) : yReadout s = mass s/2-s.2.im := by
  simp [yReadout,yProbability,response,diagonalMass,yAmplitude,mass,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem context_xy_average (s : Data) : contextReadout s = (xReadout s+yReadout s)/2 := by
  rw [context_readout,x_readout,y_readout]
  ring

def zxyJacobian : Matrix (Fin 3) (Fin 3) ℝ := !![0,0,1/2;1/2,0,0;0,1/2,0]

theorem zxy_affine_return (s : Data) (hn : History.Normalized s) (i : Fin 3) :
    ![zReadout s,xReadout s,yReadout s] i = 1/2+(zxyJacobian *ᵥ coords s) i := by
  obtain ⟨hz,hx,_⟩ := canonical_bloch_readouts s hn
  have hy : yReadout s = 1/2+blochY s/2 := by rw [y_readout,show mass s=1 from hn,blochY];ring
  fin_cases i <;> simp [zxyJacobian,coords,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hz,hx,hy] <;> ring

theorem zxy_det : zxyJacobian.det = 1/8 := by norm_num [zxyJacobian,Matrix.det_fin_three,Matrix.cons_val_two]

theorem direct_zxy_rank_three : zxyJacobian.rank = 3 := by
  have hu : IsUnit zxyJacobian := (zxyJacobian.isUnit_iff_isUnit_det).mpr (by rw [zxy_det];norm_num)
  simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit zxyJacobian hu

theorem direct_zxy_faithful (s t : Data) (hs : History.Normalized s) (ht : History.Normalized t)
    (hz : zReadout s=zReadout t) (hx : xReadout s=xReadout t) (hy : yReadout s=yReadout t) : s=t := by
  apply tomography_faithful s t hs ht hz hx
  rw [context_xy_average,context_xy_average,hx,hy]

/-- Concrete nonidentity commuting trusted words: both laboratories use flip.
The calibrated source remains the required |0⟩ target and all native s remain. -/
theorem commuting_flip_symbol_return (s : Data) (z : Reading) (o : Qubit) :
    Protocols.probability s WitnessModel.target [.flip] [.flip] (0,()) (0,()) .discard 0 z o =
      Wiring.probability s WitnessModel.target (singleChoi 1) (singleChoi 1) 1 z o := by
  unfold Protocols.probability Protocols.response
  simp only [TrustedLab.singleton_choi,TrustedLab.flip_choi,Protocols.targetEffect,if_pos rfl]
  change Wiring.probability s WitnessModel.target (singleChoi FilterControl.flip) (singleChoi FilterControl.flip) 1 z o = _
  exact commuting_reading_return s WitnessModel.target WitnessModel.target_normalized
    FilterControl.flip FilterControl.flip FilterControl.flip_complete FilterControl.flip_complete rfl z o

end SixBirdsQGGR.Operational.History.OriginalReadoutControls
