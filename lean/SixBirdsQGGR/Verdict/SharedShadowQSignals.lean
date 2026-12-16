import SixBirdsQGGR.Verdict.SharedShadowQCertificate

/-! The three literal positive headline observations on the same admitted
quantum-shadow model. Both temporal branches and the native spectrum are exact. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1600
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.SharedShadowQSignals
open ConcreteSemantics Mediation Process SharedShadowQNative
open SharedShadowQCertificate (controlVector point_control_matrix)

theorem actual_force_signal : forceSignal model = 1 :=
  PositivePackage.Physics.actual_force_signal

private def nativePopulation (i : M) : ℂ :=
  if i = 0 then 400/841 else if i = 2 then 441/841 else 0

private theorem point_pinched : pinching order pointMediator.matrix = Matrix.diagonal nativePopulation := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Sbtq.recordPinch, order, layout, finProdFinEquiv, Fin.divNat, Fin.modNat, Fin.ext_iff,
      pointMediator, pointVector, nativePopulation, Density.pure,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

private theorem encoded_entry (a b : Process.Qubit) (i : M) :
    encodedBasis (a,b) i = if b+a=bus i then H a (order i) else 0 := by
  change (matterPermutation.permMatrix ℂ * (H ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)))
    (a,b) (layout i) = _
  rw [PEquiv.toMatrix_mul_apply, Equiv.toPEquiv_apply]
  simp [matterPermutation, matterFlip, Matrix.kroneckerMap_apply, Matrix.one_apply, order, bus, mul_ite]

def bellMixture : CMatrix Classification.Path Classification.Path := fun a b =>
  if a.1=a.2 ∧ b.1=b.2 then
    if a.1=b.1 then 1/2 else -(41/1682)
  else 0

set_option maxHeartbeats 900000 in
theorem actual_native_bell_mixture :
    (FrozenCarrier.nativeOutput core rawPoint).marginalRight.matrix = bellMixture := by
  change partialTraceRight (FrozenCarrier.nativeOutput core rawPoint).matrix = _
  rw [actual_native_marginal rawPoint rfl]
  change encodedBasis * pinching order pointMediator.matrix * encodedBasisᴴ = _
  rw [point_pinched]
  have order0 : order (0 : M) = 0 := by decide
  have order2 : order (2 : M) = 1 := by decide
  have bus0 : bus (0 : M) = 0 := by decide
  have bus2 : bus (2 : M) = 0 := by decide
  have one_one : (1 : Process.Qubit) + 1 = 0 := by decide
  have p0 : nativePopulation 0 = 400/841 := rfl
  have p1 : nativePopulation 1 = 0 := rfl
  have p2 : nativePopulation 2 = 441/841 := rfl
  have p3 : nativePopulation 3 = 0 := rfl
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Fin.sum_univ_four,
    p0, p1, p2, p3, mul_zero, zero_mul, add_zero]
  simp only [encoded_entry, order0, order2, bus0, bus2]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [one_one, bellMixture, P2574.hadamard, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im] <;>
    nlinarith [P2574.hadamardCoefficient_sq]

private def diagonalizer : CMatrix Classification.Path Classification.Path := fun a b =>
  if a.1 ≠ a.2 ∧ b.1 ≠ b.2 then H a.1 b.1 else if a=b then 1 else 0

private def ptEigenvalues (i : Classification.Path) : ℝ :=
  if i.1=i.2 then 1/2 else if i.1=0 then -(41/1682) else 41/1682

private theorem diagonalizer_valid : IsEncoding diagonalizer := by
  change diagonalizerᴴ * diagonalizer = 1
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [diagonalizer, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, P2574.hadamard, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [P2574.hadamardCoefficient_sq]

private theorem pt_diagonalized :
    Classification.partialTranspose bellMixture =
      diagonalizer * Matrix.diagonal (fun i => (ptEigenvalues i : ℂ)) * diagonalizerᴴ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [Classification.partialTranspose, bellMixture, diagonalizer, ptEigenvalues, Matrix.mul_diagonal,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      P2574.hadamard, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;>
    nlinarith [P2574.hadamardCoefficient_sq]

theorem actual_entanglement_signal : entanglementSignal model = 41/1682 := by
  change negativity (Classification.partialTranspose
    (FrozenCarrier.nativeOutput core rawPoint).marginalRight.matrix) = _
  rw [actual_native_bell_mixture]
  let A := Classification.partialTranspose bellMixture
  have hm : A.IsHermitian := by
    change Aᴴ = A
    rw [show A = _ from pt_diagonalized, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    have real_diag : (star (fun i => (ptEigenvalues i : ℂ))) = fun i => (ptEigenvalues i : ℂ) := by
      funext i
      simp [Pi.star_apply]
    rw [real_diag, Matrix.mul_assoc]
  have ht : Matrix.trace A = 1 := by
    norm_num [A, Matrix.trace, Classification.partialTranspose, bellMixture,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hc : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (ptEigenvalues i : ℂ)) := by
    rw [show A = _ from pt_diagonalized, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      show diagonalizerᴴ * diagonalizer = 1 from diagonalizer_valid, Matrix.one_mul, Matrix.charpoly_diagonal]
  rw [negativity_of_charpoly A hm ht ptEigenvalues hc]
  norm_num [ptEigenvalues, Fintype.sum_prod_type, Fin.sum_univ_two]

private def temporalInput (x : Process.Qubit × Classification.Path) : ℂ :=
  if x.2=(0,0) then controlVector x.1 else 0

private def temporalOutput (x : Process.Qubit × Classification.Path) : ℂ :=
  if x.2=(x.1,x.1) then controlVector x.1 else 0

theorem actual_temporal_density :
    (temporalDensity model model.point).matrix =
      Matrix.vecMulVec temporalOutput (star temporalOutput) := by
  change temporalMatrix * ((FrozenCarrier.orderControl core rawPoint).matrix ⊗ₖ matter.matrix) *
    temporalMatrixᴴ = _
  have hin : (FrozenCarrier.orderControl core rawPoint).matrix ⊗ₖ matter.matrix =
      Matrix.vecMulVec temporalInput (star temporalInput) := by
    rw [point_control_matrix]
    ext ⟨c,x⟩ ⟨d,y⟩
    by_cases hx : x=(0,0) <;> by_cases hy : y=(0,0) <;>
      simp [matter, Density.basis_matrix, Matrix.kroneckerMap_apply,
        Matrix.vecMulVec_apply, temporalInput, hx, hy, eq_comm]
  have hout : temporalMatrix *ᵥ temporalInput = temporalOutput := by
    funext ⟨c,a,b⟩
    fin_cases c <;> fin_cases a <;> fin_cases b <;>
      norm_num [temporalMatrix, ControlledSchur.controlled, Matrix.mulVec, dotProduct,
        timeBranch, Classification.pauliX, Classification.pauliZ, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, temporalInput, temporalOutput]
  rw [hin, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose]
  simp only [star_star,hout]

def selectedBranch (z : Process.Qubit) : CMatrix Classification.Path Classification.Path := fun a b =>
  if a.1=a.2 ∧ b.1=b.2 then
    if a.1=0 ∧ b.1=0 then 200/841
    else if a.1=1 ∧ b.1=1 then 441/1682
    else if z=0 then 210/841 else -(210/841)
  else 0

set_option maxHeartbeats 900000 in
theorem actual_temporal_selection (z : Process.Qubit) :
    temporalSelected model model.point z = selectedBranch z := by
  unfold temporalSelected
  rw [actual_temporal_density]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases z <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [TemporalTest.orderProjector, Classification.plusDensity, selectedBranch,
      temporalOutput, controlVector, partialTraceRight, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Equiv.prodComm_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      map_ofNat, map_div₀, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

theorem actual_bell_mass (z : Process.Qubit) : bellMass model model.point z = 1/2 := by
  change (Matrix.trace (temporalSelected model model.point z)).re = _
  rw [actual_temporal_selection]
  fin_cases z <;> norm_num [selectedBranch, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem actual_bell_score (z : Process.Qubit) : bellScore model model.point z =
    if z = 0 then -1681*Real.sqrt 2/841 else -Real.sqrt 2/841 := by
  change (Matrix.trace (TemporalTest.chshOperator * temporalSelected model model.point z)).re /
    bellMass model model.point z = _
  rw [actual_temporal_selection,actual_bell_mass,OriginalTOPlusCore.chsh_operator]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases z <;>
    norm_num [selectedBranch, TemporalTest.y, TemporalTest.z, Classification.pauliZ,
      Matrix.trace, Matrix.mul_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  all_goals field_simp
  all_goals nlinarith [hs]

end SixBirdsQGGR.Verdict.SharedShadowQSignals
