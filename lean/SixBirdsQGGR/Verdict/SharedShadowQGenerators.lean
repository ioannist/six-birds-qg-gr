import SixBirdsQGGR.Verdict.SharedShadowQNative

/-! A single projection exponential checks the Hamiltonian law for every
non-product letter of the actual shared-mediator witness. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1200
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.SharedShadowQGenerators
open ConcreteSemantics Mediation Process SharedShadowQNative

private theorem projection_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : CMatrix ι ι) (hP : P * P = P) (n : ℕ) : P ^ (n+1) = P := by
  induction n with
  | zero => exact pow_one P
  | succ n ih => rw [pow_succ, ih, hP]

open scoped Matrix.Norms.Operator in
private theorem exp_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : CMatrix ι ι) (hP : P * P = P) (z : ℂ) :
    NormedSpace.exp (z • P) = 1 + (NormedSpace.exp z - 1) • P := by
  let f : ℕ → ℂ := fun n => (Nat.factorial n : ℂ)⁻¹ • z ^ n
  let g : ℕ → CMatrix ι ι := fun n => (Nat.factorial n : ℂ)⁻¹ • (z • P) ^ n
  have scalarSummable : Summable f := NormedSpace.expSeries_summable' z
  have matrixSummable : Summable g := NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • P)
  have hg (n : ℕ) : g (n+1) = f (n+1) • P := by
    unfold f g
    rw [smul_pow, projection_power P hP, smul_smul]
    rfl
  have splitG := matrixSummable.sum_add_tsum_nat_add 1
  have splitF := scalarSummable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at splitG splitF
  have fg : g 0 = 1 := by simp [g]
  have ff : f 0 = 1 := by simp [f]
  rw [fg] at splitG
  rw [ff] at splitF
  have st : Summable (fun n => f (n+1)) := (summable_nat_add_iff 1).2 scalarSummable
  have splitTail : (∑' n, f (n+1)) = (∑' n, f n) - 1 :=
    eq_sub_of_add_eq (by simpa only [add_comm] using splitF)
  simp only [NormedSpace.exp_eq_tsum ℂ]
  change (∑' n, g n) = 1 + ((∑' n, f n)-1) • P
  rw [← splitG]
  simp_rw [hg]
  rw [st.tsum_smul_const P, splitTail]

private theorem hermitian_of_involution_permutation (p : Equiv.Perm L)
    (h : p⁻¹ = p) : (p.permMatrix ℂ)ᴴ = p.permMatrix ℂ := by
  rw [Matrix.conjTranspose_permMatrix, h]

private theorem flip_hermitian : (flipPermutation.permMatrix ℂ)ᴴ = flipPermutation.permMatrix ℂ := by
  apply hermitian_of_involution_permutation
  apply Equiv.ext
  intro i
  rfl

private theorem swap_hermitian : (swapPermutation.permMatrix ℂ)ᴴ = swapPermutation.permMatrix ℂ := by
  apply hermitian_of_involution_permutation
  apply Equiv.ext
  intro i
  rfl

private theorem hermitian_copies : ∀ c : Process.Qubit, (copyBranch c)ᴴ = copyBranch c := by
  intro c
  unfold copyBranch
  split_ifs
  · exact Matrix.conjTranspose_one
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Classification.pauliZ, Matrix.conjTranspose_apply]

private theorem hermitian_temporal : ∀ c : Process.Qubit, (timeBranch c)ᴴ = timeBranch c := by
  intro c
  unfold timeBranch
  split_ifs
  · have h : copyBranch (1 : Process.Qubit) = Z := rfl
    rw [← h]
    exact hermitian_copies 1
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Classification.pauliX, Matrix.conjTranspose_apply]

private theorem local_hermitian (V : M → CMatrix Process.Qubit Process.Qubit)
    (h : ∀ j, (V j)ᴴ = V j) : (localControlled V)ᴴ = localControlled V := by
  unfold localControlled
  rw [Matrix.conjTranspose_submatrix, ControlledSchur.controlled_adjoint]
  rw [show (fun j => (V j)ᴴ) = V from funext h]

private theorem operation_hermitian (i : Fin 6) (hi : i ≠ 0) :
    (operation i)ᴴ = operation i := by
  unfold operation
  simp only [if_neg hi]
  split_ifs
  · exact local_hermitian _ (fun g => hermitian_copies (order g))
  · exact flip_hermitian
  · exact swap_hermitian
  · exact local_hermitian _ (fun g => hermitian_temporal (order g))

private theorem projection_of_operation (i : Fin 6) (hi : i ≠ 0) :
    let G := (1/2 : ℂ) • (1 - operation i)
    G * G = G := by
  dsimp only
  have hs : operation i * operation i = 1 := by
    have h : (operation i)ᴴ * operation i = 1 := alphabet.unitary i
    simpa only [operation_hermitian i hi] using h
  rw [smul_mul_smul_comm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hs]
  module

private theorem exponential_letter (i : Fin 6) (hi : i ≠ 0) :
    NormedSpace.exp ((-Complex.I * (Real.pi : ℂ)) • ((1/2 : ℂ) • (1-operation i))) =
      operation i := by
  rw [exp_projection _ (projection_of_operation i hi)]
  rw [show NormedSpace.exp (-Complex.I * (Real.pi : ℂ)) = -1 by
    rw [← Complex.exp_eq_exp_ℂ, show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num]
  module

private theorem product_letter_zero : operation 0 = H ⊗ₖ (1 : CMatrix M M) := by
  ext ⟨a,g⟩ ⟨b,h⟩
  change (if g=h then H a b else 0) = _
  by_cases he : g=h <;> simp [Matrix.kroneckerMap_apply, he]

/-- The declared fixed-coupling source generates all six actual native
letters over their original durations. -/
theorem actual_generator_law : GeneratorLaw model := by
  intro i
  change Fin 6 at i
  by_cases hi : i = 0
  · subst i
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (0 : CMatrix L L).IsHermitian
      exact Matrix.isHermitian_zero
    · change (0 : ℝ) ≤ 0
      exact le_rfl
    · intro h
      change false = true at h
      cases h
    · intro _
      exact ⟨H,1,SixBirdsQGGR.P2574.hadamard_valid,by simp [IsEncoding],product_letter_zero⟩
  · have flag : model.gravityCode i = true := decide_eq_true hi
    have time : model.duration i = Real.pi := if_neg hi
    have generator :
        model.generator i = (1/2 : ℂ) • ((1 : CMatrix L L) - operation i) := if_neg hi
    refine ⟨?_, by rw [time]; exact Real.pi_pos.le, ?_, ?_⟩
    · rw [generator]
      change ((1/2 : ℂ) • (1 - operation i))ᴴ = (1/2 : ℂ) • (1 - operation i)
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        operation_hermitian i hi]
      norm_num
    · intro _
      change operation i = _
      rw [time, generator]
      have coupling : model.force.coupling = 1 := rfl
      rw [coupling]
      simpa only [Complex.ofReal_one, one_mul] using (exponential_letter i hi).symm
    · intro hf
      rw [flag] at hf
      cases hf

end SixBirdsQGGR.Verdict.SharedShadowQGenerators
