import SixBirdsQGGR.Entropy.Rectangular

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Conjugation by a rectangular isometry is a nonunital star-algebra hom. -/
def encodingNonUnitalHom (V : CMatrix κ ι) (hV : IsEncoding V) :
    CMatrix ι ι →⋆ₙₐ[ℂ] CMatrix κ κ where
  toFun A := V*A*Vᴴ
  map_zero' := by simp
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_mul' A B := by
    symm
    calc
      (V*A*Vᴴ)*(V*B*Vᴴ)=V*A*(Vᴴ*V)*B*Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V*(A*B)*Vᴴ := by rw [hV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  map_smul' z A := by simp only [Matrix.mul_smul, Matrix.smul_mul, MonoidHom.id_apply]
  map_star' A := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem encodingNonUnitalHom_continuous (V : CMatrix κ ι) (hV : IsEncoding V) :
    Continuous (encodingNonUnitalHom V hV) := by
  change Continuous (fun A : CMatrix ι ι => V*A*Vᴴ)
  fun_prop

theorem finite_quasispectrum_hermitian (A : CMatrix ι ι) (hA : A.IsHermitian) :
    (quasispectrum ℝ A).Finite := by
  rw [quasispectrum_eq_spectrum_union_zero, hA.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range _).union (Set.finite_singleton _)

/-- Finite spectral calculus transports through an actual rectangular isometry
when its scalar function sends the added zero eigenspace to zero. -/
theorem cfc_isometry_of_zero (V : CMatrix κ ι) (hV : IsEncoding V)
    (A : CMatrix ι ι) (hA : A.IsHermitian) (f : ℝ → ℝ) (hf0 : f 0=0) :
    cfc f (V*A*Vᴴ)=V*cfc f A*Vᴴ := by
  let φ := encodingNonUnitalHom V hV
  have hB : (φ A).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose V hA
  have hf : ContinuousOn f (quasispectrum ℝ A) := (finite_quasispectrum_hermitian A hA).continuousOn f
  have hfB : ContinuousOn f (quasispectrum ℝ (φ A)) :=
    (finite_quasispectrum_hermitian (φ A) hB).continuousOn f
  have he := φ.map_cfcₙ f A hf hf0 (encodingNonUnitalHom_continuous V hV) hA hB
  rw [cfcₙ_eq_cfc hf hf0, cfcₙ_eq_cfc hfB hf0] at he
  exact he.symm

/-- Spectral logarithm with value zero on the kernel. For PSD matrices its
restriction to the positive support is the ordinary real logarithm. -/
def supportedLog (A : CMatrix ι ι) : CMatrix ι ι := cfc Real.log A

theorem supportedLog_spectral (A : CMatrix ι ι) (hA : A.IsHermitian) :
    supportedLog A=hA.eigenvectorUnitary*
      Matrix.diagonal (fun i => (Real.log (hA.eigenvalues i) : ℂ))*
        (hA.eigenvectorUnitary : CMatrix ι ι)ᴴ := by
  rw [supportedLog, hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Function.comp_def] <;> rfl

theorem supportedLog_isometry (V : CMatrix κ ι) (hV : IsEncoding V)
    (A : CMatrix ι ι) (hA : A.IsHermitian) :
    supportedLog (V*A*Vᴴ)=V*supportedLog A*Vᴴ :=
  cfc_isometry_of_zero V hV A hA Real.log Real.log_zero

theorem supportedLog_hermitian (A : CMatrix ι ι) (hA : A.IsHermitian) :
    (supportedLog A).IsHermitian := by
  rw [supportedLog_spectral A hA]
  apply Matrix.isHermitian_mul_mul_conjTranspose
  simp [Matrix.IsHermitian, Complex.star_def]

theorem supportedLog_charpoly (A : CMatrix ι ι) (hA : A.IsHermitian) :
    (supportedLog A).charpoly=∏ i,
      (Polynomial.X-Polynomial.C (Real.log (hA.eigenvalues i) : ℂ)) :=
  hA.charpoly_cfc_eq Real.log

theorem posDef_eigenvalues_positive (A : CMatrix ι ι) (hA : A.PosDef) (i : ι) :
    0 < hA.1.eigenvalues i := by
  have hd := hA
  rw [hA.1.spectral_theorem, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe (U := hA.1.eigenvectorUnitary)), Matrix.posDef_diagonal_iff] at hd
  exact Complex.zero_lt_real.mp (hd i)

theorem posSemidef_support_eigenvalue_positive (A : CMatrix ι ι) (hA : A.PosSemidef)
    (i : ι) (hi : hA.1.eigenvalues i ≠ 0) : 0 < hA.1.eigenvalues i :=
  lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm hi)

theorem supportedLog_eigenvector (A : CMatrix ι ι) (hA : A.IsHermitian) (i : ι) :
    supportedLog A *ᵥ ⇑(hA.eigenvectorBasis i)=
      (Real.log (hA.eigenvalues i) : ℂ) • ⇑(hA.eigenvectorBasis i) := by
  rw [supportedLog_spectral A hA]
  simp only [← Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose,
    hA.star_eigenvectorUnitary_mulVec, Matrix.diagonal_mulVec_single,
    Matrix.mulVec_smul, hA.eigenvectorUnitary_mulVec]
  rw [show (Pi.single i ((Real.log (hA.eigenvalues i) : ℂ)*1) : ι → ℂ)=
    (Real.log (hA.eigenvalues i) : ℂ) • (Pi.single i (1 : ℂ) : ι → ℂ) by
      ext j; by_cases h : j=i <;> simp [Pi.single_apply,h,eq_comm]]
  rw [Matrix.mulVec_smul, hA.eigenvectorUnitary_mulVec]

theorem supportedLog_zero_eigenvector (A : CMatrix ι ι) (hA : A.IsHermitian)
    (i : ι) (hi : hA.eigenvalues i=0) :
    supportedLog A *ᵥ ⇑(hA.eigenvectorBasis i)=0 := by
  rw [supportedLog_eigenvector A hA i, hi, Real.log_zero, Complex.ofReal_zero, zero_smul]

/-- Zero on the whole kernel, not just on a chosen list of zero eigenvectors. -/
theorem supportedLog_kernel (A : CMatrix ι ι) (hA : A.IsHermitian)
    (v : ι → ℂ) (hv : A *ᵥ v=0) : supportedLog A *ᵥ v=0 := by
  let U : CMatrix ι ι := hA.eigenvectorUnitary
  let w : ι → ℂ := Uᴴ *ᵥ v
  have hU : Uᴴ*U=1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hd : Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ w=0 := by
    have he := congrArg (fun z : ι → ℂ => Uᴴ *ᵥ z) hv
    rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply] at he
    change Uᴴ *ᵥ ((U*Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))*Uᴴ) *ᵥ v)=_ at he
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.mulVec_zero] at he
    simpa only [w, Matrix.mulVec_mulVec] using he
  have hlog : Matrix.diagonal (fun i => (Real.log (hA.eigenvalues i) : ℂ)) *ᵥ w=0 := by
    ext i
    have hi := congrFun hd i
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply] at hi ⊢
    by_cases hz : hA.eigenvalues i=0
    · simp [hz]
    · have hw : w i=0 := hi.resolve_left hz
      simp [hw]
  rw [supportedLog_spectral A hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change U *ᵥ (Matrix.diagonal (fun i => (Real.log (hA.eigenvalues i) : ℂ)) *ᵥ w)=0
  rw [hlog, Matrix.mulVec_zero]

/-- On a fixed positive support the logarithm is the genuine inverse of exp. -/
theorem supportedLog_exp_posDef (A : CMatrix ι ι) (hA : A.PosDef) :
    cfc Real.exp (supportedLog A)=A := by
  have hf : ContinuousOn Real.log (spectrum ℝ A) := by
    rw [hA.1.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  rw [supportedLog, ← cfc_comp Real.exp Real.log A (show IsSelfAdjoint A from hA.1) Real.continuous_exp.continuousOn hf]
  calc
    cfc (Real.exp ∘ Real.log) A=cfc (id : ℝ → ℝ) A := by
      apply cfc_congr
      intro x hx
      rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i,rfl⟩ := hx
      exact Real.exp_log (posDef_eigenvalues_positive A hA i)
    _ = A := cfc_id ℝ A (show IsSelfAdjoint A from hA.1)

/-- The intrinsic entropy equals the ordinary trace pairing with minus the
supported logarithm, including the zero-eigenvalue convention. -/
theorem vonNeumannEntropy_supportedLog (A : CMatrix ι ι) (hA : A.IsHermitian) :
    vonNeumannEntropy A= -(Matrix.trace (A*supportedLog A)).re := by
  have hf : ContinuousOn (fun x : ℝ => x) (spectrum ℝ A) := continuous_id.continuousOn
  have hg : ContinuousOn Real.log (spectrum ℝ A) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  rw [vonNeumannEntropy, cfc_mul _ _ A hf hg, cfc_id' ℝ A (show IsSelfAdjoint A from hA)]
  rfl

end SixBirdsQGGR
