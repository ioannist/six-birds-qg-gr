import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Final

/-! Sum-level odd-source constraints for the all-large G16 branch. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ShadowSum

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3G16Close HeadlineShadowGQuantumB2R3G16Uncond
open HeadlineShadowGQuantumB2R3G16CloseAll HeadlineShadowGQuantumB2R3G16Master
open HeadlineShadowGQuantumB2R3G16Complete HeadlineShadowGQuantumB2R3G16Final

open private g16_label_has_neighbor offdiag_of_phase_line monomial_pull_entry from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Complete
open private whole_siteA_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private whole_projector_diagonal from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16CloseAll
open private compressedEffect_zero_of_column from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

/-- A single surviving Bob-odd orientation has no nonzero coefficient in
the kernel when the two transverse source amplitudes have unequal norms. -/
theorem r3_g16_odd_orientation_injective (A B z : ℂ)
    (hRank : ‖A‖ ≠ ‖B‖) (hZero : A * z + B * star z = 0) : z = 0 := by
  by_contra hn
  have he : A * z = -(B * star z) := eq_neg_of_add_eq_zero_left hZero
  have hNorm := congrArg (fun w : ℂ => ‖w‖) he
  change ‖A * z‖ = ‖-(B * star z)‖ at hNorm
  rw [norm_mul, norm_neg, norm_mul, Complex.star_def, Complex.norm_conj] at hNorm
  exact hRank (mul_right_cancel₀ (norm_ne_zero_iff.mpr hn) hNorm)

/-- In the packet frame, the two matter contrasts and two population tests
force the real inner product of the odd source coefficients to vanish. -/
theorem r3_g16_internal_odd_shadow_scalar_inconsistent
    (c s C S x y z u v pr pi qr qi : ℝ)
    (hc : c ≠ 0) (hs : s ≠ 0) (hC : C ≠ 0) (hS : S ≠ 0)
    (hCS : c ^ 2 + s ^ 2 = 1)
    (hR : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hU : u ^ 2 + v ^ 2 = 1)
    (hRank : pr * qr + pi * qi ≠ 0)
    (hDiagW : c * pr * y = 0) (hOffW : s * pi * y = 0)
    (hDiagN : pr * (c * x + s * z) = 0)
    (hOffN : qr * (c * z - s * x) = 0)
    (hPop₀ : c * pi * u = 0)
    (hPop₁ : c * pi * (-u * (C ^ 2 - S ^ 2) - 2 * C * S * v) = 0) : False := by
  have hy : y = 0 := by
    by_contra hy
    have hpr : pr = 0 := (mul_eq_zero.mp
      ((mul_eq_zero.mp hDiagW).resolve_right hy)).resolve_left hc
    have hpi : pi = 0 := (mul_eq_zero.mp
      ((mul_eq_zero.mp hOffW).resolve_right hy)).resolve_left hs
    exact hRank (by simp [hpr, hpi])
  have hRe : pr * qr = 0 := by
    by_contra hprqr
    have hpr := fun h : pr = 0 => hprqr (by simp [h])
    have hqr := fun h : qr = 0 => hprqr (by simp [h])
    have hn := (mul_eq_zero.mp hDiagN).resolve_left hpr
    have hm := (mul_eq_zero.mp hOffN).resolve_left hqr
    have hx : x = 0 := by
      linear_combination c * hn - s * hm - x * hCS
    have hz : z = 0 := by
      linear_combination s * hn + c * hm - z * hCS
    simp [hx, hy, hz] at hR
  have hpi : pi ≠ 0 := fun h => hRank (by simp [hRe, h])
  have hu := (mul_eq_zero.mp hPop₀).resolve_left (mul_ne_zero hc hpi)
  have he := (mul_eq_zero.mp hPop₁).resolve_left (mul_ne_zero hc hpi)
  rw [hu] at he
  have hv : v = 0 := by
    have hh : -(2 * C * S) * v = 0 := by linear_combination he
    exact (mul_eq_zero.mp hh).resolve_left
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hC) hS))
  simp [hu, hv] at hU

/-- Two nonaligned coordinate bases of a qubit have only scalar matrices
diagonal in both. The nonalignment test only uses two nonzero entries. -/
theorem r3_g16_diagonal_in_two_color_bases
    (D F : CMatrix Qubit Qubit) (hF : Fᴴ * F = 1)
    (hF₀ : F 0 0 ≠ 0) (hF₁ : F 0 1 ≠ 0)
    (hD : ∀ i j, i ≠ j → D i j = 0)
    (hDiag : (Fᴴ * D * F) 0 1 = 0) :
    D = D 0 0 • (1 : CMatrix Qubit Qubit) := by
  have h01 : D 0 1 = 0 := hD 0 1 (by decide)
  have h10 : D 1 0 = 0 := hD 1 0 (by decide)
  have hOrth := congrFun (congrFun hF 0) 1
  change (Fᴴ * F) 0 1 = (1 : CMatrix Qubit Qubit) 0 1 at hOrth
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at hOrth
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01, h10] at hDiag
  have he : (D 0 0 - D 1 1) * (star (F 0 0) * F 0 1) = 0 := by
    simp only [Complex.star_def]
    linear_combination hDiag - D 1 1 * hOrth
  have hEq : D 0 0 = D 1 1 := sub_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_right (mul_ne_zero (star_ne_zero.mpr hF₀) hF₁))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, h01, h10, hEq]

/-- Two diagonal population blocks force the degeneracy action to turn
the rank-one coordinate outcome into its complement. -/
theorem r3_g16_complement_of_frame_population
    (P Q F E : CMatrix Qubit Qubit)
    (hP : P * Pᴴ = 1) (hQ : Q * Qᴴ = 1) (hF : Fᴴ * F = 1)
    (hF₀ : F 0 0 ≠ 0) (hF₁ : F 0 1 ≠ 0) (hTrace : E.trace = 1)
    (hDiag : ∀ i j, i ≠ j → (Pᴴ * E * P + Qᴴ * E * Q) i j = 0)
    (hDiag' : (Fᴴ * (Pᴴ * E * P + Qᴴ * E * Q) * F) 0 1 = 0) :
    E + (Q * Pᴴ)ᴴ * E * (Q * Pᴴ) = 1 := by
  let A := Pᴴ * E * P + Qᴴ * E * Q
  have hScalar := r3_g16_diagonal_in_two_color_bases A F hF hF₀ hF₁ hDiag hDiag'
  have hTraceConj (M : CMatrix Qubit Qubit) (hM : M * Mᴴ = 1) :
      (Mᴴ * E * M).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hM, Matrix.one_mul, hTrace]
  have hTraceA : A.trace = 2 := by
    dsimp only [A]
    rw [Matrix.trace_add, hTraceConj P hP, hTraceConj Q hQ]
    norm_num
  have hCoeff : A 0 0 = 1 := by
    have ht := congrArg Matrix.trace hScalar
    change A.trace = (A 0 0 • (1 : CMatrix Qubit Qubit)).trace at ht
    norm_num [hTraceA, Matrix.trace_smul, Matrix.trace_one] at ht
    exact ht
  have hA : A = 1 := by simpa [hCoeff] using hScalar
  have hEq : P * A * Pᴴ = 1 := by rw [hA, Matrix.mul_one, hP]
  calc
    _ = P * A * Pᴴ := by
      dsimp only [A]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      have hFirst : P * (Pᴴ * E * P) * Pᴴ = E := by
        calc
          _ = (P * Pᴴ) * E * (P * Pᴴ) := by simp only [Matrix.mul_assoc]
          _ = _ := by simp [hP]
      rw [hFirst]
      simp only [Matrix.mul_assoc]
    _ = 1 := hEq


private def pauliCoordinates (x y z : ℝ) : CMatrix Qubit Qubit :=
  (x : ℂ) • pauliX + (y : ℂ) • pauliY + (z : ℂ) • pauliZ

/-- The diagonal and off-diagonal matter entries on the two packet
contrasts give the four scalar identities of the internal obstruction. -/
theorem r3_g16_internal_odd_matter_coordinates
    (c s x y z : ℝ) (p q : ℂ)
    (hWdiag :
      let L := (c * p) • pauliY + (Complex.I * s * q) • (1 : CMatrix Qubit Qubit)
      (pauliCoordinates x y z * (L + Lᴴ)).trace = 0)
    (hWoff :
      let L := (c * q) • pauliY + (Complex.I * s * p) • (1 : CMatrix Qubit Qubit)
      (pauliCoordinates x y z * (L + Lᴴ) * pauliY).trace = 0)
    (hNdiag :
      let L := p • pauliCoordinates c 0 s
      (pauliCoordinates x y z * (L + Lᴴ)).trace = 0)
    (hNoff :
      let L := q • pauliCoordinates c 0 s
      (pauliCoordinates x y z * (L + Lᴴ) * pauliY).trace = 0) :
    c * p.re * y = 0 ∧ s * p.im * y = 0 ∧
      p.re * (c*x+s*z) = 0 ∧ q.re * (c*z-s*x) = 0 := by
  have hw₀ := congrArg Complex.re hWdiag
  have hw₁ := congrArg Complex.re hWoff
  have hn₀ := congrArg Complex.re hNdiag
  have hn₁ := congrArg Complex.im hNoff
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.one_apply,
    pauliCoordinates, pauliX, pauliY, pauliZ, Matrix.of_apply,
    zero_ne_one, one_ne_zero, if_false] at hw₀ hw₁ hn₀ hn₁
  all_goals norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im] at hw₀ hw₁ hn₀ hn₁
  exact ⟨by linear_combination hw₀ / 4, by linear_combination -hw₁ / 4,
    by linear_combination hn₀ / 4, by linear_combination hn₁ / 4⟩


private def realColorRotation (C S : ℝ) : CMatrix Qubit Qubit :=
  (C : ℂ) • (1 : CMatrix Qubit Qubit) + (Complex.I * S) • pauliY

/-- The two native populations test both coordinates left after the
matter constraints have made the Bloch vector perpendicular to Y. -/
theorem r3_g16_internal_odd_population_coordinates
    (c s C S u v : ℝ) (p q : ℂ)
    (hPop₀ :
      let N := ((c * p) • pauliCoordinates u 0 v +
        (Complex.I * s * q) • (1 : CMatrix Qubit Qubit)) * pauliY
      (N + Nᴴ) 0 0 = 0)
    (hPop₁ :
      let N := ((c * p) • pauliCoordinates u 0 v +
        (Complex.I * s * q) • (1 : CMatrix Qubit Qubit)) * pauliY
      ((realColorRotation C S)ᴴ * (N + Nᴴ) * realColorRotation C S) 0 0 = 0) :
    c * p.im * u = 0 ∧ c * p.im * (-u * (C ^ 2 - S ^ 2) - 2 * C * S * v) = 0 := by
  have hp₀ := congrArg Complex.re hPop₀
  have hp₁ := congrArg Complex.re hPop₁
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_two, Matrix.one_apply, realColorRotation,
    pauliCoordinates, pauliX, pauliY, pauliZ, Matrix.of_apply, zero_ne_one,
    one_ne_zero, if_false] at hp₀ hp₁
  norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im] at hp₀ hp₁
  refine ⟨?_, by linear_combination hp₁ / 2⟩
  rcases hp₀ with (h | h) | h <;> simp [h]

/-- In a crossing packet, vanishing of every localized odd coefficient
would annihilate the Bloch vector in two nonaligned color bases. -/
theorem r3_g16_cross_odd_population_coordinates
    (C S u w v : ℝ) (hC : C ≠ 0) (hS : S ≠ 0)
    (hU : u ^ 2 + w ^ 2 + v ^ 2 = 1)
    (hPop₀ : (pauliY * pauliCoordinates u w v) 0 0 = 0)
    (hPop₁ : ((realColorRotation C S)ᴴ * (pauliY * pauliCoordinates u w v) *
      realColorRotation C S) 0 0 = 0) : False := by
  have hRe := congrArg Complex.re hPop₀
  have hIm := congrArg Complex.im hPop₀
  have hRot := congrArg Complex.im hPop₁
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_two, Matrix.one_apply, realColorRotation,
    pauliCoordinates, pauliX, pauliY, pauliZ, Matrix.of_apply,
    one_ne_zero, if_false] at hRe hIm hRot
  norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im] at hRe hIm hRot
  have hw : w = 0 := by linear_combination hRe
  have hu : u = 0 := hIm
  rw [hu] at hRot
  have hz : (2 * C * S) * v = 0 := by linear_combination -hRot
  have hv := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hC) hS)
  simp [hu, hw, hv] at hU


/-- The normalized bipartite phase admits an explicit chart interchanging
physical color and phase sign. -/
theorem r3_g16_bipartite_phase_eigenchart
    (F : CMatrix Qubit Qubit) (hF : Fᴴ * F = 1) (hF' : F * Fᴴ = 1)
    (s : ℝ) (hs : s * s = 1 / 2) :
    let E := (s : ℂ) • Matrix.fromBlocks (1 : CMatrix Qubit Qubit) 1 Fᴴ (-Fᴴ)
    let K := Matrix.fromBlocks (0 : CMatrix Qubit Qubit) F Fᴴ 0
    let Z := Matrix.fromBlocks (1 : CMatrix Qubit Qubit) 0 0 (-1)
    Eᴴ * E = 1 ∧ E * Eᴴ = 1 ∧ K * E = E * Z := by
  let I₂ : CMatrix Qubit Qubit := 1
  have hsC : (s : ℂ) * (s : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, hs]
    norm_num
  have hTwo : ((1 / 2 : ℂ) • (I₂ + I₂)) = I₂ := by
    rw [smul_add, ← add_smul]
    norm_num
  have hId : Matrix.fromBlocks I₂ 0 0 I₂ =
      (1 : CMatrix (Sum Qubit Qubit) (Sum Qubit Qubit)) := Matrix.fromBlocks_one
  dsimp only
  constructor
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Complex.star_def, Complex.conj_ofReal, hsC,
      Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hF',
      add_neg_cancel, Matrix.fromBlocks_smul]
    rw [smul_zero, hTwo, hId]
  constructor
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Complex.star_def, Complex.conj_ofReal, hsC,
      Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hF,
      add_neg_cancel, Matrix.fromBlocks_smul]
    rw [smul_zero, hTwo, hId]
  · rw [Matrix.mul_smul, Matrix.smul_mul]
    simp [Matrix.fromBlocks_multiply, hF']


private def g16AliceSign : CMatrix (Qubit × Qubit × Qubit) (Qubit × Qubit × Qubit) :=
  Matrix.diagonal fun i => if i.1 = 0 then 1 else -1

private def g16PhaseSign : CMatrix (Qubit × Qubit × Qubit) (Qubit × Qubit × Qubit) :=
  Matrix.diagonal fun i => if i.2.1 = 0 then 1 else -1

/-- In phase-eigenvector coordinates, the two Z intertwining identities
force G16 to exchange the Alice bit and phase bit. The X pullback ties
the four unitary degeneracy blocks to three free unitary matrices. -/
theorem r3_g16_eigen_sector_blocks
    (G : CMatrix (Qubit × Qubit × Qubit) (Qubit × Qubit × Qubit))
    (hG : G * Gᴴ = 1)
    (hLeft : g16AliceSign * G = G * g16PhaseSign)
    (hRight : g16PhaseSign * G = G * g16AliceSign)
    (J : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hX : Gᴴ * (pauliX ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * G =
      pauliZ ⊗ₖ J) :
    let U : Qubit → Qubit → CMatrix Qubit Qubit := fun a d i j => G (a,d,i) (d,a,j)
    (∀ a d b k i j, G (a,d,i) (b,k,j) = if a = k ∧ d = b then U a d i j else 0) ∧
    (∀ a d, U a d * (U a d)ᴴ = 1 ∧ (U a d)ᴴ * U a d = 1) ∧
    (U 0 0)ᴴ * U 1 0 = -((U 0 1)ᴴ * U 1 1) := by
  let U : Qubit → Qubit → CMatrix Qubit Qubit := fun a d i j => G (a,d,i) (d,a,j)
  have hZeroL (a d b k i j : Qubit) (hn : a ≠ k) : G (a,d,i) (b,k,j) = 0 := by
    have he := congrFun (congrFun hLeft (a,d,i)) (b,k,j)
    change (g16AliceSign * G) (a,d,i) (b,k,j) =
      (G * g16PhaseSign) (a,d,i) (b,k,j) at he
    fin_cases a <;> fin_cases k <;>
      simp [g16AliceSign, g16PhaseSign, Matrix.diagonal_mul, Matrix.mul_diagonal] at he hn ⊢
    all_goals first | linear_combination he / 2 | linear_combination -he / 2
  have hZeroR (a d b k i j : Qubit) (hn : d ≠ b) : G (a,d,i) (b,k,j) = 0 := by
    have he := congrFun (congrFun hRight (a,d,i)) (b,k,j)
    change (g16PhaseSign * G) (a,d,i) (b,k,j) =
      (G * g16AliceSign) (a,d,i) (b,k,j) at he
    fin_cases d <;> fin_cases b <;>
      simp [g16AliceSign, g16PhaseSign, Matrix.diagonal_mul, Matrix.mul_diagonal] at he hn ⊢
    all_goals first | linear_combination he / 2 | linear_combination -he / 2
  have hForm (a d b k i j : Qubit) :
      G (a,d,i) (b,k,j) = if a = k ∧ d = b then U a d i j else 0 := by
    by_cases h : a = k ∧ d = b
    · obtain ⟨rfl,rfl⟩ := h
      simp [U]
    · rw [if_neg h]
      by_cases ha : a = k
      · exact hZeroR _ _ _ _ _ _ (fun hd => h ⟨ha,hd⟩)
      · exact hZeroL _ _ _ _ _ _ ha
  have hUnit (a d : Qubit) : U a d * (U a d)ᴴ = 1 := by
    ext i j
    have he := congrFun (congrFun hG (a,d,i)) (a,d,j)
    change (G * Gᴴ) (a,d,i) (a,d,j) = (1 : CMatrix _ _) (a,d,i) (a,d,j) at he
    fin_cases a <;> fin_cases d <;>
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, hForm, Matrix.one_apply, Prod.mk.injEq] using he
  refine ⟨hForm, fun a d => ⟨hUnit a d,mul_eq_one_comm.mp (hUnit a d)⟩,?_⟩
  ext i j
  have hBlock (d : Qubit) : ((U 0 d)ᴴ * U 1 d) i j =
      pauliZ d d * J (0,i) (1,j) := by
    have he := congrFun (congrFun hX (d,0,i)) (d,1,j)
    change (Gᴴ * (pauliX ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * G)
        (d,0,i) (d,1,j) = (pauliZ ⊗ₖ J) (d,0,i) (d,1,j) at he
    fin_cases d <;> fin_cases i <;> fin_cases j <;>
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
        Matrix.conjTranspose_apply, hForm, Matrix.one_apply, Prod.mk.injEq, pauliX] using he
  rw [Matrix.neg_apply, hBlock, hBlock]
  simp [pauliZ]


private def bobParity (p : Path) : ℂ := if p.2 = 0 then 1 else -1

/-- Two complete rephased chart sums isolate the Bob-odd source. This
applies to a single population term or to the complete matter sum. -/
theorem r3_g16_odd_of_rephased_sums
    {ι : Type} [Fintype ι] (A D : ι → Path → ℂ) (ω : CMatrix Path Path)
    (h0 : ∑ t : ι, ∑ p : Path, ∑ q : Path, A t p * ω p q * D t q = 0)
    (h1 : ∑ t : ι, ∑ p : Path, ∑ q : Path,
      A t p * (bobParity p * ω p q * bobParity q) * D t q = 0) :
    ∑ t : ι, ∑ p : Path, ∑ q : Path,
      A t p * ((ω p q - bobParity p * ω p q * bobParity q) / 2) * D t q = 0 := by
  have hEntry (t : ι) (p q : Path) :
      A t p * ((ω p q - bobParity p * ω p q * bobParity q) / 2) * D t q =
      (A t p * ω p q * D t q - A t p * (bobParity p * ω p q * bobParity q) * D t q) * (1/2) := by
    ring
  simp only [hEntry, ← Finset.sum_mul, Finset.sum_sub_distrib, h0, h1, sub_self, zero_mul]


section AllLarge

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "QMat" => CMatrix Qubit Qubit
local notation:max "Wproj " S:arg => ((1 : CMatrix Path Path) ⊗ₖ mediatorSupportProj S)

variable (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (hLarge : ∀ c : GraphComp H hH, 3 ≤ (compSet H hH c).card)
variable (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
variable (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)

omit [Nonempty B] in
/-- The weight ratio of opposite input colors is a unit phase times Bob Z.
This identity is independent of the chosen packet chart. -/
theorem r3_g16_split_chart_signed_weights
    (b : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hSplit : IsR3SplitOrLocal b Set.univ) {Packet : Type}
    (chart : SplitPacketChart b Packet) (p : Packet) :
    ∃ χ : ℂ, χ * star χ = 1 ∧ ∀ u,
      chart.weight p 1 u = χ * (if u = 0 then 1 else -1) * chart.weight p 0 u := by
  obtain ⟨j,a,m₀,m₁,φ₀,φ₁,ψ₀,ψ₁,_,_,_,hφ₀,hφ₁,hψ₀,hψ₁,hSign,
    hCol₀,hCol₁,hMate₀,hMate₁⟩ := hSplit.2 (chart.input (p,0)) (Set.mem_univ _)
  have hAt₀ := (chart.column p 0 0 0 (chart.output (p,0))).trans
    (if_pos ⟨rfl,rfl⟩)
  have hAt₁ := (chart.column p 0 1 0 (chart.output (p,1))).trans
    (if_pos ⟨rfl,rfl⟩)
  have he₀ : (0 : Qubit) = a ∧ chart.output (p,0) = m₀ := by
    by_contra hn
    exact chart.weight_ne p 0 0 (hAt₀.symm.trans ((hCol₀ _ _).trans (if_neg hn)))
  obtain ⟨rfl, rfl⟩ := he₀
  have he₁ : chart.output (p,1) = m₁ := by
    by_contra hn
    exact chart.weight_ne p 0 1 (hAt₁.symm.trans ((hCol₁ _ _).trans
      (if_neg (fun h => hn h.2))))
  subst m₁
  obtain ⟨⟨q,e⟩,rfl⟩ := chart.input.surjective j
  have hm₀ : b (1, chart.output (p,0)) (0, chart.input (q,e)) = ψ₀ := by
    simpa using hMate₀ 1 (chart.output (p,0))
  have hm : (1 : Qubit) = e ∧ chart.output (p,0) = chart.output (q,0) := by
    by_contra hn
    have hz := (chart.column q e 0 1 (chart.output (p,0))).trans (if_neg hn)
    have ht : ψ₀ = 0 := hm₀.symm.trans hz
    simp [ht] at hψ₀
  obtain ⟨rfl, hq⟩ := hm
  have hpq : p = q := congrArg Prod.fst (chart.output.injective hq)
  subst q
  have hw₀ : chart.weight p 0 0 = φ₀ := by
    simpa using hAt₀.symm.trans (hCol₀ 0 (chart.output (p,0)))
  have hw₁ : chart.weight p 0 1 = φ₁ := by
    simpa using hAt₁.symm.trans (hCol₁ 0 (chart.output (p,1)))
  have hs₀ : chart.weight p 1 0 = ψ₀ := by
    simpa [chart.column] using hm₀
  have hs₁ : chart.weight p 1 1 = ψ₁ := by
    simpa [chart.column] using hMate₁ 1 (chart.output (p,1))
  let χ := ψ₀ * star φ₀
  have hUnit : χ * star χ = 1 := by
    simp only [χ, star_mul, star_star]
    calc
      _ = (ψ₀ * star ψ₀) * (φ₀ * star φ₀) := by ring
      _ = 1 := by rw [hψ₀, hφ₀, mul_one]
  have hRat : ψ₁ * star φ₁ = -χ := by
    have ht := congrArg star hSign
    simpa [χ, star_mul, mul_comm] using ht
  refine ⟨χ,hUnit,?_⟩
  intro u
  fin_cases u
  · change chart.weight p 1 0 = χ * (if (0 : Qubit) = 0 then 1 else -1) * chart.weight p 0 0
    rw [hs₀, hw₀, if_pos rfl, mul_one]
    change ψ₀ = (ψ₀ * star φ₀) * φ₀
    rw [mul_assoc, mul_comm (star φ₀) φ₀, hφ₀, mul_one]
  · change chart.weight p 1 1 = χ * (if (1 : Qubit) = 0 then 1 else -1) * chart.weight p 0 1
    rw [hs₁, hw₁, if_neg (by decide : (1 : Qubit) ≠ 0)]
    calc
      ψ₁ = (ψ₁ * star φ₁) * φ₁ := by
        rw [mul_assoc, mul_comm (star φ₁) φ₁, hφ₁, mul_one]
      _ = χ * (-1) * φ₁ := by rw [hRat, mul_neg_one]


omit [Nonempty B] in
/-- In a split chart, one block of the full signed Bob sandwich comes
from one Alice block, with equal Bob chart color on its two packet labels. -/
theorem r3_g16_bob_sandwich_chart_entry
    (b a : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    {Packet : Type} (chart : SplitPacketChart b Packet)
    (t p : Packet) (e f r s x y : Qubit) :
    ((localLiftB b)ᴴ * localLiftA a * localLiftB b)
        ((x,r),chart.input (t,e)) ((y,s),chart.input (p,f)) =
      if e = f then star (chart.weight t e r) *
        (a (x,chart.output (t,r)) (y,chart.output (p,s)) * chart.weight p f s) else 0 := by
  let U := localLiftB b
  let dest : Whole (Qubit × B) → Whole (Qubit × B) := fun j =>
    ((j.1.1,(chart.input.symm j.2).2),chart.output ((chart.input.symm j.2).1,j.1.2))
  let weight : Whole (Qubit × B) → ℂ := fun j =>
    chart.weight (chart.input.symm j.2).1 (chart.input.symm j.2).2 j.1.2
  have hU (i j : Whole (Qubit × B)) : U i j = if i = dest j then weight j else 0 := by
    rcases i with ⟨⟨d,v⟩,k⟩
    rcases j with ⟨⟨c,u⟩,i⟩
    obtain ⟨⟨q,h⟩,rfl⟩ := chart.input.surjective i
    simp only [U, HeadlineShadowGQFTExclusion.localLiftB_apply, dest, weight,
      chart.column, Equiv.symm_apply_apply, Prod.mk.injEq]
    by_cases hdc : d = c <;> simp [hdc]
  change (Uᴴ * localLiftA a * U) _ _ = _
  rw [monomial_pull_entry U (localLiftA a) dest weight hU]
  by_cases he : e = f <;>
    simp [dest, weight, HeadlineShadowGQFTExclusion.localLiftA_apply, he]


omit [Nonempty B] in
private theorem conjugated_matrix_unit_entry
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (ω : CMatrix Path Path)
    (i j k l : Qubit × B) (a d : Path) :
    (W * (ω ⊗ₖ Matrix.single i j 1) * Wᴴ : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (a,k) (d,l) =
      ∑ q : Path, ∑ p : Path, W (a,k) (p,i) * ω p q * star (W (d,l) (q,j)) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.single_apply, Matrix.conjTranspose_apply, ite_and, mul_ite, add_mul]

omit [Nonempty B] in
/-- The second chart color conjugates the first by Bob parity and unit
packet phases, through the actual signed Bob sandwich matrix. -/
theorem r3_g16_bob_sandwich_chart_flip
    (b a : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hSplit : IsR3SplitOrLocal b Set.univ) {Packet : Type}
    (chart : SplitPacketChart b Packet) :
    ∃ χ : Packet → ℂ, (∀ t, χ t * star (χ t) = 1) ∧
      let W := (localLiftB b)ᴴ * localLiftA a * localLiftB b
      ∀ (t p : Packet) (x y : Path),
        W (x,chart.input (t,1)) (y,chart.input (p,1)) =
          star (χ t) * χ p * bobParity x * bobParity y *
            W (x,chart.input (t,0)) (y,chart.input (p,0)) := by
  choose χ hUnit hWeights using r3_g16_split_chart_signed_weights b hSplit chart
  refine ⟨χ,hUnit,?_⟩
  dsimp only
  intro t p ⟨x,r⟩ ⟨y,s⟩
  rw [r3_g16_bob_sandwich_chart_entry b a chart t p 1 1 r s x y,
    r3_g16_bob_sandwich_chart_entry b a chart t p 0 0 r s x y]
  simp only [hWeights, bobParity]
  fin_cases r <;> fin_cases s <;>
    simp [star_mul] <;> ring


omit [Nonempty B] in
/-- Both original chart colors force the odd-source matter and population
sums to vanish on the actual zero-color chart. -/
theorem r3_g16_bob_sandwich_odd_readouts
    (b a : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hSplit : IsR3SplitOrLocal b Set.univ) {Packet : Type} [Fintype Packet]
    (chart : SplitPacketChart b Packet) (ω : CMatrix Path Path)
    (diag : let W := (localLiftB b)ᴴ * localLiftA a * localLiftB b
      ∀ i j, i ≠ j →
        partialTraceRight (W * (ω ⊗ₖ Matrix.single i j 1) * Wᴴ) = 0 ∧
        ∀ k, (compressedEffect ω W k * Matrix.single i j 1).trace = 0)
    (p q : Packet) (hpq : p ≠ q) :
    let W := (localLiftB b)ᴴ * localLiftA a * localLiftB b
    let ωodd : CMatrix Path Path := fun x y =>
      (ω x y - bobParity x * ω x y * bobParity y) / 2
    let m := Matrix.single (chart.input (p,0)) (chart.input (q,0)) (1 : ℂ)
    partialTraceRight (W * (ωodd ⊗ₖ m) * Wᴴ) = 0 ∧
      ∀ k, (compressedEffect ωodd W k * m).trace = 0 := by
  let W := (localLiftB b)ᴴ * localLiftA a * localLiftB b
  let unit (e : Qubit) := Matrix.single (chart.input (p,e)) (chart.input (q,e)) (1 : ℂ)
  let block (ρ : CMatrix Path Path) (e : Qubit) (t : Packet) (x y : Path) :=
    (W * (ρ ⊗ₖ unit e) * Wᴴ : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (x,chart.input (t,e)) (y,chart.input (t,e))
  let ρZ : CMatrix Path Path := fun x y => bobParity x * ω x y * bobParity y
  let ρodd : CMatrix Path Path := fun x y => (ω x y - ρZ x y) / 2
  have hWrong (ρ : CMatrix Path Path) (e f : Qubit) (hef : f ≠ e)
      (t : Packet) (x y : Path) :
      (W * (ρ ⊗ₖ unit e) * Wᴴ : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (x,chart.input (t,f)) (y,chart.input (t,f)) = 0 := by
    rcases x with ⟨x,r⟩
    rw [conjugated_matrix_unit_entry]
    apply Finset.sum_eq_zero
    intro v _
    apply Finset.sum_eq_zero
    rintro ⟨u,s⟩ _
    have hz : W ((x,r),chart.input (t,f)) ((u,s),chart.input (p,e)) = 0 := by
      simpa only [if_neg hef] using r3_g16_bob_sandwich_chart_entry b a chart t p f e r s x u
    rw [hz, zero_mul, zero_mul]
  have hMatter (ρ : CMatrix Path Path) (e : Qubit) (x y : Path) :
      partialTraceRight (W * (ρ ⊗ₖ unit e) * Wᴴ) x y = ∑ t : Packet, block ρ e t x y := by
    change (∑ k : Qubit × B, (W * (ρ ⊗ₖ unit e) * Wᴴ : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (x,k) (y,k)) = _
    rw [← Equiv.sum_comp chart.input, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_eq_single e]
    · intro f _ hef
      exact hWrong ρ e f hef t x y
    · simp
  obtain ⟨χ,hχ,hFlip⟩ := r3_g16_bob_sandwich_chart_flip b a hSplit chart
  have hPstar (x : Path) : star (bobParity x) = bobParity x := by
    by_cases h : x.2 = 0 <;> simp [bobParity,h]
  have hPne (x : Path) : bobParity x ≠ 0 := by
    by_cases h : x.2 = 0 <;> simp [bobParity,h]
  have hχne (t : Packet) : χ t ≠ 0 := by
    intro h
    simpa [h] using hχ t
  let phase := χ p * star (χ q)
  have hPhase : phase ≠ 0 := mul_ne_zero (hχne p) (star_ne_zero.mpr (hχne q))
  have hBlock (t : Packet) (x y : Path) :
      block ω 1 t x y = (phase * bobParity x * bobParity y) * block ρZ 0 t x y := by
    have hFlipW (t p : Packet) (x y : Path) :
        W (x,chart.input (t,1)) (y,chart.input (p,1)) =
          star (χ t) * χ p * bobParity x * bobParity y *
            W (x,chart.input (t,0)) (y,chart.input (p,0)) := hFlip t p x y
    simp only [block, unit, conjugated_matrix_unit_entry, hFlipW, star_mul, hPstar,
      star_star, ρZ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    let coeff := (phase * bobParity x * bobParity y) *
      (W (x,chart.input (t,0)) (u,chart.input (p,0)) *
        (bobParity u * ω u v * bobParity v) *
        star (W (y,chart.input (t,0)) (v,chart.input (q,0))))
    calc
      _ = (χ t * star (χ t)) * coeff := by dsimp [coeff,phase]; ring
      _ = _ := by rw [hχ, one_mul]
  have hD (e : Qubit) := diag (chart.input (p,e)) (chart.input (q,e))
    (fun h => hpq (congrArg Prod.fst (chart.input.injective h)))
  have hM0 (x y : Path) : ∑ t : Packet, block ω 0 t x y = 0 := by
    rw [← hMatter]
    exact congrFun (congrFun (hD 0).1 x) y
  have hM1 (x y : Path) : ∑ t : Packet, block ρZ 0 t x y = 0 := by
    have h := congrFun (congrFun (hD 1).1 x) y
    change partialTraceRight (W * (ω ⊗ₖ unit 1) * Wᴴ) x y = 0 at h
    rw [hMatter, Finset.sum_congr rfl (fun t _ => hBlock t x y), ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero hPhase (hPne x)) (hPne y))
  have hPop (ρ : CMatrix Path Path) (e : Qubit) (t : Packet) :
      (compressedEffect ρ W (chart.input (t,e)) * unit e).trace = ∑ x : Path, block ρ e t x x :=
    compressedEffect_trace_eq_diag_sum ρ W _ _
  have hP0 (t : Packet) : ∑ x : Path, block ω 0 t x x = 0 := by
    rw [← hPop]
    exact (hD 0).2 (chart.input (t,0))
  have hP1 (t : Packet) : ∑ x : Path, block ρZ 0 t x x = 0 := by
    have h := (hD 1).2 (chart.input (t,1))
    change (compressedEffect ω W (chart.input (t,1)) * unit 1).trace = 0 at h
    have hSquare (x : Path) : bobParity x * bobParity x = 1 := by
      by_cases h : x.2 = 0 <;> simp [bobParity,h]
    have hB (x : Path) : block ω 1 t x x = phase * block ρZ 0 t x x := by
      rw [hBlock, mul_assoc phase, hSquare, mul_one]
    rw [hPop, Finset.sum_congr rfl (fun x _ => hB x), ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left hPhase
  have hLinear (t : Packet) (x y : Path) :
      block ρodd 0 t x y = (block ω 0 t x y - block ρZ 0 t x y) * (1/2) := by
    simp only [block, unit, conjugated_matrix_unit_entry, ρodd]
    have he (A D O Z : ℂ) : A * ((O - Z)/2) * D =
        (A * O * D - A * Z * D) * (1/2) := by ring
    simp only [he, ← Finset.sum_mul, Finset.sum_sub_distrib]
  change partialTraceRight (W * (ρodd ⊗ₖ unit 0) * Wᴴ) = 0 ∧
      ∀ k, (compressedEffect ρodd W k * unit 0).trace = 0
  constructor
  · ext x y
    rw [hMatter, Finset.sum_congr rfl (fun t _ => hLinear t x y), ← Finset.sum_mul,
      Finset.sum_sub_distrib, hM0, hM1]
    simp
  · intro k
    obtain ⟨⟨t,e⟩,rfl⟩ := chart.input.surjective k
    by_cases he : e = 0
    · subst e
      rw [hPop, Finset.sum_congr rfl (fun x _ => hLinear t x x), ← Finset.sum_mul,
        Finset.sum_sub_distrib, hP0, hP1, sub_self, zero_mul]
    · rw [compressedEffect_trace_eq_diag_sum]
      exact Finset.sum_eq_zero fun x _ => hWrong ρodd 0 e he t x x


omit [Nonempty B] in
private theorem siteA_siteB_chart_entry
    (b a : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    {Packet : Type} (chart : SplitPacketChart b Packet)
    (p : Packet) (k : Qubit × B) (e f r x y : Qubit) :
    (localLiftA a * localLiftB b) ((x,e),k) ((y,r),chart.input (p,f)) =
      if e = f then a (x,k) (y,chart.output (p,r)) * chart.weight p f r else 0 := by
  rw [Matrix.mul_apply]
  have hB (z : Whole (Qubit × B)) : localLiftB b z ((y,r),chart.input (p,f)) =
      if z = ((y,f),chart.output (p,r)) then chart.weight p f r else 0 := by
    rcases z with ⟨⟨u,v⟩,w⟩
    simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, chart.column, Prod.mk.injEq]
    by_cases h : u = y <;> simp [h]
  simp [hB, mul_ite, HeadlineShadowGQFTExclusion.localLiftA_apply]

include hDiag hNe hKern in
/-- Postcomposing the Bob sandwich by the same Bob letter gives the
admitted word `a b`. Its native populations distinguish the two output
wires inside a packet. Both chart colors separate the odd source for each
of these individual populations. -/
theorem r3_g16_postB_odd_population
    (b a : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hb : localLiftB b ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (hSplit : IsR3SplitOrLocal b Set.univ) {Packet : Type}
    (chart : SplitPacketChart b Packet)
    (hProper : ∀ i j, H i j ≠ 0 → (chart.input.symm i).2 ≠ (chart.input.symm j).2)
    (p q : Packet) (hpq : p ≠ q) (k : Qubit × B) :
    let V := localLiftA a * localLiftB b
    let ωodd : CMatrix Path Path := fun u v =>
      (ctx.ω.matrix u v - bobParity u * ctx.ω.matrix u v * bobParity v) / 2
    (compressedEffect ωodd V k * Matrix.single (chart.input (p,0))
      (chart.input (q,0)) 1).trace = 0 := by
  let V := localLiftA a * localLiftB b
  let ω := ctx.ω.matrix
  let probe (p q : Packet) (e f : Qubit) :=
    Matrix.single (chart.input (p,e)) (chart.input (q,f)) (1 : ℂ)
  have hEntry (p : Packet) (e f r x y : Qubit) :
      V ((x,e),k) ((y,r),chart.input (p,f)) =
        if e = f then a (x,k) (y,chart.output (p,r)) * chart.weight p f r else 0 :=
    siteA_siteB_chart_entry b a chart p k e f r x y
  have hSeed (p q : Packet) (e f : Qubit) (hef : e ≠ f) :
      (compressedEffect ω V k * probe p q e f).trace = 0 := by
    rw [compressedEffect_trace_eq_diag_sum]
    apply Finset.sum_eq_zero
    rintro ⟨x,c⟩ _
    rw [conjugated_matrix_unit_entry]
    apply Finset.sum_eq_zero
    rintro ⟨v,s⟩ _
    apply Finset.sum_eq_zero
    rintro ⟨u,r⟩ _
    rw [hEntry p c e r x u, hEntry q c f s x v]
    by_cases hce : c = e
    · have hcf : c ≠ f := fun h => hef (hce.symm.trans h)
      simp [hcf]
    · simp [hce]
  have hDiagPop (e : Qubit) : (compressedEffect ω V k * probe p q e e).trace = 0 := by
    have hV : V ∈ ctx.G := ctx.hG_mul _ ha _ hb
    have hL := mem_L_complex_of_ann_kern H hDiag hNe (compressedEffect ω V k)
      (fun X hXd hTrH => (ctx.hAnn V hV X ((hKern X).mpr ⟨hXd,hTrH⟩)).2 k)
    obtain ⟨i,j,hij⟩ : ∃ i j, H i j ≠ 0 := by
      by_contra! hz
      exact hNe (Matrix.ext hz)
    have hne : i ≠ j := fun h => hij (h ▸ hDiag j)
    obtain ⟨⟨m,e'⟩,rfl⟩ := chart.input.surjective i
    obtain ⟨⟨n,f'⟩,rfl⟩ := chart.input.surjective j
    have hef : e' ≠ f' := by simpa using hProper _ _ hij
    have hZ : compressedEffect ω V k (chart.input (m,e')) (chart.input (n,f')) = 0 := by
      simpa [probe, Matrix.trace_mul_single] using hSeed n m f' e' hef.symm
    have hOff := offdiag_of_phase_line H _ hL _ _ hne hij hZ
      (chart.input (q,e)) (chart.input (p,e))
      (fun h => hpq.symm (congrArg Prod.fst (chart.input.injective h)))
    simpa [probe, Matrix.trace_mul_single] using hOff
  let coeff (e : Qubit) (x : Qubit) (u : Path) :=
    a (x,k) (u.1,chart.output (p,u.2)) * chart.weight p e u.2
  let coeff' (e : Qubit) (x : Qubit) (v : Path) :=
    a (x,k) (v.1,chart.output (q,v.2)) * chart.weight q e v.2
  have hSum (ρ : CMatrix Path Path) (e : Qubit) :
      (compressedEffect ρ V k * probe p q e e).trace =
        ∑ x : Qubit, ∑ v : Path, ∑ u : Path, coeff e x u * ρ u v * star (coeff' e x v) := by
    simp only [compressedEffect_trace_eq_diag_sum, probe, conjugated_matrix_unit_entry,
      Fintype.sum_prod_type, Fin.sum_univ_two, coeff, coeff', hEntry]
    fin_cases e <;> simp
  choose χ hUnit hWeights using r3_g16_split_chart_signed_weights b hSplit chart
  have hPstar (x : Path) : star (bobParity x) = bobParity x := by
    by_cases h : x.2 = 0 <;> simp [bobParity,h]
  have hL (x : Qubit) (u : Path) :
      coeff 1 x u = χ p * bobParity u * coeff 0 x u := by
    simp only [coeff, hWeights, bobParity]
    ring
  have hR (x : Qubit) (v : Path) :
      coeff' 1 x v = χ q * bobParity v * coeff' 0 x v := by
    simp only [coeff', hWeights, bobParity]
    ring
  have hχ (t : Packet) : χ t ≠ 0 := by
    intro ht
    simpa [ht] using hUnit t
  have h0 := hDiagPop 0
  have h1 := hDiagPop 1
  rw [hSum] at h0 h1
  let factor := χ p * star (χ q)
  have hEq (x : Qubit) (v u : Path) :
      coeff 1 x u * ω u v * star (coeff' 1 x v) =
        factor * (coeff 0 x u * (bobParity u * ω u v * bobParity v) * star (coeff' 0 x v)) := by
    rw [hL, hR]
    simp only [star_mul, hPstar, factor]
    ring
  simp only [hEq, ← Finset.mul_sum] at h1
  have hParity := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (hχ p) (star_ne_zero.mpr (hχ q)))
  let ρodd : CMatrix Path Path := fun u v => (ω u v - bobParity u * ω u v * bobParity v) / 2
  change (compressedEffect ρodd V k * probe p q 0 0).trace = 0
  rw [hSum]
  rw [show (∑ x : Qubit, ∑ v : Path, ∑ u : Path,
      coeff 0 x u * ρodd u v * star (coeff' 0 x v)) =
    ((∑ x : Qubit, ∑ v : Path, ∑ u : Path, coeff 0 x u * ω u v * star (coeff' 0 x v)) -
      (∑ x : Qubit, ∑ v : Path, ∑ u : Path,
        coeff 0 x u * (bobParity u * ω u v * bobParity v) * star (coeff' 0 x v))) *
      (1/2) by
    have he (A D u v : ℂ) : A * ((u-v)/2) * D = (A*u*D-A*v*D) * (1/2) := by ring
    simp only [ρodd, he, ← Finset.sum_mul, Finset.sum_sub_distrib],
    h0,hParity,sub_self,zero_mul]


include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- The actual admitted full chart simultaneously supplies the odd
matter sum and all wire-resolving native populations. This applies to
either sign of the Alice gate by signed membership. -/
theorem r3_g16_full_chart_joint_odd
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (b a : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hb : localLiftB b ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (hSplit : IsR3SplitOrLocal b Set.univ) {Packet : Type}
    (chart : SplitPacketChart b Packet) (p q : Packet) (hpq : p ≠ q) :
    let W := (localLiftB b)ᴴ * localLiftA a * localLiftB b
    let V := localLiftA a * localLiftB b
    let ωodd : CMatrix Path Path := fun u v =>
      (ctx.ω.matrix u v - bobParity u * ctx.ω.matrix u v * bobParity v) / 2
    let m := Matrix.single (chart.input (p,0)) (chart.input (q,0)) (1 : ℂ)
    partialTraceRight (W * (ωodd ⊗ₖ m) * Wᴴ) = 0 ∧
      (∀ k, (compressedEffect ωodd W k * m).trace = 0) ∧
      ∀ k, (compressedEffect ωodd V k * m).trace = 0 := by
  letI : Finite Packet := Finite.of_injective (fun t => chart.input (t,0))
    (fun p q h => congrArg Prod.fst (chart.input.injective h))
  letI : Fintype Packet := Fintype.ofFinite Packet
  have hProper := (r3_g16_adjoint_chart_proper ctx H hH hDiag hNe hKern hSlice hr hLarge
    g hg hG hSliceB b hb hSplit chart).1
  have hColumn (r : Qubit) (k : Qubit × B) (s : Qubit) (i : Qubit × B)
      (hi : r ≠ (chart.input.symm i).2) : b (r,k) (s,i) = 0 := by
    obtain ⟨⟨t,e⟩,rfl⟩ := chart.input.surjective i
    have he : r ≠ e := by simpa using hi
    rw [chart.column, if_neg (fun h => he h.1)]
  have hDiagW := r3_bob_sandwich_diagonal_shadow ctx H hH hDiag hNe hKern
    a b ha hb (fun i => (chart.input.symm i).2) hColumn hProper
  have hW := r3_g16_bob_sandwich_odd_readouts b a hSplit chart ctx.ω.matrix hDiagW p q hpq
  exact ⟨hW.1,hW.2,r3_g16_postB_odd_population ctx H hDiag hNe hKern
    b a hb ha hSplit chart hProper p q hpq⟩


include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- Native populations of an admitted Alice letter are diagonal when
there are at least two G16 components. The same applies to its adjoint. -/
theorem r3_g16_native_A_population_diagonal
    (hTwo : ∃ c d : GraphComp H hH, c ≠ d)
    (a : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (ha : localLiftA a ∈ ctx.G) (k i j : Qubit × B) (hij : i ≠ j) :
    compressedEffect ctx.ω.matrix (localLiftA a) k i j = 0 := by
  let W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) := localLiftA a
  let c := compOf H hH k
  have ha' : localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ ha
  obtain ⟨d,hd⟩ := r3_ge3_g16A_component_transport_of_all_large ctx H hH hDiag hNe hKern
    hSlice hr hLarge g hg hG aᴴ ha' c
  have hMove : Wᴴ * Wproj (compSet H hH c) * W = Wproj (compSet H hH d) := by
    simpa only [W, ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      Matrix.conjTranspose_conjTranspose] using whole_siteA_transport aᴴ _ _ hd
  have hInt : Wproj (compSet H hH c) * W = W * Wproj (compSet H hH d) := by
    rw [← hMove]
    symm
    calc
      _ = (W * Wᴴ) * Wproj (compSet H hH c) * W := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [(ctx.hG_unit _ ha).2, Matrix.one_mul]
  obtain ⟨u,v,huv⟩ := hTwo
  obtain ⟨e,he⟩ : ∃ e : GraphComp H hH, e ≠ d := by
    by_cases h : u = d
    · exact ⟨v, fun hv => huv (h.trans hv.symm)⟩
    · exact ⟨u,h⟩
  obtain ⟨x,hx⟩ := compSet_nonempty H hH e
  obtain ⟨y,hxy⟩ := g16_label_has_neighbor H hH hLarge x
  have hxd : compOf H hH x ≠ d := fun hx' => he ((Finset.mem_filter.mp hx).2.symm.trans hx')
  have hk : k ∈ compSet H hH c := by simp [compSet,c]
  have hx' : x ∉ compSet H hH d := fun hx'' => hxd (Finset.mem_filter.mp hx'').2
  have hZeroCol (p q : Path) : W (p,k) (q,x) = 0 := by
    have hh := congrFun (congrFun hInt (p,k)) (q,x)
    have hp (S : Finset (Qubit × B)) : Wproj S =
        Matrix.diagonal (fun t : Whole (Qubit × B) => if t.2 ∈ S then (1 : ℂ) else 0) :=
      whole_projector_diagonal S
    change (Wproj (compSet H hH c) * W) (p,k) (q,x) =
      (W * Wproj (compSet H hH d)) (p,k) (q,x) at hh
    rw [hp, hp, Matrix.diagonal_mul, Matrix.mul_diagonal,
      if_pos hk, if_neg hx', one_mul, mul_zero] at hh
    exact hh
  have hZero := compressedEffect_zero_of_column ctx.ω.matrix W k x y hZeroCol
  have hL := mem_L_complex_of_ann_kern H hDiag hNe (compressedEffect ctx.ω.matrix W k)
    (fun X hXd hTrH => (ctx.hAnn W ha X ((hKern X).mpr ⟨hXd, hTrH⟩)).2 k)
  exact offdiag_of_phase_line H _ hL x y
    (fun h => hxy (h ▸ hDiag y)) hxy hZero i j hij

include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- The two physical transverse coherences of a doubly-equatorial G16
source have unequal moduli. -/
theorem r3_g16_transverse_norm_ne
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0) :
    ‖ctx.ω.matrix (0,0) (1,1)‖ ≠ ‖ctx.ω.matrix (0,1) (1,0)‖ := by
  let c := compOf H hH (0, Classical.choice ‹Nonempty B›)
  have hMarg := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice
    c (hLarge c) g hg hG).2.1
  have hn := equatorial_bob_offdiag_jacobian_ne_zero ctx.ω.matrix hSlice hSliceB hMarg
  let A := ctx.ω.matrix (0,0) (1,1)
  let B' := ctx.ω.matrix (0,1) (1,0)
  have hHerm := ctx.ω.positive.isHermitian
  have hA : ctx.ω.matrix (1,1) (0,0) = star A :=
    (congrFun (congrFun hHerm.eq (1,1)) (0,0)).symm
  have hB : ctx.ω.matrix (1,0) (0,1) = star B' :=
    (congrFun (congrFun hHerm.eq (1,0)) (0,1)).symm
  have hDet : (bobOffdiagJacobian ctx.ω.matrix).det =
      star A * A - star B' * B' := by
    rw [Matrix.det_fin_two]
    change ctx.ω.matrix (1,1) (0,0) * A - ctx.ω.matrix (1,0) (0,1) * B' = _
    rw [hA, hB]
  change ‖A‖ ≠ ‖B'‖
  intro h
  apply hn
  rw [hDet, mul_comm (star A) A, mul_comm (star B') B']
  simp only [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, h, sub_self]


include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- Full splitting forces the Bob marginal's off-diagonal entry to vanish. -/
theorem r3_g16_full_split_B_marginal_offdiag
    (b : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hb : localLiftB b ∈ ctx.G) (hSplit : IsR3SplitOrLocal b Set.univ) :
    reducedA_r3 ctx.swap.ω.matrix 0 1 = 0 := by
  let c := compOf H hH (0, Classical.choice ‹Nonempty B›)
  let σ := reducedA_r3 ctx.swap.ω.matrix
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hσ := reducedA_r3_posDef_of_finrank_ge2 ctx.swap.ω hrB
  have hD (r : Qubit) : σ r r ≠ 0 := by
    let v : Qubit → ℂ := fun i => if i = r then 1 else 0
    have hv : v ≠ 0 := by
      intro he
      have hh := congrFun he r
      simp [v] at hh
    have hp := hσ v hv
    intro hz
    change 0 < (star v ⬝ᵥ σ.mulVec v).re at hp
    simp [v, dotProduct, Matrix.mulVec, mul_ite, ite_mul, hz] at hp
  change σ 0 1 = 0
  by_contra hn
  have hn' : σ 1 0 ≠ 0 := by
    intro hz
    have hHerm := (reducedA_r3_posSemidef ctx.swap.ω).isHermitian
    have h := congrFun (congrFun hHerm.eq 0) 1
    change star (σ 1 0) = σ 0 1 at h
    simp [hz] at h
    exact hn h.symm
  have hAll (a d : Qubit) : σ a d ≠ 0 := by
    fin_cases a <;> fin_cases d
    · exact hD 0
    · exact hn
    · exact hn'
    · exact hD 1
  let i : Qubit × B := (0, Classical.choice ‹Nonempty B›)
  obtain ⟨j,a,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hi₀,hi₁,hj₀,hj₁⟩ :=
    hSplit.2 i (Set.mem_univ _)
  have hi (r v : Qubit) (k : Qubit × B) (h : v ≠ a) : b (v,k) (r,i) = 0 := by
    fin_cases r
    · simp [hi₀,h]
    · simp [hi₁,h]
  have hj (r v : Qubit) (k : Qubit × B) (h : v ≠ 1-a) : b (v,k) (r,j) = 0 := by
    fin_cases r
    · simp [hj₀,h]
    · simp [hj₁,h]
  obtain ⟨i',hi'⟩ := g16_label_has_neighbor H hH hLarge i
  obtain ⟨j',hj'⟩ := g16_label_has_neighbor H hH hLarge j
  exact r3_ge3_g16_siteB_no_two_nonisolated_split_inputs
    ctx H hH hDiag hNe hKern hSlice hrB g b hg hb hG Set.univ hSplit
    (.inr ⟨hAll,c,hLarge c⟩) i i' j j' hi' hj' a hi hj


private theorem equatorial_A_diagonal_blocks_equal (ω : CMatrix Path Path)
    (hSliceA : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ω ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (r s : Qubit) : ω (0,r) (0,s) = ω (1,r) (1,s) := by
  let E : QMat := Matrix.single s r 1
  have he := (hSliceA (sliceA_r3 ω E)).mp ⟨E,rfl⟩
  apply sub_eq_zero.mp
  fin_cases r <;> fin_cases s <;>
    simpa [E, sliceA_r3, Matrix.single_apply, Fin.sum_univ_two, ← sub_eq_add_neg] using he

include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- The odd source for a full split contains only the two transverse
Alice–Bob coherences and their conjugates. -/
theorem r3_g16_full_split_odd_support
    (b : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hb : localLiftB b ∈ ctx.G) (hSplit : IsR3SplitOrLocal b Set.univ)
    (x y : Path) (hSame : x.1 = y.1 ∨ x.2 = y.2) :
    (ctx.ω.matrix x y - bobParity x * ctx.ω.matrix x y * bobParity y) / 2 = 0 := by
  obtain ⟨a,r⟩ := x
  obtain ⟨d,s⟩ := y
  have hD (a r : Qubit) :
      bobParity (a,r) * ctx.ω.matrix (a,r) (d,r) * bobParity (d,r) =
        ctx.ω.matrix (a,r) (d,r) := by
    by_cases h : r = 0 <;> simp [bobParity,h]
  rcases hSame with ha | hb'
  · change a = d at ha
    subst d
    by_cases hrs : r = s
    · subst s
      simp [hD]
    have hMarg := r3_g16_full_split_B_marginal_offdiag ctx H hH hDiag hNe hKern hSlice hr hLarge
      g hg hG b hb hSplit
    change reducedA_r3 (swapPathMatrix ctx.ω.matrix) 0 1 = 0 at hMarg
    have hEq := equatorial_A_diagonal_blocks_equal ctx.ω.matrix hSlice 0 1
    have h0 : ctx.ω.matrix (0,0) (0,1) = 0 := by
      simp only [reducedA_r3, Fin.sum_univ_two, swapPathMatrix, Matrix.submatrix_apply,
        Equiv.prodComm_apply, Prod.swap_prod_mk, ← hEq] at hMarg
      linear_combination hMarg / 2
    have hA (t : Qubit) : ctx.ω.matrix (t,0) (t,1) = 0 := by
      fin_cases t
      · exact h0
      · exact hEq.symm.trans h0
    have hB (t : Qubit) : ctx.ω.matrix (t,1) (t,0) = 0 := by
      have hh := congrFun (congrFun ctx.ω.positive.isHermitian.eq (t,1)) (t,0)
      change star (ctx.ω.matrix (t,0) (t,1)) = ctx.ω.matrix (t,1) (t,0) at hh
      simpa only [hA, star_zero] using hh.symm
    have hz : ctx.ω.matrix (a,r) (a,s) = 0 := by
      fin_cases r <;> fin_cases s
      · exact (hrs rfl).elim
      · exact hA a
      · exact hB a
      · exact (hrs rfl).elim
    simp [hz]
  · change r = s at hb'
    subst s
    simp [hD]

include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- The even source of the doubly-equatorial G16 preparation is maximally mixed. -/
theorem r3_g16_even_source
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0) :
    (fun x y : Path => (ctx.ω.matrix x y + bobParity x * ctx.ω.matrix x y * bobParity y) / 2) =
      (1 / 4 : ℂ) • (1 : CMatrix Path Path) := by
  let c := compOf H hH (0, Classical.choice ‹Nonempty B›)
  have hMarg := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice
    c (hLarge c) g hg hG).2.1
  ext ⟨a,r⟩ ⟨d,s⟩
  have hEq : ctx.ω.matrix (a,0) (d,0) = ctx.ω.matrix (a,1) (d,1) :=
    equatorial_A_diagonal_blocks_equal ctx.swap.ω.matrix hSliceB a d
  have hHalf : ctx.ω.matrix (a,0) (d,0) = (1/4 : ℂ) * (1 : QMat) a d := by
    have he := congrFun (congrFun hMarg a) d
    simp only [reducedA_r3, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, ← hEq] at he
    linear_combination he / 2
  fin_cases r <;> fin_cases s
  all_goals
    simp [bobParity, ← hEq, hHalf, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
  all_goals split <;> norm_num


include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- Each properly colored all-large G16 component has two vertices in
each color. Compare the traces of the two diagonal blocks of the squared
phase involution. -/
theorem r3_g16_component_color_card
    (color : Qubit × B → Qubit)
    (hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j)
    (c : GraphComp H hH) :
    ((compSet H hH c).filter fun i => color i = 0).card = 2 ∧
    ((compSet H hH c).filter fun i => color i = 1).card = 2 := by
  obtain ⟨hFour,_,t,_,_,_,_,_,_,_,_,_,_,_,_,_,hSq,_⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c (hLarge c) g hg hG
  let S := compSet H hH c
  let side (a : Qubit) := S.filter fun i => color i = a
  let K : CMatrix (Qubit × B) (Qubit × B) := fun i j =>
    if compOf H hH i = c ∧ compOf H hH j = c then ((t / 2 : ℝ) : ℂ) * H i j else 0
  let P : CMatrix (Qubit × B) (Qubit × B) :=
    Matrix.diagonal fun i => if compOf H hH i = c then 1 else 0
  change K * K = P at hSq
  have hOpp (a : Qubit) : ∀ v : Qubit, v ≠ a ↔ v = 1-a := by
    intro v
    fin_cases a <;> fin_cases v <;> decide
  have hRow (a : Qubit) (i : Qubit × B) (hi : i ∈ side a) :
      ∑ j ∈ side (1-a), K i j * K j i = 1 := by
    have hic := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hia := (Finset.mem_filter.mp hi).2
    have he := congrFun (congrFun hSq i) i
    change (K * K) i i = P i i at he
    rw [Matrix.mul_apply, show P i i = 1 by simp [P,hic]] at he
    rw [← he]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    suffices K i j = 0 by rw [this,zero_mul]
    by_cases hjc : compOf H hH j = c
    · have hja : color j = a := by
        by_contra hn
        exact hj (Finset.mem_filter.mpr ⟨by simp [S,compSet,hjc], (hOpp _ _).mp hn⟩)
      have hz : H i j = 0 := by
        by_contra hn
        exact hProper _ _ hn (hia.trans hja.symm)
      simp [K,hz]
    · simp [K,hjc]
  have hBalance : ((side 0).card : ℂ) = ((side 1).card : ℂ) := calc
    _ = ∑ i ∈ side 0, ∑ j ∈ side 1, K i j * K j i := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      apply Finset.sum_congr rfl
      intro i hi
      exact (hRow 0 i hi).symm
    _ = ∑ j ∈ side 1, ∑ i ∈ side 0, K j i * K i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    _ = _ := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      apply Finset.sum_congr rfl
      intro j hj
      exact hRow 1 j hj
  have hNat : (side 0).card = (side 1).card := by exact_mod_cast hBalance
  have hPart : (side 0).card + (side 1).card = 4 := by
    have he := Finset.card_filter_add_card_filter_not (s := S) (fun i => color i = 0)
    have hp (i : Qubit × B) : color i ≠ 0 ↔ color i = 1 := by
      have h := hOpp 0 (color i)
      rwa [show (1 - 0 : Qubit) = 1 by decide] at h
    simpa only [side, hp, S, hFour] using he
  change (side 0).card = 2 ∧ (side 1).card = 2
  omega


include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- Each component has a finite coordinate chart that realizes both
physical colors as two-element bases. -/
theorem r3_g16_component_color_chart
    (color : Qubit × B → Qubit)
    (hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j)
    (c : GraphComp H hH) :
    ∃ e : Qubit × Qubit ≃ ↥(compSet H hH c),
      ∀ a i, color (e (a,i) : Qubit × B) = a := by
  let S := compSet H hH c
  obtain ⟨h0,h1⟩ := r3_g16_component_color_card ctx H hH hDiag hNe hKern hSlice
    hr hLarge g hg hG color hProper c
  have hc (a : Qubit) : (S.filter fun i => color i = a).card = 2 := by
    fin_cases a
    · exact h0
    · exact h1
  let f (a : Qubit) := (Finset.equivFinOfCardEq (hc a)).symm
  let value (p : Qubit × Qubit) : ↥S :=
    ⟨(f p.1 p.2).val, (Finset.mem_filter.mp (f p.1 p.2).property).1⟩
  have hColor (p : Qubit × Qubit) : color (value p).val = p.1 :=
    (Finset.mem_filter.mp (f p.1 p.2).property).2
  have hInj : Function.Injective value := by
    rintro ⟨a,i⟩ ⟨d,j⟩ h
    have hT : a = d := (hColor (a,i)).symm.trans ((congrArg (fun z : ↥S => color z.val) h).trans (hColor (d,j)))
    subst d
    have he := congrArg (fun z : ↥S => z.val) h
    have hij := (f a).injective (Subtype.ext he)
    exact Prod.ext rfl hij
  have hSurj : Function.Surjective value := by
    rintro ⟨j,hj⟩
    let l : ↥(S.filter fun i => color i = color j) := ⟨j,Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
    refine ⟨(color j,(f (color j)).symm l),Subtype.ext ?_⟩
    have h := (f (color j)).apply_symm_apply l
    exact congrArg (fun z : ↥(S.filter fun i => color i = color j) => z.val) h
  exact ⟨Equiv.ofBijective value ⟨hInj,hSurj⟩, fun a i => hColor (a,i)⟩


include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- In a proper color chart, the normalized G16 phase on a component
has an everywhere-nonzero unitary off-diagonal color block. -/
theorem r3_g16_component_color_phase
    (color : Qubit × B → Qubit)
    (hProper : ∀ i j, H i j ≠ 0 → color i ≠ color j)
    (c : GraphComp H hH)
    (e : Qubit × Qubit ≃ ↥(compSet H hH c))
    (hColor : ∀ a i, color (e (a,i) : Qubit × B) = a) :
    ∃ t : ℝ, t ≠ 0 ∧
      let F : QMat := fun i j => (t : ℂ) * H (e (0,i)) (e (1,j))
      Fᴴ * F = 1 ∧ F * Fᴴ = 1 ∧ ∀ i j, F i j ≠ 0 := by
  obtain ⟨_,_,u,_,_,_,_,_,hu,_,_,_,_,_,_,_,hSq,_⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c (hLarge c) g hg hG
  let S := compSet H hH c
  let K : CMatrix (Qubit × B) (Qubit × B) := fun i j =>
    if compOf H hH i = c ∧ compOf H hH j = c then ((u / 2 : ℝ) : ℂ) * H i j else 0
  let P : CMatrix (Qubit × B) (Qubit × B) :=
    Matrix.diagonal fun i => if compOf H hH i = c then 1 else 0
  change K*K = P at hSq
  let F : QMat := fun i j => K (e (0,i)) (e (1,j))
  have hC (a i : Qubit) : compOf H hH (e (a,i)) = c :=
    (Finset.mem_filter.mp (e (a,i)).property).2
  have hF (a i d j : Qubit) :
      K (e (a,i)) (e (d,j)) = ((u/2 : ℝ) : ℂ) * H (e (a,i)) (e (d,j)) := by
    simp [K,hC]
  have hZero (a i j : Qubit) : K (e (a,i)) (e (a,j)) = 0 := by
    have hz : H (e (a,i)) (e (a,j)) = 0 := by
      by_contra hn
      exact hProper _ _ hn ((hColor a i).trans (hColor a j).symm)
    simp [hF,hz]
  have hStar (i j : Qubit) : K (e (1,j)) (e (0,i)) = star (F i j) := by
    have he := (congrFun (congrFun hH.eq (e (1,j) : Qubit × B))
      (e (0,i) : Qubit × B)).symm
    change H (e (1,j)) (e (0,i)) = star (H (e (0,i)) (e (1,j))) at he
    simp [F, hF, he]
  have hMatrix (a i j : Qubit) :
      ∑ v : Qubit × Qubit, K (e (a,i)) (e v) * K (e v) (e (a,j)) = (1 : QMat) i j := by
    have hi := congrFun (congrFun hSq (e (a,i) : Qubit × B)) (e (a,j) : Qubit × B)
    change (K * K) (e (a,i)) (e (a,j)) = P (e (a,i)) (e (a,j)) at hi
    have hVal : P (e (a,i)) (e (a,j)) = (1 : QMat) i j := by
      by_cases h : i = j
      · subst j
        simp [P,hC]
      · have hn : (e (a,i) : Qubit × B) ≠ e (a,j) :=
          fun he => h (congrArg Prod.snd (e.injective (Subtype.ext he)))
        simp [P, Matrix.diagonal_apply_ne _ hn, Matrix.one_apply_ne h]
    rw [hVal, Matrix.mul_apply] at hi
    calc
      _ = ∑ v : ↥S, K (e (a,i)) v * K v (e (a,j)) := Equiv.sum_comp e _
      _ = ∑ v ∈ S, K (e (a,i)) v * K v (e (a,j)) :=
        Finset.sum_coe_sort S (fun v => K (e (a,i)) v * K v (e (a,j)))
      _ = ∑ v : Qubit × B, K (e (a,i)) v * K v (e (a,j)) := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hv
        have hn : compOf H hH v ≠ c := fun he => hv (by simp [S,compSet,he])
        simp [K,hn]
      _ = _ := hi
  have hF₀ : Fᴴ * F = 1 := by
    ext i j
    have he := hMatrix 1 i j
    change (Fᴴ * F) i j = (1 : QMat) i j
    rw [Matrix.mul_apply]
    change (∑ k : Qubit, star (F k i) * F k j) = _
    have hEntry (k j : Qubit) : K (e (0,k)) (e (1,j)) = F k j := rfl
    rw [Fintype.sum_prod_type, Fin.sum_univ_two] at he
    simpa only [hZero, hStar, hEntry, zero_mul, Finset.sum_const_zero, add_zero] using he
  have hF₁ : F * Fᴴ = 1 := mul_eq_one_comm.mp hF₀
  refine ⟨u/2, div_ne_zero hu two_ne_zero, ?_⟩
  have hEq : (fun i j => ((u/2 : ℝ) : ℂ) * H (e (0,i)) (e (1,j))) = F := by
    funext i j
    exact (hF 0 i 1 j).symm
  dsimp only
  rw [hEq]
  refine ⟨hF₀,hF₁,?_⟩
  intro i j
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hu two_ne_zero)) ?_
  apply r3_g16_opposite_colors_edge ctx H hH hDiag hNe hKern hSlice hr hLarge
    g hg hG color hProper
  · exact (hC 0 i).trans (hC 1 j).symm
  · rw [hColor,hColor]
    decide


include hDiag hNe hKern hSlice hr hLarge hg hG in
/-- The outstanding full-split exclusion suffices to rule out the literal
all-large Equatorial-B terminal. The one-component case needs no exclusion. -/
theorem r3_g16_terminal_false_of_full_split_exclusion
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (terminal : List (LocalLetter B)) (hLetters : ∀ l ∈ terminal, l.toMatrix ∈ ctx.G)
    (hTerminal : localCircuit terminal = ctx.T)
    (hNoFull : (∃ c d : GraphComp H hH, c ≠ d) →
      ∀ (b : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
        localLiftB b ∈ ctx.G → IsR3SplitOrLocal b Set.univ → False) : False := by
  let c := compOf H hH (0, Classical.choice ‹Nonempty B›)
  have hc := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice
    c (hLarge c) g hg hG).1
  by_cases hTwo : ∃ c d : GraphComp H hH, c ≠ d
  · have hLocal (b : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
        (hb : LocalLetter.siteB b ∈ terminal) : IsR3SplitOrLocal b ∅ := by
      have hbG : localLiftB b ∈ ctx.G := hLetters _ hb
      rcases r3_g16_equatorialB_local_or_full_split ctx H hH hDiag hNe hKern
        hSlice hr hLarge g hg hG hSliceB b hbG with h | h
      · exact h
      · exact (hNoFull hTwo b hbG h.1).elim
    obtain ⟨d,hd⟩ := r3_ge3_g16A_word_transports_saturated_support_of_all_large
      ctx H hH hDiag hNe hKern hSlice hr g hg hG hLarge terminal hLetters hLocal c
    rw [hTerminal] at hd
    exact r3_ge3_g16A_terminal_no_four_label_transport ctx H hH hDiag hNe hKern hSlice hr
      c (hLarge c) g hg hG _ ((r3_g16_comp_structure ctx hr H hH hDiag hNe hKern
        hSlice d (hLarge d) g hg hG).1.le) hd
  · have hSet : compSet H hH c = Finset.univ := by
      ext k
      simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_contra hk
      exact hTwo ⟨compOf H hH k,c,hk⟩
    have hProj : Wproj (compSet H hH c) = (1 : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) := by
      rw [hSet]
      have hp := whole_projector_diagonal (Finset.univ : Finset (Qubit × B))
      change Wproj (Finset.univ : Finset (Qubit × B)) =
        Matrix.diagonal (fun t : Whole (Qubit × B) =>
          if t.2 ∈ (Finset.univ : Finset (Qubit × B)) then (1 : ℂ) else 0) at hp
      rw [hp]
      simp
    apply r3_ge3_g16A_terminal_no_four_label_transport ctx H hH hDiag hNe hKern hSlice hr
      c (hLarge c) g hg hG _ hc.le
    change ctx.T * Wproj (compSet H hH c) * ctx.Tᴴ = Wproj (compSet H hH c)
    rw [hProj, Matrix.mul_one, (ctx.hG_unit _ ctx.hT_mem).2]


end AllLarge

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ShadowSum
