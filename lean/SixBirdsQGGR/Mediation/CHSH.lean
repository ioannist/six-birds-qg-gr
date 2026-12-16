import Lean.Util.CollectAxioms
import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.Mediation.ControlledSchur

/-! P1059 SOURCE CANDIDATE ONLY. Not compiler evidence.
Actual complex two-qubit states, ordinary Born trace, nontrivial traceless
spin observables, and an attained universal absolute CHSH maximum.
The uniform-Gram/channel bridge is a separate source file. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Mediation.CHSH

abbrev Qubit := Fin 2
abbrev Basis := Qubit × Qubit
abbrev Bloch := Fin 3 → ℝ

def dot3 (a b : Bloch) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2
def normSq (a : Bloch) : ℝ := a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2
def UnitBloch (a : Bloch) : Prop := normSq a = 1

/-- Coordinates are in the standard Pauli order X,Y,Z. -/
def spin (a : Bloch) : CMatrix Qubit Qubit :=
  ![![(a 2 : ℂ), (a 0 : ℂ) - Complex.I * (a 1 : ℂ)],
    ![(a 0 : ℂ) + Complex.I * (a 1 : ℂ), -(a 2 : ℂ)]]

def ex : Bloch := ![1,0,0]
def ey : Bloch := ![0,1,0]
def ez : Bloch := ![0,0,1]

/-- For CZ|++>, O exchanges X,Z and fixes Y, with the standard Y sign. -/
def swapXZ (b : Bloch) : Bloch := ![b 2,b 1,b 0]

theorem normSq_swapXZ (b : Bloch) : normSq (swapXZ b) = normSq b := by
  simp [normSq, swapXZ]
  ring

theorem swapXZ_involution (b : Bloch) : swapXZ (swapXZ b) = b := by
  ext i
  fin_cases i <;> simp [swapXZ]

theorem spin_trace (a : Bloch) : Matrix.trace (spin a) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two, spin]

theorem spin_hermitian (a : Bloch) : (spin a).IsHermitian := by
  change (spin a)ᴴ = spin a
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spin, Matrix.conjTranspose_apply, Complex.mul_re, Complex.mul_im] <;> ring

theorem spin_square (a : Bloch) (ha : UnitBloch a) : spin a * spin a = 1 := by
  change normSq a = 1 at ha
  unfold normSq at ha
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, spin, Matrix.one_apply,
      Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem spin_ne_one (a : Bloch) : spin a ≠ 1 := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [spin_trace] at ht
  norm_num [Matrix.trace, Fin.sum_univ_two] at ht

theorem spin_ne_neg_one (a : Bloch) : spin a ≠ -(1 : CMatrix Qubit Qubit) := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [spin_trace] at ht
  norm_num [Matrix.trace, Fin.sum_univ_two] at ht

/-- Lawfulness is derived from a real unit vector; it contains no CHSH premise. -/
theorem lawful_spin (a : Bloch) (ha : UnitBloch a) :
    (spin a).IsHermitian ∧ spin a * spin a = 1 ∧
      Matrix.trace (spin a) = 0 ∧ spin a ≠ 1 ∧
      spin a ≠ -(1 : CMatrix Qubit Qubit) :=
  ⟨spin_hermitian a, spin_square a ha, spin_trace a, spin_ne_one a,
    spin_ne_neg_one a⟩

def czPhase (i : Basis) : ℂ := (![![1,1],![1,-1]] : CMatrix Qubit Qubit) i.1 i.2
def czKet (i : Basis) : ℂ := czPhase i / 2
def plusKet (_ : Basis) : ℂ := 1 / 2
def plusState : CMatrix Basis Basis := Matrix.vecMulVec plusKet (star plusKet)

/-- Ordinary identity on the four-dimensional carrier, with trace four. -/
def rho (r : ℝ) : CMatrix Basis Basis :=
  ((1-r)/4) • (1 : CMatrix Basis Basis) +
    r • Matrix.vecMulVec czKet (star czKet)

theorem czKet_normalized : (∑ i : Basis, czKet i * star (czKet i)) = 1 := by
  norm_num [czKet, czPhase, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem plusKet_normalized : (∑ i : Basis, plusKet i * star (plusKet i)) = 1 := by
  norm_num [plusKet, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem rho_trace (r : ℝ) : Matrix.trace (rho r) = 1 := by
  have ht : Matrix.trace (Matrix.vecMulVec czKet (star czKet)) = 1 := by
    simpa [Matrix.trace_vecMulVec, dotProduct] using czKet_normalized
  rw [rho, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ht]
  norm_num [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.real_smul] <;> push_cast <;> ring

theorem rho_positive (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : (rho r).PosSemidef := by
  exact ((Matrix.PosSemidef.one : (1 : CMatrix Basis Basis).PosSemidef).smul
    (div_nonneg (sub_nonneg.mpr h1) (by norm_num))).add
      ((Matrix.posSemidef_vecMulVec_self_star czKet).smul h0)

/-- An actually populated density, including the endpoint states. -/
def density (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : Density Basis where
  matrix := rho r
  positive := rho_positive r h0 h1
  trace_one := rho_trace r

theorem rho_zero : rho 0 = (1/4 : ℝ) • (1 : CMatrix Basis Basis) := by simp [rho]
theorem rho_one : rho 1 = Matrix.vecMulVec czKet (star czKet) := by simp [rho]

/-- Native complex Born trace, before taking its real part. -/
def correlation (r : ℝ) (a b : Bloch) : ℝ :=
  (Matrix.trace (rho r * (spin a ⊗ₖ spin b))).re

/-- Full complex trace identity: the imaginary part is zero as a consequence. -/
theorem correlation_trace (r : ℝ) (a b : Bloch) :
    Matrix.trace (rho r * (spin a ⊗ₖ spin b)) =
      (r * dot3 a (swapXZ b) : ℝ) := by
  apply Complex.ext <;>
    simp [rho, czKet, czPhase, spin, dot3, swapXZ, Matrix.trace,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
      Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

theorem correlation_eq (r : ℝ) (a b : Bloch) :
    correlation r a b = r * dot3 a (swapXZ b) := by
  unfold correlation
  rw [correlation_trace]
  rfl

/-- All nine entries, no inferred convention for the Y/Y entry. -/
theorem pauli_correlation_matrix (r : ℝ) :
    (![![correlation r ex ex, correlation r ex ey, correlation r ex ez],
       ![correlation r ey ex, correlation r ey ey, correlation r ey ez],
       ![correlation r ez ex, correlation r ez ey, correlation r ez ez]] :
         Matrix (Fin 3) (Fin 3) ℝ) =
      ![![0,0,r],![0,r,0],![r,0,0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [correlation_eq, ex, ey, ez, dot3, swapXZ]

theorem yy_sign_control : correlation 1 ey ey = 1 := by
  norm_num [correlation_eq, ey, dot3, swapXZ, Matrix.cons_val_two]

def chshOperator (a a' b b' : Bloch) : CMatrix Basis Basis :=
  spin a ⊗ₖ spin b + spin a ⊗ₖ spin b' +
    spin a' ⊗ₖ spin b - spin a' ⊗ₖ spin b'

/-- This is exactly A tensor (B+B') + A' tensor (B-B'). -/
theorem chshOperator_grouped (a a' b b' : Bloch) :
    chshOperator a a' b b' =
      spin a ⊗ₖ (spin b + spin b') + spin a' ⊗ₖ (spin b - spin b') := by
  ext i j
  simp [chshOperator, Matrix.kroneckerMap_apply]
  ring

def signedCHSH (r : ℝ) (a a' b b' : Bloch) : ℝ :=
  (Matrix.trace (rho r * chshOperator a a' b b')).re
def absCHSH (r : ℝ) (a a' b b' : Bloch) : ℝ := |signedCHSH r a a' b b'|
def baseCHSH (a a' b b' : Bloch) : ℝ :=
  dot3 a (swapXZ (b+b')) + dot3 a' (swapXZ (b-b'))

theorem chsh_trace (r : ℝ) (a a' b b' : Bloch) :
    Matrix.trace (rho r * chshOperator a a' b b') =
      (r * baseCHSH a a' b b' : ℝ) := by
  unfold chshOperator
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
    correlation_trace]
  simp [baseCHSH, dot3, swapXZ] <;> push_cast <;> ring

theorem chsh_trace_im_zero (r : ℝ) (a a' b b' : Bloch) :
    (Matrix.trace (rho r * chshOperator a a' b b')).im = 0 := by
  rw [chsh_trace]
  rfl

theorem signedCHSH_eq (r : ℝ) (a a' b b' : Bloch) :
    signedCHSH r a a' b b' = r * baseCHSH a a' b b' := by
  unfold signedCHSH
  rw [chsh_trace]
  rfl

/-- Elementary Cauchy inequality, proved by its three-square remainder. -/
theorem dot3_sq_le (a x : Bloch) (ha : UnitBloch a) :
    dot3 a x ^ 2 ≤ normSq x := by
  have hlag : normSq a * normSq x - dot3 a x ^ 2 =
      (a 0*x 1-a 1*x 0)^2 + (a 0*x 2-a 2*x 0)^2 +
        (a 1*x 2-a 2*x 1)^2 := by
    simp [normSq, dot3]
    ring
  change normSq a = 1 at ha
  rw [ha, one_mul] at hlag
  nlinarith [sq_nonneg (a 0*x 1-a 1*x 0), sq_nonneg (a 0*x 2-a 2*x 0),
    sq_nonneg (a 1*x 2-a 2*x 1)]

theorem parallelogram (b b' : Bloch) :
    normSq (b+b') + normSq (b-b') = 2*normSq b + 2*normSq b' := by
  simp [normSq]
  ring

theorem baseCHSH_sq_le (a a' b b' : Bloch)
    (ha : UnitBloch a) (ha' : UnitBloch a')
    (hb : UnitBloch b) (hb' : UnitBloch b') :
    baseCHSH a a' b b' ^ 2 ≤ 8 := by
  have hp := dot3_sq_le a (swapXZ (b+b')) ha
  have hq := dot3_sq_le a' (swapXZ (b-b')) ha'
  rw [normSq_swapXZ] at hp hq
  have hpar := parallelogram b b'
  change normSq b = 1 at hb
  change normSq b' = 1 at hb'
  rw [hb, hb'] at hpar
  unfold baseCHSH
  nlinarith [sq_nonneg (dot3 a (swapXZ (b+b')) - dot3 a' (swapXZ (b-b')))]

theorem baseCHSH_abs_le (a a' b b' : Bloch)
    (ha : UnitBloch a) (ha' : UnitBloch a')
    (hb : UnitBloch b) (hb' : UnitBloch b') :
    |baseCHSH a a' b b'| ≤ 2*Real.sqrt 2 := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [baseCHSH_sq_le a a' b b' ha ha' hb hb']

theorem absCHSH_upper (r : ℝ) (h0 : 0 ≤ r) (a a' b b' : Bloch)
    (ha : UnitBloch a) (ha' : UnitBloch a')
    (hb : UnitBloch b) (hb' : UnitBloch b') :
    absCHSH r a a' b b' ≤ 2*Real.sqrt 2*r := by
  rw [absCHSH, signedCHSH_eq, abs_mul, abs_of_nonneg h0]
  have h := mul_le_mul_of_nonneg_left (baseCHSH_abs_le a a' b b' ha ha' hb hb') h0
  nlinarith

/-- Attaining directions, with CHSH's plus-minus convention fixed above. -/
def attainA : Bloch := ![1/Real.sqrt 2,0,1/Real.sqrt 2]
def attainA' : Bloch := ![-(1/Real.sqrt 2),0,1/Real.sqrt 2]

theorem sqrt_two_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)

theorem attaining_unit : UnitBloch attainA ∧ UnitBloch attainA' ∧
    UnitBloch ex ∧ UnitBloch ez := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt sqrt_two_pos
  constructor
  · change (1/Real.sqrt 2)^2 + 0^2 + (1/Real.sqrt 2)^2 = (1 : ℝ)
    field_simp
    nlinarith
  constructor
  · change (-(1/Real.sqrt 2))^2 + 0^2 + (1/Real.sqrt 2)^2 = (1 : ℝ)
    field_simp
    nlinarith
  constructor <;> norm_num [UnitBloch, normSq, ex, ez, Matrix.cons_val_two]

theorem baseCHSH_attains : baseCHSH attainA attainA' ex ez = 2*Real.sqrt 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt sqrt_two_pos
  simp [baseCHSH, dot3, swapXZ, attainA, attainA', ex, ez]
  field_simp
  nlinarith

theorem absCHSH_attains (r : ℝ) (h0 : 0 ≤ r) :
    absCHSH r attainA attainA' ex ez = 2*Real.sqrt 2*r := by
  rw [absCHSH, signedCHSH_eq, baseCHSH_attains, abs_of_nonneg (by positivity)]
  ring

/-- The attainable values are defined from actual Born traces, never from
the proposed answer scalar. Four observables are independently quantified. -/
def spinCHSHValues (r : ℝ) : Set ℝ :=
  {s | ∃ a a' b b' : Bloch, UnitBloch a ∧ UnitBloch a' ∧
    UnitBloch b ∧ UnitBloch b' ∧ s = absCHSH r a a' b b'}

/-- Full maximum, rather than a sampled lower bound or a defined optimizer. -/
theorem maximum_spinCHSH (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    IsGreatest (spinCHSHValues r) (2*Real.sqrt 2*r) := by
  constructor
  · obtain ⟨ha,ha',hb,hb'⟩ := attaining_unit
    exact ⟨attainA,attainA',ex,ez,ha,ha',hb,hb',(absCHSH_attains r h0).symm⟩
  · rintro s ⟨a,a',b,b',ha,ha',hb,hb',rfl⟩
    exact absCHSH_upper r h0 a a' b b' ha ha' hb hb'

theorem violation_iff (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (∃ s ∈ spinCHSHValues r, 2 < s) ↔ 1/Real.sqrt 2 < r := by
  have hm := maximum_spinCHSH r h0 h1
  have hc : (2 : ℝ) < 2*Real.sqrt 2*r ↔ 1/Real.sqrt 2 < r := by
    rw [div_lt_iff₀ sqrt_two_pos]
    constructor <;> intro h <;> nlinarith
  constructor
  · rintro ⟨s,hs,hlt⟩
    exact hc.mp (lt_of_lt_of_le hlt (hm.2 hs))
  · intro h
    exact ⟨2*Real.sqrt 2*r,hm.1,hc.mpr h⟩

theorem maximum_at_zero : IsGreatest (spinCHSHValues 0) 0 := by
  simpa using maximum_spinCHSH 0 (by norm_num) (by norm_num)

theorem maximum_at_one : IsGreatest (spinCHSHValues 1) (2*Real.sqrt 2) := by
  simpa using maximum_spinCHSH 1 (by norm_num) (by norm_num)

theorem maximum_at_half : IsGreatest (spinCHSHValues (1/2)) (Real.sqrt 2) := by
  convert maximum_spinCHSH (1/2) (by norm_num) (by norm_num) using 1 <;> ring

theorem half_below_local_bound : Real.sqrt (2 : ℝ) < 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

theorem half_no_spin_violation : ∀ s ∈ spinCHSHValues (1/2), s < 2 := by
  intro s hs
  exact lt_of_le_of_lt (maximum_at_half.2 hs) half_below_local_bound

theorem maximum_at_four_fifths :
    IsGreatest (spinCHSHValues (4/5)) (8*Real.sqrt 2/5) := by
  convert maximum_spinCHSH (4/5) (by norm_num) (by norm_num) using 1 <;> ring

theorem four_fifths_above_local_bound : (2 : ℝ) < 8*Real.sqrt 2/5 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

theorem equality_endpoint :
    IsGreatest (spinCHSHValues (1/Real.sqrt 2)) 2 := by
  have hp := sqrt_two_pos
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hle : 1/Real.sqrt 2 ≤ (1 : ℝ) := by
    rw [div_le_iff₀ hp]
    nlinarith
  have hm := maximum_spinCHSH (1/Real.sqrt 2) (by positivity) hle
  have he : 2*Real.sqrt 2*(1/Real.sqrt 2) = (2 : ℝ) := by
    field_simp
  rwa [he] at hm

/-- Different optimization domain: four constant identity observables produce
2 even at r=0. This prevents reading the spin-only value as that maximum. -/
theorem constant_identity_CHSH (r : ℝ) :
    |(Matrix.trace (rho r *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (1+1) +
       (1 : CMatrix Qubit Qubit) ⊗ₖ (1-1)))).re| = 2 := by
  have hop : ((1 : CMatrix Qubit Qubit) ⊗ₖ (1+1) +
      (1 : CMatrix Qubit Qubit) ⊗ₖ (1-1)) =
        (2 : ℝ) • (1 : CMatrix Basis Basis) := by
    ext i j
    rcases i with ⟨i,k⟩
    rcases j with ⟨j,l⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      norm_num [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.ofNat_apply, Complex.real_smul]
  rw [hop, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, rho_trace]
  norm_num [Complex.real_smul]

end SixBirdsQGGR.Mediation.CHSH

/-! P1059 SOURCE ONLY. Minimal accepted ControlledSchur interface.
The local uniform Gram formula is literal, not inferred from magnitudes.
Its definitional identification with the accepted qualified SchurDual API is
in SpinCHSHQualifiedUniformGram.lean, outside this minimal dependency closure. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Mediation.CHSH

/-- Literal formula of SchurDual.uniformGram on the two-bit carrier. -/
def uniformGram (r : ℝ) : CMatrix Basis Basis :=
  (1-r) • (1 : CMatrix Basis Basis) + r • Matrix.vecMulVec czPhase (star czPhase)

theorem uniformGram_positive (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (uniformGram r).PosSemidef :=
  ((Matrix.PosSemidef.one : (1 : CMatrix Basis Basis).PosSemidef).smul
    (sub_nonneg.mpr h1)).add ((Matrix.posSemidef_vecMulVec_self_star czPhase).smul h0)

theorem czPhase_unit (i : Basis) : czPhase i * star (czPhase i) = 1 := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [czPhase]

theorem uniformGram_diagonal (r : ℝ) (i : Basis) : uniformGram r i i = 1 := by
  simp only [uniformGram, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    if_pos rfl, ite_true, Matrix.vecMulVec_apply, Pi.star_apply, czPhase_unit,
    Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- The actual uniform Schur channel on the normalized |++> density is rho.
The statement compares all complex entries, rather than a CHSH scalar. -/
theorem schur_uniform_plus (r : ℝ) :
    ControlledSchur.schur (uniformGram r) plusState = rho r := by
  ext i j
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp [ControlledSchur.schur, uniformGram, plusState, plusKet, rho,
      czKet, czPhase, Matrix.vecMulVec_apply, Matrix.one_apply, Complex.real_smul] <;> ring

theorem plusKet_product (i j : Qubit) :
    plusKet (i,j) = ((Real.sqrt 2/2 : ℝ) : ℂ) * ((Real.sqrt 2/2 : ℝ) : ℂ) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  apply Complex.ext <;> simp [plusKet, Complex.mul_re, Complex.mul_im] <;> nlinarith

/-- Same universal optimization, now written on the actual Schur output. -/
theorem maximum_schur_uniform_plus (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    IsGreatest
      {s : ℝ | ∃ a a' b b' : Bloch, UnitBloch a ∧ UnitBloch a' ∧
        UnitBloch b ∧ UnitBloch b' ∧
        s = |(Matrix.trace (ControlledSchur.schur (uniformGram r) plusState *
          chshOperator a a' b b')).re|}
      (2*Real.sqrt 2*r) := by
  rw [schur_uniform_plus]
  exact maximum_spinCHSH r h0 h1

universe u
variable {M : Type u} [Fintype M] [DecidableEq M]

/-- The physical bridge takes actual mediator/isometry data and the FULL
specified Gram equality. No output state or CHSH conclusion is assumed. -/
theorem actual_controlled_output (r : ℝ) (σ : Density M)
    (U : Basis → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hGram : ControlledSchur.gram σ.matrix U = uniformGram r) :
    partialTraceRight (ControlledSchur.controlled U *
      (plusState ⊗ₖ σ.matrix) * (ControlledSchur.controlled U)ᴴ) = rho r := by
  rw [ControlledSchur.partial_trace_schur, hGram, schur_uniform_plus]

theorem actual_kraus_output (r : ℝ) (σ : Density M)
    (U : Basis → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hGram : ControlledSchur.gram σ.matrix U = uniformGram r) :
    krausMap (ControlledSchur.channel σ U hU).operator plusState = rho r := by
  rw [ControlledSchur.channel_on_all_matrices, hGram, schur_uniform_plus]

theorem maximum_actual_controlled_output (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (σ : Density M) (U : Basis → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hGram : ControlledSchur.gram σ.matrix U = uniformGram r) :
    IsGreatest
      {s : ℝ | ∃ a a' b b' : Bloch, UnitBloch a ∧ UnitBloch a' ∧
        UnitBloch b ∧ UnitBloch b' ∧ s =
          |(Matrix.trace
            (partialTraceRight (ControlledSchur.controlled U *
              (plusState ⊗ₖ σ.matrix) * (ControlledSchur.controlled U)ᴴ) *
              chshOperator a a' b b')).re|}
      (2*Real.sqrt 2*r) := by
  rw [actual_controlled_output r σ U hU hGram]
  exact maximum_spinCHSH r h0 h1

end SixBirdsQGGR.Mediation.CHSH

/-! SOURCE audit requests only. No output is claimed to exist. -/
open SixBirdsQGGR.Mediation.CHSH
#check SixBirdsQGGR.Mediation.CHSH.lawful_spin
#check SixBirdsQGGR.Mediation.CHSH.rho_positive
#check SixBirdsQGGR.Mediation.CHSH.rho_trace
#check SixBirdsQGGR.Mediation.CHSH.correlation_trace
#check SixBirdsQGGR.Mediation.CHSH.pauli_correlation_matrix
#check SixBirdsQGGR.Mediation.CHSH.chsh_trace
#check SixBirdsQGGR.Mediation.CHSH.chsh_trace_im_zero
#check SixBirdsQGGR.Mediation.CHSH.signedCHSH_eq
#check SixBirdsQGGR.Mediation.CHSH.absCHSH_upper
#check SixBirdsQGGR.Mediation.CHSH.attaining_unit
#check SixBirdsQGGR.Mediation.CHSH.absCHSH_attains
#check SixBirdsQGGR.Mediation.CHSH.maximum_spinCHSH
#check SixBirdsQGGR.Mediation.CHSH.violation_iff
#check SixBirdsQGGR.Mediation.CHSH.equality_endpoint
#check SixBirdsQGGR.Mediation.CHSH.maximum_schur_uniform_plus
#check SixBirdsQGGR.Mediation.CHSH.maximum_actual_controlled_output
#print axioms SixBirdsQGGR.Mediation.CHSH.lawful_spin
#print axioms SixBirdsQGGR.Mediation.CHSH.spin_hermitian
#print axioms SixBirdsQGGR.Mediation.CHSH.spin_square
#print axioms SixBirdsQGGR.Mediation.CHSH.rho_positive
#print axioms SixBirdsQGGR.Mediation.CHSH.rho_trace
#print axioms SixBirdsQGGR.Mediation.CHSH.correlation_trace
#print axioms SixBirdsQGGR.Mediation.CHSH.correlation_eq
#print axioms SixBirdsQGGR.Mediation.CHSH.chshOperator_grouped
#print axioms SixBirdsQGGR.Mediation.CHSH.chsh_trace
#print axioms SixBirdsQGGR.Mediation.CHSH.chsh_trace_im_zero
#print axioms SixBirdsQGGR.Mediation.CHSH.pauli_correlation_matrix
#print axioms SixBirdsQGGR.Mediation.CHSH.yy_sign_control
#print axioms SixBirdsQGGR.Mediation.CHSH.signedCHSH_eq
#print axioms SixBirdsQGGR.Mediation.CHSH.dot3_sq_le
#print axioms SixBirdsQGGR.Mediation.CHSH.parallelogram
#print axioms SixBirdsQGGR.Mediation.CHSH.baseCHSH_sq_le
#print axioms SixBirdsQGGR.Mediation.CHSH.normSq_swapXZ
#print axioms SixBirdsQGGR.Mediation.CHSH.swapXZ_involution
#print axioms SixBirdsQGGR.Mediation.CHSH.baseCHSH_abs_le
#print axioms SixBirdsQGGR.Mediation.CHSH.absCHSH_upper
#print axioms SixBirdsQGGR.Mediation.CHSH.attaining_unit
#print axioms SixBirdsQGGR.Mediation.CHSH.baseCHSH_attains
#print axioms SixBirdsQGGR.Mediation.CHSH.absCHSH_attains
#print axioms SixBirdsQGGR.Mediation.CHSH.maximum_spinCHSH
#print axioms SixBirdsQGGR.Mediation.CHSH.violation_iff
#print axioms SixBirdsQGGR.Mediation.CHSH.maximum_at_zero
#print axioms SixBirdsQGGR.Mediation.CHSH.maximum_at_one
#print axioms SixBirdsQGGR.Mediation.CHSH.maximum_at_half
#print axioms SixBirdsQGGR.Mediation.CHSH.half_no_spin_violation
#print axioms SixBirdsQGGR.Mediation.CHSH.maximum_at_four_fifths
#print axioms SixBirdsQGGR.Mediation.CHSH.four_fifths_above_local_bound
#print axioms SixBirdsQGGR.Mediation.CHSH.equality_endpoint
#print axioms SixBirdsQGGR.Mediation.CHSH.constant_identity_CHSH
#print axioms SixBirdsQGGR.Mediation.CHSH.uniformGram_positive
#print axioms SixBirdsQGGR.Mediation.CHSH.uniformGram_diagonal
#print axioms SixBirdsQGGR.Mediation.CHSH.schur_uniform_plus
#print axioms SixBirdsQGGR.Mediation.CHSH.plusKet_product
#print axioms SixBirdsQGGR.Mediation.CHSH.maximum_schur_uniform_plus
#print axioms SixBirdsQGGR.Mediation.CHSH.actual_controlled_output
#print axioms SixBirdsQGGR.Mediation.CHSH.actual_kraus_output
#print axioms SixBirdsQGGR.Mediation.CHSH.maximum_actual_controlled_output

-- Instrumentation only. The preceding core/minimal-bridge/author-audit BODY ranges are literal.
set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.funBinderTypes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Mediation.CHSH do
    throwError "P1063 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Mediation.CHSH.Qubit, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.Basis, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.Bloch, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.dot3, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.normSq, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.UnitBloch, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.spin, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.ex, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.ey, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.ez, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.swapXZ, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.normSq_swapXZ, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.swapXZ_involution, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.spin_trace, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.spin_hermitian, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.spin_square, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.spin_ne_one, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.spin_ne_neg_one, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.lawful_spin, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.czPhase, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.czKet, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.plusKet, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.plusState, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.rho, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.czKet_normalized, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.plusKet_normalized, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.rho_trace, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.rho_positive, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.density, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.rho_zero, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.rho_one, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.correlation, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.correlation_trace, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.correlation_eq, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.pauli_correlation_matrix, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.yy_sign_control, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.chshOperator, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.chshOperator_grouped, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.signedCHSH, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.absCHSH, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.baseCHSH, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.chsh_trace, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.chsh_trace_im_zero, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.signedCHSH_eq, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.dot3_sq_le, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.parallelogram, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.baseCHSH_sq_le, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.baseCHSH_abs_le, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.absCHSH_upper, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.attainA, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.attainA', "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.sqrt_two_pos, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.attaining_unit, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.baseCHSH_attains, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.absCHSH_attains, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.spinCHSHValues, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.maximum_spinCHSH, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.violation_iff, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.maximum_at_zero, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.maximum_at_one, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.maximum_at_half, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.half_below_local_bound, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.half_no_spin_violation, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.maximum_at_four_fifths, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.four_fifths_above_local_bound, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.equality_endpoint, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.constant_identity_CHSH, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.uniformGram, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.CHSH.uniformGram_positive, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.czPhase_unit, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.uniformGram_diagonal, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.schur_uniform_plus, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.plusKet_product, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.maximum_schur_uniform_plus, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.actual_controlled_output, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.actual_kraus_output, "THEOREM"),
    (`SixBirdsQGGR.Mediation.CHSH.maximum_actual_controlled_output, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM"
    | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE"
    | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR"
    | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE"
    | .quotInfo _ => "QUOTIENT"
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P1063 missing explicit {n}"
    unless kindOf info == wanted do throwError "P1063 wrong explicit kind {n}: {kindOf info}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P1063 explicit declaration imported {n}"
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    if n.toString.startsWith "SixBirdsQGGR.Mediation.CHSH." && (env.getModuleIdxFor? n).isNone then
      let some info := env.checked.get.find? n | throwError "P1063 unchecked local export {n}"
      if info.isUnsafe || info.isPartial then throwError "P1063 unsafe/partial export {n}"
      let fullType ← Lean.Elab.Command.liftTermElabM do
        let f ← Lean.Meta.ppExpr info.type
        pure f.pretty
      roots := roots.push n
      logInfo m!"P1063_EXPORT:{(Json.mkObj [
        ("name",toJson n.toString),("kind",toJson (kindOf info)),
        ("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("full_type",toJson fullType),("module_idx_none",toJson true),
        ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]).compress}"
  for (n, _) in inventory do
    unless roots.contains n do throwError "P1063 missing explicit declaration in export enumeration {n}"
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P1063 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P1063 unexpected axiom {n}"
  logInfo m!"P1063_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1063_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1063_AUDIT:{(Json.mkObj [
    ("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
