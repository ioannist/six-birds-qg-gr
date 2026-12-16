import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.ControlledSchur
import SixBirdsQGGR.Foundation.TwoQubit
import SixBirdsQGGR.Foundation.Negativity

/-! SOURCE ONLY, P1060. Actual complex four-dimensional matrices, ordinary
trace, and the right-qubit partial transpose of Foundation.TwoQubit.
The protocol is preparation |++>, controlled Schur action with the ACTUAL
G=(1-r)I+r vv†, then PT and spectral/trace-norm readout. No regions or
tangents occur. The analytic parameter range is [0,1] × [0,pi].

Every spectral input below is constructed. In particular eigenvalues,
diagonalization, positivity, negativity and completeness are not record fields.
No PPT-sufficiency, SEP-operation or LOCC claim is made by this module.
This file has not been compiled; its proof scripts are proposed source.
-/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Mediation.UniformPhase

abbrev Four := Fin 4

def phaseVector (z : ℂ) : Four → ℂ := ![1, 1, 1, z]

/-- Literal uniform Gram, including every phase. -/
def gram (r : ℝ) (z : ℂ) : CMatrix Four Four :=
  (1-r) • (1 : CMatrix Four Four) +
    r • Matrix.vecMulVec (phaseVector z) (star (phaseVector z))

def state (r : ℝ) (z : ℂ) : CMatrix Four Four := (1/4 : ℝ) • gram r z

def plusInput : CMatrix Four Four := fun _ _ => (1/4 : ℂ)

def plusKet : Four → ℂ := fun _ => (1/2 : ℂ)

theorem plusInput_outer :
    plusInput = Matrix.vecMulVec plusKet (star plusKet) := by
  ext i j
  norm_num [plusInput, plusKet, Matrix.vecMulVec_apply]

theorem actual_schur_output (r : ℝ) (z : ℂ) :
    ControlledSchur.schur (gram r z) plusInput = state r z := by
  ext i j
  simp [ControlledSchur.schur, plusInput, state, Matrix.smul_apply,
    smul_eq_mul, mul_comm]

theorem gram_positive (r : ℝ) (z : ℂ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (gram r z).PosSemidef :=
  ((Matrix.PosSemidef.one : (1 : CMatrix Four Four).PosSemidef).smul
    (sub_nonneg.mpr hr1)).add
    ((Matrix.posSemidef_vecMulVec_self_star (phaseVector z)).smul hr0)

theorem phaseVector_unit (z : ℂ) (hz : z * star z = 1) (i : Four) :
    phaseVector z i * star (phaseVector z i) = 1 := by
  fin_cases i
  · change (1 : ℂ) * star (1 : ℂ) = 1
    simp
  · change (1 : ℂ) * star (1 : ℂ) = 1
    simp
  · change (1 : ℂ) * star (1 : ℂ) = 1
    simp
  · change z * star z = 1
    exact hz

theorem state_trace (r : ℝ) (z : ℂ) (hz : z * star z = 1) :
    Matrix.trace (state r z) = 1 := by
  have hd (i : Four) : gram r z i i = 1 := by
    simp only [gram, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      if_pos rfl, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Complex.real_smul]
    rw [phaseVector_unit z hz i]
    push_cast
    ring
  norm_num [state, Matrix.trace, Fin.sum_univ_succ, Matrix.smul_apply, hd,
    smul_eq_mul]

def density (r : ℝ) (z : ℂ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hz : z * star z = 1) : Density Four where
  matrix := state r z
  positive := (gram_positive r z hr0 hr1).smul (by norm_num : (0:ℝ) ≤ 1/4)
  trace_one := state_trace r z hz

def pt (r : ℝ) (z : ℂ) : CMatrix Four Four := TwoQubit.partialTranspose (state r z)

/-- Dense pure-state PT in order 00,01,10,11. It is not made block diagonal
by a fixed permutation. The final column's phase has the native convention. -/
def purePT (z : ℂ) : CMatrix Four Four :=
  (1/4 : ℝ) • !![1, 1, 1, 1;
                   1, 1, star z, star z;
                   1, z, 1, z;
                   1, z, star z, 1]

set_option maxHeartbeats 3000000 in
theorem pt_noise (r : ℝ) (z : ℂ) (hz : z * star z = 1) :
    pt r z = ((1-r)/4) • (1 : CMatrix Four Four) + r • purePT z := by
  have hz' : z * (starRingEnd ℂ) z = 1 := hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pt, TwoQubit.partialTranspose, TwoQubit.first, TwoQubit.second,
      TwoQubit.index, finProdFinEquiv, state, gram, phaseVector, purePT, Matrix.vecMulVec_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Pi.star_apply,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      hz', hz, smul_eq_mul] <;> push_cast <;> ring

def q (c s : ℝ) : ℂ := (c : ℂ) + (s : ℂ) * Complex.I

theorem q_unit (c s : ℝ) (hcircle : c^2+s^2=1) :
    q c s * star (q c s) = 1 := by
  apply Complex.ext <;>
    norm_num [q, Complex.mul_re, Complex.mul_im, pow_two] <;>
    nlinarith [hcircle]

theorem q_sq_unit (c s : ℝ) (hcircle : c^2+s^2=1) :
    (q c s)^2 * star ((q c s)^2) = 1 := by
  rw [star_pow]
  calc
    (q c s)^2 * (star (q c s))^2 = (q c s * star (q c s))^2 := by ring
    _ = 1 := by rw [q_unit c s hcircle]; norm_num

def k : ℝ := Real.sqrt 2 / 2

theorem k_sq : k^2 = 1/2 := by
  dsimp [k]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- Columns are (U†⊗Uᵀ)e00, (U†⊗Uᵀ)e11 and the transported phase-Bell
pair (e01 ± i e10)/sqrt(2), with U=H diag(1,conj(q)). This formula involves
no division by sin, cos, r, or an eigenvalue difference. -/
def eigenBasis (c s : ℝ) : CMatrix Four Four :=
  !![(1/2:ℂ), (1/2:ℂ), (k:ℂ)*(1+Complex.I)/2, (k:ℂ)*(1-Complex.I)/2;
     star (q c s)/2, -star (q c s)/2,
       (k:ℂ)*star (q c s)*(-1+Complex.I)/2,
       (k:ℂ)*star (q c s)*(-1-Complex.I)/2;
     q c s/2, -q c s/2,
       (k:ℂ)*q c s*(1-Complex.I)/2,
       (k:ℂ)*q c s*(1+Complex.I)/2;
     (1/2:ℂ), (1/2:ℂ), (k:ℂ)*(-1-Complex.I)/2, (k:ℂ)*(-1+Complex.I)/2]

def pureValues (c s : ℝ) : Four → ℝ := ![(1+c)/2, (1-c)/2, s/2, -s/2]

def values (r c s : ℝ) : Four → ℝ := fun i => (1-r)/4 + r*pureValues c s i

theorem values_display (r c s : ℝ) :
    values r c s = ![(1-r)/4+r*(1+c)/2, (1-r)/4+r*(1-c)/2,
      (1-r)/4+r*s/2, (1-r)/4-r*s/2] := by
  ext i
  fin_cases i <;> norm_num [values, pureValues] <;> ring

set_option maxHeartbeats 3000000 in
/-- Complete orthonormal columns, including the degenerate boundary cases. -/
theorem eigenBasis_left (c s : ℝ) (hcircle : c^2+s^2=1) :
    (eigenBasis c s)ᴴ * eigenBasis c s = 1 := by
  have hkc1 : k*(c^2+s^2) = k := by rw [hcircle, mul_one]
  have hkc : k^2*(c^2+s^2) = 1/2 := by rw [hcircle, mul_one, k_sq]
  have hk := k_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [eigenBasis, q, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Complex.div_re, Complex.div_im, pow_succ] <;>
    nlinarith [hcircle, hk, hkc1, hkc]

theorem eigenBasis_right (c s : ℝ) (hcircle : c^2+s^2=1) :
    eigenBasis c s * (eigenBasis c s)ᴴ = 1 :=
  mul_eq_one_comm.mp (eigenBasis_left c s hcircle)

theorem orthonormal_columns (c s : ℝ) (hcircle : c^2+s^2=1) (i j : Four) :
    (∑ a, star (eigenBasis c s a i) * eigenBasis c s a j) =
      if i=j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
    congrArg (fun A : CMatrix Four Four => A i j) (eigenBasis_left c s hcircle)

theorem complete_columns (c s : ℝ) (hcircle : c^2+s^2=1) (x : Four → ℂ) :
    eigenBasis c s *ᵥ ((eigenBasis c s)ᴴ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, eigenBasis_right c s hcircle, Matrix.one_mulVec]

set_option maxHeartbeats 3000000 in
/-- The nontrivial finite algebraic hinge: EVERY column is an eigenvector.
The polynomial consequences explicitly supplied to nlinarith are multiples
of the circle relation; there is no generic spectral target hypothesis. -/
theorem pure_eigen_equation (c s : ℝ) (hcircle : c^2+s^2=1) :
    purePT ((q c s)^2) * eigenBasis c s =
      eigenBasis c s * Matrix.diagonal (fun i => (pureValues c s i : ℂ)) := by
  have hk : k*(c^2+s^2)=k := by rw [hcircle, mul_one]
  have hcc : c*(c^2+s^2)=c := by rw [hcircle, mul_one]
  have hss : s*(c^2+s^2)=s := by rw [hcircle, mul_one]
  have hkcc : k*c*(c^2+s^2)=k*c := by rw [hcircle, mul_one]
  have hkss : k*s*(c^2+s^2)=k*s := by rw [hcircle, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [purePT, eigenBasis, pureValues, q, Matrix.mul_apply,
      Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.smul_apply, Fin.sum_univ_succ,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      smul_eq_mul, pow_succ] <;>
    nlinarith [hcircle, hk, hcc, hss, hkcc, hkss]

theorem eigen_equation (r c s : ℝ) (hcircle : c^2+s^2=1) :
    pt r ((q c s)^2) * eigenBasis c s =
      eigenBasis c s * Matrix.diagonal (fun i => (values r c s i : ℂ)) := by
  rw [pt_noise r _ (q_sq_unit c s hcircle), Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    pure_eigen_equation c s hcircle]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    values, smul_eq_mul, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- Full similarity, hence multiplicities and zero/degenerate modes retained. -/
theorem diagonalization (r c s : ℝ) (hcircle : c^2+s^2=1) :
    pt r ((q c s)^2) = eigenBasis c s *
      Matrix.diagonal (fun i => (values r c s i : ℂ)) * (eigenBasis c s)ᴴ := by
  calc
    _ = pt r ((q c s)^2) * (eigenBasis c s * (eigenBasis c s)ᴴ) := by
      rw [eigenBasis_right c s hcircle, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, eigen_equation r c s hcircle]

theorem hermitian (r c s : ℝ) (hcircle : c^2+s^2=1) :
    (pt r ((q c s)^2)).IsHermitian := by
  have hstar : star (fun i : Four => (values r c s i : ℂ)) =
      (fun i : Four => (values r c s i : ℂ)) := by
    funext i
    change star (values r c s i : ℂ) = (values r c s i : ℂ)
    exact Complex.conj_ofReal _
  rw [diagonalization r c s hcircle]
  change (_ * _ * _)ᴴ = _
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose]
  rw [hstar]
  simp [Matrix.mul_assoc]

theorem charpoly (r c s : ℝ) (hcircle : c^2+s^2=1) :
    (pt r ((q c s)^2)).charpoly =
      ∏ i, (Polynomial.X-Polynomial.C (values r c s i : ℂ)) := by
  rw [diagonalization r c s hcircle, Matrix.charpoly_mul_comm]
  rw [← Matrix.mul_assoc, eigenBasis_left c s hcircle, Matrix.one_mul,
    Matrix.charpoly_diagonal]

theorem psd_iff_values (r c s : ℝ) (hcircle : c^2+s^2=1) :
    (pt r ((q c s)^2)).PosSemidef ↔ ∀ i, 0 ≤ values r c s i := by
  constructor
  · intro h i
    have hh := h.conjTranspose_mul_mul_same (eigenBasis c s)
    rw [diagonalization r c s hcircle] at hh
    have he : (eigenBasis c s)ᴴ *
        (eigenBasis c s * Matrix.diagonal (fun i => (values r c s i : ℂ)) *
          (eigenBasis c s)ᴴ) * eigenBasis c s =
          Matrix.diagonal (fun i => (values r c s i : ℂ)) := by
      calc
        _ = ((eigenBasis c s)ᴴ * eigenBasis c s) *
            Matrix.diagonal (fun i => (values r c s i : ℂ)) *
            ((eigenBasis c s)ᴴ * eigenBasis c s) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [eigenBasis_left c s hcircle, Matrix.one_mul, Matrix.mul_one]
    rw [he] at hh
    exact Complex.zero_le_real.mp ((Matrix.posSemidef_diagonal_iff.mp hh) i)
  · intro h
    rw [diagonalization r c s hcircle]
    have hd : (Matrix.diagonal (fun i => (values r c s i : ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (h i))
    exact hd.mul_mul_conjTranspose_same (eigenBasis c s)

theorem first_three_nonneg (r c s : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs0 : 0 ≤ s)
    (i : Four) (hi : i ≠ 3) : 0 ≤ values r c s i := by
  have ha : 0 ≤ 1-r := sub_nonneg.mpr hr1
  have hb : 0 ≤ r*(1+c) := mul_nonneg hr0 (by linarith)
  have hc : 0 ≤ r*(1-c) := mul_nonneg hr0 (by linarith)
  have hd : 0 ≤ r*s := mul_nonneg hr0 hs0
  fin_cases i
  · change 0 ≤ (1-r)/4 + r*((1+c)/2)
    nlinarith
  · change 0 ≤ (1-r)/4 + r*((1-c)/2)
    nlinarith
  · change 0 ≤ (1-r)/4 + r*(s/2)
    nlinarith
  · exact (hi (Fin.ext rfl)).elim

theorem threshold (r c s : ℝ) (hcircle : c^2+s^2=1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hs0 : 0 ≤ s) :
    (pt r ((q c s)^2)).PosSemidef ↔ r ≤ 1/(1+2*s) := by
  rw [psd_iff_values r c s hcircle]
  have hd : 0 < 1+2*s := by linarith
  rw [le_div_iff₀ hd]
  constructor
  · intro h
    have h3 := h 3
    change 0 ≤ (1-r)/4 + r*(-s/2) at h3
    nlinarith
  · intro h i
    by_cases hi : i=3
    · subst i
      change 0 ≤ (1-r)/4 + r*(-s/2)
      nlinarith
    · exact first_three_nonneg r c s hr0 hr1 hc0 hc1 hs0 i hi

/-- Intrinsic negativity, not a definition of the requested answer. The
standard Hermitian trace-norm theorem consumes the FULL charpoly factorization. -/
theorem intrinsic_negativity (r c s : ℝ) (hcircle : c^2+s^2=1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hs0 : 0 ≤ s) :
    SixBirdsQGGR.negativity (pt r ((q c s)^2)) = max 0 ((r*(1+2*s)-1)/4) := by
  have ht : Matrix.trace (pt r ((q c s)^2)) = 1 := by
    rw [pt, TwoQubit.trace_partialTranspose, state_trace r _ (q_sq_unit c s hcircle)]
  rw [negativity_of_charpoly _ (hermitian r c s hcircle) ht (values r c s)
    (charpoly r c s hcircle)]
  have h0 := first_three_nonneg r c s hr0 hr1 hc0 hc1 hs0 0 (by decide)
  have h1 := first_three_nonneg r c s hr0 hr1 hc0 hc1 hs0 1 (by decide)
  have h2 := first_three_nonneg r c s hr0 hr1 hc0 hc1 hs0 2 (by decide)
  rw [Fin.sum_univ_four]
  rw [max_eq_left (neg_nonpos.mpr h0), max_eq_left (neg_nonpos.mpr h1),
    max_eq_left (neg_nonpos.mpr h2)]
  simp only [zero_add, add_zero]
  congr 1
  change -((1-r)/4 + r*(-s/2)) = (r*(1+2*s)-1)/4
  ring

def phase (φ : ℝ) : ℂ := Complex.exp ((φ : ℂ)*Complex.I)

theorem q_half_exp (φ : ℝ) :
    q (Real.cos (φ/2)) (Real.sin (φ/2)) = Complex.exp (((φ/2:ℝ):ℂ)*Complex.I) := by
  rw [Complex.exp_mul_I]
  simp only [q, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem phase_half (φ : ℝ) :
    (q (Real.cos (φ/2)) (Real.sin (φ/2)))^2 = phase φ := by
  rw [q_half_exp, pow_two, ← Complex.exp_add]
  unfold phase
  congr 1
  push_cast
  ring

theorem phase_unit (φ : ℝ) : phase φ * star (phase φ) = 1 := by
  rw [← phase_half φ]
  apply q_sq_unit
  nlinarith [Real.sin_sq_add_cos_sq (φ/2)]

def originalDensity (r φ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : Density Four :=
  density r (phase φ) hr0 hr1 (phase_unit φ)

theorem originalDensity_schur (r φ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (originalDensity r φ hr0 hr1).matrix =
      ControlledSchur.schur (gram r (phase φ)) plusInput :=
  (actual_schur_output r (phase φ)).symm

theorem half_circle (φ : ℝ) :
    (Real.cos (φ/2))^2+(Real.sin (φ/2))^2=1 := by
  nlinarith [Real.sin_sq_add_cos_sq (φ/2)]

theorem half_nonneg (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi) :
    0 ≤ Real.cos (φ/2) ∧ 0 ≤ Real.sin (φ/2) := by
  constructor
  · apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [Real.pi_pos]
  · apply Real.sin_nonneg_of_mem_Icc
    constructor <;> linarith [Real.pi_pos]

theorem abs_half_sin (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi) :
    |Real.sin (φ/2)| = Real.sin (φ/2) :=
  abs_of_nonneg (half_nonneg φ hφ0 hφ1).2

/-- Original analytic spectrum: actual exponentials, complete explicit basis,
all parameters, and multiplicities. No positivity assumptions are needed for
the algebraic diagonalization itself. -/
theorem original_spectrum (r φ : ℝ) :
    let W := eigenBasis (Real.cos (φ/2)) (Real.sin (φ/2))
    let d := values r (Real.cos (φ/2)) (Real.sin (φ/2))
    Wᴴ*W=1 ∧ W*Wᴴ=1 ∧
      pt r (phase φ) = W*Matrix.diagonal (fun i => (d i:ℂ))*Wᴴ ∧
      (pt r (phase φ)).charpoly = ∏ i, (Polynomial.X-Polynomial.C (d i:ℂ)) := by
  dsimp
  rw [← phase_half φ]
  exact ⟨eigenBasis_left _ _ (half_circle φ), eigenBasis_right _ _ (half_circle φ),
    diagonalization _ _ _ (half_circle φ), charpoly _ _ _ (half_circle φ)⟩

theorem original_threshold (r φ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi) :
    (pt r (phase φ)).PosSemidef ↔ r ≤ 1/(1+2*Real.sin (φ/2)) := by
  rw [← phase_half φ]
  exact threshold _ _ _ (half_circle φ) hr0 hr1 (half_nonneg φ hφ0 hφ1).1
    (Real.cos_le_one _) (half_nonneg φ hφ0 hφ1).2

theorem original_negativity (r φ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi) :
    SixBirdsQGGR.negativity (pt r (phase φ)) =
      max 0 ((r*(1+2*Real.sin (φ/2))-1)/4) := by
  rw [← phase_half φ]
  exact intrinsic_negativity _ _ _ (half_circle φ) hr0 hr1
    (half_nonneg φ hφ0 hφ1).1 (Real.cos_le_one _) (half_nonneg φ hφ0 hφ1).2

theorem r_zero_values (c s : ℝ) : values 0 c s = fun _ => 1/4 := by
  ext i
  simp [values]

theorem r_one_values (c s : ℝ) : values 1 c s = pureValues c s := by
  ext i
  simp [values]

theorem phase_zero_values (r : ℝ) :
    values r (Real.cos (0/2)) (Real.sin (0/2)) =
      ![(1+3*r)/4, (1-r)/4, (1-r)/4, (1-r)/4] := by
  ext i
  fin_cases i <;> norm_num [values, pureValues] <;> ring

theorem phase_pi_values (r : ℝ) :
    values r (Real.cos (Real.pi/2)) (Real.sin (Real.pi/2)) =
      ![(1+r)/4, (1+r)/4, (1+r)/4, (1-3*r)/4] := by
  ext i
  fin_cases i <;> norm_num [values, pureValues] <;> ring

theorem phase_zero_negativity (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    SixBirdsQGGR.negativity (pt r (phase 0)) = 0 := by
  rw [original_negativity r 0 hr0 hr1 le_rfl Real.pi_pos.le]
  apply max_eq_left
  norm_num <;> linarith

theorem phase_pi_negativity (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    SixBirdsQGGR.negativity (pt r (phase Real.pi)) = max 0 ((3*r-1)/4) := by
  rw [original_negativity r Real.pi hr0 hr1 Real.pi_pos.le le_rfl]
  norm_num <;> congr 1 <;> ring

theorem phase_zero_threshold (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (pt r (phase 0)).PosSemidef := by
  rw [original_threshold r 0 hr0 hr1 le_rfl Real.pi_pos.le]
  simpa using hr1

theorem phase_pi_threshold (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (pt r (phase Real.pi)).PosSemidef ↔ r ≤ 1/3 := by
  rw [original_threshold r Real.pi hr0 hr1 Real.pi_pos.le le_rfl]
  norm_num

theorem phase_pi_half_negativity :
    SixBirdsQGGR.negativity (pt (1/2) (phase Real.pi)) = 1/8 := by
  rw [phase_pi_negativity _ (by norm_num) (by norm_num)]
  norm_num

theorem phase_pi_four_fifths_negativity :
    SixBirdsQGGR.negativity (pt (4/5) (phase Real.pi)) = 7/20 := by
  rw [phase_pi_negativity _ (by norm_num) (by norm_num)]
  norm_num

theorem r_zero_negativity (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi) :
    SixBirdsQGGR.negativity (pt 0 (phase φ)) = 0 := by
  rw [original_negativity 0 φ le_rfl (by norm_num) hφ0 hφ1]
  norm_num

theorem r_one_negativity (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi) :
    SixBirdsQGGR.negativity (pt 1 (phase φ)) = Real.sin (φ/2)/2 := by
  rw [original_negativity 1 φ (by norm_num) le_rfl hφ0 hφ1]
  have hs := (half_nonneg φ hφ0 hφ1).2
  have he : (1*(1+2*Real.sin (φ/2))-1)/4 = Real.sin (φ/2)/2 := by ring
  rw [he, max_eq_right (by positivity)]

/-- Exact analytic representative of the rational control, not a surrogate
for the all-parameter analytic theorem above. -/
def controlPhase : ℝ := 2*Real.arcsin (3/5)

theorem controlPhase_range : 0 ≤ controlPhase ∧ controlPhase ≤ Real.pi := by
  have h0 : 0 ≤ Real.arcsin (3/5:ℝ) := Real.arcsin_nonneg.mpr (by norm_num)
  have h1 := Real.arcsin_le_pi_div_two (3/5:ℝ)
  constructor <;> dsimp [controlPhase] <;> linarith

theorem controlPhase_half :
    Real.cos (controlPhase/2) = 4/5 ∧ Real.sin (controlPhase/2) = 3/5 := by
  have he : controlPhase/2 = Real.arcsin (3/5:ℝ) := by dsimp [controlPhase]; ring
  rw [he]
  constructor
  · rw [Real.cos_arcsin]
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  · exact Real.sin_arcsin (by norm_num) (by norm_num)

theorem control_phase_complex : phase controlPhase = (7/25:ℂ)+(24/25:ℂ)*Complex.I := by
  rw [← phase_half controlPhase, controlPhase_half.1, controlPhase_half.2]
  norm_num [q, pow_two, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem control_values :
    values (1/2) (Real.cos (controlPhase/2)) (Real.sin (controlPhase/2)) =
      ![23/40, 7/40, 11/40, -1/40] := by
  rw [controlPhase_half.1, controlPhase_half.2]
  ext i
  fin_cases i <;> norm_num [values, pureValues]

theorem control_charpoly :
    (pt (1/2) (phase controlPhase)).charpoly =
      ∏ i : Four, (Polynomial.X-Polynomial.C
        ((![23/40, 7/40, 11/40, -1/40] : Four → ℝ) i : ℂ)) := by
  have h := (original_spectrum (1/2) controlPhase).2.2.2
  rw [control_values] at h
  exact h

theorem control_npt : ¬ (pt (1/2) (phase controlPhase)).PosSemidef := by
  rw [original_threshold _ _ (by norm_num) (by norm_num)
    controlPhase_range.1 controlPhase_range.2, controlPhase_half.2]
  norm_num

theorem control_negativity :
    SixBirdsQGGR.negativity (pt (1/2) (phase controlPhase)) = 1/40 := by
  rw [original_negativity _ _ (by norm_num) (by norm_num)
    controlPhase_range.1 controlPhase_range.2, controlPhase_half.2]
  norm_num

/-- The obsolete boundary admits this actual NPT state. -/
theorem obsolete_boundary_rejected :
    (1/2:ℝ) ≤ 1/Real.sqrt (1+8*(Real.sin (controlPhase/2))^2) ∧
      ¬ (pt (1/2) (phase controlPhase)).PosSemidef := by
  refine ⟨?_, control_npt⟩
  rw [controlPhase_half.2]
  have hp : 0 < Real.sqrt (1+8*(3/5:ℝ)^2) := Real.sqrt_pos.mpr (by norm_num)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1+8*(3/5:ℝ)^2)
  rw [le_div_iff₀ hp]
  nlinarith

end SixBirdsQGGR.Mediation.UniformPhase
-- Future audit source only. Substitute the actual accepted module import after
-- Root independently captures its genuine dependency closure. Do not run this
-- file as a workaround for the execution policy.

#print SixBirdsQGGR.Mediation.UniformPhase.original_spectrum
#print SixBirdsQGGR.Mediation.UniformPhase.original_threshold
#print SixBirdsQGGR.Mediation.UniformPhase.original_negativity
#print SixBirdsQGGR.Mediation.UniformPhase.originalDensity_schur
#print SixBirdsQGGR.Mediation.UniformPhase.eigenBasis
#print SixBirdsQGGR.Mediation.UniformPhase.orthonormal_columns
#print SixBirdsQGGR.Mediation.UniformPhase.complete_columns
#print SixBirdsQGGR.Mediation.UniformPhase.control_charpoly
#print SixBirdsQGGR.Mediation.UniformPhase.obsolete_boundary_rejected

#print axioms SixBirdsQGGR.traceNorm_hermitian
#print axioms SixBirdsQGGR.negativity_of_charpoly
#print axioms SixBirdsQGGR.Mediation.UniformPhase.actual_schur_output
#print axioms SixBirdsQGGR.Mediation.UniformPhase.pt_noise
#print axioms SixBirdsQGGR.Mediation.UniformPhase.eigenBasis_left
#print axioms SixBirdsQGGR.Mediation.UniformPhase.eigenBasis_right
#print axioms SixBirdsQGGR.Mediation.UniformPhase.pure_eigen_equation
#print axioms SixBirdsQGGR.Mediation.UniformPhase.eigen_equation
#print axioms SixBirdsQGGR.Mediation.UniformPhase.diagonalization
#print axioms SixBirdsQGGR.Mediation.UniformPhase.charpoly
#print axioms SixBirdsQGGR.Mediation.UniformPhase.psd_iff_values
#print axioms SixBirdsQGGR.Mediation.UniformPhase.intrinsic_negativity
#print axioms SixBirdsQGGR.Mediation.UniformPhase.phase_half
#print axioms SixBirdsQGGR.Mediation.UniformPhase.original_spectrum
#print axioms SixBirdsQGGR.Mediation.UniformPhase.original_threshold
#print axioms SixBirdsQGGR.Mediation.UniformPhase.original_negativity
#print axioms SixBirdsQGGR.Mediation.UniformPhase.originalDensity_schur
#print axioms SixBirdsQGGR.Mediation.UniformPhase.controlPhase_range
#print axioms SixBirdsQGGR.Mediation.UniformPhase.controlPhase_half
#print axioms SixBirdsQGGR.Mediation.UniformPhase.control_phase_complex
#print axioms SixBirdsQGGR.Mediation.UniformPhase.control_charpoly
#print axioms SixBirdsQGGR.Mediation.UniformPhase.control_npt
#print axioms SixBirdsQGGR.Mediation.UniformPhase.control_negativity
#print axioms SixBirdsQGGR.Mediation.UniformPhase.obsolete_boundary_rejected

-- Instrumentation only. All485science lines and exact retained critical-print ranges are literal.
set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.funBinderTypes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Mediation.UniformPhase do
    throwError "P1066 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Mediation.UniformPhase.Four, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.phaseVector, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.gram, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.state, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.plusInput, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.plusKet, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.plusInput_outer, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.actual_schur_output, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.gram_positive, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.phaseVector_unit, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.state_trace, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.density, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.pt, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.purePT, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.pt_noise, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.q, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.q_unit, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.q_sq_unit, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.k, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.k_sq, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.eigenBasis, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.pureValues, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.values, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.values_display, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.eigenBasis_left, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.eigenBasis_right, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.orthonormal_columns, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.complete_columns, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.pure_eigen_equation, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.eigen_equation, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.diagonalization, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.hermitian, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.charpoly, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.psd_iff_values, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.first_three_nonneg, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.threshold, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.intrinsic_negativity, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.phase, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.q_half_exp, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.phase_half, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.phase_unit, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.originalDensity, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.originalDensity_schur, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.half_circle, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.half_nonneg, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.abs_half_sin, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.original_spectrum, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.original_threshold, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.original_negativity, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.r_zero_values, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.r_one_values, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.phase_zero_values, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.phase_pi_values, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.phase_zero_negativity, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.phase_pi_negativity, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.phase_zero_threshold, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.phase_pi_threshold, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.phase_pi_half_negativity, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.phase_pi_four_fifths_negativity, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.r_zero_negativity, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.r_one_negativity, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.controlPhase, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.UniformPhase.controlPhase_range, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.controlPhase_half, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.control_phase_complex, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.control_values, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.control_charpoly, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.control_npt, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.control_negativity, "THEOREM"),
    (`SixBirdsQGGR.Mediation.UniformPhase.obsolete_boundary_rejected, "THEOREM")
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
    let some info := env.checked.get.find? n | throwError "P1066 missing explicit {n}"
    unless kindOf info == wanted do throwError "P1066 wrong explicit kind {n}: {kindOf info}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P1066 explicit declaration imported {n}"
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    if n.toString.startsWith "SixBirdsQGGR.Mediation.UniformPhase." && (env.getModuleIdxFor? n).isNone then
      let some info := env.checked.get.find? n | throwError "P1066 unchecked local export {n}"
      if info.isUnsafe || info.isPartial then throwError "P1066 unsafe/partial export {n}"
      let fullType ← Lean.Elab.Command.liftTermElabM do
        let f ← Lean.Meta.ppExpr info.type
        pure f.pretty
      roots := roots.push n
      logInfo m!"P1066_EXPORT:{(Json.mkObj [
        ("name",toJson n.toString),("kind",toJson (kindOf info)),
        ("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("full_type",toJson fullType),("module_idx_none",toJson true),
        ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]).compress}"
  for (n, _) in inventory do
    unless roots.contains n do throwError "P1066 missing explicit declaration in export enumeration {n}"
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P1066 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P1066 unexpected axiom {n}"
  logInfo m!"P1066_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1066_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1066_AUDIT:{(Json.mkObj [
    ("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
