import SixBirdsQGGR.Foundation.Quantum

/-! P2725 UNEXECUTED SOURCE. Exact analytic two-controlled-phase law.
Every scalar and two-by-two rotation is constructed from the original
unit-modulus lambda with nonpositive real part. No conjugator, denominator
bound, root matrix or CNOT equality is an input. This packet contains no
Weyl/native-mediator implementation or external physical-admission claim. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.PhaseToCnot

abbrev Q := Fin 2
abbrev Pair := Q × Q

def two (z w x y : ℂ) : CMatrix Q Q := fun i j =>
  if i=0 then (if j=0 then z else w) else (if j=0 then x else y)

def X : CMatrix Q Q := two 0 1 1 0
def p (zeta : ℂ) : ℝ := 1 / (1-zeta.re)
def a (zeta : ℂ) : ℝ := Real.sqrt (p zeta)
def b (zeta : ℂ) : ℝ := Real.sqrt (1-p zeta)
def alpha (zeta : ℂ) : ℝ := p zeta * zeta.im
def beta (zeta : ℂ) : ℂ := ⟨-(a zeta*b zeta)*zeta.im, (a zeta*b zeta)*(1-zeta.re)⟩
def q (zeta : ℂ) : ℝ := Real.sqrt (2*(1+(beta zeta).re))
def V (zeta : ℂ) : CMatrix Q Q := two (a zeta) (-(b zeta : ℂ)) (b zeta) (a zeta)
def D (zeta : ℂ) : CMatrix Q Q := two 1 0 0 zeta
def K (zeta : ℂ) : CMatrix Q Q := D zeta * V zeta * D zeta * (V zeta)ᴴ
def H (zeta : ℂ) : CMatrix Q Q := two (-(alpha zeta : ℂ)) (beta zeta) (star (beta zeta)) (alpha zeta)
def N (zeta : ℂ) : CMatrix Q Q := 1 + X * H zeta
def R (zeta : ℂ) : CMatrix Q Q := (q zeta)⁻¹ • N zeta
def phaseFactor (zeta : ℂ) : ℂ := -Complex.I * star zeta
def P (zeta : ℂ) : CMatrix Q Q := two 1 0 0 (phaseFactor zeta)

theorem denominator_positive (zeta : ℂ) (hc : zeta.re ≤ 0) : 0 < 1-zeta.re := by linarith

theorem p_positive (zeta : ℂ) (hc : zeta.re ≤ 0) : 0 < p zeta :=
  one_div_pos.mpr (denominator_positive zeta hc)

theorem p_le_one (zeta : ℂ) (hc : zeta.re ≤ 0) : p zeta ≤ 1 := by
  change 1/(1-zeta.re) ≤ (1 : ℝ)
  apply (div_le_iff₀ (denominator_positive zeta hc)).2
  linarith

theorem p_cancel (zeta : ℂ) (hc : zeta.re ≤ 0) : p zeta*(1-zeta.re)=1 := by
  exact div_mul_cancel₀ 1 (ne_of_gt (denominator_positive zeta hc))

theorem a_nonnegative (zeta : ℂ) : 0 ≤ a zeta := Real.sqrt_nonneg _
theorem b_nonnegative (zeta : ℂ) : 0 ≤ b zeta := Real.sqrt_nonneg _

theorem a_positive (zeta : ℂ) (hc : zeta.re ≤ 0) : 0 < a zeta :=
  Real.sqrt_pos.mpr (p_positive zeta hc)

theorem a_square (zeta : ℂ) (hc : zeta.re ≤ 0) : a zeta ^ 2 = p zeta :=
  Real.sq_sqrt (le_of_lt (p_positive zeta hc))

theorem b_square (zeta : ℂ) (hc : zeta.re ≤ 0) : b zeta ^ 2 = 1-p zeta :=
  Real.sq_sqrt (sub_nonneg.mpr (p_le_one zeta hc))

theorem root_normalization (zeta : ℂ) (hc : zeta.re ≤ 0) : a zeta ^ 2+b zeta ^ 2=1 := by
  rw [a_square zeta hc, b_square zeta hc]
  ring

theorem unit_coordinates (zeta : ℂ) (hn : Complex.normSq zeta=1) : zeta.re^2+zeta.im^2=1 := by
  simpa only [Complex.normSq_apply, pow_two] using hn

theorem p_lower_half (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) : 1/2 ≤ p zeta := by
  have hu := unit_coordinates zeta hn
  have hl : -1 ≤ zeta.re := by nlinarith [sq_nonneg zeta.im]
  change (1/2 : ℝ) ≤ 1/(1-zeta.re)
  apply (le_div_iff₀ (denominator_positive zeta hc)).2
  linarith

theorem alpha_beta_normalization (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) :
    alpha zeta ^ 2 + Complex.normSq (beta zeta) = 1 := by
  have hu := unit_coordinates zeta hn
  have hs : zeta.im^2=1-zeta.re^2 := by nlinarith
  have ht : zeta.im^2+(1-zeta.re)^2=2*(1-zeta.re) := by nlinarith
  calc
    _ = p zeta ^ 2*zeta.im^2 + a zeta ^ 2*b zeta ^ 2*(zeta.im^2+(1-zeta.re)^2) := by
      simp only [alpha, beta, Complex.normSq_apply]
      ring
    _ = p zeta ^ 2*zeta.im^2+p zeta*(1-p zeta)*(zeta.im^2+(1-zeta.re)^2) := by
      rw [a_square zeta hc, b_square zeta hc]
    _ = p zeta ^ 2*(1-zeta.re^2)+p zeta*(1-p zeta)*(2*(1-zeta.re)) := by rw [ht, hs]
    _ = (p zeta*(1-zeta.re))*(p zeta*(1+zeta.re)+2*(1-p zeta)) := by ring
    _ = p zeta*(1+zeta.re)+2*(1-p zeta) := by rw [p_cancel zeta hc, one_mul]
    _ = 2-p zeta*(1-zeta.re) := by ring
    _ = 1 := by rw [p_cancel zeta hc]; ring

theorem q_argument_lower_bound (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) :
    1 ≤ 2*(1+(beta zeta).re) := by
  have hu := unit_coordinates zeta hn
  have hab0 : 0 ≤ a zeta*b zeta := mul_nonneg (a_nonnegative zeta) (b_nonnegative zeta)
  have hab : a zeta*b zeta ≤ 1/2 := by
    have ht := root_normalization zeta hc
    nlinarith [sq_nonneg (a zeta-b zeta)]
  have hs : zeta.im ≤ 1 := by nlinarith [sq_nonneg zeta.re]
  have hm : a zeta*b zeta*zeta.im ≤ 1/2 :=
    le_trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hab0) hab
  change 1 ≤ 2*(1+(-(a zeta*b zeta)*zeta.im))
  linarith

theorem q_positive (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) : 0 < q zeta := by
  apply Real.sqrt_pos.mpr
  have hb := q_argument_lower_bound zeta hn hc
  linarith

theorem q_square (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) :
    q zeta ^ 2=2*(1+(beta zeta).re) :=
  Real.sq_sqrt (by have hb := q_argument_lower_bound zeta hn hc; linarith)

theorem X_adjoint : Xᴴ=X := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [X, two, Matrix.conjTranspose_apply]

theorem X_square : X*X=(1 : CMatrix Q Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X, two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem V_valid (zeta : ℂ) (hc : zeta.re ≤ 0) : IsEncoding (V zeta) := by
  have ht := root_normalization zeta hc
  change (V zeta)ᴴ * V zeta = 1
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [V, two, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply, Complex.star_def, Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem V_right (zeta : ℂ) (hc : zeta.re ≤ 0) : V zeta*(V zeta)ᴴ=1 :=
  mul_eq_one_comm.mp (V_valid zeta hc)

theorem D_valid (zeta : ℂ) (hn : Complex.normSq zeta=1) : IsEncoding (D zeta) := by
  have hu := unit_coordinates zeta hn
  change (D zeta)ᴴ * D zeta = 1
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [D, two, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply, Complex.star_def, Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem K_formula (zeta : ℂ) (hc : zeta.re ≤ 0) :
    K zeta = two ((p zeta : ℂ)+(1-(p zeta : ℂ))*zeta)
      (((a zeta*b zeta : ℝ) : ℂ)*(1-zeta)) (zeta*((a zeta*b zeta : ℝ) : ℂ)*(1-zeta))
      ((1-(p zeta : ℂ))*zeta+(p zeta : ℂ)*zeta^2) := by
  have ha : (a zeta : ℂ)^2=(p zeta : ℂ) := by exact_mod_cast a_square zeta hc
  have hb : (b zeta : ℂ)^2=(1-(p zeta : ℂ)) := by exact_mod_cast b_square zeta hc
  calc
    _ = two ((a zeta : ℂ)^2+(b zeta : ℂ)^2*zeta)
      ((a zeta : ℂ)*(b zeta : ℂ)*(1-zeta)) (zeta*(a zeta : ℂ)*(b zeta : ℂ)*(1-zeta))
      ((b zeta : ℂ)^2*zeta+(a zeta : ℂ)^2*zeta^2) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [K, D, V, two, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fin.sum_univ_two, Complex.star_def] <;> ring <;> simp
    _ = _ := by
      rw [ha, hb]
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        norm_num only [two, ite_true, ite_false, Complex.ofReal_mul,
          Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
          Complex.one_re, Complex.one_im, pow_two] <;> ring

theorem K_eq_scalar_H (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) :
    K zeta = (Complex.I*zeta) • H zeta := by
  have hu := unit_coordinates zeta hn
  have hp : 1-p zeta+p zeta*zeta.re=0 := by have ht := p_cancel zeta hc; nlinarith
  rw [K_formula zeta hc]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [H, two, alpha, beta, Matrix.smul_apply, smul_eq_mul, pow_two,
      Complex.star_def, Complex.mul_re, Complex.mul_im] <;>
    solve
    | ring
    | linear_combination zeta.re*hp-p zeta*hu
    | linear_combination zeta.im*hp
    | linear_combination -(a zeta*b zeta)*hu
    | linear_combination zeta.re*hp

theorem K_trace (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) :
    Matrix.trace (K zeta)=0 := by
  rw [K_eq_scalar_H zeta hn hc]
  simp [Matrix.trace, Fin.sum_univ_two, H, two, Matrix.smul_apply, smul_eq_mul]

theorem H_adjoint (zeta : ℂ) : (H zeta)ᴴ=H zeta := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, two, Matrix.conjTranspose_apply, Complex.star_def]

theorem H_square (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) : H zeta*H zeta=1 := by
  have ht := alpha_beta_normalization zeta hn hc
  have hz : (alpha zeta : ℂ)^2+beta zeta*star (beta zeta)=1 := by
    apply Complex.ext <;>
      norm_num [Complex.star_def, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two] at * <;>
      nlinarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  all_goals
    solve
    | ring
    | simpa only [Complex.star_def, pow_two, mul_comm, add_comm] using hz

theorem H_valid (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) : IsEncoding (H zeta) := by
  change (H zeta)ᴴ*H zeta=1
  rw [H_adjoint, H_square zeta hn hc]

theorem K_valid (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) : IsEncoding (K zeta) := by
  have hu := unit_coordinates zeta hn
  have hs : star (Complex.I*zeta)*(Complex.I*zeta)=1 := by
    apply Complex.ext <;>
      norm_num [Complex.star_def, Complex.mul_re, Complex.mul_im] <;> nlinarith
  change (K zeta)ᴴ*K zeta=1
  rw [K_eq_scalar_H zeta hn hc, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, show (H zeta)ᴴ*H zeta=1 from H_valid zeta hn hc,
    hs, one_smul]

theorem H_trace (zeta : ℂ) : Matrix.trace (H zeta)=0 := by
  simp [Matrix.trace, Fin.sum_univ_two, H, two]

theorem XH_anticommutator (zeta : ℂ) :
    X*H zeta+H zeta*X=(2*(beta zeta).re) • (1 : CMatrix Q Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [X, H, two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem N_norm (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) :
    (N zeta)ᴴ*N zeta=(q zeta^2) • (1 : CMatrix Q Q) := by
  have hx : (H zeta*X)*(X*H zeta)=1 := by
    calc
      _ = H zeta*(X*X)*H zeta := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [X_square, Matrix.mul_one, H_square zeta hn hc]
  rw [N, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    H_adjoint, X_adjoint]
  calc
    (1+H zeta*X)*(1+X*H zeta) = 1+(X*H zeta+H zeta*X)+(H zeta*X)*(X*H zeta) := by noncomm_ring
    _ = 1+(2*(beta zeta).re) • (1 : CMatrix Q Q)+1 := by rw [hx, XH_anticommutator]
    _ = (q zeta^2) • (1 : CMatrix Q Q) := by
      rw [q_square zeta hn hc]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem R_formula (zeta : ℂ) :
    R zeta=(q zeta)⁻¹ • two (1+star (beta zeta)) (alpha zeta) (-(alpha zeta : ℂ)) (1+beta zeta) := by
  unfold R N
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X, H, two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply]

theorem R_valid (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) : IsEncoding (R zeta) := by
  have hq : q zeta ≠ 0 := ne_of_gt (q_positive zeta hn hc)
  have hz : ((q zeta)⁻¹*(q zeta)⁻¹)*(q zeta^2)=1 := by field_simp [hq] <;> ring
  change ((q zeta)⁻¹ • N zeta)ᴴ*((q zeta)⁻¹ • N zeta)=1
  rw [Matrix.conjTranspose_smul]
  simp only [star_trivial]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, N_norm zeta hn hc, smul_smul, hz, one_smul]

theorem R_right (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) : R zeta*(R zeta)ᴴ=1 :=
  mul_eq_one_comm.mp (R_valid zeta hn hc)

theorem R_intertwines (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) : R zeta*H zeta=X*R zeta := by
  have ht : N zeta*H zeta=X*N zeta := by
    unfold N
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, H_square zeta hn hc,
      Matrix.mul_one, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, X_square, Matrix.one_mul]
    exact add_comm _ _
  change ((q zeta)⁻¹ • N zeta)*H zeta=X*((q zeta)⁻¹ • N zeta)
  rw [Matrix.smul_mul, Matrix.mul_smul, ht]

theorem R_conjugates (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) :
    R zeta*H zeta*(R zeta)ᴴ=X := by
  rw [R_intertwines zeta hn hc, Matrix.mul_assoc, R_right zeta hn hc, Matrix.mul_one]

theorem phaseFactor_cancel (zeta : ℂ) (hn : Complex.normSq zeta=1) :
    phaseFactor zeta*(Complex.I*zeta)=1 := by
  have hu : star zeta*zeta=1 := by
    calc
      _ = (Complex.normSq zeta : ℂ) := by
        simpa only [Complex.star_def] using (Complex.normSq_eq_conj_mul_self (z := zeta)).symm
      _ = 1 := by rw [hn]; rfl
  calc
    _ = -(Complex.I*Complex.I)*(star zeta*zeta) := by unfold phaseFactor; ring
    _ = 1 := by rw [Complex.I_mul_I, hu]; ring

theorem phaseFactor_eq_inv (zeta : ℂ) (hn : Complex.normSq zeta=1) :
    phaseFactor zeta=(Complex.I*zeta)⁻¹ :=
  eq_inv_of_mul_eq_one_left (phaseFactor_cancel zeta hn)

theorem P_valid (zeta : ℂ) (hn : Complex.normSq zeta=1) : IsEncoding (P zeta) := by
  have hu := unit_coordinates zeta hn
  change (P zeta)ᴴ*P zeta=1
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [P, phaseFactor, two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply, Complex.star_def, Complex.mul_re, Complex.mul_im] <;>
    nlinarith

theorem corrected_K (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) :
    phaseFactor zeta • K zeta=H zeta := by
  rw [K_eq_scalar_H zeta hn hc, smul_smul, phaseFactor_cancel zeta hn, one_smul]

theorem H_eq_scaled_K (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) :
    H zeta=(Complex.I*zeta)⁻¹ • K zeta := by
  rw [← phaseFactor_eq_inv zeta hn]
  exact (corrected_K zeta hn hc).symm

/-- Actual block matrix, with A as first/control and B as second/target. -/
def control (T₀ T₁ : CMatrix Q Q) : CMatrix Pair Pair := fun x y =>
  if x.1=y.1 then (if x.1=0 then T₀ x.2 y.2 else T₁ x.2 y.2) else 0

def E (zeta : ℂ) : CMatrix Pair Pair := control 1 (D zeta)
def CNOT : CMatrix Pair Pair := control 1 X
def flip (b : Q) : Q := if b=0 then 1 else 0

theorem E_entry (zeta : ℂ) (x y : Pair) :
    E zeta x y=if x=y then (if x=(1,1) then zeta else 1) else 0 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [E, control, D, two, Matrix.one_apply]

theorem CNOT_entry (x y : Pair) :
    CNOT x y=if x=(y.1, if y.1=0 then y.2 else flip y.2) then 1 else 0 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [CNOT, control, X, two, flip, Matrix.one_apply]

theorem control_mul (T₀ T₁ U₀ U₁ : CMatrix Q Q) :
    control T₀ T₁*control U₀ U₁=control (T₀*U₀) (T₁*U₁) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases c <;>
    norm_num [control, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem control_adjoint (T₀ T₁ : CMatrix Q Q) :
    (control T₀ T₁)ᴴ=control T₀ᴴ T₁ᴴ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases c <;>
    norm_num [control, Matrix.conjTranspose_apply]

theorem control_one : control (1 : CMatrix Q Q) 1=1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [control, Matrix.one_apply]

theorem E_valid (zeta : ℂ) (hn : Complex.normSq zeta=1) : IsEncoding (E zeta) := by
  change (control (1 : CMatrix Q Q) (D zeta))ᴴ*control 1 (D zeta)=1
  rw [control_adjoint, control_mul, Matrix.conjTranspose_one, Matrix.one_mul,
    show (D zeta)ᴴ*D zeta=1 from D_valid zeta hn, control_one]

theorem CNOT_valid : IsEncoding CNOT := by
  change (control (1 : CMatrix Q Q) X)ᴴ*control 1 X=1
  rw [control_adjoint, control_mul, Matrix.conjTranspose_one, Matrix.one_mul,
    X_adjoint, X_square, control_one]

theorem target_dictionary (T : CMatrix Q Q) :
    (1 : CMatrix Q Q) ⊗ₖ T=control T T := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases c <;>
    norm_num [control, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem phaseA_dictionary (zeta : ℂ) :
    P zeta ⊗ₖ (1 : CMatrix Q Q)=control 1 (phaseFactor zeta • (1 : CMatrix Q Q)) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases c <;>
    norm_num [P, two, control, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

/-- Exact seven-block chronological circuit [R†,V†,E,V,E,P,R].
The final equality has no residual scalar/global phase. -/
theorem exact_phase_to_cnot (zeta : ℂ) (hn : Complex.normSq zeta=1) (hc : zeta.re ≤ 0) :
    ((1 : CMatrix Q Q) ⊗ₖ R zeta) * (P zeta ⊗ₖ (1 : CMatrix Q Q)) * E zeta *
      ((1 : CMatrix Q Q) ⊗ₖ V zeta) * E zeta * ((1 : CMatrix Q Q) ⊗ₖ (V zeta)ᴴ) *
        ((1 : CMatrix Q Q) ⊗ₖ (R zeta)ᴴ) = CNOT := by
  have h₀ : R zeta*1*1*V zeta*1*(V zeta)ᴴ*(R zeta)ᴴ=1 := by
    calc
      _ = R zeta*(V zeta*(V zeta)ᴴ)*(R zeta)ᴴ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [V_right zeta hc, Matrix.mul_one, R_right zeta hn hc]
  have h₁ : R zeta*(phaseFactor zeta • (1 : CMatrix Q Q))*D zeta*V zeta*D zeta*(V zeta)ᴴ*(R zeta)ᴴ=X := by
    calc
      _ = R zeta*(phaseFactor zeta • K zeta)*(R zeta)ᴴ := by
        simp only [K, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      _ = X := by rw [corrected_K zeta hn hc]; exact R_conjugates zeta hn hc
  simp only [E, CNOT, target_dictionary, phaseA_dictionary, control_mul]
  exact congrArg₂ control h₀ h₁

end SixBirdsQGGR.Mediation.PhaseToCnot

#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.p_positive
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.a_square
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.b_square
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.alpha_beta_normalization
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.q_argument_lower_bound
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.q_positive
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.q_square
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.V_valid
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.D_valid
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.K_eq_scalar_H
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.K_trace
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.H_adjoint
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.H_square
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.K_valid
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.R_formula
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.R_valid
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.R_conjugates
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.P_valid
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.H_eq_scaled_K
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.E_valid
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.CNOT_valid
#print axioms SixBirdsQGGR.Mediation.PhaseToCnot.exact_phase_to_cnot
end
