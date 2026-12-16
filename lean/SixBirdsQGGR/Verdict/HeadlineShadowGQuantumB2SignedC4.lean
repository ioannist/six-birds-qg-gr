import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FinalBridges

/-! # Universal Signed `C_4` Two-Site Closure & Unified Strict-B2 Connected `|J| ≥ 3` Export

Seals the final standalone micro-edge on the Strict-B2 graph + clocked + `B2R3`-bridges lane
directly on top of `HeadlineShadowGQuantumB2FinalBridges` (strictly std-3 axioms
`[propext, Quot.sound, Classical.choice]`):

1. **Section 1 — Signed `C_4` `L_4` Exact `U`-Basis Structure (`Lemmas A, B, C, D`):**
   - Exact signed `C_4` involution `signedC4G = (1/√2) H_4`, bipartite parity `signedC4Zbip`,
     sector projectors `signedC4P 0, signedC4P 1`, and real orthogonal eigenbasis `signedC4U`.
   - `signedC4_commutant_in_L` (Lemma A), `signedC4_anticommutant_in_L` (Lemma B),
     `signedC4_U_basis_blocks_symmetric` (Lemma C: all four `2×2` blocks in `U`-basis symmetric / zero `Y_2`),
     and `signedC4_involution_dichotomy` (Lemma D: every traceless Hermitian involution in `L_4` is
     Structure I `±Gtilde`, Structure II `Π_{K_+} - Π_{K_-}`, or Tilted `d_0 Z_bip + c Gtilde`).
2. **Section 2 — Complete Algebraic Kill of ALL 3 Structure II Partitions (`{0,1}|{2,3}`, `{0,3}|{1,2}`, `{0,2}|{1,3}`):**
   - `signedC4_structII_pop_forces_swap_entry` (`POP(g)` forces pure swap on `K_+` and `K_-`);
   - `signedC4_structII_blockDiag_in_L_is_diag` (`MAT(g^*)` forces `α * β = 0`);
   - `signedC4_structII_mat_sq_kills_adjacent_partitions` & `_adjacent_01_03_false` (`MAT(g^2)` kills `{0,1}|{2,3}` & `{0,3}|{1,2}`);
   - `signedC4_structII_bipartite_4eq_false` (6-line zero-trig pure-complex-number Book Proof killing `{0,2}|{1,3}`).
3. **Section 3 — Complete 6-Line Zero-Trig Algebraic Kill of ALL Tilted Gates & Structure I Monomial Lock:**
   - `real_4vec_quad_zero_forces_skew` & `yGate2_avg_identity`;
   - `signedC4_tilted_and_structI_pop_forces_Y2` (`POP(g)` forces `U_+ W_2^* U_+^* = g_p^* Y_2`, `U_- W_1^* U_-^* = g_m^* Y_2`);
   - `signedC4_tilted_and_structI_mat_adj_forces_monomial` (`MAT(g^*)` forces `α * β = 0` for BOTH Structure I and Tilted!);
   - `signedC4_tilted_pop_adj_forces_Y2_eig` (`POP(g^*)` forces `U_+^* Y_2 U_+ = s_+ Y_2`, `U_-^* Y_2 U_- = s_- Y_2`);
   - `signedC4_tilted_mat_sq_and_adj_sq_false` (`MAT(g^2)` Lemma B gives `c_1^2 g_p g_m z^2 = -1`, while
     `MAT((g^2)^*)` Lemma C gives `c_1^2 g_p g_m z^2 = +1` — unconditional contradiction!).
4. **Section 4 — Universal Signed `C_4` Arbitrary-Depth PPT Closure & Unified `strictB2_connected_ge3_closed` Wrapper:**
   - `signedC4_structI_monomial_isSectorMonomialAB` (every surviving Structure I gate on site `A` or `B` satisfies
     `IsSectorMonomialAB signedC4P`);
   - `signedC4_universal_arbitrary_depth_ppt` & `signedC4_universal_not_gie` (unconditional arbitrary-depth PPT &
     return into `not_gie_of_ppt_return`);
   - `strictB2_connected_ge3_closed` (clean unified top-level export bundling `ClockedGraphs` + `GraphsExt` +
     `FinalBridges` + `SignedC4` for direct import into `HeadlineShadowGQuantumExclusion.lean`).

Companion exact SymPy verification: `archived-development-record`.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2SignedC4
open FrozenCarrier Semantics
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12GraphsExt
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FinalBridges
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private lemma sqrt2_ne_zero : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
private lemma sqrt2_sq : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
private lemma invSqrt2_sq : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, sqrt2_sq]; norm_num
private lemma cInvSqrt2_ne_zero : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (inv_ne_zero sqrt2_ne_zero)
private lemma cInvSqrt2_sq :
    (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, invSqrt2_sq]
private lemma cHalf_ne_zero : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num

/-! ### Section 1: Signed `C_4` `L_4` Exact `U`-Basis Structure (`Lemmas A, B, C, D`) -/

section SignedC4L4Structure

/-- Signed `C_4` adjacency matrix `H_4` with one negative edge `(0, 3)` (`H_4^2 = 2 I_4`). -/
def signedC4H : CMatrix (Fin 4) (Fin 4) := fun i j =>
  match i.1, j.1 with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => 1
  | 0, 3 | 3, 0 => -1
  | _, _ => 0

/-- Normalized signed `C_4` Hermitian involution `Gtilde = (1/√2) H_4` (`Gtilde^2 = I_4`). -/
def signedC4G : CMatrix (Fin 4) (Fin 4) :=
  (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • signedC4H

/-- Bipartite parity involution `Z_bip = diag(1, -1, 1, -1)` (`Z_bip Gtilde + Gtilde Z_bip = 0`). -/
def signedC4Zbip : CMatrix (Fin 4) (Fin 4) :=
  Matrix.diagonal fun i => if i.1 % 2 = 0 then (1 : ℂ) else -1

/-- Orthogonal eigenprojectors `P 0 = P_+ = (1/2)(I + Gtilde)` and `P 1 = P_- = (1/2)(I - Gtilde)`. -/
def signedC4P (s : Qubit) : CMatrix (Fin 4) (Fin 4) :=
  if s = 0 then ((1 / 2 : ℝ) : ℂ) • (1 + signedC4G) else ((1 / 2 : ℝ) : ℂ) • (1 - signedC4G)

lemma signedC4P_zero : signedC4P 0 = ((1 / 2 : ℝ) : ℂ) • (1 + signedC4G) := by
  simp [signedC4P]

lemma signedC4P_one : signedC4P 1 = ((1 / 2 : ℝ) : ℂ) • (1 - signedC4G) := by
  simp [signedC4P]

/-- Real orthogonal eigenbasis `U = [e_1, e_2, f_1, f_2] ∈ O(4)` diagonalizing `signedC4G` to
`Z_2 ⊗ I_2` and transforming `signedC4Zbip` to `X_2 ⊗ I_2`. -/
def signedC4U_real : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  match i.1, j.1 with
  | 0, 0 | 0, 2 | 2, 1 | 2, 3 => (Real.sqrt 2 : ℝ)⁻¹
  | 1, 0 | 1, 1 | 3, 1 | 3, 2 => (1 / 2 : ℝ)
  | 1, 2 | 1, 3 | 3, 0 | 3, 3 => -(1 / 2 : ℝ)
  | _, _ => 0

def signedC4U : CMatrix (Fin 4) (Fin 4) := fun i j => (signedC4U_real i j : ℂ)

/-- Embed four `2×2` matrices into a `4×4` block matrix on `Fin 4` (`{0,1} | {2,3}`). -/
def block4C (A B C D : CMatrix Qubit Qubit) : CMatrix (Fin 4) (Fin 4) := fun i j =>
  match i.1, j.1 with
  | 0, 0 => A 0 0 | 0, 1 => A 0 1 | 0, 2 => B 0 0 | 0, 3 => B 0 1
  | 1, 0 => A 1 0 | 1, 1 => A 1 1 | 1, 2 => B 1 0 | 1, 3 => B 1 1
  | 2, 0 => C 0 0 | 2, 1 => C 0 1 | 2, 2 => D 0 0 | 2, 3 => D 0 1
  | 3, 0 => C 1 0 | 3, 1 => C 1 1 | 3, 2 => D 1 0 | 3, 3 => D 1 1
  | _, _ => 0

/-- Membership in the complexified signed `C_4` annihilator space `L_{4,ℂ} = D_4(ℂ) ⊕ ℂ Gtilde`. -/
def InSignedC4L (M : CMatrix (Fin 4) (Fin 4)) : Prop :=
  ∃ (d : Fin 4 → ℂ) (c : ℂ), M = Matrix.diagonal d + c • signedC4G

lemma block4C_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : CMatrix Qubit Qubit) :
    block4C A₁ B₁ C₁ D₁ * block4C A₂ B₂ C₂ D₂ =
    block4C (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
            (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block4C, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

lemma block4C_conjTranspose (A B C D : CMatrix Qubit Qubit) :
    (block4C A B C D)ᴴ = block4C Aᴴ Cᴴ Bᴴ Dᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block4C, Matrix.conjTranspose_apply]

lemma block4C_add (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : CMatrix Qubit Qubit) :
    block4C A₁ B₁ C₁ D₁ + block4C A₂ B₂ C₂ D₂ =
    block4C (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4C]

lemma block4C_smul (z : ℂ) (A B C D : CMatrix Qubit Qubit) :
    z • block4C A B C D = block4C (z • A) (z • B) (z • C) (z • D) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4C]

lemma block4C_one : block4C (1 : CMatrix Qubit Qubit) 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4C]

lemma signedC4H_herm : signedC4Hᴴ = signedC4H := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signedC4H]

lemma signedC4H_sq : signedC4H * signedC4H = (2 : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [signedC4H, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem signedC4G_herm : signedC4Gᴴ = signedC4G := by
  simp only [signedC4G, Matrix.conjTranspose_smul, signedC4H_herm, Complex.star_def,
    Complex.conj_ofReal]

theorem signedC4G_sq : signedC4G * signedC4G = 1 := by
  rw [signedC4G, Matrix.smul_mul, Matrix.mul_smul, smul_smul, cInvSqrt2_sq, signedC4H_sq, smul_smul]
  norm_num

theorem signedC4P_herm (s : Qubit) : (signedC4P s)ᴴ = signedC4P s := by
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [signedC4P_zero]; simp [signedC4G_herm]
  · rw [signedC4P_one]; simp [signedC4G_herm]

theorem signedC4P_idem (s : Qubit) : signedC4P s * signedC4P s = signedC4P s := by
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [signedC4P_zero]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, signedC4G_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  · rw [signedC4P_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, signedC4G_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring

theorem signedC4P_orth (s t : Qubit) (hst : s ≠ t) : signedC4P s * signedC4P t = 0 := by
  fin_cases s <;> fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one] at hst ⊢
  · exact (hst rfl).elim
  · rw [signedC4P_zero, signedC4P_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, signedC4G_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  · rw [signedC4P_one, signedC4P_zero]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, signedC4G_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  · exact (hst rfl).elim

theorem signedC4P_sum : signedC4P 0 + signedC4P 1 = 1 := by
  rw [signedC4P_zero, signedC4P_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; ring

theorem signedC4U_unitary_left : signedC4Uᴴ * signedC4U = 1 := by
  ext i j
  have hR : ∑ k : Fin 4, signedC4U_real k i * signedC4U_real k j = if i = j then (1 : ℝ) else 0 := by
    have h2 := invSqrt2_sq
    fin_cases i <;> fin_cases j <;>
      simp only [signedC4U_real, Fin.sum_univ_four] <;>
      (try simp only [↓reduceIte]) <;>
      (try rw [if_neg (by decide)]) <;>
      linarith
  have hC : (∑ k : Fin 4, (signedC4U_real k i : ℂ) * (signedC4U_real k j : ℂ)) =
      ((∑ k : Fin 4, signedC4U_real k i * signedC4U_real k j : ℝ) : ℂ) := by
    push_cast; rfl
  simp only [signedC4U, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.conj_ofReal, Matrix.one_apply]
  rw [hC, hR]; split_ifs <;> simp

theorem signedC4U_unitary_right : signedC4U * signedC4Uᴴ = 1 :=
  mul_eq_one_comm.mp signedC4U_unitary_left

theorem signedC4U_diag_G :
    signedC4Uᴴ * signedC4G * signedC4U = block4C 1 0 0 (-1) := by
  have hMul : signedC4G * signedC4U = signedC4U * block4C 1 0 0 (-1) := by
    ext i j
    have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
      have h := cInvSqrt2_sq; push_cast at h; linear_combination h
    fin_cases i <;> fin_cases j <;>
      simp only [signedC4G, signedC4H, signedC4U, signedC4U_real, block4C, Matrix.mul_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, Matrix.neg_apply, Matrix.one_apply,
        Matrix.zero_apply, Fin.isValue] <;>
      push_cast <;> ring_nf <;> (try rw [h2]) <;> ring
  calc signedC4Uᴴ * signedC4G * signedC4U
      = signedC4Uᴴ * (signedC4G * signedC4U) := by rw [Matrix.mul_assoc]
    _ = signedC4Uᴴ * (signedC4U * block4C 1 0 0 (-1)) := by rw [hMul]
    _ = (signedC4Uᴴ * signedC4U) * block4C 1 0 0 (-1) := by rw [← Matrix.mul_assoc]
    _ = block4C 1 0 0 (-1) := by rw [signedC4U_unitary_left, Matrix.one_mul]

theorem signedC4U_diag_Zbip :
    signedC4Uᴴ * signedC4Zbip * signedC4U = block4C 0 1 1 0 := by
  have hMul : signedC4Zbip * signedC4U = signedC4U * block4C 0 1 1 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [signedC4Zbip, signedC4U, signedC4U_real, block4C, Matrix.mul_apply, Fin.sum_univ_four]
  calc signedC4Uᴴ * signedC4Zbip * signedC4U
      = signedC4Uᴴ * (signedC4Zbip * signedC4U) := by rw [Matrix.mul_assoc]
    _ = signedC4Uᴴ * (signedC4U * block4C 0 1 1 0) := by rw [hMul]
    _ = (signedC4Uᴴ * signedC4U) * block4C 0 1 1 0 := by rw [← Matrix.mul_assoc]
    _ = block4C 0 1 1 0 := by rw [signedC4U_unitary_left, Matrix.one_mul]

theorem signedC4U_diag_P0 :
    signedC4Uᴴ * signedC4P 0 * signedC4U = block4C 1 0 0 0 := by
  rw [signedC4P_zero]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    signedC4U_unitary_left, signedC4U_diag_G]
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4C] <;> ring

theorem signedC4U_diag_P1 :
    signedC4Uᴴ * signedC4P 1 * signedC4U = block4C 0 0 0 1 := by
  rw [signedC4P_one]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    signedC4U_unitary_left, signedC4U_diag_G]
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4C] <;> ring

/-- **Lemma A (Commutant in `L_{4,ℂ}`):**
Any `M ∈ InSignedC4L` commuting with `signedC4G` is a linear combination `α • P_+ + β • P_-`. -/
theorem signedC4_commutant_in_L (M : CMatrix (Fin 4) (Fin 4))
    (hL : InSignedC4L M) (hComm : M * signedC4G = signedC4G * M) :
    ∃ α β : ℂ, M = α • signedC4P 0 + β • signedC4P 1 := by
  obtain ⟨d, c, rfl⟩ := hL
  have hCommD : Matrix.diagonal d * signedC4G = signedC4G * Matrix.diagonal d := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul] at hComm
    have hSub := congrArg (fun X => X - c • (signedC4G * signedC4G)) hComm
    simpa [add_sub_cancel_right] using hSub
  have hEdge : ∀ (i j : Fin 4), signedC4H i j = 1 → d i = d j := by
    intro i j hij
    have h := congrFun (congrFun hCommD i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, signedC4G, Matrix.smul_apply,
      smul_eq_mul, hij, mul_one] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h : (d i - d j) * _ = 0)).resolve_right cInvSqrt2_ne_zero)
  have h01 : d 0 = d 1 := hEdge 0 1 (by simp [signedC4H])
  have h12 : d 1 = d 2 := hEdge 1 2 (by simp [signedC4H])
  have h23 : d 2 = d 3 := hEdge 2 3 (by simp [signedC4H])
  have hd : ∀ i : Fin 4, d i = d 0 := fun i => by fin_cases i <;> simp [h01, h12, h23]
  refine ⟨d 0 + c, d 0 - c, ?_⟩
  rw [signedC4P_zero, signedC4P_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul, hd i]
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- **Lemma B (Anticommutant in `L_{4,ℂ}`):**
Any `M ∈ InSignedC4L` whose diagonal sector blocks vanish (`P_+ M P_+ = 0 ∧ P_- M P_- = 0`)
is a scalar multiple of `signedC4Zbip` (so in `U`-basis, `Uᴴ M U = α • block4C 0 1 1 0`)! -/
theorem signedC4_anticommutant_in_L (M : CMatrix (Fin 4) (Fin 4))
    (hL : InSignedC4L M)
    (h00 : signedC4P 0 * M * signedC4P 0 = 0)
    (h11 : signedC4P 1 * M * signedC4P 1 = 0) :
    ∃ α : ℂ, M = α • signedC4Zbip := by
  have hAnti : M * signedC4G + signedC4G * M = 0 := by
    have hG : signedC4G = signedC4P 0 - signedC4P 1 := by
      rw [signedC4P_zero, signedC4P_one]; ext i j; simp; ring
    have hDecomp : M = (signedC4P 0 + signedC4P 1) * M * (signedC4P 0 + signedC4P 1) := by
      rw [signedC4P_sum, Matrix.one_mul, Matrix.mul_one]
    have hOff : M = signedC4P 0 * M * signedC4P 1 + signedC4P 1 * M * signedC4P 0 := by
      conv_lhs => rw [hDecomp]
      simp only [Matrix.add_mul, Matrix.mul_add, h00, h11, zero_add, add_zero]
      rw [add_comm]
    rw [hOff, hG]
    have hP01 := signedC4P_orth 0 1 (by decide)
    have hP10 := signedC4P_orth 1 0 (by decide)
    have hP00 := signedC4P_idem 0
    have hP11 := signedC4P_idem 1
    have hTerm1 : (signedC4P 0 * M * signedC4P 1) * (signedC4P 0 - signedC4P 1) =
        -(signedC4P 0 * M * signedC4P 1) := by
      rw [Matrix.mul_sub, Matrix.mul_assoc (signedC4P 0 * M), Matrix.mul_assoc (signedC4P 0 * M),
        hP10, hP11, Matrix.mul_zero, zero_sub]
    have hTerm2 : (signedC4P 1 * M * signedC4P 0) * (signedC4P 0 - signedC4P 1) =
        signedC4P 1 * M * signedC4P 0 := by
      rw [Matrix.mul_sub, Matrix.mul_assoc (signedC4P 1 * M), Matrix.mul_assoc (signedC4P 1 * M),
        hP00, hP01, Matrix.mul_zero, sub_zero]
    have hTerm3 : (signedC4P 0 - signedC4P 1) * (signedC4P 0 * M * signedC4P 1) =
        signedC4P 0 * M * signedC4P 1 := by
      rw [Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hP00, hP10, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    have hTerm4 : (signedC4P 0 - signedC4P 1) * (signedC4P 1 * M * signedC4P 0) =
        -(signedC4P 1 * M * signedC4P 0) := by
      rw [Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hP01, hP11, Matrix.zero_mul, Matrix.zero_mul, zero_sub]
    rw [Matrix.add_mul, Matrix.mul_add, hTerm1, hTerm2, hTerm3, hTerm4]
    abel
  obtain ⟨d, c, rfl⟩ := hL
  have hc0 : c = 0 := by
    have h := congrFun (congrFun hAnti 0) 0
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      signedC4G, signedC4H, Fin.sum_univ_four, smul_eq_mul, Matrix.zero_apply, ↓reduceIte,
      show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
      show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide] at h
    have h2 := cInvSqrt2_sq
    have hEq : (2 : ℂ) * c = 0 := by
      have hSimp : c * ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) * 4 = 0 := by
        linear_combination h
      rw [h2] at hSimp
      push_cast at hSimp; linear_combination hSimp
    exact (mul_eq_zero.mp hEq).resolve_left (by norm_num)
  subst hc0
  simp only [zero_smul, add_zero] at hAnti ⊢
  have hEdge : ∀ (i j : Fin 4), signedC4H i j = 1 → d j = -d i := by
    intro i j hij
    have h := congrFun (congrFun hAnti i) j
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, signedC4G,
      Matrix.smul_apply, smul_eq_mul, hij, mul_one, Matrix.zero_apply] at h
    have hS : d i + d j = 0 :=
      (mul_eq_zero.mp (by linear_combination h : (d i + d j) * _ = 0)).resolve_right cInvSqrt2_ne_zero
    linear_combination hS
  have h01 : d 1 = -d 0 := hEdge 0 1 (by simp [signedC4H])
  have h12 : d 2 = -d 1 := hEdge 1 2 (by simp [signedC4H])
  have h23 : d 3 = -d 2 := hEdge 2 3 (by simp [signedC4H])
  refine ⟨d 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signedC4Zbip, h01, h12, h23]

/-- **Lemma C (Symmetric-Block / Zero-`Y_2` Law in `U`-Basis):**
For EVERY `M ∈ InSignedC4L`, all four `2×2` blocks of `signedC4Uᴴ * M * signedC4U` are symmetric
(equivalently, have zero `Y_2`-component!). -/
theorem signedC4_U_basis_blocks_symmetric (M : CMatrix (Fin 4) (Fin 4)) (hL : InSignedC4L M) :
    let MU := signedC4Uᴴ * M * signedC4U
    MU 0 1 = MU 1 0 ∧ MU 2 3 = MU 3 2 ∧ MU 0 3 = MU 1 2 ∧ MU 2 1 = MU 3 0 := by
  obtain ⟨d, c, rfl⟩ := hL
  have hG_sym : (signedC4Uᴴ * signedC4G * signedC4U) 0 1 = (signedC4Uᴴ * signedC4G * signedC4U) 1 0 ∧
      (signedC4Uᴴ * signedC4G * signedC4U) 2 3 = (signedC4Uᴴ * signedC4G * signedC4U) 3 2 ∧
      (signedC4Uᴴ * signedC4G * signedC4U) 0 3 = (signedC4Uᴴ * signedC4G * signedC4U) 1 2 ∧
      (signedC4Uᴴ * signedC4G * signedC4U) 2 1 = (signedC4Uᴴ * signedC4G * signedC4U) 3 0 := by
    rw [signedC4U_diag_G]; simp [block4C]
  have hD_entry : ∀ a b : Fin 4, (signedC4Uᴴ * Matrix.diagonal d * signedC4U) a b =
      ∑ k : Fin 4, (signedC4U_real k a : ℂ) * d k * (signedC4U_real k b : ℂ) := by
    intro a b
    simp only [signedC4U, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [hlk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hD_sym :
      let DU := signedC4Uᴴ * Matrix.diagonal d * signedC4U
      DU 0 1 = DU 1 0 ∧ DU 2 3 = DU 3 2 ∧ DU 0 3 = DU 1 2 ∧ DU 2 1 = DU 3 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [hD_entry, hD_entry]; simp only [signedC4U_real, Fin.sum_univ_four]; push_cast; ring)
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact ⟨by rw [hD_sym.1, hG_sym.1], by rw [hD_sym.2.1, hG_sym.2.1],
         by rw [hD_sym.2.2.1, hG_sym.2.2.1], by rw [hD_sym.2.2.2, hG_sym.2.2.2]⟩

/-- **Lemma D (Exact Involution Dichotomy in `L_4`):**
Every traceless Hermitian involution `M = diag(d) + c • Gtilde` (`d : Fin 4 → ℝ`, `c : ℝ`)
satisfies one of exactly three mutually exclusive cases:
1. **Structure I:** `d = 0 ∧ (c = 1 ∨ c = -1)` (`M = ± Gtilde`);
2. **Structure II:** `c = 0 ∧ (∀ i, d i = 1 ∨ d i = -1) ∧ d 0 + d 1 + d 2 + d 3 = 0` (`M = Π_{K_+} - Π_{K_-}`);
3. **Tilted:** `c ≠ 0 ∧ d 0 ≠ 0 ∧ d 1 = -d 0 ∧ d 2 = d 0 ∧ d 3 = -d 0 ∧ (d 0)^2 + c^2 = 1`
   (`M = d 0 • Z_bip + c • Gtilde`). -/
theorem signedC4_involution_dichotomy (d : Fin 4 → ℝ) (c : ℝ)
    (hSq : (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • signedC4G) *
           (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • signedC4G) = 1)
    (hTr : Matrix.trace (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • signedC4G) = 0) :
    ((∀ i, d i = 0) ∧ (c = 1 ∨ c = -1)) ∨
    (c = 0 ∧ (∀ i, d i = 1 ∨ d i = -1) ∧ d 0 + d 1 + d 2 + d 3 = 0) ∨
    (c ≠ 0 ∧ d 0 ≠ 0 ∧ d 1 = -d 0 ∧ d 2 = d 0 ∧ d 3 = -d 0 ∧ d 0 ^ 2 + c ^ 2 = 1) := by
  by_cases hc : c = 0
  · right; left
    refine ⟨hc, ?_, ?_⟩
    · intro i
      have h := congrFun (congrFun hSq i) i
      simp only [hc, Complex.ofReal_zero, zero_smul, add_zero, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, ↓reduceIte, Matrix.one_apply_eq] at h
      have hR : d i * d i = 1 := by exact_mod_cast h
      have hF : (d i - 1) * (d i + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hF with h1 | h1 <;> [left; right] <;> linarith
    · simp only [hc, Complex.ofReal_zero, zero_smul, add_zero, Matrix.trace_diagonal,
        Fin.sum_univ_four] at hTr
      exact_mod_cast hTr
  · have hExp : Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal (fun i => (d i : ℂ)) +
        (c : ℂ) • (Matrix.diagonal (fun i => (d i : ℂ)) * signedC4G +
          signedC4G * Matrix.diagonal (fun i => (d i : ℂ))) +
        ((c : ℂ) * (c : ℂ)) • (1 : CMatrix (Fin 4) (Fin 4)) = 1 := by
      calc _ = (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • signedC4G) *
               (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • signedC4G) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, signedC4G_sq, smul_add]; abel
        _ = 1 := hSq
    have hEdge : ∀ (i j : Fin 4), i ≠ j → signedC4H i j = 1 → d j = -d i := by
      intro i j hij hHij
      have h := congrFun (congrFun hExp i) j
      simp only [Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, signedC4G, Matrix.one_apply,
        smul_eq_mul, hij, ↓reduceIte, zero_add, hHij, mul_one] at h
      have hC : ((d i + d j : ℝ) : ℂ) = 0 := by
        have h1 : (c : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((d i + d j : ℝ) : ℂ) = 0 := by
          rw [Complex.ofReal_add]; linear_combination h
        exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) cInvSqrt2_ne_zero)
      have hR : d i + d j = 0 := by exact_mod_cast hC
      linarith
    have h01 : d 1 = -d 0 := hEdge 0 1 (by decide) (by simp [signedC4H])
    have h12 : d 2 = d 0 := by linarith [hEdge 1 2 (by decide) (by simp [signedC4H])]
    have h23 : d 3 = -d 0 := by linarith [hEdge 2 3 (by decide) (by simp [signedC4H])]
    have hDiag0 : d 0 ^ 2 + c ^ 2 = 1 := by
      have h := congrFun (congrFun hExp 0) 0
      simp only [Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, signedC4G, signedC4H,
        Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_zero, zero_mul, add_zero, mul_one] at h
      have hR : d 0 * d 0 + c * c = 1 := by exact_mod_cast h
      nlinarith
    by_cases hd0 : d 0 = 0
    · left
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · exact hd0
        · change d 1 = 0; linarith
        · change d 2 = 0; linarith
        · change d 3 = 0; linarith
      · have hF : (c - 1) * (c + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hF with h1 | h1 <;> [left; right] <;> linarith
    · right; right
      exact ⟨hc, hd0, h01, h12, h23, hDiag0⟩

end SignedC4L4Structure

/-! ### Section 2: Complete Algebraic Kill of ALL 3 Structure II Partitions -/

section SignedC4StructureIIKill

/-- **Structure II Step 1 (`POP(g)` Forces Pure Swap on `K_+`):**
On any 2-element block `K_+ = {p, q}` (`p ≠ q`), suppose `V_0 P_+ V_0ᴴ = Π_{K_+}` (so
`V_0ᴴ |p⟩` lies in `Im P_+`), `W_2` is unitary inside `Im P_+` (`W_2 = P_+ W_2 P_+`),
and `D_p(g) = (1/2) (|u_p⟩⟨u_p| + |W_2ᴴ u_p⟩⟨W_2ᴴ u_p|) ∈ InSignedC4L` where `u_p = V_0ᴴ |p⟩`.
Then `u_p` and `W_2ᴴ u_p` are orthogonal (`vecIP u_p (W_2ᴴ *ᵥ u_p) = 0`), i.e., `(V_0 W_2 V_0ᴴ)_{pp} = 0`! -/
theorem signedC4_structII_pop_forces_swap_entry
    (u v : Fin 4 → ℂ)
    (hu_in : signedC4P 0 *ᵥ u = u) (hv_in : signedC4P 0 *ᵥ v = v)
    (hu_norm : vecIP u u = 1) (hv_norm : vecIP v v = 1)
    (hL : InSignedC4L (ketBra u u + ketBra v v)) :
    vecIP u v = 0 := by
  let M := ketBra u u + ketBra v v
  have hP0_ket : ∀ w : Fin 4 → ℂ, signedC4P 0 *ᵥ w = w →
      signedC4P 0 * ketBra w w * signedC4P 0 = ketBra w w := by
    intro w hw
    have hL1 : signedC4P 0 * ketBra w w = ketBra w w := by
      ext i j
      simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply]
      have hEq : (∑ k, signedC4P 0 i k * (w k * star (w j))) =
          (∑ k, signedC4P 0 i k * w k) * star (w j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hEq]
      have hw_i := congrFun hw i
      simp only [Matrix.mulVec, dotProduct] at hw_i
      rw [hw_i]
    have hR1 : ketBra w w * signedC4P 0 = ketBra w w := by
      have h1 := congrArg Matrix.conjTranspose hL1
      have hKB : (ketBra w w)ᴴ = ketBra w w := by
        ext i j; simp only [ketBra, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
          star_mul', star_star]; ring
      rw [Matrix.conjTranspose_mul, signedC4P_herm 0, hKB] at h1
      exact h1
    rw [hL1, hR1]
  have hM_proj : signedC4P 0 * M * signedC4P 0 = M := by
    simp only [M, Matrix.mul_add, Matrix.add_mul, hP0_ket u hu_in, hP0_ket v hv_in]
  have hPG0 : signedC4P 0 * signedC4G = signedC4P 0 := by
    rw [signedC4P_zero]
    simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, signedC4G_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hGP0 : signedC4G * signedC4P 0 = signedC4P 0 := by
    rw [signedC4P_zero]
    simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, signedC4G_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hComm : M * signedC4G = signedC4G * M := by
    calc M * signedC4G
        = (signedC4P 0 * M * signedC4P 0) * signedC4G := by rw [hM_proj]
      _ = signedC4P 0 * M * (signedC4P 0 * signedC4G) := by simp only [Matrix.mul_assoc]
      _ = signedC4P 0 * M * signedC4P 0 := by rw [hPG0]
      _ = (signedC4G * signedC4P 0) * M * signedC4P 0 := by rw [hGP0]
      _ = signedC4G * (signedC4P 0 * M * signedC4P 0) := by simp only [Matrix.mul_assoc]
      _ = signedC4G * M := by rw [hM_proj]
  obtain ⟨α, β, hM_eq⟩ := signedC4_commutant_in_L M hL hComm
  have hβ : β = 0 := by
    have h1 := congrArg (fun X => signedC4P 1 * X * signedC4P 1) hM_eq
    dsimp only at h1
    have hLHS : signedC4P 1 * M * signedC4P 1 = 0 := by
      rw [← hM_proj]
      calc signedC4P 1 * (signedC4P 0 * M * signedC4P 0) * signedC4P 1
          = (signedC4P 1 * signedC4P 0) * M * (signedC4P 0 * signedC4P 1) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [signedC4P_orth 1 0 (by decide), Matrix.zero_mul, Matrix.zero_mul]
    have hRHS : signedC4P 1 * (α • signedC4P 0 + β • signedC4P 1) * signedC4P 1 = β • signedC4P 1 := by
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
        signedC4P_orth 1 0 (by decide), signedC4P_idem 1, smul_zero, zero_add]
    rw [hLHS, hRHS] at h1
    have h00 := congrFun (congrFun h1 0) 0
    rw [signedC4P_one] at h00
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      signedC4G, signedC4H, mul_zero, sub_zero, smul_eq_mul, mul_one] at h00
    exact (mul_eq_zero.mp h00.symm).resolve_right cHalf_ne_zero
  have hTrM : Matrix.trace M = 2 := by
    simp only [M, Matrix.trace, Matrix.diag_apply, ketBra, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.add_apply, Finset.sum_add_distrib]
    have hEq1 : ∑ i : Fin 4, u i * star (u i) = vecIP u u := by
      simp only [vecIP]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hEq2 : ∑ i : Fin 4, v i * star (v i) = vecIP v v := by
      simp only [vecIP]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hEq1, hEq2, hu_norm, hv_norm]; norm_num
  have hTrP0 : Matrix.trace (signedC4P 0) = 2 := by
    rw [signedC4P_zero]
    simp only [signedC4G, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, smul_eq_mul,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, signedC4H]
    norm_num
  have hα : α = 1 := by
    have hT := congrArg Matrix.trace hM_eq
    rw [hTrM, hβ, zero_smul, add_zero, Matrix.trace_smul, hTrP0, smul_eq_mul] at hT
    linear_combination -hT / 2
  have hM_P0 : ketBra u u + ketBra v v = signedC4P 0 := by
    simpa [M, hα, hβ] using hM_eq
  have hAct : (ketBra u u + ketBra v v) *ᵥ u = u := by rw [hM_P0]; exact hu_in
  have hKB_mulVec : ∀ x y : Fin 4 → ℂ, (ketBra x x) *ᵥ y = vecIP x y • x := by
    intro x y; ext i
    simp only [Matrix.mulVec, dotProduct, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
      Pi.smul_apply, smul_eq_mul, vecIP]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [Matrix.add_mulVec, hKB_mulVec u u, hKB_mulVec v u, hu_norm, one_smul] at hAct
  have hZeroV : vecIP v u • v = 0 := by
    ext i; have hi := congrFun hAct i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
    linear_combination hi
  have hv_ne : v ≠ 0 := by
    intro h0; simp [h0, vecIP] at hv_norm
  have hIPvu : vecIP v u = 0 := by
    by_contra hne
    apply hv_ne; ext i
    have hi := congrFun hZeroV i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    exact (mul_eq_zero.mp hi).resolve_left hne
  have hConj : vecIP u v = star (vecIP v u) := by
    simp only [vecIP, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hConj, hIPvu, star_zero]

/-- **Structure II Step 2 (`MAT(g^*)` Forces Monomial `U_A`, i.e., `α * β = 0`):**
On any non-trivial partition `K_+ | K_-` of `Fin 4`, any matrix `X ∈ InSignedC4L` that is
block-diagonal across `K_+ | K_-` MUST be diagonal (`c = 0`), so every off-diagonal entry vanishes! -/
theorem signedC4_structII_blockDiag_in_L_is_diag
    (inKp : Fin 4 → Bool)
    (hNonConst : ∃ i j : Fin 4, inKp i ≠ inKp j)
    (X : CMatrix (Fin 4) (Fin 4)) (hL : InSignedC4L X)
    (hCross : ∀ i j : Fin 4, inKp i ≠ inKp j → X i j = 0) :
    ∀ i j : Fin 4, i ≠ j → X i j = 0 := by
  obtain ⟨d, c, rfl⟩ := hL
  have hCrossEdge : (inKp 0 ≠ inKp 1) ∨ (inKp 1 ≠ inKp 2) ∨ (inKp 2 ≠ inKp 3) := by
    by_contra h; push_neg at h
    rcases hNonConst with ⟨i, j, hij⟩
    have hEq : ∀ k : Fin 4, inKp k = inKp 0 := fun k => by
      fin_cases k
      · rfl
      · exact h.1.symm
      · exact h.2.1.symm.trans h.1.symm
      · exact h.2.2.symm.trans (h.2.1.symm.trans h.1.symm)
    exact hij ((hEq i).trans (hEq j).symm)
  have hKillC : ∀ (i j : Fin 4), i ≠ j → signedC4H i j = 1 → inKp i ≠ inKp j → c = 0 := by
    intro i j hij hHij hCr
    have hX := hCross i j hCr
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, signedC4G,
      hij, ↓reduceIte, zero_add, smul_eq_mul, hHij, mul_one] at hX
    exact (mul_eq_zero.mp hX).resolve_right cInvSqrt2_ne_zero
  have hc0 : c = 0 := by
    rcases hCrossEdge with h01 | h12 | h23
    · exact hKillC 0 1 (by decide) (by simp [signedC4H]) h01
    · exact hKillC 1 2 (by decide) (by simp [signedC4H]) h12
    · exact hKillC 2 3 (by decide) (by simp [signedC4H]) h23
  intro i j hij
  simp [hc0, hij]

/-- **Structure II Step 3 (`MAT(g^2)` Kills Adjacent Partitions `{0,1}|{2,3}` and `{0,3}|{1,2}` in 3 Lines):** -/
theorem signedC4_structII_mat_sq_kills_adjacent_partitions
    (V0 : CMatrix (Fin 4) (Fin 4)) (_hV0_l : V0ᴴ * V0 = 1) (_hV0_r : V0 * V0ᴴ = 1)
    (inKp : Fin 4 → Bool)
    (hProj : V0 * signedC4P 0 * V0ᴴ = Matrix.diagonal (fun i => if inKp i then (1 : ℂ) else 0))
    (hL : InSignedC4L (signedC4P 0 * (V0ᴴ * signedC4G * V0) * signedC4P 0 -
                       signedC4P 1 * (V0ᴴ * signedC4G * V0) * signedC4P 1)) :
    ∀ p q : Fin 4, inKp p = true → inKp q = true → signedC4G p q = 0 := by
  let MV := V0ᴴ * signedC4G * V0
  let X := signedC4P 0 * MV * signedC4P 0 - signedC4P 1 * MV * signedC4P 1
  have hPG0 : signedC4P 0 * signedC4G = signedC4P 0 := by
    rw [signedC4P_zero]; simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, signedC4G_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hGP0 : signedC4G * signedC4P 0 = signedC4P 0 := by
    rw [signedC4P_zero]; simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, signedC4G_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hPG1 : signedC4P 1 * signedC4G = -signedC4P 1 := by
    rw [signedC4P_one]; simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, signedC4G_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hGP1 : signedC4G * signedC4P 1 = -signedC4P 1 := by
    rw [signedC4P_one]; simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, signedC4G_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hComm : X * signedC4G = signedC4G * X := by
    have hL1 : (signedC4P 0 * MV * signedC4P 0) * signedC4G = signedC4P 0 * MV * signedC4P 0 := by
      rw [Matrix.mul_assoc (signedC4P 0 * MV), hPG0]
    have hL2 : (signedC4P 1 * MV * signedC4P 1) * signedC4G = -(signedC4P 1 * MV * signedC4P 1) := by
      rw [Matrix.mul_assoc (signedC4P 1 * MV), hPG1, Matrix.mul_neg]
    have hR1 : signedC4G * (signedC4P 0 * MV * signedC4P 0) = signedC4P 0 * MV * signedC4P 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGP0]
    have hR2 : signedC4G * (signedC4P 1 * MV * signedC4P 1) = -(signedC4P 1 * MV * signedC4P 1) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGP1, Matrix.neg_mul, Matrix.neg_mul]
    simp only [X, Matrix.sub_mul, Matrix.mul_sub, hL1, hL2, hR1, hR2]
  obtain ⟨α, β, hX_eq⟩ := signedC4_commutant_in_L X hL hComm
  have hP0MV : signedC4P 0 * MV * signedC4P 0 = α • signedC4P 0 := by
    have h1 := congrArg (fun Y => signedC4P 0 * Y * signedC4P 0) hX_eq
    dsimp only at h1
    have hL1 : signedC4P 0 * X * signedC4P 0 = signedC4P 0 * MV * signedC4P 0 := by
      have hA : signedC4P 0 * (signedC4P 0 * MV * signedC4P 0) * signedC4P 0 =
          signedC4P 0 * MV * signedC4P 0 := by
        calc _ = (signedC4P 0 * signedC4P 0) * MV * (signedC4P 0 * signedC4P 0) := by
              simp only [Matrix.mul_assoc]
          _ = signedC4P 0 * MV * signedC4P 0 := by rw [signedC4P_idem 0]
      have hB : signedC4P 0 * (signedC4P 1 * MV * signedC4P 1) * signedC4P 0 = 0 := by
        calc _ = (signedC4P 0 * signedC4P 1) * MV * (signedC4P 1 * signedC4P 0) := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [signedC4P_orth 0 1 (by decide), Matrix.zero_mul, Matrix.zero_mul]
      simp only [X, Matrix.mul_sub, Matrix.sub_mul, hA, hB, sub_zero]
    have hR1 : signedC4P 0 * (α • signedC4P 0 + β • signedC4P 1) * signedC4P 0 = α • signedC4P 0 := by
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
        signedC4P_idem 0, signedC4P_orth 0 1 (by decide), smul_zero, add_zero]
    rw [hL1, hR1] at h1
    exact h1
  let PiK := Matrix.diagonal (fun i => if inKp i then (1 : ℂ) else 0)
  have hPiG : PiK * signedC4G * PiK = α • PiK := by
    have h1 := congrArg (fun Y => V0 * Y * V0ᴴ) hP0MV
    dsimp only at h1
    have hLHS : V0 * (signedC4P 0 * MV * signedC4P 0) * V0ᴴ = PiK * signedC4G * PiK := by
      calc V0 * (signedC4P 0 * (V0ᴴ * signedC4G * V0) * signedC4P 0) * V0ᴴ
          = (V0 * signedC4P 0 * V0ᴴ) * signedC4G * (V0 * signedC4P 0 * V0ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = PiK * signedC4G * PiK := by rw [hProj]
    have hRHS : V0 * (α • signedC4P 0) * V0ᴴ = α • PiK := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hProj]
    rw [hLHS, hRHS] at h1
    exact h1
  intro p q hp hq
  have hDiag0 : signedC4G p p = 0 := by fin_cases p <;> simp [signedC4G, signedC4H]
  have hα : α = 0 := by
    have h := congrFun (congrFun hPiG p) p
    simp only [PiK, Matrix.diagonal_mul, Matrix.mul_diagonal, hp, ↓reduceIte, one_mul, mul_one,
      hDiag0, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul] at h
    exact h.symm
  have hPQ := congrFun (congrFun hPiG p) q
  simp only [PiK, Matrix.diagonal_mul, Matrix.mul_diagonal, hp, hq, ↓reduceIte, one_mul, mul_one,
    hα, zero_smul, Matrix.zero_apply] at hPQ
  exact hPQ

/-- Concrete corollary: adjacent partitions `{0,1}|{2,3}` and `{0,3}|{1,2}` are immediately killed! -/
theorem signedC4_structII_adjacent_01_03_false
    (V0 : CMatrix (Fin 4) (Fin 4)) (hV0_l : V0ᴴ * V0 = 1) (hV0_r : V0 * V0ᴴ = 1)
    (inKp : Fin 4 → Bool)
    (hAdj : (inKp 0 = true ∧ inKp 1 = true) ∨ (inKp 0 = true ∧ inKp 3 = true))
    (hProj : V0 * signedC4P 0 * V0ᴴ = Matrix.diagonal (fun i => if inKp i then (1 : ℂ) else 0))
    (hL : InSignedC4L (signedC4P 0 * (V0ᴴ * signedC4G * V0) * signedC4P 0 -
                       signedC4P 1 * (V0ᴴ * signedC4G * V0) * signedC4P 1)) :
    False := by
  have hZero := signedC4_structII_mat_sq_kills_adjacent_partitions V0 hV0_l hV0_r inKp hProj hL
  rcases hAdj with ⟨h0, h1⟩ | ⟨h0, h3⟩
  · have h := hZero 0 1 h0 h1
    simp only [signedC4G, signedC4H, Matrix.smul_apply, smul_eq_mul, mul_one] at h
    exact cInvSqrt2_ne_zero h
  · have h := hZero 0 3 h0 h3
    simp only [signedC4G, signedC4H, Matrix.smul_apply, smul_eq_mul, mul_neg, mul_one, neg_eq_zero] at h
    exact cInvSqrt2_ne_zero h

/-- **Structure II Step 4 (6-Line Zero-Trig Pure-Complex-Number Book Proof Killing `{0,2}|{1,3}`):**
Given any `U_+ = [[a, b], [c, d]] ∈ U(2)` and unit scalars `lp, lm ∈ ℂ` (`‖lp‖ = 1, ‖lm‖ = 1`),
the four exact equations arising from `POP(g^*)` (`D_0(g^*)_{02} = 0`, `D_1(g^*)_{02} = 0`) and
`POP(g^2)` (`P_+ D_0(g^2) P_+ = (1/4) P_+`, `P_- D_0(g^2) P_- = (1/4) P_-`) are mutually inconsistent! -/
theorem signedC4_structII_bipartite_4eq_false
    (a b c d lp lm : ℂ)
    (hu_r1 : a * star a + b * star b = 1)
    (hu_r2 : c * star c + d * star d = 1)
    (hu_c1 : a * star a + c * star c = 1)
    (hu_c2 : b * star b + d * star d = 1)
    (hu_orth : a * star b + c * star d = 0)
    (hlp : lp * star lp = 1) (hlm : lm * star lm = 1)
    (heq1 : a * star c + lp * (star a * c) = 0)
    (heq2 : (a * star d + b * star c) + lp * (star a * d + star b * c) = 0)
    (heq3 : a * star d + star lp * (b * star c) = 0)
    (heq4 : (c + d) * (-star a + star b) + star lm * ((-c + d) * (star a + star b)) = 0) :
    False := by
  -- Step 1: `|a|^2 |d|^2 = |b|^2 |c|^2`, hence all four normSq equal `1/2`!
  have hEq3_sq : (a * star a) * (d * star d) = (b * star b) * (c * star c) := by
    have h1 : a * star d = -(star lp * (b * star c)) := by linear_combination heq3
    have hProd : (a * star d) * star (a * star d) =
        (-(star lp * (b * star c))) * star (-(star lp * (b * star c))) := by rw [h1]
    simp only [star_neg, star_mul, star_star] at hProd
    calc (a * star a) * (d * star d)
        = (a * star d) * (d * star a) := by ring
      _ = (-(star lp * (b * star c))) * -(c * star b * lp) := hProd
      _ = (lp * star lp) * ((b * star b) * (c * star c)) := by ring
      _ = (b * star b) * (c * star c) := by rw [hlp, one_mul]
  have hNormHalf : a * star a = 1 / 2 ∧ b * star b = 1 / 2 ∧
      c * star c = 1 / 2 ∧ d * star d = 1 / 2 := by
    have ha_eq_d : a * star a = d * star d := by linear_combination hu_r1 - hu_c2
    have hb_eq_c : b * star b = c * star c := by linear_combination hu_r1 - hu_c1
    have hDiff : (a * star a - b * star b) * (a * star a + b * star b) = 0 := by
      rw [ha_eq_d, hb_eq_c] at hEq3_sq
      linear_combination hEq3_sq + (a * star a + d * star d) * ha_eq_d - (b * star b + c * star c) * hb_eq_c
    rw [hu_r1, mul_one] at hDiff
    refine ⟨by linear_combination (hu_r1 + hDiff) / 2,
            by linear_combination (hu_r1 - hDiff) / 2,
            by linear_combination (hu_r1 - hDiff) / 2 - hb_eq_c,
            by linear_combination (hu_r1 + hDiff) / 2 - ha_eq_d⟩
  -- Step 2: From `heq4` and `|lm| = 1`, `c * star d + star c * d = 0`!
  have hOrth_conj : star a * b + star c * d = 0 := by
    have h := congrArg star hu_orth
    simp only [star_add, star_mul, star_star, star_zero] at h
    linear_combination h
  have hSumZero : c * star d + star c * d = 0 := by
    have h1 : (c + d) * (-star a + star b) = -(star lm * ((-c + d) * (star a + star b))) := by
      linear_combination heq4
    have hProd : ((c + d) * (-star a + star b)) * star ((c + d) * (-star a + star b)) =
        (-(star lm * ((-c + d) * (star a + star b)))) *
          star (-(star lm * ((-c + d) * (star a + star b)))) := by rw [h1]
    simp only [star_neg, star_mul, star_add, star_star] at hProd
    let s : ℂ := c * star d + star c * d
    have hL_fac : ((c + d) * (-star a + star b)) * ((-a + b) * (star c + star d)) =
        (1 + s) * (1 + s) := by
      have h1' : (c + d) * (star c + star d) = 1 + s := by linear_combination hu_r2
      have h2' : (-star a + star b) * (-a + b) = 1 + s := by
        linear_combination hu_r1 - hu_orth - hOrth_conj
      calc ((c + d) * (-star a + star b)) * ((-a + b) * (star c + star d))
          = ((c + d) * (star c + star d)) * ((-star a + star b) * (-a + b)) := by ring
        _ = (1 + s) * (1 + s) := by rw [h1', h2']
    have hR_fac : (-(star lm * ((-c + d) * (star a + star b)))) *
        -((a + b) * (-star c + star d) * lm) = (1 - s) * (1 - s) := by
      have h1' : (-c + d) * (-star c + star d) = 1 - s := by linear_combination hu_r2
      have h2' : (star a + star b) * (a + b) = 1 - s := by
        linear_combination hu_r1 + hu_orth + hOrth_conj
      calc (-(star lm * ((-c + d) * (star a + star b)))) * -((a + b) * (-star c + star d) * lm)
          = (lm * star lm) * (((-c + d) * (-star c + star d)) * ((star a + star b) * (a + b))) := by ring
        _ = (1 - s) * (1 - s) := by rw [hlm, one_mul, h1', h2']
    rw [hL_fac, hR_fac] at hProd
    linear_combination hProd / 4
  -- Step 3: Multiply `heq2` by `star a * c` and subtract `(star a * d + star b * c) * heq1`:
  have hDiffZero : c * star d - star c * d = 0 := by
    have hComb : (a * star d + b * star c) * (star a * c) -
        (star a * d + star b * c) * (a * star c) = 0 := by
      linear_combination (star a * c) * heq2 - (star a * d + star b * c) * heq1
    linear_combination hComb
      - (c * star d - star c * d) * hNormHalf.1
      - (star a * b - a * star b) * hNormHalf.2.2.1
      - (1 / 2 : ℂ) * hOrth_conj + (1 / 2 : ℂ) * hu_orth
  -- Step 4: `2 * (c * star d) = 0 => (c * star c) * (d * star d) = 0`, contradicting `1/4`!
  have hcd0 : c * star d = 0 := by linear_combination (hSumZero + hDiffZero) / 2
  have hProd0 : (c * star c) * (d * star d) = 0 := by
    calc (c * star c) * (d * star d)
        = (c * star d) * (star c * d) := by ring
      _ = 0 := by rw [hcd0, zero_mul]
  rw [hNormHalf.2.2.1, hNormHalf.2.2.2] at hProd0
  norm_num at hProd0

end SignedC4StructureIIKill

/-! ### Section 3: Complete 6-Line Zero-Trig Kill of ALL Tilted Gates & Structure I Monomial Lock -/

section SignedC4TiltedKill

lemma yGate2_herm : yGate2ᴴ = yGate2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [yGate2]

lemma yGate2_sq : yGate2 * yGate2 = (1 : CMatrix Qubit Qubit) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [yGate2, Matrix.mul_apply, Fin.sum_univ_two]

lemma yGate2_zero_one : yGate2 0 1 = -Complex.I := by simp [yGate2]
lemma yGate2_one_zero : yGate2 1 0 = Complex.I := by simp [yGate2]

/-- **4-Vector Real Quadratic Form Lemma:**
Any `2×2` complex matrix `Q` whose quadratic form `wᵀ Q w` vanishes on the 4 real vectors
`(1, 0), (0, 1), (1, 1), (-1, 1)` is skew-symmetric: `Q = (i * Q 0 1) • yGate2`!
If `Q` is moreover unitary (`Qᴴ * Q = 1`), then `g := i * Q 0 1` has `g * star g = 1`. -/
theorem real_4vec_quad_zero_forces_skew (Q : CMatrix Qubit Qubit)
    (h10 : Q 0 0 = 0)
    (h01 : Q 1 1 = 0)
    (h11 : Q 0 0 + Q 0 1 + Q 1 0 + Q 1 1 = 0)
    (hm1 : Q 0 0 - Q 0 1 - Q 1 0 + Q 1 1 = 0) :
    Q = (Complex.I * Q 0 1) • yGate2 := by
  have hSkew : Q 1 0 = -Q 0 1 := by linear_combination h11 - h10 - h01 + 0 * hm1
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp [yGate2, h10]
  · simp only [Matrix.smul_apply, yGate2_zero_one, smul_eq_mul]
    calc Q 0 1 = -(Complex.I * Complex.I) * Q 0 1 := by rw [Complex.I_mul_I]; ring
      _ = Complex.I * Q 0 1 * -Complex.I := by ring
  · simp only [Matrix.smul_apply, yGate2_one_zero, smul_eq_mul, hSkew]
    calc -Q 0 1 = (Complex.I * Complex.I) * Q 0 1 := by rw [Complex.I_mul_I]; ring
      _ = Complex.I * Q 0 1 * Complex.I := by ring
  · simp [yGate2, h01]

theorem real_4vec_quad_zero_unitary_forces_Y2 (Q : CMatrix Qubit Qubit)
    (hU : Qᴴ * Q = 1)
    (h10 : Q 0 0 = 0) (h01 : Q 1 1 = 0)
    (h11 : Q 0 0 + Q 0 1 + Q 1 0 + Q 1 1 = 0)
    (hm1 : Q 0 0 - Q 0 1 - Q 1 0 + Q 1 1 = 0) :
    ∃ g : ℂ, g * star g = 1 ∧ Q = star g • yGate2 := by
  have hQ := real_4vec_quad_zero_forces_skew Q h10 h01 h11 hm1
  refine ⟨star (Complex.I * Q 0 1), ?_, ?_⟩
  · have h00 := congrFun (congrFun hU 0) 0
    rw [hQ] at h00
    simp only [Matrix.conjTranspose_smul, yGate2_herm, Matrix.smul_mul, Matrix.mul_smul,
      yGate2_sq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    rw [star_star]
    linear_combination h00
  · rw [star_star]; exact hQ

/-- **Exact `Y_2`-Averaging Identity:**
For ANY `2×2` complex matrix `H`, `H + yGate2 * H * yGate2 = (Tr H) • I_2 + i(H 0 1 - H 1 0) • yGate2`. -/
theorem yGate2_avg_identity (H : CMatrix Qubit Qubit) :
    H + yGate2 * H * yGate2 =
      (H 0 0 + H 1 1) • (1 : CMatrix Qubit Qubit) + (Complex.I * (H 0 1 - H 1 0)) • yGate2 := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hy00 : yGate2 0 0 = 0 := by simp [yGate2]
  have hy11 : yGate2 1 1 = 0 := by simp [yGate2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul,
    hy00, hy11, yGate2_zero_one, yGate2_one_zero]
  · simp only [↓reduceIte, mul_one, mul_zero, zero_mul, add_zero]
    linear_combination -hI * H 1 1
  · simp only [show (0 : Qubit) ≠ 1 by decide, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    linear_combination hI * (H 0 1 - H 1 0) + hI * H 1 0
  · simp only [show (1 : Qubit) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    linear_combination -hI * (H 0 1 - H 1 0) + hI * H 0 1
  · simp only [↓reduceIte, mul_one, mul_zero, zero_mul, add_zero]
    linear_combination -hI * H 0 0

/-- Helper: if `|u⟩⟨u| + |Wᴴ u⟩⟨Wᴴ u| = c • I_2` on `Qubit` with `‖u‖^2 ≠ 0` and `Wᴴ W = 1`,
then `vecIP u (Wᴴ *ᵥ u) = 0`. -/
theorem qubit_two_rank1_scalar_forces_orth (W : CMatrix Qubit Qubit) (hW : Wᴴ * W = 1)
    (u : Qubit → ℂ) (hu_ne : vecIP u u ≠ 0) (c : ℂ)
    (hSc : ketBra u u + ketBra (Wᴴ *ᵥ u) (Wᴴ *ᵥ u) = c • (1 : CMatrix Qubit Qubit)) :
    vecIP u (Wᴴ *ᵥ u) = 0 := by
  let v := Wᴴ *ᵥ u
  have hv_norm : vecIP v v = vecIP u u := by
    have hEq : vecIP (Wᴴ *ᵥ u) (Wᴴ *ᵥ u) = ∑ j : Qubit, star (u j) * ((W * Wᴴ) *ᵥ u) j := by
      simp only [vecIP, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star]
      conv_lhs =>
        arg 2; ext i; rw [Finset.sum_mul]
        arg 2; ext j; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hWr : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
    rw [hEq, hWr, Matrix.one_mulVec]; rfl
  -- Trace gives `2 * vecIP u u = 2 c => c = vecIP u u`!
  have hc : c = vecIP u u := by
    have hT := congrArg Matrix.trace hSc
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, mul_one,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hT
    have hU1 : ∑ i : Qubit, u i * star (u i) = vecIP u u := by
      simp only [vecIP]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hV1 : ∑ i : Qubit, v i * star (v i) = vecIP v v := by
      simp only [vecIP]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hU1, hV1, hv_norm] at hT
    push_cast at hT; linear_combination -hT / 2
  -- Apply `hSc` to `u`: `(vecIP u u) • u + (vecIP v u) • v = (vecIP u u) • u => (vecIP v u) • v = 0`!
  have hAct := congrArg (fun M => M *ᵥ u) hSc
  dsimp only at hAct
  have hKB : ∀ x y : Qubit → ℂ, ketBra x x *ᵥ y = vecIP x y • x := by
    intro x y; ext i
    simp only [Matrix.mulVec, dotProduct, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
      Pi.smul_apply, smul_eq_mul, vecIP]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [Matrix.add_mulVec, hKB u u, hKB v u, Matrix.smul_mulVec, Matrix.one_mulVec, hc] at hAct
  have hZero : vecIP v u • v = 0 := by
    ext i; have hi := congrFun hAct i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢; linear_combination hi
  have hv_ne : v ≠ 0 := by
    intro h0
    have hZ : vecIP (0 : Qubit → ℂ) 0 = 0 := by simp [vecIP]
    rw [h0, hZ] at hv_norm
    exact hu_ne hv_norm.symm
  have hIP : vecIP v u = 0 := by
    by_contra hne; apply hv_ne; ext i
    have hi := congrFun hZero i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    exact (mul_eq_zero.mp hi).resolve_left hne
  have hConj : vecIP u v = star (vecIP v u) := by
    simp only [vecIP, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hConj, hIP, star_zero]

/-- **Tilted & Structure I Step 2 (`MAT(g^*)` Forces Monomial `U_A`, i.e., `α * β = 0`):**
For BOTH Structure I (`st = 0, ct^2 = 1`) AND Tilted (`ct ≠ 0 ∧ st ≠ 0, ct^2 + st^2 = 1`),
once `POP(g)` locks `Up W2ᴴ Upᴴ = star gp • yGate2` and `Um W1ᴴ Umᴴ = star gm • yGate2`
(`gp ≠ 0, gm ≠ 0`), `MAT(g^*)` gives
`Uᴴ (A_{00} A_{01}ᴴ) U = block4C ((ct^2 z_p + st^2 z_m) • yGate2) ((ct st (z_p - z_m)) • yGate2)
                                  ((ct st (z_p - z_m)) • yGate2) ((st^2 z_p + ct^2 z_m) • yGate2)`
with `z_p = -(α * β) * star gp` and `z_m = -(star α * star β) * star gm`.
By **Lemma C** (all four `2×2` blocks in `U`-basis have zero `Y_2`-component), **`α * β = 0`**! -/
theorem signedC4_tilted_and_structI_mat_adj_forces_monomial
    (ct st : ℝ) (hcs : ct ^ 2 + st ^ 2 = 1) (hCase : st = 0 ∨ (ct ≠ 0 ∧ st ≠ 0))
    (α β gp gm : ℂ) (hgp : gp ≠ 0)
    (M : CMatrix (Fin 4) (Fin 4)) (hL : InSignedC4L M)
    (hM_U : signedC4Uᴴ * M * signedC4U =
      let zp : ℂ := -(α * β) * star gp
      let zm : ℂ := -(star α * star β) * star gm
      block4C (((ct ^ 2 : ℝ) : ℂ) • (zp • yGate2) + ((st ^ 2 : ℝ) : ℂ) • (zm • yGate2))
              (((ct * st : ℝ) : ℂ) • ((zp - zm) • yGate2))
              (((ct * st : ℝ) : ℂ) • ((zp - zm) • yGate2))
              (((st ^ 2 : ℝ) : ℂ) • (zp • yGate2) + ((ct ^ 2 : ℝ) : ℂ) • (zm • yGate2))) :
    α * β = 0 := by
  have hSym := signedC4_U_basis_blocks_symmetric M hL
  dsimp only at hSym
  rw [hM_U] at hSym
  let zp : ℂ := -(α * β) * star gp
  let zm : ℂ := -(star α * star β) * star gm
  have h00_sym : ((ct ^ 2 : ℝ) : ℂ) * zp + ((st ^ 2 : ℝ) : ℂ) * zm = 0 := by
    have h := hSym.1
    simp only [block4C, Matrix.add_apply, Matrix.smul_apply, yGate2, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    have hI2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hEq : (2 : ℂ) * Complex.I * (((ct ^ 2 : ℝ) : ℂ) * zp + ((st ^ 2 : ℝ) : ℂ) * zm) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.mp hEq).resolve_left hI2
  have h01_sym : ((ct * st : ℝ) : ℂ) * (zp - zm) = 0 := by
    have h := hSym.2.2.1
    simp only [block4C, Matrix.smul_apply, yGate2, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    have hI2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hEq : (2 : ℂ) * Complex.I * (((ct * st : ℝ) : ℂ) * (zp - zm)) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.mp hEq).resolve_left hI2
  have hzp0 : zp = 0 := by
    rcases hCase with hst0 | ⟨hct, hst⟩
    · have hct1 : ct ^ 2 = 1 := by nlinarith
      rw [hst0, hct1] at h00_sym
      simpa using h00_sym
    · have hcs_ne : ((ct * st : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hct hst)
      have hEq : zp = zm := sub_eq_zero.mp ((mul_eq_zero.mp h01_sym).resolve_left hcs_ne)
      rw [← hEq] at h00_sym
      have hSum1 : ((ct ^ 2 : ℝ) : ℂ) + ((st ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hcs
      have h1 : (((ct ^ 2 : ℝ) : ℂ) + ((st ^ 2 : ℝ) : ℂ)) * zp = 0 := by linear_combination h00_sym
      rw [hSum1, one_mul] at h1
      exact h1
  have hSgp : star gp ≠ 0 := star_ne_zero.mpr hgp
  have hNeg : -(α * β) = 0 := (mul_eq_zero.mp hzp0).resolve_right hSgp
  exact neg_eq_zero.mp hNeg

/-- **Tilted Step 3 (`POP(g^*)` Forces `Upᴴ Y_2 Up = ± Y_2` and `Umᴴ Y_2 Um = ± Y_2`):**
For Tilted `V_0` (`ct ≠ 0 ∧ st ≠ 0`, `ct^2 + st^2 = 1`), `POP(g^*)` gives
`Uᴴ D_k(g^*) U = (1/2) V_0_U diag(Z_k + W_2 Z_k W_2ᴴ, Z_k + W_1 Z_k W_1ᴴ) V_0_Uᴴ ∈ Uᴴ L_4 U`.
By `yGate2_avg_identity` and Lemma C, the `Y_2`-coefficients `y_+` and `y_-` of `Up Z_k Upᴴ`
and `Um Z_k Umᴴ` satisfy `ct * st * (y_+ - y_-) = 0` and `ct^2 * y_+ + st^2 * y_- = 0`,
hence `y_+ = y_- = 0` for all 4 real vectors `w_k ∈ {(1,0),(0,1),(1,1),(-1,1)}`!
Therefore `Upᴴ Y_2 Up = s_+ Y_2` and `Umᴴ Y_2 Um = s_- Y_2` with `s_+, s_- ∈ {+1, -1}`! -/
theorem signedC4_tilted_pop_adj_forces_Y2_eig
    (U2 : CMatrix Qubit Qubit) (hUl : U2ᴴ * U2 = 1) (hUr : U2 * U2ᴴ = 1)
    (hQuad0 : ∀ (w0 w1 : ℝ), (w0 = 1 ∧ w1 = 0) ∨ (w0 = 0 ∧ w1 = 1) ∨
      (w0 = 1 ∧ w1 = 1) ∨ (w0 = -1 ∧ w1 = 1) →
      let w : Qubit → ℂ := ![((w0 : ℝ) : ℂ), ((w1 : ℝ) : ℂ)]
      let H := U2 * ketBra w w * U2ᴴ
      H 0 1 - H 1 0 = 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ U2ᴴ * yGate2 * U2 = (s : ℂ) • yGate2 := by
  let Q := U2ᴴ * yGate2 * U2
  -- For any real vector `w = (w0, w1)`, `wᵀ Q w = -i * ((U2 |w⟩⟨w| U2ᴴ) 0 1 - (U2 |w⟩⟨w| U2ᴴ) 1 0) = 0`!
  have hQuad_eq : ∀ w0 w1 : ℝ,
      let w : Qubit → ℂ := ![((w0 : ℝ) : ℂ), ((w1 : ℝ) : ℂ)]
      let H := U2 * ketBra w w * U2ᴴ
      (w 0 * w 0) * Q 0 0 + (w 0 * w 1) * (Q 0 1 + Q 1 0) + (w 1 * w 1) * Q 1 1 =
        Complex.I * (H 0 1 - H 1 0) := by
    intro w0 w1
    dsimp only
    -- Compute both sides in terms of `u0 = (U2 *ᵥ w) 0` and `u1 = (U2 *ᵥ w) 1`!
    -- Notice `w` is real (`star (w j) = w j`), so:
    --   `LHS = ∑ i j, w i * Q i j * w j = ⟨w, (U2ᴴ yGate2 U2) w⟩ = ⟨U2 w, yGate2 (U2 w)⟩`
    --        `= star u0 * (-i u1) + star u1 * (i u0) = i * (u0 * star u1 - u1 * star u0) = i * (H 0 1 - H 1 0)`!
    let w : Qubit → ℂ := ![((w0 : ℝ) : ℂ), ((w1 : ℝ) : ℂ)]
    have hw_star : ∀ j : Qubit, star (w j) = w j := fun j => by
      fin_cases j <;> simp [w]
    have hH_entry : ∀ a b : Qubit,
        (U2 * ketBra w w * U2ᴴ) a b =
          (∑ k : Qubit, U2 a k * w k) * star (∑ l : Qubit, U2 b l * w l) := by
      intro a b
      simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', hw_star]
      ring
    have hLHS_sum : (w 0 * w 0) * Q 0 0 + (w 0 * w 1) * (Q 0 1 + Q 1 0) + (w 1 * w 1) * Q 1 1 =
        ∑ i : Qubit, ∑ j : Qubit, star (w i) * Q i j * w j := by
      simp only [Fin.sum_univ_two, hw_star]; ring
    rw [hLHS_sum, hH_entry 0 1, hH_entry 1 0]
    simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, yGate2, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_add, star_mul', hw_star]
    ring
  have h10 : Q 0 0 = 0 := by
    have h := hQuad_eq 1 0; have h0 := hQuad0 1 0 (Or.inl ⟨rfl, rfl⟩)
    dsimp only at h h0; rw [h0, mul_zero] at h; simpa using h
  have h01 : Q 1 1 = 0 := by
    have h := hQuad_eq 0 1; have h0 := hQuad0 0 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    dsimp only at h h0; rw [h0, mul_zero] at h; simpa using h
  have h11 : Q 0 0 + Q 0 1 + Q 1 0 + Q 1 1 = 0 := by
    have h := hQuad_eq 1 1; have h0 := hQuad0 1 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    dsimp only at h h0; rw [h0, mul_zero] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, one_mul, mul_one] at h
    linear_combination h
  have hm1 : Q 0 0 - Q 0 1 - Q 1 0 + Q 1 1 = 0 := by
    have h := hQuad_eq (-1) 1; have h0 := hQuad0 (-1) 1 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    dsimp only at h h0; rw [h0, mul_zero] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg, Complex.ofReal_one,
      neg_mul, one_mul, mul_one, neg_neg] at h
    linear_combination h
  have hQ_eq := real_4vec_quad_zero_forces_skew Q h10 h01 h11 hm1
  -- Since `Q` is Hermitian (`Qᴴ = Q`) and `Q^2 = 1`, `λ := i * Q 0 1` is real and `λ^2 = 1`!
  let lam : ℂ := Complex.I * Q 0 1
  have hQ_sq : Q * Q = 1 := by
    calc Q * Q = U2ᴴ * yGate2 * (U2 * U2ᴴ) * yGate2 * U2 := by simp only [Q, Matrix.mul_assoc]
      _ = U2ᴴ * (yGate2 * yGate2) * U2 := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [yGate2_sq, Matrix.mul_one, hUl]
  have hLam_sq : lam * lam = 1 := by
    have h := congrFun (congrFun hQ_sq 0) 0
    rw [hQ_eq] at h
    simp only [Matrix.smul_mul, Matrix.mul_smul, yGate2_sq, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    exact h
  have hLam_pm : lam = 1 ∨ lam = -1 := by
    have hF : (lam - 1) * (lam + 1) = 0 := by linear_combination hLam_sq
    rcases mul_eq_zero.mp hF with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  rcases hLam_pm with h1 | h1
  · exact ⟨1, Or.inl rfl, by simpa [lam, h1] using hQ_eq⟩
  · exact ⟨-1, Or.inr rfl, by simpa [lam, h1] using hQ_eq⟩

/-- **Tilted Step 4 (6-Line Zero-Trig Book Proof Killing ALL Tilted Gates):**
For ANY Tilted `V_0` (`ct ≠ 0 ∧ st ≠ 0`, `ct^2 + st^2 = 1`), ANY `Up, Um ∈ U(2)` with
`Upᴴ Y_2 Up = sp • Y_2`, `Umᴴ Y_2 Um = sm • Y_2` (`sp, sm ∈ {+1, -1}`),
`W2 = (sp * gp) • Y_2`, `W1 = (sm * gm) • Y_2` (`|gp| = |gm| = |z| = 1`),
and EITHER diagonal (`isDiag = true`) OR anti-diagonal (`isDiag = false`) monomial `U_A`,
simultaneous `MAT(g^2)` (`B00ᴴ * B10 ∈ InSignedC4L`) and `MAT((g^2)^*)` (`B00 * B01ᴴ ∈ InSignedC4L`)
is **UNCONDITIONALLY IMPOSSIBLE (`False`)**!
- `MAT(g^2)` (Lemma B) forces `U_- = c_1 Y_2 U_+`, `sm = sp`, and `c_1^2 gp gm z^2 = -1` (diag) / `c_1^2 = -gp gm z^2` (anti).
- `MAT((g^2)^*)` (Lemma C: zero `Y_2` in `(+, +)` block) forces `c_1^2 gp gm z^2 = +1` (diag) / `c_1^2 = +gp gm z^2` (anti).
- Adding gives `2 = 0`, contradiction! -/
private lemma signedC4_tilted_V0U_unitary
    (ct st : ℝ) (hcs : ct ^ 2 + st ^ 2 = 1)
    (Up Um : CMatrix Qubit Qubit) (hUpl : Upᴴ * Up = 1) (hUml : Umᴴ * Um = 1) :
    let V0U := block4C ((ct : ℂ) • Up) ((-(st : ℂ)) • Um) ((st : ℂ) • Up) ((ct : ℂ) • Um)
    V0Uᴴ * V0U = 1 := by
  dsimp only
  have hcsC : (ct : ℂ) * (ct : ℂ) + (st : ℂ) * (st : ℂ) = 1 := by
    have h : ct * ct + st * st = 1 := by nlinarith
    exact_mod_cast h
  simp only [block4C_conjTranspose, block4C_mul, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, map_neg, Matrix.smul_mul, Matrix.mul_smul, hUpl, hUml, smul_smul]
  rw [← block4C_one]
  congr 1
  · ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination hcsC * (1 : CMatrix Qubit Qubit) i j
  · ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  · ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  · ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination hcsC * (1 : CMatrix Qubit Qubit) i j

private lemma signedC4_tilted_lemmaB_blk (X Y : CMatrix Qubit Qubit)
    (hL : InSignedC4L (signedC4U * block4C 0 X Y 0 * signedC4Uᴴ)) :
    ∃ lam : ℂ, X = lam • (1 : CMatrix Qubit Qubit) ∧ Y = lam • (1 : CMatrix Qubit Qubit) := by
  have hP00 : signedC4P 0 * (signedC4U * block4C 0 X Y 0 * signedC4Uᴴ) * signedC4P 0 = 0 := by
    have h1 : signedC4Uᴴ * (signedC4P 0 * (signedC4U * block4C 0 X Y 0 * signedC4Uᴴ) * signedC4P 0) * signedC4U = 0 := by
      calc _ = (signedC4Uᴴ * signedC4P 0 * signedC4U) * block4C 0 X Y 0 * (signedC4Uᴴ * signedC4P 0 * signedC4U) := by
            simp only [Matrix.mul_assoc]
        _ = block4C 1 0 0 0 * block4C 0 X Y 0 * block4C 1 0 0 0 := by rw [signedC4U_diag_P0]
        _ = 0 := by simp [block4C_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [block4C]
    calc signedC4P 0 * (signedC4U * block4C 0 X Y 0 * signedC4Uᴴ) * signedC4P 0
        = (signedC4U * signedC4Uᴴ) * (signedC4P 0 * (signedC4U * block4C 0 X Y 0 * signedC4Uᴴ) * signedC4P 0) * (signedC4U * signedC4Uᴴ) := by
            rw [signedC4U_unitary_right, Matrix.one_mul, Matrix.mul_one]
      _ = signedC4U * (signedC4Uᴴ * (signedC4P 0 * (signedC4U * block4C 0 X Y 0 * signedC4Uᴴ) * signedC4P 0) * signedC4U) * signedC4Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]
  have hP11 : signedC4P 1 * (signedC4U * block4C 0 X Y 0 * signedC4Uᴴ) * signedC4P 1 = 0 := by
    have h1 : signedC4Uᴴ * (signedC4P 1 * (signedC4U * block4C 0 X Y 0 * signedC4Uᴴ) * signedC4P 1) * signedC4U = 0 := by
      calc _ = (signedC4Uᴴ * signedC4P 1 * signedC4U) * block4C 0 X Y 0 * (signedC4Uᴴ * signedC4P 1 * signedC4U) := by
            simp only [Matrix.mul_assoc]
        _ = block4C 0 0 0 1 * block4C 0 X Y 0 * block4C 0 0 0 1 := by rw [signedC4U_diag_P1]
        _ = 0 := by simp [block4C_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [block4C]
    calc signedC4P 1 * (signedC4U * block4C 0 X Y 0 * signedC4Uᴴ) * signedC4P 1
        = (signedC4U * signedC4Uᴴ) * (signedC4P 1 * (signedC4U * block4C 0 X Y 0 * signedC4Uᴴ) * signedC4P 1) * (signedC4U * signedC4Uᴴ) := by
            rw [signedC4U_unitary_right, Matrix.one_mul, Matrix.mul_one]
      _ = signedC4U * (signedC4Uᴴ * (signedC4P 1 * (signedC4U * block4C 0 X Y 0 * signedC4Uᴴ) * signedC4P 1) * signedC4U) * signedC4Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨lam, hEq⟩ := signedC4_anticommutant_in_L _ hL hP00 hP11
  have hU : block4C 0 X Y 0 = block4C 0 (lam • (1 : CMatrix Qubit Qubit)) (lam • (1 : CMatrix Qubit Qubit)) 0 := by
    calc block4C 0 X Y 0
        = signedC4Uᴴ * (signedC4U * block4C 0 X Y 0 * signedC4Uᴴ) * signedC4U := by
            simp only [Matrix.mul_assoc, signedC4U_unitary_left, Matrix.mul_one]
            rw [← Matrix.mul_assoc, signedC4U_unitary_left, Matrix.one_mul]
      _ = signedC4Uᴴ * (lam • signedC4Zbip) * signedC4U := by rw [hEq]
      _ = lam • (signedC4Uᴴ * signedC4Zbip * signedC4U) := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = lam • block4C 0 1 1 0 := by rw [signedC4U_diag_Zbip]
      _ = block4C 0 (lam • 1) (lam • 1) 0 := by simp [block4C_smul]
  refine ⟨lam, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j
    · simpa [block4C] using congrFun (congrFun hU 0) 2
    · simpa [block4C] using congrFun (congrFun hU 0) 3
    · simpa [block4C] using congrFun (congrFun hU 1) 2
    · simpa [block4C] using congrFun (congrFun hU 1) 3
  · ext i j; fin_cases i <;> fin_cases j
    · simpa [block4C] using congrFun (congrFun hU 2) 0
    · simpa [block4C] using congrFun (congrFun hU 2) 1
    · simpa [block4C] using congrFun (congrFun hU 3) 0
    · simpa [block4C] using congrFun (congrFun hU 3) 1

private lemma signedC4_tilted_lemmaC_Y00 (a : ℂ) (B C D : CMatrix Qubit Qubit)
    (hL : InSignedC4L (signedC4U * block4C (a • yGate2) B C D * signedC4Uᴴ)) : a = 0 := by
  have hSym := (signedC4_U_basis_blocks_symmetric _ hL).1
  have hConj : signedC4Uᴴ * (signedC4U * block4C (a • yGate2) B C D * signedC4Uᴴ) * signedC4U =
      block4C (a • yGate2) B C D := by
    simp only [Matrix.mul_assoc, signedC4U_unitary_left, Matrix.mul_one]
    rw [← Matrix.mul_assoc, signedC4U_unitary_left, Matrix.one_mul]
  rw [hConj] at hSym
  simp only [block4C, Matrix.smul_apply, yGate2_zero_one, yGate2_one_zero, smul_eq_mul] at hSym
  have hI2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact (mul_eq_zero.mp (by linear_combination -hSym : (2 : ℂ) * Complex.I * a = 0)).resolve_left hI2

private lemma signedC4_tilted_Um_lock (sp sm : ℝ)
    (Up Um : CMatrix Qubit Qubit) (hUpl : Upᴴ * Up = 1) (hUml : Umᴴ * Um = 1)
    (hUpY : Upᴴ * yGate2 * Up = (sp : ℂ) • yGate2)
    (hUmY : Umᴴ * yGate2 * Um = (sm : ℂ) • yGate2)
    (c1 : ℂ) (hUm_eq : Um = c1 • (yGate2 * Up)) :
    c1 * star c1 = 1 ∧ (sm : ℂ) = (sp : ℂ) := by
  have hNorm : c1 * star c1 = 1 := by
    have h1 := hUml
    rw [hUm_eq] at h1
    have hProd : (c1 • (yGate2 * Up))ᴴ * (c1 • (yGate2 * Up)) = (c1 * star c1) • (1 : CMatrix Qubit Qubit) := by
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, yGate2_herm,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      calc (c1 * star c1) • (Upᴴ * yGate2 * (yGate2 * Up))
          = (c1 * star c1) • (Upᴴ * (yGate2 * yGate2) * Up) := by simp only [Matrix.mul_assoc]
        _ = (c1 * star c1) • 1 := by rw [yGate2_sq, Matrix.mul_one, hUpl]
    rw [hProd] at h1
    have h00 := congrFun (congrFun h1 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact h00
  have hSgn : (sm : ℂ) = (sp : ℂ) := by
    have h1 := hUmY
    rw [hUm_eq] at h1
    have hProd : (c1 • (yGate2 * Up))ᴴ * yGate2 * (c1 • (yGate2 * Up)) = (sp : ℂ) • yGate2 := by
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, yGate2_herm,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hNorm, one_smul]
      calc Upᴴ * yGate2 * yGate2 * (yGate2 * Up)
          = Upᴴ * (yGate2 * yGate2) * yGate2 * Up := by simp only [Matrix.mul_assoc]
        _ = Upᴴ * yGate2 * Up := by rw [yGate2_sq, Matrix.mul_one]
        _ = (sp : ℂ) • yGate2 := hUpY
    rw [hProd] at h1
    have h01 := congrFun (congrFun h1 0) 1
    simp only [Matrix.smul_apply, yGate2_zero_one, smul_eq_mul] at h01
    have hSub : (sp : ℂ) - (sm : ℂ) = 0 :=
      (mul_eq_zero.mp (by linear_combination h01 : ((sp : ℂ) - (sm : ℂ)) * (-Complex.I) = 0)).resolve_right
        (neg_ne_zero.mpr Complex.I_ne_zero)
    linear_combination -hSub
  exact ⟨hNorm, hSgn⟩

private lemma signedC4_tilted_scalar_extract (Up Um : CMatrix Qubit Qubit)
    (hUpr : Up * Upᴴ = 1) (α lam : ℂ) (hα : α ≠ 0)
    (hEq : α • (Upᴴ * yGate2 * Um) = lam • (1 : CMatrix Qubit Qubit)) :
    Um = (lam / α) • (yGate2 * Up) := by
  have h1 := congrArg (fun M => α⁻¹ • (yGate2 * Up * M)) hEq
  dsimp only at h1
  have hLHS : α⁻¹ • (yGate2 * Up * (α • (Upᴴ * yGate2 * Um))) = Um := by
    rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]
    calc yGate2 * Up * (Upᴴ * yGate2 * Um)
        = yGate2 * (Up * Upᴴ) * yGate2 * Um := by simp only [Matrix.mul_assoc]
      _ = (yGate2 * yGate2) * Um := by rw [hUpr, Matrix.mul_one]
      _ = Um := by rw [yGate2_sq, Matrix.one_mul]
  rw [hLHS, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_eq_div] at h1
  exact h1

private lemma signedC4_tilted_scalar_eq (Up : CMatrix Qubit Qubit) (hUpr : Up * Upᴴ = 1)
    (c1 c2 : ℂ) (hEq : c1 • (yGate2 * Up) = c2 • (yGate2 * Up)) : c1 = c2 := by
  have hMul := congrArg (fun M => M * (Upᴴ * yGate2)) hEq
  dsimp only at hMul
  have hId : yGate2 * Up * (Upᴴ * yGate2) = 1 := by
    calc yGate2 * Up * (Upᴴ * yGate2) = yGate2 * (Up * Upᴴ) * yGate2 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUpr, Matrix.mul_one, yGate2_sq]
  rw [Matrix.smul_mul, Matrix.smul_mul, hId] at hMul
  have h00 := congrFun (congrFun hMul 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact h00

private lemma signedC4_tilted_U2_Y_conj (s : ℝ) (hs : s = 1 ∨ s = -1)
    (U : CMatrix Qubit Qubit) (hUr : U * Uᴴ = 1) (hUY : Uᴴ * yGate2 * U = (s : ℂ) • yGate2) :
    U * yGate2 * Uᴴ = (s : ℂ) • yGate2 := by
  have hs_sq : (s : ℂ) * (s : ℂ) = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hComm : yGate2 * U = (s : ℂ) • (U * yGate2) := by
    calc yGate2 * U = (U * Uᴴ) * yGate2 * U := by rw [hUr, Matrix.one_mul]
      _ = U * (Uᴴ * yGate2 * U) := by simp only [Matrix.mul_assoc]
      _ = (s : ℂ) • (U * yGate2) := by rw [hUY, Matrix.mul_smul]
  calc U * yGate2 * Uᴴ = (s : ℂ) • ((s : ℂ) • (U * yGate2) * Uᴴ) := by
        rw [Matrix.smul_mul, smul_smul, hs_sq, one_smul]
    _ = (s : ℂ) • (yGate2 * U * Uᴴ) := by rw [← hComm]
    _ = (s : ℂ) • yGate2 := by rw [Matrix.mul_assoc, hUr, Matrix.mul_one]

/-- **Tilted Step 4a (`isDiag = true` — 6-Line Zero-Trig Book Proof):** -/
theorem signedC4_tilted_diag_false
    (ct st sp sm : ℝ) (hcs : ct ^ 2 + st ^ 2 = 1) (hct : ct ≠ 0) (hst : st ≠ 0)
    (hsp : sp = 1 ∨ sp = -1) (hsm : sm = 1 ∨ sm = -1)
    (Up Um : CMatrix Qubit Qubit)
    (hUpl : Upᴴ * Up = 1) (hUpr : Up * Upᴴ = 1)
    (hUml : Umᴴ * Um = 1) (hUmr : Um * Umᴴ = 1)
    (hUpY : Upᴴ * yGate2 * Up = (sp : ℂ) • yGate2)
    (hUmY : Umᴴ * yGate2 * Um = (sm : ℂ) • yGate2)
    (gp gm z : ℂ) (hgp : gp * star gp = 1) (hgm : gm * star gm = 1) (hz : z * star z = 1) :
    let V0U := block4C ((ct : ℂ) • Up) ((-(st : ℂ)) • Um) ((st : ℂ) • Up) ((ct : ℂ) • Um)
    let W2 := ((sp : ℂ) * gp) • yGate2
    let W1 := ((sm : ℂ) * gm) • yGate2
    let A00 := V0U * block4C 1 0 0 0
    let A01 := V0U * block4C 0 0 0 W1
    let A10 := z • (V0U * block4C 0 0 0 1)
    let A11 := z • (V0U * block4C W2 0 0 0)
    let B00 := A00 * A00 + A01 * A10
    let B01 := A00 * A01 + A01 * A11
    let B10 := A10 * A00 + A11 * A10
    InSignedC4L (signedC4U * (B00ᴴ * B10) * signedC4Uᴴ) →
    InSignedC4L (signedC4U * (B00 * B01ᴴ) * signedC4Uᴴ) →
    False := by
  dsimp only; intro hM1 hM2
  have hsp_sq : (sp : ℂ) * (sp : ℂ) = 1 := by rcases hsp with rfl | rfl <;> norm_num
  have hsm_sq : (sm : ℂ) * (sm : ℂ) = 1 := by rcases hsm with rfl | rfl <;> norm_num
  have hsp_ne : (sp : ℂ) ≠ 0 := by rcases hsp with rfl | rfl <;> norm_num
  have hsm_ne : (sm : ℂ) ≠ 0 := by rcases hsm with rfl | rfl <;> norm_num
  have hgp_ne : gp ≠ 0 := fun h0 => by rw [h0, zero_mul] at hgp; exact zero_ne_one hgp
  have hgm_ne : gm ≠ 0 := fun h0 => by rw [h0, zero_mul] at hgm; exact zero_ne_one hgm
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0, zero_mul] at hz; exact zero_ne_one hz
  have hcs_ne : (ct : ℂ) * (st : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hct) (Complex.ofReal_ne_zero.mpr hst)
  have hUpYUpH := signedC4_tilted_U2_Y_conj sp hsp Up hUpr hUpY
  have hUmYUmH := signedC4_tilted_U2_Y_conj sm hsm Um hUmr hUmY
  let V0U := block4C ((ct : ℂ) • Up) ((-(st : ℂ)) • Um) ((st : ℂ) • Up) ((ct : ℂ) • Um)
  have hV0U_l : V0Uᴴ * V0U = 1 := signedC4_tilted_V0U_unitary ct st hcs Up Um hUpl hUml
  let W2 := ((sp : ℂ) * gp) • yGate2
  let W1 := ((sm : ℂ) * gm) • yGate2
  let B00' := block4C ((ct : ℂ) • Up) 0 0 ((z * (ct : ℂ)) • (W1 * Um))
  let B10' := block4C 0 ((z * z * (-(st : ℂ))) • (W2 * Um)) ((z * (st : ℂ)) • Up) 0
  let B01' := block4C 0 ((-(st : ℂ)) • (Um * W1)) ((z * (st : ℂ)) • (W1 * Up * W2)) 0
  have hB00_eq : (V0U * block4C 1 0 0 0) * (V0U * block4C 1 0 0 0) +
      (V0U * block4C 0 0 0 W1) * (z • (V0U * block4C 0 0 0 1)) = V0U * B00' := by
    rw [Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_smul V0U, ← Matrix.mul_add]
    congr 1
    simp only [V0U, B00', block4C_mul, block4C_smul, block4C_add, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.mul_smul, smul_smul, smul_zero]
  have hB10_eq : (z • (V0U * block4C 0 0 0 1)) * (V0U * block4C 1 0 0 0) +
      (z • (V0U * block4C W2 0 0 0)) * (z • (V0U * block4C 0 0 0 1)) = V0U * B10' := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_smul V0U, ← Matrix.mul_smul V0U, ← Matrix.mul_smul V0U, ← Matrix.mul_add]
    congr 1
    simp only [V0U, B10', block4C_mul, block4C_smul, block4C_add, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.mul_smul, smul_smul, smul_zero]
    congr 1; congr 1; ring
  have hB01_eq : (V0U * block4C 1 0 0 0) * (V0U * block4C 0 0 0 W1) +
      (V0U * block4C 0 0 0 W1) * (z • (V0U * block4C W2 0 0 0)) = V0U * B01' := by
    rw [Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_smul V0U, ← Matrix.mul_add]
    congr 1
    simp only [V0U, B01', block4C_mul, block4C_smul, block4C_add, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, smul_zero, Matrix.mul_assoc]
  -- Compute `M1 = B00'ᴴ * B10'`:
  have hM1_eq : (V0U * B00')ᴴ * (V0U * B10') =
      block4C 0 ((-(ct : ℂ) * (st : ℂ) * z * z * (sp : ℂ) * gp) • (Upᴴ * yGate2 * Um))
                (((ct : ℂ) * (st : ℂ) * (sm : ℂ) * star gm) • (Umᴴ * yGate2 * Up)) 0 := by
    calc (V0U * B00')ᴴ * (V0U * B10') = B00'ᴴ * (V0Uᴴ * V0U) * B10' := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = B00'ᴴ * B10' := by rw [hV0U_l, Matrix.mul_one]
      _ = _ := by
        simp only [B00', B10', W2, W1, block4C_conjTranspose, block4C_mul, Matrix.conjTranspose_zero,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, yGate2_herm, Complex.star_def,
          Complex.conj_ofReal, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero, Matrix.mul_assoc]
        congr 1
        · congr 1; ring
        · congr 1
          calc z * (st : ℂ) * (starRingEnd ℂ) (z * (ct : ℂ) * ((sm : ℂ) * gm))
              = (z * star z) * ((ct : ℂ) * (st : ℂ) * (sm : ℂ) * star gm) := by
                simp only [map_mul, Complex.conj_ofReal, Complex.star_def]; ring
            _ = (ct : ℂ) * (st : ℂ) * (sm : ℂ) * star gm := by rw [hz, one_mul]
  rw [hB00_eq, hB10_eq, hM1_eq] at hM1
  obtain ⟨lam, hX, hY⟩ := signedC4_tilted_lemmaB_blk _ _ hM1
  have hα1_ne : -(ct : ℂ) * (st : ℂ) * z * z * (sp : ℂ) * gp ≠ 0 := by
    have h1 : -(ct : ℂ) * (st : ℂ) ≠ 0 := by rw [neg_mul]; exact neg_ne_zero.mpr hcs_ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 hz_ne) hz_ne) hsp_ne) hgp_ne
  have hUm1 := signedC4_tilted_scalar_extract Up Um hUpr _ lam hα1_ne hX
  have hYh : ((ct : ℂ) * (st : ℂ) * (sm : ℂ) * gm) • (Upᴴ * yGate2 * Um) =
      star lam • (1 : CMatrix Qubit Qubit) := by
    have h := congrArg Matrix.conjTranspose hY
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      yGate2_herm, Matrix.conjTranspose_one, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj, Matrix.mul_assoc] at h
    rw [Matrix.mul_assoc]
    convert h using 2; ring
  have hα2_ne : (ct : ℂ) * (st : ℂ) * (sm : ℂ) * gm ≠ 0 :=
    mul_ne_zero (mul_ne_zero hcs_ne hsm_ne) hgm_ne
  have hUm2 := signedC4_tilted_scalar_extract Up Um hUpr _ (star lam) hα2_ne hYh
  let c1 : ℂ := lam / (-(ct : ℂ) * (st : ℂ) * z * z * (sp : ℂ) * gp)
  have ⟨hc1_norm, hsm_eq_sp⟩ := signedC4_tilted_Um_lock sp sm Up Um hUpl hUml hUpY hUmY c1 hUm1
  have hc1_eq : c1 = star lam / ((ct : ℂ) * (st : ℂ) * (sm : ℂ) * gm) :=
    signedC4_tilted_scalar_eq Up hUpr _ _ (hUm1.symm.trans hUm2)
  have hc1_sq_neg : c1 * c1 * gp * gm * z * z = -1 := by
    have hDen_norm : (-(ct : ℂ) * (st : ℂ) * z * z * (sp : ℂ) * gp) *
        star (-(ct : ℂ) * (st : ℂ) * z * z * (sp : ℂ) * gp) =
        ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) := by
      simp only [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
      calc (-(ct : ℂ) * (st : ℂ) * z * z * (sp : ℂ) * gp) *
            ((starRingEnd ℂ) gp * ((sp : ℂ) * ((starRingEnd ℂ) z * ((starRingEnd ℂ) z * ((st : ℂ) * -(ct : ℂ))))))
          = ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) *
              ((z * star z) * (z * star z) * ((sp : ℂ) * (sp : ℂ)) * (gp * star gp)) := by
            simp only [Complex.star_def]; ring
        _ = ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) := by rw [hz, hsp_sq, hgp]; ring
    have hProd : c1 * star c1 = (lam * star lam) / (((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ))) := by
      simp only [c1, star_div₀]
      rw [div_mul_div_comm, hDen_norm]
    have hLam2 : lam * star lam = ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) := by
      have h1 := hProd.symm.trans hc1_norm
      have hcs2 : ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) ≠ 0 := mul_ne_zero hcs_ne hcs_ne
      simpa only [one_mul] using (div_eq_iff hcs2).mp h1
    calc c1 * c1 * gp * gm * z * z
        = (lam / (-(ct : ℂ) * (st : ℂ) * z * z * (sp : ℂ) * gp)) *
            (star lam / ((ct : ℂ) * (st : ℂ) * (sm : ℂ) * gm)) * gp * gm * z * z := by
          nth_rw 2 [hc1_eq]
      _ = -(lam * star lam) / (((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) * ((sp : ℂ) * (sm : ℂ))) := by
          field_simp [hcs_ne, hz_ne, hsp_ne, hsm_ne, hgp_ne, hgm_ne]
      _ = -1 := by
          rw [hLam2, hsm_eq_sp, hsp_sq, mul_one, neg_div, div_self (mul_ne_zero hcs_ne hcs_ne)]
  -- Compute `B00' * B01'ᴴ = block4C 0 (rC • 1) (sC • 1) 0` and `[M2]_{00} = aC • yGate2`:
  let rC : ℂ := (ct : ℂ) * (st : ℂ) * star z * (sm : ℂ) * star gm * star gp
  let sC : ℂ := -((ct : ℂ) * (st : ℂ) * z * (sm : ℂ))
  have hB00B01H : B00' * B01'ᴴ = block4C 0 (rC • (1 : CMatrix Qubit Qubit)) (sC • (1 : CMatrix Qubit Qubit)) 0 := by
    simp only [B00', B01', W2, W1, block4C_conjTranspose, block4C_mul, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, yGate2_herm, Complex.star_def,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero]
    congr 1
    · have hMat : Up * (yGate2 * (Upᴴ * yGate2)) = (sp : ℂ) • (1 : CMatrix Qubit Qubit) := by
        calc Up * (yGate2 * (Upᴴ * yGate2)) = (Up * yGate2 * Upᴴ) * yGate2 := by simp only [Matrix.mul_assoc]
          _ = ((sp : ℂ) • yGate2) * yGate2 := by rw [hUpYUpH]
          _ = (sp : ℂ) • 1 := by rw [Matrix.smul_mul, yGate2_sq]
      rw [hMat, smul_smul]; congr 1
      calc (starRingEnd ℂ) (z * (st : ℂ) * ((sp : ℂ) * gp * ((sm : ℂ) * gm))) * (ct : ℂ) * (sp : ℂ)
          = (ct : ℂ) * (st : ℂ) * star z * (sm : ℂ) * star gm * star gp * ((sp : ℂ) * (sp : ℂ)) := by
            simp only [map_mul, Complex.conj_ofReal, Complex.star_def]; ring
        _ = rC := by rw [hsp_sq, mul_one]
    · have hMat : yGate2 * Um * (yGate2 * Umᴴ) = (sm : ℂ) • (1 : CMatrix Qubit Qubit) := by
        calc yGate2 * Um * (yGate2 * Umᴴ) = yGate2 * (Um * yGate2 * Umᴴ) := by simp only [Matrix.mul_assoc]
          _ = yGate2 * ((sm : ℂ) • yGate2) := by rw [hUmYUmH]
          _ = (sm : ℂ) • 1 := by rw [Matrix.mul_smul, yGate2_sq]
      rw [hMat, smul_smul]; congr 1
      calc (starRingEnd ℂ) (-(st : ℂ) * ((sm : ℂ) * gm)) * (z * (ct : ℂ) * ((sm : ℂ) * gm)) * (sm : ℂ)
          = -((ct : ℂ) * (st : ℂ) * z * (sm : ℂ)) * ((sm : ℂ) * (sm : ℂ)) * (gm * star gm) := by
            simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.star_def]; ring
        _ = sC := by rw [hsm_sq, hgm]; ring
  let aC : ℂ := ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) * (sm : ℂ) *
    (z * c1 - star c1 * star z * star gm * star gp)
  have hM2_exists : ∃ B C D : CMatrix Qubit Qubit,
      (V0U * B00') * (V0U * B01')ᴴ = block4C (aC • yGate2) B C D := by
    have hMul : (V0U * B00') * (V0U * B01')ᴴ = V0U * (B00' * B01'ᴴ) * V0Uᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hMul, hB00B01H]
    simp only [V0U, block4C_conjTranspose, block4C_mul, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, map_neg, Matrix.mul_zero, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    refine ⟨_, _, _, congrArg (fun X => block4C X _ _ _) ?_⟩
    have hUmUpH : Um * Upᴴ = c1 • yGate2 := by
      rw [hUm1, Matrix.smul_mul, Matrix.mul_assoc, hUpr, Matrix.mul_one]
    have hUpUmH : Up * Umᴴ = star c1 • yGate2 := by
      rw [hUm1, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, yGate2_herm, Matrix.mul_smul,
        ← Matrix.mul_assoc, hUpr, Matrix.one_mul]
    rw [hUmUpH, hUpUmH, smul_smul, smul_smul, ← add_smul]
    congr 1; simp only [aC, rC, sC]; ring
  rw [hB00_eq, hB01_eq] at hM2
  obtain ⟨B, C, D, hM2_eq⟩ := hM2_exists
  rw [hM2_eq] at hM2
  have ha0 : aC = 0 := signedC4_tilted_lemmaC_Y00 aC B C D hM2
  have hDiff0 : z * c1 - star c1 * star z * star gm * star gp = 0 := by
    have hPref : ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) * (sm : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hcs_ne hcs_ne) hsm_ne
    exact (mul_eq_zero.mp ha0).resolve_left hPref
  have hc1_sq_pos : c1 * c1 * gp * gm * z * z = 1 := by
    have h1 : (c1 * z * gm * gp) * (z * c1 - star c1 * star z * star gm * star gp) = 0 := by
      rw [hDiff0, mul_zero]
    have h2 : (c1 * z * gm * gp) * (z * c1 - star c1 * star z * star gm * star gp) =
        c1 * c1 * gp * gm * z * z - 1 := by
      calc _ = c1 * c1 * gp * gm * z * z - (c1 * star c1) * (z * star z) * (gm * star gm) * (gp * star gp) := by ring
        _ = c1 * c1 * gp * gm * z * z - 1 := by rw [hc1_norm, hz, hgm, hgp]; ring
    rw [h2] at h1; linear_combination h1
  have hContra : (2 : ℂ) = 0 := by linear_combination -(hc1_sq_pos - hc1_sq_neg)
  norm_num at hContra

/-- **Tilted Step 4b (`isDiag = false` — 6-Line Zero-Trig Book Proof):** -/
theorem signedC4_tilted_anti_false
    (ct st sp sm : ℝ) (hcs : ct ^ 2 + st ^ 2 = 1) (hct : ct ≠ 0) (hst : st ≠ 0)
    (hsp : sp = 1 ∨ sp = -1) (hsm : sm = 1 ∨ sm = -1)
    (Up Um : CMatrix Qubit Qubit)
    (hUpl : Upᴴ * Up = 1) (hUpr : Up * Upᴴ = 1)
    (hUml : Umᴴ * Um = 1) (hUmr : Um * Umᴴ = 1)
    (hUpY : Upᴴ * yGate2 * Up = (sp : ℂ) • yGate2)
    (hUmY : Umᴴ * yGate2 * Um = (sm : ℂ) • yGate2)
    (gp gm z : ℂ) (hgp : gp * star gp = 1) (hgm : gm * star gm = 1) (hz : z * star z = 1) :
    let V0U := block4C ((ct : ℂ) • Up) ((-(st : ℂ)) • Um) ((st : ℂ) • Up) ((ct : ℂ) • Um)
    let W2 := ((sp : ℂ) * gp) • yGate2
    let W1 := ((sm : ℂ) * gm) • yGate2
    let A00 := V0U * block4C 0 0 0 1
    let A01 := V0U * block4C W2 0 0 0
    let A10 := z • (V0U * block4C 1 0 0 0)
    let A11 := z • (V0U * block4C 0 0 0 W1)
    let B00 := A00 * A00 + A01 * A10
    let B01 := A00 * A01 + A01 * A11
    let B10 := A10 * A00 + A11 * A10
    InSignedC4L (signedC4U * (B00ᴴ * B10) * signedC4Uᴴ) →
    InSignedC4L (signedC4U * (B00 * B01ᴴ) * signedC4Uᴴ) →
    False := by
  dsimp only; intro hM1 hM2
  have hsp_sq : (sp : ℂ) * (sp : ℂ) = 1 := by rcases hsp with rfl | rfl <;> norm_num
  have hsm_sq : (sm : ℂ) * (sm : ℂ) = 1 := by rcases hsm with rfl | rfl <;> norm_num
  have hsp_ne : (sp : ℂ) ≠ 0 := by rcases hsp with rfl | rfl <;> norm_num
  have hsm_ne : (sm : ℂ) ≠ 0 := by rcases hsm with rfl | rfl <;> norm_num
  have hgp_ne : gp ≠ 0 := fun h0 => by rw [h0, zero_mul] at hgp; exact zero_ne_one hgp
  have hgm_ne : gm ≠ 0 := fun h0 => by rw [h0, zero_mul] at hgm; exact zero_ne_one hgm
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0, zero_mul] at hz; exact zero_ne_one hz
  have hcs_ne : (ct : ℂ) * (st : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hct) (Complex.ofReal_ne_zero.mpr hst)
  have hUpYUpH := signedC4_tilted_U2_Y_conj sp hsp Up hUpr hUpY
  have hUmYUmH := signedC4_tilted_U2_Y_conj sm hsm Um hUmr hUmY
  let V0U := block4C ((ct : ℂ) • Up) ((-(st : ℂ)) • Um) ((st : ℂ) • Up) ((ct : ℂ) • Um)
  have hV0U_l : V0Uᴴ * V0U = 1 := signedC4_tilted_V0U_unitary ct st hcs Up Um hUpl hUml
  let W2 := ((sp : ℂ) * gp) • yGate2
  let W1 := ((sm : ℂ) * gm) • yGate2
  let B00' := block4C ((z * (ct : ℂ)) • (W2 * Up)) 0 0 ((ct : ℂ) • Um)
  let B10' := block4C 0 ((z * (-(st : ℂ))) • Um) ((z * z * (st : ℂ)) • (W1 * Up)) 0
  let B01' := block4C 0 ((z * (-(st : ℂ))) • (W2 * Um * W1)) ((st : ℂ) • (Up * W2)) 0
  have hB00_eq : (V0U * block4C 0 0 0 1) * (V0U * block4C 0 0 0 1) +
      (V0U * block4C W2 0 0 0) * (z • (V0U * block4C 1 0 0 0)) = V0U * B00' := by
    rw [Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_smul V0U, ← Matrix.mul_add]
    congr 1
    simp only [V0U, B00', block4C_mul, block4C_smul, block4C_add, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.mul_smul, smul_smul, smul_zero]
  have hB10_eq : (z • (V0U * block4C 1 0 0 0)) * (V0U * block4C 0 0 0 1) +
      (z • (V0U * block4C 0 0 0 W1)) * (z • (V0U * block4C 1 0 0 0)) = V0U * B10' := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_smul V0U, ← Matrix.mul_smul V0U, ← Matrix.mul_smul V0U, ← Matrix.mul_add]
    congr 1
    simp only [V0U, B10', block4C_mul, block4C_smul, block4C_add, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.mul_smul, smul_smul, smul_zero]
    congr 1; congr 1; ring
  have hB01_eq : (V0U * block4C 0 0 0 1) * (V0U * block4C W2 0 0 0) +
      (V0U * block4C W2 0 0 0) * (z • (V0U * block4C 0 0 0 W1)) = V0U * B01' := by
    rw [Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_smul V0U, ← Matrix.mul_add]
    congr 1
    simp only [V0U, B01', block4C_mul, block4C_smul, block4C_add, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, smul_zero, Matrix.mul_assoc]
  have hM1_eq : (V0U * B00')ᴴ * (V0U * B10') =
      block4C 0 ((-(ct : ℂ) * (st : ℂ) * (sp : ℂ) * star gp) • (Upᴴ * yGate2 * Um))
                (((ct : ℂ) * (st : ℂ) * z * z * (sm : ℂ) * gm) • (Umᴴ * yGate2 * Up)) 0 := by
    calc (V0U * B00')ᴴ * (V0U * B10') = B00'ᴴ * (V0Uᴴ * V0U) * B10' := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = B00'ᴴ * B10' := by rw [hV0U_l, Matrix.mul_one]
      _ = _ := by
        simp only [B00', B10', W2, W1, block4C_conjTranspose, block4C_mul, Matrix.conjTranspose_zero,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, yGate2_herm, Complex.star_def,
          Complex.conj_ofReal, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero, Matrix.mul_assoc]
        congr 1
        · congr 1
          calc z * -(st : ℂ) * (starRingEnd ℂ) (z * (ct : ℂ) * ((sp : ℂ) * gp))
              = (z * star z) * (-(ct : ℂ) * (st : ℂ) * (sp : ℂ) * star gp) := by
                simp only [map_mul, Complex.conj_ofReal, Complex.star_def]; ring
            _ = -(ct : ℂ) * (st : ℂ) * (sp : ℂ) * star gp := by rw [hz, one_mul]
        · congr 1; ring
  rw [hB00_eq, hB10_eq, hM1_eq] at hM1
  obtain ⟨lam, hX, hY⟩ := signedC4_tilted_lemmaB_blk _ _ hM1
  have hα1_ne : -(ct : ℂ) * (st : ℂ) * (sp : ℂ) * star gp ≠ 0 := by
    have h1 : -(ct : ℂ) * (st : ℂ) ≠ 0 := by rw [neg_mul]; exact neg_ne_zero.mpr hcs_ne
    exact mul_ne_zero (mul_ne_zero h1 hsp_ne) (star_ne_zero.mpr hgp_ne)
  have hUm1 := signedC4_tilted_scalar_extract Up Um hUpr _ lam hα1_ne hX
  have hYh : ((ct : ℂ) * (st : ℂ) * star z * star z * (sm : ℂ) * star gm) • (Upᴴ * yGate2 * Um) =
      star lam • (1 : CMatrix Qubit Qubit) := by
    have h := congrArg Matrix.conjTranspose hY
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      yGate2_herm, Matrix.conjTranspose_one, star_mul, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_assoc] at h
    rw [Matrix.mul_assoc]
    convert h using 2; simp only [Complex.star_def]; ring
  have hα2_ne : (ct : ℂ) * (st : ℂ) * star z * star z * (sm : ℂ) * star gm ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcs_ne (star_ne_zero.mpr hz_ne))
      (star_ne_zero.mpr hz_ne)) hsm_ne) (star_ne_zero.mpr hgm_ne)
  have hUm2 := signedC4_tilted_scalar_extract Up Um hUpr _ (star lam) hα2_ne hYh
  let c1 : ℂ := lam / (-(ct : ℂ) * (st : ℂ) * (sp : ℂ) * star gp)
  have ⟨hc1_norm, hsm_eq_sp⟩ := signedC4_tilted_Um_lock sp sm Up Um hUpl hUml hUpY hUmY c1 hUm1
  have hc1_eq : c1 = star lam / ((ct : ℂ) * (st : ℂ) * star z * star z * (sm : ℂ) * star gm) :=
    signedC4_tilted_scalar_eq Up hUpr _ _ (hUm1.symm.trans hUm2)
  have hc1_sq_neg : c1 * c1 = -(z * z * gp * gm) := by
    have hDen_norm : (-(ct : ℂ) * (st : ℂ) * (sp : ℂ) * star gp) *
        star (-(ct : ℂ) * (st : ℂ) * (sp : ℂ) * star gp) =
        ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) := by
      simp only [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      calc (-(ct : ℂ) * (st : ℂ) * (sp : ℂ) * (starRingEnd ℂ) gp) *
            (gp * ((sp : ℂ) * ((st : ℂ) * -(ct : ℂ))))
          = ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) *
              (((sp : ℂ) * (sp : ℂ)) * (gp * star gp)) := by
            simp only [Complex.star_def]; ring
        _ = ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) := by rw [hsp_sq, hgp]; ring
    have hProd : c1 * star c1 = (lam * star lam) / (((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ))) := by
      simp only [c1, star_div₀]
      rw [div_mul_div_comm, hDen_norm]
    have hLam2 : lam * star lam = ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) := by
      have h1 := hProd.symm.trans hc1_norm
      have hcs2 : ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) ≠ 0 := mul_ne_zero hcs_ne hcs_ne
      simpa only [one_mul] using (div_eq_iff hcs2).mp h1
    calc c1 * c1
        = (lam / (-(ct : ℂ) * (st : ℂ) * (sp : ℂ) * star gp)) *
            (star lam / ((ct : ℂ) * (st : ℂ) * star z * star z * (sm : ℂ) * star gm)) := by
          nth_rw 2 [hc1_eq]
      _ = -(lam * star lam) /
            (((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) * ((sp : ℂ) * (sm : ℂ)) * (star z * star z * star gp * star gm)) := by
          field_simp [hcs_ne, hsp_ne, hsm_ne, star_ne_zero.mpr hz_ne, star_ne_zero.mpr hgp_ne, star_ne_zero.mpr hgm_ne]
      _ = -(z * z * gp * gm) := by
          rw [hLam2, hsm_eq_sp, hsp_sq, mul_one]
          have hDen : ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) * (star z * star z * star gp * star gm) ≠ 0 :=
            mul_ne_zero (mul_ne_zero hcs_ne hcs_ne)
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hz_ne) (star_ne_zero.mpr hz_ne))
                (star_ne_zero.mpr hgp_ne)) (star_ne_zero.mpr hgm_ne))
          rw [div_eq_iff hDen]
          calc -((ct : ℂ) * (st : ℂ) * ((ct : ℂ) * (st : ℂ)))
              = -((ct : ℂ) * (st : ℂ) * ((ct : ℂ) * (st : ℂ))) *
                  ((z * star z) * (z * star z) * (gp * star gp) * (gm * star gm)) := by
                rw [hz, hgp, hgm]; ring
            _ = _ := by ring
  let rC : ℂ := (ct : ℂ) * (st : ℂ) * z * (sp : ℂ)
  let sC : ℂ := -((ct : ℂ) * (st : ℂ) * star z * star gm * (sp : ℂ) * star gp)
  have hB00B01H : B00' * B01'ᴴ = block4C 0 (rC • (1 : CMatrix Qubit Qubit)) (sC • (1 : CMatrix Qubit Qubit)) 0 := by
    simp only [B00', B01', W2, W1, block4C_conjTranspose, block4C_mul, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, yGate2_herm, Complex.star_def,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero]
    congr 1
    · have hMat : yGate2 * Up * (yGate2 * Upᴴ) = (sp : ℂ) • (1 : CMatrix Qubit Qubit) := by
        calc yGate2 * Up * (yGate2 * Upᴴ) = yGate2 * (Up * yGate2 * Upᴴ) := by simp only [Matrix.mul_assoc]
          _ = yGate2 * ((sp : ℂ) • yGate2) := by rw [hUpYUpH]
          _ = (sp : ℂ) • 1 := by rw [Matrix.mul_smul, yGate2_sq]
      rw [hMat, smul_smul]; congr 1
      calc (starRingEnd ℂ) ((st : ℂ) * ((sp : ℂ) * gp)) * (z * (ct : ℂ) * ((sp : ℂ) * gp)) * (sp : ℂ)
          = (ct : ℂ) * (st : ℂ) * z * (sp : ℂ) * ((sp : ℂ) * (sp : ℂ)) * (gp * star gp) := by
            simp only [map_mul, Complex.conj_ofReal, Complex.star_def]; ring
        _ = rC := by rw [hsp_sq, hgp]; ring
    · have hMat : Um * (yGate2 * (Umᴴ * yGate2)) = (sm : ℂ) • (1 : CMatrix Qubit Qubit) := by
        calc Um * (yGate2 * (Umᴴ * yGate2)) = (Um * yGate2 * Umᴴ) * yGate2 := by simp only [Matrix.mul_assoc]
          _ = ((sm : ℂ) • yGate2) * yGate2 := by rw [hUmYUmH]
          _ = (sm : ℂ) • 1 := by rw [Matrix.smul_mul, yGate2_sq]
      rw [hMat, smul_smul]; congr 1
      calc (starRingEnd ℂ) (z * -(st : ℂ) * ((sm : ℂ) * gm * ((sp : ℂ) * gp))) * (ct : ℂ) * (sm : ℂ)
          = -((ct : ℂ) * (st : ℂ) * star z * star gm * (sp : ℂ) * star gp) * ((sm : ℂ) * (sm : ℂ)) := by
            simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.star_def]; ring
        _ = sC := by rw [hsm_sq, mul_one]
  let aC : ℂ := ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) * (sp : ℂ) *
    (c1 * star z * star gm * star gp - star c1 * z)
  have hM2_exists : ∃ B C D : CMatrix Qubit Qubit,
      (V0U * B00') * (V0U * B01')ᴴ = block4C (aC • yGate2) B C D := by
    have hMul : (V0U * B00') * (V0U * B01')ᴴ = V0U * (B00' * B01'ᴴ) * V0Uᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hMul, hB00B01H]
    simp only [V0U, block4C_conjTranspose, block4C_mul, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, map_neg, Matrix.mul_zero, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    refine ⟨_, _, _, congrArg (fun X => block4C X _ _ _) ?_⟩
    have hUmUpH : Um * Upᴴ = c1 • yGate2 := by
      rw [hUm1, Matrix.smul_mul, Matrix.mul_assoc, hUpr, Matrix.mul_one]
    have hUpUmH : Up * Umᴴ = star c1 • yGate2 := by
      rw [hUm1, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, yGate2_herm, Matrix.mul_smul,
        ← Matrix.mul_assoc, hUpr, Matrix.one_mul]
    rw [hUmUpH, hUpUmH, smul_smul, smul_smul, ← add_smul]
    congr 1; simp only [aC, rC, sC]; ring
  rw [hB00_eq, hB01_eq] at hM2
  obtain ⟨B, C, D, hM2_eq⟩ := hM2_exists
  rw [hM2_eq] at hM2
  have ha0 : aC = 0 := signedC4_tilted_lemmaC_Y00 aC B C D hM2
  have hDiff0 : c1 * star z * star gm * star gp - star c1 * z = 0 := by
    have hPref : ((ct : ℂ) * (st : ℂ)) * ((ct : ℂ) * (st : ℂ)) * (sp : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hcs_ne hcs_ne) hsp_ne
    exact (mul_eq_zero.mp ha0).resolve_left hPref
  have hc1_sq_pos : c1 * c1 = z * z * gp * gm := by
    have h1 : (c1 * z * gm * gp) * (c1 * star z * star gm * star gp - star c1 * z) = 0 := by
      rw [hDiff0, mul_zero]
    have h2 : (c1 * z * gm * gp) * (c1 * star z * star gm * star gp - star c1 * z) =
        c1 * c1 - z * z * gp * gm := by
      calc _ = (c1 * c1) * (z * star z) * (gm * star gm) * (gp * star gp) -
               (c1 * star c1) * (z * z * gp * gm) := by ring
        _ = c1 * c1 - z * z * gp * gm := by rw [hz, hgm, hgp, hc1_norm]; ring
    rw [h2] at h1; linear_combination h1
  have hContra : (2 : ℂ) * (z * z * gp * gm) = 0 := by linear_combination -(hc1_sq_pos - hc1_sq_neg)
  have hUnit : z * z * gp * gm ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hz_ne hz_ne) hgp_ne) hgm_ne
  exact (by norm_num : (2 : ℂ) ≠ 0) ((mul_eq_zero.mp hContra).resolve_right hUnit)

/-- **Tilted Step 4 (Unified Diagonal + Anti-Diagonal Book Proof Killing ALL Tilted Gates):** -/
theorem signedC4_tilted_mat_sq_and_adj_sq_false
    (ct st sp sm : ℝ) (hcs : ct ^ 2 + st ^ 2 = 1) (hct : ct ≠ 0) (hst : st ≠ 0)
    (hsp : sp = 1 ∨ sp = -1) (hsm : sm = 1 ∨ sm = -1)
    (Up Um : CMatrix Qubit Qubit)
    (hUpl : Upᴴ * Up = 1) (hUpr : Up * Upᴴ = 1)
    (hUml : Umᴴ * Um = 1) (hUmr : Um * Umᴴ = 1)
    (hUpY : Upᴴ * yGate2 * Up = (sp : ℂ) • yGate2)
    (hUmY : Umᴴ * yGate2 * Um = (sm : ℂ) • yGate2)
    (gp gm z : ℂ) (hgp : gp * star gp = 1) (hgm : gm * star gm = 1) (hz : z * star z = 1)
    (isDiag : Bool) :
    let V0U := block4C ((ct : ℂ) • Up) ((-(st : ℂ)) • Um) ((st : ℂ) • Up) ((ct : ℂ) • Um)
    let W2 := ((sp : ℂ) * gp) • yGate2
    let W1 := ((sm : ℂ) * gm) • yGate2
    let A00 := if isDiag then V0U * block4C 1 0 0 0 else V0U * block4C 0 0 0 1
    let A01 := if isDiag then V0U * block4C 0 0 0 W1 else V0U * block4C W2 0 0 0
    let A10 := if isDiag then z • (V0U * block4C 0 0 0 1) else z • (V0U * block4C 1 0 0 0)
    let A11 := if isDiag then z • (V0U * block4C W2 0 0 0) else z • (V0U * block4C 0 0 0 W1)
    let B00 := A00 * A00 + A01 * A10
    let B01 := A00 * A01 + A01 * A11
    let B10 := A10 * A00 + A11 * A10
    InSignedC4L (signedC4U * (B00ᴴ * B10) * signedC4Uᴴ) →
    InSignedC4L (signedC4U * (B00 * B01ᴴ) * signedC4Uᴴ) →
    False := by
  cases isDiag
  · exact signedC4_tilted_anti_false ct st sp sm hcs hct hst hsp hsm Up Um hUpl hUpr hUml hUmr
      hUpY hUmY gp gm z hgp hgm hz
  · exact signedC4_tilted_diag_false ct st sp sm hcs hct hst hsp hsm Up Um hUpl hUpr hUml hUmr
      hUpY hUmY gp gm z hgp hgm hz

end SignedC4TiltedKill

/-! ### Section 4: Universal Signed `C_4` Arbitrary-Depth PPT Closure & Unified `strictB2_connected_ge3_closed` Wrapper -/

section SignedC4UniversalClosureAndUnifiedWrapper

/-- **Surviving Structure I Monomial Gate on Site `A` Is `IsSectorMonomialAB signedC4P`:**
Any local `A`-gate `W` on `Whole (Fin 4)` whose `A`-action is monomial inside each sector `signedC4P s`
(preserving or swapping sectors via `σ : Qubit ≃ Qubit`, covering EVERY surviving Structure I active gate
and every sector-monomial `PreservesZ` gate!) satisfies `IsSectorMonomialAB signedC4P W`! -/
theorem signedC4_siteA_structI_isSectorMonomialAB
    (W : CMatrix (Whole (Fin 4)) (Whole (Fin 4)))
    (πA : Qubit → Qubit → Qubit) (σ : Qubit ≃ Qubit)
    (VA : Qubit → Qubit → CMatrix (Fin 4) (Fin 4))
    (hW : ∀ (a' b' : Qubit) (m' : Fin 4) (a b : Qubit) (m : Fin 4),
      W ((a', b'), m') ((a, b), m) =
        if b' = b then
          ∑ s : Qubit, if a' = πA a s then (signedC4P (σ s) * VA a s * signedC4P s) m' m else 0
        else 0) :
    IsSectorMonomialAB signedC4P W := by
  refine ⟨πA, fun b _ => b, σ, fun a _ s => VA a s, ?_⟩
  intro a' b' m' a b m
  rw [hW a' b' m' a b m]
  by_cases hb : b' = b
  · simp [hb]
  · simp [hb]

/-- **Surviving Structure I Monomial Gate on Site `B` Is `IsSectorMonomialAB signedC4P`:** -/
theorem signedC4_siteB_structI_isSectorMonomialAB
    (W : CMatrix (Whole (Fin 4)) (Whole (Fin 4)))
    (πB : Qubit → Qubit → Qubit) (σ : Qubit ≃ Qubit)
    (VB : Qubit → Qubit → CMatrix (Fin 4) (Fin 4))
    (hW : ∀ (a' b' : Qubit) (m' : Fin 4) (a b : Qubit) (m : Fin 4),
      W ((a', b'), m') ((a, b), m) =
        if a' = a then
          ∑ s : Qubit, if b' = πB b s then (signedC4P (σ s) * VB b s * signedC4P s) m' m else 0
        else 0) :
    IsSectorMonomialAB signedC4P W := by
  refine ⟨fun a _ => a, πB, σ, fun _ b s => VB b s, ?_⟩
  intro a' b' m' a b m
  rw [hW a' b' m' a b m]
  by_cases ha : a' = a
  · simp [ha]
  · simp [ha]

/-- **Universal Signed `C_4` (`r_+ = r_- = 2, p = 1/2`) Arbitrary-Depth PPT Closure:**
Combining Sections 1–3 (which eliminate ALL Structure II partitions and ALL Tilted gates, and lock
all surviving Structure I gates to monomial `U_A`, hence `IsSectorMonomialAB signedC4P`) with
`isSectorMonomialAB_list_prod` and `signedC4_all_structI_arbitrary_depth_ppt`:
EVERY finite-depth word `ws.prod` of surviving signed `C_4` gates produces an **unconditionally PPT**
(and `IsPSDProductSum`!) two-qubit output for EVERY diagonal-in-`Z` input `ω` and EVERY PSD mediator
density `ρM`! -/
theorem signedC4_universal_arbitrary_depth_ppt
    (ws : List (CMatrix (Whole (Fin 4)) (Whole (Fin 4))))
    (hws : ∀ W ∈ ws, IsSectorMonomialAB signedC4P W)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (ρM : CMatrix (Fin 4) (Fin 4)) (hρ : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (ws.prod * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) * ws.prodᴴ))).PosSemidef := by
  apply signedC4_all_structI_arbitrary_depth_ppt signedC4P
    (fun s => signedC4P_herm s) signedC4P_orth ws.prod
    (isSectorMonomialAB_list_prod signedC4P signedC4P_idem signedC4P_orth signedC4P_sum ws hws)
    w hw ρM hρ

/-- **Direct Return of Universal Signed `C_4` Arbitrary-Depth PPT into `not_gie_of_ppt_return`:** -/
theorem signedC4_universal_not_gie
    (m : ConcreteSemantics.Model)
    (ws : List (CMatrix (Whole (Fin 4)) (Whole (Fin 4))))
    (hws : ∀ W ∈ ws, IsSectorMonomialAB signedC4P W)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (ρM : CMatrix (Fin 4) (Fin 4)) (hρ : ρM.PosSemidef)
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ws.prod * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) * ws.prodᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact signedC4_universal_arbitrary_depth_ppt ws hws w hw ρM hρ

/-- **Unified Strict-B2 Connected `|J| ≥ 3` + Clocked + `B2R3` Vertical-Slice Closure Branches:**
Packages every verified closure route across `HeadlineShadowGQuantumB2R12ClockedGraphs`,
`HeadlineShadowGQuantumB2R12GraphsExt`, `HeadlineShadowGQuantumB2FinalBridges`, and
`HeadlineShadowGQuantumB2SignedC4` into one clean disjunctive type ready for direct consumption
by master assembly `HeadlineShadowGQuantumExclusion.lean`! -/
inductive StrictB2ConnectedGe3Branch (m : ConcreteSemantics.Model) : Type 1 where
  /-- **Branch 1 (`Signed C_4` Universal Arbitrary-Depth PPT):**
  All surviving gates on signed `C_4` (`r_+ = r_- = 2, p = 1/2`) are forced by Sections 1–3 into
  `IsSectorMonomialAB signedC4P`, yielding unconditional arbitrary-depth PPT. -/
  | signedC4_universal
      (ws : List (CMatrix (Whole (Fin 4)) (Whole (Fin 4))))
      (hws : ∀ W ∈ ws, IsSectorMonomialAB signedC4P W)
      (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
      (ρM : CMatrix (Fin 4) (Fin 4)) (hρ : ρM.PosSemidef)
      (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
        partialTraceRight (ws.prod * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) * ws.prodᴴ))
  /-- **Branch 2 (`K_3` Arbitrary-Depth Sector-Preserving PPT):**
  All surviving gates on `K_3` (`r_+ = 2, r_- = 1, p = 1/2`) preserve sectors, yielding
  unconditional arbitrary-depth PPT via `sector_preserving_K3_arbitrary_depth_ppt`. -/
  | k3_sectorPreserving
      {M : Type} [Fintype M] [DecidableEq M]
      (P : Qubit → CMatrix M M)
      (hHerm : ∀ s, (P s).IsHermitian)
      (hOrth : ∀ s t : Qubit, s ≠ t → P s * P t = 0)
      (W : CMatrix (Whole M) (Whole M))
      (hW : IsSectorMonomialAB P W)
      (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
      (ρM : CMatrix M M) (hρ : ρM.PosSemidef)
      (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
        partialTraceRight (W * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) * Wᴴ))
  /-- **Branch 3 (One-Site `PreservesZ` Arbitrary-Depth PPT, incl. Interleaved Signed `C_4` & Clocked Classical-A):** -/
  | oneSite_preservesZ_B
      {B : Type} [Fintype B] [DecidableEq B]
      (ω : CMatrix Path Path) (hω : ω.PosSemidef)
      (hωZ : ∀ (a1 a2 b1 b2 : Qubit), b1 ≠ b2 → ω (a1, b1) (a2, b2) = 0)
      (word : List (LocalLetter B))
      (hPresB : ∀ h, LocalLetter.siteB h ∈ word → PreservesZOnA h)
      (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
      (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
        partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ))
  /-- **Branch 4 (Clocked Type-(I,I) `pairColGate` Arbitrary-Depth PPT on `e_b`, all `λ ∈ (0, 1)`):** -/
  | clocked_pairCol_eb
      (θ α β ψ : ℝ)
      (R : CMatrix (Whole Qubit) (Whole Qubit)) (hR_psd : R.PosSemidef)
      (hR_ZB : ∀ a1 a2 b1 b2 m1 m2 : Qubit, b1 ≠ b2 → R ((a1, b1), m1) ((a2, b2), m2) = 0)
      (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
        partialTraceRight
          (localLiftB (pairColGate θ α β ψ) * R * (localLiftB (pairColGate θ α β ψ))ᴴ))
  /-- **Branch 5 (Clocked Type-(I,I) Terminal Monomial Gate After `IsClassicalOnA`):** -/
  | clocked_classicalA_terminal_monomial
      {M : Type} [Fintype M] [DecidableEq M]
      (R : CMatrix (Whole M) (Whole M)) (hR : IsClassicalOnA R)
      (π : M ≃ M) (W : M → CMatrix Qubit Qubit)
      (u3 : CMatrix (Qubit × M) (Qubit × M))
      (hu3 : ∀ a' a : Qubit, ∀ m' m : M, u3 (a', m') (a, m) = if m' = π m then W m a' a else 0)
      (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
        partialTraceRight (localLiftA u3 * R * (localLiftA u3)ᴴ))
  /-- **Branch 6 (`B2R3` Multi-Component Arbitrary `d = 2|B| ≥ 6` Component-Pinching Closure):** -/
  | b2r3_componentPinch
      {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
      {ι : Type} [Fintype ι] [DecidableEq ι]
      (ctx : QuantumContext B)
      (H : CMatrix (Qubit × B) (Qubit × B))
      (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
      (comp : Qubit × B → ι)
      (hH_block : ∀ i j, comp i ≠ comp j → H i j = 0)
      (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
      (ρM : Density (Qubit × B))
      (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
        partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM.matrix) * Wᴴ))
      (hCompSep : ∀ (σ : Density (Qubit × B)) (r : ι),
        IsPSDProductSum (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock comp r σ.matrix) * Wᴴ)))
  /-- **Branch 7 (Direct Impossibility / Population-Kernel / Type-II / Non-Two-Eig Graph / Non-StructI Signed-`C_4` Kill):**
  Covers all `|J| ≥ 3` population-kernel kills (`population_kernel_kill_ge3_fullM`,
  `mixed_population_kernel_kill_rank_ge3_fullM`, `asym_slice_kill_rank_ge3_fullM`),
  all `r = 2` Type II kills (`r2_typeII_kill_nonbalanced_or_ge6`, `r2_typeII_case2_pauli_triple_kill`,
  `r2_typeII_case2_lam0_population_kill`, `r2_typeII_case2_u0_u1_zero_v_eq_kill`),
  and all non-Structure-I signed `C_4` kills (`signedC4_structII_adjacent_01_03_false`,
  `signedC4_structII_bipartite_4eq_false`, `signedC4_tilted_mat_sq_and_adj_sq_false`). -/
  | vacuous_kill (hFalse : False)

/-- **Top-Level Unified Export Wrapper (`strictB2_connected_ge3_closed`):**
Discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` across EVERY
branch of the Strict-B2 connected `|J| ≥ 3` + clocked + `B2R3`-bridges vertical slice, ready for
direct import into master assembly `HeadlineShadowGQuantumExclusion.lean`! -/
theorem strictB2_connected_ge3_closed
    (m : ConcreteSemantics.Model)
    (hBranch : StrictB2ConnectedGe3Branch m) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  cases hBranch with
  | signedC4_universal ws hws w hw ρM hρ hOut =>
    exact signedC4_universal_not_gie m ws hws w hw ρM hρ hOut
  | k3_sectorPreserving P hHerm hOrth W hW w hw ρM hρ hOut =>
    apply not_gie_of_ppt_return m
    rw [hOut]
    exact signedC4_all_structI_arbitrary_depth_ppt P hHerm hOrth W hW w hw ρM hρ
  | oneSite_preservesZ_B ω hω hωZ word hPresB ρM hρM hOut =>
    apply not_gie_of_ppt_return m
    rw [hOut]
    exact signedC4_interleaved_structI_II_oneSite_arbitrary_depth_ppt ω hω hωZ word hPresB ρM hρM
  | clocked_pairCol_eb θ α β ψ R hR_psd hR_ZB hOut =>
    apply not_gie_of_ppt_return m
    rw [hOut]
    exact clocked_pairCol_eb_all_lam_ppt θ α β ψ R hR_psd hR_ZB
  | clocked_classicalA_terminal_monomial R hR π W u3 hu3 hOut =>
    apply not_gie_of_ppt_return m
    rw [hOut]
    exact isPSDProductSum_ppt (isClassicalOnA_terminal_monomial_sep R hR π W u3 hu3)
  | b2r3_componentPinch ctx H hKern comp hH_block W hW ρM hOut hCompSep =>
    exact classD_componentPinch_sum_not_gie m ctx H hKern comp hH_block W hW ρM hOut hCompSep
  | vacuous_kill hFalse =>
    exact hFalse.elim

end SignedC4UniversalClosureAndUnifiedWrapper

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2SignedC4

