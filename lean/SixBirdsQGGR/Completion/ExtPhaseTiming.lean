import SixBirdsQGGR.Completion.ExtSourceCalibration
import SixBirdsQGGR.Completion.CheckedDilationClocks
import SixBirdsQGGR.Completion.TransportWindow
import SixBirdsQGGR.Foundation.Negativity
import SixBirdsQGGR.Verdict.TemporalTest

/-! Route R5 (`ROUTE-EXT-CALIBRATED-EXCLUSION-REGIONS`), Module 2:
1. BMV/QGEM controlled-phase benchmark derived from the actual two-qubit
   `CheckedPotentialPulse.runPulse` unitary on `|++⟩` and intrinsic
   trace-norm negativity (`Foundation/Negativity.lean` via exact partial-transpose
   characteristic polynomial): `φ = b * T / (150 * ħ)` and `𝒩 = (1/2) |sin(φ/2)|`,
   exact normalized table `(0, √2/4, 1/2, 0)`, phase recurrence at `2π`, and
   arbitrarily weak nonzero coupling control. Kept explicitly distinct from R2's
   64×64 bus implementation (`crossedModel`).
2. Gravitational timing law `λ_b(r) = √(1 + 2bΦ(r)/10000)` on the SAME common
   source `crossedModel.force` (`CheckedDilationClocks`, `TransportWindow`,
   `TransportSource`), source-off preservation of trusted local lab gates,
   depolarizing convex-mixture derivation of `|S| = 2√2 v`, sharp threshold
   `v > 201/(200√2)` vs exact boundary `v = 201/(200√2)`, and sub-threshold
   branch-mass control `< 1/100`. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Process SixBirdsQGGR.Mediation
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics
open SixBirdsQGGR.Completion

/-! ### Part 1: BMV/QGEM Controlled-Phase Benchmark from Actual Two-Qubit Output -/

/-- Local active arm basis state `|1⟩` on a qubit. -/
def ketOne : Fin 2 → ℂ := fun i => if i = 1 then 1 else 0

theorem tensor_ketOne_apply (p : Classification.Path) :
    Gravity.tensor ketOne ketOne p = if p = (1, 1) then 1 else 0 := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [Gravity.tensor, ketOne]

theorem tensor_ketOne_ne_zero : Gravity.tensor ketOne ketOne ≠ 0 := by
  intro h
  have h11 := congrFun h (1, 1)
  rw [tensor_ketOne_apply] at h11
  simp at h11

theorem mass_tensor_ketOne : Gravity.mass (Gravity.tensor ketOne ketOne) = 1 := by
  simp [Gravity.mass, dotProduct, tensor_ketOne_apply]

theorem proj_tensor_ketOne_apply (p q : Classification.Path) :
    Gravity.proj (Gravity.tensor ketOne ketOne) p q =
      if p = (1, 1) ∧ q = (1, 1) then 1 else 0 := by
  simp only [Gravity.proj, mass_tensor_ketOne, inv_one, one_smul, Matrix.vecMulVec_apply,
    Pi.star_apply, tensor_ketOne_apply]
  by_cases hp : p = (1, 1) <;> by_cases hq : q = (1, 1) <;> simp [hp, hq]

/-- Two-qubit controlled-phase pulse built directly in `CheckedPotentialPulse.Pulse (Fin 2)`. -/
def bmvPulse (T : ℝ) (hT : 0 ≤ T ∧ T ≤ 300 * Real.pi) : Gravity.Pulse (Fin 2) where
  a := ketOne
  b := ketOne
  active := tensor_ketOne_ne_zero
  duration := T
  bounds := hT

/-- General controlled-phase entangling angle `φ = -(b * T / ħ) * (E₁₁ - E₁₀ - E₀₁ + E₀₀)`. -/
def bmvPhase (b T hbar : ℝ) : ℝ :=
  -(b * T / hbar) *
    ((Gravity.energy crossedModel.force true true -
      Gravity.energy crossedModel.force true false -
      Gravity.energy crossedModel.force false true +
      Gravity.energy crossedModel.force false false).re)

theorem bmvPhase_eq (b T hbar : ℝ) : bmvPhase b T hbar = b * T / (150 * hbar) := by
  unfold bmvPhase
  have hE := shared_arm_geometry_and_energies.2.2.2.2.2.2.2.2
  have hre : (-(Gravity.energy crossedModel.force true true -
      Gravity.energy crossedModel.force true false -
      Gravity.energy crossedModel.force false true +
      Gravity.energy crossedModel.force false false)).re = (1 / 150 : ℝ) := by
    rw [hE]; norm_num
  rw [Complex.neg_re] at hre
  have heq : (Gravity.energy crossedModel.force true true -
      Gravity.energy crossedModel.force true false -
      Gravity.energy crossedModel.force false true +
      Gravity.energy crossedModel.force false false).re = -(1 / 150 : ℝ) := by linarith
  rw [heq]
  ring

/-- Ideal two-qubit controlled-phase unitary `diag(1, 1, 1, e^{iφ})`. -/
def controlledPhaseUnitary (φ : ℝ) : CMatrix Classification.Path Classification.Path :=
  fun p q => if p = q then (if p = (1, 1) then Complex.exp ((φ : ℂ) * Complex.I) else 1) else 0

/-- Exact bridge: `CheckedPotentialPulse.runPulse` on `crossedModel.force` with `bmvPulse`
equals `controlledPhaseUnitary (bmvPhase b T 1)` (normalized `ħ = 1`). -/
theorem runPulse_eq_controlledPhaseUnitary (b T : ℝ) (hT : 0 ≤ T ∧ T ≤ 300 * Real.pi) :
    Gravity.runPulse crossedModel.force b (bmvPulse T hT) =
      controlledPhaseUnitary (bmvPhase b T 1) := by
  have hs : Gravity.UnitSource crossedModel.force := crossedModel_unitSource
  rw [Gravity.exposure hs b (bmvPulse T hT), bmvPhase_eq]
  ext p q
  simp only [Gravity.rot, controlledPhaseUnitary, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, bmvPulse, proj_tensor_ketOne_apply]
  have harg : (b : ℂ) * (T : ℂ) / 150 * Complex.I =
      (((b * T / (150 * 1) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg]
  by_cases hpq : p = q
  · subst hpq
    by_cases h11 : p = (1, 1) <;> simp [h11]
  · have hnot : ¬ (p = (1, 1) ∧ q = (1, 1)) := fun ⟨h1, h2⟩ => hpq (h1.trans h2.symm)
    simp [hpq, hnot]

/-- Normalized product input state `|++⟩ = (1/2)(|00⟩ + |01⟩ + |10⟩ + |11⟩)`. -/
def plusPlusKet : Classification.Path → ℂ := fun _ => (1 / 2 : ℂ)

/-- Actual two-qubit output ket `U(φ) |++⟩`. -/
def controlledPhaseKet (φ : ℝ) : Classification.Path → ℂ :=
  controlledPhaseUnitary φ *ᵥ plusPlusKet

theorem controlledPhaseKet_apply (φ : ℝ) (p : Classification.Path) :
    controlledPhaseKet φ p = if p = (1, 1) then (1 / 2 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) else 1 / 2 := by
  unfold controlledPhaseKet controlledPhaseUnitary plusPlusKet
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

theorem controlledPhaseKet_norm (φ : ℝ) :
    ∑ p : Classification.Path, controlledPhaseKet φ p * star (controlledPhaseKet φ p) = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, controlledPhaseKet_apply]
  have hu : Complex.exp ((φ : ℂ) * Complex.I) * star (Complex.exp ((φ : ℂ) * Complex.I)) = 1 := by
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [← Complex.exp_add]
    simp
  simp only [Prod.mk.injEq, Fin.isValue, zero_ne_one, and_self, and_false, and_true,
    ↓reduceIte, star_mul', star_div₀, star_one, star_ofNat]
  calc
    (1 / 2 : ℂ) * (1 / 2) + (1 / 2) * (1 / 2) + ((1 / 2) * (1 / 2) +
        (1 / 2) * Complex.exp ((φ : ℂ) * Complex.I) * ((1 / 2) * star (Complex.exp ((φ : ℂ) * Complex.I))))
      = 3 / 4 + (1 / 4) * (Complex.exp ((φ : ℂ) * Complex.I) * star (Complex.exp ((φ : ℂ) * Complex.I))) := by ring
    _ = 1 := by rw [hu]; norm_num

/-- Actual two-qubit output density matrix `ρ(φ) = |ψ(φ)⟩⟨ψ(φ)|`. -/
def controlledPhaseDensity (φ : ℝ) : CMatrix Classification.Path Classification.Path :=
  Matrix.vecMulVec (controlledPhaseKet φ) (star (controlledPhaseKet φ))

/-- Partial transpose `ρ(φ)^{T_B}` on the second qubit. -/
def controlledPhasePT (φ : ℝ) : CMatrix Classification.Path Classification.Path :=
  Classification.partialTranspose (controlledPhaseDensity φ)

theorem controlledPhasePT_isHermitian (φ : ℝ) : (controlledPhasePT φ).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.conjTranspose_apply, controlledPhasePT, Classification.partialTranspose,
    controlledPhaseDensity, Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star]
  ring

theorem controlledPhasePT_trace (φ : ℝ) : Matrix.trace (controlledPhasePT φ) = 1 := by
  have htr : Matrix.trace (controlledPhasePT φ) =
      ∑ p : Classification.Path, controlledPhaseKet φ p * star (controlledPhaseKet φ p) := by
    simp only [Matrix.trace, Matrix.diag_apply, controlledPhasePT, Classification.partialTranspose,
      controlledPhaseDensity, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [htr, controlledPhaseKet_norm]

/-- Exact real eigenvalues of `ρ(φ)^{T_B}`:
`(1 + cos(φ/2))/2, (1 - cos(φ/2))/2, (1/2) sin(φ/2), -(1/2) sin(φ/2)`. -/
def ptEigenvalues (φ : ℝ) : Classification.Path → ℝ
  | (0, 0) => (1 + Real.cos (φ / 2)) / 2
  | (0, 1) => (1 - Real.cos (φ / 2)) / 2
  | (1, 0) => Real.sin (φ / 2) / 2
  | (1, 1) => -(Real.sin (φ / 2) / 2)

private theorem pt_phase_mul_conj (φ : ℝ) :
    Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (-((φ : ℂ) * Complex.I)) = 1 := by
  rw [← Complex.exp_add]
  simp

private theorem pt_cos_half_sq_ident (φ : ℝ) :
    (Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-((φ : ℂ) * Complex.I))) =
      2 - 4 * ((Real.sin (φ / 2) : ℂ) ^ 2) := by
  have h1 : Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-((φ : ℂ) * Complex.I)) =
      2 * Complex.cos (φ : ℂ) := by
    rw [Complex.cos]
    ring
  rw [h1, ← Complex.ofReal_cos]
  have h2 : Real.cos φ = 1 - 2 * (Real.sin (φ / 2)) ^ 2 := by
    have := Real.cos_two_mul' (φ / 2)
    have hsq := Real.sin_sq_add_cos_sq (φ / 2)
    have hhalf : 2 * (φ / 2) = φ := by ring
    rw [hhalf] at this
    nlinarith
  rw [h2]
  push_cast
  ring

private theorem det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
               M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
               M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
               M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
               M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
               M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
               M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  ring

/-- Exact 4×4 characteristic polynomial of `ρ(φ)^{T_B}` factored over its four
exact real eigenvalues. -/
theorem controlledPhasePT_charpoly (φ : ℝ) :
    (controlledPhasePT φ).charpoly =
      ∏ i : Classification.Path, (Polynomial.X - Polynomial.C (ptEigenvalues φ i : ℂ)) := by
  let e : Classification.Path ≃ Fin 4 := finProdFinEquiv
  let M4 : CMatrix (Fin 4) (Fin 4) := (controlledPhasePT φ).reindex e e
  have hre : (controlledPhasePT φ).charpoly = M4.charpoly :=
    (Matrix.charpoly_reindex e (controlledPhasePT φ)).symm
  rw [hre]
  set z : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  set w : ℂ := Complex.exp (-((φ : ℂ) * Complex.I))
  have hzw : z * w = 1 := pt_phase_mul_conj φ
  have hsum : z + w = 2 - 4 * ((Real.sin (φ / 2) : ℂ) ^ 2) := pt_cos_half_sq_ident φ
  have hstar_z : star z = w := by
    change star (Complex.exp ((φ : ℂ) * Complex.I)) = Complex.exp (-((φ : ℂ) * Complex.I))
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal, Complex.conj_I]
  have hM_val (i j : Fin 4) :
      M4 i j = controlledPhaseKet φ ((e.symm i).1, (e.symm j).2) *
        star (controlledPhaseKet φ ((e.symm j).1, (e.symm i).2)) := rfl
  have he0 : e.symm 0 = (0, 0) := by decide
  have he1 : e.symm 1 = (0, 1) := by decide
  have he2 : e.symm 2 = (1, 0) := by decide
  have he3 : e.symm 3 = (1, 1) := by decide
  have hM00 : M4 0 0 = 1/4 := by rw [hM_val, he0]; simp [controlledPhaseKet_apply]; norm_num
  have hM01 : M4 0 1 = 1/4 := by rw [hM_val, he0, he1]; simp [controlledPhaseKet_apply]; norm_num
  have hM02 : M4 0 2 = 1/4 := by rw [hM_val, he0, he2]; simp [controlledPhaseKet_apply]; norm_num
  have hM03 : M4 0 3 = 1/4 := by rw [hM_val, he0, he3]; simp [controlledPhaseKet_apply]; norm_num
  have hM10 : M4 1 0 = 1/4 := by rw [hM_val, he1, he0]; simp [controlledPhaseKet_apply]; norm_num
  have hM11 : M4 1 1 = 1/4 := by rw [hM_val, he1]; simp [controlledPhaseKet_apply]; norm_num
  have hM12 : M4 1 2 = (1/4 : ℂ) * w := by
    rw [hM_val, he1, he2]; simp [controlledPhaseKet_apply, show Complex.exp ((φ : ℂ) * Complex.I) = z from rfl, hstar_z]; ring
  have hM13 : M4 1 3 = (1/4 : ℂ) * w := by
    rw [hM_val, he1, he3]; simp [controlledPhaseKet_apply, show Complex.exp ((φ : ℂ) * Complex.I) = z from rfl, hstar_z]; ring
  have hM20 : M4 2 0 = 1/4 := by rw [hM_val, he2, he0]; simp [controlledPhaseKet_apply]; norm_num
  have hM21 : M4 2 1 = (1/4 : ℂ) * z := by
    rw [hM_val, he2, he1]; simp [controlledPhaseKet_apply, show Complex.exp ((φ : ℂ) * Complex.I) = z from rfl]; ring
  have hM22 : M4 2 2 = 1/4 := by rw [hM_val, he2]; simp [controlledPhaseKet_apply]; norm_num
  have hM23 : M4 2 3 = (1/4 : ℂ) * z := by
    rw [hM_val, he2, he3]; simp [controlledPhaseKet_apply, show Complex.exp ((φ : ℂ) * Complex.I) = z from rfl]; ring
  have hM30 : M4 3 0 = 1/4 := by rw [hM_val, he3, he0]; simp [controlledPhaseKet_apply]; norm_num
  have hM31 : M4 3 1 = (1/4 : ℂ) * z := by
    rw [hM_val, he3, he1]; simp [controlledPhaseKet_apply, show Complex.exp ((φ : ℂ) * Complex.I) = z from rfl]; ring
  have hM32 : M4 3 2 = (1/4 : ℂ) * w := by
    rw [hM_val, he3, he2]; simp [controlledPhaseKet_apply, show Complex.exp ((φ : ℂ) * Complex.I) = z from rfl, hstar_z]; ring
  have hM33 : M4 3 3 = 1/4 := by
    rw [hM_val, he3]
    simp only [controlledPhaseKet_apply, ↓reduceIte, star_mul', star_div₀, star_one, star_ofNat]
    change (1 / 2 : ℂ) * z * ((1 / 2) * star z) = 1 / 4
    rw [hstar_z]
    linear_combination (1 / 4 : ℂ) * hzw
  -- Compute LHS via det_fin_four
  have hLHS : M4.charpoly =
      Polynomial.X ^ 4 - Polynomial.X ^ 3 +
      Polynomial.C ((Real.sin (φ / 2) : ℂ) ^ 2 / 4) * Polynomial.X -
      Polynomial.C (((Real.sin (φ / 2) : ℂ) ^ 2 / 4) ^ 2) := by
    unfold Matrix.charpoly
    rw [det_fin_four]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, hM00, hM01, hM02, hM03, hM10, hM11, hM12, hM13,
      hM20, hM21, hM22, hM23, hM30, hM31, hM32, hM33]
    set X : Polynomial ℂ := Polynomial.X
    set cz : Polynomial ℂ := Polynomial.C z
    set cw : Polynomial ℂ := Polynomial.C w
    set cs : Polynomial ℂ := Polynomial.C ((Real.sin (φ / 2) : ℂ) ^ 2)
    set c4 : Polynomial ℂ := Polynomial.C (1 / 4 : ℂ)
    have hczw : cz * cw = 1 := by rw [← map_mul, hzw, map_one]
    have hczsum : cz + cw = 2 - 4 * cs := by
      rw [← map_add, hsum]
      simp only [map_sub, map_mul, map_ofNat, cs]
    have hc4 : 4 * c4 = 1 := by
      change Polynomial.C (4 : ℂ) * Polynomial.C (1 / 4 : ℂ) = 1
      rw [← map_mul]; norm_num
    have hCz : Polynomial.C ((1 / 4 : ℂ) * z) = c4 * cz := map_mul _ _ _
    have hCw : Polynomial.C ((1 / 4 : ℂ) * w) = c4 * cw := map_mul _ _ _
    have hCs1 : Polynomial.C ((Real.sin (φ / 2) : ℂ) ^ 2 / 4) = c4 * cs := by
      change Polynomial.C ((Real.sin (φ / 2) : ℂ) ^ 2 / 4) =
        Polynomial.C (1 / 4 : ℂ) * Polynomial.C ((Real.sin (φ / 2) : ℂ) ^ 2)
      rw [← map_mul]; congr 1; ring
    have hCs2 : Polynomial.C (((Real.sin (φ / 2) : ℂ) ^ 2 / 4) ^ 2) = (c4 * cs) ^ 2 := by
      rw [map_pow, hCs1]
    rw [hCz, hCw, hCs1, hCs2]
    linear_combination
      (-3 * c4 ^ 2 * X ^ 2 - c4 ^ 3 * X * cw - c4 ^ 3 * X * cz +
        6 * c4 ^ 3 * X + c4 ^ 4 * cw + c4 ^ 4 * cz - 2 * c4 ^ 4) * hczw +
      (-c4 ^ 2 * X + c4 ^ 3 * cs - c4 ^ 4 * cz - c4 ^ 4 * cw + 2 * c4 ^ 4) * hczsum +
      (-X ^ 3 + X * c4 * cs + c4 ^ 3 * (cs * cw + cs * cz - 2 * cs) +
        c4 ^ 2 * (-X * cw - X * cz + 2 * X - cs ^ 2)) * hc4
  -- Compute RHS product explicitly
  have hRHS : (∏ i : Classification.Path, (Polynomial.X - Polynomial.C (ptEigenvalues φ i : ℂ))) =
      Polynomial.X ^ 4 - Polynomial.X ^ 3 +
      Polynomial.C ((Real.sin (φ / 2) : ℂ) ^ 2 / 4) * Polynomial.X -
      Polynomial.C (((Real.sin (φ / 2) : ℂ) ^ 2 / 4) ^ 2) := by
    simp only [Fintype.prod_prod_type, Fin.prod_univ_two, ptEigenvalues]
    set X : Polynomial ℂ := Polynomial.X
    set cc : Polynomial ℂ := Polynomial.C (Real.cos (φ / 2) : ℂ)
    set ss : Polynomial ℂ := Polynomial.C (Real.sin (φ / 2) : ℂ)
    set c2 : Polynomial ℂ := Polynomial.C (1 / 2 : ℂ)
    have hc2 : 2 * c2 = 1 := by
      change Polynomial.C (2 : ℂ) * Polynomial.C (1 / 2 : ℂ) = 1
      rw [← map_mul]; norm_num
    have htrig : ss ^ 2 + cc ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add]
      have hsc : (Real.sin (φ / 2) : ℂ) ^ 2 + (Real.cos (φ / 2) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.sin_sq_add_cos_sq (φ / 2)
      rw [hsc, map_one]
    have hc1 : Polynomial.C (((1 + Real.cos (φ / 2)) / 2 : ℝ) : ℂ) = c2 * (1 + cc) := by
      change Polynomial.C (((1 + Real.cos (φ / 2)) / 2 : ℝ) : ℂ) =
        Polynomial.C (1 / 2 : ℂ) * (Polynomial.C 1 + Polynomial.C (Real.cos (φ / 2) : ℂ))
      rw [← map_add, ← map_mul]; congr 1; push_cast; ring
    have hc2' : Polynomial.C (((1 - Real.cos (φ / 2)) / 2 : ℝ) : ℂ) = c2 * (1 - cc) := by
      change Polynomial.C (((1 - Real.cos (φ / 2)) / 2 : ℝ) : ℂ) =
        Polynomial.C (1 / 2 : ℂ) * (Polynomial.C 1 - Polynomial.C (Real.cos (φ / 2) : ℂ))
      rw [← map_sub, ← map_mul]; congr 1; push_cast; ring
    have hs1 : Polynomial.C ((Real.sin (φ / 2) / 2 : ℝ) : ℂ) = c2 * ss := by
      change Polynomial.C ((Real.sin (φ / 2) / 2 : ℝ) : ℂ) =
        Polynomial.C (1 / 2 : ℂ) * Polynomial.C (Real.sin (φ / 2) : ℂ)
      rw [← map_mul]; congr 1; push_cast; ring
    have hs2 : Polynomial.C ((-(Real.sin (φ / 2) / 2) : ℝ) : ℂ) = -(c2 * ss) := by
      change Polynomial.C ((-(Real.sin (φ / 2) / 2) : ℝ) : ℂ) =
        -(Polynomial.C (1 / 2 : ℂ) * Polynomial.C (Real.sin (φ / 2) : ℂ))
      rw [← map_mul, ← map_neg]; congr 1; push_cast; ring
    have hlin : Polynomial.C ((Real.sin (φ / 2) : ℂ) ^ 2 / 4) = c2 ^ 2 * ss ^ 2 := by
      change Polynomial.C ((Real.sin (φ / 2) : ℂ) ^ 2 / 4) =
        Polynomial.C (1 / 2 : ℂ) ^ 2 * Polynomial.C (Real.sin (φ / 2) : ℂ) ^ 2
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have hsq : Polynomial.C (((Real.sin (φ / 2) : ℂ) ^ 2 / 4) ^ 2) = c2 ^ 4 * ss ^ 4 := by
      change Polynomial.C (((Real.sin (φ / 2) : ℂ) ^ 2 / 4) ^ 2) =
        Polynomial.C (1 / 2 : ℂ) ^ 4 * Polynomial.C (Real.sin (φ / 2) : ℂ) ^ 4
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    rw [hc1, hc2', hs1, hs2, hlin, hsq]
    linear_combination (-X ^ 2 * c2 ^ 2 + c2 ^ 4 * ss ^ 2) * htrig +
      (-X ^ 3 + c2 ^ 2 * ss ^ 2 * X) * hc2
  rw [hLHS, hRHS]

/-- Exact intrinsic trace-norm negativity of the controlled-phase output state,
derived directly from the actual partial-transpose spectrum via `negativity_of_charpoly`. -/
theorem controlledPhase_negativity (φ : ℝ) :
    SixBirdsQGGR.negativity (controlledPhasePT φ) = (1 / 2) * |Real.sin (φ / 2)| := by
  rw [SixBirdsQGGR.negativity_of_charpoly _ (controlledPhasePT_isHermitian φ)
    (controlledPhasePT_trace φ) (ptEigenvalues φ) (controlledPhasePT_charpoly φ)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ptEigenvalues]
  have hcos_le : Real.cos (φ / 2) ≤ 1 := Real.cos_le_one _
  have hcos_ge : -1 ≤ Real.cos (φ / 2) := Real.neg_one_le_cos _
  have h0 : max (0 : ℝ) (-((1 + Real.cos (φ / 2)) / 2)) = 0 :=
    max_eq_left (by linarith)
  have h1 : max (0 : ℝ) (-((1 - Real.cos (φ / 2)) / 2)) = 0 :=
    max_eq_left (by linarith)
  rw [h0, h1, zero_add, zero_add]
  rcases le_total 0 (Real.sin (φ / 2)) with hs | hs
  · rw [abs_of_nonneg hs, max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos hs, max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

/-- Control 2 & Control 4: Exact normalized BMV/QGEM controlled-phase table (`ħ = 1`),
including the phase-recurrence falsifier at `b = 1, T = 300π` (`φ = 2π, 𝒩 = 0`). -/
theorem bmv_controlled_phase_table :
    (bmvPhase 0 (150 * Real.pi) 1 = 0 ∧
      SixBirdsQGGR.negativity (controlledPhasePT (bmvPhase 0 (150 * Real.pi) 1)) = 0) ∧
    (bmvPhase 1 (75 * Real.pi) 1 = Real.pi / 2 ∧
      SixBirdsQGGR.negativity (controlledPhasePT (bmvPhase 1 (75 * Real.pi) 1)) = Real.sqrt 2 / 4) ∧
    (bmvPhase 1 (150 * Real.pi) 1 = Real.pi ∧
      SixBirdsQGGR.negativity (controlledPhasePT (bmvPhase 1 (150 * Real.pi) 1)) = 1 / 2) ∧
    (bmvPhase 1 (300 * Real.pi) 1 = 2 * Real.pi ∧
      SixBirdsQGGR.negativity (controlledPhasePT (bmvPhase 1 (300 * Real.pi) 1)) = 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [bmvPhase_eq]; ring
  · rw [bmvPhase_eq, controlledPhase_negativity]; simp
  · rw [bmvPhase_eq]; ring
  · rw [bmvPhase_eq, controlledPhase_negativity]
    have harg : (1 * (75 * Real.pi) / (150 * 1)) / 2 = Real.pi / 4 := by ring
    rw [harg, Real.sin_pi_div_four, abs_of_nonneg (by positivity)]
    ring
  · rw [bmvPhase_eq]; ring
  · rw [bmvPhase_eq, controlledPhase_negativity]
    have harg : (1 * (150 * Real.pi) / (150 * 1)) / 2 = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two]
    norm_num
  · rw [bmvPhase_eq]; ring
  · rw [bmvPhase_eq, controlledPhase_negativity]
    have harg : (1 * (300 * Real.pi) / (150 * 1)) / 2 = Real.pi := by ring
    rw [harg, Real.sin_pi]
    norm_num

/-- Control 3: Nonzero arbitrarily weak phase defeats any universal positive
entanglement sensitivity floor over `b > 0`. -/
theorem weak_nonzero_phase_defeats_universal_floor :
    ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧
      0 < bmvPhase b (150 * Real.pi) 1 ∧
      0 < SixBirdsQGGR.negativity (controlledPhasePT (bmvPhase b (150 * Real.pi) 1)) ∧
      SixBirdsQGGR.negativity (controlledPhasePT (bmvPhase b (150 * Real.pi) 1)) < ε := by
  intro ε hε
  let δ : ℝ := min ε 1
  have hδpos : 0 < δ := lt_min hε one_pos
  have hδleε : δ ≤ ε := min_le_left ε 1
  have hδle1 : δ ≤ 1 := min_le_right ε 1
  refine ⟨δ / Real.pi, div_pos hδpos Real.pi_pos, ?_, ?_, ?_⟩
  · rw [bmvPhase_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : (δ / Real.pi) * (150 * Real.pi) / (150 * 1) = δ := by field_simp
    rw [heq]; exact hδpos
  · rw [bmvPhase_eq, controlledPhase_negativity]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : ((δ / Real.pi) * (150 * Real.pi) / (150 * 1)) / 2 = δ / 2 := by field_simp
    rw [heq]
    have hsin : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
    rw [abs_of_pos hsin]
    linarith
  · rw [bmvPhase_eq, controlledPhase_negativity]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : ((δ / Real.pi) * (150 * Real.pi) / (150 * 1)) / 2 = δ / 2 := by field_simp
    rw [heq]
    have hsin_pos : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hsin_lt : Real.sin (δ / 2) < δ / 2 := Real.sin_lt (by linarith)
    rw [abs_of_pos hsin_pos]
    linarith

/-! ### Part 2: Gravitational Timing & Depolarizing Temporal Bell Benchmark -/

/-- Control 5: Common calibrated source `crossedModel.force` preserves all buffered
clock timing windows, lapse rates, on/off trigger instants, and source-off
preservation of the trusted local laboratory gates (in fixed branch order `0`). -/
theorem common_source_timing_and_source_off_gates :
    (∀ b r, Gravity.lapse crossedModel.force b r =
      Real.sqrt (1 + 2 * b * crossedModel.force.potential r / 10000)) ∧
    (0 < Gravity.slow crossedModel.force ∧
      Gravity.slow crossedModel.force < Gravity.fast crossedModel.force ∧
      Gravity.fast crossedModel.force < 1) ∧
    0 < Gravity.hold crossedModel.force ∧
    (∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ c i j : Qubit,
      3 / 8 < Gravity.instant crossedModel.force b c i j ∧
      Gravity.instant crossedModel.force b c i j ≤ 2 ∧
      Gravity.instant crossedModel.force b c i j + 100 +
        Gravity.hold crossedModel.force + 100 < Gravity.finishTime crossedModel.force) ∧
    (∀ c i j : Qubit,
      Gravity.instant crossedModel.force 1 c i j = if c = j then 1 else 2) ∧
    (∀ c i j : Qubit,
      3 / 8 < Gravity.instant crossedModel.force 0 c i j ∧
      Gravity.instant crossedModel.force 0 c i j < 1) ∧
    (∀ c : Qubit,
      Gravity.byArrival crossedModel.force 0 crossedModel.temporal c =
        orderBranch crossedModel.temporal 0) ∧
    (Gravity.arrivalOp crossedModel.force 1 crossedModel.temporal =
      crossedModel.temporal.operation) := by
  have hb := crossedModel_buffered
  refine ⟨fun _ _ => rfl, hb.positive, hb.exposureTime, hb.window, hb.delay, ?_, hb.off, hb.on⟩
  intro c i j
  rw [hb.ablated c i j]
  exact Gravity.off_window crossedModel_unitSource

/-- Maximally mixed zero-score branch component with matching trace `1/2`. -/
def zeroScoreBranch : CMatrix Classification.Path Classification.Path :=
  (1 / 8 : ℂ) • (1 : CMatrix Classification.Path Classification.Path)

/-- Explicit depolarizing convex mixture of the actual selected branch
`temporalSelected crossedModel crossedModel.point 0` with `zeroScoreBranch`. -/
def depolarizedBranch (v : ℝ) : CMatrix Classification.Path Classification.Path :=
  (v : ℂ) • temporalSelected crossedModel crossedModel.point 0 +
  ((1 - v : ℝ) : ℂ) • zeroScoreBranch

theorem zeroScoreBranch_mass : TemporalTest.mass zeroScoreBranch = 1 / 2 := by
  simp only [TemporalTest.mass, zeroScoreBranch, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  norm_num

theorem zeroScoreBranch_chsh_trace :
    Matrix.trace (TemporalTest.chshOperator * zeroScoreBranch) = 0 := by
  rw [OriginalTOPlusCore.chsh_operator]
  simp only [zeroScoreBranch, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_kronecker]
  have hy : Matrix.trace TemporalTest.y = 0 := by
    simp [TemporalTest.y, Matrix.trace]
  have hz : Matrix.trace TemporalTest.z = 0 := by
    simp [TemporalTest.z, Classification.pauliZ, Matrix.trace, Fin.sum_univ_two]
  rw [hy, hz]
  simp

theorem crossedModel_branch0_mass :
    TemporalTest.mass (temporalSelected crossedModel crossedModel.point 0) = 1 / 2 :=
  crossedModel_buffered_return.2.2.2.2.2 0 |>.1

theorem crossedModel_branch0_chsh_re :
    (Matrix.trace (TemporalTest.chshOperator *
      temporalSelected crossedModel crossedModel.point 0)).re = -Real.sqrt 2 := by
  have hs : bellScore crossedModel crossedModel.point 0 = -2 * Real.sqrt 2 := by
    simpa using (crossedModel_buffered_return.2.2.2.2.2 0).2
  change (Matrix.trace (TemporalTest.chshOperator *
      temporalSelected crossedModel crossedModel.point 0)).re /
    TemporalTest.mass (temporalSelected crossedModel crossedModel.point 0) = -2 * Real.sqrt 2 at hs
  rw [crossedModel_branch0_mass] at hs
  linarith

/-- Explicit derivation of branch-mass preservation and the depolarizing visibility
law `|S| = 2√2 v` from the convex mixture `depolarizedBranch v`. -/
theorem depolarizedBranch_mass_and_score (v : ℝ) :
    TemporalTest.mass (depolarizedBranch v) = 1 / 2 ∧
    TemporalTest.conditionalCHSH (depolarizedBranch v) = -(2 * Real.sqrt 2 * v) := by
  have hm : TemporalTest.mass (depolarizedBranch v) = 1 / 2 := by
    unfold TemporalTest.mass depolarizedBranch
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have h1 : (Matrix.trace (temporalSelected crossedModel crossedModel.point 0)).re = 1 / 2 :=
      crossedModel_branch0_mass
    have h2 : (Matrix.trace zeroScoreBranch).re = 1 / 2 := zeroScoreBranch_mass
    rw [h1, h2]
    ring
  refine ⟨hm, ?_⟩
  unfold TemporalTest.conditionalCHSH
  rw [hm]
  unfold depolarizedBranch
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, zeroScoreBranch_chsh_trace, smul_zero, add_zero,
    smul_eq_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [crossedModel_branch0_chsh_re]
  ring

/-- Sharp temporal visibility threshold `v > 201 / (200 √2)`. -/
def criticalVisibility : ℝ := 201 / (200 * Real.sqrt 2)

theorem depolarized_detection_iff {v : ℝ} (hv : 0 ≤ v) :
    (TemporalTest.branchSensitivity ≤ TemporalTest.mass (depolarizedBranch v) ∧
      2 < |TemporalTest.conditionalCHSH (depolarizedBranch v)| - TemporalTest.scoreError) ↔
      criticalVisibility < v := by
  obtain ⟨hm, hs⟩ := depolarizedBranch_mass_and_score v
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have habs : |TemporalTest.conditionalCHSH (depolarizedBranch v)| = 2 * Real.sqrt 2 * v := by
    rw [hs, abs_neg, abs_of_nonneg (by positivity)]
  rw [hm, habs]
  unfold TemporalTest.branchSensitivity TemporalTest.scoreError criticalVisibility
  constructor
  · intro ⟨_, hgt⟩
    rw [div_lt_iff₀ (by positivity)]
    linarith
  · intro hlt
    rw [div_lt_iff₀ (by positivity)] at hlt
    exact ⟨by norm_num, by linarith⟩

/-- Sub-threshold branch witness with mass `99/10000 < 1/100` yet maximal CHSH score `-2√2`. -/
def subThresholdBranch : CMatrix Classification.Path Classification.Path :=
  ((99 / 5000 : ℝ) : ℂ) • temporalSelected crossedModel crossedModel.point 0

/-- Controls 7 & 8: Exact threshold `v = 201/(200√2)` gives NO positive temporal
detection, `v = 3/4` gives positive detection, and branch mass `99/10000 < 1/100`
fails certified temporal detection even at maximal score `2√2`. -/
theorem temporal_visibility_and_mass_controls :
    ¬ (TemporalTest.branchSensitivity ≤ TemporalTest.mass (depolarizedBranch criticalVisibility) ∧
        2 < |TemporalTest.conditionalCHSH (depolarizedBranch criticalVisibility)| - TemporalTest.scoreError) ∧
    (TemporalTest.branchSensitivity ≤ TemporalTest.mass (depolarizedBranch (3 / 4)) ∧
        2 < |TemporalTest.conditionalCHSH (depolarizedBranch (3 / 4))| - TemporalTest.scoreError) ∧
    (TemporalTest.mass subThresholdBranch = 99 / 10000 ∧
      ¬ TemporalTest.branchSensitivity ≤ TemporalTest.mass subThresholdBranch ∧
      TemporalTest.conditionalCHSH subThresholdBranch = -2 * Real.sqrt 2) := by
  have hvc_nonneg : 0 ≤ criticalVisibility := by
    unfold criticalVisibility; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [depolarized_detection_iff hvc_nonneg]
    exact lt_irrefl _
  · rw [depolarized_detection_iff (by norm_num)]
    unfold criticalVisibility
    rw [div_lt_iff₀ (by positivity)]
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  · have hm : TemporalTest.mass subThresholdBranch = 99 / 10000 := by
      unfold TemporalTest.mass subThresholdBranch
      rw [Matrix.trace_smul, smul_eq_mul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have htr0 : (Matrix.trace (temporalSelected crossedModel crossedModel.point 0)).re = 1 / 2 :=
        crossedModel_branch0_mass
      rw [htr0]
      norm_num
    refine ⟨hm, ?_, ?_⟩
    · rw [hm]; norm_num [TemporalTest.branchSensitivity]
    · unfold TemporalTest.conditionalCHSH subThresholdBranch
      rw [show TemporalTest.mass (((99 / 5000 : ℝ) : ℂ) •
          temporalSelected crossedModel crossedModel.point 0) = 99 / 10000 from hm,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [crossedModel_branch0_chsh_re]
      ring

end SixBirdsQGGR.Completion.Ext
