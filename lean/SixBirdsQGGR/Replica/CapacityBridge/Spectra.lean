import SixBirdsQGGR.Replica.CapacityBridge.Intrinsic

noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Capacity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def diagonalDensity (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i=1) : Density ι where
  matrix := Matrix.diagonal (fun i => (p i : ℂ))
  positive := Matrix.posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast hp i)
  trace_one := by rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hs]; rfl

theorem diagonal_capacities (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i=1) :
    c1 (diagonalDensity p hp hs) = -∑ i, p i*Real.log (p i) ∧
    c2 (diagonalDensity p hp hs) = -Real.log (∑ i, (p i)^2) := by
  constructor
  · exact vonNeumannEntropy_diagonal p
  · unfold c2 purity diagonalDensity
    rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
    congr 1
    simp [Complex.re_sum, pow_two]

def uniformDensity (D : ℕ) (hD : 0 < D) : Density (Fin D) :=
  diagonalDensity (fun _ => (D : ℝ)⁻¹) (fun _ => by positivity) (by
    simp [ne_of_gt (Nat.cast_pos.mpr hD : (0 : ℝ)<D)])

theorem uniform_capacities (D : ℕ) (hD : 0 < D) :
    c1 (uniformDensity D hD)=Real.log D ∧ c2 (uniformDensity D hD)=Real.log D := by
  have hd : (D : ℝ) ≠ 0 := by positivity
  have h := diagonal_capacities (fun _ : Fin D => (D : ℝ)⁻¹)
    (fun _ => by positivity) (by simp [hd])
  change c1 (uniformDensity D hD)=_ ∧ c2 (uniformDensity D hD)=_ at ⊢
  change c1 (uniformDensity D hD)=_ ∧ c2 (uniformDensity D hD)=_ at h
  constructor
  · rw [h.1]
    simp [Real.log_inv, hd]
  · rw [h.2]
    have he : ∑ _i : Fin D, ((D : ℝ)⁻¹)^2 = (D : ℝ)⁻¹ := by
      simp
      field_simp
    rw [he, Real.log_inv, neg_neg]

/-- An actual uniform intrinsic state with an arbitrary isometric zero padding. -/
theorem uniform_encoded {κ : Type*} [Fintype κ] [DecidableEq κ]
    (D : ℕ) (hD : 0 < D) (V : CMatrix κ (Fin D)) (hV : IsEncoding V) :
    c1 ((uniformDensity D hD).encode V hV)=Real.log D ∧
    c2 ((uniformDensity D hD).encode V hV)=Real.log D := by
  have h := capacities_encode (uniformDensity D hD) V hV
  rw [h.1,h.2]
  exact uniform_capacities D hD

def nonflat : Density (Fin 2) := diagonalDensity ![(3/4 : ℝ),1/4]
  (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])

theorem nonflat_returns :
    c1 nonflat = Real.log 4-(3/4)*Real.log 3 ∧ c2 nonflat=Real.log (8/5) := by
  have h := diagonal_capacities ![(3/4 : ℝ),1/4]
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])
  change c1 nonflat=_ ∧ c2 nonflat=_ at h
  norm_num [Fin.sum_univ_two] at h
  constructor
  · rw [h.1,Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),Real.log_one]
    ring
  · rw [h.2]
    rw [show (8/5 : ℝ)=(5/8 : ℝ)⁻¹ by norm_num,Real.log_inv]

theorem nonflat_exact_discriminator : 4*(c1 nonflat-c2 nonflat)=Real.log (625/432) := by
  rw [(nonflat_returns).1,(nonflat_returns).2]
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num)]
  have h4 : Real.log 4=2*Real.log 2 := by
    rw [show (4 : ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  have h8 : Real.log 8=3*Real.log 2 := by
    rw [show (8 : ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num
  have h625 : Real.log 625=4*Real.log 5 := by
    rw [show (625 : ℝ)=5^4 by norm_num,Real.log_pow]
    norm_num
  have h432 : Real.log 432=4*Real.log 2+3*Real.log 3 := by
    rw [show (432 : ℝ)=2^4*3^3 by norm_num,Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow,Real.log_pow]
    norm_num
  rw [h4,h8,h625,h432]
  ring

theorem nonflat_strict : c2 nonflat < c1 nonflat := by
  have h := Real.log_pos (show (1 : ℝ)<625/432 by norm_num)
  rw [← nonflat_exact_discriminator] at h
  linarith
end SixBirdsQGGR.Capacity
