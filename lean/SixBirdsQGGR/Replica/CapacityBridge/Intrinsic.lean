import SixBirdsQGGR.Entropy.Renyi

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Capacity
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def c1 (ρ : Density ι) : ℝ := vonNeumannEntropy ρ.matrix
def purity (ρ : Density ι) : ℝ := (Matrix.trace (ρ.matrix * ρ.matrix)).re
def c2 (ρ : Density ι) : ℝ := -Real.log (purity ρ)

theorem powerMoment_two_eq_trace_square (A : CMatrix ι ι) (hA : A.IsHermitian) :
    powerMoment 2 A = (Matrix.trace (A*A)).re := by
  unfold powerMoment
  have hc : cfc (fun x : ℝ => x^(2 : ℝ)) A = A*A := by
    rw [hA.cfc_eq]
    conv_rhs => rw [hA.spectral_theorem]
    simp only [Matrix.IsHermitian.cfc, ← map_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    funext i
    simp [Function.comp_def, pow_two]
  rw [hc]

theorem purity_spectral (ρ : Density ι) :
    purity ρ = ∑ i, (ρ.positive.isHermitian.eigenvalues i)^2 := by
  rw [purity, ← powerMoment_two_eq_trace_square _ ρ.positive.isHermitian,
    powerMoment_spectral 2 _ ρ.positive.isHermitian]
  simp only [Real.rpow_two]

theorem c2_spectral (ρ : Density ι) :
    c2 ρ = -Real.log (∑ i, (ρ.positive.isHermitian.eigenvalues i)^2) := by
  rw [c2,purity_spectral]

theorem purity_encode (ρ : Density ι) (V : CMatrix κ ι) (hV : IsEncoding V) :
    purity (ρ.encode V hV)=purity ρ := by
  rw [purity, ← powerMoment_two_eq_trace_square _ (ρ.encode V hV).positive.isHermitian,
    purity, ← powerMoment_two_eq_trace_square _ ρ.positive.isHermitian]
  exact powerMoment_isometry 2 (by norm_num) V hV _ ρ.positive.isHermitian

theorem purity_pos (ρ : Density ι) : 0 < purity ρ := by
  rw [purity, ← powerMoment_two_eq_trace_square _ ρ.positive.isHermitian]
  exact powerMoment_pos 2 ρ

theorem purity_le_one (ρ : Density ι) : purity ρ ≤ 1 := by
  rw [purity_spectral, ← density_eigenvalues_sum_one ρ]
  apply Finset.sum_le_sum
  intro i _
  have h := density_eigenvalues_mem_unit ρ i
  nlinarith

theorem c1_spectral (ρ : Density ι) :
    c1 ρ = -∑ i, ρ.positive.isHermitian.eigenvalues i *
      Real.log (ρ.positive.isHermitian.eigenvalues i) :=
  vonNeumannEntropy_hermitian _ _

theorem c2_renyi (ρ : Density ι) : c2 ρ = renyiEntropy 2 ρ.matrix := by
  norm_num [c2, purity, renyiEntropy, powerMoment_two_eq_trace_square _ ρ.positive.isHermitian]
  ring

theorem capacities_nonnegative (ρ : Density ι) : 0 ≤ c1 ρ ∧ 0 ≤ c2 ρ := by
  exact ⟨density_entropy_nonneg ρ, neg_nonneg.mpr
    (Real.log_nonpos (purity_pos ρ).le (purity_le_one ρ))⟩

theorem capacities_encode (ρ : Density ι) (V : CMatrix κ ι) (hV : IsEncoding V) :
    c1 (ρ.encode V hV) = c1 ρ ∧ c2 (ρ.encode V hV) = c2 ρ := by
  constructor
  · exact vonNeumannEntropy_isometry V hV _ ρ.positive.isHermitian
  · rw [c2_renyi, c2_renyi]
    exact renyiEntropy_isometry 2 (by norm_num) V hV _ ρ.positive.isHermitian

/-- A complete eigenvalue condition: the finite support has cardinality D and
all eigenvalues, including the omitted zero values, are specified. -/
theorem flat_spectrum (ρ : Density ι) (S : Finset ι) (D : ℕ) (hD : 0 < D)
    (hcard : S.card = D)
    (heig : ∀ i, ρ.positive.isHermitian.eigenvalues i = if i ∈ S then (D : ℝ)⁻¹ else 0) :
    c1 ρ = Real.log D ∧ c2 ρ = Real.log D := by
  have hd : (D : ℝ) ≠ 0 := by positivity
  have hsum : ∑ i : ι, (if i ∈ S then (D : ℝ)⁻¹ else 0) *
      Real.log (if i ∈ S then (D : ℝ)⁻¹ else 0) = -Real.log D := by
    have ht : ∀ i, (if i ∈ S then (D : ℝ)⁻¹ else 0) *
        Real.log (if i ∈ S then (D : ℝ)⁻¹ else 0) =
        if i ∈ S then (D : ℝ)⁻¹ * Real.log ((D : ℝ)⁻¹) else 0 := by
      intro i
      split_ifs <;> simp
    simp_rw [ht]
    simp [Finset.sum_ite_mem, hcard, Real.log_inv, hd]
  constructor
  · rw [c1_spectral]
    simp_rw [heig]
    rw [hsum, neg_neg]
  · rw [c2, purity_spectral]
    simp_rw [heig]
    have hp : ∑ i : ι, (if i ∈ S then (D : ℝ)⁻¹ else 0)^2 = (D : ℝ)⁻¹ := by
      simp only [ite_pow, zero_pow (by norm_num : (2:ℕ)≠0)]
      simp [Finset.sum_ite_mem, hcard]
      field_simp
    rw [hp, Real.log_inv, neg_neg]
end SixBirdsQGGR.Capacity
