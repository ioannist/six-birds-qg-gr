import SixBirdsQGGR.Replica.FiniteDesign.PhaseSums

noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Replica.FiniteDesign
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

abbrev Label (ι : Type*) := Sum ι (ι → Fin 4)
def dim (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι

theorem dim_pos : 0 < dim ι := by
  unfold dim
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)

theorem dim_ne : (dim ι : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (dim_pos (ι := ι)))

def coefficient (ι : Type*) [Fintype ι] : ℂ := ((Real.sqrt (dim ι))⁻¹ : ℝ)

theorem coefficient_square : coefficient ι * star (coefficient ι) = (dim ι : ℂ)⁻¹ := by
  have hs : Real.sqrt (dim ι) * Real.sqrt (dim ι) = dim ι :=
    Real.mul_self_sqrt (le_of_lt (dim_pos (ι := ι)))
  have hx : star (coefficient ι) = coefficient ι :=
    Complex.conj_ofReal ((Real.sqrt (dim ι))⁻¹)
  rw [hx]
  simp only [coefficient, ← Complex.ofReal_mul, ← mul_inv_rev, hs, Complex.ofReal_inv]

def vector : Label ι → ι → ℂ
  | .inl j => fun a => if a = j then 1 else 0
  | .inr z => fun a => coefficient ι * phase (z a)

theorem vector_unit (s : Label ι) : ∑ a, vector s a * star (vector s a) = 1 := by
  cases s with
  | inl j => simp [vector]
  | inr z =>
    have h (a : ι) : vector (.inr z) a * star (vector (.inr z) a) = (dim ι : ℂ)⁻¹ := by
      simp only [vector, star_mul]
      calc
        _ = (coefficient ι * star (coefficient ι)) *
          (phase (z a) * star (phase (z a))) := by ring
        _ = _ := by rw [coefficient_square, phase_unit, mul_one]
    simp_rw [h]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (dim ι : ℂ) * (dim ι : ℂ)⁻¹ = 1
    exact mul_inv_cancel₀ dim_ne

theorem vector_norm_square (s : Label ι) : ∑ a, ‖vector s a‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.star_def, Complex.mul_conj'] using vector_unit s

theorem vector_l2_norm (s : Label ι) : Real.sqrt (∑ a, ‖vector s a‖ ^ 2) = 1 := by
  rw [vector_norm_square, Real.sqrt_one]

def state (s : Label ι) : Density ι := Density.pure (vector s) (vector_unit s)

theorem state_entry (s : Label ι) (a b : ι) :
    (state s).matrix a b = vector s a * star (vector s b) := rfl

theorem state_positive (s : Label ι) : (state s).matrix.PosSemidef := (state s).positive

theorem state_trace_one (s : Label ι) : Matrix.trace (state s).matrix = 1 := (state s).trace_one

theorem state_projector (s : Label ι) : (state s).matrix * (state s).matrix = (state s).matrix := by
  change Matrix.vecMulVec (vector s) (star (vector s)) *
    Matrix.vecMulVec (vector s) (star (vector s)) = _
  rw [Matrix.vecMulVec_mul_vecMulVec]
  have h : star (vector s) ⬝ᵥ vector s = (1 : ℂ) := by
    simpa only [dotProduct, Pi.star_apply, mul_comm] using vector_unit s
  rw [h, one_smul]
  rfl

theorem state_rank_le_one (s : Label ι) : (state s).matrix.rank ≤ 1 :=
  Matrix.rank_vecMulVec_le _ _

theorem state_ne_zero (s : Label ι) : (state s).matrix ≠ 0 := by
  intro h
  have ht := state_trace_one s
  rw [h, Matrix.trace_zero] at ht
  exact zero_ne_one ht

theorem state_rank_one (s : Label ι) : (state s).matrix.rank = 1 := by
  have hv : vector s ≠ 0 := by
    intro hz
    have h := vector_unit s
    rw [hz] at h
    simpa using h
  have hdot : star (vector s) ⬝ᵥ vector s = (1 : ℂ) := by
    simpa only [dotProduct, Pi.star_apply, mul_comm] using vector_unit s
  have him : vector s ∈ LinearMap.range (state s).matrix.mulVecLin := by
    refine ⟨vector s, ?_⟩
    change Matrix.vecMulVec (vector s) (star (vector s)) *ᵥ vector s = vector s
    rw [Matrix.vecMulVec_mulVec, hdot]
    simp
  have hpos : 0 < (state s).matrix.rank := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨vector s, him⟩, ?_⟩
    intro hz
    exact hv (congrArg Subtype.val hz)
  have hle := state_rank_le_one s
  omega

theorem basis_entry (j a b : ι) :
    (state (.inl j)).matrix a b = if a = j ∧ b = j then 1 else 0 := by
  simp only [state_entry, vector]
  split_ifs <;> simp_all

theorem flat_entry (z : ι → Fin 4) (a b : ι) :
    (state (.inr z)).matrix a b = (phase (z a) * star (phase (z b))) / (dim ι : ℂ) := by
  simp only [state_entry, vector, star_mul]
  calc
    _ = (coefficient ι * star (coefficient ι)) *
      (phase (z a) * star (phase (z b))) := by ring
    _ = _ := by rw [coefficient_square]; ring

def weight : Label ι → ℝ
  | .inl _ => 1 / (dim ι * (dim ι + 1))
  | .inr _ => dim ι / ((dim ι + 1) * 4 ^ Fintype.card ι)

theorem weight_pos (s : Label ι) : 0 < weight s := by
  have hn := dim_pos (ι := ι)
  cases s <;> simp only [weight] <;> positivity

theorem weight_sum : ∑ s : Label ι, weight s = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  change dim ι * (1 / (dim ι * (dim ι + 1))) +
    (4 ^ Fintype.card ι : ℝ) * (dim ι / ((dim ι + 1) * 4 ^ Fintype.card ι)) = 1
  have hn := dim_pos (ι := ι)
  have hp : (4 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  field_simp
  <;> ring

end SixBirdsQGGR.Replica.FiniteDesign
