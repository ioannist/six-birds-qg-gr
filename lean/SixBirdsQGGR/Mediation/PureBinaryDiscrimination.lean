import Lean.Util.CollectAxioms
import SixBirdsQGGR.Foundation.States

/-! SOURCE ONLY. Rank-one algebra on an arbitrary finite complex carrier.
No spectral bound, optimality, measurement or phase alignment is assumed. -/
noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
namespace SixBirdsQGGR.P579
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Normalized (u : ι → ℂ) : Prop := ∑ i, u i * star (u i) = 1
def pairing (u v : ι → ℂ) : ℂ := ∑ i, star (u i) * v i
def cross (u v : ι → ℂ) : CMatrix ι ι := Matrix.vecMulVec u (star v)
def pure (u : ι → ℂ) : CMatrix ι ι := cross u u
def overlapSq (u v : ι → ℂ) : ℝ := Complex.normSq (pairing u v)
def gap (u v : ι → ℂ) : ℝ := Real.sqrt (1 - overlapSq u v)
def delta (u v : ι → ℂ) : CMatrix ι ι := pure u - pure v

theorem pairing_eq_inner (u v : ι → ℂ) : pairing u v =
    inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 v) := by
  simp [pairing, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem normalized_nonzero (u : ι → ℂ) (hu : Normalized u) : u ≠ 0 := by
  intro h
  simp [Normalized, h] at hu

theorem normalized_empty_impossible [IsEmpty ι] (u : ι → ℂ) : ¬ Normalized u := by
  simp [Normalized]

theorem pairing_self (u : ι → ℂ) (hu : Normalized u) : pairing u u = 1 := by
  simpa only [pairing, Normalized, mul_comm] using hu

theorem pairing_swap (u v : ι → ℂ) : pairing v u = star (pairing u v) := by
  simp [pairing, star_sum, StarMul.star_mul, mul_comm]

theorem overlapSq_nonnegative (u v : ι → ℂ) : 0 ≤ overlapSq u v :=
  Complex.normSq_nonneg _

theorem overlapSq_eq_norm (u v : ι → ℂ) : overlapSq u v = ‖pairing u v‖ ^ 2 :=
  Complex.normSq_eq_norm_sq _

theorem overlapSq_swap (u v : ι → ℂ) : overlapSq v u = overlapSq u v := by
  unfold overlapSq
  rw [pairing_swap u v, Complex.star_def, Complex.normSq_conj]

theorem pairing_product (u v : ι → ℂ) :
    pairing u v * pairing v u = (overlapSq u v : ℂ) := by
  rw [pairing_swap u v]
  exact Complex.mul_conj _

theorem cross_multiply (u v w z : ι → ℂ) :
    cross u v * cross w z = pairing v w • cross u z := by
  simp only [cross, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
    pairing, dotProduct, Pi.star_apply]

theorem trace_cross (u v : ι → ℂ) : Matrix.trace (cross u v) = pairing v u := by
  simp only [cross, Matrix.trace_vecMulVec, dotProduct, pairing, mul_comm, Pi.star_apply]

theorem pure_positive (u : ι → ℂ) : (pure u).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star u

theorem pure_hermitian (u : ι → ℂ) : (pure u).IsHermitian := (pure_positive u).isHermitian

theorem trace_pure (u : ι → ℂ) (hu : Normalized u) : Matrix.trace (pure u) = 1 := by
  rw [pure, trace_cross, pairing_self u hu]

theorem pure_idempotent (u : ι → ℂ) (hu : Normalized u) : pure u * pure u = pure u := by
  change cross u u * cross u u = cross u u
  rw [cross_multiply, pairing_self u hu, one_smul]

theorem trace_pure_product (u v : ι → ℂ) :
    Matrix.trace (pure u * pure v) = (overlapSq u v : ℂ) := by
  change Matrix.trace (cross u u * cross v v) = (overlapSq u v : ℂ)
  rw [cross_multiply, Matrix.trace_smul, trace_cross, smul_eq_mul, pairing_product u v]

theorem pure_triple (u v : ι → ℂ) :
    pure u * pure v * pure u = overlapSq u v • pure u := by
  change cross u u * cross v v * cross u u = overlapSq u v • cross u u
  rw [cross_multiply, Matrix.smul_mul, cross_multiply, smul_smul, pairing_product u v]
  ext i j
  rfl

theorem delta_hermitian (u v : ι → ℂ) : (delta u v).IsHermitian :=
  (pure_hermitian u).sub (pure_hermitian v)

theorem trace_delta (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    Matrix.trace (delta u v) = 0 := by
  rw [delta, Matrix.trace_sub, trace_pure u hu, trace_pure v hv, sub_self]

theorem delta_swap (u v : ι → ℂ) : delta v u = -delta u v := by
  unfold delta
  abel

theorem delta_square_formula (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    delta u v * delta u v = pure u + pure v - pure u * pure v - pure v * pure u := by
  unfold delta
  noncomm_ring [pure_idempotent u hu, pure_idempotent v hv]

theorem trace_delta_square (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    Matrix.trace (delta u v * delta u v) = ((2 * (1 - overlapSq u v) : ℝ) : ℂ) := by
  rw [delta_square_formula u v hu hv, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_add, trace_pure u hu, trace_pure v hv,
    trace_pure_product, trace_pure_product, overlapSq_swap u v]
  push_cast
  ring

theorem delta_square_mul_left (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    (delta u v * delta u v) * pure u = (1 - overlapSq u v) • pure u := by
  rw [delta_square_formula u v hu hv, Matrix.sub_mul, Matrix.sub_mul, Matrix.add_mul]
  rw [pure_idempotent u hu, pure_triple, Matrix.mul_assoc, pure_idempotent u hu]
  module

theorem delta_square_mul_right (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    (delta u v * delta u v) * pure v = (1 - overlapSq u v) • pure v := by
  have h := delta_square_mul_left v u hv hu
  rw [delta_swap u v, Matrix.neg_mul, Matrix.mul_neg, neg_neg, overlapSq_swap u v] at h
  exact h

theorem delta_cubic (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    delta u v * delta u v * delta u v = (1 - overlapSq u v) • delta u v := by
  calc
    _ = (delta u v * delta u v) * pure u - (delta u v * delta u v) * pure v := by
      rw [← Matrix.mul_sub]
      rfl
    _ = _ := by
      rw [delta_square_mul_left u v hu hv, delta_square_mul_right u v hu hv]
      change (1 - overlapSq u v) • pure u - (1 - overlapSq u v) • pure v =
        (1 - overlapSq u v) • (pure u - pure v)
      rw [smul_sub]

theorem overlapSq_le_one (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    overlapSq u v ≤ 1 := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self (delta u v)).trace_nonneg
  rw [(delta_hermitian u v).eq, trace_delta_square u v hu hv] at h
  have hr := (Complex.nonneg_iff.mp h).1
  simp only [Complex.ofReal_re] at hr
  linarith

theorem gap_nonnegative (u v : ι → ℂ) : 0 ≤ gap u v := Real.sqrt_nonneg _

theorem gap_square (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    gap u v ^ 2 = 1 - overlapSq u v :=
  Real.sq_sqrt (sub_nonneg.mpr (overlapSq_le_one u v hu hv))

theorem gap_le_one (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) : gap u v ≤ 1 := by
  have hs := gap_square u v hu hv
  have hn := gap_nonnegative u v
  nlinarith [overlapSq_nonnegative u v]

theorem overlap_le_one (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    ‖pairing u v‖ ≤ 1 := by
  have h := overlapSq_le_one u v hu hv
  rw [overlapSq_eq_norm] at h
  nlinarith [norm_nonneg (pairing u v)]

theorem gap_zero_delta (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v)
    (hr : gap u v = 0) : delta u v = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [(delta_hermitian u v).eq, trace_delta_square u v hu hv]
  have hs := gap_square u v hu hv
  rw [hr] at hs
  have hq : 1 - overlapSq u v = 0 := by nlinarith [hs]
  rw [hq]
  norm_num

theorem trace_delta_mul_left (u v : ι → ℂ) (hu : Normalized u) :
    Matrix.trace (delta u v * pure u) = ((1 - overlapSq u v : ℝ) : ℂ) := by
  rw [delta, Matrix.sub_mul, pure_idempotent u hu, Matrix.trace_sub,
    trace_pure u hu, trace_pure_product, overlapSq_swap u v]
  push_cast
  ring

theorem trace_delta_mul_right (u v : ι → ℂ) (hv : Normalized v) :
    Matrix.trace (delta u v * pure v) = ((overlapSq u v - 1 : ℝ) : ℂ) := by
  rw [delta, Matrix.sub_mul, pure_idempotent v hv, Matrix.trace_sub,
    trace_pure v hv, trace_pure_product]
  push_cast
  ring

end SixBirdsQGGR.P579

end

run_cmd Lean.logInfo "P596_AFTER_CORE_PurePairAlgebra"

/-! SOURCE ONLY. Construct polynomial spectral sectors from an actually proved
cubic identity. All sector PSD/trace/attainment statements below are conclusions. -/
noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
namespace SixBirdsQGGR.P579
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def LegalEffect (E : CMatrix ι ι) : Prop := E.PosSemidef ∧ (1 - E).PosSemidef

def sector (D : CMatrix ι ι) (t : ℝ) : CMatrix ι ι :=
  (1 / (2 * t ^ 2) : ℝ) • (D * D + t • D)

theorem positive_trace_pair (A B : CMatrix ι ι) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (Matrix.trace (A * B)).re := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have he : A = Rᴴ * R := by simpa only [Matrix.star_eq_conjTranspose] using hR
  have hn := (hB.mul_mul_conjTranspose_same R).trace_nonneg
  have ht : Matrix.trace (R * B * Rᴴ) = Matrix.trace (A * B) := by
    rw [Matrix.trace_mul_cycle, ← he]
  rw [ht] at hn
  exact (Complex.nonneg_iff.mp hn).1

theorem hermitian_idempotent_positive (H : CMatrix ι ι) (hH : H.IsHermitian)
    (hs : H * H = H) : H.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self H
  simpa only [hH.eq, hs] using h

theorem hermitian_idempotent_legal (H : CMatrix ι ι) (hH : H.IsHermitian)
    (hs : H * H = H) : LegalEffect H := by
  refine ⟨hermitian_idempotent_positive H hH hs, ?_⟩
  have hc : (1 - H) * (1 - H) = 1 - H := by noncomm_ring [hs]
  exact hermitian_idempotent_positive (1 - H) (Matrix.isHermitian_one.sub hH) hc

theorem half_identity_legal : LegalEffect ((1 / 2 : ℝ) • (1 : CMatrix ι ι)) := by
  refine ⟨Matrix.PosSemidef.one.smul (by norm_num), ?_⟩
  have he : (1 : CMatrix ι ι) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by module
  rw [he]
  exact Matrix.PosSemidef.one.smul (by norm_num)

theorem sector_hermitian (D : CMatrix ι ι) (hD : D.IsHermitian) (t : ℝ) :
    (sector D t).IsHermitian := by
  change ((1 / (2 * t ^ 2) : ℝ) • (D * D + t • D))ᴴ = _
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul, hD.eq]
  simp only [star_trivial, sector]

theorem sector_raw_square (D : CMatrix ι ι) (t : ℝ)
    (h3 : D * D * D = t ^ 2 • D) :
    (D * D + t • D) * (D * D + t • D) =
      (2 * t ^ 2 : ℝ) • (D * D + t • D) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, h3, smul_smul]
  module

theorem sector_idempotent (D : CMatrix ι ι) (t : ℝ) (ht : t ≠ 0)
    (h3 : D * D * D = t ^ 2 • D) : sector D t * sector D t = sector D t := by
  have hc : (1 / (2 * t ^ 2)) * (1 / (2 * t ^ 2)) * (2 * t ^ 2) =
      (1 / (2 * t ^ 2) : ℝ) := by
    field_simp [ht] <;> ring
  calc
    _ = ((1 / (2 * t ^ 2)) * (1 / (2 * t ^ 2)) : ℝ) •
        ((D * D + t • D) * (D * D + t • D)) := by
      simp only [sector, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = _ := by rw [sector_raw_square D t h3, smul_smul, hc]; rfl

theorem sector_legal (D : CMatrix ι ι) (hD : D.IsHermitian) (t : ℝ) (ht : t ≠ 0)
    (h3 : D * D * D = t ^ 2 • D) : LegalEffect (sector D t) :=
  hermitian_idempotent_legal _ (sector_hermitian D hD t) (sector_idempotent D t ht h3)

theorem trace_sector (D : CMatrix ι ι) (t : ℝ) (ht : t ≠ 0)
    (h0 : Matrix.trace D = 0) (h2 : Matrix.trace (D * D) = ((2 * t ^ 2 : ℝ) : ℂ)) :
    Matrix.trace (sector D t) = 1 := by
  have hc : (1 / (2 * t ^ 2) : ℝ) * (2 * t ^ 2) = 1 := by field_simp [ht]
  rw [sector, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, h0, h2,
    smul_zero, add_zero, Complex.real_smul, ← Complex.ofReal_mul, hc, Complex.ofReal_one]

theorem sectors_difference (D : CMatrix ι ι) (r : ℝ) (hr : r ≠ 0) :
    r • (sector D r - sector D (-r)) = D := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  ext i j
  simp only [sector, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp [hrc] <;> ring

theorem sector_mul_delta (D : CMatrix ι ι) (r : ℝ)
    (h3 : D * D * D = r ^ 2 • D) : sector D r * D = r • sector D r := by
  simp only [sector, Matrix.smul_mul, Matrix.add_mul, h3, smul_smul]
  module

theorem effect_delta_bound (D : CMatrix ι ι) (hD : D.IsHermitian)
    (r : ℝ) (hr : 0 < r) (h0 : Matrix.trace D = 0)
    (h2 : Matrix.trace (D * D) = ((2 * r ^ 2 : ℝ) : ℂ))
    (h3 : D * D * D = r ^ 2 • D)
    (E : CMatrix ι ι) (hE : LegalEffect E) : (Matrix.trace (E * D)).re ≤ r := by
  have hp := (sector_legal D hD r (ne_of_gt hr) h3).1
  have hm3 : D * D * D = (-r) ^ 2 • D := by simpa only [neg_sq] using h3
  have hm := (sector_legal D hD (-r) (neg_ne_zero.mpr (ne_of_gt hr)) hm3).1
  have ht := trace_sector D r (ne_of_gt hr) h0 h2
  have hb := positive_trace_pair (1 - E) (sector D r) hE.2 hp
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, ht] at hb
  simp only [Complex.sub_re, Complex.one_re] at hb
  have hn := positive_trace_pair E (sector D (-r)) hE.1 hm
  have he : (Matrix.trace (E * D)).re =
      r * ((Matrix.trace (E * sector D r)).re - (Matrix.trace (E * sector D (-r))).re) := by
    calc
      _ = (Matrix.trace (E * (r • (sector D r - sector D (-r))))).re :=
        congrArg (fun K => (Matrix.trace (E * K)).re) (sectors_difference D r (ne_of_gt hr)).symm
      _ = _ := by
        rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub]
        simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.sub_re]
  rw [he]
  nlinarith [mul_nonneg hr.le hn, mul_nonneg hr.le hb]

theorem sector_attains_delta (D : CMatrix ι ι) (r : ℝ) (hr : r ≠ 0)
    (h0 : Matrix.trace D = 0) (h2 : Matrix.trace (D * D) = ((2 * r ^ 2 : ℝ) : ℂ))
    (h3 : D * D * D = r ^ 2 • D) : Matrix.trace (sector D r * D) = (r : ℂ) := by
  rw [sector_mul_delta D r h3, Matrix.trace_smul, trace_sector D r hr h0 h2]
  simp only [Complex.real_smul, mul_one]

end SixBirdsQGGR.P579

end

run_cmd Lean.logInfo "P596_AFTER_CORE_PolynomialMeasurement"

/-! SOURCE ONLY. Actual Born readouts and an explicitly computed attaining
two-outcome POVM on every finite complex carrier. Equal priors are fixed. -/
noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
namespace SixBirdsQGGR.P579
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def correctLeft (E : CMatrix ι ι) (u : ι → ℂ) : ℝ := (Matrix.trace (E * pure u)).re
def correctRight (E : CMatrix ι ι) (v : ι → ℂ) : ℝ := (Matrix.trace ((1 - E) * pure v)).re
def success (E : CMatrix ι ι) (u v : ι → ℂ) : ℝ := (correctLeft E u + correctRight E v) / 2
def optimum (u v : ι → ℂ) : ℝ := (1 + gap u v) / 2
def minimumError (u v : ι → ℂ) : ℝ := (1 - gap u v) / 2
def optimalEffect (u v : ι → ℂ) : CMatrix ι ι :=
  if gap u v = 0 then (1 / 2 : ℝ) • 1 else sector (delta u v) (gap u v)

theorem trace_pair_real (A B : CMatrix ι ι) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace (A * B)).im = 0 := by
  have he : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    calc
      _ = Matrix.trace ((A * B)ᴴ) := (Matrix.trace_conjTranspose _).symm
      _ = Matrix.trace (B * A) := by rw [Matrix.conjTranspose_mul, hA.eq, hB.eq]
      _ = _ := Matrix.trace_mul_comm _ _
  have hi := congrArg Complex.im he
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

theorem success_native_born (E : CMatrix ι ι) (hE : LegalEffect E) (u v : ι → ℂ) :
    (Matrix.trace (E * pure u) + Matrix.trace ((1 - E) * pure v)) / 2 =
      (success E u v : ℂ) := by
  have hL := trace_pair_real E (pure u) hE.1.isHermitian (pure_hermitian u)
  have hR := trace_pair_real (1 - E) (pure v) hE.2.isHermitian (pure_hermitian v)
  apply Complex.ext <;>
    norm_num [success, correctLeft, correctRight, Complex.div_re, Complex.div_im, hL, hR] <;> ring

theorem correctLeft_mem_unit (E : CMatrix ι ι) (hE : LegalEffect E)
    (u : ι → ℂ) (hu : Normalized u) : 0 ≤ correctLeft E u ∧ correctLeft E u ≤ 1 := by
  have hp := positive_trace_pair E (pure u) hE.1 (pure_positive u)
  have hc := positive_trace_pair (1 - E) (pure u) hE.2 (pure_positive u)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, trace_pure u hu] at hc
  simp only [Complex.sub_re, Complex.one_re] at hc
  refine ⟨hp, ?_⟩
  change (Matrix.trace (E * pure u)).re ≤ 1
  linarith

theorem correctRight_mem_unit (E : CMatrix ι ι) (hE : LegalEffect E)
    (v : ι → ℂ) (hv : Normalized v) : 0 ≤ correctRight E v ∧ correctRight E v ≤ 1 := by
  have hc : LegalEffect (1 - E) := by
    refine ⟨hE.2, ?_⟩
    simpa only [sub_sub_cancel] using hE.1
  exact correctLeft_mem_unit (1 - E) hc v hv

theorem success_formula (E : CMatrix ι ι) (u v : ι → ℂ) (hv : Normalized v) :
    success E u v = (1 + (Matrix.trace (E * delta u v)).re) / 2 := by
  simp only [success, correctLeft, correctRight, delta, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, trace_pure v hv,
    Complex.sub_re, Complex.one_re]
  ring

theorem success_mem_unit (E : CMatrix ι ι) (hE : LegalEffect E)
    (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    0 ≤ success E u v ∧ success E u v ≤ 1 := by
  have hL := correctLeft_mem_unit E hE u hu
  have hR := correctRight_mem_unit E hE v hv
  unfold success
  constructor <;> linarith

theorem success_le_optimum (E : CMatrix ι ι) (hE : LegalEffect E)
    (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) : success E u v ≤ optimum u v := by
  rw [success_formula E u v hv]
  by_cases hr : gap u v = 0
  · rw [gap_zero_delta u v hu hv hr]
    simp [optimum, hr]
  · have hp : 0 < gap u v := lt_of_le_of_ne (gap_nonnegative u v) (Ne.symm hr)
    have h2 : Matrix.trace (delta u v * delta u v) = ((2 * gap u v ^ 2 : ℝ) : ℂ) := by
      simpa only [gap_square u v hu hv] using trace_delta_square u v hu hv
    have h3 : delta u v * delta u v * delta u v = gap u v ^ 2 • delta u v := by
      simpa only [gap_square u v hu hv] using delta_cubic u v hu hv
    have hb := effect_delta_bound (delta u v) (delta_hermitian u v) (gap u v) hp
      (trace_delta u v hu hv) h2 h3 E hE
    unfold optimum
    linarith

theorem optimalEffect_legal (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    LegalEffect (optimalEffect u v) := by
  unfold optimalEffect
  split_ifs with hr
  · exact half_identity_legal
  · apply sector_legal _ (delta_hermitian u v) _ hr
    simpa only [gap_square u v hu hv] using delta_cubic u v hu hv

theorem optimalEffect_success (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    success (optimalEffect u v) u v = optimum u v := by
  rw [success_formula _ u v hv]
  by_cases hr : gap u v = 0
  · rw [gap_zero_delta u v hu hv hr]
    simp [optimum, hr]
  · have h2 : Matrix.trace (delta u v * delta u v) = ((2 * gap u v ^ 2 : ℝ) : ℂ) := by
      simpa only [gap_square u v hu hv] using trace_delta_square u v hu hv
    have h3 : delta u v * delta u v * delta u v = gap u v ^ 2 • delta u v := by
      simpa only [gap_square u v hu hv] using delta_cubic u v hu hv
    rw [optimalEffect, if_neg hr, sector_attains_delta _ _ hr (trace_delta u v hu hv) h2 h3]
    rfl

theorem sector_left_born (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v)
    (hr : gap u v ≠ 0) :
    Matrix.trace (sector (delta u v) (gap u v) * pure u) = ((optimum u v : ℝ) : ℂ) := by
  have hrc : (gap u v : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [sector, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul,
    delta_square_mul_left u v hu hv, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, trace_pure u hu, trace_delta_mul_left u v hu]
  rw [← gap_square u v hu hv]
  simp only [optimum, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat, mul_one]
  field_simp [hrc] <;> ring

theorem sector_right_born (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v)
    (hr : gap u v ≠ 0) :
    Matrix.trace (sector (delta u v) (gap u v) * pure v) = ((minimumError u v : ℝ) : ℂ) := by
  have hrc : (gap u v : ℂ) ≠ 0 := by exact_mod_cast hr
  have hneg : overlapSq u v - 1 = -(gap u v ^ 2) := by nlinarith [gap_square u v hu hv]
  rw [sector, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul,
    delta_square_mul_right u v hu hv, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, trace_pure v hv, trace_delta_mul_right u v hv,
    hneg, ← gap_square u v hu hv]
  simp only [minimumError, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat, mul_one]
  field_simp [hrc] <;> ring

theorem optimalEffect_balanced (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    correctLeft (optimalEffect u v) u = optimum u v ∧
      correctRight (optimalEffect u v) v = optimum u v := by
  by_cases hr : gap u v = 0
  · have hc : (1 : CMatrix ι ι) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by module
    constructor
    · simp [correctLeft, optimalEffect, hr, Matrix.smul_mul, Matrix.trace_smul,
        trace_pure u hu, optimum, Complex.real_smul]
    · rw [correctRight, optimalEffect, if_pos hr, hc, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul, trace_pure v hv]
      simp [optimum, hr, Complex.real_smul]
  · constructor
    · simpa only [correctLeft, optimalEffect, if_neg hr, Complex.ofReal_re] using
        congrArg Complex.re (sector_left_born u v hu hv hr)
    · rw [correctRight, optimalEffect, if_neg hr, Matrix.sub_mul, Matrix.one_mul,
        Matrix.trace_sub, trace_pure v hv, sector_right_born u v hu hv hr]
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      unfold minimumError optimum
      ring

/-- A concrete maximum statement: every legal effect is bounded and this actual effect attains. -/
theorem pure_binary_optimality (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    LegalEffect (optimalEffect u v) ∧
      success (optimalEffect u v) u v = (1 + Real.sqrt (1 - ‖pairing u v‖ ^ 2)) / 2 ∧
      ∀ E : CMatrix ι ι, LegalEffect E →
        success E u v ≤ (1 + Real.sqrt (1 - ‖pairing u v‖ ^ 2)) / 2 := by
  have he : optimum u v = (1 + Real.sqrt (1 - ‖pairing u v‖ ^ 2)) / 2 := by
    rw [optimum, gap, overlapSq_eq_norm]
  exact ⟨optimalEffect_legal u v hu hv, (optimalEffect_success u v hu hv).trans he,
    fun E hE => (success_le_optimum E hE u v hu hv).trans_eq he⟩

theorem exists_balanced_attaining_POVM (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    ∃ E : CMatrix ι ι, LegalEffect E ∧ success E u v = optimum u v ∧
      correctLeft E u = optimum u v ∧ correctRight E v = optimum u v := by
  exact ⟨optimalEffect u v, optimalEffect_legal u v hu hv, optimalEffect_success u v hu hv,
    (optimalEffect_balanced u v hu hv).1, (optimalEffect_balanced u v hu hv).2⟩

theorem optimalEffect_per_target_errors (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    1 - correctLeft (optimalEffect u v) u = minimumError u v ∧
      1 - correctRight (optimalEffect u v) v = minimumError u v := by
  rw [(optimalEffect_balanced u v hu hv).1, (optimalEffect_balanced u v hu hv).2]
  constructor <;> unfold optimum minimumError <;> ring

end SixBirdsQGGR.P579

end

run_cmd Lean.logInfo "P596_AFTER_CORE_PureBinaryDiscrimination"

/-! SOURCE ONLY. Inverted equal-prior error bound and exact boundary controls.
Average guarantees for arbitrary effects are distinct from balanced attainment. -/
noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
namespace SixBirdsQGGR.P579
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem inverted_overlap_bound (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2)
    (E : CMatrix ι ι) (hE : LegalEffect E) (hsuccess : 1 - ε ≤ success E u v) :
    ‖pairing u v‖ ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
  have hb := success_le_optimum E hE u v hu hv
  have hr := gap_nonnegative u v
  have hrsq := gap_square u v hu hv
  rw [overlapSq_eq_norm] at hrsq
  have hk : 0 ≤ 1 - 2 * ε := by linarith
  have hkr : 1 - 2 * ε ≤ gap u v := by unfold optimum at hb; linarith
  have hsq : (1 - 2 * ε) ^ 2 ≤ gap u v ^ 2 := (sq_le_sq₀ hk hr).mpr hkr
  have ht : 0 ≤ ε * (1 - ε) := mul_nonneg hε0 (by linarith)
  have hs := Real.sq_sqrt ht
  have hn := Real.sqrt_nonneg (ε * (1 - ε))
  apply (sq_le_sq₀ (norm_nonneg (pairing u v)) (mul_nonneg (by norm_num) hn)).mp
  nlinarith

theorem exists_effect_overlap_bound (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2)
    (h : ∃ E : CMatrix ι ι, LegalEffect E ∧ 1 - ε ≤ success E u v) :
    ‖pairing u v‖ ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
  obtain ⟨E, hE, he⟩ := h
  exact inverted_overlap_bound u v hu hv ε hε0 hεhalf E hE he

theorem perfect_discrimination_overlap_zero (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v)
    (E : CMatrix ι ι) (hE : LegalEffect E) (hs : success E u v = 1) : pairing u v = 0 := by
  have hb := inverted_overlap_bound u v hu hv 0 (by norm_num) (by norm_num) E hE (by linarith)
  have hb0 : ‖pairing u v‖ ≤ 0 := by simpa using hb
  have hn : ‖pairing u v‖ = 0 := le_antisymm hb0 (norm_nonneg _)
  exact norm_eq_zero.mp hn

theorem half_error_endpoint (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v) :
    ‖pairing u v‖ ≤ 2 * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) := by
  norm_num
  exact overlap_le_one u v hu hv

theorem pairing_scaled_right (u v : ι → ℂ) (z : ℂ) :
    pairing u (fun i => z * v i) = z * pairing u v := by
  simp only [pairing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pure_scaled (u : ι → ℂ) (z : ℂ) :
    pure (fun i => z * u i) = Complex.normSq z • pure u := by
  ext i j
  simp only [pure, cross, Matrix.vecMulVec_apply, Pi.star_apply, StarMul.star_mul,
    Matrix.smul_apply, Complex.real_smul, Complex.star_def]
  rw [← Complex.mul_conj z]
  ring

theorem phase_scaled_normalized (u : ι → ℂ) (hu : Normalized u) (z : ℂ) (hz : ‖z‖ = 1) :
    Normalized (fun i => z * u i) := by
  have hq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz]; norm_num
  have ht := congrArg Matrix.trace (pure_scaled u z)
  rw [hq, one_smul, trace_pure u hu] at ht
  simpa only [pure, cross, Matrix.trace_vecMulVec, dotProduct, Normalized, Pi.star_apply] using ht

theorem phase_equal_gap_zero (u : ι → ℂ) (hu : Normalized u) (z : ℂ) (hz : ‖z‖ = 1) :
    gap u (fun i => z * u i) = 0 := by
  rw [gap, overlapSq, pairing_scaled_right, pairing_self u hu, mul_one,
    Complex.normSq_eq_norm_sq, hz]
  norm_num

theorem identical_gap_zero (u : ι → ℂ) (hu : Normalized u) : gap u u = 0 := by
  rw [gap, overlapSq, pairing_self u hu]
  norm_num

theorem phase_equal_every_effect_half (u : ι → ℂ) (hu : Normalized u)
    (z : ℂ) (hz : ‖z‖ = 1) (E : CMatrix ι ι) :
    success E u (fun i => z * u i) = 1 / 2 := by
  have hv := phase_scaled_normalized u hu z hz
  have hd := gap_zero_delta u _ hu hv (phase_equal_gap_zero u hu z hz)
  rw [success_formula E u _ hv, hd]
  simp

theorem orthogonal_gap_one (u v : ι → ℂ) (ho : pairing u v = 0) : gap u v = 1 := by
  rw [gap, overlapSq, ho]
  norm_num

theorem orthogonal_attainment (u v : ι → ℂ) (hu : Normalized u) (hv : Normalized v)
    (ho : pairing u v = 0) :
    LegalEffect (optimalEffect u v) ∧ success (optimalEffect u v) u v = 1 ∧
      correctLeft (optimalEffect u v) u = 1 ∧ correctRight (optimalEffect u v) v = 1 := by
  have he : optimum u v = 1 := by rw [optimum, orthogonal_gap_one u v ho]; norm_num
  exact ⟨optimalEffect_legal u v hu hv, (optimalEffect_success u v hu hv).trans he,
    (optimalEffect_balanced u v hu hv).1.trans he, (optimalEffect_balanced u v hu hv).2.trans he⟩

theorem identical_balanced_attainment (u : ι → ℂ) (hu : Normalized u) :
    optimalEffect u u = (1 / 2 : ℝ) • (1 : CMatrix ι ι) ∧
      correctLeft (optimalEffect u u) u = 1 / 2 ∧ correctRight (optimalEffect u u) u = 1 / 2 := by
  have hg := identical_gap_zero u hu
  have he : optimum u u = 1 / 2 := by rw [optimum, hg]; norm_num
  exact ⟨by simp [optimalEffect, hg],
    (optimalEffect_balanced u u hu hu).1.trans he, (optimalEffect_balanced u u hu hu).2.trans he⟩

/-- Average half-success can coexist with per-target success1 and0 for another legal effect. -/
theorem unbalanced_average_control (u : ι → ℂ) (hu : Normalized u) :
    LegalEffect (1 : CMatrix ι ι) ∧ success 1 u u = 1 / 2 ∧
      correctLeft 1 u = 1 ∧ correctRight 1 u = 0 := by
  refine ⟨⟨Matrix.PosSemidef.one, by simpa using (Matrix.PosSemidef.zero : (0 : CMatrix ι ι).PosSemidef)⟩,
    ?_, ?_, ?_⟩ <;>
    simp [success, correctLeft, correctRight, trace_pure u hu]

end SixBirdsQGGR.P579

end

run_cmd Lean.logInfo "P596_AFTER_CORE_HelstromOverlap"

/-! SOURCE ONLY. Ninety separate literal full expected interfaces:
75 theorem candidates,15 computed definitions, no new record API. -/
noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix
namespace SixBirdsQGGR.P579
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Fifteen definitions: primitive normalization/readouts and actual polynomial effects.
example : (ι → ℂ) → Prop := Normalized
example : (ι → ℂ) → (ι → ℂ) → ℂ := pairing
example : (ι → ℂ) → (ι → ℂ) → CMatrix ι ι := cross
example : (ι → ℂ) → CMatrix ι ι := pure
example : (ι → ℂ) → (ι → ℂ) → ℝ := overlapSq
example : (ι → ℂ) → (ι → ℂ) → ℝ := gap
example : (ι → ℂ) → (ι → ℂ) → CMatrix ι ι := delta
example : CMatrix ι ι → Prop := LegalEffect
example : CMatrix ι ι → ℝ → CMatrix ι ι := sector
example : CMatrix ι ι → (ι → ℂ) → ℝ := correctLeft
example : CMatrix ι ι → (ι → ℂ) → ℝ := correctRight
example : CMatrix ι ι → (ι → ℂ) → (ι → ℂ) → ℝ := success
example : (ι → ℂ) → (ι → ℂ) → ℝ := optimum
example : (ι → ℂ) → (ι → ℂ) → ℝ := minimumError
example : (ι → ℂ) → (ι → ℂ) → CMatrix ι ι := optimalEffect

-- Thirty-three rank-one/native gap proofs.
example : ∀ u v : ι → ℂ, pairing u v =
    inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 v) := pairing_eq_inner
example : ∀ u : ι → ℂ, Normalized u → u ≠ 0 := normalized_nonzero
example [IsEmpty ι] : ∀ u : ι → ℂ, ¬ Normalized u := normalized_empty_impossible
example : ∀ u : ι → ℂ, Normalized u → pairing u u = 1 := pairing_self
example : ∀ u v : ι → ℂ, pairing v u = star (pairing u v) := pairing_swap
example : ∀ u v : ι → ℂ, 0 ≤ overlapSq u v := overlapSq_nonnegative
example : ∀ u v : ι → ℂ, overlapSq u v = ‖pairing u v‖ ^ 2 := overlapSq_eq_norm
example : ∀ u v : ι → ℂ, overlapSq v u = overlapSq u v := overlapSq_swap
example : ∀ u v : ι → ℂ,
    pairing u v * pairing v u = (overlapSq u v : ℂ) := pairing_product
example : ∀ u v w z : ι → ℂ,
    cross u v * cross w z = pairing v w • cross u z := cross_multiply
example : ∀ u v : ι → ℂ, Matrix.trace (cross u v) = pairing v u := trace_cross
example : ∀ u : ι → ℂ, (pure u).PosSemidef := pure_positive
example : ∀ u : ι → ℂ, (pure u).IsHermitian := pure_hermitian
example : ∀ u : ι → ℂ, Normalized u → Matrix.trace (pure u) = 1 := trace_pure
example : ∀ u : ι → ℂ, Normalized u → pure u * pure u = pure u := pure_idempotent
example : ∀ u v : ι → ℂ,
    Matrix.trace (pure u * pure v) = (overlapSq u v : ℂ) := trace_pure_product
example : ∀ u v : ι → ℂ,
    pure u * pure v * pure u = overlapSq u v • pure u := pure_triple
example : ∀ u v : ι → ℂ, (delta u v).IsHermitian := delta_hermitian
example : ∀ u v : ι → ℂ, Normalized u → Normalized v → Matrix.trace (delta u v) = 0 := trace_delta
example : ∀ u v : ι → ℂ, delta v u = -delta u v := delta_swap
example : ∀ u v : ι → ℂ, Normalized u → Normalized v →
    delta u v * delta u v = pure u + pure v - pure u * pure v - pure v * pure u := delta_square_formula
example : ∀ u v : ι → ℂ, Normalized u → Normalized v →
    Matrix.trace (delta u v * delta u v) = ((2 * (1 - overlapSq u v) : ℝ) : ℂ) := trace_delta_square
example : ∀ u v : ι → ℂ, Normalized u → Normalized v →
    (delta u v * delta u v) * pure u = (1 - overlapSq u v) • pure u := delta_square_mul_left
example : ∀ u v : ι → ℂ, Normalized u → Normalized v →
    (delta u v * delta u v) * pure v = (1 - overlapSq u v) • pure v := delta_square_mul_right
example : ∀ u v : ι → ℂ, Normalized u → Normalized v →
    delta u v * delta u v * delta u v = (1 - overlapSq u v) • delta u v := delta_cubic
example : ∀ u v : ι → ℂ, Normalized u → Normalized v → overlapSq u v ≤ 1 := overlapSq_le_one
example : ∀ u v : ι → ℂ, 0 ≤ gap u v := gap_nonnegative
example : ∀ u v : ι → ℂ, Normalized u → Normalized v → gap u v ^ 2 = 1 - overlapSq u v := gap_square
example : ∀ u v : ι → ℂ, Normalized u → Normalized v → gap u v ≤ 1 := gap_le_one
example : ∀ u v : ι → ℂ, Normalized u → Normalized v → ‖pairing u v‖ ≤ 1 := overlap_le_one
example : ∀ u v : ι → ℂ, Normalized u → Normalized v → gap u v = 0 → delta u v = 0 := gap_zero_delta
example : ∀ u v : ι → ℂ, Normalized u →
    Matrix.trace (delta u v * pure u) = ((1 - overlapSq u v : ℝ) : ℂ) := trace_delta_mul_left
example : ∀ u v : ι → ℂ, Normalized v →
    Matrix.trace (delta u v * pure v) = ((overlapSq u v - 1 : ℝ) : ℂ) := trace_delta_mul_right

-- Thirteen polynomial/positive-pairing proofs.
example : ∀ A B : CMatrix ι ι, A.PosSemidef → B.PosSemidef →
    0 ≤ (Matrix.trace (A * B)).re := positive_trace_pair
example : ∀ H : CMatrix ι ι, H.IsHermitian → H * H = H → H.PosSemidef := hermitian_idempotent_positive
example : ∀ H : CMatrix ι ι, H.IsHermitian → H * H = H → LegalEffect H := hermitian_idempotent_legal
example : LegalEffect ((1 / 2 : ℝ) • (1 : CMatrix ι ι)) := half_identity_legal
example : ∀ D : CMatrix ι ι, D.IsHermitian → ∀ t : ℝ, (sector D t).IsHermitian := sector_hermitian
example : ∀ (D : CMatrix ι ι) (t : ℝ), D * D * D = t ^ 2 • D →
    (D * D + t • D) * (D * D + t • D) =
      (2 * t ^ 2 : ℝ) • (D * D + t • D) := sector_raw_square
example : ∀ (D : CMatrix ι ι) (t : ℝ), t ≠ 0 → D * D * D = t ^ 2 • D →
    sector D t * sector D t = sector D t := sector_idempotent
example : ∀ D : CMatrix ι ι, D.IsHermitian → ∀ t : ℝ, t ≠ 0 → D * D * D = t ^ 2 • D →
    LegalEffect (sector D t) := sector_legal
example : ∀ (D : CMatrix ι ι) (t : ℝ), t ≠ 0 → Matrix.trace D = 0 →
    Matrix.trace (D * D) = ((2 * t ^ 2 : ℝ) : ℂ) → Matrix.trace (sector D t) = 1 := trace_sector
example : ∀ (D : CMatrix ι ι) (r : ℝ), r ≠ 0 →
    r • (sector D r - sector D (-r)) = D := sectors_difference
example : ∀ (D : CMatrix ι ι) (r : ℝ), D * D * D = r ^ 2 • D →
    sector D r * D = r • sector D r := sector_mul_delta
example : ∀ D : CMatrix ι ι, D.IsHermitian → ∀ r : ℝ, 0 < r → Matrix.trace D = 0 →
    Matrix.trace (D * D) = ((2 * r ^ 2 : ℝ) : ℂ) → D * D * D = r ^ 2 • D →
    ∀ E : CMatrix ι ι, LegalEffect E → (Matrix.trace (E * D)).re ≤ r := effect_delta_bound
example : ∀ (D : CMatrix ι ι) (r : ℝ), r ≠ 0 → Matrix.trace D = 0 →
    Matrix.trace (D * D) = ((2 * r ^ 2 : ℝ) : ℂ) → D * D * D = r ^ 2 • D →
    Matrix.trace (sector D r * D) = (r : ℂ) := sector_attains_delta

-- Fifteen actual Born/maximum/balanced-return proofs.
example : ∀ A B : CMatrix ι ι, A.IsHermitian → B.IsHermitian →
    (Matrix.trace (A * B)).im = 0 := trace_pair_real
example : ∀ E : CMatrix ι ι, LegalEffect E → ∀ u v : ι → ℂ,
    (Matrix.trace (E * pure u) + Matrix.trace ((1 - E) * pure v)) / 2 =
      (success E u v : ℂ) := success_native_born
example : ∀ E : CMatrix ι ι, LegalEffect E → ∀ u : ι → ℂ, Normalized u →
    0 ≤ correctLeft E u ∧ correctLeft E u ≤ 1 := correctLeft_mem_unit
example : ∀ E : CMatrix ι ι, LegalEffect E → ∀ v : ι → ℂ, Normalized v →
    0 ≤ correctRight E v ∧ correctRight E v ≤ 1 := correctRight_mem_unit
example : ∀ (E : CMatrix ι ι) (u v : ι → ℂ), Normalized v →
    success E u v = (1 + (Matrix.trace (E * delta u v)).re) / 2 := success_formula
example : ∀ E : CMatrix ι ι, LegalEffect E → ∀ u v : ι → ℂ, Normalized u → Normalized v →
    0 ≤ success E u v ∧ success E u v ≤ 1 := success_mem_unit
example : ∀ E : CMatrix ι ι, LegalEffect E → ∀ u v : ι → ℂ, Normalized u → Normalized v →
    success E u v ≤ optimum u v := success_le_optimum
example : ∀ u v : ι → ℂ, Normalized u → Normalized v → LegalEffect (optimalEffect u v) := optimalEffect_legal
example : ∀ u v : ι → ℂ, Normalized u → Normalized v →
    success (optimalEffect u v) u v = optimum u v := optimalEffect_success
example : ∀ u v : ι → ℂ, Normalized u → Normalized v → gap u v ≠ 0 →
    Matrix.trace (sector (delta u v) (gap u v) * pure u) = ((optimum u v : ℝ) : ℂ) := sector_left_born
example : ∀ u v : ι → ℂ, Normalized u → Normalized v → gap u v ≠ 0 →
    Matrix.trace (sector (delta u v) (gap u v) * pure v) = ((minimumError u v : ℝ) : ℂ) := sector_right_born
example : ∀ u v : ι → ℂ, Normalized u → Normalized v →
    correctLeft (optimalEffect u v) u = optimum u v ∧
      correctRight (optimalEffect u v) v = optimum u v := optimalEffect_balanced
example : ∀ u v : ι → ℂ, Normalized u → Normalized v →
    LegalEffect (optimalEffect u v) ∧
      success (optimalEffect u v) u v = (1 + Real.sqrt (1 - ‖pairing u v‖ ^ 2)) / 2 ∧
      ∀ E : CMatrix ι ι, LegalEffect E →
        success E u v ≤ (1 + Real.sqrt (1 - ‖pairing u v‖ ^ 2)) / 2 := pure_binary_optimality
example : ∀ u v : ι → ℂ, Normalized u → Normalized v →
    ∃ E : CMatrix ι ι, LegalEffect E ∧ success E u v = optimum u v ∧
      correctLeft E u = optimum u v ∧ correctRight E v = optimum u v := exists_balanced_attaining_POVM
example : ∀ u v : ι → ℂ, Normalized u → Normalized v →
    1 - correctLeft (optimalEffect u v) u = minimumError u v ∧
      1 - correctRight (optimalEffect u v) v = minimumError u v := optimalEffect_per_target_errors

-- Fourteen inverse-error and boundary/control proofs.
example : ∀ u v : ι → ℂ, Normalized u → Normalized v → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
    ∀ E : CMatrix ι ι, LegalEffect E → 1 - ε ≤ success E u v →
      ‖pairing u v‖ ≤ 2 * Real.sqrt (ε * (1 - ε)) := inverted_overlap_bound
example : ∀ u v : ι → ℂ, Normalized u → Normalized v → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
    (∃ E : CMatrix ι ι, LegalEffect E ∧ 1 - ε ≤ success E u v) →
      ‖pairing u v‖ ≤ 2 * Real.sqrt (ε * (1 - ε)) := exists_effect_overlap_bound
example : ∀ u v : ι → ℂ, Normalized u → Normalized v → ∀ E : CMatrix ι ι,
    LegalEffect E → success E u v = 1 → pairing u v = 0 := perfect_discrimination_overlap_zero
example : ∀ u v : ι → ℂ, Normalized u → Normalized v →
    ‖pairing u v‖ ≤ 2 * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) := half_error_endpoint
example : ∀ (u v : ι → ℂ) (z : ℂ), pairing u (fun i => z * v i) = z * pairing u v := pairing_scaled_right
example : ∀ (u : ι → ℂ) (z : ℂ),
    pure (fun i => z * u i) = Complex.normSq z • pure u := pure_scaled
example : ∀ u : ι → ℂ, Normalized u → ∀ z : ℂ, ‖z‖ = 1 →
    Normalized (fun i => z * u i) := phase_scaled_normalized
example : ∀ u : ι → ℂ, Normalized u → ∀ z : ℂ, ‖z‖ = 1 →
    gap u (fun i => z * u i) = 0 := phase_equal_gap_zero
example : ∀ u : ι → ℂ, Normalized u → gap u u = 0 := identical_gap_zero
example : ∀ u : ι → ℂ, Normalized u → ∀ z : ℂ, ‖z‖ = 1 → ∀ E : CMatrix ι ι,
    success E u (fun i => z * u i) = 1 / 2 := phase_equal_every_effect_half
example : ∀ u v : ι → ℂ, pairing u v = 0 → gap u v = 1 := orthogonal_gap_one
example : ∀ u v : ι → ℂ, Normalized u → Normalized v → pairing u v = 0 →
    LegalEffect (optimalEffect u v) ∧ success (optimalEffect u v) u v = 1 ∧
      correctLeft (optimalEffect u v) u = 1 ∧ correctRight (optimalEffect u v) v = 1 := orthogonal_attainment
example : ∀ u : ι → ℂ, Normalized u →
    optimalEffect u u = (1 / 2 : ℝ) • (1 : CMatrix ι ι) ∧
      correctLeft (optimalEffect u u) u = 1 / 2 ∧ correctRight (optimalEffect u u) u = 1 / 2 := identical_balanced_attainment
example : ∀ u : ι → ℂ, Normalized u →
    LegalEffect (1 : CMatrix ι ι) ∧ success 1 u u = 1 / 2 ∧
      correctLeft 1 u = 1 ∧ correctRight 1 u = 0 := unbalanced_average_control

end SixBirdsQGGR.P579

end

run_cmd Lean.logInfo "P596_AFTER_CONTRACTS"

section

/-! SOURCE ONLY. Ninety full @-type requests, separate from literal contracts. -/
set_option pp.universes true
set_option pp.explicit true
#check @SixBirdsQGGR.P579.Normalized
#check @SixBirdsQGGR.P579.pairing
#check @SixBirdsQGGR.P579.cross
#check @SixBirdsQGGR.P579.pure
#check @SixBirdsQGGR.P579.overlapSq
#check @SixBirdsQGGR.P579.gap
#check @SixBirdsQGGR.P579.delta
#check @SixBirdsQGGR.P579.LegalEffect
#check @SixBirdsQGGR.P579.sector
#check @SixBirdsQGGR.P579.correctLeft
#check @SixBirdsQGGR.P579.correctRight
#check @SixBirdsQGGR.P579.success
#check @SixBirdsQGGR.P579.optimum
#check @SixBirdsQGGR.P579.minimumError
#check @SixBirdsQGGR.P579.optimalEffect
#check @SixBirdsQGGR.P579.pairing_eq_inner
#check @SixBirdsQGGR.P579.normalized_nonzero
#check @SixBirdsQGGR.P579.normalized_empty_impossible
#check @SixBirdsQGGR.P579.pairing_self
#check @SixBirdsQGGR.P579.pairing_swap
#check @SixBirdsQGGR.P579.overlapSq_nonnegative
#check @SixBirdsQGGR.P579.overlapSq_eq_norm
#check @SixBirdsQGGR.P579.overlapSq_swap
#check @SixBirdsQGGR.P579.pairing_product
#check @SixBirdsQGGR.P579.cross_multiply
#check @SixBirdsQGGR.P579.trace_cross
#check @SixBirdsQGGR.P579.pure_positive
#check @SixBirdsQGGR.P579.pure_hermitian
#check @SixBirdsQGGR.P579.trace_pure
#check @SixBirdsQGGR.P579.pure_idempotent
#check @SixBirdsQGGR.P579.trace_pure_product
#check @SixBirdsQGGR.P579.pure_triple
#check @SixBirdsQGGR.P579.delta_hermitian
#check @SixBirdsQGGR.P579.trace_delta
#check @SixBirdsQGGR.P579.delta_swap
#check @SixBirdsQGGR.P579.delta_square_formula
#check @SixBirdsQGGR.P579.trace_delta_square
#check @SixBirdsQGGR.P579.delta_square_mul_left
#check @SixBirdsQGGR.P579.delta_square_mul_right
#check @SixBirdsQGGR.P579.delta_cubic
#check @SixBirdsQGGR.P579.overlapSq_le_one
#check @SixBirdsQGGR.P579.gap_nonnegative
#check @SixBirdsQGGR.P579.gap_square
#check @SixBirdsQGGR.P579.gap_le_one
#check @SixBirdsQGGR.P579.overlap_le_one
#check @SixBirdsQGGR.P579.gap_zero_delta
#check @SixBirdsQGGR.P579.trace_delta_mul_left
#check @SixBirdsQGGR.P579.trace_delta_mul_right
#check @SixBirdsQGGR.P579.positive_trace_pair
#check @SixBirdsQGGR.P579.hermitian_idempotent_positive
#check @SixBirdsQGGR.P579.hermitian_idempotent_legal
#check @SixBirdsQGGR.P579.half_identity_legal
#check @SixBirdsQGGR.P579.sector_hermitian
#check @SixBirdsQGGR.P579.sector_raw_square
#check @SixBirdsQGGR.P579.sector_idempotent
#check @SixBirdsQGGR.P579.sector_legal
#check @SixBirdsQGGR.P579.trace_sector
#check @SixBirdsQGGR.P579.sectors_difference
#check @SixBirdsQGGR.P579.sector_mul_delta
#check @SixBirdsQGGR.P579.effect_delta_bound
#check @SixBirdsQGGR.P579.sector_attains_delta
#check @SixBirdsQGGR.P579.trace_pair_real
#check @SixBirdsQGGR.P579.success_native_born
#check @SixBirdsQGGR.P579.correctLeft_mem_unit
#check @SixBirdsQGGR.P579.correctRight_mem_unit
#check @SixBirdsQGGR.P579.success_formula
#check @SixBirdsQGGR.P579.success_mem_unit
#check @SixBirdsQGGR.P579.success_le_optimum
#check @SixBirdsQGGR.P579.optimalEffect_legal
#check @SixBirdsQGGR.P579.optimalEffect_success
#check @SixBirdsQGGR.P579.sector_left_born
#check @SixBirdsQGGR.P579.sector_right_born
#check @SixBirdsQGGR.P579.optimalEffect_balanced
#check @SixBirdsQGGR.P579.pure_binary_optimality
#check @SixBirdsQGGR.P579.exists_balanced_attaining_POVM
#check @SixBirdsQGGR.P579.optimalEffect_per_target_errors
#check @SixBirdsQGGR.P579.inverted_overlap_bound
#check @SixBirdsQGGR.P579.exists_effect_overlap_bound
#check @SixBirdsQGGR.P579.perfect_discrimination_overlap_zero
#check @SixBirdsQGGR.P579.half_error_endpoint
#check @SixBirdsQGGR.P579.pairing_scaled_right
#check @SixBirdsQGGR.P579.pure_scaled
#check @SixBirdsQGGR.P579.phase_scaled_normalized
#check @SixBirdsQGGR.P579.phase_equal_gap_zero
#check @SixBirdsQGGR.P579.identical_gap_zero
#check @SixBirdsQGGR.P579.phase_equal_every_effect_half
#check @SixBirdsQGGR.P579.orthogonal_gap_one
#check @SixBirdsQGGR.P579.orthogonal_attainment
#check @SixBirdsQGGR.P579.identical_balanced_attainment
#check @SixBirdsQGGR.P579.unbalanced_average_control

end

/-! SOURCE ONLY. Ninety transitive-axiom requests. Require actual Root output:
only propext, Classical.choice, Quot.sound and zero missing references. -/
#print axioms SixBirdsQGGR.P579.Normalized
#print axioms SixBirdsQGGR.P579.pairing
#print axioms SixBirdsQGGR.P579.cross
#print axioms SixBirdsQGGR.P579.pure
#print axioms SixBirdsQGGR.P579.overlapSq
#print axioms SixBirdsQGGR.P579.gap
#print axioms SixBirdsQGGR.P579.delta
#print axioms SixBirdsQGGR.P579.LegalEffect
#print axioms SixBirdsQGGR.P579.sector
#print axioms SixBirdsQGGR.P579.correctLeft
#print axioms SixBirdsQGGR.P579.correctRight
#print axioms SixBirdsQGGR.P579.success
#print axioms SixBirdsQGGR.P579.optimum
#print axioms SixBirdsQGGR.P579.minimumError
#print axioms SixBirdsQGGR.P579.optimalEffect
#print axioms SixBirdsQGGR.P579.pairing_eq_inner
#print axioms SixBirdsQGGR.P579.normalized_nonzero
#print axioms SixBirdsQGGR.P579.normalized_empty_impossible
#print axioms SixBirdsQGGR.P579.pairing_self
#print axioms SixBirdsQGGR.P579.pairing_swap
#print axioms SixBirdsQGGR.P579.overlapSq_nonnegative
#print axioms SixBirdsQGGR.P579.overlapSq_eq_norm
#print axioms SixBirdsQGGR.P579.overlapSq_swap
#print axioms SixBirdsQGGR.P579.pairing_product
#print axioms SixBirdsQGGR.P579.cross_multiply
#print axioms SixBirdsQGGR.P579.trace_cross
#print axioms SixBirdsQGGR.P579.pure_positive
#print axioms SixBirdsQGGR.P579.pure_hermitian
#print axioms SixBirdsQGGR.P579.trace_pure
#print axioms SixBirdsQGGR.P579.pure_idempotent
#print axioms SixBirdsQGGR.P579.trace_pure_product
#print axioms SixBirdsQGGR.P579.pure_triple
#print axioms SixBirdsQGGR.P579.delta_hermitian
#print axioms SixBirdsQGGR.P579.trace_delta
#print axioms SixBirdsQGGR.P579.delta_swap
#print axioms SixBirdsQGGR.P579.delta_square_formula
#print axioms SixBirdsQGGR.P579.trace_delta_square
#print axioms SixBirdsQGGR.P579.delta_square_mul_left
#print axioms SixBirdsQGGR.P579.delta_square_mul_right
#print axioms SixBirdsQGGR.P579.delta_cubic
#print axioms SixBirdsQGGR.P579.overlapSq_le_one
#print axioms SixBirdsQGGR.P579.gap_nonnegative
#print axioms SixBirdsQGGR.P579.gap_square
#print axioms SixBirdsQGGR.P579.gap_le_one
#print axioms SixBirdsQGGR.P579.overlap_le_one
#print axioms SixBirdsQGGR.P579.gap_zero_delta
#print axioms SixBirdsQGGR.P579.trace_delta_mul_left
#print axioms SixBirdsQGGR.P579.trace_delta_mul_right
#print axioms SixBirdsQGGR.P579.positive_trace_pair
#print axioms SixBirdsQGGR.P579.hermitian_idempotent_positive
#print axioms SixBirdsQGGR.P579.hermitian_idempotent_legal
#print axioms SixBirdsQGGR.P579.half_identity_legal
#print axioms SixBirdsQGGR.P579.sector_hermitian
#print axioms SixBirdsQGGR.P579.sector_raw_square
#print axioms SixBirdsQGGR.P579.sector_idempotent
#print axioms SixBirdsQGGR.P579.sector_legal
#print axioms SixBirdsQGGR.P579.trace_sector
#print axioms SixBirdsQGGR.P579.sectors_difference
#print axioms SixBirdsQGGR.P579.sector_mul_delta
#print axioms SixBirdsQGGR.P579.effect_delta_bound
#print axioms SixBirdsQGGR.P579.sector_attains_delta
#print axioms SixBirdsQGGR.P579.trace_pair_real
#print axioms SixBirdsQGGR.P579.success_native_born
#print axioms SixBirdsQGGR.P579.correctLeft_mem_unit
#print axioms SixBirdsQGGR.P579.correctRight_mem_unit
#print axioms SixBirdsQGGR.P579.success_formula
#print axioms SixBirdsQGGR.P579.success_mem_unit
#print axioms SixBirdsQGGR.P579.success_le_optimum
#print axioms SixBirdsQGGR.P579.optimalEffect_legal
#print axioms SixBirdsQGGR.P579.optimalEffect_success
#print axioms SixBirdsQGGR.P579.sector_left_born
#print axioms SixBirdsQGGR.P579.sector_right_born
#print axioms SixBirdsQGGR.P579.optimalEffect_balanced
#print axioms SixBirdsQGGR.P579.pure_binary_optimality
#print axioms SixBirdsQGGR.P579.exists_balanced_attaining_POVM
#print axioms SixBirdsQGGR.P579.optimalEffect_per_target_errors
#print axioms SixBirdsQGGR.P579.inverted_overlap_bound
#print axioms SixBirdsQGGR.P579.exists_effect_overlap_bound
#print axioms SixBirdsQGGR.P579.perfect_discrimination_overlap_zero
#print axioms SixBirdsQGGR.P579.half_error_endpoint
#print axioms SixBirdsQGGR.P579.pairing_scaled_right
#print axioms SixBirdsQGGR.P579.pure_scaled
#print axioms SixBirdsQGGR.P579.phase_scaled_normalized
#print axioms SixBirdsQGGR.P579.phase_equal_gap_zero
#print axioms SixBirdsQGGR.P579.identical_gap_zero
#print axioms SixBirdsQGGR.P579.phase_equal_every_effect_half
#print axioms SixBirdsQGGR.P579.orthogonal_gap_one
#print axioms SixBirdsQGGR.P579.orthogonal_attainment
#print axioms SixBirdsQGGR.P579.identical_balanced_attainment
#print axioms SixBirdsQGGR.P579.unbalanced_average_control
/- P596 SOURCE request: actual exact kinds/types and all90 transitive roots. -/
set_option maxRecDepth 16384
open Lean in
run_cmd do
  let defs : Array Name := #[`SixBirdsQGGR.P579.Normalized, `SixBirdsQGGR.P579.pairing,
    `SixBirdsQGGR.P579.cross, `SixBirdsQGGR.P579.pure, `SixBirdsQGGR.P579.overlapSq,
    `SixBirdsQGGR.P579.gap, `SixBirdsQGGR.P579.delta, `SixBirdsQGGR.P579.LegalEffect,
    `SixBirdsQGGR.P579.sector, `SixBirdsQGGR.P579.correctLeft, `SixBirdsQGGR.P579.correctRight,
    `SixBirdsQGGR.P579.success, `SixBirdsQGGR.P579.optimum, `SixBirdsQGGR.P579.minimumError,
    `SixBirdsQGGR.P579.optimalEffect]
  let thms : Array Name := #[`SixBirdsQGGR.P579.pairing_eq_inner,
    `SixBirdsQGGR.P579.normalized_nonzero, `SixBirdsQGGR.P579.normalized_empty_impossible,
    `SixBirdsQGGR.P579.pairing_self, `SixBirdsQGGR.P579.pairing_swap,
    `SixBirdsQGGR.P579.overlapSq_nonnegative, `SixBirdsQGGR.P579.overlapSq_eq_norm,
    `SixBirdsQGGR.P579.overlapSq_swap, `SixBirdsQGGR.P579.pairing_product,
    `SixBirdsQGGR.P579.cross_multiply, `SixBirdsQGGR.P579.trace_cross,
    `SixBirdsQGGR.P579.pure_positive, `SixBirdsQGGR.P579.pure_hermitian,
    `SixBirdsQGGR.P579.trace_pure, `SixBirdsQGGR.P579.pure_idempotent,
    `SixBirdsQGGR.P579.trace_pure_product, `SixBirdsQGGR.P579.pure_triple,
    `SixBirdsQGGR.P579.delta_hermitian, `SixBirdsQGGR.P579.trace_delta,
    `SixBirdsQGGR.P579.delta_swap, `SixBirdsQGGR.P579.delta_square_formula,
    `SixBirdsQGGR.P579.trace_delta_square, `SixBirdsQGGR.P579.delta_square_mul_left,
    `SixBirdsQGGR.P579.delta_square_mul_right, `SixBirdsQGGR.P579.delta_cubic,
    `SixBirdsQGGR.P579.overlapSq_le_one, `SixBirdsQGGR.P579.gap_nonnegative,
    `SixBirdsQGGR.P579.gap_square, `SixBirdsQGGR.P579.gap_le_one,
    `SixBirdsQGGR.P579.overlap_le_one, `SixBirdsQGGR.P579.gap_zero_delta,
    `SixBirdsQGGR.P579.trace_delta_mul_left, `SixBirdsQGGR.P579.trace_delta_mul_right,
    `SixBirdsQGGR.P579.positive_trace_pair, `SixBirdsQGGR.P579.hermitian_idempotent_positive,
    `SixBirdsQGGR.P579.hermitian_idempotent_legal, `SixBirdsQGGR.P579.half_identity_legal,
    `SixBirdsQGGR.P579.sector_hermitian, `SixBirdsQGGR.P579.sector_raw_square,
    `SixBirdsQGGR.P579.sector_idempotent, `SixBirdsQGGR.P579.sector_legal,
    `SixBirdsQGGR.P579.trace_sector, `SixBirdsQGGR.P579.sectors_difference,
    `SixBirdsQGGR.P579.sector_mul_delta, `SixBirdsQGGR.P579.effect_delta_bound,
    `SixBirdsQGGR.P579.sector_attains_delta, `SixBirdsQGGR.P579.trace_pair_real,
    `SixBirdsQGGR.P579.success_native_born, `SixBirdsQGGR.P579.correctLeft_mem_unit,
    `SixBirdsQGGR.P579.correctRight_mem_unit, `SixBirdsQGGR.P579.success_formula,
    `SixBirdsQGGR.P579.success_mem_unit, `SixBirdsQGGR.P579.success_le_optimum,
    `SixBirdsQGGR.P579.optimalEffect_legal, `SixBirdsQGGR.P579.optimalEffect_success,
    `SixBirdsQGGR.P579.sector_left_born, `SixBirdsQGGR.P579.sector_right_born,
    `SixBirdsQGGR.P579.optimalEffect_balanced, `SixBirdsQGGR.P579.pure_binary_optimality,
    `SixBirdsQGGR.P579.exists_balanced_attaining_POVM, `SixBirdsQGGR.P579.optimalEffect_per_target_errors,
    `SixBirdsQGGR.P579.inverted_overlap_bound, `SixBirdsQGGR.P579.exists_effect_overlap_bound,
    `SixBirdsQGGR.P579.perfect_discrimination_overlap_zero, `SixBirdsQGGR.P579.half_error_endpoint,
    `SixBirdsQGGR.P579.pairing_scaled_right, `SixBirdsQGGR.P579.pure_scaled,
    `SixBirdsQGGR.P579.phase_scaled_normalized, `SixBirdsQGGR.P579.phase_equal_gap_zero,
    `SixBirdsQGGR.P579.identical_gap_zero, `SixBirdsQGGR.P579.phase_equal_every_effect_half,
    `SixBirdsQGGR.P579.orthogonal_gap_one, `SixBirdsQGGR.P579.orthogonal_attainment,
    `SixBirdsQGGR.P579.identical_balanced_attainment, `SixBirdsQGGR.P579.unbalanced_average_control]
  unless defs.size == 15 && thms.size == 75 do throwError "P596 wrong literal inventory count"
  let env ← getEnv
  for (names, expected) in (#[(defs, "DEFINITION"), (thms, "THEOREM")] : Array (Array Name × String)) do
    for n in names do
      let some info := env.checked.get.find? n | throwError "P596 missing declaration {n}"
      let actual : String := match info with
        | .thmInfo _ => "THEOREM"
        | .defnInfo _ => "DEFINITION"
        | .inductInfo _ => "INDUCTIVE"
        | .ctorInfo _ => "CONSTRUCTOR"
        | .recInfo _ => "RECURSOR"
        | .opaqueInfo _ => "OPAQUE"
        | .axiomInfo _ => "AXIOM"
        | .quotInfo _ => "QUOTIENT"
      unless actual == expected do throwError "P596 wrong kind {n}: expected{expected}, actual{actual}"
      if info.isUnsafe || info.isPartial then throwError "P596 unsafe/partial declaration {n}"
      logInfo m!"P596_CHECKED_{expected} {n} : {info.type}"
  let roots := defs ++ thms
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P596 missing transitive reference {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P596 unexpected axiom {n}"
  logInfo m!"P596_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P596_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("theorems",toJson (75 : Nat)),
    ("definitions",toJson (15 : Nat)),("contracts",toJson (90 : Nat)),("contracted_roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

run_cmd Lean.logInfo "P596_AFTER_AUDIT"
