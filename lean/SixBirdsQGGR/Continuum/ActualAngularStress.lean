import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.ActualMasslessPairGeometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic

/-! P6628: source-only proof-script proposal. ROOT owns compilation and axioms.
The actual angular measure, source, pair kernels and Fourier amplitude are imported
unchanged. No moment, normalization or stress identity is an admission premise. -/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace InnerProductSpace ENNReal Pointwise

namespace SixBirdsQGGR.Continuum.P6628

abbrev Space := P6624.Space
abbrev Sphere := P6624.Sphere
abbrev Coord := P6614.Coord
abbrev Index := P6614.Index
private abbrev euclideanGroup : NormedAddCommGroup Space :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 3)))
attribute [local instance] euclideanGroup
-- Reducible aliases of the SAME pointwise ring and real module.
-- Private standard data, no new premise or proof credit.
private abbrev sphereFunctionRing : CommRing C(Sphere, ℝ) := inferInstance
attribute [local instance] sphereFunctionRing
private abbrev sphereFunctionModule : Module ℝ C(Sphere, ℝ) := inferInstance
attribute [local instance] sphereFunctionModule
private abbrev sphereFunctionMonoid : Monoid C(Sphere, ℝ) := inferInstance
attribute [local instance] sphereFunctionMonoid
private instance finiteSphere : IsFiniteMeasure P6624.angularMeasure := by
  unfold P6624.angularMeasure
  infer_instance

private def sphereHomeomorph (L : Space ≃ₗᵢ[ℝ] Space) : Sphere ≃ₜ Sphere where
  toFun n := ⟨L n, by simpa only [Metric.mem_sphere, dist_zero_right, L.norm_map] using n.property⟩
  invFun n := ⟨L.symm n, by simpa only [Metric.mem_sphere, dist_zero_right, L.symm.norm_map] using n.property⟩
  left_inv n := Subtype.ext (L.symm_apply_apply n)
  right_inv n := Subtype.ext (L.apply_symm_apply n)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The adapter is derived from actual ambient volume preservation and the
sector definition of `volume.toSphere`, rather than assumed sphere isotropy. -/
private theorem sphere_measurePreserving (L : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (sphereHomeomorph L) P6624.angularMeasure P6624.angularMeasure := by
  refine ⟨(sphereHomeomorph L).measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (sphereHomeomorph L).measurable hs]
  unfold P6624.angularMeasure
  rw [Measure.toSphere_apply' _ ((sphereHomeomorph L).measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hc : Ioo (0 : ℝ) 1 • (Subtype.val '' ((sphereHomeomorph L) ⁻¹' s)) =
      L ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, y, ⟨n, hn, rfl⟩, rfl⟩
      change L (r • (n : Space)) ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' s)
      rw [L.map_smul]
      exact ⟨r, hr, L n, ⟨sphereHomeomorph L n, hn, rfl⟩, rfl⟩
    · rintro ⟨r, hr, y, ⟨n, hn, rfl⟩, he⟩
      refine ⟨r, hr, (L.symm n : Space), ?_, ?_⟩
      · refine ⟨sphereHomeomorph L.symm n, ?_, rfl⟩
        change sphereHomeomorph L (sphereHomeomorph L.symm n) ∈ s
        have hi : sphereHomeomorph L (sphereHomeomorph L.symm n) = n := by
          apply Subtype.ext
          exact L.apply_symm_apply n
        rwa [hi]
      · apply L.injective
        simpa only [L.map_smul, L.apply_symm_apply] using he
  rw [hc]
  exact L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding _

private def X (i : Fin 3) : C(Sphere, ℝ) := ⟨fun n => (n : Space) i, by fun_prop⟩
private def pull (L : Space ≃ₗᵢ[ℝ] Space) (f : C(Sphere, ℝ)) : C(Sphere, ℝ) :=
  f.comp (sphereHomeomorph L : C(Sphere, Sphere))
private theorem sphere_integrable (f : C(Sphere, ℝ)) :
    Integrable f P6624.angularMeasure :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
private def J : C(Sphere, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ n, f n ∂P6624.angularMeasure
  map_add' f g := integral_add (sphere_integrable f) (sphere_integrable g)
  map_smul' a f := integral_smul a f

private theorem J_apply (f : C(Sphere, ℝ)) :
    J f = ∫ n, f n ∂P6624.angularMeasure := rfl
private theorem J_invariant (L : Space ≃ₗᵢ[ℝ] Space) (f : C(Sphere, ℝ)) :
    J (pull L f) = J f :=
  (sphere_measurePreserving L).integral_comp (sphereHomeomorph L).measurableEmbedding f
private theorem J_one : J 1 = 4 * Real.pi := by
  have hp : (0 : ℝ) ≤ 4 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  change (∫ _ : Sphere, (1 : ℝ) ∂P6624.angularMeasure) = _
  rw [integral_const, smul_eq_mul, mul_one]
  change (P6624.angularMeasure Set.univ).toReal = 4 * Real.pi
  rw [P6624.angularMeasure_univ, ENNReal.toReal_ofReal hp]

private def flip (i : Fin 3) : Space ≃ₗᵢ[ℝ] Space where
  toLinearEquiv :=
    { toFun := fun x => WithLp.toLp 2 (fun k => if k = i then -x k else x k)
      invFun := fun x => WithLp.toLp 2 (fun k => if k = i then -x k else x k)
      left_inv := by intro x; ext k; by_cases h : k = i <;> simp [h]
      right_inv := by intro x; ext k; by_cases h : k = i <;> simp [h]
      map_add' := by intro x y; ext k; by_cases h : k = i <;> simp [h] <;> ring
      map_smul' := by intro a x; ext k; by_cases h : k = i <;> simp [h] }
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp (config := {congrConsts := false}) only [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k = i <;> simp [h]

private def swap (i j : Fin 3) : Space ≃ₗᵢ[ℝ] Space where
  toLinearEquiv :=
    { toFun := fun x => WithLp.toLp 2 (fun k => if k = i then x j else if k = j then x i else x k)
      invFun := fun x => WithLp.toLp 2 (fun k => if k = i then x j else if k = j then x i else x k)
      left_inv := by intro x; ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
      right_inv := by intro x; ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
      map_add' := by
        intro x y; ext k
        change (if k = i then x j + y j else if k = j then x i + y i else x k + y k) =
          (if k = i then x j else if k = j then x i else x k) +
          (if k = i then y j else if k = j then y i else y k)
        split_ifs <;> rfl
      map_smul' := by
        intro a x; ext k
        change (if k = i then a*x j else if k = j then a*x i else a*x k) =
          a * (if k = i then x j else if k = j then x i else x k)
        split_ifs <;> rfl }
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    fin_cases i <;> fin_cases j <;>
      simp (config := {congrConsts := false}) [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] <;> ring

/-- A rational orthogonal involution: no trigonometric angle or radical
normalization is hidden in the fourth-moment construction. -/
private def mix (i j : Fin 3) (hij : i ≠ j) : Space ≃ₗᵢ[ℝ] Space where
  toLinearEquiv :=
    { toFun := fun x => WithLp.toLp 2 (fun k => if k = i then (3*x i+4*x j)/5
        else if k = j then (4*x i-3*x j)/5 else x k)
      invFun := fun x => WithLp.toLp 2 (fun k => if k = i then (3*x i+4*x j)/5
        else if k = j then (4*x i-3*x j)/5 else x k)
      left_inv := by
        intro x; ext k
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp_all (config := {congrConsts := false}) <;> ring
      right_inv := by
        intro x; ext k
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp_all (config := {congrConsts := false}) <;> ring
      map_add' := by
        intro x y; ext k
        change (if k = i then (3*(x i+y i)+4*(x j+y j))/5
          else if k = j then (4*(x i+y i)-3*(x j+y j))/5 else x k+y k) =
          (if k = i then (3*x i+4*x j)/5 else if k = j then (4*x i-3*x j)/5 else x k) +
          (if k = i then (3*y i+4*y j)/5 else if k = j then (4*y i-3*y j)/5 else y k)
        split_ifs <;> ring
      map_smul' := by
        intro a x; ext k
        change (if k = i then (3*(a*x i)+4*(a*x j))/5
          else if k = j then (4*(a*x i)-3*(a*x j))/5 else a*x k) =
          a*(if k = i then (3*x i+4*x j)/5 else if k = j then (4*x i-3*x j)/5 else x k)
        split_ifs <;> ring }
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals
      simp (config := {congrConsts := false}) [EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] <;> ring

private theorem flip_apply (i k : Fin 3) (x : Space) :
    flip i x k = if k = i then -x k else x k := rfl
private theorem swap_apply (i j k : Fin 3) (x : Space) :
    swap i j x k = if k = i then x j else if k = j then x i else x k := rfl
private theorem mix_apply (i j k : Fin 3) (hij : i ≠ j) (x : Space) :
    mix i j hij x k = if k = i then (3*x i+4*x j)/5
      else if k = j then (4*x i-3*x j)/5 else x k := rfl

private theorem diagonal_equal (i j : Fin 3) (k : ℕ) : J (X i ^ k) = J (X j ^ k) := by
  have hp : pull (swap i j) (X i ^ k) = X j ^ k := by
    ext n
    change (swap i j (n : Space) i)^k = ((n : Space) j)^k
    rw [swap_apply]
    simp
  simpa only [hp] using (J_invariant (swap i j) (X i ^ k)).symm

private theorem J_odd (L : Space ≃ₗᵢ[ℝ] Space) (f : C(Sphere, ℝ))
    (h : pull L f = -f) : J f = 0 := by
  have hi := J_invariant L f
  rw [h, map_neg] at hi
  linarith

private theorem odd31 (i j : Fin 3) (hij : i ≠ j) : J (X i ^ 3 * X j) = 0 := by
  apply J_odd (flip i)
  ext n
  change (flip i (n : Space) i)^3 * flip i (n : Space) j = -(((n : Space) i)^3 * (n : Space) j)
  simp [flip_apply, hij, Ne.symm hij] <;> ring
private theorem odd13 (i j : Fin 3) (hij : i ≠ j) : J (X i * X j ^ 3) = 0 := by
  have h : X i * X j ^ 3 = X j ^ 3 * X i := by ring
  rw [h, odd31 j i (Ne.symm hij)]

private theorem sphere_sum_squares : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 = 1 := by
  ext n
  have hn : ‖(n : Space)‖ = 1 := by simpa using n.property
  have h := EuclideanSpace.norm_sq_eq (n : Space)
  simp (config := {congrConsts := false}) [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] at h
  change ((n : Space) 0)^2 + ((n : Space) 1)^2 + ((n : Space) 2)^2 = 1
  nlinarith [h]

private theorem diagonal_second (i : Fin 3) : J (X i ^ 2) = 4 * Real.pi / 3 := by
  have h := congrArg J sphere_sum_squares
  simp only [map_add, J_one] at h
  have h0 := diagonal_equal 0 i 2
  have h1 := diagonal_equal 1 i 2
  have h2 := diagonal_equal 2 i 2
  linarith

private theorem fourth_ratio (i j : Fin 3) (hij : i ≠ j) :
    J (X i ^ 4) = 3 * J (X i ^ 2 * X j ^ 2) := by
  have hp : pull (mix i j hij) (X i ^ 4) =
      ((81 : ℝ)/625) • X i ^ 4 + ((432 : ℝ)/625) • (X i ^ 3 * X j) +
      ((864 : ℝ)/625) • (X i ^ 2 * X j ^ 2) +
      ((768 : ℝ)/625) • (X i * X j ^ 3) + ((256 : ℝ)/625) • X j ^ 4 := by
    ext n
    change (mix i j hij (n : Space) i)^4 = _
    simp (config := {congrConsts := false}) [mix_apply, X]
    ring
  have h := J_invariant (mix i j hij) (X i ^ 4)
  rw [hp] at h
  simp only [map_add, map_smul, smul_eq_mul, odd31 i j hij, odd13 i j hij,
    mul_zero, add_zero, zero_add] at h
  have hd := diagonal_equal j i 4
  linarith

private theorem diagonal_fourth (i : Fin 3) : J (X i ^ 4) = 4 * Real.pi / 5 := by
  have hp : X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 +
      (2 : ℝ) • (X 0 ^ 2 * X 1 ^ 2) + (2 : ℝ) • (X 0 ^ 2 * X 2 ^ 2) +
      (2 : ℝ) • (X 1 ^ 2 * X 2 ^ 2) = 1 := by
    calc
      _ = (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2)^2 := by
        ext n
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply,
          ContinuousMap.mul_apply, ContinuousMap.pow_apply, smul_eq_mul]
        ring
      _ = 1 := by rw [sphere_sum_squares]; simp
  have h := congrArg J hp
  simp only [map_add, map_smul, smul_eq_mul, J_one] at h
  have h0 := diagonal_equal 0 i 4
  have h1 := diagonal_equal 1 i 4
  have h2 := diagonal_equal 2 i 4
  have h01 := fourth_ratio 0 1 (by decide)
  have h02 := fourth_ratio 0 2 (by decide)
  have h12 := fourth_ratio 1 2 (by decide)
  linarith

private theorem fourth_squares (i j : Fin 3) :
    J (X i ^ 2 * X j ^ 2) = if i = j then 4*Real.pi/5 else 4*Real.pi/15 := by
  by_cases h : i = j
  · subst j
    have hp : X i ^ 2 * X i ^ 2 = X i ^ 4 := by ring
    rw [hp, diagonal_fourth]
    simp
  · rw [if_neg h]
    have hr := fourth_ratio i j h
    rw [diagonal_fourth] at hr
    linarith

theorem sphere_second_moment (i j : Fin 3) :
    (∫ n : Sphere, (n : Space) i * (n : Space) j ∂P6624.angularMeasure) =
      if i = j then 4*Real.pi/3 else 0 := by
  by_cases h : i = j
  · subst j
    simpa [J, X, pow_two] using diagonal_second i
  · rw [if_neg h]
    change J (X i * X j) = 0
    apply J_odd (flip i)
    ext n
    change flip i (n : Space) i * flip i (n : Space) j = -((n : Space) i * (n : Space) j)
    simp [flip_apply, h, Ne.symm h]

theorem sphere_fourth_square_moment (i j : Fin 3) :
    (∫ n : Sphere, (n : Space) i ^ 2 * (n : Space) j ^ 2 ∂P6624.angularMeasure) =
      if i = j then 4*Real.pi/5 else 4*Real.pi/15 := fourth_squares i j

private def Q : C(Sphere, ℝ) := -X 0 ^ 2 - X 1 ^ 2 + (2 : ℝ) • X 2 ^ 2
private def Y : C(Sphere, ℝ) := (P6614.harmonicNormalization)⁻¹ • Q
private theorem Y_apply (n : Sphere) : Y n = P6624.angularY (n : Space) := by
  change P6614.harmonicNormalization⁻¹ *
      (-((n : Space) 0)^2 - ((n : Space) 1)^2 + 2*((n : Space) 2)^2) =
    (-((n : Space) 0)^2 - ((n : Space) 1)^2 + 2*((n : Space) 2)^2) /
      P6614.harmonicNormalization
  ring

private theorem harmonic_pos : 0 < P6614.harmonicNormalization := by
  exact Real.sqrt_pos.mpr (by positivity)
private theorem harmonic_sq : P6614.harmonicNormalization ^ 2 = 16*Real.pi/5 :=
  Real.sq_sqrt (by positivity)

private theorem J_Y : J Y = 0 := by
  simp only [Y, Q, map_smul, map_add, map_sub, map_neg, diagonal_second, smul_eq_mul]
  ring

private theorem J_Y_sq : J (Y ^ 2) = 1 := by
  have hp : Y ^ 2 = (P6614.harmonicNormalization⁻¹)^2 •
      (X 0 ^ 4 + X 1 ^ 4 + (4 : ℝ) • X 2 ^ 4 +
        (2 : ℝ) • (X 0 ^ 2 * X 1 ^ 2) -
        (4 : ℝ) • (X 0 ^ 2 * X 2 ^ 2) - (4 : ℝ) • (X 1 ^ 2 * X 2 ^ 2)) := by
    ext n
    simp only [Y, Q, ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.neg_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply, smul_eq_mul]
    ring
  rw [hp]
  simp only [map_smul, map_add, map_sub, diagonal_fourth, fourth_squares, smul_eq_mul]
  norm_num [Fin.ext_iff]
  field_simp [harmonic_pos.ne']
  nlinarith [harmonic_sq]

private theorem pull_flip_Y (i : Fin 3) : pull (flip i) Y = Y := by
  ext n
  change Y (sphereHomeomorph (flip i) n) = Y n
  rw [Y_apply, Y_apply]
  change P6624.angularY (flip i (n : Space)) = P6624.angularY (n : Space)
  delta P6624.angularY
  fin_cases i <;> simp [flip_apply]

private theorem J_Y_nn (i j : Fin 3) :
    J (Y * X i * X j) =
      if i = j then (8*Real.pi/(15*P6614.harmonicNormalization))*P6614.quadrupoleWeight i else 0 := by
  by_cases h : i = j
  · subst j
    have hp : Y * X i * X i = P6614.harmonicNormalization⁻¹ •
        (-(X 0 ^ 2 * X i ^ 2) - X 1 ^ 2 * X i ^ 2 +
          (2 : ℝ) • (X 2 ^ 2 * X i ^ 2)) := by
      ext n
      simp only [Y, Q, ContinuousMap.smul_apply, ContinuousMap.add_apply,
        ContinuousMap.sub_apply, ContinuousMap.neg_apply, ContinuousMap.mul_apply,
        ContinuousMap.pow_apply, smul_eq_mul]
      ring
    rw [hp]
    simp only [map_smul, map_add, map_sub, map_neg, fourth_squares, smul_eq_mul, if_pos rfl]
    fin_cases i <;> norm_num [P6614.quadrupoleWeight, Fin.ext_iff] <;> field_simp <;> ring
  · rw [if_neg h]
    apply J_odd (flip i)
    calc
      pull (flip i) (Y * X i * X j) =
          pull (flip i) Y * pull (flip i) (X i) * pull (flip i) (X j) := by rfl
      _ = -(Y * X i * X j) := by
        rw [pull_flip_Y]
        ext n
        change Y n * flip i (n : Space) i * flip i (n : Space) j = - (Y n * (n : Space) i * (n : Space) j)
        simp [flip_apply, h, Ne.symm h]

theorem quadrupole_mean : (∫ n : Sphere, P6624.angularY (n : Space) ∂P6624.angularMeasure) = 0 := by
  simpa only [J_apply, Y_apply] using J_Y
theorem quadrupole_norm : (∫ n : Sphere, P6624.angularY (n : Space)^2 ∂P6624.angularMeasure) = 1 := by
  simpa only [J_apply, ContinuousMap.pow_apply, Y_apply] using J_Y_sq
theorem quadrupole_second_moment (i j : Fin 3) :
    (∫ n : Sphere, P6624.angularY (n : Space) * (n : Space) i * (n : Space) j ∂P6624.angularMeasure) =
      if i = j then (8*Real.pi/(15*P6614.harmonicNormalization))*P6614.quadrupoleWeight i else 0 := by
  simpa only [J_apply, ContinuousMap.mul_apply, X, Y_apply] using J_Y_nn i j

private theorem chi_square_integrable (s : P6614.SpinTwoSource) :
    Integrable (fun P => s.chi P ^ 2) (volume : Measure Coord) := by
  have hc : HasCompactSupport (fun P => s.chi P ^ 2) := by
    simpa only [pow_two, Pi.mul_apply] using s.compact.mul_right (f' := s.chi)
  exact (s.smooth.continuous.pow 2).integrable_of_hasCompactSupport hc

theorem source_square_integral_pos (s : P6614.SpinTwoSource) :
    0 < ∫ P : Coord, s.chi P ^ 2 := by
  obtain ⟨P, hP⟩ := s.nonzero
  exact integral_pos_of_integrable_nonneg_nonzero (s.smooth.continuous.pow 2)
    (chi_square_integrable s) (fun Q => sq_nonneg (s.chi Q)) (pow_ne_zero 2 hP)

theorem source_normalization_denominator_pos (s : P6614.SpinTwoSource) :
    0 < P6614.phaseSpaceConstant * ∫ P : Coord, s.chi P ^ 2 := by
  have hc : 0 < P6614.phaseSpaceConstant := by unfold P6614.phaseSpaceConstant; positivity
  exact mul_pos hc (source_square_integral_pos s)

private theorem source_normalization_sq (s : P6614.SpinTwoSource) :
    P6614.sourceNormalization s ^ 2 *
      (P6614.phaseSpaceConstant * ∫ P : Coord, s.chi P ^ 2) = 1 := by
  have h := source_normalization_denominator_pos s
  unfold P6614.sourceNormalization
  rw [one_div_pow, Real.sq_sqrt h.le]
  simpa only [one_div] using inv_mul_cancel₀ h.ne'

private theorem spatial_square (P : Coord) :
    ‖P6624.spatial P‖ ^ 2 = ∑ j : Fin 3, P (some j)^2 := by
  simp (config := {congrConsts := false}) [P6624.spatial, EuclideanSpace.norm_sq_eq]
private theorem mass_positive {P : Coord} (hP : P ∈ P6624.future) : 0 < P6614.mass P :=
  Real.sqrt_pos.mpr ((P6624.coordinate_futureTimelike P).mp hP).2
private theorem mass_square {P : Coord} (hP : P ∈ P6624.future) :
    P6614.mass P ^ 2 = P6614.waveDenominator P :=
  Real.sq_sqrt ((P6624.coordinate_futureTimelike P).mp hP).2.le
private theorem spatial_mass (P : Coord) :
    Real.sqrt (P none ^ 2 - ‖P6624.spatial P‖ ^ 2) = P6614.mass P := by
  rw [spatial_square]
  rfl
private theorem radius_mass (P : Coord) :
    P6624.inverseRadius (P6624.spatial P) (P none) = P6614.mass P / 2 := by
  unfold P6624.inverseRadius
  rw [spatial_mass]

private def lowerTotal (P : Coord) (mu : Index) : ℝ := P6614.sign mu * P mu
private def linearBoost (P : Coord) (mu : Index) : C(Sphere, ℝ) :=
  ∑ a : Fin 3, P6614.boostColumn P a mu • X a

private theorem boosted_first_energy {P : Coord} (hP : P ∈ P6624.future) (n : Sphere) :
    ‖P6624.boostedMomentum (P6624.spatial P) (P none) n‖ =
      (P none + ⟪P6624.spatial P, (n : Space)⟫_ℝ) / 2 := by
  have hr := P6624.inverseRadius_pos (P6624.spatial P) hP
  have hn : ‖(n : Space)‖ = 1 := by simpa using n.property
  have hz : P6624.inverseRadius (P6624.spatial P) (P none) • (n : Space) ∈ P6624.punctured := by
    change _ ≠ 0
    exact smul_ne_zero hr.ne' (by intro h; simpa [h] using hn)
  unfold P6624.boostedMomentum
  rw [P6624.firstMomentum_norm (P6624.spatial P) hz]
  unfold P6624.firstEnergy
  have he : P6624.energy (P6624.spatial P)
      (P6624.inverseRadius (P6624.spatial P) (P none) • (n : Space)) = P none := by
    simpa (config := {congrConsts := false}) [P6624.energy, P6624.radialEnergy,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn] using
        P6624.radialEnergy_inverse (P6624.spatial P) hP
  rw [he]
  simp (config := {congrConsts := false}) [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    hn, real_inner_smul_right, hr.ne']

private theorem boosted_lower_first {P : Coord} (hP : P ∈ P6624.future)
    (n : Sphere) (mu : Index) :
    P6624.lowerMomentum (P6624.boostedPair (P,n)).1 mu =
      lowerTotal P mu / 2 + (P6614.mass P / 2) * linearBoost P mu n := by
  have hm := mass_positive hP
  have ht := ((P6624.coordinate_futureTimelike P).mp hP).1
  have hd : P none + P6614.mass P ≠ 0 := (add_pos ht hm).ne'
  cases mu with
  | none =>
    rw [show P6624.lowerMomentum (P6624.boostedPair (P,n)).1 none =
      -‖P6624.boostedMomentum (P6624.spatial P) (P none) n‖ by rfl]
    rw [boosted_first_energy hP n]
    simp (config := {congrConsts := false}) [lowerTotal, P6614.sign, linearBoost,
      X, P6614.boostColumn, PiLp.inner_apply, P6624.spatial, Fin.sum_univ_succ,
      RCLike.inner_apply, conj_trivial]
    field_simp [hm.ne'] <;> ring
  | some j =>
    change P6624.boostedMomentum (P6624.spatial P) (P none) n j = _
    rw [P6624.boostedMomentum_formula (P6624.spatial P) hP n, spatial_mass]
    fin_cases j <;>
      simp (config := {congrConsts := false}) [lowerTotal, P6614.sign, linearBoost, X,
        P6614.boostColumn, P6624.spatial, PiLp.inner_apply, Fin.sum_univ_succ] <;>
      field_simp [hm.ne', hd] <;> ring

private theorem boosted_lower_sum {P : Coord} (hP : P ∈ P6624.future)
    (n : Sphere) (mu : Index) :
    P6624.lowerMomentum (P6624.boostedPair (P,n)).1 mu +
      P6624.lowerMomentum (P6624.boostedPair (P,n)).2 mu = lowerTotal P mu := by
  have h := congrFun (P6624.totalMomentum_boostedPair hP n) mu
  cases mu with
  | none =>
    change ‖(P6624.boostedPair (P,n)).1‖ + ‖(P6624.boostedPair (P,n)).2‖ = P none at h
    change -‖(P6624.boostedPair (P,n)).1‖ + -‖(P6624.boostedPair (P,n)).2‖ = (-1 : ℝ)*P none
    linarith
  | some j =>
    change (P6624.boostedPair (P,n)).1 j + (P6624.boostedPair (P,n)).2 j = P (some j) at h
    change (P6624.boostedPair (P,n)).1 j + (P6624.boostedPair (P,n)).2 j = (1 : ℝ)*P (some j)
    simpa only [one_mul] using h

private theorem boosted_lower_second {P : Coord} (hP : P ∈ P6624.future)
    (n : Sphere) (mu : Index) :
    P6624.lowerMomentum (P6624.boostedPair (P,n)).2 mu =
      lowerTotal P mu / 2 - (P6614.mass P / 2) * linearBoost P mu n := by
  have h := boosted_lower_sum hP n mu
  rw [boosted_lower_first hP n mu] at h
  linarith

private theorem boosted_massless_inner {P : Coord} (hP : P ∈ P6624.future) (n : Sphere) :
    P6624.masslessInner (P6624.boostedPair (P,n)).1 (P6624.boostedPair (P,n)).2 =
      -P6614.waveDenominator P / 2 := by
  let k := (P6624.boostedPair (P,n)).1
  let p := (P6624.boostedPair (P,n)).2
  have hk : k+p = P6624.spatial P := by simp [k,p,P6624.boostedPair]
  have he : ‖k‖+‖p‖ = P none := P6624.boostedMomentum_totalEnergy (P6624.spatial P) hP n
  have hn := norm_add_sq_real k p
  rw [hk, spatial_square] at hn
  change -‖k‖ * ‖p‖ + ⟪k,p⟫_ℝ = -P6614.waveDenominator P/2
  unfold P6614.waveDenominator
  have he2 := congrArg (fun t : ℝ => t^2) he
  nlinarith [he2]

private def bracketPolynomial (P : Coord) (mu nu : Index) : C(Sphere, ℝ) :=
  (P6614.waveDenominator P / 4) • (linearBoost P mu * linearBoost P nu) +
    ContinuousMap.const Sphere (-lowerTotal P mu * lowerTotal P nu / 4 -
      (if mu = nu then P6614.sign mu else 0) * P6614.waveDenominator P / 4)

private theorem bracketPolynomial_apply {P : Coord} (hP : P ∈ P6624.future)
    (n : Sphere) (mu nu : Index) :
    bracketPolynomial P mu nu n = P6624.canonicalStressBracket (P6624.boostedPair (P,n)) mu nu := by
  unfold P6624.canonicalStressBracket
  rw [boosted_lower_first hP n mu, boosted_lower_first hP n nu,
    boosted_lower_second hP n mu, boosted_lower_second hP n nu, boosted_massless_inner hP n]
  simp only [bracketPolynomial, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.mul_apply, ContinuousMap.const_apply, smul_eq_mul]
  linear_combination -(linearBoost P mu n * linearBoost P nu n / 4) * (mass_square hP)

private theorem J_Y_boost (P : Coord) (mu nu : Index) :
    J (Y * linearBoost P mu * linearBoost P nu) =
      (8*Real.pi/(15*P6614.harmonicNormalization))*P6614.boostedQuadrupole P mu nu := by
  have hp : Y * linearBoost P mu * linearBoost P nu =
      ∑ a : Fin 3, ∑ b : Fin 3,
        (P6614.boostColumn P a mu * P6614.boostColumn P b nu) • (Y * X a * X b) := by
    ext n
    simp (config := {congrConsts := false}) [linearBoost, Fin.sum_univ_succ]
    ring
  rw [hp]
  simp only [map_sum, map_smul, smul_eq_mul, J_Y_nn, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold P6614.boostedQuadrupole
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem actual_angular_stress (P : Coord) (hP : P ∈ P6624.future) (mu nu : Index) :
    (∫ n : Sphere, P6624.angularY (n : Space) *
      P6624.canonicalStressBracket (P6624.boostedPair (P,n)) mu nu ∂P6624.angularMeasure) =
      (P6614.waveDenominator P/4) * (8*Real.pi/(15*P6614.harmonicNormalization)) *
        P6614.boostedQuadrupole P mu nu := by
  simp_rw [← Y_apply]
  have hp : Y * bracketPolynomial P mu nu =
      (P6614.waveDenominator P/4) • (Y * linearBoost P mu * linearBoost P nu) +
      (-lowerTotal P mu * lowerTotal P nu/4 -
        (if mu = nu then P6614.sign mu else 0)*P6614.waveDenominator P/4) • Y := by
    ext n
    simp only [bracketPolynomial, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.mul_apply, ContinuousMap.const_apply, smul_eq_mul]
    ring
  calc
    _ = J (Y * bracketPolynomial P mu nu) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun n => by
        change Y n * P6624.canonicalStressBracket (P6624.boostedPair (P,n)) mu nu =
          Y n * bracketPolynomial P mu nu n
        rw [bracketPolynomial_apply hP n mu nu])
    _ = _ := by rw [hp]; simp only [map_add, map_smul, smul_eq_mul, J_Y_boost, J_Y, mul_zero, add_zero]; ring

/-- The scalar kernel vanishes; every improvement coefficient depends only on P.
This is an angular integral statement, not a Fock or operator realization. -/
theorem scalar_improvement_channel_zero (P x : Coord) (C : ℝ) :
    (∫ n : Sphere, ((P6624.angularY (n : Space)*C : ℝ) : ℂ)*P6614.physicalPhase P x
      ∂P6624.angularMeasure) = 0 := by
  rw [integral_mul_const, integral_complex_ofReal, integral_mul_const, quadrupole_mean]
  simp

theorem improvement_angular_zero (P x : Coord) (mu nu : Index) :
    (∫ n : Sphere, ((P6624.angularY (n : Space) *
      (((if mu = nu then P6614.sign mu else 0)*P6614.waveDenominator P +
        lowerTotal P mu * lowerTotal P nu)/6) : ℝ) : ℂ)*P6614.physicalPhase P x
      ∂P6624.angularMeasure) = 0 := scalar_improvement_channel_zero P x _

private theorem future_measurable : MeasurableSet P6624.future :=
  (isOpen_lt (by unfold P6624.spatial; fun_prop) (continuous_apply none)).measurableSet
private theorem ae_future : ∀ᵐ v ∂P6624.momentumAngularMeasure, v.1 ∈ P6624.future := by
  unfold P6624.momentumAngularMeasure
  apply (Measure.ae_prod_iff_ae_ae (future_measurable.preimage measurable_fst)).mpr
  filter_upwards [ae_restrict_mem future_measurable] with P hP
  exact Filter.Eventually.of_forall (fun _ => hP)

private theorem chi_square_future (s : P6614.SpinTwoSource) :
    (∫ P in P6624.future, s.chi P ^ 2) = ∫ P, s.chi P ^ 2 := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro P hP
  have hz : s.chi P = 0 := by
    by_contra hc
    exact hP (P6624.same_source_support_future s (subset_tsupport s.chi hc))
  rw [hz]
  simp

private def normFiber (s : P6614.SpinTwoSource) (v : Coord × Sphere) : ℝ :=
  (P6614.sourceNormalization s ^ 2 * s.chi v.1 ^ 2) * Y v.2 ^ 2
private theorem normFiber_integrable (s : P6614.SpinTwoSource) :
    Integrable (normFiber s) P6624.momentumAngularMeasure :=
  ((chi_square_integrable s).integrableOn.const_mul (P6614.sourceNormalization s ^ 2)).mul_prod
    (sphere_integrable (Y ^ 2))
private theorem norm_pullback_ae (s : P6614.SpinTwoSource) :
    (fun v => P6624.normKernel s (P6624.boostedPair v)) =ᵐ[P6624.momentumAngularMeasure] normFiber s := by
  filter_upwards [ae_future] with v hv
  rw [P6624.normKernel_boostedPair s hv v.2]
  simp only [normFiber, Y_apply]

private theorem total_measurable : Measurable P6624.totalMomentum := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | none =>
    change Measurable (fun u : Space × Space => ‖u.1‖ + ‖u.2‖)
    fun_prop
  | some j =>
    change Measurable (fun u : Space × Space => u.1 j + u.2 j)
    fun_prop

private theorem pairSource_measurable (s : P6614.SpinTwoSource) : Measurable (P6624.pairSource s) := by
  have hchi := s.smooth.continuous.measurable.comp total_measurable
  unfold P6624.pairSource
  apply Measurable.mul (measurable_const.mul hchi)
  delta P6624.angularY
  unfold P6624.relativeDirection P6624.inverseMomentum P6624.pairDiscriminant
  fun_prop
private theorem boost_measurable : Measurable P6624.boostedPair := by
  unfold P6624.boostedPair P6624.boostedMomentum P6624.firstMomentum P6624.coefficient
    P6624.energy P6624.inverseRadius P6624.spatial
  fun_prop

private theorem unrestricted_integrable {F : Type*} [NormedAddCommGroup F]
    (g : Space × Space → F) (hz : ∀ u, u ∉ P6624.timelikePairs → g u = 0)
    (hi : Integrable g P6624.physicalPairMeasure) :
    Integrable g (P6624.massShellMeasure.prod P6624.massShellMeasure) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := P6624.timelikePairs) ?_).mp hi
  intro u hu
  by_contra h
  exact hu (hz u h)

theorem actual_pair_norm_integrable (s : P6614.SpinTwoSource) :
    Integrable (P6624.normKernel s) (P6624.massShellMeasure.prod P6624.massShellMeasure) := by
  have hm : StronglyMeasurable (P6624.normKernel s) :=
    ((pairSource_measurable s).pow_const 2).stronglyMeasurable
  have hp : Integrable (fun v => P6624.normKernel s (P6624.boostedPair v))
      P6624.momentumAngularMeasure :=
    (normFiber_integrable s).congr (norm_pullback_ae s).symm
  apply unrestricted_integrable _ _ ((P6624.actual_massless_pair_integrable_iff _ hm).mpr hp)
  intro u hu
  simp [P6624.normKernel, P6624.pairSource, P6624.same_source_zero_off_timelike s hu]

/-- Every original chi, with the SAME independently earned normalizer. -/
theorem actual_pair_norm_one (s : P6614.SpinTwoSource) :
    (∫ u, P6624.normKernel s u ∂P6624.massShellMeasure.prod P6624.massShellMeasure) = 1 := by
  rw [P6624.same_source_norm_kernel s, integral_congr_ae (norm_pullback_ae s)]
  change P6614.phaseSpaceConstant *
    (∫ v : Coord × Sphere, (P6614.sourceNormalization s ^ 2 * s.chi v.1 ^ 2) * Y v.2 ^ 2
      ∂((volume : Measure Coord).restrict P6624.future).prod P6624.angularMeasure) = 1
  rw [integral_prod_mul (fun P : Coord => P6614.sourceNormalization s ^ 2 * s.chi P ^ 2)
    (fun n : Sphere => Y n ^ 2), integral_const_mul]
  have hy : (∫ n : Sphere, Y n ^ 2 ∂P6624.angularMeasure) = 1 := J_Y_sq
  rw [hy, mul_one, chi_square_future]
  have hn := source_normalization_sq s
  nlinarith [hn]

private theorem mass_continuous : Continuous P6614.mass := by
  unfold P6614.mass P6614.waveDenominator
  fun_prop
private theorem column_continuous (a : Fin 3) (mu : Index) :
    ContinuousOn (fun P => P6614.boostColumn P a mu) P6624.future := by
  cases mu with
  | none =>
    exact (continuous_apply (some a)).continuousOn.neg.div mass_continuous.continuousOn
      (fun P hP => (mass_positive hP).ne')
  | some j =>
    exact continuousOn_const.add
      (((continuous_apply (some j)).continuousOn.mul (continuous_apply (some a)).continuousOn).div
        (mass_continuous.continuousOn.mul
          ((continuous_apply none).continuousOn.add mass_continuous.continuousOn))
        (fun P hP => (mul_pos (mass_positive hP)
          (add_pos ((P6624.coordinate_futureTimelike P).mp hP).1 (mass_positive hP))).ne'))
private theorem phase_continuous (x : Coord) : Continuous (fun P => P6614.physicalPhase P x) := by
  unfold P6614.physicalPhase
  fun_prop

private def stressFiber (s : P6614.SpinTwoSource) (x : Coord) (mu nu : Index)
    (v : Coord × Sphere) : ℂ :=
  ((P6614.sourceNormalization s * s.chi v.1 * Y v.2 * bracketPolynomial v.1 mu nu v.2 : ℝ) : ℂ) *
    P6614.physicalPhase v.1 x

private theorem stressFiber_continuousOn (s : P6614.SpinTwoSource) (x : Coord) (mu nu : Index) :
    ContinuousOn (stressFiber s x mu nu) (tsupport s.chi ×ˢ (univ : Set Sphere)) := by
  let K := tsupport s.chi ×ˢ (univ : Set Sphere)
  have hcol (a : Fin 3) (b : Index) :
      ContinuousOn (fun v : Coord × Sphere => P6614.boostColumn v.1 a b) K :=
    (column_continuous a b).comp continuous_fst.continuousOn
      (fun v hv => P6624.same_source_support_future s hv.1)
  have hlin (b : Index) : ContinuousOn (fun v : Coord × Sphere => linearBoost v.1 b v.2) K := by
    simp only [linearBoost, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    apply continuousOn_finset_sum
    intro a _
    exact (hcol a b).mul (((X a).continuous.comp continuous_snd).continuousOn)
  have hbr : ContinuousOn (fun v : Coord × Sphere => bracketPolynomial v.1 mu nu v.2) K := by
    simp only [bracketPolynomial, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_eq_mul]
    have hD : Continuous (fun v : Coord × Sphere => P6614.waveDenominator v.1) := by
      unfold P6614.waveDenominator
      fun_prop
    have ht (b : Index) : Continuous (fun v : Coord × Sphere => lowerTotal v.1 b) := by
      unfold lowerTotal
      fun_prop
    exact ((hD.continuousOn.div_const 4).mul ((hlin mu).mul (hlin nu))).add
      ((((ht mu).continuousOn.neg.mul (ht nu).continuousOn).div_const 4).sub
        ((continuousOn_const.mul hD.continuousOn).div_const 4))
  unfold stressFiber
  exact (Complex.continuous_ofReal.comp_continuousOn
    (((continuousOn_const.mul (s.smooth.continuous.comp continuous_fst).continuousOn).mul
      (Y.continuous.comp continuous_snd).continuousOn).mul hbr)).mul
    ((phase_continuous x).comp continuous_fst).continuousOn

private theorem stressFiber_integrable_full (s : P6614.SpinTwoSource) (x : Coord) (mu nu : Index) :
    Integrable (stressFiber s x mu nu) ((volume : Measure Coord).prod P6624.angularMeasure) := by
  have hs : Function.support (stressFiber s x mu nu) ⊆ tsupport s.chi ×ˢ (univ : Set Sphere) := by
    intro v hv
    refine ⟨?_, trivial⟩
    by_contra hc
    exact hv (by simp [stressFiber, image_eq_zero_of_notMem_tsupport hc])
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  exact (stressFiber_continuousOn s x mu nu).integrableOn_compact (s.compact.prod isCompact_univ)

private theorem stressFiber_integrable (s : P6614.SpinTwoSource) (x : Coord) (mu nu : Index) :
    Integrable (stressFiber s x mu nu) P6624.momentumAngularMeasure := by
  unfold P6624.momentumAngularMeasure
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (stressFiber_integrable_full s x mu nu).integrableOn

private theorem stress_pullback_ae (s : P6614.SpinTwoSource) (x : Coord) (mu nu : Index) :
    (fun v => P6624.stressKernel s x mu nu (P6624.boostedPair v)) =ᵐ[P6624.momentumAngularMeasure]
      stressFiber s x mu nu := by
  filter_upwards [ae_future] with v hv
  rw [P6624.stressKernel_boostedPair s x mu nu hv v.2]
  simp only [stressFiber, Y_apply, bracketPolynomial_apply hv v.2 mu nu]

private theorem stress_kernel_measurable (s : P6614.SpinTwoSource) (x : Coord) (mu nu : Index) :
    StronglyMeasurable (P6624.stressKernel s x mu nu) := by
  have hb : Measurable (fun u : Space × Space => P6624.canonicalStressBracket u mu nu) := by
    cases mu <;> cases nu <;>
      delta P6624.canonicalStressBracket P6624.lowerMomentum P6624.masslessInner <;> fun_prop
  exact (((Complex.continuous_ofReal.measurable.comp ((pairSource_measurable s).mul hb)).mul
    ((phase_continuous x).measurable.comp total_measurable))).stronglyMeasurable

theorem actual_pair_stress_integrable (s : P6614.SpinTwoSource) (x : Coord) (mu nu : Index) :
    Integrable (P6624.stressKernel s x mu nu)
      (P6624.massShellMeasure.prod P6624.massShellMeasure) := by
  have hp : Integrable (fun v => P6624.stressKernel s x mu nu (P6624.boostedPair v))
      P6624.momentumAngularMeasure :=
    (stressFiber_integrable s x mu nu).congr (stress_pullback_ae s x mu nu).symm
  apply unrestricted_integrable _ _ ((P6624.actual_massless_pair_integrable_iff _
    (stress_kernel_measurable s x mu nu)).mpr hp)
  intro u hu
  simp [P6624.stressKernel, P6624.pairSource, P6624.same_source_zero_off_timelike s hu]

private theorem stressFiber_sphere (s : P6614.SpinTwoSource) (x : Coord)
    {P : Coord} (hP : P ∈ P6624.future) (mu nu : Index) :
    P6614.phaseSpaceConstant • (∫ n : Sphere, stressFiber s x mu nu (P,n) ∂P6624.angularMeasure) =
      P6614.physicalPhase P x * (P6614.stressAmplitude s P mu nu : ℂ) := by
  have hp : (∫ n : Sphere, stressFiber s x mu nu (P,n) ∂P6624.angularMeasure) =
      ((P6614.sourceNormalization s * s.chi P *
        J (Y * bracketPolynomial P mu nu) : ℝ) : ℂ) * P6614.physicalPhase P x := by
    change (∫ n : Sphere, ((P6614.sourceNormalization s * s.chi P * Y n *
      bracketPolynomial P mu nu n : ℝ) : ℂ) * P6614.physicalPhase P x ∂P6624.angularMeasure) = _
    rw [integral_mul_const, integral_complex_ofReal]
    congr 2
    change (∫ n : Sphere, P6614.sourceNormalization s * s.chi P * Y n *
      bracketPolynomial P mu nu n ∂P6624.angularMeasure) =
      (P6614.sourceNormalization s * s.chi P) *
        (∫ n : Sphere, Y n * bracketPolynomial P mu nu n ∂P6624.angularMeasure)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun n => by ring)
  rw [hp]
  have hj : J (Y * bracketPolynomial P mu nu) =
      (P6614.waveDenominator P/4)*(8*Real.pi/(15*P6614.harmonicNormalization))*
        P6614.boostedQuadrupole P mu nu := by
    have h := actual_angular_stress P hP mu nu
    simpa only [J_apply, ContinuousMap.mul_apply, Y_apply, bracketPolynomial_apply hP] using h
  rw [hj]
  unfold P6614.stressAmplitude
  simp only [Complex.real_smul]
  push_cast
  ring

theorem actual_stress_amplitude_integrable (s : P6614.SpinTwoSource) (x : Coord) (mu nu : Index) :
    Integrable (fun P : Coord => P6614.physicalPhase P x * (P6614.stressAmplitude s P mu nu : ℂ))
      (volume : Measure Coord) := by
  have hi : Integrable (fun P : Coord => P6614.phaseSpaceConstant •
      ∫ n : Sphere, stressFiber s x mu nu (P,n) ∂P6624.angularMeasure)
      ((volume : Measure Coord).restrict P6624.future) :=
    (stressFiber_integrable s x mu nu).integral_prod_left.smul P6614.phaseSpaceConstant
  have he : (fun P : Coord => P6614.phaseSpaceConstant •
      ∫ n : Sphere, stressFiber s x mu nu (P,n) ∂P6624.angularMeasure) =ᵐ[volume.restrict P6624.future]
      (fun P => P6614.physicalPhase P x * (P6614.stressAmplitude s P mu nu : ℂ)) := by
    filter_upwards [ae_restrict_mem future_measurable] with P hP
    exact stressFiber_sphere s x hP mu nu
  apply (integrableOn_iff_integrable_of_support_subset (s := P6624.future) ?_).mp (hi.congr he)
  intro P hP
  by_contra hnot
  have hz : s.chi P = 0 := by
    by_contra hc
    exact hnot (P6624.same_source_support_future s (subset_tsupport s.chi hc))
  exact hP (by simp [P6614.stressAmplitude, hz])

/-- Literal ordinary d4P return of the SAME physical stress kernel. -/
theorem actual_pair_stress_amplitude (s : P6614.SpinTwoSource) (x : Coord) (mu nu : Index) :
    (∫ u, P6624.stressKernel s x mu nu u
      ∂P6624.massShellMeasure.prod P6624.massShellMeasure) =
        ∫ P : Coord, P6614.physicalPhase P x * (P6614.stressAmplitude s P mu nu : ℂ) := by
  rw [P6624.same_source_stress_kernel s x mu nu,
    integral_congr_ae (stress_pullback_ae s x mu nu)]
  change P6614.phaseSpaceConstant •
    (∫ v : Coord × Sphere, stressFiber s x mu nu v
      ∂((volume : Measure Coord).restrict P6624.future).prod P6624.angularMeasure) = _
  rw [integral_prod _ (stressFiber_integrable s x mu nu), ← integral_smul]
  calc
    _ = ∫ P in P6624.future, P6614.physicalPhase P x * (P6614.stressAmplitude s P mu nu : ℂ) := by
      apply setIntegral_congr_fun future_measurable
      intro P hP
      exact stressFiber_sphere s x hP mu nu
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro P hP
      have hz : s.chi P = 0 := by
        by_contra hc
        exact hP (P6624.same_source_support_future s (subset_tsupport s.chi hc))
      simp [P6614.stressAmplitude, hz]

/-- Reuse the accepted Fourier theorem with its exact 2sqrt(2)hbar factor.
This identifies the actual pair-kernel integral, not an unconstructed Wick operator. -/
theorem actual_stress_physical_pair (s : P6614.SpinTwoSource) (hbar : ℝ)
    (x : Coord) (mu nu : Index) :
    P6614.stress s hbar x mu nu = 2*Real.sqrt 2*hbar *
      (∫ u, P6624.stressKernel s x mu nu u
        ∂P6624.massShellMeasure.prod P6624.massShellMeasure).re := by
  rw [P6614.actual_stress_unrestricted, actual_pair_stress_amplitude]

end SixBirdsQGGR.Continuum.P6628

end
