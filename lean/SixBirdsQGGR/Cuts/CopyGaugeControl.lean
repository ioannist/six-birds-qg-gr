import Mathlib

/-! P302 SOURCE ONLY. Actual finite C2_L1 copy tensors on0→1→2, physical
legs0and2, both binary bonds fully contracted. Copy entries are1 (the source
structured-copy tensor is NOT locally norm-normalized). Stored source-endpoint
capacity dressing and edge-first leg orders agree with the owning engine.
No general connected-carrier, six-PROG2-fiber, or physical bulk gauge claim. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.CutPartition.CopyGaugeControl

def edgeSource : Fin 2 → Fin 3 := ![0, 1]
def edgeTarget : Fin 2 → Fin 3 := ![1, 2]
def boundaryVertex : Fin 2 → Fin 3 := ![0, 2]

theorem carrier_incidence :
    edgeSource 0 = 0 ∧ edgeTarget 0 = 1 ∧ edgeSource 1 = 1 ∧ edgeTarget 1 = 2 ∧
    boundaryVertex 0 = 0 ∧ boundaryVertex 1 = 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The actual positive-real C2_L1 convention, not natural cut weights. -/
def a (c : ℝ) : ℝ := Real.sqrt (c / (1 + c))
def b (c : ℝ) : ℝ := 1 / Real.sqrt (1 + c)
def factor (c : ℝ) (bit : Bool) : ℝ := if bit then b c else a c

theorem a_pos {c : ℝ} (hc : 0 < c) : 0 < a c := by
  exact Real.sqrt_pos.mpr (div_pos hc (by linarith))

theorem b_pos {c : ℝ} (hc : 0 < c) : 0 < b c := by
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))

theorem a_sq {c : ℝ} (hc : 0 < c) : a c ^ 2 = c / (1 + c) := by
  exact Real.sq_sqrt (div_nonneg hc.le (by linarith))

theorem b_eq_sqrt (c : ℝ) : b c = Real.sqrt (1 / (1 + c)) := by
  rw [Real.sqrt_div (by norm_num : 0 ≤ (1 : ℝ))]
  simp [b]

/-- The owning implementation uses sqrt(1-p), where p=c/(1+c). -/
theorem b_eq_source_logistic {c : ℝ} (hc : 0 < c) :
    b c = Real.sqrt (1 - c / (1 + c)) := by
  have hd : 1 + c ≠ 0 := ne_of_gt (by linarith : 0 < 1 + c)
  have he : 1 - c / (1 + c) = 1 / (1 + c) := by
    field_simp [hd]
    <;> ring
  rw [he]
  exact b_eq_sqrt c

theorem b_sq {c : ℝ} (hc : 0 < c) : b c ^ 2 = 1 / (1 + c) := by
  rw [b_eq_sqrt]
  exact Real.sq_sqrt (one_div_nonneg.mpr (by linarith))

theorem factor_unit {c : ℝ} (hc : 0 < c) : a c ^ 2 + b c ^ 2 = 1 := by
  have hd : 1 + c ≠ 0 := ne_of_gt (by linarith : 0 < 1 + c)
  rw [a_sq hc, b_sq hc]
  field_simp [hd]
  <;> ring

def odds (c : ℝ) : ℝ := a c / b c

theorem odds_pos {c : ℝ} (hc : 0 < c) : 0 < odds c :=
  div_pos (a_pos hc) (b_pos hc)

theorem odds_sq {c : ℝ} (hc : 0 < c) : odds c ^ 2 = c := by
  have hd : 1 + c ≠ 0 := ne_of_gt (by linarith : 0 < 1 + c)
  rw [odds, div_pow, a_sq hc, b_sq hc]
  field_simp [hd]

/-- Equal positive products imply equality of the actual zero/one odds products. -/
theorem odds_product {c0 c1 d0 d1 : ℝ}
    (h0 : 0 < c0) (h1 : 0 < c1) (k0 : 0 < d0) (k1 : 0 < d1)
    (hp : c0 * c1 = d0 * d1) : odds d0 * odds d1 = odds c0 * odds c1 := by
  apply (sq_eq_sq₀ (mul_pos (odds_pos k0) (odds_pos k1)).le
    (mul_pos (odds_pos h0) (odds_pos h1)).le).mp
  rw [mul_pow, mul_pow, odds_sq k0, odds_sq k1, odds_sq h0, odds_sq h1]
  exact hp.symm

/-- Edge0 carries the nontrivial diagonal gauge. Edge1 is the identity. -/
def gaugeRatio (c d : ℝ) : ℝ := odds d / odds c
def vertexScale (c d : ℝ) : ℝ := b d / b c

theorem gaugeRatio_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    0 < gaugeRatio c d := div_pos (odds_pos hd) (odds_pos hc)

theorem vertexScale_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    0 < vertexScale c d := div_pos (b_pos hd) (b_pos hc)

theorem b_scaled {c d : ℝ} (hc : 0 < c) : b d = vertexScale c d * b c := by
  exact (div_mul_cancel₀ (b d) (ne_of_gt (b_pos hc))).symm

theorem a_scaled {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    a d = vertexScale c d * gaugeRatio c d * a c := by
  unfold vertexScale gaugeRatio odds
  field_simp [ne_of_gt (b_pos hc), ne_of_gt (b_pos hd), ne_of_gt (a_pos hc)]
  <;> ring

theorem gaugeRatios_mul {c0 c1 d0 d1 : ℝ}
    (h0 : 0 < c0) (h1 : 0 < c1) (k0 : 0 < d0) (k1 : 0 < d1)
    (hp : c0 * c1 = d0 * d1) : gaugeRatio c0 d0 * gaugeRatio c1 d1 = 1 := by
  unfold gaugeRatio
  rw [div_mul_div_comm, odds_product h0 h1 k0 k1 hp]
  exact div_self (ne_of_gt (mul_pos (odds_pos h0) (odds_pos h1)))

theorem second_gauge_inverse {c0 c1 d0 d1 : ℝ}
    (h0 : 0 < c0) (h1 : 0 < c1) (k0 : 0 < d0) (k1 : 0 < d1)
    (hp : c0 * c1 = d0 * d1) : gaugeRatio c1 d1 = (gaugeRatio c0 d0)⁻¹ := by
  apply mul_left_cancel₀ (ne_of_gt (gaugeRatio_pos h0 k0))
  rw [gaugeRatios_mul h0 h1 k0 k1 hp,
    mul_inv_cancel₀ (ne_of_gt (gaugeRatio_pos h0 k0))]

def diagonalValue (c d : ℝ) (bit : Bool) : ℝ := if bit then 1 else gaugeRatio c d
def inverseValue (c d : ℝ) (bit : Bool) : ℝ := if bit then 1 else (gaugeRatio c d)⁻¹

def gauge0 (c d : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun bit => (diagonalValue c d bit : ℂ))
def gauge0Inv (c d : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun bit => (inverseValue c d bit : ℂ))
def gauge1 : Matrix Bool Bool ℂ := 1

theorem gauge1_inverse : gauge1 * gauge1 = 1 := by simp [gauge1]

theorem diagonal_cancel {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (bit : Bool) :
    (diagonalValue c d bit : ℂ) * (inverseValue c d bit : ℂ) = 1 := by
  cases bit <;> simp [diagonalValue, inverseValue, ← Complex.ofReal_mul,
    ne_of_gt (gaugeRatio_pos hc hd)]

theorem gauge0_inverse {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    gauge0 c d * gauge0Inv c d = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [gauge0, gauge0Inv, Matrix.mul_apply, Matrix.diagonal, Fintype.sum_bool,
      diagonalValue, inverseValue, ← Complex.ofReal_mul, ne_of_gt (gaugeRatio_pos hc hd)]

theorem gauge0_inverse_left {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    gauge0Inv c d * gauge0 c d = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [gauge0, gauge0Inv, Matrix.mul_apply, Matrix.diagonal, Fintype.sum_bool,
      diagonalValue, inverseValue, ← Complex.ofReal_mul, ne_of_gt (gaugeRatio_pos hc hd)]

/-- Actual source leg orders: vertex0=(edge0,physical0), vertex1=(edge0,edge1),
vertex2=(edge1,physical2). Copy normalization is1 at every supported entry. -/
def copyTensor (x y : Bool) : ℂ := if x = y then 1 else 0

def tensor0 (c : ℝ) (x z : Bool) : ℂ := if x = z then (factor c x : ℂ) else 0
def tensor1 (c : ℝ) (x y : Bool) : ℂ := if x = y then (factor c y : ℂ) else 0
def tensor2 (y z : Bool) : ℂ := if y = z then 1 else 0

theorem copyTensor_supported (bit : Bool) : copyTensor bit bit = 1 := by
  simp [copyTensor]

/-- Capacity dressing is at the actual source endpoint of each stored edge. -/
theorem tensor0_source_dressing (c : ℝ) (x z : Bool) :
    tensor0 c x z = copyTensor x z * (factor c x : ℂ) := by
  by_cases h : x = z <;> simp [tensor0, copyTensor, h]

theorem tensor1_source_dressing (c : ℝ) (x y : Bool) :
    tensor1 c x y = copyTensor x y * (factor c y : ℂ) := by
  by_cases h : x = y <;> simp [tensor1, copyTensor, h]

theorem tensor2_undressed (y z : Bool) : tensor2 y z = copyTensor y z := rfl

/-- Right matrix insertion on vertex0's FIRST, source-edge axis. -/
def sourceAction (G : Matrix Bool Bool ℂ) (T : Bool → Bool → ℂ) (x z : Bool) : ℂ :=
  ∑ u : Bool, T u z * G u x
/-- Inverse left insertion on the matching target-edge axis of vertex1. -/
def leftAction (G : Matrix Bool Bool ℂ) (T : Bool → Bool → ℂ) (x y : Bool) : ℂ :=
  ∑ u : Bool, G x u * T u y
/-- Source insertion on vertex1's SECOND axis, used for identity edge1. -/
def rightAction (G : Matrix Bool Bool ℂ) (T : Bool → Bool → ℂ) (x y : Bool) : ℂ :=
  ∑ u : Bool, T x u * G u y

theorem sourceAction_diagonal (c d t : ℝ) (x z : Bool) :
    sourceAction (gauge0 c d) (tensor0 t) x z =
      (diagonalValue c d x : ℂ) * tensor0 t x z := by
  cases x <;> simp [sourceAction, gauge0, Matrix.diagonal, Fintype.sum_bool, mul_comm]

theorem leftAction_diagonal (c d t : ℝ) (x y : Bool) :
    leftAction (gauge0Inv c d) (tensor1 t) x y =
      (inverseValue c d x : ℂ) * tensor1 t x y := by
  cases x <;> simp [leftAction, gauge0Inv, Matrix.diagonal, Fintype.sum_bool]

theorem rightAction_identity (T : Bool → Bool → ℂ) (x y : Bool) :
    rightAction gauge1 T x y = T x y := by
  cases y <;> simp [rightAction, gauge1, Matrix.one_apply, Fintype.sum_bool]

theorem leftAction_identity (T : Bool → Bool → ℂ) (x y : Bool) :
    leftAction gauge1 T x y = T x y := by
  cases x <;> simp [leftAction, gauge1, Matrix.one_apply, Fintype.sum_bool]

theorem tensor0_scaled {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (x z : Bool) :
    tensor0 d x z = (vertexScale c d : ℂ) * (diagonalValue c d x : ℂ) * tensor0 c x z := by
  have ha := congrArg Complex.ofReal (a_scaled hc hd)
  have hb := congrArg Complex.ofReal (b_scaled (d := d) hc)
  cases x <;> cases z
  · simpa [tensor0, factor, diagonalValue] using ha
  · simp [tensor0]
  · simp [tensor0]
  · simpa [tensor0, factor, diagonalValue] using hb

theorem tensor1_scaled {c0 c1 d0 d1 : ℝ}
    (h0 : 0 < c0) (h1 : 0 < c1) (k0 : 0 < d0) (k1 : 0 < d1)
    (hp : c0 * c1 = d0 * d1) (x y : Bool) :
    tensor1 d1 x y = (vertexScale c1 d1 : ℂ) * (inverseValue c0 d0 x : ℂ) * tensor1 c1 x y := by
  have har := a_scaled h1 k1
  rw [second_gauge_inverse h0 h1 k0 k1 hp] at har
  have ha := congrArg Complex.ofReal har
  have hb := congrArg Complex.ofReal (b_scaled (d := d1) h1)
  cases x <;> cases y
  · simpa [tensor1, factor, inverseValue] using ha
  · simp [tensor1]
  · simp [tensor1]
  · simpa [tensor1, factor, inverseValue] using hb

/-- Explicit tensor-level source/inverse-target identities, not a state-level
assumption. The second bond uses the displayed identity matrix. -/
theorem local_vertex0 {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (x z : Bool) :
    tensor0 d x z = (vertexScale c d : ℂ) * sourceAction (gauge0 c d) (tensor0 c) x z := by
  rw [sourceAction_diagonal, ← mul_assoc]
  exact tensor0_scaled hc hd x z

theorem local_vertex1 {c0 c1 d0 d1 : ℝ}
    (h0 : 0 < c0) (h1 : 0 < c1) (k0 : 0 < d0) (k1 : 0 < d1)
    (hp : c0 * c1 = d0 * d1) (x y : Bool) :
    tensor1 d1 x y = (vertexScale c1 d1 : ℂ) *
      rightAction gauge1 (leftAction (gauge0Inv c0 d0) (tensor1 c1)) x y := by
  rw [rightAction_identity, leftAction_diagonal, ← mul_assoc]
  exact tensor1_scaled h0 h1 k0 k1 hp x y

theorem local_vertex2 (y z : Bool) : tensor2 y z = leftAction gauge1 tensor2 y z := by
  rw [leftAction_identity]

/-- The actual finite contraction over BOTH internal binary indices. -/
def contraction (c0 c1 : ℝ) (z0 z2 : Bool) : ℂ :=
  ∑ x : Bool, ∑ y : Bool, tensor0 c0 x z0 * tensor1 c1 x y * tensor2 y z2

/-- GHZ support and amplitudes are DERIVED from the local-tensor contraction. -/
theorem contraction_formula (c0 c1 : ℝ) (z0 z2 : Bool) :
    contraction c0 c1 z0 z2 =
      if z0 = z2 then ((factor c0 z0 * factor c1 z0 : ℝ) : ℂ) else 0 := by
  cases z0 <;> cases z2 <;>
    simp [contraction, tensor0, tensor1, tensor2, Fintype.sum_bool]

theorem contraction_term_scaled {c0 c1 d0 d1 : ℝ}
    (h0 : 0 < c0) (h1 : 0 < c1) (k0 : 0 < d0) (k1 : 0 < d1)
    (hp : c0 * c1 = d0 * d1) (x y z0 z2 : Bool) :
    tensor0 d0 x z0 * tensor1 d1 x y * tensor2 y z2 =
      ((vertexScale c0 d0 * vertexScale c1 d1 : ℝ) : ℂ) *
        (tensor0 c0 x z0 * tensor1 c1 x y * tensor2 y z2) := by
  rw [tensor0_scaled h0 k0 x z0, tensor1_scaled h0 h1 k0 k1 hp x y]
  calc
    _ = ((vertexScale c0 d0 * vertexScale c1 d1 : ℝ) : ℂ) *
        ((diagonalValue c0 d0 x : ℂ) * (inverseValue c0 d0 x : ℂ)) *
        (tensor0 c0 x z0 * tensor1 c1 x y * tensor2 y z2) := by
      push_cast
      ring
    _ = _ := by rw [diagonal_cancel h0 k0, mul_one]

theorem contraction_scaled {c0 c1 d0 d1 : ℝ}
    (h0 : 0 < c0) (h1 : 0 < c1) (k0 : 0 < d0) (k1 : 0 < d1)
    (hp : c0 * c1 = d0 * d1) (z0 z2 : Bool) :
    contraction d0 d1 z0 z2 =
      ((vertexScale c0 d0 * vertexScale c1 d1 : ℝ) : ℂ) * contraction c0 c1 z0 z2 := by
  unfold contraction
  simp_rw [contraction_term_scaled h0 h1 k0 k1 hp]
  simp only [Finset.mul_sum]

/-- The genuine four-coordinate complex Euclidean boundary carrier, NOT the
sup-norm function space and NOT a formal polynomial readout. -/
abbrev BoundarySpace : Type := EuclideanSpace ℂ (Bool × Bool)
def rawState (c0 c1 : ℝ) : BoundarySpace :=
  WithLp.toLp 2 (fun z => contraction c0 c1 z.1 z.2)

theorem rawState_apply (c0 c1 : ℝ) (z0 z2 : Bool) :
    rawState c0 c1 (z0, z2) = contraction c0 c1 z0 z2 := rfl

/-- Explicit complexcast/norm bridge to the finite sum of real squared amplitudes. -/
theorem rawState_norm_sq (c0 c1 : ℝ) :
    ‖rawState c0 c1‖ ^ 2 = (a c0 * a c1) ^ 2 + (b c0 * b c1) ^ 2 := by
  have ha0 : 0 ≤ a c0 := Real.sqrt_nonneg _
  have ha1 : 0 ≤ a c1 := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b c0 := one_div_nonneg.mpr (Real.sqrt_nonneg _)
  have hb1 : 0 ≤ b c1 := one_div_nonneg.mpr (Real.sqrt_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  simp [rawState, PiLp.toLp_apply, contraction_formula, Fintype.sum_prod_type,
    Fintype.sum_bool, factor, Complex.sq_norm, Complex.normSq_ofReal, pow_two, add_comm,
    abs_of_nonneg ha0, abs_of_nonneg ha1, abs_of_nonneg hb0, abs_of_nonneg hb1]

theorem rawState_ne_zero {c0 c1 : ℝ} (h0 : 0 < c0) (h1 : 0 < c1) : rawState c0 c1 ≠ 0 := by
  intro h
  have ht := congrArg (fun v : BoundarySpace => v (true, true)) h
  have he : ((b c0 * b c1 : ℝ) : ℂ) = 0 := by
    simpa [rawState, PiLp.toLp_apply, contraction_formula, factor] using ht
  have hr : b c0 * b c1 = 0 := by exact_mod_cast he
  exact (ne_of_gt (mul_pos (b_pos h0) (b_pos h1))) hr

theorem rawState_scaled {c0 c1 d0 d1 : ℝ}
    (h0 : 0 < c0) (h1 : 0 < c1) (k0 : 0 < d0) (k1 : 0 < d1)
    (hp : c0 * c1 = d0 * d1) :
    rawState d0 d1 = (vertexScale c0 d0 * vertexScale c1 d1) • rawState c0 c1 := by
  apply PiLp.ext
  intro z
  rcases z with ⟨z0, z2⟩
  simpa only [PiLp.smul_apply, rawState_apply, Complex.real_smul] using
    contraction_scaled h0 h1 k0 k1 hp z0 z2

/-- Actual complex-vector norm normalization, exactly as in the owning engine. -/
def normalize (v : BoundarySpace) : BoundarySpace := (‖v‖⁻¹ : ℝ) • v
def state (c0 c1 : ℝ) : BoundarySpace := normalize (rawState c0 c1)

/-- Coordinatewise division by the ACTUAL complex-vector norm matches the
owning contraction readout, not a separately stipulated state formula. -/
theorem normalize_apply (v : BoundarySpace) (z : Bool × Bool) :
    normalize v z = v z / (‖v‖ : ℂ) := by
  simp [normalize, PiLp.smul_apply, Complex.real_smul, div_eq_mul_inv, mul_comm]

theorem normalize_norm {v : BoundarySpace} (hv : v ≠ 0) : ‖normalize v‖ = 1 := by
  rw [normalize, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem normalize_positive_smul (v : BoundarySpace) {r : ℝ} (hr : 0 < r) :
    normalize (r • v) = normalize v := by
  unfold normalize
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul]
  apply congrArg (fun t : ℝ => t • v)
  simp [mul_inv_rev, mul_assoc, ne_of_gt hr]

theorem state_unit_norm {c0 c1 : ℝ} (h0 : 0 < c0) (h1 : 0 < c1) : ‖state c0 c1‖ = 1 :=
  normalize_norm (rawState_ne_zero h0 h1)

/-- Arbitrary positive REAL equal-product assignments on this fixed path have
identical actual normalized complex boundary vectors, not merely equal rays. -/
theorem normalized_state_eq {c0 c1 d0 d1 : ℝ}
    (h0 : 0 < c0) (h1 : 0 < c1) (k0 : 0 < d0) (k1 : 0 < d1)
    (hp : c0 * c1 = d0 * d1) : state d0 d1 = state c0 c1 := by
  unfold state
  rw [rawState_scaled h0 h1 k0 k1 hp]
  exact normalize_positive_smul _ (mul_pos (vertexScale_pos h0 k0) (vertexScale_pos h1 k1))

/-- The theorem returns the local matrix gauge and normalization together;
no record field supplies either as an assumed premise. Vertex2 scalar is1. -/
theorem actual_copy_path_gauge {c0 c1 d0 d1 : ℝ}
    (h0 : 0 < c0) (h1 : 0 < c1) (k0 : 0 < d0) (k1 : 0 < d1)
    (hp : c0 * c1 = d0 * d1) :
    gauge0 c0 d0 * gauge0Inv c0 d0 = 1 ∧
    gauge0Inv c0 d0 * gauge0 c0 d0 = 1 ∧
    (0 < vertexScale c0 d0 ∧ 0 < vertexScale c1 d1) ∧
    (∀ x z, tensor0 d0 x z = (vertexScale c0 d0 : ℂ) *
      sourceAction (gauge0 c0 d0) (tensor0 c0) x z) ∧
    (∀ x y, tensor1 d1 x y = (vertexScale c1 d1 : ℂ) *
      rightAction gauge1 (leftAction (gauge0Inv c0 d0) (tensor1 c1)) x y) ∧
    (∀ y z, tensor2 y z = leftAction gauge1 tensor2 y z) ∧
    state d0 d1 = state c0 c1 ∧ ‖state c0 c1‖ = 1 ∧ ‖state d0 d1‖ = 1 := by
  exact ⟨gauge0_inverse h0 k0, gauge0_inverse_left h0 k0,
    ⟨vertexScale_pos h0 k0, vertexScale_pos h1 k1⟩,
    local_vertex0 h0 k0, local_vertex1 h0 h1 k0 k1 hp, local_vertex2,
    normalized_state_eq h0 h1 k0 k1 hp, state_unit_norm h0 h1, state_unit_norm k0 k1⟩

/-- Numeric fixture is separate from the arbitrary-real theorem. -/
theorem fixture_equal_product : (1 : ℝ) * 4 = 2 * 2 := by norm_num

theorem fixture_capacity_distinct :
    ((1 : ℝ), (4 : ℝ)) ≠ (2, 2) ∧ (1 : ℝ) + 4 ≠ 2 + 2 := by
  constructor
  · intro h
    have hz := congrArg Prod.fst h
    norm_num at hz
  · norm_num

theorem fixture_state_equal : state 1 4 = state 2 2 := by
  exact (normalized_state_eq (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 4)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) fixture_equal_product).symm

theorem fixture_gauge_and_state :
    gauge0 1 2 * gauge0Inv 1 2 = 1 ∧
    gauge0Inv 1 2 * gauge0 1 2 = 1 ∧
    (0 < vertexScale 1 2 ∧ 0 < vertexScale 4 2) ∧
    (∀ x z, tensor0 2 x z = (vertexScale 1 2 : ℂ) * sourceAction (gauge0 1 2) (tensor0 1) x z) ∧
    (∀ x y, tensor1 2 x y = (vertexScale 4 2 : ℂ) *
      rightAction gauge1 (leftAction (gauge0Inv 1 2) (tensor1 4)) x y) ∧
    (∀ y z, tensor2 y z = leftAction gauge1 tensor2 y z) ∧
    state 2 2 = state 1 4 ∧ ‖state 1 4‖ = 1 ∧ ‖state 2 2‖ = 1 :=
  actual_copy_path_gauge (by norm_num) (by norm_num) (by norm_num) (by norm_num) fixture_equal_product

end SixBirdsQGGR.CutPartition.CopyGaugeControl

