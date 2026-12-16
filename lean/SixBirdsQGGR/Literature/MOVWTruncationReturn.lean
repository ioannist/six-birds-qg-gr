import SixBirdsQGGR.Literature.ActualSourceOperationReturn
import SixBirdsQGGR.Literature.ActualFreeBaselineObstruction
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic

/-! P6505 SOURCE CANDIDATE. ROOT alone compiles and qualifies.
Literal total-degree Taylor polynomials of the published product-rotation toy;
one general native negativity return for subquadratic unit-state errors.
No physical continuum or gravitational identification is asserted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter
open scoped Topology InnerProductSpace BigOperators

namespace SixBirdsQGGR.Literature.MOVWTruncationReturn
open ActualFreeOccupationReturn
open ActualSourceOperationReturn.PureNegativity
open ActualFreeBaselineObstruction.ProductDistance

/-- Real four-amplitude state in the actual complex two-spin Hilbert space. -/
def raw (a b c d : ℝ) : Spin := WithLp.toLp 2 (fun ij =>
  ((if ij.1=0 then if ij.2=0 then a else b else if ij.2=0 then c else d : ℝ) : ℂ))

def mass (a b c d : ℝ) : ℝ := a^2+b^2+c^2+d^2

theorem raw_norm_sq (a b c d : ℝ) : ‖raw a b c d‖^2=mass a b c d := by
  rw [spin_norm_four]
  simp [raw, mass, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem raw_det (a b c d : ℝ) : spinDet (raw a b c d)=((a*d-b*c : ℝ):ℂ) := by
  simp [raw, spinDet]

def normalized (a b c d : ℝ) : Spin :=
  (((1/‖raw a b c d‖ : ℝ):ℂ)) • raw a b c d

theorem normalized_norm (a b c d : ℝ) (hp : 0 < mass a b c d) :
    ‖normalized a b c d‖=1 := by
  have hn : ‖raw a b c d‖ ≠ 0 := by
    intro hz
    have h := raw_norm_sq a b c d
    rw [hz] at h
    nlinarith
  rw [normalized, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1/‖raw a b c d‖)]
  exact div_mul_cancel₀ 1 hn

def density (a b c d : ℝ) (hp : 0 < mass a b c d) : Density (Fin 4) :=
  pureState (normalized a b c d) (normalized_norm a b c d hp)

/-- Actual CFC partial-transpose readout, not a scalar definition of entanglement. -/
def native (v : Spin) : ℝ := negativity (TwoQubit.partialTranspose (pureMatrix v))

theorem normalized_native (a b c d : ℝ) (hp : 0 < mass a b c d) :
    native (normalized a b c d)=|a*d-b*c|/mass a b c d := by
  rw [native, pure_negativity _ (normalized_norm a b c d hp)]
  have hn : ‖raw a b c d‖ ≠ 0 := by
    intro hz
    have h := raw_norm_sq a b c d
    rw [hz] at h
    nlinarith
  have hs : spinDet (normalized a b c d)=
      (((1/‖raw a b c d‖ : ℝ):ℂ)^2)*spinDet (raw a b c d) := by
    simp only [spinDet, normalized, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hs, raw_det, norm_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1/‖raw a b c d‖)]
  rw [← raw_norm_sq]
  field_simp [hn] <;> ring

theorem density_native (a b c d : ℝ) (hp : 0 < mass a b c d) :
    negativity (TwoQubit.partialTranspose (density a b c d hp).matrix)=
      |a*d-b*c|/mass a b c d := normalized_native a b c d hp

/-- Independent exact product-rotation amplitudes of MOVW L14. -/
def exactSpin (t : ℝ) : Spin :=
  raw ((Real.cos t)^2) (Real.cos t*Real.sin t)
    (Real.cos t*Real.sin t) ((Real.sin t)^2)

theorem exact_mass (t : ℝ) :
    mass ((Real.cos t)^2) (Real.cos t*Real.sin t)
      (Real.cos t*Real.sin t) ((Real.sin t)^2)=1 := by
  have h := Real.sin_sq_add_cos_sq t
  have hs := congrArg (fun x : ℝ => x^2) h
  unfold mass
  nlinarith [hs]

theorem exact_unit (t : ℝ) : ‖exactSpin t‖=1 := by
  have h := raw_norm_sq ((Real.cos t)^2) (Real.cos t*Real.sin t)
    (Real.cos t*Real.sin t) ((Real.sin t)^2)
  rw [exact_mass] at h
  change ‖exactSpin t‖^2=1 at h
  nlinarith [norm_nonneg (exactSpin t)]

theorem exact_product (t : ℝ) : IsProduct (exactSpin t) := by
  let a : Fin 2 → ℂ := fun i => ((if i=0 then Real.cos t else Real.sin t : ℝ):ℂ)
  refine ⟨a,a,?_⟩
  apply PiLp.ext
  intro ij
  rcases ij with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [exactSpin, raw, productSpin, a, pow_two, mul_comm]

theorem exact_native_zero (t : ℝ) : native (exactSpin t)=0 := by
  rw [native, pure_negativity _ (exact_unit t), is_product_det_zero (exact_product t)]
  simp

/-- A finite derivative table for the exact double-angle functions. Its claims
are restricted to orders zero through four; no all-order library is introduced. -/
def cosJet (n : ℕ) (t : ℝ) : ℝ := match n with
  | 0 => Real.cos (2*t)
  | 1 => -2*Real.sin (2*t)
  | 2 => -4*Real.cos (2*t)
  | 3 => 8*Real.sin (2*t)
  | 4 => 16*Real.cos (2*t)
  | _ => 0

def sinJet (n : ℕ) (t : ℝ) : ℝ := match n with
  | 0 => Real.sin (2*t)
  | 1 => 2*Real.cos (2*t)
  | 2 => -4*Real.sin (2*t)
  | 3 => -8*Real.cos (2*t)
  | 4 => 16*Real.sin (2*t)
  | _ => 0

private theorem cos2_derivative (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cos (2*x)) (-2*Real.sin (2*t)) t := by
  convert (((hasDerivAt_id t).const_mul 2).cos) using 1 <;> simp only [id_eq] <;> ring

private theorem sin2_derivative (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sin (2*x)) (2*Real.cos (2*t)) t := by
  convert (((hasDerivAt_id t).const_mul 2).sin) using 1 <;> simp only [id_eq] <;> ring

/-- Earned analytic derivative chain, at EVERY real base point. -/
theorem trig_jet_derivatives (k : Fin 4) (t : ℝ) :
    HasDerivAt (cosJet k.val) (cosJet (k.val+1) t) t ∧
    HasDerivAt (sinJet k.val) (sinJet (k.val+1) t) t := by
  fin_cases k
  · exact ⟨cos2_derivative t, sin2_derivative t⟩
  · constructor
    · convert (sin2_derivative t).const_mul (-2) using 1 <;> simp [cosJet, sinJet] <;> ring
    · convert (cos2_derivative t).const_mul 2 using 1 <;> simp [cosJet, sinJet] <;> ring
  · constructor
    · convert (cos2_derivative t).const_mul (-4) using 1 <;> simp [cosJet, sinJet] <;> ring
    · convert (sin2_derivative t).const_mul (-4) using 1 <;> simp [cosJet, sinJet] <;> ring
  · constructor
    · convert (sin2_derivative t).const_mul 8 using 1 <;> simp [cosJet, sinJet] <;> ring
    · convert (cos2_derivative t).const_mul (-8) using 1 <;> simp [cosJet, sinJet] <;> ring

/-- Identification with mathlib's actual iterated derivatives, not just a
coefficient table. One finite induction consumes the earned derivative chain. -/
theorem actual_trig_jets (k : Fin 5) :
    iteratedDeriv k.val (cosJet 0)=cosJet k.val ∧
    iteratedDeriv k.val (sinJet 0)=sinJet k.val := by
  have hall : ∀ n : ℕ, n ≤ 4 →
      iteratedDeriv n (cosJet 0)=cosJet n ∧
      iteratedDeriv n (sinJet 0)=sinJet n := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact ⟨iteratedDeriv_zero,iteratedDeriv_zero⟩
    | succ n ih =>
      intro hn
      obtain ⟨hc,hs⟩ := ih (by omega)
      constructor
      · rw [iteratedDeriv_succ, hc]
        funext t
        exact (trig_jet_derivatives ⟨n,by omega⟩ t).1.deriv
      · rw [iteratedDeriv_succ, hs]
        funext t
        exact (trig_jet_derivatives ⟨n,by omega⟩ t).2.deriv
  exact hall k.val (by omega)

/-- Return of the scalar exact functions to the independently specified
product state. This pays the source applicability of the finite jet table. -/
theorem exact_double_angle (t : ℝ) : exactSpin t=
    raw ((1+cosJet 0 t)/2) (sinJet 0 t/2) (sinJet 0 t/2) ((1-cosJet 0 t)/2) := by
  have hc : (1+Real.cos (2*t))/2=(Real.cos t)^2 := by
    rw [Real.cos_two_mul]
    ring
  have hs : Real.sin (2*t)/2=Real.cos t*Real.sin t := by
    rw [Real.sin_two_mul]
    ring
  have hd : (1-Real.cos (2*t))/2=(Real.sin t)^2 := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq t]
  change raw ((Real.cos t)^2) (Real.cos t*Real.sin t)
    (Real.cos t*Real.sin t) ((Real.sin t)^2)=
      raw ((1+Real.cos (2*t))/2) (Real.sin (2*t)/2)
        (Real.sin (2*t)/2) ((1-Real.cos (2*t))/2)
  rw [hc,hs,hd]

/-- Scalar Taylor polynomials use the EARNED derivative-table values divided
by factorials, rather than coefficients selected from a negativity target. -/
def cosTaylor (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k : Fin n, cosJet k.val 0/(Nat.factorial k.val : ℝ)*t^k.val
def sinTaylor (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k : Fin n, sinJet k.val 0/(Nat.factorial k.val : ℝ)*t^k.val

theorem exact_taylor_coefficients (t : ℝ) :
    cosTaylor 3 t=1-2*t^2 ∧ sinTaylor 3 t=2*t ∧
    cosTaylor 5 t=1-2*t^2+2*t^4/3 ∧ sinTaylor 5 t=2*t-4*t^3/3 := by
  norm_num [cosTaylor, sinTaylor, cosJet, sinJet, Fin.sum_univ_succ, Nat.factorial]
  <;> (repeat' constructor) <;> ring

/-- Literal TOTAL-degree 2 polynomial, not the product of separately truncated factors. -/
def second (t : ℝ) : Spin := normalized (1-t^2) t t (t^2)
def secondMass (t : ℝ) : ℝ := 1+2*t^4

theorem second_mass (t : ℝ) : mass (1-t^2) t t (t^2)=secondMass t := by
  unfold mass secondMass
  ring

theorem second_positive (t : ℝ) : 0 < mass (1-t^2) t t (t^2) := by
  rw [second_mass]
  unfold secondMass
  positivity

theorem second_unit (t : ℝ) : ‖second t‖=1 :=
  normalized_norm _ _ _ _ (second_positive t)

theorem second_native (t : ℝ) : native (second t)=t^4/(1+2*t^4) := by
  rw [second, normalized_native _ _ _ _ (second_positive t), second_mass]
  have hd : (1-t^2)*t^2-t*t= -(t^4) := by ring
  rw [hd, abs_neg, abs_of_nonneg (by positivity : 0 ≤ t^4)]
  rfl

theorem second_limit : Tendsto (fun t : ℝ => native (second t)/t^4)
    (𝓝[≠] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun t : ℝ => 1/(1+2*t^4)) 0 := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · norm_num
  have ht : Tendsto (fun t : ℝ => 1/(1+2*t^4)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ:Set ℝ)))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := by simpa using ht
  rw [second_native]
  field_simp [hn]

/-- Literal TOTAL-degree 4 polynomial; its amplitudes are specified before the readout. -/
def fourthA (t : ℝ) : ℝ := 1-t^2+t^4/3
def fourthB (t : ℝ) : ℝ := t-2*t^3/3
def fourthD (t : ℝ) : ℝ := t^2-t^4/3
def fourthMass (t : ℝ) : ℝ := 1-4*t^6/9+2*t^8/9
def fourth (t : ℝ) : Spin := normalized (fourthA t) (fourthB t) (fourthB t) (fourthD t)

/-- Exact return from the independently earned scalar Taylor jets, through
the exact double-angle amplitude formula, to the two normalized toy states. -/
theorem total_taylor_returns (t : ℝ) :
    normalized ((1+cosTaylor 3 t)/2) (sinTaylor 3 t/2)
      (sinTaylor 3 t/2) ((1-cosTaylor 3 t)/2)=second t ∧
    normalized ((1+cosTaylor 5 t)/2) (sinTaylor 5 t/2)
      (sinTaylor 5 t/2) ((1-cosTaylor 5 t)/2)=fourth t := by
  obtain ⟨hc3,hs3,hc5,hs5⟩ := exact_taylor_coefficients t
  rw [hc3,hs3,hc5,hs5]
  constructor
  · unfold second
    congr 1 <;> ring
  · unfold fourth fourthA fourthB fourthD
    congr 1 <;> ring

theorem fourth_mass (t : ℝ) :
    mass (fourthA t) (fourthB t) (fourthB t) (fourthD t)=fourthMass t := by
  unfold mass fourthA fourthB fourthD fourthMass
  ring

/-- Global positivity from the independent coordinate sum a+d=1. -/
theorem fourth_positive (t : ℝ) :
    0 < mass (fourthA t) (fourthB t) (fourthB t) (fourthD t) := by
  have hsum : fourthA t+fourthD t=1 := by unfold fourthA fourthD; ring
  have hsumSq := congrArg (fun x : ℝ => x^2) hsum
  unfold mass
  nlinarith [hsumSq, sq_nonneg (fourthA t-fourthD t), sq_nonneg (fourthB t)]

theorem fourth_unit (t : ℝ) : ‖fourth t‖=1 :=
  normalized_norm _ _ _ _ (fourth_positive t)

theorem fourth_determinant (t : ℝ) :
    fourthA t*fourthD t-fourthB t*fourthB t=t^6*(2-t^2)/9 := by
  unfold fourthA fourthB fourthD
  ring

theorem fourth_native (t : ℝ) :
    native (fourth t)=t^6*|2-t^2|/(9*fourthMass t) := by
  rw [fourth, normalized_native _ _ _ _ (fourth_positive t), fourth_mass, fourth_determinant,
    abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t^6)]
  rw [abs_of_pos (by norm_num : (0:ℝ)<9)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem fourth_limit : Tendsto (fun t : ℝ => native (fourth t)/t^6)
    (𝓝[≠] 0) (𝓝 (2/9)) := by
  have hc : ContinuousAt (fun t : ℝ => |2-t^2|/(9*fourthMass t)) 0 := by
    apply ContinuousAt.div
    · fun_prop
    · unfold fourthMass; fun_prop
    · norm_num [fourthMass]
  have ht : Tendsto (fun t : ℝ => |2-t^2|/(9*fourthMass t)) (𝓝[≠] 0) (𝓝 (2/9)) := by
    simpa [fourthMass] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ:Set ℝ)))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := by simpa using ht
  rw [fourth_native]
  field_simp [hn]

/-- One all-family return: subquadratic Hilbert error from a unit product family
cannot create a second-order native negativity coefficient. No Taylor order is a premise. -/
theorem subquadratic_product_return (v w : ℝ → Spin)
    (hv : ∀ᶠ g : ℝ in 𝓝[≠] 0, ‖v g‖=1)
    (hw : ∀ᶠ g : ℝ in 𝓝[≠] 0, ‖w g‖=1)
    (hp : ∀ᶠ g : ℝ in 𝓝[≠] 0, IsProduct (w g))
    (he : Tendsto (fun g => dist (v g) (w g)/g^2) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun g => native (v g)/g^2) (𝓝[≠] 0) (𝓝 0) := by
  have hb : ∀ᶠ g : ℝ in 𝓝[≠] 0,
      ‖native (v g)/g^2‖ ≤ dist (v g) (w g)/g^2 := by
    filter_upwards [hv,hw,hp] with g hvg hwg hpg
    rw [native, pure_negativity _ hvg, norm_div, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_of_nonneg (sq_nonneg g)]
    have h := spin_det_readout_lipschitz hvg hwg
    rw [is_product_det_zero hpg, norm_zero, sub_zero,
      abs_of_nonneg (norm_nonneg _)] at h
    exact div_le_div_of_nonneg_right h (sq_nonneg g)
  exact squeeze_zero_norm' hb he

/-- A coefficient earned independently from actual dynamics rules out the entire
subquadratic product-approximation class; it is not a desired-output hypothesis
used to manufacture a reference vector. -/
theorem positive_second_not_product_truncation (v w : ℝ → Spin) (k : ℝ) (hk : 0 < k)
    (hv : ∀ᶠ g : ℝ in 𝓝[≠] 0, ‖v g‖=1)
    (hw : ∀ᶠ g : ℝ in 𝓝[≠] 0, ‖w g‖=1)
    (hp : ∀ᶠ g : ℝ in 𝓝[≠] 0, IsProduct (w g))
    (ha : Tendsto (fun g => native (v g)/g^2) (𝓝[≠] 0) (𝓝 k)) :
    ¬ Tendsto (fun g => dist (v g) (w g)/g^2) (𝓝[≠] 0) (𝓝 0) := by
  intro he
  exact hk.ne' (tendsto_nhds_unique ha (subquadratic_product_return v w hv hw hp he))


/-- The actual derivative/factorial polynomial, specified independently of the table. -/
def actualCosTaylor (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k : Fin n, iteratedDeriv k.val (cosJet 0) 0/(Nat.factorial k.val : ℝ)*t^k.val

def actualSinTaylor (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k : Fin n, iteratedDeriv k.val (sinJet 0) 0/(Nat.factorial k.val : ℝ)*t^k.val

/-- Explicit applicability return from the actual analytic jets to the finite table. -/
theorem actual_taylor_table_return (n : ℕ) (hn : n ≤ 5) (t : ℝ) :
    actualCosTaylor n t=cosTaylor n t ∧ actualSinTaylor n t=sinTaylor n t := by
  constructor
  · unfold actualCosTaylor cosTaylor
    apply Finset.sum_congr rfl
    intro k hk
    rw [congrFun (actual_trig_jets ⟨k.val,lt_of_lt_of_le k.isLt hn⟩).1 0]
  · unfold actualSinTaylor sinTaylor
    apply Finset.sum_congr rfl
    intro k hk
    rw [congrFun (actual_trig_jets ⟨k.val,lt_of_lt_of_le k.isLt hn⟩).2 0]

/-- Literal normalized total Taylor states with ACTUAL derivatives in the endpoint. -/
theorem literal_actual_taylor_return (t : ℝ) :
    second t=normalized ((1+actualCosTaylor 3 t)/2) (actualSinTaylor 3 t/2)
      (actualSinTaylor 3 t/2) ((1-actualCosTaylor 3 t)/2) ∧
    fourth t=normalized ((1+actualCosTaylor 5 t)/2) (actualSinTaylor 5 t/2)
      (actualSinTaylor 5 t/2) ((1-actualCosTaylor 5 t)/2) := by
  obtain ⟨hc3,hs3⟩ := actual_taylor_table_return 3 (by norm_num) t
  obtain ⟨hc5,hs5⟩ := actual_taylor_table_return 5 (by norm_num) t
  rw [hc3,hs3,hc5,hs5]
  exact ⟨(total_taylor_returns t).1.symm,(total_taylor_returns t).2.symm⟩

end SixBirdsQGGR.Literature.MOVWTruncationReturn
end
