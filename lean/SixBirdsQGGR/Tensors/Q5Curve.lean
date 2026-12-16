import SixBirdsQGGR.Tensors.Q5

/-! The actual rational qutrit curve of the P22 algebraic replacement.
Normalization and entropy tangents are proved from its coefficients. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.Q5.Curve

def initial : Fin 3 → Fin 3 → ℝ :=
  ![![36/49,24/49,23/49],![48/61,36/61,11/61],![90/143,75/143,82/143]]
def rate : Fin 3 → ℝ := ![3/200,-1/100,1/80]
def circleCos (u : ℝ) : ℝ := (1-u^2)/(1+u^2)
def circleSin (u : ℝ) : ℝ := 2*u/(1+u^2)

theorem denominator_pos (u : ℝ) : 0<1+u^2 := by positivity

theorem circle_norm (u : ℝ) : circleCos u^2+circleSin u^2=1 := by
  unfold circleCos circleSin
  field_simp [ne_of_gt (denominator_pos u)]
  ring

def amplitude (e : Fin 3) (t : ℝ) : Fin 3 → ℝ :=
  ![initial e 0*circleCos (rate e*t)-initial e 1*circleSin (rate e*t),
    initial e 0*circleSin (rate e*t)+initial e 1*circleCos (rate e*t),initial e 2]

def amplitudeDot (e : Fin 3) : Fin 3 → ℝ :=
  ![-2*rate e*initial e 1,2*rate e*initial e 0,0]

theorem initial_norm (e : Fin 3) : ∑ i, initial e i^2=1 := by
  fin_cases e <;> norm_num [initial,Fin.sum_univ_succ]

theorem initial_pos (e i : Fin 3) : 0 < initial e i := by
  fin_cases e <;> fin_cases i <;> norm_num [initial]

theorem amplitude_zero (e i : Fin 3) : amplitude e 0 i=initial e i := by
  fin_cases i <;> simp [amplitude,circleCos,circleSin]

theorem amplitude_norm (e : Fin 3) (t : ℝ) : ∑ i, amplitude e t i^2=1 := by
  calc
    _ = (initial e 0^2+initial e 1^2)*(circleCos (rate e*t)^2+circleSin (rate e*t)^2)+initial e 2^2 := by
      simp [amplitude,Fin.sum_univ_succ]
      ring
    _ = 1 := by
      rw [circle_norm,mul_one]
      simpa [Fin.sum_univ_succ,add_assoc] using initial_norm e

def probability (e : Fin 3) (t : ℝ) (i : Fin 3) : ℝ := amplitude e t i^2
def probabilityDot (e i : Fin 3) : ℝ := 2*initial e i*amplitudeDot e i
def bond (t : ℝ) (e : Fin 3) : CMatrix (Fin 3) (Fin 3) :=
  Matrix.diagonal (fun i => (amplitude e t i : ℂ))

def state (t : ℝ) (e : Fin 3) : Density (Fin 3) where
  matrix := Matrix.diagonal (fun i => (probability e t i : ℂ))
  positive := Matrix.posSemidef_diagonal_iff.mpr (fun i => Complex.zero_le_real.mpr (sq_nonneg _))
  trace_one := by
    rw [Matrix.trace_diagonal,← Complex.ofReal_sum]
    exact_mod_cast amplitude_norm e t

theorem state_gram (t : ℝ) (e : Fin 3) : (state t e).matrix=bond t e*(bond t e)ᴴ := by
  ext i j
  simp [state,bond,probability,Matrix.diagonal_conjTranspose,← Matrix.diagonal_mul_diagonal,
    Complex.star_def,pow_two]

theorem state_zero_posDef (e : Fin 3) : (state 0 e).matrix.PosDef := by
  apply Matrix.posDef_diagonal_iff.mpr
  intro i
  apply Complex.zero_lt_real.mpr
  change 0<amplitude e 0 i^2
  rw [amplitude_zero]
  exact sq_pos_of_pos (initial_pos e i)

theorem circleCos_hasDerivAt_zero : HasDerivAt circleCos 0 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).div
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).pow 2)) (by norm_num)
  simpa [circleCos] using h

theorem circleSin_hasDerivAt_zero : HasDerivAt circleSin 2 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).div
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).pow 2)) (by norm_num)
  simpa [circleSin] using h

theorem amplitude_hasDerivAt_zero (e i : Fin 3) :
    HasDerivAt (fun t => amplitude e t i) (amplitudeDot e i) 0 := by
  have hc : HasDerivAt (fun t => circleCos (rate e*t)) 0 0 := by
    have h : HasDerivAt circleCos 0 (rate e*0) := by simpa using circleCos_hasDerivAt_zero
    simpa using h.comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul (rate e))
  have hs : HasDerivAt (fun t => circleSin (rate e*t)) (2*rate e) 0 := by
    have h : HasDerivAt circleSin 2 (rate e*0) := by simpa using circleSin_hasDerivAt_zero
    simpa using h.comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul (rate e))
  fin_cases i
  · simpa [amplitude,amplitudeDot,mul_assoc,mul_comm,mul_left_comm] using
      (hc.const_mul (initial e 0)).sub (hs.const_mul (initial e 1))
  · simpa [amplitude,amplitudeDot,mul_assoc,mul_comm,mul_left_comm] using
      (hs.const_mul (initial e 0)).add (hc.const_mul (initial e 1))
  · simpa [amplitude,amplitudeDot] using hasDerivAt_const (0 : ℝ) (initial e 2)

theorem probability_hasDerivAt_zero (e i : Fin 3) :
    HasDerivAt (fun t => probability e t i) (probabilityDot e i) 0 := by
  simpa [probability,probabilityDot,amplitude_zero] using (amplitude_hasDerivAt_zero e i).pow 2

theorem probabilityDot_sum (e : Fin 3) : ∑ i, probabilityDot e i=0 := by
  simp [probabilityDot,amplitudeDot,Fin.sum_univ_succ]
  ring

def entropySlope (e : Fin 3) : ℝ := -∑ i, probabilityDot e i*Real.log (initial e i^2)

theorem entropy_hasDerivAt_zero (e : Fin 3) :
    HasDerivAt (fun t => vonNeumannEntropy (state t e).matrix) (entropySlope e) 0 := by
  have h : HasDerivAt (fun t => ∑ i, Real.negMulLog (probability e t i))
      (∑ i, (-Real.log (initial e i^2)-1)*probabilityDot e i) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have hp : probability e 0 i≠0 := by
      simp only [probability,amplitude_zero]
      exact pow_ne_zero _ (ne_of_gt (initial_pos e i))
    simpa only [probability,amplitude_zero] using
      (Real.hasDerivAt_negMulLog hp).comp 0 (probability_hasDerivAt_zero e i)
  have he : (∑ i, (-Real.log (initial e i^2)-1)*probabilityDot e i)=entropySlope e := by
    simp only [sub_mul,neg_mul,one_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      probabilityDot_sum,sub_zero,entropySlope,mul_comm]
  rw [he] at h
  convert h using 1
  funext t
  rw [state,vonNeumannEntropy_diagonal]
  simp [Real.negMulLog,Finset.sum_neg_distrib]

theorem entropySlope_formula (e : Fin 3) : entropySlope e=
    (4*rate e*initial e 0*initial e 1)*Real.log (initial e 0^2/initial e 1^2) := by
  rw [Real.log_div (pow_ne_zero _ (ne_of_gt (initial_pos e 0)))
    (pow_ne_zero _ (ne_of_gt (initial_pos e 1)))]
  simp [entropySlope,probabilityDot,amplitudeDot,Fin.sum_univ_succ]
  ring

theorem entropySlope_zero_pos : 0 < entropySlope 0 := by
  rw [entropySlope_formula]
  have h : 0 < Real.log ((9 : ℝ)/4) := Real.log_pos (by norm_num)
  norm_num [rate,initial] at ⊢
  positivity

theorem entropySlope_two_pos : 0 < entropySlope 2 := by
  rw [entropySlope_formula]
  change 0 < (4*(1/80)*(90/143)*(75/143))*Real.log (((90/143)^2)/((75/143)^2))
  have h : 0 < Real.log ((36 : ℝ)/25) := Real.log_pos (by norm_num)
  norm_num [rate,initial] at ⊢
  nlinarith [h]

theorem leftPairSlope_pos : 0 < entropySlope 0+entropySlope 1 := by
  rw [entropySlope_formula,entropySlope_formula]
  norm_num [rate,initial]
  have hp : 0 < Real.log ((16 : ℝ)/9) := Real.log_pos (by norm_num)
  have hl : Real.log ((16 : ℝ)/9) < Real.log ((9 : ℝ)/4) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  nlinarith

theorem bridgeSlope_pos : 0 < ∑ e, entropySlope e := by
  simpa [Fin.sum_univ_succ,add_assoc] using add_pos leftPairSlope_pos entropySlope_two_pos

theorem state_positive_eventually : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e, (state t e).matrix.PosDef := by
  apply Filter.eventually_all.mpr
  intro e
  have hi : ∀ i : Fin 3, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < amplitude e t i := by
    intro i
    apply (amplitude_hasDerivAt_zero e i).continuousAt.eventually
    apply isOpen_Ioi.mem_nhds
    simpa only [amplitude_zero] using initial_pos e i
  filter_upwards [Filter.eventually_all.mpr hi] with t ht
  exact Matrix.posDef_diagonal_iff.mpr (fun i => Complex.zero_lt_real.mpr (sq_pos_of_pos (ht i)))

def networkState (t : ℝ) : Density (HalfBoundary × HalfBoundary) :=
  boundary (bond t) (state t) (state_gram t)

theorem network_firstLaw_zero :
    HasDerivAt (fun t => vonNeumannEntropy (networkState t).marginalRight.matrix)
      (∑ e, entropySlope e) 0 := by
  have hs : HasDerivAt (fun t => ∑ e, vonNeumannEntropy (state t e).matrix)
      (∑ e, entropySlope e) 0 := HasDerivAt.fun_sum (fun e _ => entropy_hasDerivAt_zero e)
  apply hs.congr_of_eventuallyEq
  filter_upwards [state_positive_eventually] with t ht
  exact bridge_entropy (bond t) (state t) (state_gram t) ht

end SixBirdsQGGR.Q5.Curve
