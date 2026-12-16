import SixBirdsQGGR.Literature.ActualFiniteRegulatorSourceNonzero
import Mathlib.Topology.Algebra.Order.Field
import SixBirdsQGGR.Literature.ActualSourceOperationReturn
import Mathlib.Tactic

/-! Exact normalized source-error return. This is a source candidate until
ROOT's complete qualification. The actual source and its nonzero invariant
are constructed by the accepted parent; no fourth-order actual-U expansion
or desired approximation output is supplied. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualSourceSignalErrorReturn

namespace Budget

private theorem square_zero :
    Tendsto (fun g : ℝ => g^2) (𝓝[≠] 0) (𝓝 0) := by
  simpa only [id_eq,zero_pow (by decide : 2 ≠ 0)] using
    (((continuous_id.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ:Set ℝ)))).pow 2)

private theorem inverse_square_atTop :
    Tendsto (fun g : ℝ => (g^2)⁻¹) (𝓝[≠] 0) atTop := by
  have hs : Tendsto (fun g : ℝ => g^2) (𝓝[≠] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨square_zero,?_⟩
    filter_upwards [self_mem_nhdsWithin] with g hg
    have hg0 : g ≠ 0 := by simpa only [mem_compl_iff,mem_singleton_iff] using hg
    exact sq_pos_of_ne_zero hg0
  exact hs.inv_tendsto_nhdsGT_zero

/-- A finite quartic prediction vanishes on the second-order scale. This
single law covers every reference coefficient and every higher remainder. -/
theorem quartic_on_second_scale {p : ℝ → ℝ} {C : ℝ}
    (hp : Tendsto (fun g => p g/g^4) (𝓝[≠] 0) (𝓝 C)) :
    Tendsto (fun g => p g/g^2) (𝓝[≠] 0) (𝓝 0) := by
  have h := hp.mul square_zero
  apply (show Tendsto (fun g => (p g/g^4)*g^2) (𝓝[≠] 0) (𝓝 0) by
    simpa only [mul_zero] using h).congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  have hg0 : g ≠ 0 := by simpa only [mem_compl_iff,mem_singleton_iff] using hg
  field_simp [hg0]
  <;> ring

/-- The actual second coefficient survives subtraction of ANY prediction
with finite fourth-order normalized readout. -/
theorem defect_second_limit {a p : ℝ → ℝ} {k C : ℝ}
    (ha : Tendsto (fun g => a g/g^2) (𝓝[≠] 0) (𝓝 k))
    (hp : Tendsto (fun g => p g/g^4) (𝓝[≠] 0) (𝓝 C)) :
    Tendsto (fun g => (a g-p g)/g^2) (𝓝[≠] 0) (𝓝 k) := by
  simpa only [sub_zero,sub_div] using ha.sub (quartic_on_second_scale hp)

/-- Necessary absolute correction budget, with an earned positive margin.
This is stronger than merely observing two unequal formal coefficients. -/
theorem defect_lower {a p : ℝ → ℝ} {k C : ℝ} (hk : 0 < k)
    (ha : Tendsto (fun g => a g/g^2) (𝓝[≠] 0) (𝓝 k))
    (hp : Tendsto (fun g => p g/g^4) (𝓝[≠] 0) (𝓝 C)) :
    ∀ᶠ g : ℝ in 𝓝[≠] 0, k/2*g^2 < |a g-p g| := by
  have h := (defect_second_limit ha hp).eventually
    (isOpen_Ioi.mem_nhds (half_lt_self hk))
  filter_upwards [h,self_mem_nhdsWithin] with g hg hg0
  have hn : g ≠ 0 := by simpa only [mem_compl_iff,mem_singleton_iff] using hg0
  exact ((lt_div_iff₀ (sq_pos_of_ne_zero hn)).1 hg).trans_le (le_abs_self _)

/-- All finite quartic predictions incur an unbounded relative discrepancy
on any fixed source with an earned strictly positive second coefficient. -/
theorem relative_defect_atTop {a p : ℝ → ℝ} {k C Q : ℝ}
    (hk : 0 < k) (hQ : 0 < Q)
    (ha : Tendsto (fun g => a g/g^2) (𝓝[≠] 0) (𝓝 k))
    (hp : Tendsto (fun g => p g/g^4) (𝓝[≠] 0) (𝓝 C)) :
    Tendsto (fun g => |a g-p g|/(Q*g^4)) (𝓝[≠] 0) atTop := by
  have hd := defect_second_limit ha hp
  have hpos : ∀ᶠ g : ℝ in 𝓝[≠] 0, 0 < a g-p g := by
    have h := hd.eventually (isOpen_Ioi.mem_nhds hk)
    filter_upwards [h,self_mem_nhdsWithin] with g hg hg0
    have hn : g ≠ 0 := by simpa only [mem_compl_iff,mem_singleton_iff] using hg0
    rcases div_pos_iff.mp hg with h | h
    · exact h.1
    · exact (not_lt_of_ge (sq_nonneg g) h.2).elim
  have ht := (Filter.Tendsto.pos_mul_atTop hk hd inverse_square_atTop).atTop_mul_const
    (inv_pos.mpr hQ)
  apply ht.congr'
  filter_upwards [hpos,self_mem_nhdsWithin] with g hg hg0
  have hn : g ≠ 0 := by simpa only [mem_compl_iff,mem_singleton_iff] using hg0
  rw [abs_of_pos hg]
  field_simp [hn,hQ.ne']
  <;> ring

/-- If a further physical correction really compensates the discrepancy
below second order, its own second coefficient is forced to be negative k.
No such correction or physical identification is asserted to exist here. -/
theorem compensating_correction_second_limit {a p e : ℝ → ℝ} {k C : ℝ}
    (ha : Tendsto (fun g => a g/g^2) (𝓝[≠] 0) (𝓝 k))
    (hp : Tendsto (fun g => p g/g^4) (𝓝[≠] 0) (𝓝 C))
    (he : Tendsto (fun g => (a g+e g-p g)/g^2) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun g => e g/g^2) (𝓝[≠] 0) (𝓝 (-k)) := by
  have h := he.sub (defect_second_limit ha hp)
  apply (show Tendsto (fun g => (a g+e g-p g)/g^2-(a g-p g)/g^2)
      (𝓝[≠] 0) (𝓝 (-k)) by simpa only [zero_sub] using h).congr'
  exact Eventually.of_forall fun g => by ring

/-- An o(g²) omitted correction cannot turn this actual response into a
finite quartic prediction. This covers the entire correction class at once. -/
theorem no_subquadratic_correction {a e : ℝ → ℝ} {k C : ℝ}
    (hk : 0 < k)
    (ha : Tendsto (fun g => a g/g^2) (𝓝[≠] 0) (𝓝 k))
    (he : Tendsto (fun g => e g/g^2) (𝓝[≠] 0) (𝓝 0)) :
    ¬ Tendsto (fun g => (a g+e g)/g^4) (𝓝[≠] 0) (𝓝 C) := by
  intro hquartic
  have hsecond : Tendsto (fun g => (a g+e g)/g^2) (𝓝[≠] 0) (𝓝 k) := by
    simpa only [add_div,add_zero] using ha.add he
  exact hk.ne' (tendsto_nhds_unique hsecond (quartic_on_second_scale hquartic))

end Budget

namespace Source
open ActualFiniteRegulatorSourceNonzero
open ActualConnectedSourceReturn

def readout (P : Model.Primitives) (L : ℝ) (hL : 0 ≤ L)
    (b d : ℝ) (N : ℕ) (g : ℝ) : ℝ :=
  nativeNegativity P.tau_pos.le 1 (by norm_num)
    (Model.actualCoefficients P L hL) (Return.physicalModes b d) N g

def kappa (P : Model.Primitives) (L : ℝ) (hL : 0 ≤ L)
    (b d : ℝ) (N : ℕ) : ℝ :=
  ‖connectedCoefficient P.tau_pos.le 1
    (Model.actualCoefficients P L hL) (Return.physicalModes b d) N‖/4

/-- The actual original-source coefficient is earned from its nonzero
invariant before applying any of the universal error-budget laws. -/
theorem actual_second_law (P : Model.Primitives) {L b d : ℝ}
    (hL : 0 < L) (hd : 2 < d) (hb : d ≤ b) (N : ℕ) (hN : 1 ≤ N)
    (hInv : Return.actualNormInvariant P L hL.le
      (-b-d/2) (-d/2) (d/2) (b+d/2) ≠ 0) :
    0 < kappa P L hL.le b d N ∧
      Tendsto (fun g => readout P L hL.le b d N g/g^2) (𝓝[≠] 0)
        (𝓝 (kappa P L hL.le b d N)) := by
  refine ⟨(Return.actual_native_positive_of_invariant P hL hd hb N hN hInv).1,?_⟩
  exact actual_native_second_limit P.tau_pos.le 1 (by norm_num)
    (Model.actualCoefficients P L hL.le) (Return.physicalModes b d)
    (Return.physicalModes_orthonormal hd hb) N hN

/-- Direct actual-domain scalar error return; every quartic approximation
and every positive normalization Q is covered by this one statement. -/
theorem actual_quartic_error (P : Model.Primitives) {L b d : ℝ}
    (hL : 0 < L) (hd : 2 < d) (hb : d ≤ b) (N : ℕ) (hN : 1 ≤ N)
    (hInv : Return.actualNormInvariant P L hL.le
      (-b-d/2) (-d/2) (d/2) (b+d/2) ≠ 0)
    (p : ℝ → ℝ) (C Q : ℝ) (hQ : 0 < Q)
    (hp : Tendsto (fun g => p g/g^4) (𝓝[≠] 0) (𝓝 C)) :
    (∀ᶠ g : ℝ in 𝓝[≠] 0,
      kappa P L hL.le b d N/2*g^2 < |readout P L hL.le b d N g-p g|) ∧
    Tendsto (fun g => |readout P L hL.le b d N g-p g|/(Q*g^4))
      (𝓝[≠] 0) atTop := by
  obtain ⟨hk,ha⟩ := actual_second_law P hL hd hb N hN hInv
  exact ⟨Budget.defect_lower hk ha hp,Budget.relative_defect_atTop hk hQ ha hp⟩

/-- The missing approximation budget also bounds actual normalized-state
error, via the ALREADY proved native pure-state/Lipschitz law. -/
theorem actual_state_error (P : Model.Primitives) {L b d : ℝ}
    (hL : 0 < L) (hd : 2 < d) (hb : d ≤ b) (N : ℕ) (hN : 1 ≤ N)
    (hInv : Return.actualNormInvariant P L hL.le
      (-b-d/2) (-d/2) (d/2) (b+d/2) ≠ 0)
    (w : ℝ → Spin) (C : ℝ)
    (hw : ∀ᶠ g : ℝ in 𝓝[≠] 0, ‖w g‖=1)
    (hp : Tendsto (fun g =>
      negativity (TwoQubit.partialTranspose
        (ActualSourceOperationReturn.PureNegativity.pureMatrix (w g)))/g^4)
      (𝓝[≠] 0) (𝓝 C)) :
    ∀ᶠ g : ℝ in 𝓝[≠] 0, kappa P L hL.le b d N/2*g^2 <
      dist (normalizedSpin P.tau_pos.le 1 (by norm_num)
        (Model.actualCoefficients P L hL.le) (Return.physicalModes b d) N g) (w g) := by
  obtain ⟨hk,ha⟩ := actual_second_law P hL hd hb N hN hInv
  have hlower := Budget.defect_lower hk ha hp
  have hsuccess := actual_success_eventually_positive P.tau_pos.le 1 (by norm_num)
    (Model.actualCoefficients P L hL.le) (Return.physicalModes b d)
    (Return.physicalModes_orthonormal hd hb) N
  filter_upwards [hlower,hsuccess,hw] with g hg hs hwg
  have hweight : 0 < weight (amplitude P.tau_pos.le 1 (by norm_num)
      (Model.actualCoefficients P L hL.le) (Return.physicalModes b d) N g) := by
    rw [successfulSpin_weight] at hs
    linarith only [hs]
  have hn := normalizedSpin_norm P.tau_pos.le 1 (by norm_num)
    (Model.actualCoefficients P L hL.le) (Return.physicalModes b d) N g hweight
  have hdist := ActualFreeBaselineObstruction.ProductDistance.spin_det_readout_lipschitz hn hwg
  rw [← ActualSourceOperationReturn.PureNegativity.pure_negativity _ hn,
    ← ActualSourceOperationReturn.PureNegativity.pure_negativity _ hwg] at hdist
  exact hg.trans_le hdist

/-- Same fixed exterior/source, all positive finite cutoff intervals, every
finite quartic reference. The nonzero-source parent pays all applicability;
no lower-order coefficient is assumed in this final source instance. -/
theorem sphere_source_signal_error {mu tau b d : ℝ}
    (hmu : 0 < mu) (htau : 0 < tau) (hd : 2 < d) (hb : d ≤ b)
    (Bminimum : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ B, ∃ hB : 0 < B, Bminimum ≤ B ∧
      ∀ M : ℝ, 0 ≤ M → ∃ L, ∃ hL : 0 < L, L ∈ Ioo M (M+1) ∧
        let P := Moments.spherePrimitives (b := b) (d := d) hmu htau hB Moments.standardExterior
        0 < kappa P L hL.le b d N ∧
        (∀ᶠ g : ℝ in 𝓝[≠] 0,
          0 < ‖successfulSpin P.tau_pos.le 1 (by norm_num)
            (Model.actualCoefficients P L hL.le) (Return.physicalModes b d) N g‖^2) ∧
        ∀ p : ℝ → ℝ, ∀ C Q : ℝ, 0 < Q →
          Tendsto (fun g => p g/g^4) (𝓝[≠] 0) (𝓝 C) →
          (∀ᶠ g : ℝ in 𝓝[≠] 0,
            kappa P L hL.le b d N/2*g^2 < |readout P L hL.le b d N g-p g|) ∧
          Tendsto (fun g => |readout P L hL.le b d N g-p g|/(Q*g^4))
            (𝓝[≠] 0) atTop := by
  obtain ⟨B,hB,hBmin,hfamily⟩ :=
    Return.sphere_source_native_arbitrarily_fine hmu htau hd hb Bminimum N hN
  refine ⟨B,hB,hBmin,?_⟩
  intro M hM
  obtain ⟨L,hL,hLM,hInv,hevent⟩ := hfamily M hM
  let P := Moments.spherePrimitives (b := b) (d := d) hmu htau hB Moments.standardExterior
  refine ⟨L,hL,hLM,(actual_second_law P hL hd hb N hN hInv).1,
    hevent.mono (fun g hg => hg.1),?_⟩
  intro p C Q hQ hp
  exact actual_quartic_error P hL hd hb N hN hInv p C Q hQ hp

end Source
end SixBirdsQGGR.Literature.ActualSourceSignalErrorReturn
end

/-! Literal AH v3 Eq84 reference, independently normalized before its native
partial-transpose readout. This reference is NOT the actual source evolution.
SOURCE CANDIDATE: the owning root lane alone compiles and qualifies it. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped Topology BigOperators
open Filter

namespace SixBirdsQGGR.Literature.ActualSourceSignalErrorReturn.Reference
open ActualFreeOccupationReturn
open ActualSourceOperationReturn.PureNegativity

/-- Original centered two-body positions, ordered L,R within each body. -/
def positionA (b d : ℝ) (i : Fin 2) : ℝ := if i=0 then -b-d/2 else -d/2
def positionB (b d : ℝ) (j : Fin 2) : ℝ := if j=0 then d/2 else b+d/2
def distance (b d : ℝ) (ij : Branch) : ℝ :=
  if ij.1=ij.2 then b+d else if ij.1=0 then 2*b+d else d

theorem distance_positions (b d : ℝ) (hb : 0 < b) (hd : 0 < d) (ij : Branch) :
    distance b d ij=|positionB b d ij.2-positionA b d ij.1| := by
  rcases ij with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [distance, positionA, positionB, abs_of_pos (by linarith : 0 < b+d),
      abs_of_pos (by linarith : 0 < 2*b+d), abs_of_pos hd] <;>
    rw [abs_of_pos (by linarith)] <;> ring

/-- Actual literal leading amplitudes: i^2 gives the minus sign. -/
def amplitude (k b d g : ℝ) (ij : Branch) : ℝ := 1-k*g^4/(distance b d ij)^2
def raw (k b d g : ℝ) : Spin :=
  WithLp.toLp 2 (fun ij => (amplitude k b d g ij : ℂ))

@[simp] theorem raw_apply (k b d g : ℝ) (ij : Branch) :
    raw k b d g ij=(amplitude k b d g ij : ℂ) := rfl

/-- Sum over all FOUR amplitudes, without an assumed normalization. -/
def mass (k b d g : ℝ) : ℝ :=
  2*(1-k*g^4/(b+d)^2)^2+(1-k*g^4/(2*b+d)^2)^2+(1-k*g^4/d^2)^2

theorem raw_norm_sq (k b d g : ℝ) : ‖raw k b d g‖^2=mass k b d g := by
  rw [spin_norm_four]
  simp only [raw_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp [amplitude, distance, mass]
  ring

@[simp] theorem mass_zero (k b d : ℝ) : mass k b d 0=4 := by
  norm_num [mass]

theorem mass_continuous (k b d : ℝ) : Continuous (mass k b d) := by
  unfold mass
  fun_prop

/-- Earned positive denominator in a full neighborhood, including g=0. -/
theorem mass_eventually_positive (k b d : ℝ) :
    ∀ᶠ g : ℝ in 𝓝 0, 0 < mass k b d g := by
  have h := (mass_continuous k b d).continuousAt (x := (0:ℝ))
  exact h.eventually (lt_mem_nhds (by simp : (0:ℝ) < mass k b d 0))

def normalizedSpin (k b d g : ℝ) : Spin :=
  (((1/‖raw k b d g‖ : ℝ) : ℂ)) • raw k b d g

theorem normalizedSpin_norm (k b d g : ℝ) (hp : 0 < mass k b d g) :
    ‖normalizedSpin k b d g‖=1 := by
  have hn : ‖raw k b d g‖ ≠ 0 := by
    intro hz
    have h := raw_norm_sq k b d g
    rw [hz] at h
    nlinarith
  rw [normalizedSpin, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1/‖raw k b d g‖)]
  exact div_mul_cancel₀ 1 hn

/-- Positive trace-one density built from the literal four amplitudes. -/
def density (k b d g : ℝ) (hp : 0 < mass k b d g) : Density (Fin 4) :=
  pureState (normalizedSpin k b d g) (normalizedSpin_norm k b d g hp)

/-- Native CFC/partial-transpose negativity; no coefficient is input data. -/
def nativeNegativity (k b d g : ℝ) : ℝ :=
  negativity (TwoQubit.partialTranspose (pureMatrix (normalizedSpin k b d g)))

theorem nativeNegativity_density (k b d g : ℝ) (hp : 0 < mass k b d g) :
    nativeNegativity k b d g=
      negativity (TwoQubit.partialTranspose (density k b d g hp).matrix) := rfl

def determinant (k b d g : ℝ) : ℝ :=
  (1-k*g^4/(b+d)^2)^2-(1-k*g^4/(2*b+d)^2)*(1-k*g^4/d^2)

theorem raw_determinant (k b d g : ℝ) :
    spinDet (raw k b d g)=(determinant k b d g : ℂ) := by
  simp [spinDet, raw, amplitude, distance, determinant, pow_two] <;> push_cast <;> ring

theorem nativeNegativity_return (k b d g : ℝ) (hp : 0 < mass k b d g) :
    nativeNegativity k b d g=|determinant k b d g|/mass k b d g := by
  rw [nativeNegativity, pure_negativity _ (normalizedSpin_norm k b d g hp)]
  have hn : ‖raw k b d g‖ ≠ 0 := by
    intro hz
    have h := raw_norm_sq k b d g
    rw [hz] at h
    nlinarith
  have hs : spinDet (normalizedSpin k b d g)=
      (((1/‖raw k b d g‖ : ℝ):ℂ)^2)*spinDet (raw k b d g) := by
    simp only [spinDet, normalizedSpin, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hs, raw_determinant, norm_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1/‖raw k b d g‖)]
  rw [← raw_norm_sq]
  field_simp [hn] <;> ring

theorem nativeNegativity_zero (k b d : ℝ) : nativeNegativity k b d 0=0 := by
  rw [nativeNegativity_return k b d 0 (by simp)]
  norm_num [determinant, mass]

def contrast (b d : ℝ) : ℝ := 1/d^2+1/(d+2*b)^2-2/(d+b)^2
def quartic (b d : ℝ) : ℝ := 1/(b+d)^4-1/((2*b+d)^2*d^2)

/-- Exact positive rational geometry identity, not an asymptotic fit. -/
theorem contrast_fraction (b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    contrast b d=2*b^2*(3*d^2+6*b*d+2*b^2)/(d^2*(d+b)^2*(d+2*b)^2) := by
  have hm : d+b ≠ 0 := ne_of_gt (by linarith)
  have hf : d+2*b ≠ 0 := ne_of_gt (by linarith)
  unfold contrast
  field_simp [ne_of_gt hd, hm, hf]
  <;> ring

theorem contrast_positive (b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    0 < contrast b d := by
  rw [contrast_fraction b d hb hd]
  positivity

theorem determinant_factor (k b d g : ℝ) :
    determinant k b d g=g^4*(k*contrast b d+k^2*g^4*quartic b d) := by
  unfold determinant contrast quartic
  rw [show d+b=b+d by ring, show d+2*b=2*b+d by ring]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

/-- Exact finite-g native readout after canceling the actual g^4 factor. -/
theorem nativeNegativity_div_four (k b d g : ℝ) (hg : g ≠ 0)
    (hp : 0 < mass k b d g) :
    nativeNegativity k b d g/g^4=
      |k*contrast b d+k^2*g^4*quartic b d|/mass k b d g := by
  rw [nativeNegativity_return k b d g hp, determinant_factor, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ g^4)]
  field_simp [ne_of_gt hp, hg] <;> ring

/-- Earned coefficient for ALL positive k,b,d. The independent native law
is applied only after the denominator is proved positive. -/
theorem reference_limit (k b d : ℝ) (hk : 0 < k) (hb : 0 < b) (hd : 0 < d) :
    Tendsto (fun g : ℝ => nativeNegativity k b d g/g^4) (𝓝[≠] 0)
      (𝓝 (k*contrast b d/4)) := by
  have hc : ContinuousAt
      (fun g : ℝ => |k*contrast b d+k^2*g^4*quartic b d|/mass k b d g) 0 := by
    apply ContinuousAt.div
    · fun_prop
    · exact (mass_continuous k b d).continuousAt
    · simp
  have hv : |k*contrast b d|=k*contrast b d :=
    abs_of_pos (mul_pos hk (contrast_positive b d hb hd))
  have ht : Tendsto
      (fun g : ℝ => |k*contrast b d+k^2*g^4*quartic b d|/mass k b d g)
      (𝓝[≠] 0) (𝓝 (k*contrast b d/4)) := by
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ:Set ℝ)))
    simpa only [zero_pow (by omega : 4 ≠ 0), mul_zero, zero_mul, add_zero,
      mass_zero, hv] using ht
  apply ht.congr'
  filter_upwards [(mass_eventually_positive k b d).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with g hp hg
  exact (nativeNegativity_div_four k b d g (by simpa using hg) hp).symm

def physicalK (mu tau : ℝ) (N : ℕ) : ℝ := (36/625)*(N:ℝ)^2*mu^6*tau^2
def Qconn (mu tau b d : ℝ) (N : ℕ) : ℝ :=
  (9/625)*(N:ℝ)^2*mu^6*tau^2*contrast b d

theorem physicalK_square (mu tau : ℝ) (N : ℕ) :
    physicalK mu tau N=((6/25)*(N:ℝ)*mu^3*tau)^2 := by
  unfold physicalK
  ring

/-- Literal printed square, including i^2=-1, at every branch. -/
theorem physical_amplitude_printed (mu tau b d g : ℝ) (N : ℕ) (ij : Branch) :
    (amplitude (physicalK mu tau N) b d g ij : ℂ)=
      1+(Complex.I*(((6/25)*(N:ℝ)*mu^3*tau*g^2/distance b d ij : ℝ):ℂ))^2 := by
  have hi (x : ℝ) : (Complex.I*(x:ℂ))^2=((-(x^2):ℝ):ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [hi]
  have h : amplitude (physicalK mu tau N) b d g ij=
      1+-((6/25)*(N:ℝ)*mu^3*tau*g^2/distance b d ij)^2 := by
    unfold amplitude physicalK
    rw [div_pow]
    ring
  exact_mod_cast h

theorem physicalK_positive (mu tau : ℝ) (N : ℕ)
    (hmu : 0 < mu) (htau : 0 < tau) (hN : 1 ≤ N) : 0 < physicalK mu tau N := by
  have hn : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold physicalK
  positivity

theorem Qconn_eq (mu tau b d : ℝ) (N : ℕ) :
    Qconn mu tau b d N=physicalK mu tau N*contrast b d/4 := by
  unfold Qconn physicalK
  ring

theorem Qconn_positive (mu tau b d : ℝ) (N : ℕ)
    (hmu : 0 < mu) (htau : 0 < tau) (hb : 0 < b) (hd : 0 < d) (hN : 1 ≤ N) :
    0 < Qconn mu tau b d N := by
  rw [Qconn_eq]
  exact div_pos (mul_pos (physicalK_positive mu tau N hmu htau hN)
    (contrast_positive b d hb hd)) (by norm_num)

theorem physical_reference_limit (mu tau b d : ℝ) (N : ℕ)
    (hmu : 0 < mu) (htau : 0 < tau) (hb : 0 < b) (hd : 0 < d) (hN : 1 ≤ N) :
    Tendsto (fun g : ℝ => nativeNegativity (physicalK mu tau N) b d g/g^4)
      (𝓝[≠] 0) (𝓝 (Qconn mu tau b d N)) := by
  rw [Qconn_eq]
  exact reference_limit _ b d (physicalK_positive mu tau N hmu htau hN) hb hd

/-- Global and two independent local diagonal phases; their values may be
chosen separately at every g. No dynamical decomposition is assumed. -/
def phaseSpin (z : ℂ) (left right : Fin 2 → ℂ) (v : Spin) : Spin :=
  WithLp.toLp 2 (fun ij => z*left ij.1*right ij.2*v ij)

theorem phaseSpin_norm (z : ℂ) (left right : Fin 2 → ℂ) (v : Spin)
    (hz : ‖z‖=1) (hl : ∀ i, ‖left i‖=1) (hr : ∀ j, ‖right j‖=1) :
    ‖phaseSpin z left right v‖=‖v‖ := by
  have hs : ‖phaseSpin z left right v‖^2=‖v‖^2 := by
    rw [spin_norm_four, spin_norm_four]
    simp only [phaseSpin, PiLp.toLp_apply, norm_mul, hz, hl, hr, one_mul]
  nlinarith [norm_nonneg (phaseSpin z left right v), norm_nonneg v]

theorem phaseSpin_det (z : ℂ) (left right : Fin 2 → ℂ) (v : Spin) :
    spinDet (phaseSpin z left right v)=
      (z^2*left 0*left 1*right 0*right 1)*spinDet v := by
  simp only [spinDet, phaseSpin, PiLp.toLp_apply]
  ring

/-- Directly consumed post85 conditional bridge: WHEN the remaining changes
are unit-modulus global/local diagonal phases, the native readout is the
SAME one. This does not assert the source really has that decomposition. -/
theorem local_phase_nativeNegativity (k b d g : ℝ) (hp : 0 < mass k b d g)
    (z : ℂ) (left right : Fin 2 → ℂ)
    (hz : ‖z‖=1) (hl : ∀ i, ‖left i‖=1) (hr : ∀ j, ‖right j‖=1) :
    negativity (TwoQubit.partialTranspose
      (pureMatrix (phaseSpin z left right (normalizedSpin k b d g))))=
        nativeNegativity k b d g := by
  have hn : ‖phaseSpin z left right (normalizedSpin k b d g)‖=1 := by
    rw [phaseSpin_norm z left right _ hz hl hr, normalizedSpin_norm k b d g hp]
  rw [pure_negativity _ hn, nativeNegativity,
    pure_negativity _ (normalizedSpin_norm k b d g hp), phaseSpin_det]
  simp only [norm_mul, norm_pow, hz, hl, hr, one_pow, one_mul]

end SixBirdsQGGR.Literature.ActualSourceSignalErrorReturn.Reference
end

/-! ROOT's concrete Eq84/native-error return. Join AFTER the source-error
law and the independently normalized Reference component. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter
open scoped Topology InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualSourceSignalErrorReturn.PublishedReturn
open ActualFiniteRegulatorSourceNonzero
open ActualConnectedSourceReturn

/-- Exact units conversion of the PRE-SQUARE printed Eq84 factor, with
M=N m, mu=m c R/hbar, tau=c T/R and g=G N m/(c²R). This is scalar
reference algebra, not a claimed dilation of the actual evolution. -/
theorem original_eq84_factor (G m c hbar R T D : ℝ) (N : ℕ)
    (hc : c ≠ 0) (hh : hbar ≠ 0) (hR : R ≠ 0) (hD : D ≠ 0) :
    (6/25:ℝ)*(N:ℝ)*(m*c*R/hbar)^3*(c*T/R)*
        (G*(N:ℝ)*m/(c^2*R))^2/(D/R) =
      6*G^2*m^2*((N:ℝ)*m)^3*R*T/(25*hbar^3*D) := by
  field_simp [hc,hh,hR,hD]
  <;> ring

def referenceReadout (P : Model.Primitives) (b d : ℝ) (N : ℕ) (g : ℝ) : ℝ :=
  Reference.nativeNegativity (Reference.physicalK P.mu P.tau N) b d g

def referenceCoefficient (P : Model.Primitives) (b d : ℝ) (N : ℕ) : ℝ :=
  Reference.Qconn P.mu P.tau b d N

/-- Direct actual full-source versus literal normalized Eq84 comparison.
The positive coefficient and the reference limit are DERIVED, not supplied
as desired readout fields. The actual approximation hierarchy stays separate. -/
theorem actual_eq84_relative_error (P : Model.Primitives) {L b d : ℝ}
    (hL : 0 < L) (hd : 2 < d) (hb : d ≤ b) (N : ℕ) (hN : 1 ≤ N)
    (hInv : Return.actualNormInvariant P L hL.le
      (-b-d/2) (-d/2) (d/2) (b+d/2) ≠ 0) :
    (∀ᶠ g : ℝ in 𝓝[≠] 0, Source.kappa P L hL.le b d N/2*g^2 <
      |Source.readout P L hL.le b d N g-referenceReadout P b d N g|) ∧
    Tendsto (fun g => |Source.readout P L hL.le b d N g-referenceReadout P b d N g|/
      (referenceCoefficient P b d N*g^4)) (𝓝[≠] 0) atTop := by
  have hd0 : 0 < d := by linarith
  have hb0 : 0 < b := hd0.trans_le hb
  exact Source.actual_quartic_error P hL hd hb N hN hInv
    (referenceReadout P b d N) (referenceCoefficient P b d N)
    (referenceCoefficient P b d N)
    (Reference.Qconn_positive P.mu P.tau b d N P.mu_pos P.tau_pos hb0 hd0 hN)
    (Reference.physical_reference_limit P.mu P.tau b d N P.mu_pos P.tau_pos hb0 hd0 hN)

/-- The scalar discrepancy is also a lower bound on the actual normalized
two-qubit STATE error, with the same source and the same g. -/
theorem actual_eq84_state_error (P : Model.Primitives) {L b d : ℝ}
    (hL : 0 < L) (hd : 2 < d) (hb : d ≤ b) (N : ℕ) (hN : 1 ≤ N)
    (hInv : Return.actualNormInvariant P L hL.le
      (-b-d/2) (-d/2) (d/2) (b+d/2) ≠ 0) :
    ∀ᶠ g : ℝ in 𝓝[≠] 0, Source.kappa P L hL.le b d N/2*g^2 <
      dist (normalizedSpin P.tau_pos.le 1 (by norm_num)
        (Model.actualCoefficients P L hL.le) (Return.physicalModes b d) N g)
        (Reference.normalizedSpin (Reference.physicalK P.mu P.tau N) b d g) := by
  have hd0 : 0 < d := by linarith
  have hb0 : 0 < b := hd0.trans_le hb
  have hw : ∀ᶠ g : ℝ in 𝓝[≠] 0,
      ‖Reference.normalizedSpin (Reference.physicalK P.mu P.tau N) b d g‖=1 :=
    ((Reference.mass_eventually_positive (Reference.physicalK P.mu P.tau N) b d).filter_mono
      nhdsWithin_le_nhds).mono (fun g hg => Reference.normalizedSpin_norm _ b d g hg)
  exact Source.actual_state_error P hL hd hb N hN hInv
    (fun g => Reference.normalizedSpin (Reference.physicalK P.mu P.tau N) b d g)
    (Reference.Qconn P.mu P.tau b d N) hw
    (Reference.physical_reference_limit P.mu P.tau b d N P.mu_pos P.tau_pos hb0 hd0 hN)

def phasedReference (P : Model.Primitives) (b d : ℝ) (N : ℕ)
    (z : ℝ → ℂ) (left right : ℝ → Fin 2 → ℂ) (g : ℝ) : Spin :=
  Reference.phaseSpin (z g) (left g) (right g)
    (Reference.normalizedSpin (Reference.physicalK P.mu P.tau N) b d g)

/-- Even arbitrarily g-dependent local/global phases have the SAME earned
quartic native limit. This supplies no phase decomposition of actual U. -/
theorem phased_reference_limit (P : Model.Primitives) {b d : ℝ}
    (hb : 0 < b) (hd : 0 < d) (N : ℕ) (hN : 1 ≤ N)
    (z : ℝ → ℂ) (left right : ℝ → Fin 2 → ℂ)
    (hz : ∀ g, ‖z g‖=1) (hl : ∀ g i, ‖left g i‖=1) (hr : ∀ g j, ‖right g j‖=1) :
    Tendsto (fun g => negativity (TwoQubit.partialTranspose
      (ActualSourceOperationReturn.PureNegativity.pureMatrix
        (phasedReference P b d N z left right g)))/g^4)
      (𝓝[≠] 0) (𝓝 (referenceCoefficient P b d N)) := by
  have h := Reference.physical_reference_limit P.mu P.tau b d N
    P.mu_pos P.tau_pos hb hd hN
  apply h.congr'
  filter_upwards [(Reference.mass_eventually_positive (Reference.physicalK P.mu P.tau N) b d).filter_mono
    nhdsWithin_le_nhds] with g hg
  rw [show negativity (TwoQubit.partialTranspose
      (ActualSourceOperationReturn.PureNegativity.pureMatrix (phasedReference P b d N z left right g))) =
      Reference.nativeNegativity (Reference.physicalK P.mu P.tau N) b d g from
    Reference.local_phase_nativeNegativity _ b d g hg (z g) (left g) (right g)
      (hz g) (hl g) (hr g)]

/-- No choice of the stipulated local phases repairs the state/readout
discrepancy at quartic accuracy on a fixed nonzero actual source. -/
theorem actual_phased_reference_error (P : Model.Primitives) {L b d : ℝ}
    (hL : 0 < L) (hd : 2 < d) (hb : d ≤ b) (N : ℕ) (hN : 1 ≤ N)
    (hInv : Return.actualNormInvariant P L hL.le
      (-b-d/2) (-d/2) (d/2) (b+d/2) ≠ 0)
    (z : ℝ → ℂ) (left right : ℝ → Fin 2 → ℂ)
    (hz : ∀ g, ‖z g‖=1) (hl : ∀ g i, ‖left g i‖=1) (hr : ∀ g j, ‖right g j‖=1) :
    (∀ᶠ g : ℝ in 𝓝[≠] 0, Source.kappa P L hL.le b d N/2*g^2 <
      dist (normalizedSpin P.tau_pos.le 1 (by norm_num)
        (Model.actualCoefficients P L hL.le) (Return.physicalModes b d) N g)
        (phasedReference P b d N z left right g)) ∧
    Tendsto (fun g => |Source.readout P L hL.le b d N g-
      negativity (TwoQubit.partialTranspose (ActualSourceOperationReturn.PureNegativity.pureMatrix
        (phasedReference P b d N z left right g)))|/(referenceCoefficient P b d N*g^4))
      (𝓝[≠] 0) atTop := by
  have hd0 : 0 < d := by linarith
  have hb0 : 0 < b := hd0.trans_le hb
  have hp := phased_reference_limit P hb0 hd0 N hN z left right hz hl hr
  have hw : ∀ᶠ g : ℝ in 𝓝[≠] 0, ‖phasedReference P b d N z left right g‖=1 := by
    filter_upwards [(Reference.mass_eventually_positive (Reference.physicalK P.mu P.tau N) b d).filter_mono
      nhdsWithin_le_nhds] with g hg
    exact (Reference.phaseSpin_norm (z g) (left g) (right g) _ (hz g) (hl g) (hr g)).trans
      (Reference.normalizedSpin_norm _ b d g hg)
  refine ⟨Source.actual_state_error P hL hd hb N hN hInv _ _ hw hp,?_⟩
  exact (Source.actual_quartic_error P hL hd hb N hN hInv _ _ _
    (Reference.Qconn_positive P.mu P.tau b d N P.mu_pos P.tau_pos hb0 hd0 hN) hp).2

/-- Final original sharp-sphere family: a fixed exterior/source before all
finite cutoff minima, actual positive Born event, unbounded Eq84-relative
error, and a second-order state-error floor against EVERY allowed local
phase choice. No output/nonzero/desired approximation premise is supplied. -/
theorem sphere_source_published_signal_error {mu tau b d : ℝ}
    (hmu : 0 < mu) (htau : 0 < tau) (hd : 2 < d) (hb : d ≤ b)
    (Bminimum : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ B, ∃ hB : 0 < B, Bminimum ≤ B ∧
      ∀ M : ℝ, 0 ≤ M → ∃ L, ∃ hL : 0 < L, L ∈ Ioo M (M+1) ∧
        let P := Moments.spherePrimitives (b := b) (d := d) hmu htau hB Moments.standardExterior
        0 < Source.kappa P L hL.le b d N ∧
        (∀ᶠ g : ℝ in 𝓝[≠] 0, 0 < ‖successfulSpin P.tau_pos.le 1 (by norm_num)
          (Model.actualCoefficients P L hL.le) (Return.physicalModes b d) N g‖^2) ∧
        Tendsto (fun g => |Source.readout P L hL.le b d N g-referenceReadout P b d N g|/
          (referenceCoefficient P b d N*g^4)) (𝓝[≠] 0) atTop ∧
        ∀ z : ℝ → ℂ, ∀ left right : ℝ → Fin 2 → ℂ,
          (∀ g, ‖z g‖=1) → (∀ g i, ‖left g i‖=1) → (∀ g j, ‖right g j‖=1) →
          ∀ᶠ g : ℝ in 𝓝[≠] 0, Source.kappa P L hL.le b d N/2*g^2 <
            dist (normalizedSpin P.tau_pos.le 1 (by norm_num)
              (Model.actualCoefficients P L hL.le) (Return.physicalModes b d) N g)
              (phasedReference P b d N z left right g) := by
  obtain ⟨B,hB,hBmin,hfamily⟩ :=
    Return.sphere_source_native_arbitrarily_fine hmu htau hd hb Bminimum N hN
  refine ⟨B,hB,hBmin,?_⟩
  intro M hM
  obtain ⟨L,hL,hLM,hInv,hevent⟩ := hfamily M hM
  let P := Moments.spherePrimitives (b := b) (d := d) hmu htau hB Moments.standardExterior
  refine ⟨L,hL,hLM,(Source.actual_second_law P hL hd hb N hN hInv).1,
    hevent.mono (fun g hg => hg.1),(actual_eq84_relative_error P hL hd hb N hN hInv).2,?_⟩
  intro z left right hz hl hr
  exact (actual_phased_reference_error P hL hd hb N hN hInv z left right hz hl hr).1

end SixBirdsQGGR.Literature.ActualSourceSignalErrorReturn.PublishedReturn
end
