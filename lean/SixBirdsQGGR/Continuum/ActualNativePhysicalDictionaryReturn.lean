import SixBirdsQGGR.Continuum.ActualNativeReferenceReturn
import SixBirdsQGGR.Continuum.ActualPhysicalCKFamily

/-!
P6727 SOURCE CONSTRUCTION ONLY. ROOT owns compilation, dependency admission,
axiom checking and all credit. In particular the P6717 logical import denotes
the proposed physical013 parent until ROOT qualifies that exact source.

Every compared readout below is an actual P6715/P6712 prepared readout on the
original source collar. Source differentiation is ordinary differentiation at
each fixed bounded A_(B,d). Native j->infinity is taken at FIXED physical d;
only its resulting value/derivative is sent through d->infinity. No joint
growing-operator estimate or differentiated physical-limit function is used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Filter Topology Set
open scoped BigOperators InnerProductSpace ContDiff

namespace SixBirdsQGGR.Continuum.P6727
open C2AmbientLorentzChartConnection P6651

abbrev Observable := P6717.Observable
abbrev Ball := P6717.Ball
abbrev Source := P6614.SpinTwoSource
abbrev Kind := P6703.MarginalKind

/-- Selected before s: the actual local-Weyl observable, not a fitted scalar. -/
abbrev A (B : Ball) (hbar : ℝ) (d : ℕ) : Observable :=
  P6717.actualObservable B hbar d

abbrev selfAdjoint (B : Ball) (hbar : ℝ) (d : ℕ) : IsSelfAdjoint (A B hbar d) :=
  P6717.actualObservable_selfAdjoint B hbar d

abbrev n (B : Ball) (hbar : ℝ) (d j : ℕ) : ℕ := P6715.stage (A B hbar d) j
abbrev npos (B : Ball) (hbar : ℝ) (d j : ℕ) : 0<n B hbar d j :=
  P6715.stage_positive (A B hbar d) j
abbrev nscale (B : Ball) (hbar : ℝ) (d j : ℕ) :
    40*‖A B hbar d‖≤(n B hbar d j : ℝ) :=
  P6715.stage_scale (A B hbar d) j

theorem native_moment_eq_actual (s : Source) (B : Ball) (hbar : ℝ) (d : ℕ) :
    P6715.nativeMoment s (A B hbar d) (selfAdjoint B hbar d) =
      P6717.sourceMoment (A B hbar d) s := by
  funext e
  exact P6715.native_moment_is_original_operator_expectation s _ _ e

/-- Derivative uniqueness identifies the two independently constructed jets. -/
theorem native_slope_eq_actual (s : Source) (B : Ball) (hbar : ℝ) (d : ℕ) :
    P6715.nativeMomentSlope s (A B hbar d) (selfAdjoint B hbar d) =
      P6717.sourceSlope (A B hbar d) s := by
  have h := P6715.native_moment_derivative s (A B hbar d) (selfAdjoint B hbar d)
  rw [native_moment_eq_actual] at h
  exact h.unique (P6717.actual_source_derivative _ (selfAdjoint B hbar d) s)

/-- Centering is earned on the SAME original normalized Fock state at zero. -/
theorem native_vacuum_centered (s : Source) (B : Ball) (hbar : ℝ) (d : ℕ) :
    P6715.nativeMoment s (A B hbar d) (selfAdjoint B hbar d) 0=0 := by
  rw [native_moment_eq_actual]
  have h0 : P6648.stateFock s 0=P6648.vacuumFock := by
    simp [P6648.stateFock,P6648.normalization]
  simp only [P6717.sourceMoment,h0,P6717.actualObservable_vacuum,Complex.zero_re]

def selected (s : Source) (B : Ball) (hbar : ℝ) (d j : ℕ)
    (offset e : ℝ) : ℝ :=
  P6715.comparedSelectedArea s (A B hbar d) (selfAdjoint B hbar d)
    (n B hbar d j) (npos B hbar d j) (nscale B hbar d j) offset e

def entropy (kind : Kind) (s : Source) (B : Ball) (hbar GN v4 : ℝ)
    (hv4 : 0<v4) (M : ℝ) (hM : 0<M) (d j : ℕ) (offset e : ℝ) : ℝ :=
  P6715.comparedEntropy kind s hbar GN v4 hv4 M hM
    (A B hbar d) (selfAdjoint B hbar d)
    (n B hbar d j) (npos B hbar d j) (nscale B hbar d j) offset e

/-- The admitted collar contains a real neighborhood of zero. Thus the
literal prepared formulas, not just their artificial extensions, determine
the ordinary source derivatives used here. -/
theorem preparation_collar_is_neighborhood (s : Source) (hbar GN : ℝ) :
    ∀ᶠ e : ℝ in 𝓝 0, |e|≤P6639.sourceInterval s hbar GN := by
  have h : ∀ᶠ e : ℝ in 𝓝 0, |e|<P6639.sourceInterval s hbar GN :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds
      (by
        change |(0 : ℝ)|<P6639.sourceInterval s hbar GN
        simpa only [abs_zero] using P6639.sourceInterval_positive s hbar GN)
  exact h.mono (fun _ he => he.le)

/-- Exact original density subtraction, retained literally. -/
theorem selected_literal_readout (s : Source) (B : Ball) (hbar : ℝ)
    (d j : ℕ) (offset e : ℝ) :
    selected s B hbar d j offset e =
      P6703.actualSelectedHarlow s (A B hbar d) (selfAdjoint B hbar d)
        (n B hbar d j) (npos B hbar d j) (nscale B hbar d j) e-
      P6703.areaDensity*((n B hbar d j : ℝ)*P6703.volumeReference)+offset := rfl

/-- The ordinary curve is the LITERAL prepared marginal entropy on the
admitted preparation collar, before any differentiation or limit. -/
theorem entropy_on_preparation_collar (kind : Kind) (s : Source) (B : Ball)
    (hbar GN v4 : ℝ) (hv4 : 0<v4) (M : ℝ) (hM : 0<M)
    (d j : ℕ) (offset e : ℝ) (he : |e|≤P6639.sourceInterval s hbar GN) :
    entropy kind s B hbar GN v4 hv4 M hM d j offset e =
      P6715.preparedEntropy kind s hbar GN e v4 hv4 he M hM
        (A B hbar d) (selfAdjoint B hbar d)
        (n B hbar d j) (npos B hbar d j) (nscale B hbar d j)-
          (n B hbar d j : ℝ)*P6715.referenceEntropy kind+offset := by
  simp only [entropy,P6715.comparedEntropy,P6715.preparedEntropyCurve,dif_pos he]

theorem original_volume_counterterms (B : Ball) (hbar : ℝ) (d j : ℕ) :
    P6703.volumeReference=(9/20 : ℝ) ∧
    P6703.areaDensity*((n B hbar d j : ℝ)*P6703.volumeReference)=
      (n B hbar d j : ℝ)*P6715.referenceEntropy .area ∧
    P6703.bulkDensity*((n B hbar d j : ℝ)*P6703.volumeReference)=
      (n B hbar d j : ℝ)*P6715.referenceEntropy .bulk ∧
    (P6703.areaDensity+P6703.bulkDensity)*
        ((n B hbar d j : ℝ)*P6703.volumeReference)=
      (n B hbar d j : ℝ)*P6715.referenceEntropy .boundary :=
  ⟨rfl,P6715.original_counterterms (n B hbar d j)⟩

/-- Native limit at fixed d. Both slope identification and centering are
proved above; neither is an extra physical applicability premise. -/
theorem selected_native_limit (s : Source) (B : Ball) (hbar : ℝ)
    (d : ℕ) (offset : ℝ) :
    Tendsto (fun j => selected s B hbar d j offset 0) atTop (𝓝 offset) ∧
    Tendsto (fun j => deriv (selected s B hbar d j offset) 0) atTop
      (𝓝 (-P6715.beta*P6717.sourceSlope (A B hbar d) s)) := by
  simpa only [selected,n,npos,nscale,native_slope_eq_actual] using
    P6715.selected_area_reference_jet_limit s (A B hbar d)
      (selfAdjoint B hbar d) (native_vacuum_centered s B hbar d) offset

theorem entropy_native_limit (kind : Kind) (s : Source) (B : Ball)
    (hbar GN v4 : ℝ) (hv4 : 0<v4) (M : ℝ) (hM : 0<M)
    (d : ℕ) (offset : ℝ) :
    Tendsto (fun j => entropy kind s B hbar GN v4 hv4 M hM d j offset 0)
      atTop (𝓝 offset) ∧
    Tendsto (fun j => deriv (entropy kind s B hbar GN v4 hv4 M hM d j offset) 0)
      atTop (𝓝 (P6715.responseCoefficient kind*P6717.sourceSlope (A B hbar d) s)) := by
  simpa only [entropy,n,npos,nscale,native_slope_eq_actual] using
    P6715.actual_native_reference_jet_limit kind s hbar GN v4 hv4 M hM
      (A B hbar d) (selfAdjoint B hbar d)
      (native_vacuum_centered s B hbar d) offset

theorem original_coefficients (hbar : ℝ) (hhbar : 0<hbar) :
    P6715.beta*(Real.pi/(hbar*Real.log 3))=2*Real.pi/hbar ∧
    P6703.energyUnit hbar*(Real.pi/(hbar*Real.log 3))=1 := by
  have hlog : Real.log (3 : ℝ)≠0 := (Real.log_pos (by norm_num : (1 : ℝ)<3)).ne'
  constructor
  · unfold P6715.beta
    field_simp [hhbar.ne',hlog]
    <;> ring
  · unfold P6703.energyUnit
    field_simp [hhbar.ne',hlog,Real.pi_ne_zero]
    <;> ring

/-- Actual Harlow/mincut j1 return, with its original negative sign.
The inner limUnder is justified separately for EVERY fixed d. -/
theorem selected_sequential_return (s : Source) (B : Ball) (hbar : ℝ)
    (hhbar : 0<hbar) (offset : ℝ) :
    Tendsto (fun d : ℕ => _root_.limUnder atTop
      (fun j => selected s B hbar d j offset 0)) atTop (𝓝 offset) ∧
    Tendsto (fun d : ℕ => _root_.limUnder atTop
      (fun j => deriv (selected s B hbar d j offset) 0)) atTop
        (𝓝 (-(2*Real.pi/hbar)*
          P6658Source.ckEnergy s hbar B.origin B.time B.space B.radius)) := by
  constructor
  · have he (d : ℕ) := (selected_native_limit s B hbar d offset).1.limUnder_eq
    simpa only [he] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => offset) atTop (𝓝 offset))
  · have h := (P6717.actual_ck_tendsto B hbar hhbar s).const_mul (-P6715.beta)
    have hc := (original_coefficients hbar hhbar).1
    have he : -P6715.beta*((Real.pi/(hbar*Real.log 3))*
        P6658Source.ckEnergy s hbar B.origin B.time B.space B.radius)=
        -(2*Real.pi/hbar)*P6658Source.ckEnergy s hbar B.origin B.time B.space B.radius := by
      rw [← mul_assoc,neg_mul,hc]
    rw [he] at h
    apply h.congr'
    exact Eventually.of_forall (fun d => (selected_native_limit s B hbar d offset).2.limUnder_eq.symm)

/-- ALL THREE actual correlated marginal entropy jets, including zero total
boundary first jet. The selected Harlow readout remains a separate function. -/
theorem entropy_sequential_return (kind : Kind) (s : Source) (B : Ball)
    (hbar GN v4 : ℝ) (hhbar : 0<hbar) (hv4 : 0<v4)
    (M : ℝ) (hM : 0<M) (offset : ℝ) :
    Tendsto (fun d : ℕ => _root_.limUnder atTop
      (fun j => entropy kind s B hbar GN v4 hv4 M hM d j offset 0)) atTop (𝓝 offset) ∧
    Tendsto (fun d : ℕ => _root_.limUnder atTop
      (fun j => deriv (entropy kind s B hbar GN v4 hv4 M hM d j offset) 0)) atTop
        (𝓝 (P6715.responseCoefficient kind*(Real.pi/(hbar*Real.log 3))*
          P6658Source.ckEnergy s hbar B.origin B.time B.space B.radius)) := by
  constructor
  · have he (d : ℕ) := (entropy_native_limit kind s B hbar GN v4 hv4 M hM d offset).1.limUnder_eq
    simpa only [he] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => offset) atTop (𝓝 offset))
  · have h := (P6717.actual_ck_tendsto B hbar hhbar s).const_mul
      (P6715.responseCoefficient kind)
    simp only [← mul_assoc] at h
    apply h.congr'
    exact Eventually.of_forall (fun d =>
      (entropy_native_limit kind s B hbar GN v4 hv4 M hM d offset).2.limUnder_eq.symm)

theorem bulk_entropy_sequential_return (s : Source) (B : Ball)
    (hbar GN v4 : ℝ) (hhbar : 0<hbar) (hv4 : 0<v4) (M : ℝ) (hM : 0<M) :
    Tendsto (fun d : ℕ => _root_.limUnder atTop
      (fun j => entropy .bulk s B hbar GN v4 hv4 M hM d j 0 0)) atTop (𝓝 0) ∧
    Tendsto (fun d : ℕ => _root_.limUnder atTop
      (fun j => deriv (entropy .bulk s B hbar GN v4 hv4 M hM d j 0) 0)) atTop
        (𝓝 ((2*Real.pi/hbar)*
          P6658Source.ckEnergy s hbar B.origin B.time B.space B.radius)) := by
  have h := entropy_sequential_return .bulk s B hbar GN v4 hhbar hv4 M hM 0
  simpa only [P6715.responseCoefficient,(original_coefficients hbar hhbar).1] using h

/-- Actual centered fixed-reference modular readout, extended off the
physical collar only for ordinary derivative notation. Reference is fixed
before e; it is NOT the logarithm of the interacting source output. -/
def modular (kind : Kind) (s : Source) (B : Ball) (hbar GN v4 : ℝ)
    (hv4 : 0<v4) (M : ℝ) (hM : 0<M) (d j : ℕ) (e : ℝ) : ℝ :=
  if he : |e|≤P6639.sourceInterval s hbar GN then
    P6715.preparedReferenceModular kind s hbar GN e v4 hv4 he M hM
      (A B hbar d) (selfAdjoint B hbar d)
      (n B hbar d j) (npos B hbar d j) (nscale B hbar d j)-
        (n B hbar d j : ℝ)*P6715.referenceEntropy kind
  else P6715.responseCoefficient kind*
    P6715.nativeMoment s (A B hbar d) (selfAdjoint B hbar d) e

theorem modular_on_preparation_collar (kind : Kind) (s : Source) (B : Ball)
    (hbar GN v4 : ℝ) (hv4 : 0<v4) (M : ℝ) (hM : 0<M)
    (d j : ℕ) (e : ℝ) (he : |e|≤P6639.sourceInterval s hbar GN) :
    modular kind s B hbar GN v4 hv4 M hM d j e =
      P6715.preparedReferenceModular kind s hbar GN e v4 hv4 he M hM
        (A B hbar d) (selfAdjoint B hbar d)
        (n B hbar d j) (npos B hbar d j) (nscale B hbar d j)-
          (n B hbar d j : ℝ)*P6715.referenceEntropy kind := by
  simp only [modular,dif_pos he]

theorem modular_exact (kind : Kind) (s : Source) (B : Ball)
    (hbar GN v4 : ℝ) (hv4 : 0<v4) (M : ℝ) (hM : 0<M) (d j : ℕ) (e : ℝ) :
    modular kind s B hbar GN v4 hv4 M hM d j e =
      P6715.responseCoefficient kind*P6715.nativeMoment s
        (A B hbar d) (selfAdjoint B hbar d) e := by
  unfold modular
  split_ifs with he
  · exact P6715.actual_prepared_reference_modular_exact kind s hbar GN e v4 hv4 he M hM _ _ _ _ _
  · rfl

theorem modular_ordinary_jet (kind : Kind) (s : Source) (B : Ball)
    (hbar GN v4 : ℝ) (hv4 : 0<v4) (M : ℝ) (hM : 0<M) (d j : ℕ) :
    modular kind s B hbar GN v4 hv4 M hM d j 0=0 ∧
    HasDerivAt (modular kind s B hbar GN v4 hv4 M hM d j)
      (P6715.responseCoefficient kind*P6717.sourceSlope (A B hbar d) s) 0 := by
  constructor
  · rw [modular_exact,native_vacuum_centered,mul_zero]
  · have h := (P6715.native_moment_derivative s (A B hbar d)
      (selfAdjoint B hbar d)).const_mul (P6715.responseCoefficient kind)
    rw [native_slope_eq_actual] at h
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall (fun e => modular_exact kind s B hbar GN v4 hv4 M hM d j e)

/-- D3 centered occupation excess is the coordinate nativeMoment. Multiplying
by its original energyUnit returns an action-valued CK generator READOUT.
Only its zeroth and ordinary first source jets are sent to the physical limit. -/
def action (s : Source) (B : Ball) (hbar : ℝ) (d : ℕ) (e : ℝ) : ℝ :=
  P6703.energyUnit hbar*P6715.nativeMoment s (A B hbar d) (selfAdjoint B hbar d) e

theorem bulk_modular_action_units (s : Source) (B : Ball)
    (hbar GN v4 : ℝ) (hhbar : 0<hbar) (hv4 : 0<v4)
    (M : ℝ) (hM : 0<M) (d j : ℕ) (e : ℝ) :
    modular .bulk s B hbar GN v4 hv4 M hM d j e=
      (2*Real.pi/hbar)*action s B hbar d e := by
  rw [modular_exact]
  exact (P6715.original_energy_units hbar
    (P6715.nativeMoment s (A B hbar d) (selfAdjoint B hbar d) e) hhbar.ne').symm

theorem bulk_modular_sequential_return (s : Source) (B : Ball)
    (hbar GN v4 : ℝ) (hhbar : 0<hbar) (hv4 : 0<v4) (M : ℝ) (hM : 0<M) :
    Tendsto (fun d : ℕ => _root_.limUnder atTop
      (fun j => modular .bulk s B hbar GN v4 hv4 M hM d j 0)) atTop (𝓝 0) ∧
    Tendsto (fun d : ℕ => _root_.limUnder atTop
      (fun j => deriv (modular .bulk s B hbar GN v4 hv4 M hM d j) 0)) atTop
        (𝓝 ((2*Real.pi/hbar)*P6658Source.ckEnergy s hbar B.origin B.time B.space B.radius)) := by
  have hv (d j : ℕ) := (modular_ordinary_jet .bulk s B hbar GN v4 hv4 M hM d j).1
  have hd (d j : ℕ) := (modular_ordinary_jet .bulk s B hbar GN v4 hv4 M hM d j).2.deriv
  have hvlim (d : ℕ) : Tendsto
      (fun j : ℕ => modular .bulk s B hbar GN v4 hv4 M hM d j 0) atTop (𝓝 0) := by
    simpa only [hv] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hdlim (d : ℕ) : Tendsto
      (fun j : ℕ => deriv (modular .bulk s B hbar GN v4 hv4 M hM d j) 0) atTop
      (𝓝 (P6715.responseCoefficient .bulk*P6717.sourceSlope (A B hbar d) s)) := by
    simpa only [hd] using (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => P6715.responseCoefficient .bulk*P6717.sourceSlope (A B hbar d) s)
      atTop (𝓝 (P6715.responseCoefficient .bulk*P6717.sourceSlope (A B hbar d) s)))
  have hveq (d : ℕ) := (hvlim d).limUnder_eq
  have hdeq (d : ℕ) := (hdlim d).limUnder_eq
  have hcoeff := (original_coefficients hbar hhbar).1
  constructor
  · simpa only [hveq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · simp only [hdeq]
    have h := (P6717.actual_ck_tendsto B hbar hhbar s).const_mul P6715.beta
    simpa only [P6715.responseCoefficient,← mul_assoc,hcoeff] using h

theorem action_physical_jet_return (s : Source) (B : Ball) (hbar : ℝ)
    (hhbar : 0<hbar) :
    (∀ d,action s B hbar d 0=0) ∧
    (∀ d,HasDerivAt (action s B hbar d)
      (P6703.energyUnit hbar*P6717.sourceSlope (A B hbar d) s) 0) ∧
    Tendsto (fun d => deriv (action s B hbar d) 0) atTop
      (𝓝 (P6658Source.ckEnergy s hbar B.origin B.time B.space B.radius)) := by
  have hd (d : ℕ) : HasDerivAt (action s B hbar d)
      (P6703.energyUnit hbar*P6717.sourceSlope (A B hbar d) s) 0 := by
    simpa only [action,native_slope_eq_actual] using
      (P6715.native_moment_derivative s (A B hbar d) (selfAdjoint B hbar d)).const_mul
        (P6703.energyUnit hbar)
  refine ⟨fun d => by rw [action,native_vacuum_centered,mul_zero],hd,?_⟩
  have he (d : ℕ) := (hd d).deriv
  have h := (P6717.actual_ck_tendsto B hbar hhbar s).const_mul (P6703.energyUnit hbar)
  simpa only [he,← mul_assoc,(original_coefficients hbar hhbar).2,one_mul] using h

/-- The physical outer return has exactly the original center, future-unit
frame and CK integral. The Ball and A_(B,d) selectors contain no source. -/
theorem every_original_ball_bulk_and_action_return
    (s : Source) (o u : P6614.Coord) (hu : P1484.FutureUnit u)
    (r : ℝ) (hr : 0<r) (hbar GN v4 : ℝ) (hhbar : 0<hbar)
    (hv4 : 0<v4) (M : ℝ) (hM : 0<M) :
    let B := P6717.originalBall o u hu r hr
    (Tendsto (fun d : ℕ => _root_.limUnder atTop
      (fun j => entropy .bulk s B hbar GN v4 hv4 M hM d j 0 0)) atTop (𝓝 0)) ∧
    (Tendsto (fun d : ℕ => _root_.limUnder atTop
      (fun j => deriv (entropy .bulk s B hbar GN v4 hv4 M hM d j 0) 0)) atTop
        (𝓝 ((2*Real.pi/hbar)*P6658Source.ckEnergy s hbar o u (P6702.spatialFrame o u) r))) ∧
    (Tendsto (fun d => deriv (action s B hbar d) 0) atTop
      (𝓝 (P6658Source.ckEnergy s hbar o u (P6702.spatialFrame o u) r))) := by
  dsimp only
  have hb := bulk_entropy_sequential_return s (P6717.originalBall o u hu r hr)
    hbar GN v4 hhbar hv4 M hM
  have ha := (action_physical_jet_return s (P6717.originalBall o u hu r hr) hbar hhbar).2.2
  have h := And.intro hb.1 (And.intro hb.2 ha)
  simpa only [P6717.originalBall_origin,P6717.originalBall_time,P6717.originalBall_space,
    show (P6717.originalBall o u hu r hr).radius=r from rfl] using h

/-- Exact SAME-area first jet from the already constructed volume root. This
does not presume the entropy-area identity being proved by the next theorem. -/
theorem physical_area_ordinary_jet (s : Source) (hbar GN : ℝ)
    (hhbar : 0<hbar) (hGN : 0<GN)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (p : P6674.Family) (r : ℝ) (R : ℝ → ℝ)
    (hR : P6702.SelectedRadius s hbar GN G hG hGc ρ p r R) :
    HasDerivAt (fun e => (1/(4*GN*hbar))*P6683.originalArea s hbar GN G hG hGc (p,r) R e)
      (-(2*Real.pi/hbar)*P6658Source.ckEnergy s hbar
        (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceSpace p) r) 0 := by
  have h := P6658Source.actual_eta_weightedEinstein_same_source s hbar GN hhbar hGN
    (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceSpace p) r
  have he : (1/(4*GN*hbar))*P6683.areaDerivative s hbar GN (p,r)=
      -(2*Real.pi/hbar)*P6658Source.ckEnergy s hbar
        (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceSpace p) r := by
    change (1/(4*GN*hbar))*(-P6658Source.weightedGeometricEinsteinJet s hbar GN
      (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceSpace p) r)=_
    linarith [h]
  simpa only [he] using hR.2.1.const_mul (1/(4*GN*hbar))

/-- The literal selected native Harlow zeroth/ordinary first source jet
returns to THIS original physical area on THIS SAME G/rho/volume root. -/
theorem selected_actual_physical_area_return (s : Source) (hbar GN : ℝ)
    (hhbar : 0<hbar) (hGN : 0<GN)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (p : P6674.Family) (hL : P6656.FutureLorentz p.2)
    (r : ℝ) (hr : 0<r) (R : ℝ → ℝ)
    (hR : P6702.SelectedRadius s hbar GN G hG hGc ρ p r R) :
    let B : Ball := ⟨p,hL,r,hr⟩
    let area : ℝ → ℝ := fun e =>
      (1/(4*GN*hbar))*P6683.originalArea s hbar GN G hG hGc (p,r) R e
    Tendsto (fun d : ℕ => _root_.limUnder atTop
      (fun j => selected s B hbar d j (area 0) 0)) atTop (𝓝 (area 0)) ∧
    Tendsto (fun d : ℕ => _root_.limUnder atTop
      (fun j => deriv (selected s B hbar d j (area 0)) 0)) atTop (𝓝 (deriv area 0)) := by
  dsimp only
  have h := selected_sequential_return s (⟨p,hL,r,hr⟩ : Ball) hbar hhbar
    ((1/(4*GN*hbar))*P6683.originalArea s hbar GN G hG hGc (p,r) R 0)
  have hd := (physical_area_ordinary_jet s hbar GN hhbar hGN G hG hGc ρ p r R hR).deriv
  simpa only [hd,P6717.Ball.origin,P6717.Ball.time,P6717.Ball.space] using h

/-- SAME original compact-family geometry and all its native branches are
constructed first. The actual dictionary return is then attached at EVERY
admitted ball; no hR/metric/area target field is supplied by the caller. Original
B_i are retained as the supplied physical first law only, at their old scope. -/
theorem actual_dictionary_same_geometry_local_return
    (s : Source) (hbar GN v4 : ℝ) (hhbar : 0<hbar) (hGN : 0<GN)
    (hv4 : 0<v4) (M : ℝ) (hM : 0<M)
    (K : Set P6674.Family) (hK : IsCompact K)
    (hL : ∀ p∈K,P6656.FutureLorentz p.2) :
    ∃ (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (ρ : ℝ),
      0<ρ ∧
      (∀ p∈K,∀ e : ℝ,|e|≤P6639.sourceInterval s hbar GN →
        P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e)) ∧
      P6702.NativeBranches s hbar GN G hG hGc ρ K ∧
      ∀ (p : P6674.Family) (hp : p∈K),∃ R : ℝ → ℝ → ℝ,
        (∀ r : ℝ,0<r → r<ρ → P6702.SelectedRadius s hbar GN G hG hGc ρ p r (R r)) ∧
        (P6702.einsteinForm s hbar GN (P6674.referenceOrigin p)+(0 : ℝ) • P1484.lorentz=
          (8*Real.pi*GN) • P6702.stressForm s hbar (P6674.referenceOrigin p)) ∧
        ∀ (r : ℝ) (hr : 0<r), r<ρ →
          let B : Ball := ⟨p,hL p hp,r,hr⟩
          let area : ℝ → ℝ := fun e =>
            (1/(4*GN*hbar))*P6683.originalArea s hbar GN G hG hGc (p,r) (R r) e
          (Tendsto (fun d : ℕ => _root_.limUnder atTop
            (fun j => selected s B hbar d j (area 0) 0)) atTop (𝓝 (area 0))) ∧
          (Tendsto (fun d : ℕ => _root_.limUnder atTop
            (fun j => deriv (selected s B hbar d j (area 0)) 0)) atTop (𝓝 (deriv area 0))) ∧
          (Tendsto (fun d : ℕ => _root_.limUnder atTop
            (fun j => entropy .bulk s B hbar GN v4 hv4 M hM d j 0 0)) atTop (𝓝 0)) ∧
          (Tendsto (fun d : ℕ => _root_.limUnder atTop
            (fun j => deriv (entropy .bulk s B hbar GN v4 hv4 M hM d j 0) 0)) atTop
              (𝓝 ((2*Real.pi/hbar)*P6658Source.ckEnergy s hbar B.origin B.time B.space r))) ∧
          (Tendsto (fun d : ℕ => _root_.limUnder atTop
            (fun j => deriv (modular .bulk s B hbar GN v4 hv4 M hM d j) 0)) atTop
              (𝓝 ((2*Real.pi/hbar)*P6658Source.ckEnergy s hbar B.origin B.time B.space r))) ∧
          ∀ SIR : ℝ → ℝ,
            HasDerivAt SIR ((2*Real.pi/hbar)*P6658Source.ckEnergy s hbar
              B.origin B.time B.space r) 0 →
            HasDerivAt (fun e => area e+SIR e) 0 0 := by
  obtain ⟨G,hG,hGc,ρ,hρ,hchart,hbranches,hphysical⟩ :=
    P6702.actual_native_geometric_local_return s hbar GN hhbar hGN K hK hL
  refine ⟨G,hG,hGc,ρ,hρ,hchart,hbranches,?_⟩
  intro p hp
  obtain ⟨R,hR,hArea,hCK,hEinstein,hBi⟩ := hphysical p hp
  refine ⟨R,hR,hEinstein,?_⟩
  intro r hr hrρ
  dsimp only
  have hselected := selected_actual_physical_area_return s hbar GN hhbar hGN
    G hG hGc ρ p (hL p hp) r hr (R r) (hR r hr hrρ)
  have hbulk := bulk_entropy_sequential_return s (⟨p,hL p hp,r,hr⟩ : Ball)
    hbar GN v4 hhbar hv4 M hM
  have hmod := bulk_modular_sequential_return s (⟨p,hL p hp,r,hr⟩ : Ball)
    hbar GN v4 hhbar hv4 M hM
  exact ⟨hselected.1,hselected.2,hbulk.1,hbulk.2,hmod.2,
    fun SIR hSIR => hBi r hr hrρ SIR hSIR⟩

/-!
SCOPE: named original P6515/P6614 flatLambda0 metric/source; actual original
admitted sources and finite regional preparation; all finite Weyl protocols
selected before s; ordinary zero/first source jets; fixed-d native limit first,
physical d limit second. Final compact-family G/rho/native volume/boundary/R0
payload is exactly the existing accepted P6702 output.

This is not h_new, general MSS/nonzeroLambda/constantLambda, nonlinear/global,
full RN-Haar outside the prepared span, sampler/inverse-decoder exchange or a
finite-relative-entropy theorem. Those required original duties remain open
where consumed. The supplied B_i first law is not a newly demanded derivation.
No original milestone/count promotion or checked-import claim is made here.
-/
end SixBirdsQGGR.Continuum.P6727
end
