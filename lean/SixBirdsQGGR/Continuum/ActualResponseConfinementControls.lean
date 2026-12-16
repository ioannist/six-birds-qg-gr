import SixBirdsQGGR.Continuum.ActualResponseConfinement
import SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn

/-! P6600 SOURCE CANDIDATE. ROOT alone compiles and qualifies this file.
One finite-orbit law, instantiated on the literal original finite YZ responses.
No result here is a foreclosure of joint geometric/sampler refinement. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators Classical

namespace SixBirdsQGGR.Continuum.ActualResponseConfinementControls
open ActualResponseConfinement ActualResponseSDTC
open ActualResponseSDTC.MainCore

section UniformLaw
variable {V Tag : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [MeasurableSpace Tag] [MeasurableSingletonClass Tag]

local instance responseMeasurable : MeasurableSpace (Response V) := borel (Response V)
local instance responseBorel : BorelSpace (Response V) := ⟨rfl⟩

abbrev Object (Tag V : Type*) := Tag × Response V

def odd (x : Object Tag V) : Response V :=
  ConcreteCore.psiMinus swap Prod.snd x

/-- Equal mass on the two full response orientations, with provenance retained. -/
def orbitLaw (x : Object Tag V) : Measure (Object Tag V) :=
  (1 / 2 : ENNReal) • Measure.dirac x +
    (1 / 2 : ENNReal) • Measure.dirac (J x)

theorem orbitLaw_probability (x : Object Tag V) : IsProbabilityMeasure (orbitLaw x) := by
  constructor
  norm_num (config := {congrConsts := false}) [orbitLaw]
  exact ENNReal.inv_two_add_inv_two

private theorem integrable_atom {E : Type*} [NormedAddCommGroup E]
    (f : Object Tag V → E) (x : Object Tag V) : Integrable f (Measure.dirac x) := by
  apply (integrable_const (f x)).congr
  rw [ae_dirac_eq]
  change f x=f x
  rfl

private theorem integrable_orbit {E : Type*} [NormedAddCommGroup E]
    (f : Object Tag V → E) (x : Object Tag V) : Integrable f (orbitLaw x) :=
  ((integrable_atom f x).smul_measure (by norm_num (config := {congrConsts := false}))).add_measure
    ((integrable_atom f (J x)).smul_measure (by norm_num (config := {congrConsts := false})))

private theorem integral_orbit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Object Tag V → E) (x : Object Tag V) :
    ∫ y, f y ∂orbitLaw x = (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f (J x) := by
  rw [orbitLaw, integral_add_measure
    ((integrable_atom f x).smul_measure (by norm_num (config := {congrConsts := false})))
    ((integrable_atom f (J x)).smul_measure (by norm_num (config := {congrConsts := false})))]
  simp (config := {congrConsts := false})

theorem odd_orientation (x : Object Tag V) : odd (J x) = -odd x :=
  ConcreteCore.psiMinus_equivariant (X := Object Tag V) (Y := Response V)
    (ActualResponseConfinement.J (Tag := Tag) (V := V))
    (ActualResponseConfinement.swap (V := V))
    (ActualResponseConfinement.swap_involutive (V := V))
    (Prod.snd : Object Tag V → Response V)
    (ActualResponseConfinement.readout_equivariant (Tag := Tag) (V := V)) x

theorem pair_norm_sq (u v : V) : ‖pair u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ b : Bool, ‖(if b then v else u)‖ ^ 2) = _
  rw [show (Finset.univ : Finset Bool) = {false, true} by decide]
  simp (config := {congrConsts := false})

theorem odd_pair (t : Tag) (u v : V) :
    odd (t, pair u v) = pair ((1 / 2 : ℝ) • (u-v)) ((1 / 2 : ℝ) • (v-u)) := by
  ext b
  cases b <;> rfl

theorem odd_pair_norm_sq (t : Tag) (u v : V) :
    ‖odd (t, pair u v)‖ ^ 2 = ‖u-v‖ ^ 2 / 2 := by
  rw [odd_pair, pair_norm_sq]
  simp (config := {congrConsts := false}) only [norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num (config := {congrConsts := false}) : 0 < (1 / 2 : ℝ)), norm_sub_rev]
  ring

/-- This coarsening retains only the sum, so its identity-symmetry odd part
vanishes even at an exchanged pair of distinct genuine full responses. -/
def sumReadout (x : Object Tag V) : V := x.2 false + x.2 true

theorem sumReadout_equivariant (x : Object Tag V) :
    sumReadout (J x) = (LinearIsometryEquiv.refl ℝ V) (sumReadout x) := by
  change x.2 true + x.2 false = x.2 false + x.2 true
  exact add_comm _ _

theorem sumReadout_odd_zero (x : Object Tag V) :
    ConcreteCore.psiMinus (LinearIsometryEquiv.refl ℝ V) sumReadout x = 0 := by
  change (1 / 2 : ℝ) • (sumReadout x - sumReadout x) = 0
  rw [sub_self, smul_zero]

/-- All claims are conclusions proved below; no confinement/nonzero field is
supplied as an input record. The finite positive ledger is the SAME SDTC ledger. -/
def Controls {ι : Type*} (b : HilbertBasis ι ℝ (Response V))
    (x y : Object Tag V) : Prop :=
  IsProbabilityMeasure (orbitLaw x) ∧
  (∫ z, odd z ∂orbitLaw x) = 0 ∧
  ConcreteHilbert.PositiveTraceClass b
    (ConcreteHilbert.ledger (orbitLaw x) swap Prod.snd) ∧
  positiveTrace b (ConcreteHilbert.ledger (orbitLaw x) swap Prod.snd) =
    ENNReal.ofReal (‖odd x‖ ^ 2) ∧
  0 < positiveTrace b (ConcreteHilbert.ledger (orbitLaw x) swap Prod.snd) ∧
  (ConcreteCore.psiMinus (LinearIsometryEquiv.refl ℝ V) sumReadout x = 0 ∧ J x ≠ x) ∧
  (∀ᵐ z ∂Measure.dirac y, J z = z) ∧
  Measure.dirac y {x} = 0 ∧
  ¬ (∀ z : Object Tag V, J z = z)

/-- Uniform structural law: signed cancellation does not remove positive
energy; a nonseparating readout and a zero-mass exceptional object are explicit. -/
theorem uniform_controls {ι : Type*} (b : HilbertBasis ι ℝ (Response V))
    (x y : Object Tag V) (hx : J x ≠ x) (hy : J y = y) : Controls b x y := by
  have hm := (integrable_orbit (Prod.snd : Object Tag V → Response V) x).aestronglyMeasurable
  have hL2 := integrable_orbit (fun z : Object Tag V => ‖odd z‖ ^ 2) x
  have he : (∫ z, ‖odd z‖ ^ 2 ∂orbitLaw x) = ‖odd x‖ ^ 2 := by
    rw [integral_orbit, odd_orientation, norm_neg]
    simp (config := {congrConsts := false}) only [smul_eq_mul]
    ring
  have ht := ConcreteHilbert.ledger_trace b (orbitLaw x) swap Prod.snd hm hL2
  change positiveTrace b (ConcreteHilbert.ledger (orbitLaw x) swap Prod.snd) =
    ENNReal.ofReal (∫ z, ‖odd z‖ ^ 2 ∂orbitLaw x) at ht
  rw [he] at ht
  have hn : odd x ≠ 0 := by
    intro hz
    exact hx ((odd_readout_separating x).mp hz)
  have hp : 0 < ‖odd x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) 2
  have hxy : y ≠ x := by
    intro h
    subst y
    exact hx hy
  refine ⟨orbitLaw_probability x, ?_,
    ConcreteHilbert.ledger_traceClass b (orbitLaw x) swap Prod.snd hm hL2,
    ht, ?_, ⟨sumReadout_odd_zero x, hx⟩, ?_, ?_, ?_⟩
  · rw [integral_orbit, odd_orientation, smul_neg, add_neg_cancel]
  · rw [ht]
    exact ENNReal.ofReal_pos.mpr hp
  · rw [ae_dirac_eq]
    exact hy
  · simp (config := {congrConsts := false}) [hxy]
  · intro hall
    exact hx (hall x)
end UniformLaw

section ActualFiniteApplication
open ActualConstraintBrackets ActualConstraintBrackets.ActualPeriodicBracketReturn
open ActualSmoothConstraintAdmission.SpectralStages
open ActualFiniteConstraintReturn
open ActualFiniteAnomalyControl
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

section FullValues
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
local instance exponent : Fact (1 ≤ (2 : ENNReal)) :=
  ⟨by norm_num (config := {congrConsts := false})⟩
local notation "D₀" => ActualFiniteL2Constraints.commonDomain c hepsilon V I0
local notation "H₀" => ActualFiniteL2Constraints.Hilbert c (epsilon := epsilon) V I0
local notation "A" => ActualFiniteL2Constraints.constraint c hepsilon V I0
  (shift c hepsilon Y Y_smooth Y_support)
local notation "B" => ActualFiniteL2Constraints.constraint c hepsilon V I0
  (shift c hepsilon Z Z_smooth Z_support)
local notation "C" => ActualFiniteL2Constraints.constraint c hepsilon V I0
  (shift c hepsilon (sourceLie Y Z) (sourceLie_smooth Y Z Y_smooth Z_smooth)
    (sourceLie_support Y Z Y_support Z_support))

private abbrev hilbertReal : InnerProductSpace ℝ H₀ := InnerProductSpace.complexToReal
attribute [local instance] hilbertReal

/-- Original finite profile and shell/sampler history remain in the tag.
The supported Y,Z and original geometry are fixed explicit section parameters. -/
abbrev FiniteTag := D₀ × (Finset ℕ × ℕ)
local instance tagMeasurable : MeasurableSpace (FiniteTag c hepsilon V) := ⊤
local instance tagSingletons : MeasurableSingletonClass (FiniteTag c hepsilon V) :=
  ⟨fun _ => trivial⟩

/-- Actual ordered commutator and original-sign target, BEFORE taking a difference.
The original shift constraint is -T, hence the target here is -C. -/
def finiteRoutes (d : D₀) : H₀ × H₀ := ((opBracket (-A) (-B) d).val, (-C d).val)

def finiteObject (n : ℕ) (d : D₀) : Object (FiniteTag c hepsilon V) H₀ :=
  ((d,(I0,n)), pair (finiteRoutes c hepsilon V d).1 (finiteRoutes c hepsilon V d).2)

theorem finiteObject_payload (n : ℕ) (d : D₀) :
    (finiteObject c hepsilon V n d).1 = (d,(I0,n)) := rfl

theorem actual_route_difference (w : V) :
    let d := ActualFiniteL2Constraints.evaluate c hepsilon V I0 (smoothProfile c w)
    (finiteRoutes c hepsilon V d).1 - (finiteRoutes c hepsilon V d).2 =
      errorLp c hepsilon w := by
  dsimp only
  have hbr : opBracket (-A) (-B) = opBracket A B := by
    apply LinearMap.ext
    intro d
    dsimp only [opBracket]
    simp (config := {congrConsts := false}) only [LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, map_neg, neg_neg]
  delta finiteRoutes
  rw [hbr]
  change (opBracket A B _).val - (-C _).val = ((opBracket A B + C) _).val
  simp (config := {congrConsts := false}) only
    [LinearMap.add_apply, Submodule.coe_add, Submodule.coe_neg, sub_neg_eq_add]

theorem zero_object_fixed (n : ℕ) :
    J (finiteObject c hepsilon V n 0) = finiteObject c hepsilon V n 0 := by
  refine Prod.ext ?_ ?_
  · rfl
  · apply (ActualResponseConfinement.swap_pair_iff _ _).mpr
    simp (config := {congrConsts := false}) [finiteRoutes]

theorem finite_controls_of_error_ne_zero (n : ℕ) (w : V)
    (hw : errorLp c hepsilon w ≠ 0) :
    let d := ActualFiniteL2Constraints.evaluate c hepsilon V I0 (smoothProfile c w)
    ∃ (s : Set (Response H₀)) (b : HilbertBasis s ℝ (Response H₀)),
      Controls b (finiteObject c hepsilon V n d) (finiteObject c hepsilon V n 0) ∧
      positiveTrace b (ConcreteHilbert.ledger
        (orbitLaw (finiteObject c hepsilon V n d)) swap Prod.snd) =
          ENNReal.ofReal (‖errorLp c hepsilon w‖ ^ 2 / 2) := by
  dsimp only
  let d := ActualFiniteL2Constraints.evaluate c hepsilon V I0 (smoothProfile c w)
  have hd : (finiteRoutes c hepsilon V d).1 ≠ (finiteRoutes c hepsilon V d).2 := by
    intro h
    apply hw
    rw [← actual_route_difference c hepsilon V w, h, sub_self]
  have hx : J (finiteObject c hepsilon V n d) ≠ finiteObject c hepsilon V n d := by
    intro h
    exact hd ((ActualResponseConfinement.swap_pair_iff _ _).mp (congrArg Prod.snd h))
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℝ (Response H₀)
  have hc := uniform_controls b (finiteObject c hepsilon V n d)
    (finiteObject c hepsilon V n 0) hx (zero_object_fixed c hepsilon V n)
  refine ⟨s,b,hc,?_⟩
  rw [hc.2.2.2.1]
  change ENNReal.ofReal (‖odd (_, pair _ _)‖ ^ 2) = _
  rw [odd_pair_norm_sq, actual_route_difference c hepsilon V w]
/-- Actual applicability, no supplied nonzero error: the original bump/source
bracket and finiteKet supply it for EVERY original good sampler stage. -/
theorem actual_finiteSource_controls (hell : 0 < ell) (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : C2D3DistributedField.goodStage M hM z hz n) :
    let V := EuclideanSpace ℂ (C2D3CompletedFieldReturn.FiniteSource M hM n)
    let Hfinite := ActualFiniteL2Constraints.Hilbert c (epsilon := epsilon) V I0
    let d := ActualFiniteL2Constraints.evaluate c hepsilon V I0
      (smoothProfile c (C2D3CompletedFieldReturn.finiteKet M hM z hz n))
    ∃ (s : Set (Response Hfinite)) (b : HilbertBasis s ℝ (Response Hfinite)),
      Controls b (finiteObject c hepsilon V n d) (finiteObject c hepsilon V n 0) ∧
      positiveTrace b (ConcreteHilbert.ledger
        (orbitLaw (finiteObject c hepsilon V n d)) swap Prod.snd) =
          ENNReal.ofReal ((amplitude ell)^2 / 2) := by
  dsimp only
  obtain ⟨s,b,hc,ht⟩ := finite_controls_of_error_ne_zero c hepsilon _ n
    (C2D3CompletedFieldReturn.finiteKet M hM z hz n)
    (actual_finiteSource_L2_error_ne_zero c hepsilon hell M hM z hz n hg)
  refine ⟨s,b,hc,?_⟩
  rw [actual_finiteSource_L2_error_norm c hepsilon hell M hM z hz n hg] at ht
  exact ht
end FullValues
end ActualFiniteApplication
end SixBirdsQGGR.Continuum.ActualResponseConfinementControls

end
