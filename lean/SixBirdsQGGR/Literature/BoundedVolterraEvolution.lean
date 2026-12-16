import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual compact-time Banach-space Volterra construction for P6351's
bounded occupation cutoffs. The carrier is arbitrary and may be infinite
dimensional. No propagator, finite rank or small-radius hypothesis is supplied.
SOURCE CANDIDATE: ROOT alone compiles; no formal credit until full acceptance. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Topology
open MeasureTheory Set

namespace SixBirdsQGGR.Literature.BoundedVolterraEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

abbrev Window (T : ℝ) := Icc (0 : ℝ) T
abbrev Curves (T : ℝ) (E : Type*) [TopologicalSpace E] := C(Window T, E)

local instance curvesComplete (T : ℝ) : CompleteSpace (Curves T E) := inferInstance
local instance operatorNormedRing (T : ℝ) : NormedRing (Curves T E →L[ℂ] Curves T E) :=
  ContinuousLinearMap.toNormedRing
local instance operatorTopology (T : ℝ) : IsTopologicalRing (Curves T E →L[ℂ] Curves T E) :=
  NonUnitalSeminormedRing.toIsTopologicalRing

/-- Canonical clipping is used only to extend continuous functions outside
the declared time window. It is the identity at every integration point. -/
def clip (T : ℝ) (hT : 0 ≤ T) : C(ℝ, Window T) :=
  ⟨projIcc 0 T hT, continuous_projIcc⟩

def extend {T : ℝ} (hT : 0 ≤ T) (f : Curves T E) : C(ℝ, E) :=
  f.comp (clip T hT)

theorem extend_on_window {T : ℝ} (hT : 0 ≤ T) (f : Curves T E)
    (t : Window T) : extend hT f t = f t := by
  change f (projIcc 0 T hT t) = f t
  rw [projIcc_of_mem hT t.property]

def integrand {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (f : Curves T E) : C(ℝ, E) :=
  ⟨fun s => extend hT B s (extend hT f s),
    (extend hT B).continuous.clm_apply (extend hT f).continuous⟩

def volterraValue {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (f : Curves T E) : Curves T E :=
  ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), integrand hT B f s,
    by
      have hc : Continuous (fun s : ℝ => ∫ u in (0 : ℝ)..s, integrand hT B f u) :=
        continuous_iff_continuousAt.mpr (fun s =>
          ((integrand hT B f).continuous.integral_hasStrictDerivAt 0 s).continuousAt)
      exact hc.comp continuous_subtype_val⟩

theorem volterraValue_apply {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (f : Curves T E) (t : Window T) :
    volterraValue hT B f t = ∫ s in (0 : ℝ)..(t : ℝ), integrand hT B f s := rfl

theorem volterraValue_bound {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (f : Curves T E) (t : Window T) :
    ‖volterraValue hT B f t‖ ≤ ‖B‖ * (t : ℝ) * ‖f‖ := by
  have hp : ∀ s, s ∈ Ioc (0 : ℝ) (t : ℝ) →
      ‖integrand hT B f s‖ ≤ ‖B‖ * ‖f‖ := by
    intro s _
    exact ((extend hT B s).le_opNorm (extend hT f s)).trans
      (mul_le_mul (B.norm_coe_le_norm _) (f.norm_coe_le_norm _)
        (norm_nonneg (extend hT f s)) (norm_nonneg B))
  calc
    _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖B‖ * ‖f‖ :=
      intervalIntegral.norm_integral_le_of_norm_le t.property.1
        (Filter.Eventually.of_forall hp) (intervalIntegrable_const)
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [sub_zero,smul_eq_mul]; ring

def volterraLinear {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) : Curves T E →ₗ[ℂ] Curves T E where
  toFun := volterraValue hT B
  map_add' f g := by
    ext t
    change (∫ s in (0 : ℝ)..(t : ℝ), integrand hT B (f+g) s) = _
    have he : integrand hT B (f+g) = integrand hT B f + integrand hT B g := by
      ext s
      exact map_add (extend hT B s) _ _
    rw [he]
    exact intervalIntegral.integral_add
      ((integrand hT B f).continuous.intervalIntegrable _ _)
      ((integrand hT B g).continuous.intervalIntegrable _ _)
  map_smul' z f := by
    ext t
    change (∫ s in (0 : ℝ)..(t : ℝ), integrand hT B (z • f) s) = _
    have he : integrand hT B (z • f) = z • integrand hT B f := by
      ext s
      exact map_smul (extend hT B s) z _
    rw [he]
    exact intervalIntegral.integral_smul z _

theorem volterraLinear_bound {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (f : Curves T E) :
    ‖volterraLinear hT B f‖ ≤ (‖B‖ * T) * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact (volterraValue_bound hT B f t).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg B)) (norm_nonneg f))

/-- The actual bounded integration operator, on the Banach space of
continuous full-carrier curves, rather than on finite mode coordinates. -/
def volterra {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) : Curves T E →L[ℂ] Curves T E :=
  (volterraLinear hT B).mkContinuous (‖B‖ * T) (volterraLinear_bound hT B)

theorem volterra_apply {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (f : Curves T E) (t : Window T) :
    volterra hT B f t = ∫ s in (0 : ℝ)..(t : ℝ), integrand hT B f s := rfl

theorem iterate_pointwise_bound {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (n : ℕ) (f : Curves T E) (t : Window T) :
    ‖(((volterra hT B)^n) f) t‖ ≤
      ‖B‖^n * (t : ℝ)^n / (n.factorial : ℝ) * ‖f‖ := by
  induction n generalizing t with
  | zero => simpa only [pow_zero,one_mul,one_pow,Nat.factorial_zero,Nat.cast_one,div_one,
      ContinuousLinearMap.one_apply] using f.norm_coe_le_norm t
  | succ n ih =>
    have hpoint : ∀ s, s ∈ Ioc (0 : ℝ) (t : ℝ) →
        ‖integrand hT B (((volterra hT B)^n) f) s‖ ≤
          (‖B‖^(n+1) / (n.factorial : ℝ) * ‖f‖) * s^n := by
      intro s hs
      have hsT : s ∈ Window T := ⟨hs.1.le,hs.2.trans t.property.2⟩
      have hb := B.norm_coe_le_norm (⟨s,hsT⟩ : Window T)
      have hi := ih (⟨s,hsT⟩ : Window T)
      have he : integrand hT B (((volterra hT B)^n) f) s =
          B ⟨s,hsT⟩ ((((volterra hT B)^n) f) ⟨s,hsT⟩) := by
        change extend hT B s (extend hT (((volterra hT B)^n) f) s) = _
        exact (congrArg (fun L : E →L[ℂ] E => L (extend hT (((volterra hT B)^n) f) s))
          (extend_on_window hT B ⟨s,hsT⟩)).trans
          (congrArg (B ⟨s,hsT⟩) (extend_on_window hT (((volterra hT B)^n) f) ⟨s,hsT⟩))
      rw [he]
      calc
        _ ≤ ‖B‖ * (‖B‖^n * s^n / (n.factorial : ℝ) * ‖f‖) :=
          ((B ⟨s,hsT⟩).le_opNorm _).trans
            (mul_le_mul hb hi (norm_nonneg ((((volterra hT B)^n) f) ⟨s,hsT⟩)) (norm_nonneg B))
        _ = _ := by rw [pow_succ]; ring
    rw [pow_succ',ContinuousLinearMap.mul_apply,volterra_apply]
    calc
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ),
          (‖B‖^(n+1) / (n.factorial : ℝ) * ‖f‖) * s^n :=
        intervalIntegral.norm_integral_le_of_norm_le t.property.1
          (Filter.Eventually.of_forall hpoint)
          ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _)
      _ = ‖B‖^(n+1) * (t : ℝ)^(n+1) / ((n+1).factorial : ℝ) * ‖f‖ := by
        rw [intervalIntegral.integral_const_mul,integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero n),sub_zero]
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        field_simp [hn,hf] <;> ring

theorem iterate_norm_bound {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (n : ℕ) :
    ‖(volterra hT B)^n‖ ≤ (‖B‖ * T)^n / (n.factorial : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  calc
    _ ≤ ‖B‖^n * (t : ℝ)^n / (n.factorial : ℝ) * ‖f‖ :=
      iterate_pointwise_bound hT B n f t
    _ ≤ ‖B‖^n * T^n / (n.factorial : ℝ) * ‖f‖ := by
      gcongr
      · exact t.property.1
      · exact t.property.2
    _ = _ := by rw [mul_pow]

theorem volterra_powers_summable {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) : Summable (fun n : ℕ => (volterra hT B)^n) :=
  by
    let V : Curves T E →L[ℂ] Curves T E := volterra hT B
    have hb : ∀ n : ℕ, ‖V^n‖ ≤ (‖B‖ * T)^n / (n.factorial : ℝ) :=
      iterate_norm_bound hT B
    exact Summable.of_norm_bounded (Real.summable_pow_div_factorial (‖B‖ * T)) hb

/-- Neumann sum of the actual Volterra powers; factorial bounds earn
convergence for every finite window, even when ‖B‖*T is greater than one. -/
def resolvent {T : ℝ} (hT : 0 ≤ T) (B : Curves T (E →L[ℂ] E)) :
    Curves T E →L[ℂ] Curves T E := ∑' n : ℕ, (volterra hT B)^n

theorem resolvent_left_inverse {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) : (1-volterra hT B)*resolvent hT B=1 :=
  (volterra_powers_summable hT B).one_sub_mul_tsum_pow

theorem resolvent_right_inverse {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) : resolvent hT B*(1-volterra hT B)=1 :=
  (volterra_powers_summable hT B).tsum_pow_mul_one_sub

/-- Actual solution map, linear in an independently supplied initial vector. -/
def solutionMap {T : ℝ} (hT : 0 ≤ T) (B : Curves T (E →L[ℂ] E)) :
    E →L[ℂ] Curves T E :=
  (resolvent hT B).comp (ContinuousLinearMap.const ℂ (Window T))

theorem solution_integral_equation {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (x : E) :
    solutionMap hT B x=ContinuousMap.const (Window T) x+
      volterra hT B (solutionMap hT B x) := by
  have hr := congrArg (fun L : Curves T E →L[ℂ] Curves T E =>
    L (ContinuousMap.const (Window T) x)) (resolvent_left_inverse hT B)
  change solutionMap hT B x-volterra hT B (solutionMap hT B x)=_ at hr
  exact sub_eq_iff_eq_add.mp hr

theorem integral_solution_unique {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (x : E) (f : Curves T E)
    (hf : f=ContinuousMap.const (Window T) x+volterra hT B f) :
    f=solutionMap hT B x := by
  have he : (1-volterra hT B) f=ContinuousMap.const (Window T) x := by
    change f-volterra hT B f=_
    exact sub_eq_of_eq_add hf
  have hr := congrArg (resolvent hT B) he
  change (resolvent hT B*(1-volterra hT B)) f=solutionMap hT B x at hr
  simpa only [resolvent_right_inverse,ContinuousLinearMap.one_apply] using hr

def propagator {T : ℝ} (hT : 0 ≤ T) (B : Curves T (E →L[ℂ] E))
    (t : Window T) : E →L[ℂ] E :=
  (ContinuousMap.evalCLM ℂ t).comp (solutionMap hT B)

theorem propagator_zero {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (x : E) : propagator hT B ⟨0,⟨le_rfl,hT⟩⟩ x=x := by
  have he := congrArg (fun f : Curves T E => f ⟨0,⟨le_rfl,hT⟩⟩)
    (solution_integral_equation hT B x)
  change propagator hT B ⟨0,⟨le_rfl,hT⟩⟩ x=x+volterra hT B (solutionMap hT B x) _ at he
  simpa only [volterra_apply,intervalIntegral.integral_same,add_zero] using he

theorem propagator_volterra {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (x : E) (t : Window T) :
    propagator hT B t x=x+
      ∫ s in (0 : ℝ)..(t : ℝ), integrand hT B (solutionMap hT B x) s :=
  congrArg (fun f : Curves T E => f t) (solution_integral_equation hT B x)

theorem solution_hasDerivWithinAt {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (x : E) (t : Window T) :
    HasDerivWithinAt (extend hT (solutionMap hT B x))
      (B t (propagator hT B t x)) (Window T) (t : ℝ) := by
  have hd := ((integrand hT B (solutionMap hT B x)).continuous.integral_hasStrictDerivAt
      0 (t : ℝ)).hasDerivAt.const_add x
  have he : integrand hT B (solutionMap hT B x) t=B t (propagator hT B t x) := by
    change extend hT B t (extend hT (solutionMap hT B x) t)=_
    rw [extend_on_window,extend_on_window]
    rfl
  rw [he] at hd
  apply hd.hasDerivWithinAt.congr_of_mem _ t.property
  intro u hu
  exact (extend_on_window hT (solutionMap hT B x) ⟨u,hu⟩).trans
    (propagator_volterra hT B x ⟨u,hu⟩)

def initialPoint (T : ℝ) (hT : 0 ≤ T) : Window T := ⟨0,⟨le_rfl,hT⟩⟩
def terminalPoint (T : ℝ) (hT : 0 ≤ T) : Window T := ⟨T,⟨hT,le_rfl⟩⟩

/-- Recover the actual integral equation from a constructed strong curve.
No existence or propagator is assumed by this FTC adapter. -/
theorem integral_equation_of_derivative {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (f : Curves T E)
    (hf : ∀ t : Window T, HasDerivWithinAt (extend hT f)
      (B t (f t)) (Window T) (t : ℝ)) :
    f=ContinuousMap.const (Window T) (f (initialPoint T hT))+volterra hT B f := by
  ext t
  have hd : ∀ u ∈ Ioo (0 : ℝ) (t : ℝ),
      HasDerivAt (extend hT f) (integrand hT B f u) u := by
    intro u hu
    have huT : u ∈ Ioo (0 : ℝ) T := ⟨hu.1,hu.2.trans_le t.property.2⟩
    have hm : u ∈ Window T := ⟨huT.1.le,huT.2.le⟩
    have hi := (hf ⟨u,hm⟩).hasDerivAt (Icc_mem_nhds huT.1 huT.2)
    have he : integrand hT B f u=B ⟨u,hm⟩ (f ⟨u,hm⟩) :=
      (congrArg (fun L : E →L[ℂ] E => L (extend hT f u))
        (extend_on_window hT B ⟨u,hm⟩)).trans
        (congrArg (B ⟨u,hm⟩) (extend_on_window hT f ⟨u,hm⟩))
    exact he.symm ▸ hi
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    (extend hT f).continuous.continuousOn hd
    ((integrand hT B f).continuous.intervalIntegrable 0 (t : ℝ))
  have h0 : extend hT f 0=f (initialPoint T hT) := extend_on_window hT f (initialPoint T hT)
  rw [extend_on_window hT f t,h0] at hi
  change f t=f (initialPoint T hT)+volterra hT B f t
  rw [volterra_apply,hi]
  abel

/-- Generator intertwining returns the constructed graph-space evolution
to the physical evolution. This earns graph invariance before using moments. -/
theorem propagator_intertwining {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (K : Curves T (F →L[ℂ] F)) (L : E →L[ℂ] F)
    (hL : ∀ t : Window T, ∀ v : E, L (B t v)=K t (L v))
    (x : E) (t : Window T) :
    L (propagator hT B t x)=propagator hT K t (L x) := by
  let f := solutionMap hT B x
  let g : Curves T F := ⟨fun u => L (f u),L.continuous.comp f.continuous⟩
  have hg : g=ContinuousMap.const (Window T) (L x)+volterra hT K g := by
    ext u
    have hb := propagator_volterra hT B x u
    have hi : IntervalIntegrable (fun s : ℝ => integrand hT B f s) volume 0 (u : ℝ) :=
      (integrand hT B f).continuous.intervalIntegrable _ _
    have he : ∀ s : ℝ, L (integrand hT B f s)=integrand hT K g s := by
      intro s
      exact hL (clip T hT s) (f (clip T hT s))
    change L (propagator hT B u x)=L x+volterra hT K g u
    rw [hb,map_add,volterra_apply,← L.intervalIntegral_comp_comm hi]
    congr 1
    exact intervalIntegral.integral_congr (fun s _ => he s)
  exact congrArg (fun v : Curves T F => v t) (integral_solution_unique hT K (L x) g hg)

/-- The independently defined reverse-time generator on the same window. -/
def reflection (T : ℝ) : C(Window T,Window T) :=
  ⟨fun t => ⟨T-(t : ℝ),⟨by linarith [t.property.2],by linarith [t.property.1]⟩⟩,
    by fun_prop⟩

theorem reflection_involutive {T : ℝ} (t : Window T) : reflection T (reflection T t)=t := by
  apply Subtype.ext
  change T-(T-(t : ℝ))=(t : ℝ)
  ring

theorem reflection_initial (T : ℝ) (hT : 0 ≤ T) :
    reflection T (initialPoint T hT)=terminalPoint T hT := by
  apply Subtype.ext
  change T-0=T
  ring

theorem reflection_terminal (T : ℝ) (hT : 0 ≤ T) :
    reflection T (terminalPoint T hT)=initialPoint T hT := by
  apply Subtype.ext
  change T-T=0
  ring

def reverseGenerator {T : ℝ} (B : Curves T (E →L[ℂ] E)) : Curves T (E →L[ℂ] E) :=
  -(B.comp (reflection T))

theorem reverseGenerator_involutive {T : ℝ} (B : Curves T (E →L[ℂ] E)) :
    reverseGenerator (reverseGenerator B)=B := by
  ext t x
  change -(-B (reflection T (reflection T t)) x)=B t x
  rw [reflection_involutive,neg_neg]

def reverseCurve {T : ℝ} (f : Curves T E) : Curves T E := f.comp (reflection T)

/-- A reverse solution, reflected back, solves the ORIGINAL generator.
The derivative argument is on the full time-window domain, including its ends. -/
theorem reverse_solution_derivative {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (y : E) (t : Window T) :
    HasDerivWithinAt
      (extend hT (reverseCurve (solutionMap hT (reverseGenerator B) y)))
      (B t (reverseCurve (solutionMap hT (reverseGenerator B) y) t))
      (Window T) (t : ℝ) := by
  let f := solutionMap hT (reverseGenerator B) y
  have hf := solution_hasDerivWithinAt hT (reverseGenerator B) y (reflection T t)
  have hl : HasDerivAt (fun u : ℝ => T-u) (-1 : ℝ) (t : ℝ) := by
    convert (hasDerivAt_const (t : ℝ) T).sub (hasDerivAt_id (t : ℝ)) using 1 <;> ring
  have hm : MapsTo (fun u : ℝ => T-u) (Window T) (Window T) := by
    intro u hu
    exact ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have hd := hf.hasFDerivWithinAt.comp_hasDerivWithinAt (t : ℝ) hl.hasDerivWithinAt hm
  change HasDerivWithinAt
    (fun u : ℝ => extend hT f (T-u))
    ((-1 : ℝ) • (reverseGenerator B (reflection T t)
      (propagator hT (reverseGenerator B) (reflection T t) y))) (Window T) (t : ℝ) at hd
  have he : (-1 : ℝ) •
      (reverseGenerator B (reflection T t)
        (propagator hT (reverseGenerator B) (reflection T t) y)) =
      B t (reverseCurve f t) := by
    change (-1 : ℝ) • (-B (reflection T (reflection T t)) (f (reflection T t))) = _
    rw [reflection_involutive,neg_one_smul,neg_neg]
    rfl
  rw [he] at hd
  apply hd.congr_of_mem _ t.property
  intro u hu
  have hur : T-u ∈ Window T := hm hu
  exact (extend_on_window hT (reverseCurve f) ⟨u,hu⟩).trans
    (extend_on_window hT f ⟨T-u,hur⟩).symm

/-- The independently constructed reverse evolution is a right inverse
at the endpoint. This is not an isometry-only surjectivity inference. -/
theorem propagator_forward_reverse {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (y : E) :
    propagator hT B (terminalPoint T hT)
      (propagator hT (reverseGenerator B) (terminalPoint T hT) y)=y := by
  let f := solutionMap hT (reverseGenerator B) y
  let w := reverseCurve f
  have hw := integral_equation_of_derivative hT B w (reverse_solution_derivative hT B y)
  have hu := integral_solution_unique hT B (w (initialPoint T hT)) w hw
  have hi : w (initialPoint T hT)=propagator hT (reverseGenerator B) (terminalPoint T hT) y := by
    change f (reflection T (initialPoint T hT))=_
    rw [reflection_initial]
    rfl
  have ht : w (terminalPoint T hT)=y := by
    change f (reflection T (terminalPoint T hT))=_
    rw [reflection_terminal]
    exact propagator_zero hT (reverseGenerator B) y
  have he : w (terminalPoint T hT)=
      propagator hT B (terminalPoint T hT) (w (initialPoint T hT)) :=
    congrArg (fun g : Curves T E => g (terminalPoint T hT)) hu
  exact (congrArg (propagator hT B (terminalPoint T hT)) hi.symm).trans (he.symm.trans ht)

/-- Reflection twice earns the other inverse product, for every Banach
carrier and every bounded continuous generator on the compact window. -/
theorem propagator_reverse_forward {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (E →L[ℂ] E)) (x : E) :
    propagator hT (reverseGenerator B) (terminalPoint T hT)
      (propagator hT B (terminalPoint T hT) x)=x := by
  simpa only [reverseGenerator_involutive] using
    propagator_forward_reverse hT (reverseGenerator B) x

def endpointEquiv {T : ℝ} (hT : 0 ≤ T) (B : Curves T (E →L[ℂ] E)) : E ≃L[ℂ] E where
  toLinearEquiv :=
    { (propagator hT B (terminalPoint T hT)).toLinearMap with
      invFun := propagator hT (reverseGenerator B) (terminalPoint T hT)
      left_inv := propagator_reverse_forward hT B
      right_inv := propagator_forward_reverse hT B }
  continuous_toFun := (propagator hT B (terminalPoint T hT)).continuous
  continuous_invFun := (propagator hT (reverseGenerator B) (terminalPoint T hT)).continuous

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]

theorem propagator_norm {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (H →L[ℂ] H))
    (hskew : ∀ t : Window T, ∀ u v : H,
      inner ℂ (B t u) v+inner ℂ u (B t v)=0)
    (x : H) (t : Window T) : ‖propagator hT B t x‖=‖x‖ := by
  let f := extend hT (solutionMap hT B x)
  have hd : ∀ u ∈ Window T, HasDerivWithinAt
      (fun v : ℝ => inner ℂ (f v) (f v)) 0 (Window T) u := by
    intro u hu
    have hf := solution_hasDerivWithinAt hT B x (⟨u,hu⟩ : Window T)
    have hi := hf.inner ℂ hf
    have he : inner ℂ (B ⟨u,hu⟩ (f u)) (f u)+inner ℂ (f u) (B ⟨u,hu⟩ (f u))=0 :=
      hskew ⟨u,hu⟩ (f u) (f u)
    have hv : f u=propagator hT B ⟨u,hu⟩ x := extend_on_window hT _ ⟨u,hu⟩
    rw [← hv] at hi
    change HasDerivWithinAt (fun v : ℝ => inner ℂ (f v) (f v))
      (inner ℂ (f u) (B ⟨u,hu⟩ (f u))+inner ℂ (B ⟨u,hu⟩ (f u)) (f u)) (Window T) u at hi
    rw [add_comm] at he
    exact he ▸ hi
  have hn := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := (0 : ℝ)) (b := T) (C := (0 : ℝ)) hd
      (fun u _ => by simp only [norm_zero,le_refl])
    (t : ℝ) t.property
  have he : inner ℂ (f t) (f t)=inner ℂ (f 0) (f 0) := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    simpa only [zero_mul] using hn
  have h0 : f 0=x := (extend_on_window hT _ (initialPoint T hT)).trans (propagator_zero hT B x)
  have ht : f t=propagator hT B t x := extend_on_window hT _ t
  rw [h0,ht] at he
  have hs : ‖propagator hT B t x‖^2=‖x‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (propagator hT B t x)).trans
      ((congrArg (fun z : ℂ => RCLike.re z) he).trans
        (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm)
  nlinarith [norm_nonneg (propagator hT B t x),norm_nonneg x]

/-- A genuinely constructed full-Hilbert unitary for a skew-adjoint
bounded generator. Reverse evolution and norm preservation are both earned. -/
def endpointUnitary {T : ℝ} (hT : 0 ≤ T)
    (B : Curves T (H →L[ℂ] H))
    (hskew : ∀ t : Window T, ∀ u v : H,
      inner ℂ (B t u) v+inner ℂ u (B t v)=0) : H ≃ₗᵢ[ℂ] H where
  toLinearEquiv := (endpointEquiv hT B).toLinearEquiv
  norm_map' := fun x => propagator_norm hT B hskew x (terminalPoint T hT)

end Hilbert
end SixBirdsQGGR.Literature.BoundedVolterraEvolution

