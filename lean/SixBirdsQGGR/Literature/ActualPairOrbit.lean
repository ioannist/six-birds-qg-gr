import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.ActualOccupationWickReturn
import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue



/-!
P6304 actual source cell, full occupation orbit. SOURCE ONLY / UNCHECKED.

The physical coefficients below are definitions, not fields assuming an ODE,
Gaussian kernel or source return. Every natural initial occupation is retained.
The infinite series takes values in the actual Hilbert space lp(N x N,C,2).

This source packet proposes the orbit, its number-domain witness, actual
Hilbert-valued Schrodinger equation and vacuum coordinate. No axiom, sorry,
opaque assumed evolution, or narrowed n=0 model is used. All source remains
UNCHECKED until ROOT qualifies its imports/proofs/axioms.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Topology
open Complex

namespace SixBirdsQGGR.Literature.ActualPairOrbit

/-- Actual averaged source-cell parameters. The two Phi inequalities are the
explicit weak/stable physical regime, not a Hamiltonian or readout premise. -/
structure Cell where
  m : ℝ
  c : ℝ
  hbar : ℝ
  Phi : ℝ
  hm : 0 < m
  hc : 0 < c
  hhbar : 0 < hbar
  hweak : -(c^2)/4 < Phi
  hPhi : Phi ≤ 0

def A (s : Cell) : ℝ := s.m*s.c^2+s.m*s.Phi
def B (s : Cell) : ℝ := -3*s.m*s.Phi
def energy (s : Cell) : ℝ := Real.sqrt (A s^2-B s^2)
def angle (s : Cell) (t : ℝ) : ℝ := energy s*t/s.hbar

theorem B_nonneg (s : Cell) : 0 ≤ B s := by
  dsimp [B]
  nlinarith [s.hm,s.hPhi]

theorem B_lt_A (s : Cell) : B s < A s := by
  have hp : 0 < s.c^2+4*s.Phi := by linarith [s.hweak]
  have h := mul_pos s.hm hp
  dsimp [A,B]
  nlinarith

theorem A_pos (s : Cell) : 0 < A s :=
  lt_of_le_of_lt (B_nonneg s) (B_lt_A s)

theorem energy_sq_pos (s : Cell) : 0 < A s^2-B s^2 := by
  have hA := A_pos s
  have hB := B_nonneg s
  have hBA := B_lt_A s
  nlinarith

theorem energy_pos (s : Cell) : 0 < energy s :=
  Real.sqrt_pos.2 (energy_sq_pos s)

theorem energy_sq (s : Cell) : energy s^2=A s^2-B s^2 :=
  Real.sq_sqrt (energy_sq_pos s).le

/-- q=conj(alpha) in the physical Schrodinger-sign convention. -/
def q (s : Cell) (t : ℝ) : ℂ :=
  (Real.cos (angle s t):ℂ) +
    ((A s/energy s*Real.sin (angle s t):ℝ):ℂ)*I

/-- The actual active off-diagonal block; it is purely imaginary here. -/
def b (s : Cell) (t : ℝ) : ℂ :=
  ((-B s/energy s*Real.sin (angle s t):ℝ):ℂ)*I

def z (s : Cell) (t : ℝ) : ℂ := b s t/q s t
def phase (s : Cell) (t : ℝ) : ℂ :=
  Complex.exp (((A s*t/s.hbar:ℝ):ℂ)*I)
def prefactor (s : Cell) (n : ℕ) (t : ℝ) : ℂ :=
  phase s t*(q s t)⁻¹^(n+1)

theorem canonical_budget (s : Cell) (t : ℝ) : ‖q s t‖^2-‖b s t‖^2=1 := by
  have hE : energy s ≠ 0 := (energy_pos s).ne'
  have hratio : (A s/energy s)^2-(B s/energy s)^2=1 := by
    field_simp [hE]
    nlinarith [energy_sq s]
  have hq : ‖q s t‖^2 = Real.cos (angle s t)^2+
      (A s/energy s*Real.sin (angle s t))^2 := by
    rw [Complex.sq_norm]
    exact Complex.normSq_add_mul_I _ _
  have hb : ‖b s t‖^2=(B s/energy s*Real.sin (angle s t))^2 := by
    rw [b,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,sq_abs]
    ring
  rw [hq,hb]
  have h := congrArg (fun x : ℝ => x*Real.sin (angle s t)^2) hratio
  nlinarith [Real.sin_sq_add_cos_sq (angle s t)]

theorem q_ne_zero (s : Cell) (t : ℝ) : q s t ≠ 0 := by
  intro h
  have hb := canonical_budget s t
  rw [h,norm_zero] at hb
  nlinarith [sq_nonneg ‖b s t‖]

theorem norm_z_lt_one (s : Cell) (t : ℝ) : ‖z s t‖<1 := by
  have hq : 0 < ‖q s t‖ := norm_pos_iff.2 (q_ne_zero s t)
  have h := canonical_budget s t
  have hlt : ‖b s t‖<‖q s t‖ := by
    nlinarith [norm_nonneg (b s t)]
  simpa [z,norm_div] using (div_lt_one hq).2 hlt

theorem norm_phase (s : Cell) (t : ℝ) : ‖phase s t‖=1 := by
  simp [phase,Complex.norm_exp]

theorem one_sub_norm_z_sq (s : Cell) (t : ℝ) :
    1-‖z s t‖^2=1/‖q s t‖^2 := by
  have hq : ‖q s t‖ ≠ 0 := norm_ne_zero_iff.2 (q_ne_zero s t)
  have h := canonical_budget s t
  rw [z,norm_div,div_pow]
  field_simp
  nlinarith

abbrev Fock := lp (fun _ : ℕ×ℕ => ℂ) 2

private def evaluation (j : ℕ×ℕ) : Fock →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => f j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (fun f => by
      simpa using lp.norm_apply_le_norm (by norm_num : (2:ENNReal)≠0) f j)

def rootChoose (n r : ℕ) : ℝ := Real.sqrt ((r+n).choose n:ℝ)
def coefficient (s : Cell) (n r : ℕ) (t : ℝ) : ℂ :=
  prefactor s n t*(rootChoose n r:ℂ)*z s t^r

private theorem rootChoose_nonneg (n r : ℕ) : 0 ≤ rootChoose n r :=
  Real.sqrt_nonneg _

private theorem rootChoose_le (n r : ℕ) :
    rootChoose n r≤((r+n).choose n:ℝ) := by
  have hpos : 0 < (r+n).choose n := Nat.choose_pos (by omega)
  have h1 : (1:ℝ)≤((r+n).choose n:ℝ) := by exact_mod_cast hpos
  apply (Real.sqrt_le_left (by positivity)).2
  nlinarith

private theorem summable_choose_weight (n : ℕ) {rho : ℝ}
    (hrho : ‖rho‖<1) :
    Summable (fun r : ℕ => ((r+n+1:ℕ):ℝ)*((r+n).choose n:ℝ)*rho^r) := by
  have h := (summable_choose_mul_geometric_of_norm_lt_one (n+1) hrho).mul_left
    (n+1:ℝ)
  convert h using 1
  ext r
  simp only [← Nat.add_assoc]
  have hc : ((r+n+1:ℕ):ℝ)*((r+n).choose n:ℝ)=
      ((r+n+1).choose (n+1):ℝ)*(n+1:ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (r+n) n
  rw [hc]
  ring

private theorem coefficient_norm_le (s : Cell) (n r : ℕ) (t : ℝ) :
    ‖coefficient s n r t‖≤
      ‖prefactor s n t‖*((r+n).choose n:ℝ)*‖z s t‖^r := by
  simp only [coefficient,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (rootChoose_nonneg n r)]
  gcongr
  exact rootChoose_le n r

def orbitTerm (s : Cell) (n r : ℕ) (t : ℝ) : Fock :=
  lp.single 2 (n+r,r) (coefficient s n r t)

theorem orbit_terms_summable (s : Cell) (n : ℕ) (t : ℝ) :
    Summable (fun r => orbitTerm s n r t) := by
  have hrho : ‖(‖z s t‖:ℝ)‖<1 := by
    simpa only [norm_norm] using norm_z_lt_one s t
  have h := (summable_choose_mul_geometric_of_norm_lt_one n hrho).mul_left
    ‖prefactor s n t‖
  apply Summable.of_norm_bounded h
  intro r
  simpa only [orbitTerm,lp.norm_single (by norm_num : (0:ENNReal)<2),mul_assoc] using
    coefficient_norm_le s n r t

/-- The actual all-pair Hilbert vector, not a function-valued formal series. -/
def orbit (s : Cell) (n : ℕ) (t : ℝ) : Fock :=
  ∑' r,orbitTerm s n r t

private theorem supported_series_coordinate (a : ℕ→ℂ) (n : ℕ)
    (ha : Summable (fun r => (lp.single 2 (n+r,r) (a r):Fock)))
    (j : ℕ×ℕ) :
    (∑' r,(lp.single 2 (n+r,r) (a r):Fock)) j=
      if j.1=n+j.2 then a j.2 else 0 := by
  have he := (evaluation j).map_tsum ha
  change (evaluation j) (∑' r,(lp.single 2 (n+r,r) (a r):Fock))=_
  rw [he]
  rw [tsum_eq_single j.2]
  · by_cases h : j.1=n+j.2
    · have hj : j=(n+j.2,j.2) := Prod.ext h rfl
      rw [hj]
      simp [evaluation]
    · have hj : j≠(n+j.2,j.2) := by intro hh; exact h (congrArg Prod.fst hh)
      simp only [h,if_false]
      change (lp.single 2 (n+j.2,j.2) (a j.2):Fock) j=0
      exact lp.single_apply_ne _ _ _ hj
  · intro r hr
    have hj : j≠(n+r,r) := by
      intro hh
      exact hr (congrArg Prod.snd hh).symm
    change (lp.single 2 (n+r,r) (a r):Fock) j=0
    exact lp.single_apply_ne (E:=fun _ : ℕ×ℕ =>ℂ) 2 (n+r,r) (a r) hj

theorem orbit_coordinate (s : Cell) (n : ℕ) (t : ℝ) (j : ℕ×ℕ) :
    orbit s n t j=if j.1=n+j.2 then coefficient s n j.2 t else 0 := by
  exact supported_series_coordinate (coefficient s n · t) n
    (orbit_terms_summable s n t) j

theorem orbit_charge_coordinate (s : Cell) (n r : ℕ) (t : ℝ) :
    orbit s n t (n+r,r)=coefficient s n r t := by
  simp [orbit_coordinate]

def vacuumFactor (s : Cell) (t : ℝ) : ℂ := phase s t/q s t
def conditionalMultiplier (s : Cell) (t : ℝ) : ℂ := (q s t)⁻¹

/-- Earned antiparticle-vacuum coordinate on every input occupation n.
This does not yet claim that orbit solves the Hilbert Schrodinger equation. -/
theorem orbit_vacuum_coordinate (s : Cell) (n m : ℕ) (t : ℝ) :
    orbit s n t (m,0)=
      if m=n then vacuumFactor s t*conditionalMultiplier s t^n else 0 := by
  rw [orbit_coordinate]
  simp only [Nat.add_zero]
  split_ifs with h
  · simp [coefficient,rootChoose,prefactor,vacuumFactor,conditionalMultiplier,
      pow_succ,div_eq_mul_inv]
    ring
  · rfl

def weightedTerm (s : Cell) (n r : ℕ) (t : ℝ) : Fock :=
  lp.single 2 (n+r,r) (((1+n+2*r:ℕ):ℂ)*coefficient s n r t)

theorem weighted_terms_summable (s : Cell) (n : ℕ) (t : ℝ) :
    Summable (fun r => weightedTerm s n r t) := by
  have hrho : ‖(‖z s t‖:ℝ)‖<1 := by
    simpa only [norm_norm] using norm_z_lt_one s t
  have h := (summable_choose_weight n hrho).mul_left (2*‖prefactor s n t‖)
  apply Summable.of_norm_bounded h
  intro r
  rw [weightedTerm,lp.norm_single (by norm_num : (0:ENNReal)<2),norm_mul,
    Complex.norm_natCast]
  have hw : ((1+n+2*r:ℕ):ℝ)≤2*((r+n+1:ℕ):ℝ) := by push_cast; linarith
  have hc := coefficient_norm_le s n r t
  calc
    _≤((1+n+2*r:ℕ):ℝ)*
        (‖prefactor s n t‖*((r+n).choose n:ℝ)*‖z s t‖^r) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _≤2*((r+n+1:ℕ):ℝ)*
        (‖prefactor s n t‖*((r+n).choose n:ℝ)*‖z s t‖^r) := by
      gcongr
    _=(2*‖prefactor s n t‖)*
        (((r+n+1:ℕ):ℝ)*((r+n).choose n:ℝ)*‖z s t‖^r) := by ring

def weightedOrbit (s : Cell) (n : ℕ) (t : ℝ) : Fock :=
  ∑' r,weightedTerm s n r t

/-- An explicit domain, equivalent to square summability with the full number
weight. No target/Hamiltonian/derivative is assumed in this definition. -/
def NumberDomain (f : Fock) : Prop :=
  ∃ g : Fock,∀ j : ℕ×ℕ,g j=((1+j.1+j.2:ℕ):ℂ)*f j

theorem orbit_number_domain (s : Cell) (n : ℕ) (t : ℝ) :
    NumberDomain (orbit s n t) := by
  refine ⟨weightedOrbit s n t,?_⟩
  intro j
  have hw := supported_series_coordinate
    (fun r => ((1+n+2*r:ℕ):ℂ)*coefficient s n r t) n
    (weighted_terms_summable s n t) j
  change weightedOrbit s n t j=_
  rw [show weightedOrbit s n t j=if j.1=n+j.2 then
      ((1+n+2*j.2:ℕ):ℂ)*coefficient s n j.2 t else 0 from hw,
    orbit_coordinate]
  by_cases h : j.1=n+j.2
  · simp only [h,if_true]
    congr 1
    norm_cast
    omega
  · simp [h]

theorem orbit_initial (s : Cell) (n : ℕ) :
    orbit s n 0=lp.single 2 (n,0) 1 := by
  apply lp.ext
  funext j
  rcases j with ⟨p,r⟩
  rw [orbit_coordinate]
  by_cases hr : r=0
  · subst r
    simp [coefficient,rootChoose,prefactor,phase,q,z,b,angle,
      lp.single_apply,Pi.single_apply,Prod.mk.injEq]
  · have hj : (p,r)≠(n,0) := fun h =>hr (congrArg Prod.snd h)
    have hp : 0<r := Nat.pos_of_ne_zero hr
    simp [coefficient,rootChoose,prefactor,phase,q,z,b,angle,
      zero_pow hp.ne',Pi.single_eq_of_ne hj]

private theorem prefactor_norm_sq (s : Cell) (n : ℕ) (t : ℝ) :
    ‖prefactor s n t‖^2=(1-‖z s t‖^2)^(n+1) := by
  have hq : (‖q s t‖⁻¹)^2=1-‖z s t‖^2 := by
    rw [one_sub_norm_z_sq]
    simp [div_eq_mul_inv,inv_pow]
  simp only [prefactor,norm_mul,norm_phase,one_mul,norm_pow,norm_inv]
  calc
    (‖q s t‖⁻¹^(n+1))^2=((‖q s t‖⁻¹)^2)^(n+1) := by
      rw [← pow_mul,← pow_mul]
      congr 1
      omega
    _=(1-‖z s t‖^2)^(n+1) := by rw [hq]

private theorem coefficient_norm_sq (s : Cell) (n r : ℕ) (t : ℝ) :
    ‖coefficient s n r t‖^2=
      ‖prefactor s n t‖^2*((r+n).choose n:ℝ)*(‖z s t‖^2)^r := by
  have hroot : ‖(rootChoose n r:ℂ)‖^2=((r+n).choose n:ℝ) := by
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,rootChoose]
    exact Real.sq_sqrt (by positivity)
  have hp : (‖z s t‖^r)^2=(‖z s t‖^2)^r := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm r 2]
  simp only [coefficient,norm_mul,norm_pow,mul_pow]
  rw [hroot,hp]

private theorem orbit_coefficient_mass (s : Cell) (n : ℕ) (t : ℝ) :
    (∑' r,‖coefficient s n r t‖^2)=1 := by
  have hz := norm_z_lt_one s t
  have hz0 := norm_nonneg (z s t)
  have hx : ‖(‖z s t‖^2:ℝ)‖<1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have ht : 0<1-‖z s t‖^2 := by nlinarith
  calc
    _=‖prefactor s n t‖^2*
        (∑' r,((r+n).choose n:ℝ)*(‖z s t‖^2)^r) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro r
      rw [coefficient_norm_sq]
      ring
    _=(1-‖z s t‖^2)^(n+1)*(1/(1-‖z s t‖^2)^(n+1)) := by
      rw [prefactor_norm_sq,tsum_choose_mul_geometric_of_norm_lt_one n hx]
    _=1 := by field_simp [pow_ne_zero (n+1) ht.ne']

/-- Exact normalization of the full infinite pair orbit, for every n and t. -/
theorem orbit_norm (s : Cell) (n : ℕ) (t : ℝ) : ‖orbit s n t‖=1 := by
  have hinj : Function.Injective (fun r : ℕ => (n+r,r)) := by
    intro r k h
    exact congrArg Prod.snd h
  have hsupp : Function.support (fun j : ℕ×ℕ => ‖orbit s n t j‖^2) ⊆
      Set.range (fun r : ℕ => (n+r,r)) := by
    intro j hj
    by_contra hnot
    have hc : j.1≠n+j.2 := by
      intro hh
      exact hnot ⟨j.2,Prod.ext hh.symm rfl⟩
    simpa [Function.mem_support,orbit_coordinate,hc] using hj
  have hsum := hinj.tsum_eq hsupp
  have hnorm : ‖orbit s n t‖^2=∑' j,‖orbit s n t j‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : (0:ℝ)<(2:ENNReal).toReal) (orbit s n t)
  have hmass : ‖orbit s n t‖^2=1 := by
    rw [hnorm,← hsum]
    simp only [orbit_charge_coordinate]
    exact orbit_coefficient_mass s n t
  nlinarith [norm_nonneg (orbit s n t)]

/- The private vector power series is used immediately to differentiate the
actual orbit. Its closed-ball derivative majorant is an explicit choose-series,
not a premise asserting an ODE. No general Gaussian/Fock API is introduced. -/

private def powerTerm (n r : ℕ) (w : ℂ) : Fock :=
  lp.single 2 (n+r,r) ((rootChoose n r:ℂ)*w^r)

private def powerDerivTerm (n r : ℕ) (w : ℂ) : Fock :=
  lp.single 2 (n+r,r) ((rootChoose n r:ℂ)*(r:ℂ)*w^(r-1))

private def powerOrbit (n : ℕ) (w : ℂ) : Fock := ∑' r,powerTerm n r w
private def powerOrbitDeriv (n : ℕ) (w : ℂ) : Fock := ∑' r,powerDerivTerm n r w

private theorem power_terms_summable (n : ℕ) (w : ℂ) (hw : ‖w‖<1) :
    Summable (fun r => powerTerm n r w) := by
  have hrho : ‖(‖w‖:ℝ)‖<1 := by simpa only [norm_norm] using hw
  have h := summable_choose_mul_geometric_of_norm_lt_one n hrho
  apply Summable.of_norm_bounded h
  intro r
  simp only [powerTerm,lp.norm_single (by norm_num : (0:ENNReal)<2),norm_mul,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (rootChoose_nonneg n r)]
  exact mul_le_mul_of_nonneg_right (rootChoose_le n r) (by positivity)

private theorem power_term_hasDerivAt (n r : ℕ) (w : ℂ) :
    HasDerivAt (powerTerm n r) (powerDerivTerm n r w) w := by
  have h := (((hasDerivAt_id w).pow r).const_mul (rootChoose n r:ℂ))
  have hh := (lp.singleContinuousLinearMap ℂ (fun _ : ℕ×ℕ => ℂ) 2 (n+r,r)).hasFDerivAt.comp_hasDerivAt w h
  simpa [powerTerm,powerDerivTerm,mul_assoc] using hh

private theorem power_deriv_bound (n r : ℕ) {R : ℝ} (hR : 0<R)
    (w : ℂ) (hw : ‖w‖<R) :
    ‖powerDerivTerm n r w‖≤
      (1/R)*(((r+n+1:ℕ):ℝ)*((r+n).choose n:ℝ)*R^r) := by
  rw [powerDerivTerm,lp.norm_single (by norm_num : (0:ENNReal)<2)]
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (rootChoose_nonneg n r),Complex.norm_natCast]
  calc
    _≤((r+n).choose n:ℝ)*(r:ℝ)*R^(r-1) := by
      gcongr
      exact rootChoose_le n r
    _≤(1/R)*(((r+n+1:ℕ):ℝ)*((r+n).choose n:ℝ)*R^r) := by
      cases r with
      | zero => simp; positivity
      | succ k =>
        simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,
          Nat.cast_succ,pow_succ]
        have hR0 : R≠0 := hR.ne'
        field_simp [hR0]
        have hh : 0≤((k+1+n).choose n:ℝ)*R^k := by positivity
        nlinarith

private theorem power_orbit_hasDerivAt (n : ℕ) (w : ℂ) (hw : ‖w‖<1) :
    HasDerivAt (powerOrbit n) (powerOrbitDeriv n w) w := by
  let R : ℝ := (1+‖w‖)/2
  have hR : 0<R := by dsimp [R]; positivity
  have hR1 : R<1 := by dsimp [R]; linarith
  have hwR : ‖w‖<R := by dsimp [R]; linarith
  have hrho : ‖R‖<1 := by simpa [Real.norm_eq_abs,abs_of_pos hR] using hR1
  have hu := (summable_choose_weight n hrho).mul_left (1/R)
  have h0 : (0:ℂ)∈Metric.ball 0 R := by simpa using hR
  have hw' : w∈Metric.ball 0 R := by simpa [dist_eq_norm] using hwR
  have hd := hasDerivAt_tsum_of_isPreconnected hu
    (Metric.isOpen_ball : IsOpen (Metric.ball (0:ℂ) R)) Metric.isPreconnected_ball
    (fun r v _ => power_term_hasDerivAt n r v)
    (fun r v hv => power_deriv_bound n r hR v (by simpa [dist_eq_norm] using hv))
    h0 (power_terms_summable n 0 (by norm_num)) hw'
  exact hd

private theorem orbit_eq_prefactor_power (s : Cell) (n : ℕ) (t : ℝ) :
    orbit s n t=prefactor s n t • powerOrbit n (z s t) := by
  rw [orbit,powerOrbit,← tsum_const_smul'']
  apply tsum_congr
  intro r
  change (lp.single 2 (n+r,r) (prefactor s n t*(rootChoose n r:ℂ)*z s t^r):Fock)=_
  simpa only [smul_eq_mul,mul_assoc] using
    (lp.single_smul (E:=fun _ : ℕ×ℕ =>ℂ) 2 (n+r,r) (prefactor s n t) ((rootChoose n r:ℂ)*z s t^r))

def qdot (s : Cell) (t : ℝ) : ℂ :=
  ((-(energy s/s.hbar)*Real.sin (angle s t):ℝ):ℂ)+
    ((A s/s.hbar*Real.cos (angle s t):ℝ):ℂ)*I

def bdot (s : Cell) (t : ℝ) : ℂ :=
  ((-B s/s.hbar*Real.cos (angle s t):ℝ):ℂ)*I

def phasedot (s : Cell) (t : ℝ) : ℂ :=
  phase s t*(((A s/s.hbar:ℝ):ℂ)*I)

def zdot (s : Cell) (t : ℝ) : ℂ :=
  (bdot s t*q s t-b s t*qdot s t)/(q s t)^2

def prefactorDot (s : Cell) (n : ℕ) (t : ℝ) : ℂ :=
  phasedot s t*(q s t)⁻¹^(n+1)+
  phase s t*((n+1:ℂ)*(q s t)⁻¹^n*(-qdot s t/(q s t)^2))

private theorem angle_hasDerivAt (s : Cell) (t : ℝ) :
    HasDerivAt (angle s) (energy s/s.hbar) t := by
  convert ((hasDerivAt_id t).const_mul (energy s)).div_const s.hbar using 1 <;>
    simp [angle]

theorem q_hasDerivAt (s : Cell) (t : ℝ) : HasDerivAt (q s) (qdot s t) t := by
  have hc := ((angle_hasDerivAt s t).cos).ofReal_comp
  have hs := (((angle_hasDerivAt s t).sin).const_mul (A s/energy s)).ofReal_comp
  convert hc.add (hs.mul_const I) using 1
  simp only [qdot]
  push_cast
  field_simp [(energy_pos s).ne',s.hhbar.ne'] <;> ring

theorem b_hasDerivAt (s : Cell) (t : ℝ) : HasDerivAt (b s) (bdot s t) t := by
  have hs := (((angle_hasDerivAt s t).sin).const_mul (-B s/energy s)).ofReal_comp
  convert hs.mul_const I using 1
  simp only [bdot]
  push_cast
  field_simp [(energy_pos s).ne',s.hhbar.ne'] <;> ring

theorem phase_hasDerivAt (s : Cell) (t : ℝ) :
    HasDerivAt (phase s) (phasedot s t) t := by
  have h := (((hasDerivAt_id t).const_mul (A s)).div_const s.hbar).ofReal_comp
  change HasDerivAt (fun u : ℝ => Complex.exp (((A s*u/s.hbar:ℝ):ℂ)*I))
    (Complex.exp (((A s*t/s.hbar:ℝ):ℂ)*I)*(((A s/s.hbar:ℝ):ℂ)*I)) t
  simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,id_eq,mul_one] using (h.mul_const I).cexp

theorem z_hasDerivAt (s : Cell) (t : ℝ) : HasDerivAt (z s) (zdot s t) t := by
  exact (b_hasDerivAt s t).div (q_hasDerivAt s t) (q_ne_zero s t)

theorem prefactor_hasDerivAt (s : Cell) (n : ℕ) (t : ℝ) :
    HasDerivAt (prefactor s n) (prefactorDot s n t) t := by
  have hi := (hasDerivAt_inv (q_ne_zero s t)).scomp t (q_hasDerivAt s t)
  have h : HasDerivAt (fun u : ℝ => (q s u)⁻¹) (-qdot s t/(q s t)^2) t := by
    convert hi using 1 <;> simp only [Function.comp_def,smul_eq_mul] <;> ring
  convert (phase_hasDerivAt s t).mul (h.pow (n+1)) using 1 <;>
    simp [prefactor,prefactorDot] <;> ring

/-- The derivative is itself an actual Hilbert vector. There is no assumed
derivative, coordinatewise-to-Hilbert inference, or summability field. -/
def orbitDerivative (s : Cell) (n : ℕ) (t : ℝ) : Fock :=
  prefactor s n t • (zdot s t • powerOrbitDeriv n (z s t))+
    prefactorDot s n t • powerOrbit n (z s t)

theorem orbit_hasDerivAt (s : Cell) (n : ℕ) (t : ℝ) :
    HasDerivAt (orbit s n) (orbitDerivative s n t) t := by
  have hp := (power_orbit_hasDerivAt n (z s t) (norm_z_lt_one s t)).scomp t (z_hasDerivAt s t)
  have h := (prefactor_hasDerivAt s n t).smul hp
  change HasDerivAt (fun u : ℝ => prefactor s n u • powerOrbit n (z s u))
    (orbitDerivative s n t) t at h
  have he : orbit s n=(fun u : ℝ => prefactor s n u • powerOrbit n (z s u)) :=
    funext (fun u => orbit_eq_prefactor_power s n u)
  rw [← he] at h
  exact h

/-- Actual active generator coordinate, on its number-weight domain.
The lower pair coefficient vanishes on p=0 or q=0; Nat subtraction causes no
spurious boundary contribution. Both pair terms are retained. -/
def activeGeneratorRaw (s : Cell) (f : Fock) (j : ℕ×ℕ) : ℂ :=
  ((A s:ℂ)*((j.1+j.2:ℕ):ℂ))*f j +
  (B s:ℂ)*(Real.sqrt ((j.1*j.2:ℕ):ℝ):ℂ)*f (j.1-1,j.2-1) +
  (B s:ℂ)*(Real.sqrt (((j.1+1)*(j.2+1):ℕ):ℝ):ℂ)*f (j.1+1,j.2+1)

/-- The graph of the actual operator, without a supplied derivative or any
assumed identification with the orbit. -/
def ActiveGeneratorGraph (s : Cell) (f g : Fock) : Prop :=
  NumberDomain f ∧ ∀ j,g j=activeGeneratorRaw s f j

private theorem qdot_linear (s : Cell) (t : ℝ) :
    qdot s t=(I/(s.hbar:ℂ))*((A s:ℂ)*q s t+(B s:ℂ)*b s t) := by
  have hE := congrArg (fun x : ℝ => x*Real.sin (angle s t)) (energy_sq s)
  dsimp only at hE
  apply Complex.ext <;>
    simp only [qdot,q,b,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,
    zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero,zero_div] <;>
    field_simp [(energy_pos s).ne',s.hhbar.ne'] <;> nlinarith [hE]

private theorem bdot_linear (s : Cell) (t : ℝ) :
    bdot s t=(-I/(s.hbar:ℂ))*((B s:ℂ)*q s t+(A s:ℂ)*b s t) := by
  apply Complex.ext <;>
    simp only [bdot,q,b,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,
    zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,neg_zero,zero_div] <;>
    field_simp [(energy_pos s).ne',s.hhbar.ne'] <;> ring

theorem zdot_riccati (s : Cell) (t : ℝ) :
    zdot s t=(-I/(s.hbar:ℂ))*
      ((B s:ℂ)+2*(A s:ℂ)*z s t+(B s:ℂ)*z s t^2) := by
  rw [zdot,qdot_linear,bdot_linear]
  unfold z
  field_simp [q_ne_zero s t,(show (s.hbar:ℂ)≠0 by exact_mod_cast s.hhbar.ne')]
  ring

theorem prefactorDot_riccati (s : Cell) (n : ℕ) (t : ℝ) :
    prefactorDot s n t=(-I/(s.hbar:ℂ))*
      ((n:ℂ)*(A s:ℂ)+(n+1:ℂ)*(B s:ℂ)*z s t)*prefactor s n t := by
  unfold prefactorDot prefactor phasedot z
  rw [qdot_linear]
  simp only [pow_succ,inv_pow]
  push_cast
  field_simp [q_ne_zero s t,pow_ne_zero n (q_ne_zero s t),
    (show (s.hbar:ℂ)≠0 by exact_mod_cast s.hhbar.ne')]
  push_cast
  ring

def coefficientDot (s : Cell) (n r : ℕ) (t : ℝ) : ℂ :=
  (prefactorDot s n t*(rootChoose n r:ℂ))*z s t^r+
    (prefactor s n t*(rootChoose n r:ℂ))*
      ((r:ℂ)*z s t^(r-1)*zdot s t)

theorem coefficient_hasDerivAt (s : Cell) (n r : ℕ) (t : ℝ) :
    HasDerivAt (coefficient s n r) (coefficientDot s n r t) t := by
  convert ((prefactor_hasDerivAt s n t).mul_const (rootChoose n r:ℂ)).mul ((z_hasDerivAt s t).pow r) using 1 <;>
    simp [coefficient,coefficientDot]

private theorem rootChoose_sq (n r : ℕ) :
    rootChoose n r^2=((r+n).choose n:ℝ) :=
  Real.sq_sqrt (by positivity)

private theorem choose_ladder (n r : ℕ) :
    ((r+n).choose n:ℝ)*(r+n+1:ℝ)=
      ((r+1+n).choose n:ℝ)*(r+1:ℝ) := by
  have hrn : r+n+1-n=r+1 := by omega
  have h := Nat.choose_mul_succ_eq (r+n) n
  rw [hrn] at h
  have hh : (r+n).choose n*(r+n+1)=(r+1+n).choose n*(r+1) := by
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  exact_mod_cast hh

private theorem lower_root_ladder (n r : ℕ) :
    Real.sqrt (((n+r+1)*(r+1):ℕ):ℝ)*rootChoose n r=
      (r+1:ℝ)*rootChoose n (r+1) := by
  have h0 := rootChoose_nonneg n r
  have h1 := rootChoose_nonneg n (r+1)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),rootChoose_sq,rootChoose_sq]
  have h := congrArg (fun x : ℝ => x*(r+1:ℝ)) (choose_ladder n r)
  push_cast at h ⊢
  nlinarith

private theorem upper_root_ladder (n r : ℕ) :
    Real.sqrt (((n+r+1)*(r+1):ℕ):ℝ)*rootChoose n (r+1)=
      (n+r+1:ℝ)*rootChoose n r := by
  have h0 := rootChoose_nonneg n r
  have h1 := rootChoose_nonneg n (r+1)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),rootChoose_sq,rootChoose_sq]
  have h := congrArg (fun x : ℝ => x*(n+r+1:ℝ)) (choose_ladder n r)
  push_cast at h ⊢
  nlinarith

private theorem coefficient_polynomial_ode (s : Cell) (n r : ℕ) (t : ℝ) :
    ((s.hbar:ℂ)*I)*coefficientDot s n r t=
      prefactor s n t*(rootChoose n r:ℂ)*
        ((A s:ℂ)*(n+2*r:ℂ)*z s t^r+
         (B s:ℂ)*(r:ℂ)*z s t^(r-1)+
         (B s:ℂ)*(n+r+1:ℂ)*z s t^(r+1)) := by
  rw [coefficientDot,prefactorDot_riccati,zdot_riccati]
  cases r with
  | zero =>
    simp only [Nat.cast_zero,pow_zero,zero_mul,mul_zero,zero_add,add_zero,
      Nat.zero_sub,pow_one]
    field_simp [(show (s.hbar:ℂ)≠0 by exact_mod_cast s.hhbar.ne')]
    ring_nf <;> norm_num [Complex.I_sq] <;> ring
  | succ k =>
    simp only [Nat.succ_sub_one,pow_succ,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    field_simp [(show (s.hbar:ℂ)≠0 by exact_mod_cast s.hhbar.ne')]
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

private def jacobiCoefficient (s : Cell) (n r : ℕ) (t : ℝ) : ℂ :=
  (A s:ℂ)*(n+2*r:ℂ)*coefficient s n r t+
    (B s:ℂ)*(Real.sqrt (((n+r)*r:ℕ):ℝ):ℂ)*coefficient s n (r-1) t+
    (B s:ℂ)*(Real.sqrt (((n+r+1)*(r+1):ℕ):ℝ):ℂ)*coefficient s n (r+1) t

theorem coefficient_jacobi_ode (s : Cell) (n r : ℕ) (t : ℝ) :
    ((s.hbar:ℂ)*I)*coefficientDot s n r t=jacobiCoefficient s n r t := by
  rw [coefficient_polynomial_ode]
  cases r with
  | zero =>
    have hu : (Real.sqrt (((n+0+1)*(0+1):ℕ):ℝ):ℂ)*(rootChoose n (0+1):ℂ)=
        (n+0+1:ℂ)*(rootChoose n 0:ℂ) := by
      exact_mod_cast upper_root_ladder n 0
    simp only [jacobiCoefficient,coefficient,Nat.zero_sub,Nat.mul_zero,
      Nat.cast_zero,Real.sqrt_zero,Complex.ofReal_zero,mul_zero,zero_mul,add_zero]
    linear_combination -(B s:ℂ)*prefactor s n t*z s t*hu
  | succ k =>
    have hl : (Real.sqrt (((n+k+1)*(k+1):ℕ):ℝ):ℂ)*(rootChoose n k:ℂ)=
        (k+1:ℂ)*(rootChoose n (k+1):ℂ) := by
      exact_mod_cast lower_root_ladder n k
    have hu : (Real.sqrt (((n+(k+1)+1)*((k+1)+1):ℕ):ℝ):ℂ)*
        (rootChoose n ((k+1)+1):ℂ)=
        (n+(k+1)+1:ℂ)*(rootChoose n (k+1):ℂ) := by
      exact_mod_cast upper_root_ladder n (k+1)
    simp only [jacobiCoefficient,coefficient,Nat.succ_eq_add_one,Nat.add_sub_cancel,
      Nat.cast_add,Nat.cast_one,Nat.cast_mul] at *
    linear_combination (norm := ring_nf)
      -(B s:ℂ)*prefactor s n t*z s t^k*hl -
      (B s:ℂ)*prefactor s n t*z s t^(k+1+1)*hu
    all_goals simp [Nat.add_assoc,mul_comm,mul_left_comm,mul_assoc]

private theorem derivative_charge_coordinate (s : Cell) (n r : ℕ) (t : ℝ) :
    orbitDerivative s n t (n+r,r)=coefficientDot s n r t := by
  have h := ((evaluation (n+r,r)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (orbit_hasDerivAt s n t)
  change HasDerivAt (fun u : ℝ => orbit s n u (n+r,r))
    (orbitDerivative s n t (n+r,r)) t at h
  have hh : HasDerivAt (coefficient s n r)
      (orbitDerivative s n t (n+r,r)) t := by
    simpa only [orbit_charge_coordinate] using h
  exact hh.unique (coefficient_hasDerivAt s n r t)

private theorem derivative_off_charge (s : Cell) (n : ℕ) (t : ℝ)
    (j : ℕ×ℕ) (hj : j.1≠n+j.2) : orbitDerivative s n t j=0 := by
  have h := ((evaluation j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (orbit_hasDerivAt s n t)
  change HasDerivAt (fun u : ℝ => orbit s n u j)
    (orbitDerivative s n t j) t at h
  have hh : HasDerivAt (fun _ : ℝ => (0:ℂ)) (orbitDerivative s n t j) t := by
    simpa only [orbit_coordinate,if_neg hj] using h
  exact hh.unique (hasDerivAt_const t 0)

private theorem generator_on_charge (s : Cell) (n r : ℕ) (t : ℝ) :
    activeGeneratorRaw s (orbit s n t) (n+r,r)=jacobiCoefficient s n r t := by
  cases r with
  | zero =>
    simp [activeGeneratorRaw,jacobiCoefficient,orbit_charge_coordinate,
      orbit_coordinate,coefficient,Nat.add_assoc]
  | succ k =>
    have hl : n+(k+1)-1=n+k := by omega
    simp [activeGeneratorRaw,jacobiCoefficient,orbit_charge_coordinate,
      orbit_coordinate,hl,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,
      Nat.mul_comm]
    left
    left
    ring

private theorem generator_off_charge (s : Cell) (n : ℕ) (t : ℝ)
    (j : ℕ×ℕ) (hj : j.1≠n+j.2) :
    activeGeneratorRaw s (orbit s n t) j=0 := by
  have hu : j.1+1≠n+(j.2+1) := by omega
  by_cases hp : j.1=0
  · have h0 : 0≠n+j.2 := by simpa only [hp] using hj
    have h1 : 1≠n+(j.2+1) := by simpa only [hp,Nat.zero_add] using hu
    simp [activeGeneratorRaw,orbit_coordinate,hp,h0,h1]
  · by_cases hq : j.2=0
    · have h0 : j.1≠n := by simpa only [hq,Nat.add_zero] using hj
      have h1 : j.1+1≠n+1 := by omega
      simp [activeGeneratorRaw,orbit_coordinate,hq,h0,h1]
    · have hl : j.1-1≠n+(j.2-1) := by omega
      simp [activeGeneratorRaw,orbit_coordinate,hj,hu,hl]

/-- Actual Hilbert-vector Schrodinger equation on the actual number domain.
Both pair terms and every initial n are retained. No ODE/conditional-kernel
statement is a parameter or a record field. SOURCE ONLY UNTIL ROOT CHECKS. -/
theorem orbit_schrodinger (s : Cell) (n : ℕ) (t : ℝ) :
    ActiveGeneratorGraph s (orbit s n t)
      (((s.hbar:ℂ)*I) • orbitDerivative s n t) := by
  refine ⟨orbit_number_domain s n t,?_⟩
  intro j
  change ((s.hbar:ℂ)*I)*orbitDerivative s n t j=_
  by_cases hj : j.1=n+j.2
  · have he : j=(n+j.2,j.2) := Prod.ext hj rfl
    rw [he,derivative_charge_coordinate,generator_on_charge]
    exact coefficient_jacobi_ode s n j.2 t
  · rw [derivative_off_charge s n t j hj,generator_off_charge s n t j hj,mul_zero]

/-- The combined intended single-cell source leaf. The derivative and
Hamiltonian image are actual Fock vectors; no generator graph fact is assumed.
The separately computed vacuum coordinate can be consumed without new norms. -/
theorem actual_source_cell_orbit (s : Cell) (n : ℕ) (t : ℝ) :
    ‖orbit s n t‖=1 ∧
    HasDerivAt (orbit s n) (orbitDerivative s n t) t ∧
    ActiveGeneratorGraph s (orbit s n t)
      (((s.hbar:ℂ)*I) • orbitDerivative s n t) ∧
    (∀ m : ℕ,orbit s n t (m,0)=
      if m=n then vacuumFactor s t*conditionalMultiplier s t^n else 0) :=
  ⟨orbit_norm s n t,orbit_hasDerivAt s n t,orbit_schrodinger s n t,
    (fun m => orbit_vacuum_coordinate s n m t)⟩

/-!
QUALIFICATION BOUNDARY: every theorem above is uncompiled SOURCE, not checked
credit. The full target is the final combined theorem, not scalar identities or
norm-only helper counts. ROOT must first qualify imports, all proof terms and
axioms at unchanged caps. If an elaboration proof fails, preserve the exact
statement and expose its earliest failed dependency; do not replace it with an
assumed generator/ODE or specialize n. The full unitary on arbitrary b-excited
input, general-domain operator symmetry/uniqueness/norm-one extension, finite-cell
source N/N application and continuum normalized readout are not exported by this
local leaf. The generator is explicitly NORMAL ORDERED: the literal printed
cell polynomial has the additional scalar epsilon=m*Phi. Its source return
multiplies the orbit and its vacuum factor by exp(-i*m*Phi*t/hbar); the separate
ROOT printed-polynomial bridge must preserve that common scalar phase.
-/

end SixBirdsQGGR.Literature.ActualPairOrbit
end


/-! Actual source single-cell field-polynomial dictionary, with every
occupation retained on the common finite-support core.  The two indices
here are particle/antiparticle species of ONE spatial cell.  This is the
explicitly flattened field realization, not an error estimate for full omega.
No boundedness of these ladder maps on the Hilbert completion is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators
namespace SixBirdsQGGR.Literature.ActualPairOrbit.SourceField
abbrev Core := ActualOccupationWickReturn.Core
abbrev End := Module.End ℂ Core
abbrev a : End := ActualOccupationWickReturn.annihilateA
abbrev ad : End := ActualOccupationWickReturn.createA
abbrev b : End := ActualOccupationWickReturn.annihilateB
abbrev bd : End := ActualOccupationWickReturn.createB

def number : End := ad*a+bd*b
def pair : End := ad*bd+b*a

private theorem root_product (n : ℕ) : ActualOccupationWickReturn.root n*ActualOccupationWickReturn.root n=(n:ℂ) := by
  simpa only [pow_two] using ActualOccupationWickReturn.root_sq n

private theorem core_end_ext (T S : End)
    (h : ∀ n m,T (ActualOccupationWickReturn.ket n m)=S (ActualOccupationWickReturn.ket n m)) : T=S := by
  apply Finsupp.lhom_ext
  rintro ⟨n,m⟩ z
  have hz : Finsupp.single (n,m) z=z • ActualOccupationWickReturn.ket n m := by
    simp only [ActualOccupationWickReturn.ket,Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [hz,map_smul,map_smul,h]

/-- CCR is earned on the full unbounded-occupation core. -/
theorem b_bd_ccr : b*bd=bd*b+1 := by
  apply core_end_ext
  intro n m
  change ActualOccupationWickReturn.annihilateB (ActualOccupationWickReturn.createB (ActualOccupationWickReturn.ket n m))=
    ActualOccupationWickReturn.createB (ActualOccupationWickReturn.annihilateB (ActualOccupationWickReturn.ket n m))+ActualOccupationWickReturn.ket n m
  cases m with
  | zero =>
    simp only [ActualOccupationWickReturn.createB_ket,map_smul,ActualOccupationWickReturn.annihilateB_succ,
      ActualOccupationWickReturn.annihilateB_zero,map_zero,zero_add,smul_smul,root_product,
      Nat.cast_one,one_smul]
  | succ m =>
    simp only [ActualOccupationWickReturn.createB_ket,map_smul,ActualOccupationWickReturn.annihilateB_succ,smul_smul,
      root_product,Nat.cast_add,Nat.cast_one,add_smul,one_smul]

/-- Zero-time rest-frequency field coefficients in the source's hbar/c
normalization; the spatial cell basis is separately L2 normalized. -/
def fieldScale (m hbar : ℝ) : ℂ := ((hbar/Real.sqrt (2*m):ℝ):ℂ)
def momentumScale (m c : ℝ) : ℂ := ((c*Real.sqrt (m/2):ℝ):ℂ)
def phi (m hbar : ℝ) : End := fieldScale m hbar • (a+bd)
def phiDagger (m hbar : ℝ) : End := fieldScale m hbar • (ad+b)
def pi (m c : ℝ) : End := (Complex.I*momentumScale m c) • (ad-b)
def piDagger (m c : ℝ) : End := (-Complex.I*momentumScale m c) • (a-bd)

theorem field_scale_square {m : ℝ} (hm : 0 < m) (hbar : ℝ) :
    fieldScale m hbar^2=((hbar^2/(2*m):ℝ):ℂ) := by
  have hroot : Real.sqrt (2*m)^2=2*m := Real.sq_sqrt (by positivity)
  have he : (hbar/Real.sqrt (2*m))^2=hbar^2/(2*m) := by
    rw [div_pow,hroot]
  change ((hbar/Real.sqrt (2*m):ℝ):ℂ)^2=_
  exact_mod_cast he

theorem momentum_scale_square {m : ℝ} (hm : 0 < m) (c : ℝ) :
    momentumScale m c^2=((c^2*m/2:ℝ):ℂ) := by
  have hroot : Real.sqrt (m/2)^2=m/2 := Real.sq_sqrt (by positivity)
  have he : (c*Real.sqrt (m/2))^2=c^2*m/2 := by rw [mul_pow,hroot]; ring
  change ((c*Real.sqrt (m/2):ℝ):ℂ)^2=_
  exact_mod_cast he

theorem field_product {m : ℝ} (hm : 0 < m) (hbar : ℝ) :
    phiDagger m hbar*phi m hbar=
      ((hbar^2/(2*m):ℝ):ℂ) • ((ad+b)*(a+bd)) := by
  unfold phiDagger phi
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [← pow_two,field_scale_square hm]

theorem momentum_product {m : ℝ} (hm : 0 < m) (c : ℝ) :
    pi m c*piDagger m c=
      ((c^2*m/2:ℝ):ℂ) • ((ad-b)*(a-bd)) := by
  unfold pi piDagger
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  have hi : (Complex.I*momentumScale m c)*(-Complex.I*momentumScale m c)=
      momentumScale m c^2 := by
    calc
      _ = -Complex.I^2*momentumScale m c^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hi,momentum_scale_square hm]

/-- The independently interpreted local printed pi*pi† -mass term. -/
def interaction (m c hbar Phi : ℝ) : End :=
  ((4*Phi/c^2:ℝ):ℂ) •
    (pi m c*piDagger m c-
      ((m^2*c^2/(2*hbar^2):ℝ):ℂ) • (phiDagger m hbar*phi m hbar))

/-- Normal ordering includes the actual vacuum scalar m*Phi.  The pair
term has coefficient -3*m*Phi even though spatial gradients were omitted. -/
theorem source_interaction_normal_order {m c hbar : ℝ}
    (hm : 0 < m) (hc : c ≠ 0) (hhbar : hbar ≠ 0) (Phi : ℝ) :
    interaction m c hbar Phi=
      ((m*Phi:ℝ):ℂ) • (number+1-(3:ℂ) • pair) := by
  have hp : ((4*Phi/c^2:ℝ):ℂ)*((c^2*m/2:ℝ):ℂ)=
      (2:ℂ)*((m*Phi:ℝ):ℂ) := by
    push_cast
    have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc
    field_simp [hc']
    <;> ring
  have hq : ((4*Phi/c^2:ℝ):ℂ)*
      (((m^2*c^2/(2*hbar^2):ℝ):ℂ)*((hbar^2/(2*m):ℝ):ℂ))=((m*Phi:ℝ):ℂ) := by
    push_cast
    have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc
    have hh' : (hbar:ℂ) ≠ 0 := by exact_mod_cast hhbar
    have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hc',hh',hm']
    <;> ring
  unfold interaction
  rw [momentum_product hm,field_product hm]
  have hn : ((4*Phi/c^2:ℝ):ℂ) •
      (((c^2*m/2:ℝ):ℂ) • ((ad-b)*(a-bd))-
        ((m^2*c^2/(2*hbar^2):ℝ):ℂ) •
          (((hbar^2/(2*m):ℝ):ℂ) • ((ad+b)*(a+bd))))=
      (((4*Phi/c^2:ℝ):ℂ)*((c^2*m/2:ℝ):ℂ)) • ((ad-b)*(a-bd))-
        (((4*Phi/c^2:ℝ):ℂ)*
          (((m^2*c^2/(2*hbar^2):ℝ):ℂ)*((hbar^2/(2*m):ℝ):ℂ))) • ((ad+b)*(a+bd)) := by
    module
  rw [hn,hp,hq]
  have he : (2:ℂ) • ((ad-b)*(a-bd))-((ad+b)*(a+bd))=
      number+1-(3:ℂ) • pair := by
    apply LinearMap.ext
    intro v
    change (2:ℂ) • ((ad-b) ((a-bd) v))-(ad+b) ((a+bd) v)=
      ad (a v)+bd (b v)+v-(3:ℂ) • (ad (bd v)+b (a v))
    simp only [LinearMap.sub_apply,LinearMap.add_apply,map_sub,map_add]
    have hcc := LinearMap.congr_fun b_bd_ccr v
    change b (bd v)=bd (b v)+v at hcc
    rw [hcc]
    module
  calc
    _ = ((m*Phi:ℝ):ℂ) • ((2:ℂ) • ((ad-b)*(a-bd))-((ad+b)*(a+bd))) := by
      module
    _ = _ := by rw [he]

def fullHamiltonian (m c hbar Phi : ℝ) : End :=
  ((m*c^2:ℝ):ℂ) • number+interaction m c hbar Phi

/-- Source polynomial -> exact same A/B used by the active Jacobi orbit.
The constant term is retained for its separate common-phase return. -/
theorem source_full_hamiltonian {m c hbar : ℝ}
    (hm : 0 < m) (hc : c ≠ 0) (hhbar : hbar ≠ 0) (Phi : ℝ) :
    fullHamiltonian m c hbar Phi=
      ((m*c^2+m*Phi:ℝ):ℂ) • number+
      ((-3*m*Phi:ℝ):ℂ) • pair+((m*Phi:ℝ):ℂ) • (1:End) := by
  rw [fullHamiltonian,source_interaction_normal_order hm hc hhbar]
  push_cast
  module

theorem number_ket (n m : ℕ) :
    number (ActualOccupationWickReturn.ket n m)=
      ((n:ℂ)+(m:ℂ)) • ActualOccupationWickReturn.ket n m := by
  change ActualOccupationWickReturn.createA
      (ActualOccupationWickReturn.annihilateA (ActualOccupationWickReturn.ket n m))+
    ActualOccupationWickReturn.createB
      (ActualOccupationWickReturn.annihilateB (ActualOccupationWickReturn.ket n m))=_
  cases n <;> cases m <;>
    simp only [ActualOccupationWickReturn.annihilateA_zero,
      ActualOccupationWickReturn.annihilateB_zero,
      ActualOccupationWickReturn.annihilateA_succ,
      ActualOccupationWickReturn.annihilateB_succ,
      ActualOccupationWickReturn.createA_ket,ActualOccupationWickReturn.createB_ket,
      map_zero,map_smul,smul_smul,root_product,Nat.cast_zero,zero_add,add_zero,zero_smul,
      add_smul]

/-- Literal pair shifts at every occupation, including vacuum boundaries. -/
theorem pair_ket (n m : ℕ) :
    pair (ActualOccupationWickReturn.ket n m)=
      (ActualOccupationWickReturn.root (n+1)*ActualOccupationWickReturn.root (m+1)) •
        ActualOccupationWickReturn.ket (n+1) (m+1)+
      (ActualOccupationWickReturn.root n*ActualOccupationWickReturn.root m) •
        ActualOccupationWickReturn.ket (n-1) (m-1) := by
  have hz : ActualOccupationWickReturn.root 0=0 := by
    have hs : ActualOccupationWickReturn.root 0^2=(0:ℂ) := by
      simpa only [Nat.cast_zero] using ActualOccupationWickReturn.root_sq 0
    exact sq_eq_zero_iff.mp hs
  change ActualOccupationWickReturn.createA
      (ActualOccupationWickReturn.createB (ActualOccupationWickReturn.ket n m))+
    ActualOccupationWickReturn.annihilateB
      (ActualOccupationWickReturn.annihilateA (ActualOccupationWickReturn.ket n m))=_
  cases n <;> cases m <;>
    simp only [ActualOccupationWickReturn.annihilateA_zero,
      ActualOccupationWickReturn.annihilateB_zero,
      ActualOccupationWickReturn.annihilateA_succ,
      ActualOccupationWickReturn.annihilateB_succ,
      ActualOccupationWickReturn.createA_ket,ActualOccupationWickReturn.createB_ket,
      map_zero,map_smul,smul_smul,hz,mul_zero,zero_mul,zero_smul,smul_zero,add_zero,
      Nat.add_sub_cancel,mul_comm]

/-- Actual source field polynomial has precisely the full active ladder
action, plus its retained scalar; no fixed-particle restriction is used. -/
theorem source_full_ket {m c hbar : ℝ}
    (hm : 0 < m) (hc : c ≠ 0) (hhbar : hbar ≠ 0) (Phi : ℝ) (n r : ℕ) :
    fullHamiltonian m c hbar Phi (ActualOccupationWickReturn.ket n r)=
      ((m*c^2+m*Phi:ℝ):ℂ) •
        (((n:ℂ)+(r:ℂ)) • ActualOccupationWickReturn.ket n r)+
      ((-3*m*Phi:ℝ):ℂ) •
        ((ActualOccupationWickReturn.root (n+1)*ActualOccupationWickReturn.root (r+1)) •
            ActualOccupationWickReturn.ket (n+1) (r+1)+
          (ActualOccupationWickReturn.root n*ActualOccupationWickReturn.root r) •
            ActualOccupationWickReturn.ket (n-1) (r-1))+
      ((m*Phi:ℝ):ℂ) • ActualOccupationWickReturn.ket n r := by
  rw [source_full_hamiltonian hm hc hhbar]
  change ((m*c^2+m*Phi:ℝ):ℂ) • number (ActualOccupationWickReturn.ket n r)+
    ((-3*m*Phi:ℝ):ℂ) • pair (ActualOccupationWickReturn.ket n r)+
    ((m*Phi:ℝ):ℂ) • ActualOccupationWickReturn.ket n r=_
  rw [number_ket,pair_ket]

end SixBirdsQGGR.Literature.ActualPairOrbit.SourceField
end


/-!
P6307: SAME actual weighted-domain graph symmetry and strong-solution uniqueness.
SOURCE ONLY / UNCOMPILED. ROOT is sole compiler. The parent import is the
intended qualified P6304 API, not a claim that P6304 has already passed.

No symmetric/self-adjoint/propagator field is assumed. The three weighted
images are constructed from the actual NumberDomain witness, the two pair
images are proved adjoint by an earned absolutely convergent reindexing, and
uniqueness is proved by the derivative of the actual difference norm.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators InnerProductSpace ComplexConjugate
open Complex

namespace SixBirdsQGGR.Literature.ActualPairOrbit.Symmetry

private def up (j : ℕ×ℕ) : ℕ×ℕ := (j.1+1,j.2+1)
private def down (j : ℕ×ℕ) : ℕ×ℕ := (j.1-1,j.2-1)

private theorem up_injective : Function.Injective up := by
  intro j k h
  apply Prod.ext
  · have hh := congrArg Prod.fst h
    dsimp [up] at hh
    omega
  · have hh := congrArg Prod.snd h
    dsimp [up] at hh
    omega

private theorem down_up (j : ℕ×ℕ) : down (up j)=j := by
  simp [up,down]

private theorem range_up_iff (j : ℕ×ℕ) :
    j∈Set.range up ↔ 0<j.1 ∧ 0<j.2 := by
  constructor
  · rintro ⟨k,rfl⟩
    simp [up]
  · intro hj
    refine ⟨down j,?_⟩
    apply Prod.ext <;> dsimp [up,down] <;> omega

private theorem square_summable (f : Fock) : Summable (fun j => ‖f j‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    (lp.memℓp f).summable (by norm_num : (0:ℝ)<(2:ENNReal).toReal)

private theorem mem_of_square_summable (f : (ℕ×ℕ)→ℂ)
    (hf : Summable (fun j => ‖f j‖^2)) : Memℓp f 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hf

private theorem mem_dominated (f : (ℕ×ℕ)→ℂ) (g : Fock)
    (h : ∀ j,‖f j‖≤‖g j‖) : Memℓp f 2 := by
  apply mem_of_square_summable
  apply Summable.of_nonneg_of_le (fun j => sq_nonneg ‖f j‖) _ (square_summable g)
  intro j
  have hh := h j
  nlinarith [norm_nonneg (f j),norm_nonneg (g j)]

private def weightWitness (f : Fock) (hf : NumberDomain f) : Fock :=
  Classical.choose hf

private theorem weightWitness_apply (f : Fock) (hf : NumberDomain f) (j : ℕ×ℕ) :
    weightWitness f hf j=((1+j.1+j.2:ℕ):ℂ)*f j :=
  Classical.choose_spec hf j

/-- Actual shifted lp witness; no claimed Fock evolution occurs here. -/
private def pullUp (f : Fock) : Fock :=
  ⟨fun j => f (up j),mem_of_square_summable _ <| by
    simpa only [Function.comp_def] using (square_summable f).comp_injective up_injective⟩

private def pushRaw (f : Fock) (j : ℕ×ℕ) : ℂ :=
  if 0<j.1 ∧ 0<j.2 then f (down j) else 0

private theorem push_mem (f : Fock) : Memℓp (pushRaw f) 2 := by
  apply mem_of_square_summable
  have hout : ∀ j∉Set.range up,‖pushRaw f j‖^2=0 := by
    intro j hj
    have hn : ¬(0<j.1 ∧ 0<j.2) := by simpa only [← range_up_iff] using hj
    simp [pushRaw,hn]
  apply (up_injective.summable_iff hout).1
  simpa [Function.comp_def,pushRaw,up,down] using square_summable f

private def pushUp (f : Fock) : Fock := ⟨pushRaw f,push_mem f⟩

private def numberRaw (f : Fock) (j : ℕ×ℕ) : ℂ :=
  ((j.1+j.2:ℕ):ℂ)*f j

private def createRaw (f : Fock) (j : ℕ×ℕ) : ℂ :=
  (Real.sqrt ((j.1*j.2:ℕ):ℝ):ℂ)*f (down j)

private def annihilateRaw (f : Fock) (j : ℕ×ℕ) : ℂ :=
  (Real.sqrt (((j.1+1)*(j.2+1):ℕ):ℝ):ℂ)*f (up j)

private theorem create_weight_bound (j : ℕ×ℕ) (hj : 0<j.1 ∧ 0<j.2) :
    Real.sqrt ((j.1*j.2:ℕ):ℝ)≤((1+(j.1-1)+(j.2-1):ℕ):ℝ) := by
  obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj.1)
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj.2)
  rw [hp,hq]
  simp only [Nat.succ_sub_one,Nat.add_sub_cancel]
  apply (Real.sqrt_le_left (by positivity)).2
  push_cast
  have hprod : 0≤(p:ℝ)*(q:ℝ) := by positivity
  nlinarith [sq_nonneg (p:ℝ),sq_nonneg (q:ℝ)]

private theorem annihilate_weight_bound (j : ℕ×ℕ) :
    Real.sqrt (((j.1+1)*(j.2+1):ℕ):ℝ)≤
      ((1+(j.1+1)+(j.2+1):ℕ):ℝ) := by
  apply (Real.sqrt_le_left (by positivity)).2
  push_cast
  have hprod : 0≤(j.1:ℝ)*(j.2:ℝ) := by positivity
  nlinarith [sq_nonneg (j.1:ℝ),sq_nonneg (j.2:ℝ)]

private theorem number_mem (f : Fock) (hf : NumberDomain f) :
    Memℓp (numberRaw f) 2 := by
  apply mem_dominated _ (weightWitness f hf)
  intro j
  rw [weightWitness_apply]
  simp only [numberRaw,norm_mul,Complex.norm_natCast]
  gcongr
  norm_cast
  omega

private theorem create_mem (f : Fock) (hf : NumberDomain f) :
    Memℓp (createRaw f) 2 := by
  apply mem_dominated _ (pushUp (weightWitness f hf))
  intro j
  by_cases hj : 0<j.1 ∧ 0<j.2
  · change ‖createRaw f j‖≤‖pushRaw (weightWitness f hf) j‖
    rw [pushRaw,if_pos hj,weightWitness_apply]
    simp only [createRaw,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (create_weight_bound j hj) (norm_nonneg _)
  · have hb : j.1=0 ∨ j.2=0 := by omega
    rcases hb with hp|hq
    · simp [createRaw,pushUp,pushRaw,hj,hp]
    · simp [createRaw,pushUp,pushRaw,hj,hq]

private theorem annihilate_mem (f : Fock) (hf : NumberDomain f) :
    Memℓp (annihilateRaw f) 2 := by
  apply mem_dominated _ (pullUp (weightWitness f hf))
  intro j
  change ‖annihilateRaw f j‖≤‖weightWitness f hf (up j)‖
  rw [weightWitness_apply]
  simp only [annihilateRaw,up,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (annihilate_weight_bound j) (norm_nonneg _)

private def numberImage (f : Fock) (hf : NumberDomain f) : Fock :=
  ⟨numberRaw f,number_mem f hf⟩

private def createImage (f : Fock) (hf : NumberDomain f) : Fock :=
  ⟨createRaw f,create_mem f hf⟩

private def annihilateImage (f : Fock) (hf : NumberDomain f) : Fock :=
  ⟨annihilateRaw f,annihilate_mem f hf⟩

private theorem absolute_inner_series (f h : Fock) :
    Summable (fun j => ‖inner ℂ (f j) (h j)‖) := by
  apply Summable.of_nonneg_of_le (fun j => norm_nonneg _) _
    (lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) f h)
  intro j
  exact norm_inner_le_norm _ _

private theorem number_symmetric (f h : Fock) (hf : NumberDomain f)
    (hh : NumberDomain h) :
    inner ℂ f (numberImage h hh)=inner ℂ (numberImage f hf) h := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  simp [numberImage,numberRaw,RCLike.inner_apply',map_mul,mul_assoc,mul_comm,mul_left_comm]

private theorem create_annihilate_adjoint (f h : Fock) (hf : NumberDomain f)
    (hh : NumberDomain h) :
    inner ℂ f (createImage h hh)=inner ℂ (annihilateImage f hf) h := by
  -- Both whole-space bilinear series are absolutely summable, before reindexing.
  have habsLeft := absolute_inner_series f (createImage h hh)
  have habsRight := absolute_inner_series (annihilateImage f hf) h
  have hsupp : Function.support
      (fun j : ℕ×ℕ => inner ℂ (f j) (createImage h hh j)) ⊆ Set.range up := by
    intro j hj
    apply (range_up_iff j).2
    by_contra hn
    have hb : j.1=0 ∨ j.2=0 := by omega
    rcases hb with hp|hq
    · simp [Function.mem_support,createImage,createRaw,hp] at hj
    · simp [Function.mem_support,createImage,createRaw,hq] at hj
  calc
    _=∑' j,inner ℂ (f j) (createImage h hh j) := lp.inner_eq_tsum _ _
    _=∑' j,inner ℂ (f (up j)) (createImage h hh (up j)) :=
      (up_injective.tsum_eq hsupp).symm
    _=∑' j,inner ℂ (annihilateImage f hf j) (h j) := by
      apply tsum_congr
      intro j
      simp [createImage,createRaw,annihilateImage,annihilateRaw,up,down,
        RCLike.inner_apply',map_mul,mul_comm,mul_left_comm,mul_assoc]
    _=inner ℂ (annihilateImage f hf) h := (lp.inner_eq_tsum _ _).symm

private theorem annihilate_create_adjoint (f h : Fock) (hf : NumberDomain f)
    (hh : NumberDomain h) :
    inner ℂ f (annihilateImage h hh)=inner ℂ (createImage f hf) h := by
  have hc := congrArg conj (create_annihilate_adjoint h f hh hf)
  simpa only [inner_conj_symm] using hc.symm

private def operatorImage (s : Cell) (f : Fock) (hf : NumberDomain f) : Fock :=
  (A s:ℂ) • numberImage f hf+
    (B s:ℂ) • createImage f hf+(B s:ℂ) • annihilateImage f hf

private theorem operatorImage_apply (s : Cell) (f : Fock) (hf : NumberDomain f)
    (j : ℕ×ℕ) : operatorImage s f hf j=activeGeneratorRaw s f j := by
  simp [operatorImage,numberImage,createImage,annihilateImage,
    numberRaw,createRaw,annihilateRaw,up,down,activeGeneratorRaw,
    lp.coeFn_add,lp.coeFn_smul]
  ring

private theorem graph_image (s : Cell) {f g : Fock}
    (hfg : ActiveGeneratorGraph s f g) : g=operatorImage s f hfg.1 := by
  apply lp.ext
  funext j
  rw [hfg.2 j,operatorImage_apply]

private theorem operator_symmetric (s : Cell) (f h : Fock)
    (hf : NumberDomain f) (hh : NumberDomain h) :
    inner ℂ f (operatorImage s h hh)=inner ℂ (operatorImage s f hf) h := by
  simp only [operatorImage,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal]
  rw [number_symmetric f h hf hh,create_annihilate_adjoint f h hf hh,
    annihilate_create_adjoint f h hf hh]
  ring

/-- Earned symmetry of the SAME actual number-weight-domain graph.
No symmetry/self-adjointness/propagator premise is present. -/
theorem actual_graph_symmetric (s : Cell) {f g h k : Fock}
    (hfg : ActiveGeneratorGraph s f g) (hhk : ActiveGeneratorGraph s h k) :
    inner ℂ f k=inner ℂ g h := by
  rw [graph_image s hfg,graph_image s hhk]
  exact operator_symmetric s f h hfg.1 hhk.1

private theorem numberDomain_sub {f h : Fock} (hf : NumberDomain f)
    (hh : NumberDomain h) : NumberDomain (f-h) := by
  obtain ⟨wf,hwf⟩ := hf
  obtain ⟨wh,hwh⟩ := hh
  refine ⟨wf-wh,?_⟩
  intro j
  change wf j-wh j=((1+j.1+j.2:ℕ):ℂ)*(f j-h j)
  rw [hwf j,hwh j]
  ring

private theorem graph_sub (s : Cell) {f g h k : Fock}
    (hfg : ActiveGeneratorGraph s f g) (hhk : ActiveGeneratorGraph s h k) :
    ActiveGeneratorGraph s (f-h) (g-k) := by
  refine ⟨numberDomain_sub hfg.1 hhk.1,?_⟩
  intro j
  change g j-k j=activeGeneratorRaw s (f-h) j
  rw [hfg.2 j,hhk.2 j]
  simp only [activeGeneratorRaw,lp.coeFn_sub,Pi.sub_apply]
  ring

private theorem solution_re_inner_zero (s : Cell) {f d : Fock}
    (hfd : ActiveGeneratorGraph s f (((s.hbar:ℂ)*I) • d)) :
    (inner ℂ f d).re=0 := by
  have hs := actual_graph_symmetric s hfd hfd
  rw [inner_smul_right,inner_smul_left] at hs
  have hi := congrArg Complex.im hs
  have hre : (inner ℂ d f).re=(inner ℂ f d).re := inner_re_symm (𝕜:=ℂ) d f
  have him : s.hbar*(inner ℂ f d).re= -s.hbar*(inner ℂ f d).re := by
    simpa [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.mul_im,
      Complex.mul_re,hre] using hi
  have hz : s.hbar*(inner ℂ f d).re=0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left s.hhbar.ne'

private theorem solution_norm_sq_hasDerivAt_zero (s : Cell)
    {u : ℝ→Fock} {d : Fock} {t : ℝ} (hu : HasDerivAt u d t)
    (hg : ActiveGeneratorGraph s (u t) (((s.hbar:ℂ)*I) • d)) :
    HasDerivAt (fun x => ‖u x‖^2) 0 t := by
  have hr := solution_re_inner_zero s hg
  have hre : (inner ℂ d (u t)).re=(inner ℂ (u t) d).re := inner_re_symm (𝕜:=ℂ) d (u t)
  have hc := (hu.inner ℂ hu)
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  have hh' : HasDerivAt (fun x => (inner ℂ (u x) (u x)).re) 0 t := by
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.add_re,
      hre,hr,zero_add,add_zero] using hh
  have he : (fun x : ℝ => (inner ℂ (u x) (u x)).re)=(fun x : ℝ => ‖u x‖^2) := by
    funext x
    have hn := norm_sq_eq_re_inner (𝕜:=ℂ) (u x)
    change ‖u x‖^2=(inner ℂ (u x) (u x)).re at hn
    exact hn.symm
  rw [he] at hh'
  exact hh' 

/-- Uniqueness of arbitrary actual strong graph solutions on ALL real time.
Only differentiability, the actual graph equation and one initial equality are
assumed. The graph's symmetry was proved above, not supplied as an input. -/
theorem strong_solution_unique (s : Cell) (u v du dv : ℝ→Fock)
    (hu : ∀ t,HasDerivAt u (du t) t) (hv : ∀ t,HasDerivAt v (dv t) t)
    (hgu : ∀ t,ActiveGeneratorGraph s (u t) (((s.hbar:ℂ)*I) • du t))
    (hgv : ∀ t,ActiveGeneratorGraph s (v t) (((s.hbar:ℂ)*I) • dv t))
    (t0 : ℝ) (h0 : u t0=v t0) : u=v := by
  let w : ℝ→Fock := fun t => u t-v t
  let dw : ℝ→Fock := fun t => du t-dv t
  have hw : ∀ t,HasDerivAt w (dw t) t := fun t => (hu t).sub (hv t)
  have hgw : ∀ t,ActiveGeneratorGraph s (w t) (((s.hbar:ℂ)*I) • dw t) := by
    intro t
    simpa only [w,dw,← smul_sub] using graph_sub s (hgu t) (hgv t)
  have hd : ∀ t,HasDerivAt (fun x => ‖w x‖^2) 0 t :=
    fun t => solution_norm_sq_hasDerivAt_zero s (hw t) (hgw t)
  have hc : ∀ t,‖w t‖^2=‖w t0‖^2 := by
    intro t
    exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) t t0
  have hw0 : w t0=0 := by simp [w,h0]
  funext t
  have hz : ‖w t‖^2=0 := by simpa [hw0] using hc t
  have hn : ‖w t‖=0 := by nlinarith [norm_nonneg (w t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- Exact return to the explicitly constructed P6304 source orbit. This reuses
its qualified declarations; it does not reconstruct its infinite series or
assume a self-adjoint extension/global propagator. -/
theorem solution_equals_constructed_orbit (s : Cell) (n : ℕ) (u du : ℝ→Fock)
    (hu : ∀ t,HasDerivAt u (du t) t)
    (hgu : ∀ t,ActiveGeneratorGraph s (u t) (((s.hbar:ℂ)*I) • du t))
    (h0 : u 0=lp.single 2 (n,0) 1) : u=orbit s n := by
  apply strong_solution_unique s u (orbit s n) du (orbitDerivative s n)
    hu (orbit_hasDerivAt s n) hgu (orbit_schrodinger s n) 0
  rw [orbit_initial]
  exact h0

end SixBirdsQGGR.Literature.ActualPairOrbit.Symmetry
end
