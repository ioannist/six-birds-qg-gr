import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.KerrStationaryBHConsumer
import SixBirdsQGGR.Continuum.C2OutgoingNonstationarity
import SixBirdsQGGR.Continuum.KerrNativeQuantumEscape

/-!
FABLE P6010 SOURCE (core Lean only; no Mathlib, no project import).

Original row addressed: V2.C2.CONSUMPTION, "Prove matched readout/topology/parameter
consumer rules; negative joint obstruction discharges marginal only by marginal
obstruction or every-candidate lift." Controls: "Stationary certificate does not pay
evaporating return; joint negative does not imply geometric negative".
Frozen text: FINAL_PROPOSAL.md line 266 (the four consumption sentences).

This file states the RULES. It constructs no consumer instance and reads no target.
Family, readout, topology/norm, parameter and clause types are parameters, to be
instantiated by the accepted C2 objects (list at the end of this file).
-/
set_option autoImplicit false

namespace SixBirdsQGGR.Continuum.CausalConsumption

/-- The two sub-targets recorded as distinct in the declared family. -/
inductive TargetKind where
  | stationary | evaporating
  deriving DecidableEq, Repr

/-- The matched coordinates of a certificate or of a consuming atom. -/
structure Coordinates (Family Readout Topology Parameter : Type) where
  family : Family
  target : TargetKind
  readout : Readout
  topology : Topology
  parameter : Parameter

section Positive
variable {Family Readout Topology Parameter Clause : Type}

/-- A positive C2 certificate: its coordinates and the clauses ACTUALLY PROVED in its payload. -/
structure Certificate (Family Readout Topology Parameter Clause : Type) where
  at_ : Coordinates Family Readout Topology Parameter
  proved : Clause → Prop

/-- A consuming atom: the coordinates it reads and the clauses it demands. -/
structure Atom (Family Readout Topology Parameter Clause : Type) where
  at_ : Coordinates Family Readout Topology Parameter
  demanded : Clause → Prop

variable (c : Certificate Family Readout Topology Parameter Clause)
variable (a : Atom Family Readout Topology Parameter Clause)

/-- Family identification alone. -/
def SameFamily : Prop := c.at_.family = a.at_.family

/-- Matched readout, topology/norm, parameters and stationary/evaporating target. -/
def Matched : Prop :=
  c.at_.family = a.at_.family ∧ c.at_.target = a.at_.target ∧ c.at_.readout = a.at_.readout ∧
    c.at_.topology = a.at_.topology ∧ c.at_.parameter = a.at_.parameter

/-- The certificate pays clause `k` of the atom. -/
def PaysClause (k : Clause) : Prop := Matched c a ∧ a.demanded k ∧ c.proved k

/-- The certificate pays the whole atom. -/
def Pays : Prop := Matched c a ∧ ∀ k, a.demanded k → c.proved k

/-- An outgoing obligation: demanded and not paid by this certificate. -/
def Residual (k : Clause) : Prop := a.demanded k ∧ ¬ PaysClause c a k

/-- CONSUMER RULE. Whole-atom payment is exactly: matched, and every demanded clause proved. -/
theorem pays_iff : Pays c a ↔ Matched c a ∧ ∀ k, a.demanded k → PaysClause c a k :=
  ⟨fun h => ⟨h.1, fun k hk => ⟨h.1, hk, h.2 k hk⟩⟩, fun h => ⟨h.1, fun k hk => (h.2 k hk).2.2⟩⟩

/-- A certificate pays ONLY clauses actually proved in its payload. -/
theorem paysClause_proved {k : Clause} (h : PaysClause c a k) : c.proved k := h.2.2

/-- Family identification is NECESSARY for consumption … -/
theorem paysClause_sameFamily {k : Clause} (h : PaysClause c a k) : SameFamily c a := h.1.1

/-- Every demanded clause is either paid or an explicit outgoing obligation. -/
theorem demanded_paid_or_residual (k : Clause) (hk : a.demanded k)
    (hdec : PaysClause c a k ∨ ¬ PaysClause c a k) : PaysClause c a k ∨ Residual c a k :=
  hdec.elim Or.inl (fun h => Or.inr ⟨hk, h⟩)

/-- Any mismatched coordinate blocks every clause. -/
theorem target_mismatch_blocks (h : c.at_.target ≠ a.at_.target) (k : Clause) :
    ¬ PaysClause c a k := fun p => h p.1.2.1

theorem readout_mismatch_blocks (h : c.at_.readout ≠ a.at_.readout) (k : Clause) :
    ¬ PaysClause c a k := fun p => h p.1.2.2.1

theorem topology_mismatch_blocks (h : c.at_.topology ≠ a.at_.topology) (k : Clause) :
    ¬ PaysClause c a k := fun p => h p.1.2.2.2.1

theorem parameter_mismatch_blocks (h : c.at_.parameter ≠ a.at_.parameter) (k : Clause) :
    ¬ PaysClause c a k := fun p => h p.1.2.2.2.2

/-- CONTROL. A stationary certificate does not pay an evaporating return: no clause is
paid, every demanded clause stays an outgoing obligation, and the atom is not paid. -/
theorem stationary_does_not_pay_evaporating (hc : c.at_.target = .stationary)
    (ha : a.at_.target = .evaporating) :
    (∀ k, ¬ PaysClause c a k) ∧ (∀ k, a.demanded k → Residual c a k) ∧ ¬ Pays c a := by
  have hne : c.at_.target ≠ a.at_.target := by
    rw [hc, ha]
    intro h
    cases h
  exact ⟨target_mismatch_blocks c a hne, fun k hk => ⟨hk, target_mismatch_blocks c a hne k⟩,
    fun p => hne p.1.2.1⟩

/-- A stationary certificate pays ONLY the stationary part of a two-part atom. -/
theorem pays_only_stationary_part
    (stat evap : Atom Family Readout Topology Parameter Clause)
    (hc : c.at_.target = .stationary) (he : evap.at_.target = .evaporating)
    (_hs : Pays c stat) : ∀ k, evap.demanded k → Residual c evap k :=
  (stationary_does_not_pay_evaporating c evap hc he).2.1

end Positive

/-- … but family identification is NOT SUFFICIENT: same family, nothing paid. -/
theorem family_identification_not_sufficient :
    ∃ (c : Certificate Unit Unit Unit Unit Unit) (a : Atom Unit Unit Unit Unit Unit),
      SameFamily c a ∧ a.demanded () ∧ c.proved () ∧ ¬ PaysClause c a () :=
  ⟨⟨⟨(), .stationary, (), (), ()⟩, fun _ => True⟩, ⟨⟨(), .evaporating, (), (), ()⟩, fun _ => True⟩,
    rfl, trivial, trivial, fun p => by
      have h : TargetKind.stationary = TargetKind.evaporating := p.1.2.1
      cases h⟩

/-- Matched coordinates are not sufficient either: an unproved demanded clause stays unpaid. -/
theorem matched_not_sufficient :
    ∃ (c : Certificate Unit Unit Unit Unit Bool) (a : Atom Unit Unit Unit Unit Bool),
      Matched c a ∧ PaysClause c a true ∧ Residual c a false ∧ ¬ Pays c a :=
  ⟨⟨⟨(), .stationary, (), (), ()⟩, fun k => k = true⟩,
    ⟨⟨(), .stationary, (), (), ()⟩, fun _ => True⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, trivial, rfl⟩,
    ⟨trivial, fun p => Bool.noConfusion p.2.2⟩, fun p => Bool.noConfusion (p.2 false trivial)⟩

/-! ### Negative certificates: joint obstruction versus the consumed marginal -/

/-- A frozen admissible joint family and the marginal (geometric/capacity) candidates
that a consumer would read. -/
structure NegativeScope (Joint Marginal : Type) where
  admitted : Joint → Prop
  jointReturn : Joint → Prop
  marginalAdmitted : Marginal → Prop
  marginalReturn : Marginal → Prop

namespace NegativeScope
variable {Joint Marginal : Type} (N : NegativeScope Joint Marginal)

/-- Joint `(q_G, q_Q)` convergence is excluded on the whole admitted family. -/
def JointObstructed : Prop := ∀ j, N.admitted j → ¬ N.jointReturn j

/-- The consumed marginal payload is excluded for every admissible marginal candidate. -/
def MarginalObstructed : Prop := ∀ g, N.marginalAdmitted g → ¬ N.marginalReturn g

/-- Every admissible marginal-return candidate lifts into the jointly excluded family
WITH the required joint return. -/
def EveryCandidateLifts : Prop :=
  ∀ g, N.marginalAdmitted g → N.marginalReturn g → ∃ j, N.admitted j ∧ N.jointReturn j

/-- A joint negative discharges the marginal through an every-candidate lift. -/
theorem marginal_of_joint_and_lift (hJ : N.JointObstructed) (hL : N.EveryCandidateLifts) :
    N.MarginalObstructed := fun g hg hr =>
  let ⟨j, hj, hjr⟩ := hL g hg hr
  hJ j hj hjr

/-- THE RULE. Under a joint obstruction, the marginal is obstructed EXACTLY when every
marginal candidate lifts; so the joint negative discharges the marginal only by a
marginal obstruction or (equivalently) an every-candidate lift. -/
theorem joint_negative_discharges_iff (hJ : N.JointObstructed) :
    N.MarginalObstructed ↔ N.EveryCandidateLifts :=
  ⟨fun hM g hg hr => absurd hr (hM g hg), N.marginal_of_joint_and_lift hJ⟩

/-- A surviving marginal return refutes the lift, whatever the joint status. -/
theorem surviving_marginal_refutes_lift (hJ : N.JointObstructed) {g : Marginal}
    (hg : N.marginalAdmitted g) (hr : N.marginalReturn g) : ¬ N.EveryCandidateLifts :=
  fun hL => N.marginal_of_joint_and_lift hJ hL g hg hr

/-- Conversely a marginal obstruction gives the joint one when joint return projects. -/
theorem joint_of_marginal (proj : Joint → Marginal)
    (hadm : ∀ j, N.admitted j → N.marginalAdmitted (proj j))
    (hret : ∀ j, N.admitted j → N.jointReturn j → N.marginalReturn (proj j))
    (hM : N.MarginalObstructed) : N.JointObstructed :=
  fun j hj hr => hM (proj j) (hadm j hj) (hret j hj hr)

/-- A positive joint witness in the same frozen family refutes the joint obstruction. -/
theorem positive_witness_refutes {j : Joint} (hj : N.admitted j) (hr : N.jointReturn j) :
    ¬ N.JointObstructed := fun hJ => hJ j hj hr

/-- An empty admitted family is obstructed vacuously; this is no physical evidence. -/
theorem empty_family_vacuous (h : ∀ j, ¬ N.admitted j) : N.JointObstructed :=
  fun j hj => absurd hj (h j)

end NegativeScope

/-- CONTROL. A joint negative does not imply a geometric negative: the quantum
coordinate escapes for every admitted joint candidate while the geometric marginal of
the same family returns. -/
def escapingQuantum : NegativeScope Unit Unit where
  admitted := fun _ => True
  jointReturn := fun _ => False
  marginalAdmitted := fun _ => True
  marginalReturn := fun _ => True

theorem joint_negative_not_marginal_negative :
    escapingQuantum.JointObstructed ∧ ¬ escapingQuantum.MarginalObstructed ∧
      ¬ escapingQuantum.EveryCandidateLifts :=
  ⟨fun _ _ h => h, fun h => h () trivial trivial,
    fun h => (h () trivial trivial).elim (fun _ p => p.2)⟩

/-! ### Status of a consuming atom under a C2 certificate -/

inductive AtomStatus where
  | paid | foreclosed | unresolved
  deriving DecidableEq, Repr

/-- A negative C2 certificate forecloses the consuming geometric atom only under the
family identification AND a marginal obstruction (direct, or obtained by the lift
rule above). Otherwise the atom stays unresolved with its outgoing obligation. -/
def NegativeConsumes {Joint Marginal : Type} (N : NegativeScope Joint Marginal)
    (familyIdentified : Prop) : Prop := familyIdentified ∧ N.MarginalObstructed

theorem negative_consumption_by_lift {Joint Marginal : Type} (N : NegativeScope Joint Marginal)
    {familyIdentified : Prop} (hf : familyIdentified) (hJ : N.JointObstructed)
    (hL : N.EveryCandidateLifts) : NegativeConsumes N familyIdentified :=
  ⟨hf, N.marginal_of_joint_and_lift hJ hL⟩

theorem joint_negative_alone_does_not_consume :
    escapingQuantum.JointObstructed ∧ ¬ NegativeConsumes escapingQuantum True :=
  ⟨joint_negative_not_marginal_negative.1, fun h => joint_negative_not_marginal_negative.2.1 h.2⟩

/-!
INSTANTIATION ON ACCEPTED OBJECTS (ROOT's slot; needs the Mathlib bank, not run here):

* stationary certificate: `KerrNativeGlobalPhysicalJoint.native_global_physical_joint`,
  consumer instance `KerrStationaryBHConsumer.full_native_context_profile_tendsto`;
  target-kind witness `KerrStationaryBHConsumer.ext_stationary`.
* evaporating atom: `C2OutgoingNonstationarity.target_killing_never_timelike`,
  `C2KerrVaidya.mass_loss_on_actual_spheres` (distinctness of the sub-target).
* joint-negative-not-marginal control on one carrier:
  `KerrNativeQuantumEscape.exists_original_finite_escaping_family` (no Cauchy
  subsequence of the quantum coordinate) with
  `KerrNativeCompactMetricReadout.native_compact_metric_reconstruction`
  (the geometric marginal of the same stages converges).
-/

end SixBirdsQGGR.Continuum.CausalConsumption



/-!
P6018 / original V2.C2.CONSUMPTION. SOURCE ONLY, uncompiled/unaccepted.
The first import is the existing Fable P6010 core, to be amalgamated by ROOT.
This file ADAPTS those rules; it does not duplicate them or require new BH
consumer instances. Actual full original native profile and finite quantum
escape laws are carried forward at their exact accepted scope.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical Topology BigOperators Manifold
open scoped Matrix.Norms.Elementwise

namespace SixBirdsQGGR.Continuum.C2ConsumptionOriginalReturn
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrNativeCellQuantum C2KerrNativeMixedContinuum
open C2KerrNativeMixedMeasurement C2KerrNativeMeasurementLimit

/-! Frozen interpretation of the generic matching coordinates. The topology
constructor includes the capacity normalization. It is not a claim that the
other norms/quantum readouts are interchangeable with this one. -/
inductive Family where | declaredBHCausalPatches deriving DecidableEq
inductive Readout where | originalWholePathMinimumProfile deriving DecidableEq
inductive Comparison where | realProductNativeVolumeSquared deriving DecidableEq
structure PhysicalParameters where
  mass : ℝ
  rotation : ℝ
  decay : ℝ
inductive Clause where
  | exteriorStationary | capacityProfile | evaporatingReturn | quantumJoint
  deriving DecidableEq

variable (P : Parameters) (o : C2KerrStationaryBHConsumer.Observer P)

def stationaryCoordinates : CausalConsumption.Coordinates Family Readout Comparison PhysicalParameters :=
  ⟨.declaredBHCausalPatches,.stationary,.originalWholePathMinimumProfile,
    .realProductNativeVolumeSquared,⟨P.M,P.a,0⟩⟩

/-- The payload is the ACTUAL propositions, not assumed payment/limit fields.
In particular no joint or evaporating claim is hidden in this marginal. -/
def stationaryPayload : Clause → Prop
  | .exteriorStationary => ∀ (τ : ℝ) (z : Attached P),
      C2KerrAttachedTimeFlow.flow P τ z ∈ C2KerrStationaryBHConsumer.U_ext P ↔ z ∈ C2KerrStationaryBHConsumer.U_ext P
  | .capacityProfile => Tendsto (C2KerrStationaryBHConsumer.finiteProfile P o) atTop (𝓝 (C2KerrStationaryBHConsumer.continuumProfile P o))
  | .evaporatingReturn => False
  | .quantumJoint => False

def stationaryCertificate : CausalConsumption.Certificate Family Readout Comparison PhysicalParameters Clause :=
  ⟨stationaryCoordinates P,stationaryPayload P o⟩

def stationaryAtom : CausalConsumption.Atom Family Readout Comparison PhysicalParameters Clause :=
  ⟨stationaryCoordinates P,fun k => k=.exteriorStationary ∨ k=.capacityProfile⟩

/-- Exact consuming readout/parameter/topology adapter. Definitionally this
uses C2KerrStationaryBHConsumer.finiteProfile and C2KerrStationaryBHConsumer.continuumProfile: original full weights, zero
labels, whole chosen paths, all measurable lawful cuts, volume squared.
The theorem imported here proves the desired analytic payload independently. -/
theorem actual_stationary_payload (k : Clause) (hk : (stationaryAtom P).demanded k) :
    (stationaryCertificate P o).proved k := by
  rcases hk with rfl | rfl
  · exact C2KerrStationaryBHConsumer.ext_stationary P
  · exact C2KerrStationaryBHConsumer.full_native_context_profile_tendsto P o

theorem stationary_matched_positive_consumption :
    CausalConsumption.Pays (stationaryCertificate P o) (stationaryAtom P) :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,actual_stationary_payload P o⟩

/-- Actual supplied coefficient pair for the distinct outgoing target;
the atom states a requested return, not a new evaporating certificate. -/
def evaporatingAtom (m0 κ : ℝ) :
    CausalConsumption.Atom Family Readout Comparison PhysicalParameters Clause :=
  ⟨⟨.declaredBHCausalPatches,.evaporating,.originalWholePathMinimumProfile,
      .realProductNativeVolumeSquared,⟨m0,0,κ⟩⟩,
    fun k => k=.capacityProfile ∨ k=.evaporatingReturn⟩

/-- Same broad declared family is insufficient on actual source metadata.
No assertion about failure of the outgoing family follows: this is the
STATIONARY certificate's exact non-payment, with explicit outgoing clauses. -/
theorem actual_stationary_not_evaporating (m0 κ : ℝ) :
    CausalConsumption.SameFamily (stationaryCertificate P o) (evaporatingAtom m0 κ) ∧
    (∀ k, ¬CausalConsumption.PaysClause (stationaryCertificate P o) (evaporatingAtom m0 κ) k) ∧
    (∀ k, (evaporatingAtom m0 κ).demanded k →
      CausalConsumption.Residual (stationaryCertificate P o) (evaporatingAtom m0 κ) k) ∧
    ¬CausalConsumption.Pays (stationaryCertificate P o) (evaporatingAtom m0 κ) := by
  exact ⟨rfl,CausalConsumption.stationary_does_not_pay_evaporating
    (stationaryCertificate P o) (evaporatingAtom m0 κ) rfl rfl⟩

/-- Semantic discrimination is also literal on the actual full-sphere
outgoing positive-radius target: every native smooth Killing field fails
the timelike test at every event. No formal target tag proves this fact. -/
theorem actual_outgoing_has_no_timelike_killing (m0 κ : ℝ) (hm : 0 < m0) (hκ : 0 < κ)
    (x : C2KerrVaidya.Target) :
    ¬∃ K : (y : C2KerrVaidya.Target) → C2GlobalSphere.Fiber (y : C2KerrVaidya.Space),
      ∃ hs : C2KerrVaidya.OutgoingNonstationarity.Actual.NativeSmooth (C2KerrVaidya.OutgoingNonstationarity.Actual.extendTargetField K),
      C2KerrVaidya.OutgoingNonstationarity.Actual.NativeKilling m0 κ (C2KerrVaidya.OutgoingNonstationarity.Actual.extendTargetField K) hs ∧
      C2KerrVaidya.outgoing (C2KerrVaidya.expMass m0 κ) (x : C2KerrVaidya.Space) (K x) (K x)<0 := by
  rintro ⟨K,hs,hK,ht⟩
  exact C2KerrVaidya.OutgoingNonstationarity.Actual.target_killing_never_timelike m0 κ hm hκ K hs hK x ht

/-! The second control uses an ENLARGED preparation family with moving
physical bulk directions in ensemble slot zero. The fixed-direction compact
positive admission family is never enlarged by this construction.
The frozen candidate family below is all strictly monotone subsequences of
ONE constructed actual-stage sequence. It is not all C2 embeddings. -/
abbrev CofinalSubsequence := {φ : ℕ → ℕ // StrictMono φ}

def actualEscapeScope {H : Type} [NormedAddCommGroup H]
    (K : Set C2KerrNativeCompactMetricReadout.Coord) (g : ℕ → C2KerrNativeCompactMetricReadout.Coord → C2KerrNativeCompactMetricReadout.Mat) (G : C2KerrNativeCompactMetricReadout.Coord → C2KerrNativeCompactMetricReadout.Mat)
    (F : ℕ → H) : CausalConsumption.NegativeScope CofinalSubsequence CofinalSubsequence where
  admitted := fun _ => True
  jointReturn := fun φ =>
    TendstoUniformlyOn (g ∘ φ.val) G atTop K ∧ ∃ σ : H,Tendsto (F ∘ φ.val) atTop (𝓝 σ)
  marginalAdmitted := fun _ => True
  marginalReturn := fun φ => TendstoUniformlyOn (g ∘ φ.val) G atTop K

section FiniteControl
variable (Mat : Type) [Fintype Mat] [DecidableEq Mat] (ml mr : Mat)
variable (a : Piece) (p : Sphere) (K : Set C2KerrNativeCompactMetricReadout.Coord)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- MAIN discriminating control on actual original finite stages. Geometric
packets and actual normalized full source densities share S(k) literally.
All geometric thresholds are earned first; quantum escape's cofinal stage
sequence is then sampled far enough to meet the finite geometry thresholds.
No geometric limit, positivity, target matrix label, or stable sign is an
input. K is any fixed NONEMPTY compact true-chart subset. -/
theorem original_finite_joint_escape_with_geometric_return
    (ml mr : Mat)
    (hK : IsCompact K) (_hne : K.Nonempty) (hsub : K ⊆ (C2KerrAllChartLocalConnection.allChart P a p).target) :
    ∃ (S : ℕ → ℕ) (ρ : (k : ℕ) → Density (Source P Mat (S k)))
      (C : ℕ → Finset K) (r : (k : ℕ) → C k → ℝ)
      (D : (k : ℕ) → (c : C k) → C2KerrNativeCompactMetricReadout.FinitePacket P a p c.val.val (S k)),
      Tendsto S atTop atTop ∧
      (∀ k c,C2KerrNativeCompactMetricReadout.ValidPacket P a p c.val.val (S k) (D k c)) ∧
      let g := fun k => C2KerrNativeCompactMetricReadout.compactReadout P a p K (C k) (r k) (S k) (D k)
      let G := C2KerrNativeDensityTransport.coefficientMatrix P a p
      let F := fun k => FiniteOperator.lift (fieldIsometry P Mat (S k)) (ρ k).matrix
      TendstoUniformlyOn g G atTop K ∧
      (∀ φ : CofinalSubsequence,¬CauchySeq (F ∘ φ.val)) ∧
      (actualEscapeScope K g G F).JointObstructed ∧
      ¬(actualEscapeScope K g G F).MarginalObstructed ∧
      ¬(actualEscapeScope K g G F).EveryCandidateLifts ∧
      ¬CausalConsumption.NegativeConsumes (actualEscapeScope K g G F) True := by
  obtain ⟨E,ρe,hE,he,hsep,hno,hcompact⟩ :=
    C2KerrNativeQuantumEscape.exists_original_finite_escaping_family P Mat ml mr
  let ε : ℕ → ℝ := fun k => 1/((k:ℝ)+1)
  have hε : ∀ k,0<ε k := by intro k; dsimp [ε]; positivity
  choose C r hr hcover hosc using
    (fun k => C2KerrNativeCompactMetricReadout.exists_finite_metric_cover P a p K hK hsub (ε k) (hε k))
  have ht (k : ℕ) (c : C k) : ∃ N : ℕ,∀ n≥N,
      ∃ D : C2KerrNativeCompactMetricReadout.FinitePacket P a p c.val.val n,
        C2KerrNativeCompactMetricReadout.ValidPacket P a p c.val.val n D ∧
        dist (C2KerrNativeCompactMetricReadout.packetMatrix P a p c.val.val n D)
          (C2KerrNativeDensityTransport.coefficientMatrix P a p c.val.val)<ε k :=
    eventually_atTop.mp (C2KerrNativeCompactMetricReadout.native_packet_eventually_close P a p c.val.val
      (hsub c.val.property) (ε k) (hε k))
  choose N hN using ht
  let B : ℕ → ℕ := fun k => max k ((Finset.univ : Finset (C k)).sup (N k))
  have hex (k : ℕ) : ∃ j : ℕ,k≤j ∧ B k≤E j := by
    exact ((eventually_ge_atTop k).and (hE.eventually (eventually_ge_atTop (B k)))).exists
  choose t htlow htstage using hex
  let S : ℕ → ℕ := E ∘ t
  have hbound (k : ℕ) (c : C k) : N k c≤S k :=
    (Finset.le_sup (Finset.mem_univ c)).trans ((le_max_right _ _).trans (htstage k))
  choose D hvalid hpacket using (fun k c => hN k c (S k) (hbound k c))
  let g := fun k => C2KerrNativeCompactMetricReadout.compactReadout P a p K (C k) (r k) (S k) (D k)
  let G := C2KerrNativeDensityTransport.coefficientMatrix P a p
  let F := fun k => FiniteOperator.lift (fieldIsometry P Mat (S k)) (ρe (t k)).matrix
  have hlim : Tendsto (fun k => 2*ε k) atTop (𝓝 (0:ℝ)) := by
    have hh : Tendsto ε atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero] using tendsto_const_nhds.mul hh
  have hg : TendstoUniformlyOn g G atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro b hb
    filter_upwards [hlim.eventually (Iio_mem_nhds hb)] with k hk
    intro x hx
    rw [dist_comm]
    exact (C2KerrNativeCompactMetricReadout.compactReadout_error P a p K (C k) (r k) (S k) (D k)
      (ε k) G (hcover k) (hpacket k) (hosc k) x hx).trans hk
  have hescape (φ : CofinalSubsequence) : ¬CauchySeq (F ∘ φ.val) := by
    intro hc
    obtain ⟨L,hL⟩ := Metric.cauchySeq_iff.mp hc (3/4) (by norm_num)
    let M := max L (t (φ.val L)+1)
    have hLM : L≤M := le_max_left _ _
    have hbig : t (φ.val L)<t (φ.val M) :=
      lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
        ((φ.property.id_le M).trans (htlow (φ.val M)))
    have hnear := hL L le_rfl M hLM
    have hfar := hsep (t (φ.val L)) (t (φ.val M)) hbig.ne
    simp only [Function.comp_apply,dist_eq_norm] at hnear
    change ‖F (φ.val L)-F (φ.val M)‖<3/4 at hnear
    change 3/4<‖F (φ.val L)-F (φ.val M)‖ at hfar
    linarith
  let Q := actualEscapeScope K g G F
  have hj : Q.JointObstructed := by
    intro φ _ hret
    obtain ⟨σ,hσ⟩ := hret.2
    exact hescape φ hσ.cauchySeq
  let ident : CofinalSubsequence := ⟨id,strictMono_id⟩
  have hgood : Q.marginalReturn ident := by simpa [Q,actualEscapeScope,ident] using hg
  have hnot : ¬Q.MarginalObstructed := fun hm => hm ident trivial hgood
  have hnolift : ¬Q.EveryCandidateLifts :=
    Q.surviving_marginal_refutes_lift hj trivial hgood
  refine ⟨S,(fun k => ρe (t k)),C,r,D,?_,hvalid,hg,hescape,hj,hnot,hnolift,?_⟩
  · exact tendsto_atTop_mono (fun k => (le_max_left _ _).trans (htstage k)) tendsto_id
  · exact fun hc => hnot hc.2

end FiniteControl

/-! For another frozen family the CONDITIONAL negative adapter is exactly
CausalConsumption.negative_consumption_by_lift (or a direct marginal
obstruction). It is imported, not re-proved here. The actual constructed
family above has a surviving marginal and REFUTES that lift. -/

end SixBirdsQGGR.Continuum.C2ConsumptionOriginalReturn
end


/-! Exact projection-preserving version of the proposal's marginal lift.
Fable's EveryCandidateLifts is a weaker existence bridge, sufficient for its
logical implication. These theorems retain the actual marginal candidate. -/
namespace SixBirdsQGGR.Continuum.CausalConsumption.NegativeScope
variable {Joint Marginal : Type} (N : NegativeScope Joint Marginal)

def MatchingLifts (project : Joint → Marginal) : Prop :=
  ∀ g, N.marginalAdmitted g → N.marginalReturn g →
    ∃ j, N.admitted j ∧ N.jointReturn j ∧ project j = g

theorem matching_lifts_implies_existence (project : Joint → Marginal)
    (h : N.MatchingLifts project) : N.EveryCandidateLifts := by
  intro g hg hr
  obtain ⟨j,hj,hret,hproject⟩ := h g hg hr
  exact ⟨j,hj,hret⟩

theorem marginal_of_joint_and_matching_lift (project : Joint → Marginal)
    (hJ : N.JointObstructed) (hL : N.MatchingLifts project) : N.MarginalObstructed :=
  N.marginal_of_joint_and_lift hJ (N.matching_lifts_implies_existence project hL)

theorem matching_lifts_iff_marginal_obstructed (project : Joint → Marginal)
    (hJ : N.JointObstructed) : N.MatchingLifts project ↔ N.MarginalObstructed :=
  ⟨N.marginal_of_joint_and_matching_lift project hJ,
    fun hM g hg hr => False.elim (hM g hg hr)⟩

theorem surviving_marginal_refutes_matching_lift (project : Joint → Marginal)
    (hJ : N.JointObstructed) {g : Marginal} (hg : N.marginalAdmitted g)
    (hr : N.marginalReturn g) : ¬ N.MatchingLifts project :=
  fun hL => N.marginal_of_joint_and_matching_lift project hJ hL g hg hr

end SixBirdsQGGR.Continuum.CausalConsumption.NegativeScope

namespace SixBirdsQGGR.Continuum.CausalConsumption
theorem negative_consumption_by_matching_lift {Joint Marginal : Type}
    (N : NegativeScope Joint Marginal) (project : Joint → Marginal)
    {familyIdentified : Prop} (hf : familyIdentified) (hJ : N.JointObstructed)
    (hL : N.MatchingLifts project) : NegativeConsumes N familyIdentified :=
  ⟨hf,N.marginal_of_joint_and_matching_lift project hJ hL⟩
end SixBirdsQGGR.Continuum.CausalConsumption
