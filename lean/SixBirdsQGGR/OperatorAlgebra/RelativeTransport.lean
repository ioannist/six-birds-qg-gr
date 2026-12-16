import SixBirdsQGGR.OperatorAlgebra.RelativeDensity
import SixBirdsQGGR.OperatorAlgebra.RelativeProjectors
import SixBirdsQGGR.Foundation.UnitaryTransport
import SixBirdsQGGR.Foundation.ConjugateStateMaps

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.RelativePackages.Transport

variable {L M ι : Type*} [Fintype L] [Fintype M] [Fintype ι]
  [DecidableEq L] [DecidableEq M] [DecidableEq ι] [Nonempty L] [Nonempty M]
variable (V : CMatrix ι (L × M)) (hV : IsEncoding V) (hOnto : V*Vᴴ=1)

def labelChannel : KrausChannel ι := (RelativePackages.labelChannel L M).transport V hV hOnto
def matterChannel : KrausChannel ι := (RelativePackages.matterChannel L M).transport V hV hOnto
def qChannel : KrausChannel ι :=
  (KrausChannel.ofPinching (Prod.fst : L × M → L)).transport V hV hOnto

def labelObservation (N : CMatrix ι ι) := labelWeights L M (unitaryPull V N)
def matterObservation (N : CMatrix ι ι) := matterMarginal L M (unitaryPull V N)
def labelLift (p : L → ℂ) := unitaryPush V (RelativePackages.labelLift L M p)
def matterLift (N : CMatrix M M) := unitaryPush V (RelativePackages.matterLift L M N)

include hV in
theorem label_section (p : L → ℂ) : labelObservation V (labelLift V p)=p := by
  simp only [labelObservation,labelLift,unitaryPull_push V hV,RelativePackages.label_section]
include hV in
theorem matter_section (N : CMatrix M M) : matterObservation V (matterLift V N)=N := by
  simp only [matterObservation,matterLift,unitaryPull_push V hV,RelativePackages.matter_section]

theorem label_formula (N : CMatrix ι ι) :
    krausMap (labelChannel V hV hOnto).operator N=labelLift V (labelObservation V N) := by
  rw [labelChannel,KrausChannel.transport_formula,RelativePackages.labelChannel_formula]
  rfl
theorem matter_formula (N : CMatrix ι ι) :
    krausMap (matterChannel V hV hOnto).operator N=matterLift V (matterObservation V N) := by
  rw [matterChannel,KrausChannel.transport_formula,RelativePackages.matterChannel_formula]
  rfl

abbrev LabelReadout := ReachedReadout (labelObservation V)
abbrev MatterReadout := ReachedReadout (matterObservation V)
def labelObserve (ρ : Density ι) : LabelReadout V := reachedObserve (labelObservation V) ρ
def matterObserve (ρ : Density ι) : MatterReadout V := reachedObserve (matterObservation V) ρ
def labelLiftDensity (p : LabelReadout V) : Density ι :=
  reachedLift (labelChannel V hV hOnto) (labelObservation V) (labelLift V) (label_formula V hV hOnto) p
def matterLiftDensity (N : MatterReadout V) : Density ι :=
  reachedLift (matterChannel V hV hOnto) (matterObservation V) (matterLift V) (matter_formula V hV hOnto) N

theorem label_density_section (p : LabelReadout V) : labelObserve V (labelLiftDensity V hV hOnto p)=p :=
  reached_section (labelChannel V hV hOnto) (labelObservation V) (labelLift V)
    (label_formula V hV hOnto) (label_section V hV) p
theorem matter_density_section (N : MatterReadout V) : matterObserve V (matterLiftDensity V hV hOnto N)=N :=
  reached_section (matterChannel V hV hOnto) (matterObservation V) (matterLift V)
    (matter_formula V hV hOnto) (matter_section V hV) N

theorem label_density_completion (ρ : Density ι) :
    (labelLiftDensity V hV hOnto (labelObserve V ρ)).matrix=
      krausMap (labelChannel V hV hOnto).operator ρ.matrix := (label_formula V hV hOnto ρ.matrix).symm
theorem matter_density_completion (ρ : Density ι) :
    (matterLiftDensity V hV hOnto (matterObserve V ρ)).matrix=
      krausMap (matterChannel V hV hOnto).operator ρ.matrix := (matter_formula V hV hOnto ρ.matrix).symm

theorem q_refines_observations (N : CMatrix ι ι) :
    (labelObservation V (krausMap (qChannel V hV hOnto).operator N),
      matterObservation V (krausMap (qChannel V hV hOnto).operator N))=
        (labelObservation V N,matterObservation V N) := by
  rw [qChannel,KrausChannel.transport_formula,KrausChannel.ofPinching_formula]
  simp only [labelObservation,matterObservation,unitaryPull_push V hV,
    RelativePackages.label_pinching,RelativePackages.matter_pinching]

def labelState : Density ι → Density ι := (labelChannel V hV hOnto).apply
def matterState : Density ι → Density ι := (matterChannel V hV hOnto).apply
def qState : Density ι → Density ι := (qChannel V hV hOnto).apply

theorem labelState_conjugate : labelState V hV hOnto=
    Hierarchy.conjugate (densityUnitaryEquiv V hV hOnto) (RelativePackages.labelState L M) :=
  funext (fun ρ => transport_apply _ V hV hOnto ρ)
theorem matterState_conjugate : matterState V hV hOnto=
    Hierarchy.conjugate (densityUnitaryEquiv V hV hOnto) (RelativePackages.matterState L M) :=
  funext (fun ρ => transport_apply _ V hV hOnto ρ)
theorem qState_conjugate : qState V hV hOnto=
    Hierarchy.conjugate (densityUnitaryEquiv V hV hOnto) (RelativePackages.qState L M) :=
  funext (fun ρ => transport_apply _ V hV hOnto ρ)

theorem label_idempotent (ρ : Density ι) :
    labelState V hV hOnto (labelState V hV hOnto ρ)=labelState V hV hOnto ρ := by
  rw [labelState_conjugate]
  exact Hierarchy.conjugate_idempotent _ _ (RelativePackages.labelState_idempotent L M) ρ
theorem matter_idempotent (ρ : Density ι) :
    matterState V hV hOnto (matterState V hV hOnto ρ)=matterState V hV hOnto ρ := by
  rw [matterState_conjugate]
  exact Hierarchy.conjugate_idempotent _ _ (RelativePackages.matterState_idempotent L M) ρ
theorem commute (ρ : Density ι) :
    labelState V hV hOnto (matterState V hV hOnto ρ)=
      matterState V hV hOnto (labelState V hV hOnto ρ) := by
  rw [labelState_conjugate,matterState_conjugate]
  exact Hierarchy.conjugate_commute _ _ _ (RelativePackages.state_commute L M) ρ

theorem q_refines_pair (ρ : Density ι) :
    (labelState V hV hOnto (qState V hV hOnto ρ),matterState V hV hOnto (qState V hV hOnto ρ))=
      (labelState V hV hOnto ρ,matterState V hV hOnto ρ) := by
  rw [labelState_conjugate,matterState_conjugate,qState_conjugate]
  exact Prod.ext (Hierarchy.conjugate_refines _ _ _ (RelativePackages.labelState_q L M) ρ)
    (Hierarchy.conjugate_refines _ _ _ (RelativePackages.matterState_q L M) ρ)

def matterObservationAll (ρ : Density ι) : Density M :=
  RelativePackages.matterObservation L M ((densityUnitaryEquiv V hV hOnto).symm ρ)
def matterLiftAll (σ : Density M) : Density ι :=
  densityUnitaryEquiv V hV hOnto (RelativePackages.matterLiftAll L M σ)

theorem matter_all_density_section (σ : Density M) :
    matterObservationAll V hV hOnto (matterLiftAll V hV hOnto σ)=σ := by
  simp only [matterObservationAll,matterLiftAll,Equiv.symm_apply_apply,
    RelativePackages.matter_all_density_section]

theorem matter_all_density_completion (ρ : Density ι) :
    matterLiftAll V hV hOnto (matterObservationAll V hV hOnto ρ)=matterState V hV hOnto ρ := by
  rw [matterState_conjugate]
  simp only [matterLiftAll,matterObservationAll,Hierarchy.conjugate,
    RelativePackages.matter_all_density_completion,RelativePackages.matterState]

theorem siblings (hL : 2 ≤ Fintype.card L) (hM : 2 ≤ Fintype.card M) :
    ¬ Hierarchy.Factors (labelState V hV hOnto) (matterState V hV hOnto) ∧
      ¬ Hierarchy.Factors (matterState V hV hOnto) (labelState V hV hOnto) := by
  rw [labelState_conjugate,matterState_conjugate]
  simpa only [Hierarchy.factors_conjugate_iff] using RelativePackages.siblings L M hL hM

/-- The declared projectors must correspond to the same unitary product identification. -/
theorem native_projector_adjoint (P : L → CMatrix ι ι)
    (hP : ∀ g, P g=unitaryPush V (labelProjector L M g)) (g : L) : (P g)ᴴ=P g := by
  rw [hP g,unitaryPush_adjoint]
  congr 1
  exact Sbtq.recordProjector_selfAdjoint Prod.fst g

theorem native_q_formula (P : L → CMatrix ι ι)
    (hP : ∀ g, P g=unitaryPush V (labelProjector L M g)) (N : CMatrix ι ι) :
    krausMap (qChannel V hV hOnto).operator N=krausMap P N := by
  rw [qChannel,KrausChannel.transport_formula,KrausChannel.ofPinching_formula]
  change unitaryPush V (Sbtq.recordPinch Prod.fst (unitaryPull V N))=krausMap P N
  rw [Sbtq.recordPinch_eq_sum]
  change unitaryPush V (krausMap (labelProjector L M) (unitaryPull V N))=krausMap P N
  rw [unitaryPush_kraus]
  congr 1
  funext g
  exact (hP g).symm

theorem native_q_sum (P : L → CMatrix ι ι)
    (hP : ∀ g, P g=unitaryPush V (labelProjector L M g)) (N : CMatrix ι ι) :
    krausMap (qChannel V hV hOnto).operator N=∑ g, P g*N*P g := by
  rw [native_q_formula V hV hOnto P hP]
  simp only [krausMap,native_projector_adjoint V P hP]

theorem native_label_weight (P : L → CMatrix ι ι)
    (hP : ∀ g, P g=unitaryPush V (labelProjector L M g)) (N : CMatrix ι ι) (g : L) :
    Matrix.trace (P g*N)=labelObservation V N g := by
  rw [hP g,Matrix.trace_mul_comm]
  rw [show unitaryPush V (labelProjector L M g)=V*labelProjector L M g*Vᴴ from rfl,
    trace_encoded_pairing,Matrix.trace_mul_comm]
  exact labelProjector_trace L M (unitaryPull V N) g

theorem native_label_formula (P : L → CMatrix ι ι)
    (hP : ∀ g, P g=unitaryPush V (labelProjector L M g)) (N : CMatrix ι ι) :
    krausMap (labelChannel V hV hOnto).operator N=
      ∑ g, (Matrix.trace (P g*N)/(Fintype.card M : ℂ)) • P g := by
  rw [labelChannel,KrausChannel.transport_formula,RelativePackages.labelChannel_formula,
    labelMap_eq_sum,unitaryPush_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [unitaryPush_smul,← hP g,native_label_weight V P hP N g]
  rfl

end SixBirdsQGGR.RelativePackages.Transport
