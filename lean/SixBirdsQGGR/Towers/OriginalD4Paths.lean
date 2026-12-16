import SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair
import SixBirdsQGGR.Process.D4LawfulLikelihoodPath
import SixBirdsQGGR.Process.Parents
import Mathlib.Analysis.Analytic.Constructions
import SixBirdsQGGR.Dynamics.NativeDynamicsApplication


/-!
F36 Singular Limit Completion.

A singular limit is modeled as failure of a limiting target to descend through
the declared completed quotient of limiting processes. A completion resolves a
target exactly when same completed object implies same limiting target value.
-/

namespace SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.SingularLimitCompletion

open SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair

/-- The completed object assigned to a limiting process. -/
def CompletedLimitMap (Process Qhat : Type) := Process → Qhat

/-- A target-limit readout assigned to a limiting process. -/
def TargetLimitReadout (Process That : Type) := Process → That

/-- The target-limit readout is completed when it descends through the
completed quotient limit map. -/
def TargetLimitCompleted {Process Qhat That : Type} (limit : Process → Qhat)
    (targetLimit : Process → That) : Prop :=
  Descends limit (fun process : Process => process) targetLimit

/-- Singular target obstruction: same completed object, different target-limit
value. -/
def SingularTargetObstruction {Process Qhat That : Type} (limit : Process → Qhat)
    (targetLimit : Process → That) : (Process × Process) → Prop :=
  splitPairObstruction limit (fun process : Process => process) targetLimit

/-- No singular target obstruction is present. -/
def SingularTargetObstructionEmpty {Process Qhat That : Type}
    (limit : Process → Qhat) (targetLimit : Process → That) : Prop :=
  ObstructionEmpty (SingularTargetObstruction limit targetLimit)

/-- Target-family completion, represented by a joint target-limit signature. -/
def TargetFamilyLimitCompleted {Process Qhat Signature : Type}
    (limit : Process → Qhat) (signatureLimit : Process → Signature) : Prop :=
  TargetLimitCompleted limit signatureLimit

/-- Target-family singular obstruction. -/
def TargetFamilySingularObstruction {Process Qhat Signature : Type}
    (limit : Process → Qhat) (signatureLimit : Process → Signature) :
    (Process × Process) → Prop :=
  SingularTargetObstruction limit signatureLimit

/-- No target-family singular obstruction is present. -/
def TargetFamilySingularObstructionEmpty {Process Qhat Signature : Type}
    (limit : Process → Qhat) (signatureLimit : Process → Signature) : Prop :=
  SingularTargetObstructionEmpty limit signatureLimit

/-- A completed object is already realized by the current quotient if it lies in
the image of the completion map. -/
def CurrentRealizedLimit {Q Qhat Process : Type} (completion : Q → Qhat)
    (limit : Process → Qhat) (process : Process) : Prop :=
  ∃ current : Q, completion current = limit process

/-- A boundary-completed object is outside the current quotient image. -/
def BoundaryCompletedLimit {Q Qhat Process : Type} (completion : Q → Qhat)
    (limit : Process → Qhat) (process : Process) : Prop :=
  ¬ CurrentRealizedLimit completion limit process

/-- A singularity is removable for a process and target scope when the limit is
not current-realized but the target family descends through the completion. -/
def RemovableByCompletion {Q Qhat Process Signature : Type}
    (completion : Q → Qhat) (limit : Process → Qhat)
    (signatureLimit : Process → Signature) (process : Process) : Prop :=
  BoundaryCompletedLimit completion limit process ∧
    TargetFamilyLimitCompleted limit signatureLimit

/-- Path-dependent or holonomy singularity: the singular obstruction has a
witness. -/
def PathDependentLimit {Process Qhat That : Type} (limit : Process → Qhat)
    (targetLimit : Process → That) : Prop :=
  ∃ pair, SingularTargetObstruction limit targetLimit pair

/-- A declared process class has completed objects when the supplied predicate
certifies every process. This keeps convergence substrate explicit. -/
def CompletedObjectExists {Process Qhat : Type} (limit : Process → Qhat)
    (ExistsAt : (Process → Qhat) → Process → Prop) : Prop :=
  ∀ process, ExistsAt limit process

/-- A raw target may fail while a declared renormalized target-limit readout
descends through the completed quotient. -/
def RenormalizedLimitCompleted {Process Qhat RenTarget : Type}
    (limit : Process → Qhat) (renormalizedTargetLimit : Process → RenTarget) :
    Prop :=
  TargetLimitCompleted limit renormalizedTargetLimit

/-- A weak/coarsened limit is completion of a coarsened target-limit readout. -/
def WeakLimitCompleted {Process Qhat RawTarget CoarseTarget : Type}
    (limit : Process → Qhat) (rawTargetLimit : Process → RawTarget)
    (coarsenTarget : RawTarget → CoarseTarget) : Prop :=
  TargetLimitCompleted limit (coarsenTarget ∘ rawTargetLimit)

/-- A probabilistic limit completion is a stable law that descends through the
completed quotient. -/
def ProbabilisticLimitCompleted {Process Qhat Law : Type} (limit : Process → Qhat)
    (limitLaw : Process → Law) (Stable : (Process → Law) → Prop) : Prop :=
  Stable limitLaw ∧ TargetLimitCompleted limit limitLaw

/-- Canonical path-memory repair: remember the completed object and the target
limit value. -/
def singularPathRepairQuotient {Process Qhat That : Type} (limit : Process → Qhat)
    (targetLimit : Process → That) : Process → Qhat × That :=
  sourceRepairQuotient limit (fun process : Process => process) targetLimit

/-- Source status vocabulary for singular-limit claims. -/
inductive SingularLimitStatus where
  | currentLimit
  | removableByCompletion
  | boundaryObject
  | pathDependentLimit
  | completionAbsent
  | limitNonexistence
  | targetBlowup
  | needleBlocked
  | renormalizedLimit
  | weakLimit
  | probabilisticLimit
  | hiddenLimitState
  | localLimitCompletion
  | globalLimitObstructed
  | presentationDependentLimit
  | protocolLimitArtifact
  | singularityOverread
deriving DecidableEq

/-- Meaning assignment for the F36 status vocabulary. -/
def SingularLimitStatusHolds (current removable boundary pathDependent absent
    nonexistence blowup needleBlocked renormalized weak probabilistic hidden localOnly
    globalObstructed presentationDependent protocol overread : Prop) :
    SingularLimitStatus → Prop
  | SingularLimitStatus.currentLimit => current
  | SingularLimitStatus.removableByCompletion => removable
  | SingularLimitStatus.boundaryObject => boundary
  | SingularLimitStatus.pathDependentLimit => pathDependent
  | SingularLimitStatus.completionAbsent => absent
  | SingularLimitStatus.limitNonexistence => nonexistence
  | SingularLimitStatus.targetBlowup => blowup
  | SingularLimitStatus.needleBlocked => needleBlocked
  | SingularLimitStatus.renormalizedLimit => renormalized
  | SingularLimitStatus.weakLimit => weak
  | SingularLimitStatus.probabilisticLimit => probabilistic
  | SingularLimitStatus.hiddenLimitState => hidden
  | SingularLimitStatus.localLimitCompletion => localOnly
  | SingularLimitStatus.globalLimitObstructed => globalObstructed
  | SingularLimitStatus.presentationDependentLimit => presentationDependent
  | SingularLimitStatus.protocolLimitArtifact => protocol
  | SingularLimitStatus.singularityOverread => overread

/-- Target Limit Completion Normal Form. -/
theorem target_limit_completed_iff_no_obstruction {Process Qhat That : Type}
    (limit : Process → Qhat) (targetLimit : Process → That)
    (hlimit : Function.Surjective limit) :
    TargetLimitCompleted limit targetLimit ↔
      SingularTargetObstructionEmpty limit targetLimit :=
  descent_repair_normal_form limit (fun process : Process => process) targetLimit
    hlimit

/-- Factorization form of target limit completion. -/
theorem target_limit_completed_iff_factorization {Process Qhat That : Type}
    (limit : Process → Qhat) (targetLimit : Process → That) :
    TargetLimitCompleted limit targetLimit ↔
      ∃ targetHat : Qhat → That, targetHat ∘ limit = targetLimit := by
  constructor
  · intro hcomplete
    rcases hcomplete with ⟨targetHat, htargetHat⟩
    exact ⟨targetHat, by simpa [Function.comp] using htargetHat⟩
  · intro hfactor
    rcases hfactor with ⟨targetHat, htargetHat⟩
    exact ⟨targetHat, by simpa [Function.comp] using htargetHat⟩

/-- Target-family limit completion is the same normal form for the joint
signature. -/
theorem target_family_completed_iff_no_obstruction
    {Process Qhat Signature : Type} (limit : Process → Qhat)
    (signatureLimit : Process → Signature) (hlimit : Function.Surjective limit) :
    TargetFamilyLimitCompleted limit signatureLimit ↔
      TargetFamilySingularObstructionEmpty limit signatureLimit :=
  target_limit_completed_iff_no_obstruction limit signatureLimit hlimit

/-- Path dependence is exactly non-completion of the target limit, under the
declared completed quotient carrier. -/
theorem path_dependent_iff_not_completed {Process Qhat That : Type}
    (limit : Process → Qhat) (targetLimit : Process → That)
    (hlimit : Function.Surjective limit) :
    PathDependentLimit limit targetLimit ↔
      ¬ TargetLimitCompleted limit targetLimit := by
  constructor
  · intro hpath hcomplete
    rcases hpath with ⟨pair, hpair⟩
    have hempty :=
      (target_limit_completed_iff_no_obstruction limit targetLimit hlimit).1 hcomplete
    exact hempty pair hpair
  · intro hnotComplete
    classical
    exact Classical.byContradiction (fun hnoPath =>
      hnotComplete
        ((target_limit_completed_iff_no_obstruction limit targetLimit hlimit).2
          (fun pair hpair => hnoPath ⟨pair, hpair⟩)))

/-- Removable completion is boundary-completed object plus completed target
family descent. -/
theorem removable_by_completion_iff_boundary_and_family
    {Q Qhat Process Signature : Type} (completion : Q → Qhat)
    (limit : Process → Qhat) (signatureLimit : Process → Signature)
    (process : Process) :
    RemovableByCompletion completion limit signatureLimit process ↔
      BoundaryCompletedLimit completion limit process ∧
        TargetFamilyLimitCompleted limit signatureLimit := by
  constructor
  · intro h
    exact h
  · intro h
    exact h

/-- The canonical path-memory repair refines the completed object map. -/
theorem singular_path_repair_refines {Process Qhat That : Type}
    (limit : Process → Qhat) (targetLimit : Process → That) :
    SourceRefinement (singularPathRepairQuotient limit targetLimit) limit :=
  source_repair_refines limit (fun process : Process => process) targetLimit

/-- After canonical path-memory repair, the target limit descends. -/
theorem singular_path_repair_completes {Process Qhat That : Type}
    (limit : Process → Qhat) (targetLimit : Process → That) :
    TargetLimitCompleted (singularPathRepairQuotient limit targetLimit) targetLimit :=
  source_repair_descends limit (fun process : Process => process) targetLimit

/-- Renormalized limit completion is ordinary target-limit completion for the
declared renormalized readout. -/
theorem renormalized_limit_completed_iff_completed {Process Qhat RenTarget : Type}
    (limit : Process → Qhat) (renormalizedTargetLimit : Process → RenTarget) :
    RenormalizedLimitCompleted limit renormalizedTargetLimit ↔
      TargetLimitCompleted limit renormalizedTargetLimit := by
  constructor
  · intro h
    exact h
  · intro h
    exact h

/--
Singular Limit Completion Normal Form. A limiting target is completed exactly
when it descends through the completed quotient limit map, equivalently when no
two processes with the same completed object have different target limits.
Path-dependent singularities are precisely the nonempty obstruction case, and
the canonical repair records the missing path/target residue.
-/
theorem singular_limit_completion {Q Qhat Process That Signature RenTarget : Type}
    (completion : Q → Qhat) (limit : Process → Qhat)
    (targetLimit : Process → That) (signatureLimit : Process → Signature)
    (renormalizedTargetLimit : Process → RenTarget) (process : Process)
    (hlimit : Function.Surjective limit) :
    (TargetLimitCompleted limit targetLimit ↔
      SingularTargetObstructionEmpty limit targetLimit) ∧
      (TargetLimitCompleted limit targetLimit ↔
        ∃ targetHat : Qhat → That, targetHat ∘ limit = targetLimit) ∧
        (TargetFamilyLimitCompleted limit signatureLimit ↔
          TargetFamilySingularObstructionEmpty limit signatureLimit) ∧
          (PathDependentLimit limit targetLimit ↔
            ¬ TargetLimitCompleted limit targetLimit) ∧
            (RemovableByCompletion completion limit signatureLimit process ↔
              BoundaryCompletedLimit completion limit process ∧
                TargetFamilyLimitCompleted limit signatureLimit) ∧
              SourceRefinement (singularPathRepairQuotient limit targetLimit) limit ∧
                TargetLimitCompleted (singularPathRepairQuotient limit targetLimit)
                  targetLimit ∧
                  (RenormalizedLimitCompleted limit renormalizedTargetLimit ↔
                    SingularTargetObstructionEmpty limit renormalizedTargetLimit) := by
  exact ⟨target_limit_completed_iff_no_obstruction limit targetLimit hlimit,
    target_limit_completed_iff_factorization limit targetLimit,
    target_family_completed_iff_no_obstruction limit signatureLimit hlimit,
    path_dependent_iff_not_completed limit targetLimit hlimit,
    removable_by_completion_iff_boundary_and_family completion limit signatureLimit
      process,
    singular_path_repair_refines limit targetLimit,
    singular_path_repair_completes limit targetLimit,
    (renormalized_limit_completed_iff_completed limit renormalizedTargetLimit).trans
      (target_limit_completed_iff_no_obstruction limit renormalizedTargetLimit hlimit)⟩

/-- Removability requires a new completed object and no target-family split. -/
theorem removable_iff_not_current_and_no_obstruction
    {Q Qhat Process Signature : Type} (completion : Q → Qhat)
    (limit : Process → Qhat) (signatureLimit : Process → Signature)
    (process : Process) (hlimit : Function.Surjective limit) :
    RemovableByCompletion completion limit signatureLimit process ↔
      ¬ CurrentRealizedLimit completion limit process ∧
        TargetFamilySingularObstructionEmpty limit signatureLimit := by
  exact (removable_by_completion_iff_boundary_and_family completion limit
    signatureLimit process).trans
      (and_congr Iff.rfl
        (target_family_completed_iff_no_obstruction limit signatureLimit hlimit))

/-- F36 with the explicit current-absence and obstruction criterion. -/
theorem singular_limit_completion_paper
    {Q Qhat Process That Signature RenTarget : Type}
    (completion : Q → Qhat) (limit : Process → Qhat)
    (targetLimit : Process → That) (signatureLimit : Process → Signature)
    (renormalizedTargetLimit : Process → RenTarget) (process : Process)
    (hlimit : Function.Surjective limit) :
    ((TargetLimitCompleted limit targetLimit ↔
      SingularTargetObstructionEmpty limit targetLimit) ∧
      (TargetLimitCompleted limit targetLimit ↔
        ∃ targetHat : Qhat → That, targetHat ∘ limit = targetLimit) ∧
        (TargetFamilyLimitCompleted limit signatureLimit ↔
          TargetFamilySingularObstructionEmpty limit signatureLimit) ∧
          (PathDependentLimit limit targetLimit ↔
            ¬ TargetLimitCompleted limit targetLimit) ∧
            (RemovableByCompletion completion limit signatureLimit process ↔
              BoundaryCompletedLimit completion limit process ∧
                TargetFamilyLimitCompleted limit signatureLimit) ∧
              SourceRefinement (singularPathRepairQuotient limit targetLimit) limit ∧
                TargetLimitCompleted (singularPathRepairQuotient limit targetLimit)
                  targetLimit ∧
                  (RenormalizedLimitCompleted limit renormalizedTargetLimit ↔
                    SingularTargetObstructionEmpty limit renormalizedTargetLimit)) ∧
      (RemovableByCompletion completion limit signatureLimit process ↔
        ¬ CurrentRealizedLimit completion limit process ∧
          TargetFamilySingularObstructionEmpty limit signatureLimit) := by
  exact ⟨singular_limit_completion completion limit targetLimit signatureLimit
      renormalizedTargetLimit process hlimit,
    removable_iff_not_current_and_no_obstruction completion limit signatureLimit
      process hlimit⟩

/-- Postprocessing a completed target preserves its factorization through the
limit quotient; no surjectivity or injectivity is needed in this direction. -/
theorem target_limit_completed_of_postprocessing
    {Process Qhat That RenTarget : Type}
    (limit : Process → Qhat) (targetLimit : Process → That)
    (renormalizedTargetLimit : Process → RenTarget) (R : That → RenTarget)
    (hren : renormalizedTargetLimit = R ∘ targetLimit) :
    TargetLimitCompleted limit targetLimit →
      TargetLimitCompleted limit renormalizedTargetLimit := by
  rintro ⟨targetHat, hcomm⟩
  refine ⟨R ∘ targetHat, ?_⟩
  funext p
  have hp := congrFun hcomm p
  simpa only [hren, Function.comp_apply] using congrArg R hp

/-- Injective postprocessing reflects completion through a surjective limit
quotient: equality after postprocessing already implies equality before it. -/
theorem target_limit_completed_of_injective_postprocessing
    {Process Qhat That RenTarget : Type}
    (limit : Process → Qhat) (targetLimit : Process → That)
    (renormalizedTargetLimit : Process → RenTarget) (R : That → RenTarget)
    (hlimit : Function.Surjective limit)
    (hren : renormalizedTargetLimit = R ∘ targetLimit)
    (hR : Function.Injective R) :
    TargetLimitCompleted limit renormalizedTargetLimit →
      TargetLimitCompleted limit targetLimit := by
  intro hcomplete
  apply (target_limit_completed_iff_no_obstruction limit targetLimit hlimit).2
  intro pair hpair
  obtain ⟨p, p'⟩ := pair
  obtain ⟨targetHat, hcomm⟩ := hcomplete
  have hp := congrFun hcomm p
  have hp' := congrFun hcomm p'
  apply hpair.2
  apply hR
  have heq : renormalizedTargetLimit p = renormalizedTargetLimit p' :=
    hp.symm.trans ((congrArg targetHat hpair.1).trans hp')
  simpa only [hren, Function.comp_apply] using heq

/-- The postprocessing clause of F36, with reflection conditional only on
injectivity of the postprocessor. -/
theorem target_limit_completion_postprocessing
    {Process Qhat That RenTarget : Type}
    (limit : Process → Qhat) (targetLimit : Process → That)
    (renormalizedTargetLimit : Process → RenTarget) (R : That → RenTarget)
    (hlimit : Function.Surjective limit)
    (hren : renormalizedTargetLimit = R ∘ targetLimit) :
    (TargetLimitCompleted limit targetLimit →
      TargetLimitCompleted limit renormalizedTargetLimit) ∧
    (Function.Injective R →
      TargetLimitCompleted limit renormalizedTargetLimit →
        TargetLimitCompleted limit targetLimit) := by
  exact ⟨target_limit_completed_of_postprocessing limit targetLimit
    renormalizedTargetLimit R hren,
    fun hR => target_limit_completed_of_injective_postprocessing limit targetLimit
      renormalizedTargetLimit R hlimit hren hR⟩

/-- F36 with postprocessing preservation and injective reflection, guarded
only in the additional clause by the renormalization equation. -/
theorem singular_limit_completion_paper_strengthened
    {Q Qhat Process That Signature RenTarget : Type}
    (completion : Q → Qhat) (limit : Process → Qhat)
    (targetLimit : Process → That) (signatureLimit : Process → Signature)
    (renormalizedTargetLimit : Process → RenTarget) (process : Process)
    (hlimit : Function.Surjective limit) :
    (((TargetLimitCompleted limit targetLimit ↔
      SingularTargetObstructionEmpty limit targetLimit) ∧
      (TargetLimitCompleted limit targetLimit ↔
        ∃ targetHat : Qhat → That, targetHat ∘ limit = targetLimit) ∧
        (TargetFamilyLimitCompleted limit signatureLimit ↔
          TargetFamilySingularObstructionEmpty limit signatureLimit) ∧
          (PathDependentLimit limit targetLimit ↔
            ¬ TargetLimitCompleted limit targetLimit) ∧
            (RemovableByCompletion completion limit signatureLimit process ↔
              BoundaryCompletedLimit completion limit process ∧
                TargetFamilyLimitCompleted limit signatureLimit) ∧
              SourceRefinement (singularPathRepairQuotient limit targetLimit) limit ∧
                TargetLimitCompleted (singularPathRepairQuotient limit targetLimit)
                  targetLimit ∧
                  (RenormalizedLimitCompleted limit renormalizedTargetLimit ↔
                    SingularTargetObstructionEmpty limit renormalizedTargetLimit)) ∧
      (RemovableByCompletion completion limit signatureLimit process ↔
        ¬ CurrentRealizedLimit completion limit process ∧
          TargetFamilySingularObstructionEmpty limit signatureLimit)) ∧
    (∀ R : That → RenTarget, renormalizedTargetLimit = R ∘ targetLimit →
      (TargetLimitCompleted limit targetLimit →
        TargetLimitCompleted limit renormalizedTargetLimit) ∧
      (Function.Injective R →
        TargetLimitCompleted limit renormalizedTargetLimit →
          TargetLimitCompleted limit targetLimit)) := by
  refine ⟨singular_limit_completion_paper completion limit targetLimit
    signatureLimit renormalizedTargetLimit process hlimit, ?_⟩
  intro R hren
  exact target_limit_completion_postprocessing limit targetLimit
    renormalizedTargetLimit R hlimit hren

end SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.SingularLimitCompletion


/-! P2289 attributed P1179 SOURCE ONLY, uncompiled. This finite payload retains the ORIGINAL
matrix, mixed control, both native parents, complete finite atomic law, and
Bernoulli readout, together with their actual derivative. No validity,
compactness, endpoint, or differentiability field is assumed. -/
noncomputable section
open scoped BigOperators Topology Matrix.Norms.Elementwise
namespace SixBirdsQGGR.Process.D4Endpoint
open ProductFrame

abbrev Param := Set.Icc (0 : ℝ) 1
abbrev Geometry := Qubit → ℂ
abbrev Quantum := Qubit → CMatrix Wire Wire
abbrev Atomic := Settings → D4Likelihood.Outcome → D4Likelihood.Randomization.Coins → ℝ
abbrev Core := CMatrix Wire Wire × CMatrix Qubit Qubit × Geometry × Quantum × Atomic × ℝ
abbrev Payload := Core × Core

/-- Cache the inherited finite coordinate sup norm. Matrix's elementwise
norm is the Pi sup norm, and the surrounding products carry the max norm.
No quotient, selected coordinate or rescaling of the full payload is used. -/
instance coreNormedAddCommGroup : NormedAddCommGroup Core :=
  inferInstanceAs (NormedAddCommGroup
    (CMatrix Wire Wire × CMatrix Qubit Qubit × Geometry × Quantum × Atomic × ℝ))

/-- The real module structure is the original pointwise one on every
complex/real coordinate, with the same cached finite sup norm. -/
instance coreNormedSpace : NormedSpace ℝ Core :=
  inferInstanceAs (NormedSpace ℝ
    (CMatrix Wire Wire × CMatrix Qubit Qubit × Geometry × Quantum × Atomic × ℝ))

/-- The original nominal matrix image has precisely its matrix-subspace
topology; its membership witness is not an additional source coordinate. -/
instance nominalTopologicalSpace : TopologicalSpace Parents.Nominal :=
  inferInstanceAs (TopologicalSpace
    {W : CMatrix Wire Wire // ∃ d : Parents.Data, W = d.matrix})

def zero : Param := ⟨0, by constructor <;> norm_num⟩
def one : Param := ⟨1, by constructor <;> norm_num⟩
def control (t : Param) : Density Qubit := Density.mix t t.property.1 t.property.2
  (diagonalDensity WitnessModel.control) WitnessModel.control

theorem control_diagonal (t : Param) (c : Qubit) : (control t).matrix c c = 1/2 := by
  simp only [control, Density.mix, diagonalDensity, diagonalControl,
    Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
    WitnessModel.control_entry, Complex.real_smul]
  push_cast
  ring

def data (t : Param) : Parents.Data where
  target := WitnessModel.target
  normalized := WitnessModel.target_normalized
  control := control t
  nonzero := fun c => by rw [control_diagonal]; norm_num

def nominal (t : Param) : Parents.Nominal := (data t).point

theorem nominal_matrix (t : Param) : (nominal t).val = TangentEnergy.processPath t := by
  exact TangentEnergy.processPath_return t t.property.1 t.property.2

theorem nominal_projector_valid (t : Param) : ProjectorValid (nominal t).val :=
  Parents.nominal_projector_valid (nominal t)
theorem nominal_probability_valid (t : Param) : ProbabilityValid (nominal t).val :=
  Parents.nominal_probability_valid (nominal t)

def geometry : Geometry := fun _ => 1/2
def quantum : Quantum := branch WitnessModel.target

theorem geometry_return (t : Param) : Parents.qG (nominal t) = geometry := by
  funext c
  exact (Parents.qG_point (data t) c).trans (control_diagonal t c)
theorem quantum_return (t : Param) : Parents.qQ (nominal t) = quantum := by
  funext c
  exact Parents.qQ_point (data t) c

theorem convex_eq_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) (t : ℝ) : t • b + (1-t) • a = a + t • (b-a) := by
  rw [sub_smul, one_smul, smul_sub]
  abel

def matrixVelocity : CMatrix Wire Wire := WitnessModel.classical - WitnessModel.coherent
def controlVelocity : CMatrix Qubit Qubit :=
  (diagonalDensity WitnessModel.control).matrix - WitnessModel.control.matrix

theorem matrix_affine (t : ℝ) : TangentEnergy.processPath t =
    WitnessModel.coherent + t • matrixVelocity :=
  convex_eq_affine WitnessModel.coherent WitnessModel.classical t
theorem control_affine (t : Param) : (control t).matrix =
    WitnessModel.control.matrix + (t : ℝ) • controlVelocity :=
  convex_eq_affine WitnessModel.control.matrix
    (diagonalDensity WitnessModel.control).matrix t

def atomic (t : ℝ) : Atomic := D4Likelihood.Randomization.joint D4Likelihood.weight (D4Likelihood.base t)

/-- The complete table, before the deterministic success/failure report, is
affine because every ACTUAL local Born test is linear in the SAME matrix. -/
theorem base_affine (t : ℝ) (r : Settings) (o : D4Likelihood.Outcome) :
    D4Likelihood.base t r o = D4Likelihood.base 0 r o + t * (D4Likelihood.base 1 r o - D4Likelihood.base 0 r o) := by
  have h : D4Likelihood.base t r o = t * D4Likelihood.base 1 r o + (1-t) * D4Likelihood.base 0 r o := by
    simp [D4Likelihood.base, MeasurementReturn.probability, born_return,
      TangentEnergy.processPath, Matrix.mul_add, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Complex.real_smul]
  linarith

theorem atomic_affine (t : ℝ) : atomic t = atomic 0 + t • (atomic 1 - atomic 0) := by
  funext r o c
  change D4Likelihood.Randomization.choice D4Likelihood.weight r * D4Likelihood.base t r o * D4Likelihood.Randomization.coinMass c =
    D4Likelihood.Randomization.choice D4Likelihood.weight r * D4Likelihood.base 0 r o * D4Likelihood.Randomization.coinMass c +
      t * (D4Likelihood.Randomization.choice D4Likelihood.weight r * D4Likelihood.base 1 r o * D4Likelihood.Randomization.coinMass c -
        D4Likelihood.Randomization.choice D4Likelihood.weight r * D4Likelihood.base 0 r o * D4Likelihood.Randomization.coinMass c)
  rw [base_affine]
  ring

theorem probability_affine (t : Param) : D4Likelihood.p t = D4Likelihood.p 0 + (t : ℝ) / D4Likelihood.M := by
  have h := D4Likelihood.probability_slope t 0 t.property.1 t.property.2 (by norm_num) (by norm_num)
  simpa only [sub_zero] using (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

def initial : Core := (WitnessModel.coherent, WitnessModel.control.matrix,
  geometry, quantum, atomic 0, D4Likelihood.p 0)
def velocity : Core := (matrixVelocity, controlVelocity, 0, 0, atomic 1 - atomic 0, 1/D4Likelihood.M)
def core (t : ℝ) : Core := initial + t • velocity
def payloadExtension (t : ℝ) : Payload := (core t, velocity)
def payload (t : Param) : Payload := payloadExtension t

/-- Every finite coordinate returns to its original object; in particular
the full W is not replaced by its two constant parents. -/
theorem core_return (t : Param) : core t = ((nominal t).val, (control t).matrix,
    Parents.qG (nominal t), Parents.qQ (nominal t), atomic t, D4Likelihood.p t) := by
  apply Prod.ext
  · change WitnessModel.coherent + (t : ℝ) • matrixVelocity = (nominal t).val
    rw [nominal_matrix, matrix_affine]
  · apply Prod.ext
    · change WitnessModel.control.matrix + (t : ℝ) • controlVelocity = (control t).matrix
      exact (control_affine t).symm
    · apply Prod.ext
      · change geometry + (t : ℝ) • (0 : Geometry) = Parents.qG (nominal t)
        rw [smul_zero, add_zero, geometry_return]
      · apply Prod.ext
        · change quantum + (t : ℝ) • (0 : Quantum) = Parents.qQ (nominal t)
          rw [smul_zero, add_zero, quantum_return]
        · apply Prod.ext
          · exact (atomic_affine t).symm
          · change D4Likelihood.p 0 + (t : ℝ) * (1/D4Likelihood.M) = D4Likelihood.p t
            rw [probability_affine]
            ring

def fullMatrix (x : Payload) : CMatrix Wire Wire := x.1.1
def fullControl (x : Payload) : CMatrix Qubit Qubit := x.1.2.1
def fullGeometry (x : Payload) : Geometry := x.1.2.2.1
def fullQuantum (x : Payload) : Quantum := x.1.2.2.2.1
def fullAtomic (x : Payload) : Atomic := x.1.2.2.2.2.1
def fullProbability (x : Payload) : ℝ := x.1.2.2.2.2.2

theorem full_matrix_return (t : Param) : fullMatrix (payload t) = (nominal t).val :=
  congrArg Prod.fst (core_return t)
theorem full_control_return (t : Param) : fullControl (payload t) = (control t).matrix :=
  congrArg (fun x : Core => x.2.1) (core_return t)
theorem full_geometry_return (t : Param) : fullGeometry (payload t) = Parents.qG (nominal t) :=
  congrArg (fun x : Core => x.2.2.1) (core_return t)
theorem full_quantum_return (t : Param) : fullQuantum (payload t) = Parents.qQ (nominal t) :=
  congrArg (fun x : Core => x.2.2.2.1) (core_return t)
theorem full_atomic_return (t : Param) : fullAtomic (payload t) = atomic t :=
  congrArg (fun x : Core => x.2.2.2.2.1) (core_return t)
theorem full_probability_return (t : Param) : fullProbability (payload t) = D4Likelihood.p t :=
  congrArg (fun x : Core => x.2.2.2.2.2) (core_return t)

theorem full_atomic_law (t : Param) :
    (∀ r o c, 0 ≤ fullAtomic (payload t) r o c) ∧
      (∑ r, ∑ o, ∑ c, fullAtomic (payload t) r o c) = 1 := by
  simpa only [full_atomic_return] using
    D4Likelihood.actual_joint_law t t.property.1 t.property.2

theorem core_hasDerivAt (t : ℝ) : HasDerivAt core velocity t := by
  simpa [core] using (hasDerivAt_const t initial).add ((hasDerivAt_id t).smul_const velocity)
/-- Elaborate the product calculus over an abstract carrier before using
the concrete full finite payload. The second coordinate is genuinely
constant, so its derivative is the zero vector of that same carrier. -/
theorem constant_pair_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {t : ℝ} (hf : HasDerivAt f v t) (c : E) :
    HasDerivAt (fun s : ℝ => (f s, c)) (v, (0 : E)) t := by
  have hc : HasDerivAt (fun _ : ℝ => c) (0 : E) t :=
    hasDerivAt_const t c
  exact HasDerivAt.prodMk (𝕜 := ℝ) (F := E) (G := E)
    (f₁ := f) (f₁' := v) (f₂ := fun _ : ℝ => c)
    (f₂' := (0 : E)) (x := t) hf hc

/-- Exact affine differentiation in the minimal topological-module
structures used by HasDerivAt itself. The remainder is identically zero;
no normed-calculus dictionary is specialized to the concrete payload. -/
theorem tvs_affine_hasDerivAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] (a v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => a + s • v) v t := by
  change HasFDerivAtFilter (fun s : ℝ => a + s • v)
    (ContinuousLinearMap.toSpanSingleton ℝ v) t (𝓝 t)
  apply HasFDerivAtFilter.of_isLittleOTVS
  refine (Asymptotics.IsLittleOTVS.zero (𝕜 := ℝ) (E := E)
    (fun s : ℝ => s - t) (𝓝 t)).congr_left ?_
  intro s
  change (0 : E) = (a + s • v) - (a + t • v) - (s - t) • v
  rw [sub_smul]
  abel

theorem payload_hasDerivAt (t : ℝ) : HasDerivAt payloadExtension (velocity, 0) t := by
  have h : HasDerivAt
      (fun s : ℝ => ((initial, velocity) : Payload) + s • ((velocity, (0 : Core)) : Payload))
      ((velocity, (0 : Core)) : Payload) t := by
    exact tvs_affine_hasDerivAt (E := Payload)
      ((initial, velocity) : Payload) ((velocity, (0 : Core)) : Payload) t
  have he :
      (fun s : ℝ => ((initial, velocity) : Payload) + s • ((velocity, (0 : Core)) : Payload)) =
        payloadExtension := by
    funext s
    apply Prod.ext
    · rfl
    · change velocity + s • (0 : Core) = velocity
      simp only [smul_zero, add_zero]
  rw [he] at h
  exact h
theorem derivative_return (t : Param) : HasDerivAt core (payload t).2 t :=
  core_hasDerivAt t
theorem payload_derivative_continuous : Continuous (fun _ : ℝ => (velocity, (0 : Core))) :=
  continuous_const

/-- Global real analyticity of an affine extension of the ENTIRE finite
payload, including the complete law and its derivative. Legality is only
asserted for t in Icc; the analytic extension need not be a probability law. -/
theorem payload_analytic (t : ℝ) : AnalyticAt ℝ payloadExtension t := by
  have hc : AnalyticAt ℝ core t :=
    (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  exact hc.prod analyticAt_const
theorem payload_smooth : ContDiff ℝ ⊤ payloadExtension := by
  exact (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const
theorem payloadExtension_continuous : Continuous payloadExtension := by
  exact (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
theorem payload_continuous : Continuous payload :=
  payloadExtension_continuous.comp continuous_subtype_val

theorem nominal_continuous : Continuous nominal := by
  apply continuous_induced_rng.2
  change Continuous (fun t : Param => (nominal t).val)
  simpa only [nominal_matrix] using TangentEnergy.processPath_continuous.comp continuous_subtype_val

/-- Negative control: constant native parents do not reconstruct the full
path, even though the derivative is also constant. -/
theorem weak_parent_control :
    Parents.qG (nominal zero) = Parents.qG (nominal one) ∧
    Parents.qQ (nominal zero) = Parents.qQ (nominal one) ∧
    (payload zero).2 = (payload one).2 ∧
    fullMatrix (payload zero) ≠ fullMatrix (payload one) := by
  refine ⟨(geometry_return zero).trans (geometry_return one).symm,
    (quantum_return zero).trans (quantum_return one).symm, rfl, ?_⟩
  rw [full_matrix_return, full_matrix_return, nominal_matrix, nominal_matrix]
  intro h
  have hs : D4Likelihood.realScore 0 = D4Likelihood.realScore 1 := by
    rw [D4Likelihood.realScore_return, D4Likelihood.realScore_return]
    exact congrArg (fun W => (WitnessMeasurement.measured W).re) h
  rw [D4Likelihood.realScore_affine, D4Likelihood.realScore_affine] at hs
  norm_num at hs

end SixBirdsQGGR.Process.D4Endpoint


/-! P2289 attributed P1179 SOURCE ONLY. Every Process supplies only a lawful parameter
sequence and genuine parameter convergence, not a target limit. All full
matrix/payload limits, compactness and completion factors are derived below. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsQGGR.Process.D4Endpoint

structure Process where
  term : ℕ → Param
  endpoint : Param
  converges : Tendsto (fun n => (term n : ℝ)) atTop (𝓝 (endpoint : ℝ))

def constantProcess (t : Param) : Process where
  term := fun _ => t
  endpoint := t
  converges := tendsto_const_nhds

def dyadicParameter (n : ℕ) : Param :=
  ⟨D4Likelihood.Bernoulli.dyadic n, D4Likelihood.Bernoulli.dyadic_bounds n⟩
def dyadicProcess : Process where
  term := dyadicParameter
  endpoint := zero
  converges := by
    simpa [dyadicParameter, D4Likelihood.Bernoulli.dyadic, zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1))

theorem parameter_tendsto (a : Process) : Tendsto a.term atTop (𝓝 a.endpoint) :=
  tendsto_subtype_rng.mpr a.converges
theorem original_matrix_tendsto (a : Process) :
    Tendsto (fun n => TangentEnergy.processPath (a.term n)) atTop
      (𝓝 (TangentEnergy.processPath a.endpoint)) :=
  TangentEnergy.processPath_continuous.continuousAt.tendsto.comp a.converges
theorem original_nominal_tendsto (a : Process) :
    Tendsto (fun n => nominal (a.term n)) atTop (𝓝 (nominal a.endpoint)) :=
  nominal_continuous.continuousAt.tendsto.comp (parameter_tendsto a)
theorem original_parents_tendsto (a : Process) :
    Tendsto (fun n => Parents.qG (nominal (a.term n))) atTop
      (𝓝 (Parents.qG (nominal a.endpoint))) ∧
    Tendsto (fun n => Parents.qQ (nominal (a.term n))) atTop
      (𝓝 (Parents.qQ (nominal a.endpoint))) := by
  simp_rw [geometry_return, quantum_return]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem endpoint_unique (a b : Process) (hterm : a.term = b.term) : a.endpoint = b.endpoint := by
  have hb : Tendsto (fun n => (a.term n : ℝ)) atTop (𝓝 (b.endpoint : ℝ)) := by
    simpa only [hterm] using b.converges
  exact Subtype.ext (tendsto_nhds_unique a.converges hb)

def targetLimit (a : Process) : Payload := payload a.endpoint

/-- This is the full-target analytic limit, proved BEFORE F36 or any
compactness/descent argument. Parameter convergence and an actual affine
extension supply the limit, with no vanishing-tail/endpoint field assumed. -/
theorem full_payload_tendsto (a : Process) :
    Tendsto (fun n => payload (a.term n)) atTop (𝓝 (targetLimit a)) :=
  payload_continuous.continuousAt.tendsto.comp (parameter_tendsto a)
theorem actual_matrix_endpoint (a : Process) :
    fullMatrix (targetLimit a) = TangentEnergy.processPath a.endpoint := by
  rw [targetLimit, full_matrix_return, nominal_matrix]
theorem actual_parent_endpoint (a : Process) :
    fullGeometry (targetLimit a) = Parents.qG (nominal a.endpoint) ∧
    fullQuantum (targetLimit a) = Parents.qQ (nominal a.endpoint) :=
  ⟨full_geometry_return a.endpoint, full_quantum_return a.endpoint⟩

/-- The witness image covers all coordinates of Payload, not merely the
native parent projection or a scalar likelihood. -/
def validPayload : Set Payload := Set.range payload
abbrev Witness := {w : Payload // w ∈ validPayload}
theorem full_witness_compact : IsCompact validPayload := isCompact_range payload_continuous
theorem full_witness_closed : IsClosed validPayload := full_witness_compact.isClosed
instance witnessCompactSpace : CompactSpace Witness :=
  isCompact_iff_compactSpace.mp full_witness_compact
def witness (t : Param) : Witness := ⟨payload t, t, rfl⟩

def validity : Set (Param × Payload) := {x | x.2 = payload x.1}
theorem full_validity_closed : IsClosed validity :=
  isClosed_eq continuous_snd (payload_continuous.comp continuous_fst)
theorem full_validity_compact : IsCompact validity := by
  have hr : validity = Set.range (fun t : Param => (t, payload t)) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.1, Prod.ext rfl hx.symm⟩
    · rintro ⟨t, rfl⟩
      rfl
  rw [hr]
  exact isCompact_range (continuous_id.prodMk payload_continuous)
theorem endpoint_accepted (a : Process) :
    targetLimit a ∈ validPayload ∧ (a.endpoint, targetLimit a) ∈ validity :=
  ⟨⟨a.endpoint, rfl⟩, rfl⟩
theorem endpoint_witness_return (a : Process) :
    (witness a.endpoint).val = targetLimit a ∧
    fullMatrix (witness a.endpoint).val = (nominal a.endpoint).val ∧
    ProjectorValid (fullMatrix (witness a.endpoint).val) ∧
    ProbabilityValid (fullMatrix (witness a.endpoint).val) := by
  refine ⟨rfl, full_matrix_return a.endpoint, ?_, ?_⟩ <;>
    rw [show (witness a.endpoint).val = payload a.endpoint from rfl, full_matrix_return]
  · exact nominal_projector_valid a.endpoint
  · exact nominal_probability_valid a.endpoint

def probability (t : Param) : ℝ := D4Likelihood.p t
abbrev Completed := Set.range probability

theorem probability_continuous : Continuous probability := by
  have h : probability = fun t : Param => D4Likelihood.p 0 + (t : ℝ)/D4Likelihood.M := by
    funext t
    exact probability_affine t
  rw [h]
  exact continuous_const.add (continuous_subtype_val.div_const _)

theorem probability_strictMono : StrictMono probability := by
  intro t s hts
  have h := D4Likelihood.probability_slope s t s.property.1 s.property.2 t.property.1 t.property.2
  have hp : 0 < ((s : ℝ)-(t : ℝ))/D4Likelihood.M :=
    div_pos (sub_pos.mpr hts) D4Likelihood.mass_positive
  change D4Likelihood.p t < D4Likelihood.p s
  linarith

theorem probability_injective : Function.Injective probability := probability_strictMono.injective

/-- Explicit inversion, not a chosen global quotient inverse. -/
theorem decode_real (t : Param) :
    D4Likelihood.M * (probability t - D4Likelihood.p 0) = (t : ℝ) := by
  change D4Likelihood.M * (D4Likelihood.p t - D4Likelihood.p 0) = (t : ℝ)
  rw [D4Likelihood.probability_slope t 0 t.property.1 t.property.2 (by norm_num) (by norm_num)]
  field_simp [D4Likelihood.mass_positive.ne'] <;> ring

def completedValue (t : Param) : Completed := ⟨probability t, t, rfl⟩
def decode (z : Completed) : Param :=
  ⟨D4Likelihood.M * ((z : ℝ)-D4Likelihood.p 0), by
    obtain ⟨t, ht⟩ := z.property
    rw [← ht, decode_real]
    exact t.property⟩

theorem decode_completed (t : Param) : decode (completedValue t) = t :=
  Subtype.ext (decode_real t)
theorem completed_decode (z : Completed) : completedValue (decode z) = z := by
  obtain ⟨t, ht⟩ := z.property
  have hz : completedValue t = z := Subtype.ext ht
  rw [← hz, decode_completed]

theorem decode_continuous : Continuous decode := by
  exact (continuous_const.mul (continuous_subtype_val.sub continuous_const)).subtype_mk _
theorem completedValue_continuous : Continuous completedValue :=
  probability_continuous.subtype_mk _
theorem completed_range_compact : IsCompact (Set.range probability) :=
  isCompact_range probability_continuous
instance completedCompactSpace : CompactSpace Completed :=
  isCompact_iff_compactSpace.mp completed_range_compact

def ell (a : Process) : Completed := completedValue a.endpoint
def completedPayload (z : Completed) : Payload := payload (decode z)
theorem decode_ell (a : Process) : decode (ell a) = a.endpoint := decode_completed a.endpoint
theorem ell_surjective : Function.Surjective ell := by
  intro z
  exact ⟨constantProcess (decode z), completed_decode z⟩
theorem completedPayload_continuous : Continuous completedPayload :=
  payload_continuous.comp decode_continuous
theorem full_factor_return : completedPayload ∘ ell = targetLimit := by
  funext a
  change payload (decode (ell a)) = payload a.endpoint
  rw [decode_ell]
theorem original_matrix_from_probability (z : Completed) :
    fullMatrix (completedPayload z) = TangentEnergy.processPath
      (D4Likelihood.M*((z : ℝ)-D4Likelihood.p 0)) := by
  rw [completedPayload, full_matrix_return, nominal_matrix]
  rfl

abbrev Current := Set.Ioc (0 : ℝ) 1
def currentParameter (t : Current) : Param := ⟨t, t.property.1.le, t.property.2⟩
def j (t : Current) : Completed := completedValue (currentParameter t)
def dyadicCurrent (n : ℕ) : Current :=
  ⟨D4Likelihood.Bernoulli.dyadic n, by
    exact ⟨pow_pos (by norm_num : (0 : ℝ) < 1/2) n,
      (D4Likelihood.Bernoulli.dyadic_bounds n).2⟩⟩

theorem dyadic_current_return (n : ℕ) : j (dyadicCurrent n) = completedValue (dyadicParameter n) :=
  rfl
theorem endpoint_outside_current : ¬ ∃ c : Current, j c = ell dyadicProcess := by
  rintro ⟨c, hc⟩
  have he : probability (currentParameter c) = probability zero := congrArg Subtype.val hc
  have hp : currentParameter c = zero := probability_injective he
  have hz : (c : ℝ) = 0 := congrArg Subtype.val hp
  exact (ne_of_gt c.property.1) hz

/-- No threshold label can replace ell: collapsing the entire path to one
value leaves the full target non-descending. -/
theorem collapsed_readout_control :
    ¬ ∃ f : Unit → Payload, f ∘ (fun _ : Process => ()) = targetLimit := by
  rintro ⟨f, hf⟩
  have h0 := congrFun hf (constantProcess zero)
  have h1 := congrFun hf (constantProcess one)
  have he : payload zero = payload one := h0.symm.trans h1
  exact weak_parent_control.2.2.2 (congrArg fullMatrix he)

end SixBirdsQGGR.Process.D4Endpoint


/-! P2289 attributed P1179 SOURCE ONLY. The actual full target and its analytic limit have
already been constructed in D4PathPayload/D4PathEndpoint. F36 classifies
their descent. Its tautological path-memory refinement is not used to
construct the physical process or to prove its limit. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsQGGR.Process.D4Endpoint
open SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.SingularLimitCompletion

abbrev Signature := Geometry × Quantum × Core
def signatureAt (t : Param) : Signature :=
  (Parents.qG (nominal t), Parents.qQ (nominal t), (payload t).2)
def signatureLimit (a : Process) : Signature := signatureAt a.endpoint
def completedSignature (z : Completed) : Signature := signatureAt (decode z)

theorem signature_factor_return : completedSignature ∘ ell = signatureLimit := by
  funext a
  change signatureAt (decode (ell a)) = signatureAt a.endpoint
  rw [decode_ell]

theorem full_target_completed : TargetLimitCompleted ell targetLimit :=
  ⟨completedPayload, full_factor_return⟩
theorem actual_signature_completed : TargetFamilyLimitCompleted ell signatureLimit :=
  ⟨completedSignature, signature_factor_return⟩

/-- A declared lossless report ledger: append the actual probability to the
FULL payload. This is a concrete postprocessor, with proved injectivity;
no physical renormalization claim is made for this ledger operation. -/
abbrev RenTarget := Payload × ℝ
def renormalize (x : Payload) : RenTarget := (x, fullProbability x)
def renormalizedTarget (a : Process) : RenTarget := renormalize (targetLimit a)
theorem renormalize_injective : Function.Injective renormalize := by
  intro x y h
  exact congrArg Prod.fst h
theorem renormalization_equation : renormalizedTarget = renormalize ∘ targetLimit := rfl

/-- Exact actual application of the full strengthened upstream theorem.
The only theorem premise is ell_surjective, constructed by constant
parameter sequences. All carriers and readouts here are the concrete ones
above, not arbitrary proof-carrying completion records. -/
theorem f36_application :
    (((TargetLimitCompleted ell targetLimit ↔
      SingularTargetObstructionEmpty ell targetLimit) ∧
      (TargetLimitCompleted ell targetLimit ↔
        ∃ targetHat : Completed → Payload, targetHat ∘ ell = targetLimit) ∧
      (TargetFamilyLimitCompleted ell signatureLimit ↔
        TargetFamilySingularObstructionEmpty ell signatureLimit) ∧
      (PathDependentLimit ell targetLimit ↔ ¬ TargetLimitCompleted ell targetLimit) ∧
      (RemovableByCompletion j ell signatureLimit dyadicProcess ↔
        BoundaryCompletedLimit j ell dyadicProcess ∧
          TargetFamilyLimitCompleted ell signatureLimit) ∧
      SourceRefinement (singularPathRepairQuotient ell targetLimit) ell ∧
      TargetLimitCompleted (singularPathRepairQuotient ell targetLimit) targetLimit ∧
      (RenormalizedLimitCompleted ell renormalizedTarget ↔
        SingularTargetObstructionEmpty ell renormalizedTarget)) ∧
      (RemovableByCompletion j ell signatureLimit dyadicProcess ↔
        ¬ CurrentRealizedLimit j ell dyadicProcess ∧
          TargetFamilySingularObstructionEmpty ell signatureLimit)) ∧
    (∀ R : Payload → RenTarget, renormalizedTarget = R ∘ targetLimit →
      (TargetLimitCompleted ell targetLimit →
        TargetLimitCompleted ell renormalizedTarget) ∧
      (Function.Injective R → TargetLimitCompleted ell renormalizedTarget →
        TargetLimitCompleted ell targetLimit)) :=
  singular_limit_completion_paper_strengthened j ell targetLimit signatureLimit
    renormalizedTarget dyadicProcess ell_surjective

theorem actual_full_obstruction_empty : SingularTargetObstructionEmpty ell targetLimit :=
  (target_limit_completed_iff_no_obstruction ell targetLimit ell_surjective).mp full_target_completed
theorem actual_signature_obstruction_empty :
    TargetFamilySingularObstructionEmpty ell signatureLimit :=
  (target_limit_completed_iff_no_obstruction ell signatureLimit ell_surjective).mp
    actual_signature_completed
theorem actual_boundary : BoundaryCompletedLimit j ell dyadicProcess := endpoint_outside_current
theorem actual_removable : RemovableByCompletion j ell signatureLimit dyadicProcess :=
  ⟨actual_boundary, actual_signature_completed⟩
theorem actual_not_path_dependent : ¬ PathDependentLimit ell targetLimit := by
  rintro ⟨pair, hp⟩
  exact actual_full_obstruction_empty pair hp

theorem actual_renormalization_preservation_reflection :
    TargetLimitCompleted ell renormalizedTarget ∧
      (TargetLimitCompleted ell renormalizedTarget → TargetLimitCompleted ell targetLimit) := by
  have h := f36_application.2 renormalize renormalization_equation
  exact ⟨h.1 full_target_completed, h.2 renormalize_injective⟩

theorem dyadic_endpoint_matrix : fullMatrix (targetLimit dyadicProcess) = WitnessModel.coherent := by
  rw [actual_matrix_endpoint]
  simp [dyadicProcess, zero, TangentEnergy.processPath]
theorem dyadic_endpoint_parents :
    fullGeometry (targetLimit dyadicProcess) = geometry ∧
    fullQuantum (targetLimit dyadicProcess) = quantum := by
  exact ⟨(actual_parent_endpoint dyadicProcess).1.trans (geometry_return zero),
    (actual_parent_endpoint dyadicProcess).2.trans (quantum_return zero)⟩
theorem dyadic_original_matrix_tendsto :
    Tendsto (fun n => TangentEnergy.processPath (D4Likelihood.Bernoulli.dyadic n)) atTop
      (𝓝 WitnessModel.coherent) := by
  have h := original_matrix_tendsto dyadicProcess
  simpa [dyadicProcess, dyadicParameter, zero, TangentEnergy.processPath] using h

/-- Endpoint return combines the already derived analytic limit and the
actual F36 boundary/signature facts, including the full valid witness. -/
theorem one_path_endpoint_return :
    Tendsto (fun n => payload (dyadicParameter n)) atTop (𝓝 (targetLimit dyadicProcess)) ∧
    targetLimit dyadicProcess ∈ validPayload ∧
    fullMatrix (targetLimit dyadicProcess) = WitnessModel.coherent ∧
    TargetLimitCompleted ell targetLimit ∧
    RemovableByCompletion j ell signatureLimit dyadicProcess :=
  ⟨full_payload_tendsto dyadicProcess, (endpoint_accepted dyadicProcess).1,
    dyadic_endpoint_matrix, full_target_completed, actual_removable⟩

/-- Same original path and SAME dyadic schedule as the actual population
protocol in P1170. This conjunction adds no stochastic tower hypotheses. -/
theorem one_path_likelihood_endpoint :
    Tendsto (fun n => payload (dyadicParameter n)) atTop (𝓝 (targetLimit dyadicProcess)) ∧
    fullMatrix (targetLimit dyadicProcess) = WitnessModel.coherent ∧
    (∀ n, (0 ≤ D4Likelihood.forwardLoss n ∧ D4Likelihood.forwardLoss n ≤
      D4Likelihood.Bernoulli.majorant D4Likelihood.M n) ∧
      (0 ≤ D4Likelihood.reverseLoss n ∧ D4Likelihood.reverseLoss n ≤
        D4Likelihood.Bernoulli.majorant D4Likelihood.M n)) ∧
    Summable (D4Likelihood.Bernoulli.majorant D4Likelihood.M) ∧
    Summable D4Likelihood.forwardLoss ∧ Summable D4Likelihood.reverseLoss :=
  ⟨full_payload_tendsto dyadicProcess, dyadic_endpoint_matrix,
    D4Likelihood.actual_adjacent_bounds, D4Likelihood.independent_majorant_summable,
    D4Likelihood.both_directional_losses_summable⟩

/-- Boundary is relative to the declared positive-parameter current domain.
If zero was already admitted, the same endpoint is current, not singular. -/
theorem enlarged_current_control : CurrentRealizedLimit completedValue ell dyadicProcess :=
  ⟨zero, rfl⟩

end SixBirdsQGGR.Process.D4Endpoint


/-!
P3428 mathematical Source only. The first import names the three frozen
P2289 payload/endpoint/F36 Sources, not an assertion of an available provider.
Root owns actual integration, typing and audits. No original module is edited.

The constructor below uses actual native preparations and the accepted D1
nominal inclusion. The full original matrix/control/law/derivative payload is
retained alongside the entire native conditional-query table and geometry
readout. No endpoint, compactness, parent return or fit is a data field.
-/
noncomputable section
open scoped BigOperators Topology
open Filter

namespace SixBirdsQGGR.Towers.OriginalD4Paths
open Process ProductFrame
open Operational.Experiments
open D4Endpoint
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.SingularLimitCompletion
open SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair

abbrev NativeQuantum := Physical.Nominal.QuantumTable
abbrev NativeGeometry := Qubit → ℝ
abbrev NativeParents := NativeQuantum × NativeGeometry
abbrev NativePayload := D4Endpoint.Payload × NativeParents

/-- The canonical topology on the WHOLE dependent query table.  The seven Pi
layers retain every flag, pair of words, pair of reports and final query.
Only the usual topology on the real-valued response is used at the leaves. -/
instance nativeQuantumTopologicalSpace : TopologicalSpace NativeQuantum := by
  change TopologicalSpace ((c : Qubit) →
    (P Q : List Operational.TrustedLab.Symbol) →
    Operational.TrustedLab.Outcomes P → Operational.TrustedLab.Outcomes Q →
    LocalFrame.Setting → Qubit → ℝ)
  refine Pi.topologicalSpace (t₂ := fun _ => ?_)
  refine Pi.topologicalSpace (t₂ := fun _ => ?_)
  refine Pi.topologicalSpace (t₂ := fun _ => ?_)
  refine Pi.topologicalSpace (t₂ := fun _ => ?_)
  refine Pi.topologicalSpace (t₂ := fun _ => ?_)
  refine Pi.topologicalSpace (t₂ := fun _ => ?_)
  refine Pi.topologicalSpace (t₂ := fun _ => ?_)
  exact (inferInstance : TopologicalSpace ℝ)

instance nativeGeometryTopologicalSpace : TopologicalSpace NativeGeometry :=
  Pi.topologicalSpace (t₂ := fun _ => (inferInstance : TopologicalSpace ℝ))

instance nativeParentsTopologicalSpace : TopologicalSpace NativeParents :=
  instTopologicalSpaceProd
    (t₁ := nativeQuantumTopologicalSpace) (t₂ := nativeGeometryTopologicalSpace)

instance nativePayloadTopologicalSpace : TopologicalSpace NativePayload :=
  instTopologicalSpaceProd
    (t₁ := (inferInstance : TopologicalSpace D4Endpoint.Payload))
    (t₂ := nativeParentsTopologicalSpace)

/-- Hausdorffness for the very same seven canonical Pi layers, not a new
topology or a separation assumption on a selected readout. -/
instance nativeQuantumT2Space : T2Space NativeQuantum := by
  change @T2Space ((c : Qubit) →
    (P Q : List Operational.TrustedLab.Symbol) →
    Operational.TrustedLab.Outcomes P → Operational.TrustedLab.Outcomes Q →
    LocalFrame.Setting → Qubit → ℝ) nativeQuantumTopologicalSpace
  refine @Pi.t2Space _ _ _ (fun _ => ?_)
  refine @Pi.t2Space _ _ _ (fun _ => ?_)
  refine @Pi.t2Space _ _ _ (fun _ => ?_)
  refine @Pi.t2Space _ _ _ (fun _ => ?_)
  refine @Pi.t2Space _ _ _ (fun _ => ?_)
  refine @Pi.t2Space _ _ _ (fun _ => ?_)
  refine @Pi.t2Space _ _ _ (fun _ => ?_)
  exact (inferInstance : T2Space ℝ)

instance nativeGeometryT2Space : T2Space NativeGeometry :=
  @Pi.t2Space _ _ _ (fun _ => (inferInstance : T2Space ℝ))

instance nativeParentsT2Space : T2Space NativeParents := Prod.t2Space

instance nativePayloadT2Space : T2Space NativePayload := Prod.t2Space

/-- An actual canonical source preparation, not a represented-matrix input. -/
def native (t : Param) : Physical.Nominal.PositiveCarrier :=
  Physical.Nominal.positiveRealize (D4Endpoint.data t)

theorem native_represent (t : Param) :
    Physical.Nominal.positiveRepresent (native t) = nominal t :=
  Physical.Nominal.positive_realize_return (D4Endpoint.data t)

theorem native_matrix (t : Param) :
    Physical.matrix (native t).val.val = TangentEnergy.processPath t := by
  have h := congrArg Subtype.val (native_represent t)
  exact h.trans (nominal_matrix t)

def nativeQuantum (t : Param) : NativeQuantum :=
  Physical.Nominal.quantumParent (native t)

def nativeGeometry (t : Param) : NativeGeometry :=
  Physical.Nominal.geometryParent (native t)

def nativeParents (t : Param) : NativeParents := (nativeQuantum t, nativeGeometry t)

/-- Exact original represented-parent square for every path parameter. -/
theorem native_quantum_matrix (t : Param) :
    Physical.Nominal.quantumMatrix (native t).val = Parents.qQ (nominal t) := by
  rw [Physical.Nominal.quantum_parent_square, native_represent]

theorem native_geometry_original (t : Param) (c : Qubit) :
    (nativeGeometry t c : ℂ) = Parents.qG (nominal t) c := by
  exact (Physical.Nominal.geometry_parent_square (native t) c).trans
    (congrArg (fun W => Parents.qG W c) (native_represent t))

/-- EVERY trusted lab word, its report and final setting is retained, rather
than a scalar statistic or a finite sample of the quantum parent. -/
theorem native_quantum_query (t : Param) (c : Qubit)
    (P Q : List Operational.TrustedLab.Symbol) (w : Operational.TrustedLab.Outcomes P)
    (v : Operational.TrustedLab.Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) :
    nativeQuantum t c P Q w v r o =
      (bornFinal (Operational.TrustedLab.wordChoi P w) (Operational.TrustedLab.wordChoi Q v)
        (LocalFrame.finalEffect r o) (Parents.qQ (nominal t) c)).re := by
  change Physical.Nominal.quantum (native t).val c P Q w v r o = _
  rw [Physical.Nominal.quantum_return, native_quantum_matrix]

theorem native_quantum_constant (t : Param) : nativeQuantum t = nativeQuantum zero := by
  apply (Physical.Nominal.quantum_parent_eq_iff (native t) (native zero)).mpr
  rw [native_represent, native_represent]
  exact (quantum_return t).trans (quantum_return zero).symm

theorem native_geometry_constant (t : Param) : nativeGeometry t = nativeGeometry zero := by
  apply (Physical.Nominal.geometry_parent_eq_iff (native t) (native zero)).mpr
  rw [native_represent, native_represent]
  exact (geometry_return t).trans (geometry_return zero).symm

theorem native_parents_constant (t : Param) : nativeParents t = nativeParents zero :=
  Prod.ext (native_quantum_constant t) (native_geometry_constant t)

/-- The very same actual nominal point belongs to D1's generated TotalCarrier. -/
def nativePoint (t : Param) : Operational.History.ContinuationDomains.TotalCarrier :=
  Dynamics.NativeDynamicsApplication.nominalPoint (native t).val

theorem native_point_matrix (t : Param) :
    Physical.matrix (nativePoint t).val = TangentEnergy.processPath t := native_matrix t

theorem actual_D1_opcode_square (t : Param)
    (C : Dynamics.NativeDynamicsApplication.DeclaredOpcode) :
    Physical.matrix
      (Operational.History.ContinuationDomains.completeUpdate (nativePoint t) C).val =
      FinalOperations.apply C.operator (TangentEnergy.processPath t) := by
  rw [Dynamics.NativeDynamicsApplication.declared_native_square, native_point_matrix]

/-- Actual D1 parent readouts, with any fixed retained controller metadata.
No convergence of the growing dispatcher clock/log is asserted. -/
theorem actual_D1_parent_returns (t : Param)
    (m : Dynamics.NativeDynamicsApplication.Metadata) :
    Dynamics.NativeDynamicsApplication.quantumView
      (Dynamics.NativeDynamicsApplication.nominalState m (native t).val) =
        (m, nativeQuantum t) ∧
    Dynamics.NativeDynamicsApplication.geometryView
      (Dynamics.NativeDynamicsApplication.nominalState m (native t).val) =
        (m, nativeGeometry t) :=
  ⟨Dynamics.NativeDynamicsApplication.quantum_nominal_return m (native t).val,
    Dynamics.NativeDynamicsApplication.geometry_nominal_return m (native t).val⟩

/-- The finite analytic component keeps its original product norm. The native
query component has its full product topology, and is proved constant along
this family. No uniform norm on arbitrary infinite query tables is presumed. -/
def nativePayload (t : Param) : NativePayload := (payload t, nativeParents t)

def extendPayload (x : D4Endpoint.Payload) : NativePayload := (x, nativeParents zero)

theorem native_payload_extension (t : Param) :
    nativePayload t = extendPayload (payload t) := by
  exact Prod.ext rfl (native_parents_constant t)

theorem finite_component_faithful_on_accepted {x y : NativePayload}
    (hx : x ∈ Set.range nativePayload) (hy : y ∈ Set.range nativePayload)
    (he : x.1 = y.1) : x = y := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  rw [native_payload_extension, native_payload_extension]
  exact congrArg extendPayload he

/-- Exact original finite-product norm return, not a scalar fit metric. -/
theorem finite_payload_distance (s t : Param) :
    dist (nativePayload s).1 (nativePayload t).1 =
      |(s : ℝ) - (t : ℝ)| * ‖(velocity, (0 : D4Endpoint.Core))‖ := by
  have hd : payloadExtension s - payloadExtension t =
      ((s : ℝ) - (t : ℝ)) • (velocity, (0 : D4Endpoint.Core)) := by
    apply Prod.ext
    · change (D4Endpoint.initial + (s : ℝ) • velocity) -
        (D4Endpoint.initial + (t : ℝ) • velocity) =
        ((s : ℝ) - (t : ℝ)) • velocity
      rw [sub_smul]
      abel
    · change velocity - velocity = ((s : ℝ) - (t : ℝ)) • (0 : D4Endpoint.Core)
      rw [sub_self, smul_zero]
  change dist (payloadExtension s) (payloadExtension t) = _
  rw [dist_eq_norm, hd, norm_smul, Real.norm_eq_abs]

theorem extendPayload_injective : Function.Injective extendPayload := by
  intro x y h
  exact congrArg Prod.fst h

theorem native_payload_continuous : Continuous nativePayload := by
  have hp : Continuous nativeParents := by
    have he : nativeParents = fun _ : Param => nativeParents zero := by
      funext t
      exact native_parents_constant t
    rw [he]
    exact continuous_const
  exact payload_continuous.prodMk hp

/-- Full accepted witness image and equality graph: both are constructed. -/
def acceptedNative : Set NativePayload := Set.range nativePayload
def nativeValidity : Set (Param × NativePayload) := {p | p.2 = nativePayload p.1}

theorem accepted_native_compact : IsCompact acceptedNative :=
  isCompact_range native_payload_continuous

theorem accepted_native_closed : IsClosed acceptedNative := accepted_native_compact.isClosed

theorem native_validity_closed : IsClosed nativeValidity :=
  isClosed_eq continuous_snd (native_payload_continuous.comp continuous_fst)

theorem native_validity_compact : IsCompact nativeValidity := by
  have he : nativeValidity = Set.range (fun t : Param => (t, nativePayload t)) := by
    ext p
    constructor
    · intro hp
      exact ⟨p.1, Prod.ext rfl hp.symm⟩
    · rintro ⟨t, rfl⟩
      rfl
  rw [he]
  exact isCompact_range (continuous_id.prodMk native_payload_continuous)

abbrev NativeWitness := {x : NativePayload // x ∈ acceptedNative}

instance nativeWitnessCompactSpace : CompactSpace NativeWitness :=
  isCompact_iff_compactSpace.mp accepted_native_compact

def nativeWitness (t : Param) : NativeWitness := ⟨nativePayload t, t, rfl⟩

/-- Actual validity and full-component return, not just membership in a named
acceptance set. The complete atomic law and actual derivative are retained. -/
theorem native_witness_return (t : Param) :
    fullMatrix (nativeWitness t).val.1 = Physical.matrix (nativePoint t).val ∧
    ProjectorValid (fullMatrix (nativeWitness t).val.1) ∧
    ProbabilityValid (fullMatrix (nativeWitness t).val.1) ∧
    fullControl (nativeWitness t).val.1 = (control t).matrix ∧
    fullGeometry (nativeWitness t).val.1 = Parents.qG (nominal t) ∧
    fullQuantum (nativeWitness t).val.1 = Parents.qQ (nominal t) ∧
    fullAtomic (nativeWitness t).val.1 = atomic t ∧
    (nativeWitness t).val.1.2 = velocity ∧
    (nativeWitness t).val.2 = nativeParents t := by
  refine ⟨?_, ?_, ?_, full_control_return t, full_geometry_return t,
    full_quantum_return t, full_atomic_return t, rfl, rfl⟩
  · exact (full_matrix_return t).trans
      ((nominal_matrix t).trans (native_point_matrix t).symm)
  · rw [show (nativeWitness t).val.1 = payload t from rfl, full_matrix_return]
    exact nominal_projector_valid t
  · rw [show (nativeWitness t).val.1 = payload t from rfl, full_matrix_return]
    exact nominal_probability_valid t

def nativeTarget (p : D4Endpoint.Process) : NativePayload := nativePayload p.endpoint
def completedNative (z : Completed) : NativePayload := nativePayload (decode z)
def nativeSignature (p : D4Endpoint.Process) : NativeParents := nativeParents p.endpoint
def completedNativeSignature (z : Completed) : NativeParents := nativeParents (decode z)

theorem native_payload_tendsto (p : D4Endpoint.Process) :
    Tendsto (fun n => nativePayload (p.term n)) atTop (𝓝 (nativeTarget p)) :=
  native_payload_continuous.continuousAt.tendsto.comp (parameter_tendsto p)

theorem native_factor_return : completedNative ∘ ell = nativeTarget := by
  funext p
  change nativePayload (decode (ell p)) = nativePayload p.endpoint
  rw [decode_ell]

theorem native_signature_factor : completedNativeSignature ∘ ell = nativeSignature := by
  funext p
  change nativeParents (decode (ell p)) = nativeParents p.endpoint
  rw [decode_ell]

theorem native_target_completed : TargetLimitCompleted ell nativeTarget :=
  ⟨completedNative, native_factor_return⟩

theorem native_signature_completed : TargetFamilyLimitCompleted ell nativeSignature :=
  ⟨completedNativeSignature, native_signature_factor⟩

/-- The F36 onto hypothesis is the actual probability-range surjectivity
already constructed by constant physical parameter processes, not a field. -/
theorem native_f36_no_obstruction :
    SingularTargetObstructionEmpty ell nativeTarget ∧
      TargetFamilySingularObstructionEmpty ell nativeSignature :=
  ⟨(target_limit_completed_iff_no_obstruction ell nativeTarget ell_surjective).mp
      native_target_completed,
    (target_family_completed_iff_no_obstruction ell nativeSignature ell_surjective).mp
      native_signature_completed⟩

theorem native_f36_classification (p : D4Endpoint.Process) :
    (TargetLimitCompleted ell nativeTarget ↔
      SingularTargetObstructionEmpty ell nativeTarget) ∧
    (PathDependentLimit ell nativeTarget ↔ ¬ TargetLimitCompleted ell nativeTarget) ∧
    (RemovableByCompletion j ell nativeSignature p ↔
      ¬ CurrentRealizedLimit j ell p ∧
        TargetFamilySingularObstructionEmpty ell nativeSignature) :=
  ⟨target_limit_completed_iff_no_obstruction ell nativeTarget ell_surjective,
    path_dependent_iff_not_completed ell nativeTarget ell_surjective,
    removable_iff_not_current_and_no_obstruction j ell nativeSignature p ell_surjective⟩

/-- Full source F36, on the actual constructed maps. The auxiliary
renormalized readout is declared to be the identity postprocessing of this
same full payload; no physical renormalization interpretation is attached. -/
theorem native_f36_full_application (p : D4Endpoint.Process) :
    (((TargetLimitCompleted ell nativeTarget ↔
      SingularTargetObstructionEmpty ell nativeTarget) ∧
      (TargetLimitCompleted ell nativeTarget ↔
        ∃ f : Completed → NativePayload, f ∘ ell = nativeTarget) ∧
      (TargetFamilyLimitCompleted ell nativeSignature ↔
        TargetFamilySingularObstructionEmpty ell nativeSignature) ∧
      (PathDependentLimit ell nativeTarget ↔ ¬ TargetLimitCompleted ell nativeTarget) ∧
      (RemovableByCompletion j ell nativeSignature p ↔
        BoundaryCompletedLimit j ell p ∧ TargetFamilyLimitCompleted ell nativeSignature) ∧
      SourceRefinement (singularPathRepairQuotient ell nativeTarget) ell ∧
      TargetLimitCompleted (singularPathRepairQuotient ell nativeTarget) nativeTarget ∧
      (RenormalizedLimitCompleted ell nativeTarget ↔
        SingularTargetObstructionEmpty ell nativeTarget)) ∧
      (RemovableByCompletion j ell nativeSignature p ↔
        ¬ CurrentRealizedLimit j ell p ∧
          TargetFamilySingularObstructionEmpty ell nativeSignature)) ∧
    (∀ R : NativePayload → NativePayload, nativeTarget = R ∘ nativeTarget →
      (TargetLimitCompleted ell nativeTarget → TargetLimitCompleted ell nativeTarget) ∧
      (Function.Injective R → TargetLimitCompleted ell nativeTarget →
        TargetLimitCompleted ell nativeTarget)) :=
  singular_limit_completion_paper_strengthened j ell nativeTarget nativeSignature
    nativeTarget p ell_surjective

/-- Endpoint acceptance is proved on the complete constructed graph. -/
theorem native_endpoint_accepted (p : D4Endpoint.Process) :
    nativeTarget p ∈ acceptedNative ∧ (p.endpoint, nativeTarget p) ∈ nativeValidity ∧
    fullMatrix (nativeTarget p).1 = TangentEnergy.processPath p.endpoint ∧
    (nativeTarget p).2 = nativeParents p.endpoint :=
  ⟨⟨p.endpoint, rfl⟩, rfl,
    (full_matrix_return p.endpoint).trans (nominal_matrix p.endpoint), rfl⟩

end SixBirdsQGGR.Towers.OriginalD4Paths


/-! P3428 Source only. Concrete geometric schedules on the actual nominal
control-density curve. The majorant is fixed from a, q and the independently
proved actual Born slope 1/M before the likelihood audit is evaluated. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsQGGR.Towers.OriginalD4Paths
open Process D4Endpoint
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.SingularLimitCompletion

abbrev Ratio := Set.Ioo (0 : ℝ) 1

def schedule (a : Param) (q : Ratio) (n : ℕ) : ℝ := (a : ℝ) * (q : ℝ) ^ n

theorem schedule_bounds (a : Param) (q : Ratio) (n : ℕ) :
    0 ≤ schedule a q n ∧ schedule a q n ≤ 1 := by
  have hp : 0 ≤ (q : ℝ)^n := pow_nonneg q.property.1.le n
  have hp1 : (q : ℝ)^n ≤ 1 := pow_le_one₀ q.property.1.le q.property.2.le
  exact ⟨mul_nonneg a.property.1 hp,
    (mul_le_mul_of_nonneg_left hp1 a.property.1).trans (by simpa using a.property.2)⟩

def pathParameter (a : Param) (q : Ratio) (n : ℕ) : Param :=
  ⟨schedule a q n, schedule_bounds a q n⟩

theorem schedule_tendsto (a : Param) (q : Ratio) :
    Tendsto (schedule a q) atTop (𝓝 0) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one q.property.1.le q.property.2
  simpa only [schedule, mul_zero] using
    (tendsto_const_nhds (x := (a : ℝ))).mul hp

def geometricProcess (a : Param) (q : Ratio) : D4Endpoint.Process where
  term := pathParameter a q
  endpoint := zero
  converges := schedule_tendsto a q

theorem geometric_native_endpoint (a : Param) (q : Ratio) :
    Tendsto (fun n => nativePayload (pathParameter a q n)) atTop
      (𝓝 (nativePayload zero)) ∧
    nativePayload zero ∈ acceptedNative ∧
    fullMatrix (nativePayload zero).1 = WitnessModel.coherent ∧
    (nativePayload zero).2 = nativeParents zero := by
  refine ⟨native_payload_tendsto (geometricProcess a q), ⟨zero,rfl⟩, ?_, rfl⟩
  change fullMatrix (payload zero) = WitnessModel.coherent
  rw [full_matrix_return, nominal_matrix]
  change (0 : ℝ) • WitnessModel.classical + (1-(0 : ℝ)) • WitnessModel.coherent =
    WitnessModel.coherent
  simp only [zero_smul, sub_zero, one_smul, zero_add]

theorem geometric_native_parent_endpoints (a : Param) (q : Ratio)
    (m : Dynamics.NativeDynamicsApplication.Metadata) :
    (∀ n, Dynamics.NativeDynamicsApplication.quantumView
      (Dynamics.NativeDynamicsApplication.nominalState m
        (native (pathParameter a q n)).val) = (m, nativeQuantum zero)) ∧
    (∀ n, Dynamics.NativeDynamicsApplication.geometryView
      (Dynamics.NativeDynamicsApplication.nominalState m
        (native (pathParameter a q n)).val) = (m, nativeGeometry zero)) := by
  constructor
  · intro n
    exact (actual_D1_parent_returns (pathParameter a q n) m).1.trans
      (congrArg (fun x => (m,x)) (native_quantum_constant _))
  · intro n
    exact (actual_D1_parent_returns (pathParameter a q n) m).2.trans
      (congrArg (fun x => (m,x)) (native_geometry_constant _))

theorem geometric_boundary (a : Param) (q : Ratio) :
    BoundaryCompletedLimit j ell (geometricProcess a q) := by
  change ¬ ∃ c : Current, j c = completedValue zero
  exact endpoint_outside_current

theorem geometric_native_removable (a : Param) (q : Ratio) :
    RemovableByCompletion j ell nativeSignature (geometricProcess a q) :=
  ⟨geometric_boundary a q, native_signature_completed⟩

def fitAt (t : Param) : ℝ := D4Likelihood.p t
def logLikelihoodAt (t : Param) (θ : ℝ) : ℝ := D4Likelihood.populationLogLikelihood t θ

theorem actual_fit_global (t : Param) :
    fitAt t ∈ D4Likelihood.Bernoulli.ParameterDomain ∧
      ∀ θ ∈ D4Likelihood.Bernoulli.ParameterDomain,
        logLikelihoodAt t θ ≤ logLikelihoodAt t (fitAt t) :=
  D4Likelihood.population_fit_global t t.property.1 t.property.2

theorem actual_log_domain (t : Param) :
    0 < fitAt t ∧ 0 < 1-fitAt t ∧
    ∀ θ ∈ D4Likelihood.Bernoulli.ParameterDomain, 0 < θ ∧ 0 < 1-θ := by
  have hp := D4Likelihood.Bernoulli.domain_interior (actual_fit_global t).1
  refine ⟨hp.1, sub_pos.mpr hp.2, ?_⟩
  intro θ hθ
  have h := D4Likelihood.Bernoulli.domain_interior hθ
  exact ⟨h.1, sub_pos.mpr h.2⟩

/-- FIRST argument is test population; SECOND is the transferred train fit. -/
def directionalAudit (test train : Param) : ℝ :=
  -2 * (logLikelihoodAt test (fitAt train) - logLikelihoodAt test (fitAt test))

theorem directionalAudit_return (test train : Param) :
    directionalAudit test train =
      D4Likelihood.Bernoulli.delta (fitAt test) (fitAt train) := by
  unfold directionalAudit logLikelihoodAt
  rw [D4Likelihood.population_likelihood_return test _ test.property.1 test.property.2,
    D4Likelihood.population_likelihood_return test _ test.property.1 test.property.2]
  rfl

/-- The actual physical affine slope, not an audit identity, supplies this
uniform all-parameter estimate in both test/train orientations. -/
theorem directionalAudit_bound (test train : Param) :
    0 ≤ directionalAudit test train ∧
      directionalAudit test train ≤
        (32 / (3 * D4Likelihood.M ^ 2)) * ((test : ℝ) - (train : ℝ)) ^ 2 := by
  simp only [directionalAudit_return]
  have h := D4Likelihood.Bernoulli.delta_quadratic_bound
    (fitAt test) (fitAt train) (actual_fit_global test).1 (actual_fit_global train).1
  have hs : fitAt test - fitAt train = ((test : ℝ) - (train : ℝ)) / D4Likelihood.M :=
    D4Likelihood.probability_slope test train test.property.1 test.property.2
      train.property.1 train.property.2
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [hs, div_pow]
  field_simp [D4Likelihood.mass_positive.ne']

def forwardAudit (a : Param) (q : Ratio) (n : ℕ) : ℝ :=
  directionalAudit (pathParameter a q (n+1)) (pathParameter a q n)

def reverseAudit (a : Param) (q : Ratio) (n : ℕ) : ℝ :=
  directionalAudit (pathParameter a q n) (pathParameter a q (n+1))

/-- Declared independently of logLikelihoodAt, fitAt or directionalAudit. -/
def auditMajorant (a : Param) (q : Ratio) (n : ℕ) : ℝ :=
  (32 / (3 * D4Likelihood.M ^ 2)) * (a : ℝ)^2 * (1 - (q : ℝ))^2 * ((q : ℝ)^2)^n

theorem schedule_step (a : Param) (q : Ratio) (n : ℕ) :
    schedule a q n - schedule a q (n+1) =
      (a : ℝ) * (1-(q : ℝ)) * (q : ℝ)^n := by
  simp only [schedule, pow_succ]
  ring

theorem schedule_step_square (a : Param) (q : Ratio) (n : ℕ) :
    (schedule a q n - schedule a q (n+1))^2 =
      (a : ℝ)^2 * (1-(q : ℝ))^2 * ((q : ℝ)^2)^n := by
  rw [schedule_step, mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]

theorem auditMajorant_nonneg (a : Param) (q : Ratio) (n : ℕ) :
    0 ≤ auditMajorant a q n := by
  unfold auditMajorant
  positivity

theorem auditMajorant_summable (a : Param) (q : Ratio) :
    Summable (auditMajorant a q) := by
  have hq2 : (q : ℝ)^2 < 1 := by
    have hp : 0 < (1-(q : ℝ)) * (1+(q : ℝ)) :=
      mul_pos (sub_pos.mpr q.property.2) (by linarith [q.property.1])
    nlinarith
  exact (summable_geometric_of_lt_one (sq_nonneg (q : ℝ)) hq2).mul_left
    ((32 / (3 * D4Likelihood.M ^ 2)) * (a : ℝ)^2 * (1-(q : ℝ))^2)

theorem geometric_audit_bounds (a : Param) (q : Ratio) (n : ℕ) :
    (0 ≤ forwardAudit a q n ∧ forwardAudit a q n ≤ auditMajorant a q n) ∧
    (0 ≤ reverseAudit a q n ∧ reverseAudit a q n ≤ auditMajorant a q n) := by
  have hf := directionalAudit_bound (pathParameter a q (n+1)) (pathParameter a q n)
  have hr := directionalAudit_bound (pathParameter a q n) (pathParameter a q (n+1))
  have he : (32 / (3 * D4Likelihood.M^2)) *
      (schedule a q n - schedule a q (n+1))^2 = auditMajorant a q n := by
    rw [schedule_step_square]
    unfold auditMajorant
    ring
  refine ⟨⟨hf.1, ?_⟩, ⟨hr.1, ?_⟩⟩
  · change directionalAudit _ _ ≤ _
    apply hf.2.trans_eq
    change (32 / (3 * D4Likelihood.M^2)) *
      (schedule a q (n+1) - schedule a q n)^2 = _
    rw [sub_sq_comm, he]
  · exact hr.2.trans_eq he

theorem geometric_audits_summable (a : Param) (q : Ratio) :
    Summable (forwardAudit a q) ∧ Summable (reverseAudit a q) :=
  ⟨Summable.of_nonneg_of_le (fun n => (geometric_audit_bounds a q n).1.1)
      (fun n => (geometric_audit_bounds a q n).1.2) (auditMajorant_summable a q),
    Summable.of_nonneg_of_le (fun n => (geometric_audit_bounds a q n).2.1)
      (fun n => (geometric_audit_bounds a q n).2.2) (auditMajorant_summable a q)⟩

/-- Exact row-TV normalization for the ACTUAL full success/failure report.
No lift or stochastic tower is presumed by this process comparison. -/
def reportLaw (t : Param) (b : Bool) : ℝ := if b then fitAt t else 1-fitAt t

def reportTV (s t : Param) : ℝ :=
  (1/2 : ℝ) * ∑ b : Bool, |reportLaw s b - reportLaw t b|

theorem actual_report_law (t : Param) :
    (∀ b, 0 ≤ reportLaw t b) ∧ (∑ b : Bool, reportLaw t b) = 1 ∧
    reportLaw t true = D4Likelihood.Randomization.success
      D4Likelihood.weight (D4Likelihood.base t) D4Likelihood.selected ∧
    reportLaw t false = D4Likelihood.Randomization.failure
      D4Likelihood.weight (D4Likelihood.base t) D4Likelihood.selected := by
  have hp := D4Likelihood.Bernoulli.domain_interior (actual_fit_global t).1
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro b
    cases b
    · exact (sub_pos.mpr hp.2).le
    · exact hp.1.le
  · simp only [reportLaw, Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
    ring
  · exact (D4Likelihood.actual_failure_probability t t.property.1 t.property.2).symm

theorem reportTV_return (s t : Param) : reportTV s t = |(s : ℝ) - (t : ℝ)| / D4Likelihood.M := by
  have hs := D4Likelihood.probability_slope s t s.property.1 s.property.2 t.property.1 t.property.2
  have he : (1-fitAt s)-(1-fitAt t) = -(fitAt s-fitAt t) := by ring
  unfold reportTV
  simp only [Fintype.sum_bool, reportLaw, Bool.false_eq_true, if_false, if_true]
  rw [he, abs_neg]
  have hd : (1/2 : ℝ) * (|fitAt s-fitAt t|+|fitAt s-fitAt t|) = |fitAt s-fitAt t| := by ring
  rw [hd]
  change |D4Likelihood.p s-D4Likelihood.p t| = _
  rw [hs, abs_div, abs_of_pos D4Likelihood.mass_positive]

theorem geometric_report_endpoint (a : Param) (q : Ratio) (n : ℕ) :
    reportTV (pathParameter a q n) zero = schedule a q n / D4Likelihood.M := by
  rw [reportTV_return]
  change |schedule a q n - 0| / D4Likelihood.M = _
  rw [sub_zero, abs_of_nonneg (schedule_bounds a q n).1]

def physicalStepMajorant (a : Param) (q : Ratio) (n : ℕ) : ℝ :=
  ((a : ℝ) * (1-(q : ℝ)) * ‖(velocity, (0 : D4Endpoint.Core))‖) * (q : ℝ)^n

theorem geometric_full_payload_error (a : Param) (q : Ratio) (n : ℕ) :
    dist (nativePayload (pathParameter a q n)).1 (nativePayload zero).1 =
      schedule a q n * ‖(velocity, (0 : D4Endpoint.Core))‖ := by
  rw [finite_payload_distance]
  change |schedule a q n - 0| * _ = _
  rw [sub_zero, abs_of_nonneg (schedule_bounds a q n).1]

theorem geometric_full_payload_step (a : Param) (q : Ratio) (n : ℕ) :
    dist (nativePayload (pathParameter a q n)).1
      (nativePayload (pathParameter a q (n+1))).1 = physicalStepMajorant a q n := by
  rw [finite_payload_distance]
  change |schedule a q n - schedule a q (n+1)| * _ = _
  rw [schedule_step, abs_of_nonneg
    (mul_nonneg (mul_nonneg a.property.1 (sub_nonneg.mpr q.property.2.le))
      (pow_nonneg q.property.1.le n))]
  unfold physicalStepMajorant
  ring

theorem physicalStepMajorant_summable (a : Param) (q : Ratio) :
    Summable (physicalStepMajorant a q) :=
  (summable_geometric_of_lt_one q.property.1.le q.property.2).mul_left
    ((a : ℝ) * (1-(q : ℝ)) * ‖(velocity, (0 : D4Endpoint.Core))‖)

/-- All positive-amplitude stages are in the actual positive current domain;
the zero endpoint is a genuine relative boundary of that SAME theory. -/
def stageCurrent (a : Param) (ha : 0 < (a : ℝ)) (q : Ratio) (n : ℕ) : Current :=
  ⟨schedule a q n, mul_pos ha (pow_pos q.property.1 n), (schedule_bounds a q n).2⟩

theorem stage_current_return (a : Param) (ha : 0 < (a : ℝ)) (q : Ratio) (n : ℕ) :
    j (stageCurrent a ha q n) = completedValue (pathParameter a q n) := rfl

def halfRatio : Ratio := ⟨1/2, by constructor <;> norm_num⟩

theorem original_dyadic_member (n : ℕ) :
    pathParameter one halfRatio n = dyadicParameter n := by
  apply Subtype.ext
  change (1 : ℝ) * (1/2 : ℝ)^n = (1/2 : ℝ)^n
  exact one_mul _

end SixBirdsQGGR.Towers.OriginalD4Paths


/-! P3428 Source controls: genuine nonzero audits, constant-parent information
loss, a threshold jump on the actual convergent family, AOR witness escape on
that very parameter schedule, and nonsummable repeated actual comparisons.
No finite-prefix experiment is represented as an infinite-path proof. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsQGGR.Towers.OriginalD4Paths
open Process D4Endpoint

/-- Strictness is proved from strict log(x)<x-1, not an optimizer flag. This
is the elementary P2289 strictness argument, independent of its tower layer. -/
theorem bernoulli_strict_audit (p q : ℝ)
    (hp : D4Likelihood.Bernoulli.Interior p)
    (hq : D4Likelihood.Bernoulli.Interior q) (hne : p ≠ q) :
    0 < D4Likelihood.Bernoulli.delta p q := by
  have hp1 : 0 < 1-p := sub_pos.mpr hp.2
  have hq1 : 0 < 1-q := sub_pos.mpr hq.2
  have hrat : q/p ≠ 1 := by
    intro h
    have he : q=p := (div_eq_one_iff_eq hp.1.ne').mp h
    exact hne he.symm
  have ha := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hq.1 hp.1) hrat) hp.1
  have hb := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hq1 hp1)) hp1.le
  have hz : p*(q/p-1)+(1-p)*((1-q)/(1-p)-1)=0 := by
    field_simp [hp.1.ne', hp1.ne']
    ring
  unfold D4Likelihood.Bernoulli.delta
  rw [D4Likelihood.Bernoulli.logL_difference p q hp hq]
  linarith

theorem directionalAudit_positive {test train : Param} (hne : test ≠ train) :
    0 < directionalAudit test train := by
  rw [directionalAudit_return]
  apply bernoulli_strict_audit _ _
    (D4Likelihood.Bernoulli.domain_interior (actual_fit_global test).1)
    (D4Likelihood.Bernoulli.domain_interior (actual_fit_global train).1)
  intro he
  exact hne (probability_injective he)

theorem adjacent_parameters_ne (a : Param) (ha : 0 < (a : ℝ))
    (q : Ratio) (n : ℕ) : pathParameter a q n ≠ pathParameter a q (n+1) := by
  intro he
  have hs : schedule a q n = schedule a q (n+1) := congrArg Subtype.val he
  have hp : 0 < schedule a q n - schedule a q (n+1) := by
    rw [schedule_step]
    exact mul_pos (mul_pos ha (sub_pos.mpr q.property.2)) (pow_pos q.property.1 n)
  rw [hs, sub_self] at hp
  exact lt_irrefl 0 hp

theorem geometric_audits_positive (a : Param) (ha : 0 < (a : ℝ))
    (q : Ratio) (n : ℕ) : 0 < forwardAudit a q n ∧ 0 < reverseAudit a q n :=
  ⟨directionalAudit_positive (Ne.symm (adjacent_parameters_ne a ha q n)),
    directionalAudit_positive (adjacent_parameters_ne a ha q n)⟩

/-- Both actual native parents agree, but the complete payload differs. -/
theorem native_parent_only_completion_fails :
    ¬ ∃ f : NativeParents → NativePayload, f ∘ nativeParents = nativePayload := by
  rintro ⟨f, hf⟩
  have h0 := congrFun hf zero
  have h1 := congrFun hf one
  have he : nativePayload zero = nativePayload one := by
    calc
      nativePayload zero = f (nativeParents zero) := h0.symm
      _ = f (nativeParents one) := congrArg f (native_parents_constant one).symm
      _ = nativePayload one := h1
  exact weak_parent_control.2.2.2 (congrArg (fun x : NativePayload => fullMatrix x.1) he)

def thresholdLabel (t : Param) : ℝ := if (t : ℝ) = 0 then 0 else 1

theorem threshold_jump_on_actual_path (a : Param) (ha : 0 < (a : ℝ)) (q : Ratio) :
    (∀ n, thresholdLabel (pathParameter a q n) = 1) ∧
    thresholdLabel zero = 0 ∧
    ¬ Tendsto (fun n => thresholdLabel (pathParameter a q n)) atTop
      (𝓝 (thresholdLabel zero)) := by
  have hs (n : ℕ) : thresholdLabel (pathParameter a q n) = 1 := by
    change (if schedule a q n = 0 then (0 : ℝ) else 1) = 1
    exact if_neg (ne_of_gt (mul_pos ha (pow_pos q.property.1 n)))
  have hzero : thresholdLabel zero = 0 := if_pos rfl
  refine ⟨hs, hzero, ?_⟩
  intro h
  have hc : Tendsto (fun n => thresholdLabel (pathParameter a q n)) atTop (𝓝 (1 : ℝ)) := by
    have he : (fun n => thresholdLabel (pathParameter a q n)) = fun _ : ℕ => (1 : ℝ) :=
      funext hs
    rw [he]
    exact tendsto_const_nhds
  have he := tendsto_nhds_unique hc h
  rw [hzero] at he
  exact one_ne_zero he

def escapeRelation (x w : ℝ) : Prop := x*w=1
def escapeWitness (a : Param) (q : Ratio) (n : ℕ) : ℝ := 1 / schedule a q n

theorem escape_closed : IsClosed {p : ℝ × ℝ | escapeRelation p.1 p.2} :=
  isClosed_eq (continuous_fst.mul continuous_snd) continuous_const

/-- Same convergent controls as the positive construction, but a noncompact
witness family with NO accepted zero-endpoint witness. Parameter convergence
and closed validity alone therefore do not suffice. -/
theorem escape_on_actual_schedule (a : Param) (ha : 0 < (a : ℝ)) (q : Ratio) :
    Tendsto (schedule a q) atTop (𝓝 0) ∧
    (∀ n, escapeRelation (schedule a q n) (escapeWitness a q n)) ∧
    ¬ ∃ w : ℝ, escapeRelation 0 w := by
  refine ⟨schedule_tendsto a q, ?_, ?_⟩
  · intro n
    unfold escapeRelation escapeWitness
    exact mul_one_div_cancel (ne_of_gt (mul_pos ha (pow_pos q.property.1 n)))
  · rintro ⟨w, hw⟩
    change (0 : ℝ)*w=1 at hw
    exact zero_ne_one (by simpa only [zero_mul] using hw)

/-- No single compact real witness pool can supply even alternative witnesses
for every stage of this same schedule. This is the concrete AOR escape, not
merely the observation that our displayed witness formula grows. -/
theorem no_compact_escape_pool (a : Param) (q : Ratio) (K : Set ℝ)
    (hK : IsCompact K) :
    ¬ ∀ n, ∃ w ∈ K, escapeRelation (schedule a q n) w := by
  intro hstage
  letI : CompactSpace {w : ℝ // w ∈ K} := isCompact_iff_compactSpace.mp hK
  have hv : IsClosed {p : ℝ × {w : ℝ // w ∈ K} | escapeRelation p.1 p.2.val} :=
    isClosed_eq (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)) continuous_const
  have hc := isClosedMap_fst_of_compactSpace _ hv
  have hm : ∀ᶠ n in atTop, schedule a q n ∈
      Prod.fst '' {p : ℝ × {w : ℝ // w ∈ K} | escapeRelation p.1 p.2.val} := by
    exact Eventually.of_forall (fun n => by
      obtain ⟨w, hw, hr⟩ := hstage n
      exact ⟨(schedule a q n, ⟨w,hw⟩), hr, rfl⟩)
  obtain ⟨⟨x,w⟩, hw, hx⟩ := hc.mem_of_tendsto (schedule_tendsto a q) hm
  change escapeRelation x w.val at hw
  change x = 0 at hx
  rw [hx] at hw
  change (0 : ℝ)*w.val=1 at hw
  exact zero_ne_one (by simpa only [zero_mul] using hw)

/-- Repeating a comparison between TWO actual lawful populations supplies
nonnegative audits at every stage but no summable series. This control makes
no claim that its repeated comparison is a convergent path. -/
def repeatedActualAudit (_ : ℕ) : ℝ := directionalAudit one zero

theorem repeated_actual_audit_not_summable :
    (∀ n, 0 < repeatedActualAudit n) ∧ ¬ Summable repeatedActualAudit := by
  have hne : (one : Param) ≠ zero := by
    intro he
    have hv : (1 : ℝ) = 0 := congrArg Subtype.val he
    exact one_ne_zero hv
  have hp : 0 < directionalAudit one zero := directionalAudit_positive hne
  refine ⟨fun _ => hp, ?_⟩
  intro hsum
  have hc : Tendsto repeatedActualAudit atTop (𝓝 (directionalAudit one zero)) :=
    tendsto_const_nhds
  have he := tendsto_nhds_unique hc hsum.tendsto_atTop_zero
  exact (ne_of_gt hp) he

/-- Concrete returned family, with every conjunct derived above from actual
source preparations. No desired endpoint/audit field is an input. -/
theorem constructed_original_path (a : Param) (ha : 0 < (a : ℝ)) (q : Ratio) :
    Tendsto (fun n => nativePayload (pathParameter a q n)) atTop
      (𝓝 (nativePayload zero)) ∧
    nativePayload zero ∈ acceptedNative ∧
    IsCompact acceptedNative ∧ IsClosed nativeValidity ∧
    fullMatrix (nativePayload zero).1 = WitnessModel.coherent ∧
    (∀ n, (0 < forwardAudit a q n ∧ forwardAudit a q n ≤ auditMajorant a q n) ∧
      (0 < reverseAudit a q n ∧ reverseAudit a q n ≤ auditMajorant a q n)) ∧
    Summable (auditMajorant a q) ∧
    Summable (forwardAudit a q) ∧ Summable (reverseAudit a q) := by
  have he := geometric_native_endpoint a q
  have hs := geometric_audits_summable a q
  refine ⟨he.1, he.2.1, accepted_native_compact, native_validity_closed,
    he.2.2.1, ?_, auditMajorant_summable a q, hs.1, hs.2⟩
  intro n
  have hp := geometric_audits_positive a ha q n
  have hb := geometric_audit_bounds a q n
  exact ⟨⟨hp.1,hb.1.2⟩,⟨hp.2,hb.2.2⟩⟩

end SixBirdsQGGR.Towers.OriginalD4Paths
