import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.QFTHilbertReturn
import SixBirdsQGGR.Mediation.DeclaredQuantumMediator
import SixBirdsQGGR.Mediation.Stage0DilationInstances
import SixBirdsQGGR.Mediation.NewtonCartanSourceDictionary

/-! P6060 SOURCE ONLY / UNCOMPILED / UNACCEPTED.
Original D2.DILATION F1, not ADAPTERS. A target-independent occupation
representation of every finite native mediator, its original local word,
and its actual code-defined fragment/access/future/task/time convention.
The physical decoder acts on the MEDIATOR ALONE, with a full complement
(reject (M := M)) kept in the instrument. Every maintained preparation and evolved
state has zero (reject (M := M)); no postselection is assumed.
No physical/spacetime-local fragment factorization on the entire Fock
complement is inferred. G's classicality is not full-M classicality.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function
open scoped Classical BigOperators Matrix Kronecker ComplexOrder InnerProductSpace
namespace SixBirdsQGGR.Mediation.OriginalNCQFTApplicability
open ProcessEmbedding FixedMediatorWords Tier3AdmissionAdapter FullTier3RecordTransport
open SixBirdsQGGR.Continuum C2KerrNativeCellQuantum

section QFTFamily
variable {M Code : Type} [Fintype M] [DecidableEq M]

/-- Fixed before any branch table, preparation, alphabet or Convention. -/
def placement (m : M) : QFTHilbertReturn.Occupation :=
  ((Fintype.equivFin M m).val,0)

theorem placement_injective : Injective (placement (M := M)) := by
  intro a b h
  apply (Fintype.equivFin M).injective
  apply Fin.ext
  exact congrArg Prod.fst h

abbrev MediatorField := lp (fun _ : QFTHilbertReturn.Occupation => ℂ) 2
abbrev JointField := QFTHilbertReturn.H Path

def mediatorColumn (m : M) : MediatorField := lp.single 2 (placement m) 1

theorem mediatorColumn_orthonormal : Orthonormal ℂ (mediatorColumn (M := M)) := by
  rw [orthonormal_iff_ite]
  intro a b
  by_cases h : a=b
  · subst b
    simp (config := {congrConsts := false}) [mediatorColumn,lp.inner_single_left,lp.single_apply]
  · have hp : placement a ≠ placement b := fun he => h (placement_injective he)
    simp (config := {congrConsts := false}) [mediatorColumn,lp.inner_single_left,lp.single_apply,hp,hp.symm,h]

def mediatorCode : EuclideanSpace ℂ M →ₗᵢ[ℂ] MediatorField :=
  C2CommonHilbert.synthesisIsometry mediatorColumn mediatorColumn_orthonormal

def jointCode : EuclideanSpace ℂ (Whole M) →ₗᵢ[ℂ] JointField :=
  QFTHilbertReturn.J placement placement_injective

def fieldLetter (A : NativeAlphabet Code M) (c : Code) : JointField →L[ℂ] JointField :=
  QFTHilbertReturn.extend jointCode (globalOperation A c)

def fieldWord (A : NativeAlphabet Code M) (w : List Code) : JointField →L[ℂ] JointField :=
  w.foldr (fun c U => U.comp (fieldLetter A c)) 1

theorem fieldWord_return (A : NativeAlphabet Code M) (w : List Code) :
    fieldWord A w = QFTHilbertReturn.extend jointCode (circuit A w) := by
  induction w with
  | nil => exact (QFTHilbertReturn.extend_one jointCode).symm
  | cons c w ih =>
    change (fieldWord A w).comp (fieldLetter A c) =
      QFTHilbertReturn.extend jointCode (circuit A w * globalOperation A c)
    rw [ih]
    exact QFTHilbertReturn.extend_mul jointCode _ _

theorem actual_fieldWord_unitary (A : NativeAlphabet Code M) (w : List Code) :
    (fieldWord A w).adjoint.comp (fieldWord A w) = 1 ∧
      (fieldWord A w).comp (fieldWord A w).adjoint = 1 := by
  simp (config := {congrConsts := false}) only [fieldWord_return]
  exact QFTHilbertReturn.extend_unitary jointCode _ (circuit_valid A w)

/-- Every original joint input, not just fixed-path record preparations,
has the SAME actual full-field state after the chronological word. This
includes every initially separable AB/product mediator preparation. -/
theorem actual_joint_density_return (A : NativeAlphabet Code M) (w : List Code)
    (τ : Density (Whole M)) :
    ((fieldWord A w).comp (FiniteOperator.lift jointCode τ.matrix)).comp (fieldWord A w).adjoint =
      FiniteOperator.lift jointCode (nativeState A w τ).matrix := by
  simp (config := {congrConsts := false}) only [fieldWord_return]
  rw [QFTHilbertReturn.density_update]
  rfl

theorem actual_joint_born_return (A : NativeAlphabet Code M) (w : List Code)
    (τ : Density (Whole M)) (E : CMatrix (Whole M) (Whole M)) :
    FiniteOperator.readout jointCode (FiniteOperator.lift jointCode E) (nativeState A w τ).matrix =
      Matrix.trace (E*(nativeState A w τ).matrix) :=
  FiniteOperator.readout_return jointCode E _

/-- Generic-M actual full-space spectator return, including copy dim16. -/
theorem AG_coordinate (T : CMatrix (Qubit × M) (Qubit × M)) (ψ : JointField)
    (a b : Qubit) (m : M) :
    QFTHilbertReturn.extend jointCode
      (((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix agLayout agLayout) ψ ((a,b),placement m) =
      ∑ j : Qubit × M, T (a,m) j * ψ ((j.1,b),placement j.2) := by
  change QFTHilbertReturn.operation placement placement_injective _ ψ _ = _
  rw [QFTHilbertReturn.operation_code_coordinate placement placement_injective _ ψ ((a,b),m)]
  fin_cases b <;> simp (config := {congrConsts := false}) [Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply,agLayout]

theorem BG_coordinate (T : CMatrix (Qubit × M) (Qubit × M)) (ψ : JointField)
    (a b : Qubit) (m : M) :
    QFTHilbertReturn.extend jointCode
      (((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix bgLayout bgLayout) ψ ((a,b),placement m) =
      ∑ j : Qubit × M, T (b,m) j * ψ ((a,j.1),placement j.2) := by
  change QFTHilbertReturn.operation placement placement_injective _ ψ _ = _
  rw [QFTHilbertReturn.operation_code_coordinate placement placement_injective _ ψ ((a,b),m)]
  fin_cases a <;> simp (config := {congrConsts := false}) [Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply,bgLayout]

theorem complement_coordinate (T : CMatrix (Whole M) (Whole M)) (ψ : JointField)
    (x : Path) (n : QFTHilbertReturn.Occupation) (hn : n ∉ Set.range (placement (M := M))) :
    QFTHilbertReturn.extend jointCode T ψ (x,n) = ψ (x,n) :=
  QFTHilbertReturn.operation_outside placement placement_injective T ψ x n hn

/-- The two decoder outcomes have different output spaces: the original
finite mediator and the entire ambient (reject (M := M)). This is a genuine bounded
instrument on mediatorField, before any Convention or state is chosen. -/
def decode : MediatorField →L[ℂ] EuclideanSpace ℂ M := (mediatorCode (M := M)).toContinuousLinearMap.adjoint
def reject : MediatorField →L[ℂ] MediatorField := QFTHilbertReturn.complement (mediatorCode (M := M))

theorem decoder_complete :
    (decode (M := M)).adjoint.comp (decode (M := M)) + (reject (M := M)).adjoint.comp (reject (M := M)) = 1 := by
  have hc : (mediatorCode (M := M)).toContinuousLinearMap.comp (mediatorCode (M := M)).toContinuousLinearMap.adjoint =
      FiniteOperator.code (mediatorCode (M := M)) := by
    ext v
    simp (config := {congrConsts := false}) [FiniteOperator.code,FiniteOperator.lift,
      FiniteOperator.matrixOperator]
  change (mediatorCode (M := M)).toContinuousLinearMap.adjoint.adjoint.comp
    (mediatorCode (M := M)).toContinuousLinearMap.adjoint +
      (QFTHilbertReturn.complement (mediatorCode (M := M))).adjoint.comp
        (QFTHilbertReturn.complement (mediatorCode (M := M))) = 1
  rw [ContinuousLinearMap.adjoint_adjoint,hc,QFTHilbertReturn.complement_adjoint,
    QFTHilbertReturn.complement_square]
  change FiniteOperator.code (mediatorCode (M := M)) + (1-FiniteOperator.code (mediatorCode (M := M))) = 1
  abel

theorem decode_code (v : EuclideanSpace ℂ M) : (decode (M := M)) ((mediatorCode (M := M)) v) = v :=
  congrArg (fun T : EuclideanSpace ℂ M →L[ℂ] EuclideanSpace ℂ M => T v)
    (FiniteOperator.adjoint_left_inverse (mediatorCode (M := M)))

theorem reject_code (v : EuclideanSpace ℂ M) : (reject (M := M)) ((mediatorCode (M := M)) v) = 0 :=
  FiniteOperator.complement_zero_on_code (mediatorCode (M := M)) v

/-- Actual post-decoder finite density, computed from the full operator. -/
def decodedMatrix (R : MediatorField →L[ℂ] MediatorField) : CMatrix M M :=
  Matrix.toEuclideanLin.symm ((((decode (M := M)).comp R).comp (decode (M := M)).adjoint).toLinearMap)

theorem decoded_lift (X : CMatrix M M) : (decodedMatrix (M := M)) (FiniteOperator.lift (mediatorCode (M := M)) X) = X := by
  have h : ((decode (M := M)).comp (FiniteOperator.lift (mediatorCode (M := M)) X)).comp (decode (M := M)).adjoint =
      FiniteOperator.matrixOperator X := by
    rw [show (decode (M := M)).adjoint = (mediatorCode (M := M)).toContinuousLinearMap by
      simp (config := {congrConsts := false}) only [decode,ContinuousLinearMap.adjoint_adjoint]]
    apply ContinuousLinearMap.ext
    intro v
    change (decode (M := M)) ((mediatorCode (M := M)) (FiniteOperator.matrixOperator X ((decode (M := M)) ((mediatorCode (M := M)) v)))) = _
    rw [decode_code,decode_code]
  rw [decodedMatrix,h]
  exact Matrix.toEuclideanLin.symm_apply_apply X

theorem decoded_operator (R : MediatorField →L[ℂ] MediatorField) :
    FiniteOperator.matrixOperator ((decodedMatrix (M := M)) R) = ((decode (M := M)).comp R).comp (decode (M := M)).adjoint := by
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun T : EuclideanSpace ℂ M →ₗ[ℂ] EuclideanSpace ℂ M => T v)
    (Matrix.toEuclideanLin.apply_symm_apply ((((decode (M := M)).comp R).comp (decode (M := M)).adjoint).toLinearMap))

theorem decoded_positive (R : MediatorField →L[ℂ] MediatorField) (hR : R.IsPositive) :
    ((decodedMatrix (M := M)) R).PosSemidef := by
  have hp : (FiniteOperator.matrixOperator ((decodedMatrix (M := M)) R)).IsPositive := by
    rw [decoded_operator]
    exact hR.conj_adjoint (decode (M := M))
  change (Matrix.toEuclideanLin ((decodedMatrix (M := M)) R)).IsPositive at hp
  exact Matrix.isPositive_toEuclideanLin_iff.mp hp

/-- Exact extension of the unchanged P6048 gravitational observation to
every maintained finite M: it is a scalar FULL-field effect, not a test of
quantum-matter classicality or of the code projector. -/
theorem gravity_observation_return (σ : Density M) (q : ℝ) :
    FiniteOperator.readout (mediatorCode (M := M)) ((q : ℂ) • (1 : MediatorField →L[ℂ] MediatorField)) σ.matrix =
      (q : ℂ) := by
  have hs : FiniteOperator.readout (mediatorCode (M := M)) ((q : ℂ) • (1 : MediatorField →L[ℂ] MediatorField)) σ.matrix =
      (q : ℂ) * FiniteOperator.readout (mediatorCode (M := M)) 1 σ.matrix := by
    simp (config := {congrConsts := false}) only [FiniteOperator.readout,ContinuousLinearMap.smul_apply,
      inner_smul_right,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs,QFTHilbertReturn.readout_identity,σ.trace_one,mul_one]

def branchField (U : Path → CMatrix M M) (σ : Density M) (x : Path) :
    MediatorField →L[ℂ] MediatorField :=
  ((QFTHilbertReturn.extend (mediatorCode (M := M)) (U x)).comp
    (FiniteOperator.lift (mediatorCode (M := M)) σ.matrix)).comp
      (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x)).adjoint

theorem branch_density_return (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (σ : Density M) (x : Path) : branchField U σ x =
      FiniteOperator.lift (mediatorCode (M := M)) (stage0Conditional U hU σ x).matrix :=
  QFTHilbertReturn.density_update (mediatorCode (M := M)) (U x) σ.matrix

theorem decode_branch (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (σ : Density M) (x : Path) :
    (decodedMatrix (M := M)) (branchField U σ x) = (stage0Conditional U hU σ x).matrix := by
  rw [branch_density_return U hU,decoded_lift]

theorem reject_evolved_vector (U : Path → CMatrix M M) (v : EuclideanSpace ℂ M) (x : Path) :
    (reject (M := M)) (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) v)) = 0 := by
  rw [QFTHilbertReturn.extend_intertwines,reject_code]

theorem reject_branch_density (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (σ : Density M) (x : Path) :
    ((reject (M := M)).comp (branchField U σ x)).comp (reject (M := M)).adjoint = 0 := by
  rw [branch_density_return U hU]
  change ((QFTHilbertReturn.complement (mediatorCode (M := M))).comp
    (FiniteOperator.lift (mediatorCode (M := M)) _)).comp _ = 0
  rw [QFTHilbertReturn.complement_lift]
  simp (config := {congrConsts := false})

/-- Actual full-field extension of each original finite future channel.
Its (reject (M := M)) sector stays on the same field, with no postselected success.
The channel is fixed by C before any state/readout/classification. -/
def futureKraus (C : KrausChannel M) (a : Option (Fin C.count)) :
    MediatorField →L[ℂ] MediatorField :=
  match a with
  | none => (reject (M := M))
  | some i => FiniteOperator.lift (mediatorCode (M := M)) (C.operator i)

theorem futureKraus_complete (C : KrausChannel M) :
    (∑ a, (futureKraus C a).adjoint.comp (futureKraus C a)) = 1 := by
  rw [Fintype.sum_option]
  simp (config := {congrConsts := false}) only [futureKraus,FiniteOperator.lift_adjoint,
    FiniteOperator.lift_mul]
  rw [←FiniteOperator.lift_sum,C.complete]
  change (reject (M := M)).adjoint.comp (reject (M := M)) + FiniteOperator.code (mediatorCode (M := M)) = 1
  change (QFTHilbertReturn.complement (mediatorCode (M := M))).adjoint.comp
    (QFTHilbertReturn.complement (mediatorCode (M := M))) + FiniteOperator.code (mediatorCode (M := M)) = 1
  rw [QFTHilbertReturn.complement_adjoint,QFTHilbertReturn.complement_square]
  change (1-FiniteOperator.code (mediatorCode (M := M)))+FiniteOperator.code (mediatorCode (M := M)) = 1
  abel

def fieldFuture (C : KrausChannel M) (R : MediatorField →L[ℂ] MediatorField) :
    MediatorField →L[ℂ] MediatorField :=
  ∑ a, ((futureKraus C a).comp R).comp (futureKraus C a).adjoint

theorem fieldFuture_positive (C : KrausChannel M)
    (R : MediatorField →L[ℂ] MediatorField) (hR : R.IsPositive) : (fieldFuture C R).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ (fun a _ => hR.conj_adjoint (futureKraus C a))

theorem fieldFuture_lift (C : KrausChannel M) (X : CMatrix M M) :
    fieldFuture C (FiniteOperator.lift (mediatorCode (M := M)) X) =
      FiniteOperator.lift (mediatorCode (M := M)) (krausMap C.operator X) := by
  rw [fieldFuture,Fintype.sum_option]
  have hr : ((reject (M := M)).comp (FiniteOperator.lift (mediatorCode (M := M)) X)).comp (reject (M := M)).adjoint = 0 := by
    change ((QFTHilbertReturn.complement (mediatorCode (M := M))).comp
      (FiniteOperator.lift (mediatorCode (M := M)) X)).comp _ = 0
    rw [QFTHilbertReturn.complement_lift]
    simp (config := {congrConsts := false})
  simp (config := {congrConsts := false}) only [futureKraus,FiniteOperator.lift_adjoint,
    FiniteOperator.lift_mul,hr,zero_add]
  rw [krausMap,FiniteOperator.lift_sum]

theorem reject_after_future (C : KrausChannel M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (σ : Density M) (x : Path) :
    ((reject (M := M)).comp (fieldFuture C (branchField U σ x))).comp (reject (M := M)).adjoint = 0 := by
  rw [branch_density_return U hU,fieldFuture_lift]
  change ((QFTHilbertReturn.complement (mediatorCode (M := M))).comp
    (FiniteOperator.lift (mediatorCode (M := M)) _)).comp _ = 0
  rw [QFTHilbertReturn.complement_lift]
  simp (config := {congrConsts := false})

/-- The native fixed-path preparation is NOT a selected outcome: its path
label is an input. This source packing and the next theorem earn the link
from the full AG/BG word to mediator-only branchField. -/
def pathPack (x : Path) (v : EuclideanSpace ℂ M) : EuclideanSpace ℂ (Whole M) :=
  WithLp.toLp 2 (fun j => if j.1=x then v j.2 else 0)

theorem controlled_pathPack (U : Path → CMatrix M M) (x : Path) (v : EuclideanSpace ℂ M) :
    FiniteOperator.matrixOperator (ControlledSchur.controlled U) (pathPack x v) =
      pathPack x (FiniteOperator.matrixOperator (U x) v) := by
  ext j
  by_cases hj : j.1=x
  · simp (config := {congrConsts := false}) [FiniteOperator.matrixOperator,Matrix.toEuclideanLin_apply,
      Matrix.mulVec,dotProduct,Fintype.sum_prod_type,ControlledSchur.controlled,pathPack,hj,
      ite_mul,mul_ite]
  · simp (config := {congrConsts := false}) [FiniteOperator.matrixOperator,Matrix.toEuclideanLin_apply,
      Matrix.mulVec,dotProduct,Fintype.sum_prod_type,ControlledSchur.controlled,pathPack,hj,
      ite_mul,mul_ite]

theorem actual_word_branch_return (A : NativeAlphabet Code M) (w : List Code)
    (U : Path → CMatrix M M) (hc : circuit A w = ControlledSchur.controlled U)
    (x : Path) (v : EuclideanSpace ℂ M) :
    fieldWord A w (jointCode (pathPack x v)) =
      jointCode (pathPack x (FiniteOperator.matrixOperator (U x) v)) := by
  rw [fieldWord_return,hc,QFTHilbertReturn.extend_intertwines,controlled_pathPack]

/-- Same physical finite ensemble for EVERY original mixed mediator
preparation, tied to the actual full AG/BG word and mediator-only decoder.
This is the finite-ensemble reduction actually consumed; no infinite
partial-trace API or favorable pure-preparation assumption is required. -/
theorem every_mixed_branch_application (A : NativeAlphabet Code M) (w : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hc : circuit A w = ControlledSchur.controlled U) (σ : Density M) (x : Path) :
    ∃ (N : ℕ) (v : Fin N → EuclideanSpace ℂ M),
      σ.matrix = ∑ k, Matrix.vecMulVec (v k) (star (v k)) ∧
      (∑ k, ‖(mediatorCode (M := M)) (v k)‖^2) = 1 ∧
      branchField U σ x = ∑ k, InnerProductSpace.rankOne ℂ
        (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) (v k)))
        (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) (v k))) ∧
      (∀ k, fieldWord A w (jointCode (pathPack x (v k))) =
        jointCode (pathPack x (FiniteOperator.matrixOperator (U x) (v k)))) ∧
      (∀ k, (reject (M := M)) (QFTHilbertReturn.extend (mediatorCode (M := M)) (U x) ((mediatorCode (M := M)) (v k))) = 0) := by
  obtain ⟨N,v,hσ,hfield,hmass,hborn⟩ := QFTHilbertReturn.finite_ensemble_return (mediatorCode (M := M)) σ
  refine ⟨N,v,hσ,hmass,?_,fun k => actual_word_branch_return A w U hc x (v k),
    fun k => reject_evolved_vector U (v k) x⟩
  rw [branch_density_return U hU]
  change FiniteOperator.lift (mediatorCode (M := M)) (U x * σ.matrix * (U x)ᴴ) = _
  rw [hσ,Finset.mul_sum,Finset.sum_mul,FiniteOperator.lift_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp (config := {congrConsts := false}) only [QFTHilbertReturn.outer_conjugation,
    QFTHilbertReturn.lift_outer,QFTHilbertReturn.extend_intertwines]

section Conventions
variable {K : Type} [Fintype K] [DecidableEq K]
  {F : K → Type} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
  {O : Type} [Fintype O]

/-- Actual finite decoder, original future, literal source subset layout,
original access Kraus channel and original POVM, in that order. Reject stays
in the instrument above and has zero weight on this maintained family. -/
def physicalObservations (C : Convention M F O) (U : Path → CMatrix M M) (σ : Density M)
    (n : ℕ) : Observations F := fun s x =>
  accessMatrix (C.readouts n s)
    ((decodedMatrix (M := M)) (fieldFuture (C.future n) (branchField U σ x)))

theorem physical_observations_positive (C : Convention M F O)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (σ : Density M)
    (n : ℕ) (s : Finset K) (x : Path) : (physicalObservations C U σ n s x).PosSemidef := by
  have hb : (branchField U σ x).IsPositive := by
    rw [branch_density_return U hU]
    exact FiniteOperator.lift_positive (mediatorCode (M := M)) _ (stage0Conditional U hU σ x).positive
  have hd := decoded_positive (M := M) _ (fieldFuture_positive (C.future n) _ hb)
  exact krausMap_positive (C.readouts n s).access _
    (partialTraceRight_positive _ (hd.submatrix (C.readouts n s).layout.symm))

theorem physical_observations_return (C : Convention M F O)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (σ : Density M) :
    physicalObservations C U σ =
      observations C.readouts C.future (fun x => (stage0Conditional U hU σ x).matrix) := by
  funext n s x
  change accessMatrix (C.readouts n s)
      ((decodedMatrix (M := M)) (fieldFuture (C.future n) (branchField U σ x))) =
    accessMatrix (C.readouts n s)
      (krausMap (C.future n).operator (stage0Conditional U hU σ x).matrix)
  rw [branch_density_return U hU,fieldFuture_lift,decoded_lift]

theorem physical_probability_return (C : Convention M F O)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (σ : Density M)
    (n : ℕ) (s : Finset K) (x : Path) (o : O) :
    (Matrix.trace (C.effect n s o * physicalObservations C U σ n s x)).re =
      Classification.born ((C.readouts n s).accessState
        ((C.future n).apply (stage0Conditional U hU σ x))) (C.effect n s o) := by
  simp (config := {congrConsts := false}) only [physicalObservations,
    branch_density_return U hU,fieldFuture_lift,decoded_lift]
  rfl

/-- This is an application-composition lemma, not an input model record.
The actual maintained instances below supply hc from accepted proofs. -/
theorem source_application (A : NativeAlphabet Code M) (w : List Code)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hc : circuit A w = ControlledSchur.controlled U) (C : Convention M F O) :
    Returns A w U hU C ∧
    (∀ (x : Path) (v : EuclideanSpace ℂ M), fieldWord A w (jointCode (pathPack x v)) =
      jointCode (pathPack x (FiniteOperator.matrixOperator (U x) v))) ∧
    (∀ σ : Density M, physicalObservations C U σ =
      observations C.readouts C.future (nativeBlocks A w σ)) := by
  let R := returns_of_circuit A w U hU C hc
  refine ⟨R,actual_word_branch_return A w U hc,?_⟩
  intro σ
  rw [physical_observations_return C U hU σ,R.observations σ]

/-- Universal maintained finite-Hilbert controlled family, with the existing
accepted synthesis imported ONCE. This is not a new synthesis theorem.
All conventions/preparations follow the same earned physical field map. -/
theorem every_declared_finite_model (hM : 2 ≤ Fintype.card M)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) :
    ∃ w : List (DeclaredQuantumMediator.Code M),
      ScheduledAdmission DeclaredQuantumMediator.alphabet w w.toFinset
        DeclaredQuantumMediator.declaredQuantumPermitted ∧
      (∀ {K' : Type} [Fintype K'] [DecidableEq K']
        {F' : K' → Type} [∀ k, Fintype (F' k)] [∀ k, DecidableEq (F' k)]
        {O' : Type} [Fintype O'] (C : Convention M F' O'),
        Returns DeclaredQuantumMediator.alphabet w U hU C ∧
        (∀ (x : Path) (v : EuclideanSpace ℂ M),
          fieldWord DeclaredQuantumMediator.alphabet w (jointCode (pathPack x v)) =
            jointCode (pathPack x (FiniteOperator.matrixOperator (U x) v))) ∧
        ∀ σ : Density M, physicalObservations C U σ =
          observations C.readouts C.future (nativeBlocks DeclaredQuantumMediator.alphabet w σ)) := by
  obtain ⟨w,hw,hR⟩ := DeclaredQuantumMediator.exists_declared_schedule hM U hU
  refine ⟨w,hw,?_⟩
  intro K' _ _ F' _ _ O' _ C
  let R := hR C
  refine ⟨R,actual_word_branch_return _ w U R.operator,?_⟩
  intro σ
  rw [physical_observations_return C U hU σ,R.observations σ]

/-- Retain the accepted same-M residual-I branch, including singleton M.
The infinitely many unused occupations are never borrowed as a mediator. -/
theorem residual_one_actual_application (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (hr : SingletonCarrierCriterion.residual U = 1)
    (C : Convention M F O) :
    let w := DeclaredQuantumMediator.schedule (SingletonCarrierCriterion.twoAlphabet U hU)
      SingletonCarrierCriterion.twoSchedule
    Returns DeclaredQuantumMediator.alphabet w U hU C ∧
    (∀ (x : Path) (v : EuclideanSpace ℂ M),
      fieldWord DeclaredQuantumMediator.alphabet w (jointCode (pathPack x v)) =
        jointCode (pathPack x (FiniteOperator.matrixOperator (U x) v))) ∧
    ∀ σ : Density M, physicalObservations C U σ =
      observations C.readouts C.future (nativeBlocks DeclaredQuantumMediator.alphabet w σ) := by
  dsimp only
  let R := (DeclaredQuantumMediator.residual_one_declared_schedule U hU hr).2 C
  refine ⟨R,actual_word_branch_return _ _ U R.operator,?_⟩
  intro σ
  rw [physical_observations_return C U hU σ,R.observations σ]
end Conventions
end QFTFamily

/-! Concrete original dim16 two-copy family and ALL its original subsets.
These use its original two-opcode schedule, without re-synthesis. -/
namespace Copy
open Stage0DilationInstances.Copy

theorem actual_copy_application (times : Finset ℕ) :
    Returns ConcreteTier3Records.alphabet ConcreteTier3Records.schedule
      P2606.branchOperator copyBranch_valid (copyConvention times) ∧
    (∀ (x : Path) (v : EuclideanSpace ℂ M),
      fieldWord ConcreteTier3Records.alphabet ConcreteTier3Records.schedule
        (jointCode (pathPack x v)) =
          jointCode (pathPack x (FiniteOperator.matrixOperator (P2606.branchOperator x) v))) ∧
    ∀ σ : Density M,
      physicalObservations (copyConvention times) P2606.branchOperator σ =
        observations (copyConvention times).readouts (copyConvention times).future
          (nativeBlocks ConcreteTier3Records.alphabet ConcreteTier3Records.schedule σ) := by
  let R := copy_returns times
  refine ⟨R,?_,?_⟩
  · intro x v
    rw [fieldWord_return,copy_circuit_dictionary,
      QFTHilbertReturn.extend_intertwines,controlled_pathPack]
  · intro σ
    exact (physical_observations_return (copyConvention times) P2606.branchOperator
      copyBranch_valid σ).trans (R.observations σ).symm

theorem actual_blank_copy_loss_zero (times : Finset ℕ) (n : ℕ) (s : Finset (Fin 2))
    (hs : s ∈ (copyConvention times).eligible) :
    (copyConvention times).loss n s
      (physicalObservations (copyConvention times) P2606.branchOperator P2606.environment n s) = 0 := by
  rw [physical_observations_return _ _ copyBranch_valid]
  exact copy_stage0_loss_zero times n s hs

theorem actual_blank_copy_redundancy_two (times : Finset ℕ) (n : ℕ) :
    redundancy (copyConvention times).eligible
      (Recoverable ((copyConvention times).loss n)
        (physicalObservations (copyConvention times) P2606.branchOperator P2606.environment n)
        (copyConvention times).tolerance) = 2 := by
  rw [physical_observations_return _ _ copyBranch_valid]
  exact copy_stage0_redundancy_two times n

theorem actual_copy_identity_persistence (times : Finset ℕ) :
    ScorePersists (copyConvention times).readouts (copyConvention times).future
      (copyConvention times).loss (copyConvention times).eligible
      (copyConvention times).domain (copyConvention times).times := copy_score_persistence times
end Copy

/-! NC has its own finite classical operational source, not a quantum-field
theory renamed NC. Reuse the unchanged P6048/P5965 dictionary verbatim. -/
section NC
variable {G K : Type} [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]
  {F : K → Type} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
  {O : Type} [Fintype O]

/-- Actual NC fragment data, fixed BEFORE outputs are evaluated. A finite
classical geometry label may be bijectively split into classical attributes.
Effects are every normalized nonnegative classical response table. Access
and future are identity, as required by this fixed-connection family; they
are constructed below, not arbitrary Hilbert channels called classical.
Loss/eligibility/time/domain retain the original external task conventions. -/
structure NCReadouts (G K : Type) [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]
    (F : K → Type) [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
    (O : Type) [Fintype O] where
  layout : G ≃ ∀ k, F k
  response : ℕ → ∀ s : Finset K, O → Fragment F s → ℝ
  nonnegative : ∀ n s o f, 0 ≤ response n s o f
  total : ∀ n s f, ∑ o, response n s o f = 1
  loss : ℕ → Loss F
  eligible : Finset (Finset K)
  tolerance : ℝ
  times : Finset ℕ
  domain : CMatrix G G → Prop

def NCReadouts.effect (D : NCReadouts G K F O) (n : ℕ) (s : Finset K) (o : O) :
    CMatrix (Fragment F s) (Fragment F s) :=
  NativeClassicalWire.effectMatrix (D.response n s o)

theorem NCReadouts.effect_legal (D : NCReadouts G K F O) (n : ℕ) (s : Finset K) :
    Classification.LegalPOVM (D.effect n s) := by
  refine ⟨?_,?_⟩
  · intro o
    exact (NativeClassicalWire.effectMatrix_positive_iff _).mpr (D.nonnegative n s o)
  · ext a b
    by_cases hab : a=b
    · subst b
      simp (config := {congrConsts := false}) [NCReadouts.effect,NativeClassicalWire.effectMatrix,
        Matrix.sum_apply,←Complex.ofReal_sum,D.total n s a]
    · simp (config := {congrConsts := false}) [NCReadouts.effect,NativeClassicalWire.effectMatrix,
        Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply,hab]

def NCReadouts.convention (D : NCReadouts G K F O) : Convention G F O where
  layout := D.layout
  access := fun _ s => ConcreteTier3Records.identityChannel (Fragment F s)
  effect := D.effect
  legal := D.effect_legal
  future := fun _ => ConcreteTier3Records.identityChannel G
  loss := D.loss
  eligible := D.eligible
  tolerance := D.tolerance
  times := D.times
  domain := D.domain

/-- The actual classical composite marginal, defined before comparison. -/
def NCReadouts.classicalMarginal (D : NCReadouts G K F O)
    (p : FiniteGPTMediation.ClassicalState G) (s : Finset K) (f : Fragment F s) : ℝ :=
  ∑ c : Complement F s, p.weight ((subsetLayout D.layout s).symm (f,c))

theorem NCReadouts.fragment_diagonal (D : NCReadouts G K F O)
    (p : FiniteGPTMediation.ClassicalState G) (s : Finset K) :
    partialTraceRight ((FixedBackgroundNewtonCartan.backgroundDensity p).matrix.submatrix
      (subsetLayout D.layout s).symm (subsetLayout D.layout s).symm) =
      NativeClassicalWire.effectMatrix (D.classicalMarginal p s) := by
  change partialTraceRight ((NativeClassicalWire.effectMatrix p.weight).submatrix
    (subsetLayout D.layout s).symm (subsetLayout D.layout s).symm) =
      NativeClassicalWire.effectMatrix (D.classicalMarginal p s)
  ext a b
  by_cases hab : a=b
  · subst b
    simp (config := {congrConsts := false}) [partialTraceRight,
      NativeClassicalWire.effectMatrix,NCReadouts.classicalMarginal,←Complex.ofReal_sum]
  · have hne (c : Complement F s) :
        (subsetLayout D.layout s).symm (a,c) ≠ (subsetLayout D.layout s).symm (b,c) := by
      intro h
      exact hab (congrArg Prod.fst ((subsetLayout D.layout s).symm.injective h))
    simp (config := {congrConsts := false}) [partialTraceRight,
      NativeClassicalWire.effectMatrix,Matrix.diagonal_apply,hab,hne]

/-- Earned native probability dictionary for the full classical subset,
response, access and future rules of this actual NC Convention. -/
theorem NCReadouts.classical_probability (D : NCReadouts G K F O)
    (p : FiniteGPTMediation.ClassicalState G) (n : ℕ) (s : Finset K) (o : O) :
    (D.convention.readouts n s).probability
      (krausMap (D.convention.future n).operator (FixedBackgroundNewtonCartan.backgroundDensity p).matrix) o =
      ∑ f, D.response n s o f * D.classicalMarginal p s f := by
  change (Matrix.trace (D.effect n s o *
    krausMap (ConcreteTier3Records.identityChannel (Fragment F s)).operator
      (partialTraceRight ((krausMap (ConcreteTier3Records.identityChannel G).operator
        (FixedBackgroundNewtonCartan.backgroundDensity p).matrix).submatrix
          (subsetLayout D.layout s).symm (subsetLayout D.layout s).symm)))).re = _
  rw [ConcreteTier3Records.identity_map,ConcreteTier3Records.identity_map,D.fragment_diagonal p s]
  simp (config := {congrConsts := false}) [NCReadouts.effect,NativeClassicalWire.effectMatrix,
    Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum,Complex.mul_re]

theorem every_NC_source_application (D : NewtonCartanSourceDictionary.SourceTable G)
    (hD : NewtonCartanSourceDictionary.Regular D) (C : Convention G F O) :
    ScheduledAdmission (NewtonCartanSourceDictionary.alphabet D)
      NewtonCartanSourceDictionary.schedule NewtonCartanSourceDictionary.declared
        (NewtonCartanSourceDictionary.admitted D) ∧
    Returns (NewtonCartanSourceDictionary.alphabet D) NewtonCartanSourceDictionary.schedule
      (NewtonCartanSourceDictionary.totalTable D) (NewtonCartanSourceDictionary.totalTable_valid D) C :=
  ⟨NewtonCartanSourceDictionary.scheduled_admission D,
    NewtonCartanSourceDictionary.source_Tier3_return D hD C⟩

/-- An ACTUAL NC Convention, with its matched native/classical readout,
not merely an uninstantiated finite-Hilbert Convention parameter. -/
theorem actual_NC_physical_application (D : NewtonCartanSourceDictionary.SourceTable G)
    (hD : NewtonCartanSourceDictionary.Regular D) (R : NCReadouts G K F O) :
    Returns (NewtonCartanSourceDictionary.alphabet D) NewtonCartanSourceDictionary.schedule
      (NewtonCartanSourceDictionary.totalTable D) (NewtonCartanSourceDictionary.totalTable_valid D)
        R.convention ∧
    ∀ (p : FiniteGPTMediation.ClassicalState G) (x : Path) (n : ℕ) (s : Finset K) (o : O),
      probabilityTable R.convention.readouts R.convention.future
        (nativeBlocks (NewtonCartanSourceDictionary.alphabet D) NewtonCartanSourceDictionary.schedule
          (FixedBackgroundNewtonCartan.backgroundDensity p)) n s x o =
        ∑ f, R.response n s o f * R.classicalMarginal p s f := by
  let T := NewtonCartanSourceDictionary.source_Tier3_return D hD R.convention
  refine ⟨T,?_⟩
  intro p x n s o
  unfold probabilityTable
  rw [T.conditional]
  rw [NewtonCartanSourceDictionary.conditional_geometry_unchanged D p x]
  exact R.classical_probability p n s o
end NC

/-! Inhabited actual NC readout on the accepted two-background quadratic
source. It reads the genuine geometry label, with all original subsets,
and uses a declared FIRST-PATH-BIT discrimination task rather than a
fabricated constant-zero loss. No recoverability/classification is assumed. -/
namespace NCQuadratic
abbrev Factors (_ : Unit) := Qubit

def layout : Qubit ≃ (Unit → Qubit) where
  toFun g := fun _ => g
  invFun f := f ()
  left_inv := fun _ => rfl
  right_inv := by intro f; funext u; cases u; rfl

def reported (s : Finset Unit) (f : Fragment Factors s) : Qubit :=
  if hs : s.Nonempty then f ⟨hs.choose,hs.choose_spec⟩ else 0

def response (_ : ℕ) (s : Finset Unit) (o : Qubit) (f : Fragment Factors s) : ℝ :=
  if reported s f=o then 1 else 0

def loss (_ : ℕ) : Loss Factors := fun s states =>
  averageLabelError (fun _ : Path => (1/4:ℝ)) (fun x : Path => x.1)
    (fun o => NativeClassicalWire.effectMatrix (response 0 s o)) states

def readouts (times : Finset ℕ) : NCReadouts Qubit Unit Factors Qubit where
  layout := layout
  response := response
  nonnegative := by intro n s o f; unfold response; split <;> norm_num
  total := by intro n s f; simp (config := {congrConsts := false}) [response]
  loss := loss
  eligible := Finset.univ.powerset.filter (fun s => s.Nonempty)
  tolerance := 0
  times := times
  domain := fun _ => True

theorem actual_quadratic_source_return (times : Finset ℕ) :
    Returns (NewtonCartanSourceDictionary.alphabet NewtonCartanSourceDictionary.quadraticSource)
      NewtonCartanSourceDictionary.schedule
      (NewtonCartanSourceDictionary.totalTable NewtonCartanSourceDictionary.quadraticSource)
      (NewtonCartanSourceDictionary.totalTable_valid NewtonCartanSourceDictionary.quadraticSource)
      (readouts times).convention :=
  (actual_NC_physical_application NewtonCartanSourceDictionary.quadraticSource
    NewtonCartanSourceDictionary.quadraticSource_regular (readouts times)).1
end NCQuadratic

end SixBirdsQGGR.Mediation.OriginalNCQFTApplicability
end
