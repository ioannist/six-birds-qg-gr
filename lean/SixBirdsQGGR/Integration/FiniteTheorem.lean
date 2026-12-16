import SixBirdsQGGR.Integration.CodeObservability
import SixBirdsQGGR.Integration.ModularReplica
import SixBirdsQGGR.Integration.MediationRoutes

/-! ORIGINAL INT.THEOREM, proposal 3.1 and STAGE0_FINITE_PLAN 213–223.
SOURCE ONLY. Each component below is a transparent proposition quantifying
its complete finite carriers and RAW inputs. Its proof applies the frozen
construction endpoint; no conclusion-shaped law is supplied as a hypothesis.
The three components have independent carriers. A common-model existence and
cross-component consistency theorem belongs to INT.TENSOR / INT.INSTANCE.
No continuum, field equation, physical calibration or unbounded orbit claim.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker InnerProductSpace ComplexOrder Classical
open scoped MatrixOrder Matrix.Norms.L2Operator NNReal ENNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace SixBirdsQGGR.Integration.FiniteTheorem
open QuantumObservability SixBirdsNeedles.XiCore
open CodeObservability ModularReplica MediationRoutes
open Mediation Routes.Jensen Routes.Conditioning
open Replica Replica.FiniteSoftMin Replica.IncidenceSoftMin Replica.SoftMinGradient
open Replica.PositiveGluing Replica.Normalization
open CutPartition CutPartition.Exported.Union19
open Moves Moves.PhysicalBoundedDecision
open Imported.RealTower Routes.NestedTower
open PublicObjectivity PublicObjectivity.General P751PureTensorBlocks
open Records.XIVFragmentApplication Records.FragmentPOVMEligibility
open Records.FragmentEndpointMaxima Records.XIVConcreteFragmentFault

universe u v w z

/-- Full quantified statement of `CO.code_observability_component`; transparent and independently applicable. -/
def NormalCodeLaw : Prop :=
  ∀ {α P Q U Y : Type u} [Fintype α] [Fintype P] [Fintype Q]
    [DecidableEq α] [DecidableEq P] [DecidableEq Q]
    (A B : α → Type v) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
    [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
    [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]
{k : ℕ}
    (V : CMatrix (P × Q) (OAQEC.Logical A B)) (hV : IsEncoding V)
    (hL : AbstractRecovery.LeftAlgebra V) (hR : AbstractRecovery.RightAlgebra V)
    (C : U → KrausChannel (NormalForm.Carrier A B))
    (ρ σ : Density (NormalForm.Carrier A B))
    (hnow : q (Sigma.fst : NormalForm.Carrier A B → α) ρ = q Sigma.fst σ)
    (w : List U) (O : HS.HermitianSpace (NormalForm.Carrier A B))
    (hO : O ∈ W0 (Sigma.fst : NormalForm.Carrier A B → α))
    (hgap : 0 < |Strictness.expectation (HS.toMatrix O) (forwardDensity C w ρ) -
      Strictness.expectation (HS.toMatrix O) (forwardDensity C w σ)|)
    (readout : Density (NormalForm.Carrier A B) → Y)
    (F : Density (NormalForm.Carrier A B) → ℝ) (γF : ℝ)
    (hγ : γF = |F (forwardDensity C w ρ) - F (forwardDensity C w σ)|)
    (hγpos : 0 < γF)
    (D : HS.TracelessSpace (NormalForm.Carrier A B) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hhidden : ¬ (Adequacy.native (Sigma.fst : NormalForm.Carrier A B → α)).ker ≤ D.ker)
    (matter : Density (Fin 4)) (ε : ℝ) (hε : ε < 1 / 4),
    (V = (AbstractRecovery.recoveryEmbedding V ⊗ₖ AbstractRecovery.rightRecoveryEmbedding V) *
      OAQEC.encoding (AbstractRecovery.recoveredEdge V) (A := A) (B := B)) ∧
    (Hierarchy.Factors (Hierarchy.centerState A B) readout ↔
      Hierarchy.Factors (Hierarchy.leftState A B) readout ∧
        Hierarchy.Factors (Hierarchy.rightState A B) readout) ∧
    ((∃ H : CMatrix (NormalForm.Carrier A B) (NormalForm.Carrier A B),
      H.IsHermitian ∧ ¬ Strictness.Factors Sigma.fst H) ↔ 2 ≤ Fintype.card α) ∧
    (∀ τ : Density (NormalForm.Carrier A B),
      (Hierarchy.leftState A B (Hierarchy.pinchingState A B τ),
        Hierarchy.rightState A B (Hierarchy.pinchingState A B τ)) =
      (Hierarchy.leftState A B τ, Hierarchy.rightState A B τ)) ∧
    W0 (Sigma.fst : NormalForm.Carrier A B → α) < Wstar C Sigma.fst ∧
    (∀ predictor : CMatrix (NormalForm.Carrier A B) (NormalForm.Carrier A B) → ℝ,
      γF / 2 ≤ max |F (forwardDensity C w ρ) - predictor (q Sigma.fst ρ)|
        |F (forwardDensity C w σ) - predictor (q Sigma.fst σ)|) ∧
    Loewner 0 (Adequacy.residual (Sigma.fst : NormalForm.Carrier A B → α) D) ∧
    Adequacy.residual (Sigma.fst : NormalForm.Carrier A B → α) D ≠ 0 ∧
    (∃ idx : Fin (MinimumRepair.hiddenRank
        (Adequacy.native (Sigma.fst : NormalForm.Carrier A B → α)).toLinearMap D.toLinearMap)
        ↪ Fin k,
      LinearIndependent ℝ (MinimumRepair.coordinateRows (E := HS.TracelessSpace (NormalForm.Carrier A B))
        (MinimumRepair.residualCoordinates (E := HS.TracelessSpace (NormalForm.Carrier A B))
          (F := HS.TracelessSpace (NormalForm.Carrier A B))
          (Adequacy.native (Sigma.fst : NormalForm.Carrier A B → α)) D) ∘ idx) ∧
      jointResidual (Sigma.fst : NormalForm.Carrier A B → α) D (MinimumRepair.addedMeasurement (E := HS.TracelessSpace (NormalForm.Carrier A B))
          (F := HS.TracelessSpace (NormalForm.Carrier A B))
          (Adequacy.native (Sigma.fst : NormalForm.Carrier A B → α)) D idx) = 0) ∧
    (∀ (m : ℕ) (M : HS.TracelessSpace (NormalForm.Carrier A B) →L[ℝ]
        EuclideanSpace ℝ (Fin m)),
      jointResidual (Sigma.fst : NormalForm.Carrier A B → α) D M = 0 →
      MinimumRepair.hiddenRank (Adequacy.native Sigma.fst).toLinearMap D.toLinearMap ≤ m) ∧
    (∀ p : SAU.AParameter,
      negativity (TwoQubit.partialTranspose
        (CodeMediation.physicalPathOutput8 CodeMediation.phaseBranch
          CodeMediation.phaseBranch_isometry (Density.basis (0 : Fin 1)).matrix
          (SAU.aInput p).matrix)) = |SAU.aCoherence p| / 2) ∧
    (∀ p : SAU.BParameter,
      negativity (TwoQubit.partialTranspose
        (CodeMediation.physicalPathOutput16 CodeMediation.phaseBranch
          CodeMediation.phaseBranch_isometry (Density.basis (0 : Fin 1)).matrix
          (SAU.bInput matter p).matrix)) = max 0 ((3 * SAU.bCoherence matter p - 1) / 4)) ∧
    SAU.Certificate SAU.familyA ε ∧ SAU.Certificate (SAU.familyB matter) ε

theorem normalCodeLaw_proved : NormalCodeLaw := by
  intro α P Q U Y _ _ _ _ _ _ A B _ _ _ _ _ _ k V hV hL hR C ρ σ hnow w O hO hgap readout F γF hγ hγpos D hhidden matter ε hε
  exact CodeObservability.code_observability_component A B V hV hL hR C ρ σ hnow w O hO hgap readout F γF hγ hγpos D hhidden matter ε hε

/-- Full quantified statement of `CO.code_extraction`; transparent and independently applicable. -/
def CodeExtractionLaw : Prop :=
  ∀ {α P Q : Type u} [Fintype α] [Fintype P] [Fintype Q]
    [DecidableEq α] [DecidableEq P] [DecidableEq Q]
    (A B : α → Type v) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
    [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
    [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]
(V : CMatrix (P × Q) (OAQEC.Logical A B))
    (hV : IsEncoding V) (hL : AbstractRecovery.LeftAlgebra V)
    (hR : AbstractRecovery.RightAlgebra V),
    IsEncoding (AbstractRecovery.recoveryEmbedding V) ∧
        IsEncoding (AbstractRecovery.rightRecoveryEmbedding V) ∧
        (∀ a, ∑ x, AbstractRecovery.recoveredEdge V a x *
          star (AbstractRecovery.recoveredEdge V a x) = 1) ∧
        V = (AbstractRecovery.recoveryEmbedding V ⊗ₖ AbstractRecovery.rightRecoveryEmbedding V) *
          OAQEC.encoding (AbstractRecovery.recoveredEdge V) (A := A) (B := B)

theorem codeExtractionLaw_proved : CodeExtractionLaw := by
  intro α P Q _ _ _ _ _ _ A B _ _ _ _ _ _ V hV hL hR
  exact CodeObservability.code_extraction A B V hV hL hR

/-- Full quantified statement of `CO.q_pairing_refinement`; transparent and independently applicable. -/
def PairingRefinementLaw : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α]
    (A B : α → Type v) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
    [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
    [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]
(M : CMatrix (NormalForm.Carrier A B) (NormalForm.Carrier A B)),
    NormalForm.leftAlgebra A B ⊔ NormalForm.rightAlgebra A B =
          BlockCenter.blockAlgebra (Sigma.fst : NormalForm.Carrier A B → α) ∧
        ∀ H ∈ NormalForm.leftAlgebra A B ⊔ NormalForm.rightAlgebra A B,
          Matrix.trace (pinching Sigma.fst M * H) = Matrix.trace (M * H)

theorem pairingRefinementLaw_proved : PairingRefinementLaw := by
  intro α _ _ A B _ _ _ _ _ _ M
  exact CodeObservability.q_pairing_refinement A B M

/-- Full quantified statement of `CO.strict_iff_sector_count`; transparent and independently applicable. -/
def StrictnessLaw : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α]
    (A B : α → Type v) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
    [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
    [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)],
    (∃ H : CMatrix (NormalForm.Carrier A B) (NormalForm.Carrier A B),
          H.IsHermitian ∧ ¬ Strictness.Factors Sigma.fst H) ↔ 2 ≤ Fintype.card α

theorem strictnessLaw_proved : StrictnessLaw := by
  intro α _ _ A B _ _ _ _ _ _
  exact CodeObservability.strict_iff_sector_count A B

/-- Full quantified statement of `CO.relative_parent_component`; transparent and independently applicable. -/
def RelativeParentLaw : Prop :=
  ∀ {L M ι : Type u} [Fintype L] [Fintype M] [Fintype ι]
    [DecidableEq L] [DecidableEq M] [DecidableEq ι] [Nonempty L] [Nonempty M]
(V : CMatrix ι (L × M))
    (hV : IsEncoding V) (hOnto : V * Vᴴ = 1)
    (P : L → CMatrix ι ι)
    (hP : ∀ g, P g = unitaryPush V (RelativePackages.labelProjector L M g))
    (hL : 2 ≤ Fintype.card L) (hM : 2 ≤ Fintype.card M),
    (¬ Hierarchy.Factors (RelativePackages.Transport.labelState V hV hOnto)
          (RelativePackages.Transport.matterState V hV hOnto) ∧
         ¬ Hierarchy.Factors (RelativePackages.Transport.matterState V hV hOnto)
          (RelativePackages.Transport.labelState V hV hOnto)) ∧
        (∀ N : CMatrix ι ι,
          krausMap (RelativePackages.Transport.qChannel V hV hOnto).operator N =
            ∑ g, P g * N * P g) ∧
        (∀ τ : Density ι,
          (RelativePackages.Transport.labelState V hV hOnto
              (RelativePackages.Transport.qState V hV hOnto τ),
            RelativePackages.Transport.matterState V hV hOnto
              (RelativePackages.Transport.qState V hV hOnto τ)) =
          (RelativePackages.Transport.labelState V hV hOnto τ,
            RelativePackages.Transport.matterState V hV hOnto τ))

theorem relativeParentLaw_proved : RelativeParentLaw := by
  intro L M ι _ _ _ _ _ _ _ _ V hV hOnto P hP hL hM
  exact CodeObservability.relative_parent_component V hV hOnto P hP hL hM

/-- Full quantified statement of `CO.linear_residual_repair`; transparent and independently applicable. -/
def LinearRepairLaw : Prop :=
  ∀ {ι X : Type u} [Fintype ι] [DecidableEq ι] [DecidableEq X]
{k : ℕ} (labels : ι → X)
    (D : HS.TracelessSpace ι →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hhidden : ¬ (Adequacy.native labels).ker ≤ D.ker),
    CodeObservability.LinearRepairConclusion labels D

theorem linearRepairLaw_proved : LinearRepairLaw := by
  intro ι X _ _ _ k labels D hhidden
  exact CodeObservability.linear_residual_repair labels D hhidden

/-- Full quantified statement of `CO.invariant_no_future_gap`; transparent and independently applicable. -/
def InvariantProtocolLaw : Prop :=
  ∀ {ι X U : Type u} [Fintype ι] [DecidableEq ι] [DecidableEq X]
(C : U → KrausChannel ι) (labels : ι → X)
    (hinv : Observability.Invariant (heisenberg (fun u => (C u).onHS)) (W0 labels))
    (ρ σ : Density ι) (hnow : q labels ρ = q labels σ),
    Wstar C labels = W0 labels ∧
        ∀ w : List U, q labels (forwardDensity C w ρ) = q labels (forwardDensity C w σ)

theorem invariantProtocolLaw_proved : InvariantProtocolLaw := by
  intro ι X U _ _ _ C labels hinv ρ σ hnow
  exact CodeObservability.invariant_no_future_gap C labels hinv ρ σ hnow

/-- Full quantified statement of `CO.target_blindness`; transparent and independently applicable. -/
def TargetBlindnessLaw : Prop :=
  ∀ {ι X : Type u} [Fintype ι] [DecidableEq ι] [DecidableEq X]
(labels : ι → X) (ρ σ : Density ι)
    (hnow : q labels ρ = q labels σ) (F : Density ι → ℝ)
    (evolve : Density ι → Density ι) (γF : ℝ)
    (hγ : γF = |F (evolve ρ) - F (evolve σ)|) (hpos : 0 < γF),
    ∀ predictor : CMatrix ι ι → ℝ,
          γF / 2 ≤ max |F (evolve ρ) - predictor (q labels ρ)|
            |F (evolve σ) - predictor (q labels σ)| ∧
          0 < max |F (evolve ρ) - predictor (q labels ρ)|
            |F (evolve σ) - predictor (q labels σ)|

theorem targetBlindnessLaw_proved : TargetBlindnessLaw := by
  intro ι X _ _ _ labels ρ σ hnow F evolve γF hγ hpos
  exact CodeObservability.target_blindness labels ρ σ hnow F evolve γF hγ hpos

/-- Full quantified statement of `CO.future_visible_strict`; transparent and independently applicable. -/
def FutureVisibilityLaw : Prop :=
  ∀ {ι X U : Type u} [Fintype ι] [DecidableEq ι] [DecidableEq X]
(C : U → KrausChannel ι) (labels : ι → X)
    (ρ σ : Density ι) (hnow : q labels ρ = q labels σ)
    (w : List U) (O : HS.HermitianSpace ι) (hO : O ∈ W0 labels)
    (hgap : 0 < |Strictness.expectation (HS.toMatrix O) (forwardDensity C w ρ) -
      Strictness.expectation (HS.toMatrix O) (forwardDensity C w σ)|),
    W0 labels < Wstar C labels

theorem futureVisibilityLaw_proved : FutureVisibilityLaw := by
  intro ι X U _ _ _ C labels ρ σ hnow w O hO hgap
  exact CodeObservability.future_visible_strict C labels ρ σ hnow w O hO hgap

/-- Full quantified statement of `CO.both_family_returns`; transparent and independently applicable. -/
def PhysicalFamilyLaw : Prop :=
  ∀ (matter : Density (Fin 4)) (ε : ℝ) (hε : ε < 1 / 4),
    (∀ p : SAU.AParameter,
          negativity (TwoQubit.partialTranspose
            (CodeMediation.physicalPathOutput8 CodeMediation.phaseBranch
              CodeMediation.phaseBranch_isometry (Density.basis (0 : Fin 1)).matrix
              (SAU.aInput p).matrix)) = |SAU.aCoherence p| / 2) ∧
        (∀ p : SAU.BParameter,
          negativity (TwoQubit.partialTranspose
            (CodeMediation.physicalPathOutput16 CodeMediation.phaseBranch
              CodeMediation.phaseBranch_isometry (Density.basis (0 : Fin 1)).matrix
              (SAU.bInput matter p).matrix)) = max 0 ((3 * SAU.bCoherence matter p - 1) / 4)) ∧
        SAU.Certificate SAU.familyA ε ∧ SAU.Certificate (SAU.familyB matter) ε

theorem physicalFamilyLaw_proved : PhysicalFamilyLaw := by
  intro matter ε hε
  exact CodeObservability.both_family_returns matter ε hε

/-- Full quantified statement of `MR.modular_component`; transparent and independently applicable. -/
def ModularCompatibilityLaw : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A V E : Type v} [Fintype A] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    {δ η μ ν : E → Type w}
    [∀ e, Fintype (δ e)] [∀ e, Fintype (η e)]
    [∀ e, Fintype (μ e)] [∀ e, Fintype (ν e)]
    [∀ e, DecidableEq (δ e)] [∀ e, DecidableEq (η e)]
    [∀ e, DecidableEq (μ e)] [∀ e, DecidableEq (ν e)]
    {α β ι : A → Type z}
    [∀ a, Fintype (α a)] [∀ a, Fintype (β a)] [∀ a, Fintype (ι a)]
    [∀ a, DecidableEq (α a)] [∀ a, DecidableEq (β a)] [∀ a, DecidableEq (ι a)]
    {G : CutGraph.Graph V E} {T : Finset V}
    {region : A → Finset V} {active : ∀ a, CutGraph.Cut T (region a)}
    (D : ModularInput (X := X) (δ := δ) (η := η) (μ := μ) (ν := ν)
      (α := α) (β := β) (ι := ι) G T region active),
    (ModularReplica.M D) = (Matrix.of (fun a e => CutGraph.incidence G T (region a) (active a) e)) * (ModularReplica.B D) ∧
        (∀ a v, (ModularReplica.ambientM D) a v = (ModularReplica.M D) a v) ∧
        (∀ a v, deriv (D.cut a v).entropy 0 =
          ∑ e, CutGraph.incidence G T (region a) (active a) e *
            deriv (fun s => (D.cut a v).capacity s e) 0) ∧
        (∀ a v, deriv (D.cut a v).entropy 0 =
          deriv (fun s => CutGraph.minCut G T (region a) ((D.cut a v).capacity s)) 0) ∧
        (∀ a v, deriv (D.cut a v).entropy 0 =
          ∑ e, CutGraph.incidence G T (region a) (active a) e *
            deriv (fun s => Capacity.c1 ((D.cut a v).τ s e)) 0)

theorem modularCompatibilityLaw_proved : ModularCompatibilityLaw := by
  intro X _ _ A V E _ _ _ _ _ δ η μ ν _ _ _ _ _ _ _ _ α β ι _ _ _ _ _ _ G T region active D
  exact ModularReplica.modular_component D

/-- Full quantified statement of `MR.capacity_base`; transparent and independently applicable. -/
def CapacityBaseLaw : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A V E : Type v} [Fintype A] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    {δ η μ ν : E → Type w}
    [∀ e, Fintype (δ e)] [∀ e, Fintype (η e)]
    [∀ e, Fintype (μ e)] [∀ e, Fintype (ν e)]
    [∀ e, DecidableEq (δ e)] [∀ e, DecidableEq (η e)]
    [∀ e, DecidableEq (μ e)] [∀ e, DecidableEq (ν e)]
    {α β ι : A → Type z}
    [∀ a, Fintype (α a)] [∀ a, Fintype (β a)] [∀ a, Fintype (ι a)]
    [∀ a, DecidableEq (α a)] [∀ a, DecidableEq (β a)] [∀ a, DecidableEq (ι a)]
    {G : CutGraph.Graph V E} {T : Finset V}
    {region : A → Finset V} {active : ∀ a, CutGraph.Cut T (region a)}
    (D : ModularInput (X := X) (δ := δ) (η := η) (μ := μ) (ν := ν)
      (α := α) (β := β) (ι := ι) G T region active)
(a : A) (v : X) (e : E),
    (D.cut a v).capacity 0 e = Capacity.c1 (D.bondBase e)

theorem capacityBaseLaw_proved : CapacityBaseLaw := by
  intro X _ _ A V E _ _ _ _ _ δ η μ ν _ _ _ _ _ _ _ _ α β ι _ _ _ _ _ _ G T region active D a v e
  exact ModularReplica.capacity_base D a v e

/-- Full quantified statement of `MR.capacity_c1`; transparent and independently applicable. -/
def CapacityCurveLaw : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A V E : Type v} [Fintype A] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    {δ η μ ν : E → Type w}
    [∀ e, Fintype (δ e)] [∀ e, Fintype (η e)]
    [∀ e, Fintype (μ e)] [∀ e, Fintype (ν e)]
    [∀ e, DecidableEq (δ e)] [∀ e, DecidableEq (η e)]
    [∀ e, DecidableEq (μ e)] [∀ e, DecidableEq (ν e)]
    {α β ι : A → Type z}
    [∀ a, Fintype (α a)] [∀ a, Fintype (β a)] [∀ a, Fintype (ι a)]
    [∀ a, DecidableEq (α a)] [∀ a, DecidableEq (β a)] [∀ a, DecidableEq (ι a)]
    {G : CutGraph.Graph V E} {T : Finset V}
    {region : A → Finset V} {active : ∀ a, CutGraph.Cut T (region a)}
    (D : ModularInput (X := X) (δ := δ) (η := η) (μ := μ) (ν := ν)
      (α := α) (β := β) (ι := ι) G T region active)
(a : A) (v : X),
    ∀ᶠ s in 𝓝 0,
        ∀ e, (D.cut a v).capacity s e = Capacity.c1 ((D.cut a v).τ s e)

theorem capacityCurveLaw_proved : CapacityCurveLaw := by
  intro X _ _ A V E _ _ _ _ _ δ η μ ν _ _ _ _ _ _ _ _ α β ι _ _ _ _ _ _ G T region active D a v
  exact ModularReplica.capacity_c1 D a v

/-- Full quantified statement of `MR.c1_hasDerivAt`; transparent and independently applicable. -/
def CapacityDerivativeLaw : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A V E : Type v} [Fintype A] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    {δ η μ ν : E → Type w}
    [∀ e, Fintype (δ e)] [∀ e, Fintype (η e)]
    [∀ e, Fintype (μ e)] [∀ e, Fintype (ν e)]
    [∀ e, DecidableEq (δ e)] [∀ e, DecidableEq (η e)]
    [∀ e, DecidableEq (μ e)] [∀ e, DecidableEq (ν e)]
    {α β ι : A → Type z}
    [∀ a, Fintype (α a)] [∀ a, Fintype (β a)] [∀ a, Fintype (ι a)]
    [∀ a, DecidableEq (α a)] [∀ a, DecidableEq (β a)] [∀ a, DecidableEq (ι a)]
    {G : CutGraph.Graph V E} {T : Finset V}
    {region : A → Finset V} {active : ∀ a, CutGraph.Cut T (region a)}
    (D : ModularInput (X := X) (δ := δ) (η := η) (μ := μ) (ν := ν)
      (α := α) (β := β) (ι := ι) G T region active)
(a : A) (v : X) (e : E),
    HasDerivAt (fun s => Capacity.c1 ((D.cut a v).τ s e)) ((ModularReplica.B D) e v) 0

theorem capacityDerivativeLaw_proved : CapacityDerivativeLaw := by
  intro X _ _ A V E _ _ _ _ _ δ η μ ν _ _ _ _ _ _ _ _ α β ι _ _ _ _ _ _ G T region active D a v e
  exact ModularReplica.c1_hasDerivAt D a v e

/-- Full quantified statement of `MR.softmin_component`; transparent and independently applicable. -/
def SoftminGapGradientLaw : Prop :=
  ∀ {J E : Type u} [Fintype J] [Nonempty J] [Fintype E]
    {δ : E → Type v} [∀ e, Fintype (δ e)] [∀ e, DecidableEq (δ e)]
(Y : J → E → ℝ) (hY : ∀ j e, Y j e=0 ∨ Y j e=1)
    (τ : ∀ e, Density (δ e)) (ε : ℝ) (hε : 0<ε) (i : J)
    (hN : 1<Fintype.card J)
    (hu : (fun e => Capacity.c2 (τ e)) ∈ FiniteCuts.chamber Y i),
    let c := fun e => Capacity.c2 (τ e);
        0 < IncidenceSoftMin.partition Y c ε ∧
        (FiniteCuts.value Y c-ε*Real.log (Fintype.card J) ≤ IncidenceSoftMin.freeEnergy Y c ε ∧
          IncidenceSoftMin.freeEnergy Y c ε ≤ FiniteCuts.value Y c) ∧
        (0 < gap (costs Y c) i hN ∧
          0 ≤ FiniteCuts.value Y c-IncidenceSoftMin.freeEnergy Y c ε ∧
          FiniteCuts.value Y c-IncidenceSoftMin.freeEnergy Y c ε ≤
            ε*Real.log (1+((Fintype.card J : ℝ)-1)*Real.exp (-gap (costs Y c) i hN/ε)) ∧
          FiniteCuts.value Y c-IncidenceSoftMin.freeEnergy Y c ε ≤
            ε*((Fintype.card J : ℝ)-1)*Real.exp (-gap (costs Y c) i hN/ε)) ∧
        (HasFDerivAt (fun d => IncidenceSoftMin.freeEnergy Y d ε)
            (FiniteCuts.cost (gibbsVector Y c ε)) c ∧
          HasFDerivAt (FiniteCuts.value Y) (FiniteCuts.cost (Y i)) c ∧
          0 < gap (costs Y c) i hN ∧
          ‖gibbsVector Y c ε-Y i‖ ≤
            ((Fintype.card J-1 : ℕ) : ℝ)*Real.exp (-gap (costs Y c) i hN/ε) ∧
          SoftMinGradient.l1 (gibbsVector Y c ε-Y i) ≤ radius Y i*
            ((Fintype.card J-1 : ℕ) : ℝ)*Real.exp (-gap (costs Y c) i hN/ε) ∧
          radius Y i ≤ Fintype.card E) ∧
        |FiniteCuts.value Y (fun e => Capacity.c1 (τ e))-FiniteCuts.value Y c| ≤
          ∑ e, |Capacity.c1 (τ e)-Capacity.c2 (τ e)|

theorem softminGapGradientLaw_proved : SoftminGapGradientLaw := by
  intro J E _ _ _ δ _ _ Y hY τ ε hε i hN hu
  exact ModularReplica.softmin_component Y hY τ ε hε i hN hu

/-- Full quantified statement of `MR.softmin_all_regimes`; transparent and independently applicable. -/
def SoftminAllRegimesLaw : Prop :=
  ∀ {J E : Type u} [Fintype J] [Nonempty J] [Fintype E]
(Y : J → E → ℝ) (c : E → ℝ) (ε : ℝ) (hε : 0<ε),
    (FiniteCuts.value Y c-ε*Real.log (Fintype.card J) ≤ IncidenceSoftMin.freeEnergy Y c ε ∧
          IncidenceSoftMin.freeEnergy Y c ε ≤ FiniteCuts.value Y c) ∧
        (Fintype.card J=1 → IncidenceSoftMin.freeEnergy Y c ε=FiniteCuts.value Y c)

theorem softminAllRegimesLaw_proved : SoftminAllRegimesLaw := by
  intro J E _ _ _ Y c ε hε
  exact ModularReplica.softmin_all_regimes Y c ε hε

/-- Full quantified statement of `MR.normalized_component`; transparent and independently applicable. -/
def NormalizedReplicaLaw : Prop :=
  ∀ {A V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {δ : E → Type v} [∀ e, Fintype (δ e)] [∀ e, DecidableEq (δ e)]
    {G : CutGraph.Graph V E} {T : Finset V} {region : A → Finset V}
    {τ : ∀ e, Density (δ e)} (N : EnsembleAdapter G T region τ)
(a : A),
    (∀ q, 1<q → 0<N.numerator a q ∧ 0<N.denominator q ∧
          N.numerator a q/N.denominator q =
            partitionQ G T (region a) (fun e => Capacity.c2 (τ e)) q /
              partitionQ G T ∅ (fun e => Capacity.c2 (τ e)) q) ∧
        (∀ q, 1<q → annealed q (N.numerator a q) (N.denominator q) =
          normalizedPartition G T (region a) (fun e => Capacity.c2 (τ e)) q) ∧
        (∀ q, 1<q →
          -(Real.log (Fintype.card (CutGraph.Cut T (region a)))/Real.log q) ≤
            annealed q (N.numerator a q) (N.denominator q)-
              CutGraph.minCut G T (region a) (fun e => Capacity.c2 (τ e)) ∧
          annealed q (N.numerator a q) (N.denominator q)-
              CutGraph.minCut G T (region a) (fun e => Capacity.c2 (τ e)) ≤
            Real.log (Fintype.card (CutGraph.Cut T ∅))/Real.log q) ∧
        Tendsto (fun q => annealed q (N.numerator a q) (N.denominator q)) atTop
          (𝓝 (CutGraph.minCut G T (region a) (fun e => Capacity.c2 (τ e)))) ∧
        |CutGraph.minCut G T (region a) (fun e => Capacity.c1 (τ e))-
          CutGraph.minCut G T (region a) (fun e => Capacity.c2 (τ e))| ≤
            ∑ e, |Capacity.c1 (τ e)-Capacity.c2 (τ e)|

theorem normalizedReplicaLaw_proved : NormalizedReplicaLaw := by
  intro A V E _ _ _ _ δ _ _ G T region τ N a
  exact ModularReplica.normalized_component N a

/-- Full quantified statement of `MR.normalized_gap_component`; transparent and independently applicable. -/
def NormalizedGapLaw : Prop :=
  ∀ {A V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {δ : E → Type v} [∀ e, Fintype (δ e)] [∀ e, DecidableEq (δ e)]
    {G : CutGraph.Graph V E} {T : Finset V} {region : A → Finset V}
    {τ : ∀ e, Density (δ e)} (N : EnsembleAdapter G T region τ)
(a : A) (q : ℝ) (hq : 1<q)
    (sA : CutGraph.Cut T (region a)) (s₀ : CutGraph.Cut T ∅)
    (hNA : 1<Fintype.card (CutGraph.Cut T (region a)))
    (hN₀ : 1<Fintype.card (CutGraph.Cut T ∅))
    (huA : ∀ t, t≠sA →
      GraphSoftMin.cost G T (region a) (fun e => Capacity.c2 (τ e)) sA <
        GraphSoftMin.cost G T (region a) (fun e => Capacity.c2 (τ e)) t)
    (hu₀ : ∀ t, t≠s₀ →
      GraphSoftMin.cost G T ∅ (fun e => Capacity.c2 (τ e)) s₀ <
        GraphSoftMin.cost G T ∅ (fun e => Capacity.c2 (τ e)) t),
    -((Real.log q)⁻¹*Real.log (1+((Fintype.card (CutGraph.Cut T (region a)) : ℝ)-1)*
          Real.exp (-FiniteSoftMin.gap (GraphSoftMin.cost G T (region a)
            (fun e => Capacity.c2 (τ e))) sA hNA/(Real.log q)⁻¹))) ≤
          annealed q (N.numerator a q) (N.denominator q)-
            CutGraph.minCut G T (region a) (fun e => Capacity.c2 (τ e)) ∧
        annealed q (N.numerator a q) (N.denominator q)-
            CutGraph.minCut G T (region a) (fun e => Capacity.c2 (τ e)) ≤
          (Real.log q)⁻¹*Real.log (1+((Fintype.card (CutGraph.Cut T ∅) : ℝ)-1)*
            Real.exp (-FiniteSoftMin.gap (GraphSoftMin.cost G T ∅
              (fun e => Capacity.c2 (τ e))) s₀ hN₀/(Real.log q)⁻¹))

theorem normalizedGapLaw_proved : NormalizedGapLaw := by
  intro A V E _ _ _ _ δ _ _ G T region τ N a q hq sA s₀ hNA hN₀ huA hu₀
  exact ModularReplica.normalized_gap_component N a q hq sA s₀ hNA hN₀ huA hu₀

/-- Full quantified statement of `MR.tropical_gluing_component`; transparent and independently applicable. -/
def TropicalGluingLaw : Prop :=
  ∀ {X H I K Y E F : Type u}
    [Fintype X] [Fintype H] [Fintype I] [Fintype K] [Fintype Y] [Fintype E] [Fintype F]
    [DecidableEq X] [DecidableEq H] [DecidableEq I] [DecidableEq K] [DecidableEq Y]
(G : CutGraph.Graph (X ⊕ (H ⊕ I)) E)
    (Q : CutGraph.Graph (I ⊕ (K ⊕ Y)) F) (c : E→ℝ) (d : F→ℝ)
    (x : X→Bool) (y : Y→Bool),
    hardTable (glue G Q) (Sum.elim c d) x y =
          FiniteSoftMin.minimum (fun i : I→Bool => hardTable G c x i+hardTable Q d i y) ∧
        Tendsto (fun q : ℝ => -Real.log (∑ i : I→Bool,
          table G (fun e => Real.exp (-c e*Real.log q)) x i *
          table Q (fun f => Real.exp (-d f*Real.log q)) i y)/Real.log q) atTop
          (𝓝 (FiniteSoftMin.minimum (fun i : I→Bool => hardTable G c x i+hardTable Q d i y)))

theorem tropicalGluingLaw_proved : TropicalGluingLaw := by
  intro X H I K Y E F _ _ _ _ _ _ _ _ _ _ _ _ G Q c d x y
  exact ModularReplica.tropical_gluing_component G Q c d x y

/-- The literal accepted fixed finite assertions, not a certificate nonemptiness wrapper. -/
def PinnedCensusLaw : Prop :=
  Fintype.card Case=19 ∧ Fintype.card ProperWitness=4314 ∧
  Fintype.card AllMaskWitness=4352 ∧
  (∀ (c : Case) (b : Fin (2^terminalCount c)),
    0<b.val → b.val<2^terminalCount c-1 →
      ∃ r, (input c).properMasks.get r=b) ∧
  (∀ (c : Case) (r : Fin (properCount c)),
    polynomial (input c).originalGraph (input c).originalTerminals
      ((input c).originalRegion ((input c).properMasks.get r)) (input c).left.get ≠
    polynomial (input c).originalGraph (input c).originalTerminals
      ((input c).originalRegion ((input c).properMasks.get r)) (input c).right.get) ∧
  (∀ (c : Case) (r : Fin (properCount c)),
    Ratio.normalized (input c).originalGraph (input c).originalTerminals
      ((input c).originalRegion ((input c).properMasks.get r)) (input c).left.get ≠
    Ratio.normalized (input c).originalGraph (input c).originalTerminals
      ((input c).originalRegion ((input c).properMasks.get r)) (input c).right.get) ∧
  (∀ (c : Case) (b : Fin (2^terminalCount c)),
    CutGraph.minCut (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b)
      (fun e => ((input c).capacityLeft e : ℝ)) =
        (((input c).leadingRecords.get b).exponent : ℝ)/(input c).denominator ∧
    CutGraph.minCut (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b)
      (fun e => ((input c).capacityRight e : ℝ)) =
        (((input c).leadingRecords.get b).exponent : ℝ)/(input c).denominator) ∧
  (∀ (c : Case) (b : Fin (2^terminalCount c)),
    (Finset.univ.filter (fun s : CutGraph.Cut (input c).originalTerminals ((input c).originalRegion b) =>
      exponent (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b)
        (input c).left.get s = ((input c).leadingRecords.get b).exponent)).card=1) ∧
  (∀ (c : Case) (b : Fin (2^terminalCount c)),
    (Finset.univ.filter (fun s : CutGraph.Cut (input c).originalTerminals ((input c).originalRegion b) =>
      exponent (input c).originalGraph (input c).originalTerminals ((input c).originalRegion b)
        (input c).right.get s = ((input c).leadingRecords.get b).exponent)).card=1)

theorem pinnedCensusLaw_proved : PinnedCensusLaw :=
  ModularReplica.census_component

/-- The literal accepted fixed finite assertions, not a certificate nonemptiness wrapper. -/
def FrozenMoveLaw : Prop :=
  ∀ (i : FrozenTierOutputs.Pair) (bn bf tn tf : String),
    (FrozenTierOutputs.zeroOutput.{0} i bn bf tn tf).tag=Tag.SEPARATE_WITHIN_BOUNDS ∧
    BoundedSeparation (FrozenTierOutputs.initial i bn bf) (FrozenTierOutputs.target i tn tf) 0 13 14 ∧
    (∀ depth : Fin 2,
      (FrozenTierOutputs.positiveOutput i depth bn bf tn tf).tag=Tag.UNRESOLVED ∧
      Sound (FrozenTierOutputs.positiveOutput i depth bn bf tn tf))

theorem frozenMoveLaw_proved : FrozenMoveLaw :=
  ModularReplica.frozen_moves_component

/-- Full quantified statement of `MR.decision_component`; transparent and independently applicable. -/
def MoveSoundnessLaw : Prop :=
  ∀ {g h : SourceGraphDecoding.Data} (d : Decision.{u} g h),
    Sound d

theorem moveSoundnessLaw_proved : MoveSoundnessLaw := by
  intro g h d
  exact ModularReplica.decision_component d

def SplitOrbitControl : Prop :=
  ¬ (Ratio.normalized Moves.Counterexamples.pathGraph Moves.Counterexamples.pathBoundary
        ({0} : Finset (Fin 3)) MoveControls.pathWeights ≠
      Ratio.normalized Moves.Counterexamples.edgeGraph Finset.univ
        ({0} : Finset (Fin 2)) MoveControls.edgeWeights →
      ¬ Moves.Counterexamples.SeriesMoveAtTwo Moves.Counterexamples.pathGraph
        Moves.Counterexamples.edgeGraph Moves.Counterexamples.pathCapacity
        Moves.Counterexamples.edgeCapacity)

theorem splitOrbitControl_proved : SplitOrbitControl :=
  ModularReplica.split_does_not_exclude_move

/-- Full quantified statement of `MT.controlled_return`; transparent and independently applicable. -/
def ControlledMediatorLaw : Prop :=
  ∀ {M : Type u} [Fintype M] [DecidableEq M]
(σ : Density M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)),
    let G := ControlledSchur.gram σ.matrix U;
      G.PosSemidef ∧ (∀ x, G x x = 1) ∧ reconstructedSix G = G ∧
      sixPT G = P523.ptRight G ∧
      (∀ A : CMatrix Path Path,
        partialTraceRight (ControlledSchur.controlled U * (A ⊗ₖ σ.matrix) *
          (ControlledSchur.controlled U)ᴴ) =
            krausMap (ControlledSchur.channel σ U hU).operator A) ∧
      (∀ A : CMatrix Path Path,
        krausMap (ControlledSchur.channel σ U hU).operator A = ControlledSchur.schur G A) ∧
      (∀ A : CMatrix Path Path, Matrix.trace (ControlledSchur.schur G A) = Matrix.trace A) ∧
      (∀ (K : Type u) [Fintype K] [DecidableEq K]
        (B : CMatrix (Path × K) (Path × K)), B.PosSemidef →
          (matrixAmplification (ControlledSchur.schur G) B).PosSemidef) ∧
      (P598.SeparableOperation G ↔ (sixPT G).PosSemidef) ∧
      (P598.SeparableOperation G ↔ P598.Nonentangling G) ∧
      ((∀ x y, x ≠ y → ‖G x y‖ ≤ (1 / 3 : ℝ)) →
        P598.SeparableOperation G ∧ P598.Nonentangling G) ∧
      (SchurDual.schurHS G).adjoint = SchurDual.schurHS (SchurDual.conjugateKernel G) ∧
      (∀ x y, (SchurDual.schurHS G).adjoint (SchurDual.matrixUnit x y) =
        star (Matrix.trace (σ.matrix * (U y)ᴴ * U x)) • SchurDual.matrixUnit x y) ∧
      (∀ x y μ, (SchurDual.schurHS G).adjoint (SchurDual.matrixUnit x y) =
        μ • SchurDual.matrixUnit x y ↔ μ = star (G x y)) ∧
      (∀ x y, (SchurDual.schurHS G).adjoint (SchurDual.matrixUnit x y) =
        SchurDual.matrixUnit x y ↔ G x y = 1) ∧
      (∀ x y, (∃ μ : ℂ, ‖μ‖ = 1 ∧ (SchurDual.schurHS G).adjoint
        (SchurDual.matrixUnit x y) = μ • SchurDual.matrixUnit x y) ↔ ‖G x y‖ = 1)

theorem controlledMediatorLaw_proved : ControlledMediatorLaw := by
  intro M _ _ σ U hU
  exact MediationRoutes.controlled_return σ U hU

/-- Full quantified statement of `MT.classification_return`; transparent and independently applicable. -/
def TypedClassificationLaw : Prop :=
  ∀ {M : Type u} [Fintype M] [DecidableEq M]
(σ : Density M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (x y : Path) (δ : ℝ),
    ((classificationTuple σ U hU x y δ).1 ↔ (classificationTuple σ U hU x y δ).2.1) ∧
        ((classificationTuple σ U hU x y δ).2.2.1 ↔
          ¬ (classificationTuple σ U hU x y δ).2.1)

theorem typedClassificationLaw_proved : TypedClassificationLaw := by
  intro M _ _ σ U hU x y δ
  exact MediationRoutes.classification_return σ U hU x y δ

/-- Full quantified statement of `MT.uniform_absolute_threshold`; transparent and independently applicable. -/
def AbsolutePPTThresholdLaw : Prop :=
  ∀ (r φ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
    (UniformPhase.pt r (UniformPhase.phase φ)).PosSemidef ↔
          r ≤ 1 / (1 + 2 * |Real.sin (φ / 2)|)

theorem absolutePPTThresholdLaw_proved : AbsolutePPTThresholdLaw := by
  intro r φ hr0 hr1
  exact MediationRoutes.uniform_absolute_threshold r φ hr0 hr1

/-- Full quantified statement of `MT.uniform_operation_threshold`; transparent and independently applicable. -/
def AbsoluteSEPThresholdLaw : Prop :=
  ∀ (r φ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
    P598.SeparableOperation (P567.pairNative (UniformPhase.gram r (UniformPhase.phase φ))) ↔
          r ≤ 1 / (1 + 2 * |Real.sin (φ / 2)|)

theorem absoluteSEPThresholdLaw_proved : AbsoluteSEPThresholdLaw := by
  intro r φ hr0 hr1
  exact MediationRoutes.uniform_operation_threshold r φ hr0 hr1

/-- Full quantified statement of `MT.record_return`; transparent and independently applicable. -/
def RecordImplicationLaw : Prop :=
  ∀ {n : ℕ} {F : Fin n → Type u}
    [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
(u : ∀ k, F k → ℂ) (hu : ∀ k, P579.Normalized (u k))
    (z : Path → ℂ) (hz : ∀ x, star (z x)*z x = 1)
    (U : ∀ k, Path → CMatrix (F k) (F k)) (hU : ∀ k x, IsEncoding (U k x))
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδhalf : δ < 1/2),
    ((2 * Real.sqrt (δ * (1-δ)) ≤ (1/3 : ℝ)) →
        (∀ x y : Path,
          finProdFinEquiv (m := 2) (n := 2) x < finProdFinEquiv (m := 2) (n := 2) y →
          ∃ S : Finset (Fin n), Records.FragmentPOVMEligibility.povmEligible
            (P2545.observedKet u U S x) (P2545.observedKet u U S y) δ) →
        P598.SeparableOperation (P2545.actualGram u z U) ∧
          P598.Nonentangling (P2545.actualGram u z U)) ∧
      (∀ (r φ : ℝ), 0 ≤ r → r ≤ 1 →
        P2545.actualGram u z U = P567.pairNative (UniformPhase.gram r (UniformPhase.phase φ)) →
        ∀ (S : Finset (Fin n)) (x y : Path), x ≠ y →
        ∀ E : CMatrix ((k : S) → F k.val) ((k : S) → F k.val),
        P579.LegalEffect E →
        Records.FragmentPOVMEligibility.effectError E
          (P2545.observedKet u U S x) (P2545.observedKet u U S y) ≤ δ →
        (2 * Real.sqrt (δ * (1-δ)) ≤ 1/(1+2*|Real.sin (φ/2)|)) →
        P598.SeparableOperation (P2545.actualGram u z U) ∧
          P598.Nonentangling (P2545.actualGram u z U)) ∧
      (∀ (S : Finset (Fin n)) (x y : Path), x ≠ y →
        ∀ E : CMatrix ((k : S) → F k.val) ((k : S) → F k.val),
        P579.LegalEffect E →
        Records.FragmentPOVMEligibility.effectError E
          (P2545.observedKet u U S x) (P2545.observedKet u U S y) ≤ δ →
        ‖P2545.actualGram u z U x y‖ ≤
          ‖P579.pairing (P2545.observedKet u U S x) (P2545.observedKet u U S y)‖ ∧
        ‖P579.pairing (P2545.observedKet u U S x) (P2545.observedKet u U S y)‖ ≤
          2*Real.sqrt (δ*(1-δ)))

theorem recordImplicationLaw_proved : RecordImplicationLaw := by
  intro n F _ _ u hu z hz U hU δ hδ0 hδhalf
  exact MediationRoutes.record_return u hu z hz U hU δ hδ0 hδhalf

/-- Full quantified statement of `MT.route_return`; transparent and independently applicable. -/
def ConditionalVarianceLaw : Prop :=
  ∀ {I : Type u} {A : Type v} {B : Type w}
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B]
(labels : I → A) (ρ : Density I) (s : A → ℝ)
    (R : RecordChannel A B) (d : B → ℝ) (c₀ c₁ κ lo hi : ℝ)
    (hs : ∀ a, lo ≤ s a ∧ s a ≤ hi) (hd : ∀ b, lo ≤ d b ∧ d b ≤ hi),
    let p := sectorLaw labels ρ;
      defect p s (quadratic c₀ c₁ κ) = (κ/2)*variance p s ∧
      sectorLaw labels (ρ.pinch labels) = p ∧
      variance (sectorLaw labels (ρ.pinch labels)) s = variance p s ∧
      defect (sectorLaw labels (ρ.pinch labels)) s (quadratic c₀ c₁ κ) =
        defect p s (quadratic c₀ c₁ κ) ∧
      (∀ b (hb : 0 < reportMass p R b),
        sectorLaw labels (conditionedDensity labels R b ρ hb) = posterior p R b hb) ∧
      ((∀ b a, 0 < joint p R b a → s a = d b) →
        ∀ b (hb : 0 < reportMass p R b),
          variance (sectorLaw labels (conditionedDensity labels R b ρ hb)) s = 0 ∧
          defect (sectorLaw labels (conditionedDensity labels R b ρ hb)) s (quadratic c₀ c₁ κ) = 0) ∧
      ((∀ b a, 0 < joint p R b a → s a = d b) → Function.Injective s →
        ∀ b (hb : 0 < reportMass p R b),
          CenterPure (sectorLaw labels (conditionedDensity labels R b ρ hb))) ∧
      (∀ b (hb : 0 < reportMass p R b),
        variance (sectorLaw labels (conditionedDensity labels R b ρ hb)) s ≤
          (hi-lo)^2 * posteriorError p R s d b hb ∧
        |defect (sectorLaw labels (conditionedDensity labels R b ρ hb)) s (quadratic c₀ c₁ κ)| ≤
          (|κ|/2)*(hi-lo)^2 * posteriorError p R s d b hb)

theorem conditionalVarianceLaw_proved : ConditionalVarianceLaw := by
  intro I A B _ _ _ _ _ labels ρ s R d c₀ c₁ κ lo hi hs hd
  exact MediationRoutes.route_return labels ρ s R d c₀ c₁ κ lo hi hs hd

/-- Full quantified statement of `MT.physical_quadratic_return`; transparent and independently applicable. -/
def PhysicalQuadraticLaw : Prop :=
  ∀ {I A K : Type u} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype K] [DecidableEq K]
    (labels : I → A) (ρ : Density I) (τ : Density K) (s : A → ℝ)
    (V : ℝ → CMatrix K K) (O : CMatrix K K) (hO : O.IsHermitian)
    (hV : ∀ a, IsEncoding (V (s a)))
    (hVm : IsEncoding (V (mean (sectorLaw labels ρ) s))) (c₀ c₁ κ : ℝ)
    (hsector : ∀ a, response τ V O (s a) = quadratic c₀ c₁ κ (s a))
    (hmean : response τ V O (mean (sectorLaw labels ρ) s) =
      quadratic c₀ c₁ κ (mean (sectorLaw labels ρ) s)),
    (Matrix.trace (((1 : CMatrix I I) ⊗ₖ O) *
          (probeOutput ρ τ (fun i => V (s (labels i))) (fun i => hV (labels i))).matrix)).re -
        (Matrix.trace (O * (τ.encode (V (mean (sectorLaw labels ρ) s)) hVm).matrix)).re =
          (κ/2) * variance (sectorLaw labels ρ) s

theorem physicalQuadraticLaw_proved : PhysicalQuadraticLaw := by
  intro I A K _ _ _ _ _ _ labels ρ τ s V O hO hV hVm c₀ c₁ κ hsector hmean
  exact MediationRoutes.physical_quadratic_return labels ρ τ s V O hO hV hVm c₀ c₁ κ hsector hmean

/-- Full quantified statement of `MT.physical_resolved_return`; transparent and independently applicable. -/
def PhysicalResolvedLaw : Prop :=
  ∀ {I A B K : Type u} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype B] [Fintype K] [DecidableEq K]
    (labels : I → A) (ρ : Density I) (τ : Density K) (s : A → ℝ)
    (R : RecordChannel A B) (d : B → ℝ)
    (hr : ∀ b a, 0 < joint (sectorLaw labels ρ) R b a → s a = d b)
    (b : B) (hb : 0 < reportMass (sectorLaw labels ρ) R b)
    (V : ℝ → CMatrix K K) (O : CMatrix K K),
    branchGap labels R b ρ hb τ s V O = 0

theorem physicalResolvedLaw_proved : PhysicalResolvedLaw := by
  intro I A B K _ _ _ _ _ _ _ labels ρ τ s R d hr b hb V O
  exact MediationRoutes.physical_resolved_return labels ρ τ s R d hr b hb V O

/-- Full quantified statement of `MT.physical_taylor_return`; transparent and independently applicable. -/
def TaylorExtensionLaw : Prop :=
  ∀ {I A K : Type u} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype K] [DecidableEq K]
    (labels : I → A) (ρ : Density I) (τ : Density K) (s : A → ℝ)
    (V : ℝ → CMatrix K K) (O : CMatrix K K) (hO : O.IsHermitian)
    (hV : ∀ z ∈ Routes.TaylorRemainder.sourceHull s, IsEncoding (V z))
    (κ C : ℝ) (hC : 0 ≤ C) (N : Set ℝ) (hN : IsOpen N)
    (hhull : Routes.TaylorRemainder.sourceHull s ⊆ N)
    (hf : ContDiffOn ℝ 2 (response τ V O) N)
    (hcurv : ∀ t ∈ Routes.TaylorRemainder.sourceHull s,
      |deriv (deriv (response τ V O)) t - κ| ≤ C * |t - mean (sectorLaw labels ρ) s|),
    |(actualReadout ρ τ (fun i => V (s (labels i))) O -
          response τ V O (mean (sectorLaw labels ρ) s)) -
            (κ/2)*variance (sectorLaw labels ρ) s| ≤
          (C/6)*Routes.TaylorRemainder.thirdMoment (sectorLaw labels ρ) s

theorem taylorExtensionLaw_proved : TaylorExtensionLaw := by
  intro I A K _ _ _ _ _ _ labels ρ τ s V O hO hV κ C hC N hN hhull hf hcurv
  exact MediationRoutes.physical_taylor_return labels ρ τ s V O hO hV κ C hC N hN hhull hf hcurv

/-- Full quantified statement of `MT.commuting_static_return`; transparent and independently applicable. -/
def StaticPackageExtensionLaw : Prop :=
  ∀ {R : Type u} [Ring R] (G Q T : R)
    (hcomm : G*Q = Q*G),
    G*T*Q-Q*T*G = (G*T-T*G)*Q-(Q*T-T*Q)*G

theorem staticPackageExtensionLaw_proved : StaticPackageExtensionLaw := by
  intro R _ G Q T hcomm
  exact MediationRoutes.commuting_static_return G Q T hcomm

/-- Full quantified statement of `MT.nested_tower_return`; transparent and independently applicable. -/
def NestedTowerExtensionLaw : Prop :=
  ∀ {Z X Y : Type u} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]
    (T : ReachedTower Z X Y) (A B : StochasticKernel Z Z) (U : BlockLift Z X T.fine),
    T.sequentialRouteViaMacro A B U = T.sequentialRoute A B U ∧
        T.routeDifference A B U = T.closedFormDifference A B U ∧
        mismatch T A B U ≤ prototypeMisfit T A U * relativeExposure T B ∧
        prototypeMisfit T A U * relativeExposure T B ≤
          prototypeMisfit T A U * ordinaryExposure T B

theorem nestedTowerExtensionLaw_proved : NestedTowerExtensionLaw := by
  intro Z X Y _ _ _ _ _ _ T A B U
  exact MediationRoutes.nested_tower_return T A B U

/-- Full quantified statement of `MT.multirung_return`; transparent and independently applicable. -/
def MultirungExtensionLaw : Prop :=
  ∀ {Z X : Type u} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    {f : ReachedLens Z X} (T : Tower Z f),
    T.macroRoute.val = T.lower.sequentialRoute f.qKernel ∧
        kernelListSum (T.lower.localRouteTerms f.qKernel) = T.lower.routeDifference f.qKernel ∧
        rowTVNorm (T.lower.routeDifference f.qKernel) ≤ termBudget (T.lower.localRouteTerms f.qKernel) ∧
        termBudget (T.lower.localRouteTerms f.qKernel) ≤ localProductBudget (T.budgets f.stochasticKernel) ∧
        (T.lower.localRouteTerms f.qKernel).length = T.insertionCount ∧
        (T.budgets f.stochasticKernel).length = T.insertionCount

theorem multirungExtensionLaw_proved : MultirungExtensionLaw := by
  intro Z X _ _ _ _ f T
  exact MediationRoutes.multirung_return T

/-- Full quantified statement of `MT.switch_return`; transparent and independently applicable. -/
def SwitchExtensionLaw : Prop :=
  ∀ {α : Type u} (p : ℕ → Routes.SwitchBudget.Package α)
    (trajectory : ℕ → α) (hstep : ∀ n, trajectory (n+1) = (p n).step (trajectory n))
    (n : ℕ),
    Routes.SwitchBudget.stateChanges trajectory (n+1) ≤ 1 + Routes.SwitchBudget.switches p n

theorem switchExtensionLaw_proved : SwitchExtensionLaw := by
  intro α p trajectory hstep n
  exact MediationRoutes.switch_return p trajectory hstep n

/-- Full quantified statement of `MT.ideal_record_return`; transparent and independently applicable. -/
def IdealRecordExtensionLaw : Prop :=
  ∀ {n : ℕ} {F : Fin n → Type u}
    [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (a : ∀ i, Path → F i → ℂ) (ha : ∀ i z, normalized (a i z))
    (x y : Path) (hxy : x ≠ y) {δ : ℝ} (hδ : δ < 1/2) (b : ℕ),
    targetDistance (registerPublic (selectedBlocks a x y δ))
          (owner (selectedBlocks a x y δ)) (pathLabel x y) = (measuredRedundancy a x y δ : ℕ∞) ∧
        (ProgramErasureDecodable (selectedBlocks a x y δ) (pathLabel x y) b ↔
          b+1 ≤ measuredRedundancy a x y δ) ∧
        (ProgramCorruptionDecodable (selectedBlocks a x y δ) (pathLabel x y) b ↔
          2*b+1 ≤ measuredRedundancy a x y δ)

theorem idealRecordExtensionLaw_proved : IdealRecordExtensionLaw := by
  intro n F _ _ a ha x y hxy δ hδ b
  exact MediationRoutes.ideal_record_return a ha x y hxy hδ b

/-- Full quantified statement of `MT.noisy_born_return`; transparent and independently applicable. -/
def BornNoiseExtensionLaw : Prop :=
  ∀ {M : ℕ} {H : Fin M → Type u}
    [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    (ρ : Bool → ∀ i, Density (H i)) (E : ∀ i, Bool → CMatrix (H i) (H i))
    (hE : ∀ i b, (E i b).PosSemidef) (hcomplete : ∀ i, E i false + E i true = 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1/2)
    (p : Bool → ℝ≥0) (hp : ∀ x, p x ≤ 1) (hpδ : ∀ x, (p x : ℝ) ≤ δ)
    (hactual : ∀ x i, P768ProductBinaryBorn.localMass (ρ x) E i (!x) = (p x : ℝ)),
    ∀ x,
          (P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x).map
            (NoisyRecords.errorCount x (P776BornMeasureDecoder.votes M)) =
            (PMF.binomial (p x) (hp x) M).toMeasure ∧
          P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x
            (P661NoiseComposition.majorityError x (P776BornMeasureDecoder.votes M)) =
            P661NoiseComposition.binomialTail M x (p x) ∧
          (P776BornMeasureDecoder.targetMeasure ρ E hE hcomplete x).real
            (P661NoiseComposition.majorityError x (P776BornMeasureDecoder.votes M)) ≤
            Real.exp (-2*(M : ℝ)*(1/2-δ)^2)

theorem bornNoiseExtensionLaw_proved : BornNoiseExtensionLaw := by
  intro M H _ _ ρ E hE hcomplete δ hδ0 hδ p hp hpδ hactual
  exact MediationRoutes.noisy_born_return ρ E hE hcomplete hδ0 hδ p hp hpδ hactual

def SamePairCountercontrol : Prop :=
  Classification.HasBinaryRecord (Classification.onePairConditional (0,0))
      (Classification.onePairConditional (1,1)) 0 ∧
    ¬ Classification.SeparableMatrix Classification.onePairOutput.matrix ∧
    Classification.onePairNegativeEigenvalue < 0 ∧ Classification.onePairEigenvector ≠ 0 ∧
    Classification.partialTranspose Classification.onePairOutput.matrix *ᵥ Classification.onePairEigenvector =
      (Classification.onePairNegativeEigenvalue : ℂ) • Classification.onePairEigenvector

theorem samePairCountercontrol_proved : SamePairCountercontrol :=
  MediationRoutes.one_pair_record_entangled_control

open OperatorAlgebra.TotalFiniteNormalForm

/-- Arbitrary represented-algebra extraction, exposing actual matrix and center
assertions rather than nonemptiness of a desired-law record. -/
def ArbitraryClassificationLaw : Prop :=
  ∀ {H : Type u} [Fintype H] [DecidableEq H]
    (A : StarSubalgebra ℂ (CMatrix H H)),
    ∃ (S : SectorData A) (U : CMatrix H S.B),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ a : A, Uᴴ * (a : CMatrix H H) * U =
        NormalForm.leftHom (fun i => Fin (S.d i)) (fun i => Fin (S.m i)) (S.Q a)) ∧
      (∀ N : OperatorAlgebra.CentralOrthogonalSectors.ProductAlgebra S.d,
        (S.Q.symm N : CMatrix H H) =
          U * NormalForm.leftHom (fun i => Fin (S.d i)) (fun i => Fin (S.m i)) N * Uᴴ) ∧
      (∀ T : CMatrix H H,
        OperatorAlgebra.NativeMatrixNormalForm.OriginalMatrixCommutes A T ↔
        ∃ N : ∀ i, CMatrix (Fin (S.m i)) (Fin (S.m i)),
          T = U * NormalForm.rightHom (fun i => Fin (S.d i)) (fun i => Fin (S.m i)) N * Uᴴ) ∧
      @Module.finrank ℂ (Subalgebra.center ℂ A.toSubalgebra) inferInstance
        (Subalgebra.toSemiring (Subalgebra.center ℂ A.toSubalgebra)).toAddCommMonoid inferInstance = S.n ∧
      ((∃ O : CMatrix S.B S.B, O.IsHermitian ∧ ¬ Strictness.Factors Sigma.fst O) ↔
        2 ≤ S.n) ∧
      A.toSubalgebra ⊔ Subalgebra.centralizer ℂ (A.toSubalgebra : Set (CMatrix H H)) =
        Subalgebra.centralizer ℂ
          (NormalForm.ambientCenter A.toSubalgebra : Set (CMatrix H H))

theorem arbitraryClassificationLaw_proved : ArbitraryClassificationLaw := by
  intro H _ _ A
  obtain ⟨S, ⟨C⟩, hc, hs, hj⟩ := CodeObservability.arbitrary_represented_frame A
  exact ⟨S, C.U, C.U_left, C.U_right, C.compression, C.expansion, C.commutant, hc, hs, hj⟩

/-- The actual arbitrary physical encoder is connected to the classifier's
normal carrier, including both strong recovery algebras and exact return to V. -/
def ArbitraryRecoveryLaw : Prop :=
  ∀ {H : Type u} [Fintype H] [DecidableEq H]
    {P Q : Type v} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (A : StarSubalgebra ℂ (CMatrix H H)) (V : CMatrix (P × Q) H)
    (hV : IsEncoding V)
    (hL : ∀ a : A, AbstractRecovery.Left V (a : CMatrix H H))
    (hR : ∀ T : CMatrix H H,
      OperatorAlgebra.NativeMatrixNormalForm.OriginalMatrixCommutes A T →
        AbstractRecovery.Right V T),
    ∃ (S : SectorData A) (T : CMatrix H S.B),
      IsEncoding T ∧ T * Tᴴ = 1 ∧ IsEncoding (V * T) ∧
      AbstractRecovery.LeftAlgebra (V * T) ∧
      AbstractRecovery.RightAlgebra (V * T) ∧ V = (V * T) * Tᴴ

theorem arbitraryRecoveryLaw_proved : ArbitraryRecoveryLaw := by
  intro H _ _ P Q _ _ _ _ A V hV hL hR
  obtain ⟨S, C, hi, hl, hr, he⟩ :=
    CodeObservability.arbitrary_complementary_code_frame A V hV hL hR
  exact ⟨S, C.U, C.U_left, C.U_right, hi, hl, hr, he⟩

section WitnessAssertions
open Mediation.SevenWitnesses Mediation.UniformFragmentClassification

/-- Explicit physical data and mathematical readouts at a frozen uniform row.
There is no `Nonempty UniformRecord` assertion in this proposition. -/
def UniformWitnessReturn (n : ℕ) (r δ : ℝ) (R : ℕ) (ν β : ℝ)
    (entTag : EntTag) (spinTag : SpinTag) : Prop :=
  ∃ (hr0 : 0 < r) (hr1 : r < 1)
    (reference : Fin n → FragmentSpace r hr0.le hr1.le)
    (unitary : Fin n → Fin 4 → CMatrix (FragmentSpace r hr0.le hr1.le)
      (FragmentSpace r hr0.le hr1.le)),
    (∀ k x, (unitary k x)ᴴ * unitary k x = 1 ∧ unitary k x * (unitary k x)ᴴ = 1) ∧
    (∀ k, ControlledSchur.gram (Density.basis (reference k)).matrix (unitary k) =
      UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) ∧
    (∀ k x, normalized (conditionalKet reference unitary k x)) ∧
    (∀ k, ‖pairing (conditionalKet reference unitary k leftPath)
      (conditionalKet reference unitary k rightPath)‖ = r) ∧
    nativeGram reference unitary = CHSH.uniformGram (r ^ n) ∧
    nativeOutput reference unitary = CHSH.rho (r ^ n) ∧
    flatOutput reference unitary = UniformPhase.state (r ^ n) (UniformPhase.phase Real.pi) ∧
    negativity (TwoQubit.partialTranspose (flatOutput reference unitary)) = ν ∧
    entSemantics entTag (nativeGram reference unitary) ∧
    IsGreatest (actualBornValues reference unitary) β ∧
    spinSemantics spinTag (actualBornValues reference unitary) ∧
    measuredRedundancy (conditionalKet reference unitary) leftPath rightPath δ = R ∧
    (∀ m, globalFeasible reference unitary δ m ↔ m ≤ R)

/-- Actual coherent and mixed-Pauli Grams, spin maxima, zero records and local
protocols. These are mathematical assertions, not output-record nonemptiness. -/
def CoherentPauliReturns : Prop :=
  (ControlledSchur.gram coherentEnvironment.matrix coherentBranch =
      (UniformPhase.gram 1 (UniformPhase.phase 0)).submatrix flat flat) ∧
  coherentOutput = (Classification.plusDensity.tensor Classification.plusDensity).matrix ∧
  P598.SeparableOperation (ControlledSchur.gram coherentEnvironment.matrix coherentBranch) ∧
  IsGreatest (physicalSpinValues coherentOutput) 2 ∧
  (∀ δ, δ < 1 / 2 → oneFragmentRedundancy
    (coherentConditional leftPath) (coherentConditional rightPath) δ = 0) ∧
  (∀ δ, δ < 1 / 2 → ¬ Classification.HasBinaryRecord
    (coherentConditional leftPath) (coherentConditional rightPath) δ) ∧
  LocalComplete localIdentity ∧ LocalComplete localIdentity ∧
  (∀ A : CMatrix MediationRoutes.Path MediationRoutes.Path,
    controlledMatrixOutput coherentEnvironment coherentBranch A =
      twoPartyAction localIdentity localIdentity A) ∧
  ControlledSchur.gram Classification.mixedEnvironment.matrix Classification.pauliBranch = 1 ∧
  (∀ x, (Classification.pauliConditional x).matrix = Classification.mixedEnvironment.matrix) ∧
  mixedPauliOutput = (1 / 4 : ℝ) • (1 : CMatrix MediationRoutes.Path MediationRoutes.Path) ∧
  P598.SeparableOperation
    (ControlledSchur.gram Classification.mixedEnvironment.matrix Classification.pauliBranch) ∧
  IsGreatest (physicalSpinValues mixedPauliOutput) 0 ∧
  (∀ δ, δ < 1 / 2 → oneFragmentRedundancy
    (Classification.pauliConditional leftPath) (Classification.pauliConditional rightPath) δ = 0) ∧
  (∀ δ, δ < 1 / 2 → ¬ Classification.HasBinaryRecord
    (Classification.pauliConditional leftPath) (Classification.pauliConditional rightPath) δ) ∧
  LocalComplete localComputational ∧ LocalComplete localComputational ∧
  (∀ A : CMatrix MediationRoutes.Path MediationRoutes.Path,
    controlledMatrixOutput Classification.mixedEnvironment Classification.pauliBranch A =
      twoPartyAction localComputational localComputational A)

/-- All seven accepted frozen rows, exposing their actual readouts. -/
def SevenWitnessAssertions : Prop :=
  UniformWitnessReturn 1 (1/2) (1/100) 0 (1/8) (Real.sqrt 2) .ent .localBound ∧
  UniformWitnessReturn 1 (4/5) (1/100) 0 (7/20) (8*Real.sqrt 2/5) .ent .violation ∧
  CoherentPauliReturns ∧
  UniformWitnessReturn 11 (9/10) (1/100) 0 0 (2*Real.sqrt 2*(9/10)^11) .sep .localBound ∧
  UniformWitnessReturn 11 (9/10) (1/20) 1 0 (2*Real.sqrt 2*(9/10)^11) .sep .localBound ∧
  UniformWitnessReturn 22 (9/10) (1/20) 2 0 (2*Real.sqrt 2*(9/10)^22) .sep .localBound

theorem sevenWitnessAssertions_proved : SevenWitnessAssertions := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := MediationRoutes.seven_classifications
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨C⟩ := h1
    exact ⟨C.r_pos, C.r_lt_one, C.reference, C.unitary, C.twoSided, C.localSource,
      C.normalizedBranches, C.overlap, C.gram, C.output, C.flatOutputReturn,
      C.negativityReturn, C.entReturn, C.spinMaximum, C.spinReturn, C.records, C.globalMaximum⟩
  · obtain ⟨C⟩ := h2
    exact ⟨C.r_pos, C.r_lt_one, C.reference, C.unitary, C.twoSided, C.localSource,
      C.normalizedBranches, C.overlap, C.gram, C.output, C.flatOutputReturn,
      C.negativityReturn, C.entReturn, C.spinMaximum, C.spinReturn, C.records, C.globalMaximum⟩
  · obtain ⟨C⟩ := h3
    obtain ⟨D⟩ := h4
    exact ⟨C.gram, C.outputProduct, C.entReturn, C.spinMaximum, C.records, C.noBinaryRecord,
      C.leftProtocolComplete, C.rightProtocolComplete, C.protocolReturn,
      D.gram, D.allConditional, D.output, D.entReturn, D.spinMaximum, D.records, D.noBinaryRecord,
      D.leftProtocolComplete, D.rightProtocolComplete, D.protocolReturn⟩
  · obtain ⟨C⟩ := h5
    exact ⟨C.r_pos, C.r_lt_one, C.reference, C.unitary, C.twoSided, C.localSource,
      C.normalizedBranches, C.overlap, C.gram, C.output, C.flatOutputReturn,
      C.negativityReturn, C.entReturn, C.spinMaximum, C.spinReturn, C.records, C.globalMaximum⟩
  · obtain ⟨C⟩ := h6
    exact ⟨C.r_pos, C.r_lt_one, C.reference, C.unitary, C.twoSided, C.localSource,
      C.normalizedBranches, C.overlap, C.gram, C.output, C.flatOutputReturn,
      C.negativityReturn, C.entReturn, C.spinMaximum, C.spinReturn, C.records, C.globalMaximum⟩
  · obtain ⟨C⟩ := h7
    exact ⟨C.r_pos, C.r_lt_one, C.reference, C.unitary, C.twoSided, C.localSource,
      C.normalizedBranches, C.overlap, C.gram, C.output, C.flatOutputReturn,
      C.negativityReturn, C.entReturn, C.spinMaximum, C.spinReturn, C.records, C.globalMaximum⟩
end WitnessAssertions

/-- Component 1 with ALL its conditional branches independently quantified.
The arbitrary-algebra statement does not assume classification; the future
closure statement uses actual future q-visible readout; nonlinear target and
linear residual conclusions keep their separate hypotheses. -/
def CodeComponent : Prop :=
  ArbitraryClassificationLaw.{u} ∧ ArbitraryRecoveryLaw.{u,v} ∧
  NormalCodeLaw.{u,v} ∧ CodeExtractionLaw.{u,v} ∧ PairingRefinementLaw.{u,v} ∧ StrictnessLaw.{u,v} ∧
  RelativeParentLaw.{u} ∧ LinearRepairLaw.{u} ∧ InvariantProtocolLaw.{u} ∧
  TargetBlindnessLaw.{u} ∧ FutureVisibilityLaw.{u} ∧ PhysicalFamilyLaw

theorem codeComponent_proved : CodeComponent.{u,v} :=
  ⟨arbitraryClassificationLaw_proved, arbitraryRecoveryLaw_proved,
    normalCodeLaw_proved, codeExtractionLaw_proved, pairingRefinementLaw_proved, strictnessLaw_proved,
    relativeParentLaw_proved, linearRepairLaw_proved, invariantProtocolLaw_proved,
    targetBlindnessLaw_proved, futureVisibilityLaw_proved, physicalFamilyLaw_proved⟩

/-- Component 2 uses the supported c1 law and a separately normalized c2
ensemble. The fixed census and every typed move decision retain their scopes.
No formal partition split is used to infer any orbit verdict. -/
def ModularReplicaComponent : Prop :=
  ModularCompatibilityLaw.{u,v,w,z} ∧ CapacityBaseLaw.{u,v,w,z} ∧
  CapacityCurveLaw.{u,v,w,z} ∧ CapacityDerivativeLaw.{u,v,w,z} ∧
  SoftminGapGradientLaw.{u,v} ∧ SoftminAllRegimesLaw.{u} ∧
  NormalizedReplicaLaw.{u,v} ∧ NormalizedGapLaw.{u,v} ∧ TropicalGluingLaw.{u} ∧
  PinnedCensusLaw ∧ FrozenMoveLaw ∧ MoveSoundnessLaw.{u} ∧ SplitOrbitControl

theorem modularReplicaComponent_proved : ModularReplicaComponent.{u,v,w,z} :=
  ⟨modularCompatibilityLaw_proved, capacityBaseLaw_proved, capacityCurveLaw_proved,
    capacityDerivativeLaw_proved, softminGapGradientLaw_proved, softminAllRegimesLaw_proved,
    normalizedReplicaLaw_proved, normalizedGapLaw_proved, tropicalGluingLaw_proved,
    pinnedCensusLaw_proved, frozenMoveLaw_proved, moveSoundnessLaw_proved, splitOrbitControl_proved⟩

/-- Component 3 exposes actual Gram/dual/PPT/SEP mathematics, both scoped record
implications, the independent physical source instrument and its conditional
variance law, and all seven witnessed classifications as mathematical claims. -/
def MediationRoutesComponent : Prop :=
  ControlledMediatorLaw.{u} ∧ TypedClassificationLaw.{u} ∧
  AbsolutePPTThresholdLaw ∧ AbsoluteSEPThresholdLaw ∧ RecordImplicationLaw.{u} ∧
  ConditionalVarianceLaw.{u,v,w} ∧ PhysicalQuadraticLaw.{u} ∧ PhysicalResolvedLaw.{u} ∧
  SevenWitnessAssertions ∧ SamePairCountercontrol

theorem mediationRoutesComponent_proved : MediationRoutesComponent.{u,v,w} :=
  ⟨controlledMediatorLaw_proved, typedClassificationLaw_proved,
    absolutePPTThresholdLaw_proved, absoluteSEPThresholdLaw_proved, recordImplicationLaw_proved,
    conditionalVarianceLaw_proved, physicalQuadraticLaw_proved, physicalResolvedLaw_proved,
    sevenWitnessAssertions_proved, samePairCountercontrol_proved⟩

/-- The ORIGINAL finite conditional integration theorem. Each conjunct retains
all its universal finite-carrier/raw-input hypotheses; the conjunction adds no
common-model existence or cross-component adapter assumption. -/
theorem finite_integration :
    CodeComponent.{u,v} ∧ ModularReplicaComponent.{u,v,w,z} ∧
      MediationRoutesComponent.{u,v,w} :=
  ⟨codeComponent_proved, modularReplicaComponent_proved, mediationRoutesComponent_proved⟩

/-- Optional source-scoped T4/T9 exports: analytic source-hull Taylor coefficient
1/6; commuting STATIC packages; actual reached nested/multirung towers;
package-only switches; ideal code faults; and per-target iid Born noise. -/
def ScopedExtensions : Prop :=
  TaylorExtensionLaw.{u} ∧ StaticPackageExtensionLaw.{u} ∧
  NestedTowerExtensionLaw.{u} ∧ MultirungExtensionLaw.{u} ∧ SwitchExtensionLaw.{u} ∧
  IdealRecordExtensionLaw.{u} ∧ BornNoiseExtensionLaw.{u}

theorem scopedExtensions_proved : ScopedExtensions.{u} :=
  ⟨taylorExtensionLaw_proved, staticPackageExtensionLaw_proved,
    nestedTowerExtensionLaw_proved, multirungExtensionLaw_proved, switchExtensionLaw_proved,
    idealRecordExtensionLaw_proved, bornNoiseExtensionLaw_proved⟩

/-- The integration theorem and the distinct optional extensions, with their
original hypotheses visible in transparent universally quantified propositions. -/
theorem finite_integration_with_extensions :
    (CodeComponent.{u,v} ∧ ModularReplicaComponent.{u,v,w,z} ∧
      MediationRoutesComponent.{u,v,w}) ∧ ScopedExtensions.{u} :=
  ⟨finite_integration, scopedExtensions_proved⟩

end SixBirdsQGGR.Integration.FiniteTheorem
