import SixBirdsQGGR.Literature.SourceModeFockIsometry
import SixBirdsQGGR.Literature.CanonicalMomentumOrbit
import SixBirdsQGGR.Literature.ActualResponseFlatness
import SixBirdsQGGR.Literature.ActualSourceVersionReturn
import SixBirdsQGGR.Literature.ActualSourceSignalErrorReturn
import SixBirdsQGGR.Literature.ActualSourceFeedbackReturn
import SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn
import SixBirdsQGGR.Literature.ActualBareGlobalExteriorReturn
import SixBirdsQGGR.Literature.ActualNormalizedMeshReturn
import SixBirdsQGGR.Literature.MOVWTruncationReturn
import SixBirdsQGGR.Literature.CausalLocalityReturn
import SixBirdsQGGR.Mediation.SienickiChannelReturn

/-! P6509 SOURCE CANDIDATE ONLY. Original five-position scientific return.
ROOT alone compiles/audits; P6508 qualification is a dependency.
Every clause below expands to scientific equations/limits on actual models.
No source conclusion or target-equivalent field is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace Matrix Kronecker ComplexOrder SchwartzMap

namespace SixBirdsQGGR.Literature.OriginalLiteraturePositionReturn

universe uSource uIntervention

section AHSourceOccupationScope
open FiniteTimeScalarAdapter SourceModeFockIsometry

/-- Exact source-domain clause; see DERIVATION.md for the original consumer. -/
def AHSourceOccupation : Prop :=
  ∀ {R : ℝ} (A B : Source.Space)
    (hR : 0 < R) (hsep : 2*R < dist A B) (N : ℕ),
  inner ℂ
      (finiteEmbedding (finiteSource R A B (ActualOccupationWickReturn.ket N N)))
      (finiteEmbedding (balancedFinite (Source.packet R A) (Source.packet R B)
        (finiteSource R A B (ActualOccupationWickReturn.ket N N)))) = (N:ℂ)^2 ∧
    inner ℂ
      (finiteEmbedding (finiteSource R A B (ActualOccupationWickReturn.ket N N)))
      (finiteEmbedding (printedFinite (Source.packet R A) (Source.packet R B)
        (finiteSource R A B (ActualOccupationWickReturn.ket N N)))) = 0

theorem AHSourceOccupation_proved : AHSourceOccupation := by
  exact @SourceModeFockIsometry.actual_source_occupation_dictionary

end AHSourceOccupationScope

section AHCanonicalMomentumScope
open FiniteTimeScalarAdapter CompleteStationaryExchange StationaryExternalLegReturn StationaryWickOrbitReturn CanonicalMomentumOrbit

/-- Exact source-domain clause; see DERIVATION.md for the original consumer. -/
def AHCanonicalMomentum : Prop :=
  ∀ {m hbar speed G M R L : ℝ}
    (hm : 0 < m) (hh : 0 < hbar) (hc : 0 < speed) (hL : 0 ≤ L)
    (centers : Fin 4 → Source.Space) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (_hsep : 2*R < dist (centers i) (centers j)) (N : ℕ),
  fullLocalCanonicalOrbit .literal m hbar speed G M R L centers i j N=
      sourceQ m hbar speed N*
        (Momentum.sourceMomentumLine centers hG hM hR (div_pos (mul_pos hm hc) hh) hL i j)^2 ∧
    fullLocalCanonicalOrbit .hamiltonian m hbar speed G M R L centers i j N=
      -sourceQ m hbar speed N*
        (star (Momentum.sourceMomentumLine centers hG hM hR
          (div_pos (mul_pos hm hc) hh) hL i j))^2

theorem AHCanonicalMomentum_proved : AHCanonicalMomentum := by
  exact @CanonicalMomentumOrbit.actual_local_canonical_momentum_return

end AHCanonicalMomentumScope

section AHResponseWindowScope
open FiniteTimeScalarAdapter CompleteStationaryExchange HelmholtzCoordinateReturn ActualResponseFlatness

/-- Exact source-domain clause; see DERIVATION.md for the original consumer. -/
def AHResponseWindow : Prop :=
  ∀ {G M R gamma L : ℝ}
    (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hgamma : 0 < gamma)
    (hL : 0 < L) (hgammaR : 1 ≤ gamma*R) (htime : L ≤ 2*gamma*R^2)
    (i j : Fin 4) (hd : 4*R ≤ dist (centers i) (centers j)),
  ∃ q : ℝ, ∃ Fq : ℂ,
      0 ≤ q ∧ q ≤ gamma ∧ |q-gamma| ≤ 1/L ∧
      Tendsto (fun eps => Uniform.response gamma eps
        (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) q)
        (𝓝[>] (0:ℝ)) (𝓝 Fq) ∧
      Tendsto (fun eps => Uniform.response gamma eps
        (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) gamma)
        (𝓝[>] (0:ℝ)) (𝓝 (Coulomb.J G M R centers i j : ℂ)) ∧
      0 < Coulomb.J G M R centers i j ∧
      (1/2:ℝ) < ‖Fq-(Coulomb.J G M R centers i j : ℂ)‖ /
        Coulomb.J G M R centers i j

theorem AHResponseWindow_proved : AHResponseWindow := by
  exact @ActualResponseFlatness.actual_window_nonflat

end AHResponseWindowScope

section AHFreeMovingReadoutScope
open SourceModeFockIsometry ActualFreeOccupationReturn ActualFreePhysicalScaling FiniteTimeScalarAdapter ActualFreeSourceSymmetry ActualFreeReadoutWitness ActualSourceOperationReturn.PureNegativity ActualFreeReadoutWitness.Consumer ActualSourceVersionReturn

/-- Exact source-domain clause; see DERIVATION.md for the original consumer. -/
def AHFreeMovingReadout : Prop :=
  ∀ {m rho Delta d : ℝ}
    (hm : 0 < m) (hrho : 0 < rho) (hDelta : 2*rho<Delta) (hd : 2*rho<d)
    (theta : ℝ) (N : ℕ),
  let input := originalBranchPairs (rho/m) (Delta/m) (d/m)
    let U := freeUnitary m (-(theta/m))
    successProbability U (fun b r => U (input b r)) input N=1 ∧
    conditionalDeterminantReadout U (fun b r => U (input b r)) input N=0 ∧
    conditionalNegativity U (fun b r => U (input b r)) input N=0

theorem AHFreeMovingReadout_proved : AHFreeMovingReadout := by
  exact @ActualSourceVersionReturn.actual_b4_gravity_off_source

end AHFreeMovingReadoutScope

section AHReferenceUnitsScope
open ActualSourceSignalErrorReturn.PublishedReturn

/-- Exact source-domain clause; see DERIVATION.md for the original consumer. -/
def AHReferenceUnits : Prop :=
  ∀ (G m c hbar R T D : ℝ) (N : ℕ)
    (hc : c ≠ 0) (hh : hbar ≠ 0) (hR : R ≠ 0) (hD : D ≠ 0),
  (6/25:ℝ)*(N:ℝ)*(m*c*R/hbar)^3*(c*T/R)*
        (G*(N:ℝ)*m/(c^2*R))^2/(D/R) =
      6*G^2*m^2*((N:ℝ)*m)^3*R*T/(25*hbar^3*D)

theorem AHReferenceUnits_proved : AHReferenceUnits := by
  exact @ActualSourceSignalErrorReturn.PublishedReturn.original_eq84_factor

end AHReferenceUnitsScope

section AHFiniteSignalScope
open ActualFiniteRegulatorSourceNonzero ActualConnectedSourceReturn ActualSourceSignalErrorReturn ActualSourceSignalErrorReturn.PublishedReturn

/-- Exact source-domain clause; see DERIVATION.md for the original consumer. -/
def AHFiniteSignal : Prop :=
  ∀ {mu tau b d : ℝ}
    (hmu : 0 < mu) (htau : 0 < tau) (hd : 2 < d) (hb : d ≤ b)
    (Bminimum : ℝ) (N : ℕ) (hN : 1 ≤ N),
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
              (phasedReference P b d N z left right g)

theorem AHFiniteSignal_proved : AHFiniteSignal := by
  exact @ActualSourceSignalErrorReturn.PublishedReturn.sphere_source_published_signal_error

end AHFiniteSignalScope

section AHSharpCanonicalSourceScope
open ActualHeatLocalization FiniteTimeScalarAdapter ActualSharpSourceDomainReturn

/-- Exact source-domain clause; see DERIVATION.md for the original consumer. -/
def AHSharpCanonicalSource : Prop :=
  ∀ {mu R : ℝ}
    (hm : 0 < mu) (hR : 0 < R) (centers : Fin 4 → Space)
    (N : ℕ) (hN : 1 ≤ N) (q : Space),
  ¬ HasFiniteSharpNewtonSource mu R centers N q

theorem AHSharpCanonicalSource_proved : AHSharpCanonicalSource := by
  exact @ActualSharpSourceDomainReturn.original_sharp_no_finite_positive_newton_source

end AHSharpCanonicalSourceScope

section AHBareGlobalEventScope
open ActualPhysicalSourceKernel ActualPhysicalModeCompression ActualSourceOperatorHS ActualSourceOperatorHS.Exterior ActualUniformPairRemainder ActualOccupationEvolutionLimit BoundedVolterraEvolution DimensionIndependentPhysicalSectors
open ActualTwoVertexKernel hiding Space
open ActualBareGlobalExteriorReturn

/-- Exact source-domain clause; see DERIVATION.md for the original consumer. -/
def AHBareGlobalEvent : Prop :=
  ∀ {ι : Type*} {l : Filter ι}
    {c mu Lambda R T : ℝ} (hc : 0 < c) (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
    (hR : 0 < R) (hT : 0 < T) (hbar : ℝ) (hhbar : 0 < hbar) (g : ℝ) (hg : g ≠ 0)
    (centers : Fin 4 → Space)
    (hsep : ∀ a b : Fin 4,a ≠ b → 2*R < dist (centers a) (centers b))
    (B : ι → ℝ) (hB : ∀ i,0 < B i) (hBlim : Tendsto B l atTop)
    (eta : ∀ i,Cutoff (B i)) (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k,0 ≤ chi k ∧ chi k ≤ 1)
    (hband : ActualFirstPairInfrared.PositiveBand Lambda chi) (N : ℕ) (hN : 1 ≤ N),
  Tendsto (fun i =>
      let P := ActualConnectedSourceReturn.actualSourceCoefficients (c := c) (T := T)
        hmu hLambda chi hchi hchi01 hbar (physicalSource c R centers (eta i))
        (physicalSource_integrable hR (hB i) centers (eta i))
      ‖ActualGlobalEventReturn.totalSuccessfulSpin c mu hT.le hbar hhbar P
        (ActualPhysicalFourierState.sourcePacketModes R centers) N g‖^2) l (𝓝 0)

theorem AHBareGlobalEvent_proved : AHBareGlobalEvent.{uSource} := by
  exact @ActualBareGlobalExteriorReturn.original_bare_GLOBAL_success_tendsto_zero

end AHBareGlobalEventScope

section CausalInterventionReadoutScope
open CausalLocalityReturn CausalLocalityReturn.Support CausalLocalityReturn.Native

/-- Exact source-domain clause; see DERIVATION.md for the original consumer. -/
def CausalInterventionReadout : Prop :=
  ∀ (s : ℝ) (hs : s ≤ 5) (y : ℝ) (T : Set Site)
    (hterminal : ∀ v ∈ T, world.position v 5=y)
    (X : CMatrix H H) (hX : Generated net T X) (x : ℝ)
    (hspace : Support.Spacelike (s,x) (5,y))
    (R : Set Site) (hloc : ∀ v ∈ R, world.position v s=x)
    {J : Type*} [Fintype J] (K : J → CMatrix H H)
    (hK : ∀ j, Generated net R (K j)) (hTP : ∑ j, (K j)ᴴ * K j=1)
    (A : CMatrix H H),
  Matrix.trace (X * run net world (suffix s) (krausMap K A)) =
      Matrix.trace (X * run net world (suffix s) A)

theorem CausalInterventionReadout_proved : CausalInterventionReadout.{uIntervention} := by
  exact @CausalLocalityReturn.Native.actual_region_readout_independent

end CausalInterventionReadoutScope

section NoClassicalMediationScope
open Mediation CausalLocalityReturn.Native

/-- Exact source-domain clause; see DERIVATION.md for the original consumer. -/
def NoClassicalMediation : Prop :=
  ∀ (word : List ClassicalLetter)
    (p : FiniteGPTMediation.ClassicalState Bit),
  HermitianGPTSeparability.matrix (classicalWordOutput word p) ≠
      (output 1).marginalRight.matrix

theorem NoClassicalMediation_proved : NoClassicalMediation := by
  exact @CausalLocalityReturn.Native.no_general_classical_G_word

end NoClassicalMediationScope

section AHStaticSourceVersionScope
open SourceModeFockIsometry ActualFreeOccupationReturn ActualFreePhysicalScaling FiniteTimeScalarAdapter ActualFreeSourceSymmetry ActualFreeReadoutWitness ActualSourceOperationReturn.PureNegativity ActualFreeReadoutWitness.Consumer ActualSourceVersionReturn

def AHStaticSourceVersion : Prop :=
  ∀ (N : ℕ) (hN : 1≤N)
    {K : ℝ} (hK : 1000*((N:ℝ)+1)≤K),
  ∃ theta ∈ Icc (3*K^6) (4*K^6),0 < ‖actualDet (K^4) (K^6) (K^5) N theta‖ ∧
      (∀ t ∈ Icc (3*K^6) (4*K^6),
        ‖actualDet (K^4) (K^6) (K^5) N t‖≤‖actualDet (K^4) (K^6) (K^5) N theta‖) ∧
      ∃ epsilon > 0,∃ p > 0,∀ m : ℝ,0 < m →
        conditionalNegativity (freeUnitary m (-(theta/m)))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N=epsilon ∧
        conditionalDeterminantReadout (freeUnitary m (-(theta/m)))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N=epsilon ∧
        successProbability (freeUnitary m (-(theta/m)))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N=p ∧
        ‖conditionalSpin (freeUnitary m (-(theta/m)))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N‖=1 ∧
        (∀ branch,Orthonormal ℂ (originalBranchPairs (K^4/m) (K^6/m) (K^5/m) branch)) ∧
        (∀ i j : Fin 4,i≠j → 2*(K^4/m)<
          dist (Counterexample.collinearCenters (K^6/m) (K^5/m) i)
            (Counterexample.collinearCenters (K^6/m) (K^5/m) j)) ∧
        (∀ i j : Fin 4,∀ x y : Source.Space,
          x ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) i) (K^4/m) →
          y ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) j) (K^4/m) →
          dist x y < theta/m) ∧
        m*(K^4/m)=K^4 ∧ (theta/m)/(m*(K^4/m)^2)≤4/K^2

theorem AHStaticSourceVersion_proved : AHStaticSourceVersion := by
  exact @ActualSourceVersionReturn.local_v3_positive_timelike_negativity_all_mass
end AHStaticSourceVersionScope

section AHPhysicalSharpSourceScope
open ActualHeatLocalization FiniteTimeScalarAdapter ActualSharpSourceDomainReturn

def AHPhysicalSharpSource : Prop :=
  ∀ {mass c hbar R : ℝ}
    (hmass : 0 < mass) (hc : 0 < c) (hhbar : 0 < hbar) (hR : 0 < R)
    (centers : Fin 4 → Space) (N : ℕ) (hN : 1 ≤ N) (q : Space)
    (f : Fin 4 → Space → ℂ) (rho : Space → ℝ)
    (hf : ∀ j, AEStronglyMeasurable (f j) volume)
    (hrep : ∀ j (s : 𝓢(Space,ℂ)), HasCompactSupport (s:Space → ℂ) →
      LocalForm.sharpDistribution (mass*c/hbar) (Source.packet R (centers j)) s =
        ∫ x, s x*f j x)
    (hdom : ∀ᵐ x ∂volume, (hbar*c)*((N:ℝ)/4)*∑ j : Fin 4, ‖f j x‖^2 ≤ rho x),
  ENNReal.ofReal (R/((N:ℝ)*mass*c^2)) *
      (∫⁻ x, (ENNReal.ofReal (dist q x))⁻¹*ENNReal.ofReal (rho x)) = ⊤

theorem AHPhysicalSharpSource_proved : AHPhysicalSharpSource := by
  exact @ActualSharpSourceDomainReturn.original_eq88_source_magnitude_top
end AHPhysicalSharpSourceScope

section AHFlatFixedBoxReadoutScope
open FiniteTimeScalarAdapter ActualCellSourceReturn ActualPairOrbit ActualJointSourceContraction ActualFiniteSourceReadout FiniteExteriorBoxReturn ActualNormalizedMeshReturn ActualNormalizedMeshReturn.FixedBoxReturn

def AHFlatFixedBoxReadout : Prop :=
  ∀ {G M R m c hbar : ℝ} {centers : Fin 4 → Source.Space} (hG : 0  <  G) (hM : 0  <  M) (hR : 0  <  R) (hm : 0  <  m) (hc : 0  <  c)
    (hhbar : 0  <  hbar) (hweak : 3*G*M/R < c^2/4)
    (hsep : ∀ j k:Fin 4,j≠k → 2*R < dist (centers j) (centers k)) (N : ℕ) (T : ℝ),
  let ps := Geometry.meshPartition hR hsep
    let bs := ExteriorGeometry.boxMesh hR hsep
    let cells := fun n => actualSourceCells (ps n) hG hM hR hm hc hhbar hweak
    let ext := fun n => physicalExterior (ps n) (bs n) hG hM hR hm hc hhbar hweak
    let z := fun j => Scalar.continuumMoment G M R centers m c hbar T j
    ∀ hz : Readout.wordSpin N z≠0,
      (∀ n,(bs n).box=ExteriorGeometry.fixedBox R centers) ∧
      (∀ n (i : Fin (Geometry.meshCount hR hsep n+ExteriorGeometry.exteriorCount hR hsep n))
        (x : Source.Space),x∈(bs n).full.cell i → ∀ y∈(bs n).full.cell i,
          dist x y < Geometry.meshScale n) ∧
      negativity (TwoQubit.partialTranspose (Readout.wordDensity N z hz).matrix)=0 ∧
      ∃ n0:ℕ,∃ hp : ∀ n,0  <  boxSuccess (ps (n+n0)) hR (cells (n+n0)) (ext (n+n0)) N T,
        ∃ hmp : ∀ n,0  <  boxMovingSuccess (ps (n+n0)) hR
            (cells (n+n0)) (ext (n+n0)) m c hbar N T,
          Tendsto (fun n => (boxConditionalDensity (ps (n+n0)) hR
            (cells (n+n0)) (ext (n+n0)) N T (hp n)).matrix)
            atTop (𝓝 (Readout.wordDensity N z hz).matrix) ∧
          Tendsto (fun n => (boxMovingConditionalDensity (ps (n+n0)) hR
            (cells (n+n0)) (ext (n+n0)) m c hbar N T (hmp n)).matrix)
            atTop (𝓝 (Readout.wordDensity N z hz).matrix)

theorem AHFlatFixedBoxReadout_proved : AHFlatFixedBoxReadout := by
  exact @ActualNormalizedMeshReturn.FixedBoxReturn.actual_fixed_box_mesh_tail_return
end AHFlatFixedBoxReadoutScope

section AHFlatWeakNonvacuityScope
open FiniteTimeScalarAdapter ActualCellSourceReturn ActualPairOrbit ActualJointSourceContraction ActualFiniteSourceReadout FiniteExteriorBoxReturn ActualNormalizedMeshReturn ActualNormalizedMeshReturn.FixedBoxReturn

def AHFlatWeakNonvacuity : Prop :=
  ∀ {M R m c hbar : ℝ} {centers : Fin 4 → Source.Space} (hM : 0  <  M) (hR : 0  <  R) (hm : 0  <  m) (hc : 0  <  c) (hhbar : 0  <  hbar)
    (hsep : ∀ j k:Fin 4,j≠k → 2*R < dist (centers j) (centers k))
    (N : ℕ) (hMass : M=(N:ℝ)*m) (T : ℝ),
  ∃ G0:ℝ,0  <  G0 ∧ ∀ (G:ℝ) (hG:0  <  G),G < G0 →
      ∃ hweak:3*G*M/R < c^2/4,
        Readout.wordSpin N (fun j => Scalar.continuumMoment G M R centers m c hbar T j)≠0 ∧
        ∀ n:ℕ,
          0  <  boxSuccess (Geometry.meshPartition hR hsep n) hR
            (actualSourceCells (Geometry.meshPartition hR hsep n) hG hM hR hm hc hhbar hweak)
            (physicalExterior (Geometry.meshPartition hR hsep n)
              (ExteriorGeometry.boxMesh hR hsep n) hG hM hR hm hc hhbar hweak) N T

theorem AHFlatWeakNonvacuity_proved : AHFlatWeakNonvacuity := by
  exact @ActualNormalizedMeshReturn.FixedBoxReturn.actual_weak_fixed_box_mesh_nonzero
end AHFlatWeakNonvacuityScope

section AHCommonSourceFeedbackScope
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors PhysicalOccupationDomains PhysicalOccupationGenerators BoundedVolterraEvolution ActualCutoffEvolutionMoments ActualOccupationEvolutionLimit ActualFiniteOrderSourceReturn ActualSourceSecondTaylorExpansion ActualConnectedSourceReturn ActualSourceFeedbackReturn

def AHCommonSourceFeedback : Prop :=
  ∀ {T : ℝ} (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : ℝ → Coefficients T) (P0 : Coefficients T) (hP : FieldConverges P P0)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) (hN : 1 ≤ N),
  Tendsto (fun g : ℝ => nativeNegativity hT hbar hhbar (P g) e N g/g^2)
      (𝓝[≠] 0) (𝓝 (‖connectedCoefficient hT hbar P0 e N‖/4))

theorem AHCommonSourceFeedback_proved : AHCommonSourceFeedback := by
  exact @ActualSourceFeedbackReturn.feedback_native_second_limit
end AHCommonSourceFeedbackScope

section AHFiniteTimeExchangeScope
open FiniteTimeScalarAdapter CompleteStationaryExchange CompleteStationaryExchange.Uniform

def AHFiniteTimeExchange : Prop :=
  ∀ {gamma L : ℝ} (hg : 0 < gamma)
    (hL : 0 ≤ L) (u v : Kernel.H),
  Tendsto (fun eps : ℝ => literalFrequencySquare gamma L eps u v) (𝓝[>] 0)
      (𝓝 (Kernel.massiveLine gamma L hg hL u v))

theorem AHFiniteTimeExchange_proved : AHFiniteTimeExchange := by
  exact @CompleteStationaryExchange.Uniform.literalFrequencySquare_tendsto_massiveLine
end AHFiniteTimeExchangeScope

section AHScalarFamilyErrorScope
open FiniteTimeScalarAdapter FiniteTimeScalarAdapter.Counterexample

def AHScalarFamilyError : Prop :=
  ∀ (N : ℕ) {K : ℝ} (hK : 1000 ≤ K)
    (i j : Fin 4) (hij : i ≠ j) (zeta : ℂ) (hzeta : ‖zeta‖ = 1),
  let hp := family_positive N hK
    let centers := familyCenters N K
    let J := Coulomb.J 1 (familyMass N K) (familyRadius N K) centers i j
    ∃ I : ℂ,
      Tendsto (fun eps : ℝ => sphereAmplitude (G := 1) centers (by norm_num)
        hp.2.1 hp.2.2.1 (familyGamma N K) (familyDuration N K) eps i j)
        (𝓝[>] (0 : ℝ)) (𝓝 I) ∧
      0 < J ∧ 1 - 162 / K ^ 3 ≤
        ‖I - zeta * ((familyDuration N K * J : ℝ) : ℂ)‖ / (familyDuration N K * J)

theorem AHScalarFamilyError_proved : AHScalarFamilyError := by
  exact @FiniteTimeScalarAdapter.Counterexample.actual_family_source_counterexample
end AHScalarFamilyErrorScope

section SourceProductComparison
open ActualFiniteRegulatorSourceNonzero ActualConnectedSourceReturn
open ActualSourceSignalErrorReturn
open ActualFreeOccupationReturn

/-- The actual finite source cannot be explained as a subquadratic state-error
artifact of ANY unit product family. The second coefficient is earned by the
actual source invariant; no desired readout coefficient is supplied. -/
theorem actual_source_not_product_error (P : Model.Primitives) {L b d : ℝ}
    (hL : 0 < L) (hd : 2 < d) (hb : d ≤ b) (N : ℕ) (hN : 1 ≤ N)
    (hInv : Return.actualNormInvariant P L hL.le
      (-b-d/2) (-d/2) (d/2) (b+d/2) ≠ 0)
    (w : ℝ → ActualFreeOccupationReturn.Spin)
    (hw : ∀ᶠ g : ℝ in 𝓝[≠] 0, ‖w g‖=1)
    (hp : ∀ᶠ g : ℝ in 𝓝[≠] 0, ActualFreeBaselineObstruction.ProductDistance.IsProduct (w g)) :
    ¬ Tendsto (fun g => dist
      (normalizedSpin P.tau_pos.le 1 (by norm_num)
        (Model.actualCoefficients P L hL.le) (Return.physicalModes b d) N g)
      (w g)/g^2) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨hk,ha⟩ := Source.actual_second_law P hL hd hb N hN hInv
  have hs := actual_success_eventually_positive P.tau_pos.le 1 (by norm_num)
    (Model.actualCoefficients P L hL.le) (Return.physicalModes b d)
    (Return.physicalModes_orthonormal hd hb) N
  have hv : ∀ᶠ g : ℝ in 𝓝[≠] 0,
      ‖normalizedSpin P.tau_pos.le 1 (by norm_num)
        (Model.actualCoefficients P L hL.le) (Return.physicalModes b d) N g‖=1 := by
    filter_upwards [hs] with g hg
    apply normalizedSpin_norm
    rw [successfulSpin_weight] at hg
    linarith
  exact MOVWTruncationReturn.positive_second_not_product_truncation
    (fun g => normalizedSpin P.tau_pos.le 1 (by norm_num)
      (Model.actualCoefficients P L hL.le) (Return.physicalModes b d) N g)
    w (Source.kappa P L hL.le b d N) hk hv hw hp ha

/-- Original sharp-sphere source family, same exterior before every cutoff
interval. Actual source construction supplies the nonzero invariant before
the product-error exclusion is invoked. -/
def ActualSourceRejectsProductTruncation : Prop :=
  ∀ {mu tau b d : ℝ} (hmu : 0 < mu) (htau : 0 < tau) (hd : 2 < d) (hb : d ≤ b)
    (Bminimum : ℝ) (N : ℕ) (hN : 1 ≤ N),
    ∃ B, ∃ hB : 0 < B, Bminimum ≤ B ∧
      ∀ M : ℝ, 0 ≤ M → ∃ L, ∃ hL : 0 < L, L ∈ Ioo M (M+1) ∧
        let P := Moments.spherePrimitives (b := b) (d := d)
          hmu htau hB Moments.standardExterior
        ∀ w : ℝ → ActualFreeOccupationReturn.Spin,
          (∀ᶠ g : ℝ in 𝓝[≠] 0, ‖w g‖=1) →
          (∀ᶠ g : ℝ in 𝓝[≠] 0, ActualFreeBaselineObstruction.ProductDistance.IsProduct (w g)) →
          ¬ Tendsto (fun g => dist
            (normalizedSpin P.tau_pos.le 1 (by norm_num)
              (Model.actualCoefficients P L hL.le) (Return.physicalModes b d) N g)
            (w g)/g^2) (𝓝[≠] 0) (𝓝 0)

theorem ActualSourceRejectsProductTruncation_proved : ActualSourceRejectsProductTruncation := by
  intro mu tau b d hmu htau hd hb Bminimum N hN
  obtain ⟨B,hB,hBmin,hfamily⟩ :=
    Return.sphere_source_native_arbitrarily_fine hmu htau hd hb Bminimum N hN
  refine ⟨B,hB,hBmin,?_⟩
  intro M hM
  obtain ⟨L,hL,hLM,hInv,_hevent⟩ := hfamily M hM
  refine ⟨L,hL,hLM,?_⟩
  intro P w hw hp
  exact actual_source_not_product_error _ hL hd hb N hN hInv w hw hp
end SourceProductComparison

section MOVWToyScope
open ActualFreeOccupationReturn ActualFreeBaselineObstruction.ProductDistance
open MOVWTruncationReturn

/-- Literal total Taylor truncation of the source's exact product rotation.
The full native readout and the actual analytic derivatives are retained. -/
def MOVWProductAndTaylor : Prop :=
  (∀ t : ℝ, ‖exactSpin t‖=1 ∧ IsProduct (exactSpin t) ∧ native (exactSpin t)=0) ∧
  (∀ t : ℝ,
    second t=normalized ((1+actualCosTaylor 3 t)/2) (actualSinTaylor 3 t/2)
      (actualSinTaylor 3 t/2) ((1-actualCosTaylor 3 t)/2) ∧
    fourth t=normalized ((1+actualCosTaylor 5 t)/2) (actualSinTaylor 5 t/2)
      (actualSinTaylor 5 t/2) ((1-actualCosTaylor 5 t)/2)) ∧
  (∀ t : ℝ, native (second t)=t^4/(1+2*t^4) ∧
    native (fourth t)=t^6*|2-t^2|/(9*fourthMass t)) ∧
  Tendsto (fun t : ℝ => native (second t)/t^4) (𝓝[≠] 0) (𝓝 1) ∧
  Tendsto (fun t : ℝ => native (fourth t)/t^6) (𝓝[≠] 0) (𝓝 (2/9))

theorem MOVWProductAndTaylor_proved : MOVWProductAndTaylor := by
  exact ⟨(fun t => ⟨exact_unit t,exact_product t,exact_native_zero t⟩),
    literal_actual_taylor_return,(fun t => ⟨second_native t,fourth_native t⟩),
    second_limit,fourth_limit⟩
end MOVWToyScope

section ClassicalTriggerScope
open Mediation CausalLocalityReturn.Support CausalLocalityReturn.Native

/-- Actual on/off evolution and the SAME classical trigger throughout the
source history. Quantum matter Q is retained separately from the bit G. -/
def ClassicalTriggerReturn : Prop :=
  (∀ R : CMatrix H H, GClassical R ↔
    NativeClassicalWire.CQ (R.submatrix gravityLayout.symm gravityLayout.symm)) ∧
  (∀ A : CMatrix H H, run net world schedule A=evolution*A*evolutionᴴ) ∧
  (output 1).marginalRight.matrix=DiBiagioNewtonianReturn.output.matrix ∧
  (output 0).marginalRight.matrix=Mediation.Classification.productInput.matrix ∧
  (¬ Mediation.Classification.SeparableMatrix (output 1).marginalRight.matrix) ∧
  (∀ g : Bit,
    GClassical (initial g).matrix ∧
    GClassical (copyGate*(initial g).matrix*copyGateᴴ) ∧
    GClassical (phaseGate*(copyGate*(initial g).matrix*copyGateᴴ)*phaseGateᴴ) ∧
    GClassical (output g).matrix)

theorem ClassicalTriggerReturn_proved : ClassicalTriggerReturn := by
  exact ⟨GClassical_nativeCQ,actual_schedule_channel,output_on,output_off,output_entangled,actual_history_GClassical⟩
end ClassicalTriggerScope

section SHLScope
open Mediation Mediation.NewtonCartanSourceDictionary
open Mediation.FixedMediatorWords

/-- SHL's genuine same-connection derivative-work result, with its gauge
control preventing an unconditional work-to-static-action substitution. -/
def SHLFixedWork : Prop :=
  (∀ (mass duration : ℝ) (gamma xi : ℝ → ChartSpace) (phi : ChartSpace → ℝ),
    relativeWork mass duration gamma xi phi phi=0) ∧
  (∀ gamma xi : ℝ → ChartSpace,
    relativeWork 1 1 gamma xi (fun _ => 0) (fun _ => 1)=0 ∧
      (1:ℝ)*(1-0)*1 ≠ 0)

theorem SHLFixedWork_proved : SHLFixedWork := by
  exact ⟨fixed_geometry_relativeWork,gauge_work_not_static_potential_action⟩

/-- Every original finite preparation/worldline table, with an independently
prepared classical geometry and initially separable matter. The real source
actions earn the actual AG/BG circuit and native full-density return. -/
def SHLFixedBackgroundReturn : Prop :=
  ∀ (G : Type) [Fintype G] [DecidableEq G] {P : Type} [Fintype P]
    (D : Family (G := G) P) (q : P),
    Tier3AdmissionAdapter.ScheduledAdmission (alphabet (D.table q)) schedule declared (admitted (D.table q)) ∧
      (∀ a b g, mismatchA (D.table q) a g=0 ∧ mismatchB (D.table q) b g=0) ∧
      ProcessEmbedding.circuit (alphabet (D.table q)) schedule =
        ControlledSchur.controlled (totalTable (D.table q)) ∧
      Classification.SeparableMatrix
        ((ProcessEmbedding.nativeState (alphabet (D.table q)) schedule
          ((D.matter q).tensor (FixedBackgroundNewtonCartan.backgroundDensity (D.geometry q)))).marginalRight).matrix

theorem SHLFixedBackgroundReturn_proved : SHLFixedBackgroundReturn := by
  intro G _ _ P _ D q
  exact every_finite_preparation D q

/-- The eliminated Newtonian pair Hamiltonian is direct AB and is not the
source's additive A-only+B-only effective Hamiltonian. -/
def SHLReducedPairBoundary : Prop :=
  ¬ ∃ A B : CMatrix Qubit Qubit,
    pairHamiltonian=A ⊗ₖ (1 : CMatrix Qubit Qubit)+(1 : CMatrix Qubit Qubit) ⊗ₖ B

theorem SHLReducedPairBoundary_proved : SHLReducedPairBoundary :=
  eliminated_pair_not_local_Hamiltonian
end SHLScope

section SienickiScope
open Mediation Mediation.SienickiChannelReturn

/-- Literal source Eq.(3), including actual classical-register discard,
ordinary trace normalization and finite mixed-input separability. Product
local operations are supplied source premises, not inferred from a label. -/
def SienickiChannel : Prop :=
  ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B]
    (p : C → ℝ) (UA : C → CMatrix A A) (UB : C → CMatrix B B)
    (hp : ∀ c, 0 ≤ p c) (hpsum : ∑ c, p c=1)
    (hUA : ∀ c, IsEncoding (UA c)) (hUB : ∀ c, IsEncoding (UB c))
    (rho : Density (A × B)),
    (output p UA UB hp hpsum hUA hUB rho).matrix=eq3 p UA UB rho.matrix ∧
    partialTraceRight (retained p UA UB rho.matrix)=eq3 p UA UB rho.matrix ∧
    Matrix.trace (eq3 p UA UB rho.matrix)=1 ∧
    (Classification.SeparableMatrix rho.matrix →
      Classification.SeparableMatrix (eq3 p UA UB rho.matrix))

theorem SienickiChannel_proved : SienickiChannel := by
  intro A B C _ _ _ _ _ p UA UB hp hpsum hUA hUB rho
  exact ⟨rfl,discard_retained_eq3 p UA UB rho.matrix,
    (eq3_trace p UA UB hpsum hUA hUB rho.matrix).trans rho.trace_one,
    eq3_separable p UA UB hp hpsum hUA hUB rho⟩

/-- Source's initially-separable restriction is substantive: the valid
one-label identity channel preserves the accepted entangled input. -/
def SienickiInputBoundary : Prop :=
  ¬ Classification.SeparableMatrix
    (eq3 (fun _ : Fin 1 => (1 : ℝ))
      (fun _ => (1 : CMatrix (Fin 2) (Fin 2)))
      (fun _ => (1 : CMatrix (Fin 2) (Fin 2)))
      Classification.onePairOutput.matrix)

theorem SienickiInputBoundary_proved : SienickiInputBoundary :=
  preentangled_identity_control
end SienickiScope

section DiBiagioNewtonianScope
open Mediation Mediation.FixedMediatorWords Mediation.NewtonCartanSourceDictionary
open DiBiagioNewtonianReturn

/-- Actual supplied Table-I Newtonian model: independently defined source
exponential, normalized tensor-product preparation and unconditional NPT.
This is a finite pinned-path effective model, not a relativistic reduction. -/
def DiBiagioNewtonian : Prop :=
  0 < duration ∧
  evolution=NormedSpace.exp ((-Complex.I*(duration:ℂ)) • pairHamiltonian) ∧
  IsEncoding evolution ∧ evolution*evolutionᴴ=1 ∧
  (∀ x : Path, inputKet x=Classification.plusKet x.1*Classification.plusKet x.2) ∧
  (∑ x, inputKet x*star (inputKet x))=1 ∧
  Classification.SeparableMatrix Classification.productInput.matrix ∧
  evolution*ᵥinputKet=outputKet ∧
  output.matrix=evolution*Classification.productInput.matrix*evolutionᴴ ∧
  output.matrix=Matrix.vecMulVec outputKet (star outputKet) ∧
  (¬ Classification.SeparableMatrix output.matrix) ∧
  (¬ ∃ A B : Qubit → ℝ, ∀ a b, pairEnergy (a,b)=A a+B b) ∧
  (¬ ∃ A B : CMatrix Qubit Qubit,
    pairHamiltonian=A ⊗ₖ (1 : CMatrix Qubit Qubit)+(1 : CMatrix Qubit Qubit) ⊗ₖ B)

theorem DiBiagioNewtonian_proved : DiBiagioNewtonian := newtonian_table_model_return
end DiBiagioNewtonianScope

/-- AH's returned cases: literal source algebra, stated stationary regime,
correct source-version detector, full finite-source/error return, and the
two terminal negative source/event domains. They are distinct source cases. -/
def AzizHowlResolution : Prop :=
  AHSourceOccupation ∧ AHCanonicalMomentum ∧ AHFiniteTimeExchange ∧
  AHScalarFamilyError ∧ AHResponseWindow ∧
  AHStaticSourceVersion ∧ AHFreeMovingReadout ∧ AHReferenceUnits ∧ AHFiniteSignal ∧
  AHFlatFixedBoxReadout ∧ AHFlatWeakNonvacuity ∧ AHCommonSourceFeedback ∧
  AHSharpCanonicalSource ∧ AHPhysicalSharpSource ∧ AHBareGlobalEvent.{uSource}

/-- MOVW's tensor-product/truncation and attribution argument, distinguished
from unearned applicability to the actual full source. The causal on/off
trigger is not identified with a classical mediating communication channel. -/
def MOVWResolution : Prop :=
  MOVWProductAndTaylor ∧ AHFlatFixedBoxReadout ∧ AHFlatWeakNonvacuity ∧
  ActualSourceRejectsProductTruncation ∧ ClassicalTriggerReturn ∧ NoClassicalMediation

/-- The causal/nonmediation logical assertion and the separately declared
Newtonian Table-I example. No physical QED/Wheeler-Feynman or GIE claim is
hidden in this finite event-local source regime. -/
def DiBiagioResolution : Prop :=
  CausalInterventionReadout.{uIntervention} ∧ ClassicalTriggerReturn ∧
  NoClassicalMediation ∧ DiBiagioNewtonian

def SHLResolution : Prop :=
  SHLFixedWork ∧ SHLFixedBackgroundReturn ∧ SHLReducedPairBoundary

/-- Eq.(3) plus the input boundary and classical-trigger attribution return;
the AH full-source applicability is settled by the shared actual-source
error exclusion, not assumed as a product-channel field. -/
def SienickiResolution : Prop :=
  SienickiChannel ∧ SienickiInputBoundary ∧ AHFlatFixedBoxReadout ∧
  AHFlatWeakNonvacuity ∧ ActualSourceRejectsProductTruncation ∧ ClassicalTriggerReturn ∧ NoClassicalMediation

/-- Finite scientific return for all five ORIGINAL source positions. This
definition contains only explicit equations/limits/nonexistence predicates
on the independently declared source regimes above; no receipt or claim tag.
Qualification and original milestone acceptance are ROOT-owned and pending. -/
theorem original_five_position_return :
    AzizHowlResolution.{uSource} ∧ MOVWResolution ∧ DiBiagioResolution.{uIntervention} ∧ SHLResolution ∧ SienickiResolution := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ⟨AHSourceOccupation_proved,AHCanonicalMomentum_proved,AHFiniteTimeExchange_proved,
      AHScalarFamilyError_proved,AHResponseWindow_proved,
      AHStaticSourceVersion_proved,AHFreeMovingReadout_proved,AHReferenceUnits_proved,AHFiniteSignal_proved,
      AHFlatFixedBoxReadout_proved,AHFlatWeakNonvacuity_proved,AHCommonSourceFeedback_proved,
      AHSharpCanonicalSource_proved,AHPhysicalSharpSource_proved,AHBareGlobalEvent_proved⟩
  · exact ⟨MOVWProductAndTaylor_proved,AHFlatFixedBoxReadout_proved,AHFlatWeakNonvacuity_proved,
      ActualSourceRejectsProductTruncation_proved,
      ClassicalTriggerReturn_proved,NoClassicalMediation_proved⟩
  · exact ⟨CausalInterventionReadout_proved,ClassicalTriggerReturn_proved,
      NoClassicalMediation_proved,DiBiagioNewtonian_proved⟩
  · exact ⟨SHLFixedWork_proved,SHLFixedBackgroundReturn_proved,SHLReducedPairBoundary_proved⟩
  · exact ⟨SienickiChannel_proved,SienickiInputBoundary_proved,AHFlatFixedBoxReadout_proved,
      AHFlatWeakNonvacuity_proved,ActualSourceRejectsProductTruncation_proved,ClassicalTriggerReturn_proved,
      NoClassicalMediation_proved⟩

end SixBirdsQGGR.Literature.OriginalLiteraturePositionReturn
end

