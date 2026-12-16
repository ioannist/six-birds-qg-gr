import SixBirdsQGGR.Literature.ActualGlobalEventReturn
import SixBirdsQGGR.Literature.ActualUniformPairRemainder
import SixBirdsQGGR.Literature.ActualFirstPairInfrared

/-! ROOT SOURCE ONLY: the original exterior return, composing the THREE existing
candidate modules. This file may be qualified only after their owning proofs and
required objects pass. No covariance, gamma representation, uniform alpha bound,
first-pair growth or desired event limit is a supplied hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualBareGlobalExteriorReturn
open ActualPhysicalSourceKernel ActualPhysicalModeCompression
open ActualSourceOperatorHS ActualSourceOperatorHS.Exterior
open ActualUniformPairRemainder
open ActualOccupationEvolutionLimit BoundedVolterraEvolution
open DimensionIndependentPhysicalSectors
open ActualTwoVertexKernel hiding Space

local instance exteriorPairComplex : NormedSpace ℂ PairTensor := physicalPairComplex
local instance exteriorPairModule : Module ℂ PairTensor := physicalPairModule

private def physicalData {c mu Lambda R T : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
    (hR : 0 < R) (hT : 0 < T) (hbar : ℝ) (hhbar : 0 < hbar) (g : ℝ)
    (centers : Fin 4 → Space) (B : ℝ) (hB : 0 < B) (eta : Cutoff B)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0 ≤ chi k ∧ chi k ≤ 1) :
    PhysicalData :=
  { c := c, mu := mu, hbar := hbar, Lambda := Lambda, R := R, B := B, T := T, g := g,
    hc := hc, hmu := hmu, hhbar := hhbar, hLambda := hLambda, hR := hR,
    hB := hB, hT := hT.le, centers := centers, eta := eta, chi := chi,
    hchi := hchi, hchi01 := hchi01 }

private def primitiveBudget (c mu Lambda g : ℝ) : ℝ :=
  12 * |g| * (bandBound c mu Lambda)^2*(1+mu^2/2)

private def higherBudget (c mu Lambda R T g : ℝ) (centers : Fin 4 → Space) : ℝ :=
  (128 * |g| ^2*(1+mu^2/2)^2*(bandBound c mu Lambda)^2*
    Real.sqrt ((fourthMass (fun x => (bare R centers x:ℂ))*momentumMeasure (cutBall Lambda)*
      (ENNReal.ofReal (bandBound c mu Lambda))^4).toReal)*T^2/2)*
    Real.exp (2*primitiveBudget c mu Lambda g*T)

/-- The final readout uses exactly Phi1=c²*eta*v and one real g. The regrouping
below connects it to the original event source; no source law is postulated. -/
theorem physicalSource_eq_originalPhi1 {ι : Type*} (c R : ℝ)
    (centers : Fin 4 → Space) (B : ι → ℝ) (eta : ∀ i,Cutoff (B i)) (i : ι) :
    physicalSource c R centers (eta i)=
      ActualGlobalEventReturn.originalPhi1 c R centers (fun j => (eta j).eta) i := by
  funext x
  exact (mul_assoc (c^2) ((eta i).eta x) (bare R centers x)).symm

/-- One theorem for EVERY original measurable exterior-cutoff family and
EVERY fixed N>=1. Only B tends to infinity. Physical inputs, full dispersion,
UV profile and the original sharp packet modes remain fixed. PositiveBand is
the primitive UV-band condition, not a nonzero-response or growth premise. -/
theorem original_bare_GLOBAL_success_tendsto_zero {ι : Type*} {l : Filter ι}
    {c mu Lambda R T : ℝ} (hc : 0 < c) (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
    (hR : 0 < R) (hT : 0 < T) (hbar : ℝ) (hhbar : 0 < hbar) (g : ℝ) (hg : g ≠ 0)
    (centers : Fin 4 → Space)
    (hsep : ∀ a b : Fin 4,a ≠ b → 2*R < dist (centers a) (centers b))
    (B : ι → ℝ) (hB : ∀ i,0 < B i) (hBlim : Tendsto B l atTop)
    (eta : ∀ i,Cutoff (B i)) (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k,0 ≤ chi k ∧ chi k ≤ 1)
    (hband : ActualFirstPairInfrared.PositiveBand Lambda chi) (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun i =>
      let P := ActualConnectedSourceReturn.actualSourceCoefficients (c := c) (T := T)
        hmu hLambda chi hchi hchi01 hbar (physicalSource c R centers (eta i))
        (physicalSource_integrable hR (hB i) centers (eta i))
      ‖ActualGlobalEventReturn.totalSuccessfulSpin c mu hT.le hbar hhbar P
        (ActualPhysicalFourierState.sourcePacketModes R centers) N g‖^2) l (𝓝 0) := by
  let d : ι → PhysicalData := fun i =>
    physicalData hc hmu hLambda hR hT hbar hhbar g centers (B i) (hB i) (eta i) chi hchi hchi01
  let t : Window T := terminalPoint T hT.le
  let P : ι → Coefficients T := fun i =>
    ActualConnectedSourceReturn.actualSourceCoefficients (c := c) (T := T)
      hmu hLambda chi hchi hchi01 hbar (physicalSource c R centers (eta i))
      (physicalSource_integrable hR (hB i) centers (eta i))
  let Gamma : ι → PairTensor := fun i => totalPairTensor (d i) t
  let M : ℝ := Real.exp (primitiveBudget c mu Lambda g*T)
  let C : ℝ := higherBudget c mu Lambda R T g centers
  have hGamma (i : ι) : ActualGlobalEventReturn.gamma hT.le hbar
      (ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g (P i))=
        ActualSourceCovariance.pairBlock (Gamma i) := by
    have he := actual_gamma_pairBlock (d i) t
    change ActualUniformPairRemainder.gamma (d i) t=_
    exact he
  have hAlpha (i : ι) : ‖ActualGlobalEventReturn.alpha hT.le hbar
      (ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g (P i))‖≤M := by
    change ‖ActualUniformPairRemainder.alpha (d i) t‖≤Real.exp (primitiveConstant (d i)*T)
    exact actual_alpha_uniform (d i) t
  have hC (i : ι) : remainderConstant (d i)=C := rfl
  have hFirst (i : ι) : firstPairTensor (d i) t=
      ActualFirstPairInfrared.firstPairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar
        (physicalSource c R centers (eta i)) T g := rfl
  have hGrowth : Tendsto (fun i => ‖Gamma i‖) l atTop := by
    apply tendsto_atTop.2
    intro A
    obtain ⟨B0,hB0,hlarge⟩ := ActualFirstPairInfrared.actual_first_pair_diverges
      hc hmu hLambda hR hT hg chi hchi hchi01 hband hbar hhbar centers (A+C)
    filter_upwards [(tendsto_atTop.1 hBlim) B0] with i hi
    have hf := hlarge (B i) hi (eta i)
    rw [← hFirst i] at hf
    have hr := actual_totalPair_lower_bound (d i) t
    rw [hC i] at hr
    change A≤‖totalPairTensor (d i) t‖
    linarith
  have he := ActualGlobalEventReturn.original_success_tendsto_zero hT.le hbar hhbar P g
    Gamma hGamma M (Real.exp_pos _).le hAlpha hGrowth
    (ActualPhysicalFourierState.sourcePacketModes R centers)
    (ActualPhysicalFourierState.source_packet_modes_orthonormal centers hR hsep) N hN
  simpa (config := {congrConsts := false}) only [ActualGlobalEventReturn.totalSuccessfulSpin_eq] using he

end SixBirdsQGGR.Literature.ActualBareGlobalExteriorReturn
end
