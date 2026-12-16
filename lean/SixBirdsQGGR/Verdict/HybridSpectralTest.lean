import Lean.Util.CollectAxioms
import Mathlib
import SixBirdsQGGR.Verdict.Report

/-! A literal declared E3 mathematical source test: H–M environmental CQ
Eq42 with components43/44, not a generic dephasing/noise/CQ-support flag.
SOURCE ONLY. Primary provider excerpts were inspected. No existence of a
coupled D2/H–M model, empirical detector return or exclusion is asserted.
Original ori/Ein/other-noise alternatives remain separate/unclassified;
this one source-family test never purports to exclude all hybrid dynamics.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

namespace SixBirdsQGGR.Verdict.HybridSpectralTest

inductive SourceFamily where
  | original | einsteinConsistent | environmental | otherNoise
  deriving DecidableEq

/-- Raw source parameters, not desired spectrum/certificate fields.
mp is the source's Planck-mass parameter with G_N=1/mp^2. -/
structure EnvironmentalParameters where
  d0 : ℝ
  mp : ℝ
  mu : ℝ
  d0_positive : 0 < d0
  mp_positive : 0 < mp
  mu_positive : 0 < mu

/-- Real form of (omega^2-4mu^2)^(3/2), on its explicit source support. -/
def thresholdPower (p : EnvironmentalParameters) (omega : ℝ) : ℝ :=
  (omega^2-4*p.mu^2)*Real.sqrt (omega^2-4*p.mu^2)

def decoherencePSD (p : EnvironmentalParameters) (omega : ℝ) : ℝ :=
  if 2*p.mu ≤ omega then
    64*p.d0*(3*omega^4+4*p.mu^2*omega^2+6*p.mu^4)*thresholdPower p omega /
      (315*Real.pi^2*omega^4)
  else 0

def noisePSD (p : EnvironmentalParameters) (omega : ℝ) : ℝ :=
  if 2*p.mu ≤ omega then
    512*(omega^2+p.mu^2)*thresholdPower p omega /
      (45*p.d0*p.mp^4*p.mu^2*omega^4)
  else 0

def strainPSD (p : EnvironmentalParameters) (omega : ℝ) : ℝ :=
  decoherencePSD p omega + noisePSD p omega

/-- The other two named H–M families retain their actual cutoffs and beta
domain. These raw parameters are independent of an outcome or label. -/
structure ScaleFreeParameters where
  d0 : ℝ
  mp : ℝ
  beta : ℝ
  length : ℝ
  epsilon : ℝ
  d0_positive : 0 < d0
  mp_positive : 0 < mp
  length_positive : 0 < length
  epsilon_positive : 0 < epsilon
  beta_nonnegative : 0 ≤ beta
  beta_le_one : beta ≤ 1
  beta_admissible : beta < 1/4 ∨ 1/3 ≤ beta

/-- Explicit principal analytic convention for the source's complex Arccot.
The actual arguments have positive real part L*epsilon. The source-to-library
branch identity remains a mathematical correspondence duty; no numerical
evaluation or proof of that correspondence is claimed by this definition. -/
def principalAcot (w : ℂ) : ℂ := Complex.arctan w⁻¹

def acotMinus (p : ScaleFreeParameters) (omega : ℝ) : ℂ :=
  principalAcot ((p.length : ℂ)*((p.epsilon : ℂ)-Complex.I*omega))
def acotPlus (p : ScaleFreeParameters) (omega : ℝ) : ℂ :=
  principalAcot ((p.length : ℂ)*((p.epsilon : ℂ)+Complex.I*omega))

def firstTerm (p : ScaleFreeParameters) (omega : ℝ) : ℂ :=
  (((omega : ℂ)+Complex.I*p.epsilon)*acotMinus p omega +
    ((omega : ℂ)-Complex.I*p.epsilon)*acotPlus p omega) /
      ((p.epsilon : ℂ)*omega)

def secondTerm (p : ScaleFreeParameters) (omega : ℝ) : ℂ :=
  (4*(omega : ℂ)*p.epsilon - Complex.I*p.length*
      ((p.epsilon : ℂ)-Complex.I*omega)^3*acotMinus p omega +
    Complex.I*p.length*((p.epsilon : ℂ)+Complex.I*omega)^3*acotPlus p omega) /
      ((p.length : ℂ)*p.epsilon*omega^3)

def fifthTerm (p : ScaleFreeParameters) (omega : ℝ) : ℂ :=
  (((omega : ℂ)+Complex.I*p.epsilon)^5*acotMinus p omega +
    ((omega : ℂ)-Complex.I*p.epsilon)^5*acotPlus p omega) /
      ((p.epsilon : ℂ)*omega^5)

/-- Original Oppenheim source Eq23, with exact Eq24/25 components at the
source's saturated D*N=(4*pi*G_N)^2 choice. The physical domain is omega>0;
Lean's totalized division at omega=0 is not assigned source meaning. The fixed
test below uses100. No zero-cutoff limit is taken. -/
def originalPSD (p : ScaleFreeParameters) (omega : ℝ) : ℝ :=
  p.d0/Real.pi^2*(1-p.beta)*
      (1/(3*p.length^3)-2/(15*p.length^5*omega^2)+1/(35*p.length^7*omega^4)) +
    (512/(p.d0*p.mp^4)*(1-3*p.beta)/(1-4*p.beta))*
      (firstTerm p omega/4 - secondTerm p omega/6 +
        ((1/(15*p.length^3*omega^4)+
          2*(omega^2-p.epsilon^2)/(5*p.length*omega^4) : ℝ) : ℂ) +
        fifthTerm p omega/20).re

/-- Einstein-consistent source Eq35, with its DIFFERENT Eq36/37 coefficients.
Again only omega>0 has the stated physical source interpretation. -/
def einsteinPSD (p : ScaleFreeParameters) (omega : ℝ) : ℝ :=
  8*p.d0/Real.pi^2*
      (1/(9*p.length^3)-2/(45*p.length^5*omega^2)+1/(105*p.length^7*omega^4)) +
    (128/(p.d0*p.mp^4))*
      (firstTerm p omega/3 - 2*secondTerm p omega/9 +
        (4/15 : ℂ)*
          (((1/(3*p.length^3*omega^4)+
            2*(omega^2-p.epsilon^2)/(p.length*omega^4) : ℝ) : ℂ) +
            fifthTerm p omega/4)).re

/-- Proposed mathematical detector profile, fixed BEFORE row evaluation.
The source's 100-Hz/10^-23 illustration is not relabelled an optical detector
adequacy theorem. The 1/100 relative margin below is a new explicit protocol
choice, with its empirical confidence interpretation left to RECORDS/ADEQUACY.
Units use the source's declared frequency convention; no Hz/rad calibration
or absolute C4 unit dictionary is inferred by these real-number definitions. -/
def testedFrequency : ℝ := 100
def strainSensitivity : ℝ := 1/(10:ℝ)^23
def relativeMargin : ℝ := 1/100
def psdThreshold : ℝ := strainSensitivity^2

/-- Whether this fixed mathematical test resolves a specified source-family
signal above/below sensitivity. This is a test predicate, not a claim that
CQ^- on experimental data excludes an arbitrary model or every CQ family. -/
def detected (p : EnvironmentalParameters) : Prop :=
  (1+relativeMargin)*psdThreshold < strainPSD p testedFrequency

def belowSensitivity (p : EnvironmentalParameters) : Prop :=
  strainPSD p testedFrequency < (1-relativeMargin)*psdThreshold

def predictedTest (observation : Tri) (p : EnvironmentalParameters) : Prop :=
  match observation with
  | .pos => detected p
  | .neg => belowSensitivity p
  | .unknown => True

theorem below_source_support (p : EnvironmentalParameters) (omega : ℝ)
    (h : omega < 2*p.mu) : strainPSD p omega=0 := by
  simp [strainPSD,decoherencePSD,noisePSD,not_le.mpr h]

theorem unknown_does_not_exclude_parameters (p : EnvironmentalParameters) :
    predictedTest .unknown p := True.intro

end SixBirdsQGGR.Verdict.HybridSpectralTest

end

#print axioms SixBirdsQGGR.Verdict.HybridSpectralTest.below_source_support
#print axioms SixBirdsQGGR.Verdict.HybridSpectralTest.unknown_does_not_exclude_parameters
