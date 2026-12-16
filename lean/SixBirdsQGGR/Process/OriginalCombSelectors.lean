import SixBirdsQGGR.Process.OriginalCombProtocols
import SixBirdsQGGR.Process.CalibratedReconstruction
import SixBirdsQGGR.Process.CombNetworkSelectors

/-! One setting-independent process for arbitrary probability mixtures of
primitive closed combs. Carrier dimensions may vary with the selector. The
measurability input is the actual real calibrated native kernel; full matrix
measurability and integrability are derived. No finite support or measurable
choice of hidden Kraus realizers is assumed. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open scoped SixBirdsQGGR.MatrixIntegral
open MeasureTheory
namespace SixBirdsQGGR.Process.OriginalClosedComb
open LocalOperation

def processOutputLinear (M N:Choi) : CMatrix Wire Wire →ₗ[ℂ] CMatrix Final Final where
  toFun W := Operational.History.Output.processOutput M N W
  map_add' U V := by
    ext i j
    simp [Operational.History.Output.processOutput,mul_add,Finset.sum_add_distrib]
  map_smul' c W := by
    ext i j
    simp only [Operational.History.Output.processOutput,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [RingHom.id_apply]
    ring

section NativeKernel
variable {P₀ P₁ P₂ P₃ F E D : Type}
  [Fintype P₀] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype F]
  [Fintype E] [Fintype D]
  [DecidableEq P₀] [DecidableEq P₁] [DecidableEq P₂] [DecidableEq P₃]
  [DecidableEq F] [DecidableEq E] [DecidableEq D]

def probability (C:Data P₀ P₁ P₂ P₃ F E D) (reverse:Bool)
    (r:ProductFrame.Settings) (a b f:Qubit) : ℂ :=
  Matrix.trace (LocalFrame.finalEffect r.2.2 f * output C reverse
    (frameReports r.1 a) (frameReports r.2.1 b))

theorem probability_return (C:Data P₀ P₁ P₂ P₃ F E D) (reverse:Bool)
    (r:ProductFrame.Settings) (a b f:Qubit) :
    probability C reverse r a b f=MeasurementReturn.probability r a b f (matrix C reverse) := by
  rw [probability,native_pairing]
  simp only [MeasurementReturn.probability,frame_signature]
end NativeKernel

namespace Selector
variable {X:Type} [MeasurableSpace X]
  {P₀ P₁ P₂ P₃ F E D : X → Type}
  [∀ x,Fintype (P₀ x)] [∀ x,Fintype (P₁ x)] [∀ x,Fintype (P₂ x)] [∀ x,Fintype (P₃ x)]
  [∀ x,Fintype (F x)] [∀ x,Fintype (E x)] [∀ x,Fintype (D x)]
  [∀ x,DecidableEq (P₀ x)] [∀ x,DecidableEq (P₁ x)]
  [∀ x,DecidableEq (P₂ x)] [∀ x,DecidableEq (P₃ x)]
  [∀ x,DecidableEq (F x)] [∀ x,DecidableEq (E x)] [∀ x,DecidableEq (D x)]
  (C:∀ x,Data (P₀ x) (P₁ x) (P₂ x) (P₃ x) (F x) (E x) (D x)) (reverse:X → Bool)

def family (x:X) : CMatrix Wire Wire := matrix (C x) (reverse x)

def ObservableKernel : Prop := ∀ r:ProductFrame.Settings,
  Measurable (fun x => (probability (C x) (reverse x) r 0 0 0).re)

theorem family_measurable (hk:ObservableKernel C reverse) : Measurable (family C reverse) := by
  apply (CalibratedObservation.measurable_iff_real_probabilities 0 0 (family C reverse)
    (fun x => matrix_positive (C x) (reverse x))).mpr
  intro r
  simpa only [probability_return,family] using hk r

variable {μ:Measure X} [IsProbabilityMeasure μ] (hk:ObservableKernel C reverse)
include hk

theorem family_integrable : Integrable (family C reverse) μ :=
  Comb.Selector.integrable (family_measurable C reverse hk)
    (Filter.Eventually.of_forall fun x => matrix_positive (C x) (reverse x))
    (Filter.Eventually.of_forall fun x => matrix_trace (C x) (reverse x))

def process (μ:Measure X) : CMatrix Wire Wire := Comb.Selector.barycenter μ (family C reverse)

theorem process_positive : (process C reverse μ).PosSemidef :=
  Comb.Selector.barycenter_positive (family_integrable (μ:=μ) C reverse hk)
    (Filter.Eventually.of_forall fun x => matrix_positive (C x) (reverse x))

theorem process_cone : CausalCone (process C reverse μ) :=
  Comb.Selector.probability_selector_cone (family_measurable C reverse hk)
    (Filter.Eventually.of_forall fun x => matrix_positive (C x) (reverse x))
    (Filter.Eventually.of_forall fun x => matrix_order (C x) (reverse x))
    (Filter.Eventually.of_forall fun x => matrix_trace (C x) (reverse x))

theorem process_trace : Matrix.trace (process C reverse μ)=4 :=
  Comb.Selector.barycenter_trace (family_integrable (μ:=μ) C reverse hk)
    (Filter.Eventually.of_forall fun x => matrix_trace (C x) (reverse x))

theorem process_probability_valid : ProbabilityValid (process C reverse μ) :=
  Comb.Selector.probability_valid (family_measurable C reverse hk)
    (Filter.Eventually.of_forall fun x => matrix_positive (C x) (reverse x))
    (Filter.Eventually.of_forall fun x => matrix_order (C x) (reverse x))
    (Filter.Eventually.of_forall fun x => matrix_trace (C x) (reverse x))

def averageOutput (μ:Measure X) (a b:History Qubit Qubit) : CMatrix Final Final :=
  ∫ x,output (C x) (reverse x) a b ∂μ

theorem output_integrable (a b:History Qubit Qubit) :
    Integrable (fun x => output (C x) (reverse x) a b) μ := by
  have hi := MatrixIntegral.linear_integrable (processOutputLinear a.signature.val b.signature.val)
    (family_integrable (μ:=μ) C reverse hk)
  simpa only [processOutputLinear,LinearMap.coe_mk,AddHom.coe_mk,full_output_return,family] using hi

theorem full_output_return (a b:History Qubit Qubit) :
    averageOutput C reverse μ a b=Operational.History.Output.processOutput a.signature.val b.signature.val
      (process C reverse μ) := by
  have he := MatrixIntegral.linear_return (processOutputLinear a.signature.val b.signature.val)
    (family_integrable (μ:=μ) C reverse hk)
  simpa only [averageOutput,process,Comb.Selector.barycenter,processOutputLinear,
    LinearMap.coe_mk,AddHom.coe_mk,OriginalClosedComb.full_output_return,family] using he.symm

theorem future_return {O:Type} [Fintype O] [DecidableEq O] (g:History Final O)
    (a b:History Qubit Qubit) :
    g.output (averageOutput C reverse μ a b)=g.output
      (Operational.History.Output.processOutput a.signature.val b.signature.val (process C reverse μ)) := by
  rw [full_output_return C reverse hk]

end Selector
end SixBirdsQGGR.Process.OriginalClosedComb
