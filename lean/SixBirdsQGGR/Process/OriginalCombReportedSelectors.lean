import SixBirdsQGGR.Process.OriginalCombLanding

/-! Integrability and actual average returns for the full external laboratory
and final-party report register. All reports, including zero paths, survive.
The fixed reported experiment is a finite linear readout of the same W. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open scoped SixBirdsQGGR.MatrixIntegral
open MeasureTheory
namespace SixBirdsQGGR.Process.OriginalClosedComb
open LocalOperation Operational

def historyLinear {I O:Type} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (h:History I O) :
    CMatrix I I →ₗ[ℂ] CMatrix O O where
  toFun := h.output
  map_add' X Y := by
    simp [History.output,krausMap,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c X := by
    simp [History.output,krausMap,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

def tagLinear {I R:Type} [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]
    (r:R) : CMatrix I I →ₗ[ℂ] CMatrix (I×R) (I×R) where
  toFun (X:CMatrix I I) := PublicRecord.tag (O:=I) r*X*(PublicRecord.tag (O:=I) r).conjTranspose
  map_add' X Y := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul,Matrix.smul_mul]

def recordedProcessLinear (A B:Controller.Program Qubit Qubit)
    (T:Controller.Reports A → Controller.Reports B → Controller.Program Final Final) :
    CMatrix Wire Wire →ₗ[ℂ] CMatrix (Final×RunReports A B T) (Final×RunReports A B T) :=
  ∑ p:RunReports A B T,(tagLinear p).comp
    ((historyLinear (Controller.leaf (T p.1 p.2.1) p.2.2)).comp
      (processOutputLinear (Controller.leaf A p.1).signature.val
        (Controller.leaf B p.2.1).signature.val))

theorem recorded_linear_return (A B:Controller.Program Qubit Qubit)
    (T:Controller.Reports A → Controller.Reports B → Controller.Program Final Final)
    (W:CMatrix Wire Wire) : recordedProcessLinear A B T W=recordedProcess A B T W := by
  simp only [recordedProcessLinear,LinearMap.sum_apply,LinearMap.comp_apply,
    tagLinear,historyLinear,processOutputLinear,LinearMap.coe_mk,AddHom.coe_mk,
    recordedProcess,processPath]

namespace Selector
variable {X:Type} [MeasurableSpace X]
  {P₀ P₁ P₂ P₃ F E D : X → Type}
  [∀ x,Fintype (P₀ x)] [∀ x,Fintype (P₁ x)] [∀ x,Fintype (P₂ x)] [∀ x,Fintype (P₃ x)]
  [∀ x,Fintype (F x)] [∀ x,Fintype (E x)] [∀ x,Fintype (D x)]
  [∀ x,DecidableEq (P₀ x)] [∀ x,DecidableEq (P₁ x)]
  [∀ x,DecidableEq (P₂ x)] [∀ x,DecidableEq (P₃ x)]
  [∀ x,DecidableEq (F x)] [∀ x,DecidableEq (E x)] [∀ x,DecidableEq (D x)]
  (C:∀ x,Data (P₀ x) (P₁ x) (P₂ x) (P₃ x) (F x) (E x) (D x)) (reverse:X → Bool)
  {μ:Measure X} [IsProbabilityMeasure μ] (hk:ObservableKernel C reverse)
include hk


theorem recorded_process_integrable (A B:Controller.Program Qubit Qubit)
    (T:Controller.Reports A → Controller.Reports B → Controller.Program Final Final) :
    Integrable (fun x => recordedProcess A B T (family C reverse x)) μ := by
  simpa only [recorded_linear_return] using MatrixIntegral.linear_integrable
    (recordedProcessLinear A B T) (family_integrable (μ:=μ) C reverse hk)

theorem recorded_native_integrable (A B:Controller.Program Qubit Qubit)
    (T:Controller.Reports A → Controller.Reports B → Controller.Program Final Final) :
    Integrable (fun x => recordedNative (C x) (reverse x) A B T) μ := by
  simpa only [recorded_return,family] using recorded_process_integrable (μ:=μ) C reverse hk A B T

theorem recorded_average_return (A B:Controller.Program Qubit Qubit)
    (T:Controller.Reports A → Controller.Reports B → Controller.Program Final Final) :
    (∫ x,recordedNative (C x) (reverse x) A B T ∂μ)=
      recordedProcess A B T (process C reverse μ) := by
  have he := MatrixIntegral.linear_return (recordedProcessLinear A B T)
    (family_integrable (μ:=μ) C reverse hk)
  simpa only [recorded_linear_return,recorded_return,process,Comb.Selector.barycenter,family]
    using he.symm

theorem recorded_average_future {O:Type} [Fintype O] [DecidableEq O]
    (A B:Controller.Program Qubit Qubit)
    (T:Controller.Reports A → Controller.Reports B → Controller.Program Final Final)
    (g:History (Final×RunReports A B T) O) :
    g.output (∫ x,recordedNative (C x) (reverse x) A B T ∂μ)=
      g.output (recordedProcess A B T (process C reverse μ)) := by
  rw [recorded_average_return C reverse hk]

end Selector
end SixBirdsQGGR.Process.OriginalClosedComb
