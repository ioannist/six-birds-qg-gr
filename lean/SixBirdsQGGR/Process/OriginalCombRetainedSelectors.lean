import SixBirdsQGGR.Process.OriginalCombTrustedSelectors
import SixBirdsQGGR.Process.RetainedAncillas
import SixBirdsQGGR.Process.OriginalCombController

/-! One original FO+LL process also returns arbitrary retained local quantum
outputs, including off-diagonal coherences. Bending is only an algebraic tester
representation. Physical normalization uses the original native G/H maps.
The strategy law, frames and primitive source/channels precede every tester. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open scoped SixBirdsQGGR.MatrixIntegral
open MeasureTheory
namespace SixBirdsQGGR.Process.OriginalClosedComb
open LocalOperation UnitaryPorts.RetainedAncillas

section Native
variable {P₀ P₁ P₂ P₃ F E D : Type}
  [Fintype P₀] [Fintype P₁] [Fintype P₂] [Fintype P₃] [Fintype F]
  [Fintype E] [Fintype D]
  [DecidableEq P₀] [DecidableEq P₁] [DecidableEq P₂] [DecidableEq P₃]
  [DecidableEq F] [DecidableEq E] [DecidableEq D]
  (C:Data P₀ P₁ P₂ P₃ F E D) (reverse:Bool)

  {α β γ δ ε A B:Type} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype δ] [Fintype ε] [Fintype A] [Fintype B]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ε]
  (G:A → CMatrix (δ×Qubit) (α×Qubit)) (H:B → CMatrix (ε×Qubit) (β×Qubit))
  (σ:CMatrix ((α×β)×γ) ((α×β)×γ))

def nativeRetainedOutput : CMatrix (((δ×ε)×γ)×Final) (((δ×ε)×γ)×Final) :=
  (UnitaryPorts.Frame.tensorLeft ((δ×ε)×γ) C.finalCoordinates).action
    (if reverse then retainedOutputBA (context C) G H σ else retainedOutput (context C) G H σ)

def retainedTesterOutput (W:CMatrix Wire Wire) :
    CMatrix (((δ×ε)×γ)×Final) (((δ×ε)×γ)×Final) :=
  Comb.testerOutput W (sourceChoi (bend G)) (sourceChoi (bend H))
    (liftInput (δ:=δ) (ε:=ε) σ)

theorem native_retained_return : nativeRetainedOutput C reverse G H σ=
    retainedTesterOutput G H σ (matrix C reverse) := by
  cases reverse
  · exact retained_tester_return (context C) G H σ
  · exact retained_tester_BA_return (context C) G H σ

theorem native_retained_trace
    (hG:∑ k,(G k).conjTranspose*G k=1) (hH:∑ l,(H l).conjTranspose*H l=1) :
    Matrix.trace (nativeRetainedOutput C reverse G H σ)=Matrix.trace σ := by
  cases reverse
  · simpa only [nativeRetainedOutput,Bool.false_eq_true,if_false,UnitaryPorts.action_trace]
      using retained_trace_preserved (context C) G H hG hH σ
  · simpa only [nativeRetainedOutput,if_true,UnitaryPorts.action_trace]
      using retained_BA_trace_preserved (context C) G H hG hH σ

end Native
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


section Retained
variable {α β γ δ ε A B:Type} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype δ] [Fintype ε] [Fintype A] [Fintype B]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ε]
  (G:A → CMatrix (δ×Qubit) (α×Qubit)) (H:B → CMatrix (ε×Qubit) (β×Qubit))
  (σ:CMatrix ((α×β)×γ) ((α×β)×γ))

theorem retained_integrable : Integrable (fun x => nativeRetainedOutput (C x) (reverse x) G H σ) μ := by
  simpa only [native_retained_return,retainedTesterOutput,family] using Comb.Selector.output_integrable
    (family_integrable (μ:=μ) C reverse hk) (sourceChoi (bend G)) (sourceChoi (bend H))
    (liftInput (δ:=δ) (ε:=ε) σ)

theorem retained_average_return : (∫ x,nativeRetainedOutput (C x) (reverse x) G H σ ∂μ)=
    retainedTesterOutput G H σ (process C reverse μ) := by
  simp only [native_retained_return,retainedTesterOutput]
  exact (Comb.Selector.output_return (family_integrable (μ:=μ) C reverse hk)
    (sourceChoi (bend G)) (sourceChoi (bend H)) (liftInput (δ:=δ) (ε:=ε) σ)).symm

theorem retained_future_return {O:Type} [Fintype O] [DecidableEq O]
    (g:History (((δ×ε)×γ)×Final) O) :
    g.output (∫ x,nativeRetainedOutput (C x) (reverse x) G H σ ∂μ)=
      g.output (retainedTesterOutput G H σ (process C reverse μ)) := by
  rw [retained_average_return C reverse hk]
end Retained

/-- Universal retained-output return beneath a single process quantifier. -/
def ReturnsRetained (W:CMatrix Wire Wire) : Prop :=
  ∀ (α β γ δ ε A B:Type) [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] [Fintype A] [Fintype B]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ε]
    (G:A → CMatrix (δ×Qubit) (α×Qubit)) (H:B → CMatrix (ε×Qubit) (β×Qubit))
    (σ:CMatrix ((α×β)×γ) ((α×β)×γ)),
    (∫ x,nativeRetainedOutput (C x) (reverse x) G H σ ∂μ)=retainedTesterOutput G H σ W

/-- Original finite quantum-comb FO+LL endpoint: no cone/return field or RS premise.
The same W works for every local history and arbitrary finite input/output
ancillary extension. Internal accessible reports use controller_reports_forget
and controller_report_return; external complete reports use recorded_average_return. -/
theorem original_fo_ll_complete : ∃ W:CMatrix Wire Wire,
    W.PosSemidef ∧ Matrix.trace W=4 ∧ CausalCone W ∧ ProbabilityValid W ∧
    (∀ a b:History Qubit Qubit,averageOutput C reverse μ a b=
      Operational.History.Output.processOutput a.signature.val b.signature.val W) ∧
    ReturnsAncillary (μ:=μ) C reverse W ∧ ReturnsRetained (μ:=μ) C reverse W := by
  refine ⟨process C reverse μ,process_positive C reverse hk,process_trace C reverse hk,
    process_cone C reverse hk,process_probability_valid C reverse hk,?_,?_,?_⟩
  · exact full_output_return C reverse hk
  · intro α β γ A B _ _ _ _ _ _ K L σ
    exact ancillary_average_return C reverse hk K L σ
  · intro α β γ δ ε A B _ _ _ _ _ _ _ _ _ _ _ _ G H σ
    exact retained_average_return C reverse hk G H σ

end Selector
end SixBirdsQGGR.Process.OriginalClosedComb
