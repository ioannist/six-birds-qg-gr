import SixBirdsQGGR.Process.OriginalCombReportedSelectors

/-! The original FO+LL landing for actual calibrated devices, rather than only
canonical lift notation. F45 locality and calibration construct trusted action.
The same fixed selector process returns every tested operation; RS is absent.
Standard ancillary composition is the separately checked physical bridge. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open scoped SixBirdsQGGR.MatrixIntegral
open MeasureTheory
namespace SixBirdsQGGR.Process.OriginalClosedComb.Selector
open SixBirdsQGGR.Process.LocalOperation
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality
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


variable
  (firstDevice:∀ x,History Qubit Qubit → History (P₀ x) (P₁ x))
  (secondDevice:∀ x,History Qubit Qubit → History (P₂ x) (P₃ x))
  (hf:∀ x,WitnessMeasurement.UnitaryTrusted (C x).firstIn (C x).firstOut (firstDevice x))
  (hs:∀ x,WitnessMeasurement.UnitaryTrusted (C x).secondIn (C x).secondOut (secondDevice x))
include hf hs

theorem actual_device_integrable (a b:History Qubit Qubit) :
    Integrable (fun x => deviceOutput (C x) (firstDevice x) (secondDevice x) (reverse x) a b) μ := by
  simpa only [trusted_device_return _ _ _ (hf _) (hs _)] using
    output_integrable (μ:=μ) C reverse hk a b

theorem actual_device_average_return (a b:History Qubit Qubit) :
    (∫ x,deviceOutput (C x) (firstDevice x) (secondDevice x) (reverse x) a b ∂μ)=
      Operational.History.Output.processOutput a.signature.val b.signature.val (process C reverse μ) := by
  simpa only [trusted_device_return _ _ _ (hf _) (hs _)] using
    full_output_return (μ:=μ) C reverse hk a b

theorem trusted_fo_ll_cone : ∃ W:CMatrix Wire Wire,
    W.PosSemidef ∧ Matrix.trace W=4 ∧ CausalCone W ∧ ProbabilityValid W ∧
    (∀ a b:History Qubit Qubit,
      (∫ x,deviceOutput (C x) (firstDevice x) (secondDevice x) (reverse x) a b ∂μ)=
        Operational.History.Output.processOutput a.signature.val b.signature.val W) ∧
    ReturnsAncillary (μ:=μ) C reverse W := by
  refine ⟨process C reverse μ,process_positive C reverse hk,process_trace C reverse hk,
    process_cone C reverse hk,process_probability_valid C reverse hk,?_,?_⟩
  · exact actual_device_average_return C reverse hk firstDevice secondDevice hf hs
  · intro α β γ A B _ _ _ _ _ _ K L σ
    exact ancillary_average_return C reverse hk K L σ

omit hf hs in
theorem calibrated_fo_ll_cone
    (hfl:∀ x,LocalToDomain (History.signature (I:=Qubit) (O:=Qubit))
      (fun h => (firstDevice x h).output))
    (hsl:∀ x,LocalToDomain (History.signature (I:=Qubit) (O:=Qubit))
      (fun h => (secondDevice x h).output))
    (hfc:∀ x,WitnessMeasurement.UnitaryCalibrated (C x).firstIn (C x).firstOut (firstDevice x))
    (hsc:∀ x,WitnessMeasurement.UnitaryCalibrated (C x).secondIn (C x).secondOut (secondDevice x)) :
    ∃ W:CMatrix Wire Wire,W.PosSemidef ∧ Matrix.trace W=4 ∧ CausalCone W ∧ ProbabilityValid W ∧
      (∀ a b:History Qubit Qubit,
        (∫ x,deviceOutput (C x) (firstDevice x) (secondDevice x) (reverse x) a b ∂μ)=
          Operational.History.Output.processOutput a.signature.val b.signature.val W) ∧
      ReturnsAncillary (μ:=μ) C reverse W := by
  apply trusted_fo_ll_cone C reverse hk firstDevice secondDevice
  · intro x
    exact (WitnessMeasurement.unitary_LL_equivalence _ _ _).mpr ⟨hfl x,hfc x⟩
  · intro x
    exact (WitnessMeasurement.unitary_LL_equivalence _ _ _).mpr ⟨hsl x,hsc x⟩

end SixBirdsQGGR.Process.OriginalClosedComb.Selector
