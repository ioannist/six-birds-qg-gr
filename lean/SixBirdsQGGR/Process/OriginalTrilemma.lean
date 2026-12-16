import SixBirdsQGGR.Process.OriginalCombRetainedSelectors

/-! Native declared-assay obstruction for original FO+LL mixtures. Actual
singleton tomography words, all outcomes and calibrated final effects are
compared. Full RS must reproduce this finite assay; the three escapes and
whole inter-run transcript semantics are separate constructions. -/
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

def assayEvent (x:X) (r:ProductFrame.Settings) (a b f:Qubit) : ℂ :=
 Matrix.trace (LocalFrame.finalEffect r.2.2 f * deviceOutput (C x) (firstDevice x) (secondDevice x)
 (reverse x) (wordHistory [.tomography r.1] (a,())) (wordHistory [.tomography r.2.1] (b,())))

def averageAssay (r:ProductFrame.Settings) (a b f:Qubit) : ℂ :=
 ∫ x,assayEvent C reverse firstDevice secondDevice x r a b f ∂μ

theorem assay_integrable (r:ProductFrame.Settings) (a b f:Qubit) :
 Integrable (fun x => assayEvent C reverse firstDevice secondDevice x r a b f) μ := by
 exact MatrixIntegral.linear_integrable (Comb.Selector.traceProduct (LocalFrame.finalEffect r.2.2 f))
  (actual_device_integrable (μ:=μ) C reverse hk firstDevice secondDevice hf hs
   (wordHistory [.tomography r.1] (a,())) (wordHistory [.tomography r.2.1] (b,())))

theorem average_assay_return (r:ProductFrame.Settings) (a b f:Qubit) :
 averageAssay (μ:=μ) C reverse firstDevice secondDevice r a b f=
 MeasurementReturn.probability r a b f (process C reverse μ) := by
 have he := MatrixIntegral.linear_return
  (Comb.Selector.traceProduct (LocalFrame.finalEffect r.2.2 f))
  (actual_device_integrable (μ:=μ) C reverse hk firstDevice secondDevice hf hs
   (wordHistory [.tomography r.1] (a,())) (wordHistory [.tomography r.2.1] (b,())))
 simp only [Comb.Selector.traceProduct,LinearMap.coe_mk,AddHom.coe_mk] at he
 change (∫ x,Matrix.trace (LocalFrame.finalEffect r.2.2 f *
  deviceOutput (C x) (firstDevice x) (secondDevice x) (reverse x)
   (wordHistory [.tomography r.1] (a,())) (wordHistory [.tomography r.2.1] (b,()))) ∂μ)=_
 rw [← he,actual_device_average_return C reverse hk firstDevice secondDevice hf hs]
 rw [← Operational.History.Output.process_output_pairing]
 simp only [MeasurementReturn.probability,word_signature,Operational.TrustedLab.singleton_choi,
  Operational.TrustedLab.tomography_choi]

/-- Scores all public events; the zero-score events are never discarded. -/
def nativeAssayStatistic : ℝ := ∑ r:ProductFrame.Settings,∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,
 WitnessMeasurement.outcomeWeight r a b f *
 (averageAssay (μ:=μ) C reverse firstDevice secondDevice r a b f).re

theorem native_assay_statistic_return :
 nativeAssayStatistic (μ:=μ) C reverse firstDevice secondDevice=
 (WitnessMeasurement.measured (process C reverse μ)).re := by
 simp only [nativeAssayStatistic,average_assay_return C reverse hk firstDevice secondDevice hf hs,
  WitnessMeasurement.measured,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
  zero_mul,sub_zero]

theorem native_assay_nonnegative :
 0≤nativeAssayStatistic (μ:=μ) C reverse firstDevice secondDevice := by
 rw [native_assay_statistic_return C reverse hk firstDevice secondDevice hf hs,
  WitnessMeasurement.measured_selected]
 exact (Complex.nonneg_iff.mp (measured_witness_nonnegative C reverse hk)).1

theorem no_reference_assay :
 nativeAssayStatistic (μ:=μ) C reverse firstDevice secondDevice≠-(1/16:ℝ) := by
 have h := native_assay_nonnegative (μ:=μ) C reverse hk firstDevice secondDevice hf hs
 intro he
 rw [he] at h
 norm_num at h

/-- Reference events are actual prepared singleton-word observations. -/
theorem no_reference_native_table : ¬∀ r:ProductFrame.Settings,∀ a b f:Qubit,
 (averageAssay (μ:=μ) C reverse firstDevice secondDevice r a b f).re=
 Operational.Experiments.Physical.CalibratedWitness.calibration
  WitnessMeasurement.reference.val r a b f := by
 intro ht
 apply no_reference_assay (μ:=μ) C reverse hk firstDevice secondDevice hf hs
 simp only [nativeAssayStatistic,ht,WitnessMeasurement.native_event_return]
 have he : (WitnessMeasurement.measured WitnessModel.coherent).re=-(1/16:ℝ) := by
  rw [WitnessMeasurement.represented_values.1]
  norm_num
 simpa only [WitnessMeasurement.measured,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
  Complex.ofReal_im,zero_mul,sub_zero] using he

omit hf hs in
theorem f45_calibrated_no_reference_table
 (hfl:∀ x,LocalToDomain (History.signature (I:=Qubit) (O:=Qubit))
  (fun h => (firstDevice x h).output))
 (hsl:∀ x,LocalToDomain (History.signature (I:=Qubit) (O:=Qubit))
  (fun h => (secondDevice x h).output))
 (hfc:∀ x,WitnessMeasurement.UnitaryCalibrated (C x).firstIn (C x).firstOut (firstDevice x))
 (hsc:∀ x,WitnessMeasurement.UnitaryCalibrated (C x).secondIn (C x).secondOut (secondDevice x)) :
 ¬∀ r:ProductFrame.Settings,∀ a b f:Qubit,
 (averageAssay (μ:=μ) C reverse firstDevice secondDevice r a b f).re=
 Operational.Experiments.Physical.CalibratedWitness.calibration
  WitnessMeasurement.reference.val r a b f := by
 apply no_reference_native_table (μ:=μ) C reverse hk firstDevice secondDevice
 · intro x
   exact (WitnessMeasurement.unitary_LL_equivalence _ _ _).mpr ⟨hfl x,hfc x⟩
 · intro x
   exact (WitnessMeasurement.unitary_LL_equivalence _ _ _).mpr ⟨hsl x,hsc x⟩

end SixBirdsQGGR.Process.OriginalClosedComb.Selector
