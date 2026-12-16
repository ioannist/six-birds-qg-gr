import SixBirdsQGGR.Process.UnitaryFrameControls

/-! Physical feedback between the two unknown lab slots. Complete link and
final channels depend on reported outcomes, never on tested setting labels.
Fixing the reported outcomes constructs a complete comparison context; it
does not normalize the selected event or return the full feedback table. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.Feedback
open LocalOperation UnitaryPorts

variable {A₀ A₁ B₀ B₁ F E D : Type}
  [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F] [Fintype E] [Fintype D]
  [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁] [DecidableEq F]
  [DecidableEq E] [DecidableEq D]

structure Context (A₀ A₁ B₀ B₁ F E D : Type)
    [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F] [Fintype E] [Fintype D]
    [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁] [DecidableEq F]
    [DecidableEq E] [DecidableEq D] where
  aIn : Frame A₀ (Qubit×E)
  aOut : Frame A₁ (Qubit×E)
  bIn : Frame B₀ (Qubit×D)
  bOut : Frame B₁ (Qubit×D)
  finalPort : Frame F Final
  source : Density A₀
  link : Qubit → History A₁ B₀
  link_complete : ∀ a,(link a).complete
  last : Qubit → Qubit → History B₁ F
  last_complete : ∀ a b,(last a b).complete

variable (C : Context A₀ A₁ B₀ B₁ F E D)

def frozen (a b : Qubit) : UnitaryPorts.Context A₀ A₁ B₀ B₁ F E D where
  aIn := C.aIn
  aOut := C.aOut
  bIn := C.bIn
  bOut := C.bOut
  finalPort := C.finalPort
  source := C.source
  link := C.link a
  link_complete := C.link_complete a
  last := C.last a b
  last_complete := C.last_complete a b

def output (a b : Qubit) (h : History A₀ A₁) (k : History B₀ B₁) : CMatrix F F :=
  (C.last a b).output (k.output ((C.link a).output (h.output C.source.matrix)))

theorem output_frozen (a b : Qubit) (h : History A₀ A₁) (k : History B₀ B₁) :
    output C a b h k=physicalOutput (frozen C a b) h k := rfl

theorem frozen_positive (a b : Qubit) : (matrix (frozen C a b)).PosSemidef := matrix_positive _
theorem frozen_ordered (a b : Qubit) : OrderedAB (matrix (frozen C a b)) := matrix_ordered _
theorem frozen_trace (a b : Qubit) : Matrix.trace (matrix (frozen C a b))=4 := matrix_trace _
theorem frozen_cone (a b : Qubit) : CausalCone (matrix (frozen C a b)) := matrix_cone _

variable (da : History Qubit Qubit → History A₀ A₁) (db : History Qubit Qubit → History B₀ B₁)

def probability (r : ProductFrame.Settings) (a b f : Qubit) : ℂ :=
  Matrix.trace (C.finalPort.symm.action (LocalFrame.finalEffect r.2.2 f)*
    output C a b (da (frameReports r.1 a)) (db (frameReports r.2.1 b)))

def statistic (H : CMatrix Wire Wire) : ℂ := ∑ r : ProductFrame.Settings,
  ((8*(ProductFrame.coefficient H r).re:ℝ):ℂ)*probability C da db r 0 0 0

theorem probability_return (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) (r : ProductFrame.Settings) (a b f : Qubit) :
    probability C da db r a b f=
      MeasurementReturn.probability r a b f (matrix (frozen C a b)) :=
  UnitaryPorts.probability_return (frozen C a b) da db ha hb r a b f

theorem statistic_return (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) (H : CMatrix Wire Wire) :
    statistic C da db H=MeasurementReturn.measured H (matrix (frozen C 0 0)) := by
  simp only [statistic,MeasurementReturn.measured,probability_return C da db ha hb]

theorem hermitian_statistic_return (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) (H : CMatrix Wire Wire) (hH : H.IsHermitian) :
    statistic C da db H=Matrix.trace (H*matrix (frozen C 0 0)) := by
  rw [statistic_return C da db ha hb,MeasurementReturn.measured_return H hH]

theorem witness_nonnegative (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) : 0 ≤ statistic C da db WitnessModel.witness := by
  rw [statistic_return C da db ha hb]
  exact MeasurementReturn.measured_cone_bound _ (frozen_cone C 0 0)

theorem no_reference_witness (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) : statistic C da db WitnessModel.witness≠-(1/16:ℂ) := by
  intro he
  have hp := witness_nonnegative C da db ha hb
  rw [he] at hp
  have hr := (Complex.nonneg_iff.mp hp).1
  norm_num [Complex.div_re] at hr

end SixBirdsQGGR.Process.Feedback
