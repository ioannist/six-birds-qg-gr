import SixBirdsQGGR.Completion.CheckedSourceCounts
import SixBirdsQGGR.Completion.EarnedRows

/-! One finite product law. At no point does the count decoder read a
true mean, sign, enclosure event or verdict. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Assay
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument

/-- Eligibility fixes the maintained experimental conditions. It contains
no hypothesis on a sign, interval, confidence level or classifier output. -/
structure Eligible (r : Row) (m : Model) : Prop where
  admission : admitted r m
  inspection : Earned.tests r m
  sequential : r.mechanism = .seqAGBG → m.core.direct = none
  newton : NewtonSourceLaw m.force
  generator : GeneratorLaw m
  zych : ZychPrimitiveLaw m.temporal
  xUniform : ∀ i, m.temporal.choiceX i = 1/2
  yUniform : ∀ i, m.temporal.choiceY i = 1/2
  same : SharedWordLaw m
  spectrum : SpectralLaw m.spectral
  coupled : HybridCouplingLaw m
  range : forceSignal m ≤ 1
  response : Pulse.Shape m.spectral
  gap : Parity.Gap m

abbrev Data := (Potential.Outcome × Pulse.Outcome) × (Tomography.Outcome × Parity.Outcome)

def native (m : Model) := (FrozenCarrier.nativeOutput m.core m.point).marginalRight

def law (m : Model) : Measure Data :=
  ((Potential.trial m).prod (Pulse.trial m)).prod
    ((Tomography.trial (native m)).prod (Parity.trial m))

/-- The two audit bits record whether the inspection was released and
whether a direct edge was found. All readings here are symbolic. -/
def decode (k : Comparator) (release direct : Bool) (ω : Data) : Records.RawRecord where
  version := 1
  domain := .symbolicRow
  sourceIdentifier := "same-preparation-replicas"
  protocolIdentifier := "contrast-frame-parity-pulse-1"
  failedProtocol := false
  confidenceFailure := Adequacy.declaredAlpha
  errorModel := .simultaneous
  fieldFailure _ := 0
  force := some (Potential.interval ω.1.1)
  negativity := some (Tomography.interval ω.2.1)
  branches := some (Parity.estimate true ω.2.2)
  spectrum := some (Pulse.interval ω.1.2)
  mechanismEvidence :=
    if release then ⟨some direct, some (!direct), some true⟩ else ⟨none,none,none⟩
  comparator := k
  trustedInstruments := true
  freeChoices := true
  localizedEvents := true
  sameMediator := true

def protocol (r : Row) (m : Model) : Protocol where
  Outcome := Data
  measurable := inferInstanceAs (MeasurableSpace Data)
  law := law m
  raw := decode r.comparator (r.mechanism != .unresolved) m.core.direct.isSome
  model := m
  comparator := r.comparator
  intendedRows := {r}
  alpha := Adequacy.declaredAlpha

/-- Only the two marginal bounds are charged in this step. -/
theorem combine {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (P : X → Prop) (Q : Y → Prop)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : IsProbabilityMeasure μ) (hq : IsProbabilityMeasure ν)
    (h : μ {x | ¬ P x} ≤ ENNReal.ofReal a) (k : ν {y | ¬ Q y} ≤ ENNReal.ofReal b) :
    IsProbabilityMeasure (μ.prod ν) ∧
    μ.prod ν {z | ¬ (P z.1 ∧ Q z.2)} ≤ ENNReal.ofReal (a+b) := by
  let S := {x | ¬ P x} ×ˢ (Set.univ : Set Y)
  let T := (Set.univ : Set X) ×ˢ {y | ¬ Q y}
  have sub : {z : X × Y | ¬ (P z.1 ∧ Q z.2)} ⊆ S ∪ T := by
    intro z hz
    by_cases h₁ : P z.1
    · exact Or.inr ⟨Set.mem_univ _, fun h₂ => hz ⟨h₁,h₂⟩⟩
    · exact Or.inl ⟨h₁, Set.mem_univ _⟩
  refine ⟨by infer_instance, (measure_mono sub).trans ((measure_union_le _ _).trans ?_)⟩
  rw [ENNReal.ofReal_add ha hb]
  simpa only [S,T,Measure.prod_prod,measure_univ,mul_one,one_mul] using
    (show μ {x | ¬ P x} + ν {y | ¬ Q y} ≤ ENNReal.ofReal a + ENNReal.ofReal b from
      add_le_add h k)

theorem measured (r : Row) (m : Model) (h : Eligible r m) :
    IsProbabilityMeasure (protocol r m).law ∧
      (protocol r m).law (protocol r m).EnclosureFailure ≤ ENNReal.ofReal (11/400) := by
  obtain ⟨hp,hf⟩ := Potential.sampling m h.newton h.range
  obtain ⟨hq,hs⟩ := Pulse.sampling m h.spectrum h.response
  obtain ⟨ht,_,hn⟩ := Tomography.uniform_sampling (native m)
  obtain ⟨hu,_,ho⟩ := Parity.joint_sampling m true (fun _ => h.gap)
  have f := combine _ _ _ _ _ _ (by norm_num) (by norm_num) hp hq hf hs
  have g := combine _ _ _ _ _ _ (by norm_num) (by norm_num) ht hu hn ho
  have tot := combine _ _ _ _ _ _ (by norm_num) (by norm_num) f.1 g.1 f.2 g.2
  refine ⟨tot.1, (measure_mono ?_).trans (tot.2.trans (ENNReal.ofReal_le_ofReal (by norm_num)))⟩
  intro ω hbad hgood
  exact hbad ⟨hgood.1.1,hgood.2.1,hgood.2.2,hgood.1.2⟩

end SixBirdsQGGR.Completion.Assay
