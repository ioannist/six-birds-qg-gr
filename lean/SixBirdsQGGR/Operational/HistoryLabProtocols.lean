import SixBirdsQGGR.Operational.TrustedLabWords
import SixBirdsQGGR.Operational.HistoryTomography
import SixBirdsQGGR.Process.LocalFrameContract

/-! Complete finite trusted words with separate target and geometry settings.
The calibrated native geometry table is defined from scalar routes; its
positive cone is recognized only after genuine filter inclusion is proved. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Operational.History.Protocols
open Process Wiring TrustedLab

inductive TargetSetting | discard | sector | interference | imaginary
  deriving DecidableEq, Fintype

def imaginaryVector (o t : Qubit) : ℂ :=
  if t=0 then 1 else if o=0 then Complex.I else -Complex.I

def targetEffect (r : TargetSetting) (o : Qubit) : CMatrix Qubit Qubit :=
  match r with
  | .discard => if o=0 then 1 else 0
  | .sector => readingEffect .sector o
  | .interference => readingEffect .interference o
  | .imaginary => (1/2 : ℝ) • Matrix.vecMulVec (imaginaryVector o) (star (imaginaryVector o))

theorem target_positive (r : TargetSetting) (o : Qubit) : (targetEffect r o).PosSemidef := by
  cases r
  · unfold targetEffect
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  · exact reading_effect_positive .sector o
  · exact reading_effect_positive .interference o
  · exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num)

theorem target_complete (r : TargetSetting) : ∑ o : Qubit, targetEffect r o = 1 := by
  cases r
  · simp [targetEffect,Fin.sum_univ_two]
  · exact reading_effect_complete .sector
  · exact reading_effect_complete .interference
  · ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [targetEffect,imaginaryVector,Fin.sum_univ_two,Matrix.vecMulVec,
        Complex.real_smul,Matrix.one_apply,Complex.ext_iff,Complex.star_def,map_ofNat]

theorem lab_tomographic_contraction (i j k l : LocalFrame.Local) :
    (∑ r : LocalFrame.Setting, choi (.tomography r) 0 i j * (2*LocalFrame.dual r l k)) =
      if i=k ∧ j=l then 1 else 0 := by
  rw [← LocalFrame.contraction i j k l]
  apply Finset.sum_congr rfl
  intro r _
  simp only [tomography_choi,LocalFrame.instrument,LocalFrame.branch,ite_true,
    Matrix.smul_apply,smul_eq_mul]
  ring

def response (s : Data) (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (r : TargetSetting) (f : Qubit)
    (z : Reading) (o : Qubit) : ℂ :=
  Wiring.response s ψ (wordChoi P w) (wordChoi Q v) (targetEffect r f) z o

def probability (s : Data) (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (r : TargetSetting) (f : Qubit)
    (z : Reading) (o : Qubit) : ℝ := (response s ψ P Q w v r f z o).re

theorem response_return (s : Data) (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (r : TargetSetting) (f : Qubit) (z : Reading) (o : Qubit) :
    response s ψ P Q w v r f z o = bornFinal (wordChoi P w) (wordChoi Q v)
      (targetEffect r f ⊗ₖ readingEffect z o) (switch ψ (matrix s)) :=
  response_born_return s ψ _ _ _ z o

theorem probability_born_return (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : TargetSetting) (f : Qubit) (z : Reading) (o : Qubit) :
    (probability s ψ P Q w v r f z o : ℂ) = bornFinal (wordChoi P w) (wordChoi Q v)
      (targetEffect r f ⊗ₖ readingEffect z o) (switch ψ (matrix s)) := by
  rw [← response_return]
  apply Complex.ext
  · rfl
  · exact (Wiring.response_real s hs ψ _ _ (word_choi_positive P w)
      (word_choi_positive Q v) _ (target_positive r f) z o).symm

theorem probability_continuous (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (r : TargetSetting) (f : Qubit) (z : Reading) (o : Qubit) :
    Continuous (fun s : Data => probability s ψ P Q w v r f z o) := by
  simp only [probability,response,Wiring.response,Fin.sum_univ_two]
  simp only [weight,ite_true,show (1 : Qubit) ≠ 0 by decide,ite_false]
  fun_prop

theorem probability_nonnegative (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : TargetSetting) (f : Qubit) (z : Reading) (o : Qubit) :
    0 ≤ probability s ψ P Q w v r f z o :=
  Wiring.probability_nonnegative s hs ψ _ _ (word_choi_positive P w)
    (word_choi_positive Q v) _ (target_positive r f) z o

theorem probability_normalized (s : Data) (hs : Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (P Q : List Symbol)
    (r : TargetSetting) (z : Reading) :
    (∑ w : Outcomes P, ∑ v : Outcomes Q, ∑ f : Qubit, ∑ o : Qubit,
      probability s ψ P Q w v r f z o) = 1 :=
  Wiring.probability_normalized s hs hn ψ hψ (wordChoi P) (wordChoi Q) (targetEffect r)
    (word_total_tp P) (word_total_tp Q) (target_complete r) z

theorem probability_at_most_one (s : Data) (hs : Positive s) (hn : History.Normalized s)
    (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (r : TargetSetting) (f : Qubit) (z : Reading) (o : Qubit) :
    probability s ψ P Q w v r f z o ≤ 1 :=
  Wiring.probability_at_most_one s hs hn ψ hψ (wordChoi P) (wordChoi Q) (targetEffect r)
    (word_choi_positive P) (word_choi_positive Q) (target_positive r)
    (word_total_tp P) (word_total_tp Q) (target_complete r) z w v f o

theorem sector_target (o : Qubit) : targetEffect .sector o = (sectorDensity o).matrix := by
  ext a b
  fin_cases o <;> fin_cases a <;> fin_cases b <;>
    simp [targetEffect,readingEffect,readingCoefficient,sectorDensity,Matrix.diagonal_apply]

theorem plus_reading : readingEffect .interference 0 = WitnessModel.control.matrix := by
  ext a b
  simp [readingEffect,readingCoefficient,WitnessModel.control_entry]

theorem filter_probability_return (s : Data) (P : List TrustedFilter.Symbol)
    (w : TrustedFilter.Outcomes P) :
    probability s WitnessModel.target (P.map Symbol.filter) [.flip]
      (embedOutcome P w) (0,()) .sector 1 .interference 0 = History.probability s P w 0 := by
  have he : response s WitnessModel.target (P.map Symbol.filter) [.flip]
      (embedOutcome P w) (0,()) .sector 1 .interference 0 = (History.probability s P w 0 : ℂ) := by
    rw [response_return,filter_word_choi,singleton_choi,flip_choi,sector_target,plus_reading]
    exact (selected_event_return s P w).symm
  exact congrArg Complex.re he

def WordPositive (s : Data) : Prop :=
  ∀ (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : TargetSetting) (f : Qubit) (z : Reading) (o : Qubit),
    0 ≤ probability s WitnessModel.target P Q w v r f z o

theorem word_positive_iff (s : Data) : WordPositive s ↔ Positive s := by
  constructor
  · intro h
    apply (positive_iff_matrix s).mpr
    apply (TrustedFilter.positive_iff_selected_words (matrix s) (matrix_hermitian s)).mpr
    intro P
    rw [← selected_event_return]
    apply Complex.nonneg_iff.mpr
    constructor
    · rw [← filter_probability_return]
      exact h _ _ _ _ _ _ _ _
    · simp
  · intro hs P Q w v r f z o
    exact probability_nonnegative s hs _ P Q w v r f z o

theorem z_protocol (s : Data) :
    probability s WitnessModel.target [] [] () () .discard 0 .sector 0 = zReadout s := by
  simp [probability,response,empty_choi,targetEffect,zReadout,Wiring.probability]

theorem x_protocol (s : Data) :
    probability s WitnessModel.target [] [] () () .discard 0 .interference 0 = xReadout s := by
  simp [probability,response,empty_choi,targetEffect,xReadout,Wiring.probability]

theorem context_protocol (s : Data) :
    probability s WitnessModel.target [.canonicalA] [.canonicalB] (0,()) (0,())
      .discard 0 .interference 0 = contextReadout s := by
  simp [probability,response,singleton_choi,canonical_a_choi,canonical_b_choi,
    targetEffect,contextReadout,Wiring.probability]

def Equivalent (s t : Data) : Prop :=
  ∀ (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (r : TargetSetting) (f : Qubit) (z : Reading) (o : Qubit),
    probability s WitnessModel.target P Q w v r f z o =
      probability t WitnessModel.target P Q w v r f z o

theorem equivalent_iff_eq (s t : Data) (hs : History.Normalized s) (ht : History.Normalized t) :
    Equivalent s t ↔ s=t := by
  constructor
  · intro h
    apply tomography_faithful s t hs ht
    · simpa only [z_protocol] using h [] [] () () .discard 0 .sector 0
    · simpa only [x_protocol] using h [] [] () () .discard 0 .interference 0
    · simpa only [context_protocol] using
        h [.canonicalA] [.canonicalB] (0,()) (0,()) .discard 0 .interference 0
  · rintro rfl P Q w v r f z o
    rfl

end SixBirdsQGGR.Operational.History.Protocols
