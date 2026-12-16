import SixBirdsQGGR.Entropy.LogWitnessReturn
import SixBirdsQGGR.Certificates.Q5IntervalData
import SixBirdsQGGR.Certificates.Q5ReadoutLogData

/-! The proved original normalization/log program returns every existing
probability-endpoint, flat and factor witness. This covers 41 original records;
the 22 factor outputs also return their exact serialized decimal-grid bounds. -/
namespace SixBirdsQGGR.Certificates
open LogCertificate

theorem q5LogWitnesses_terms (e i : Fin 3) :
    (q5LogLoWitness e i).terms=24 ∧ (q5LogHiWitness e i).terms=24 := by
  have h : ∀ e i : Fin 3,(q5LogLoWitness e i).terms=24 ∧ (q5LogHiWitness e i).terms=24 := by
    decide +kernel
  exact h e i

theorem q5FactorLogWitness_terms (p : Q5LogFactor) : (q5FactorLogWitness p).terms=24 := by
  have h : ∀ p : Q5LogFactor,(q5FactorLogWitness p).terms=24 := by decide +kernel
  exact h p

theorem q5FactorLogWitness_valid (p : Q5LogFactor) : (q5FactorLogWitness p).Valid := by
  have h : (q5FactorLogWitness p).Accept (q5FactorLogLower p) (q5FactorLogUpper p) :=
    of_decide_eq_true (q5FactorLog_checks p)
  exact h.1

theorem q5LogLo_program (e i : Fin 3) :
    logBoundsProgram (q5ProbabilityLo e i) 24=
      some ((q5LogLoWitness e i).lower,(q5LogLoWitness e i).upper) := by
  have h := (q5LogLoWitness e i).program_return (q5LogWitnesses_valid e i).1
  rw [(q5LogWitnesses_valid e i).2.2.1,(q5LogWitnesses_terms e i).1] at h
  exact h

theorem q5LogHi_program (e i : Fin 3) :
    logBoundsProgram (q5ProbabilityHi e i) 24=
      some ((q5LogHiWitness e i).lower,(q5LogHiWitness e i).upper) := by
  have h := (q5LogHiWitness e i).program_return (q5LogWitnesses_valid e i).2.1
  rw [(q5LogWitnesses_valid e i).2.2.2,(q5LogWitnesses_terms e i).2] at h
  exact h

theorem q5LogFlat_program : logBoundsProgram 3 24=
    some (q5LogFlatWitness.lower,q5LogFlatWitness.upper) :=
  q5LogFlatWitness.program_return q5LogFlatWitness_valid

theorem q5FactorLog_program (p : Q5LogFactor) :
    logBoundsProgram (q5LogFactor p) 24=
      some ((q5FactorLogWitness p).lower,(q5FactorLogWitness p).upper) := by
  have h := (q5FactorLogWitness p).program_return (q5FactorLogWitness_valid p)
  rw [q5FactorLogWitness_argument,q5FactorLogWitness_terms] at h
  exact h

theorem q5Endpoint_normalization_returns (e i : Fin 3) :
    Normalization.witness (q5LogLoWitness e i).argument
      ((q5LogLoWitness e i).argument_pos (q5LogWitnesses_valid e i).1) 24=q5LogLoWitness e i ∧
    Normalization.witness (q5LogHiWitness e i).argument
      ((q5LogHiWitness e i).argument_pos (q5LogWitnesses_valid e i).2.1) 24=q5LogHiWitness e i := by
  have hl := (q5LogLoWitness e i).generated_return (q5LogWitnesses_valid e i).1
  have hh := (q5LogHiWitness e i).generated_return (q5LogWitnesses_valid e i).2.1
  rw [(q5LogWitnesses_terms e i).1] at hl
  rw [(q5LogWitnesses_terms e i).2] at hh
  exact ⟨hl,hh⟩

theorem q5Flat_normalization_return :
    Normalization.witness 3 (by norm_num) 24=q5LogFlatWitness :=
  q5LogFlatWitness.generated_return q5LogFlatWitness_valid

theorem q5Factor_normalization_return (p : Q5LogFactor) :
    Normalization.witness (q5FactorLogWitness p).argument
      ((q5FactorLogWitness p).argument_pos (q5FactorLogWitness_valid p)) 24=q5FactorLogWitness p := by
  have h := (q5FactorLogWitness p).generated_return (q5FactorLogWitness_valid p)
  rwa [q5FactorLogWitness_terms] at h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem q5FactorLog_outward_fields (p : Q5LogFactor) :
    outwardLower (q5FactorLogWitness p).lower 100000000000000000000=q5FactorLogLower p ∧
      outwardUpper (q5FactorLogWitness p).upper 100000000000000000000=q5FactorLogUpper p := by
  have h : ∀ p : Q5LogFactor,
    outwardLower (q5FactorLogWitness p).lower 100000000000000000000=q5FactorLogLower p ∧
      outwardUpper (q5FactorLogWitness p).upper 100000000000000000000=q5FactorLogUpper p := by
    decide +kernel
  exact h p

theorem q5FactorLog_rounded_program (p : Q5LogFactor) :
    roundedLogBoundsProgram (q5LogFactor p) 24 100000000000000000000=
      some (q5FactorLogLower p,q5FactorLogUpper p) := by
  have h := (q5FactorLogWitness p).rounded_program_return (q5FactorLogWitness_valid p)
    100000000000000000000 (by norm_num)
  rw [q5FactorLogWitness_argument,q5FactorLogWitness_terms,
    (q5FactorLog_outward_fields p).1,(q5FactorLog_outward_fields p).2] at h
  exact h

end SixBirdsQGGR.Certificates
