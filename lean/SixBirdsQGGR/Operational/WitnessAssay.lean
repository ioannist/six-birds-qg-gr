import SixBirdsQGGR.Operational.NominalPackage

/-! A finite signed-score assay for the native witness. One fresh-source
experiment at each context has the stated expectation. The primitive ledger
counts declared source/lab/final/readout invocations. Left/right list entries
name trusted slots, not a global causal order. It does not count hardware synthesis
cost or empirical calibration. Capacity is a checked bound, not an assertion
that a physical payment receipt exists. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments.Physical.CalibratedWitness.Assay
open Process ProductFrame

abbrev Outcome := Qubit×Qubit×Qubit
def score (r : Settings) (o : Outcome) : ℝ := if o=(0,0,0) then weight r else 0

def expectation (n : Nominal.Carrier) (r : Settings) : ℝ :=
  ∑ o : Outcome, score r o * calibration n.val r o.1 o.2.1 o.2.2

theorem expectation_return (n : Nominal.Carrier) (r : Settings) :
    expectation n r=weight r*calibration n.val r 0 0 0 := by
  simp [expectation,score,ite_mul]

theorem total_expectation (n : Nominal.Carrier) :
    (∑ r : Settings, expectation n r)=statistic n.val := by
  simp only [expectation_return,statistic]

theorem total_process_return (n : Nominal.Carrier) :
    (∑ r : Settings, expectation n r)=(WitnessModel.readout (matrix n.val)).re := by
  rw [total_expectation,statistic_return]

theorem outcome_law (n : Nominal.Carrier) (r : Settings) :
    (∀ o : Outcome, 0 ≤ calibration n.val r o.1 o.2.1 o.2.2) ∧
      (∑ o : Outcome, calibration n.val r o.1 o.2.1 o.2.2)=1 := by
  refine ⟨fun o => (calibration_bounds _ _ _ _ _).1,?_⟩
  simpa only [Fintype.sum_prod_type] using calibration_normalized n r

/-- Each probability is executed on an actual initial preparation, trusted
singleton lab words and the existing complete final tomography instrument. -/
theorem actual_prepared_event (n : Nominal.Carrier) (r : Settings) (a b c : Qubit) :
    calibration n.val r a b c=
      observe (initialPublic (Nominal.source n)) [.tomography r.1] [.tomography r.2.1]
        (a,()) (b,()) r.2.2 c := by
  have he : state (initialPublic (Nominal.source n))=n.val := Nominal.source_state n
  rw [← he]
  rfl

inductive Primitive where
  | prepare | left (r : LocalFrame.Setting) | right (r : LocalFrame.Setting)
  | final (r : LocalFrame.Setting) | readout
  deriving DecidableEq

def contextProgram (r : Settings) : List Primitive :=
  [.prepare,.left r.1,.right r.2.1,.final r.2.2,.readout]

def contexts : List Settings := Finset.univ.toList
def program : List Primitive := contexts.flatMap contextProgram

theorem context_length (r : Settings) : (contextProgram r).length=5 := rfl

theorem context_count : contexts.length=4096 := by
  simp [contexts,Fintype.card_prod]

theorem program_length : program.length=20480 := by
  rw [program,List.length_flatMap]
  simp only [context_length,List.map_const',List.sum_replicate]
  rw [context_count]
  norm_num

def unitCost (_ : Primitive) : ℕ := 1
def cost : ℕ := (program.map unitCost).sum
def capacity : ℕ := 32768

theorem cost_exact : cost=20480 := by
  change (program.map (fun _ => (1 : ℕ))).sum=20480
  rw [List.map_const',List.sum_replicate,program_length]
  norm_num

theorem capacity_sufficient : cost ≤ capacity := by rw [cost_exact]; decide

/-- Every actual primitive invocation has a distinct declared capacity slot. -/
def slot (i : Fin program.length) : Fin capacity :=
  ⟨i.val,lt_of_lt_of_le i.isLt (by rw [program_length]; decide)⟩

theorem slot_injective : Function.Injective slot := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun k : Fin capacity => k.val) h

theorem no_reduced_capacity : ¬ cost ≤ 20479 := by rw [cost_exact]; decide

end SixBirdsQGGR.Operational.Experiments.Physical.CalibratedWitness.Assay
