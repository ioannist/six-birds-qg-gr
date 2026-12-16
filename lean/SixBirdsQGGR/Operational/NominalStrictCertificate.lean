import SixBirdsQGGR.Operational.NominalPackageControls

/-! A constructed strict certificate with an explicit finite debit ledger in
declared apparatus-invocation units. One initial preparation and the complete
finite assay are charged; each invocation consumes a distinct capacity token.
The payment count is derived from those debits, not assigned the desired cost.
This is mathematical accounting for the adopted preparation/apparatus rules,
not a hardware synthesis cost, empirical calibration or physical funding claim. -/
noncomputable section
set_option maxRecDepth 4096
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.Funded
open Process Packages

@[irreducible] def invocations : List CalibratedWitness.Assay.Primitive := .prepare :: CalibratedWitness.Assay.program

theorem invocation_count : invocations.length=20481 := by
  rw [invocations,List.length_cons,CalibratedWitness.Assay.program_length]

def debit (i : Fin invocations.length) : Fin CalibratedWitness.Assay.capacity :=
  ⟨i.val,lt_of_lt_of_le i.isLt (by rw [invocation_count]; decide)⟩

theorem debit_injective : Function.Injective debit := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun k : Fin CalibratedWitness.Assay.capacity => k.val) h

@[irreducible] def debited : Finset (Fin CalibratedWitness.Assay.capacity) := Finset.univ.image debit

theorem debited_count : debited.card=20481 := by
  rw [debited,Finset.card_image_of_injective _ debit_injective,Finset.card_univ,
    Fintype.card_fin,invocation_count]

theorem every_invocation_paid (i : Fin invocations.length) : debit i ∈ debited := by
  rw [debited]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

abbrev Data := StrictPackageData PositiveCarrier Parents.Nominal QuantumTable (Qubit → ℝ)
  Unit Schedule ℝ (CMatrix Wire Wire) Sources.Target Sources.Control Unit
  QuantumQuestion Qubit JointClaim (QuantumTable → ℝ) ((Qubit → ℝ) → ℝ)
  (PositiveCarrier → ℝ) PositiveCarrier

def candidate : Data where
  package := package
  namedRefinement := refinement
  schedule := schedule
  program _ := []
  probe := witness
  sources := Sources.plan
  preparationCost := 1
  readoutCost := 20480
  unitCost _ := 1
  paid _ := debited.card
  allowance _ := CalibratedWitness.Assay.capacity
  costUnit := "declared apparatus invocations"

theorem observable_return (n : PositiveCarrier) : candidate.observable n=witness n := by
  change witness (runWord package.action ([] : List Unit) n)=witness n
  rfl

theorem readout_charge_exact : candidate.readoutCost=CalibratedWitness.Assay.cost :=
  CalibratedWitness.Assay.cost_exact.symm

/-- The readout charge is the actual finite assay inventory, including its
4096 fresh preparation calls; the additional initial source call costs one. -/
theorem cost_return (s : Schedule) : candidate.cost s=20481 := by
  rfl

theorem paid_return (s : Schedule) : candidate.paid s=20481 := debited_count

theorem remaining_capacity : CalibratedWitness.Assay.capacity-debited.card=12287 := by
  rw [debited_count]
  rfl

theorem budget_paid : candidate.BudgetPaid := by
  refine ⟨by change "declared apparatus invocations" ≠ ""; decide,?_⟩
  intro n
  rw [cost_return,paid_return]
  constructor
  · rfl
  · change 20481 ≤ 32768
    decide

theorem antiProduct : candidate.AntiProduct := package_antiProduct

theorem certificate : candidate.Certificate :=
  ⟨package_join,antiProduct,Sources.independent,budget_paid⟩

theorem certificate_observed (n : PositiveCarrier) : candidate.observable n=
    (WitnessModel.readout (positiveRepresent n).val).re := witness_return n

def unpaid : Data := { candidate with paid := fun _ => 0 }

theorem unpaid_not_paid : ¬ unpaid.BudgetPaid := by
  intro h
  have hn := (h.2 coherent).1
  change candidate.cost (schedule coherent) ≤ 0 at hn
  rw [cost_return] at hn
  norm_num at hn

theorem unpaid_not_certificate : ¬ unpaid.Certificate := unpaid.unpaid_not_certificate unpaid_not_paid

end SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.Funded
