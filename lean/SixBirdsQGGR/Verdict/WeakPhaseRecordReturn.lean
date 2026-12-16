import SixBirdsQGGR.Verdict.OriginalNegativeMediationRecord
import SixBirdsQGGR.Verdict.OriginalDisjointCoverage

/-! Exact represented returns for the fifth row on its original raw record. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped Classical Matrix

namespace SixBirdsQGGR.Verdict.WeakPhaseRecordReturn
open Process Mediation Packages ConcreteSemantics FixedMediatorWords

private abbrev weak := OriginalWeakPhase.model
private abbrev zeroModel := OriginalNullWitness.model
private abbrev row := OriginalNullWitness.row
private abbrev commonRecord := OriginalNegativeMediationRecord.commonRecord

/-- The section reconstructs the same reached object before every declared update. -/
theorem actual_dynamics_through_Q : DynamicsThroughQ weak := by
  intro u v
  refine ⟨fun q => (futureQuantum weak u v (OriginalWeakPhase.liftA q),
    futureGeometry weak u v (OriginalWeakPhase.liftA q)), ?_⟩
  intro j
  exact congrArg (fun k => (futureQuantum weak u v k, futureGeometry weak u v k))
    (OriginalWeakPhase.liftA_fixes j (OriginalWeakPhase.formedA_all j))

theorem actual_shadowQ : ShadowQPredicate weak :=
  ⟨⟨fun _ => OriginalWeakPhase.geometryValue, OriginalWeakPhase.geometry_constant⟩,
    ⟨OriginalWeakPhase.package, OriginalWeakPhase.actual_BaseLawful⟩,
    actual_dynamics_through_Q, OriginalWeakPhase.actual_quantum_recognition,
    OriginalWeakPhase.actual_geometry_recognition, OriginalWeakPhase.actual_preparation_return⟩

theorem actual_geometry_split : SplitPair (geometry weak) (quantum weak) := by
  let p := OriginalWeakPhase.preparation (Density.basis ((0,0) : Classification.Path))
    (Parents.basisTarget 0) (Parents.basisTarget_normalized 0)
  let q := OriginalWeakPhase.preparation (Density.basis ((0,1) : Classification.Path))
    (Parents.basisTarget 0) (Parents.basisTarget_normalized 0)
  refine ⟨actualState weak p, actualState weak q,
    (OriginalWeakPhase.geometry_constant _).trans (OriginalWeakPhase.geometry_constant _).symm, ?_⟩
  intro equalQ
  rw [OriginalWeakPhase.quantum_actual, OriginalWeakPhase.quantum_actual] at equalQ
  have equalMatter := OriginalWeakPhase.evolved_injective (congrArg Prod.fst equalQ)
  have equalEntry := congrArg (fun R : CMatrix Classification.Path Classification.Path =>
    R (0,0) (0,0)) equalMatter
  change (Density.basis ((0,0) : Classification.Path)).matrix (0,0) (0,0) =
    (Density.basis ((0,1) : Classification.Path)).matrix (0,0) (0,0) at equalEntry
  norm_num [Density.basis_matrix, Matrix.single_apply] at equalEntry

theorem actual_not_shadowG : ¬ ShadowGPredicate weak := by
  intro shadow
  exact (not_factorsOnImage_iff_split _ _).mpr actual_geometry_split shadow.1

theorem actual_not_join : ¬ JoinPredicate weak := by
  rintro ⟨_, _, data, matching, _, _, _, _, _, _, _, _, _, _, _, _, _, cert⟩
  have matched : data.package.qA = quantum weak := by
    simp only [PackageData.qA, matching.1, matching.2.2.1, Function.comp_id]
  apply cert.2.1.2.1.1
  rw [matched, factorsOnImage_iff_fiberConstant]
  intro j k equalQ
  exact congrArg data.observable (OriginalWeakPhase.quantum_injective equalQ)

theorem actual_weak_certificate_iff (κ : Comparator) (label : Label) :
    certificate (row κ) label weak ↔ label = .shadowQ := by
  cases label
  · simp [certificate, actual_not_join]
  · simp [certificate, actual_shadowQ]
  · simp [certificate, actual_not_shadowG]
  · change ForeclosurePredicate (OriginalWeakPhase.row κ) ↔ Label.foreclosure = Label.shadowQ
    simp [OriginalWeakPhase.original_foreclosure_refuted κ]

/-- Intersect actual lawfulness with the recorded numerical enclosures and
mechanism evidence, keeping the original row, comparator and family. -/
def RecordLawful (d : Records.RawRecord) (r : Row) (m : Model) : Prop :=
  LawfulCompatible r m ∧ Records.Encloses d m ∧ Records.MechanismCovers d.mechanismEvidence m

private theorem common_covers_mechanism (κ : Comparator) (m : Model) (hm : m ∈ B (row κ)) :
    Records.MechanismCovers (commonRecord κ).mechanismEvidence m := by
  exact ⟨hm.2.1.1.1, fun _ => hm.2.1.1.2 rfl⟩

theorem weak_record_lawful (κ : Comparator) :
    RecordLawful (commonRecord κ) (row κ) weak :=
  ⟨OriginalWeakPhase.actual_lawful_compatible κ,
    OriginalNegativeMediationRecord.common_record_encloses_nonzero κ,
    common_covers_mechanism κ weak (OriginalWeakPhase.actual_compatible κ)⟩

theorem null_record_lawful (κ : Comparator) :
    RecordLawful (commonRecord κ) (row κ) zeroModel :=
  ⟨OriginalNullWitness.lawful_all_negative κ,
    OriginalNegativeMediationRecord.common_record_encloses_null κ,
    common_covers_mechanism κ zeroModel (OriginalNullWitness.compatible_all_negative κ)⟩

theorem actual_weak_size : modelSize weak = 4119 := by
  change 2 + 2 + 3 + 0 + 0 + weak.menu.length = 4119
  rw [OriginalWeakPhase.menu_length]

/-- The actual original model supplies the nonzero shadow on this raw record. -/
theorem weak_record_support (κ : Comparator) :
    ∃ m, refinementFamily.Within m ∧ RecordLawful (commonRecord κ) (row κ) m ∧
      GuardLaw (row κ) m ∧ 0 < m.force.coupling ∧ certificate (row κ) .shadowQ m :=
  ⟨weak, OriginalWeakPhase.actual_within_original_family, weak_record_lawful κ,
    OriginalWeakPhase.actual_guard κ, OriginalWeakPhase.coupling_pos, actual_shadowQ⟩

theorem common_record_foreclosure_refuted (κ : Comparator) :
    ¬ refinementFamily.NoLawfulRefinement (RecordLawful (commonRecord κ) (row κ)) :=
  refinementFamily.lawful_witness_refutes_obstruction _ OriginalWeakPhase.actual_within_original_family
    (weak_record_lawful κ)

theorem common_record_exact_ambiguity (κ : Comparator) :
    Records.classify (commonRecord κ) = .valid (row κ) ∧
    (commonRecord κ).comparator = (row κ).comparator ∧
    (∃ m, refinementFamily.Within m ∧ RecordLawful (commonRecord κ) (row κ) m ∧
      NullDescription m) ∧
    (∃ m, refinementFamily.Within m ∧ RecordLawful (commonRecord κ) (row κ) m ∧
      0 < m.force.coupling ∧ ¬ NullDescription m ∧
      ∀ label, certificate (row κ) label m ↔ label = .shadowQ) ∧
    semantics.report (row κ) = .undetermined .noContact :=
  ⟨OriginalNegativeMediationRecord.common_record_classifies κ, rfl,
    ⟨zeroModel, OriginalNullWitness.within_original_family, null_record_lawful κ,
      OriginalNullWitness.actual_null_description⟩,
    ⟨weak, OriginalWeakPhase.actual_within_original_family, weak_record_lawful κ,
      OriginalWeakPhase.coupling_pos, OriginalWeakPhase.actual_not_null,
      actual_weak_certificate_iff κ⟩,
    OriginalNullWitness.original_report_noContact κ⟩

/-- Change just one endpoint. The upper non-detection bound and the row
remain the same, while the lower endpoint now resolves zero coupling. -/
def positiveLowerRecord (κ : Comparator) : Records.RawRecord :=
  { commonRecord κ with force := some ⟨1/100, 1/50⟩ }

theorem positive_lower_record_classifies (κ : Comparator) :
    Records.classify (positiveLowerRecord κ) = .valid (row κ) := by
  have confidence : Records.confidenceWellFormed (positiveLowerRecord κ) := by
    norm_num [Records.confidenceWellFormed, positiveLowerRecord,
      OriginalNegativeMediationRecord.commonRecord]
  have intervals : Records.intervalsWellFormed (positiveLowerRecord κ) := by
    norm_num [Records.intervalsWellFormed, positiveLowerRecord,
      OriginalNegativeMediationRecord.commonRecord, OriginalNegativeMediationRecord.branchData,
      Records.optionWellFormed, Records.Interval.WellFormed, Fin.forall_fin_two]
  have valid : Records.invalidReason (positiveLowerRecord κ) = none := by
    have version : (positiveLowerRecord κ).version = 1 := rfl
    have failed : (positiveLowerRecord κ).failedProtocol = false := rfl
    simp [Records.invalidReason, version, failed, confidence, intervals]
  have sameRow : Records.rowOf (positiveLowerRecord κ) = row κ := by
    norm_num [Records.rowOf, positiveLowerRecord, OriginalNegativeMediationRecord.commonRecord,
      OriginalNegativeMediationRecord.branchData, Records.ready, Records.temporalReady,
      show Records.ErrorModel.simultaneous ≠ Records.ErrorModel.unvalidated by decide,
      Records.mechanism, Records.scalar, Records.temporal, Records.temporalPositive,
      Records.temporalNegative, OriginalNullWitness.row, Fin.forall_fin_two, Fin.exists_fin_two]
  simp only [Records.classify, valid, sameRow]

theorem positive_lower_record_retains_weak (κ : Comparator) :
    RecordLawful (positiveLowerRecord κ) (row κ) weak := by
  have common := weak_record_lawful κ
  refine ⟨common.1, ⟨?_, common.2.1.2⟩, common.2.2⟩
  change (⟨1/100, 1/50⟩ : Records.Interval).Covers (forceSignal weak)
  constructor
  · have below : OriginalWeakPhase.root < 200 := by
      nlinarith [OriginalWeakPhase.root_pos, OriginalWeakPhase.root_sq]
    rw [OriginalWeakPhase.actual_force_signal]
    change ((1 / 100 : ℚ) : ℝ) ≤ 2 / OriginalWeakPhase.root
    have lower_cast : ((1 / 100 : ℚ) : ℝ) = (1 / 100 : ℝ) := by norm_num
    rw [lower_cast]
    apply (le_div_iff₀ OriginalWeakPhase.root_pos).2
    linarith
  · exact common.2.1.1.2

theorem positive_lower_record_excludes_zero (κ : Comparator) (m : Model)
    (member : m ∈ B (row κ)) (encloses : Records.Encloses (positiveLowerRecord κ) m) :
    0 < m.force.coupling := by
  have newton : NewtonSourceLaw m.force := member.2.1.2.1
  by_contra! nonpositive
  have equality : m.force.coupling = 0 := le_antisymm nonpositive newton.1
  have zero := OriginalDisjointCoverage.zero_coupling_force m newton equality
  have enclosure := encloses.1
  change (⟨1/100, 1/50⟩ : Records.Interval).Covers (forceSignal m) at enclosure
  rw [zero] at enclosure
  norm_num [Records.Interval.Covers] at enclosure

theorem positive_lower_record_foreclosure_refuted (κ : Comparator) :
    ¬ refinementFamily.NoLawfulRefinement (RecordLawful (positiveLowerRecord κ) (row κ)) :=
  refinementFamily.lawful_witness_refutes_obstruction _ OriginalWeakPhase.actual_within_original_family
    (positive_lower_record_retains_weak κ)

#print axioms actual_dynamics_through_Q
#print axioms actual_shadowQ
#print axioms actual_geometry_split
#print axioms actual_not_shadowG
#print axioms actual_not_join
#print axioms actual_weak_certificate_iff
#print axioms weak_record_lawful
#print axioms null_record_lawful
#print axioms actual_weak_size
#print axioms weak_record_support
#print axioms common_record_foreclosure_refuted
#print axioms common_record_exact_ambiguity
#print axioms positive_lower_record_classifies
#print axioms positive_lower_record_retains_weak
#print axioms positive_lower_record_excludes_zero
#print axioms positive_lower_record_foreclosure_refuted

end SixBirdsQGGR.Verdict.WeakPhaseRecordReturn
end
