import SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn
import SixBirdsQGGR.Verdict.SemanticsClosure
import SixBirdsQGGR.Foundation.BasisStates

/-! The original headline record, the independently proved shared-word law,
and the full paid order assay leave an exact matter-recognition obstruction. -/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxRecDepth 1000
open scoped Classical Matrix

namespace SixBirdsQGGR.Verdict.HeadlineSharedAuditControl
open Mediation Process Packages ConcreteSemantics

private abbrev full := OriginalTOPlusCore.model

def originalProgram : List (Query full.core × ℝ) :=
  OriginalTOPlusCore.assay.entries.map fun p => (full.menu.get p.1, p.2)

def assayOnly : Model :=
  Closure.withInterface full full.domain (originalProgram.map Prod.fst)

private theorem menu_length : assayOnly.menu.length = originalProgram.length :=
  List.length_map _

/-- Repeat exactly the original signed protocol, including repeated settings
and the order in which they were listed. -/
def retainedAssay : Assay assayOnly where
  entries := List.ofFn fun i : Fin originalProgram.length =>
    (Fin.cast menu_length.symm i, (originalProgram.get i).2)

theorem executed_program :
    retainedAssay.entries.map (fun p => (assayOnly.menu.get p.1, p.2)) =
      originalProgram := by
  apply List.ext_get
  · simp only [retainedAssay, List.length_map, List.length_ofFn]
  · intro n hn hm
    simp only [retainedAssay, assayOnly, Closure.withInterface, List.get_eq_getElem,
      List.getElem_ofFn, List.getElem_map, Fin.val_cast]

theorem assay_return (j : State full) :
    assayValue assayOnly retainedAssay j = assayValue full OriginalTOPlusCore.assay j := by
  calc
    _ = (originalProgram.map (fun p => p.2 * queryValue assayOnly p.1 j)).sum := by
      rw [← executed_program, List.map_map]
      rfl
    _ = _ := by
      rw [originalProgram, List.map_map]
      rfl

theorem assay_payment : assayCost assayOnly retainedAssay = 65537 := by
  have same : assayCost assayOnly retainedAssay = assayCost full OriginalTOPlusCore.assay := by
    calc
      _ = 1 + (originalProgram.map (fun p => queryCost assayOnly p.1)).sum := by
        rw [← executed_program, List.map_map]
        rfl
      _ = _ := by
        rw [originalProgram, List.map_map]
        rfl
  exact same.trans OriginalTOPlusCore.actual_assay_cost

private theorem query_mem_full (q : Query full.core) (h : q ∈ assayOnly.menu) :
    q ∈ full.menu := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
  exact List.get_mem _ _

private theorem order_query (q : Query full.core) (h : q ∈ assayOnly.menu) :
    ∃ E, q = .order E := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  refine ⟨ProductFrame.primal r, ?_⟩
  change full.menu.get (OriginalTOPlusCore.menuIndex (PositivePackage.Frame.slot (.inr r))) = _
  rw [OriginalTOPlusCore.menu_get, PositivePackage.Frame.slot_query]
  rfl

private def matterPreparation (p : Classification.Path) : Preparation assayOnly :=
  ⟨{full.point with matter := Density.basis p},
    ⟨trivial, OriginalTOPlusCore.actual_admitted.2.1.2⟩⟩

private def matterState (p : Classification.Path) : State assayOnly :=
  actualState assayOnly (matterPreparation p)

private theorem basis_quantum_matter (p : Classification.Path) :
    (quantum assayOnly (matterState p)).1 =
      PositiveBusBridge.cz * (Density.basis p).matrix * PositiveBusBridge.czᴴ := by
  exact (congrArg partialTraceRight (OriginalTOPlusCore.native_matrix (matterPreparation p).val)).trans
    (PositiveBusBridge.native_matter _)

private theorem quantum_separates :
    quantum assayOnly (matterState (0,0)) ≠ quantum assayOnly (matterState (0,1)) := by
  intro h
  have hmat := congrArg Prod.fst h
  rw [basis_quantum_matter, basis_quantum_matter] at hmat
  let undo := fun R : CMatrix Classification.Path Classification.Path =>
    PositiveBusBridge.czᴴ * R * PositiveBusBridge.cz
  have cancels (R : CMatrix Classification.Path Classification.Path) :
      undo (PositiveBusBridge.cz * R * PositiveBusBridge.czᴴ) = R := by
    calc
      _ = (PositiveBusBridge.czᴴ * PositiveBusBridge.cz) * R *
          (PositiveBusBridge.czᴴ * PositiveBusBridge.cz) := by
        simp only [undo, Matrix.mul_assoc]
      _ = R := by
        rw [show PositiveBusBridge.czᴴ * PositiveBusBridge.cz = 1 from PositiveBusBridge.cz_isometry,
          Matrix.one_mul, Matrix.mul_one]
  have hm := congrArg undo hmat
  rw [cancels, cancels, Density.basis_matrix, Density.basis_matrix] at hm
  have hc := congrArg (fun M : CMatrix Classification.Path Classification.Path => M (0,0) (0,0)) hm
  simp at hc

/-- The independent source can vary matter while the complete comb and hence
every retained assay setting are identical. -/
theorem order_fibre_splits_quantum :
    SplitPair (fun j : State assayOnly => fun i => queryValue assayOnly (assayOnly.menu.get i) j)
      (quantum assayOnly) := by
  refine ⟨matterState (0,0), matterState (0,1), ?_, quantum_separates⟩
  funext i
  obtain ⟨E, hE⟩ := order_query _ (List.get_mem _ i)
  change queryValue assayOnly (assayOnly.menu.get i) (matterState (0,0)) =
    queryValue assayOnly (assayOnly.menu.get i) (matterState (0,1))
  rw [hE]
  rfl

theorem no_quantum_recognition : ¬ RecognizesQuantum assayOnly := by
  rintro ⟨decode, hdecode⟩
  obtain ⟨j, k, htable, hsplit⟩ := order_fibre_splits_quantum
  exact hsplit ((hdecode j).symm.trans ((congrArg decode htable).trans (hdecode k)))

theorem original_compatibility : assayOnly ∈ B HeadlineEmpiricalReturn.headlineRow := by
  have h := OriginalTOPlusCore.actual_compatible
  exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, fun q hq => h.1.2.2.2 q (query_mem_full q hq)⟩,
    (Closure.interface_source_hypotheses _ full full.domain _).mpr h.2.1,
    (Closure.interface_observations _ full full.domain _).mpr h.2.2⟩

theorem shared_word : SharedWordLaw assayOnly :=
  (Closure.interface_shared_word full full.domain _).mpr OriginalTOPlusCore.actual_shared_temporal

theorem original_guard : GuardLaw HeadlineEmpiricalReturn.headlineRow assayOnly :=
  OriginalTOPlusCore.JoinReturn.actual_guard

theorem original_base_lawful : LawfulCompatible HeadlineEmpiricalReturn.headlineRow assayOnly :=
  ⟨original_compatibility,
    OriginalTOPlusCore.JoinReturn.package, OriginalTOPlusCore.JoinReturn.actual_BaseLawful⟩

theorem original_family_member : refinementFamily.Within assayOnly := by
  refine ⟨OriginalTOPlusCore.actual_mediated_design, ?_⟩
  have size : assayOnly.menu.length = 4096 := by
    rw [menu_length]
    simp only [originalProgram, OriginalTOPlusCore.assay, PositivePackage.Frame.assay,
      List.length_map, Finset.length_toList, Finset.card_univ]
    norm_num [Fintype.card_prod]
  change 2 + 5 + 4 + 14 + 0 + assayOnly.menu.length ≤ 32768
  rw [size]
  decide

theorem raw_evidence (d : Records.RawRecord) :
    (Records.Encloses d assayOnly ↔ Records.Encloses d full) ∧
    (Records.MechanismCovers d.mechanismEvidence assayOnly ↔
      Records.MechanismCovers d.mechanismEvidence full) := by
  constructor
  · unfold Records.Encloses Records.temporalCovers
    cases d.branches <;> rfl
  · unfold Records.MechanismCovers
    cases d.mechanismEvidence.directEdge <;> rfl

theorem no_certificate (ell : Label) :
    ¬ certificate HeadlineEmpiricalReturn.headlineRow ell assayOnly := by
  apply Closure.all_labels_fail_of_no_recognition _ _ no_quantum_recognition
  intro h
  exact h.2 full OriginalTOPlusCore.actual_within_original_family
    ⟨OriginalTOPlusCore.actual_compatible,
      OriginalTOPlusCore.JoinReturn.package, OriginalTOPlusCore.JoinReturn.actual_BaseLawful⟩

/-- A true shared-system law and the complete, paid strict order assay still
allow an unclassified model in the exact original headline record. -/
theorem original_headline_shared_audit_control :
    Records.Encloses HeadlineEmpiricalReturn.commonRecord assayOnly ∧
    Records.MechanismCovers HeadlineEmpiricalReturn.commonRecord.mechanismEvidence assayOnly ∧
    LawfulCompatible HeadlineEmpiricalReturn.headlineRow assayOnly ∧
    refinementFamily.Within assayOnly ∧
    GuardLaw HeadlineEmpiricalReturn.headlineRow assayOnly ∧
    SharedWordLaw assayOnly ∧
    (∀ j : State full, assayValue assayOnly retainedAssay j = assayValue full OriginalTOPlusCore.assay j) ∧
    assayCost assayOnly retainedAssay = 65537 ∧
    (∀ ell, ¬ certificate HeadlineEmpiricalReturn.headlineRow ell assayOnly) := by
  have h := raw_evidence HeadlineEmpiricalReturn.commonRecord
  exact ⟨h.1.mpr HeadlineEmpiricalReturn.common_record_encloses_join,
    h.2.mpr HeadlineEmpiricalReturn.common_record_mechanism_join, original_base_lawful,
    original_family_member, original_guard, shared_word, assay_return, assay_payment, no_certificate⟩

end SixBirdsQGGR.Verdict.HeadlineSharedAuditControl
