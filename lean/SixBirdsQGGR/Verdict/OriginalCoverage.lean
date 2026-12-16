import SixBirdsQGGR.Verdict.ActualObservationCertificateReturn
import SixBirdsQGGR.Verdict.OriginalDisjointCoverage
import SixBirdsQGGR.Verdict.OriginalTargetFibre

/-! For the frozen model universe, opening the preparation domain and erasing
the menu preserves compatibility and defeats every non-foreclosure label.
The same construction preserves the existing raw-record evidence. -/
noncomputable section
set_option autoImplicit false

namespace SixBirdsQGGR.Verdict.OriginalCoverage
open ConcreteSemantics

/-- One construction supplies an uncovered model in any inhabited row where
the row-level foreclosure certificate is false. -/
theorem expanded_erasure_unclassified (r : Row) (m : Model)
    (hm : m ∈ B r) (hfore : ¬ ForeclosurePredicate r) :
    Closure.eraseMenu (Closure.fullDomain m) ∈ B r ∧
      ∀ ell, ¬ certificate r ell (Closure.eraseMenu (Closure.fullDomain m)) := by
  have hfull := Closure.fullDomain_mem_B r m hm
  let p : Preparation (Closure.fullDomain m) := ⟨m.point, hfull.1.2.1⟩
  obtain ⟨j, k, _, hsplit⟩ := TargetFibre.split_of_free_target (Closure.fullDomain m) rfl p
  exact Closure.unclassified_of_nondegenerate r (Closure.fullDomain m) hfull ⟨j, k, hsplit⟩ hfore

theorem covered_iff (r : Row) : semantics.Covered r ↔ B r = ∅ ∨ ForeclosurePredicate r := by
  classical
  constructor
  · intro hc
    by_cases hf : ForeclosurePredicate r
    · exact Or.inr hf
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr ?_)
      intro m hm
      obtain ⟨hmem, hfail⟩ := expanded_erasure_unclassified r m hm hf
      obtain ⟨ell, hell⟩ := hc (Closure.eraseMenu (Closure.fullDomain m)) hmem
      exact hfail ell hell
  · intro h m hm
    rcases h with he | hf
    · change m ∈ B r at hm
      rw [he] at hm
      exact (Set.notMem_empty m hm).elim
    · exact ⟨.foreclosure, hf⟩

theorem conclusive_requires_foreclosure (r : Row) (ell : Label)
    (h : semantics.report r = .conclusive ell) :
    ell = .foreclosure ∧ ForeclosurePredicate r := by
  obtain ⟨⟨m, hm⟩, _, covers, unique, _, _⟩ := (semantics.report_eq_iff r _).mp h
  change m ∈ B r at hm
  have hf := ((covered_iff r).mp covers).resolve_left (fun he => by
    rw [he] at hm
    exact Set.notMem_empty m hm)
  exact ⟨((unique .foreclosure).mp ⟨m, hm, hf⟩).symm, hf⟩

theorem positive_force_report_of_not_foreclosed (r : Row) (hmed : r.med = .pos)
    (hne : semantics.RowNonempty r) (hfore : ¬ ForeclosurePredicate r) :
    semantics.report r = .undetermined .unclassifiedModel := by
  apply (semantics.report_eq_iff r _).mpr
  refine ⟨hne, ?_, ?_⟩
  · rintro ⟨_, m, hm, hnull⟩
    have hn : NewtonSourceLaw m.force := hm.2.1.2.1
    have hforce : thresholdCompatible r.med (forceSignal m) (1/40) (1/1000) := hm.2.2.1
    rw [hmed, OriginalDisjointCoverage.zero_coupling_force m hn hnull.1] at hforce
    norm_num [thresholdCompatible] at hforce
  · intro h
    have he := ((covered_iff r).mp h).resolve_right hfore
    obtain ⟨m, hm⟩ := hne
    change m ∈ B r at hm
    rw [he] at hm
    exact Set.notMem_empty m hm

theorem expansion_preserves_raw_evidence (d : Records.RawRecord) (m : Model) :
    (Records.Encloses d (Closure.fullDomain m) ↔ Records.Encloses d m) ∧
    (Records.MechanismCovers d.mechanismEvidence (Closure.fullDomain m) ↔
      Records.MechanismCovers d.mechanismEvidence m) := by
  constructor
  · unfold Records.Encloses Records.temporalCovers
    cases d.branches <;> rfl
  · unfold Records.MechanismCovers
    cases d.mechanismEvidence.directEdge <;> rfl

theorem same_record_has_unclassified (d : Records.RawRecord) (r : Row) (m : Model)
    (hm : m ∈ B r) (hfore : ¬ ForeclosurePredicate r)
    (he : Records.Encloses d m) (ha : Records.MechanismCovers d.mechanismEvidence m) :
    ∃ n ∈ B r, Records.Encloses d n ∧ Records.MechanismCovers d.mechanismEvidence n ∧
      ∀ ell, ¬ certificate r ell n := by
  obtain ⟨hmem, hfail⟩ := expanded_erasure_unclassified r m hm hfore
  have hfull := expansion_preserves_raw_evidence d m
  have herase := ActualObservationCertificateReturn.erasure_preserves_raw_evidence d (Closure.fullDomain m)
  exact ⟨Closure.eraseMenu (Closure.fullDomain m), hmem,
    herase.1.mpr (hfull.1.mpr he), herase.2.mpr (hfull.2.mpr ha), hfail⟩

end SixBirdsQGGR.Verdict.OriginalCoverage
