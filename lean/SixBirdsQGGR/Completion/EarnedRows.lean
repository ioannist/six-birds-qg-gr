import SixBirdsQGGR.Completion.InterventionFamilies
import SixBirdsQGGR.Verdict.Positive.Rows

/-!
The stronger evidence requirement is a second test on the original
model universe. Its label predicates, comparator and ordered rule are
the original ones. Compare existential labels AND coverage of compatible
models. In particular removing a spurious witness need not remove a label.
-/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Earned
open Verdict Process Mediation Packages Verdict.ConcreteSemantics Mediation.FixedMediatorWords

open RowTransports

private def seqRow (r : Row) : Row := {r with mechanism := .seqAGBG}

private theorem from_sequential (r : Row) (hn : r.mechanism ≠ .direct) (m : Model)
    (h : m ∈ B (seqRow r)) : audited.Compatible r m := by
  have hm : MechLe .seqAGBG r.mechanism := by
    cases he : r.mechanism with
    | direct => exact (hn he).elim
    | seqAGBG => exact Or.inl rfl
    | unresolved => exact Or.inr rfl
  exact (passes r m).mpr
    ⟨compat_of_mono (r := seqRow r) (r' := r) (Or.inl rfl) hm (Or.inl rfl)
       (Or.inl rfl) (Or.inl rfl) h, h.2.1.1.2 rfl, fun he => (hn he).elim⟩

private theorem certificate_iff (r : Row) (hn : r.mechanism ≠ .direct)
    (ell : Label) (m : Model) : certificate (seqRow r) ell m ↔ audited.certificate r ell m := by
  cases ell with
  | join | shadowQ | shadowG => exact Iff.rfl
  | foreclosure =>
    change ForeclosurePredicate (seqRow r) ↔ ForeclosurePredicate r
    rw [Instances.foreclosure_iff_direct, Instances.foreclosure_iff_direct]
    exact iff_of_false (by change (Mechanism.seqAGBG : Mechanism) ≠ .direct; decide) hn

theorem support_iff (r : Row) (ell : Label) : audited.Supported r ell ↔ ell ∈ V r := by
  constructor
  · rintro ⟨m, hm, hc⟩
    exact ⟨m, ((passes r m).mp hm).1, hc⟩
  · intro h
    by_cases hd : r.mechanism = .direct
    · cases ell with
      | join => exact direct_join r hd
      | shadowQ => exact direct_shadowQ r hd
      | shadowG => exact direct_shadowG r hd
      | foreclosure =>
        obtain ⟨m, hm, _⟩ := direct_join r hd
        exact ⟨m, hm, direct_foreclosure r hd⟩
    · have he : V r = V (seqRow r) := by
        rw [Positive.supported_exact, Positive.supported_exact, if_neg hd,
          if_neg (show (seqRow r).mechanism ≠ .direct from by
            change (Mechanism.seqAGBG : Mechanism) ≠ .direct
            decide)]
      rw [he] at h
      obtain ⟨m, hm, hc⟩ := (existential_return _ _).mp h
      exact ⟨m, from_sequential r hd m hm, (certificate_iff r hd ell m).mp hc⟩

theorem coverage_iff (r : Row) : audited.Covered r ↔ semantics.Covered r := by
  constructor
  · intro ha
    by_cases hd : r.mechanism = .direct
    · exact (Instances.covered_iff_direct r).mpr hd
    · have hseq : semantics.Covered (seqRow r) := by
        intro m hm
        obtain ⟨ell, hc⟩ := ha m (from_sequential r hd m hm)
        exact ⟨ell, (certificate_iff r hd ell m).mpr hc⟩
      have impossible := (Instances.covered_iff_direct (seqRow r)).mp hseq
      cases impossible
  · exact fun ho m hm => ho m ((passes r m).mp hm).1

theorem realization_equivalence :
    ∀ r : Row, (∀ m : Model, audited.Compatible r m ↔ m ∈ B r ∧
        Classification.SeparableMatrix m.point.matter.matrix ∧
        (r.mechanism = .direct → ∃ d, m.core.direct = some d ∧ ∃ x y : Density (Fin 2),
          ¬ Classification.SeparableMatrix (((x.tensor y).encode d.operation d.unitary).matrix))) ∧
      (∀ m : Model, audited.Compatible r m → r.gie = .pos →
        ¬ Classification.SeparableMatrix (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix) ∧
      (∀ ell : Label, audited.Supported r ell ↔ ell ∈ V r) ∧
      (audited.Covered r ↔ semantics.Covered r) :=
  fun r => ⟨passes r, fun m h hg => (generated r m h hg).2, support_iff r, coverage_iff r⟩

theorem full_row_return :
    ∀ r : Row, {ell : Label | audited.Supported r ell} =
        (if r.mechanism = .direct then {Label.join, Label.shadowQ, Label.shadowG, Label.foreclosure}
         else {Label.join, Label.shadowQ, Label.shadowG}) ∧
      audited.RowNonempty r ∧ (audited.Covered r ↔ r.mechanism = .direct) ∧
      (∀ ell : Label, audited.report r ≠ .conclusive ell) := by
  intro r
  obtain ⟨_, _, hs, hc⟩ := realization_equivalence r
  have he : {ell | audited.Supported r ell} = V r := Set.ext hs
  have hj : audited.Supported r .join := (hs _).mpr (by
    rw [Positive.supported_exact]
    split <;> simp)
  have hq : audited.Supported r .shadowQ := (hs _).mpr (by
    rw [Positive.supported_exact]
    split <;> simp)
  refine ⟨he.trans (Positive.supported_exact r), ?_,
    hc.trans (Instances.covered_iff_direct r), ?_⟩
  · obtain ⟨m, hm, _⟩ := hj
    exact ⟨m, hm⟩
  · intro ell h
    exact audited.two_labels_block_conclusive (by decide : Label.join ≠ Label.shadowQ)
      hj hq ell ((audited.report_eq_iff _ _).mp h)


end SixBirdsQGGR.Completion.Earned
