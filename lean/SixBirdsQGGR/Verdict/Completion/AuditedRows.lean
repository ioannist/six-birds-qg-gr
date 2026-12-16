import SixBirdsQGGR.Verdict.Completion.DirectBoxes
import SixBirdsQGGR.Verdict.Positive.Rows

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 650000
set_option maxRecDepth 2000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.Completion.AuditedRows
open Process Mediation Packages ConcreteSemantics FixedMediatorWords RowWitnesses

open RealDirect

/-- Prospective evidence over the original class. The preparation
is checked even on the negative and unmeasured outcomes. -/
def Evidence (r : Row) (m : Model) : Prop :=
  Classification.SeparableMatrix m.point.matter.matrix ∧
  (r.mechanism = .direct → VerifiedDirect m)

def tested : Semantics Row Model :=
  { semantics with hypotheses := fun r m => hypotheses r m ∧ Evidence r m }

theorem compatible (r : Row) (m : Model) :
    tested.Compatible r m ↔ m ∈ B r ∧ Evidence r m := by
  constructor
  · rintro ⟨a, ⟨h, e⟩, o⟩
    exact ⟨⟨a, h, o⟩, e⟩
  · rintro ⟨⟨a, h, o⟩, e⟩
    exact ⟨a, ⟨h, e⟩, o⟩

theorem actual_generation (r : Row) (m : Model) (h : tested.Compatible r m)
    (hg : r.gie = .pos) :
    Classification.SeparableMatrix m.point.matter.matrix ∧
    ¬ Classification.SeparableMatrix (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
  obtain ⟨hb, he⟩ := (compatible _ _).mp h
  refine ⟨he.1, fun hs => ?_⟩
  have hn := hb.2.2.2.1
  rw [hg] at hn
  change (1/100 : ℝ) + 1/1000 < entanglementSignal m at hn
  rw [entanglementSignal, negativity_zero_of_separable _ hs] at hn
  norm_num at hn

def seq (r : Row) : Row := { r with mechanism := .seqAGBG }

theorem from_seq (r : Row) (hd : r.mechanism ≠ .direct) (m : Model)
    (hb : m ∈ B (seq r)) : tested.Compatible r m := by
  apply (compatible _ _).mpr
  have hm : RowTransports.MechLe .seqAGBG r.mechanism := by
    cases h : r.mechanism with
    | seqAGBG => exact Or.inl rfl
    | unresolved => exact Or.inr rfl
    | direct => exact (hd h).elim
  exact ⟨RowTransports.compat_of_mono (r := seq r) (r' := r)
    (Or.inl rfl) hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hb,
    hb.2.1.1.2 rfl, fun h => (hd h).elim⟩

theorem supported_direct (r : Row) (hd : r.mechanism = .direct) (l : Label) :
    tested.Supported r l := by
  have lift (ell : Label) (hh : InDirectRows r (certificate r ell)) :
      tested.Supported r ell := by
    obtain ⟨m, hm, hs, hd', hl⟩ := hh
    exact ⟨m, (compatible _ _).mpr ⟨hm, hs, fun _ => hd'⟩, hl⟩
  cases l with
  | join => exact lift _ (joins r hd)
  | shadowQ => exact lift _ (quantum_shadows r hd)
  | shadowG => exact lift _ (geometry_shadows r hd)
  | foreclosure =>
    obtain ⟨m, hm, hs, hd', _⟩ := joins r hd
    exact lift _ ⟨m, hm, hs, hd', RowTransports.direct_foreclosure r hd⟩

theorem supported (r : Row) (l : Label) : tested.Supported r l ↔ l ∈ V r := by
  constructor
  · rintro ⟨m, hm, hl⟩
    exact ⟨m, ((compatible _ _).mp hm).1, hl⟩
  · intro hl
    by_cases hd : r.mechanism = .direct
    · exact supported_direct r hd l
    have hn : (seq r).mechanism ≠ .direct := by
      change (Mechanism.seqAGBG : Mechanism) ≠ .direct
      decide
    have h : V (seq r) = V r := by
      rw [Positive.supported_exact, Positive.supported_exact r, if_neg hn, if_neg hd]
    have hs : l ∈ V (seq r) := h.symm ▸ hl
    obtain ⟨m, hm, hc⟩ := (existential_return _ _).mp hs
    refine ⟨m, from_seq r hd m hm, ?_⟩
    cases l with
    | join | shadowQ | shadowG => exact hc
    | foreclosure => exact (Instances.not_foreclosure_of_ne_direct _ hn hc).elim

theorem covered (r : Row) : tested.Covered r ↔ r.mechanism = .direct := by
  constructor
  · intro hc
    by_contra hd
    have hs : semantics.Covered (seq r) := by
      intro m hm
      obtain ⟨l, hl⟩ := hc m (from_seq r hd m hm)
      refine ⟨l, ?_⟩
      cases l with
      | join | shadowQ | shadowG => exact hl
      | foreclosure => exact (Instances.not_foreclosure_of_ne_direct _ hd hl).elim
    have h := (Instances.covered_iff_direct (seq r)).mp hs
    change Mechanism.seqAGBG = Mechanism.direct at h
    cases h
  · exact fun hd _ _ => ⟨.foreclosure, RowTransports.direct_foreclosure r hd⟩

theorem join_and_shadow (r : Row) :
    tested.Supported r .join ∧ tested.Supported r .shadowQ := by
  rw [supported, supported, Positive.supported_exact]
  split <;> simp

theorem inhabited (r : Row) : tested.RowNonempty r := by
  obtain ⟨m, hm, _⟩ := (join_and_shadow r).1
  exact ⟨m, hm⟩

theorem multiple (r : Row) : ¬ tested.Singleton r := by
  rintro ⟨l,hl⟩
  have h := join_and_shadow r
  have bad := ((hl .join).mp h.1).trans ((hl .shadowQ).mp h.2).symm
  cases bad

theorem no_conclusive (r : Row) (l : Label) : tested.report r ≠ .conclusive l := by
  intro hc
  exact multiple r ⟨l, ((tested.report_eq_iff _ _).mp hc).2.2.2.1⟩

/-- Strengthened evidence for the original existential membership.
The class B and the certificate predicate on the right are unchanged. -/
theorem earned (r : Row) (l : Label) :
    l ∈ V r ↔ ∃ m ∈ B r, Evidence r m ∧ certificate r l m := by
  rw [← supported]
  constructor
  · rintro ⟨m, hm, hl⟩
    obtain ⟨hb, he⟩ := (compatible _ _).mp hm
    exact ⟨m, hb, he, hl⟩
  · rintro ⟨m, hb, he, hl⟩
    exact ⟨m, (compatible _ _).mpr ⟨hb, he⟩, hl⟩

theorem row_return (r : Row) :
    {l | tested.Supported r l} =
      (if r.mechanism = .direct then
        {Label.join, Label.shadowQ, Label.shadowG, Label.foreclosure}
      else {Label.join, Label.shadowQ, Label.shadowG}) ∧
    tested.RowNonempty r ∧ (tested.Covered r ↔ semantics.Covered r) ∧
    (∀ l, tested.report r ≠ .conclusive l) := by
  refine ⟨?_, inhabited r, (covered r).trans (Instances.covered_iff_direct r).symm,
    no_conclusive r⟩
  rw [← Positive.supported_exact]
  exact Set.ext (supported r)

end SixBirdsQGGR.Verdict.Completion.AuditedRows
end
