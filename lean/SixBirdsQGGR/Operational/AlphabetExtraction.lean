import SixBirdsQGGR.Operational.PreparedRunInterpreter

noncomputable section
namespace SixBirdsQGGR.Operational.ProtocolTransport
open Process TrustedLab Experiments

/-- A raw declared invocation letter carries the actual existing local Symbol
or actual complete-instrument/report Letter, not an abstract substitute. Source
preparation is a separate genuine reset Action, as proved in the interpreter. -/
abbrev InvocationLetter := Sum LocalLetter InstrumentBranchObservability.Letter

def InvocationLetter.action : InvocationLetter → Action
  | .inl a => .lab a
  | .inr a => .final a

/-- Source scheduling hypothesis F-final, stated on raw letter positions:
whenever a final letter occurs, every later letter in that invocation is final.
This hypothesis is independent of the compiler's chosen normal form. -/
def FFinal (u : List InvocationLetter) : Prop :=
  ∀ (earlier later : List InvocationLetter) (a : InstrumentBranchObservability.Letter),
    u = earlier ++ (.inr a :: later) →
      ∀ b ∈ later, ∃ c : InstrumentBranchObservability.Letter, b = .inr c

theorem all_final_extract (u : List InvocationLetter)
    (h : ∀ b ∈ u, ∃ c : InstrumentBranchObservability.Letter, b = .inr c) :
    ∃ v : List InstrumentBranchObservability.Letter, u = v.map Sum.inr := by
  induction u with
  | nil => exact ⟨[],rfl⟩
  | cons a u ih =>
    obtain ⟨b,hb⟩ := h a (by simp)
    obtain ⟨v,hv⟩ := ih (fun c hc => h c (by simp [hc]))
    exact ⟨b::v,by simp [hb,hv]⟩

/-- Constructive extraction from the actual F-final position condition. It
preserves the complete original local letter order and final report letters. -/
theorem ffinal_extract (u : List InvocationLetter) (h : FFinal u) :
    ∃ (l : List LocalLetter) (v : List InstrumentBranchObservability.Letter),
      u = l.map Sum.inl ++ v.map Sum.inr := by
  induction u with
  | nil => exact ⟨[],[],rfl⟩
  | cons a u ih =>
    cases a with
    | inl a =>
      have ht : FFinal u := by
        intro p s b he c hc
        apply h (.inl a::p) s b ?_ c hc
        simp [he]
      obtain ⟨l,v,hv⟩ := ih ht
      exact ⟨a::l,v,by simp [hv]⟩
    | inr a =>
      obtain ⟨v,hv⟩ := all_final_extract u (h [] u a rfl)
      exact ⟨[],a::v,by simp [hv]⟩

/-- Every structurally F-final actual invocation has a successful phase compile;
this is proved from extraction, not assumed as a field of the model. -/
theorem ffinal_compile_total (d : Draft) (u : List InvocationLetter) (h : FFinal u) :
    ∃ x : PhaseState, run (.drafting d) (u.map InvocationLetter.action) = some x := by
  obtain ⟨l,v,rfl⟩ := ffinal_extract u h
  simp only [List.map_append,List.map_map,Function.comp_def,InvocationLetter.action]
  cases v with
  | nil => exact ⟨.drafting (localWord d l),by simpa using run_locals d l⟩
  | cons a v => exact ⟨.final (finalWord (closeLabs (localWord d l)) (a::v)),by simpa using run_local_final d l a v⟩

/-- Every original native Experiment is covered at its full schedule, not merely
as a bare process image. Preparation, local words, final tree and selected label
are the actual pre-existing native constructors. -/
theorem native_full_schedule_coverage (e : Experiment) (l : FinalReports e) :
    ∃ d : Draft, d.preparation = e.preparation ∧ d.left = e.schedule.left ∧
      d.right = e.schedule.right ∧ finalTree (closeLabs d) e.schedule.final l = (⟨e,l⟩ : PublicState) :=
  ⟨⟨e.preparation,e.schedule.left,e.schedule.right⟩,rfl,rfl,rfl,every_native_experiment e l⟩

end SixBirdsQGGR.Operational.ProtocolTransport
