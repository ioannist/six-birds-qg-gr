import SixBirdsQGGR.Process.DescriptorControllerLaws

noncomputable section
namespace SixBirdsQGGR.Process.CausalCompletion.DescriptorDevice
open LocalOperation

theorem callFinal_valid (s : Memory) (hp : s.phase=.final) (g : History Final Final) :
    callFinal s g=some (finalMass s g,conditionFinal s g) := by
  simp [callFinal,hp]

theorem finalWord_phase (s : Memory) (u : List (History Final Final)) :
    (finalWord s u).2.phase=s.phase := by
  induction u generalizing s with
  | nil => rfl
  | cons g u ih => exact (ih (conditionFinal s g)).trans (final_preserves_phase s g)

/-- Execute the actual guarded calls, preserving their chronological public
masses. The source and A/B slots cannot be silently invoked by this evaluator. -/
def runFinal (s : Memory) : List (History Final Final) → Option (ℝ×Memory)
  | [] => some (1,s)
  | g::u => match callFinal s g with
    | none => none
    | some (q,t) => match runFinal t u with
      | none => none
      | some (r,v) => some (q*r,v)

theorem runFinal_word (s : Memory) (hp : s.phase=.final) (u : List (History Final Final)) :
    runFinal s u=some (finalWord s u) := by
  induction u generalizing s with
  | nil => rfl
  | cons g u ih =>
    simp only [runFinal,callFinal_valid s hp g]
    rw [ih (conditionFinal s g) hp]
    rfl

theorem runFinal_output (s : Memory) (hp : s.phase=.final) (u : List (History Final Final))
    (q : ℝ) (t : Memory) (h : runFinal s u=some (q,t)) :
    q • t.finalState.matrix=wordLinear u s.finalState.matrix := by
  rw [runFinal_word s hp u] at h
  have he := Option.some.inj h
  simpa only [he] using finalWord_return s u

theorem runFinal_final_phase (s : Memory) (hp : s.phase=.final) (u : List (History Final Final))
    (q : ℝ) (t : Memory) (h : runFinal s u=some (q,t)) : t.phase=.final := by
  rw [runFinal_word s hp u] at h
  have he := Option.some.inj h
  have ht : (finalWord s u).2.phase=.final := (finalWord_phase s u).trans hp
  simpa only [he] using ht

end SixBirdsQGGR.Process.CausalCompletion.DescriptorDevice
