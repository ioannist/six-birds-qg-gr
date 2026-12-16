import SixBirdsQGGR.Operational.HistoryOutputReturn
import SixBirdsQGGR.Process.Continuation

/-! Every finite nonselective final-party word intertwines the full native
output coefficients with the represented process update. The protocol labels
and chronological order are identical on both sides. -/
noncomputable section
open scoped ComplexOrder
namespace SixBirdsQGGR.Operational.History.Output
open Process Wiring TrustedLab

def evolveWord (x : Raw) : List (KrausChannel Final) → Raw
  | [] => x
  | C :: u => evolveWord (evolve C.operator x) u

theorem continue_append (x : Raw) (u v : List (KrausChannel Final)) :
    evolveWord x (u++v) = evolveWord (evolveWord x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons C u ih => exact ih _

theorem continue_positive (x : Raw) (hx : x.PosSemidef) (u) :
    (evolveWord x u).PosSemidef := by
  induction u generalizing x with
  | nil => exact hx
  | cons C u ih => exact ih _ (evolve_positive C.operator x hx)

theorem continue_trace (x : Raw) (u) : Matrix.trace (evolveWord x u) = Matrix.trace x := by
  induction u generalizing x with
  | nil => rfl
  | cons C u ih => exact (ih _).trans (evolve_trace C.operator C.complete x)

theorem process_output_future (M N : Choi) (W : CMatrix Wire Wire) (u) :
    processOutput M N (Continuation.run W u) = evolveWord (processOutput M N W) u := by
  induction u generalizing W with
  | nil => rfl
  | cons C u ih =>
    change processOutput M N (Continuation.run (FinalOperations.apply C.operator W) u) = _
    rw [ih,process_output_update]
    rfl

theorem word_future_return (s : Data) (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (u) :
    processOutput (wordChoi P w) (wordChoi Q v)
      (Continuation.run (switch ψ (matrix s)) u) = evolveWord (word s ψ P Q w v) u := by
  rw [process_output_future,process_output_word]

theorem word_future_pairing (s : Data) (ψ : Qubit → ℂ) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (u) (E : CMatrix Final Final) :
    bornFinal (wordChoi P w) (wordChoi Q v) E (Continuation.run (switch ψ (matrix s)) u) =
      Matrix.trace (E * evolveWord (word s ψ P Q w v) u) := by
  rw [process_output_pairing,word_future_return]

theorem word_future_positive (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) (u) :
    (evolveWord (word s ψ P Q w v) u).PosSemidef :=
  continue_positive _ (word_positive s hs ψ P Q w v) u

end SixBirdsQGGR.Operational.History.Output
