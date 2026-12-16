import SixBirdsQGGR.Process.FrameEscape
import SixBirdsQGGR.Operational.ControllerPrograms

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion
open Operational.Controller LocalOperation

variable {X A : Type} [Fintype A]

def programInstrument (P : X → Program Qubit Qubit)
    (labels : ∀ x, Reports (P x) ≃ A) (x : X) (a : A) : Choi :=
  (leaf (P x) ((labels x).symm a)).signature.val

theorem programInstrument_positive (P : X → Program Qubit Qubit)
    (labels : ∀ x, Reports (P x) ≃ A) (x : X) (a : A) :
    (programInstrument P labels x a).PosSemidef :=
  (leaf (P x) ((labels x).symm a)).signature.property

theorem programInstrument_total (P : X → Program Qubit Qubit)
    (labels : ∀ x, Reports (P x) ≃ A) (x : X) :
    (∑ a, programInstrument P labels x a) = (total (P x)).signature.val := by
  rw [total,forget_signature]
  exact (labels x).symm.sum_comp (fun l => (leaf (P x) l).signature.val)

theorem programInstrument_tp (P : X → Program Qubit Qubit)
    (labels : ∀ x, Reports (P x) ≃ A) (x : X) :
    ChoiTP (∑ a, programInstrument P labels x a) := by
  rw [programInstrument_total]
  exact (complete_iff_tp _).mp (total_complete (P x))

variable {Y Z B F : Type} [Fintype B] [Fintype F]
  [Nonempty A] [Nonempty B] [Nonempty F]

/-- Arbitrary local finite controller words, including their actual public leaves,
feed the same causal completion. Labels are explicit bijections; no branch is erased. -/
def programSampler (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (P : X → Program Qubit Qubit) (Q : Y → Program Qubit Qubit)
    (labelsP : ∀ x, Reports (P x) ≃ A) (labelsQ : ∀ y, Reports (Q y) ≃ B)
    (E : Z → F → Choi) (hpE : ∀ z f, (E z f).PosSemidef) : Sampler X Y Z A B F :=
  switchSampler ψ hψ (programInstrument P labelsP) (programInstrument Q labelsQ)
    (programInstrument_positive P labelsP) (programInstrument_positive Q labelsQ)
    (programInstrument_tp P labelsP) (programInstrument_tp Q labelsQ) ρ E hpE

theorem programSampler_return (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (P : X → Program Qubit Qubit) (Q : Y → Program Qubit Qubit)
    (labelsP : ∀ x, Reports (P x) ≃ A) (labelsQ : ∀ y, Reports (Q y) ≃ B)
    (E : Z → F → Choi) (hpE : ∀ z f, (E z f).PosSemidef) (htE : ∀ z, ∑ f, E z f = 1)
    (x y z a b f) :
    (programSampler ψ hψ ρ P Q labelsP labelsQ E hpE).joint x y z a b f =
      (bornFinal (leaf (P x) ((labelsP x).symm a)).signature.val
        (leaf (Q y) ((labelsQ y).symm b)).signature.val (E z f) (switch ψ ρ.matrix)).re := by
  exact switchSampler_return ψ hψ _ _ (programInstrument_positive P labelsP)
    (programInstrument_positive Q labelsQ) (programInstrument_tp P labelsP)
    (programInstrument_tp Q labelsQ) ρ E hpE htE x y z a b f

end SixBirdsQGGR.Process.CausalCompletion
