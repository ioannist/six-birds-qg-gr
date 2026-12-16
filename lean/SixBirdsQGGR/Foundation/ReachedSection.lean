import SixBirdsQGGR.Foundation.KrausAmplification

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {O : Type*}

/-- Actual density readouts, with no assumed positivity or section law in the carrier. -/
def ReachedReadout (Q : CMatrix ι ι → O) := {o : O // ∃ ρ : Density ι, Q ρ.matrix=o}

def reachedObserve (Q : CMatrix ι ι → O) (ρ : Density ι) : ReachedReadout Q :=
  ⟨Q ρ.matrix,ρ,rfl⟩

/-- The lift matrix is lawful because it equals the output of the constructed channel
on a density preimage. The preimage affects only the proofs, not the matrix. -/
def reachedLift (C : KrausChannel ι) (Q : CMatrix ι ι → O) (U : O → CMatrix ι ι)
    (hC : ∀ M, krausMap C.operator M=U (Q M)) (o : ReachedReadout Q) : Density ι where
  matrix := U o.val
  positive := by
    obtain ⟨ρ,hρ⟩ := o.property
    rw [← hρ,← hC]
    exact krausMap_positive C.operator ρ.matrix ρ.positive
  trace_one := by
    obtain ⟨ρ,hρ⟩ := o.property
    rw [← hρ,← hC,trace_krausMap C.operator C.complete,ρ.trace_one]

theorem reached_section (C : KrausChannel ι) (Q : CMatrix ι ι → O) (U : O → CMatrix ι ι)
    (hC : ∀ M, krausMap C.operator M=U (Q M)) (hU : ∀ o, Q (U o)=o)
    (o : ReachedReadout Q) :
    reachedObserve Q (reachedLift C Q U hC o)=o := by
  apply Subtype.ext
  exact hU o.val

theorem reached_completion (C : KrausChannel ι) (Q : CMatrix ι ι → O) (U : O → CMatrix ι ι)
    (hC : ∀ M, krausMap C.operator M=U (Q M)) (ρ : Density ι) :
    (reachedLift C Q U hC (reachedObserve Q ρ)).matrix=(C.apply ρ).matrix :=
  (hC ρ.matrix).symm

theorem range_eq_fixed {X : Type*} (E : X → X) (hE : ∀ x, E (E x)=E x) :
    Set.range E={x | E x=x} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact hE y
  · intro hx
    exact ⟨x,hx⟩

end SixBirdsQGGR
