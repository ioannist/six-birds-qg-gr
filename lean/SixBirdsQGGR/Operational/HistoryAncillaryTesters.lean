import SixBirdsQGGR.Operational.NominalControls

/-! Native scalar shared-ancilla tester. The geometry enters only through the
already declared scalar history weight. Trusted ancillary states and A/B/F
operations may be fully coupled; no product-state or spectator assumption is
made. The matrix/process identification is a later theorem, not a field. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Operational.History.Ancillary
open Process Wiring

def coefficient (s : Data) (ψ : Qubit → ℂ) : Wire → Wire → ℂ := fun i j =>
  route ψ (finalIndex i).2 (labIndex i) (finalIndex i).1 *
    weight s (finalIndex i).2 (finalIndex j).2 *
      star (route ψ (finalIndex j).2 (labIndex j) (finalIndex j).1)

theorem route_amplitude (ψ : Qubit → ℂ) (i : Wire) :
    route ψ (finalIndex i).2 (labIndex i) (finalIndex i).1 = amplitude ψ i := by
  rcases i with ⟨ai,ao,bi,bo,t,c⟩
  change _ = gamma ψ (attach (ai,ao,bi,bo) (t,c)) c
  rw [gamma_route]
  simp

theorem coefficient_return (s : Data) (ψ : Qubit → ℂ) : coefficient s ψ = switch ψ (matrix s) := by
  ext i j
  rw [coefficient,route_amplitude,route_amplitude,switch_entry]
  rfl

abbrev TestIndex (α β γ : Type*) := ((α × β) × Lab) × (γ × (Qubit × Qubit))

def evaluate {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (K : Wire → Wire → ℂ) (M : AncChoi α) (N : AncChoi β)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : ℂ :=
  ∑ p : TestIndex α β γ, ∑ q : TestIndex α β γ,
    M ((p.1.1.1,p.1.2.1),p.1.2.2.1) ((q.1.1.1,q.1.2.1),q.1.2.2.1) *
    N ((p.1.1.2,p.1.2.2.2.1),p.1.2.2.2.2) ((q.1.1.2,q.1.2.2.2.1),q.1.2.2.2.2) *
    E p.2 q.2 * σ (q.1.1,q.2.1) (p.1.1,p.2.1) * K (attach q.1.2 q.2.2) (attach p.1.2 p.2.2)

def response {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Data) (ψ : Qubit → ℂ) (M : AncChoi α) (N : AncChoi β)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : ℂ := evaluate (coefficient s ψ) M N E σ

theorem evaluate_return {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (K : CMatrix Wire Wire) (M : AncChoi α) (N : AncChoi β)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    evaluate K M N E σ = outcomeProbability M N E σ K := by
  simp only [evaluate,outcomeProbability,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    extendedProcess,ancTest,Matrix.kroneckerMap_apply,Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem response_return {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Data) (ψ : Qubit → ℂ) (M : AncChoi α) (N : AncChoi β)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    response s ψ M N E σ = outcomeProbability M N E σ (switch ψ (matrix s)) := by
  rw [response,evaluate_return,coefficient_return]

theorem evaluate_sum {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (K : δ → CMatrix Wire Wire) (M : AncChoi α) (N : AncChoi β)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    evaluate (∑ d, K d) M N E σ = ∑ d, evaluate (K d) M N E σ := by
  simp only [evaluate,Finset.sum_apply,Finset.mul_sum]
  have hs (f : TestIndex α β γ → TestIndex α β γ → δ → ℂ) :
      (∑ p, ∑ q, ∑ d, f p q d) = ∑ d, ∑ p, ∑ q, f p q d := by
    calc
      _ = ∑ p, ∑ d, ∑ q, f p q d := by
        apply Finset.sum_congr rfl
        intro p _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  exact hs _

theorem identity_return {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (s : Data) (ψ : Qubit → ℂ) (M : AncChoi α) (N : AncChoi β)
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    response s ψ M N 1 σ = ∑ u : α × β, ∑ v : α × β, partialTraceRight σ v u *
      bornLab (choiBlock M u.1 v.1) (choiBlock N u.2 v.2) (discardFinal (switch ψ (matrix s))) := by
  rw [response_return,outcomeProbability_identity,ancBornLab_blocks]

end SixBirdsQGGR.Operational.History.Ancillary
