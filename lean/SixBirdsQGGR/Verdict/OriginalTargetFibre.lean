import SixBirdsQGGR.Verdict.Semantics
import SixBirdsQGGR.Process.Parents

/-! Geometry descent on the original frozen preparation domain. The switch
target and the native AB state are independent inputs of that domain. -/

noncomputable section
set_option autoImplicit false
open scoped Matrix

namespace SixBirdsQGGR.Verdict.ConcreteSemantics.TargetFibre
open Process Packages Mediation

private theorem basis_branches_distinct (c : Qubit) :
    branch (Parents.basisTarget 0) c ≠ branch (Parents.basisTarget 1) c := by
  intro h
  have he := congrArg (fun W : CMatrix Wire Wire => W (0,0,0,0,0,c) (0,0,0,0,0,c)) h
  fin_cases c <;>
    norm_num [branch, switch_entry, sectorDensity_entry, amplitude, gamma, Parents.basisTarget] at he

/-- Any legal preparation supplies two actual reached states with equal full
geometry and unequal quantum readouts when the target is freely selectable. -/
theorem split_of_free_target (m : Model) (ht : m.domain.target = none)
    (p : Preparation m) : SplitPair (geometry m) (quantum m) := by
  let prep (b : Qubit) : FrozenCarrier.Preparation m.core :=
    {p.val with target := Parents.basisTarget b, target_normalized := Parents.basisTarget_normalized b}
  let state (b : Qubit) : State m := actualState m ⟨prep b,
    p.property.1, by simp [ht, selected], p.property.2.2⟩
  let control := FrozenCarrier.orderControl m.core p.val
  simp only [SplitPair]
  refine ⟨state 0, state 1, Prod.ext rfl (Prod.ext ?_ rfl), ?_⟩
  · funext c
    change sectorWeight (switch (Parents.basisTarget 0) control.matrix) c =
      sectorWeight (switch (Parents.basisTarget 1) control.matrix) c
    rw [sectorWeight_switch _ (Parents.basisTarget_normalized 0),
      sectorWeight_switch _ (Parents.basisTarget_normalized 1)]
  · obtain ⟨c, hc⟩ : ∃ c, control.matrix c c ≠ 0 := by
      by_contra! hz
      have htrace := control.trace_one
      rw [Matrix.trace, Fin.sum_univ_two] at htrace
      change control.matrix 0 0 + control.matrix 1 1 = 1 at htrace
      rw [hz 0, hz 1, zero_add] at htrace
      exact zero_ne_one htrace
    intro h
    have he := congrArg (fun q : QValue => q.2.1 c) h
    change conditionalComb (switch (Parents.basisTarget 0) control.matrix) c =
      conditionalComb (switch (Parents.basisTarget 1) control.matrix) c at he
    rw [conditionalComb_switch_nonzero _ (Parents.basisTarget_normalized 0) _ c hc,
      conditionalComb_switch_nonzero _ (Parents.basisTarget_normalized 1) _ c hc] at he
    exact basis_branches_distinct c he

private theorem comb_from_weight (m : Model) (τ : {ψ : Qubit → ℂ // Normalized ψ})
    (ht : m.domain.target = some τ) (j : State m) (c : Qubit) :
    (quantum m j).2.1 c = if (geometry m j).2.1 c = 0 then 0 else branch τ.val c := by
  rcases j with ⟨_, p, rfl⟩
  have hψ : p.val.target = τ.val := by
    have hs := p.property.2.1
    rw [ht] at hs
    exact congrArg Subtype.val hs
  change conditionalComb (switch p.val.target (FrozenCarrier.orderControl m.core p.val).matrix) c =
    if sectorWeight (switch p.val.target (FrozenCarrier.orderControl m.core p.val).matrix) c = 0
      then 0 else branch τ.val c
  rw [conditionalComb_switch _ p.val.target_normalized,
    sectorWeight_switch _ p.val.target_normalized, hψ]

/-- On a nonempty original domain, geometry determines the static quantum
readout exactly when the target is fixed and geometry determines the native
AB marginal. The spectral dissipation readout is constant within each model. -/
theorem static_descent_iff (m : Model) (p : Preparation m) :
    FactorsOnImage (geometry m) (quantum m) ↔
      (∃ τ, m.domain.target = some τ) ∧
      FactorsOnImage (geometry m) (fun j => (quantum m j).1) := by
  constructor
  · intro h
    have ht : ∃ τ, m.domain.target = some τ := by
      cases hd : m.domain.target with
      | none => exact ((not_factorsOnImage_iff_split _ _).mpr (split_of_free_target m hd p) h).elim
      | some τ => exact ⟨τ, rfl⟩
    refine ⟨ht, ?_⟩
    rw [factorsOnImage_iff_fiberConstant] at h ⊢
    exact fun j k he => congrArg Prod.fst (h j k he)
  · rintro ⟨⟨τ, ht⟩, h⟩
    rw [factorsOnImage_iff_fiberConstant] at h ⊢
    intro j k he
    refine Prod.ext (h j k he) (Prod.ext ?_ rfl)
    funext c
    rw [comb_from_weight m τ ht j c, comb_from_weight m τ ht k c,
      congrArg (fun g : GValue m => g.2.1 c) he]

/-- The very same two states violate dynamic descent at the empty words. -/
theorem no_dynamicsThroughG_of_free_target (m : Model) (ht : m.domain.target = none)
    (p : Preparation m) : ¬ DynamicsThroughG m := by
  intro hdyn
  obtain ⟨j, k, hg, hq⟩ := split_of_free_target m ht p
  obtain ⟨f, hf⟩ := hdyn [] []
  have hsub : (⟨geometry m j, j, rfl⟩ : Set.range (geometry m)) =
      ⟨geometry m k, k, rfl⟩ := Subtype.ext hg
  have he := congrArg Prod.fst ((hf j).symm.trans ((congrArg f hsub).trans (hf k)))
  apply hq
  simpa only [futureQuantum, futureObject, ProcessEmbedding.circuit, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, List.map_nil, Continuation.run_nil,
    quantum, quantumObject] using he

/-- In any original row, a compatible model admitting both independent
target choices cannot supply the original SHADOW_G certificate. -/
theorem compatible_no_shadowG_of_free_target (r : Row) (m : Model)
    (hB : m ∈ B r) (ht : m.domain.target = none) : ¬ certificate r .shadowG m := by
  intro h
  have hp : allowed m m.point := ((compatible_return r m).mp hB).1.2.1
  exact (not_factorsOnImage_iff_split _ _).mpr
    (split_of_free_target m ht ⟨m.point, hp⟩) (shadowG_has_actual_factor r m h)

end SixBirdsQGGR.Verdict.ConcreteSemantics.TargetFibre

#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.TargetFibre.split_of_free_target
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.TargetFibre.static_descent_iff
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.TargetFibre.no_dynamicsThroughG_of_free_target
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.TargetFibre.compatible_no_shadowG_of_free_target
