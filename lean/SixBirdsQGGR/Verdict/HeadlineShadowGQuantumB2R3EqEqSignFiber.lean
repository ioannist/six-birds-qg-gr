import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossSector
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMultiFibre

/-! The sign-fiber return and the shape of the literal two-bus Eq–Eq case. -/

noncomputable section

set_option autoImplicit false

open scoped Matrix Kronecker

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqSignFiber

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll

open private literal_matching_sign same_order_edge_excluded_on_two_buses strict_not_diagonal
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMatchCloseAll

/-- Reached sign-fiber support rules out the strict equatorial matching kernel. -/
theorem quantum_strict_b2_r3_eq_eq_not_gie_of_sign_fiber_support
    (m : Model) {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      K ⊗ₖ Matrix.diagonal f)
    (hSupport : ∀ (p q : Path) (i j : Qubit × B),
      f (0,i.2) ≠ f (0,j.2) → ctx.T (p,i) (q,j) = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  exact (strict_not_diagonal ctx h
    (HeadlineShadowGQuantumB2NativeR2NoCrossSector.ctx_isDiagonalB1_of_comparison_sign_support
      ctx K f hf hOpp hCompare hSupport)).elim

/-- The two-bus comparison sign is a product of the order sign and a varying
bus sign, up to global sign. Each phase edge and some terminal entry change
the bus. Every phase edge also changes the physical order. -/
theorem literal_eqeq_two_bus_sign_fiber_shape
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (hLayout : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) (h : EquatorialMatchingContext ctx)
    (hBus : rest = 2) :
    ∃ (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ) (b₀ b₁ : Fin rest) (s : ℂ),
      b₀ ≠ b₁ ∧ (s = 1 ∨ s = -1) ∧
      (∀ i, f i = s * physicalSign i * (if i.2 = b₀ then 1 else -1)) ∧
      reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          K ⊗ₖ Matrix.diagonal f ∧
      (∀ i j, h.H i j ≠ 0 → i.1 ≠ j.1 ∧ i.2 ≠ j.2) ∧
      (∃ (p q : Path) (i j : Qubit × Fin rest), i.2 ≠ j.2 ∧ ctx.T (p,i) (q,j) ≠ 0) := by
  classical
  obtain ⟨K,f,hf,hOpp,_,hEdges,hVar,hCompare⟩ :=
    literal_matching_sign kappa m hBase hShadow hBg e hLayout ctx hω hT h
  obtain ⟨b₀,b₁,hVar'⟩ := hVar
  have hb : b₀ ≠ b₁ := fun he => hVar' (congrArg (fun b => f (0,b)) he)
  have hCard : Fintype.card (Fin rest) = 2 := by simpa using hBus
  have hCover : ({b₀,b₁} : Finset (Fin rest)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hCard, Finset.card_pair hb]
  have hNeg : f (0,b₁) = -f (0,b₀) := by
    rcases hf (0,b₀) with h₀ | h₀ <;> rcases hf (0,b₁) with h₁ | h₁
    · exact (hVar' (h₀.trans h₁.symm)).elim
    · simp [h₀, h₁]
    · simp [h₀, h₁]
    · exact (hVar' (h₀.trans h₁.symm)).elim
  have hAtZero (b : Fin rest) : f (0,b) = f (0,b₀) * (if b = b₀ then 1 else -1) := by
    have mem : b ∈ ({b₀,b₁} : Finset (Fin rest)) := hCover.symm ▸ Finset.mem_univ b
    have hCases : b = b₀ ∨ b = b₁ := by simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
    rcases hCases with rfl | rfl
    · simp
    · simp [Ne.symm hb, hNeg]
  have hOther (b : Fin rest) : f (1,b) = -f (0,b) := by rw [hOpp b, neg_neg]
  refine ⟨K,f,b₀,b₁,f (0,b₀),hb,hf _,?_,hCompare,?_,?_⟩
  · intro ⟨a,b⟩
    fin_cases a
    · simpa [physicalSign] using hAtZero b
    · change f (1,b) = f (0,b₀) * (-1) * (if b = b₀ then 1 else -1)
      rw [hOther b, hAtZero b]
      by_cases he : b = b₀ <;> simp [he]
  · intro i j he
    have hij : i ≠ j := fun eq => he (eq ▸ h.diagonal_zero j)
    have hOrder : i.1 ≠ j.1 := fun ho =>
      same_order_edge_excluded_on_two_buses f hOpp ⟨b₀,b₁,hVar'⟩ hCard i j hij ho (hEdges i j he)
    refine ⟨hOrder, ?_⟩
    intro heq
    rcases i with ⟨a,b⟩
    rcases j with ⟨c,d⟩
    change b = d at heq
    subst d
    have hOppNe : f (0,b) ≠ f (1,b) := by
      rw [hOther]
      rcases hf (0,b) with hs | hs <;> norm_num [hs]
    have hSign := hEdges _ _ he
    fin_cases a <;> fin_cases c
    · exact hOrder rfl
    · exact hOppNe hSign
    · exact hOppNe hSign.symm
    · exact hOrder rfl
  · by_contra hn
    apply strict_not_diagonal ctx h
    apply HeadlineShadowGQuantumB2NativeR2NoCrossSector.ctx_isDiagonalB1_of_comparison_sign_support
      ctx K f hf hOpp hCompare
    intro p q i j hij
    by_contra hEntry
    exact hn ⟨p,q,i,j,fun e => hij (congrArg (fun b => f (0,b)) e),hEntry⟩

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqSignFiber
