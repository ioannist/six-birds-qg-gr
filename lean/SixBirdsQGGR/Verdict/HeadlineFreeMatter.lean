import SixBirdsQGGR.Verdict.HeadlineShadowGDomain
import SixBirdsQGGR.Verdict.ClassicalNativeFamilyReturn
import SixBirdsQGGR.Mediation.DiagonalPreparationFibre

/-! On the original shared-source headline, geometry cannot descend every
future readout when matter and mediator are both independently selectable. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineFreeMatter
open ConcreteSemantics Mediation Process FiniteGPTMediation
open NativeGPTProcessApplication (classicalDensity)
open ClassicalNativeFamilyReturn
open ClassicalNativeFamilyReturn.MatrixReturn
open ClassicalNativeFamilyReturn.Native (repeatedWord repeated_word_circuit initial_partial_trace basis_readout_distinct fixed_order_process)

private abbrev AB := Classification.Path
private abbrev Bus (m : Model) := Fin m.core.mediatorSize
private abbrev Native (m : Model) := AB × Bus m

private def populations {A M : Type*} [Fintype A] :
    CMatrix (A × M) (A × M) →ₗ[ℝ] (M → ℝ) where
  toFun X g := (∑ a : A, X (a,g) (a,g)).re
  map_add' X Y := by
    ext g
    simp [Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' r X := by
    ext g
    simp [Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]

private def diagonal {I : Type*} [DecidableEq I] : (I → ℝ) →ₗ[ℝ] CMatrix I I where
  toFun v := Matrix.diagonal fun i => (v i : ℂ)
  map_add' a b := by
    ext i j
    by_cases h : i = j <;> simp [h]
  map_smul' r a := by
    ext i j
    by_cases h : i = j <;> simp [h, Complex.real_smul]

private def firstOrder (m : Model) {rest : ℕ} (e : Bus m ≃ Qubit × Fin rest) :
    (Bus m → ℝ) →ₗ[ℝ] ℝ :=
  ∑ s : Fin rest, LinearMap.proj (e.symm (0,s))

private def terminal (m : Model) : CMatrix (Native m) (Native m) ≃ₗ[ℝ] CMatrix (Native m) (Native m) :=
  (sandwichEquiv (ProcessEmbedding.circuit m.core.alphabet m.core.word)
    (ProcessEmbedding.circuit_valid m.core.alphabet m.core.word)).restrictScalars ℝ

private theorem diagonal_tensor {A M : Type*} [Fintype A] [Fintype M]
    [DecidableEq A] [DecidableEq M] (a : ClassicalState A) (g : ClassicalState M) :
    (classicalDensity a).matrix ⊗ₖ (classicalDensity g).matrix =
      diagonal (fun i : A × M => a.weight i.1 * g.weight i.2) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  change (Matrix.diagonal (fun i => (a.weight i : ℂ)) ⊗ₖ
    Matrix.diagonal (fun i => (g.weight i : ℂ))) (i,k) (j,l) =
      Matrix.diagonal (fun x : A × M => ((a.weight x.1 * g.weight x.2 : ℝ) : ℂ)) (i,k) (j,l)
  by_cases h : i = j <;> by_cases h' : k = l <;>
    simp [Matrix.kroneckerMap_apply, h, h', Prod.ext_iff]

private theorem initial_populations (a : Density AB) {M : Type*} [Fintype M]
    [DecidableEq M] (g : ClassicalState M) :
    populations (a.matrix ⊗ₖ (classicalDensity g).matrix) = g.weight := by
  ext j
  change (∑ i : AB, a.matrix i i * Matrix.diagonal (fun k => (g.weight k : ℂ)) j j).re = _
  rw [Matrix.diagonal_apply_eq, ← Finset.sum_mul]
  change (Matrix.trace a.matrix * (g.weight j : ℂ)).re = g.weight j
  rw [a.trace_one, one_mul, Complex.ofReal_re]

private def initial (m : Model) (p : Preparation m) : CMatrix (Native m) (Native m) :=
  p.val.matter.matrix ⊗ₖ p.val.mediator.matrix

private theorem terminal_matrix (m : Model) (hd : m.core.direct = none) (p : Preparation m) :
    (FrozenCarrier.nativeOutput m.core p.val).matrix = terminal m (initial m p) := by
  simp only [FrozenCarrier.nativeOutput, ProcessEmbedding.nativeState, Density.encode,
    FrozenCarrier.directInput, hd]
  rfl

private theorem future_after_repetitions (m : Model) (hd : m.core.direct = none)
    (p : Preparation m) (k : ℕ) :
    (futureObject m (repeatedWord m.core.word k) [] (actualState m p)).1 =
      ((terminal m).toLinearMap ^ (k+1)) (initial m p) := by
  have power (n : ℕ) :
      ((terminal m).toLinearMap ^ n) (initial m p) =
        ((sandwichEquiv (ProcessEmbedding.circuit m.core.alphabet m.core.word)
          (ProcessEmbedding.circuit_valid m.core.alphabet m.core.word)).toLinearMap ^ n)
            (initial m p) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      rfl
  change ProcessEmbedding.circuit m.core.alphabet (repeatedWord m.core.word k) *
    (FrozenCarrier.nativeOutput m.core p.val).matrix *
      (ProcessEmbedding.circuit m.core.alphabet (repeatedWord m.core.word k))ᴴ = _
  have raw : (terminal m) (initial m p) =
      ProcessEmbedding.circuit m.core.alphabet m.core.word * initial m p *
      (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ := rfl
  rw [terminal_matrix m hd, raw, repeated_word_circuit, power, sandwich_equiv_pow, pow_succ, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A separating input readout gives a genuine finite disagreement under
repetitions of the declared native word. The inverse need not be a letter. -/
private theorem repeat_separates (m : Model) (hd : m.core.direct = none) {W : Type*}
    [AddCommGroup W] [Module ℝ W] (L : CMatrix (Native m) (Native m) →ₗ[ℝ] W)
    (a b : Preparation m) (hne : L (initial m a) ≠ L (initial m b)) :
    ∃ k, L (futureObject m (repeatedWord m.core.word k) [] (actualState m a)).1 ≠
      L (futureObject m (repeatedWord m.core.word k) [] (actualState m b)).1 := by
  obtain ⟨n,hn,_,he⟩ := Reversible.exists_separating_positive_power (terminal m) L _ _ hne
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ k => exact ⟨k, by simpa only [future_after_repetitions m hd] using he⟩

private theorem future_pair_equal (m : Model) (h : DynamicsThroughG m)
    (a b : State m) (he : geometry m a = geometry m b) (u : List (Fin m.core.primitiveCount)) :
    (futureQuantum m u [] a, futureGeometry m u [] a) =
      (futureQuantum m u [] b, futureGeometry m u [] b) := by
  obtain ⟨f,hf⟩ := h u []
  have hv : (⟨geometry m a, a, rfl⟩ : Set.range (geometry m)) = ⟨geometry m b,b,rfl⟩ :=
    Subtype.ext he
  exact (hf a).symm.trans ((congrArg f hv).trans (hf b))

private def raw (m : Model) (a : ClassicalState AB) (g : ClassicalState (Bus m)) :
    FrozenCarrier.Preparation m.core :=
  { m.point with matter := classicalDensity a, mediator := classicalDensity g }

private theorem order_entries (m : Model) {rest : ℕ} (e : Bus m ≃ Qubit × Fin rest)
    (he : m.core.order = .shared rest e) (a : ClassicalState AB) (g : ClassicalState (Bus m)) (c : Qubit) :
    (FrozenCarrier.orderControl m.core (raw m a g)).matrix c c =
      ((∑ s : Fin rest, g.weight (e.symm (c,s))) : ℝ) := by
  rw [FrozenCarrier.shared_order_source _ _ rest e he]
  change (∑ s : Fin rest,
    Matrix.diagonal (fun i => (g.weight i : ℂ)) (e.symm (c,s)) (e.symm (c,s))) = _
  simp only [Matrix.diagonal_apply_eq, Complex.ofReal_sum]

private theorem first_order_return (m : Model) {rest : ℕ} (e : Bus m ≃ Qubit × Fin rest)
    (he : m.core.order = .shared rest e) (a : ClassicalState AB) (g : ClassicalState (Bus m)) :
    (FrozenCarrier.orderControl m.core (raw m a g)).matrix 0 0 = (firstOrder m e g.weight : ℂ) := by
  rw [order_entries m e he]
  simp [firstOrder]

private def preparation (m : Model) {rest : ℕ} (e : Bus m ≃ Qubit × Fin rest)
    (he : m.core.order = .shared rest e) (hb : m.core.background = .quantum)
    (hm : m.domain.matter = none) (hg : m.domain.mediator = none) (hpoint : allowed m m.point)
    (a : ClassicalState AB) (g : ClassicalState (Bus m)) (pos : ∀ i, 0 < g.weight i) :
    Preparation m := by
  refine ⟨raw m a g, ?_⟩
  refine ⟨by simp [selected,hm], hpoint.2.1, by simp [selected,hg], by rw [hb]; trivial, ?_⟩
  intro _ c
  change 0 < ((FrozenCarrier.orderControl m.core (raw m a g)).matrix c c).re
  rw [order_entries m e he, Complex.ofReal_re]
  exact Finset.sum_pos (fun i _ => pos _) ⟨(e ⟨0,m.core.mediator_positive⟩).2, Finset.mem_univ _⟩

/-- The rank collision returns to the literal geometry and a finite native
continuation, over the entire original quantum free-preparation family. -/
theorem quantum_free_matter_not_dynamics (m : Model) {rest : ℕ} (e : Bus m ≃ Qubit × Fin rest)
    (he : m.core.order = .shared rest e) (hb : m.core.background = .quantum)
    (hd : m.core.direct = none) (hm : m.domain.matter = none) (hg : m.domain.mediator = none)
    (hpoint : allowed m m.point) : ¬ DynamicsThroughG m := by
  letI : Nonempty (Bus m) := ⟨⟨0, m.core.mediator_positive⟩⟩
  let P : (Native m → ℝ) →ₗ[ℝ] (Bus m → ℝ) :=
    populations.comp ((terminal m).toLinearMap.comp diagonal)
  obtain ⟨a,b,g,j,hgpos,hjpos,distinct,hsame,horder⟩ :=
    DiagonalPreparationFibre.exists_same_readout (A := AB) (by decide) P (firstOrder m e)
  let p := preparation m e he hb hm hg hpoint a g hgpos
  let q := preparation m e he hb hm hg hpoint b j hjpos
  have hdiag : populations (terminal m (initial m p)) = populations (terminal m (initial m q)) := by
    change populations (terminal m ((classicalDensity a).matrix ⊗ₖ (classicalDensity g).matrix)) =
      populations (terminal m ((classicalDensity b).matrix ⊗ₖ (classicalDensity j).matrix))
    rw [diagonal_tensor, diagonal_tensor]
    exact hsame
  have weight0 : (FrozenCarrier.orderControl m.core p.val).matrix 0 0 =
      (FrozenCarrier.orderControl m.core q.val).matrix 0 0 := by
    change (FrozenCarrier.orderControl m.core (raw m a g)).matrix 0 0 =
      (FrozenCarrier.orderControl m.core (raw m b j)).matrix 0 0
    rw [first_order_return m e he, first_order_return m e he, horder]
  have weight1 : (FrozenCarrier.orderControl m.core p.val).matrix 1 1 =
      (FrozenCarrier.orderControl m.core q.val).matrix 1 1 := by
    have hp := (FrozenCarrier.orderControl m.core p.val).trace_one
    have hq := (FrozenCarrier.orderControl m.core q.val).trace_one
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at hp hq
    rw [weight0] at hp
    exact add_left_cancel (hp.trans hq.symm)
  have geom : geometry m (actualState m p) = geometry m (actualState m q) := by
    apply Prod.ext
    · change (match m.core.background with
        | .qft => Sum.inr D2FinalApplication.gravityState
        | _ => Sum.inl (populations (FrozenCarrier.nativeOutput m.core p.val).matrix)) =
        (match m.core.background with
        | .qft => Sum.inr D2FinalApplication.gravityState
        | _ => Sum.inl (populations (FrozenCarrier.nativeOutput m.core q.val).matrix))
      simp only [hb, terminal_matrix m hd, hdiag]
    · apply Prod.ext
      · funext c
        change sectorWeight (FrozenCarrier.orderProcess m.core p.val) c =
          sectorWeight (FrozenCarrier.orderProcess m.core q.val) c
        simp only [FrozenCarrier.orderProcess, sectorWeight_switch _ p.val.target_normalized,
          sectorWeight_switch _ q.val.target_normalized]
        fin_cases c
        · exact weight0
        · exact weight1
      · rfl
  let L : CMatrix (Native m) (Native m) →ₗ[ℝ] CMatrix AB AB × (Bus m → ℝ) :=
    (partialTraceLinear.restrictScalars ℝ).prod populations
  have hne : L (initial m p) ≠ L (initial m q) := by
    intro eq
    rcases distinct with ha | hmed
    · apply ha
      have eq' := congrArg Prod.fst eq
      change partialTraceRight ((classicalDensity a).matrix ⊗ₖ (classicalDensity g).matrix) =
        partialTraceRight ((classicalDensity b).matrix ⊗ₖ (classicalDensity j).matrix) at eq'
      rw [initial_partial_trace, initial_partial_trace] at eq'
      funext i
      have d := congrArg (fun X : CMatrix AB AB => (X i i).re) eq'
      change (Matrix.diagonal (fun j => (a.weight j : ℂ)) i i).re =
        (Matrix.diagonal (fun j => (b.weight j : ℂ)) i i).re at d
      simpa only [Matrix.diagonal_apply_eq, Complex.ofReal_re] using d
    · apply hmed
      have eq' := congrArg Prod.snd eq
      change populations ((classicalDensity a).matrix ⊗ₖ (classicalDensity g).matrix) =
        populations ((classicalDensity b).matrix ⊗ₖ (classicalDensity j).matrix) at eq'
      simpa only [initial_populations] using eq'
  intro h
  obtain ⟨k,neq⟩ := repeat_separates m hd L p q hne
  let w := repeatedWord m.core.word k
  have hf := future_pair_equal m h _ _ geom w
  apply neq
  apply Prod.ext
  · exact congrArg (fun x => x.1.1) hf
  · have hh := congrArg (fun x => x.2.1) hf
    unfold futureGeometry at hh
    simp only [hb] at hh
    exact Sum.inl.inj hh

private def replacedMatter (m : Model) (hm : m.domain.matter = none) (hh : allowed m m.point)
    (R : Density AB) : Preparation m :=
  ⟨{ m.point with matter := R }, ⟨by simp [selected,hm], hh.2⟩⟩

private theorem qft_geometry (m : Model) (hb : m.core.background = .qft)
    (hm : m.domain.matter = none) (hh : allowed m m.point) (p q : Density AB) :
    geometry m (actualState m (replacedMatter m hm hh p)) =
      geometry m (actualState m (replacedMatter m hm hh q)) := by
  apply Prod.ext
  · change (match m.core.background with
      | .qft => Sum.inr D2FinalApplication.gravityState
      | _ => Sum.inl (populations (FrozenCarrier.nativeOutput m.core
          (replacedMatter m hm hh p).val).matrix)) =
      (match m.core.background with
      | .qft => Sum.inr D2FinalApplication.gravityState
      | _ => Sum.inl (populations (FrozenCarrier.nativeOutput m.core
          (replacedMatter m hm hh q).val).matrix))
    rw [hb]
  · exact Prod.ext (congrArg sectorWeight (fixed_order_process m p q)) rfl

private theorem matter_repetition_disproves (m : Model) (hd : m.core.direct = none)
    (a b : Preparation m)
    (hne : partialTraceRight (initial m a) ≠ partialTraceRight (initial m b))
    (geom : geometry m (actualState m a) = geometry m (actualState m b)) :
    ¬ DynamicsThroughG m := by
  let L : CMatrix (Native m) (Native m) →ₗ[ℝ] CMatrix AB AB :=
    partialTraceLinear.restrictScalars ℝ
  intro h
  obtain ⟨k,nei⟩ := repeat_separates m hd L a b hne
  let u := repeatedWord m.core.word k
  have eq := congrArg (fun x : QValue × GValue m => x.1.1)
    (future_pair_equal m h (actualState m a) (actualState m b) geom u)
  exact nei eq

/-- With constant native field geometry, even varying matter alone yields
an exact finite future separation at fixed order, force and spectrum. -/
theorem qft_free_matter_not_dynamics (m : Model) (hb : m.core.background = .qft)
    (hd : m.core.direct = none) (hm : m.domain.matter = none) (hh : allowed m m.point) :
    ¬ DynamicsThroughG m :=
  matter_repetition_disproves m hd (replacedMatter m hm hh (Density.basis (0,0)))
    (replacedMatter m hm hh (Density.basis (1,0))) (basis_readout_distinct m)
    (qft_geometry m hb hm hh _ _)

/-- Every literal headline geometry-shadow certificate fixes its matter
preparation. This is a consequence of the original predicate and universe. -/
theorem shadowG_matter_fixed (k : Comparator) (m : Model)
    (hB : m ∈ B (OriginalDisjointControl.row k)) (hG : ShadowGPredicate m) :
    ∃ R, m.domain.matter = some R := by
  have hdom := HeadlineShadowGDomain.headline_shadowG_domain k m hB hG
  have hS := HeadlineDisjointScope.headline_certificate_has_shared_word k m hB .shadowG hG
  obtain ⟨rest,e,he,_⟩ := hS
  have hd : m.core.direct = none := hB.2.1.1.1
  cases hm : m.domain.matter with
  | some R => exact ⟨R,rfl⟩
  | none =>
    exfalso
    rcases hdom.2.2 with hquantum | hqft
    · exact quantum_free_matter_not_dynamics m e he hquantum hd hm hdom.1 hB.1.2.1 hG.2.2.1
    · exact qft_free_matter_not_dynamics m hqft hd hm hB.1.2.1 hG.2.2.1

end SixBirdsQGGR.Verdict.HeadlineFreeMatter
