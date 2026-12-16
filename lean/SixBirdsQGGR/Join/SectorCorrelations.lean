import SixBirdsQGGR.Join.WedgeReadouts

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.WedgeReadouts

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

theorem leftMarginal_add (M N : CMatrix (Carrier A B) (Carrier A B)) :
    leftMarginal A B (M+N)=leftMarginal A B M+leftMarginal A B N := by
  funext a
  ext i j
  simp [leftMarginal, Finset.sum_add_distrib]

theorem rightMarginal_add (M N : CMatrix (Carrier A B) (Carrier A B)) :
    rightMarginal A B (M+N)=rightMarginal A B M+rightMarginal A B N := by
  funext a
  ext i j
  simp [rightMarginal, Finset.sum_add_distrib]

theorem leftMarginal_cross_unit (a : α) (x x' : A a) (y y' : B a) (hy : y ≠ y') (c : ℂ) :
    leftMarginal A B (Matrix.single ⟨a,(x,y)⟩ ⟨a,(x',y')⟩ c)=0 := by
  funext g
  ext u v
  change ∑ b : B g, Matrix.single (⟨a,(x,y)⟩ : Carrier A B) (⟨a,(x',y')⟩ : Carrier A B) c ⟨g,(u,b)⟩ ⟨g,(v,b)⟩=0
  apply Finset.sum_eq_zero
  intro b _
  by_cases hg : g=a
  · subst g
    by_cases hb : b=y
    · subst b
      simp [Matrix.single_apply, Sigma.mk.inj_iff, hy, Ne.symm hy]
    · simp [Matrix.single_apply, Sigma.mk.inj_iff, hb, Ne.symm hb]
  · have hi : (⟨a,(x,y)⟩ : Carrier A B) ≠ ⟨g,(u,b)⟩ :=
      fun h => hg (congrArg Sigma.fst h).symm
    simp [Matrix.single_apply, hi]

theorem rightMarginal_cross_unit (a : α) (x x' : A a) (y y' : B a) (hx : x ≠ x') (c : ℂ) :
    rightMarginal A B (Matrix.single ⟨a,(x,y)⟩ ⟨a,(x',y')⟩ c)=0 := by
  funext g
  ext u v
  change ∑ b : A g, Matrix.single (⟨a,(x,y)⟩ : Carrier A B) (⟨a,(x',y')⟩ : Carrier A B) c ⟨g,(b,u)⟩ ⟨g,(b,v)⟩=0
  apply Finset.sum_eq_zero
  intro b _
  by_cases hg : g=a
  · subst g
    by_cases hb : b=x
    · subst b
      simp [Matrix.single_apply, Sigma.mk.inj_iff, hx, Ne.symm hx]
    · simp [Matrix.single_apply, Sigma.mk.inj_iff, hb, Ne.symm hb]
  · have hi : (⟨a,(x,y)⟩ : Carrier A B) ≠ ⟨g,(b,u)⟩ :=
      fun h => hg (congrArg Sigma.fst h).symm
    simp [Matrix.single_apply, hi]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem phase_state_units (i j : ι) (hij : i ≠ j) (u : ℂ) (hu : star u*u=1) :
    (PhaseStates.state i j hij u hu).matrix=
      Matrix.single i i (1/2)+Matrix.single i j (star u/2)+
        Matrix.single j i (u/2)+Matrix.single j j (1/2) := by
  rw [PhaseStates.state_matrix]
  ext p q
  rw [PhaseStates.embedding_entry]
  simp [Matrix.single_apply, PhaseStates.phaseMatrix, eq_comm]

theorem phase_exchange_expectation (i j : ι) (hij : i ≠ j) (u : ℂ) (hu : star u*u=1) :
    Strictness.expectation (Strictness.exchange i j) (PhaseStates.state i j hij u hu)=u.re := by
  dsimp only [Strictness.expectation]
  rw [PhaseStates.trace_expectation]
  norm_num [Strictness.exchange, Matrix.single_apply, hij, Ne.symm hij,
    Complex.div_re, Complex.add_re, Complex.star_def]

theorem pair_phase_same_sector (a : α) (x x' : A a) (y y' : B a)
    (hx : x ≠ x') (hy : y ≠ y')
    (hij : (⟨a,(x,y)⟩ : Carrier A B) ≠ ⟨a,(x',y')⟩)
    (u v : ℂ) (hu : star u*u=1) (hv : star v*v=1) :
    pairMarginal A B (PhaseStates.state _ _ hij u hu).matrix=
      pairMarginal A B (PhaseStates.state _ _ hij v hv).matrix := by
  rw [phase_state_units, phase_state_units]
  simp only [pairMarginal, leftMarginal_add, rightMarginal_add,
    leftMarginal_cross_unit A B a x x' y y' hy,
    leftMarginal_cross_unit A B a x' x y' y (Ne.symm hy),
    rightMarginal_cross_unit A B a x x' y y' hx,
    rightMarginal_cross_unit A B a x' x y' y (Ne.symm hx), add_zero, zero_add]

theorem phase_fixed_same_sector {X : Type*} [DecidableEq X] (labels : ι → X)
    (i j : ι) (hij : i ≠ j) (hl : labels i=labels j) (u : ℂ) (hu : star u*u=1) :
    pinching labels (PhaseStates.state i j hij u hu).matrix=
      (PhaseStates.state i j hij u hu).matrix := by
  apply (Sbtq.recordPinch_fixed_iff labels _).mpr
  intro p q hpq
  rw [PhaseStates.state_matrix, PhaseStates.embedding_entry]
  by_cases hpi : p=i <;> by_cases hpj : p=j <;>
    by_cases hqi : q=i <;> by_cases hqj : q=j <;> simp_all

theorem exchange_same_sector_factors {X : Type*} [DecidableEq X] (labels : ι → X)
    (i j : ι) (hl : labels i=labels j) :
    Strictness.Factors labels (Strictness.exchange i j) := by
  apply Strictness.factors_of_blockDiagonal
  intro p q hpq
  by_cases hpi : p=i <;> by_cases hpj : p=j <;>
    by_cases hqi : q=i <;> by_cases hqj : q=j <;>
      simp_all [Strictness.exchange, Matrix.single_apply, eq_comm]

/-- A Bell phase inside any nontrivial tensor sector is lost by both weighted
marginals, while the named refinement and a lawful Hermitian readout retain it. -/
theorem correlation_split_in_sector (a : α) (x x' : A a) (y y' : B a)
    (hx : x ≠ x') (hy : y ≠ y') :
    ∃ ρ σ : Density (Carrier A B), ∃ H : CMatrix (Carrier A B) (Carrier A B),
      H.IsHermitian ∧ Strictness.Factors Sigma.fst H ∧
        ¬ FactorsReadout H (fun τ => pairMarginal A B τ.matrix) ∧
        pairMarginal A B ρ.matrix=pairMarginal A B σ.matrix ∧
        pinching Sigma.fst ρ.matrix ≠ pinching Sigma.fst σ.matrix ∧
        Strictness.expectation H ρ-Strictness.expectation H σ=2 := by
  let i : Carrier A B := ⟨a,(x,y)⟩
  let j : Carrier A B := ⟨a,(x',y')⟩
  have hij : i ≠ j := by simp [i,j,Sigma.mk.inj_iff,hx]
  have hp : star (1 : ℂ)*1=1 := by norm_num
  have hm : star (-1 : ℂ)*(-1)=1 := by norm_num
  let ρ := PhaseStates.state i j hij 1 hp
  let σ := PhaseStates.state i j hij (-1) hm
  let H := Strictness.exchange i j
  have heρ : Strictness.expectation H ρ=1 := by
    simpa [H,ρ] using phase_exchange_expectation i j hij 1 hp
  have heσ : Strictness.expectation H σ= -1 := by
    simpa [H,σ] using phase_exchange_expectation i j hij (-1) hm
  have hepair : pairMarginal A B ρ.matrix=pairMarginal A B σ.matrix :=
    pair_phase_same_sector A B a x x' y y' hx hy hij 1 (-1) hp hm
  have hρq := phase_fixed_same_sector Sigma.fst i j hij (show i.1=j.1 from rfl) 1 hp
  have hσq := phase_fixed_same_sector Sigma.fst i j hij (show i.1=j.1 from rfl) (-1) hm
  refine ⟨ρ,σ,H,Strictness.exchange_hermitian i j,
    exchange_same_sector_factors Sigma.fst i j rfl, ?_,hepair,?_,?_⟩
  · rintro ⟨f,hf⟩
    have ha := hf ρ
    have hb := hf σ
    rw [heρ] at ha
    rw [heσ] at hb
    have he := congrArg f hepair
    linarith
  · intro he
    rw [hρq,hσq] at he
    have he' := congrArg (fun M : CMatrix (Carrier A B) (Carrier A B) => (Matrix.trace (M*H)).re) he
    change Strictness.expectation H ρ=Strictness.expectation H σ at he'
    rw [heρ,heσ] at he'
    norm_num at he'
  · rw [heρ,heσ]
    norm_num

theorem strict_pair_of_nontrivial_sector (a : α)
    (hA : 1 < Fintype.card (A a)) (hB : 1 < Fintype.card (B a)) :
    ∃ ρ σ : Density (Carrier A B), ∃ H : CMatrix (Carrier A B) (Carrier A B),
      H.IsHermitian ∧ Strictness.Factors Sigma.fst H ∧
        ¬ FactorsReadout H (fun τ => pairMarginal A B τ.matrix) ∧
        pairMarginal A B ρ.matrix=pairMarginal A B σ.matrix ∧
        pinching Sigma.fst ρ.matrix ≠ pinching Sigma.fst σ.matrix ∧
        Strictness.expectation H ρ-Strictness.expectation H σ=2 := by
  obtain ⟨x,x',hx⟩ := Fintype.one_lt_card_iff.mp hA
  obtain ⟨y,y',hy⟩ := Fintype.one_lt_card_iff.mp hB
  exact correlation_split_in_sector A B a x x' y y' hx hy

end SixBirdsQGGR.WedgeReadouts
