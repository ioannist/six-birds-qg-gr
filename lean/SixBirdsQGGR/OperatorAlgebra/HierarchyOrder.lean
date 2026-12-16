import SixBirdsQGGR.OperatorAlgebra.Hierarchy
import SixBirdsQGGR.OperatorAlgebra.WedgeBasisStates
import SixBirdsQGGR.OperatorAlgebra.WedgeScalar

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Hierarchy

/-- A commuting projection pair supplies its greatest common factor, in the
explicit order of global readout factorization. -/
theorem common_factor_iff {X Y : Type*} (L R Z : X → X) (F : X → Y)
    (hL : ∀ x, L (L x)=L x) (hR : ∀ x, R (R x)=R x)
    (hLR : ∀ x, L (R x)=Z x) (hRL : ∀ x, R (L x)=Z x) :
    Factors Z F ↔ Factors L F ∧ Factors R F := by
  have hZL (x : X) : Z (L x)=Z x := by rw [← hRL, hL,hRL]
  have hZR (x : X) : Z (R x)=Z x := by rw [← hLR, hR,hLR]
  constructor
  · rintro ⟨f,hf⟩
    constructor
    · exact ⟨fun x => f (Z x),fun x => by dsimp only; rw [hZL]; exact hf x⟩
    · exact ⟨fun x => f (Z x),fun x => by dsimp only; rw [hZR]; exact hf x⟩
  · rintro ⟨hFL,hFR⟩
    have hFL' := (factors_idempotent_iff L F hL).mp hFL
    have hFR' := (factors_idempotent_iff R F hR).mp hFR
    exact ⟨F,fun x => by rw [← hLR,hFL',hFR']⟩

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]

abbrev Space := Expectations.Space A B
def leftState : Density (Space A B) → Density (Space A B) := (Expectations.leftChannel A B).apply
def rightState : Density (Space A B) → Density (Space A B) := (Expectations.rightChannel A B).apply
def centerState : Density (Space A B) → Density (Space A B) :=
  (SectorExpectations.centerChannel (fun a => A a × B a)).apply
def pinchingState : Density (Space A B) → Density (Space A B) :=
  (SectorExpectations.pinchingChannel (fun a => A a × B a)).apply

theorem section_output_eq_iff {ι O : Type*} [Fintype ι] [DecidableEq ι]
    (C : KrausChannel ι) (Q : CMatrix ι ι → O) (U : O → CMatrix ι ι)
    (hC : ∀ M, krausMap C.operator M=U (Q M)) (hU : ∀ o, Q (U o)=o)
    (ρ σ : Density ι) : C.apply ρ=C.apply σ ↔ Q ρ.matrix=Q σ.matrix := by
  constructor
  · intro h
    have he := congrArg (fun τ : Density ι => Q τ.matrix) h
    change Q (krausMap C.operator ρ.matrix)=Q (krausMap C.operator σ.matrix) at he
    simpa only [hC,hU] using he
  · intro h
    apply density_eq_of_matrix_eq
    change krausMap C.operator ρ.matrix=krausMap C.operator σ.matrix
    rw [hC,hC,h]

theorem leftState_eq_iff (ρ σ : Density (Space A B)) :
    leftState A B ρ=leftState A B σ ↔
      WedgeReadouts.leftMarginal A B ρ.matrix=WedgeReadouts.leftMarginal A B σ.matrix :=
  section_output_eq_iff (Expectations.leftChannel A B) (WedgeReadouts.leftMarginal A B)
    (Expectations.leftLift A B) (Expectations.leftChannel_formula A B) (Expectations.left_section A B) ρ σ

theorem rightState_eq_iff (ρ σ : Density (Space A B)) :
    rightState A B ρ=rightState A B σ ↔
      WedgeReadouts.rightMarginal A B ρ.matrix=WedgeReadouts.rightMarginal A B σ.matrix :=
  section_output_eq_iff (Expectations.rightChannel A B) (WedgeReadouts.rightMarginal A B)
    (Expectations.rightLift A B) (Expectations.rightChannel_formula A B) (Expectations.right_section A B) ρ σ

theorem centerState_eq_iff (ρ σ : Density (Space A B)) :
    centerState A B ρ=centerState A B σ ↔
      SectorExpectations.weights (fun a => A a × B a) ρ.matrix=
        SectorExpectations.weights (fun a => A a × B a) σ.matrix :=
  section_output_eq_iff (SectorExpectations.centerChannel (fun a => A a × B a))
    (SectorExpectations.weights (fun a => A a × B a))
    (SectorExpectations.centerLift (fun a => A a × B a))
    (SectorExpectations.centerChannel_formula _) (SectorExpectations.center_section _) ρ σ

theorem leftState_idempotent (ρ : Density (Space A B)) :
    leftState A B (leftState A B ρ)=leftState A B ρ := by
  apply density_eq_of_matrix_eq
  change krausMap (Expectations.leftChannel A B).operator
    (krausMap (Expectations.leftChannel A B).operator ρ.matrix)=
      krausMap (Expectations.leftChannel A B).operator ρ.matrix
  simp only [Expectations.leftChannel_formula,Expectations.left_idempotent]

theorem rightState_idempotent (ρ : Density (Space A B)) :
    rightState A B (rightState A B ρ)=rightState A B ρ := by
  apply density_eq_of_matrix_eq
  change krausMap (Expectations.rightChannel A B).operator
    (krausMap (Expectations.rightChannel A B).operator ρ.matrix)=
      krausMap (Expectations.rightChannel A B).operator ρ.matrix
  simp only [Expectations.rightChannel_formula,Expectations.right_idempotent]

theorem center_meet {Y : Type*} (F : Density (Space A B) → Y) :
    Factors (centerState A B) F ↔ Factors (leftState A B) F ∧ Factors (rightState A B) F :=
  common_factor_iff _ _ _ F (leftState_idempotent A B) (rightState_idempotent A B)
    (Expectations.left_right_density A B) (Expectations.right_left_density A B)

theorem leftState_pinching (ρ : Density (Space A B)) :
    leftState A B (pinchingState A B ρ)=leftState A B ρ := by
  apply density_eq_of_matrix_eq
  change krausMap (Expectations.leftChannel A B).operator
    (krausMap (SectorExpectations.pinchingChannel (fun a => A a × B a)).operator ρ.matrix)=
      krausMap (Expectations.leftChannel A B).operator ρ.matrix
  rw [Expectations.leftChannel_formula,SectorExpectations.pinchingChannel_formula,
    Expectations.leftChannel_formula,Expectations.left_pinching]

theorem rightState_pinching (ρ : Density (Space A B)) :
    rightState A B (pinchingState A B ρ)=rightState A B ρ := by
  apply density_eq_of_matrix_eq
  change krausMap (Expectations.rightChannel A B).operator
    (krausMap (SectorExpectations.pinchingChannel (fun a => A a × B a)).operator ρ.matrix)=
      krausMap (Expectations.rightChannel A B).operator ρ.matrix
  rw [Expectations.rightChannel_formula,SectorExpectations.pinchingChannel_formula,
    Expectations.rightChannel_formula,Expectations.right_pinching]

theorem q_refines_pair (ρ : Density (Space A B)) :
    (leftState A B (pinchingState A B ρ),rightState A B (pinchingState A B ρ))=
      (leftState A B ρ,rightState A B ρ) := by
  rw [leftState_pinching,rightState_pinching]

theorem center_common_coarsening :
    Factors (leftState A B) (centerState A B) ∧ Factors (rightState A B) (centerState A B) :=
  (center_meet A B (centerState A B)).mp ⟨id,fun _ => rfl⟩

theorem right_split_pair (a : α) (hB : 2 ≤ Fintype.card (B a)) :
    ∃ ρ σ : Density (Space A B), leftState A B ρ=leftState A B σ ∧
      rightState A B ρ ≠ rightState A B σ := by
  letI : Nontrivial (B a) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y,z,hyz⟩ := exists_pair_ne (B a)
  let x : A a := Classical.choice inferInstance
  exact ⟨Density.basis ⟨a,(x,y)⟩,Density.basis ⟨a,(x,z)⟩,
    Expectations.left_basis_eq A B a x y z,Expectations.right_basis_ne A B a x y z hyz⟩

theorem left_split_pair (a : α) (hA : 2 ≤ Fintype.card (A a)) :
    ∃ ρ σ : Density (Space A B), rightState A B ρ=rightState A B σ ∧
      leftState A B ρ ≠ leftState A B σ := by
  letI : Nontrivial (A a) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,z,hxz⟩ := exists_pair_ne (A a)
  let y : B a := Classical.choice inferInstance
  exact ⟨Density.basis ⟨a,(x,y)⟩,Density.basis ⟨a,(z,y)⟩,
    Expectations.right_basis_eq A B a x z y,Expectations.left_basis_ne A B a x z y hxz⟩

theorem right_factors_left_iff : Factors (leftState A B) (rightState A B) ↔
    ∀ a, Fintype.card (B a)=1 := by
  constructor
  · rintro ⟨f,hf⟩ a
    have hsub : Subsingleton (B a) := by
      constructor
      intro y z
      by_contra hyz
      let x : A a := Classical.choice inferInstance
      have he := Expectations.left_basis_eq A B a x y z
      have hne := Expectations.right_basis_ne A B a x y z hyz
      apply hne
      change rightState A B _=rightState A B _
      rw [hf,hf]
      exact congrArg f he
    letI := hsub
    exact Fintype.card_eq_one_iff.mpr ⟨Classical.choice inferInstance,fun _ => Subsingleton.elim _ _⟩
  · intro hB
    letI : ∀ a, Unique (B a) := fun a => Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp (hB a))
    refine ⟨rightState A B,fun ρ => ?_⟩
    apply density_eq_of_matrix_eq
    change krausMap (Expectations.rightChannel A B).operator ρ.matrix=
      krausMap (Expectations.rightChannel A B).operator (krausMap (Expectations.leftChannel A B).operator ρ.matrix)
    rw [Expectations.rightChannel_formula,Expectations.rightChannel_formula,
      Expectations.leftChannel_formula,Expectations.left_eq_pinching_of_unique,
      Expectations.right_pinching]

theorem left_factors_right_iff : Factors (rightState A B) (leftState A B) ↔
    ∀ a, Fintype.card (A a)=1 := by
  constructor
  · rintro ⟨f,hf⟩ a
    have hsub : Subsingleton (A a) := by
      constructor
      intro x z
      by_contra hxz
      let y : B a := Classical.choice inferInstance
      have he := Expectations.right_basis_eq A B a x z y
      have hne := Expectations.left_basis_ne A B a x z y hxz
      apply hne
      change leftState A B _=leftState A B _
      rw [hf,hf]
      exact congrArg f he
    letI := hsub
    exact Fintype.card_eq_one_iff.mpr ⟨Classical.choice inferInstance,fun _ => Subsingleton.elim _ _⟩
  · intro hA
    letI : ∀ a, Unique (A a) := fun a => Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp (hA a))
    refine ⟨leftState A B,fun ρ => ?_⟩
    apply density_eq_of_matrix_eq
    change krausMap (Expectations.leftChannel A B).operator ρ.matrix=
      krausMap (Expectations.leftChannel A B).operator (krausMap (Expectations.rightChannel A B).operator ρ.matrix)
    rw [Expectations.leftChannel_formula,Expectations.leftChannel_formula,
      Expectations.rightChannel_formula,Expectations.right_eq_pinching_of_unique,
      Expectations.left_pinching]

theorem siblings_iff :
    (¬ Factors (leftState A B) (rightState A B) ∧ ¬ Factors (rightState A B) (leftState A B)) ↔
      (∃ a, 2 ≤ Fintype.card (B a)) ∧ (∃ a, 2 ≤ Fintype.card (A a)) := by
  rw [right_factors_left_iff,left_factors_right_iff]
  have hA (a : α) : 0 < Fintype.card (A a) := Fintype.card_pos
  have hB (a : α) : 0 < Fintype.card (B a) := Fintype.card_pos
  push_neg
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨⟨a,by have := hB a; omega⟩,⟨b,by have := hA b; omega⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨⟨a,by omega⟩,⟨b,by omega⟩⟩

theorem siblings_of_same_sector (a : α) (ha : 2 ≤ Fintype.card (A a))
    (hb : 2 ≤ Fintype.card (B a)) :
    ¬ Factors (leftState A B) (rightState A B) ∧ ¬ Factors (rightState A B) (leftState A B) :=
  (siblings_iff A B).mpr ⟨⟨a,hb⟩,⟨a,ha⟩⟩

end SixBirdsQGGR.Hierarchy
