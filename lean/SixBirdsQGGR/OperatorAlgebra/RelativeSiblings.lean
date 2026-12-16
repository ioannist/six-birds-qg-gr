import SixBirdsQGGR.OperatorAlgebra.RelativePackages
import SixBirdsQGGR.Foundation.BasisStates

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.RelativePackages

variable (L M : Type*) [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]

theorem labelWeights_basis (g : L) (i : M) :
    labelWeights L M (Density.basis (g,i)).matrix=Pi.single g 1 := by
  rw [Density.basis_matrix]
  funext h
  by_cases hg : h=g <;> simp [labelWeights,Matrix.single_apply,Pi.single_apply,hg,ite_and,eq_comm] <;> aesop

theorem matterMarginal_basis (g : L) (i : M) :
    matterMarginal L M (Density.basis (g,i)).matrix=Matrix.single i i 1 := by
  rw [Density.basis_matrix]
  ext j k
  by_cases hj : j=i <;> by_cases hk : k=i <;>
    simp [matterMarginal,Matrix.single_apply,hj,hk,ite_and,eq_comm] <;> aesop

variable [Nonempty L] [Nonempty M]

def labelState : Density (L × M) → Density (L × M) := (labelChannel L M).apply
def matterState : Density (L × M) → Density (L × M) := (matterChannel L M).apply
def qState : Density (L × M) → Density (L × M) :=
  (KrausChannel.ofPinching (Prod.fst : L × M → L)).apply

theorem labelState_eq_iff (ρ σ : Density (L × M)) :
    labelState L M ρ=labelState L M σ ↔ labelWeights L M ρ.matrix=labelWeights L M σ.matrix :=
  Hierarchy.section_output_eq_iff (labelChannel L M) (labelWeights L M) (labelLift L M)
    (labelChannel_formula L M) (label_section L M) ρ σ
theorem matterState_eq_iff (ρ σ : Density (L × M)) :
    matterState L M ρ=matterState L M σ ↔ matterMarginal L M ρ.matrix=matterMarginal L M σ.matrix :=
  Hierarchy.section_output_eq_iff (matterChannel L M) (matterMarginal L M) (matterLift L M)
    (matterChannel_formula L M) (matter_section L M) ρ σ

theorem labelState_idempotent (ρ : Density (L × M)) :
    labelState L M (labelState L M ρ)=labelState L M ρ := by
  apply density_eq_of_matrix_eq
  change krausMap (labelChannel L M).operator (krausMap (labelChannel L M).operator ρ.matrix)=
    krausMap (labelChannel L M).operator ρ.matrix
  simp only [labelChannel_formula,label_idempotent]
theorem matterState_idempotent (ρ : Density (L × M)) :
    matterState L M (matterState L M ρ)=matterState L M ρ := by
  apply density_eq_of_matrix_eq
  change krausMap (matterChannel L M).operator (krausMap (matterChannel L M).operator ρ.matrix)=
    krausMap (matterChannel L M).operator ρ.matrix
  simp only [matterChannel_formula,matter_idempotent]

theorem state_commute (ρ : Density (L × M)) :
    labelState L M (matterState L M ρ)=matterState L M (labelState L M ρ) := by
  apply density_eq_of_matrix_eq
  change krausMap (labelChannel L M).operator (krausMap (matterChannel L M).operator ρ.matrix)=
    krausMap (matterChannel L M).operator (krausMap (labelChannel L M).operator ρ.matrix)
  simp only [labelChannel_formula,matterChannel_formula,commute]

theorem q_refines_observations (ρ : Density (L × M)) :
    (labelWeights L M (qState L M ρ).matrix,matterMarginal L M (qState L M ρ).matrix)=
      (labelWeights L M ρ.matrix,matterMarginal L M ρ.matrix) := by
  change (labelWeights L M (krausMap (KrausChannel.ofPinching (Prod.fst : L × M → L)).operator ρ.matrix),
    matterMarginal L M (krausMap (KrausChannel.ofPinching (Prod.fst : L × M → L)).operator ρ.matrix))=_
  rw [KrausChannel.ofPinching_formula,label_pinching,matter_pinching]

theorem labelState_q (ρ : Density (L × M)) : labelState L M (qState L M ρ)=labelState L M ρ := by
  apply density_eq_of_matrix_eq
  change krausMap (labelChannel L M).operator (krausMap (KrausChannel.ofPinching (Prod.fst : L × M → L)).operator ρ.matrix)=
    krausMap (labelChannel L M).operator ρ.matrix
  simp only [labelChannel_formula,KrausChannel.ofPinching_formula,labelMap,label_pinching]
theorem matterState_q (ρ : Density (L × M)) : matterState L M (qState L M ρ)=matterState L M ρ := by
  apply density_eq_of_matrix_eq
  change krausMap (matterChannel L M).operator (krausMap (KrausChannel.ofPinching (Prod.fst : L × M → L)).operator ρ.matrix)=
    krausMap (matterChannel L M).operator ρ.matrix
  simp only [matterChannel_formula,KrausChannel.ofPinching_formula,matterMap,matter_pinching]

theorem label_split_pair (hL : 2 ≤ Fintype.card L) :
    ∃ ρ σ : Density (L × M), matterState L M ρ=matterState L M σ ∧
      labelState L M ρ ≠ labelState L M σ := by
  letI : Nontrivial L := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g,h,hgh⟩ := exists_pair_ne L
  let i : M := Classical.choice inferInstance
  refine ⟨Density.basis (g,i),Density.basis (h,i),?_,?_⟩
  · apply (matterState_eq_iff L M _ _).mpr
    simp only [matterMarginal_basis]
  · intro he
    have hw := (labelState_eq_iff L M _ _).mp he
    simp only [labelWeights_basis] at hw
    have hh := congrFun hw g
    simp [Pi.single_apply,hgh,Ne.symm hgh] at hh

theorem matter_split_pair (hM : 2 ≤ Fintype.card M) :
    ∃ ρ σ : Density (L × M), labelState L M ρ=labelState L M σ ∧
      matterState L M ρ ≠ matterState L M σ := by
  letI : Nontrivial M := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,hij⟩ := exists_pair_ne M
  let g : L := Classical.choice inferInstance
  refine ⟨Density.basis (g,i),Density.basis (g,j),?_,?_⟩
  · apply (labelState_eq_iff L M _ _).mpr
    simp only [labelWeights_basis]
  · intro he
    have hw := (matterState_eq_iff L M _ _).mp he
    simp only [matterMarginal_basis] at hw
    have hh := congrArg (fun N => N i i) hw
    norm_num [Matrix.single_apply,hij,Ne.symm hij] at hh

theorem siblings (hL : 2 ≤ Fintype.card L) (hM : 2 ≤ Fintype.card M) :
    ¬ Hierarchy.Factors (labelState L M) (matterState L M) ∧
      ¬ Hierarchy.Factors (matterState L M) (labelState L M) := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨ρ,σ,he,hne⟩ := matter_split_pair L M hM
    exact hne ((hf ρ).trans ((congrArg f he).trans (hf σ).symm))
  · rintro ⟨f,hf⟩
    obtain ⟨ρ,σ,he,hne⟩ := label_split_pair L M hL
    exact hne ((hf ρ).trans ((congrArg f he).trans (hf σ).symm))

end SixBirdsQGGR.RelativePackages
