import SixBirdsQGGR.Foundation.GramDomination
import SixBirdsQGGR.Foundation.PartialTrace

/-! An intrinsic finite positive-marginal criterion constructs a selected
final-only CP branch of a pure bipartite seed. Arbitrary finite complex Kraus
operators are permitted; neither a control-block restriction nor an isometry
restriction is imposed. The branch is unnormalized. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.PurificationBranch
variable {L F G : Type*} [Fintype L] [Fintype F] [Fintype G]
  [DecidableEq L] [DecidableEq F] [DecidableEq G]

def seed (V : CMatrix L F) : CMatrix (L×F) (L×F) :=
  fun i j => V i.1 i.2 * star (V j.1 j.2)

def act (K : G → CMatrix F F) (W : CMatrix (L×F) (L×F)) :
    CMatrix (L×F) (L×F) :=
  fun i j => krausMap K (fun f g => W (i.1,f) (j.1,g)) i.2 j.2

def reshape (X : CMatrix G (L×F)) : CMatrix L (F×G) :=
  fun l p => star (X p.2 (l,p.1))

def operators (D : CMatrix F (F×G)) : G → CMatrix F F :=
  fun g f h => D h (f,g)

theorem seed_marginal (V : CMatrix L F) : partialTraceRight (seed V)=V*Vᴴ := by
  ext i j
  simp [partialTraceRight,seed,Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem reshape_marginal (X : CMatrix G (L×F)) :
    reshape X * (reshape X)ᴴ = partialTraceRight (Xᴴ*X) := by
  ext i j
  simp only [reshape,partialTraceRight,Matrix.mul_apply,Matrix.conjTranspose_apply,
    star_star,Fintype.sum_prod_type]

theorem operators_effect (D : CMatrix F (F×G)) :
    (∑ g, (operators D g)ᴴ*operators D g)=(D*Dᴴ)ᵀ := by
  ext i j
  simp only [operators,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.transpose_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro g _
  exact mul_comm _ _

theorem operators_defect_positive (D : CMatrix F (F×G))
    (h : ((1 : CMatrix F F)-D*Dᴴ).PosSemidef) :
    ((1 : CMatrix F F)-∑ g, (operators D g)ᴴ*operators D g).PosSemidef := by
  rw [operators_effect]
  simpa only [Matrix.transpose_sub,Matrix.transpose_one] using h.transpose

theorem act_seed (V : CMatrix L F) (D : CMatrix F (F×G)) :
    act (operators D) (seed V) =
      fun i j => ∑ g, (V*D) i.1 (i.2,g) * star ((V*D) j.1 (j.2,g)) := by
  ext i j
  simp only [act,krausMap,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,seed,operators,star_sum,star_mul,
    Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem act_seed_factor (V : CMatrix L F) (D : CMatrix F (F×G))
    (X : CMatrix G (L×F)) (h : V*D=reshape X) :
    act (operators D) (seed V)=Xᴴ*X := by
  rw [act_seed,h]
  ext i j
  simp [reshape,Matrix.mul_apply,Matrix.conjTranspose_apply]

/-- Marginal domination alone supplies a finite sub-TP family, even for a
singular seed. Its operator count is the positive spectral rank of W. -/
theorem exists_branch (V : CMatrix L F) (W : CMatrix (L×F) (L×F))
    (hW : W.PosSemidef) (h : (V*Vᴴ-partialTraceRight W).PosSemidef) :
    ∃ (n : ℕ) (K : Fin n → CMatrix F F),
      act K (seed V)=W ∧ ((1 : CMatrix F F)-∑ g, (K g)ᴴ*K g).PosSemidef := by
  let X := PositiveGramFactor.factor W hW
  have hX : Xᴴ*X=W := PositiveGramFactor.factor_gram W hW
  have hd : (V*Vᴴ-reshape X*(reshape X)ᴴ).PosSemidef := by
    rwa [reshape_marginal,hX]
  obtain ⟨D,hD,hc⟩ := GramDomination.exists_contraction V (reshape X) hd
  let e := Fintype.equivFin (PositiveGramFactor.Support W hW)
  refine ⟨Fintype.card (PositiveGramFactor.Support W hW),
    fun g => operators D (e.symm g),?_,?_⟩
  · have he : act (fun g => operators D (e.symm g)) (seed V)=act (operators D) (seed V) := by
      ext i j
      simp only [act,krausMap,Matrix.sum_apply]
      exact Equiv.sum_comp e.symm (fun g =>
        (operators D g * (show CMatrix F F from fun f h => seed V (i.1,f) (j.1,h)) * (operators D g)ᴴ) i.2 j.2)
    rw [he,act_seed_factor V D X hD,hX]
  · have he : (∑ g, (operators D (e.symm g))ᴴ*operators D (e.symm g))=
        ∑ g, (operators D g)ᴴ*operators D g :=
      Equiv.sum_comp e.symm (fun g => (operators D g)ᴴ*operators D g)
    rw [he]
    exact operators_defect_positive D hc

end SixBirdsQGGR.PurificationBranch
