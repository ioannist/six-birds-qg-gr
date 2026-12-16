import SixBirdsQGGR.OperatorAlgebra.SectorSections
import SixBirdsQGGR.Foundation.KrausAmplification
import SixBirdsQGGR.Foundation.BasisEncoding

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.SectorExpectations

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (H : α → Type*) [∀ a, Fintype (H a)] [∀ a, DecidableEq (H a)]

def inclusion (a : α) : CMatrix (Space H) (H a) := basisEncoding (fun i : H a => (⟨a,i⟩ : Space H))

theorem inclusion_isometry (a : α) : IsEncoding (inclusion H a) :=
  basisEncoding_isometry _ (fun _ _ h => by simpa using h)

def embed (a : α) (N : CMatrix (H a) (H a)) : CMatrix (Space H) (Space H) :=
  inclusion H a*N*(inclusion H a)ᴴ

theorem inclusion_compression (a : α) (M : CMatrix (Space H) (Space H)) :
    (inclusion H a)ᴴ*M*inclusion H a=observe H M a := basisEncoding_compression _ M

theorem embed_eq_lift_single (a : α) (N : CMatrix (H a) (H a)) :
    embed H a N=lift H (Pi.single a N) := by
  ext ⟨g,i⟩ ⟨h,j⟩
  by_cases hg : g=a <;> by_cases hh : h=a
  · subst g
    subst h
    simp [embed,inclusion,basisEncoding,Matrix.mul_apply,Matrix.conjTranspose_apply,
      lift,Sigma.mk.inj_iff]
  · subst g
    simp [embed,inclusion,basisEncoding,Matrix.mul_apply,Matrix.conjTranspose_apply,
      lift,Matrix.blockDiagonal'_apply,hh,Ne.symm hh,Sigma.mk.inj_iff]
  · subst h
    simp [embed,inclusion,basisEncoding,Matrix.mul_apply,Matrix.conjTranspose_apply,
      lift,Matrix.blockDiagonal'_apply,hg,Ne.symm hg,Sigma.mk.inj_iff]
  · simp [embed,inclusion,basisEncoding,Matrix.mul_apply,Matrix.conjTranspose_apply,
      lift,Matrix.blockDiagonal'_apply,hg,Ne.symm hg,Sigma.mk.inj_iff]

theorem embed_mul (a : α) (M N : CMatrix (H a) (H a)) :
    embed H a M*embed H a N=embed H a (M*N) := by
  simp only [embed,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (inclusion H a)ᴴ (inclusion H a), inclusion_isometry,Matrix.one_mul]

theorem embed_conjTranspose (a : α) (N : CMatrix (H a) (H a)) :
    (embed H a N)ᴴ=embed H a Nᴴ := by
  simp only [embed,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem embed_sandwich (a : α) (N : CMatrix (H a) (H a))
    (M : CMatrix (Space H) (Space H)) :
    embed H a N*M*(embed H a N)ᴴ=embed H a (N*observe H M a*Nᴴ) := by
  rw [embed_conjTranspose,embed,embed,embed,← inclusion_compression H a M]
  simp only [Matrix.mul_assoc]

theorem embed_sum {β : Type*} [Fintype β] (a : α) (N : β → CMatrix (H a) (H a)) :
    embed H a (∑ b, N b)=∑ b, embed H a (N b) := by
  simp only [embed,Matrix.mul_sum,Matrix.sum_mul]

theorem sum_embed (N : Blocks H) : ∑ a, embed H a (N a)=lift H N := by
  simp only [embed_eq_lift_single,lift]
  change (∑ a, (Matrix.blockDiagonal'AddMonoidHom H H ℂ) (Pi.single a (N a)))=_
  rw [← map_sum]
  have hs : (∑ a, Pi.single a (N a))=N := by funext a; simp
  rw [hs]
  rfl

variable {γ : α → Type*} [∀ a, Fintype (γ a)]

def operators (K : ∀ a, γ a → CMatrix (H a) (H a)) (r : Σ a, γ a) :
    CMatrix (Space H) (Space H) := embed H r.1 (K r.1 r.2)

theorem kraus_formula (K : ∀ a, γ a → CMatrix (H a) (H a))
    (M : CMatrix (Space H) (Space H)) :
    krausMap (operators H K) M=lift H (fun a => krausMap (K a) (observe H M a)) := by
  simp only [krausMap,Fintype.sum_sigma,operators,embed_sandwich]
  simp only [← embed_sum]
  exact sum_embed H _

theorem kraus_complete (K : ∀ a, γ a → CMatrix (H a) (H a))
    (hK : ∀ a, ∑ r, (K a r)ᴴ*K a r=1) :
    ∑ r, (operators H K r)ᴴ*operators H K r=1 := by
  simp only [Fintype.sum_sigma,operators,embed_conjTranspose,embed_mul,← embed_sum,hK]
  rw [sum_embed]
  exact Matrix.blockDiagonal'_one

end SixBirdsQGGR.SectorExpectations
