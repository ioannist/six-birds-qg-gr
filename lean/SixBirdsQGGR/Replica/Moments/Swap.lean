import SixBirdsQGGR.Replica.FiniteDesign.Moments
import SixBirdsQGGR.Foundation.PartialTrace

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.Replica.NativeMoments
variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- Raw PSD outer product. No norm denominator or samplewise trace division. -/
def raw (v : L→ℂ) : CMatrix L L := Matrix.vecMulVec v (star v)

theorem raw_positive (v : L→ℂ) : (raw v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

def swapLeftPoint (p : (L×R)×(L×R)) : (L×R)×(L×R) :=
  ((p.2.1,p.1.2),(p.1.1,p.2.2))
def swapLeft : CMatrix ((L×R)×(L×R)) ((L×R)×(L×R)) :=
  fun p q => if p=swapLeftPoint q then 1 else 0

theorem swapLeft_action (v : ((L×R)×(L×R))→ℂ) (p : (L×R)×(L×R)) :
    (swapLeft*ᵥv) p=v (swapLeftPoint p) := by
  have he : ∀ q, p=swapLeftPoint q ↔ q=swapLeftPoint p := by
    intro q
    constructor <;> intro h
    · have h' := congrArg swapLeftPoint h
      simpa [swapLeftPoint] using h'.symm
    · rw [h]; rfl
  simp [Matrix.mulVec,dotProduct,swapLeft,he]

/-- Full swap trick for every complex matrix; no normalization, nonzero or
Hermiticity hypothesis is needed for the algebraic return. -/
theorem swap_trick (M : CMatrix (L×R) (L×R)) :
    Matrix.trace ((partialTraceRight M)*(partialTraceRight M))=
      Matrix.trace ((M ⊗ₖ M)*swapLeft) := by
  have ht : Matrix.trace ((M ⊗ₖ M)*swapLeft)=
      ∑ p : (L×R)×(L×R),(M ⊗ₖ M) p (swapLeftPoint p) := by
    simp [Matrix.trace,Matrix.mul_apply,swapLeft,mul_ite]
  rw [ht]
  simp only [Matrix.trace,Matrix.diag_apply,partialTraceRight,Matrix.mul_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type,swapLeftPoint,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  calc
    (∑ k : L,∑ s : R,∑ r : R,M (l,r) (k,r)*M (k,s) (l,s))=
        ∑ k : L,∑ r : R,∑ s : R,M (l,r) (k,r)*M (k,s) (l,s) := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The empty-region two-copy readout is exactly the squared ordinary trace. -/
theorem trace_two_copy (M : CMatrix L L) : Matrix.trace (M ⊗ₖ M)=(Matrix.trace M)^2 := by
  rw [Matrix.trace_kronecker,pow_two]
end SixBirdsQGGR.Replica.NativeMoments
