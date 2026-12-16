import SixBirdsQGGR.Replica.Moments.Ports

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.Replica.NativeMoments
universe u
variable {B : Type*} [Fintype B] [DecidableEq B]
variable {β : B→Type u} [∀ b,Fintype (β b)] [∀ b,DecidableEq (β b)]

abbrev Boundary (β : B→Type u) := (b : B)→β b
abbrev RegionIndex (A : Finset B) (β : B→Type u) := (b : A)→β b.val
abbrev ComplementIndex (A : Finset B) (β : B→Type u) := (b : {b : B // b∉A})→β b.val

def splitBoundary (A : Finset B) : Boundary β ≃ RegionIndex A β×ComplementIndex A β where
  toFun x := (fun b => x b.val,fun b => x b.val)
  invFun p := fun b => if hb : b∈A then p.1 ⟨b,hb⟩ else p.2 ⟨b,hb⟩
  left_inv x := by funext b; dsimp; split_ifs <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext b; simp [b.property]
    · funext b; simp [b.property]

def mix (A : Finset B) (x y : Boundary β) : Boundary β := fun b => if b∈A then x b else y b

def regional (A : Finset B) (M : CMatrix (Boundary β) (Boundary β)) :
    CMatrix (RegionIndex A β) (RegionIndex A β) :=
  partialTraceRight (M.submatrix (splitBoundary A).symm (splitBoundary A).symm)

def numerator (A : Finset B) (M : CMatrix (Boundary β) (Boundary β)) : ℂ :=
  Matrix.trace (regional A M*regional A M)
def denominator (M : CMatrix (Boundary β) (Boundary β)) : ℂ := (Matrix.trace M)^2

theorem trace_swapLeft {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (M : CMatrix (L×R) (L×R)) :
    Matrix.trace ((M ⊗ₖ M)*swapLeft)=∑ p : (L×R)×(L×R),
      M p.1 (swapLeftPoint p).1*M p.2 (swapLeftPoint p).2 := by
  simp [Matrix.trace,Matrix.mul_apply,swapLeft,mul_ite,Matrix.kronecker_apply]

theorem split_mix (A : Finset B) (x y : Boundary β) :
    (splitBoundary A).symm ((splitBoundary A y).1,(splitBoundary A x).2)=mix A y x := by
  funext b
  by_cases hb : b∈A <;> simp [splitBoundary,mix,hb]

/-- Actual regional partial-trace-square return to the two-copy swap readout,
for every complex matrix, retaining all output indices and zero raw states. -/
theorem numerator_entries (A : Finset B) (M : CMatrix (Boundary β) (Boundary β)) :
    numerator A M=∑ x : Boundary β,∑ y : Boundary β,M x (mix A y x)*M y (mix A x y) := by
  rw [numerator,regional,swap_trick,trace_swapLeft]
  let e := (splitBoundary (β := β) A).prodCongr (splitBoundary (β := β) A)
  have h := e.sum_comp (fun p =>
    (M.submatrix (splitBoundary A).symm (splitBoundary A).symm) p.1 (swapLeftPoint p).1*
    (M.submatrix (splitBoundary A).symm (splitBoundary A).symm) p.2 (swapLeftPoint p).2)
  rw [← h,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [e,Equiv.prodCongr_apply,Prod.map_apply,Matrix.submatrix_apply,swapLeftPoint,
    Equiv.symm_apply_apply,split_mix]

theorem empty_region_denominator (M : CMatrix (Boundary β) (Boundary β)) : numerator ∅ M=denominator M := by
  rw [numerator_entries]
  change (∑ x : Boundary β,∑ y : Boundary β,M x x*M y y)=(Matrix.trace M)^2
  simp only [Matrix.trace,Matrix.diag_apply,pow_two,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem regional_positive (A : Finset B) (M : CMatrix (Boundary β) (Boundary β)) (hM : M.PosSemidef) :
    (regional A M).PosSemidef := partialTraceRight_positive _ (hM.submatrix _)
end SixBirdsQGGR.Replica.NativeMoments
