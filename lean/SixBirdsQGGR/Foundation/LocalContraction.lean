import SixBirdsQGGR.Foundation.PartialTraceTransport

/-! Local matrix actions and exact reconstruction from both occupied physical
ranges. All carriers remain rectangular; no complement extension is assumed. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR
variable {I P Q L R : Type*} [Fintype I] [Fintype P] [Fintype Q] [Fintype L] [Fintype R]
  [DecidableEq I] [DecidableEq P] [DecidableEq Q] [DecidableEq L] [DecidableEq R]

theorem left_local_entry (X : CMatrix L P) (W : CMatrix (P × Q) I) (l : L) (q : Q) (i : I) :
    ((X ⊗ₖ (1 : CMatrix Q Q))*W) (l,q) i=∑ p, X l p*W (p,q) i := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Matrix.one_apply,ite_mul,mul_ite]

theorem right_local_entry (Y : CMatrix R Q) (W : CMatrix (P × Q) I) (p : P) (r : R) (i : I) :
    (((1 : CMatrix P P) ⊗ₖ Y)*W) (p,r) i=∑ q, Y r q*W (p,q) i := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Matrix.one_apply,ite_mul,mul_ite]

theorem product_contraction_left (U : CMatrix P L) (V : CMatrix Q R)
    (W : CMatrix (P × Q) I) :
    (Uᴴ ⊗ₖ Vᴴ)*W=((1 : CMatrix L L) ⊗ₖ Vᴴ)*((Uᴴ ⊗ₖ (1 : CMatrix Q Q))*W) := by
  rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem product_contraction_right (U : CMatrix P L) (V : CMatrix Q R)
    (W : CMatrix (P × Q) I) :
    (Uᴴ ⊗ₖ Vᴴ)*W=(Uᴴ ⊗ₖ (1 : CMatrix R R))*(((1 : CMatrix P P) ⊗ₖ Vᴴ)*W) := by
  rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem product_reconstruction (U : CMatrix P L) (V : CMatrix Q R)
    (W : CMatrix (P × Q) I)
    (hL : ((U*Uᴴ) ⊗ₖ (1 : CMatrix Q Q))*W=W)
    (hR : ((1 : CMatrix P P) ⊗ₖ (V*Vᴴ))*W=W) :
    W=(U ⊗ₖ V)*((Uᴴ ⊗ₖ Vᴴ)*W) := by
  calc
    W = ((1 : CMatrix P P) ⊗ₖ (V*Vᴴ))*W := hR.symm
    _ = ((1 : CMatrix P P) ⊗ₖ (V*Vᴴ))*(((U*Uᴴ) ⊗ₖ (1 : CMatrix Q Q))*W) := by rw [hL]
    _ = ((U*Uᴴ) ⊗ₖ (V*Vᴴ))*W := by
      rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    _ = _ := by rw [Matrix.mul_kronecker_mul,Matrix.mul_assoc]

theorem product_compression_isometry (U : CMatrix P L) (V : CMatrix Q R)
    (hU : IsEncoding U) (hV : IsEncoding V) (W : CMatrix (P × Q) I) (hW : IsEncoding W)
    (he : W=(U ⊗ₖ V)*((Uᴴ ⊗ₖ Vᴴ)*W)) : IsEncoding ((Uᴴ ⊗ₖ Vᴴ)*W) := by
  have hp := local_product_isometry U V hU hV
  let C := (Uᴴ ⊗ₖ Vᴴ)*W
  have heq := congrArg (fun Z : CMatrix (P × Q) I => Zᴴ*Z) he
  dsimp only at heq
  have hs : ((U ⊗ₖ V)*C)ᴴ*((U ⊗ₖ V)*C)=Cᴴ*C := by
    calc
      _ = Cᴴ*((U ⊗ₖ V)ᴴ*(U ⊗ₖ V))*C := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hp,Matrix.mul_one]
  change Cᴴ*C=1
  rw [← hs,← heq]
  exact hW

end SixBirdsQGGR
