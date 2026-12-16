import SixBirdsQGGR.Process.LocalFrameContract
import SixBirdsQGGR.Process.ReplacementPairing

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.ProductFrame
open LocalFrame
set_option maxHeartbeats 0
abbrev Settings := Setting × Setting × Setting

def atA (i : Wire) : Local := (i.1,i.2.1)
def atB (i : Wire) : Local := (i.2.2.1,i.2.2.2.1)

def test (M N E : Choi) : CMatrix Wire Wire :=
  (labTest M N ⊗ₖ E).submatrix splitWire splitWire

 theorem test_apply (M N E : Choi) (i j : Wire) :
    test M N E i j = M (atA i) (atA j) * N (atB i) (atB j) * E (finalIndex i) (finalIndex j) := rfl

 theorem wire_eq_iff (i k : Wire) : i=k ↔
    atA i=atA k ∧ atB i=atB k ∧ finalIndex i=finalIndex k := by
  rcases i with ⟨a,b,c,d,e,f⟩
  rcases k with ⟨g,h,j,l,m,n⟩
  simp only [atA, atB, finalIndex, Prod.mk.injEq]
  tauto

 theorem born_return (M N E : Choi) (W : CMatrix Wire Wire) :
    bornFinal M N E W = Matrix.trace (test M N E * W) := by
  simpa only [test, Matrix.submatrix_submatrix, Function.comp_def,
    Equiv.apply_symm_apply, Matrix.submatrix_id_id] using
    trace_relabel_pair splitWire.symm (test M N E) W

 def primal (r : Settings) := test (projector r.1) (projector r.2.1) (projector r.2.2)
 def dualProduct (r : Settings) := test (dual r.1) (dual r.2.1) (dual r.2.2)
 def coefficient (H : CMatrix Wire Wire) (r : Settings) : ℂ := Matrix.trace (dualProduct r * H)

 theorem product_contraction (i j k l : Wire) :
    (∑ r : Settings, primal r i j * dualProduct r l k) =
      if i=k ∧ j=l then 1 else 0 := by
  simp only [primal,dualProduct,test_apply,Fintype.sum_prod_type]
  calc
    _ = (∑ r : Setting, projector r (atA i) (atA j) * dual r (atA l) (atA k)) *
        (∑ r : Setting, projector r (atB i) (atB j) * dual r (atB l) (atB k)) *
        (∑ r : Setting, projector r (finalIndex i) (finalIndex j) * dual r (finalIndex l) (finalIndex k)) := by
      calc
        _ = ∑ r : Setting, ∑ s : Setting, ∑ t : Setting,
            (projector r (atA i) (atA j) * dual r (atA l) (atA k)) *
            (projector s (atB i) (atB j) * dual s (atB l) (atB k)) *
            (projector t (finalIndex i) (finalIndex j) * dual t (finalIndex l) (finalIndex k)) := by
          apply Finset.sum_congr rfl
          intro r _
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro t _
          ring
        _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
      rw [contraction,contraction,contraction]
      have he : ((finalIndex i=finalIndex k ∧ finalIndex j=finalIndex l) ∧
          ((atB i=atB k ∧ atB j=atB l) ∧
            (atA i=atA k ∧ atA j=atA l))) ↔ (i=k ∧ j=l) := by
        rw [wire_eq_iff i k,wire_eq_iff j l]
        tauto
      simp only [mul_ite,mul_zero,mul_one]
      simp only [← ite_and]
      simp only [he]

/-- Exact expansion of every complex matrix; no numerical or Hermitian surrogate. -/
 theorem expansion (H : CMatrix Wire Wire) : (∑ r : Settings, coefficient H r • primal r) = H := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coefficient,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Finset.sum_mul]
  calc
    _ = ∑ a : Wire, ∑ b : Wire, (∑ r : Settings, primal r i j * dualProduct r a b) * H b a := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = H i j := by simp [product_contraction, ite_and]

 theorem statistic_return (H W : CMatrix Wire Wire) :
    (∑ r : Settings, coefficient H r * bornFinal (projector r.1) (projector r.2.1) (projector r.2.2) W) =
      Matrix.trace (H*W) := by
  conv_rhs => rw [← expansion H]
  rw [Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.smul_mul, Matrix.trace_smul, born_return]
  rfl

 theorem dualProduct_hermitian (r : Settings) : (dualProduct r).IsHermitian := by
  ext i j
  have ha : star (dual r.1 (atA j) (atA i)) = dual r.1 (atA i) (atA j) :=
    congrArg (fun Q : Choi => Q (atA i) (atA j)) (dual_hermitian r.1).eq
  have hb : star (dual r.2.1 (atB j) (atB i)) = dual r.2.1 (atB i) (atB j) :=
    congrArg (fun Q : Choi => Q (atB i) (atB j)) (dual_hermitian r.2.1).eq
  have hf : star (dual r.2.2 (finalIndex j) (finalIndex i)) =
      dual r.2.2 (finalIndex i) (finalIndex j) :=
    congrArg (fun Q : Choi => Q (finalIndex i) (finalIndex j)) (dual_hermitian r.2.2).eq
  simp only [Matrix.conjTranspose_apply, dualProduct, test_apply, star_mul, ha, hb, hf]
  ring

 theorem coefficient_im_zero (H : CMatrix Wire Wire) (hH : H.IsHermitian) (r : Settings) :
    (coefficient H r).im = 0 := by
  have he : star (coefficient H r) = coefficient H r := by
    rw [coefficient,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
      hH.eq,(dualProduct_hermitian r).eq,Matrix.trace_mul_comm]
  have hi := congrArg Complex.im he
  simp only [Complex.star_def,Complex.conj_im] at hi
  linarith

 theorem coefficient_real (H : CMatrix Wire Wire) (hH : H.IsHermitian) (r : Settings) :
    ((coefficient H r).re : ℂ) = coefficient H r := by
  apply Complex.ext
  · simp
  · simp [coefficient_im_zero H hH r]

end SixBirdsQGGR.Process.ProductFrame
