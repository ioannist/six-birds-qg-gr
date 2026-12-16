import SixBirdsQGGR.Process.LocalFrame

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.LocalFrame
set_option maxHeartbeats 0
 theorem dual_hermitian (r : Setting) : (dual r).IsHermitian := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases r <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [dual, coordinate, edgeLo, edgeHi, Matrix.conjTranspose_apply] <;> ring

/-- Expand the finite setting sum once; closed indices avoid repeated
successor-function expansion in every matrix-unit case. -/
theorem sum_sixteen (f : Setting → ℂ) :
    (∑ r : Setting, f r) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (0)))))))))))))))) = _
  ring

/-- Full complex matrix-unit return; this also certifies all imaginary directions. -/
theorem contraction (i j k l : Local) :
    (∑ r : Setting, projector r i j * dual r l k) =
      if i=k ∧ j=l then 1 else 0 := by
  rw [sum_sixteen]
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  rcases k with ⟨e,f⟩
  rcases l with ⟨g,h⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases e <;> fin_cases f <;> fin_cases g <;> fin_cases h <;>
    norm_num [projector, weight, vector, dual, coordinate, edgeLo, edgeHi,
      Matrix.vecMulVec, Complex.ext_iff]


end SixBirdsQGGR.Process.LocalFrame
