import SixBirdsQGGR.Process.Chronological.Readout

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Chronological
variable {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]

/-- A quantum environment row readout, chosen from descriptors only. -/
def readFunctional (w:R→ℂ) : CMatrix D (EnvSpace D R) :=
 ∑r,w r • readEnvironment (some r)

def conditionalOperator (K:R→CMatrix D D) (w:R→ℂ) : CMatrix D D := ∑r,w r • K r

theorem functional_write (K:R→CMatrix D D) (w:R→ℂ) :
 readFunctional w * write K=conditionalOperator K w := by
 simp only [readFunctional,Matrix.sum_mul,Matrix.smul_mul,read_written,conditionalOperator]

def functionalPath (K:R→CMatrix D D) (L:CMatrix D D)
 (w:R→ℂ) (t:Unit⊕StageSpace D R) : CMatrix (D×Qubit) (D×Qubit) :=
 controlled (readFunctional w) (readFunctional w) *
  (secondOperators K t * bob (R:=R) L * first K)

theorem functional_primary (K:R→CMatrix D D) (L:CMatrix D D) (w:R→ℂ) :
 functionalPath K L w (.inl ()) =
 controlled (L*conditionalOperator K w) (conditionalOperator K w*L) := by
 rw [functionalPath,secondOperators,primary_composite,controlled_mul,functional_write,functional_write]
 congr 1
 · simp only [conditionalOperator,Matrix.mul_sum,Matrix.mul_smul]
 · simp only [conditionalOperator,Matrix.sum_mul,Matrix.smul_mul]

theorem functional_filler (K:R→CMatrix D D) (L:CMatrix D D) (w:R→ℂ) (z:StageSpace D R) :
 functionalPath K L w (.inr z)=0 := by
 rw [functionalPath,secondOperators,filler_unreachable,Matrix.mul_zero]

end SixBirdsQGGR.Process.Chronological
