import SixBirdsQGGR.Foundation.Heisenberg

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR

/-- Finite Kraus data with its actual trace-preservation equation. Complete positivity
is a consequence of the operator-sum construction, not an additional assumed field. -/
structure KrausChannel (ι : Type*) [Fintype ι] [DecidableEq ι] where
  count : ℕ
  operator : Fin count → CMatrix ι ι
  complete : ∑ a, (operator a).conjTranspose * operator a = 1

namespace KrausChannel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An isometric square matrix supplies a one-Kraus physical channel. -/
def ofIsometry (V : CMatrix ι ι) (hV : IsEncoding V) : KrausChannel ι where
  count := 1
  operator := fun _ => V
  complete := by simpa using hV

def apply (C : KrausChannel ι) (ρ : Density ι) : Density ι where
  matrix := krausMap C.operator ρ.matrix
  positive := krausMap_positive C.operator ρ.matrix ρ.positive
  trace_one := (trace_krausMap C.operator C.complete ρ.matrix).trans ρ.trace_one

def onHS (C : KrausChannel ι) : HS.HermitianSpace ι →L[ℝ] HS.HermitianSpace ι :=
  HS.kraus C.operator

@[simp] theorem onHS_ofIsometry (V : CMatrix ι ι) (hV : IsEncoding V)
    (A : HS.HermitianSpace ι) :
    HS.toMatrix ((ofIsometry V hV).onHS A) = V * HS.toMatrix A * V.conjTranspose := by
  simp [onHS, ofIsometry, HS.toMatrix_kraus, krausMap]

theorem onHS_trace (C : KrausChannel ι) (v : HS.HermitianSpace ι) :
    HS.realTrace ι (C.onHS v) = HS.realTrace ι v :=
  HS.kraus_trace_preserving C.operator C.complete v

theorem heisenberg_formula (C : KrausChannel ι) :
    C.onHS.adjoint = HS.kraus (fun a => (C.operator a).conjTranspose) :=
  HS.kraus_adjoint C.operator

end KrausChannel
end SixBirdsQGGR
