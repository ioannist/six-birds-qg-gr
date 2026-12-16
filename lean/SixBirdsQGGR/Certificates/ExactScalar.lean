import SixBirdsQGGR.Parsing.RationalText
import Mathlib.Analysis.Complex.Basic

/-! The exact ordered coefficient carrier used by certificates.py:
`(1, sqrt(2), i, i*sqrt(2))` over Q.  Coordinates are data, not assumed
isometry/recovery equations.  Complex interpretation is a separate return. -/
namespace SixBirdsQGGR.Certificate

structure ExactScalar where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq, Repr

namespace ExactScalar

def zero : ExactScalar := ⟨0,0,0,0⟩
def one : ExactScalar := ⟨1,0,0,0⟩
def add (x y : ExactScalar) : ExactScalar := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def neg (x : ExactScalar) : ExactScalar := ⟨-x.a,-x.b,-x.c,-x.d⟩
def conj (x : ExactScalar) : ExactScalar := ⟨x.a,x.b,-x.c,-x.d⟩

def mul (x y : ExactScalar) : ExactScalar :=
  ⟨x.a*y.a+2*x.b*y.b-x.c*y.c-2*x.d*y.d,
   x.a*y.b+x.b*y.a-x.c*y.d-x.d*y.c,
   x.a*y.c+2*x.b*y.d+x.c*y.a+2*x.d*y.b,
   x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩

noncomputable def value (x : ExactScalar) : ℂ :=
  (x.a:ℂ)+(x.b:ℂ)*(Real.sqrt 2:ℂ)+Complex.I*((x.c:ℂ)+(x.d:ℂ)*(Real.sqrt 2:ℂ))

@[simp] theorem value_zero : zero.value=0 := by simp [value,zero]
@[simp] theorem value_one : one.value=1 := by simp [value,one]

theorem value_add (x y : ExactScalar) : (add x y).value=x.value+y.value := by
  simp only [value,add,Rat.cast_add]
  ring

theorem value_neg (x : ExactScalar) : (neg x).value= -x.value := by
  simp only [value,neg,Rat.cast_neg]
  ring

theorem value_conj (x : ExactScalar) : (conj x).value=star x.value := by
  simp [value,conj]
  ring

theorem value_mul (x y : ExactScalar) : (mul x y).value=x.value*y.value := by
  have hs : (Real.sqrt 2 : ℂ)^2=2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  simp only [value,mul,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
  ring_nf
  simp only [Complex.I_sq,hs]
  ring

end ExactScalar
end SixBirdsQGGR.Certificate
