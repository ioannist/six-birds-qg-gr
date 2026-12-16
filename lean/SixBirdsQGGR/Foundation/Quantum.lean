import Mathlib

/-! Finite complex states and channels. Trace is the ordinary matrix trace. -/

noncomputable section
open scoped BigOperators ComplexOrder

namespace SixBirdsQGGR

abbrev CMatrix (ι κ : Type*) := Matrix ι κ ℂ

/-- Trace-one positive matrices, with no normalized-trace convention. -/
structure Density (ι : Type*) [Fintype ι] where
  matrix : CMatrix ι ι
  positive : matrix.PosSemidef
  trace_one : Matrix.trace matrix = 1

/-- A finite encoding isometry, allowing a larger physical codomain. -/
def IsEncoding {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (V : CMatrix κ ι) : Prop := V.conjTranspose * V = 1

/-- The operator-sum map associated with a finite family of rectangular Kraus operators. -/
def krausMap {ι κ α : Type*} [Fintype ι] [Fintype α]
    (K : α → CMatrix κ ι) (A : CMatrix ι ι) : CMatrix κ κ :=
  ∑ a, K a * A * (K a).conjTranspose

theorem krausMap_positive {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    (K : α → CMatrix κ ι) (A : CMatrix ι ι) (hA : A.PosSemidef) :
    (krausMap K A).PosSemidef := by
  exact Matrix.posSemidef_sum _ (fun a _ => hA.mul_mul_conjTranspose_same (K a))

theorem trace_krausMap {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] (K : α → CMatrix κ ι)
    (hK : ∑ a, (K a).conjTranspose * K a = 1) (A : CMatrix ι ι) :
    Matrix.trace (krausMap K A) = Matrix.trace A := by
  calc
    Matrix.trace (krausMap K A) = ∑ a, Matrix.trace ((K a).conjTranspose * K a * A) := by
      simp only [krausMap, Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact Matrix.trace_mul_cycle (K a) A (K a).conjTranspose
    _ = Matrix.trace ((∑ a, (K a).conjTranspose * K a) * A) := by
      rw [Finset.sum_mul, Matrix.trace_sum]
    _ = Matrix.trace A := by rw [hK, Matrix.one_mul]

theorem encoding_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (V : CMatrix κ ι) (hV : IsEncoding V) (A : CMatrix ι ι) :
    Matrix.trace (V * A * V.conjTranspose) = Matrix.trace A := by
  rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul]

/-- Compression is the adjoint of encoding for the ordinary trace pairing.
No positivity, Hermiticity, or normalization assumption is needed. -/
theorem trace_encoded_pairing {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : CMatrix κ ι) (A : CMatrix ι ι) (P : CMatrix κ κ) :
    Matrix.trace (P * (V * A * V.conjTranspose)) =
      Matrix.trace ((V.conjTranspose * P * V) * A) := by
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle (P * V) A V.conjTranspose

/-- Isometric encoding preserves positivity and the ordinary trace exactly. -/
def Density.encode {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (ρ : Density ι) (V : CMatrix κ ι) (hV : IsEncoding V) : Density κ where
  matrix := V * ρ.matrix * V.conjTranspose
  positive := ρ.positive.mul_mul_conjTranspose_same V
  trace_one := (encoding_trace V hV ρ.matrix).trans ρ.trace_one

end SixBirdsQGGR
