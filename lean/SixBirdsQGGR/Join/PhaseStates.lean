import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.Foundation.BasisEncoding
import SixBirdsQGGR.Foundation.Pinching
import SixBirdsQGGR.Codes.Code8

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.PhaseStates

def vector (r u : ℂ) : Fin 2 → ℂ := ![r, u*r]
def phaseMatrix (u : ℂ) : CMatrix (Fin 2) (Fin 2) := !![1/2, star u/2; u/2, 1/2]

theorem vector_normalized (r u : ℂ) (hr : star r*r = (1/2 : ℂ))
    (hu : star u*u = 1) : ∑ a, vector r u a * star (vector r u a) = 1 := by
  have hr' : (starRingEnd ℂ) r*r = (1/2 : ℂ) := hr
  have hu' : (starRingEnd ℂ) u*u = 1 := hu
  norm_num [vector, Fin.sum_univ_succ]
  linear_combination 2*hr' + ((starRingEnd ℂ) r*r)*hu'

theorem vector_outer (r u : ℂ) (hr : star r*r = (1/2 : ℂ))
    (hu : star u*u = 1) :
    Matrix.vecMulVec (vector r u) (star (vector r u)) = phaseMatrix u := by
  have hr' : (starRingEnd ℂ) r*r = (1/2 : ℂ) := hr
  have hu' : (starRingEnd ℂ) u*u = 1 := hu
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [vector, phaseMatrix, Matrix.vecMulVec] <;>
    first
    | linear_combination hr'
    | linear_combination ((starRingEnd ℂ) u)*hr'
    | linear_combination u*hr'
    | linear_combination ((starRingEnd ℂ) u*u)*hr' + (1/2 : ℂ)*hu'

def qubit (u : ℂ) (hu : star u*u = 1) : Density (Fin 2) :=
  Density.pure (vector Code8.edgeCoefficient u)
    (vector_normalized _ _ Code8.edgeCoefficient_norm hu)

theorem qubit_matrix (u : ℂ) (hu : star u*u = 1) :
    (qubit u hu).matrix = phaseMatrix u := vector_outer _ _ Code8.edgeCoefficient_norm hu

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]

def indices (i j : ι) : Fin 2 → ι := ![i, j]

theorem indices_injective (i j : ι) (hij : i ≠ j) : Function.Injective (indices i j) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [indices, Ne.symm hij]

def embedding (i j : ι) : CMatrix ι (Fin 2) := basisEncoding (indices i j)

theorem embedding_isometry (i j : ι) (hij : i ≠ j) : IsEncoding (embedding i j) :=
  basisEncoding_isometry _ (indices_injective i j hij)

def state (i j : ι) (hij : i ≠ j) (u : ℂ) (hu : star u*u = 1) : Density ι :=
  (qubit u hu).encode (embedding i j) (embedding_isometry i j hij)

theorem state_matrix (i j : ι) (hij : i ≠ j) (u : ℂ) (hu : star u*u = 1) :
    (state i j hij u hu).matrix =
      embedding i j * phaseMatrix u * (embedding i j).conjTranspose := by
  change embedding i j * (qubit u hu).matrix * _ = _
  rw [qubit_matrix]

theorem embedding_entry (i j p q : ι) (A : CMatrix (Fin 2) (Fin 2)) :
    (embedding i j * A * (embedding i j).conjTranspose) p q =
      (if p=i ∧ q=i then A 0 0 else 0) + (if p=i ∧ q=j then A 0 1 else 0) +
      (if p=j ∧ q=i then A 1 0 else 0) + (if p=j ∧ q=j then A 1 1 else 0) := by
  by_cases hpi : p=i <;> by_cases hpj : p=j <;>
    by_cases hqi : q=i <;> by_cases hqj : q=j <;>
    simp_all [embedding, basisEncoding, indices, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ] <;> ring

theorem pinched_phaseMatrix (labels : ι → X) (i j : ι) (hl : labels i ≠ labels j) (u v : ℂ) :
    pinching labels (embedding i j * phaseMatrix u * (embedding i j).conjTranspose) =
      pinching labels (embedding i j * phaseMatrix v * (embedding i j).conjTranspose) := by
  ext p q
  change (if labels p=labels q then _ else 0) = (if labels p=labels q then _ else 0)
  rw [embedding_entry, embedding_entry]
  by_cases hpi : p=i <;> by_cases hpj : p=j <;>
    by_cases hqi : q=i <;> by_cases hqj : q=j <;>
    simp_all [phaseMatrix, Ne.symm hl]

theorem pinched_states (labels : ι → X) (i j : ι) (hl : labels i ≠ labels j)
    (hij : i ≠ j) (u v : ℂ) (hu : star u*u = 1) (hv : star v*v = 1) :
    pinching labels (state i j hij u hu).matrix = pinching labels (state i j hij v hv).matrix := by
  rw [state_matrix, state_matrix]
  exact pinched_phaseMatrix labels i j hl u v

theorem trace_expectation (i j : ι) (hij : i ≠ j) (u : ℂ) (hu : star u*u = 1)
    (H : CMatrix ι ι) :
    Matrix.trace ((state i j hij u hu).matrix * H) =
      (H i i + H j j + star u * H j i + u * H i j)/2 := by
  rw [state_matrix, Matrix.trace_mul_comm, trace_encoded_pairing]
  change Matrix.trace (((basisEncoding (indices i j)).conjTranspose * H *
    basisEncoding (indices i j)) * phaseMatrix u) = _
  rw [basisEncoding_compression]
  norm_num [Matrix.trace, Matrix.mul_apply, Matrix.submatrix_apply, indices, phaseMatrix,
    Fin.sum_univ_succ]
  ring

end SixBirdsQGGR.PhaseStates
