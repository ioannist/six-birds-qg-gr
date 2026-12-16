import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.Foundation.PartialTrace
import SixBirdsQGGR.Foundation.PositiveGramFactor
import SixBirdsQGGR.Foundation.KrausAmplification

/-! SOURCE CANDIDATE ONLY. Finite controlled dilation, its actual partial
trace, and a constructed diagonal-Kraus channel. Ordinary matrix trace;
system is the first product coordinate and discarded mediator is the second.
No Gram positivity, unit diagonal, complete positivity or Schur return is
supplied as data. This does not prove PPT, separability or Helstrom. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Mediation.ControlledSchur

universe u v w
variable {X : Type u} {M : Type v}
  [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M]

/-- Literal block-controlled operator, with every mediator matrix entry. -/
def controlled (U : X → CMatrix M M) : CMatrix (X × M) (X × M) :=
  fun i j => if i.1 = j.1 then U i.1 i.2 j.2 else 0

theorem controlled_mul (U V : X → CMatrix M M) :
    controlled U * controlled V = controlled (fun x => U x * V x) := by
  ext ⟨x,a⟩ ⟨y,b⟩
  by_cases h : x = y
  · subst y
    simp [controlled, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
  · simp [controlled, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, h]

theorem controlled_adjoint (U : X → CMatrix M M) :
    (controlled U)ᴴ = controlled (fun x => (U x)ᴴ) := by
  ext ⟨x,a⟩ ⟨y,b⟩
  by_cases h : x = y
  · subst y
    simp [controlled, Matrix.conjTranspose_apply]
  · simp [controlled, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem controlled_one : controlled (fun _ : X => (1 : CMatrix M M)) = 1 := by
  ext ⟨x,a⟩ ⟨y,b⟩
  simp [controlled, Matrix.one_apply, Prod.ext_iff, ite_and]

/-- The branch isometry equation is an operator input, not a channel claim. -/
theorem controlled_isometry (U : X → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) : IsEncoding (controlled U) := by
  change (controlled U)ᴴ * controlled U = 1
  rw [controlled_adjoint, controlled_mul]
  have h : (fun x => (U x)ᴴ * U x) = fun _ => (1 : CMatrix M M) := by
    funext x
    exact hU x
  rw [h, controlled_one]

/-- The ordinary trace convention fixes the order Uy-adjoint then Ux. -/
def gram (S : CMatrix M M) (U : X → CMatrix M M) : CMatrix X X :=
  fun x y => Matrix.trace (S * (U y)ᴴ * U x)

def schur (G : CMatrix X X) (A : CMatrix X X) : CMatrix X X :=
  fun x y => G x y * A x y

theorem trace_dressed_eq_gram (S : CMatrix M M) (U : X → CMatrix M M)
    (x y : X) : Matrix.trace (U x * S * (U y)ᴴ) = gram S U x y := by
  exact (Matrix.trace_mul_cycle S (U y)ᴴ (U x)).symm

/-- Arbitrary complex input A and environment S; no density restriction is
needed for the exact entry dictionary. -/
theorem controlled_conjugation_entry (U : X → CMatrix M M)
    (A : CMatrix X X) (S : CMatrix M M) (x y : X) (a b : M) :
    (controlled U * (A ⊗ₖ S) * (controlled U)ᴴ) (x,a) (y,b) =
      A x y * (U x * S * (U y)ᴴ) a b := by
  rw [controlled_adjoint]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  simp [controlled, Finset.sum_mul, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]

/-- The actual controlled dilation and ordinary partial trace equal Schur
action on EVERY matrix, including non-Hermitian off-diagonal matrix units. -/
theorem partial_trace_schur (U : X → CMatrix M M)
    (A : CMatrix X X) (S : CMatrix M M) :
    partialTraceRight (controlled U * (A ⊗ₖ S) * (controlled U)ᴴ) =
      schur (gram S U) A := by
  ext x y
  change (∑ a : M,
    (controlled U * (A ⊗ₖ S) * (controlled U)ᴴ) (x,a) (y,a)) = _
  simp_rw [controlled_conjugation_entry]
  rw [← Finset.mul_sum]
  change A x y * Matrix.trace (U x * S * (U y)ᴴ) = gram S U x y * A x y
  rw [trace_dressed_eq_gram]
  exact mul_comm _ _

theorem gram_diagonal (σ : Density M) (U : X → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (x : X) : gram σ.matrix U x x = 1 := by
  have hx : (U x)ᴴ * U x = 1 := hU x
  unfold gram
  rw [Matrix.mul_assoc, hx, Matrix.mul_one]
  exact σ.trace_one

/-- A concrete spectral-support factor of the ACTUAL mixed environment. -/
abbrev Support (σ : Density M) : Type v :=
  PositiveGramFactor.Support σ.matrix σ.positive

def stateFactor (σ : Density M) : CMatrix M (Support σ) :=
  (PositiveGramFactor.factor σ.matrix σ.positive)ᴴ

theorem stateFactor_return (σ : Density M) :
    stateFactor σ * (stateFactor σ)ᴴ = σ.matrix := by
  simpa only [stateFactor, Matrix.conjTranspose_conjTranspose] using
    PositiveGramFactor.factor_gram σ.matrix σ.positive

abbrev AmplitudeIndex (σ : Density M) : Type v := M × Support σ

/-- Row x consists of all output mediator entries of Ux times the actual
environment purification factor. Neither its Gram nor its norm is assumed. -/
def amplitudes (σ : Density M) (U : X → CMatrix M M) :
    CMatrix X (AmplitudeIndex σ) :=
  fun x k => (U x * stateFactor σ) k.1 k.2

theorem amplitudes_gram (σ : Density M) (U : X → CMatrix M M) :
    amplitudes σ U * (amplitudes σ U)ᴴ = gram σ.matrix U := by
  ext x y
  calc
    (amplitudes σ U * (amplitudes σ U)ᴴ) x y =
        Matrix.trace ((U x * stateFactor σ) * (U y * stateFactor σ)ᴴ) := by
      simp [amplitudes, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.trace, Fintype.sum_prod_type, mul_comm]
    _ = Matrix.trace (U x * (stateFactor σ * (stateFactor σ)ᴴ) * (U y)ᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Matrix.trace (U x * σ.matrix * (U y)ᴴ) := by rw [stateFactor_return]
    _ = gram σ.matrix U x y := trace_dressed_eq_gram σ.matrix U x y

theorem gram_positive (σ : Density M) (U : X → CMatrix M M) :
    (gram σ.matrix U).PosSemidef := by
  rw [← amplitudes_gram]
  exact Matrix.posSemidef_self_mul_conjTranspose (amplitudes σ U)

theorem gram_hermitian (σ : Density M) (U : X → CMatrix M M) :
    (gram σ.matrix U).IsHermitian := (gram_positive σ U).isHermitian

def diagonalKraus (σ : Density M) (U : X → CMatrix M M)
    (k : AmplitudeIndex σ) : CMatrix X X :=
  Matrix.diagonal (fun x => amplitudes σ U x k)

theorem diagonalKraus_complete (σ : Density M) (U : X → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) :
    ∑ k, (diagonalKraus σ U k)ᴴ * diagonalKraus σ U k = 1 := by
  have hd (x : X) : ∑ k : AmplitudeIndex σ,
      star (amplitudes σ U x k) * amplitudes σ U x k = 1 := by
    calc
      _ = (amplitudes σ U * (amplitudes σ U)ᴴ) x x := by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
      _ = gram σ.matrix U x x := by rw [amplitudes_gram]
      _ = 1 := gram_diagonal σ U hU x
  ext x y
  by_cases h : x = y
  · subst y
    simpa [diagonalKraus, Matrix.sum_apply, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.one_apply] using hd x
  · simp [diagonalKraus, Matrix.sum_apply, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.one_apply, h]

theorem diagonalKraus_schur (σ : Density M) (U : X → CMatrix M M)
    (A : CMatrix X X) : krausMap (diagonalKraus σ U) A = schur (gram σ.matrix U) A := by
  ext x y
  have hg : (∑ k : AmplitudeIndex σ,
      amplitudes σ U x k * star (amplitudes σ U y k)) = gram σ.matrix U x y := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrArg (fun H : CMatrix X X => H x y) (amplitudes_gram σ U)
  simp only [krausMap, Matrix.sum_apply, diagonalKraus, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul, schur]
  rw [← hg, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Pi.star_apply]
  ring

/-- Actual complete finite Kraus data, with completeness proved above. -/
def channel (σ : Density M) (U : X → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) : KrausChannel X :=
  KrausChannel.ofFamily (diagonalKraus σ U) (diagonalKraus_complete σ U hU)

theorem channel_on_all_matrices (σ : Density M) (U : X → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (A : CMatrix X X) :
    krausMap (channel σ U hU).operator A = schur (gram σ.matrix U) A := by
  rw [channel, KrausChannel.ofFamily_krausMap]
  exact diagonalKraus_schur σ U A

theorem schur_trace_preserving (σ : Density M) (U : X → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (A : CMatrix X X) :
    Matrix.trace (schur (gram σ.matrix U) A) = Matrix.trace A := by
  rw [← diagonalKraus_schur σ U A]
  exact trace_krausMap _ (diagonalKraus_complete σ U hU) A

/-- Complete positivity is over EVERY finite ancillary carrier. -/
theorem schur_completely_positive {K : Type w} [Fintype K] [DecidableEq K]
    (σ : Density M) (U : X → CMatrix M M)
    (B : CMatrix (X × K) (X × K)) (hB : B.PosSemidef) :
    (matrixAmplification (schur (gram σ.matrix U)) B).PosSemidef := by
  have hf : schur (gram σ.matrix U) = krausMap (diagonalKraus σ U) := by
    funext A
    exact (diagonalKraus_schur σ U A).symm
  rw [hf]
  exact matrixAmplification_kraus_positive (diagonalKraus σ U) B hB

/-- Native physical dilation: tensor the actual mixed mediator, encode with
the constructed controlled isometry, and discard precisely the right factor. -/
def dilationDensity (σ : Density M) (U : X → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (ρ : Density X) : Density X :=
  ((ρ.tensor σ).encode (controlled U) (controlled_isometry U hU)).marginalRight

theorem channel_density_matrix (σ : Density M) (U : X → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (ρ : Density X) :
    ((channel σ U hU).apply ρ).matrix = (dilationDensity σ U hU ρ).matrix := by
  change krausMap (channel σ U hU).operator ρ.matrix =
    partialTraceRight (controlled U * (ρ.matrix ⊗ₖ σ.matrix) * (controlled U)ᴴ)
  rw [channel_on_all_matrices]
  exact (partial_trace_schur U ρ.matrix σ.matrix).symm

/-- Phase convention, before any unit-modulus assumption: the factor is
zx times conjugate zy, rather than its conjugate or transposed order. -/
def phased (z : X → ℂ) (U : X → CMatrix M M) : X → CMatrix M M :=
  fun x => z x • U x

theorem gram_phased (S : CMatrix M M) (z : X → ℂ) (U : X → CMatrix M M)
    (x y : X) : gram S (phased z U) x y = z x * star (z y) * gram S U x y := by
  simp only [gram, phased, Matrix.conjTranspose_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem phased_isometry (z : X → ℂ) (U : X → CMatrix M M)
    (hz : ∀ x, star (z x) * z x = 1) (hU : ∀ x, IsEncoding (U x)) :
    ∀ x, IsEncoding (phased z U x) := by
  intro x
  change (z x • U x)ᴴ * (z x • U x) = 1
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hx : (U x)ᴴ * U x = 1 := hU x
  rw [hx, hz x, one_smul]

/-- Two genuinely heterogeneous finite fragments, with the actual tensor
state/operator dictionary. An arbitrary indexed fragment-family return is
separate from this binary identity. -/
theorem gram_tensor {N : Type w} [Fintype N] [DecidableEq N]
    (S : CMatrix M M) (T : CMatrix N N)
    (U : X → CMatrix M M) (V : X → CMatrix N N) (x y : X) :
    gram (S ⊗ₖ T) (fun k => U k ⊗ₖ V k) x y = gram S U x y * gram T V x y := by
  simp only [gram, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

theorem tensor_isometry {N : Type w} [Fintype N] [DecidableEq N]
    (U : X → CMatrix M M) (V : X → CMatrix N N)
    (hU : ∀ x, IsEncoding (U x)) (hV : ∀ x, IsEncoding (V x)) :
    ∀ x, IsEncoding (U x ⊗ₖ V x) := by
  intro x
  have hu : (U x)ᴴ * U x = 1 := hU x
  have hv : (V x)ᴴ * V x = 1 := hV x
  change (U x ⊗ₖ V x)ᴴ * (U x ⊗ₖ V x) = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hu, hv,
    Matrix.one_kronecker_one]

/-- Reject dropping the mediator trace normalization. -/
theorem gram_zero_environment (U : X → CMatrix M M) : gram 0 U = 0 := by
  ext x y
  simp [gram]

theorem density_matrix_not_zero (σ : Density M) : σ.matrix ≠ 0 := by
  intro h
  have ht := σ.trace_one
  rw [h, Matrix.trace_zero] at ht
  exact zero_ne_one ht

/-- Reject dropping the branch-isometry premise: zero branches give zero
Schur output even for an actual trace-one input density. -/
theorem zero_branch_loses_trace (σ : Density M) (ρ : Density X) :
    Matrix.trace (schur (gram σ.matrix (fun _ => 0)) ρ.matrix) ≠ Matrix.trace ρ.matrix := by
  have hg : gram σ.matrix (fun _ : X => (0 : CMatrix M M)) = 0 := by
    ext x y
    simp [gram]
  have hs : schur (0 : CMatrix X X) ρ.matrix = 0 := by
    ext x y
    simp [schur]
  rw [hg, hs, Matrix.trace_zero, ρ.trace_one]
  exact zero_ne_one

end SixBirdsQGGR.Mediation.ControlledSchur
