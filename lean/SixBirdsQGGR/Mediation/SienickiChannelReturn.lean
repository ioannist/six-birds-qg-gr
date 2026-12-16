import SixBirdsQGGR.Mediation.HermitianGPTSeparability
import SixBirdsQGGR.Mediation.NativeClassicalWire

/-! P6248 SOURCE ONLY. The literal finite complex-matrix channel of
Sienicki & Sienicki, arXiv:2511.20717, section 4 equation (3).
No AH Hamiltonian, approximation, cancellation or physical attribution is
inferred. The local-unitary premise is supplied, not derived from AH.
ROOT alone runs the strict compiler and axiom checks. -/

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Mediation.SienickiChannelReturn
open HermitianGPTSeparability

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B]

/-- Exactly the source's finite sum, on the original complex AB matrix.
The matrices and probability law are arbitrary primitive data. -/
def eq3 (p : C → ℝ) (UA : C → CMatrix A A) (UB : C → CMatrix B B)
    (R : CMatrix (A × B) (A × B)) : CMatrix (A × B) (A × B) :=
  ∑ c, p c • ((UA c ⊗ₖ UB c) * R * (UA c ⊗ₖ UB c)ᴴ)

theorem eq3_positive (p : C → ℝ) (UA : C → CMatrix A A) (UB : C → CMatrix B B)
    (hp : ∀ c, 0 ≤ p c) (R : CMatrix (A × B) (A × B)) (hR : R.PosSemidef) :
    (eq3 p UA UB R).PosSemidef := by
  exact Matrix.posSemidef_sum _ (fun c _ =>
    (hR.mul_mul_conjTranspose_same (UA c ⊗ₖ UB c)).smul (hp c))

/-- IsEncoding is U†U=I; square local unitaries in the source satisfy it.
No nonempty or invertible-density premise is used. -/
theorem eq3_trace (p : C → ℝ) (UA : C → CMatrix A A) (UB : C → CMatrix B B)
    (hpsum : ∑ c, p c = 1) (hUA : ∀ c, IsEncoding (UA c))
    (hUB : ∀ c, IsEncoding (UB c)) (R : CMatrix (A × B) (A × B)) :
    Matrix.trace (eq3 p UA UB R) = Matrix.trace R := by
  classical
  have ht (c : C) : Matrix.trace ((UA c ⊗ₖ UB c) * R * (UA c ⊗ₖ UB c)ᴴ) =
      Matrix.trace R :=
    encoding_trace _ (ControlledSchur.tensor_isometry UA UB hUA hUB c) R
  unfold eq3
  rw [Matrix.trace_sum]
  simp (config := {congrConsts := false}) only [Matrix.trace_smul, ht]
  rw [← Finset.sum_smul, hpsum, one_smul]

/-- A density is constructed from the actual channel formula: positivity and
ordinary trace one are proved, rather than assumed as output fields. -/
def output (p : C → ℝ) (UA : C → CMatrix A A) (UB : C → CMatrix B B)
    (hp : ∀ c, 0 ≤ p c) (hpsum : ∑ c, p c = 1)
    (hUA : ∀ c, IsEncoding (UA c)) (hUB : ∀ c, IsEncoding (UB c))
    (ρ : Density (A × B)) : Density (A × B) where
  matrix := eq3 p UA UB ρ.matrix
  positive := eq3_positive p UA UB hp ρ.matrix ρ.positive
  trace_one := (eq3_trace p UA UB hpsum hUA hUB ρ.matrix).trans ρ.trace_one

/-- Explicit retained classical register, with branch c carrying p(c)U(c)RU(c)†.
There is no off-diagonal label coherence. -/
def retained (p : C → ℝ) (UA : C → CMatrix A A) (UB : C → CMatrix B B)
    (R : CMatrix (A × B) (A × B)) :
    CMatrix ((A × B) × C) ((A × B) × C) := by
  classical
  exact NativeClassicalWire.embedMatrix
    (fun c => p c • ((UA c ⊗ₖ UB c) * R * (UA c ⊗ₖ UB c)ᴴ))

/-- The primitive block register's ACTUAL partial trace is exactly Eq. (3).
This is an equality of full matrices, not a selected scalar readout. -/
theorem discard_retained_eq3 (p : C → ℝ) (UA : C → CMatrix A A)
    (UB : C → CMatrix B B) (R : CMatrix (A × B) (A × B)) :
    partialTraceRight (retained p UA UB R) = eq3 p UA UB R := by
  classical
  exact NativeClassicalWire.partialTraceRight_embedMatrix _

/-- The source formula expanded over the actual arbitrary finite mixed-density
input witness. The SAME c acts on both sides; c is not sampled independently. -/
theorem eq3_product_sum (p : C → ℝ) (UA : C → CMatrix A A)
    (UB : C → CMatrix B B) (hUA : ∀ c, IsEncoding (UA c))
    (hUB : ∀ c, IsEncoding (UB c)) (n : ℕ) (q : Fin n → ℝ)
    (α : Fin n → Density A) (β : Fin n → Density B) :
    eq3 p UA UB (∑ i, q i • ((α i).matrix ⊗ₖ (β i).matrix)) =
      ∑ ci : C × Fin n, (p ci.1 * q ci.2) •
        (((α ci.2).encode (UA ci.1) (hUA ci.1)).matrix ⊗ₖ
          ((β ci.2).encode (UB ci.1) (hUB ci.1)).matrix) := by
  unfold eq3
  simp (config := {congrConsts := false}) only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.smul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, smul_smul]
  rfl

/-- Exact source-channel return. Arbitrary finite local carriers, arbitrary
finite label type, every normalized nonnegative law and ALL supplied local
unitaries. All finite mixed separable inputs, singular/zero branches retained.
The accepted positive-product cone law, not a new no-entanglement axiom,
supplies the endpoint. -/
theorem eq3_separable (p : C → ℝ) (UA : C → CMatrix A A) (UB : C → CMatrix B B)
    (hp : ∀ c, 0 ≤ p c) (hpsum : ∑ c, p c = 1)
    (hUA : ∀ c, IsEncoding (UA c)) (hUB : ∀ c, IsEncoding (UB c))
    (ρ : Density (A × B)) (hρ : Classification.SeparableMatrix ρ.matrix) :
    Classification.SeparableMatrix (eq3 p UA UB ρ.matrix) := by
  classical
  obtain ⟨n,q,α,β,hq,_hqsum,hreturn⟩ := hρ
  let σ := output p UA UB hp hpsum hUA hUB ρ
  let a : C × Fin n → Hermitian A :=
    fun ci => ofDensity ((α ci.2).encode (UA ci.1) (hUA ci.1))
  let b : C × Fin n → Hermitian B :=
    fun ci => ofDensity ((β ci.2).encode (UB ci.1) (hUB ci.1))
  have hs : ∑ ci : C × Fin n, (p ci.1 * q ci.2) • product A B (a ci) (b ci) =
      ofDensity σ := by
    apply Subtype.ext
    change matrix (∑ ci : C × Fin n,
      (p ci.1 * q ci.2) • product A B (a ci) (b ci)) = σ.matrix
    simp (config := {congrConsts := false}) only [map_sum, map_smul, product_matrix]
    change (∑ ci : C × Fin n, (p ci.1 * q ci.2) •
      (((α ci.2).encode (UA ci.1) (hUA ci.1)).matrix ⊗ₖ
        ((β ci.2).encode (UB ci.1) (hUB ci.1)).matrix)) = eq3 p UA UB ρ.matrix
    rw [hreturn, eq3_product_sum p UA UB hUA hUB]
  have hf := framework_separable_of_positive_product_sum (ofDensity σ)
    (fun ci : C × Fin n => p ci.1 * q ci.2) a b
    (fun ci => mul_nonneg (hp ci.1) (hq ci.2))
    (fun ci => ((α ci.2).encode (UA ci.1) (hUA ci.1)).positive)
    (fun ci => ((β ci.2).encode (UB ci.1) (hUB ci.1)).positive)
    hs (ofDensity_unit σ)
  exact (framework_separable_iff (ofDensity σ)).mp hf

/-- The initially product case asserted explicitly in the source. -/
theorem eq3_product_input (p : C → ℝ) (UA : C → CMatrix A A)
    (UB : C → CMatrix B B) (hp : ∀ c, 0 ≤ p c) (hpsum : ∑ c, p c = 1)
    (hUA : ∀ c, IsEncoding (UA c)) (hUB : ∀ c, IsEncoding (UB c))
    (α : Density A) (β : Density B) :
    Classification.SeparableMatrix (eq3 p UA UB (α.tensor β).matrix) :=
  eq3_separable p UA UB hp hpsum hUA hUB (α.tensor β)
    (Classification.product_density_separable α β)

/-- A genuine boundary control: the SAME Eq. (3) family can preserve an
already entangled input. Thus the conclusion requires separable input. -/
theorem eq3_identity (R : CMatrix (A × B) (A × B)) :
    eq3 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => (1 : CMatrix A A))
      (fun _ => (1 : CMatrix B B)) R = R := by
  simp (config := {congrConsts := false}) [eq3, Matrix.one_kronecker_one]

theorem preentangled_identity_control :
    ¬ Classification.SeparableMatrix
      (eq3 (fun _ : Fin 1 => (1 : ℝ))
        (fun _ => (1 : CMatrix (Fin 2) (Fin 2)))
        (fun _ => (1 : CMatrix (Fin 2) (Fin 2)))
        Classification.onePairOutput.matrix) := by
  rw [eq3_identity]
  exact Classification.onePairOutput_not_separable

end SixBirdsQGGR.Mediation.SienickiChannelReturn

#print axioms SixBirdsQGGR.Mediation.SienickiChannelReturn.eq3_positive
#print axioms SixBirdsQGGR.Mediation.SienickiChannelReturn.eq3_trace
#print axioms SixBirdsQGGR.Mediation.SienickiChannelReturn.output
#print axioms SixBirdsQGGR.Mediation.SienickiChannelReturn.discard_retained_eq3
#print axioms SixBirdsQGGR.Mediation.SienickiChannelReturn.eq3_product_sum
#print axioms SixBirdsQGGR.Mediation.SienickiChannelReturn.eq3_separable
#print axioms SixBirdsQGGR.Mediation.SienickiChannelReturn.eq3_product_input
#print axioms SixBirdsQGGR.Mediation.SienickiChannelReturn.eq3_identity
#print axioms SixBirdsQGGR.Mediation.SienickiChannelReturn.preentangled_identity_control

end
