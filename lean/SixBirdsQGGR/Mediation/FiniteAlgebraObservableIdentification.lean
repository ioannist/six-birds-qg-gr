import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.FiniteAlgebraRestriction
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Pi

/-! P6093 SOURCE ONLY, UNCOMPILED. The full real dual of finite Hermitian
label families is identified with actual matrix observables. Matrix-algebra
Heisenberg preservation therefore supplies ObservableInvariant; no descent
or preservation of a chosen Schroedinger section is assumed. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Mediation.FiniteAlgebraObservableIdentification
open HermitianGPTSeparability

universe u v w

section TraceDual
variable {N : Type u} [Fintype N] [DecidableEq N]

/-- Actual real trace pairing on the whole Hermitian space. -/
def tracePair : LinearMap.BilinForm ℝ (Hermitian N) where
  toFun E := pairing (matrix E)
  map_add' E F := by
    apply LinearMap.ext
    intro h
    change (Matrix.trace ((matrix E+matrix F)*matrix h)).re =
      (Matrix.trace (matrix E*matrix h)).re+(Matrix.trace (matrix F*matrix h)).re
    rw [Matrix.add_mul,Matrix.trace_add,Complex.add_re]
  map_smul' r E := by
    apply LinearMap.ext
    intro h
    change (Matrix.trace ((r • matrix E)*matrix h)).re =
      r • (Matrix.trace (matrix E*matrix h)).re
    rw [Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re]

/-- Faithfulness uses tr(E^H E)=0 iff E=0, not an assumed Riesz witness. -/
theorem tracePair_self_zero (E : Hermitian N) (h : tracePair E E = 0) : E = 0 := by
  have hn := (Matrix.posSemidef_conjTranspose_mul_self (matrix E)).trace_nonneg
  have hi : (Matrix.trace ((matrix E)ᴴ * matrix E)).im = 0 :=
    (Complex.nonneg_iff.mp hn).2.symm
  have hr : (Matrix.trace ((matrix E)ᴴ * matrix E)).re = 0 := by
    rw [(matrix_hermitian E).eq]
    exact h
  have hz : Matrix.trace ((matrix E)ᴴ * matrix E) = 0 := Complex.ext hr hi
  exact Subtype.ext (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz)

theorem tracePair_nondegenerate : (tracePair (N := N)).Nondegenerate := by
  constructor
  · intro E hE
    exact tracePair_self_zero E (hE E)
  · intro E hE
    exact tracePair_self_zero E (hE E)

/-- All real-linear functionals occur, by the existing finite-dimensional
nondegenerate-bilinear-form-to-dual equivalence. -/
def traceDual : Hermitian N ≃ₗ[ℝ] Module.Dual ℝ (Hermitian N) :=
  (tracePair (N := N)).toDual tracePair_nondegenerate

theorem traceDual_apply (E h : Hermitian N) :
    traceDual E h = (Matrix.trace (matrix E * matrix h)).re := rfl

theorem exists_trace_representative (ell : Hermitian N →ₗ[ℝ] ℝ) :
    ∃ E : Hermitian N, ell = pairing (matrix E) := by
  refine ⟨traceDual.symm ell, ?_⟩
  exact (traceDual.apply_symm_apply ell).symm

end TraceDual

section FamilyDual
variable {N : Type u} {L : Type v}
  [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]

/-- The full label-family trace pairing, with no restriction to effects. -/
def familyPair (E : L → Hermitian N) : (L → Hermitian N) →ₗ[ℝ] ℝ where
  toFun f := ∑ a, pairing (matrix (E a)) (f a)
  map_add' f g := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

theorem exists_family_representative (ell : (L → Hermitian N) →ₗ[ℝ] ℝ) :
    ∃ E : L → Hermitian N, ell = familyPair E := by
  classical
  have h : ∀ a : L, ∃ E : Hermitian N,
      ell.comp (LinearMap.single ℝ (fun _ : L => Hermitian N) a) = pairing (matrix E) :=
    fun a => exists_trace_representative _
  choose E hE using h
  refine ⟨E, ?_⟩
  apply LinearMap.ext
  intro f
  calc
    ell f = ell (∑ a : L, Pi.single a (f a)) :=
      congrArg ell (LinearMap.sum_single_apply (fun _ : L => Hermitian N) f).symm
    _ = ∑ a : L, ell (Pi.single a (f a)) := map_sum ell _ _
    _ = familyPair E f := by
      apply Finset.sum_congr rfl
      intro a _
      exact LinearMap.congr_fun (hE a) (f a)

end FamilyDual

section MatrixObservables
variable {N : Type u} {M : Type v} {L : Type w}
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
  [Fintype L] [DecidableEq L]
variable (label : M → L)

/-- The FULL complex matrix algebra B(N) tensor functions(label).
Its blocks are arbitrary complex matrices, before imposing Hermiticity. -/
def InObservableAlgebra (X : CMatrix (N × M) (N × M)) : Prop :=
  ∃ F : L → CMatrix N N,
    X = NativeClassicalWire.embedMatrix (fun m => F (label m))

/-- Actual Hermitian observable, repeated without 1/rank normalization.
Multiplicity normalization belongs to the state section, not to effects. -/
def observable (E : L → Hermitian N) : Hermitian (N × M) :=
  NativeClassicalWire.embed (fun m => E (label m))

theorem observable_matrix (E : L → Hermitian N) :
    matrix (observable label E) =
      NativeClassicalWire.embedMatrix (fun m => matrix (E (label m))) := rfl

/-- Explicit complex tensor expansion, establishing that this is the
spectral B(N) tensor D algebra rather than a coefficient commutation test. -/
theorem embed_label_tensor_sum (F : L → CMatrix N N) :
    NativeClassicalWire.embedMatrix (fun m => F (label m)) =
      ∑ a : L, F a ⊗ₖ Matrix.diagonal (fun m => if label m = a then (1 : ℂ) else 0) := by
  classical
  ext ⟨i,m⟩ ⟨j,n⟩
  by_cases hmn : m = n
  · subst n
    simp [NativeClassicalWire.embedMatrix, Matrix.blockDiagonal_apply,
      Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, mul_ite]
  · simp [NativeClassicalWire.embedMatrix, Matrix.blockDiagonal_apply,
      Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, hmn]

/-- Exact finite tensor-sum membership; every spectral coefficient is
allowed, and there is no coordinate-rank-one enlargement of D. -/
theorem inObservableAlgebra_iff_tensor_sum (X : CMatrix (N × M) (N × M)) :
    InObservableAlgebra label X ↔ ∃ F : L → CMatrix N N,
      X = ∑ a : L, F a ⊗ₖ
        Matrix.diagonal (fun m => if label m = a then (1 : ℂ) else 0) := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F, embed_label_tensor_sum label F⟩
  · rintro ⟨F, hF⟩
    exact ⟨F, hF.trans (embed_label_tensor_sum label F).symm⟩

theorem observable_tensor_sum (E : L → Hermitian N) :
    matrix (observable label E) =
      ∑ a : L, matrix (E a) ⊗ₖ
        Matrix.diagonal (fun m => if label m = a then (1 : ℂ) else 0) :=
  embed_label_tensor_sum label (fun a => matrix (E a))

/-- Hermiticity forces each actual label block to be Hermitian. Thus all
and only the Hermitian part of the FULL complex observable algebra occurs. -/
theorem observable_range_iff (hs : Function.Surjective label) (O : Hermitian (N × M)) :
    (∃ E : L → Hermitian N, O = observable label E) ↔
      InObservableAlgebra label (matrix O) := by
  classical
  constructor
  · rintro ⟨E, rfl⟩
    exact ⟨fun a => matrix (E a), rfl⟩
  · rintro ⟨F, hF⟩
    have hh : ∀ a, (F a).IsHermitian := by
      intro a
      obtain ⟨m, hm⟩ := hs a
      have h := (matrix_hermitian O).submatrix (fun i => (i,m))
      change (NativeClassicalWire.block (matrix O) m).IsHermitian at h
      rw [hF, NativeClassicalWire.block_embedMatrix, hm] at h
      exact h
    refine ⟨fun a => ⟨F a, (hh a).isSelfAdjoint⟩, ?_⟩
    exact Subtype.ext hF

/-- Matrix multiplication and ordinary trace identify the entire pullback
on ALL Hermitian inputs, including off-diagonal coherences. -/
theorem trace_embed_mul (F : M → CMatrix N N) (T : CMatrix (N × M) (N × M)) :
    Matrix.trace (NativeClassicalWire.embedMatrix F * T) =
      ∑ m : M, Matrix.trace (F m * NativeClassicalWire.block T m) := by
  change (∑ z : N × M, (NativeClassicalWire.embedMatrix F * T) z z) = _
  simp only [Fintype.sum_prod_type, Matrix.mul_apply,
    NativeClassicalWire.embedMatrix, Matrix.blockDiagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Matrix.trace, Matrix.diag_apply, NativeClassicalWire.block, Matrix.submatrix_apply]
  exact Finset.sum_comm

theorem familyPair_restrict (E : L → Hermitian N) (tau : Hermitian (N × M)) :
    familyPair E (FiniteAlgebraRestriction.restrict label tau) =
      pairing (matrix (observable label E)) tau := by
  change (∑ a, pairing (matrix (E a))
    (∑ m : FiniteAlgebraRestriction.Fiber label a, NativeClassicalWire.extract tau m.val)) = _
  simp only [map_sum]
  change (∑ a, ∑ m : FiniteAlgebraRestriction.Fiber label a,
    pairing (matrix (E a)) (NativeClassicalWire.extract tau m.val)) = _
  calc
    _ = ∑ m : M, pairing (matrix (E (label m))) (NativeClassicalWire.extract tau m) := by
      rw [← Fintype.sum_fiberwise label]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro m _
      rw [m.property]
    _ = pairing (matrix (observable label E)) tau := by
      change (∑ m, (Matrix.trace (matrix (E (label m)) *
        NativeClassicalWire.block (matrix tau) m)).re) =
        (Matrix.trace (NativeClassicalWire.embedMatrix
          (fun m => matrix (E (label m))) * matrix tau)).re
      rw [trace_embed_mul, Complex.re_sum]

theorem familyPair_comp_restrict (E : L → Hermitian N) :
    (familyPair E).comp (FiniteAlgebraRestriction.restrict label) =
      pairing (matrix (observable label E)) := by
  ext tau
  exact familyPair_restrict label E tau

/-- Exact range(q*) = full Hermitian observable algebra, under actual trace
pairing. The converse uses faithfulness of trace, not a chosen dual witness. -/
theorem dualMap_range_iff (hs : Function.Surjective label) (O : Hermitian (N × M)) :
    pairing (matrix O) ∈ LinearMap.range (FiniteAlgebraRestriction.restrict label).dualMap ↔
      InObservableAlgebra label (matrix O) := by
  constructor
  · rintro ⟨ell, hell⟩
    obtain ⟨E, rfl⟩ := exists_family_representative ell
    have hEq : traceDual (observable label E) = traceDual O := by
      change pairing (matrix (observable label E)) = pairing (matrix O)
      rw [← familyPair_comp_restrict label E]
      exact hell
    have hO := traceDual.injective hEq
    apply (observable_range_iff label hs O).mp
    exact ⟨E, hO.symm⟩
  · intro hO
    obtain ⟨E, rfl⟩ := (observable_range_iff label hs O).mpr hO
    exact ⟨familyPair E, familyPair_comp_restrict label E⟩

/-- Matrix-level Heisenberg lawfulness is enough: Psi is a physical trace
adjoint and preserves the actual complex observable algebra. No q-descent
identity, canonical-section preservation, or SEP property is assumed. -/
theorem observableInvariant_of_matrix_heisenberg
    (hs : Function.Surjective label)
    (Phi Psi : Hermitian (N × M) →ₗ[ℝ] Hermitian (N × M))
    (hadj : ∀ O tau, pairing (matrix O) (Phi tau) = pairing (matrix (Psi O)) tau)
    (hclosed : ∀ O, InObservableAlgebra label (matrix O) →
      InObservableAlgebra label (matrix (Psi O))) :
    FiniteAlgebraRestriction.ObservableInvariant (FiniteAlgebraRestriction.restrict label) Phi := by
  intro ell
  obtain ⟨E, rfl⟩ := exists_family_representative ell
  have hO : InObservableAlgebra label (matrix (observable label E)) :=
    ⟨fun a => matrix (E a), rfl⟩
  obtain ⟨F, hF⟩ := (observable_range_iff label hs (Psi (observable label E))).mpr
    (hclosed _ hO)
  refine ⟨familyPair F, ?_⟩
  ext tau
  change familyPair E (FiniteAlgebraRestriction.restrict label (Phi tau)) =
    familyPair F (FiniteAlgebraRestriction.restrict label tau)
  rw [familyPair_restrict, hadj, hF, familyPair_restrict]

end MatrixObservables
end SixBirdsQGGR.Mediation.FiniteAlgebraObservableIdentification

#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraObservableIdentification.tracePair_nondegenerate
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraObservableIdentification.exists_trace_representative
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraObservableIdentification.exists_family_representative
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraObservableIdentification.inObservableAlgebra_iff_tensor_sum
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraObservableIdentification.observable_tensor_sum
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraObservableIdentification.observable_range_iff
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraObservableIdentification.trace_embed_mul
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraObservableIdentification.familyPair_restrict
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraObservableIdentification.dualMap_range_iff
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraObservableIdentification.observableInvariant_of_matrix_heisenberg

end
