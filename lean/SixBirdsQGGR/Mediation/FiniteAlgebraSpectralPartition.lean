import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.CommonMediatorBasis
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Trace

/-! SOURCE-ONLY P6087. No compiler result is asserted. Finite interpolation
constructs the exact joint-character partition of a represented commutative
star algebra. Coordinate multiplicities and the empty carrier are retained. -/
noncomputable section
open scoped Classical BigOperators Matrix

namespace SixBirdsQGGR.Mediation.FiniteAlgebraSpectralPartition

universe u

section FiniteInterpolation
variable {M : Type u} [Fintype M] [DecidableEq M]

/-- Equality of all evaluations on the actual algebra; no spectral partition
is assumed. -/
def characterSetoid (B : Subalgebra ℂ (M → ℂ)) : Setoid M where
  r i j := ∀ f ∈ B, f i = f j
  iseqv := ⟨fun _ _ _ => rfl,
    fun {_ _} h f hf => (h f hf).symm,
    fun {_ _ _} h₁ h₂ f hf => (h₁ f hf).trans (h₂ f hf)⟩

/-- Finite separating-algebra interpolation, with an explicit product of
normalized affine separating functions. This is the missing converse to
simultaneous diagonalization. -/
theorem class_indicator_mem (B : Subalgebra ℂ (M → ℂ)) (i : M) :
    (fun k => if (characterSetoid B).r i k then (1 : ℂ) else 0) ∈ B := by
  classical
  have hsep : ∀ j : M, ∃ g : M → ℂ,
      g ∈ B ∧ g i = 1 ∧ (¬ (characterSetoid B).r i j → g j = 0) := by
    intro j
    by_cases hij : (characterSetoid B).r i j
    · exact ⟨1, B.one_mem, rfl, fun h => False.elim (h hij)⟩
    · change ¬ (∀ f ∈ B, f i = f j) at hij
      push_neg at hij
      obtain ⟨f, hf, hne⟩ := hij
      have hd : f i - f j ≠ 0 := sub_ne_zero.mpr hne
      let g : M → ℂ := (f i - f j)⁻¹ • (f - algebraMap ℂ (M → ℂ) (f j))
      refine ⟨g, B.smul_mem (B.sub_mem hf (B.algebraMap_mem (f j))) _, ?_, ?_⟩
      · simp [g, Pi.smul_apply, smul_eq_mul, hd]
      · intro _
        simp [g, Pi.smul_apply, smul_eq_mul]
  choose g hg hgi hgj using hsep
  have hp : (∏ j : M, g j) ∈ B := B.prod_mem (fun j _ => hg j)
  have he : (∏ j : M, g j) =
      (fun k => if (characterSetoid B).r i k then (1 : ℂ) else 0) := by
    funext k
    rw [Finset.prod_apply]
    by_cases hik : (characterSetoid B).r i k
    · rw [if_pos hik]
      apply Finset.prod_eq_one
      intro j _
      exact (hik (g j) (hg j)).symm.trans (hgi j)
    · rw [if_neg hik]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (hgj k hik)
  exact he ▸ hp

/-- The exact algebra is all functions on its finite evaluation quotient.
The returned labels are surjective, including n=0 when M is empty. -/
theorem exists_finite_partition (B : Subalgebra ℂ (M → ℂ)) :
    ∃ (n : ℕ) (label : M → Fin n), Function.Surjective label ∧
      ∀ f : M → ℂ, f ∈ B ↔ ∃ c : Fin n → ℂ, f = fun m => c (label m) := by
  classical
  let R := characterSetoid B
  let Q := Quotient R
  letI : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let label : M → Fin (Fintype.card Q) := fun m => e (Quotient.mk R m)
  have hs : Function.Surjective label := by
    intro a
    obtain ⟨m, hm⟩ := Quotient.mk_surjective (e.symm a)
    exact ⟨m, by simp [label, hm]⟩
  have hrel : ∀ i j, label i = label j ↔ R.r i j := by
    intro i j
    constructor
    · intro h
      exact Quotient.exact (e.injective h)
    · intro h
      exact congrArg e (Quotient.sound h)
  have hi : ∀ a : Fin (Fintype.card Q),
      (fun m => if label m = a then (1 : ℂ) else 0) ∈ B := by
    intro a
    obtain ⟨i, hi⟩ := hs a
    have hmem := class_indicator_mem B i
    have he : (fun m => if (characterSetoid B).r i m then (1 : ℂ) else 0) =
        (fun m => if label m = a then (1 : ℂ) else 0) := by
      funext m
      have hh : (characterSetoid B).r i m ↔ label m = a := by
        change R.r i m ↔ label m = a
        rw [← hrel, hi, eq_comm]
      simp only [hh]
    exact he ▸ hmem
  refine ⟨Fintype.card Q, label, hs, ?_⟩
  intro f
  constructor
  · intro hf
    let c : Fin (Fintype.card Q) → ℂ := fun a => f (e.symm a).out
    refine ⟨c, ?_⟩
    funext m
    have hq : Quotient.mk R (e.symm (label m)).out = Quotient.mk R m := by
      rw [Quotient.out_eq]
      simp [label]
    exact ((Quotient.exact hq : R.r _ _) f hf).symm
  · rintro ⟨c, rfl⟩
    have hmem : (∑ a : Fin (Fintype.card Q),
        c a • (fun m => if label m = a then (1 : ℂ) else 0)) ∈ B :=
      B.sum_mem (fun a _ => B.smul_mem (hi a) (c a))
    have he : (∑ a : Fin (Fintype.card Q),
        c a • (fun m => if label m = a then (1 : ℂ) else 0)) =
        (fun m => c (label m)) := by
      funext m
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
    exact he ▸ hmem

end FiniteInterpolation

section Matrices
variable {M : Type u} [Fintype M] [DecidableEq M]

/-- Actual diagonal embedding followed by conjugation, rather than an
assumed image equivalence. -/
def diagonalEmbedding (V : CMatrix M M)
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1) :
    (M → ℂ) →ₐ[ℂ] CMatrix M M where
  toFun f := V * Matrix.diagonal f * Vᴴ
  map_zero' := by simp
  map_one' := by simp [hVr]
  map_add' f g := by
    change V * Matrix.diagonal (fun m => f m + g m) * Vᴴ =
      V * Matrix.diagonal f * Vᴴ + V * Matrix.diagonal g * Vᴴ
    rw [← Matrix.diagonal_add, Matrix.mul_add, Matrix.add_mul]
  map_mul' f g := by
    change V * Matrix.diagonal (fun m => f m * g m) * Vᴴ =
      (V * Matrix.diagonal f * Vᴴ) * (V * Matrix.diagonal g * Vᴴ)
    rw [← Matrix.diagonal_mul_diagonal']
    calc
      V * (Matrix.diagonal f * Matrix.diagonal g) * Vᴴ =
          V * Matrix.diagonal f * (Vᴴ * V) * Matrix.diagonal g * Vᴴ := by
        rw [hVl, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = (V * Matrix.diagonal f * Vᴴ) * (V * Matrix.diagonal g * Vᴴ) := by
        simp only [Matrix.mul_assoc]
  commutes' z := by
    change V * Matrix.diagonal (fun _ => z) * Vᴴ = algebraMap ℂ (CMatrix M M) z
    rw [← Matrix.smul_one_eq_diagonal]
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hVr]

theorem diagonalEmbedding_cancel (V : CMatrix M M)
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1) (f : M → ℂ) :
    Vᴴ * diagonalEmbedding V hVl hVr f * V = Matrix.diagonal f := by
  change Vᴴ * (V * Matrix.diagonal f * Vᴴ) * V = Matrix.diagonal f
  calc
    _ = (Vᴴ * V) * Matrix.diagonal f * (Vᴴ * V) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hVl, Matrix.one_mul, Matrix.mul_one]

/-- Exact spectral partition of every represented commutative complex star
algebra. Fibres of label are the retained multiplicity spaces. There is no
Nonempty assumption, no chosen resolution and no coefficient-in-D premise. -/
theorem exists_starAlgebra_spectral_partition
    (D : StarSubalgebra ℂ (CMatrix M M)) (hcomm : ∀ a b : D, a * b = b * a) :
    ∃ (n : ℕ) (label : M → Fin n) (V : CMatrix M M),
      Function.Surjective label ∧ IsEncoding V ∧ V * Vᴴ = 1 ∧
      ∀ X : CMatrix M M, X ∈ D ↔
        ∃ c : Fin n → ℂ, Vᴴ * X * V = Matrix.diagonal (fun m => c (label m)) := by
  classical
  obtain ⟨V, hV, hVr, hdiag⟩ :=
    CommonMediatorBasis.exists_starAlgebra_diagonal_conjugation D hcomm
  have hVl : Vᴴ * V = 1 := hV
  let E := diagonalEmbedding V hVl hVr
  let B : Subalgebra ℂ (M → ℂ) := D.toSubalgebra.comap E
  obtain ⟨n, label, hs, hB⟩ := exists_finite_partition B
  refine ⟨n, label, V, hs, hV, hVr, ?_⟩
  intro X
  have hinv : V * (Vᴴ * X * V) * Vᴴ = X := by
    calc
      _ = (V * Vᴴ) * X * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hVr, Matrix.one_mul, Matrix.mul_one]
  constructor
  · intro hX
    obtain ⟨f, hf⟩ := hdiag X hX
    have hfB : f ∈ B := by
      change V * Matrix.diagonal f * Vᴴ ∈ D
      rw [← hf, hinv]
      exact hX
    obtain ⟨c, hc⟩ := (hB f).mp hfB
    exact ⟨c, by rw [hf, hc]⟩
  · rintro ⟨c, hc⟩
    have hcB : (fun m => c (label m)) ∈ B := (hB _).mpr ⟨c, rfl⟩
    change V * Matrix.diagonal (fun m => c (label m)) * Vᴴ ∈ D at hcB
    rw [← hc, hinv] at hcB
    exact hcB

/-- Class indicators in the retained coordinate carrier. -/
def labelIndicator {n : ℕ} (label : M → Fin n) (a : Fin n) : M → ℂ :=
  fun m => if label m = a then 1 else 0

theorem labelIndicator_mul {n : ℕ} (label : M → Fin n) (a b : Fin n) :
    labelIndicator label a * labelIndicator label b =
      if a = b then labelIndicator label a else 0 := by
  classical
  funext m
  by_cases hab : a = b
  · subst b
    by_cases hm : label m = a <;> simp [labelIndicator, hm]
  · by_cases hma : label m = a
    · have hmb : label m ≠ b := fun h => hab (hma.symm.trans h)
      simp [labelIndicator, hma, hmb, hab]
    · simp [labelIndicator, hma, hab]

theorem labelIndicator_sum {n : ℕ} (label : M → Fin n) :
    (∑ a : Fin n, labelIndicator label a) = 1 := by
  classical
  funext m
  simp [labelIndicator, Finset.sum_apply]

/-- Multiplicity projections in the original matrix carrier. -/
def spectralProjection {n : ℕ} (label : M → Fin n) (V : CMatrix M M)
    (a : Fin n) : CMatrix M M :=
  V * Matrix.diagonal (labelIndicator label a) * Vᴴ

theorem spectralProjection_mul {n : ℕ} (label : M → Fin n) (V : CMatrix M M)
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1) (a b : Fin n) :
    spectralProjection label V a * spectralProjection label V b =
      if a = b then spectralProjection label V a else 0 := by
  classical
  let E := diagonalEmbedding V hVl hVr
  change E (labelIndicator label a) * E (labelIndicator label b) =
    if a = b then E (labelIndicator label a) else 0
  rw [← map_mul, labelIndicator_mul]
  by_cases hab : a = b <;> simp [hab]

theorem spectralProjection_sum {n : ℕ} (label : M → Fin n) (V : CMatrix M M)
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1) :
    (∑ a : Fin n, spectralProjection label V a) = 1 := by
  let E := diagonalEmbedding V hVl hVr
  change (∑ a : Fin n, E (labelIndicator label a)) = 1
  rw [← map_sum, labelIndicator_sum, map_one]

theorem spectralProjection_mem {n : ℕ} (label : M → Fin n) (V : CMatrix M M)
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (D : StarSubalgebra ℂ (CMatrix M M))
    (hd : ∀ X : CMatrix M M, X ∈ D ↔
      ∃ c : Fin n → ℂ, Vᴴ * X * V = Matrix.diagonal (fun m => c (label m)))
    (a : Fin n) : spectralProjection label V a ∈ D := by
  classical
  apply (hd _).mpr
  refine ⟨fun b => if b = a then 1 else 0, ?_⟩
  exact diagonalEmbedding_cancel V hVl hVr (labelIndicator label a)

theorem spectralProjection_trace {n : ℕ} (label : M → Fin n) (V : CMatrix M M)
    (hVl : Vᴴ * V = 1) (a : Fin n) :
    Matrix.trace (spectralProjection label V a) =
      ((Finset.univ.filter (fun m => label m = a)).card : ℂ) := by
  classical
  rw [spectralProjection, Matrix.trace_mul_cycle, hVl, Matrix.one_mul,
    Matrix.trace_diagonal]
  exact Finset.sum_boole (fun m => label m = a) Finset.univ

theorem fibre_card_sum {n : ℕ} (label : M → Fin n) :
    (∑ a : Fin n, (Finset.univ.filter (fun m => label m = a)).card) =
      Fintype.card M := by
  classical
  simpa using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset M) (Finset.univ : Finset (Fin n)) label

/-- Every actual label has positive multiplicity. Empty M yields no labels. -/
theorem fibre_card_pos {n : ℕ} (label : M → Fin n)
    (hs : Function.Surjective label) (a : Fin n) :
    0 < (Finset.univ.filter (fun m => label m = a)).card := by
  classical
  obtain ⟨m, hm⟩ := hs a
  exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩

end Matrices
end SixBirdsQGGR.Mediation.FiniteAlgebraSpectralPartition

#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraSpectralPartition.class_indicator_mem
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraSpectralPartition.exists_finite_partition
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraSpectralPartition.diagonalEmbedding_cancel
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraSpectralPartition.exists_starAlgebra_spectral_partition
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraSpectralPartition.spectralProjection_mul
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraSpectralPartition.spectralProjection_sum
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraSpectralPartition.spectralProjection_mem
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraSpectralPartition.spectralProjection_trace
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraSpectralPartition.fibre_card_sum
#print axioms SixBirdsQGGR.Mediation.FiniteAlgebraSpectralPartition.fibre_card_pos

end
