import SixBirdsQGGR.Mediation.PartialTranspose
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Matrix.PosDef

/-!
P2523 ORIGINAL T9.GERSH -- SOURCE ONLY, UNEXECUTED.
Intended owner: SixBirdsQGGR.Mediation.Gershgorin.

Carrier: all complex 4-path Grams on native Pair = Fin 2 × Fin 2.
Every off-diagonal entry has modulus at most 1/3, independently of phase.
Comparison readout: positive semidefiniteness of the actual right-register
partial transpose; return: finite complete product Kraus action on EVERY
complex input matrix, and preservation of EVERY normalized mixed separable
input. No restricted phase/tangent family, strict-inequality premise, analytic
surrogate, external axiom, assumed PPT target, or LOCC conclusion is used.

The generic finite-dimensional weak diagonal dominance bridge uses the actual
Mathlib Gershgorin eigenvalue discs and the actual Hermitian spectral theorem.
The imported P598 source/object must be genuine; this file does not reconstruct,
concatenate, or modify that accepted source/object pair.
-/

noncomputable section
open scoped BigOperators ComplexOrder Classical
open Matrix

namespace SixBirdsQGGR.P2523
open P523 Mediation

/-- Hermitian weak row diagonal dominance with real diagonal implies PSD.
The type may be empty; the eigenvalue proof only requests an index when one
exists. Each row budget is its actual real diagonal, with equality allowed. -/
theorem hermitian_weak_row_dominance_posSemidef
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (d : n → ℝ)
    (hd : ∀ i, A i i = (d i : ℂ))
    (hrow : ∀ i, (∑ j ∈ Finset.univ.erase i, ‖A i j‖) ≤ d i) :
    A.PosSemidef := by
  apply hA.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  change (0 : ℝ) ≤ hA.eigenvalues i
  have he : Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues i : ℂ) := by
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    rw [Matrix.spectrum_toLin', hA.spectrum_eq_image_range]
    exact ⟨hA.eigenvalues i, ⟨i, rfl⟩, rfl⟩
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball he
  rw [mem_closedBall_iff_norm', hd k] at hk
  have hr : d k - hA.eigenvalues i ≤
      ‖(d k : ℂ) - (hA.eigenvalues i : ℂ)‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      Complex.re_le_norm ((d k : ℂ) - (hA.eigenvalues i : ℂ))
  have hbudget := hrow k
  linarith

/-- A four-index Hermitian unit-diagonal matrix spends at most three thirds
on its actual off-diagonal entries in every row. -/
theorem unitDiagonal_four_modulus_third_posSemidef
    {n : Type*} [Fintype n] [DecidableEq n] (hcard : Fintype.card n = 4)
    (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (hd : ∀ i, A i i = 1)
    (hb : ∀ i j, i ≠ j → ‖A i j‖ ≤ (1 / 3 : ℝ)) :
    A.PosSemidef := by
  apply hermitian_weak_row_dominance_posSemidef A hA (fun _ => 1)
  · intro i
    simpa only [Complex.ofReal_one] using hd i
  · intro i
    calc
      (∑ j ∈ Finset.univ.erase i, ‖A i j‖) ≤
          ∑ _j ∈ Finset.univ.erase i, (1 / 3 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hb i j (Finset.mem_erase.mp hj).1.symm
      _ = 1 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, hcard]
        norm_num

/-- Actual native right-register PT preserves Hermiticity. -/
theorem ptRight_isHermitian (G : CMatrix Pair Pair) (hG : G.IsHermitian) :
    (ptRight G).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change star (G (j.1, i.2) (i.1, j.2)) = G (i.1, j.2) (j.1, i.2)
  exact hG.apply (i.1, j.2) (j.1, i.2)

/-- The PT entry map sends every off-diagonal position to an off-diagonal
position of G; no common modulus or phase relation is required. -/
theorem ptRight_offDiagonal_bound (G : CMatrix Pair Pair) (r : ℝ)
    (hb : ∀ i j, i ≠ j → ‖G i j‖ ≤ r) :
    ∀ i j, i ≠ j → ‖ptRight G i j‖ ≤ r := by
  intro i j hij
  change ‖G (i.1, j.2) (j.1, i.2)‖ ≤ r
  apply hb
  intro he
  apply hij
  rcases Prod.mk.inj he with ⟨hfirst, hsecond⟩
  exact Prod.ext hfirst hsecond.symm

/-- Original phase-independent T9.GERSH readout. In fact Hermiticity already
suffices for this PSD conclusion; the original Gram PSD premise is retained
by the operational return theorems below. -/
theorem modulus_third_ppt (G : CMatrix Pair Pair) (hG : G.IsHermitian)
    (hd : ∀ i, G i i = 1)
    (hb : ∀ i j, i ≠ j → ‖G i j‖ ≤ (1 / 3 : ℝ)) :
    (ptRight G).PosSemidef := by
  apply unitDiagonal_four_modulus_third_posSemidef (by decide) (ptRight G)
    (ptRight_isHermitian G hG)
  · intro i
    change G (i.1, i.2) (i.1, i.2) = 1
    exact hd _
  · exact ptRight_offDiagonal_bound G (1 / 3) hb

/-- Original T9.GERSH operational endpoint for all complex PSD unit-diagonal
native four-path Grams. Equality at 1/3 is included. -/
theorem modulus_third_separableOperation (G : CMatrix Pair Pair)
    (hG : G.PosSemidef) (hd : ∀ i, G i i = 1)
    (hb : ∀ i j, i ≠ j → ‖G i j‖ ≤ (1 / 3 : ℝ)) :
    P598.SeparableOperation G :=
  (P598.separableOperation_iff_ppt G hG hd).mpr
    (modulus_third_ppt G hG.isHermitian hd hb)

/-- The operational conclusion exposed without hiding the finite alphabet,
completeness equation, or all-matrix equality in an opaque target name. -/
theorem modulus_third_finite_complete_productKraus (G : CMatrix Pair Pair)
    (hG : G.PosSemidef) (hd : ∀ i, G i i = 1)
    (hb : ∀ i j, i ≠ j → ‖G i j‖ ≤ (1 / 3 : ℝ)) :
    ∃ n : ℕ, ∃ L R : Fin n → CMatrix Qubit Qubit,
      P598.ProductComplete L R ∧ ∀ A : CMatrix Pair Pair,
        P598.productMap L R A = ControlledSchur.schur G A := by
  exact modulus_third_separableOperation G hG hd hb

/-- Full normalized mixed-density separability preservation, including singular
inputs and arbitrary finite convex decompositions, as owned by Classification. -/
theorem modulus_third_full_nonentangling (G : CMatrix Pair Pair)
    (hG : G.PosSemidef) (hd : ∀ i, G i i = 1)
    (hb : ∀ i j, i ≠ j → ‖G i j‖ ≤ (1 / 3 : ℝ)) :
    P598.Nonentangling G :=
  (P598.full_nonentangling_iff_ppt G hG hd).mpr
    (modulus_third_ppt G hG.isHermitian hd hb)

/-- The same conclusion on the native image of an arbitrary Fin 4 Gram. -/
theorem finFour_modulus_third_separableOperation
    (G : CMatrix (Fin 4) (Fin 4)) (hG : G.PosSemidef)
    (hd : ∀ i, G i i = 1)
    (hb : ∀ i j, i ≠ j → ‖G i j‖ ≤ (1 / 3 : ℝ)) :
    P598.SeparableOperation (P567.pairNative G) := by
  apply modulus_third_separableOperation (P567.pairNative G)
    (hG.submatrix (finProdFinEquiv (m := 2) (n := 2)))
  · intro i
    exact hd _
  · intro i j hij
    change ‖G (finProdFinEquiv (m := 2) (n := 2) i)
      (finProdFinEquiv (m := 2) (n := 2) j)‖ ≤ (1 / 3 : ℝ)
    apply hb
    intro he
    exact hij ((finProdFinEquiv (m := 2) (n := 2)).injective he)

/-- Fin4 actual-PT PSD, transported back from the proved native-PT endpoint. -/
theorem finFour_modulus_third_ppt
    (G : CMatrix (Fin 4) (Fin 4)) (hG : G.PosSemidef)
    (hd : ∀ i, G i i = 1)
    (hb : ∀ i j, i ≠ j → ‖G i j‖ ≤ (1 / 3 : ℝ)) :
    (TwoQubit.partialTranspose G).PosSemidef := by
  have hp : (P567.pairNative G).PosSemidef :=
    hG.submatrix (finProdFinEquiv (m := 2) (n := 2))
  have hn := (P598.separableOperation_iff_ppt (P567.pairNative G) hp
    (fun i => hd (finProdFinEquiv (m := 2) (n := 2) i))).mp
      (finFour_modulus_third_separableOperation G hG hd hb)
  rw [P567.pt_pairNative] at hn
  have hf := hn.submatrix (finProdFinEquiv (m := 2) (n := 2)).symm
  change (P567.flattenNative (P567.pairNative (TwoQubit.partialTranspose G))).PosSemidef at hf
  rw [P567.flatten_pairNative] at hf
  exact hf

/-- Retained general six-entry comparison readout under the original Gram
hypotheses; this is the actual PT dictionary, with independent complex entries. -/
theorem sixEntry_modulus_third_ppt (G : CMatrix Pair Pair)
    (hG : G.PosSemidef) (hd : ∀ i, G i i = 1)
    (hb : ∀ i j, i ≠ j → ‖G i j‖ ≤ (1 / 3 : ℝ)) :
    (P598.nativeSixPT (G (0,0) (0,1)) (G (0,0) (1,0)) (G (0,0) (1,1))
      (G (0,1) (1,0)) (G (0,1) (1,1)) (G (1,0) (1,1))).PosSemidef := by
  rw [P598.nativeSixPT_reconstruct G hG.isHermitian hd]
  exact modulus_third_ppt G hG.isHermitian hd hb

end SixBirdsQGGR.P2523

#print axioms SixBirdsQGGR.P2523.hermitian_weak_row_dominance_posSemidef
#print axioms SixBirdsQGGR.P2523.modulus_third_ppt
#print axioms SixBirdsQGGR.P2523.modulus_third_separableOperation
#print axioms SixBirdsQGGR.P2523.modulus_third_finite_complete_productKraus
#print axioms SixBirdsQGGR.P2523.modulus_third_full_nonentangling
#print axioms SixBirdsQGGR.P2523.finFour_modulus_third_ppt
#print axioms SixBirdsQGGR.P2523.sixEntry_modulus_third_ppt

end
