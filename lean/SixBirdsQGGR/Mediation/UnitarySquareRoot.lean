import SixBirdsQGGR.Foundation.Quantum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! P2696 UNEXECUTED SOURCE. Exact unitary square roots on every finite
complex matrix carrier, including the empty algebraic case. On nonempty M,
the witness is the continuous functional calculus of the literal complex
square-root function. Its restriction to the finite matrix spectrum is
continuous even at branch-cut eigenvalues; global continuity is not assumed.
No approximation, assumed square-root provider, external axiom or target-
carrying record is used. This is enabling only until the arbitrary-table
local realizer immediately consumes it; no original D2 completion claim.
-/

noncomputable section
open scoped Matrix Matrix.Norms.L2Operator

namespace SixBirdsQGGR.Mediation.UnitarySquareRoot

/-- The actual analytic complex square root squares to every complex input. -/
theorem complex_sqrt_mul_self (z : ℂ) : Complex.sqrt z * Complex.sqrt z = z := by
  simpa only [Complex.sqrt, pow_two] using
    (Complex.cpow_nat_inv_pow z (n := 2) (by decide : (2 : ℕ) ≠ 0))

/-- Scalar unit-modulus preservation, without a branch-cut exclusion. -/
theorem complex_sqrt_star_mul_self (z : ℂ) (hz : z ∈ unitary ℂ) :
    star (Complex.sqrt z) * Complex.sqrt z = 1 := by
  have hznorm : Complex.normSq z = 1 := by
    have hzcast : (Complex.normSq z : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]
      simpa only [Complex.star_def] using Unitary.star_mul_self_of_mem hz
    exact_mod_cast hzcast
  have hsq : Complex.normSq (Complex.sqrt z) * Complex.normSq (Complex.sqrt z) = 1 := by
    calc
      _ = Complex.normSq (Complex.sqrt z * Complex.sqrt z) :=
        (Complex.normSq_mul _ _).symm
      _ = Complex.normSq z := congrArg Complex.normSq (complex_sqrt_mul_self z)
      _ = 1 := hznorm
  have hroot : Complex.normSq (Complex.sqrt z) = 1 := by
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · exact h
    · have hn := Complex.normSq_nonneg (Complex.sqrt z)
      linarith
  calc
    star (Complex.sqrt z) * Complex.sqrt z = (Complex.normSq (Complex.sqrt z) : ℂ) := by
      simpa only [Complex.star_def] using
        (Complex.normSq_eq_conj_mul_self (z := Complex.sqrt z)).symm
    _ = 1 := by rw [hroot, Complex.ofReal_one]

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Finite-square isometry gives both adjoint inverse equations. -/
theorem mem_unitary_of_encoding (U : CMatrix M M) (hU : IsEncoding U) :
    U ∈ unitary (CMatrix M M) := by
  change Uᴴ * U = 1 ∧ U * Uᴴ = 1
  exact ⟨hU, mul_eq_one_comm.mp hU⟩

/-- The finite spectrum pays the continuity obligation for the exact root. -/
theorem sqrt_continuousOn_spectrum (U : CMatrix M M) :
    ContinuousOn Complex.sqrt (spectrum ℂ U) :=
  U.finite_spectrum.continuousOn Complex.sqrt

theorem exists_unitary_sqrt_of_nonempty [Nonempty M]
    (U : CMatrix M M) (hU : IsEncoding U) :
    ∃ V : CMatrix M M, IsEncoding V ∧ V * V = U := by
  -- Bundle the checked matrix operator-norm/star/completeness instances.
  letI : CStarAlgebra (CMatrix M M) := {
    toNormedRing := inferInstance
    toStarRing := inferInstance
    toCompleteSpace := inferInstance
    toCStarRing := inferInstance
    toNormedAlgebra := inferInstance
    toStarModule := inferInstance }
  have hu : U ∈ unitary (CMatrix M M) := mem_unitary_of_encoding U hU
  letI hnormal : IsStarNormal U := isStarNormal_of_mem_unitary hu
  have hc : ContinuousOn Complex.sqrt (spectrum ℂ U) := sqrt_continuousOn_spectrum U
  have hv : cfc Complex.sqrt U ∈ unitary (CMatrix M M) := by
    apply (cfc_unitary_iff (p := IsStarNormal) Complex.sqrt U hnormal hc).mpr
    intro z hz
    exact complex_sqrt_star_mul_self z ((spectrum_subset_unitary_of_mem_unitary hu) hz)
  refine ⟨cfc Complex.sqrt U, ?_, ?_⟩
  · change (cfc Complex.sqrt U)ᴴ * cfc Complex.sqrt U = 1
    simpa only [Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hv
  · calc
      cfc Complex.sqrt U * cfc Complex.sqrt U =
          cfc (fun z : ℂ => Complex.sqrt z * Complex.sqrt z) U :=
        (cfc_mul Complex.sqrt Complex.sqrt U hc hc).symm
      _ = cfc (id : ℂ → ℂ) U := cfc_congr fun z _hz => complex_sqrt_mul_self z
      _ = U := cfc_id ℂ U hnormal

/-- Every finite complex unitary has an exact unitary square root, including empty M. -/
theorem exists_unitary_sqrt (U : CMatrix M M) (hU : IsEncoding U) :
    ∃ V : CMatrix M M, IsEncoding V ∧ V * V = U := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · letI : IsEmpty M := hM
    refine ⟨1, ?_, ?_⟩
    · change (1 : CMatrix M M)ᴴ * 1 = 1
      simp only [Matrix.conjTranspose_one, Matrix.one_mul]
    · exact Subsingleton.elim _ _
  · letI : Nonempty M := hM
    exact exists_unitary_sqrt_of_nonempty U hU

end SixBirdsQGGR.Mediation.UnitarySquareRoot

#print axioms SixBirdsQGGR.Mediation.UnitarySquareRoot.complex_sqrt_mul_self
#print axioms SixBirdsQGGR.Mediation.UnitarySquareRoot.complex_sqrt_star_mul_self
#print axioms SixBirdsQGGR.Mediation.UnitarySquareRoot.mem_unitary_of_encoding
#print axioms SixBirdsQGGR.Mediation.UnitarySquareRoot.sqrt_continuousOn_spectrum
#print axioms SixBirdsQGGR.Mediation.UnitarySquareRoot.exists_unitary_sqrt_of_nonempty
#print axioms SixBirdsQGGR.Mediation.UnitarySquareRoot.exists_unitary_sqrt

end
