import SixBirdsQGGR.Foundation.Quantum

/-! A finite reversible process preserving an access algebra cannot write a
product matter input into effects in the commutant of that algebra. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker

namespace SixBirdsQGGR.Mediation.ClassicalAccessSeparation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def compressLinear (U : CMatrix ι ι) : CMatrix ι ι →ₗ[ℂ] CMatrix ι ι where
  toFun X := Uᴴ * X * U
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The one-sided native closure is enough in finite dimension. -/
theorem conjugation_onto (S : Subalgebra ℂ (CMatrix ι ι))
    (U : CMatrix ι ι) (h : IsEncoding U)
    (hclosed : ∀ X ∈ S, Uᴴ * X * U ∈ S) :
    ∀ Y ∈ S, ∃ X ∈ S, Uᴴ * X * U = Y := by
  have hl : Uᴴ * U = 1 := h
  have hr : U * Uᴴ = 1 := mul_eq_one_comm.mp hl
  let f : S →ₗ[ℂ] S :=
    ((compressLinear U).comp S.toSubmodule.subtype).codRestrict S.toSubmodule
      (fun X => hclosed X.val X.property)
  have hi : Function.Injective f := by
    intro X Y he
    have he' : Uᴴ * X.val * U = Uᴴ * Y.val * U := congrArg Subtype.val he
    apply Subtype.ext
    have he'' := congrArg (fun Z : CMatrix ι ι => U * Z * Uᴴ) he'
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hr,
      Matrix.one_mul, Matrix.mul_one] using he''
  intro Y hY
  obtain ⟨X, hX⟩ := LinearMap.surjective_of_injective hi (⟨Y, hY⟩ : S)
  exact ⟨X.val, X.property, congrArg Subtype.val hX⟩

/-- Exact commutant return under the very same operation. -/
theorem compression_commutes (S : Subalgebra ℂ (CMatrix ι ι))
    (U F : CMatrix ι ι) (h : IsEncoding U)
    (hclosed : ∀ X ∈ S, Uᴴ * X * U ∈ S)
    (hF : ∀ X ∈ S, F * X = X * F) :
    ∀ X ∈ S, (Uᴴ * F * U) * X = X * (Uᴴ * F * U) := by
  intro X hX
  obtain ⟨Y, hY, rfl⟩ := conjugation_onto S U h hclosed X hX
  have hr : U * Uᴴ = 1 := mul_eq_one_comm.mp (show Uᴴ * U = 1 from h)
  calc
    (Uᴴ * F * U) * (Uᴴ * Y * U) = (Uᴴ * (F * Y)) * U := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hr, Matrix.one_mul]
    _ = (Uᴴ * (Y * F)) * U := by rw [hF Y hY]
    _ = (Uᴴ * Y * U) * (Uᴴ * F * U) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hr, Matrix.one_mul]

variable {A M : Type*} [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M]

def matterUnit (i j : A) : CMatrix (A × M) (A × M) :=
  Matrix.single i j (1 : ℂ) ⊗ₖ (1 : CMatrix M M)

private theorem matterUnit_mul_apply (i j : A) (X : CMatrix (A × M) (A × M))
    (a b : A) (m n : M) :
    (matterUnit (M := M) i j * X : CMatrix _ _) (a,m) (b,n) =
      if a = i then X (j,m) (b,n) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [matterUnit, Matrix.single, Matrix.of_apply, Matrix.one_apply, eq_comm]
  by_cases h : i = a <;> simp [h]

private theorem mul_matterUnit_apply (i j : A) (X : CMatrix (A × M) (A × M))
    (a b : A) (m n : M) :
    (X * matterUnit (M := M) i j : CMatrix _ _) (a,m) (b,n) =
      if b = j then X (a,m) (i,n) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [matterUnit, Matrix.single, Matrix.of_apply, Matrix.one_apply, eq_comm]
  by_cases h : j = b <;> simp [h]

/-- Commuting with all matter matrix units forces a literal mediator factor. -/
theorem factor_from_matter_units [Nonempty A] (X : CMatrix (A × M) (A × M))
    (hcomm : ∀ i j : A, X * matterUnit i j = matterUnit i j * X) :
    ∃ G : CMatrix M M, X = (1 : CMatrix A A) ⊗ₖ G := by
  let a₀ : A := Classical.choice inferInstance
  refine ⟨fun m n => X (a₀,m) (a₀,n), ?_⟩
  ext ⟨a,m⟩ ⟨b,n⟩
  change X (a,m) (b,n) = (1 : CMatrix A A) a b * X (a₀,m) (a₀,n)
  by_cases hab : a = b
  · subst b
    have he := congrArg (fun Y : CMatrix (A × M) (A × M) => Y (a,m) (a₀,n)) (hcomm a a₀)
    simpa only [mul_matterUnit_apply, matterUnit_mul_apply, if_pos rfl,
      Matrix.one_apply_eq, one_mul] using he
  · have he := congrArg (fun Y : CMatrix (A × M) (A × M) => Y (a,m) (b,n)) (hcomm b b)
    simpa only [mul_matterUnit_apply, matterUnit_mul_apply, if_pos rfl, if_neg hab,
      Matrix.one_apply_ne hab, zero_mul] using he

/-- The original product preparation cannot write matter information into a
mediator effect in the commutant. The return uses the ordinary Born trace. -/
theorem product_expectation_independent [Nonempty A]
    (S : Subalgebra ℂ (CMatrix (A × M) (A × M)))
    (U : CMatrix (A × M) (A × M)) (h : IsEncoding U)
    (hclosed : ∀ X ∈ S, Uᴴ * X * U ∈ S)
    (hmat : ∀ i j : A, matterUnit i j ∈ S)
    (F σ : CMatrix M M)
    (hF : ∀ X ∈ S, ((1 : CMatrix A A) ⊗ₖ F) * X = X * ((1 : CMatrix A A) ⊗ₖ F))
    (ρ τ : Density A) :
    Matrix.trace (((1 : CMatrix A A) ⊗ₖ F) * (U * (ρ.matrix ⊗ₖ σ) * Uᴴ)) =
    Matrix.trace (((1 : CMatrix A A) ⊗ₖ F) * (U * (τ.matrix ⊗ₖ σ) * Uᴴ)) := by
  obtain ⟨G, hG⟩ := factor_from_matter_units
    (Uᴴ * ((1 : CMatrix A A) ⊗ₖ F) * U)
    (fun i j => compression_commutes S U _ h hclosed hF _ (hmat i j))
  simp only [trace_encoded_pairing, hG, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.trace_kronecker, ρ.trace_one, τ.trace_one]

end SixBirdsQGGR.Mediation.ClassicalAccessSeparation

#print axioms SixBirdsQGGR.Mediation.ClassicalAccessSeparation.conjugation_onto
#print axioms SixBirdsQGGR.Mediation.ClassicalAccessSeparation.compression_commutes
#print axioms SixBirdsQGGR.Mediation.ClassicalAccessSeparation.factor_from_matter_units
#print axioms SixBirdsQGGR.Mediation.ClassicalAccessSeparation.product_expectation_independent
