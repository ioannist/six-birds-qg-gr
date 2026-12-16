import SixBirdsQGGR.Mediation.Classification

/-! A correlated spectator can test the full local response of a single
native matter–mediator interaction. All identities keep the whole output
matter register and retain the order of the two tensor factors. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker

namespace SixBirdsQGGR.Mediation.SpanningMatterReadout

variable {A B M : Type*} [Fintype A] [Fintype B] [Fintype M]

/-- Take a matrix block indexed by the untouched matter register. -/
def spectatorBlock (R : CMatrix (A × B) (A × B)) (b d : B) : CMatrix A A :=
  fun a c => R (a,b) (c,d)

/-- Every local matrix is in the span of the spectator-indexed blocks. -/
def SpansLocal (R : CMatrix (A × B) (A × B)) : Prop :=
  Submodule.span ℂ (Set.range (fun p : B × B => spectatorBlock R p.1 p.2)) = ⊤

/-- The action on the first matter register and mediator leaves the second
matter index untouched, with the physical order A,B,M. -/
def localLift [DecidableEq B] (U : CMatrix (A × M) (A × M)) :
    CMatrix ((A × B) × M) ((A × B) × M) :=
  fun i j => if i.1.2 = j.1.2 then U (i.1.1,i.2) (j.1.1,j.2) else 0

private def localResponse (U : CMatrix (A × M) (A × M)) (S : CMatrix M M) :
    CMatrix A A →ₗ[ℂ] CMatrix A A where
  toFun X := partialTraceRight (U * (X ⊗ₖ S) * Uᴴ)
  map_add' X Y := by
    ext i j
    simp [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, partialTraceRight,
      Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
      partialTraceRight, smul_eq_mul, Finset.mul_sum]

/-- Tracing the mediator and taking a spectator block commutes with the
ordinary local unitary response on that block. -/
theorem actual_block_response [DecidableEq B]
    (R : CMatrix (A × B) (A × B)) (U : CMatrix (A × M) (A × M))
    (S : CMatrix M M) (b d : B) :
    spectatorBlock (partialTraceRight (localLift U * (R ⊗ₖ S) * (localLift U)ᴴ)) b d =
      partialTraceRight (U * (spectatorBlock R b d ⊗ₖ S) * Uᴴ) := by
  classical
  ext i j
  simp [spectatorBlock, partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
    localLift, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, ite_mul,
    apply_ite, Finset.sum_mul]

/-- Original full matter blindness for a mediator direction forces the
response to vanish for every local input when the spectator blocks span. -/
theorem spanning_blocks_force_local_blindness [DecidableEq B]
    (R : CMatrix (A × B) (A × B)) (hR : SpansLocal R)
    (U : CMatrix (A × M) (A × M)) (S : CMatrix M M)
    (hidden : partialTraceRight (localLift U * (R ⊗ₖ S) * (localLift U)ᴴ) = 0)
    (X : CMatrix A A) :
    partialTraceRight (U * (X ⊗ₖ S) * Uᴴ) = 0 := by
  let response := localResponse U S
  have sub : Submodule.span ℂ (Set.range (fun p : B × B => spectatorBlock R p.1 p.2)) ≤
      LinearMap.ker response := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨b,d⟩, rfl⟩
    change partialTraceRight (U * (spectatorBlock R b d ⊗ₖ S) * Uᴴ) = 0
    rw [← actual_block_response _ _ _ b d, hidden]
    rfl
  have hx : X ∈ Submodule.span ℂ (Set.range (fun p : B × B => spectatorBlock R p.1 p.2)) := by
    rw [show _ = ⊤ from hR]
    trivial
  exact sub hx

/-- Commuting with every local matrix forces a tensor identity on that
register. Diagonal and off-diagonal matrix units detect the full commutant. -/
theorem local_matrix_commutant [DecidableEq A] [DecidableEq M] [Nonempty A]
    (W : CMatrix (A × M) (A × M))
    (h : ∀ E : CMatrix A A, Commute (E ⊗ₖ (1 : CMatrix M M)) W) :
    ∃ V : CMatrix M M, W = (1 : CMatrix A A) ⊗ₖ V := by
  let a₀ : A := Classical.choice ‹Nonempty A›
  refine ⟨fun i j => W (a₀,i) (a₀,j), ?_⟩
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases same : x = y
  · subst y
    have eq := congrArg (fun P : CMatrix (A × M) (A × M) => P (x,i) (a₀,j))
      (h (Matrix.single x a₀ 1)).eq
    simpa [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.single, Fintype.sum_prod_type, ite_mul, mul_ite] using eq.symm
  · have eq := congrArg (fun P : CMatrix (A × M) (A × M) => P (x,i) (y,j))
      (h (Matrix.single x x 1)).eq
    simpa [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.single, Fintype.sum_prod_type, ite_mul, mul_ite, same, Ne.symm same] using eq

end SixBirdsQGGR.Mediation.SpanningMatterReadout

#print axioms SixBirdsQGGR.Mediation.SpanningMatterReadout.actual_block_response
#print axioms SixBirdsQGGR.Mediation.SpanningMatterReadout.spanning_blocks_force_local_blindness
#print axioms SixBirdsQGGR.Mediation.SpanningMatterReadout.local_matrix_commutant
