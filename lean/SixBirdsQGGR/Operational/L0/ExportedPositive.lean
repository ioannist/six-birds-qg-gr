import SixBirdsQGGR.Operational.L0.ExportedMemory

/-! Native exported output is positive by a constructed encoding of the
independently specified shared input and recognized scalar geometry. The
encoding preserves both terminal memories and the external shared coherence. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.Operational.History.ExportedMemory
open Process Wiring
variable {α β α' β' γ H K : Type*}
  [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [Fintype γ]
  [Fintype H] [Fintype K]

def encoding [DecidableEq γ] (ψ : Qubit → ℂ)
    (A : CMatrix (α' × Qubit) (α × Qubit))
    (B : CMatrix (β' × Qubit) (β × Qubit)) :
    CMatrix (Out α' β' γ) (((α × β) × γ) × Qubit) :=
  fun p x => if x.1.2 = p.1.2 ∧ x.2 = p.2.2 then path ψ A B p x.1.1 else 0

theorem single_representation [DecidableEq γ] (s : Data) (ψ : Qubit → ℂ)
    (A : CMatrix (α' × Qubit) (α × Qubit))
    (B : CMatrix (β' × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    single s ψ A B σ = encoding (γ := γ) ψ A B * (σ ⊗ₖ matrix s) *
      (encoding (γ := γ) ψ A B).conjTranspose := by
  ext p q
  simp [single,encoding,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply,Fintype.sum_prod_type,Finset.sum_mul,
    apply_ite,ite_mul,mul_ite,ite_and]
  have hc := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (u : α × β) (v : α × β) =>
      path ψ A B p u * (σ (u,p.1.2) (v,q.1.2) * matrix s p.2.2 q.2.2) *
        star (path ψ A B q v))
  simp only [Fintype.sum_prod_type, ← starRingEnd_apply] at hc
  rw [← hc]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  have hw : weight s p.2.2 q.2.2 = matrix s p.2.2 q.2.2 := rfl
  rw [hw]
  ring

theorem single_positive (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (A : CMatrix (α' × Qubit) (α × Qubit))
    (B : CMatrix (β' × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (hσ : σ.PosSemidef) :
    (single s ψ A B σ).PosSemidef := by
  classical
  rw [single_representation]
  exact (hσ.kronecker ((positive_iff_matrix s).mp hs)).mul_mul_conjTranspose_same _

theorem family_positive (s : Data) (hs : Positive s) (ψ : Qubit → ℂ)
    (A : H → CMatrix (α' × Qubit) (α × Qubit))
    (B : K → CMatrix (β' × Qubit) (β × Qubit))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (hσ : σ.PosSemidef) :
    (family s ψ A B σ).PosSemidef := by
  exact Matrix.posSemidef_sum _ (fun h _ => Matrix.posSemidef_sum _
    (fun k _ => single_positive s hs ψ (A h) (B k) σ hσ))

end SixBirdsQGGR.Operational.History.ExportedMemory
