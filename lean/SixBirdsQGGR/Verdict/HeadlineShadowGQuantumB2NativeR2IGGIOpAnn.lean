import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIPosDef

/-! Full signed matter and population annihilators of a strict shadow kernel. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Classical Kronecker Matrix

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIOpAnn

open Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch

open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private trace_kronecker_pairing trace_partialTrace_pairing from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Master

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Pull an observable back through one word and contract the mediator
indices against the actual kernel probe. -/
def operatorEffect (W : Gate B) (X : BusMat B) (O : Gate B) : Matter :=
  ∑ r : Label B, ∑ s : Label B, X r s • matterBlock (Wᴴ * O * W) s r

omit [Nonempty B] in
theorem operatorEffect_matUnit (W : Gate B) (O : Gate B) (r s : Label B) :
    operatorEffect W (matUnit r s) O = matterBlock (Wᴴ * O * W) s r := by
  rw [operatorEffect, Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp [matUnit]
    · intro k _ hne
      simp [matUnit, hne]
    · simp
  · intro j _ hne
    exact Finset.sum_eq_zero fun k _ => by simp [matUnit, hne]
  · simp

/-- All signed responses pair with the very same preparation. -/
def operatorKernelSpan (ctx : QuantumContext B) : Submodule ℂ Matter :=
  Submodule.span ℂ (Set.range fun
    (p : ctx.G × {X : BusMat B // InQuantumShadowKernel ctx.ω.matrix ctx.T X} ×
      (Matter × (Label B → ℂ))) =>
    operatorEffect p.1 p.2.1
      ((p.2.2.1 ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal p.2.2.2)))

/-- Every missing edge contributes its full pulled-back matter and population
coefficients. The complex kernel permits the matrix unit directly. -/
theorem ctx_missing_edge_operatorEffect_mem (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (r s : Label B) (hrs : r ≠ s) (hMissing : H s r = 0)
    (M : Matter) (f : Label B → ℂ) :
    matterBlock (Wᴴ * ((M ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal f)) * W) s r ∈
      operatorKernelSpan ctx := by
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit r s) := by
    refine (hk _).mpr ⟨fun i => ?_, by rwa [trace_mul_matUnit]⟩
    simp [matUnit, show ¬ (i = r ∧ i = s) from fun e => hrs (e.1.symm.trans e.2)]
  rw [← operatorEffect_matUnit]
  exact Submodule.subset_span ⟨(⟨W, hW⟩, ⟨matUnit r s, hX⟩, M, f), rfl⟩

omit [Nonempty B] in
theorem trace_operatorEffect (ω : Matter) (W : Gate B) (X : BusMat B) (O : Gate B) :
    (ω * operatorEffect W X O).trace = (O * (W * (ω ⊗ₖ X) * Wᴴ)).trace := by
  let A := Wᴴ * O * W
  have hTrace : (O * (W * (ω ⊗ₖ X) * Wᴴ)).trace = (A * (ω ⊗ₖ X)).trace := by
    calc
      _ = ((O * (W * (ω ⊗ₖ X))) * Wᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Wᴴ * (O * (W * (ω ⊗ₖ X)))).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [A, Matrix.mul_assoc]
  rw [hTrace, trace_kronecker_pairing]
  simp only [operatorEffect, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  change (∑ r : Label B, ∑ s : Label B, X r s *
    ∑ p : Path, ∑ q : Path, ω p q * A (q,s) (p,r)) =
      ∑ s : Label B, ∑ r : Label B, (∑ q : Path, ∑ p : Path,
        ω p q * A (q,s) (p,r)) * X r s
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_comm, Finset.sum_comm]

omit [Nonempty B] in
private theorem trace_population_observable (f : Label B → ℂ) (Y : Gate B) :
    (((1 : Matter) ⊗ₖ Matrix.diagonal f) * Y).trace =
      ∑ i : Label B, f i * ∑ p : Path, Y (p,i) (p,i) := by
  have hdiag : (1 : Matter) ⊗ₖ Matrix.diagonal f =
      Matrix.diagonal (fun a : Whole (Label B) => f a.2) := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases h : p = q <;> by_cases he : i = j <;>
      simp [Matrix.kroneckerMap_apply, h, he]
  rw [hdiag]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [Fintype.sum_prod_type]
  change (∑ p : Path, ∑ i : Label B, f i * Y (p,i) (p,i)) = _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- Both components of `ctx.hAnn` annihilate the signed effect span. -/
theorem ctx_operatorKernelSpan_trace_zero (ctx : QuantumContext B) {A : Matter}
    (hA : A ∈ operatorKernelSpan ctx) : (ctx.ω.matrix * A).trace = 0 := by
  let L : Matter →ₗ[ℂ] ℂ :=
    { toFun := fun M => (ctx.ω.matrix * M).trace
      map_add' := fun M N => by simp only [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c M => by simp only [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  have hLe : operatorKernelSpan ctx ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨W, hW⟩, ⟨X, hX⟩, M, f⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    change (ctx.ω.matrix * operatorEffect W X
      ((M ⊗ₖ (1 : BusMat B)) + ((1 : Matter) ⊗ₖ Matrix.diagonal f))).trace = 0
    rw [trace_operatorEffect, Matrix.add_mul, Matrix.trace_add, trace_partialTrace_pairing,
      trace_population_observable]
    have h := ctx.hAnn W hW X hX
    rw [h.1, Matrix.mul_zero, Matrix.trace_zero, zero_add]
    apply Finset.sum_eq_zero
    intro k _
    rw [← compressedEffect_trace_eq_diag_sum, h.2 k, mul_zero]
  exact LinearMap.mem_ker.mp (hLe hA)

/-- Trace normalization excludes the identity from the full operator
annihilator, with no restriction on the preparation rank or signed blocks. -/
theorem ctx_operatorKernelSpan_excludes_one (ctx : QuantumContext B) :
    (1 : Matter) ∉ operatorKernelSpan ctx := by
  intro hOne
  have h := ctx_operatorKernelSpan_trace_zero ctx hOne
  rw [Matrix.mul_one, ctx.ω.trace_one] at h
  exact one_ne_zero h

/-- The rank bound used by finite exact elimination of the signed equations. -/
theorem ctx_operatorKernelSpan_finrank_le_fifteen (ctx : QuantumContext B) :
    Module.finrank ℂ (operatorKernelSpan ctx) ≤ 15 := by
  have hProper : operatorKernelSpan ctx ≠ ⊤ := by
    intro h
    exact ctx_operatorKernelSpan_excludes_one ctx (h.symm ▸ Submodule.mem_top)
  have hLt : Module.finrank ℂ (operatorKernelSpan ctx) < Module.finrank ℂ Matter :=
    Submodule.finrank_lt hProper
  have hDim : Module.finrank ℂ Matter = 16 := by
    simp [Matter, CMatrix, FixedMediatorWords.Path, Module.finrank_matrix, Fintype.card_prod]
  omega

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIOpAnn
