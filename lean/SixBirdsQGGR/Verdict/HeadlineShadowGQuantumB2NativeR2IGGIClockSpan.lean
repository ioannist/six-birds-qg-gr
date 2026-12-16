import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIClosing

/-! Signed order effects on the exact strict-phase kernel. -/

noncomputable section
set_option autoImplicit false

open scoped Classical Kronecker Matrix

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIClockSpan

open Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2GraphDispatch

open private matterBlock from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private theorem orderSign_sum : (outputOrderSign Prod.fst : Gate B) =
    ∑ k : Label B, (if k.1 = 0 then (1 : ℂ) else -1) •
      ((1 : Matter) ⊗ₖ Matrix.single k k 1) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [outputOrderSign, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hp : p = q
  · subst q
    by_cases hi : i = j
    · subst j
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [hki]
      · simp
    · simp only [Prod.mk.injEq, hi, and_false, if_false]
      symm
      apply Finset.sum_eq_zero
      intro k _
      have hn : ¬ (k = i ∧ k = j) := fun h => hi (h.1.symm.trans h.2)
      simp [hn]
  · simp [hp]

omit [Nonempty B] in
private theorem order_block_trace (ω : Matter) (W : Gate B) (r s : Label B) :
    (ω * matterBlock (Wᴴ * outputOrderSign Prod.fst * (W : Gate B)) s r).trace =
      ∑ k : Label B, (if k.1 = 0 then (1 : ℂ) else -1) * compressedEffect ω W k s r := by
  let Z : Gate B := outputOrderSign Prod.fst
  let P (k : Label B) : Gate B := (1 : Matter) ⊗ₖ Matrix.single k k 1
  let sg (k : Label B) : ℂ := if k.1 = 0 then 1 else -1
  have hPull : Wᴴ * Z * W =
      ∑ k : Label B, sg k • (Wᴴ * P k * W) := by
    rw [show Z = outputOrderSign Prod.fst from rfl, orderSign_sum, Matrix.mul_sum, Matrix.sum_mul]
    simp only [sg, P, Matrix.mul_smul, Matrix.smul_mul]
  have hEntry (p q : Path) : ((Wᴴ * Z * W : Gate B) (q, s) (p, r)) =
      ∑ k : Label B, sg k * (Wᴴ * P k * W : Gate B) (q, s) (p, r) := by
    rw [hPull]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  change (∑ p : Path, ∑ q : Path,
    ω p q * ((Wᴴ * Z * W : Gate B) (q, s) (p, r))) = _
  simp_rw [hEntry, Finset.mul_sum]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset Path))
    (t := (Finset.univ : Finset (Label B)))]
  apply Finset.sum_congr rfl
  intro k _
  change (∑ p : Path, ∑ q : Path, ω p q * (sg k * (Wᴴ * P k * W : Gate B) (q, s) (p, r))) =
    sg k * ∑ p : Path, ∑ q : Path, ω p q * (Wᴴ * P k * W : Gate B) (q, s) (p, r)
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  exact mul_left_comm _ _ _

/-- At a missing phase edge, the pulled-back order blocks of all signed
words lie in the trace annihilator of the same preparation. The identity
cannot lie in their span, including for a singular preparation. -/
theorem ctx_order_effect_span_excludes_one (ctx : QuantumContext B) (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r s : Label B) (hrs : r ≠ s) (hPhase : H s r = 0) :
    (1 : Matter) ∉ Submodule.span ℂ
      (Set.range fun W : ctx.G => matterBlock ((W : Gate B)ᴴ * outputOrderSign Prod.fst * (W : Gate B)) s r) := by
  let X := matUnit r s
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    apply (hk X).mpr
    refine ⟨fun i => ?_, ?_⟩
    · simp [X, matUnit, show ¬ (i = r ∧ i = s) from fun h => hrs (h.1.symm.trans h.2)]
    · simpa only [X, trace_mul_matUnit] using hPhase
  let L : Matter →ₗ[ℂ] ℂ :=
    { toFun := fun M => (ctx.ω.matrix * M).trace
      map_add' := fun M N => by simp only [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c M => by simp only [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  have hSpan : Submodule.span ℂ
      (Set.range fun W : ctx.G => matterBlock ((W : Gate B)ᴴ * outputOrderSign Prod.fst * (W : Gate B)) s r)
      ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨W, rfl⟩
    apply LinearMap.mem_ker.mpr
    change (ctx.ω.matrix * matterBlock ((W : Gate B)ᴴ * outputOrderSign Prod.fst * (W : Gate B)) s r).trace = 0
    rw [order_block_trace]
    apply Finset.sum_eq_zero
    intro k _
    have hp := (ctx.hAnn W W.property X hX).2 k
    rw [show X = matUnit r s from rfl, trace_mul_matUnit] at hp
    rw [hp, mul_zero]
  intro hOne
  have h := LinearMap.mem_ker.mp (hSpan hOne)
  change (ctx.ω.matrix * 1).trace = 0 at h
  rw [Matrix.mul_one, ctx.ω.trace_one] at h
  exact one_ne_zero h

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIClockSpan
