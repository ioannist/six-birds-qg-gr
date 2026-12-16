import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Commuting3B3

/-! Right clock insertion detects overlap of two terminal columns on the
complement of the prepared support, at a label of opposite reached order. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Defect3B3

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Uncond (columnBlock)
open HeadlineShadowGQuantumB2NativeComponents (outputOrderSign)
open HeadlineShadowGQuantumB2NativeComponentsClose (reachedOrderReflection)

open private clock_block_mul clockBranch clockSplit_right_block from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll
open private population_of_matrix_unit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem wrong_order_column_kills_preparation (ctx : QuantumContext B)
    (f : Bus B → ℂ)
    (hReached : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = ctx.ω.matrix ⊗ₖ Matrix.diagonal f)
    (k i : Bus B) (hSign : (if k.1 = 0 then (1 : ℂ) else -1) ≠ f i) :
    columnBlock ctx.T k i * ctx.ω.matrix = 0 := by
  let A : Gate B := ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  let F : Gate B := (1 : PMat) ⊗ₖ Matrix.diagonal f
  let Z : Gate B := outputOrderSign Prod.fst
  have hAF : A * F = ctx.ω.matrix ⊗ₖ Matrix.diagonal f := by
    simp only [A, F, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hIntertwine : Z * (ctx.T * A) = (ctx.T * A) * F := by
    calc
      _ = ctx.T * (reachedOrderReflection ctx * A) := by
        simp only [reachedOrderReflection, ← Matrix.mul_assoc]
        rw [(ctx.hG_unit _ ctx.hT_mem).2, Matrix.one_mul]
      _ = _ := by
        rw [show reachedOrderReflection ctx * A = _ from hReached, ← hAF, Matrix.mul_assoc]
  have hF : F = Matrix.diagonal (fun x : Whole (Bus B) => f x.2) := by
    ext ⟨p, x⟩ ⟨q, y⟩
    by_cases hp : p = q <;> by_cases hx : x = y <;>
      simp [F, Matrix.kroneckerMap_apply, hp, hx]
  have hBlock (x : Bus B) : columnBlock A x i = if x = i then ctx.ω.matrix else 0 := by
    ext p q
    by_cases h : x = i <;> simp [A, columnBlock, Matrix.kroneckerMap_apply, h]
  have hTA : columnBlock (ctx.T * A) k i = columnBlock ctx.T k i * ctx.ω.matrix := by
    rw [clock_block_mul, Finset.sum_eq_single i]
    · rw [hBlock, if_pos rfl]
    · intro x _ hx
      rw [hBlock, if_neg hx, Matrix.mul_zero]
    · simp
  rw [← hTA]
  ext p q
  have h := congrArg (fun M : Gate B => M (p, k) (q, i)) hIntertwine
  change (Z * (ctx.T * A)) (p, k) (q, i) = ((ctx.T * A) * F) (p, k) (q, i) at h
  rw [show Z = Matrix.diagonal (fun x : Whole (Bus B) => if x.2.1 = 0 then 1 else -1) by rfl,
    hF, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  change (ctx.T * A) (p, k) (q, i) = 0
  exact (mul_eq_zero.mp (show ((if k.1 = 0 then (1 : ℂ) else -1) - f i) *
    (ctx.T * A) (p, k) (q, i) = 0 by linear_combination h)).resolve_left (sub_ne_zero.mpr hSign)

/-- The native population pairing at an opposite-order label factors into
clock mass on the preparation complement and overlap of two terminal blocks. -/
theorem r3_3B3_clock_population_of_wrong_order_null_overlap (ctx : QuantumContext B)
    (f : Bus B → ℂ)
    (hReached : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = ctx.ω.matrix ⊗ₖ Matrix.diagonal f)
    (P S : PMat) (hP : P.IsHermitian) (hComplement : ctx.ω.matrix * S + P = 1)
    (k i j : Bus B)
    (hi : (if k.1 = 0 then (1 : ℂ) else -1) ≠ f i)
    (hj : (if k.1 = 0 then (1 : ℂ) else -1) ≠ f j)
    (η : ℂ) (hMass : P * (clockBranch ctx i * ctx.ω.matrix * (clockBranch ctx j)ᴴ) * P = η • P) :
    (compressedEffect ctx.ω.matrix (ctx.T * sharedTemporalOp ctx.LA ctx.LB) k *
      Matrix.single i j 1).trace =
      η * (columnBlock ctx.T k i * (columnBlock ctx.T k j)ᴴ).trace := by
  let Mi := columnBlock ctx.T k i
  let Mj := columnBlock ctx.T k j
  let Ri := clockBranch ctx i
  let Rj := clockBranch ctx j
  have hFix (x : Bus B) (hx : (if k.1 = 0 then (1 : ℂ) else -1) ≠ f x) :
      columnBlock ctx.T k x * P = columnBlock ctx.T k x := by
    have hZero := wrong_order_column_kills_preparation ctx f hReached k x hx
    calc
      _ = columnBlock ctx.T k x * (ctx.ω.matrix * S + P) := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, hZero, Matrix.zero_mul, zero_add]
      _ = _ := by rw [hComplement, Matrix.mul_one]
  have hMi : Mi * P = Mi := hFix i hi
  have hMj : P * Mjᴴ = Mjᴴ := by
    simpa only [Matrix.conjTranspose_mul, hP.eq] using
      congrArg Matrix.conjTranspose (hFix j hj)
  rw [population_of_matrix_unit]
  change (columnBlock (ctx.T * sharedTemporalOp ctx.LA ctx.LB) k i * ctx.ω.matrix *
    (columnBlock (ctx.T * sharedTemporalOp ctx.LA ctx.LB) k j)ᴴ).trace = _
  rw [clockSplit_right_block, clockSplit_right_block, Matrix.conjTranspose_mul]
  change ((Mi * Ri) * ctx.ω.matrix * (Rjᴴ * Mjᴴ)).trace = _
  calc
    _ = (((Mi * P) * Ri) * ctx.ω.matrix * (Rjᴴ * (P * Mjᴴ))).trace := by rw [hMi, hMj]
    _ = (Mi * (P * (Ri * ctx.ω.matrix * Rjᴴ) * P) * Mjᴴ).trace := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      change P * (Ri * ctx.ω.matrix * Rjᴴ) * P = η • P at hMass
      rw [hMass, Matrix.mul_smul, Matrix.smul_mul, hMi, Matrix.trace_smul, smul_eq_mul]

/-- A phase-free, opposite-order pair with nonzero rotated clock mass and
nonzero terminal overlap is excluded by admission of the single word `T D`. -/
theorem r3_3B3_no_terminal_of_clock_rotated_null_overlap (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ x, X x x = 0) ∧ (H * X).trace = 0)
    (f : Bus B → ℂ)
    (hReached : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = ctx.ω.matrix ⊗ₖ Matrix.diagonal f)
    (P S : PMat) (hP : P.IsHermitian) (hComplement : ctx.ω.matrix * S + P = 1)
    (k i j : Bus B) (hij : i ≠ j) (hPhase : H j i = 0)
    (hi : (if k.1 = 0 then (1 : ℂ) else -1) ≠ f i)
    (hj : (if k.1 = 0 then (1 : ℂ) else -1) ≠ f j)
    (η : ℂ) (hMass : P * (clockBranch ctx i * ctx.ω.matrix * (clockBranch ctx j)ᴴ) * P = η • P)
    (hMassNe : η ≠ 0) (hOverlap : (columnBlock ctx.T k i * (columnBlock ctx.T k j)ᴴ).trace ≠ 0) :
    False := by
  have hProbe : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single i j 1) := by
    apply (hKern _).mpr
    constructor
    · intro x
      have hx : ¬ (i = x ∧ j = x) := fun h => hij (h.1.trans h.2.symm)
      simp [hx]
    · simp [Matrix.trace_mul_single, hPhase]
  have hWord := ctx.hG_mul _ ctx.hT_mem _ ctx.hD_mem
  have hRead := (ctx.hAnn _ hWord _ hProbe).2 k
  rw [r3_3B3_clock_population_of_wrong_order_null_overlap ctx f hReached P S hP hComplement
    k i j hi hj η hMass] at hRead
  exact (mul_ne_zero hMassNe hOverlap) hRead

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Defect3B3
