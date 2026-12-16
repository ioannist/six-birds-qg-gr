import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CClockNonFlipClose

/-!
# `V2.V.ROWS.Q.1C` Universal Unweighted `hCompare` Sector Kernel, `D * W * D` Cross-Order
Commutation, and Exact `ℚ(i)` Infinite-Group Two-Sided `ClockNonFlip` Single-Site Obstruction

Strictly additive Lean 4 module under
`WAVE-20261205B-1C-CELL1-CLOCK-NONFLIP-WHOLE-CELL-CLOSE-NEON`
(`V2.V.ROWS.Q.1C`, route `ROUTE-R1-1C-SIGNED-WITNESS`, frozen 2-cell partition
`R1_1C_CLOCK_FLIP_2CELL_V2`, Launch `2/3`), importing ONLY frozen verified `#242`
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CClockNonFlipClose` with ZERO edits to
any frozen file and strictly standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.

Establishes four self-contained theorems (ZERO unpaid callbacks):

1. **Universal Unweighted `hCompare` & `(S, S^c)` Sector Kernel (`r1_1c_hCompare_sector_ker`):**
   Across EVERY finite nonempty bus `B`, EVERY faithful mixed–mixed Strict-B2 `QuantumContext B`
   (`σ.det ≠ 0, τ.det ≠ 0, ω = σ ⊗ₖ τ`), EVERY commuting involution `K` (`K.IsHermitian`,
   `Commute K ω`, `K * K * ω = ω`), and EVERY sign map `f` (`f i = ±1`, `f (0, b) = -f (1, b)`):
   - cancels invertible `ω ⊗ₖ 1` to obtain unweighted `reachedOrderReflection ctx = K ⊗ₖ Matrix.diagonal f`
     and `K * K = 1`,
   - proves EVERY compressed effect `compressedEffect ω T j` vanishes on `f i ≠ f k`,
   - proves `H` vanishes on `f i ≠ f k`, and
   - proves EVERY `matUnit i k` with `f i ≠ f k` — in particular `matUnit (0, b) (1, b)` and
     `matUnit (1, b) (0, b)` for EVERY `b : B` — unconditionally belongs to
     `InQuantumShadowKernel ctx.ω.matrix ctx.T`.

2. **Zero-`H`-Hypothesis Opposite-Order `ClockNonFlip` Population Annihilation
   (`r1_1c_nonflip_opp_order_pop`):**
   Combines `r1_1c_hCompare_sector_ker` with `#242`'s `r1_1c_nonflip_letter_pop_zero` so that
   across ALL `1C` instances, for EVERY `b : B` (with NO `H (1, b) (0, b) = 0` premise!), under
   `NonFlipB`, every `.siteA` letter `g` (`localLiftA g ∈ ctx.G`) and every output `r` satisfies
   `∑ a : Qubit, (g * ((ctx.LA 0 * σ * (ctx.LA 1)ᴴ) ⊗ₖ matUnit (0, b) (1, b)) * gᴴ) (a, r) (a, r) = 0`
   (and symmetrically for every `.siteB` letter `h` under `NonFlipA`).

3. **Universal `D * W * D` Cross-Order Edge Commutation Law (`r1_1c_DWD_cross_edge_comm`):**
   Across EVERY finite nonempty bus `B`, EVERY faithful mixed–mixed Strict-B2 `QuantumContext B`,
   EVERY `W ∈ ctx.G`, and EVERY cross-order pair `(i, j)` (`i.1 = 0, j.1 = 1`):
   the order-0 matter output `A₀` of `W * D` on the exact kernel probe
   `H j i • matUnit j i - H i j • matUnit i j` commutes with the joint relative clock:
   `(relClockA1C ctx ⊗ₖ relClockB1C ctx) * A₀ * (relClockA1C ctx ⊗ₖ relClockB1C ctx)ᴴ = A₀`.

4. **Exact `ℚ(i)` Infinite-Group Two-Sided `ClockNonFlip` Single-Site Colliding Obstruction &
   Simultaneous Triple Kill (`r1_1c_nonflip_local_col_kill` — FS13 at the Single-Site Level):**
   Constructs `NonFlipLocalColGroup ⊆ U(ℂ⁴ ⊗ ℂ⁴)` on `B = Fin 2` with faithful `σ = τ = diag(4/5, 1/5)`
   and exact `ℚ(i)` unitarily-similar non-proportional STRICT TWO-SIDED `ClockNonFlip` clocks
   `LA = LB = (((4+2i)/5) I ± ((1-2i)/5) X)` (`Tr(LA 0 * σ * LA 1ᴴ) = Tr(LB 0 * τ * LB 1ᴴ) = 3/5 ≠ 0`),
   proving:
   - `UA = localLiftA g_Y`, canonical clock arms `DA`, `DB`, and `D = sharedTemporalOp LA LB` all
     belong to the unitary group `NonFlipLocalColGroup` (with `UA * DA = DA * UA`),
   - EVERY element `W ∈ NonFlipLocalColGroup` satisfies 100% of `hAnn` (both matter and all 4
     populations) on the ENTIRE 11-dimensional `ker(X_{01})`,
   - yet `UA` has exact nonzero cross-order collision `(81/625, 16/25)` at output `(0, 0)`,
   - AND simultaneous triple exact `ℚ(i)` kill on the SAME witness:
     (i) adding mirror Bob letter `UB = localLiftB g_Y` causes `UA * D * UB * UA` and
         `UA * DB * UB * UA` to violate `hAnn_pop` at `(0, 0)` on `matUnit (0,0) (1,0)` at `-432/3125 ≠ 0`,
     (ii) weighted `hCompare` fails for `UA` at entry `384/625 ≠ 0`, and
     (iii) `UA` alone has explicit diagonal-nonzero kernel vector `X_diag ∈ InQuantumShadowKernel ω UA`
           with `X_diag (0,0) (0,0) = -1 ≠ 0` (native observable-span rank `≤ 4 = 2|B|`, not Strict B2).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CClockNonFlipFinish

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1CFinitePartition
open HeadlineShadowGQuantumB2NativeR1CCell1Close
open HeadlineShadowGQuantumB2NativeR1CClockNonFlipClose

private abbrev Label (B : Type) := Qubit × B
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev LocalGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Section 1: Universal Unweighted `hCompare` & `(S, S^c)` Sector Kernel -/

section UnweightedHCompare

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private lemma inv_of_kronecker_det_ne_zero (σ τ : QMat) (hσ : σ.det ≠ 0) (hτ : τ.det ≠ 0) :
    ∃ ωInv : Matter, (σ ⊗ₖ τ) * ωInv = 1 ∧ ωInv * (σ ⊗ₖ τ) = 1 := by
  have hUσ : IsUnit σ.det := isUnit_iff_ne_zero.mpr hσ
  have hUτ : IsUnit τ.det := isUnit_iff_ne_zero.mpr hτ
  refine ⟨σ⁻¹ ⊗ₖ τ⁻¹, ?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv σ hUσ, Matrix.mul_nonsing_inv τ hUτ,
      Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul σ hUσ, Matrix.nonsing_inv_mul τ hUτ,
      Matrix.one_kronecker_one]

omit [Fintype B] [Nonempty B] in
private lemma outputOrderSign_eq_kronecker_orderProj :
    outputOrderSign (Prod.fst : Label B → Qubit) =
      (1 : Matter) ⊗ₖ (orderProj (B := B) 0 - orderProj (B := B) 1) := by
  ext ⟨p1, x1⟩ ⟨p2, x2⟩
  by_cases hp : p1 = p2 <;> by_cases hx : x1 = x2
  · subst hp; subst hx
    rcases x1 with ⟨q, b⟩
    fin_cases q <;> simp [outputOrderSign, orderProj, Matrix.kroneckerMap_apply]
  · simp [outputOrderSign, orderProj, Matrix.kroneckerMap_apply, hx]
  · simp [outputOrderSign, orderProj, Matrix.kroneckerMap_apply, hp]
  · simp [outputOrderSign, orderProj, Matrix.kroneckerMap_apply, hp, hx]

omit [Fintype B] [Nonempty B] in
private lemma orderProj_add_eq_one :
    orderProj (B := B) 0 + orderProj (B := B) 1 = (1 : BusMat B) := by
  ext ⟨q1, b1⟩ ⟨q2, b2⟩
  fin_cases q1 <;> fin_cases q2 <;> by_cases hb : b1 = b2 <;>
    simp [orderProj, Matrix.one_apply, hb]

omit [Nonempty B] in
private lemma orderProj_mul_single_mul_orderProj (j : Label B) :
    orderProj (B := B) j.1 * Matrix.single j j (1 : ℂ) * orderProj (B := B) j.1 =
      Matrix.single j j (1 : ℂ) := by
  ext x y
  by_cases hx : x = j <;> by_cases hy : y = j
  · subst hx; subst hy
    simp [orderProj, Matrix.mul_diagonal]
  · subst hx; simp [orderProj, Matrix.mul_diagonal, Ne.symm hy]
  · subst hy; simp [orderProj, Matrix.mul_diagonal, hx, Ne.symm hx]
  · simp [orderProj, Matrix.mul_diagonal, Ne.symm hx]

/-- **THEOREM 1 (`hCompare_sector_ker`):**
Universal unweighted `hCompare` cancellation and `(S, S^c)` sector block-diagonality across
EVERY finite nonempty bus `B` and EVERY faithful mixed–mixed Strict-B2 `1C` `QuantumContext B`. -/
theorem hCompare_sector_ker
    (ctx : QuantumContext B) (σ τ : QMat)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (K : Matter) (f : Label B → ℂ) (H : BusMat B)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hComm : Commute K ctx.ω.matrix) (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    K * K = 1 ∧
    reachedOrderReflection ctx = K ⊗ₖ Matrix.diagonal f ∧
    (∀ j i k : Label B, f i ≠ f k → compressedEffect ctx.ω.matrix ctx.T j i k = 0) ∧
    (∀ i k : Label B, f i ≠ f k → H i k = 0) ∧
    (∀ i k : Label B, f i ≠ f k → InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i k)) ∧
    (∀ b : B, InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit (0, b) (1, b)) ∧
              InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit (1, b) (0, b))) := by
  obtain ⟨ωInv, hωR, _⟩ := inv_of_kronecker_det_ne_zero σ τ hDetσ hDetτ
  rw [← hω] at hωR
  have hKsq : K * K = 1 := by
    have h1 := congrArg (fun M => M * ωInv) hSq
    simpa only [Matrix.mul_assoc, hωR, Matrix.mul_one] using h1
  have hRefl : reachedOrderReflection ctx = K ⊗ₖ Matrix.diagonal f := by
    have h1 := congrArg (fun M => M * (ωInv ⊗ₖ (1 : BusMat B))) hCompare
    dsimp only at h1
    have hL : (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) * (ωInv ⊗ₖ (1 : BusMat B)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hωR, Matrix.mul_one, Matrix.one_kronecker_one]
    have hR : ((K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) * (ωInv ⊗ₖ (1 : BusMat B)) =
        K ⊗ₖ Matrix.diagonal f := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_assoc, hωR, Matrix.mul_one, Matrix.mul_one]
    rw [Matrix.mul_assoc, hL, Matrix.mul_one, hR] at h1
    exact h1
  let Qp : Matter := ((2 : ℂ)⁻¹) • ((1 : Matter) + K)
  let Qm : Matter := ((2 : ℂ)⁻¹) • ((1 : Matter) - K)
  have hQpAddQm : Qp + Qm = 1 := by
    ext p q; simp only [Qp, Qm, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]; ring
  have hQpSubQm : Qp - Qm = K := by
    ext p q; simp only [Qp, Qm, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul]; ring
  have hQpQm : Qp * Qm = 0 := by
    dsimp only [Qp, Qm]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hKsq]
    have hZ : ((1 : Matter) - K) + (K - 1) = 0 := by abel
    rw [hZ, smul_zero]
  have hQmQp : Qm * Qp = 0 := by
    dsimp only [Qp, Qm]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hKsq]
    have hZ : ((1 : Matter) + K) - (K + 1) = 0 := by abel
    rw [hZ, smul_zero]
  have hCommQp : Commute Qp ctx.ω.matrix := by
    show Qp * ctx.ω.matrix = ctx.ω.matrix * Qp
    simp only [Qp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hComm.eq]
  have hQmωQp : Qm * ctx.ω.matrix * Qp = 0 := by
    rw [Matrix.mul_assoc, ← hCommQp.eq, ← Matrix.mul_assoc, hQmQp, Matrix.zero_mul]
  have hQpωQm : Qp * ctx.ω.matrix * Qm = 0 := by
    rw [hCommQp.eq, Matrix.mul_assoc, hQpQm, Matrix.mul_zero]
  let projS : BusMat B := Matrix.diagonal fun i => if f i = 1 then (1 : ℂ) else 0
  let projSc : BusMat B := Matrix.diagonal fun i => if f i = 1 then (0 : ℂ) else 1
  have hProjAdd : projS + projSc = 1 := by
    ext i k
    by_cases h : i = k
    · subst h; by_cases hf1 : f i = 1 <;> simp [projS, projSc, hf1]
    · simp [projS, projSc, h]
  have hProjSub : projS - projSc = Matrix.diagonal f := by
    ext i k
    by_cases h : i = k
    · subst h
      rcases hf i with h1 | hm1
      · simp [projS, projSc, h1]
      · have hne : (-1 : ℂ) ≠ 1 := by norm_num
        simp [projS, projSc, hm1, hne]
    · simp [projS, projSc, h]
  have hTunit := ctx.hG_unit ctx.T ctx.hT_mem
  have hTadd : ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) 0) * ctx.T +
      ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) 1) * ctx.T = 1 := by
    calc
      ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) 0) * ctx.T +
          ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) 1) * ctx.T
          = ctx.Tᴴ * (((1 : Matter) ⊗ₖ orderProj (B := B) 0) +
              ((1 : Matter) ⊗ₖ orderProj (B := B) 1)) * ctx.T := by
            simp only [Matrix.mul_add, Matrix.add_mul]
      _ = ctx.Tᴴ * ((1 : Matter) ⊗ₖ (orderProj (B := B) 0 + orderProj (B := B) 1)) * ctx.T := by
            rw [Matrix.kronecker_add]
      _ = ctx.Tᴴ * ctx.T := by rw [orderProj_add_eq_one, Matrix.one_kronecker_one, Matrix.mul_one]
      _ = 1 := hTunit.1
  have hTsub : ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) 0) * ctx.T -
      ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) 1) * ctx.T =
      K ⊗ₖ Matrix.diagonal f := by
    have hEq : ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) 0) * ctx.T -
        ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) 1) * ctx.T =
        reachedOrderReflection ctx := by
      unfold reachedOrderReflection
      rw [outputOrderSign_eq_kronecker_orderProj]
      have hSubK : (1 : Matter) ⊗ₖ (orderProj (B := B) 0 - orderProj (B := B) 1) =
          (1 : Matter) ⊗ₖ orderProj (B := B) 0 - (1 : Matter) ⊗ₖ orderProj (B := B) 1 := by
        ext ⟨p1, x1⟩ ⟨p2, x2⟩; simp [Matrix.kroneckerMap_apply, mul_sub]
      rw [hSubK, Matrix.mul_sub, Matrix.sub_mul]
    rw [hEq, hRefl]
  have hP0_eq : ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) 0) * ctx.T =
      Qp ⊗ₖ projS + Qm ⊗ₖ projSc := by
    have hRHS : (1 : Gate B) + K ⊗ₖ Matrix.diagonal f =
        (2 : ℂ) • (Qp ⊗ₖ projS + Qm ⊗ₖ projSc) := by
      have h1 : (1 : Gate B) = (Qp + Qm) ⊗ₖ (projS + projSc) := by
        rw [hQpAddQm, hProjAdd, Matrix.one_kronecker_one]
      have h2 : K ⊗ₖ Matrix.diagonal f = (Qp - Qm) ⊗ₖ (projS - projSc) := by
        rw [hQpSubQm, hProjSub]
      rw [h1, h2]
      ext ⟨p1, x1⟩ ⟨p2, x2⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        smul_eq_mul]
      ring
    have hTwo : (2 : ℂ) • (ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) 0) * ctx.T) =
        (2 : ℂ) • (Qp ⊗ₖ projS + Qm ⊗ₖ projSc) := by
      rw [← hRHS, ← hTadd, ← hTsub]
      ext ⟨p1, x1⟩ ⟨p2, x2⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) hTwo
  have hP1_eq : ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) 1) * ctx.T =
      Qp ⊗ₖ projSc + Qm ⊗ₖ projS := by
    have hRHS : (1 : Gate B) - K ⊗ₖ Matrix.diagonal f =
        (2 : ℂ) • (Qp ⊗ₖ projSc + Qm ⊗ₖ projS) := by
      have h1 : (1 : Gate B) = (Qp + Qm) ⊗ₖ (projS + projSc) := by
        rw [hQpAddQm, hProjAdd, Matrix.one_kronecker_one]
      have h2 : K ⊗ₖ Matrix.diagonal f = (Qp - Qm) ⊗ₖ (projS - projSc) := by
        rw [hQpSubQm, hProjSub]
      rw [h1, h2]
      ext ⟨p1, x1⟩ ⟨p2, x2⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        smul_eq_mul]
      ring
    have hTwo : (2 : ℂ) • (ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) 1) * ctx.T) =
        (2 : ℂ) • (Qp ⊗ₖ projSc + Qm ⊗ₖ projS) := by
      rw [← hRHS, ← hTadd, ← hTsub]
      ext ⟨p1, x1⟩ ⟨p2, x2⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) hTwo
  have hEffZero : ∀ j i k : Label B, f i ≠ f k →
      compressedEffect ctx.ω.matrix ctx.T j i k = 0 := by
    intro j i k hne
    set A : Gate B := ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T
    let Pj : Gate B := ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) j.1) * ctx.T
    have hPA : Pj * A * Pj = A := by
      dsimp only [Pj, A]
      calc
        ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) j.1) * ctx.T *
            (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T) *
            (ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) j.1) * ctx.T)
            = ctx.Tᴴ * ((1 : Matter) ⊗ₖ orderProj (B := B) j.1) * (ctx.T * ctx.Tᴴ) *
              ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * (ctx.T * ctx.Tᴴ) *
              ((1 : Matter) ⊗ₖ orderProj (B := B) j.1) * ctx.T := by
              simp only [Matrix.mul_assoc]
        _ = ctx.Tᴴ * (((1 : Matter) ⊗ₖ orderProj (B := B) j.1) *
              ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *
              ((1 : Matter) ⊗ₖ orderProj (B := B) j.1)) * ctx.T := by
              rw [hTunit.2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                Matrix.one_mul, Matrix.one_mul, orderProj_mul_single_mul_orderProj]
    -- Let `Q_L`, `Q_R` be the matter projectors at bus indices `k` and `i` of `Pj`:
    let Q_at : Label B → Matter := fun x =>
      if j.1 = 0 then (if f x = 1 then Qp else Qm)
      else (if f x = 1 then Qm else Qp)
    have hPj_entry (p q : Path) (x y : Label B) :
        Pj (p, x) (q, y) = if x = y then Q_at x p q else 0 := by
      have hPj_form : Pj = if j.1 = 0 then Qp ⊗ₖ projS + Qm ⊗ₖ projSc else Qp ⊗ₖ projSc + Qm ⊗ₖ projS := by
        dsimp only [Pj]
        cases hq : j.1 using Fin.cases with
        | zero => simp [hP0_eq]
        | succ m =>
          have hm0 : m = 0 := Subsingleton.elim m 0
          subst hm0
          simp [hP1_eq]
      rw [hPj_form]
      by_cases hxy : x = y
      · subst hxy
        by_cases hj : j.1 = 0 <;> by_cases hfx : f x = 1 <;>
          simp [Q_at, projS, projSc, hj, hfx, Matrix.kroneckerMap_apply]
      · by_cases hj : j.1 = 0 <;>
          simp [Q_at, projS, projSc, hj, hxy, Matrix.kroneckerMap_apply]
    let Mik : Matter := fun p q => A (p, i) (q, k)
    have hMik_eq : Mik = Q_at i * Mik * Q_at k := by
      ext p q
      have hEnt := congrFun (congrFun hPA.symm (p, i)) (q, k)
      change Mik p q = (Pj * A * Pj) (p, i) (q, k) at hEnt
      rw [hEnt]
      simp only [Matrix.mul_apply]
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
      have hR : ∀ r : Path,
          (∑ y : Label B, (∑ z : Whole (Label B), Pj (p, i) z * A z (r, y)) * Pj (r, y) (q, k)) =
          (∑ s : Path, Q_at i p s * Mik s r) * Q_at k r q := by
        intro r
        rw [Finset.sum_eq_single k]
        · rw [hPj_entry r q k k, if_pos rfl]
          congr 1
          rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single i]
          · rw [hPj_entry p s i i, if_pos rfl]
          · intro x _ hx; rw [hPj_entry p s i x, if_neg (Ne.symm hx), zero_mul]
          · intro hm; exact (hm (Finset.mem_univ i)).elim
        · intro y _ hy; rw [hPj_entry r q y k, if_neg hy, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ k)).elim
      simp_rw [hR]
    have hEff_tr : compressedEffect ctx.ω.matrix ctx.T j i k = (ctx.ω.matrix * Mik).trace := by
      simp only [compressedEffect, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Mik, A]
    rw [hEff_tr, hMik_eq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    have hKill : Q_at k * ctx.ω.matrix * Q_at i = 0 := by
      rcases hf i with hi | hi <;> rcases hf k with hk | hk
      · exact (hne (hi.trans hk.symm)).elim
      · have hne1 : f k ≠ 1 := by rw [hk]; norm_num
        by_cases hj : j.1 = 0 <;> simp [Q_at, hi, hne1, hj, hQpωQm, hQmωQp]
      · have hne1 : f i ≠ 1 := by rw [hi]; norm_num
        by_cases hj : j.1 = 0 <;> simp [Q_at, hne1, hk, hj, hQpωQm, hQmωQp]
      · exact (hne (hi.trans hk.symm)).elim
    rw [hKill, Matrix.zero_mul, Matrix.trace_zero]
  have hMatUnitKer : ∀ i k : Label B, f i ≠ f k →
      InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i k) := by
    intro i k hne
    have hik : i ≠ k := fun h => hne (by rw [h])
    refine ⟨fun j => ?_, fun c => ?_⟩
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single i]
        · simp [hEffZero j k i (Ne.symm hne)]
        · intro x _ hx; simp [hx]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      · intro y _ hy; refine Finset.sum_eq_zero fun x _ => by simp [hy]
      · intro hm; exact (hm (Finset.mem_univ k)).elim
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit, orderProj]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : x = i ∧ y = k
      · rcases h1 with ⟨rfl, rfl⟩; simp [Ne.symm hik]
      · simp [h1]
  have hHZero : ∀ i k : Label B, f i ≠ f k → H i k = 0 := by
    intro i k hne
    have hTr := ((hKer (matUnit k i)).mp (hMatUnitKer k i (Ne.symm hne))).2
    have hEval : (H * matUnit k i).trace = H i k := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro x _ hx; simp [hx]
        · intro hm; exact (hm (Finset.mem_univ k)).elim
      · intro y _ hy; refine Finset.sum_eq_zero fun x _ => by simp [hy]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    rwa [hEval] at hTr
  have hOppKer : ∀ b : B,
      InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit (0, b) (1, b)) ∧
      InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit (1, b) (0, b)) := by
    intro b
    have hne : f (0, b) ≠ f (1, b) := by
      rw [hOpp b]
      rcases hf (1, b) with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    exact ⟨hMatUnitKer (0, b) (1, b) hne, hMatUnitKer (1, b) (0, b) (Ne.symm hne)⟩
  exact ⟨hKsq, hRefl, hEffZero, hHZero, hMatUnitKer, hOppKer⟩

/-- **THEOREM 2 (`nonflip_opp_order_pop`):**
Zero-`H`-hypothesis corollary of `hCompare_sector_ker` + `#242`'s `r1_1c_nonflip_letter_pop_zero`:
for EVERY `b : B` (NO `H (1, b) (0, b) = 0` hypothesis needed!), under `NonFlipB`, every
`.siteA` letter `g` (`localLiftA g ∈ ctx.G`) and every output `r` satisfies exact clocked
cross-order Alice population annihilation on `matUnit (0, b) (1, b)` (and Bob mirror under `NonFlipA`). -/
theorem nonflip_opp_order_pop
    (ctx : QuantumContext B) (σ τ : QMat)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (K : Matter) (f : Label B → ℂ) (H : BusMat B)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hComm : Commute K ctx.ω.matrix) (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (b : B) (r : Label B) :
    (¬ Commute (((ctx.LB 1)ᴴ * ctx.LB 0) * τ * ((ctx.LB 1)ᴴ * ctx.LB 0)ᴴ) τ →
      ∀ g : LocalGate B, localLiftA g ∈ ctx.G →
        (∑ a : Qubit,
          (g * ((ctx.LA 0 * σ * (ctx.LA 1)ᴴ) ⊗ₖ matUnit ((0 : Qubit), b) ((1 : Qubit), b)) * gᴴ)
            (a, r) (a, r)) = 0) ∧
    (¬ Commute (((ctx.LA 1)ᴴ * ctx.LA 0) * σ * ((ctx.LA 1)ᴴ * ctx.LA 0)ᴴ) σ →
      ∀ h : LocalGate B, localLiftB h ∈ ctx.G →
        (∑ q : Qubit,
          (h * ((ctx.LB 0 * τ * (ctx.LB 1)ᴴ) ⊗ₖ matUnit ((0 : Qubit), b) ((1 : Qubit), b)) * hᴴ)
            (q, r) (q, r)) = 0) := by
  have hSec := hCompare_sector_ker ctx σ τ hDetσ hDetτ hω K f H hf hOpp hComm hSq hCompare hKer
  have hne : f (1, b) ≠ f (0, b) := by
    rw [hOpp b]
    rcases hf (1, b) with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have hH0 : H (1, b) (0, b) = 0 := hSec.2.2.2.1 (1, b) (0, b) hne
  exact r1_1c_nonflip_letter_pop_zero ctx σ τ hσ hτ hDetσ hDetτ hω H hKer
    ((0 : Qubit), b) ((1 : Qubit), b) (by decide : (0 : Qubit) ≠ 1) hH0 r

end UnweightedHCompare

/-! ## Section 2: Universal `D * W * D` Cross-Order Edge Commutation Law -/

section DWDCrossEdge

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private lemma partialTraceRight_sharedTemporalOp_conj
    (LA LB : Qubit → QMat) (M : Gate B) :
    partialTraceRight (sharedTemporalOp (B := B) LA LB * M * (sharedTemporalOp (B := B) LA LB)ᴴ) =
      (LA 0 ⊗ₖ LB 0) *
        (Matrix.of fun p q : Path =>
          ∑ r ∈ Finset.univ.filter (fun x : Label B => x.1 = 0), M (p, r) (q, r)) *
        (LA 0 ⊗ₖ LB 0)ᴴ +
      (LA 1 ⊗ₖ LB 1) *
        (Matrix.of fun p q : Path =>
          ∑ r ∈ Finset.univ.filter (fun x : Label B => x.1 = 1), M (p, r) (q, r)) *
        (LA 1 ⊗ₖ LB 1)ᴴ := by
  have hDentry (p1 p2 : Path) (x1 x2 : Label B) :
      sharedTemporalOp (B := B) LA LB (p1, x1) (p2, x2) =
        if x1 = x2 then (LA x1.1 ⊗ₖ LB x1.1) p1 p2 else 0 := by
    simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
      Matrix.diagonal_apply]
    rw [Finset.sum_eq_single x1.1]
    · by_cases h : x1 = x2 <;> simp [h]
    · intro c _ hc
      by_cases h : x1 = x2
      · subst h; simp [Ne.symm hc]
      · simp [h]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  ext p q
  simp only [partialTraceRight, Matrix.add_apply]
  have hTerm (r : Label B) :
      (sharedTemporalOp (B := B) LA LB * M * (sharedTemporalOp (B := B) LA LB)ᴴ) (p, r) (q, r) =
        ∑ p' : Path, ∑ q' : Path,
          (LA r.1 ⊗ₖ LB r.1) p p' * M (p', r) (q', r) * star ((LA r.1 ⊗ₖ LB r.1) q q') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    have hL : ∀ (q' : Path) (y : Label B),
        (sharedTemporalOp (B := B) LA LB * M) (p, r) (q', y) =
          ∑ p' : Path, (LA r.1 ⊗ₖ LB r.1) p p' * M (p', r) (q', y) := by
      intro q' y
      rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.sum_eq_single r]
      · rw [hDentry p p' r r, if_pos rfl]
      · intro x _ hx; rw [hDentry p p' r x, if_neg (Ne.symm hx), zero_mul]
      · intro hm; exact (hm (Finset.mem_univ r)).elim
    simp_rw [hL]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single r]
    · simp only [Matrix.conjTranspose_apply, hDentry q _ r r, ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm]
    · intro y _ hy
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [Matrix.conjTranspose_apply, hDentry q q' r y, if_neg (Ne.symm hy), star_zero, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
  simp_rw [hTerm]
  have hSplit :
      (∑ r : Label B, ∑ p' : Path, ∑ q' : Path,
        (LA r.1 ⊗ₖ LB r.1) p p' * M (p', r) (q', r) * star ((LA r.1 ⊗ₖ LB r.1) q q')) =
      (∑ r ∈ Finset.univ.filter (fun x : Label B => x.1 = 0),
        ∑ p' : Path, ∑ q' : Path,
          (LA 0 ⊗ₖ LB 0) p p' * M (p', r) (q', r) * star ((LA 0 ⊗ₖ LB 0) q q')) +
      (∑ r ∈ Finset.univ.filter (fun x : Label B => x.1 = 1),
        ∑ p' : Path, ∑ q' : Path,
          (LA 1 ⊗ₖ LB 1) p p' * M (p', r) (q', r) * star ((LA 1 ⊗ₖ LB 1) q q')) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Label B => x.1 = 0)]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr0 : r.1 = 0 := (Finset.mem_filter.mp hr).2
      rw [hr0]
    · have hF1 : Finset.univ.filter (fun x : Label B => ¬ x.1 = 0) =
          Finset.univ.filter (fun x : Label B => x.1 = 1) := by
        ext ⟨c, b⟩; fin_cases c <;> simp
      rw [hF1]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : r.1 = 1 := (Finset.mem_filter.mp hr).2
      rw [hr1]
  rw [hSplit]
  have hRearr (c : Qubit) :
      (∑ r ∈ Finset.univ.filter (fun x : Label B => x.1 = c),
        ∑ p' : Path, ∑ q' : Path,
          (LA c ⊗ₖ LB c) p p' * M (p', r) (q', r) * star ((LA c ⊗ₖ LB c) q q')) =
      ((LA c ⊗ₖ LB c) *
        (Matrix.of fun p' q' : Path =>
          ∑ r ∈ Finset.univ.filter (fun x : Label B => x.1 = c), M (p', r) (q', r)) *
        (LA c ⊗ₖ LB c)ᴴ) p q := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul]
    have hSwapInner :
        (∑ r ∈ Finset.univ.filter (fun x : Label B => x.1 = c),
          ∑ p' : Path, ∑ q' : Path,
            (LA c ⊗ₖ LB c) p p' * M (p', r) (q', r) * star ((LA c ⊗ₖ LB c) q q')) =
        ∑ r ∈ Finset.univ.filter (fun x : Label B => x.1 = c),
          ∑ q' : Path, ∑ p' : Path,
            (LA c ⊗ₖ LB c) p p' * M (p', r) (q', r) * star ((LA c ⊗ₖ LB c) q q') :=
      Finset.sum_congr rfl fun r _ => Finset.sum_comm
    rw [hSwapInner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.sum_comm]
  rw [hRearr 0, hRearr 1]

/-- **THEOREM 3 (`dwd_cross_edge_comm`):**
For EVERY finite nonempty bus `B`, EVERY faithful mixed–mixed Strict-B2 `QuantumContext B`,
EVERY `W ∈ ctx.G`, and EVERY cross-order pair `(i, j)` (`i.1 = 0, j.1 = 1`), the order-0 matter
output `A₀` of `W * D` on `H j i • matUnit j i - H i j • matUnit i j ∈ ker(T)` commutes with
`relClockA1C ctx ⊗ₖ relClockB1C ctx`. -/
theorem dwd_cross_edge_comm
    (ctx : QuantumContext B) (H : BusMat B)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G)
    (i j : Label B) (hi0 : i.1 = 0) (hj1 : j.1 = 1) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let X : BusMat B := H j i • matUnit j i - H i j • matUnit i j
    let M : Gate B := (W * D) * (ctx.ω.matrix ⊗ₖ X) * (W * D)ᴴ
    let A0 : Matter := Matrix.of fun p q : Path =>
      ∑ r ∈ Finset.univ.filter (fun x : Label B => x.1 = 0), M (p, r) (q, r)
    (relClockA1C ctx ⊗ₖ relClockB1C ctx) * A0 * (relClockA1C ctx ⊗ₖ relClockB1C ctx)ᴴ = A0 := by
  intro D X M A0
  have hij : i ≠ j := fun h => by
    have h1 := congrArg Prod.fst h
    rw [hi0, hj1] at h1
    exact absurd h1 (by decide)
  have hTrMU (u v : Label B) : (H * matUnit u v).trace = H v u := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit]
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ u)).elim
    · intro y _ hy; refine Finset.sum_eq_zero fun x _ => by simp [hy]
    · intro hm; exact (hm (Finset.mem_univ v)).elim
  have hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    rw [hKer]
    refine ⟨fun k => ?_, ?_⟩
    · simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit]
      by_cases h1 : k = j
      · subst h1; simp [Ne.symm hij]
      · by_cases h2 : k = i
        · subst h2; simp [hij]
        · simp [h1, h2]
    · simp only [X, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, hTrMU]
      ring
  let A1 : Matter := Matrix.of fun p q : Path =>
    ∑ r ∈ Finset.univ.filter (fun x : Label B => x.1 = 1), M (p, r) (q, r)
  have hWD_mem : W * D ∈ ctx.G := ctx.hG_mul W hW D ctx.hD_mem
  have hDWD_mem : D * (W * D) ∈ ctx.G := ctx.hG_mul D ctx.hD_mem (W * D) hWD_mem
  have hWD_zero : partialTraceRight M = 0 := (ctx.hAnn (W * D) hWD_mem X hXker).1
  have hA0AddA1 : A0 + A1 = 0 := by
    have hEq : A0 + A1 = partialTraceRight M := by
      ext p q
      simp only [A0, A1, Matrix.add_apply, Matrix.of_apply, partialTraceRight]
      have hF1 : Finset.univ.filter (fun x : Label B => x.1 = 1) =
          Finset.univ.filter (fun x : Label B => ¬ x.1 = 0) := by
        ext ⟨c, b⟩; fin_cases c <;> simp
      rw [hF1, Finset.sum_filter_add_sum_filter_not]
    rw [hEq, hWD_zero]
  have hA1_eq : A1 = -A0 := eq_neg_of_add_eq_zero_right hA0AddA1
  have hDWD_zero : partialTraceRight (D * M * Dᴴ) = 0 := by
    have hAssoc : (D * (W * D)) * (ctx.ω.matrix ⊗ₖ X) * (D * (W * D))ᴴ = D * M * Dᴴ := by
      dsimp only [M]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← hAssoc]
    exact (ctx.hAnn (D * (W * D)) hDWD_mem X hXker).1
  rw [partialTraceRight_sharedTemporalOp_conj] at hDWD_zero
  change (ctx.LA 0 ⊗ₖ ctx.LB 0) * A0 * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ +
      (ctx.LA 1 ⊗ₖ ctx.LB 1) * A1 * (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ = 0 at hDWD_zero
  rw [hA1_eq, Matrix.mul_neg, Matrix.neg_mul] at hDWD_zero
  have hConjEq : (ctx.LA 0 ⊗ₖ ctx.LB 0) * A0 * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ =
      (ctx.LA 1 ⊗ₖ ctx.LB 1) * A0 * (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ :=
    eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hDWD_zero)
  have hL1u : (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 1 ⊗ₖ ctx.LB 1) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (ctx.hLA_unit 1).1, (ctx.hLB_unit 1).1, Matrix.one_kronecker_one]
  have hMul := congrArg
    (fun Z => (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * Z * (ctx.LA 1 ⊗ₖ ctx.LB 1)) hConjEq
  dsimp only at hMul
  have hR_eq : (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 0 ⊗ₖ ctx.LB 0) =
      relClockA1C ctx ⊗ₖ relClockB1C ctx := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]; rfl
  calc
    (relClockA1C ctx ⊗ₖ relClockB1C ctx) * A0 * (relClockA1C ctx ⊗ₖ relClockB1C ctx)ᴴ
        = (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * ((ctx.LA 0 ⊗ₖ ctx.LB 0) * A0 * (ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ) *
            (ctx.LA 1 ⊗ₖ ctx.LB 1) := by
          rw [← hR_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
    _ = (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * ((ctx.LA 1 ⊗ₖ ctx.LB 1) * A0 * (ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ) *
            (ctx.LA 1 ⊗ₖ ctx.LB 1) := hMul
    _ = ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 1 ⊗ₖ ctx.LB 1)) * A0 *
            ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 1 ⊗ₖ ctx.LB 1)) := by
          simp only [Matrix.mul_assoc]
    _ = A0 := by rw [hL1u, Matrix.one_mul, Matrix.mul_one]

end DWDCrossEdge

/-! ## Section 3: Exact `ℚ(i)` Infinite-Group Two-Sided `ClockNonFlip` Single-Site Colliding
Obstruction & Simultaneous Triple Kill (`M_1C_NONFLIP_LOCAL_COL_INF`) -/

section NonFlipLocalColObstruction

private abbrev L2 := Label (Fin 2)
private abbrev B2 := BusMat (Fin 2)
private abbrev G2 := Gate (Fin 2)
private abbrev LG2 := LocalGate (Fin 2)

private def c2X : QMat := Matrix.of ![![(0 : ℂ), 1], ![1, 0]]
private def c2Y : QMat := Matrix.of ![![(0 : ℂ), -Complex.I], ![Complex.I, 0]]
private def c2Z : QMat := Matrix.of ![![(1 : ℂ), 0], ![0, -1]]
def c2Sig : QMat := Matrix.of ![![(4 / 5 : ℂ), 0], ![0, 1 / 5]]
def c2Om : Matter := c2Sig ⊗ₖ c2Sig

private def c2L0 : QMat :=
  ((4 / 5 : ℂ) + (2 / 5 : ℂ) * Complex.I) • (1 : QMat) +
  ((1 / 5 : ℂ) - (2 / 5 : ℂ) * Complex.I) • c2X

private def c2L1 : QMat :=
  ((4 / 5 : ℂ) + (2 / 5 : ℂ) * Complex.I) • (1 : QMat) +
  ((-1 / 5 : ℂ) + (2 / 5 : ℂ) * Complex.I) • c2X

def c2LA : Qubit → QMat | 0 => c2L0 | 1 => c2L1
def c2LB : Qubit → QMat := c2LA

private def c2BusP_vp : B2 := fun i j =>
  let v : L2 → ℂ := fun x => if x = (0, 0) then 3 / 5 else if x = (0, 1) then 4 / 5 else 0
  v i * v j

private def c2BusP_vm : B2 := fun i j =>
  let v : L2 → ℂ := fun x => if x = (0, 0) then 4 / 5 else if x = (0, 1) then -3 / 5 else 0
  v i * v j

private def c2BusE_vm2 : B2 := fun i j =>
  let v : L2 → ℂ := fun x => if x = (0, 0) then 4 / 5 else if x = (0, 1) then -3 / 5 else 0
  if j = (1, 0) then v i else 0

private def c2BusE_2vm : B2 := fun i j =>
  let v : L2 → ℂ := fun x => if x = (0, 0) then 4 / 5 else if x = (0, 1) then -3 / 5 else 0
  if i = (1, 0) then v j else 0

private def c2BusP_2 : B2 := matUnit (1, 0) (1, 0)
private def c2BusP_3 : B2 := matUnit (1, 1) (1, 1)

def c2LocalG : LG2 :=
  (1 : QMat) ⊗ₖ (c2BusP_vp + c2BusP_3) + c2Y ⊗ₖ (c2BusE_vm2 + c2BusE_2vm)

def c2UA : G2 := localLiftA c2LocalG
def c2UB : G2 := localLiftB c2LocalG
def c2DA : G2 := localLiftA (c2L0 ⊗ₖ orderProj (B := Fin 2) 0 + c2L1 ⊗ₖ orderProj (B := Fin 2) 1)
def c2DB : G2 := localLiftB (c2L0 ⊗ₖ orderProj (B := Fin 2) 0 + c2L1 ⊗ₖ orderProj (B := Fin 2) 1)
def c2D : G2 := sharedTemporalOp (B := Fin 2) c2LA c2LB
def c2H01 : B2 := matUnit (0, 0) (0, 1) + matUnit (0, 1) (0, 0)

/-- Span of `{1, X}` unitary predicate on `QMat`. -/
private def IsIXUnit (M : QMat) : Prop :=
  (∃ a b : ℂ, M = a • (1 : QMat) + b • c2X) ∧ Mᴴ * M = 1 ∧ M * Mᴴ = 1

/-- Real-phase `I, iX` relative rotation predicate: `Nᴴ * M = c • 1 + (s * I) • X` (`c, s : ℝ`). -/
private def IsRealIXRel (N M : QMat) : Prop :=
  ∃ c s : ℝ, Nᴴ * M = (c : ℂ) • (1 : QMat) + ((s : ℂ) * Complex.I) • c2X

/-- Infinite unitary subgroup `NonFlipLocalColGroup ⊇ ⟨c2UA, c2DA, c2DB, c2D⟩` on `B = Fin 2`
whose every element annihilates ALL of `ker(X_{01})` (both matter and all 4 populations) under
strict two-sided `ClockNonFlip` clocks `c2LA = c2LB`. -/
def NonFlipLocalColGroup : Set G2 :=
  { W | ∃ (Ap A3 Bp B0 B1 B3 : QMat),
      IsIXUnit Ap ∧ IsIXUnit A3 ∧
      IsIXUnit Bp ∧ IsIXUnit B0 ∧ IsIXUnit B1 ∧ IsIXUnit B3 ∧
      IsRealIXRel B0 Bp ∧ IsRealIXRel B1 Bp ∧
      (W = (Ap ⊗ₖ Bp) ⊗ₖ c2BusP_vp + (Ap ⊗ₖ B0) ⊗ₖ c2BusP_vm +
           ((c2Y * Ap * c2Y) ⊗ₖ B1) ⊗ₖ c2BusP_2 + (A3 ⊗ₖ B3) ⊗ₖ c2BusP_3 ∨
       W = (Ap ⊗ₖ Bp) ⊗ₖ c2BusP_vp + ((Ap * c2Y) ⊗ₖ B1) ⊗ₖ c2BusE_vm2 +
           ((c2Y * Ap) ⊗ₖ B0) ⊗ₖ c2BusE_2vm + (A3 ⊗ₖ B3) ⊗ₖ c2BusP_3) }

private lemma c2X_sq : c2X * c2X = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [c2X, Matrix.mul_apply, Fin.sum_univ_two]

private lemma c2Y_sq : c2Y * c2Y = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [c2Y, Matrix.mul_apply, Fin.sum_univ_two]

private lemma c2Z_sq : c2Z * c2Z = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [c2Z, Matrix.mul_apply, Fin.sum_univ_two]

private lemma c2X_herm : c2Xᴴ = c2X := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [c2X, Matrix.conjTranspose_apply]

private lemma c2Y_herm : c2Yᴴ = c2Y := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [c2Y, Matrix.conjTranspose_apply]

private lemma c2Z_herm : c2Zᴴ = c2Z := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [c2Z, Matrix.conjTranspose_apply]

private lemma c2Y_mul_X_mul_Y : c2Y * c2X * c2Y = -c2X := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [c2X, c2Y, Matrix.mul_apply, Fin.sum_univ_two]

private lemma c2L0_L1_unit :
    (c2L0ᴴ * c2L0 = 1 ∧ c2L0 * c2L0ᴴ = 1) ∧
    (c2L1ᴴ * c2L1 = 1 ∧ c2L1 * c2L1ᴴ = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (ext a b; fin_cases a <;> fin_cases b <;>
      simp [c2L0, c2L1, c2X, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        map_div₀, map_ofNat] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num)

private lemma c2Y_L0_Y : c2Y * c2L0 * c2Y = c2L1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [c2L0, c2L1, c2X, c2Y, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    ring_nf <;> simp <;> ring

private lemma c2Z_L0_Z : c2Z * c2L0 * c2Z = c2L1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [c2L0, c2L1, c2X, c2Z, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    ring

private lemma c2L1H_mul_L0 :
    c2L1ᴴ * c2L0 = ((3 / 5 : ℝ) : ℂ) • (1 : QMat) + (((-4 / 5 : ℝ) : ℂ) * Complex.I) • c2X := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [c2L0, c2L1, c2X, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      map_div₀, map_ofNat] <;>
    ring_nf

private lemma c2_isIXUnit_one : IsIXUnit (1 : QMat) :=
  ⟨⟨1, 0, by simp⟩, by simp, by simp⟩

private lemma c2_isIXUnit_mul {M N : QMat} (hM : IsIXUnit M) (hN : IsIXUnit N) :
    IsIXUnit (M * N) := by
  rcases hM with ⟨⟨a1, b1, rfl⟩, hMu1, hMu2⟩
  rcases hN with ⟨⟨a2, b2, rfl⟩, hNu1, hNu2⟩
  refine ⟨⟨a1 * a2 + b1 * b2, a1 * b2 + b1 * a2, ?_⟩, ?_, ?_⟩
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, c2X_sq]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (a2 • 1 + b2 • c2X),
      hMu1, Matrix.one_mul, hNu1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (a2 • 1 + b2 • c2X),
      hNu2, Matrix.one_mul, hMu2]

private lemma c2_isIXUnit_adj {M : QMat} (hM : IsIXUnit M) : IsIXUnit Mᴴ := by
  rcases hM with ⟨⟨a, b, rfl⟩, h1, h2⟩
  refine ⟨⟨star a, star b, ?_⟩, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      c2X_herm]
  · simpa only [Matrix.conjTranspose_conjTranspose] using h2
  · simpa only [Matrix.conjTranspose_conjTranspose] using h1

private lemma c2_isIXUnit_comm {M N : QMat} (hM : IsIXUnit M) (hN : IsIXUnit N) :
    M * N = N * M := by
  rcases hM with ⟨⟨a1, b1, rfl⟩, _, _⟩
  rcases hN with ⟨⟨a2, b2, rfl⟩, _, _⟩
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, c2X_sq]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma c2_isIXUnit_Y_conj {M : QMat} (hM : IsIXUnit M) : IsIXUnit (c2Y * M * c2Y) := by
  rcases hM with ⟨⟨a, b, rfl⟩, h1, h2⟩
  have hYeq : c2Y * (a • (1 : QMat) + b • c2X) * c2Y = a • (1 : QMat) + (-b) • c2X := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, c2Y_sq, c2Y_mul_X_mul_Y, smul_neg, neg_smul]
  refine ⟨⟨a, -b, hYeq⟩, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_mul, c2Y_herm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc c2Y c2Y, c2Y_sq, Matrix.one_mul,
      ← Matrix.mul_assoc (a • 1 + b • c2X)ᴴ, h1, Matrix.one_mul, c2Y_sq]
  · simp only [Matrix.conjTranspose_mul, c2Y_herm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc c2Y c2Y, c2Y_sq, Matrix.one_mul,
      ← Matrix.mul_assoc (a • 1 + b • c2X), h2, Matrix.one_mul, c2Y_sq]

private lemma c2_isRealIXRel_self {M : QMat} (hM : IsIXUnit M) : IsRealIXRel M M :=
  ⟨1, 0, by simp [hM.2.1]⟩

private lemma c2_isRealIXRel_mul {N1 M1 N2 M2 : QMat}
    (hN1 : IsIXUnit N1) (hM1 : IsIXUnit M1) (hN2 : IsIXUnit N2) (_hM2 : IsIXUnit M2)
    (h1 : IsRealIXRel N1 M1) (h2 : IsRealIXRel N2 M2) :
    IsRealIXRel (N1 * N2) (M1 * M2) := by
  rcases h1 with ⟨c1, s1, h1⟩
  rcases h2 with ⟨c2, s2, h2⟩
  refine ⟨c1 * c2 - s1 * s2, c1 * s2 + s1 * c2, ?_⟩
  have hComm1 : N2ᴴ * (N1ᴴ * M1) = (N1ᴴ * M1) * N2ᴴ :=
    c2_isIXUnit_comm (c2_isIXUnit_adj hN2) (c2_isIXUnit_mul (c2_isIXUnit_adj hN1) hM1)
  have hAssoc : (N1 * N2)ᴴ * (M1 * M2) = (N1ᴴ * M1) * (N2ᴴ * M2) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc N1ᴴ M1 M2,
      ← Matrix.mul_assoc N2ᴴ, hComm1, Matrix.mul_assoc]
  rw [hAssoc, h1, h2]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, c2X_sq]
  ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring_nf; rw [Complex.I_sq]; ring

private lemma c2_isRealIXRel_adj {N M : QMat}
    (hN : IsIXUnit N) (hM : IsIXUnit M) (h : IsRealIXRel N M) :
    IsRealIXRel Nᴴ Mᴴ := by
  rcases h with ⟨c, s, h⟩
  refine ⟨c, -s, ?_⟩
  have hEq : N * Mᴴ = (Nᴴ * M)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      c2_isIXUnit_comm (c2_isIXUnit_adj hM) hN]
  rw [Matrix.conjTranspose_conjTranspose, hEq, h]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    c2X_herm, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma c2Bus_mul_table :
    c2BusP_vp * c2BusP_vp = c2BusP_vp ∧
    c2BusP_vp * c2BusP_vm = 0 ∧ c2BusP_vp * c2BusE_vm2 = 0 ∧
    c2BusP_vp * c2BusE_2vm = 0 ∧ c2BusP_vp * c2BusP_2 = 0 ∧ c2BusP_vp * c2BusP_3 = 0 ∧
    c2BusP_vm * c2BusP_vp = 0 ∧ c2BusP_vm * c2BusP_vm = c2BusP_vm ∧
    c2BusP_vm * c2BusE_vm2 = c2BusE_vm2 ∧ c2BusP_vm * c2BusE_2vm = 0 ∧
    c2BusP_vm * c2BusP_2 = 0 ∧ c2BusP_vm * c2BusP_3 = 0 ∧
    c2BusE_vm2 * c2BusP_vp = 0 ∧ c2BusE_vm2 * c2BusP_vm = 0 ∧
    c2BusE_vm2 * c2BusE_vm2 = 0 ∧ c2BusE_vm2 * c2BusE_2vm = c2BusP_vm ∧
    c2BusE_vm2 * c2BusP_2 = c2BusE_vm2 ∧ c2BusE_vm2 * c2BusP_3 = 0 ∧
    c2BusE_2vm * c2BusP_vp = 0 ∧ c2BusE_2vm * c2BusP_vm = c2BusE_2vm ∧
    c2BusE_2vm * c2BusE_vm2 = c2BusP_2 ∧ c2BusE_2vm * c2BusE_2vm = 0 ∧
    c2BusE_2vm * c2BusP_2 = 0 ∧ c2BusE_2vm * c2BusP_3 = 0 ∧
    c2BusP_2 * c2BusP_vp = 0 ∧ c2BusP_2 * c2BusP_vm = 0 ∧
    c2BusP_2 * c2BusE_vm2 = 0 ∧ c2BusP_2 * c2BusE_2vm = c2BusE_2vm ∧
    c2BusP_2 * c2BusP_2 = c2BusP_2 ∧ c2BusP_2 * c2BusP_3 = 0 ∧
    c2BusP_3 * c2BusP_vp = 0 ∧ c2BusP_3 * c2BusP_vm = 0 ∧
    c2BusP_3 * c2BusE_vm2 = 0 ∧ c2BusP_3 * c2BusE_2vm = 0 ∧
    c2BusP_3 * c2BusP_2 = 0 ∧ c2BusP_3 * c2BusP_3 = c2BusP_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext ⟨q1, b1⟩ ⟨q2, b2⟩; fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c2BusP_vp, c2BusP_vm, c2BusE_vm2, c2BusE_2vm, c2BusP_2, c2BusP_3, matUnit,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num)

private lemma c2Bus_adj_sum :
    c2BusP_vpᴴ = c2BusP_vp ∧ c2BusP_vmᴴ = c2BusP_vm ∧
    c2BusE_vm2ᴴ = c2BusE_2vm ∧ c2BusE_2vmᴴ = c2BusE_vm2 ∧
    c2BusP_2ᴴ = c2BusP_2 ∧ c2BusP_3ᴴ = c2BusP_3 ∧
    c2BusP_vp + c2BusP_vm + c2BusP_2 + c2BusP_3 = 1 ∧
    c2BusP_vp + c2BusP_vm = orderProj (B := Fin 2) 0 ∧
    c2BusP_2 + c2BusP_3 = orderProj (B := Fin 2) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext ⟨q1, b1⟩ ⟨q2, b2⟩; fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c2BusP_vp, c2BusP_vm, c2BusE_vm2, c2BusE_2vm, c2BusP_2, c2BusP_3, matUnit,
        orderProj, Matrix.conjTranspose_apply] <;> norm_num)

private lemma c2Group_one : (1 : G2) ∈ NonFlipLocalColGroup := by
  refine ⟨1, 1, 1, 1, 1, 1,
    c2_isIXUnit_one, c2_isIXUnit_one, c2_isIXUnit_one, c2_isIXUnit_one, c2_isIXUnit_one,
    c2_isIXUnit_one, c2_isRealIXRel_self c2_isIXUnit_one, c2_isRealIXRel_self c2_isIXUnit_one,
    Or.inl ?_⟩
  rw [Matrix.mul_one, c2Y_sq, Matrix.one_kronecker_one,
    ← Matrix.kronecker_add, ← Matrix.kronecker_add, ← Matrix.kronecker_add,
    c2Bus_adj_sum.2.2.2.2.2.2.1, Matrix.one_kronecker_one]

private lemma c2Group_UA_mem : c2UA ∈ NonFlipLocalColGroup := by
  refine ⟨1, 1, 1, 1, 1, 1,
    c2_isIXUnit_one, c2_isIXUnit_one, c2_isIXUnit_one, c2_isIXUnit_one, c2_isIXUnit_one,
    c2_isIXUnit_one, c2_isRealIXRel_self c2_isIXUnit_one, c2_isRealIXRel_self c2_isIXUnit_one,
    Or.inr ?_⟩
  ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [c2UA, c2LocalG, localLiftA_apply, Matrix.kroneckerMap_apply] <;> ring

private lemma c2Group_DA_mem : c2DA ∈ NonFlipLocalColGroup := by
  have hL0 : IsIXUnit c2L0 := ⟨⟨_, _, rfl⟩, c2L0_L1_unit.1⟩
  have hL1 : IsIXUnit c2L1 := ⟨⟨_, _, rfl⟩, c2L0_L1_unit.2⟩
  refine ⟨c2L0, c2L1, 1, 1, 1, 1, hL0, hL1,
    c2_isIXUnit_one, c2_isIXUnit_one, c2_isIXUnit_one, c2_isIXUnit_one,
    c2_isRealIXRel_self c2_isIXUnit_one, c2_isRealIXRel_self c2_isIXUnit_one, Or.inl ?_⟩
  rw [c2Y_L0_Y, ← Matrix.kronecker_add, c2Bus_adj_sum.2.2.2.2.2.2.2.1]
  have hSum23 : (c2L1 ⊗ₖ (1 : QMat)) ⊗ₖ c2BusP_2 + (c2L1 ⊗ₖ (1 : QMat)) ⊗ₖ c2BusP_3 =
      (c2L1 ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := Fin 2) 1 := by
    rw [← Matrix.kronecker_add, c2Bus_adj_sum.2.2.2.2.2.2.2.2]
  rw [add_assoc, hSum23]
  ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
  by_cases hb : b1 = b2 <;> simp [c2DA, localLiftA_apply, Matrix.kroneckerMap_apply, hb]

private lemma c2Group_DB_mem : c2DB ∈ NonFlipLocalColGroup := by
  have hL0 : IsIXUnit c2L0 := ⟨⟨_, _, rfl⟩, c2L0_L1_unit.1⟩
  have hL1 : IsIXUnit c2L1 := ⟨⟨_, _, rfl⟩, c2L0_L1_unit.2⟩
  refine ⟨1, 1, c2L0, c2L0, c2L1, c2L1, c2_isIXUnit_one, c2_isIXUnit_one,
    hL0, hL0, hL1, hL1, c2_isRealIXRel_self hL0, ⟨3 / 5, -4 / 5, c2L1H_mul_L0⟩, Or.inl ?_⟩
  rw [Matrix.mul_one, c2Y_sq, ← Matrix.kronecker_add, c2Bus_adj_sum.2.2.2.2.2.2.2.1]
  have hSum23 : ((1 : QMat) ⊗ₖ c2L1) ⊗ₖ c2BusP_2 + ((1 : QMat) ⊗ₖ c2L1) ⊗ₖ c2BusP_3 =
      ((1 : QMat) ⊗ₖ c2L1) ⊗ₖ orderProj (B := Fin 2) 1 := by
    rw [← Matrix.kronecker_add, c2Bus_adj_sum.2.2.2.2.2.2.2.2]
  rw [add_assoc, hSum23]
  ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
  by_cases ha : a1 = a2 <;> simp [c2DB, localLiftB_apply, Matrix.kroneckerMap_apply, ha]

private lemma c2D_eq_DA_mul_DB : c2D = c2DA * c2DB := by
  ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
  simp only [c2D, c2DA, c2DB, sharedTemporalOp, Matrix.mul_apply, Fintype.sum_prod_type,
    localLiftA_apply, localLiftB_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    orderProj, Matrix.diagonal_apply, Fin.sum_univ_two, c2LA, c2LB]
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    rcases x1 with ⟨q1, i1⟩ <;> rcases x2 with ⟨q2, i2⟩ <;>
    fin_cases q1 <;> fin_cases i1 <;> fin_cases q2 <;> fin_cases i2 <;>
    simp

private lemma c2UA_comm_DA : c2UA * c2DA = c2DA * c2UA := by
  have hBus := c2Bus_mul_table
  have hSum := c2Bus_adj_sum
  have hUA : c2UA = ((1 : QMat) ⊗ₖ 1) ⊗ₖ c2BusP_vp + (c2Y ⊗ₖ 1) ⊗ₖ c2BusE_vm2 +
      (c2Y ⊗ₖ 1) ⊗ₖ c2BusE_2vm + ((1 : QMat) ⊗ₖ 1) ⊗ₖ c2BusP_3 := by
    ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [c2UA, c2LocalG, localLiftA_apply, Matrix.kroneckerMap_apply] <;> ring
  have hDA : c2DA = (c2L0 ⊗ₖ 1) ⊗ₖ c2BusP_vp + (c2L0 ⊗ₖ 1) ⊗ₖ c2BusP_vm +
      (c2L1 ⊗ₖ 1) ⊗ₖ c2BusP_2 + (c2L1 ⊗ₖ 1) ⊗ₖ c2BusP_3 := by
    rw [← Matrix.kronecker_add, hSum.2.2.2.2.2.2.2.1, add_assoc, ← Matrix.kronecker_add,
      hSum.2.2.2.2.2.2.2.2]
    ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
    by_cases hb : b1 = b2 <;> simp [c2DA, localLiftA_apply, Matrix.kroneckerMap_apply, hb]
  have hYL1 : c2Y * c2L1 = c2L0 * c2Y := by
    calc c2Y * c2L1 = c2Y * (c2Y * c2L0 * c2Y) := by rw [c2Y_L0_Y]
      _ = (c2Y * c2Y) * c2L0 * c2Y := by simp only [Matrix.mul_assoc]
      _ = c2L0 * c2Y := by rw [c2Y_sq, Matrix.one_mul]
  have hYL0 : c2Y * c2L0 = c2L1 * c2Y := by
    calc c2Y * c2L0 = c2Y * c2L0 * (c2Y * c2Y) := by rw [c2Y_sq, Matrix.mul_one]
      _ = (c2Y * c2L0 * c2Y) * c2Y := by simp only [Matrix.mul_assoc]
      _ = c2L1 * c2Y := by rw [c2Y_L0_Y]
  rw [hUA, hDA]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hBus,
    Matrix.kronecker_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, hYL0, hYL1]
  abel

private lemma c2Group_mul :
    ∀ W1 ∈ NonFlipLocalColGroup, ∀ W2 ∈ NonFlipLocalColGroup, W1 * W2 ∈ NonFlipLocalColGroup := by
  have hBus := c2Bus_mul_table
  rintro W1 ⟨Ap1, A31, Bp1, B01, B11, B31, hAp1, hA31, hBp1, hB01, hB11, hB31, hR01, hR11, hW1⟩
  rintro W2 ⟨Ap2, A32, Bp2, B02, B12, B32, hAp2, hA32, hBp2, hB02, hB12, hB32, hR02, hR12, hW2⟩
  rcases hW1 with rfl | rfl <;> rcases hW2 with rfl | rfl
  · refine ⟨Ap1 * Ap2, A31 * A32, Bp1 * Bp2, B01 * B02, B11 * B12, B31 * B32,
      c2_isIXUnit_mul hAp1 hAp2, c2_isIXUnit_mul hA31 hA32,
      c2_isIXUnit_mul hBp1 hBp2, c2_isIXUnit_mul hB01 hB02,
      c2_isIXUnit_mul hB11 hB12, c2_isIXUnit_mul hB31 hB32,
      c2_isRealIXRel_mul hB01 hBp1 hB02 hBp2 hR01 hR02,
      c2_isRealIXRel_mul hB11 hBp1 hB12 hBp2 hR11 hR12, Or.inl ?_⟩
    have hYA : c2Y * Ap1 * c2Y * (c2Y * Ap2 * c2Y) = c2Y * (Ap1 * Ap2) * c2Y := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc c2Y c2Y, c2Y_sq, Matrix.one_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hBus,
      Matrix.kronecker_zero, add_zero, zero_add, hYA]
  · refine ⟨Ap1 * Ap2, A31 * A32, Bp1 * Bp2, B11 * B02, B01 * B12, B31 * B32,
      c2_isIXUnit_mul hAp1 hAp2, c2_isIXUnit_mul hA31 hA32,
      c2_isIXUnit_mul hBp1 hBp2, c2_isIXUnit_mul hB11 hB02,
      c2_isIXUnit_mul hB01 hB12, c2_isIXUnit_mul hB31 hB32,
      c2_isRealIXRel_mul hB11 hBp1 hB02 hBp2 hR11 hR02,
      c2_isRealIXRel_mul hB01 hBp1 hB12 hBp2 hR01 hR12, Or.inr ?_⟩
    have hYA1 : c2Y * Ap1 * c2Y * (c2Y * Ap2) = c2Y * (Ap1 * Ap2) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc c2Y c2Y, c2Y_sq, Matrix.one_mul]
    have hAY : Ap1 * (Ap2 * c2Y) = Ap1 * Ap2 * c2Y := (Matrix.mul_assoc _ _ _).symm
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hBus,
      Matrix.kronecker_zero, add_zero, zero_add, hYA1, hAY]
  · refine ⟨Ap1 * Ap2, A31 * A32, Bp1 * Bp2, B01 * B02, B11 * B12, B31 * B32,
      c2_isIXUnit_mul hAp1 hAp2, c2_isIXUnit_mul hA31 hA32,
      c2_isIXUnit_mul hBp1 hBp2, c2_isIXUnit_mul hB01 hB02,
      c2_isIXUnit_mul hB11 hB12, c2_isIXUnit_mul hB31 hB32,
      c2_isRealIXRel_mul hB01 hBp1 hB02 hBp2 hR01 hR02,
      c2_isRealIXRel_mul hB11 hBp1 hB12 hBp2 hR11 hR12, Or.inr ?_⟩
    have hYA1 : Ap1 * c2Y * (c2Y * Ap2 * c2Y) = Ap1 * Ap2 * c2Y := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc c2Y c2Y, c2Y_sq, Matrix.one_mul]
    have hY2 : c2Y * Ap1 * Ap2 = c2Y * (Ap1 * Ap2) := Matrix.mul_assoc _ _ _
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hBus,
      Matrix.kronecker_zero, add_zero, zero_add, hYA1, hY2]
    abel
  · refine ⟨Ap1 * Ap2, A31 * A32, Bp1 * Bp2, B11 * B02, B01 * B12, B31 * B32,
      c2_isIXUnit_mul hAp1 hAp2, c2_isIXUnit_mul hA31 hA32,
      c2_isIXUnit_mul hBp1 hBp2, c2_isIXUnit_mul hB11 hB02,
      c2_isIXUnit_mul hB01 hB12, c2_isIXUnit_mul hB31 hB32,
      c2_isRealIXRel_mul hB11 hBp1 hB02 hBp2 hR11 hR02,
      c2_isRealIXRel_mul hB01 hBp1 hB12 hBp2 hR01 hR12, Or.inl ?_⟩
    have hYA1 : Ap1 * c2Y * (c2Y * Ap2) = Ap1 * Ap2 := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc c2Y c2Y, c2Y_sq, Matrix.one_mul]
    have hYA2 : c2Y * Ap1 * (Ap2 * c2Y) = c2Y * (Ap1 * Ap2) * c2Y := by
      simp only [Matrix.mul_assoc]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hBus,
      Matrix.kronecker_zero, add_zero, zero_add, hYA1, hYA2]
    abel

private lemma c2Group_adj :
    ∀ W ∈ NonFlipLocalColGroup, Wᴴ ∈ NonFlipLocalColGroup := by
  have hAdj := c2Bus_adj_sum
  rintro W ⟨Ap, A3, Bp, B0, B1, B3, hAp, hA3, hBp, hB0, hB1, hB3, hR0, hR1, hW⟩
  rcases hW with rfl | rfl
  · refine ⟨Apᴴ, A3ᴴ, Bpᴴ, B0ᴴ, B1ᴴ, B3ᴴ,
      c2_isIXUnit_adj hAp, c2_isIXUnit_adj hA3,
      c2_isIXUnit_adj hBp, c2_isIXUnit_adj hB0, c2_isIXUnit_adj hB1, c2_isIXUnit_adj hB3,
      c2_isRealIXRel_adj hB0 hBp hR0, c2_isRealIXRel_adj hB1 hBp hR1, Or.inl ?_⟩
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_mul, c2Y_herm, hAdj.1, hAdj.2.1, hAdj.2.2.2.2.1, hAdj.2.2.2.2.2.1,
      Matrix.mul_assoc]
  · refine ⟨Apᴴ, A3ᴴ, Bpᴴ, B1ᴴ, B0ᴴ, B3ᴴ,
      c2_isIXUnit_adj hAp, c2_isIXUnit_adj hA3,
      c2_isIXUnit_adj hBp, c2_isIXUnit_adj hB1, c2_isIXUnit_adj hB0, c2_isIXUnit_adj hB3,
      c2_isRealIXRel_adj hB1 hBp hR1, c2_isRealIXRel_adj hB0 hBp hR0, Or.inr ?_⟩
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_mul, c2Y_herm, hAdj.1, hAdj.2.2.1, hAdj.2.2.2.1, hAdj.2.2.2.2.2.1]
    abel

private lemma c2Group_unit : ∀ W ∈ NonFlipLocalColGroup, Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  have hBus := c2Bus_mul_table
  have hAdj := c2Bus_adj_sum
  rintro W ⟨Ap, A3, Bp, B0, B1, B3, hAp, hA3, hBp, hB0, hB1, hB3, _, _, hW⟩
  rcases hW with rfl | rfl
  · have hYA := c2_isIXUnit_Y_conj hAp
    constructor
    · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
        hAdj.1, hAdj.2.1, hAdj.2.2.2.2.1, hAdj.2.2.2.2.2.1,
        Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hBus,
        Matrix.kronecker_zero, add_zero, zero_add,
        hAp.2.1, hA3.2.1, hBp.2.1, hB0.2.1, hB1.2.1, hB3.2.1, hYA.2.1,
        Matrix.one_kronecker_one]
      rw [← Matrix.kronecker_add, ← Matrix.kronecker_add, ← Matrix.kronecker_add,
        hAdj.2.2.2.2.2.2.1, Matrix.one_kronecker_one]
    · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
        hAdj.1, hAdj.2.1, hAdj.2.2.2.2.1, hAdj.2.2.2.2.2.1,
        Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hBus,
        Matrix.kronecker_zero, add_zero, zero_add,
        hAp.2.2, hA3.2.2, hBp.2.2, hB0.2.2, hB1.2.2, hB3.2.2, hYA.2.2,
        Matrix.one_kronecker_one]
      rw [← Matrix.kronecker_add, ← Matrix.kronecker_add, ← Matrix.kronecker_add,
        hAdj.2.2.2.2.2.2.1, Matrix.one_kronecker_one]
  · have hAY1 : (Ap * c2Y)ᴴ * (Ap * c2Y) = 1 := by
      rw [Matrix.conjTranspose_mul, c2Y_herm, Matrix.mul_assoc, ← Matrix.mul_assoc Apᴴ,
        hAp.2.1, Matrix.one_mul, c2Y_sq]
    have hAY2 : (Ap * c2Y) * (Ap * c2Y)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, c2Y_herm, Matrix.mul_assoc, ← Matrix.mul_assoc c2Y,
        c2Y_sq, Matrix.one_mul, hAp.2.2]
    have hYA1 : (c2Y * Ap)ᴴ * (c2Y * Ap) = 1 := by
      rw [Matrix.conjTranspose_mul, c2Y_herm, Matrix.mul_assoc, ← Matrix.mul_assoc c2Y,
        c2Y_sq, Matrix.one_mul, hAp.2.1]
    have hYA2 : (c2Y * Ap) * (c2Y * Ap)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, c2Y_herm, Matrix.mul_assoc, ← Matrix.mul_assoc Ap,
        hAp.2.2, Matrix.one_mul, c2Y_sq]
    constructor
    · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
        hAdj.1, hAdj.2.2.1, hAdj.2.2.2.1, hAdj.2.2.2.2.2.1,
        Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hBus,
        Matrix.kronecker_zero, add_zero, zero_add,
        hAp.2.1, hA3.2.1, hBp.2.1, hB0.2.1, hB1.2.1, hB3.2.1, hAY1, hYA1,
        Matrix.one_kronecker_one]
      calc (1 : Matter) ⊗ₖ c2BusP_vp + (1 : Matter) ⊗ₖ c2BusP_2 + (1 : Matter) ⊗ₖ c2BusP_vm +
            (1 : Matter) ⊗ₖ c2BusP_3
          = (1 : Matter) ⊗ₖ c2BusP_vp + (1 : Matter) ⊗ₖ c2BusP_vm + (1 : Matter) ⊗ₖ c2BusP_2 +
            (1 : Matter) ⊗ₖ c2BusP_3 := by abel
        _ = 1 := by
            rw [← Matrix.kronecker_add, ← Matrix.kronecker_add, ← Matrix.kronecker_add,
              hAdj.2.2.2.2.2.2.1, Matrix.one_kronecker_one]
    · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
        hAdj.1, hAdj.2.2.1, hAdj.2.2.2.1, hAdj.2.2.2.2.2.1,
        Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hBus,
        Matrix.kronecker_zero, add_zero, zero_add,
        hAp.2.2, hA3.2.2, hBp.2.2, hB0.2.2, hB1.2.2, hB3.2.2, hAY2, hYA2,
        Matrix.one_kronecker_one]
      rw [← Matrix.kronecker_add, ← Matrix.kronecker_add, ← Matrix.kronecker_add,
        hAdj.2.2.2.2.2.2.1, Matrix.one_kronecker_one]

private lemma c2_ker_decomp (X : B2) (hd : ∀ i : L2, X i i = 0) (hH : (c2H01 * X).trace = 0) :
    (c2BusP_vp * X * c2BusP_vp = 0 ∧
     c2BusP_vm * X * c2BusP_vm = 0 ∧
     c2BusP_2 * X * c2BusP_2 = 0 ∧
     c2BusP_3 * X * c2BusP_3 = 0) ∧
    (∃ α : ℂ, c2BusP_vp * X * c2BusP_vm + c2BusP_vm * X * c2BusP_vp =
      α • (fun i j =>
        let vp : L2 → ℂ := fun x => if x = (0, 0) then 3 / 5 else if x = (0, 1) then 4 / 5 else 0
        let vm : L2 → ℂ := fun x => if x = (0, 0) then 4 / 5 else if x = (0, 1) then -3 / 5 else 0
        vp i * vm j - vm i * vp j)) := by
  have hSum01 : X (0, 1) (0, 0) + X (0, 0) (0, 1) = 0 := by
    simpa [c2H01, matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] using hH
  have hX01 : X (0, 1) (0, 0) = -X (0, 0) (0, 1) := eq_neg_of_add_eq_zero_left hSum01
  have h00 := hd (0, 0)
  have h01 := hd (0, 1)
  have h10 := hd (1, 0)
  have h11 := hd (1, 1)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c2BusP_vp, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, h00, h01, hX01] <;>
      ring
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c2BusP_vm, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, h00, h01, hX01] <;>
      ring
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c2BusP_2, matUnit, Matrix.mul_apply, h10]
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c2BusP_3, matUnit, Matrix.mul_apply, h11]
  · refine ⟨X (0, 1) (0, 0), ?_⟩
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c2BusP_vp, c2BusP_vm, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        h00, h01, hX01] <;>
      ring

private lemma c2_trace_real_of_rel {N M : QMat} (hRel : IsRealIXRel N M) :
    (M * c2Sig * Nᴴ).trace = ((Classical.choose hRel : ℝ) : ℂ) := by
  have hSpec := Classical.choose_spec hRel
  obtain ⟨s, hs⟩ := hSpec
  have h1 : (M * c2Sig * Nᴴ).trace = (Nᴴ * M * c2Sig).trace := Matrix.trace_mul_cycle _ _ _
  have h2 := congrArg (fun Z => (Z * c2Sig).trace) hs
  dsimp only at h2
  rw [h1, h2]
  simp [c2Sig, c2X, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma c2_trace_Y_sig_zero : (c2Sig * c2Y).trace = 0 := by
  simp [c2Sig, c2Y, Matrix.trace, Fin.sum_univ_two]

private lemma c2Group_hAnn :
    ∀ W ∈ NonFlipLocalColGroup, ∀ X : B2,
      (∀ i : L2, X i i = 0) → (c2H01 * X).trace = 0 →
      partialTraceRight (W * (c2Om ⊗ₖ X) * Wᴴ) = 0 ∧
      ∀ r : L2, (compressedEffect c2Om W r * X).trace = 0 := by
  have hAdj := c2Bus_adj_sum
  rintro W ⟨Ap, A3, Bp, B0, B1, B3, hAp, hA3, hBp, hB0, hB1, hB3, hR0, hR1, hW⟩ X hd hH
  have hPtrKron (M : Matter) (Y : B2) : partialTraceRight (M ⊗ₖ Y) = Y.trace • M := by
    ext p q
    simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.trace,
      Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hPtrAdd (A B : G2) : partialTraceRight (A + B) = partialTraceRight A + partialTraceRight B := by
    ext p q; simp [partialTraceRight, Finset.sum_add_distrib]
  have hPopKron (M : Matter) (Y : B2) (r : L2) :
      (∑ p : Path, (M ⊗ₖ Y) (p, r) (p, r)) = M.trace * Y r r := by
    simp only [Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  have hKerDec := c2_ker_decomp X hd hH
  have hDiag0 := hKerDec.1
  -- All trace/diagonal identities for pairwise bus projections:
  have hBusTr0 :
      (c2BusP_vp * X * c2BusP_vm).trace = 0 ∧ (c2BusP_vm * X * c2BusP_vp).trace = 0 ∧
      (c2BusP_vp * X * c2BusP_2).trace = 0 ∧ (c2BusP_2 * X * c2BusP_vp).trace = 0 ∧
      (c2BusP_vp * X * c2BusP_3).trace = 0 ∧ (c2BusP_3 * X * c2BusP_vp).trace = 0 ∧
      (c2BusP_vm * X * c2BusP_2).trace = 0 ∧ (c2BusP_2 * X * c2BusP_vm).trace = 0 ∧
      (c2BusP_vm * X * c2BusP_3).trace = 0 ∧ (c2BusP_3 * X * c2BusP_vm).trace = 0 ∧
      (c2BusP_2 * X * c2BusP_3).trace = 0 ∧ (c2BusP_3 * X * c2BusP_2).trace = 0 ∧
      (c2BusP_vp * X * c2BusE_2vm).trace = 0 ∧ (c2BusE_vm2 * X * c2BusP_vp).trace = 0 ∧
      (c2BusP_vp * X * c2BusE_vm2).trace = 0 ∧ (c2BusE_2vm * X * c2BusP_vp).trace = 0 ∧
      (c2BusE_vm2 * X * c2BusE_vm2).trace = 0 ∧ (c2BusE_2vm * X * c2BusE_2vm).trace = 0 ∧
      (c2BusE_vm2 * X * c2BusP_3).trace = 0 ∧ (c2BusP_3 * X * c2BusE_2vm).trace = 0 ∧
      (c2BusE_2vm * X * c2BusP_3).trace = 0 ∧ (c2BusP_3 * X * c2BusE_vm2).trace = 0 := by
    have hBus := c2Bus_mul_table
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [Matrix.trace_mul_cycle]; simp [hBus])
  have hBusDiag0 (r : L2) :
      (c2BusP_vp * X * c2BusP_2) r r = 0 ∧ (c2BusP_2 * X * c2BusP_vp) r r = 0 ∧
      (c2BusP_vp * X * c2BusP_3) r r = 0 ∧ (c2BusP_3 * X * c2BusP_vp) r r = 0 ∧
      (c2BusP_vm * X * c2BusP_2) r r = 0 ∧ (c2BusP_2 * X * c2BusP_vm) r r = 0 ∧
      (c2BusP_vm * X * c2BusP_3) r r = 0 ∧ (c2BusP_3 * X * c2BusP_vm) r r = 0 ∧
      (c2BusP_2 * X * c2BusP_3) r r = 0 ∧ (c2BusP_3 * X * c2BusP_2) r r = 0 ∧
      (c2BusP_vp * X * c2BusE_vm2) r r = 0 ∧ (c2BusE_2vm * X * c2BusP_vp) r r = 0 ∧
      (c2BusE_vm2 * X * c2BusE_vm2) r r = 0 ∧ (c2BusE_2vm * X * c2BusE_2vm) r r = 0 ∧
      (c2BusE_vm2 * X * c2BusP_3) r r = 0 ∧ (c2BusP_3 * X * c2BusE_2vm) r r = 0 ∧
      (c2BusE_2vm * X * c2BusP_3) r r = 0 ∧ (c2BusP_3 * X * c2BusE_vm2) r r = 0 := by
    rcases r with ⟨q, b⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (fin_cases q <;> fin_cases b <;>
        simp [c2BusP_vp, c2BusP_vm, c2BusE_vm2, c2BusE_2vm, c2BusP_2, c2BusP_3, matUnit,
          Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two])
  have hDiagAnti0 :
      c2BusE_vm2 * X * c2BusE_2vm = 0 ∧ c2BusE_2vm * X * c2BusE_vm2 = 0 := by
    have h10 := hd (1, 0)
    have h00 := hd (0, 0); have h01 := hd (0, 1)
    have hSum01 : X (0, 1) (0, 0) + X (0, 0) (0, 1) = 0 := by
      simpa [c2H01, matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] using hH
    constructor
    · ext ⟨q1, b1⟩ ⟨q2, b2⟩
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [c2BusE_vm2, c2BusE_2vm, Matrix.mul_apply, h10]
    · ext ⟨q1, b1⟩ ⟨q2, b2⟩
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [c2BusE_vm2, c2BusE_2vm, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, h00, h01]
      linear_combination (-12 / 25 : ℂ) * hSum01
  have hCrossDiagCancel (r : L2) :
      (c2BusP_vp * X * c2BusP_vm) r r + (c2BusP_vm * X * c2BusP_vp) r r = 0 := by
    obtain ⟨α, hα⟩ := hKerDec.2
    have hE := congrFun (congrFun hα r) r
    rcases r with ⟨q, b⟩
    fin_cases q <;> fin_cases b <;>
      (simp only [Matrix.add_apply] at hE; rw [hE]; norm_num)
  have hPopEq (r : L2) :
      (compressedEffect c2Om W r * X).trace = ∑ p : Path, (W * (c2Om ⊗ₖ X) * Wᴴ) (p, r) (p, r) := by
    rw [compressedEffect_trace_eq_diag_sum]
  rcases hW with rfl | rfl
  · -- Case 1: Diagonal on `{|v_-⟩, |2⟩}`
    have hExpand :
        ((Ap ⊗ₖ Bp) ⊗ₖ c2BusP_vp + (Ap ⊗ₖ B0) ⊗ₖ c2BusP_vm +
          ((c2Y * Ap * c2Y) ⊗ₖ B1) ⊗ₖ c2BusP_2 + (A3 ⊗ₖ B3) ⊗ₖ c2BusP_3) *
        (c2Om ⊗ₖ X) *
        ((Ap ⊗ₖ Bp) ⊗ₖ c2BusP_vp + (Ap ⊗ₖ B0) ⊗ₖ c2BusP_vm +
          ((c2Y * Ap * c2Y) ⊗ₖ B1) ⊗ₖ c2BusP_2 + (A3 ⊗ₖ B3) ⊗ₖ c2BusP_3)ᴴ =
        ((Ap * c2Sig * Apᴴ) ⊗ₖ (Bp * c2Sig * B0ᴴ)) ⊗ₖ (c2BusP_vp * X * c2BusP_vm) +
        ((Ap * c2Sig * Apᴴ) ⊗ₖ (B0 * c2Sig * Bpᴴ)) ⊗ₖ (c2BusP_vm * X * c2BusP_vp) +
        ( ((Ap * c2Sig * (c2Y * Ap * c2Y)ᴴ) ⊗ₖ (Bp * c2Sig * B1ᴴ)) ⊗ₖ (c2BusP_vp * X * c2BusP_2) +
          ((Ap * c2Sig * A3ᴴ) ⊗ₖ (Bp * c2Sig * B3ᴴ)) ⊗ₖ (c2BusP_vp * X * c2BusP_3) +
          ((Ap * c2Sig * (c2Y * Ap * c2Y)ᴴ) ⊗ₖ (B0 * c2Sig * B1ᴴ)) ⊗ₖ (c2BusP_vm * X * c2BusP_2) +
          ((Ap * c2Sig * A3ᴴ) ⊗ₖ (B0 * c2Sig * B3ᴴ)) ⊗ₖ (c2BusP_vm * X * c2BusP_3) +
          (((c2Y * Ap * c2Y) * c2Sig * Apᴴ) ⊗ₖ (B1 * c2Sig * Bpᴴ)) ⊗ₖ (c2BusP_2 * X * c2BusP_vp) +
          (((c2Y * Ap * c2Y) * c2Sig * Apᴴ) ⊗ₖ (B1 * c2Sig * B0ᴴ)) ⊗ₖ (c2BusP_2 * X * c2BusP_vm) +
          (((c2Y * Ap * c2Y) * c2Sig * A3ᴴ) ⊗ₖ (B1 * c2Sig * B3ᴴ)) ⊗ₖ (c2BusP_2 * X * c2BusP_3) +
          ((A3 * c2Sig * Apᴴ) ⊗ₖ (B3 * c2Sig * Bpᴴ)) ⊗ₖ (c2BusP_3 * X * c2BusP_vp) +
          ((A3 * c2Sig * Apᴴ) ⊗ₖ (B3 * c2Sig * B0ᴴ)) ⊗ₖ (c2BusP_3 * X * c2BusP_vm) +
          ((A3 * c2Sig * (c2Y * Ap * c2Y)ᴴ) ⊗ₖ (B3 * c2Sig * B1ᴴ)) ⊗ₖ (c2BusP_3 * X * c2BusP_2) ) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
        hAdj.1, hAdj.2.1, hAdj.2.2.2.2.1, hAdj.2.2.2.2.2.1, c2Om,
        Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
        hDiag0.1, hDiag0.2.1, hDiag0.2.2.1, hDiag0.2.2.2,
        Matrix.kronecker_zero, add_zero, zero_add]
      abel
    constructor
    · rw [hExpand]
      simp only [hPtrAdd, hPtrKron, hBusTr0, zero_smul, add_zero]
    · intro r
      rw [hPopEq, hExpand]
      simp only [Matrix.add_apply, Finset.sum_add_distrib, hPopKron, hBusDiag0 r,
        mul_zero, add_zero]
      have hTrA : (Ap * c2Sig * Apᴴ).trace = 1 := by
        rw [Matrix.trace_mul_cycle, hAp.2.1, Matrix.one_mul]
        simp [c2Sig, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
      have hTrB1 : (Bp * c2Sig * B0ᴴ).trace = ((Classical.choose hR0 : ℝ) : ℂ) :=
        c2_trace_real_of_rel hR0
      have hTrB2 : (B0 * c2Sig * Bpᴴ).trace = ((Classical.choose hR0 : ℝ) : ℂ) := by
        have hSym : (B0 * c2Sig * Bpᴴ).trace = star (Bp * c2Sig * B0ᴴ).trace := by
          have hHsig : c2Sig.IsHermitian := by
            rw [Matrix.IsHermitian]; ext a b; fin_cases a <;> fin_cases b <;>
              simp [c2Sig, Matrix.conjTranspose_apply]
          rw [← Matrix.trace_conjTranspose]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hHsig.eq,
            Matrix.mul_assoc]
        rw [hSym, hTrB1, Complex.star_def, Complex.conj_ofReal]
      have hKrTr (P Q : QMat) : (P ⊗ₖ Q).trace = P.trace * Q.trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hKrTr, hKrTr, hTrA, hTrB1, hTrB2, one_mul, ← mul_add, hCrossDiagCancel r, mul_zero]
  · -- Case 2: Anti-diagonal on `{|v_-⟩, |2⟩}`
    have hExpand :
        ((Ap ⊗ₖ Bp) ⊗ₖ c2BusP_vp + ((Ap * c2Y) ⊗ₖ B1) ⊗ₖ c2BusE_vm2 +
          ((c2Y * Ap) ⊗ₖ B0) ⊗ₖ c2BusE_2vm + (A3 ⊗ₖ B3) ⊗ₖ c2BusP_3) *
        (c2Om ⊗ₖ X) *
        ((Ap ⊗ₖ Bp) ⊗ₖ c2BusP_vp + ((Ap * c2Y) ⊗ₖ B1) ⊗ₖ c2BusE_vm2 +
          ((c2Y * Ap) ⊗ₖ B0) ⊗ₖ c2BusE_2vm + (A3 ⊗ₖ B3) ⊗ₖ c2BusP_3)ᴴ =
        ((Ap * c2Sig * (Ap * c2Y)ᴴ) ⊗ₖ (Bp * c2Sig * B1ᴴ)) ⊗ₖ (c2BusP_vp * X * c2BusE_2vm) +
        (((Ap * c2Y) * c2Sig * Apᴴ) ⊗ₖ (B1 * c2Sig * Bpᴴ)) ⊗ₖ (c2BusE_vm2 * X * c2BusP_vp) +
        ( ((Ap * c2Sig * (c2Y * Ap)ᴴ) ⊗ₖ (Bp * c2Sig * B0ᴴ)) ⊗ₖ (c2BusP_vp * X * c2BusE_vm2) +
          ((Ap * c2Sig * A3ᴴ) ⊗ₖ (Bp * c2Sig * B3ᴴ)) ⊗ₖ (c2BusP_vp * X * c2BusP_3) +
          (((Ap * c2Y) * c2Sig * (c2Y * Ap)ᴴ) ⊗ₖ (B1 * c2Sig * B0ᴴ)) ⊗ₖ (c2BusE_vm2 * X * c2BusE_vm2) +
          (((Ap * c2Y) * c2Sig * A3ᴴ) ⊗ₖ (B1 * c2Sig * B3ᴴ)) ⊗ₖ (c2BusE_vm2 * X * c2BusP_3) +
          (((c2Y * Ap) * c2Sig * Apᴴ) ⊗ₖ (B0 * c2Sig * Bpᴴ)) ⊗ₖ (c2BusE_2vm * X * c2BusP_vp) +
          (((c2Y * Ap) * c2Sig * (Ap * c2Y)ᴴ) ⊗ₖ (B0 * c2Sig * B1ᴴ)) ⊗ₖ (c2BusE_2vm * X * c2BusE_2vm) +
          (((c2Y * Ap) * c2Sig * A3ᴴ) ⊗ₖ (B0 * c2Sig * B3ᴴ)) ⊗ₖ (c2BusE_2vm * X * c2BusP_3) +
          ((A3 * c2Sig * Apᴴ) ⊗ₖ (B3 * c2Sig * Bpᴴ)) ⊗ₖ (c2BusP_3 * X * c2BusP_vp) +
          ((A3 * c2Sig * (Ap * c2Y)ᴴ) ⊗ₖ (B3 * c2Sig * B1ᴴ)) ⊗ₖ (c2BusP_3 * X * c2BusE_2vm) +
          ((A3 * c2Sig * (c2Y * Ap)ᴴ) ⊗ₖ (B3 * c2Sig * B0ᴴ)) ⊗ₖ (c2BusP_3 * X * c2BusE_vm2) ) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
        hAdj.1, hAdj.2.2.1, hAdj.2.2.2.1, hAdj.2.2.2.2.2.1, c2Om,
        Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
        hDiag0.1, hDiag0.2.2.2, hDiagAnti0.1, hDiagAnti0.2,
        Matrix.kronecker_zero, add_zero, zero_add]
      abel
    constructor
    · rw [hExpand]
      simp only [hPtrAdd, hPtrKron, hBusTr0, zero_smul, add_zero]
    · intro r
      rw [hPopEq, hExpand]
      simp only [Matrix.add_apply, Finset.sum_add_distrib, hPopKron, hBusDiag0 r,
        mul_zero, add_zero]
      have hTrY1 : (Ap * c2Sig * (Ap * c2Y)ᴴ).trace = 0 := by
        rw [Matrix.conjTranspose_mul, c2Y_herm, Matrix.trace_mul_cycle, Matrix.mul_assoc c2Y,
          hAp.2.1, Matrix.mul_one, Matrix.trace_mul_comm, c2_trace_Y_sig_zero]
      have hTrY2 : ((Ap * c2Y) * c2Sig * Apᴴ).trace = 0 := by
        rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc Apᴴ Ap c2Y,
          hAp.2.1, Matrix.one_mul, Matrix.trace_mul_comm, c2_trace_Y_sig_zero]
      have hKrTr (P Q : QMat) : (P ⊗ₖ Q).trace = P.trace * Q.trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      simp only [hKrTr, hTrY1, hTrY2, zero_mul, add_zero]

def c2Xdiag : B2 :=
  -matUnit (0, 0) (0, 0) + matUnit (0, 1) (0, 1) -
  ((7 / 24 : ℂ)) • (matUnit (0, 0) (0, 1) + matUnit (0, 1) (0, 0))

/-- **THEOREM 4 (`nonflip_local_col_kill`):**
Exact `ℚ(i)` infinite-group two-sided `ClockNonFlip` single-site colliding obstruction &
simultaneous triple kill (`UA * D * UB * UA`, `UA * DB * UB * UA`, weighted `hCompare`,
and native observable-span rank collapse `X_diag`). -/
theorem nonflip_local_col_kill :
    -- (1) Clocks & state: faithful mixed–mixed, unitary, hLA_sim = hLB_sim, strict two-sided NonFlip
    c2Sig.PosSemidef ∧ c2Sig.det ≠ 0 ∧
    (∀ c : Qubit, (c2LA c)ᴴ * c2LA c = 1 ∧ c2LA c * (c2LA c)ᴴ = 1) ∧
    (∃ U : QMat, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ c2LA 1 = U * c2LA 0 * Uᴴ) ∧
    (c2LA 0 * c2Sig * (c2LA 1)ᴴ).trace = (3 / 5 : ℂ) ∧
    ¬ Commute (((c2LA 1)ᴴ * c2LA 0) * c2Sig * ((c2LA 1)ᴴ * c2LA 0)ᴴ) c2Sig ∧
    -- (2) Infinite unitary group NonFlipLocalColGroup containing UA, DA, DB, D with UA*DA = DA*UA
    ((1 : G2) ∈ NonFlipLocalColGroup ∧
     (∀ W ∈ NonFlipLocalColGroup, Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧
     (∀ W1 ∈ NonFlipLocalColGroup, ∀ W2 ∈ NonFlipLocalColGroup, W1 * W2 ∈ NonFlipLocalColGroup) ∧
     (∀ W ∈ NonFlipLocalColGroup, Wᴴ ∈ NonFlipLocalColGroup) ∧
     c2UA ∈ NonFlipLocalColGroup ∧ c2DA ∈ NonFlipLocalColGroup ∧
     c2DB ∈ NonFlipLocalColGroup ∧ c2D ∈ NonFlipLocalColGroup ∧
     c2UA * c2DA = c2DA * c2UA) ∧
    -- (3) 100% hAnn on ALL of NonFlipLocalColGroup across ALL of ker(X_{01}), WITH cross-order collision!
    (∀ W ∈ NonFlipLocalColGroup, ∀ X : B2,
      (∀ i : L2, X i i = 0) → (c2H01 * X).trace = 0 →
      partialTraceRight (W * (c2Om ⊗ₖ X) * Wᴴ) = 0 ∧
      ∀ r : L2, (compressedEffect c2Om W r * X).trace = 0) ∧
    (compressedEffect c2Om c2UA (0, 0) (0, 0) (0, 0) = (81 / 625 : ℂ) ∧
     compressedEffect c2Om c2UA (0, 0) (1, 0) (1, 0) = (16 / 25 : ℂ)) ∧
    -- (4) Simultaneous TRIPLE exact Q(i) kill:
    --     (4a) Two-site word UA * D * UB * UA (and UA * DB * UB * UA) violates hAnn_pop at -432/3125
    ((∀ i : L2, matUnit (0, 0) (1, 0) i i = 0) ∧ (c2H01 * matUnit (0, 0) (1, 0)).trace = 0 ∧
     (compressedEffect c2Om (c2UA * c2D * c2UB * c2UA) (0, 0) * matUnit (0, 0) (1, 0)).trace =
       (-432 / 3125 : ℂ) ∧
     (compressedEffect c2Om (c2UA * c2DB * c2UB * c2UA) (0, 0) * matUnit (0, 0) (1, 0)).trace =
       (-432 / 3125 : ℂ)) ∧
    --     (4b) Weighted hCompare fails for UA at exact entry 384/625 ≠ 0
    (∀ (K : Matter) (f : L2 → ℂ),
      c2UAᴴ * outputOrderSign (Prod.fst : L2 → Qubit) * c2UA * (c2Om ⊗ₖ (1 : B2)) ≠
        (K * c2Om) ⊗ₖ Matrix.diagonal f) ∧
    --     (4c) UA alone has diagonal-nonzero native kernel vector X_diag (rank ≤ 4, not Strict B2!)
    (InQuantumShadowKernel c2Om c2UA c2Xdiag ∧ c2Xdiag (0, 0) (0, 0) = -1) := by
  have hSigPSD : c2Sig.PosSemidef := by
    have h : c2Sig = Matrix.diagonal (fun b : Qubit => if b = 0 then (4 / 5 : ℂ) else 1 / 5) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [c2Sig]
    rw [h, Matrix.posSemidef_diagonal_iff]
    intro b; fin_cases b <;> (simp [Complex.le_def]; try norm_num)
  have hSigDet : c2Sig.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [c2Sig]
  have hTrCross : (c2LA 0 * c2Sig * (c2LA 1)ᴴ).trace = (3 / 5 : ℂ) := by
    rw [Matrix.trace_mul_cycle]
    change (c2L1ᴴ * c2L0 * c2Sig).trace = 3 / 5
    rw [c2L1H_mul_L0]
    simp [c2Sig, c2X, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hNonFlip : ¬ Commute (((c2LA 1)ᴴ * c2LA 0) * c2Sig * ((c2LA 1)ᴴ * c2LA 0)ᴴ) c2Sig := by
    intro hC
    have h01 := congrFun (congrFun hC.eq 0) 1
    change (((c2L1ᴴ * c2L0) * c2Sig * (c2L1ᴴ * c2L0)ᴴ) * c2Sig) 0 1 =
      (c2Sig * ((c2L1ᴴ * c2L0) * c2Sig * (c2L1ᴴ * c2L0)ᴴ)) 0 1 at h01
    rw [c2L1H_mul_L0] at h01
    simp [c2Sig, c2X, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h01
    ring_nf at h01
    have hIm := congrArg Complex.im h01
    simp at hIm
    norm_num at hIm
  have hCol : compressedEffect c2Om c2UA (0, 0) (0, 0) (0, 0) = (81 / 625 : ℂ) ∧
      compressedEffect c2Om c2UA (0, 0) (1, 0) (1, 0) = (16 / 25 : ℂ) := by
    have hUA_entry (a1 b1 a2 b2 : Qubit) (x1 x2 : L2) :
        c2UA ((a1, b1), x1) ((a2, b2), x2) =
          if b1 = b2 then
            (if a1 = a2 then (c2BusP_vp x1 x2 + c2BusP_3 x1 x2) else 0) +
            c2Y a1 a2 * (c2BusE_vm2 x1 x2 + c2BusE_2vm x1 x2)
          else 0 := by
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [c2UA, c2LocalG, localLiftA_apply, Matrix.kroneckerMap_apply]
    constructor
    · simp only [compressedEffect, c2Om, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hUA_entry]
      simp [c2Sig, c2Y, c2BusP_vp, c2BusP_3, c2BusE_vm2, c2BusE_2vm, matUnit]
      norm_num
    · simp only [compressedEffect, c2Om, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hUA_entry]
      simp [c2Sig, c2Y, c2BusP_vp, c2BusP_3, c2BusE_vm2, c2BusE_2vm, matUnit]
      ring_nf; simp [Complex.I_sq]; norm_num
  have hTwoSite :
      (compressedEffect c2Om (c2UA * c2D * c2UB * c2UA) (0, 0) * matUnit (0, 0) (1, 0)).trace =
        (-432 / 3125 : ℂ) ∧
      (compressedEffect c2Om (c2UA * c2DB * c2UB * c2UA) (0, 0) * matUnit (0, 0) (1, 0)).trace =
        (-432 / 3125 : ℂ) := by
    -- Compute `(c2UA * c2D * c2UB * c2UA)` and `(c2UA * c2DB * c2UB * c2UA)` cleanly via block table!
    have hBus := c2Bus_mul_table
    have hAdj := c2Bus_adj_sum
    have hUA_blk : c2UA = ((1 : QMat) ⊗ₖ 1) ⊗ₖ c2BusP_vp + (c2Y ⊗ₖ 1) ⊗ₖ c2BusE_vm2 +
        (c2Y ⊗ₖ 1) ⊗ₖ c2BusE_2vm + ((1 : QMat) ⊗ₖ 1) ⊗ₖ c2BusP_3 := by
      ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [c2UA, c2LocalG, localLiftA_apply, Matrix.kroneckerMap_apply] <;> ring
    have hUB_blk : c2UB = ((1 : QMat) ⊗ₖ 1) ⊗ₖ c2BusP_vp + ((1 : QMat) ⊗ₖ c2Y) ⊗ₖ c2BusE_vm2 +
        ((1 : QMat) ⊗ₖ c2Y) ⊗ₖ c2BusE_2vm + ((1 : QMat) ⊗ₖ 1) ⊗ₖ c2BusP_3 := by
      ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [c2UB, c2LocalG, localLiftB_apply, Matrix.kroneckerMap_apply] <;> ring
    have hDB_blk : c2DB = ((1 : QMat) ⊗ₖ c2L0) ⊗ₖ c2BusP_vp + ((1 : QMat) ⊗ₖ c2L0) ⊗ₖ c2BusP_vm +
        ((1 : QMat) ⊗ₖ c2L1) ⊗ₖ c2BusP_2 + ((1 : QMat) ⊗ₖ c2L1) ⊗ₖ c2BusP_3 := by
      rw [← Matrix.kronecker_add, hAdj.2.2.2.2.2.2.2.1, add_assoc, ← Matrix.kronecker_add,
        hAdj.2.2.2.2.2.2.2.2]
      ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
      by_cases ha : a1 = a2 <;> simp [c2DB, localLiftB_apply, Matrix.kroneckerMap_apply, ha]
    have hD_blk : c2D = (c2L0 ⊗ₖ c2L0) ⊗ₖ c2BusP_vp + (c2L0 ⊗ₖ c2L0) ⊗ₖ c2BusP_vm +
        (c2L1 ⊗ₖ c2L1) ⊗ₖ c2BusP_2 + (c2L1 ⊗ₖ c2L1) ⊗ₖ c2BusP_3 := by
      rw [← Matrix.kronecker_add, hAdj.2.2.2.2.2.2.2.1, add_assoc, ← Matrix.kronecker_add,
        hAdj.2.2.2.2.2.2.2.2]
      ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
      simp [c2D, sharedTemporalOp, Fin.sum_univ_two, c2LA, c2LB]
    have hUBUA : c2UB * c2UA = ((1 : QMat) ⊗ₖ 1) ⊗ₖ c2BusP_vp + (c2Y ⊗ₖ c2Y) ⊗ₖ c2BusP_vm +
        (c2Y ⊗ₖ c2Y) ⊗ₖ c2BusP_2 + ((1 : QMat) ⊗ₖ 1) ⊗ₖ c2BusP_3 := by
      rw [hUB_blk, hUA_blk]
      simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hBus,
        Matrix.kronecker_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
      abel
    have hW1_eq : c2UA * c2D * c2UB * c2UA =
        (c2L0 ⊗ₖ c2L0) ⊗ₖ c2BusP_vp + ((c2Y * c2L1 * c2Y) ⊗ₖ (c2L1 * c2Y)) ⊗ₖ c2BusE_vm2 +
        ((c2Y * c2L0 * c2Y) ⊗ₖ (c2L0 * c2Y)) ⊗ₖ c2BusE_2vm + (c2L1 ⊗ₖ c2L1) ⊗ₖ c2BusP_3 := by
      rw [Matrix.mul_assoc (c2UA * c2D), hUBUA, hUA_blk, hD_blk]
      simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hBus,
        Matrix.kronecker_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.mul_assoc]
      abel
    have hW2_eq : c2UA * c2DB * c2UB * c2UA =
        ((1 : QMat) ⊗ₖ c2L0) ⊗ₖ c2BusP_vp + ((1 : QMat) ⊗ₖ (c2L1 * c2Y)) ⊗ₖ c2BusE_vm2 +
        ((1 : QMat) ⊗ₖ (c2L0 * c2Y)) ⊗ₖ c2BusE_2vm + ((1 : QMat) ⊗ₖ c2L1) ⊗ₖ c2BusP_3 := by
      rw [Matrix.mul_assoc (c2UA * c2DB), hUBUA, hUA_blk, hDB_blk]
      simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hBus,
        Matrix.kronecker_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, c2Y_sq]
      abel
    have hYL1Y : c2Y * c2L1 * c2Y = c2L0 := by
      rw [← c2Y_L0_Y]
      calc c2Y * (c2Y * c2L0 * c2Y) * c2Y
          = (c2Y * c2Y) * c2L0 * (c2Y * c2Y) := by simp only [Matrix.mul_assoc]
        _ = c2L0 := by rw [c2Y_sq, Matrix.one_mul, Matrix.mul_one]
    have hEvalPop (A0 B0 A1 B1 : QMat) (W : G2)
        (hW : W = (A0 ⊗ₖ B0) ⊗ₖ c2BusP_vp + (A1 ⊗ₖ B1) ⊗ₖ c2BusE_vm2 +
                  ((c2Y * c2L0 * c2Y) ⊗ₖ (c2L0 * c2Y)) ⊗ₖ c2BusE_2vm + (c2L1 ⊗ₖ c2L1) ⊗ₖ c2BusP_3 ∨
              W = (A0 ⊗ₖ B0) ⊗ₖ c2BusP_vp + (A1 ⊗ₖ B1) ⊗ₖ c2BusE_vm2 +
                  ((1 : QMat) ⊗ₖ (c2L0 * c2Y)) ⊗ₖ c2BusE_2vm + ((1 : QMat) ⊗ₖ c2L1) ⊗ₖ c2BusP_3)
        (hA : (A0 * c2Sig * A1ᴴ).trace = 1) (hB : (B0 * c2Sig * B1ᴴ).trace = (-12 / 25 : ℂ)) :
        (compressedEffect c2Om W (0, 0) * matUnit ((0, 0) : L2) ((1, 0) : L2)).trace = (-432 / 3125 : ℂ) := by
      rw [compressedEffect_trace_eq_diag_sum]
      have hPopK (M : Matter) (Y : B2) :
          (∑ p : Path, (M ⊗ₖ Y) (p, (0, 0)) (p, (0, 0))) = M.trace * Y (0, 0) (0, 0) := by
        simp only [Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
      have hE02_zero :
          (c2BusP_vp * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusP_vp) (0, 0) (0, 0) = 0 ∧
          (c2BusP_vp * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusE_vm2) (0, 0) (0, 0) = 0 ∧
          (c2BusP_vp * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusP_3) (0, 0) (0, 0) = 0 ∧
          (c2BusE_vm2 * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusP_vp) (0, 0) (0, 0) = 0 ∧
          (c2BusE_vm2 * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusE_2vm) (0, 0) (0, 0) = 0 ∧
          (c2BusE_vm2 * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusE_vm2) (0, 0) (0, 0) = 0 ∧
          (c2BusE_vm2 * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusP_3) (0, 0) (0, 0) = 0 ∧
          (c2BusE_2vm * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusP_vp) (0, 0) (0, 0) = 0 ∧
          (c2BusE_2vm * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusE_2vm) (0, 0) (0, 0) = 0 ∧
          (c2BusE_2vm * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusE_vm2) (0, 0) (0, 0) = 0 ∧
          (c2BusE_2vm * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusP_3) (0, 0) (0, 0) = 0 ∧
          (c2BusP_3 * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusP_vp) (0, 0) (0, 0) = 0 ∧
          (c2BusP_3 * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusE_2vm) (0, 0) (0, 0) = 0 ∧
          (c2BusP_3 * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusE_vm2) (0, 0) (0, 0) = 0 ∧
          (c2BusP_3 * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusP_3) (0, 0) (0, 0) = 0 ∧
          (c2BusP_vp * matUnit ((0, 0) : L2) ((1, 0) : L2) * c2BusE_2vm) (0, 0) (0, 0) = (36 / 125 : ℂ) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (simp [c2BusP_vp, c2BusE_vm2, c2BusE_2vm, c2BusP_3, matUnit,
            Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]; try norm_num)
      have hKrTr (P Q : QMat) : (P ⊗ₖ Q).trace = P.trace * Q.trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      rcases hW with rfl | rfl <;>
        (simp only [c2Om, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
          hAdj.1, hAdj.2.2.1, hAdj.2.2.2.1, hAdj.2.2.2.2.2.1,
          Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
          Matrix.add_apply, Finset.sum_add_distrib, hPopK, hE02_zero, mul_zero, add_zero, zero_add]
         rw [hKrTr, hA, hB]; norm_num)
    have hTrL0 : (c2L0 * c2Sig * c2L0ᴴ).trace = 1 := by
      rw [Matrix.trace_mul_cycle, c2L0_L1_unit.1.1, Matrix.one_mul]
      simp [c2Sig, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
    have hTr1 : ((1 : QMat) * c2Sig * (1 : QMat)ᴴ).trace = 1 := by
      simp [c2Sig, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
    have hTrB : (c2L0 * c2Sig * (c2L1 * c2Y)ᴴ).trace = (-12 / 25 : ℂ) := by
      rw [Matrix.conjTranspose_mul, c2Y_herm, Matrix.trace_mul_cycle, Matrix.mul_assoc c2Y,
        c2L1H_mul_L0]
      simp [c2Sig, c2X, c2Y, Matrix.trace, Matrix.diag_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf; rw [Complex.I_sq]; norm_num
    refine ⟨?_, ?_⟩
    · rw [hYL1Y] at hW1_eq
      exact hEvalPop c2L0 c2L0 c2L0 (c2L1 * c2Y) (c2UA * c2D * c2UB * c2UA) (Or.inl hW1_eq) hTrL0 hTrB
    · exact hEvalPop 1 c2L0 1 (c2L1 * c2Y) (c2UA * c2DB * c2UB * c2UA) (Or.inr hW2_eq) hTr1 hTrB
  have hCmpFail : ∀ (K : Matter) (f : L2 → ℂ),
      c2UAᴴ * outputOrderSign (Prod.fst : L2 → Qubit) * c2UA * (c2Om ⊗ₖ (1 : B2)) ≠
        (K * c2Om) ⊗ₖ Matrix.diagonal f := by
    intro K f hEq
    have hEnt := congrFun (congrFun hEq ((0, 0), (0, 0))) ((0, 0), (0, 1))
    have hRHS : ((K * c2Om) ⊗ₖ Matrix.diagonal f) ((0, 0), (0, 0)) ((0, 0), (0, 1)) = 0 := by
      simp [Matrix.kroneckerMap_apply]
    rw [hRHS] at hEnt
    have hUA_entry (a1 b1 a2 b2 : Qubit) (x1 x2 : L2) :
        c2UA ((a1, b1), x1) ((a2, b2), x2) =
          if b1 = b2 then
            (if a1 = a2 then (c2BusP_vp x1 x2 + c2BusP_3 x1 x2) else 0) +
            c2Y a1 a2 * (c2BusE_vm2 x1 x2 + c2BusE_2vm x1 x2)
          else 0 := by
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [c2UA, c2LocalG, localLiftA_apply, Matrix.kroneckerMap_apply]
    have hVal : (c2UAᴴ * outputOrderSign (Prod.fst : L2 → Qubit) * c2UA * (c2Om ⊗ₖ (1 : B2)))
        ((0, 0), (0, 0)) ((0, 0), (0, 1)) = (384 / 625 : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        outputOrderSign, Matrix.diagonal_apply, c2Om, Fintype.sum_prod_type, Fin.sum_univ_two,
        hUA_entry]
      simp [c2Sig, c2Y, c2BusP_vp, c2BusP_3, c2BusE_vm2, c2BusE_2vm, matUnit]
      ring_nf; simp [Complex.I_sq]; norm_num
    rw [hVal] at hEnt
    norm_num at hEnt
  have hXdiagKer : InQuantumShadowKernel c2Om c2UA c2Xdiag := by
    have hUA_entry (a1 b1 a2 b2 : Qubit) (x1 x2 : L2) :
        c2UA ((a1, b1), x1) ((a2, b2), x2) =
          if b1 = b2 then
            (if a1 = a2 then (c2BusP_vp x1 x2 + c2BusP_3 x1 x2) else 0) +
            c2Y a1 a2 * (c2BusE_vm2 x1 x2 + c2BusE_2vm x1 x2)
          else 0 := by
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [c2UA, c2LocalG, localLiftA_apply, Matrix.kroneckerMap_apply]
    refine ⟨fun j => ?_, fun c => ?_⟩
    · rcases j with ⟨q, b⟩
      fin_cases q <;> fin_cases b <;>
        (simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, compressedEffect,
          c2Xdiag, c2Om, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, hUA_entry]
         simp [c2Sig, c2Y, c2BusP_vp, c2BusP_3, c2BusE_vm2, c2BusE_2vm, matUnit]) <;> ring
    · fin_cases c <;>
        simp [c2Xdiag, orderProj, matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two]
  refine ⟨hSigPSD, hSigDet,
    fun c => by fin_cases c <;> [exact c2L0_L1_unit.1; exact c2L0_L1_unit.2],
    ⟨c2Z, by rw [c2Z_herm, c2Z_sq], by rw [c2Z_herm, c2Z_sq], by rw [c2Z_herm]; exact c2Z_L0_Z.symm⟩,
    hTrCross, hNonFlip,
    ⟨c2Group_one, c2Group_unit, c2Group_mul, c2Group_adj,
     c2Group_UA_mem, c2Group_DA_mem, c2Group_DB_mem,
     by rw [c2D_eq_DA_mul_DB]; exact c2Group_mul _ c2Group_DA_mem _ c2Group_DB_mem,
     c2UA_comm_DA⟩,
    c2Group_hAnn, hCol,
    ⟨fun ⟨q, b⟩ => by fin_cases q <;> fin_cases b <;> simp [matUnit],
     by simp [c2H01, matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
       Fintype.sum_prod_type, Fin.sum_univ_two],
     hTwoSite.1, hTwoSite.2⟩,
    hCmpFail,
    ⟨hXdiagKer, by simp [c2Xdiag, matUnit]⟩⟩

end NonFlipLocalColObstruction

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CClockNonFlipFinish

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1CFinitePartition
open HeadlineShadowGQuantumB2NativeR1CCell1Close
open HeadlineShadowGQuantumB2NativeR1CClockNonFlipClose
open HeadlineShadowGQuantumB2NativeR1CClockNonFlipFinish

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Short-name export 1 (`< 55` chars): Universal unweighted `hCompare` cancellation & `(S, S^c)`
sector block-diagonality of `compressedEffect`, `H`, and `matUnit (0, b) (1, b) ∈ ker(T)` across
ALL finite nonempty buses `B` and ALL faithful mixed–mixed Strict-B2 `1C` instances. -/
theorem r1_1c_hCompare_sector_ker
    (ctx : QuantumContext B) (σ τ : CMatrix Qubit Qubit)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ) (H : CMatrix (Qubit × B) (Qubit × B))
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hComm : Commute K ctx.ω.matrix) (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    K * K = 1 ∧
    reachedOrderReflection ctx = K ⊗ₖ Matrix.diagonal f ∧
    (∀ j i k : Qubit × B, f i ≠ f k → compressedEffect ctx.ω.matrix ctx.T j i k = 0) ∧
    (∀ i k : Qubit × B, f i ≠ f k → H i k = 0) ∧
    (∀ i k : Qubit × B, f i ≠ f k → InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i k)) ∧
    (∀ b : B, InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit (0, b) (1, b)) ∧
              InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit (1, b) (0, b))) :=
  hCompare_sector_ker ctx σ τ hDetσ hDetτ hω K f H hf hOpp hComm hSq hCompare hKer

/-- Short-name export 2 (`< 55` chars): Zero-`H`-hypothesis opposite-order `ClockNonFlip`
local-letter population annihilation for every `b : B` and output `r`. -/
theorem r1_1c_nonflip_opp_order_pop
    (ctx : QuantumContext B) (σ τ : CMatrix Qubit Qubit)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (K : CMatrix Path Path) (f : Qubit × B → ℂ) (H : CMatrix (Qubit × B) (Qubit × B))
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : B, f (0, b) = -f (1, b))
    (hComm : Commute K ctx.ω.matrix) (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (b : B) (r : Qubit × B) :
    (¬ Commute (((ctx.LB 1)ᴴ * ctx.LB 0) * τ * ((ctx.LB 1)ᴴ * ctx.LB 0)ᴴ) τ →
      ∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)), localLiftA g ∈ ctx.G →
        (∑ a : Qubit,
          (g * ((ctx.LA 0 * σ * (ctx.LA 1)ᴴ) ⊗ₖ matUnit ((0 : Qubit), b) ((1 : Qubit), b)) * gᴴ)
            (a, r) (a, r)) = 0) ∧
    (¬ Commute (((ctx.LA 1)ᴴ * ctx.LA 0) * σ * ((ctx.LA 1)ᴴ * ctx.LA 0)ᴴ) σ →
      ∀ h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)), localLiftB h ∈ ctx.G →
        (∑ q : Qubit,
          (h * ((ctx.LB 0 * τ * (ctx.LB 1)ᴴ) ⊗ₖ matUnit ((0 : Qubit), b) ((1 : Qubit), b)) * hᴴ)
            (q, r) (q, r)) = 0) :=
  nonflip_opp_order_pop ctx σ τ hσ hτ hDetσ hDetτ hω K f H hf hOpp hComm hSq hCompare hKer b r

/-- Short-name export 3 (`< 55` chars): Universal `D * W * D` cross-order edge commutation with
`relClockA1C ctx ⊗ₖ relClockB1C ctx` across all `W ∈ ctx.G` and all finite nonempty `B`. -/
theorem r1_1c_DWD_cross_edge_comm
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (i j : Qubit × B) (hi0 : i.1 = 0) (hj1 : j.1 = 1) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let X : CMatrix (Qubit × B) (Qubit × B) := H j i • matUnit j i - H i j • matUnit i j
    let M : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
      (W * D) * (ctx.ω.matrix ⊗ₖ X) * (W * D)ᴴ
    let A0 : CMatrix Path Path := Matrix.of fun p q : Path =>
      ∑ r ∈ Finset.univ.filter (fun x : Qubit × B => x.1 = 0), M (p, r) (q, r)
    (relClockA1C ctx ⊗ₖ relClockB1C ctx) * A0 * (relClockA1C ctx ⊗ₖ relClockB1C ctx)ᴴ = A0 :=
  dwd_cross_edge_comm ctx H hKer W hW i j hi0 hj1

/-- Short-name export 4 (`< 55` chars): Exact `ℚ(i)` infinite-group two-sided `ClockNonFlip`
single-site colliding obstruction (`NonFlipLocalColGroup ⊇ ⟨UA, DA, DB, D⟩`) & simultaneous
triple exact kill (`UA * D * UB * UA`, `UA * DB * UB * UA`, weighted `hCompare`, native rank 4). -/
theorem r1_1c_nonflip_local_col_kill :
    c2Sig.PosSemidef ∧ c2Sig.det ≠ 0 ∧
    (∀ c : Qubit, (c2LA c)ᴴ * c2LA c = 1 ∧ c2LA c * (c2LA c)ᴴ = 1) ∧
    (∃ U : CMatrix Qubit Qubit, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ c2LA 1 = U * c2LA 0 * Uᴴ) ∧
    (c2LA 0 * c2Sig * (c2LA 1)ᴴ).trace = (3 / 5 : ℂ) ∧
    ¬ Commute (((c2LA 1)ᴴ * c2LA 0) * c2Sig * ((c2LA 1)ᴴ * c2LA 0)ᴴ) c2Sig ∧
    ((1 : CMatrix (Whole (Qubit × Fin 2)) (Whole (Qubit × Fin 2))) ∈ NonFlipLocalColGroup ∧
     (∀ W ∈ NonFlipLocalColGroup, Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧
     (∀ W1 ∈ NonFlipLocalColGroup, ∀ W2 ∈ NonFlipLocalColGroup, W1 * W2 ∈ NonFlipLocalColGroup) ∧
     (∀ W ∈ NonFlipLocalColGroup, Wᴴ ∈ NonFlipLocalColGroup) ∧
     c2UA ∈ NonFlipLocalColGroup ∧ c2DA ∈ NonFlipLocalColGroup ∧
     c2DB ∈ NonFlipLocalColGroup ∧ c2D ∈ NonFlipLocalColGroup ∧
     c2UA * c2DA = c2DA * c2UA) ∧
    (∀ W ∈ NonFlipLocalColGroup, ∀ X : CMatrix (Qubit × Fin 2) (Qubit × Fin 2),
      (∀ i : Qubit × Fin 2, X i i = 0) → (c2H01 * X).trace = 0 →
      partialTraceRight (W * (c2Om ⊗ₖ X) * Wᴴ) = 0 ∧
      ∀ r : Qubit × Fin 2, (compressedEffect c2Om W r * X).trace = 0) ∧
    (compressedEffect c2Om c2UA (0, 0) (0, 0) (0, 0) = (81 / 625 : ℂ) ∧
     compressedEffect c2Om c2UA (0, 0) (1, 0) (1, 0) = (16 / 25 : ℂ)) ∧
    ((∀ i : Qubit × Fin 2, matUnit (0, 0) (1, 0) i i = 0) ∧
     (c2H01 * matUnit (0, 0) (1, 0)).trace = 0 ∧
     (compressedEffect c2Om (c2UA * c2D * c2UB * c2UA) (0, 0) * matUnit (0, 0) (1, 0)).trace =
       (-432 / 3125 : ℂ) ∧
     (compressedEffect c2Om (c2UA * c2DB * c2UB * c2UA) (0, 0) * matUnit (0, 0) (1, 0)).trace =
       (-432 / 3125 : ℂ)) ∧
    (∀ (K : CMatrix Path Path) (f : Qubit × Fin 2 → ℂ),
      c2UAᴴ * outputOrderSign (Prod.fst : Qubit × Fin 2 → Qubit) * c2UA *
        (c2Om ⊗ₖ (1 : CMatrix (Qubit × Fin 2) (Qubit × Fin 2))) ≠
        (K * c2Om) ⊗ₖ Matrix.diagonal f) ∧
    (InQuantumShadowKernel c2Om c2UA c2Xdiag ∧ c2Xdiag (0, 0) (0, 0) = -1) :=
  nonflip_local_col_kill

end SixBirdsQGGR.Verdict
