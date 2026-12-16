import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureCloseAll
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedSignGram

/-! # Adjoint & Clocked Kernel Transport + 4-Way Joint-Sector Pinching for Strict `r = 1` `(1b)`

Implements `ROUTE-B2-R1-1B-TD-ADJOINT-KERNEL-TRANSPORT` cleanly and uniformly across
every finite nonempty bus `B` (`V2.V.ROWS.Q.1B`), reusing Modules #92, #93, and #98:

1. **Universal Adjoint & Clocked Off-Diagonal Proportionality (`ctx_strict_terminalMatterOf_offDiag_prop`,
   `ctx_strict_nonEdge_TD_TdagD_annihilation`) & Order-Projected Clock Commutation
   (`ctx_orderProj_matter_commute_relClock`):**
   - For every admitted unitary `W ∈ ctx.G` (including `T, T†, TD, T†D, DT, DT†`) and every
     off-diagonal pair `i ≠ j`, `terminalMatterOf ctx W (matUnit i j) = H j i • M(W)`.
   - At every non-edge `H j i = 0`, both matter and population readouts vanish across the full
     6-word signed transport family `{T, T†, TD, T†D, DT, DT†}`.
   - For every `P ∈ ctx.G` and `X ∈ ker`, the order-0 matter partial trace `M_0(P, X)` satisfies
     `M_1(P, X) = -M_0(P, X)` and commutes with the relative temporal clock `(L_1)ᴴ * L_0`.

2. **Unconditional 4-Way Joint `(Physical Order, Reached Sign)` Pinching & Native Returns
   (`Child-1B-SameOrdTD`):**
   - For any purely same-order strict phase `H` (`∀ i j, H i j ≠ 0 → i.1 = j.1`), physical-order
     conjugation invariance `Φ(Z_ord X Z_ord) = Φ(X)` combines with Module #98's unconditional
     reached-sign invariance `Φ(F X F) = Φ(X)` to yield 4-way joint pinching
     `Φ(X) = ∑_{c, s} Φ(P_{c,s} X P_{c,s})` across every finite nonempty `B` and every `ω`.
   - Delivers:
     - All-bus (`Fin rest`) native threshold return from 4-way joint-sector `M_z|_{c,s} ⪰ 0`,
     - Unconditional `Fin 2` non-constant-order same-order contradiction (`False`),
     - `Fin 3` (`|B| = 3`) native threshold return via singleton basis PSD + Module #98 skew-Gram
       certificates (since every joint `(order, sign)` sector on non-constant `Fin 3` has size `≤ 2`!).

3. **Extended Master Dispatch & Swap Mirror (`quantum_strict_b2_r1_1b_adjoint_master_dispatch`,
   `quantum_strict_b2_r1_1b_adjoint_mixedPure_master_dispatch`):**
   - Extends Module #93's master dispatch in both pure–mixed and mixed–pure orientations with the
     new all-bus joint-sector PPT branch. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureAdjointClose

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose HeadlineShadowGQuantumB2NativeR12ActiveClose
open HeadlineShadowGQuantumB2NativeR1MixedClose HeadlineShadowGQuantumB2NativeR1MixedNonSemi
open HeadlineShadowGQuantumB2NativeR1OnePureComplete HeadlineShadowGQuantumB2NativeR1OnePureCloseAll
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1MixedSignGram
open Matrix

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev LocalGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

section AdjointAndClockTransport

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Matter partial trace after conjugating `ω ⊗ X` by an arbitrary unitary `W : Gate B`. -/
def terminalMatterOf (ctx : QuantumContext B) (W : Gate B) (X : BusMat B) : Matter :=
  partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ)

private theorem terminalMatterOf_add (ctx : QuantumContext B) (W : Gate B) (X Y : BusMat B) :
    terminalMatterOf ctx W (X + Y) = terminalMatterOf ctx W X + terminalMatterOf ctx W Y := by
  unfold terminalMatterOf
  rw [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
  ext p q
  simp [partialTraceRight, Finset.sum_add_distrib]

private theorem terminalMatterOf_smul (ctx : QuantumContext B) (W : Gate B) (z : ℂ) (X : BusMat B) :
    terminalMatterOf ctx W (z • X) = z • terminalMatterOf ctx W X := by
  unfold terminalMatterOf
  rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
  ext p q
  simp [partialTraceRight, Matrix.smul_apply, Finset.mul_sum]

private theorem terminalMatterOf_sub (ctx : QuantumContext B) (W : Gate B) (X Y : BusMat B) :
    terminalMatterOf ctx W (X - Y) = terminalMatterOf ctx W X - terminalMatterOf ctx W Y := by
  rw [sub_eq_add_neg, show -Y = (-1 : ℂ) • Y by simp, terminalMatterOf_add,
    terminalMatterOf_smul]
  simp [sub_eq_add_neg]

private theorem trace_hermitian_sq_ne_zero' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : CMatrix ι ι} (hH : H.IsHermitian) (hn : H ≠ 0) : (H * H).trace ≠ 0 := by
  have hRe : ((H * H).trace).re = ∑ i : ι, ∑ j : ι, Complex.normSq (H i j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : H j i = star (H i j) := (congrFun (congrFun hH.eq j) i).symm
    rw [hji, Complex.star_def, Complex.mul_conj]
    simp
  obtain ⟨i₀, j₀, hne⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hn (Matrix.ext fun i j => h i j)
  have hPos : 0 < ((H * H).trace).re := by
    rw [hRe]
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hne⟩
  intro hz
  rw [hz, Complex.zero_re] at hPos
  exact lt_irrefl 0 hPos

omit [Fintype B] [Nonempty B] in
private theorem matUnit_diag_zero' {i j : Label B} (hij : i ≠ j) (k : Label B) :
    matUnit i j k k = 0 := by
  simp [matUnit, show ¬ (k = i ∧ k = j) from fun h => hij (h.1.symm.trans h.2)]

/-- **Universal Off-Diagonal Matter Proportionality (`hAnn.1` at any `W ∈ ctx.G`):**
For every admitted unitary `W ∈ ctx.G` (in particular `T, T†, TD, T†D, DT, DT†`) and every
oriented off-diagonal matrix unit `matUnit i j` (`i ≠ j`), the matter readout is proportional
to `H j i = Tr(H · matUnit i j)`. -/
theorem ctx_strict_terminalMatterOf_offDiag_prop (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) {i j : Label B} (hij : i ≠ j) :
    terminalMatterOf ctx W (matUnit i j) =
      H j i • terminalMatterOf ctx W ((H * H).trace⁻¹ • H) := by
  have hTrNe : (H * H).trace ≠ 0 := trace_hermitian_sq_ne_zero' hH hn
  let Xperp : BusMat B := matUnit i j - H j i • ((H * H).trace⁻¹ • H)
  have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T Xperp := by
    rw [hk]
    refine ⟨fun k => ?_, ?_⟩
    · simp [Xperp, matUnit_diag_zero' hij k, hd k]
    · simp only [Xperp, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, trace_mul_matUnit]
      rw [inv_mul_cancel₀ hTrNe, mul_one, sub_self]
  have hZero : terminalMatterOf ctx W Xperp = 0 := (ctx.hAnn W hW Xperp hKer).1
  have hSub : terminalMatterOf ctx W Xperp =
      terminalMatterOf ctx W (matUnit i j) -
        H j i • terminalMatterOf ctx W ((H * H).trace⁻¹ • H) := by
    dsimp only [Xperp]
    rw [terminalMatterOf_sub, terminalMatterOf_smul]
  rw [hSub] at hZero
  exact sub_eq_zero.mp hZero

/-- **Universal Non-Edge Signed Annihilation (`hAnn.1` & `hAnn.2` at any `W ∈ ctx.G`):**
At any off-diagonal non-edge `H j i = 0` (`i ≠ j`), EVERY admitted unitary `W ∈ ctx.G`
annihilates `matUnit i j` in both matter and all population readouts. -/
theorem ctx_strict_nonEdge_signed_annihilation (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) {i j : Label B} (hij : i ≠ j) (hNonEdge : H j i = 0) :
    terminalMatterOf ctx W (matUnit i j) = 0 ∧
      ∀ k : Label B, compressedEffect ctx.ω.matrix W k j i = 0 := by
  have hMem : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) := by
    rw [hk]
    exact ⟨matUnit_diag_zero' hij, by rw [trace_mul_matUnit, hNonEdge]⟩
  have hAnn := ctx.hAnn W hW (matUnit i j) hMem
  refine ⟨hAnn.1, fun k => ?_⟩
  have hPop := hAnn.2 k
  rwa [trace_mul_matUnit] at hPop

/-- **6-Word Signed Non-Edge Annihilation (`T, T†, TD, T†D, DT, DT†`):**
Explicitly instantiates `ctx_strict_nonEdge_signed_annihilation` across all 6 core signed
transport words (`T, T†, TD, T†D, DT, DT†`) at any non-edge `H j i = 0` (`i ≠ j`). -/
theorem ctx_strict_nonEdge_TD_TdagD_annihilation (ctx : QuantumContext B)
    (H : BusMat B)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {i j : Label B} (hij : i ≠ j) (hNonEdge : H j i = 0) :
    let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
    (terminalMatterOf ctx ctx.T (matUnit i j) = 0 ∧
      ∀ k, compressedEffect ctx.ω.matrix ctx.T k j i = 0) ∧
    (terminalMatterOf ctx ctx.Tᴴ (matUnit i j) = 0 ∧
      ∀ k, compressedEffect ctx.ω.matrix ctx.Tᴴ k j i = 0) ∧
    (terminalMatterOf ctx (ctx.T * D) (matUnit i j) = 0 ∧
      ∀ k, compressedEffect ctx.ω.matrix (ctx.T * D) k j i = 0) ∧
    (terminalMatterOf ctx (ctx.Tᴴ * D) (matUnit i j) = 0 ∧
      ∀ k, compressedEffect ctx.ω.matrix (ctx.Tᴴ * D) k j i = 0) ∧
    (terminalMatterOf ctx (D * ctx.T) (matUnit i j) = 0 ∧
      ∀ k, compressedEffect ctx.ω.matrix (D * ctx.T) k j i = 0) ∧
    (terminalMatterOf ctx (D * ctx.Tᴴ) (matUnit i j) = 0 ∧
      ∀ k, compressedEffect ctx.ω.matrix (D * ctx.Tᴴ) k j i = 0) := by
  intro D
  have hT := ctx.hT_mem
  have hTh := ctx.hG_adj _ hT
  have hD : D ∈ ctx.G := ctx.hD_mem
  exact ⟨ctx_strict_nonEdge_signed_annihilation ctx H hk ctx.T hT hij hNonEdge,
    ctx_strict_nonEdge_signed_annihilation ctx H hk ctx.Tᴴ hTh hij hNonEdge,
    ctx_strict_nonEdge_signed_annihilation ctx H hk (ctx.T * D) (ctx.hG_mul _ hT _ hD) hij hNonEdge,
    ctx_strict_nonEdge_signed_annihilation ctx H hk (ctx.Tᴴ * D) (ctx.hG_mul _ hTh _ hD) hij hNonEdge,
    ctx_strict_nonEdge_signed_annihilation ctx H hk (D * ctx.T) (ctx.hG_mul _ hD _ hT) hij hNonEdge,
    ctx_strict_nonEdge_signed_annihilation ctx H hk (D * ctx.Tᴴ) (ctx.hG_mul _ hD _ hTh) hij hNonEdge⟩

/-- Order-`c` partial trace of `P (ω ⊗ X) Pᴴ` over mediator labels with physical order `c`. -/
def orderProjMatter (ctx : QuantumContext B) (P : Gate B) (X : BusMat B) (c : Qubit) : Matter :=
  fun p q => ∑ b : B, (P * (ctx.ω.matrix ⊗ₖ X) * Pᴴ) (p, (c, b)) (q, (c, b))

/-- **Universal Order-Projected Matter Clock-Commutation Law (`P` vs `D * P`):**
For EVERY admitted unitary `P ∈ ctx.G` and EVERY kernel probe `X ∈ InQuantumShadowKernel`,
the order-0 and order-1 matter partial traces satisfy `M_1(P, X) = -M_0(P, X)`, AND
`M_0(P, X)` commutes with the relative two-site temporal clock `(L_1)ᴴ * L_0`. -/
theorem ctx_orderProj_matter_commute_relClock (ctx : QuantumContext B)
    (P : Gate B) (hP : P ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    orderProjMatter ctx P X 1 = -orderProjMatter ctx P X 0 ∧
      Commute ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 0 ⊗ₖ ctx.LB 0))
        (orderProjMatter ctx P X 0) := by
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let L0 : Matter := ctx.LA 0 ⊗ₖ ctx.LB 0
  let L1 : Matter := ctx.LA 1 ⊗ₖ ctx.LB 1
  let S : Gate B := P * (ctx.ω.matrix ⊗ₖ X) * Pᴴ
  have hP0 : terminalMatterOf ctx P X = 0 := (ctx.hAnn P hP X hX).1
  have hDP0 : terminalMatterOf ctx (D * P) X = 0 :=
    (ctx.hAnn (D * P) (ctx.hG_mul _ ctx.hD_mem _ hP) X hX).1
  have hSplit : terminalMatterOf ctx P X =
      orderProjMatter ctx P X 0 + orderProjMatter ctx P X 1 := by
    ext p q
    change (∑ k : Label B, S (p, k) (q, k)) =
      (∑ b : B, S (p, (0, b)) (q, (0, b))) + (∑ b : B, S (p, (1, b)) (q, (1, b)))
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hNeg : orderProjMatter ctx P X 1 = -orderProjMatter ctx P X 0 := by
    rw [hSplit] at hP0
    exact eq_neg_of_add_eq_zero_right hP0
  refine ⟨hNeg, ?_⟩
  have hDEntry (p q : Path) (c : Qubit) (b : B) :
      (D * S * Dᴴ) (p, (c, b)) (q, (c, b)) =
        ((ctx.LA c ⊗ₖ ctx.LB c) *
          (Matrix.of fun r s => S (r, (c, b)) (s, (c, b))) *
          (ctx.LA c ⊗ₖ ctx.LB c)ᴴ) p q := by
    have hDmul (x : Whole (Label B)) (y : Whole (Label B)) :
        D x y = if x.2 = y.2 then (ctx.LA x.2.1 ⊗ₖ ctx.LB x.2.1) x.1 y.1 else 0 := by
      simp only [D, sharedTemporalOp, Matrix.kroneckerMap_apply, orderProj]
      rcases x with ⟨px, ⟨cx, bx⟩⟩
      rcases y with ⟨py, ⟨cy, by_⟩⟩
      by_cases hxy : (cx, bx) = (cy, by_)
      · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        fin_cases cx <;> simp
      · have hne : ¬ ((cx, bx) = (cy, by_)) := hxy
        simp [hne]
    have hLeft : (D * S) (p, (c, b)) = fun y =>
        ∑ r : Path, (ctx.LA c ⊗ₖ ctx.LB c) p r * S (r, (c, b)) y := by
      funext y
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single (c, b)]
      · rw [hDmul]; simp
      · intro k _ hk; rw [hDmul]; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hRight : ∀ s : Path,
        (∑ k : Label B, (D * S) (p, (c, b)) (s, k) * Dᴴ (s, k) (q, (c, b))) =
          (D * S) (p, (c, b)) (s, (c, b)) * star ((ctx.LA c ⊗ₖ ctx.LB c) q s) := by
      intro s
      rw [Finset.sum_eq_single (c, b)]
      · rw [Matrix.conjTranspose_apply, hDmul]; simp
      · intro k _ hk; rw [Matrix.conjTranspose_apply, hDmul]; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hRight, hLeft]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.sum_mul]
  have hDPsplit : terminalMatterOf ctx (D * P) X =
      L0 * orderProjMatter ctx P X 0 * L0ᴴ + L1 * orderProjMatter ctx P X 1 * L1ᴴ := by
    have hConj : (D * P) * (ctx.ω.matrix ⊗ₖ X) * (D * P)ᴴ = D * S * Dᴴ := by
      simp only [S, Matrix.conjTranspose_mul, mul_assoc]
    have hOP (c : Qubit) (r s : Path) :
        orderProjMatter ctx P X c r s = ∑ b : B, S (r, (c, b)) (s, (c, b)) := rfl
    ext p q
    change (∑ k : Label B, ((D * P) * (ctx.ω.matrix ⊗ₖ X) * (D * P)ᴴ) (p, k) (q, k)) = _
    rw [hConj, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Matrix.add_apply]
    congr 1
    · simp_rw [hDEntry p q 0]
      simp only [L0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        hOP, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
    · simp_rw [hDEntry p q 1]
      simp only [L1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        hOP, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
  have hConjEq : L0 * orderProjMatter ctx P X 0 * L0ᴴ =
      L1 * orderProjMatter ctx P X 0 * L1ᴴ := by
    rw [hDPsplit, hNeg, Matrix.mul_neg, Matrix.neg_mul] at hDP0
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hDP0)
  have hL0u : L0ᴴ * L0 = 1 ∧ L0 * L0ᴴ = 1 := by
    have hA := ctx.hLA_unit 0
    have hB := ctx.hLB_unit 0
    refine ⟨?_, ?_⟩
    · dsimp only [L0]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA.1, hB.1,
        Matrix.one_kronecker_one]
    · dsimp only [L0]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA.2, hB.2,
        Matrix.one_kronecker_one]
  have hL1u : L1ᴴ * L1 = 1 ∧ L1 * L1ᴴ = 1 := by
    have hA := ctx.hLA_unit 1
    have hB := ctx.hLB_unit 1
    refine ⟨?_, ?_⟩
    · dsimp only [L1]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA.1, hB.1,
        Matrix.one_kronecker_one]
    · dsimp only [L1]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA.2, hB.2,
        Matrix.one_kronecker_one]
  change (L1ᴴ * L0) * orderProjMatter ctx P X 0 = orderProjMatter ctx P X 0 * (L1ᴴ * L0)
  calc
    (L1ᴴ * L0) * orderProjMatter ctx P X 0
        = L1ᴴ * (L0 * orderProjMatter ctx P X 0 * (L0ᴴ * L0)) := by
          rw [hL0u.1, Matrix.mul_one]; simp only [mul_assoc]
    _ = L1ᴴ * ((L0 * orderProjMatter ctx P X 0 * L0ᴴ) * L0) := by simp only [mul_assoc]
    _ = L1ᴴ * ((L1 * orderProjMatter ctx P X 0 * L1ᴴ) * L0) := by rw [hConjEq]
    _ = (L1ᴴ * L1) * orderProjMatter ctx P X 0 * (L1ᴴ * L0) := by simp only [mul_assoc]
    _ = orderProjMatter ctx P X 0 * (L1ᴴ * L0) := by rw [hL1u.1, Matrix.one_mul]

end AdjointAndClockTransport

/-! ## §2. Unconditional 4-Way Joint `(Physical Order, Reached Sign)` Pinching (`Child-1B-SameOrdTD`) -/

section JointSectorPinching

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Physical-order sign diagonal matrix `Z_ord = diag(i ↦ if i.1 = 0 then 1 else -1)` on `Label B`. -/
def orderSignBus : BusMat B :=
  Matrix.diagonal (fun i : Label B => if i.1 = 0 then (1 : ℂ) else -1)

/-- Joint `(physical order c, reached sign s)` orthogonal projector on `Label B`. -/
def jointSectorProj (f : Label B → ℂ) (c : Qubit) (s : Bool) : BusMat B :=
  Matrix.diagonal (fun i : Label B =>
    if i.1 = c ∧ f i = (if s then (1 : ℂ) else -1) then 1 else 0)

/-- **Unconditional Physical-Order Conjugation Invariance for Purely Same-Order `H`:**
Whenever `H` has purely same-order support (`∀ i j, H i j ≠ 0 → i.1 = j.1`), conjugating any
mediator matrix `X` by `orderSignBus` leaves `terminalPT ctx X` identically unchanged. -/
theorem ctx_sameOrder_terminalPT_conj_orderSign_eq (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSameOrd : ∀ i j : Label B, H i j ≠ 0 → i.1 = j.1)
    (X : BusMat B) :
    terminalPT ctx (orderSignBus (B := B) * X * orderSignBus (B := B)) = terminalPT ctx X := by
  let Z : BusMat B := orderSignBus (B := B)
  have hZentry (i j : Label B) :
      (Z * X * Z) i j =
        (if i.1 = 0 then (1 : ℂ) else -1) * X i j * (if j.1 = 0 then (1 : ℂ) else -1) := by
    simp [Z, orderSignBus, Matrix.diagonal_mul, Matrix.mul_diagonal]
  change terminalPT ctx (Z * X * Z) = terminalPT ctx X
  rw [ctx_strict_terminalPT_decomp ctx H hH hd hn hk (Z * X * Z),
    ctx_strict_terminalPT_decomp ctx H hH hd hn hk X]
  have hDiag : ∀ i : Label B, (Z * X * Z) i i = X i i := by
    intro i
    rw [hZentry]
    by_cases hi : i.1 = 0 <;> simp [hi]
  have hTr : (H * (Z * X * Z)).trace = (H * X).trace := by
    rw [Matrix.trace, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hZentry]
    by_cases hij : H i j = 0
    · simp [hij]
    · have hOrd : i.1 = j.1 := hSameOrd i j hij
      by_cases hi : i.1 = 0
      · have hj : j.1 = 0 := hOrd.symm.trans hi
        simp [hi, hj]
      · have hj : j.1 ≠ 0 := fun h => hi (hOrd.trans h)
        simp [hi, hj]
  simp_rw [hDiag, hTr]

omit [Nonempty B] in
private theorem joint_pinch_matrix_identity (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (X : BusMat B) :
    X + orderSignBus (B := B) * X * orderSignBus (B := B) +
      Matrix.diagonal f * X * Matrix.diagonal f +
      Matrix.diagonal f * (orderSignBus (B := B) * X * orderSignBus (B := B)) * Matrix.diagonal f =
      (4 : ℂ) • (∑ c : Qubit, ∑ s : Bool,
        jointSectorProj f c s * X * jointSectorProj f c s) := by
  ext ⟨ai, bi⟩ ⟨aj, bj⟩
  have hNe : (1 : ℂ) ≠ -1 := by norm_num
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, Fintype.sum_bool, orderSignBus, jointSectorProj,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases ai <;> fin_cases aj
  · rcases hf (0, bi) with hi | hi <;> rcases hf (0, bj) with hj | hj <;>
      simp [hi, hj, hNe, hNe.symm] <;> ring
  · simp
  · simp
  · rcases hf (1, bi) with hi | hi <;> rcases hf (1, bj) with hj | hj <;>
      simp [hi, hj, hNe, hNe.symm] <;> ring

private theorem terminalPT_add'' (ctx : QuantumContext B) (X Y : BusMat B) :
    terminalPT ctx (X + Y) = terminalPT ctx X + terminalPT ctx Y := by
  unfold terminalPT terminalMatter
  rw [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Classification.partialTranspose, partialTraceRight, Finset.sum_add_distrib]

private theorem terminalPT_smul'' (ctx : QuantumContext B) (z : ℂ) (X : BusMat B) :
    terminalPT ctx (z • X) = z • terminalPT ctx X := by
  unfold terminalPT terminalMatter
  rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Classification.partialTranspose, partialTraceRight, Matrix.smul_apply, Finset.mul_sum]

private theorem terminalPT_sum'' {ι : Type*} (s : Finset ι)
    (ctx : QuantumContext B) (g : ι → BusMat B) :
    terminalPT ctx (∑ k ∈ s, g k) = ∑ k ∈ s, terminalPT ctx (g k) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using terminalPT_smul'' ctx 0 0
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, terminalPT_add'', ih]

private theorem terminalPT_isHermitian'' (ctx : QuantumContext B)
    {X : BusMat B} (hX : X.IsHermitian) :
    (terminalPT ctx X).IsHermitian := by
  have hK : (ctx.ω.matrix ⊗ₖ X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, ctx.ω.positive.isHermitian.eq, hX.eq]
  have hConj : (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hK.eq, Matrix.mul_assoc]
  have hTM : (terminalMatter ctx X).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext p q
    simp only [terminalMatter, partialTraceRight, Matrix.conjTranspose_apply, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrFun (congrFun hConj.eq (p, k)) (q, k)
  ext ⟨a, b⟩ ⟨c, d⟩
  exact congrFun (congrFun hTM.eq (a, d)) (c, b)

/-- **Unconditional 4-Way Joint `(Physical Order, Reached Sign)` Pinching (All Finite `B`):**
For any purely same-order strict phase `H` and weighted reached comparison `(K, f)` (no
invertibility of `ω` required!), `terminalPT ctx X` decomposes into the sum over the 4 joint
`(physical order c, reached sign s)` pinched blocks `P_{c,s} * X * P_{c,s}`. -/
theorem ctx_sameOrder_terminalPT_pinch_joint_sectors (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSameOrd : ∀ i j : Label B, H i j ≠ 0 → i.1 = j.1)
    (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (X : BusMat B) :
    terminalPT ctx X =
      ∑ c : Qubit, ∑ s : Bool,
        terminalPT ctx (jointSectorProj f c s * X * jointSectorProj f c s) := by
  have hPinch := congrArg (terminalPT ctx) (joint_pinch_matrix_identity f hf X)
  rw [terminalPT_add'', terminalPT_add'', terminalPT_add'',
    ctx_terminalPT_conj_sign_eq ctx K f hf hK hComm hSq hCompare
      (orderSignBus (B := B) * X * orderSignBus (B := B)),
    ctx_terminalPT_conj_sign_eq ctx K f hf hK hComm hSq hCompare X,
    ctx_sameOrder_terminalPT_conj_orderSign_eq ctx H hH hd hn hk hSameOrd X,
    terminalPT_smul'', terminalPT_sum''] at hPinch
  simp_rw [terminalPT_sum''] at hPinch
  have hFour : (4 : ℂ) ≠ 0 := by norm_num
  have hScale : (4 : ℂ) • terminalPT ctx X =
      (4 : ℂ) • ∑ c : Qubit, ∑ s : Bool,
        terminalPT ctx (jointSectorProj f c s * X * jointSectorProj f c s) := by
    have h4 : (4 : ℂ) • terminalPT ctx X =
        terminalPT ctx X + terminalPT ctx X + terminalPT ctx X + terminalPT ctx X := by
      ext p q
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
      ring
    rw [h4]
    exact hPinch
  exact smul_right_injective Matter hFour hScale

/-- Restriction of the mediator matrix `M_z` to the joint `(physical order c, reached sign s)`
sector `{i : Label B // i.1 = c ∧ f i = ±1}`. -/
def mediatorMatrixJointSector (ctx : QuantumContext B) (H : BusMat B)
    (f : Label B → ℂ) (c : Qubit) (s : Bool) (z : Path → ℂ) :
    CMatrix {i : Label B // i.1 = c ∧ f i = if s then (1 : ℂ) else -1}
      {i : Label B // i.1 = c ∧ f i = if s then (1 : ℂ) else -1} :=
  (mediatorMatrix ctx H z).submatrix Subtype.val Subtype.val

/-- If `M_z` restricted to joint sector `(c, s)` is PSD for every `z : Path → ℂ`, then
`Φ(P_{c,s} ρ P_{c,s}) ⪰ 0` for every PSD mediator density `ρ ⪰ 0`. -/
theorem ctx_strict_terminal_ppt_on_joint_sector (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (c : Qubit) (s : Bool)
    (hMyCS : ∀ z : Path → ℂ, (mediatorMatrixJointSector ctx H f c s z).PosSemidef)
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    (terminalPT ctx (jointSectorProj f c s * ρ * jointSectorProj f c s)).PosSemidef := by
  let P : BusMat B := jointSectorProj f c s
  let U : BusMat B := hρ.isHermitian.eigenvectorUnitary
  let ev : Label B → ℝ := hρ.isHermitian.eigenvalues
  have hPherm : P.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [P, jointSectorProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h
      by_cases hp : j.1 = c ∧ f j = if s then (1 : ℂ) else -1 <;> simp [hp]
    · simp [h, Ne.symm h]
  have hSpec0 : ρ = ∑ k : Label B,
      ((ev k : ℝ) : ℂ) • Matrix.vecMulVec (fun i => U i k) (star (fun i => U i k)) := by
    have hS : ρ = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
      simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hρ.isHermitian.spectral_theorem
    ext i j
    rw [hS, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hConjRank1 (u : Label B → ℂ) :
      P * Matrix.vecMulVec u (star u) * P =
        Matrix.vecMulVec (P.mulVec u) (star (P.mulVec u)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct,
      star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hPaj : P a j = star (P j a) := (congrFun (congrFun hPherm.eq a) j).symm
    rw [hPaj]
    ring
  have hSpec : P * ρ * P = ∑ k : Label B,
      ((ev k : ℝ) : ℂ) •
        Matrix.vecMulVec (P.mulVec (fun i => U i k)) (star (P.mulVec (fun i => U i k))) := by
    rw [hSpec0, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hConjRank1]
  rw [show jointSectorProj f c s * ρ * jointSectorProj f c s = P * ρ * P from rfl,
    hSpec, terminalPT_sum'']
  refine Matrix.posSemidef_sum Finset.univ fun k _ => ?_
  rw [terminalPT_smul'']
  let v : Label B → ℂ := P.mulVec (fun i => U i k)
  have hRank1 : (terminalPT ctx (Matrix.vecMulVec v (star v))).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hVV : (Matrix.vecMulVec v (star v)).IsHermitian :=
      (Matrix.posSemidef_vecMulVec_self_star v).isHermitian
    refine ⟨terminalPT_isHermitian'' ctx hVV, fun z => ?_⟩
    rw [ctx_strict_quadForm_terminalPT_rankOne ctx H hH hd hn hk v z]
    have hSupp : ∀ i : Label B, ¬ (i.1 = c ∧ f i = if s then (1 : ℂ) else -1) → v i = 0 := by
      intro i hi
      simp [v, P, jointSectorProj, Matrix.mulVec_diagonal, hi]
    let vS : {i : Label B // i.1 = c ∧ f i = if s then (1 : ℂ) else -1} → ℂ := fun i => v i.1
    have hSub (g : Label B → ℂ) :
        ∑ a ∈ (Finset.univ : Finset (Label B)).filter
          (fun a => a.1 = c ∧ f a = if s then (1 : ℂ) else -1), g a =
        ∑ a : {a : Label B // a.1 = c ∧ f a = if s then (1 : ℂ) else -1}, g a.1 := by
      exact Finset.sum_subtype _
        (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) g
    have hQuadEq : star v ⬝ᵥ (mediatorMatrix ctx H z).mulVec v =
        star vS ⬝ᵥ (mediatorMatrixJointSector ctx H f c s z).mulVec vS := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, mediatorMatrixJointSector,
        Matrix.submatrix_apply, vS]
      have hOuter : ∑ i : Label B, star (v i) * ∑ j : Label B, mediatorMatrix ctx H z i j * v j =
          ∑ i ∈ (Finset.univ : Finset (Label B)).filter
            (fun i => i.1 = c ∧ f i = if s then (1 : ℂ) else -1),
            star (v i) * ∑ j : Label B, mediatorMatrix ctx H z i j * v j := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Label B))
          (fun i => i.1 = c ∧ f i = if s then (1 : ℂ) else -1)]
        have hZ : ∑ i ∈ (Finset.univ : Finset (Label B)).filter
            (fun i => ¬ (i.1 = c ∧ f i = if s then (1 : ℂ) else -1)),
            star (v i) * ∑ j : Label B, mediatorMatrix ctx H z i j * v j = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [hSupp i (Finset.mem_filter.mp hi).2, star_zero, zero_mul]
        rw [hZ, add_zero]
      rw [hOuter]
      have hInner : ∀ i : Label B,
          ∑ j : Label B, mediatorMatrix ctx H z i j * v j =
          ∑ j : {j : Label B // j.1 = c ∧ f j = if s then (1 : ℂ) else -1},
            mediatorMatrix ctx H z i j.1 * v j.1 := by
        intro i
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Label B))
          (fun j => j.1 = c ∧ f j = if s then (1 : ℂ) else -1)]
        have hZ : ∑ j ∈ (Finset.univ : Finset (Label B)).filter
            (fun j => ¬ (j.1 = c ∧ f j = if s then (1 : ℂ) else -1)),
            mediatorMatrix ctx H z i j * v j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [hSupp j (Finset.mem_filter.mp hj).2, mul_zero]
        rw [hZ, add_zero]
        exact hSub (fun j => mediatorMatrix ctx H z i j * v j)
      simp_rw [hInner]
      exact hSub (fun i => star (v i) *
        ∑ j : {j : Label B // j.1 = c ∧ f j = if s then (1 : ℂ) else -1},
          mediatorMatrix ctx H z i j.1 * v j.1)
    rw [hQuadEq]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hMyCS z)).2 vS
  have hEvNN : 0 ≤ ev k := hρ.eigenvalues_nonneg k
  have hCast : ((ev k : ℝ) : ℂ) • terminalPT ctx (Matrix.vecMulVec v (star v)) =
      (ev k : ℝ) • terminalPT ctx (Matrix.vecMulVec v (star v)) := rfl
  rw [hCast]
  exact hRank1.smul hEvNN

/-- **All-Bus 4-Way Joint-Sector PPT Return (`Child-1B-SameOrdTD`):**
For any purely same-order strict phase `H` and weighted reached comparison `(K, f)`, if `M_z`
restricted to each of the 4 joint `(order, sign)` sectors is PSD for all `z : Path → ℂ`,
then `terminalPT ctx ρ ⪰ 0` for every PSD mediator density `ρ ⪰ 0`. -/
theorem ctx_sameOrder_terminal_full_cone_ppt_of_joint_sector_My_psd (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSameOrd : ∀ i j : Label B, H i j ≠ 0 → i.1 = j.1)
    (K : Matter) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hMyJoint : ∀ (c : Qubit) (s : Bool) (z : Path → ℂ),
      (mediatorMatrixJointSector ctx H f c s z).PosSemidef)
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  rw [ctx_sameOrder_terminalPT_pinch_joint_sectors ctx H hH hd hn hk hSameOrd
    K f hf hK hComm hSq hCompare ρ]
  refine Matrix.posSemidef_sum Finset.univ fun c _ => Matrix.posSemidef_sum Finset.univ fun s _ => ?_
  exact ctx_strict_terminal_ppt_on_joint_sector ctx H hH hd hn hk f c s (hMyJoint c s) ρ hρ

/-- **Singleton Joint-Sector PSD Lemma:** If a joint sector `(c, s)` contains only one label `i`,
then `M_z|_{c,s} ⪰ 0` follows directly from basis-input PPT `(terminalPT ctx (single i i 1)).PosSemidef`. -/
theorem singleton_jointSector_mediatorMatrix_posSemidef (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ k, H k k = 0)
    (f : Label B → ℂ) (c : Qubit) (s : Bool) (i : Label B)
    (hSing : ∀ k : Label B, (k.1 = c ∧ f k = if s then (1 : ℂ) else -1) ↔ k = i)
    (hAi : (terminalPT ctx (Matrix.single i i 1)).PosSemidef)
    (z : Path → ℂ) :
    (mediatorMatrixJointSector ctx H f c s z).PosSemidef := by
  have hMzherm : (mediatorMatrixJointSector ctx H f c s z).IsHermitian := by
    have hM := mediatorMatrix_isHermitian ctx H hH z
    rw [Matrix.IsHermitian]
    ext a b
    exact congrFun (congrFun hM.eq a.1) b.1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hMzherm, fun x => ?_⟩
  have hiS : i.1 = c ∧ f i = if s then (1 : ℂ) else -1 := (hSing i).mpr rfl
  let si : {k : Label B // k.1 = c ∧ f k = if s then (1 : ℂ) else -1} := ⟨i, hiS⟩
  have hUniv : (Finset.univ : Finset {k : Label B // k.1 = c ∧ f k = if s then (1 : ℂ) else -1}) =
      {si} := by
    ext ⟨k, hk⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, si, Subtype.mk.injEq]
    exact (hSing k).mp hk
  have hLHS : star x ⬝ᵥ (mediatorMatrixJointSector ctx H f c s z).mulVec x =
      star (x si) * (mediatorMatrixJointSector ctx H f c s z si si * x si) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hUniv, Finset.sum_singleton]
  have hMii : mediatorMatrixJointSector ctx H f c s z si si =
      star z ⬝ᵥ (terminalPT ctx (Matrix.single i i 1)).mulVec z := by
    simp [mediatorMatrixJointSector, mediatorMatrix, si, hd i]
  rw [hLHS, hMii]
  have hNormSq : star (x si) * (star z ⬝ᵥ (terminalPT ctx (Matrix.single i i 1)).mulVec z * x si) =
      ((‖x si‖ ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ (terminalPT ctx (Matrix.single i i 1)).mulVec z) := by
    have h1 : star (x si) * x si = ((‖x si‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      star (x si) * (star z ⬝ᵥ (terminalPT ctx (Matrix.single i i 1)).mulVec z * x si)
          = (star (x si) * x si) * (star z ⬝ᵥ (terminalPT ctx (Matrix.single i i 1)).mulVec z) := by
            ring
      _ = _ := by rw [h1]
  rw [hNormSq]
  have hZnn : 0 ≤ star z ⬝ᵥ (terminalPT ctx (Matrix.single i i 1)).mulVec z :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hAi).2 z
  have hNnn : (0 : ℂ) ≤ ((‖x si‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.zero_le_real]; exact sq_nonneg _
  exact mul_nonneg hNnn hZnn

/-- **Two-Label Joint-Sector Skew-Gram Lemma:** On any 2-label joint sector `{i, j}`,
an `8 × 8` skew-Gram PSD certificate yields `(mediatorMatrixJointSector ctx H f c s z).PosSemidef`
for every `z : Path → ℂ` (directly reusing Module #98 `twoLabel_mediatorMatrix_posSemidef_of_skewGram`!). -/
theorem twoLabel_jointSector_mediatorMatrix_posSemidef_of_skewGram (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ k, H k k = 0)
    (f : Label B → ℂ) (c : Qubit) (s : Bool) (i j : Label B) (hij : i ≠ j)
    (hPair : ∀ k : Label B, (k.1 = c ∧ f k = if s then (1 : ℂ) else -1) ↔ k = i ∨ k = j)
    (Z : Matter)
    (hGram : (skewGramBlock
      (terminalPT ctx (Matrix.single i i 1))
      (terminalPT ctx (Matrix.single j j 1))
      ((‖H i j‖ : ℝ) • terminalPT ctx ((H * H).trace⁻¹ • H))
      Z).PosSemidef)
    (z : Path → ℂ) :
    (mediatorMatrixJointSector ctx H f c s z).PosSemidef := by
  let f' : Label B → ℂ := fun k => if k.1 = c ∧ f k = (if s then (1 : ℂ) else -1) then 1 else -1
  have hSec' : ∀ k : Label B, f' k = (if true then (1 : ℂ) else -1) ↔ k = i ∨ k = j := by
    intro k
    have hNe : (-1 : ℂ) ≠ 1 := by norm_num
    dsimp only [f']
    by_cases hk : k.1 = c ∧ f k = if s then (1 : ℂ) else -1
    · simp only [if_pos hk, if_true, true_iff]; exact (hPair k).mp hk
    · simp only [if_neg hk, if_true, hNe, false_iff]
      intro hmem; exact hk ((hPair k).mpr hmem)
  have hPsd' := twoLabel_mediatorMatrix_posSemidef_of_skewGram ctx H hH hd f' true i j hij hSec' Z hGram z
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hPsd' ⊢
  refine ⟨?_, fun x => ?_⟩
  · have hM := mediatorMatrix_isHermitian ctx H hH z
    rw [Matrix.IsHermitian]
    ext a b
    exact congrFun (congrFun hM.eq a.1) b.1
  · let e : {k : Label B // k.1 = c ∧ f k = if s then (1 : ℂ) else -1} ≃
        {k : Label B // f' k = if true then (1 : ℂ) else -1} :=
      { toFun := fun a => ⟨a.1, (hSec' a.1).mpr ((hPair a.1).mp a.2)⟩
        invFun := fun a => ⟨a.1, (hPair a.1).mpr ((hSec' a.1).mp a.2)⟩
        left_inv := fun a => Subtype.ext rfl
        right_inv := fun a => Subtype.ext rfl }
    have hEq : star x ⬝ᵥ (mediatorMatrixJointSector ctx H f c s z).mulVec x =
        star (x ∘ e.symm) ⬝ᵥ (mediatorMatrixSignSector ctx H f' true z).mulVec (x ∘ e.symm) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Function.comp_apply,
        mediatorMatrixJointSector, mediatorMatrixSignSector, Matrix.submatrix_apply]
      refine (Equiv.sum_comp e.symm _).symm.trans ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine (Equiv.sum_comp e.symm _).symm.trans ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rfl
    rw [hEq]
    exact hPsd'.2 (x ∘ e.symm)

end JointSectorPinching

/-! ## §3. Unconditional `Fin 2`, `Fin 3` Skew-Gram, All-Bus Native Return & Extended Master Dispatch -/

section NativeAndMaster

private theorem native_terminalMatter_eq_of_shared'
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest))
    (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) :
    terminalMatter ctx (m.point.mediator.reindex e).matrix =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
  obtain ⟨rest', hrest', e', ctx', _, hOrder', hω', _, _, hT', hOut'⟩ :=
    quantum_model_to_context_with_native_layout kappa m hB hG hBg
  letI : Nonempty (Fin rest') := shared_nonempty_fin hrest'
  have hSharedEq := hOrder.symm.trans hOrder'
  cases hSharedEq
  have hωEq : ctx.ω = ctx'.ω := hω.trans hω'.symm
  have hTEq : ctx.T = ctx'.T := hT.trans hT'.symm
  show partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) = _
  rw [hωEq, hTEq]
  exact hOut'

/-- **All-Bus (`Fin rest`) Same-Order Native Threshold Return (`Child-1B-SameOrdTD`):**
For any finite nonempty `Fin rest`, any purely same-order strict phase `H`, if `M_z` restricted
to all 4 joint `(physical order, reached sign)` sectors is PSD for all `z`, then the literal
native quantum model cannot pass the GIE threshold. -/
theorem quantum_strict_b2_r1_1b_sameOrder_all_bus_not_gie_of_joint_sector_My_psd
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest))
    (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSameOrd : ∀ i j : Label (Fin rest), H i j ≠ 0 → i.1 = j.1)
    (hMyJoint : ∀ (K : Matter) (f : Label (Fin rest) → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
      K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      ∀ (c : Qubit) (s : Bool) (z : Path → ℂ),
        (mediatorMatrixJointSector ctx H f c s z).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨K, f, hf, hOpp, hK, hComm, hSq, hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hB hG hBg e hOrder ctx hω hT
  have hOut := native_terminalMatter_eq_of_shared' kappa m hB hG hBg e hOrder ctx hω hT
  apply HeadlineShadowGDecision.not_gie_of_ppt m
  rw [← hOut]
  exact ctx_sameOrder_terminal_full_cone_ppt_of_joint_sector_My_psd ctx H hH hd hn hk hSameOrd
    K f hf hK hComm hSq hCompare (hMyJoint K f hf hOpp hK hComm hSq hCompare)
    (m.point.mediator.reindex e).matrix (m.point.mediator.reindex e).positive

/-- **Unconditional `Fin 2` Non-Constant-Order Same-Order Contradiction:**
On `B = Fin 2`, if the paired reached signs are non-constant on order `0` (`f (0, 0) ≠ f (0, 1)`),
every joint `(order, sign)` sector has size `1`, so no same-order edge can share reached signs;
hence any purely same-order `H` commuting with `diag(f)` must vanish (`False`). -/
theorem ctx_sameOrder_two_bus_nonconst_false
    (H : BusMat (Fin 2)) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hSameOrd : ∀ i j : Label (Fin 2), H i j ≠ 0 → i.1 = j.1)
    (f : Label (Fin 2) → ℂ)
    (hOpp : ∀ b : Fin 2, f (0, b) = -f (1, b))
    (hNonConst : f (0, 0) ≠ f (0, 1))
    (hSameSign : ∀ i j : Label (Fin 2), H i j ≠ 0 → f i = f j) :
    False := by
  apply hn
  ext ⟨ai, bi⟩ ⟨aj, bj⟩
  change H (ai, bi) (aj, bj) = 0
  by_contra hne
  have hOrd : ai = aj := hSameOrd _ _ hne
  subst hOrd
  have hEqF : f (ai, bi) = f (ai, bj) := hSameSign _ _ hne
  have h10 : f (1, 0) = -f (0, 0) := by rw [hOpp 0, neg_neg]
  have h11 : f (1, 1) = -f (0, 1) := by rw [hOpp 1, neg_neg]
  by_cases hbi : bi = bj
  · subst hbi; exact hne (hd (ai, bi))
  · fin_cases ai <;> fin_cases bi <;> fin_cases bj
    · exact hbi rfl
    · exact hNonConst hEqF
    · exact hNonConst hEqF.symm
    · exact hbi rfl
    · exact hbi rfl
    · exact hNonConst (neg_inj.mp (by rw [← h10, ← h11]; exact hEqF))
    · exact hNonConst (neg_inj.mp (by rw [← h10, ← h11]; exact hEqF.symm))
    · exact hbi rfl

/-- **Exact `Fin 3` Joint-Sector Partition (`size ≤ 2`):**
On `B = Fin 3`, for any paired sign function `f` that is non-constant on order `0`,
EVERY joint `(physical order c, reached sign s)` sector is either a singleton `{i}` or an
exact two-label pair `{i, j}` (`i ≠ j`)! -/
theorem three_bus_joint_sector_size_le_two (f : Label (Fin 3) → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b : Fin 3, f (0, b) = -f (1, b))
    (hNonConst : ∃ b₁ b₂ : Fin 3, f (0, b₁) ≠ f (0, b₂)) (c : Qubit) (s : Bool) :
    (∃ i : Label (Fin 3),
      ∀ k : Label (Fin 3), (k.1 = c ∧ f k = if s then (1 : ℂ) else -1) ↔ k = i) ∨
    (∃ i j : Label (Fin 3), i ≠ j ∧
      ∀ k : Label (Fin 3), (k.1 = c ∧ f k = if s then (1 : ℂ) else -1) ↔ k = i ∨ k = j) := by
  have h10 : f (1, 0) = -f (0, 0) := by rw [hOpp 0, neg_neg]
  have h11 : f (1, 1) = -f (0, 1) := by rw [hOpp 1, neg_neg]
  have h12 : f (1, 2) = -f (0, 2) := by rw [hOpp 2, neg_neg]
  have hNe : (1 : ℂ) ≠ -1 := by norm_num
  have hNe' : (-1 : ℂ) ≠ 1 := by norm_num
  rcases hf (0, 0) with h00 | h00 <;> rcases hf (0, 1) with h01 | h01 <;>
    rcases hf (0, 2) with h02 | h02
  · exfalso
    rcases hNonConst with ⟨b₁, b₂, hne⟩
    fin_cases b₁ <;> fin_cases b₂ <;> simp [h00, h01, h02] at hne
  · fin_cases c <;> cases s
    · left; refine ⟨(0, 2), fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe]
    · right; refine ⟨(0, 0), (0, 1), by decide, fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe']
    · right; refine ⟨(1, 0), (1, 1), by decide, fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe]
    · left; refine ⟨(1, 2), fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe']
  · fin_cases c <;> cases s
    · left; refine ⟨(0, 1), fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe]
    · right; refine ⟨(0, 0), (0, 2), by decide, fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe']
    · right; refine ⟨(1, 0), (1, 2), by decide, fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe]
    · left; refine ⟨(1, 1), fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe']
  · fin_cases c <;> cases s
    · right; refine ⟨(0, 1), (0, 2), by decide, fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe]
    · left; refine ⟨(0, 0), fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe']
    · left; refine ⟨(1, 0), fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe]
    · right; refine ⟨(1, 1), (1, 2), by decide, fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe']
  · fin_cases c <;> cases s
    · left; refine ⟨(0, 0), fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe]
    · right; refine ⟨(0, 1), (0, 2), by decide, fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe']
    · right; refine ⟨(1, 1), (1, 2), by decide, fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe]
    · left; refine ⟨(1, 0), fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe']
  · fin_cases c <;> cases s
    · right; refine ⟨(0, 0), (0, 2), by decide, fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe]
    · left; refine ⟨(0, 1), fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe']
    · left; refine ⟨(1, 1), fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe]
    · right; refine ⟨(1, 0), (1, 2), by decide, fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe']
  · fin_cases c <;> cases s
    · right; refine ⟨(0, 0), (0, 1), by decide, fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe]
    · left; refine ⟨(0, 2), fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe']
    · left; refine ⟨(1, 2), fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe]
    · right; refine ⟨(1, 0), (1, 1), by decide, fun ⟨a, b⟩ => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [h00, h01, h02, h10, h11, h12, hNe']
  · exfalso
    rcases hNonConst with ⟨b₁, b₂, hne⟩
    fin_cases b₁ <;> fin_cases b₂ <;> simp [h00, h01, h02] at hne

/-- **`Fin 3` (`|B| = 3`) Same-Order Native Threshold Return via Skew-Gram & Basis PSD:**
Directly covers the `|B| = 3` same-order non-constant regime (including the carrier of Codex's
repaired `(3 5)`-conjugated rank-7 separator!) by discharging singleton joint sectors with
basis PSD `A_i ⪰ 0` and 2-label joint sectors with Module #98's `skewGramBlock` PSD certificates. -/
theorem quantum_strict_b2_r1_1b_sameOrder_three_bus_not_gie_of_skewGram
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin 3)
    (hOrder : m.core.order = .shared 3 e)
    (ctx : QuantumContext (Fin 3))
    (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : BusMat (Fin 3)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSameOrd : ∀ i j : Label (Fin 3), H i j ≠ 0 → i.1 = j.1)
    (hBasis : ∀ i : Label (Fin 3), (terminalPT ctx (Matrix.single i i 1)).PosSemidef)
    (hCert : ∀ (K : Matter) (f : Label (Fin 3) → ℂ),
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
      K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 3))) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      (∃ b₁ b₂ : Fin 3, f (0, b₁) ≠ f (0, b₂)) ∧
      ∀ (i j : Label (Fin 3)), i ≠ j → i.1 = j.1 → f i = f j →
        ∃ Z : Matter, Zᴴ = -Z ∧
          (skewGramBlock
            (terminalPT ctx (Matrix.single i i 1))
            (terminalPT ctx (Matrix.single j j 1))
            ((‖H i j‖ : ℝ) • terminalPT ctx ((H * H).trace⁻¹ • H))
            Z).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r1_1b_sameOrder_all_bus_not_gie_of_joint_sector_My_psd
    kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk hSameOrd ?_
  intro K f hf hOpp hK hComm hSq hCompare c s z
  obtain ⟨hNonConst, hSkew⟩ := hCert K f hf hOpp hK hComm hSq hCompare
  rcases three_bus_joint_sector_size_le_two f hf hOpp hNonConst c s with
    ⟨i, hSing⟩ | ⟨i, j, hij, hPair⟩
  · exact singleton_jointSector_mediatorMatrix_posSemidef ctx H hH hd f c s i hSing (hBasis i) z
  · have hiP := (hPair i).mpr (Or.inl rfl)
    have hjP := (hPair j).mpr (Or.inr rfl)
    obtain ⟨Z, _, hGram⟩ := hSkew i j hij (hiP.1.trans hjP.1.symm) (hiP.2.trans hjP.2.symm)
    exact twoLabel_jointSector_mediatorMatrix_posSemidef_of_skewGram
      ctx H hH hd f c s i j hij hPair Z hGram z

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Extended Master Dispatch for Strict `r = 1` `(1b)` Pure–Mixed Contexts (All Finite `B`):**
Extends `quantum_strict_b2_r1_1b_master_dispatch` (Module #93) with Branch 7: all-bus same-order
4-way joint-sector `M_z|_{c,s} ⪰ 0` PPT return! -/
theorem quantum_strict_b2_r1_1b_adjoint_master_dispatch (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hτunit : IsUnit τ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hLetters : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hBranch :
      -- Branches 1–6 from Module #93 `quantum_strict_b2_r1_1b_master_dispatch`:
      (((∃ gs : List (LocalGate B), word = gs.map LocalLetter.siteA) ∨
        (∃ gs : List (LocalGate B), word = gs.map LocalLetter.siteB)) ∨
       (∃ (i₀ j₀ : Label B), i₀.1 ≠ j₀.1 ∧ H i₀ j₀ ≠ 0 ∧
         (∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)) ∧
         (∃ (c : Qubit) (z : ℂ), ctx.LA c *ᵥ u = z • u) ∧
         ((∃ as bs : List (LocalGate B), word = bs.map LocalLetter.siteB ++ as.map LocalLetter.siteA) ∨
          (∃ as bs : List (LocalGate B), word = as.map LocalLetter.siteA ++ bs.map LocalLetter.siteB))) ∨
       ((∃ i₀ j₀ : Label B, i₀.1 ≠ j₀.1 ∧ H i₀ j₀ ≠ 0) ∧
         (∀ l ∈ word, NormalizesPhysicalOrder l.toMatrix)) ∨
       ((∀ (c : Qubit) (z : ℂ), ctx.LA c *ᵥ u ≠ z • u) ∧
         (∃ K f, reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
           (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) ∧
         NormalizesPhysicalOrder (ctx.T * ctx.T) ∧
         NormalizesPhysicalOrder (ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T) ∧
         (∃ i₀ j₀ : Label B, i₀.1 ≠ j₀.1 ∧ H i₀ j₀ ≠ 0)) ∨
       (∃ s : Label B → ℝ,
         ∑ k : Label B, s k • compressedEffect ctx.ω.matrix ctx.T k = orderProj (B := B) 0) ∨
       (∀ k : Label B,
         (∀ i : Label B, i.1 = 1 → compressedEffect ctx.ω.matrix ctx.T k i i = 0) ∨
         (∀ i : Label B, i.1 = 0 → compressedEffect ctx.ω.matrix ctx.T k i i = 0))) ∨
      -- Branch 7 (NEW): All-bus same-order 4-way joint-sector `M_z|_{c,s} ⪰ 0` PPT return
      ((∀ i j : Label B, H i j ≠ 0 → i.1 = j.1) ∧
        ∃ (K : Matter) (f : Label B → ℂ),
          (∀ i, f i = 1 ∨ f i = -1) ∧ K.IsHermitian ∧ Commute K ctx.ω.matrix ∧
          K * K * ctx.ω.matrix = ctx.ω.matrix ∧
          reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
            (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
          ∀ (c : Qubit) (s : Bool) (z : Path → ℂ),
            (mediatorMatrixJointSector ctx H f c s z).PosSemidef)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hBranch with hPrev | ⟨hSameOrd, K, f, hf, hK, hComm, hSq, hCompare, hMyJoint⟩
  · exact quantum_strict_b2_r1_1b_master_dispatch m ctx u hu τ hτ hτne hτunit hω
      H hH hDiag hNe hKer word hT hLetters ρ hOut hPrev
  · apply HeadlineShadowGDecision.not_gie_of_ppt m
    rw [hOut]
    exact ctx_sameOrder_terminal_full_cone_ppt_of_joint_sector_My_psd ctx H hH hDiag hNe hKer
      hSameOrd K f hf hK hComm hSq hCompare hMyJoint ρ.matrix ρ.positive

/-- **Extended Master Dispatch Mirror for Strict `r = 1` `(1b)` Mixed–Pure Contexts (`τ ⊗ |u⟩⟨u|`):**
Exact swap mirror of `quantum_strict_b2_r1_1b_adjoint_master_dispatch` across all finite `B`. -/
theorem quantum_strict_b2_r1_1b_adjoint_mixedPure_master_dispatch (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0) (hτunit : IsUnit τ)
    (u : Qubit → ℂ) (hu : u ≠ 0)
    (hω : ctx.ω.matrix = τ ⊗ₖ Matrix.vecMulVec u (star u))
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hLetters : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hBranch :
      (((∃ gs : List (LocalGate B), word = gs.map LocalLetter.siteA) ∨
        (∃ gs : List (LocalGate B), word = gs.map LocalLetter.siteB)) ∨
       (∃ (i₀ j₀ : Label B), i₀.1 ≠ j₀.1 ∧ H i₀ j₀ ≠ 0 ∧
         (∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)) ∧
         (∃ (c : Qubit) (z : ℂ), ctx.LB c *ᵥ u = z • u) ∧
         ((∃ as bs : List (LocalGate B), word = bs.map LocalLetter.siteB ++ as.map LocalLetter.siteA) ∨
          (∃ as bs : List (LocalGate B), word = as.map LocalLetter.siteA ++ bs.map LocalLetter.siteB))) ∨
       ((∃ i₀ j₀ : Label B, i₀.1 ≠ j₀.1 ∧ H i₀ j₀ ≠ 0) ∧
         (∀ l ∈ word, NormalizesPhysicalOrder l.toMatrix)) ∨
       ((∀ (c : Qubit) (z : ℂ), ctx.LB c *ᵥ u ≠ z • u) ∧
         (∃ K f, reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
           (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) ∧
         NormalizesPhysicalOrder (ctx.T * ctx.T) ∧
         NormalizesPhysicalOrder (ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T) ∧
         (∃ i₀ j₀ : Label B, i₀.1 ≠ j₀.1 ∧ H i₀ j₀ ≠ 0)) ∨
       (∃ s : Label B → ℝ,
         ∑ k : Label B, s k • compressedEffect ctx.ω.matrix ctx.T k = orderProj (B := B) 0) ∨
       (∀ k : Label B,
         (∀ i : Label B, i.1 = 1 → compressedEffect ctx.ω.matrix ctx.T k i i = 0) ∨
         (∀ i : Label B, i.1 = 0 → compressedEffect ctx.ω.matrix ctx.T k i i = 0))) ∨
      ((∀ i j : Label B, H i j ≠ 0 → i.1 = j.1) ∧
        ∃ (K : Matter) (f : Label B → ℂ),
          (∀ i, f i = 1 ∨ f i = -1) ∧ K.IsHermitian ∧ Commute K ctx.ω.matrix ∧
          K * K * ctx.ω.matrix = ctx.ω.matrix ∧
          reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
            (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
          ∀ (c : Qubit) (s : Bool) (z : Path → ℂ),
            (mediatorMatrixJointSector ctx H f c s z).PosSemidef)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hBranch with hPrev | ⟨hSameOrd, K, f, hf, hK, hComm, hSq, hCompare, hMyJoint⟩
  · exact quantum_strict_b2_r1_1b_mixedPure_master_dispatch m ctx τ hτ hτne hτunit u hu hω
      H hH hDiag hNe hKer word hT hLetters ρ hOut hPrev
  · apply HeadlineShadowGDecision.not_gie_of_ppt m
    rw [hOut]
    exact ctx_sameOrder_terminal_full_cone_ppt_of_joint_sector_My_psd ctx H hH hDiag hNe hKer
      hSameOrd K f hf hK hComm hSq hCompare hMyJoint ρ.matrix ρ.positive

end NativeAndMaster

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureAdjointClose

-- Single-pass shared-state CollectAxioms audit
open Lean in
run_cmd do
  let env ← getEnv
  let prefixStr := "SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureAdjointClose."
  let mut checked : Nat := 0
  let mut state : CollectAxioms.State := {}
  for (n, _) in env.constants.map₂.toList do
    let s := n.toString
    if s.startsWith prefixStr && !s.containsSubstr "._" then
      let (_, st') := (CollectAxioms.collect n).run env state
      state := st'
      checked := checked + 1
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let axs := state.axioms.toList
  let extra := axs.filter (fun a => !allowed.contains a)
  IO.println s!"CHECKED={checked} AXIOMS={axs} EXTRA={extra}"
  if !extra.isEmpty then
    throwError s!"Unexpected axioms {extra}"
