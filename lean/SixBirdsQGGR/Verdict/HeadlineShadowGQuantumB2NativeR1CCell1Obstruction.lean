import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CFinitePartition
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureAdjointClose
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureLetterRigid
import SixBirdsQGGR.Foundation.Negativity

/-!
# Information Obstruction (`FS13`) on Abstract `⟨T, D⟩` for `V2.V.ROWS.Q.1C` Cell `C1`,
Launch-1 Exhibit-1 Diagonal-B1 Refutation, & Universal Local-Letter Structural Laws

Strictly additive Lean 4 module under
`WAVE-20261203B-R1-1C-CELL1-DIAG-PPT-CLOSE-NEON`
(`V2.V.ROWS.Q.1C`, route `ROUTE-R1-1C-SIGNED-WITNESS`, frozen partition
`R1_1C_DIAG_PHASE_3CELL_V1` / `SixBirdsQGGR.Verdict.r1_1c_3cell_partition`),
with ZERO edits to any frozen upstream Lean file and ZERO extra axioms.

Establishes:

1. **Exact `ℚ` Refutation of Launch 1's Exhibit 1 (`r1_1c_exhibit1_is_diagonalB1`):**
   Proves that Launch 1's `B = Fin 2` order-preserving `T1` satisfies
   `T1ᴴ * outputOrderSign Prod.fst * T1 = outputOrderSign Prod.fst` AND
   `InQuantumShadowKernel ω1 T1 H1` (`H1 = matUnit (0, 0) (0, 1) + matUnit (0, 1) (0, 0)`),
   refuting Launch 1's non-literal Strict-B2 claim (literal observable-span rank is `4 = 2|B|`,
   Diagonal B1).

2. **Universal Faithful Relative-Clock Linear Independence (`r1_1c_faithful_relClock_linIndep`):**
   Uniformly across EVERY finite nonempty bus `B` and EVERY faithful product context
   `ω = σ ⊗ₖ τ` (`σ, τ ⪰ 0`, `σ.det ≠ 0`, `τ.det ≠ 0`), both pairs
   `![R_A * σ, σ * R_A]` and `![R_B * τ, τ * R_B]` are linearly independent over `ℂ`,
   and neither `σ` nor `τ` equals `(1/2) • 1`.

3. **Universal Local-Letter Order-Projected Vanishing (`r1_1c_local_letter_orderProj_zero`):**
   Uniformly across EVERY finite nonempty bus `B`, EVERY faithful product context `ω = σ ⊗ₖ τ`,
   EVERY `.siteA` letter `g` (`localLiftA g ∈ ctx.G`), EVERY `.siteB` letter `h`
   (`localLiftB h ∈ ctx.G`), and EVERY `X ∈ InQuantumShadowKernel`,
   `orderProjMatter ctx (localLiftA g) X c = 0` and `orderProjMatter ctx (localLiftB h) X c = 0`
   for BOTH `c = 0, 1`.

4. **Universal Shared-Basis Bus-Monomial Exact PPT Closure (`r1_1c_bus_monomial_not_gie`):**
   Uniformly across EVERY finite nonempty bus `B`, any terminal of shared-basis bus-monomial form
   `ctx.T = ((1 : Matter) ⊗ₖ U) * (∑ k, (V k ⊗ₖ W k) ⊗ₖ Matrix.single (π k) k 1) * ((1 : Matter) ⊗ₖ Uᴴ)`
   yields exact PPT `(terminalPT ctx ρ).PosSemidef` for EVERY bus `ρ ⪰ 0`, discharging
   `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`.

5. **Exact `ℚ(i)` Full-Group Strongly-NPT Abstract `⟨T, D⟩` Countermodel on `B = Fin 3`
   (`r1_1c_c1_abstract_TD_countermodel`):**
   Constructs `c1cCounterContext : QuantumContext (Fin 3)` with **faithful mixed–mixed**
   `ω = diag(4/5, 1/5) ⊗ₖ diag(4/5, 1/5)` (`σ.det = τ.det = 4/25 ≠ 0`), `LA = LB = (Z, X)`,
   `G = Cell1C_BellGroup ⊇ ⟨T, Tᴴ, D⟩`, `H = X_{01}`, `K = 1`, `f = (1, 1, -1, -1, -1, 1)`
   satisfying ALL abstract `⟨T, D⟩` hypotheses of `r1_1c_3cell_partition` Cell `C1`
   (`¬ IsAliceEigenControlledT`, `¬ IsBobEigenControlledT`, `¬ IsUnitaryDressedT1C`,
   exact Case-K1 reached comparison, exact literal Strict-B2 rank-7 kernel, `AllDiagShiftedPPT1C`
   — in fact strictly exact PPT on all 6 basis diagonals! — and `¬ AllDecoupledZeroPhase1C`),
   yet attaining **exact rational negativity `16 / 125 > 11 / 1000`** on valid bus density
   `ρ = |+_{01}⟩⟨+_{01}|` (`thresholdCompatible .pos ...` holds!). Permanently disproves
   every abstract `⟨T, D⟩`-only signed-word / `HasPosReadoutDecomp` route for `1C` Cell `C1`.

6. **Immediate Kill by Literal Local Clocks `D_A, D_B` & Triviality of Local Letters in `G`
   (`r1_1c_c1_counter_killed_DA_DB`):**
   Proves `matUnit (0, 0) (1, 2)` lies in the literal kernel of `c1cCounterContext`, yet
   `T * D_A` gives nonzero matter entry `4 / 25` at `((0, 1), (1, 1))` and `T * D_B` gives
   `4 / 25` at `((1, 0), (1, 1))`, forcing `D_A ∉ ctx.G` and `D_B ∉ ctx.G`; moreover, every
   `.siteA` or `.siteB` matrix in `Cell1C_BellGroup` is trivial `(1 : Matter) ⊗ₖ U`, so NO
   local-letter factorization in `Cell1C_BellGroup` can realize `c1cCounterT`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CCell1Obstruction

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR1SepClockBoundary
open HeadlineShadowGQuantumB2NativeR1LiteralPolytope
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1CFinitePartition
open HeadlineShadowGQuantumB2NativeR1OnePureAdjointClose

open private qubit_nonscalar_unitary_eigenbasis from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private kronecker_linIndep_two_left from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureLetterRigid

private abbrev Label (B : Type) := Qubit × B
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev LocalGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Section 1: Exact `ℚ` Refutation of Launch 1's Exhibit 1 (Literal `InQuantumShadowKernel`) -/

section Exhibit1Refutation

private abbrev L2 := Label (Fin 2)
private abbrev B2 := BusMat (Fin 2)
private abbrev G2 := Gate (Fin 2)

private def ex1Rot : QMat := Matrix.of ![![(3 / 5 : ℂ), (4 / 5 : ℂ)], ![(4 / 5 : ℂ), (-3 / 5 : ℂ)]]
private def ex1Pp : QMat := ((1 / 2 : ℂ)) • ((1 : QMat) + ex1Rot)
private def ex1Pm : QMat := ((1 / 2 : ℂ)) • ((1 : QMat) - ex1Rot)
private def ex1X2 : QMat := Matrix.of ![![0, 1], ![1, 0]]
private def ex1Sig : QMat := Matrix.of ![![(3 / 4 : ℂ), 0], ![0, (1 / 4 : ℂ)]]
private def ex1OmegaMat : Matter := ex1Sig ⊗ₖ ex1Sig

/-- Local `4 × 4` order-0 block `P_+ ⊗ I_2 + P_- ⊗ X_2` from Launch 1 Exhibit 1. -/
private def ex1LocalBlock0 : CMatrix (Qubit × Fin 2) (Qubit × Fin 2) :=
  ex1Pp ⊗ₖ (1 : CMatrix (Fin 2) (Fin 2)) + ex1Pm ⊗ₖ ex1X2

private def ex1LocalA : LocalGate (Fin 2) := fun ⟨a1, ⟨q1, b1⟩⟩ ⟨a2, ⟨q2, b2⟩⟩ =>
  if q1 = 0 ∧ q2 = 0 then ex1LocalBlock0 (a1, b1) (a2, b2)
  else if q1 = 1 ∧ q2 = 1 ∧ a1 = a2 ∧ b1 = b2 then 1
  else 0

private def ex1LA1 : G2 := localLiftA ex1LocalA
private def ex1LB1 : G2 := localLiftB ex1LocalA
private def ex1T1 : G2 := ex1LB1 * ex1LA1
private def ex1H1 : B2 := matUnit (0, (0 : Fin 2)) (0, (1 : Fin 2)) + matUnit (0, (1 : Fin 2)) (0, (0 : Fin 2))

/-- Exact block form of `ex1T1`: order-preserving on `orderProj 0` and identity on `orderProj 1`. -/
private lemma ex1T1_entry_order_preserve (p1 p2 : Path) (q1 q2 : Qubit) (b1 b2 : Fin 2)
    (hq : q1 ≠ q2) : ex1T1 (p1, (q1, b1)) (p2, (q2, b2)) = 0 := by
  have hLA (x y : Whole L2) (h : x.2.1 ≠ y.2.1) : ex1LA1 x y = 0 := by
    rcases x with ⟨⟨a1, bb1⟩, ⟨qx, bx⟩⟩
    rcases y with ⟨⟨a2, bb2⟩, ⟨qy, by_⟩⟩
    fin_cases qx <;> fin_cases qy <;> simp [ex1LA1, ex1LocalA, localLiftA_apply] at h ⊢
  have hLB (x y : Whole L2) (h : x.2.1 ≠ y.2.1) : ex1LB1 x y = 0 := by
    rcases x with ⟨⟨a1, bb1⟩, ⟨qx, bx⟩⟩
    rcases y with ⟨⟨a2, bb2⟩, ⟨qy, by_⟩⟩
    fin_cases qx <;> fin_cases qy <;> simp [ex1LB1, ex1LocalA, localLiftB_apply] at h ⊢
  simp only [ex1T1, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h1 : q1 = z.2.1
  · have h2 : z.2.1 ≠ q2 := h1 ▸ hq
    rw [hLA z (p2, (q2, b2)) h2, mul_zero]
  · rw [hLB (p1, (q1, b1)) z h1, zero_mul]

private lemma ex1LocalA_unitary :
    ex1LocalAᴴ * ex1LocalA = 1 ∧ ex1LocalA * ex1LocalAᴴ = 1 := by
  have hP0 : ex1LocalBlock0ᴴ * ex1LocalBlock0 = 1 ∧ ex1LocalBlock0 * ex1LocalBlock0ᴴ = 1 := by
    refine ⟨?_, ?_⟩ <;> ext ⟨a1, b1⟩ ⟨a2, b2⟩ <;>
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [ex1LocalBlock0, ex1Pp, ex1Pm, ex1Rot, ex1X2, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two] <;> norm_num
  refine ⟨?_, ?_⟩
  · ext ⟨a1, ⟨q1, b1⟩⟩ ⟨a2, ⟨q2, b2⟩⟩
    fin_cases q1 <;> fin_cases q2
    · have h := congrFun (congrFun hP0.1 (a1, b1)) (a2, b2)
      simpa [ex1LocalA, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two] using h
    · simp [ex1LocalA, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
    · simp [ex1LocalA, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
    · fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [ex1LocalA, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two]
  · ext ⟨a1, ⟨q1, b1⟩⟩ ⟨a2, ⟨q2, b2⟩⟩
    fin_cases q1 <;> fin_cases q2
    · have h := congrFun (congrFun hP0.2 (a1, b1)) (a2, b2)
      simpa [ex1LocalA, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two] using h
    · simp [ex1LocalA, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
    · simp [ex1LocalA, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
    · fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [ex1LocalA, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two]

private lemma ex1T1_unitary : ex1T1ᴴ * ex1T1 = 1 ∧ ex1T1 * ex1T1ᴴ = 1 := by
  have hA : ex1LA1ᴴ * ex1LA1 = 1 ∧ ex1LA1 * ex1LA1ᴴ = 1 := by
    refine ⟨?_, ?_⟩
    · rw [ex1LA1, ← localLiftA_conjTranspose, ← localLiftA_mul, ex1LocalA_unitary.1, localLiftA_one]
    · rw [ex1LA1, ← localLiftA_conjTranspose, ← localLiftA_mul, ex1LocalA_unitary.2, localLiftA_one]
  have hB : ex1LB1ᴴ * ex1LB1 = 1 ∧ ex1LB1 * ex1LB1ᴴ = 1 := by
    refine ⟨?_, ?_⟩
    · rw [ex1LB1, ← localLiftB_conjTranspose, ← localLiftB_mul, ex1LocalA_unitary.1, localLiftB_one]
    · rw [ex1LB1, ← localLiftB_conjTranspose, ← localLiftB_mul, ex1LocalA_unitary.2, localLiftB_one]
  refine ⟨?_, ?_⟩
  · rw [ex1T1, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ex1LB1ᴴ ex1LB1,
      hB.1, Matrix.one_mul, hA.1]
  · rw [ex1T1, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ex1LA1 ex1LA1ᴴ,
      hA.2, Matrix.one_mul, hB.2]

/-- **Theorem 1 (`r1_1c_exhibit1_is_diagonalB1`):**
Launch 1's Exhibit 1 (`ex1T1`, `ex1OmegaMat` on `B = Fin 2`) is unitary, preserves
`outputOrderSign Prod.fst`, and satisfies literal `InQuantumShadowKernel ex1OmegaMat ex1T1 ex1H1`
(all 4 `compressedEffect` traces and both `orderProj` traces against `ex1H1` vanish!), refuting
Launch 1's claim that Exhibit 1 is Strict B2! -/
theorem exhibit1_is_diagonalB1 :
    (ex1T1ᴴ * ex1T1 = 1 ∧ ex1T1 * ex1T1ᴴ = 1) ∧
    ex1T1ᴴ * outputOrderSign (M := L2) Prod.fst * ex1T1 = outputOrderSign (M := L2) Prod.fst ∧
    InQuantumShadowKernel ex1OmegaMat ex1T1 ex1H1 := by
  have hUnit := ex1T1_unitary
  have hOrdComm : outputOrderSign (M := L2) Prod.fst * ex1T1 =
      ex1T1 * outputOrderSign (M := L2) Prod.fst := by
    ext ⟨p1, ⟨q1, b1⟩⟩ ⟨p2, ⟨q2, b2⟩⟩
    by_cases hq : q1 = q2
    · subst hq
      simp [outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal]
    · simp only [outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [ex1T1_entry_order_preserve p1 p2 q1 q2 b1 b2 hq, mul_zero, zero_mul]
  have hPres : ex1T1ᴴ * outputOrderSign (M := L2) Prod.fst * ex1T1 =
      outputOrderSign (M := L2) Prod.fst := by
    rw [Matrix.mul_assoc, hOrdComm, ← Matrix.mul_assoc, hUnit.1, Matrix.one_mul]
  -- Closed-form block action of `ex1T1` on `q = 0`:
  -- `ex1LA1` acts as `P_+ ⊗ I_2 + P_- ⊗ X_2` on `(A, b)`, `ex1LB1` acts on `(B, b)`, so
  -- `ex1T1` on `q = 0` is `(P_+⊗P_+ + P_-⊗P_-) ⊗ I_2 + (P_+⊗P_- + P_-⊗P_+) ⊗ X_2`!
  have hT1_q0 (p1 p2 : Path) (b1 b2 : Fin 2) :
      ex1T1 (p1, (0, b1)) (p2, (0, b2)) =
        if b1 = b2 then
          (ex1Pp p1.1 p2.1 * ex1Pp p1.2 p2.2 + ex1Pm p1.1 p2.1 * ex1Pm p1.2 p2.2)
        else
          (ex1Pp p1.1 p2.1 * ex1Pm p1.2 p2.2 + ex1Pm p1.1 p2.1 * ex1Pp p1.2 p2.2) := by
    rcases p1 with ⟨a1, c1⟩; rcases p2 with ⟨a2, c2⟩
    fin_cases a1 <;> fin_cases c1 <;> fin_cases a2 <;> fin_cases c2 <;>
      fin_cases b1 <;> fin_cases b2 <;>
      simp [ex1T1, ex1LB1, ex1LA1, ex1LocalA, ex1LocalBlock0, ex1Pp, ex1Pm, ex1Rot, ex1X2,
        localLiftA_apply, localLiftB_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
  -- Symmetry `(ex1T1ᴴ * (I ⊗ E_{jj}) * ex1T1)` on `((p, (0,0)), (q, (0,1)))` cancels in `Tr(D_j * H1)`:
  have hPopH1 : ∀ j : L2, (compressedEffect ex1OmegaMat ex1T1 j * ex1H1).trace = 0 := by
    intro ⟨qj, bj⟩
    rw [compressedEffect_trace_eq_diag_sum]
    have hEntry (q : Path) :
        (ex1T1 * (ex1OmegaMat ⊗ₖ ex1H1) * ex1T1ᴴ) (q, (qj, bj)) (q, (qj, bj)) =
          ∑ p : Path, ex1OmegaMat p p *
            (ex1T1 (q, (qj, bj)) (p, (0, 0)) * star (ex1T1 (q, (qj, bj)) (p, (0, 1))) +
             ex1T1 (q, (qj, bj)) (p, (0, 1)) * star (ex1T1 (q, (qj, bj)) (p, (0, 0)))) := by
      have hDiagO (p1 p2 : Path) (hp : p1 ≠ p2) : ex1OmegaMat p1 p2 = 0 := by
        rcases p1 with ⟨a1, c1⟩; rcases p2 with ⟨a2, c2⟩
        fin_cases a1 <;> fin_cases c1 <;> fin_cases a2 <;> fin_cases c2 <;>
          simp [ex1OmegaMat, ex1Sig] at hp ⊢
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      -- Collapse inner `ex1H1` sum to `{(0,0),(0,1)}` and `ex1OmegaMat` to `p1 = p2`
      calc
        ∑ p2 : Path, ∑ m2 : L2,
            (∑ p1 : Path, ∑ m1 : L2, ex1T1 (q, (qj, bj)) (p1, m1) * (ex1OmegaMat p1 p2 * ex1H1 m1 m2)) *
              star (ex1T1 (q, (qj, bj)) (p2, m2))
            = ∑ p2 : Path, ∑ m2 : L2,
                (∑ m1 : L2, ex1T1 (q, (qj, bj)) (p2, m1) * (ex1OmegaMat p2 p2 * ex1H1 m1 m2)) *
                  star (ex1T1 (q, (qj, bj)) (p2, m2)) := by
              refine Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun m2 _ => ?_
              congr 1
              rw [Finset.sum_eq_single p2]
              · intro p1 _ hp; refine Finset.sum_eq_zero fun m1 _ => by rw [hDiagO p1 p2 hp, zero_mul, mul_zero]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
        _ = ∑ p : Path, ex1OmegaMat p p *
              (ex1T1 (q, (qj, bj)) (p, (0, 0)) * star (ex1T1 (q, (qj, bj)) (p, (0, 1))) +
               ex1T1 (q, (qj, bj)) (p, (0, 1)) * star (ex1T1 (q, (qj, bj)) (p, (0, 0)))) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              simp [ex1H1, matUnit, Fintype.sum_prod_type, Fin.sum_univ_two]
              ring
    simp_rw [hEntry]
    fin_cases qj
    · -- `qj = 0`: direct rational check over `Path × Path` (`4 × 4`) using closed form `hT1_q0`!
      fin_cases bj <;>
        simp [hT1_q0, ex1OmegaMat, ex1Sig, ex1Pp, ex1Pm, ex1Rot, Fintype.sum_prod_type,
          Fin.sum_univ_two] <;> norm_num
    · -- `qj = 1`: `ex1T1 (q, (1, bj)) (p, (0, _)) = 0` by order preservation!
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ?_
      rw [ex1T1_entry_order_preserve q p 1 0 bj 0 (by decide),
        ex1T1_entry_order_preserve q p 1 0 bj 1 (by decide)]
      simp
  refine ⟨hUnit, hPres, hPopH1, fun c => ?_⟩
  fin_cases c <;>
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply,
      ex1H1, matUnit, Fintype.sum_prod_type, Fin.sum_univ_two]

end Exhibit1Refutation

/-! ## Section 2: Universal Faithful Local-Letter Laws & Shared-Basis Bus-Monomial PPT Closure -/

section UniversalLaws

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma ne_zero_of_det_ne_zero {M : QMat} (hDet : M.det ≠ 0) : M ≠ 0 := by
  intro h0; apply hDet; rw [h0, Matrix.det_zero (by decide : ¬ IsEmpty Qubit)]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem psd_trace_ne_zero {M : QMat} (hM : M.PosSemidef) (hNe : M ≠ 0) :
    M.trace ≠ 0 := by
  intro hTr
  let U : QMat := hM.isHermitian.eigenvectorUnitary
  let ev : Qubit → ℝ := hM.isHermitian.eigenvalues
  have hSpec : M = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM.isHermitian.spectral_theorem
  have hTrEq : M.trace = ∑ k : Qubit, (ev k : ℂ) := by
    conv_lhs => rw [hSpec]
    rw [Matrix.trace_mul_cycle, show Uᴴ * U = 1 from by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Unitary.mem_iff.mp hM.isHermitian.eigenvectorUnitary.2).1,
      Matrix.one_mul, Matrix.trace_diagonal]
  have hRe : ∑ k : Qubit, ev k = 0 := by
    have h := congrArg Complex.re (hTrEq.symm.trans hTr)
    simpa [Complex.re_sum] using h
  have hAllZero : ∀ k : Qubit, ev k = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hM.eigenvalues_nonneg r).mp hRe k (Finset.mem_univ k)
  apply hNe
  rw [hSpec]
  have hD0 : Matrix.diagonal (fun k : Qubit => (ev k : ℂ)) = 0 := by
    ext i j; by_cases hij : i = j <;> simp [hij, hAllZero]
  simp [hD0]

private theorem relClockB_not_commute_tau (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    ¬ Commute ((ctx.LB 1)ᴴ * ctx.LB 0) τ := by
  intro hComm
  let RB : QMat := (ctx.LB 1)ᴴ * ctx.LB 0
  have hRB_unit : RBᴴ * RB = 1 := by
    simp only [RB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LB 1) (ctx.LB 1)ᴴ, (ctx.hLB_unit 1).2, Matrix.one_mul,
      (ctx.hLB_unit 0).1]
  have hRB_nonscalar : ∀ s : ℂ, RB ≠ s • (1 : QMat) := by
    intro s hEq
    apply ctx.hTO_not_prop.2 s
    calc
      ctx.LB 0 = (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by rw [(ctx.hLB_unit 1).2, Matrix.one_mul]
      _ = ctx.LB 1 * RB := by simp only [RB, Matrix.mul_assoc]
      _ = ctx.LB 1 * (s • (1 : QMat)) := by rw [hEq]
      _ = s • ctx.LB 1 := by rw [Matrix.mul_smul, Matrix.mul_one]
  let U : QMat := hτ.isHermitian.eigenvectorUnitary
  let ev : Qubit → ℝ := hτ.isHermitian.eigenvalues
  have hU_unit : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.mem_iff.mp hτ.isHermitian.eigenvectorUnitary.2
  have hSpec : τ = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hτ.isHermitian.spectral_theorem
  by_cases hEqEv : ev 0 = ev 1
  · have hτScalar : τ = (ev 0 : ℂ) • (1 : QMat) := by
      have hD : Matrix.diagonal (fun k : Qubit => (ev k : ℂ)) = (ev 0 : ℂ) • (1 : QMat) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hEqEv]
      rw [hSpec, hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_unit.2]
    obtain ⟨v, μ, hSum, hEig⟩ := qubit_nonscalar_unitary_eigenbasis RB hRB_unit hRB_nonscalar
    apply ctx.hTO_not_same_ray_B (fun _ => (ev 0 : ℂ) • σ) v
      (fun _ => hσ.smul (Complex.le_def.mpr ⟨hτ.eigenvalues_nonneg 0, rfl⟩))
    · rw [hω, hτScalar, ← hSum, Matrix.kronecker_smul, Fin.sum_univ_two, Fin.sum_univ_two,
        Matrix.kronecker_add, smul_add, Matrix.smul_kronecker, Matrix.smul_kronecker]
    · intro i
      refine ⟨μ i, ?_⟩
      have he := congrArg (fun w => ctx.LB 1 *ᵥ w) (hEig i)
      dsimp only [RB] at he
      rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.one_mul,
        Matrix.mulVec_smul] at he
  · let R' : QMat := Uᴴ * RB * U
    have hR'Diag : R' 0 1 = 0 ∧ R' 1 0 = 0 := by
      have hC' : R' * Matrix.diagonal (fun k => (ev k : ℂ)) =
          Matrix.diagonal (fun k => (ev k : ℂ)) * R' := by
        have hD : Matrix.diagonal (fun k => (ev k : ℂ)) = Uᴴ * τ * U := by
          rw [hSpec]
          calc
            Matrix.diagonal (fun k => (ev k : ℂ))
                = 1 * Matrix.diagonal (fun k => (ev k : ℂ)) * 1 := by simp
            _ = (Uᴴ * U) * Matrix.diagonal (fun k => (ev k : ℂ)) * (Uᴴ * U) := by rw [hU_unit.1]
            _ = Uᴴ * (U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ) * U := by
                  simp only [Matrix.mul_assoc]
        rw [hD]
        calc
          (Uᴴ * RB * U) * (Uᴴ * τ * U)
              = Uᴴ * RB * (U * Uᴴ) * τ * U := by simp only [Matrix.mul_assoc]
          _ = Uᴴ * (RB * τ) * U := by rw [hU_unit.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Uᴴ * (τ * RB) * U := by rw [hComm.eq]
          _ = Uᴴ * τ * (U * Uᴴ) * RB * U := by
                rw [hU_unit.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (Uᴴ * τ * U) * (Uᴴ * RB * U) := by simp only [Matrix.mul_assoc]
      have h01 := congrFun (congrFun hC' 0) 1
      have h10 := congrFun (congrFun hC' 1) 0
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h01 h10
      have hDiff : (ev 0 : ℂ) - (ev 1 : ℂ) ≠ 0 := fun h =>
        hEqEv (Complex.ofReal_injective (sub_eq_zero.mp h))
      refine ⟨?_, ?_⟩
      · exact (mul_eq_zero.mp (by linear_combination -h01 : R' 0 1 * ((ev 0 : ℂ) - (ev 1 : ℂ)) = 0)).resolve_right hDiff
      · exact (mul_eq_zero.mp (by linear_combination h10 : R' 1 0 * ((ev 0 : ℂ) - (ev 1 : ℂ)) = 0)).resolve_right hDiff
    let v : Qubit → Qubit → ℂ := fun i a => U a i
    apply ctx.hTO_not_same_ray_B (fun i => (ev i : ℂ) • σ) v
      (fun i => hσ.smul (Complex.le_def.mpr ⟨hτ.eigenvalues_nonneg i, rfl⟩))
    · rw [hω]
      have hτDecomp : τ = ∑ i : Qubit, (ev i : ℂ) • Matrix.vecMulVec (v i) (star (v i)) := by
        rw [hSpec]
        ext a b
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
          Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one, show (1 : Qubit) ≠ 0 by decide, v]
        ring
      rw [hτDecomp, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.kronecker_add,
        Matrix.kronecker_smul, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.smul_kronecker]
    · intro i
      refine ⟨R' i i, ?_⟩
      have hEig : RB *ᵥ v i = R' i i • v i := by
        have hUR' : RB * U = U * R' := by
          calc
            RB * U = (U * Uᴴ) * RB * U := by rw [hU_unit.2, Matrix.one_mul]
            _ = U * R' := by simp only [R', Matrix.mul_assoc]
        ext a
        have hEntry := congrFun (congrFun hUR' a) i
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, v] at hEntry ⊢
        rw [hEntry, Fin.sum_univ_two]
        fin_cases i
        · simp [hR'Diag.2, mul_comm]
        · simp [hR'Diag.1, mul_comm]
      have he := congrArg (fun w => ctx.LB 1 *ᵥ w) hEig
      dsimp only [RB] at he
      rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.one_mul,
        Matrix.mulVec_smul] at he

private theorem relClockB_tau_linIndep (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hτNe : τ ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    LinearIndependent ℂ ![((ctx.LB 1)ᴴ * ctx.LB 0) * τ, τ * ((ctx.LB 1)ᴴ * ctx.LB 0)] := by
  let RB : QMat := (ctx.LB 1)ᴴ * ctx.LB 0
  have hRB_unit : RBᴴ * RB = 1 ∧ RB * RBᴴ = 1 := by
    refine ⟨?_, ?_⟩
    · simp only [RB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ctx.LB 1) (ctx.LB 1)ᴴ, (ctx.hLB_unit 1).2, Matrix.one_mul,
        (ctx.hLB_unit 0).1]
    · simp only [RB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ctx.LB 0) (ctx.LB 0)ᴴ, (ctx.hLB_unit 0).2, Matrix.one_mul,
        (ctx.hLB_unit 1).1]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hτRB_ne : τ * RB ≠ 0 := by
    intro h0; apply hτNe
    calc
      τ = τ * (RB * RBᴴ) := by rw [hRB_unit.2, Matrix.mul_one]
      _ = (τ * RB) * RBᴴ := (Matrix.mul_assoc τ RB RBᴴ).symm
      _ = 0 := by rw [h0, Matrix.zero_mul]
  by_cases hg0 : g 0 = 0
  · have hg1 : g 1 = 0 := by
      rw [hg0, zero_smul, zero_add] at hg
      exact (smul_eq_zero.mp hg).resolve_right hτRB_ne
    intro i; fin_cases i <;> assumption
  · exfalso
    let μ : ℂ := -(g 1 / g 0)
    have hProp : RB * τ = μ • (τ * RB) := by
      have h1 : g 0 • (RB * τ) = (-g 1) • (τ * RB) := by
        simpa [neg_smul] using eq_neg_of_add_eq_zero_left hg
      have h2 := congrArg (fun M : QMat => (g 0)⁻¹ • M) h1
      dsimp only at h2
      rw [smul_smul, inv_mul_cancel₀ hg0, one_smul, smul_smul] at h2
      rwa [show (g 0)⁻¹ * -g 1 = μ by dsimp only [μ]; ring] at h2
    have hConj : RB * τ * RBᴴ = μ • τ := by
      calc
        RB * τ * RBᴴ = (μ • (τ * RB)) * RBᴴ := by rw [hProp]
        _ = μ • (τ * (RB * RBᴴ)) := by rw [Matrix.smul_mul, Matrix.mul_assoc]
        _ = μ • τ := by rw [hRB_unit.2, Matrix.mul_one]
    have hTrEq : τ.trace = μ * τ.trace := by
      calc
        τ.trace = (RBᴴ * (RB * τ)).trace := by rw [← Matrix.mul_assoc, hRB_unit.1, Matrix.one_mul]
        _ = (RB * τ * RBᴴ).trace := Matrix.trace_mul_comm RBᴴ (RB * τ)
        _ = (μ • τ).trace := by rw [hConj]
        _ = μ * τ.trace := by rw [Matrix.trace_smul, smul_eq_mul]
    have hTrNe : τ.trace ≠ 0 := psd_trace_ne_zero hτ hτNe
    have hμ1 : μ = 1 := by
      apply mul_right_cancel₀ hTrNe; rw [one_mul]; exact hTrEq.symm
    rw [hμ1, one_smul] at hProp
    exact relClockB_not_commute_tau ctx σ τ hσ hτ hω hProp

/-- **Theorem 2 (`r1_1c_faithful_relClock_linIndep`):**
Uniformly across ALL finite nonempty `B` and ALL faithful product contexts `ω = σ ⊗ₖ τ`,
both pairs `![R_A * σ, σ * R_A]` and `![R_B * τ, τ * R_B]` are linearly independent over `ℂ`,
and neither factor equals `(1/2) • 1`. -/
theorem faithful_relClock_linIndep (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    LinearIndependent ℂ ![((ctx.LA 1)ᴴ * ctx.LA 0) * σ, σ * ((ctx.LA 1)ᴴ * ctx.LA 0)] ∧
    LinearIndependent ℂ ![((ctx.LB 1)ᴴ * ctx.LB 0) * τ, τ * ((ctx.LB 1)ᴴ * ctx.LB 0)] ∧
    σ ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat) ∧ τ ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat) := by
  have hσNe : σ ≠ 0 := ne_zero_of_det_ne_zero hDetσ
  have hτNe : τ ≠ 0 := ne_zero_of_det_ne_zero hDetτ
  have hB := relClockB_tau_linIndep ctx σ τ hσ hτ hτNe hω
  have hωSwap : ctx.swap.ω.matrix = τ ⊗ₖ σ := by
    change swapPathMatrix ctx.ω.matrix = _; rw [hω, swapPathMatrix_kronecker]
  have hA := relClockB_tau_linIndep ctx.swap τ σ hτ hσ hσNe hωSwap
  refine ⟨hA, hB, ?_, ?_⟩
  · intro hEq
    apply relClockB_not_commute_tau ctx.swap τ σ hτ hσ hωSwap
    change ((ctx.LA 1)ᴴ * ctx.LA 0) * σ = σ * ((ctx.LA 1)ᴴ * ctx.LA 0)
    rw [hEq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · intro hEq
    apply relClockB_not_commute_tau ctx σ τ hσ hτ hω
    change ((ctx.LB 1)ᴴ * ctx.LB 0) * τ = τ * ((ctx.LB 1)ᴴ * ctx.LB 0)
    rw [hEq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

private lemma swapWholeMatrix_kronecker {M : Type*} (R : Matter) (X : CMatrix M M) :
    swapPathMatrix R ⊗ₖ X = swapWholeMatrix (R ⊗ₖ X) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩; rfl

private lemma inQuantumShadowKernel_swap_iff (ctx : QuantumContext B) (X : BusMat B) :
    InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
  have hTrEq (j : Label B) :
      (compressedEffect ctx.swap.ω.matrix ctx.swap.T j * X).trace =
        (compressedEffect ctx.ω.matrix ctx.T j * X).trace := by
    rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum]
    have hConj : ctx.swap.T * (ctx.swap.ω.matrix ⊗ₖ X) * ctx.swap.Tᴴ =
        swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) := by
      change swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix ctx.T)ᴴ = _
      rw [swapWholeMatrix_kronecker, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul,
        ← swapWholeMatrix_mul]
    rw [hConj]
    exact (Equiv.prodComm Qubit Qubit).sum_comp
      (fun q : Path => (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) (q, j) (q, j))
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun j => ?_, h2⟩
  · rw [← hTrEq j]; exact h1 j
  · rw [hTrEq j]; exact h1 j

private theorem orderProjMatter_localLiftA (ctx : QuantumContext B)
    (σ τ : QMat) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (g : LocalGate B) (X : BusMat B) (c : Qubit) :
    orderProjMatter ctx (localLiftA g) X c =
      (Matrix.of fun a₁ a₂ : Qubit =>
        ∑ b : B, (g * (σ ⊗ₖ X) * gᴴ) (a₁, (c, b)) (a₂, (c, b))) ⊗ₖ τ := by
  let S : LocalGate B := g * (σ ⊗ₖ X) * gᴴ
  have hEntry (a₁ b₁ a₂ b₂ : Qubit) (k : Label B) :
      (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ) ((a₁, b₁), k) ((a₂, b₂), k) =
        S (a₁, k) (a₂, k) * τ b₁ b₂ := by
    rw [hω]
    simp only [S, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    simp_rw [Fintype.sum_prod_type (α₁ := Path), Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
      localLiftA_apply]
    have hLeft (r : Qubit) (s : Qubit) (m : Label B) :
        (∑ a : Qubit, ∑ b : Qubit, ∑ i : Label B,
            ((if b₁ = b then (1 : ℂ) else 0) * g (a₁, k) (a, i)) * ((σ a r * τ b s) * X i m)) =
          (∑ a : Qubit, ∑ i : Label B, g (a₁, k) (a, i) * (σ a r * X i m)) * τ b₁ s := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b₁]
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by simp; ring
      · intro b _ hbb; refine Finset.sum_eq_zero fun i _ => by simp [Ne.symm hbb]
      · intro hm; exact (hm (Finset.mem_univ b₁)).elim
    simp_rw [hLeft]
    calc
      ∑ r : Qubit, ∑ s : Qubit, ∑ m : Label B,
          ((∑ a : Qubit, ∑ i : Label B, g (a₁, k) (a, i) * (σ a r * X i m)) * τ b₁ s) *
            star ((if b₂ = s then (1 : ℂ) else 0) * g (a₂, k) (r, m))
          = ∑ r : Qubit, ∑ m : Label B,
              ((∑ a : Qubit, ∑ i : Label B, g (a₁, k) (a, i) * (σ a r * X i m)) * τ b₁ b₂) *
                star (g (a₂, k) (r, m)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_eq_single b₂]
            · simp
            · intro s _ hsb; refine Finset.sum_eq_zero fun m _ => by simp [Ne.symm hsb]
            · intro hm; exact (hm (Finset.mem_univ b₂)).elim
      _ = (∑ r : Qubit, ∑ m : Label B,
              (∑ a : Qubit, ∑ i : Label B, g (a₁, k) (a, i) * (σ a r * X i m)) *
                star (g (a₂, k) (r, m))) * τ b₁ b₂ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => by ring
      _ = (∑ x : Qubit × Label B,
              (∑ y : Qubit × Label B, g (a₁, k) y * (σ y.1 x.1 * X y.2 x.2)) *
                star (g (a₂, k) x)) * τ b₁ b₂ := by
            simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [orderProjMatter, Matrix.kroneckerMap_apply, Matrix.of_apply]
  simp_rw [hEntry a₁ b₁ a₂ b₂, S, Finset.sum_mul]

/-- **Theorem 3 (`r1_1c_local_letter_orderProj_zero`):**
Uniformly across ALL finite nonempty `B`, ALL faithful product contexts `ω = σ ⊗ₖ τ`,
ALL `.siteA`/`.siteB` letters in `ctx.G`, and ALL `X ∈ InQuantumShadowKernel`,
`orderProjMatter` vanishes in both orders `c = 0, 1`. -/
theorem local_letter_orderProj_zero (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (∀ g : LocalGate B, localLiftA g ∈ ctx.G → ∀ c : Qubit,
      orderProjMatter ctx (localLiftA g) X c = 0) ∧
    (∀ h : LocalGate B, localLiftB h ∈ ctx.G → ∀ c : Qubit,
      orderProjMatter ctx (localLiftB h) X c = 0) := by
  have hSiteA (ctx' : QuantumContext B) (σ' τ' : QMat)
      (hσ' : σ'.PosSemidef) (hτ' : τ'.PosSemidef)
      (hDetσ' : σ'.det ≠ 0) (hDetτ' : τ'.det ≠ 0)
      (hω' : ctx'.ω.matrix = σ' ⊗ₖ τ')
      (X' : BusMat B) (hX' : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X')
      (g : LocalGate B) (hg : localLiftA g ∈ ctx'.G) (c : Qubit) :
      orderProjMatter ctx' (localLiftA g) X' c = 0 := by
    have ⟨hNeg, hComm⟩ := ctx_orderProj_matter_commute_relClock ctx' (localLiftA g) hg X' hX'
    let MA : QMat := Matrix.of fun a₁ a₂ : Qubit =>
      ∑ b : B, (g * (σ' ⊗ₖ X') * gᴴ) (a₁, ((0 : Qubit), b)) (a₂, ((0 : Qubit), b))
    have hM0Eq : orderProjMatter ctx' (localLiftA g) X' 0 = MA ⊗ₖ τ' :=
      orderProjMatter_localLiftA ctx' σ' τ' hω' g X' 0
    rw [hM0Eq] at hComm
    let RA : QMat := (ctx'.LA 1)ᴴ * ctx'.LA 0
    let RB : QMat := (ctx'.LB 1)ᴴ * ctx'.LB 0
    have hRelSplit : (ctx'.LA 1 ⊗ₖ ctx'.LB 1)ᴴ * (ctx'.LA 0 ⊗ₖ ctx'.LB 0) = RA ⊗ₖ RB := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [hRelSplit] at hComm
    have hLinEq : (RA * MA) ⊗ₖ (RB * τ') + (-(MA * RA)) ⊗ₖ (τ' * RB) = 0 := by
      have hC := hComm.eq
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul] at hC
      have hNegK : (-(MA * RA)) ⊗ₖ (τ' * RB) = -((MA * RA) ⊗ₖ (τ' * RB)) := by
        ext p q; simp [Matrix.kroneckerMap_apply]
      rw [hNegK, ← sub_eq_add_neg, sub_eq_zero]
      exact hC
    have hIndB := (faithful_relClock_linIndep ctx' σ' τ' hσ' hτ' hDetσ' hDetτ' hω').2.1
    have hRAMA : RA * MA = 0 := (kronecker_linIndep_two_left hIndB hLinEq).1
    have hRA_unit : RAᴴ * RA = 1 := by
      simp only [RA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ctx'.LA 1) (ctx'.LA 1)ᴴ, (ctx'.hLA_unit 1).2, Matrix.one_mul,
        (ctx'.hLA_unit 0).1]
    have hMA0 : MA = 0 := by
      calc
        MA = (RAᴴ * RA) * MA := by rw [hRA_unit, Matrix.one_mul]
        _ = RAᴴ * (RA * MA) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hRAMA, Matrix.mul_zero]
    have h0 : orderProjMatter ctx' (localLiftA g) X' 0 = 0 := by
      rw [hM0Eq, hMA0, Matrix.zero_kronecker]
    rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
    · exact h0
    · rw [hNeg, h0, neg_zero]
  refine ⟨fun g hg c => hSiteA ctx σ τ hσ hτ hDetσ hDetτ hω X hX g hg c, fun h hh c => ?_⟩
  have hωSwap : ctx.swap.ω.matrix = τ ⊗ₖ σ := by
    change swapPathMatrix ctx.ω.matrix = _; rw [hω, swapPathMatrix_kronecker]
  have hXSwap : InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X :=
    (inQuantumShadowKernel_swap_iff ctx X).mpr hX
  have hhSwap : localLiftA h ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA h) ∈ ctx.G
    have hEq : swapWholeMatrix (localLiftA h) = localLiftB h := by
      ext ⟨⟨a₁, b₁⟩, k₁⟩ ⟨⟨a₂, b₂⟩, k₂⟩; simp [swapWholeMatrix, swapWholeEquiv]
    rwa [hEq]
  have hZeroSwap := hSiteA ctx.swap τ σ hτ hσ hDetτ hDetσ hωSwap X hXSwap h hhSwap c
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hEntry := congrFun (congrFun hZeroSwap (b₁, a₁)) (b₂, a₂)
  simp only [Matrix.zero_apply] at hEntry ⊢
  have hSwapOP : orderProjMatter ctx.swap (localLiftA h) X c (b₁, a₁) (b₂, a₂) =
      orderProjMatter ctx (localLiftB h) X c (a₁, b₁) (a₂, b₂) := by
    have hEq : localLiftA h = swapWholeMatrix (localLiftB h) := by
      ext ⟨⟨x₁, y₁⟩, k₁⟩ ⟨⟨x₂, y₂⟩, k₂⟩; simp [swapWholeMatrix, swapWholeEquiv]
    simp only [orderProjMatter, hEq]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hConj : swapWholeMatrix (localLiftB h) * (ctx.swap.ω.matrix ⊗ₖ X) *
        (swapWholeMatrix (localLiftB h))ᴴ =
        swapWholeMatrix (localLiftB h * (ctx.ω.matrix ⊗ₖ X) * (localLiftB h)ᴴ) := by
      change swapWholeMatrix (localLiftB h) * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) *
        (swapWholeMatrix (localLiftB h))ᴴ = _
      rw [swapWholeMatrix_kronecker, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul,
        ← swapWholeMatrix_mul]
    rw [hConj]; rfl
  rwa [hSwapOP] at hEntry

/-- Shared-basis bus-monomial terminal predicate across arbitrary finite nonempty `B`. -/
def IsSharedBasisBusMonomialT (ctx : QuantumContext B) : Prop :=
  ∃ (U : BusMat B) (π : Label B ≃ Label B) (V W : Label B → QMat),
    (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
    ctx.T = ((1 : Matter) ⊗ₖ U) *
      (∑ k : Label B, (V k ⊗ₖ W k) ⊗ₖ Matrix.single (π k) k (1 : ℂ)) *
      ((1 : Matter) ⊗ₖ Uᴴ)

/-- **Theorem 4A (`bus_monomial_product_ppt`):**
Every shared-basis bus-monomial terminal on product matter `ω = σ ⊗ₖ τ` produces an exact
convex combination of product states (hence exact PPT!) for EVERY PSD bus state `ρ ⪰ 0`. -/
theorem bus_monomial_product_ppt (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) (hBM : IsSharedBasisBusMonomialT ctx)
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  rcases hBM with ⟨U, π, V, W, ⟨hU1, hU2⟩, hT⟩
  let M0 : Gate B := ∑ k : Label B, (V k ⊗ₖ W k) ⊗ₖ Matrix.single (π k) k (1 : ℂ)
  let ρ' : BusMat B := Uᴴ * ρ * U
  have hρ' : ρ'.PosSemidef := by
    simpa [ρ', Matrix.conjTranspose_conjTranspose] using hρ.conjTranspose_mul_mul_same U
  have hPtrEq : terminalMatter ctx ρ =
      ∑ k : Label B, (ρ' k k) • ((V k * σ * (V k)ᴴ) ⊗ₖ (W k * τ * (W k)ᴴ)) := by
    have hMatEq : ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ =
        ((1 : Matter) ⊗ₖ U) * (M0 * ((σ ⊗ₖ τ) ⊗ₖ ρ') * M0ᴴ) * ((1 : Matter) ⊗ₖ Uᴴ) := by
      rw [hT, hω]
      simp only [M0, ρ', Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have hMid : ((1 : Matter) ⊗ₖ Uᴴ) * ((σ ⊗ₖ τ) ⊗ₖ ρ) * ((1 : Matter) ⊗ₖ U) =
          (σ ⊗ₖ τ) ⊗ₖ (Uᴴ * ρ * U) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      calc
        ((1 : Matter) ⊗ₖ U) * (M0 * (((1 : Matter) ⊗ₖ Uᴴ) * (((σ ⊗ₖ τ) ⊗ₖ ρ) *
            (((1 : Matter) ⊗ₖ U) * (M0ᴴ * ((1 : Matter) ⊗ₖ Uᴴ))))))
            = ((1 : Matter) ⊗ₖ U) * (M0 * ((((1 : Matter) ⊗ₖ Uᴴ) * ((σ ⊗ₖ τ) ⊗ₖ ρ) *
                ((1 : Matter) ⊗ₖ U)) * (M0ᴴ * ((1 : Matter) ⊗ₖ Uᴴ)))) := by
                  simp only [Matrix.mul_assoc]
        _ = ((1 : Matter) ⊗ₖ U) * (M0 * (((σ ⊗ₖ τ) ⊗ₖ (Uᴴ * ρ * U)) * (M0ᴴ * ((1 : Matter) ⊗ₖ Uᴴ)))) := by
              rw [hMid]
        _ = ((1 : Matter) ⊗ₖ U) * (M0 * ((σ ⊗ₖ τ) ⊗ₖ (Uᴴ * ρ * U)) * M0ᴴ) * ((1 : Matter) ⊗ₖ Uᴴ) := by
              simp only [Matrix.mul_assoc]
    have hPtrConj (A : Gate B) :
        partialTraceRight (((1 : Matter) ⊗ₖ U) * A * ((1 : Matter) ⊗ₖ Uᴴ)) =
          partialTraceRight A := by
      ext p q
      simp only [partialTraceRight]
      let Apq : BusMat B := fun i j => A (p, i) (q, j)
      have hLHS : ∑ j : Label B, (((1 : Matter) ⊗ₖ U) * A * ((1 : Matter) ⊗ₖ Uᴴ)) (p, j) (q, j) =
          (U * Apq * Uᴴ).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Apq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
          · simp
          · intro r _ hrp; refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hrp]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro r _ hrq; refine Finset.sum_eq_zero fun k _ => by simp [hrq]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hLHS, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
      rfl
    unfold terminalMatter
    rw [hMatEq, hPtrConj]
    have hM0_apply (p1 p2 : Path) (i1 i2 : Label B) :
        M0 (p1, i1) (p2, i2) = if i1 = π i2 then (V i2 ⊗ₖ W i2) p1 p2 else 0 := by
      simp only [M0, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i2]
      · by_cases h : i1 = π i2 <;> simp [h, eq_comm]
      · intro k _ hki; simp [hki]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    ext p q
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      ∑ j : Label B, (M0 * ((σ ⊗ₖ τ) ⊗ₖ ρ') * M0ᴴ) (p, j) (q, j)
          = ∑ k : Label B, (M0 * ((σ ⊗ₖ τ) ⊗ₖ ρ') * M0ᴴ) (p, π k) (q, π k) :=
            (π.sum_comp (fun j => (M0 * ((σ ⊗ₖ τ) ⊗ₖ ρ') * M0ᴴ) (p, j) (q, j))).symm
      _ = ∑ k : Label B, ρ' k k * ((V k * σ * (V k)ᴴ) ⊗ₖ (W k * τ * (W k)ᴴ)) p q := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
              hM0_apply]
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type]
            have hCollapse1 :
                (∑ r : Path, ∑ j2 : Label B,
                  (∑ s : Path, ∑ j1 : Label B,
                    (if π k = π j1 then (V j1 ⊗ₖ W j1) p s else 0) * ((σ ⊗ₖ τ) s r * ρ' j1 j2)) *
                    star (if π k = π j2 then (V j2 ⊗ₖ W j2) q r else 0)) =
                ∑ r : Path,
                  (∑ s : Path, (V k ⊗ₖ W k) p s * ((σ ⊗ₖ τ) s r * ρ' k k)) *
                    star ((V k ⊗ₖ W k) q r) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_eq_single k]
              · simp only [↓reduceIte]
                congr 1
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.sum_eq_single k]
                · simp
                · intro j1 _ hj1; have hne : π k ≠ π j1 := fun e => hj1 (π.injective e).symm; simp [hne]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro j2 _ hj2; have hne : π k ≠ π j2 := fun e => hj2 (π.injective e).symm; simp [hne]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            rw [hCollapse1]
            have hMatProd :
                ((V k * σ * (V k)ᴴ) ⊗ₖ (W k * τ * (W k)ᴴ)) p q =
                  ((V k ⊗ₖ W k) * (σ ⊗ₖ τ) * (V k ⊗ₖ W k)ᴴ) p q := by
              rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
                ← Matrix.mul_kronecker_mul]
            rw [hMatProd]
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => by ring
  have hPTEq : terminalPT ctx ρ =
      ∑ k : Label B, (ρ' k k) • ((V k * σ * (V k)ᴴ) ⊗ₖ (W k * τ * (W k)ᴴ)ᵀ) := by
    unfold terminalPT
    rw [hPtrEq]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  rw [hPTEq]
  refine Matrix.posSemidef_sum Finset.univ fun k _ => ?_
  have hDiagNonneg : 0 ≤ ρ' k k := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ').2 (Pi.single k 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hA : (V k * σ * (V k)ᴴ).PosSemidef := hσ.mul_mul_conjTranspose_same (V k)
  have hB : ((W k * τ * (W k)ᴴ)ᵀ).PosSemidef := (hτ.mul_mul_conjTranspose_same (W k)).transpose
  exact (hA.kronecker hB).smul hDiagNonneg

/-- **Theorem 4B (`r1_1c_bus_monomial_not_gie`):**
Any headline `.quantum` model whose terminal is shared-basis bus-monomial on product matter
`ω = σ ⊗ₖ τ` fails the GIE threshold at literal `(1 / 100, 1 / 1000)`. -/
theorem bus_monomial_not_gie (m : ConcreteSemantics.Model)
    {rest : ℕ} (e : Fin m.core.mediatorSize ≃ Label (Fin rest))
    [Nonempty (Fin rest)] (ctx : QuantumContext (Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx (m.point.mediator.reindex e).matrix)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) (hBM : IsSharedBasisBusMonomialT ctx) :
    ¬ ConcreteSemantics.thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt m
  change (Classification.partialTranspose (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef
  rw [hOut]
  exact bus_monomial_product_ppt ctx σ τ hσ hτ hω hBM
    (m.point.mediator.reindex e).matrix (m.point.mediator.reindex e).positive

end UniversalLaws

/-! ## Section 3: Exact `ℚ(i)` Abstract `⟨T, D⟩` Strongly-NPT Countermodel `M_1C_BELL_C1_INF_Q` -/

section CountermodelConstruction

private abbrev L3 := Label (Fin 3)
private abbrev B3 := BusMat (Fin 3)
private abbrev G3 := Gate (Fin 3)

private def pauliZ : QMat := Matrix.of ![![1, 0], ![0, -1]]
private def pauliX : QMat := Matrix.of ![![0, 1], ![1, 0]]

private def c1cSigma : QMat := Matrix.of ![![(4 / 5 : ℂ), 0], ![0, (1 / 5 : ℂ)]]
private def c1cTau : QMat := Matrix.of ![![(4 / 5 : ℂ), 0], ![0, (1 / 5 : ℂ)]]
private def c1cCounterOmegaMat : Matter := c1cSigma ⊗ₖ c1cTau

private def bellVec (k : Fin 4) : Path → ℂ := fun ⟨a, b⟩ =>
  match k with
  | 0 => if a = b then 1 else 0
  | 1 => if a = 0 ∧ b = 0 then 1 else if a = 1 ∧ b = 1 then -1 else 0
  | 2 => if a ≠ b then 1 else 0
  | 3 => if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

private def bellProj (k : Fin 4) : Matter :=
  ((1 / 2 : ℂ)) • Matrix.vecMulVec (bellVec k) (star (bellVec k))

private def bellBlockGate (U1 U2 U3 U4 : B3) : G3 :=
  bellProj 0 ⊗ₖ U1 + bellProj 1 ⊗ₖ U2 + bellProj 2 ⊗ₖ U3 + bellProj 3 ⊗ₖ U4

private lemma bellProj_herm (k : Fin 4) : (bellProj k)ᴴ = bellProj k := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases k <;> fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [bellProj, bellVec, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]

private lemma bellProj_mul (j k : Fin 4) :
    bellProj j * bellProj k = if j = k then bellProj j else 0 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases j <;> fin_cases k <;> fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [bellProj, bellVec, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.vecMulVec_apply] <;> norm_num

private lemma bellProj_sum_one :
    bellProj 0 + bellProj 1 + bellProj 2 + bellProj 3 = (1 : Matter) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [bellProj, bellVec, Matrix.vecMulVec_apply] <;> norm_num

private lemma bellBlockGate_one : bellBlockGate 1 1 1 1 = (1 : G3) := by
  unfold bellBlockGate
  rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker,
    bellProj_sum_one, Matrix.one_kronecker_one]

private lemma bellBlockGate_conjTranspose (U1 U2 U3 U4 : B3) :
    (bellBlockGate U1 U2 U3 U4)ᴴ = bellBlockGate U1ᴴ U2ᴴ U3ᴴ U4ᴴ := by
  simp only [bellBlockGate, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, bellProj_herm]

private lemma bellBlockGate_mul (U1 U2 U3 U4 V1 V2 V3 V4 : B3) :
    bellBlockGate U1 U2 U3 U4 * bellBlockGate V1 V2 V3 V4 =
      bellBlockGate (U1 * V1) (U2 * V2) (U3 * V3) (U4 * V4) := by
  simp only [bellBlockGate, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    bellProj_mul, ↓reduceIte]
  simp only [show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 0 by decide,
    show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
    ↓reduceIte, Matrix.zero_kronecker, add_zero, zero_add]

private def in01 (x : L3) : Bool := x.1 == 0 && (x.2 == 0 || x.2 == 1)

private def c1cR01 : B3 := fun i j =>
  if i = (0, 0) ∧ j = (0, 0) then (7 / 25 : ℂ) * Complex.I
  else if i = (0, 0) ∧ j = (0, 1) then (24 / 25 : ℂ) * Complex.I
  else if i = (0, 1) ∧ j = (0, 0) then (24 / 25 : ℂ) * Complex.I
  else if i = (0, 1) ∧ j = (0, 1) then (-7 / 25 : ℂ) * Complex.I
  else if i = j then 1 else 0

private def swap25Equiv : L3 ≃ L3 where
  toFun x := if x = (0, 2) then (1, 2) else if x = (1, 2) then (0, 2) else x
  invFun x := if x = (0, 2) then (1, 2) else if x = (1, 2) then (0, 2) else x
  left_inv x := by rcases x with ⟨q, b⟩; fin_cases q <;> fin_cases b <;> rfl
  right_inv x := by rcases x with ⟨q, b⟩; fin_cases q <;> fin_cases b <;> rfl

private def psiCycleEquiv : L3 ≃ L3 where
  toFun x := if x = (0, 0) then (0, 2) else if x = (0, 2) then (1, 2)
    else if x = (1, 2) then (0, 0) else x
  invFun x := if x = (0, 2) then (0, 0) else if x = (1, 2) then (0, 2)
    else if x = (0, 0) then (1, 2) else x
  left_inv x := by rcases x with ⟨q, b⟩; fin_cases q <;> fin_cases b <;> rfl
  right_inv x := by rcases x with ⟨q, b⟩; fin_cases q <;> fin_cases b <;> rfl

private def permMat (π : L3 ≃ L3) : B3 := fun i j => if i = π j then 1 else 0

private def c1cSwap25 : B3 := permMat swap25Equiv
private def c1cUbm : B3 := fun i j =>
  if i = (0, 0) ∧ j = (0, 0) then (7 / 25 : ℂ) * Complex.I
  else if i = (0, 0) ∧ j = (0, 1) then (24 / 25 : ℂ) * Complex.I
  else if i = (0, 1) ∧ j = (0, 0) then (24 / 25 : ℂ) * Complex.I
  else if i = (0, 1) ∧ j = (0, 1) then (-7 / 25 : ℂ) * Complex.I
  else if i = swap25Equiv j then 1 else 0
private def c1cUpsi : B3 := permMat psiCycleEquiv

private lemma c1cUbm_eq_mul : c1cUbm = c1cSwap25 * c1cR01 := by
  ext ⟨q1, b1⟩ ⟨q2, b2⟩
  fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
    simp [c1cUbm, c1cSwap25, c1cR01, permMat, swap25Equiv, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]

private def c1cCounterT : G3 := bellBlockGate c1cSwap25 c1cUbm c1cUpsi c1cUpsi
private def c1cCounterH : B3 := matUnit (0, 0) (0, 1) + matUnit (0, 1) (0, 0)
private def c1cCounterF : L3 → ℂ := fun x =>
  if x = (0, 0) ∨ x = (0, 1) ∨ x = (1, 2) then 1 else -1
private def c1cZord : B3 := Matrix.diagonal fun x : L3 => if x.1 = 0 then (1 : ℂ) else -1

private lemma c1cR01_props :
    c1cR01ᴴ * c1cR01 = 1 ∧ c1cR01 * c1cR01ᴴ = 1 ∧
    (∀ i j, in01 i = true → in01 j = true → c1cR01ᴴ i j = -c1cR01 i j) ∧
    (∀ i j, in01 i = true → in01 j = true → (c1cR01 * c1cR01) i j = if i = j then -1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1cR01, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three, map_div₀, map_mul, map_ofNat,
        Complex.conj_I] <;> ring_nf <;> simp [Complex.I_sq]
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1cR01, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three, map_div₀, map_mul, map_ofNat,
        Complex.conj_I] <;> ring_nf <;> simp [Complex.I_sq]
  · intro ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [in01, c1cR01, Matrix.conjTranspose_apply] at h1 h2 ⊢
  · intro ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [in01, c1cR01, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three] at h1 h2 ⊢ <;> ring_nf <;> simp [Complex.I_sq]

private def IsPhiPair (U1 U2 : B3) : Prop :=
  (U1ᴴ * U1 = 1 ∧ U1 * U1ᴴ = 1) ∧
  (U2ᴴ * U2 = 1 ∧ U2 * U2ᴴ = 1) ∧
  (∀ i j, in01 i ≠ in01 j → U1 i j = 0 ∧ U2 i j = 0) ∧
  (∃ s1 : ℂ, (s1 = 1 ∨ s1 = -1) ∧
    ∀ i j, in01 i = true → in01 j = true → U1 i j = if i = j then s1 else 0) ∧
  ((∃ s2 : ℂ, (s2 = 1 ∨ s2 = -1) ∧
      ∀ i j, in01 i = true → in01 j = true → U2 i j = if i = j then s2 else 0) ∨
   (∃ s2 : ℂ, (s2 = 1 ∨ s2 = -1) ∧
      ∀ i j, in01 i = true → in01 j = true → U2 i j = s2 * c1cR01 i j)) ∧
  (∃ (π : L3 ≃ L3) (d1 d2 : L3 → ℂ),
    (∀ i, in01 i = false → in01 (π i) = false) ∧
    (∀ i, d1 i * star (d1 i) = 1) ∧
    (∀ i, d2 i * star (d2 i) = 1) ∧
    (∀ i j, in01 i = false → in01 j = false → U1 i j = if i = π j then d1 j else 0) ∧
    (∀ i j, in01 i = false → in01 j = false → U2 i j = if i = π j then d2 j else 0))

private def IsPsiPair (U3 U4 : B3) : Prop :=
  ∃ (σ : L3 ≃ L3) (d3 d4 : L3 → ℂ),
    (∀ i, d3 i * star (d3 i) = 1) ∧
    (∀ i, d4 i * star (d4 i) = 1) ∧
    (∀ i j, U3 i j = if i = σ j then d3 j else 0) ∧
    (∀ i j, U4 i j = if i = σ j then d4 j else 0)

/-- The closed Bell-block unitary subgroup `Cell1C_BellGroup ⊇ ⟨T, Tᴴ, D⟩`. -/
def Cell1C_BellGroup : Set G3 :=
  {W | ∃ U1 U2 U3 U4 : B3,
    IsPhiPair U1 U2 ∧ IsPsiPair U3 U4 ∧ W = bellBlockGate U1 U2 U3 U4}

private lemma monomial_unitary (σ : L3 ≃ L3) (d : L3 → ℂ) (hd : ∀ i, d i * star (d i) = 1)
    (U : B3) (hU : ∀ i j, U i j = if i = σ j then d j else 0) :
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hU]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; rw [mul_comm]; exact hd i
      · have hne : σ i ≠ σ j := fun h => hij (σ.injective h); simp [hij, hne]
    · intro k _ hk; simp [hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hU]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j
      · subst hij; simp only [Equiv.apply_symm_apply, ↓reduceIte]; exact hd (σ.symm i)
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      have hne : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply]); simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma isPsiPair_unitary {U3 U4 : B3} (h : IsPsiPair U3 U4) :
    (U3ᴴ * U3 = 1 ∧ U3 * U3ᴴ = 1) ∧ (U4ᴴ * U4 = 1 ∧ U4 * U4ᴴ = 1) := by
  rcases h with ⟨σ, d3, d4, hd3, hd4, h3, h4⟩
  exact ⟨monomial_unitary σ d3 hd3 U3 h3, monomial_unitary σ d4 hd4 U4 h4⟩

private lemma isPsiPair_one : IsPsiPair 1 1 :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => 1, fun _ => by simp, fun _ => by simp,
    fun i j => by simp [Matrix.one_apply], fun i j => by simp [Matrix.one_apply]⟩

private lemma isPsiPair_mul {U3 U4 V3 V4 : B3} (hU : IsPsiPair U3 U4) (hV : IsPsiPair V3 V4) :
    IsPsiPair (U3 * V3) (U4 * V4) := by
  rcases hU with ⟨σ₁, d3, d4, hd3, hd4, hU3, hU4⟩
  rcases hV with ⟨σ₂, e3, e4, he3, he4, hV3, hV4⟩
  refine ⟨σ₂.trans σ₁, fun j => d3 (σ₂ j) * e3 j, fun j => d4 (σ₂ j) * e4 j, ?_, ?_, ?_, ?_⟩
  · intro j; dsimp only; rw [star_mul]; calc
      d3 (σ₂ j) * e3 j * (star (e3 j) * star (d3 (σ₂ j)))
          = (d3 (σ₂ j) * star (d3 (σ₂ j))) * (e3 j * star (e3 j)) := by ring
      _ = 1 := by rw [hd3, he3, mul_one]
  · intro j; dsimp only; rw [star_mul]; calc
      d4 (σ₂ j) * e4 j * (star (e4 j) * star (d4 (σ₂ j)))
          = (d4 (σ₂ j) * star (d4 (σ₂ j))) * (e4 j * star (e4 j)) := by ring
      _ = 1 := by rw [hd4, he4, mul_one]
  · intro i j
    simp only [Matrix.mul_apply, hU3, hV3, Equiv.trans_apply]
    rw [Finset.sum_eq_single (σ₂ j)]
    · by_cases h : i = σ₁ (σ₂ j) <;> simp [h]
    · intro k _ hk; simp [hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro i j
    simp only [Matrix.mul_apply, hU4, hV4, Equiv.trans_apply]
    rw [Finset.sum_eq_single (σ₂ j)]
    · by_cases h : i = σ₁ (σ₂ j) <;> simp [h]
    · intro k _ hk; simp [hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma isPsiPair_adj {U3 U4 : B3} (hU : IsPsiPair U3 U4) :
    IsPsiPair U3ᴴ U4ᴴ := by
  rcases hU with ⟨σ, d3, d4, hd3, hd4, hU3, hU4⟩
  refine ⟨σ.symm, fun j => star (d3 (σ.symm j)), fun j => star (d4 (σ.symm j)), ?_, ?_, ?_, ?_⟩
  · intro j; rw [star_star, mul_comm]; exact hd3 _
  · intro j; rw [star_star, mul_comm]; exact hd4 _
  · intro i j
    simp only [Matrix.conjTranspose_apply, hU3]
    by_cases h : i = σ.symm j
    · subst h; simp
    · have hne : j ≠ σ i := fun heq => h (by rw [heq, Equiv.symm_apply_apply]); simp [h, hne]
  · intro i j
    simp only [Matrix.conjTranspose_apply, hU4]
    by_cases h : i = σ.symm j
    · subst h; simp
    · have hne : j ≠ σ i := fun heq => h (by rw [heq, Equiv.symm_apply_apply]); simp [h, hne]

private lemma isPhiPair_one : IsPhiPair 1 1 := by
  refine ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ?_, ?_, Or.inl ?_, ?_⟩
  · intro i j hne; have hij : i ≠ j := fun h => hne (h ▸ rfl); simp [hij]
  · exact ⟨1, Or.inl rfl, fun i j _ _ => by simp [Matrix.one_apply]⟩
  · exact ⟨1, Or.inl rfl, fun i j _ _ => by simp [Matrix.one_apply]⟩
  · exact ⟨Equiv.refl _, fun _ => 1, fun _ => 1, fun _ h => h, fun _ => by simp, fun _ => by simp,
      fun i j _ _ => by simp [Matrix.one_apply], fun i j _ _ => by simp [Matrix.one_apply]⟩

private lemma mul_unitary_pair {U V : B3}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) :
    (U * V)ᴴ * (U * V) = 1 ∧ (U * V) * (U * V)ᴴ = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U V, hU.1,
      Matrix.one_mul, hV.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ Uᴴ, hV.2,
      Matrix.one_mul, hU.2]

private lemma sign_mul_sign {a b : ℂ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private lemma neg_sign {a : ℂ} (ha : a = 1 ∨ a = -1) : -a = 1 ∨ -a = -1 := by
  rcases ha with rfl | rfl <;> norm_num

private lemma isPhiPair_mul {U1 U2 V1 V2 : B3} (hU : IsPhiPair U1 U2) (hV : IsPhiPair V1 V2) :
    IsPhiPair (U1 * V1) (U2 * V2) := by
  rcases hU with ⟨hU1u, hU2u, hUblk, ⟨s1, hs1, hU1_01⟩, hU2_01, ⟨π₁, d1, d2, hπ₁, hd1, hd2, hU1_off, hU2_off⟩⟩
  rcases hV with ⟨hV1u, hV2u, hVblk, ⟨t1, ht1, hV1_01⟩, hV2_01, ⟨π₂, e1, e2, hπ₂, he1, he2, hV1_off, hV2_off⟩⟩
  refine ⟨mul_unitary_pair hU1u hV1u, mul_unitary_pair hU2u hV2u, ?_, ?_, ?_, ?_⟩
  · intro i j hne
    refine ⟨?_, ?_⟩
    · simp only [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : in01 i = in01 k
      · rw [(hVblk k j (hik ▸ hne)).1, mul_zero]
      · rw [(hUblk i k hik).1, zero_mul]
    · simp only [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : in01 i = in01 k
      · rw [(hVblk k j (hik ▸ hne)).2, mul_zero]
      · rw [(hUblk i k hik).2, zero_mul]
  · refine ⟨s1 * t1, sign_mul_sign hs1 ht1, fun i j hi hj => ?_⟩
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · rw [hU1_01 i j hi hj, hV1_01 j j hj hj]; simp
    · intro k _ hkj
      by_cases hk : in01 k = true
      · rw [hV1_01 k j hk hj, if_neg hkj, mul_zero]
      · rw [(hVblk k j (by rw [Bool.not_eq_true] at hk; simp [hk, hj])).1, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rcases hU2_01 with ⟨s2, hs2, hU2s⟩ | ⟨s2, hs2, hU2r⟩ <;>
    rcases hV2_01 with ⟨t2, ht2, hV2s⟩ | ⟨t2, ht2, hV2r⟩
    · left
      refine ⟨s2 * t2, sign_mul_sign hs2 ht2, fun i j hi hj => ?_⟩
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single j]
      · rw [hU2s i j hi hj, hV2s j j hj hj]; simp
      · intro k _ hkj
        by_cases hk : in01 k = true
        · rw [hV2s k j hk hj, if_neg hkj, mul_zero]
        · rw [(hVblk k j (by rw [Bool.not_eq_true] at hk; simp [hk, hj])).2, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · right
      refine ⟨s2 * t2, sign_mul_sign hs2 ht2, fun i j hi hj => ?_⟩
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single i]
      · rw [hU2s i i hi hi, hV2r i j hi hj]; simp [mul_assoc]
      · intro k _ hki
        by_cases hk : in01 k = true
        · rw [hU2s i k hi hk, if_neg (Ne.symm hki), zero_mul]
        · rw [(hUblk i k (by rw [Bool.not_eq_true] at hk; simp [hi, hk])).2, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · right
      refine ⟨s2 * t2, sign_mul_sign hs2 ht2, fun i j hi hj => ?_⟩
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single j]
      · rw [hU2r i j hi hj, hV2s j j hj hj]; simp; ring
      · intro k _ hkj
        by_cases hk : in01 k = true
        · rw [hV2s k j hk hj, if_neg hkj, mul_zero]
        · rw [(hVblk k j (by rw [Bool.not_eq_true] at hk; simp [hk, hj])).2, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · left
      refine ⟨-(s2 * t2), neg_sign (sign_mul_sign hs2 ht2), fun i j hi hj => ?_⟩
      have hSq := c1cR01_props.2.2.2 i j hi hj
      have hSum : (U2 * V2) i j = (s2 * t2) * (c1cR01 * c1cR01) i j := by
        simp only [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : in01 k = true
        · rw [hU2r i k hi hk, hV2r k j hk hj]; ring
        · have hkf : in01 k = false := Bool.eq_false_iff.mpr hk
          rw [(hUblk i k (by simp [hi, hkf])).2, zero_mul]
          have hR0 : c1cR01 i k = 0 := by
            rcases i with ⟨qi, bi⟩; rcases k with ⟨qk, bk⟩
            fin_cases qi <;> fin_cases bi <;> fin_cases qk <;> fin_cases bk <;>
              simp [in01, c1cR01] at hi hkf ⊢
          rw [hR0, zero_mul, mul_zero]
      rw [hSum, hSq]; by_cases hij : i = j <;> simp [hij]
  · refine ⟨π₂.trans π₁, fun j => d1 (π₂ j) * e1 j, fun j => d2 (π₂ j) * e2 j,
      fun i hi => hπ₁ _ (hπ₂ i hi), ?_, ?_, ?_, ?_⟩
    · intro j; dsimp only; rw [star_mul]; calc
        d1 (π₂ j) * e1 j * (star (e1 j) * star (d1 (π₂ j)))
            = (d1 (π₂ j) * star (d1 (π₂ j))) * (e1 j * star (e1 j)) := by ring
        _ = 1 := by rw [hd1, he1, mul_one]
    · intro j; dsimp only; rw [star_mul]; calc
        d2 (π₂ j) * e2 j * (star (e2 j) * star (d2 (π₂ j)))
            = (d2 (π₂ j) * star (d2 (π₂ j))) * (e2 j * star (e2 j)) := by ring
        _ = 1 := by rw [hd2, he2, mul_one]
    · intro i j hi hj
      simp only [Matrix.mul_apply, Equiv.trans_apply]
      rw [Finset.sum_eq_single (π₂ j)]
      · rw [hU1_off i (π₂ j) hi (hπ₂ j hj), hV1_off (π₂ j) j (hπ₂ j hj) hj]
        by_cases h : i = π₁ (π₂ j) <;> simp [h]
      · intro k _ hk
        by_cases hkf : in01 k = false
        · rw [hV1_off k j hkf hj, if_neg hk, mul_zero]
        · rw [(hVblk k j (by simp [Bool.eq_true_of_not_eq_false hkf, hj])).1, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro i j hi hj
      simp only [Matrix.mul_apply, Equiv.trans_apply]
      rw [Finset.sum_eq_single (π₂ j)]
      · rw [hU2_off i (π₂ j) hi (hπ₂ j hj), hV2_off (π₂ j) j (hπ₂ j hj) hj]
        by_cases h : i = π₁ (π₂ j) <;> simp [h]
      · intro k _ hk
        by_cases hkf : in01 k = false
        · rw [hV2_off k j hkf hj, if_neg hk, mul_zero]
        · rw [(hVblk k j (by simp [Bool.eq_true_of_not_eq_false hkf, hj])).2, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma isPhiPair_adj {U1 U2 : B3} (hU : IsPhiPair U1 U2) :
    IsPhiPair U1ᴴ U2ᴴ := by
  rcases hU with ⟨hU1u, hU2u, hUblk, ⟨s1, hs1, hU1_01⟩, hU2_01, ⟨π, d1, d2, hπ, hd1, hd2, hU1_off, hU2_off⟩⟩
  have hStarSign : ∀ s : ℂ, (s = 1 ∨ s = -1) → star s = s := fun s hs => by
    rcases hs with rfl | rfl <;> simp
  have hπSymm : ∀ i, in01 i = false → in01 (π.symm i) = false := by
    have hBij : Finset.image π (Finset.univ.filter fun x => in01 x = false) =
        Finset.univ.filter fun x => in01 x = false := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ x (Finset.mem_filter.mp hx).2⟩
      · rw [Finset.card_image_of_injective _ π.injective]
    intro i hi
    have hiMem : i ∈ Finset.image π (Finset.univ.filter fun x => in01 x = false) := by
      rw [hBij]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rcases Finset.mem_image.mp hiMem with ⟨x, hx, hxi⟩
    rw [show π.symm i = x by rw [← hxi, Equiv.symm_apply_apply]]
    exact (Finset.mem_filter.mp hx).2
  refine ⟨⟨by simpa using hU1u.2, by simpa using hU1u.1⟩,
    ⟨by simpa using hU2u.2, by simpa using hU2u.1⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hne; simp only [Matrix.conjTranspose_apply]
    have hji := hUblk j i (Ne.symm hne); exact ⟨by rw [hji.1, star_zero], by rw [hji.2, star_zero]⟩
  · refine ⟨s1, hs1, fun i j hi hj => ?_⟩
    simp only [Matrix.conjTranspose_apply, hU1_01 j i hj hi]
    by_cases hij : i = j
    · subst hij; simp [hStarSign s1 hs1]
    · simp [hij, Ne.symm hij]
  · rcases hU2_01 with ⟨s2, hs2, hU2s⟩ | ⟨s2, hs2, hU2r⟩
    · left
      refine ⟨s2, hs2, fun i j hi hj => ?_⟩
      simp only [Matrix.conjTranspose_apply, hU2s j i hj hi]
      by_cases hij : i = j
      · subst hij; simp [hStarSign s2 hs2]
      · simp [hij, Ne.symm hij]
    · right
      refine ⟨-s2, neg_sign hs2, fun i j hi hj => ?_⟩
      have hAdjR := c1cR01_props.2.2.1 i j hi hj
      simp only [Matrix.conjTranspose_apply] at hAdjR ⊢
      rw [hU2r j i hj hi, star_mul', hStarSign s2 hs2, hAdjR]; ring
  · refine ⟨π.symm, fun j => star (d1 (π.symm j)), fun j => star (d2 (π.symm j)), hπSymm, ?_, ?_, ?_, ?_⟩
    · intro j; rw [star_star, mul_comm]; exact hd1 _
    · intro j; rw [star_star, mul_comm]; exact hd2 _
    · intro i j hi hj
      simp only [Matrix.conjTranspose_apply, hU1_off j i hj hi]
      by_cases h : i = π.symm j
      · subst h; simp
      · have hne : j ≠ π i := fun heq => h (by rw [heq, Equiv.symm_apply_apply]); simp [h, hne]
    · intro i j hi hj
      simp only [Matrix.conjTranspose_apply, hU2_off j i hj hi]
      by_cases h : i = π.symm j
      · subst h; simp
      · have hne : j ≠ π i := fun heq => h (by rw [heq, Equiv.symm_apply_apply]); simp [h, hne]

private lemma cell1C_bellGroup_unit : ∀ W ∈ Cell1C_BellGroup, Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  rintro W ⟨U1, U2, U3, U4, hPhi, hPsi, rfl⟩
  have hPsiU := isPsiPair_unitary hPsi
  refine ⟨?_, ?_⟩
  · rw [bellBlockGate_conjTranspose, bellBlockGate_mul, hPhi.1.1, hPhi.2.1.1, hPsiU.1.1, hPsiU.2.1,
      bellBlockGate_one]
  · rw [bellBlockGate_conjTranspose, bellBlockGate_mul, hPhi.1.2, hPhi.2.1.2, hPsiU.1.2, hPsiU.2.2,
      bellBlockGate_one]

private lemma cell1C_bellGroup_one : (1 : G3) ∈ Cell1C_BellGroup :=
  ⟨1, 1, 1, 1, isPhiPair_one, isPsiPair_one, bellBlockGate_one.symm⟩

private lemma cell1C_bellGroup_mul :
    ∀ W₁ ∈ Cell1C_BellGroup, ∀ W₂ ∈ Cell1C_BellGroup, W₁ * W₂ ∈ Cell1C_BellGroup := by
  rintro _ ⟨U1, U2, U3, U4, hPhi1, hPsi1, rfl⟩ _ ⟨V1, V2, V3, V4, hPhi2, hPsi2, rfl⟩
  exact ⟨U1 * V1, U2 * V2, U3 * V3, U4 * V4, isPhiPair_mul hPhi1 hPhi2, isPsiPair_mul hPsi1 hPsi2,
    bellBlockGate_mul U1 U2 U3 U4 V1 V2 V3 V4⟩

private lemma cell1C_bellGroup_adj :
    ∀ W ∈ Cell1C_BellGroup, Wᴴ ∈ Cell1C_BellGroup := by
  rintro _ ⟨U1, U2, U3, U4, hPhi, hPsi, rfl⟩
  exact ⟨U1ᴴ, U2ᴴ, U3ᴴ, U4ᴴ, isPhiPair_adj hPhi, isPsiPair_adj hPsi,
    bellBlockGate_conjTranspose U1 U2 U3 U4⟩

private def c1cLA : Qubit → QMat := fun c => if c = 0 then pauliZ else pauliX
private def c1cLB : Qubit → QMat := fun c => if c = 0 then pauliZ else pauliX

private lemma c1cD_eq_bellBlockGate :
    sharedTemporalOp (B := Fin 3) c1cLA c1cLB =
      bellBlockGate 1 c1cZord (-c1cZord) (-1) := by
  ext ⟨⟨a1, b1⟩, ⟨q1, k1⟩⟩ ⟨⟨a2, b2⟩, ⟨q2, k2⟩⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    fin_cases q1 <;> fin_cases q2 <;>
    by_cases hk : k1 = k2 <;>
    simp [sharedTemporalOp, c1cLA, c1cLB, pauliZ, pauliX, orderProj, bellBlockGate, bellProj,
      bellVec, c1cZord, Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      hk] <;> norm_num

private lemma cell1C_bellGroup_D_mem :
    sharedTemporalOp (B := Fin 3) c1cLA c1cLB ∈ Cell1C_BellGroup := by
  rw [c1cD_eq_bellBlockGate]
  refine ⟨1, c1cZord, -c1cZord, -1, ?_, ?_, rfl⟩
  · have hZunit : c1cZordᴴ * c1cZord = 1 ∧ c1cZord * c1cZordᴴ = 1 := by
      refine ⟨?_, ?_⟩ <;> ext ⟨q1, b1⟩ ⟨q2, b2⟩ <;>
        by_cases h : (q1, b1) = (q2, b2) <;>
        (try rcases Prod.mk.inj h with ⟨rfl, rfl⟩; fin_cases q1) <;>
        simp [c1cZord, Matrix.mul_diagonal, h]
    refine ⟨⟨by simp, by simp⟩, hZunit, ?_, ⟨1, Or.inl rfl, fun i j _ _ => by simp [Matrix.one_apply]⟩,
      Or.inl ⟨1, Or.inl rfl, ?_⟩, ?_⟩
    · intro i j hne; have hij : i ≠ j := fun h => hne (h ▸ rfl); simp [c1cZord, hij]
    · intro ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [in01, c1cZord] at h1 h2 ⊢
    · refine ⟨Equiv.refl _, fun _ => 1, fun x => if x.1 = 0 then (1 : ℂ) else -1, fun _ h => h,
        fun _ => by simp, fun x => by by_cases hx : x.1 = 0 <;> simp [hx],
        fun i j _ _ => by simp [Matrix.one_apply],
        fun i j _ _ => by by_cases hij : i = j <;> simp [c1cZord, hij]⟩
  · refine ⟨Equiv.refl _, fun x => if x.1 = 0 then (-1 : ℂ) else 1, fun _ => -1,
      fun x => by by_cases hx : x.1 = 0 <;> simp [hx], fun _ => by simp,
      fun i j => by
        by_cases hij : i = j
        · subst hij; by_cases hx : i.1 = 0 <;> simp [c1cZord, hx]
        · simp [c1cZord, hij],
      fun i j => by by_cases hij : i = j <;> simp [hij]⟩

private lemma cell1C_bellGroup_T_mem : c1cCounterT ∈ Cell1C_BellGroup := by
  refine ⟨c1cSwap25, c1cUbm, c1cUpsi, c1cUpsi, ?_, ?_, rfl⟩
  · have hSwU : c1cSwap25ᴴ * c1cSwap25 = 1 ∧ c1cSwap25 * c1cSwap25ᴴ = 1 :=
      monomial_unitary swap25Equiv (fun _ => 1) (fun _ => by simp) c1cSwap25 (fun _ _ => rfl)
    have hUbmU : c1cUbmᴴ * c1cUbm = 1 ∧ c1cUbm * c1cUbmᴴ = 1 := by
      rw [c1cUbm_eq_mul]; exact mul_unitary_pair hSwU ⟨c1cR01_props.1, c1cR01_props.2.1⟩
    refine ⟨hSwU, hUbmU, ?_, ⟨1, Or.inl rfl, ?_⟩, Or.inr ⟨1, Or.inl rfl, ?_⟩, ?_⟩
    · intro ⟨q1, b1⟩ ⟨q2, b2⟩ hne
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [in01, c1cSwap25, c1cUbm, permMat, swap25Equiv] at hne ⊢
    · intro ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [in01, c1cSwap25, permMat, swap25Equiv] at h1 h2 ⊢
    · intro ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [in01, c1cUbm, c1cR01] at h1 h2 ⊢
    · refine ⟨swap25Equiv, fun _ => 1, fun _ => 1, ?_, fun _ => by simp, fun _ => by simp,
        fun _ _ _ _ => rfl, ?_⟩
      · intro ⟨q, b⟩ h; fin_cases q <;> fin_cases b <;> simp [in01, swap25Equiv] at h ⊢
      · intro ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2
        fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
          simp [in01, c1cUbm, swap25Equiv] at h1 h2 ⊢
  · exact ⟨psiCycleEquiv, fun _ => 1, fun _ => 1, fun _ => by simp, fun _ => by simp,
      fun _ _ => rfl, fun _ _ => rfl⟩

private lemma bellBlockGate_partialTraceRight (U1 U2 U3 U4 X : B3) :
    partialTraceRight (bellBlockGate U1 U2 U3 U4 * (c1cCounterOmegaMat ⊗ₖ X) *
      (bellBlockGate U1 U2 U3 U4)ᴴ) =
      (U1 * X * U1ᴴ).trace • (bellProj 0 * c1cCounterOmegaMat * bellProj 0) +
      (U1 * X * U2ᴴ).trace • (bellProj 0 * c1cCounterOmegaMat * bellProj 1) +
      (U2 * X * U1ᴴ).trace • (bellProj 1 * c1cCounterOmegaMat * bellProj 0) +
      (U2 * X * U2ᴴ).trace • (bellProj 1 * c1cCounterOmegaMat * bellProj 1) +
      (U3 * X * U3ᴴ).trace • (bellProj 2 * c1cCounterOmegaMat * bellProj 2) +
      (U3 * X * U4ᴴ).trace • (bellProj 2 * c1cCounterOmegaMat * bellProj 3) +
      (U4 * X * U3ᴴ).trace • (bellProj 3 * c1cCounterOmegaMat * bellProj 2) +
      (U4 * X * U4ᴴ).trace • (bellProj 3 * c1cCounterOmegaMat * bellProj 3) := by
  have hCross0 : ∀ j k : Fin 4,
      ((j = 0 ∨ j = 1) ∧ (k = 2 ∨ k = 3)) ∨ ((j = 2 ∨ j = 3) ∧ (k = 0 ∨ k = 1)) →
      bellProj j * c1cCounterOmegaMat * bellProj k = 0 := by
    intro j k hjk
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases j <;> fin_cases k <;> simp at hjk <;>
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [bellProj, bellVec, c1cCounterOmegaMat, c1cSigma, c1cTau, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]
  have hPtrKron (M : Matter) (Y : B3) : partialTraceRight (M ⊗ₖ Y) = Y.trace • M := by
    ext p q
    simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.trace,
      Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hPtrAdd (A B : G3) : partialTraceRight (A + B) = partialTraceRight A + partialTraceRight B := by
    ext p q; simp [partialTraceRight, Finset.sum_add_distrib]
  rw [bellBlockGate_conjTranspose]
  simp only [bellBlockGate, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hPtrAdd,
    hPtrKron]
  simp only [hCross0 0 2 (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩),
    hCross0 0 3 (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩),
    hCross0 1 2 (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩),
    hCross0 1 3 (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩),
    hCross0 2 0 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩),
    hCross0 2 1 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩),
    hCross0 3 0 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩),
    hCross0 3 1 (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩),
    smul_zero, add_zero, zero_add]
  abel

private lemma bellBlockGate_compressedEffect (U1 U2 U3 U4 : B3) (k : L3) :
    compressedEffect c1cCounterOmegaMat (bellBlockGate U1 U2 U3 U4) k =
      (17 / 50 : ℂ) • (U1ᴴ * Matrix.single k k 1 * U1 + U2ᴴ * Matrix.single k k 1 * U2) +
      (4 / 25 : ℂ) • (U3ᴴ * Matrix.single k k 1 * U3 + U4ᴴ * Matrix.single k k 1 * U4) := by
  have hTrBell (j : Fin 4) : (c1cCounterOmegaMat * bellProj j).trace =
      if j = 0 ∨ j = 1 then (17 / 50 : ℂ) else (4 / 25 : ℂ) := by
    fin_cases j <;>
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, c1cCounterOmegaMat, c1cSigma, c1cTau,
        bellProj, bellVec, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
        Matrix.vecMulVec_apply] <;> norm_num
  have hOp : (bellBlockGate U1 U2 U3 U4)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k 1) *
      bellBlockGate U1 U2 U3 U4 =
      bellBlockGate (U1ᴴ * Matrix.single k k 1 * U1) (U2ᴴ * Matrix.single k k 1 * U2)
        (U3ᴴ * Matrix.single k k 1 * U3) (U4ᴴ * Matrix.single k k 1 * U4) := by
    rw [bellBlockGate_conjTranspose]
    have h1 : (1 : Matter) ⊗ₖ Matrix.single k k 1 =
        bellBlockGate (Matrix.single k k 1) (Matrix.single k k 1) (Matrix.single k k 1)
          (Matrix.single k k 1) := by
      unfold bellBlockGate
      rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker, bellProj_sum_one]
    rw [h1, bellBlockGate_mul, bellBlockGate_mul]
  ext i j
  simp only [compressedEffect, hOp]
  have hComp (M : Matter) (Y : B3) :
      (∑ p : Path, ∑ q : Path, c1cCounterOmegaMat p q * (M ⊗ₖ Y) (q, i) (p, j)) =
        (c1cCounterOmegaMat * M).trace * Y i j := by
    simp only [Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  simp only [bellBlockGate, Matrix.add_apply, mul_add, Finset.sum_add_distrib, hComp, hTrBell]
  simp only [Matrix.smul_apply, smul_eq_mul, ↓reduceIte, or_true, true_or,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, or_self]
  norm_num; ring

private lemma trace_eq_zero_of_symm01_ker {M X : B3}
    (hd : ∀ i, X i i = 0) (hH : (c1cCounterH * X).trace = 0)
    (hSymm : M (0, 0) (0, 1) = M (0, 1) (0, 0))
    (hZeroOther : ∀ i j, i ≠ j → ¬ ((i = (0, 0) ∧ j = (0, 1)) ∨ (i = (0, 1) ∧ j = (0, 0))) →
      M i j = 0) :
    (M * X).trace = 0 := by
  have hHX : X (0, 1) (0, 0) + X (0, 0) (0, 1) = 0 := by
    simpa [c1cCounterH, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three] using hH
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hSum :
      (∑ i : L3, ∑ j : L3, M i j * X j i) =
        M (0, 0) (0, 1) * X (0, 1) (0, 0) + M (0, 1) (0, 0) * X (0, 0) (0, 1) := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fintype.sum_prod_type]
    simp only [hd, mul_zero, add_zero, zero_add,
      hZeroOther (0, 0) (0, 2) (by decide) (by decide),
      hZeroOther (0, 0) (1, 0) (by decide) (by decide),
      hZeroOther (0, 0) (1, 1) (by decide) (by decide),
      hZeroOther (0, 0) (1, 2) (by decide) (by decide),
      hZeroOther (0, 1) (0, 2) (by decide) (by decide),
      hZeroOther (0, 1) (1, 0) (by decide) (by decide),
      hZeroOther (0, 1) (1, 1) (by decide) (by decide),
      hZeroOther (0, 1) (1, 2) (by decide) (by decide),
      hZeroOther (0, 2) (0, 0) (by decide) (by decide),
      hZeroOther (0, 2) (0, 1) (by decide) (by decide),
      hZeroOther (0, 2) (1, 0) (by decide) (by decide),
      hZeroOther (0, 2) (1, 1) (by decide) (by decide),
      hZeroOther (0, 2) (1, 2) (by decide) (by decide),
      hZeroOther (1, 0) (0, 0) (by decide) (by decide),
      hZeroOther (1, 0) (0, 1) (by decide) (by decide),
      hZeroOther (1, 0) (0, 2) (by decide) (by decide),
      hZeroOther (1, 0) (1, 1) (by decide) (by decide),
      hZeroOther (1, 0) (1, 2) (by decide) (by decide),
      hZeroOther (1, 1) (0, 0) (by decide) (by decide),
      hZeroOther (1, 1) (0, 1) (by decide) (by decide),
      hZeroOther (1, 1) (0, 2) (by decide) (by decide),
      hZeroOther (1, 1) (1, 0) (by decide) (by decide),
      hZeroOther (1, 1) (1, 2) (by decide) (by decide),
      hZeroOther (1, 2) (0, 0) (by decide) (by decide),
      hZeroOther (1, 2) (0, 1) (by decide) (by decide),
      hZeroOther (1, 2) (0, 2) (by decide) (by decide),
      hZeroOther (1, 2) (1, 0) (by decide) (by decide),
      hZeroOther (1, 2) (1, 1) (by decide) (by decide),
      zero_mul]
  rw [hSum, ← hSymm, ← mul_add, hHX, mul_zero]

private lemma trace_conjSingle_mul (A X : B3) (k : L3) :
    ((Aᴴ * Matrix.single k k (1 : ℂ) * A) * X).trace =
      ∑ i : L3, ∑ j : L3, star (A k i) * A k j * X j i := by
  have hEntry (i j : L3) : (Aᴴ * Matrix.single k k (1 : ℂ) * A) i j = star (A k i) * A k j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x _ hx
      have h0 : ∑ y : L3, star (A y i) * (if k = y ∧ k = x then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
      rw [h0, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hEntry]

/-- Exact literal Strict-B2 kernel characterization for `c1cCounterT` (rank `7 = 2|B|+1`). -/
private lemma c1cCounter_exact_ker_iff (X : B3) :
    InQuantumShadowKernel c1cCounterOmegaMat c1cCounterT X ↔
      (∀ i, X i i = 0) ∧ (c1cCounterH * X).trace = 0 := by
  have hD (k : L3) : (compressedEffect c1cCounterOmegaMat c1cCounterT k * X).trace =
      (17 / 50 : ℂ) * ((∑ i : L3, ∑ j : L3, star (c1cSwap25 k i) * c1cSwap25 k j * X j i) +
        (∑ i : L3, ∑ j : L3, star (c1cUbm k i) * c1cUbm k j * X j i)) +
      (8 / 25 : ℂ) * (∑ i : L3, ∑ j : L3, star (c1cUpsi k i) * c1cUpsi k j * X j i) := by
    rw [c1cCounterT, bellBlockGate_compressedEffect c1cSwap25 c1cUbm c1cUpsi c1cUpsi k]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      trace_conjSingle_mul]
    ring
  have hTr0 : (compressedEffect c1cCounterOmegaMat c1cCounterT (0, 0) * X).trace =
      (5729 / 15625 : ℂ) * X (0, 0) (0, 0) +
      (4896 / 15625 : ℂ) * X (0, 1) (0, 1) +
      (8 / 25 : ℂ) * X (1, 2) (1, 2) +
      (1428 / 15625 : ℂ) * (X (0, 1) (0, 0) + X (0, 0) (0, 1)) := by
    rw [hD (0, 0)]
    simp [c1cSwap25, c1cUbm, c1cUpsi, permMat, swap25Equiv, psiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      map_div₀, map_mul, map_ofNat, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring
  have hTr1 : (compressedEffect c1cCounterOmegaMat c1cCounterT (0, 1) * X).trace =
      (4896 / 15625 : ℂ) * X (0, 0) (0, 0) +
      (10729 / 15625 : ℂ) * X (0, 1) (0, 1) -
      (1428 / 15625 : ℂ) * (X (0, 1) (0, 0) + X (0, 0) (0, 1)) := by
    rw [hD (0, 1)]
    simp [c1cSwap25, c1cUbm, c1cUpsi, permMat, swap25Equiv, psiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      map_div₀, map_mul, map_ofNat, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring
  have hTr2 : (compressedEffect c1cCounterOmegaMat c1cCounterT (0, 2) * X).trace =
      (8 / 25 : ℂ) * X (0, 0) (0, 0) + (17 / 25 : ℂ) * X (1, 2) (1, 2) := by
    rw [hD (0, 2)]
    simp [c1cSwap25, c1cUbm, c1cUpsi, permMat, swap25Equiv, psiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
  have hTr3 : (compressedEffect c1cCounterOmegaMat c1cCounterT (1, 0) * X).trace = X (1, 0) (1, 0) := by
    rw [hD (1, 0)]
    simp [c1cSwap25, c1cUbm, c1cUpsi, permMat, swap25Equiv, psiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
  have hTr4 : (compressedEffect c1cCounterOmegaMat c1cCounterT (1, 1) * X).trace = X (1, 1) (1, 1) := by
    rw [hD (1, 1)]
    simp [c1cSwap25, c1cUbm, c1cUpsi, permMat, swap25Equiv, psiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
  have hTr5 : (compressedEffect c1cCounterOmegaMat c1cCounterT (1, 2) * X).trace = X (0, 2) (0, 2) := by
    rw [hD (1, 2)]
    simp [c1cSwap25, c1cUbm, c1cUpsi, permMat, swap25Equiv, psiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
  have hOrd0 : (orderProj (B := Fin 3) 0 * X).trace =
      X (0, 0) (0, 0) + X (0, 1) (0, 1) + X (0, 2) (0, 2) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  have hOrd1 : (orderProj (B := Fin 3) 1 * X).trace =
      X (1, 0) (1, 0) + X (1, 1) (1, 1) + X (1, 2) (1, 2) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  have hHX : (c1cCounterH * X).trace = X (0, 1) (0, 0) + X (0, 0) (0, 1) := by
    simp [c1cCounterH, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  constructor
  · rintro ⟨hPop, hOrd⟩
    have e0 := hTr0.symm.trans (hPop (0, 0))
    have e1 := hTr1.symm.trans (hPop (0, 1))
    have e2 := hTr2.symm.trans (hPop (0, 2))
    have e3 := hTr3.symm.trans (hPop (1, 0))
    have e4 := hTr4.symm.trans (hPop (1, 1))
    have e5 := hTr5.symm.trans (hPop (1, 2))
    have o0 := hOrd0.symm.trans (hOrd 0)
    have o1 := hOrd1.symm.trans (hOrd 1)
    have x12 : X (1, 2) (1, 2) = 0 := by linear_combination o1 - e3 - e4
    have x00 : X (0, 0) (0, 0) = 0 := by linear_combination (25 / 8 : ℂ) * e2 - (17 / 8 : ℂ) * x12
    have x01 : X (0, 1) (0, 1) = 0 := by linear_combination o0 - x00 - e5
    have hH0 : X (0, 1) (0, 0) + X (0, 0) (0, 1) = 0 := by
      linear_combination (15625 / 1428 : ℂ) * e0 - (5729 / 1428 : ℂ) * x00 -
        (4896 / 1428 : ℂ) * x01 - (5000 / 1428 : ℂ) * x12
    refine ⟨fun ⟨q, b⟩ => ?_, hHX.trans hH0⟩
    fin_cases q <;> fin_cases b <;> assumption
  · rintro ⟨hd, hH⟩
    rw [hHX] at hH
    refine ⟨fun ⟨q, b⟩ => ?_, fun c => ?_⟩
    · fin_cases q <;> fin_cases b
      · change (compressedEffect c1cCounterOmegaMat c1cCounterT (0, 0) * X).trace = 0
        rw [hTr0, hd, hd, hd, hH]; ring
      · change (compressedEffect c1cCounterOmegaMat c1cCounterT (0, 1) * X).trace = 0
        rw [hTr1, hd, hd, hH]; ring
      · change (compressedEffect c1cCounterOmegaMat c1cCounterT (0, 2) * X).trace = 0
        rw [hTr2, hd, hd]; ring
      · change (compressedEffect c1cCounterOmegaMat c1cCounterT (1, 0) * X).trace = 0
        rw [hTr3, hd]
      · change (compressedEffect c1cCounterOmegaMat c1cCounterT (1, 1) * X).trace = 0
        rw [hTr4, hd]
      · change (compressedEffect c1cCounterOmegaMat c1cCounterT (1, 2) * X).trace = 0
        rw [hTr5, hd]
    · fin_cases c
      · change (orderProj (B := Fin 3) 0 * X).trace = 0; rw [hOrd0, hd, hd, hd]; ring
      · change (orderProj (B := Fin 3) 1 * X).trace = 0; rw [hOrd1, hd, hd, hd]; ring

private lemma cell1C_bellGroup_hAnn :
    ∀ W ∈ Cell1C_BellGroup, ∀ X : B3, InQuantumShadowKernel c1cCounterOmegaMat c1cCounterT X →
      partialTraceRight (W * (c1cCounterOmegaMat ⊗ₖ X) * Wᴴ) = 0 ∧
      ∀ k : L3, (compressedEffect c1cCounterOmegaMat W k * X).trace = 0 := by
  rintro W ⟨U1, U2, U3, U4, hPhi, hPsi, rfl⟩ X hKer
  obtain ⟨hd, hH⟩ := (c1cCounter_exact_ker_iff X).mp hKer
  rcases hPhi with ⟨hU1u, hU2u, hUblk, ⟨s1, hs1, hU1_01⟩, hU2_01, ⟨π, d1, d2, hπ, hd1, hd2, hU1_off, hU2_off⟩⟩
  rcases hPsi with ⟨σ, d3, d4, hd3, hd4, hU3, hU4⟩
  have hMonPairTr (A B : B3) (fA fB : L3 → ℂ)
      (hA : ∀ i j, A i j = if i = σ j then fA j else 0)
      (hB : ∀ i j, B i j = if i = σ j then fB j else 0) :
      (A * X * Bᴴ).trace = 0 := by
    rw [Matrix.trace_mul_cycle]
    apply trace_eq_zero_of_symm01_ker hd hH
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hA, hB]
      refine (Finset.sum_eq_zero fun k _ => ?_).trans (Finset.sum_eq_zero fun k _ => ?_).symm
      · by_cases h : k = σ (0, 0)
        · subst h; have hne : σ (0, 0) ≠ σ (0, 1) := fun e => by cases σ.injective e; simp [hne]
        · simp [h]
      · by_cases h : k = σ (0, 1)
        · subst h; have hne : σ (0, 1) ≠ σ (0, 0) := fun e => by cases σ.injective e; simp [hne]
        · simp [h]
    · intro i j hij _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hA, hB]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h : k = σ i
      · subst h; have hne : σ i ≠ σ j := fun e => hij (σ.injective e); simp [hne]
      · simp [h]
  have hPhiPairTr (A B : B3)
      (hAblk : ∀ i j, in01 i ≠ in01 j → A i j = 0)
      (hBblk : ∀ i j, in01 i ≠ in01 j → B i j = 0)
      (hA01 : (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → A i j = if i = j then s else 0) ∨
        (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → A i j = s * c1cR01 i j))
      (hB01 : (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → B i j = if i = j then s else 0) ∨
        (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → B i j = s * c1cR01 i j))
      (fA fB : L3 → ℂ)
      (hAoff : ∀ i j, in01 i = false → in01 j = false → A i j = if i = π j then fA j else 0)
      (hBoff : ∀ i j, in01 i = false → in01 j = false → B i j = if i = π j then fB j else 0) :
      (A * X * Bᴴ).trace = 0 := by
    rw [Matrix.trace_mul_cycle]
    apply trace_eq_zero_of_symm01_ker hd hH
    · have hEval (i j : L3) (hi : in01 i = true) (hj : in01 j = true) :
          (Bᴴ * A) i j = ∑ k : L3, if in01 k = true then star (B k i) * A k j else 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : in01 k = true
        · simp [hk]
        · simp [hk, hBblk k i (by simp [Bool.eq_false_iff.mpr hk, hi])]
      rw [hEval (0, 0) (0, 1) rfl rfl, hEval (0, 1) (0, 0) rfl rfl]
      rcases hA01 with ⟨sA, hAs⟩ | ⟨sA, hAr⟩ <;> rcases hB01 with ⟨sB, hBs⟩ | ⟨sB, hBr⟩
      · refine Finset.sum_congr rfl fun ⟨qk, bk⟩ _ => ?_
        fin_cases qk <;> fin_cases bk <;> simp [in01, hAs, hBs]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
        simp [in01, hAs, hBr, c1cR01]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
        simp [in01, hAr, hBs, c1cR01]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
        simp [in01, hAr, hBr, c1cR01]; ring
    · intro i j hij hnot
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hi : in01 i = true
      · by_cases hj : in01 j = true
        · exfalso; apply hnot
          rcases i with ⟨qi, bi⟩; rcases j with ⟨qj, bj⟩
          fin_cases qi <;> fin_cases bi <;> fin_cases qj <;> fin_cases bj <;>
            simp [in01] at hi hj hij ⊢
        · have hjf : in01 j = false := Bool.eq_false_iff.mpr hj
          by_cases hk : in01 k = true
          · rw [hAblk k j (by simp [hk, hjf]), mul_zero]
          · rw [hBblk k i (by simp [Bool.eq_false_iff.mpr hk, hi]), star_zero, zero_mul]
      · have hif : in01 i = false := Bool.eq_false_iff.mpr hi
        by_cases hk : in01 k = false
        · by_cases hj : in01 j = false
          · rw [hBoff k i hk hif, hAoff k j hk hj]
            by_cases hki : k = π i
            · subst hki; have hne : π i ≠ π j := fun e => hij (π.injective e); simp [hne]
            · simp [hki]
          · rw [hAblk k j (by simp [hk, Bool.eq_true_of_not_eq_false hj]), mul_zero]
        · rw [hBblk k i (by simp [Bool.eq_true_of_not_eq_false hk, hif]), star_zero, zero_mul]
  have hDiagSingleTr (A : B3) (k : L3)
      (hOff : ∀ i j, i ≠ j → (Aᴴ * Matrix.single k k (1 : ℂ) * A) i j = 0) :
      ((Aᴴ * Matrix.single k k (1 : ℂ) * A) * X).trace = 0 :=
    trace_eq_zero_of_symm01_ker hd hH
      (by rw [hOff _ _ (by decide), hOff _ _ (by decide)]) (fun i j hij _ => hOff i j hij)
  refine ⟨?_, fun k => ?_⟩
  · rw [bellBlockGate_partialTraceRight]
    have t11 := hPhiPairTr U1 U1 (fun i j h => (hUblk i j h).1) (fun i j h => (hUblk i j h).1)
      (Or.inl ⟨s1, hU1_01⟩) (Or.inl ⟨s1, hU1_01⟩) d1 d1 hU1_off hU1_off
    have t12 := hPhiPairTr U1 U2 (fun i j h => (hUblk i j h).1) (fun i j h => (hUblk i j h).2)
      (Or.inl ⟨s1, hU1_01⟩) (hU2_01.imp (fun ⟨s, _, h⟩ => ⟨s, h⟩) (fun ⟨s, _, h⟩ => ⟨s, h⟩))
      d1 d2 hU1_off hU2_off
    have t21 := hPhiPairTr U2 U1 (fun i j h => (hUblk i j h).2) (fun i j h => (hUblk i j h).1)
      (hU2_01.imp (fun ⟨s, _, h⟩ => ⟨s, h⟩) (fun ⟨s, _, h⟩ => ⟨s, h⟩)) (Or.inl ⟨s1, hU1_01⟩)
      d2 d1 hU2_off hU1_off
    have t22 := hPhiPairTr U2 U2 (fun i j h => (hUblk i j h).2) (fun i j h => (hUblk i j h).2)
      (hU2_01.imp (fun ⟨s, _, h⟩ => ⟨s, h⟩) (fun ⟨s, _, h⟩ => ⟨s, h⟩))
      (hU2_01.imp (fun ⟨s, _, h⟩ => ⟨s, h⟩) (fun ⟨s, _, h⟩ => ⟨s, h⟩)) d2 d2 hU2_off hU2_off
    have t33 := hMonPairTr U3 U3 d3 d3 hU3 hU3
    have t34 := hMonPairTr U3 U4 d3 d4 hU3 hU4
    have t43 := hMonPairTr U4 U3 d4 d3 hU4 hU3
    have t44 := hMonPairTr U4 U4 d4 d4 hU4 hU4
    simp [t11, t12, t21, t22, t33, t34, t43, t44]
  · rw [bellBlockGate_compressedEffect]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have hEntry (A : B3) (i j : L3) :
        (Aᴴ * Matrix.single k k (1 : ℂ) * A) i j = star (A k i) * A k j := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]; simp; intro x _ hx; simp [Ne.symm hx]
        intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hx
        have h0 : ∑ y : L3, star (A y i) * (if k = y ∧ k = x then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
        rw [h0, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hP1 : ((U1ᴴ * Matrix.single k k 1 * U1) * X).trace = 0 := by
      apply hDiagSingleTr U1 k
      intro i j hij; rw [hEntry]
      by_cases hk : in01 k = true
      · by_cases hi : in01 i = true
        · by_cases hj : in01 j = true
          · rw [hU1_01 k i hk hi, hU1_01 k j hk hj]
            by_cases hki : k = i
            · subst hki; simp [hij]
            · simp [hki]
          · rw [(hUblk k j (by simp [hk, Bool.eq_false_iff.mpr hj])).1, mul_zero]
        · rw [(hUblk k i (by simp [hk, Bool.eq_false_iff.mpr hi])).1, star_zero, zero_mul]
      · have hkf : in01 k = false := Bool.eq_false_iff.mpr hk
        by_cases hi : in01 i = false
        · by_cases hj : in01 j = false
          · rw [hU1_off k i hkf hi, hU1_off k j hkf hj]
            by_cases hki : k = π i
            · subst hki; have hne : π i ≠ π j := fun e => hij (π.injective e); simp [hne]
            · simp [hki]
          · rw [(hUblk k j (by simp [hkf, Bool.eq_true_of_not_eq_false hj])).1, mul_zero]
        · rw [(hUblk k i (by simp [hkf, Bool.eq_true_of_not_eq_false hi])).1, star_zero, zero_mul]
    have hP2 : ((U2ᴴ * Matrix.single k k 1 * U2) * X).trace = 0 := by
      apply trace_eq_zero_of_symm01_ker hd hH
      · rw [hEntry, hEntry]
        by_cases hk : in01 k = true
        · rcases hU2_01 with ⟨s2, _, hU2s⟩ | ⟨s2, _, hU2r⟩
          · rw [hU2s k (0, 0) hk rfl, hU2s k (0, 1) hk rfl]
            rcases k with ⟨qk, bk⟩; fin_cases qk <;> fin_cases bk <;> simp [in01] at hk ⊢
          · rw [hU2r k (0, 0) hk rfl, hU2r k (0, 1) hk rfl]
            rcases k with ⟨qk, bk⟩; fin_cases qk <;> fin_cases bk <;>
              simp [in01, c1cR01] at hk ⊢ <;> ring
        · rw [(hUblk k (0, 0) (by rw [Bool.eq_false_iff.mpr hk]; decide)).2, star_zero, zero_mul, mul_zero]
      · intro i j hij hnot; rw [hEntry]
        by_cases hk : in01 k = true
        · by_cases hi : in01 i = true
          · by_cases hj : in01 j = true
            · exfalso; apply hnot
              rcases i with ⟨qi, bi⟩; rcases j with ⟨qj, bj⟩
              fin_cases qi <;> fin_cases bi <;> fin_cases qj <;> fin_cases bj <;>
                simp [in01] at hi hj hij ⊢
            · rw [(hUblk k j (by simp [hk, Bool.eq_false_iff.mpr hj])).2, mul_zero]
          · rw [(hUblk k i (by simp [hk, Bool.eq_false_iff.mpr hi])).2, star_zero, zero_mul]
        · have hkf : in01 k = false := Bool.eq_false_iff.mpr hk
          by_cases hi : in01 i = false
          · by_cases hj : in01 j = false
            · rw [hU2_off k i hkf hi, hU2_off k j hkf hj]
              by_cases hki : k = π i
              · subst hki; have hne : π i ≠ π j := fun e => hij (π.injective e); simp [hne]
              · simp [hki]
            · rw [(hUblk k j (by simp [hkf, Bool.eq_true_of_not_eq_false hj])).2, mul_zero]
          · rw [(hUblk k i (by simp [hkf, Bool.eq_true_of_not_eq_false hi])).2, star_zero, zero_mul]
    have hP3 : ((U3ᴴ * Matrix.single k k 1 * U3) * X).trace = 0 := by
      apply hDiagSingleTr U3 k
      intro i j hij; rw [hEntry, hU3 k i, hU3 k j]
      by_cases hki : k = σ i
      · subst hki; have hne : σ i ≠ σ j := fun e => hij (σ.injective e); simp [hne]
      · simp [hki]
    have hP4 : ((U4ᴴ * Matrix.single k k 1 * U4) * X).trace = 0 := by
      apply hDiagSingleTr U4 k
      intro i j hij; rw [hEntry, hU4 k i, hU4 k j]
      by_cases hki : k = σ i
      · subst hki; have hne : σ i ≠ σ j := fun e => hij (σ.injective e); simp [hne]
      · simp [hki]
    simp [hP1, hP2, hP3, hP4]

private lemma c1cSigma_psd : c1cSigma.PosSemidef := by
  have h : c1cSigma = Matrix.diagonal (fun b : Qubit => if b = 0 then (4 / 5 : ℂ) else 1 / 5) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [c1cSigma]
  rw [h, Matrix.posSemidef_diagonal_iff]
  intro b; fin_cases b <;> simp [Complex.le_def] <;> norm_num

private def c1cSigmaDensity : Density Qubit where
  matrix := c1cSigma
  positive := c1cSigma_psd
  trace_one := by simp [c1cSigma, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num

private def c1cCounterOmega : Density Path where
  matrix := c1cCounterOmegaMat
  positive := c1cSigma_psd.kronecker c1cSigma_psd
  trace_one := by
    simp [c1cCounterOmegaMat, c1cSigma, c1cTau, Matrix.trace, Matrix.diag_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]; norm_num

private lemma c1cHad_sim :
    ∃ U : QMat, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ pauliX = U * pauliZ * Uᴴ := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let U : QMat := s • Matrix.of ![![1, 1], ![1, -1]]
  have hs_star : (starRingEnd ℂ) s = s := by simp [s]
  have hs_sq : s * s = (2 : ℂ)⁻¹ := by
    dsimp only [s]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨U, ?_, ?_, ?_⟩
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hs_star, hs_sq] <;> norm_num
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hs_star, hs_sq] <;> norm_num
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [U, pauliX, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        hs_star, hs_sq] <;> norm_num

private lemma zx_same_ray_abs_eq (u : Qubit → ℂ) (hSame : ∃ μ : ℂ, pauliZ *ᵥ u = μ • (pauliX *ᵥ u)) :
    Complex.normSq (u 0) = Complex.normSq (u 1) := by
  obtain ⟨μ, hμ⟩ := hSame
  have h0 := congrFun hμ 0
  have h1 := congrFun hμ 1
  simp only [pauliZ, pauliX, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul, Fin.isValue] at h0 h1
  have hu0 : u 0 = μ * u 1 := by simpa using h0
  have hu1 : -u 1 = μ * u 0 := by simpa using h1
  by_cases h10 : u 1 = 0
  · rw [h10, mul_zero] at hu0; rw [hu0, h10]
  · have hμsq : μ * μ = -1 := by
      apply mul_right_cancel₀ h10
      calc
        μ * μ * u 1 = μ * (μ * u 1) := by ring
        _ = μ * u 0 := by rw [← hu0]
        _ = -u 1 := hu1.symm
        _ = -1 * u 1 := by ring
    have hμN : Complex.normSq μ = 1 := by
      have h := congrArg Complex.normSq hμsq
      simp only [map_mul, Complex.normSq_neg, Complex.normSq_one] at h
      nlinarith [Complex.normSq_nonneg μ]
    rw [hu0, map_mul, hμN, one_mul]

/-- Concrete faithful mixed–mixed `QuantumContext (Fin 3)` for `M_1C_BELL_C1_INF_Q`. -/
def c1cCounterContext : QuantumContext (Fin 3) where
  ω := c1cCounterOmega
  hSep := by
    refine ⟨1, fun _ => (1 : ℝ), fun _ => c1cSigmaDensity, fun _ => c1cSigmaDensity,
      fun _ => by norm_num, by simp, ?_⟩
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [c1cCounterOmega, c1cCounterOmegaMat, c1cSigmaDensity, c1cTau]
  LA := c1cLA
  LB := c1cLB
  hLA_unit := fun c => by
    fin_cases c <;> (refine ⟨?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [c1cLA, pauliZ, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two])
  hLB_unit := fun c => by
    fin_cases c <;> (refine ⟨?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [c1cLB, pauliZ, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two])
  hLA_sim := c1cHad_sim
  hLB_sim := c1cHad_sim
  hTO_not_prop := by
    refine ⟨fun μ h => ?_, fun μ h => ?_⟩
    · have h00 := congrFun (congrFun h 0) 0; simp [c1cLA, pauliZ, pauliX] at h00
    · have h00 := congrFun (congrFun h 0) 0; simp [c1cLB, pauliZ, pauliX] at h00
  hTO_not_same_ray_A := by
    intro u τ _ hDecomp hSame
    have hAbsEq (i : Qubit) : Complex.normSq (u i 0) = Complex.normSq (u i 1) :=
      zx_same_ray_abs_eq (u i) (by simpa [c1cLA] using hSame i)
    have h00 := congrFun (congrFun hDecomp (0, 0)) (0, 0)
    have h10 := congrFun (congrFun hDecomp (1, 0)) (1, 0)
    simp only [c1cCounterOmega, c1cCounterOmegaMat, c1cSigma, c1cTau, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply] at h00 h10
    have hEqSum :
        (∑ i : Qubit, u i 0 * star (u i 0) * τ i 0 0) =
          ∑ i : Qubit, u i 1 * star (u i 1) * τ i 0 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Complex.star_def, Complex.mul_conj, hAbsEq i]
    have hContra : (16 / 25 : ℂ) = (4 / 25 : ℂ) := by
      have hL : (4 / 5 : ℂ) * (4 / 5 : ℂ) = ∑ i : Qubit, u i 0 * star (u i 0) * τ i 0 0 := by simpa using h00
      have hR : (1 / 5 : ℂ) * (4 / 5 : ℂ) = ∑ i : Qubit, u i 1 * star (u i 1) * τ i 0 0 := by simpa using h10
      rw [← hEqSum, ← hL] at hR; linear_combination -hR
    norm_num at hContra
  hTO_not_same_ray_B := by
    intro σ v _ hDecomp hSame
    have hAbsEq (i : Qubit) : Complex.normSq (v i 0) = Complex.normSq (v i 1) :=
      zx_same_ray_abs_eq (v i) (by simpa [c1cLB] using hSame i)
    have h00 := congrFun (congrFun hDecomp (0, 0)) (0, 0)
    have h01 := congrFun (congrFun hDecomp (0, 1)) (0, 1)
    simp only [c1cCounterOmega, c1cCounterOmegaMat, c1cSigma, c1cTau, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply] at h00 h01
    have hEqSum :
        (∑ i : Qubit, σ i 0 0 * (v i 0 * star (v i 0))) =
          ∑ i : Qubit, σ i 0 0 * (v i 1 * star (v i 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Complex.star_def, Complex.mul_conj, hAbsEq i]
    have hContra : (16 / 25 : ℂ) = (4 / 25 : ℂ) := by
      have hL : (4 / 5 : ℂ) * (4 / 5 : ℂ) = ∑ i : Qubit, σ i 0 0 * (v i 0 * star (v i 0)) := by simpa using h00
      have hR : (4 / 5 : ℂ) * (1 / 5 : ℂ) = ∑ i : Qubit, σ i 0 0 * (v i 1 * star (v i 1)) := by simpa using h01
      rw [← hEqSum, ← hL] at hR; linear_combination -hR
    norm_num at hContra
  G := Cell1C_BellGroup
  hG_unit := cell1C_bellGroup_unit
  hG_one := cell1C_bellGroup_one
  hG_mul := cell1C_bellGroup_mul
  hG_adj := cell1C_bellGroup_adj
  hD_mem := cell1C_bellGroup_D_mem
  T := c1cCounterT
  hT_mem := cell1C_bellGroup_T_mem
  hAnn := cell1C_bellGroup_hAnn

private lemma c1cCounter_reached_comparison :
    reachedOrderReflection c1cCounterContext * (c1cCounterOmegaMat ⊗ₖ (1 : B3)) =
      ((1 : Matter) * c1cCounterOmegaMat) ⊗ₖ Matrix.diagonal c1cCounterF := by
  have hZ : outputOrderSign (M := L3) Prod.fst =
      bellBlockGate c1cZord c1cZord c1cZord c1cZord := by
    unfold bellBlockGate
    rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker, bellProj_sum_one]
    ext ⟨p1, x1⟩ ⟨p2, x2⟩
    simp [outputOrderSign, c1cZord, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply]
    by_cases hp : p1 = p2 <;> by_cases hx : x1 = x2 <;> simp [hp, hx]
  have hSwapZ : c1cSwap25ᴴ * c1cZord * c1cSwap25 = Matrix.diagonal c1cCounterF := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1cSwap25, c1cZord, c1cCounterF, permMat, swap25Equiv, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  have hUbmZ : c1cUbmᴴ * c1cZord * c1cUbm = Matrix.diagonal c1cCounterF := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1cUbm, c1cZord, c1cCounterF, swap25Equiv, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three, map_div₀, map_mul, map_ofNat,
        Complex.conj_I] <;> ring_nf <;> simp [Complex.I_sq]
  have hUpsiZ : c1cUpsiᴴ * c1cZord * c1cUpsi = Matrix.diagonal c1cCounterF := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1cUpsi, c1cZord, c1cCounterF, permMat, psiCycleEquiv, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  have hJ : reachedOrderReflection c1cCounterContext = (1 : Matter) ⊗ₖ Matrix.diagonal c1cCounterF := by
    change c1cCounterTᴴ * outputOrderSign Prod.fst * c1cCounterT = _
    rw [hZ, c1cCounterT, bellBlockGate_conjTranspose, bellBlockGate_mul, bellBlockGate_mul,
      hSwapZ, hUbmZ, hUpsiZ]
    unfold bellBlockGate
    rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker, bellProj_sum_one]
  rw [hJ, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private lemma four_block_psd {d0 d3 a b : ℝ} {z : ℂ}
    (hd0 : 0 ≤ d0) (hd3 : 0 ≤ d3) (hb : 0 < b) (hDet : Complex.normSq z ≤ a * b)
    (M : Matter)
    (hM : M = Matrix.of fun p q : Path =>
      if p = (0, 0) ∧ q = (0, 0) then (d0 : ℂ)
      else if p = (1, 1) ∧ q = (1, 1) then (d3 : ℂ)
      else if p = (0, 1) ∧ q = (0, 1) then (a : ℂ)
      else if p = (1, 0) ∧ q = (1, 0) then (b : ℂ)
      else if p = (0, 1) ∧ q = (1, 0) then z
      else if p = (1, 0) ∧ q = (0, 1) then star z
      else 0) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · rw [Matrix.IsHermitian, hM]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [Matrix.conjTranspose_apply]
  · have hQuad :
        star v ⬝ᵥ (M *ᵥ v) =
          (((d0 * Complex.normSq (v (0, 0)) + d3 * Complex.normSq (v (1, 1)) +
            b⁻¹ * Complex.normSq ((b : ℂ) * v (1, 0) + star z * v (0, 1)) +
            (a - Complex.normSq z / b) * Complex.normSq (v (0, 1)) : ℝ) : ℂ)) := by
      have hbNe : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      rw [hM]
      simp [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hN (w : ℂ) : (Complex.normSq w : ℂ) = w * star w := by
        rw [Complex.star_def, Complex.mul_conj]
      simp_rw [hN]
      simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      field_simp [hbNe]; ring
    rw [hQuad]
    have h1 : 0 ≤ d0 * Complex.normSq (v (0, 0)) := mul_nonneg hd0 (Complex.normSq_nonneg _)
    have h2 : 0 ≤ d3 * Complex.normSq (v (1, 1)) := mul_nonneg hd3 (Complex.normSq_nonneg _)
    have h3 : 0 ≤ b⁻¹ * Complex.normSq ((b : ℂ) * v (1, 0) + star z * v (0, 1)) :=
      mul_nonneg (inv_nonneg.mpr hb.le) (Complex.normSq_nonneg _)
    rw [Complex.star_def] at h3
    have h4 : 0 ≤ (a - Complex.normSq z / b) * Complex.normSq (v (0, 1)) := by
      refine mul_nonneg ?_ (Complex.normSq_nonneg _)
      have hDiv : Complex.normSq z / b ≤ a := (div_le_iff₀ hb).mpr hDet
      linarith
    exact Complex.le_def.mpr ⟨by simp; linarith, by simp⟩

/-- Every basis diagonal output of `c1cCounterContext` is strictly exact PPT (hence `AllDiagShiftedPPT1C`)! -/
private lemma c1cCounter_allDiagExactPPT :
    ∀ i : L3, (terminalPT c1cCounterContext (Matrix.single i i (1 : ℂ))).PosSemidef := by
  have hForm (c12 c21 : ℂ) (d0 d3 a b : ℝ) (z : ℂ)
      (h00 : (17 / 50 : ℂ) + (3 / 20 : ℂ) * (c12 + c21) = (d0 : ℂ))
      (h11 : (17 / 50 : ℂ) - (3 / 20 : ℂ) * (c12 + c21) = (d3 : ℂ))
      (h01 : (3 / 20 : ℂ) * (c21 - c12) = z)
      (h10 : (3 / 20 : ℂ) * (c12 - c21) = star z)
      (ha : (4 / 25 : ℂ) = (a : ℂ))
      (hb : (4 / 25 : ℂ) = (b : ℂ)) :
      Classification.partialTranspose
          ((1 : ℂ) • (bellProj 0 * c1cCounterOmegaMat * bellProj 0) +
            c12 • (bellProj 0 * c1cCounterOmegaMat * bellProj 1) +
            c21 • (bellProj 1 * c1cCounterOmegaMat * bellProj 0) +
            (1 : ℂ) • (bellProj 1 * c1cCounterOmegaMat * bellProj 1) +
            (1 : ℂ) • (bellProj 2 * c1cCounterOmegaMat * bellProj 2) +
            (1 : ℂ) • (bellProj 2 * c1cCounterOmegaMat * bellProj 3) +
            (1 : ℂ) • (bellProj 3 * c1cCounterOmegaMat * bellProj 2) +
            (1 : ℂ) • (bellProj 3 * c1cCounterOmegaMat * bellProj 3)) =
      Matrix.of (fun p q : Path =>
        if p = (0, 0) ∧ q = (0, 0) then (d0 : ℂ)
        else if p = (1, 1) ∧ q = (1, 1) then (d3 : ℂ)
        else if p = (0, 1) ∧ q = (0, 1) then (a : ℂ)
        else if p = (1, 0) ∧ q = (1, 0) then (b : ℂ)
        else if p = (0, 1) ∧ q = (1, 0) then z
        else if p = (1, 0) ∧ q = (0, 1) then star z
        else 0) := by
    rw [Complex.star_def] at h10
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [Classification.partialTranspose, bellProj, bellVec, c1cCounterOmegaMat, c1cSigma,
        c1cTau, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      first | linear_combination h00 | linear_combination h11 | linear_combination h01
            | linear_combination h10 | linear_combination ha | linear_combination hb | ring
  have hTrSingle (A B : B3) (i : L3) : (A * Matrix.single i i (1 : ℂ) * Bᴴ).trace = (Bᴴ * A) i i := by
    rw [Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]; simp; intro x _ hx; simp [Ne.symm hx]
      intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hUnitDiag : ∀ i : L3,
      (c1cSwap25ᴴ * c1cSwap25) i i = 1 ∧ (c1cUbmᴴ * c1cUbm) i i = 1 ∧ (c1cUpsiᴴ * c1cUpsi) i i = 1 := by
    have hSwU : c1cSwap25ᴴ * c1cSwap25 = 1 :=
      (monomial_unitary swap25Equiv (fun _ => 1) (fun _ => by simp) c1cSwap25 (fun _ _ => rfl)).1
    have hUbmU : c1cUbmᴴ * c1cUbm = 1 := by
      rw [c1cUbm_eq_mul]
      exact (mul_unitary_pair
        (monomial_unitary swap25Equiv (fun _ => 1) (fun _ => by simp) c1cSwap25 (fun _ _ => rfl))
        ⟨c1cR01_props.1, c1cR01_props.2.1⟩).1
    have hPsiU : c1cUpsiᴴ * c1cUpsi = 1 :=
      (monomial_unitary psiCycleEquiv (fun _ => 1) (fun _ => by simp) c1cUpsi (fun _ _ => rfl)).1
    intro i; simp [hSwU, hUbmU, hPsiU]
  have hEval (i : L3) :
      terminalPT c1cCounterContext (Matrix.single i i (1 : ℂ)) =
        Classification.partialTranspose
          ((1 : ℂ) • (bellProj 0 * c1cCounterOmegaMat * bellProj 0) +
            ((c1cUbmᴴ * c1cSwap25) i i) • (bellProj 0 * c1cCounterOmegaMat * bellProj 1) +
            ((c1cSwap25ᴴ * c1cUbm) i i) • (bellProj 1 * c1cCounterOmegaMat * bellProj 0) +
            (1 : ℂ) • (bellProj 1 * c1cCounterOmegaMat * bellProj 1) +
            (1 : ℂ) • (bellProj 2 * c1cCounterOmegaMat * bellProj 2) +
            (1 : ℂ) • (bellProj 2 * c1cCounterOmegaMat * bellProj 3) +
            (1 : ℂ) • (bellProj 3 * c1cCounterOmegaMat * bellProj 2) +
            (1 : ℂ) • (bellProj 3 * c1cCounterOmegaMat * bellProj 3)) := by
    unfold terminalPT terminalMatter
    rw [show c1cCounterContext.T = c1cCounterT from rfl,
      show c1cCounterContext.ω.matrix = c1cCounterOmegaMat from rfl,
      c1cCounterT, bellBlockGate_partialTraceRight]
    simp_rw [hTrSingle, (hUnitDiag i).1, (hUnitDiag i).2.1, (hUnitDiag i).2.2]
  intro ⟨q, b⟩
  fin_cases q <;> fin_cases b
  · have hc12 : (c1cUbmᴴ * c1cSwap25) (0, 0) (0, 0) = (-7 / 25 : ℂ) * Complex.I := by
      simp [c1cUbm, c1cSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        map_div₀, map_mul, map_ofNat, Complex.conj_I]; ring
    have hc21 : (c1cSwap25ᴴ * c1cUbm) (0, 0) (0, 0) = (7 / 25 : ℂ) * Complex.I := by
      simp [c1cUbm, c1cSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    refine four_block_psd (d0 := 17 / 50) (d3 := 17 / 50) (a := 4 / 25) (b := 4 / 25)
      (z := (21 / 250 : ℂ) * Complex.I) (by norm_num) (by norm_num) (by norm_num)
      (by simp [Complex.normSq_mul, Complex.normSq_I]; norm_num) _ ?_
    rw [hEval (0, 0), hc12, hc21]
    exact hForm _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by ring)
      (by simp; ring) (by push_cast; ring) (by push_cast; ring)
  · have hc12 : (c1cUbmᴴ * c1cSwap25) (0, 1) (0, 1) = (7 / 25 : ℂ) * Complex.I := by
      simp [c1cUbm, c1cSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        map_div₀, map_mul, map_ofNat, Complex.conj_I]; ring
    have hc21 : (c1cSwap25ᴴ * c1cUbm) (0, 1) (0, 1) = (-7 / 25 : ℂ) * Complex.I := by
      simp [c1cUbm, c1cSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    refine four_block_psd (d0 := 17 / 50) (d3 := 17 / 50) (a := 4 / 25) (b := 4 / 25)
      (z := (-21 / 250 : ℂ) * Complex.I) (by norm_num) (by norm_num) (by norm_num)
      (by simp [Complex.normSq_mul, Complex.normSq_I]; norm_num) _ ?_
    rw [hEval (0, 1), hc12, hc21]
    exact hForm _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by ring)
      (by simp; ring) (by push_cast; ring) (by push_cast; ring)
  · have hc12 : (c1cUbmᴴ * c1cSwap25) (0, 2) (0, 2) = 1 := by
      simp [c1cUbm, c1cSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hc21 : (c1cSwap25ᴴ * c1cUbm) (0, 2) (0, 2) = 1 := by
      simp [c1cUbm, c1cSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine four_block_psd (d0 := 16 / 25) (d3 := 1 / 25) (a := 4 / 25) (b := 4 / 25) (z := 0)
      (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num) _ ?_
    rw [hEval (0, 2), hc12, hc21]
    exact hForm _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by ring)
      (by simp) (by push_cast; ring) (by push_cast; ring)
  · have hc12 : (c1cUbmᴴ * c1cSwap25) (1, 0) (1, 0) = 1 := by
      simp [c1cUbm, c1cSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hc21 : (c1cSwap25ᴴ * c1cUbm) (1, 0) (1, 0) = 1 := by
      simp [c1cUbm, c1cSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine four_block_psd (d0 := 16 / 25) (d3 := 1 / 25) (a := 4 / 25) (b := 4 / 25) (z := 0)
      (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num) _ ?_
    rw [hEval (1, 0), hc12, hc21]
    exact hForm _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by ring)
      (by simp) (by push_cast; ring) (by push_cast; ring)
  · have hc12 : (c1cUbmᴴ * c1cSwap25) (1, 1) (1, 1) = 1 := by
      simp [c1cUbm, c1cSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hc21 : (c1cSwap25ᴴ * c1cUbm) (1, 1) (1, 1) = 1 := by
      simp [c1cUbm, c1cSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine four_block_psd (d0 := 16 / 25) (d3 := 1 / 25) (a := 4 / 25) (b := 4 / 25) (z := 0)
      (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num) _ ?_
    rw [hEval (1, 1), hc12, hc21]
    exact hForm _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by ring)
      (by simp) (by push_cast; ring) (by push_cast; ring)
  · have hc12 : (c1cUbmᴴ * c1cSwap25) (1, 2) (1, 2) = 1 := by
      simp [c1cUbm, c1cSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hc21 : (c1cSwap25ᴴ * c1cUbm) (1, 2) (1, 2) = 1 := by
      simp [c1cUbm, c1cSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine four_block_psd (d0 := 16 / 25) (d3 := 1 / 25) (a := 4 / 25) (b := 4 / 25) (z := 0)
      (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num) _ ?_
    rw [hEval (1, 2), hc12, hc21]
    exact hForm _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by ring)
      (by simp) (by push_cast; ring) (by push_cast; ring)

private lemma c1cCounter_allDiagShiftedPPT : AllDiagShiftedPPT1C c1cCounterContext := fun i =>
  (c1cCounter_allDiagExactPPT i).add
    (Matrix.PosSemidef.one.smul (Complex.le_def.mpr ⟨by norm_num, rfl⟩))

private lemma c1cCounter_terminalMatterH_ne_zero :
    terminalMatter c1cCounterContext c1cCounterH ≠ 0 := by
  have hTrH (A B : B3) : (A * c1cCounterH * Bᴴ).trace =
      (Bᴴ * A) (0, 1) (0, 0) + (Bᴴ * A) (0, 0) (0, 1) := by
    rw [Matrix.trace_mul_cycle]
    simp [c1cCounterH, matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
  intro h0
  have hEntry := congrFun (congrFun h0 (0, 0)) (1, 1)
  unfold terminalMatter at hEntry
  rw [show c1cCounterContext.T = c1cCounterT from rfl,
    show c1cCounterContext.ω.matrix = c1cCounterOmegaMat from rfl,
    c1cCounterT, bellBlockGate_partialTraceRight] at hEntry
  simp_rw [hTrH] at hEntry
  simp [bellProj, bellVec, c1cCounterOmegaMat, c1cSigma, c1cTau,
    c1cSwap25, c1cUbm, c1cUpsi, permMat, swap25Equiv, psiCycleEquiv,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    map_div₀, map_mul, map_ofNat, Complex.conj_I] at hEntry
  ring_nf at hEntry
  have hIm := congrArg Complex.im hEntry
  simp at hIm

private lemma c1cCounter_in_cell1 :
    CellR1_1C_C1_DIAG_PPT_NONZERO_PHASE c1cCounterContext c1cCounterH := by
  refine ⟨c1cCounter_allDiagShiftedPPT, fun hAllZero => ?_⟩
  have hSecNe : sectorH c1cCounterH c1cCounterF 1 ≠ 0 := by
    intro h0
    have hEntry := congrFun (congrFun h0 ⟨(0, 0), by simp [c1cCounterF]⟩)
      ⟨(0, 1), by simp [c1cCounterF]⟩
    simp [sectorH, c1cCounterH, matUnit] at hEntry
  have hZeroPT := hAllZero c1cCounterF 1
    (fun x => by simp only [c1cCounterF]; split_ifs <;> simp)
    Matrix.isHermitian_one (by simp) (Commute.one_left _) c1cCounter_reached_comparison
    (fun ⟨q1, b1⟩ ⟨q2, b2⟩ hne => by
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [c1cCounterF, c1cCounterH, matUnit] at hne ⊢)
    1 (Or.inl rfl) hSecNe
  have hEmbEq : embedSectorPhase c1cCounterH c1cCounterF 1 = c1cCounterH := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [embedSectorPhase, c1cCounterH, c1cCounterF, matUnit]
  rw [hEmbEq] at hZeroPT
  apply c1cCounter_terminalMatterH_ne_zero
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simpa [terminalPT, Classification.partialTranspose] using congrFun (congrFun hZeroPT (a1, b2)) (a2, b1)

private def c1cRho01Vec : L3 → ℂ := fun x =>
  if x = (0, 0) ∨ x = (0, 1) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

private def c1cRho01 : Density L3 where
  matrix := Matrix.vecMulVec c1cRho01Vec (star c1cRho01Vec)
  positive := Matrix.posSemidef_vecMulVec_self_star c1cRho01Vec
  trace_one := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      c1cRho01Vec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    simp [hsq]; norm_num

private def c1cPT01 : Matter := Matrix.of fun p q : Path =>
  if p = (0, 0) ∧ q = (0, 0) then (17 / 50 : ℂ)
  else if p = (1, 1) ∧ q = (1, 1) then (17 / 50 : ℂ)
  else if p = (0, 1) ∧ q = (0, 1) then (4 / 25 : ℂ)
  else if p = (1, 0) ∧ q = (1, 0) then (4 / 25 : ℂ)
  else if p = (0, 1) ∧ q = (1, 0) then (36 / 125 : ℂ) * Complex.I
  else if p = (1, 0) ∧ q = (0, 1) then (-36 / 125 : ℂ) * Complex.I
  else 0

private lemma c1cCounter_terminalPT_rho01_eq :
    terminalPT c1cCounterContext c1cRho01.matrix = c1cPT01 := by
  have hRhoEntry (i j : L3) :
      c1cRho01.matrix i j = if (i = (0, 0) ∨ i = (0, 1)) ∧ (j = (0, 0) ∨ j = (0, 1))
        then (1 / 2 : ℂ) else 0 := by
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    simp only [c1cRho01, Matrix.vecMulVec_apply, Pi.star_apply, c1cRho01Vec]
    by_cases hi : i = (0, 0) ∨ i = (0, 1) <;> by_cases hj : j = (0, 0) ∨ j = (0, 1) <;>
      simp [hi, hj, hsq]
  have hTrRho (A B : B3) : (A * c1cRho01.matrix * Bᴴ).trace =
      (1 / 2 : ℂ) * ((Bᴴ * A) (0, 0) (0, 0) + (Bᴴ * A) (0, 0) (0, 1) +
        (Bᴴ * A) (0, 1) (0, 0) + (Bᴴ * A) (0, 1) (0, 1)) := by
    rw [Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hRhoEntry,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    simp; ring
  have hSwU : c1cSwap25ᴴ * c1cSwap25 = 1 :=
    (monomial_unitary swap25Equiv (fun _ => 1) (fun _ => by simp) c1cSwap25 (fun _ _ => rfl)).1
  have hUbmU : c1cUbmᴴ * c1cUbm = 1 := by
    rw [c1cUbm_eq_mul]
    exact (mul_unitary_pair
      (monomial_unitary swap25Equiv (fun _ => 1) (fun _ => by simp) c1cSwap25 (fun _ _ => rfl))
      ⟨c1cR01_props.1, c1cR01_props.2.1⟩).1
  have hPsiU : c1cUpsiᴴ * c1cUpsi = 1 :=
    (monomial_unitary psiCycleEquiv (fun _ => 1) (fun _ => by simp) c1cUpsi (fun _ _ => rfl)).1
  have t11 : (c1cSwap25 * c1cRho01.matrix * c1cSwap25ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hSwU, Matrix.one_mul, c1cRho01.trace_one]
  have t22 : (c1cUbm * c1cRho01.matrix * c1cUbmᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hUbmU, Matrix.one_mul, c1cRho01.trace_one]
  have t33 : (c1cUpsi * c1cRho01.matrix * c1cUpsiᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hPsiU, Matrix.one_mul, c1cRho01.trace_one]
  have t12 : (c1cSwap25 * c1cRho01.matrix * c1cUbmᴴ).trace = (-24 / 25 : ℂ) * Complex.I := by
    rw [hTrRho]
    simp [c1cUbm, c1cSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
      map_div₀, map_mul, map_ofNat, Complex.conj_I]; ring
  have t21 : (c1cUbm * c1cRho01.matrix * c1cSwap25ᴴ).trace = (24 / 25 : ℂ) * Complex.I := by
    rw [hTrRho]
    simp [c1cUbm, c1cSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
  unfold terminalPT terminalMatter
  rw [show c1cCounterContext.T = c1cCounterT from rfl,
    show c1cCounterContext.ω.matrix = c1cCounterOmegaMat from rfl,
    c1cCounterT, bellBlockGate_partialTraceRight, t11, t12, t21, t22, t33]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [Classification.partialTranspose, c1cPT01, bellProj, bellVec, c1cCounterOmegaMat,
      c1cSigma, c1cTau, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private def c1cPTEigVals : Path → ℝ := fun p =>
  if p = (0, 0) then 17 / 50
  else if p = (0, 1) then -16 / 125
  else if p = (1, 0) then 56 / 125
  else 17 / 50

private def c1cDiagS : Matter := Matrix.of fun p q : Path =>
  if p = (0, 0) ∧ q = (0, 0) then 1
  else if p = (1, 1) ∧ q = (1, 1) then 1
  else if p = (0, 1) ∧ q = (0, 1) then -Complex.I
  else if p = (0, 1) ∧ q = (1, 0) then Complex.I
  else if p = (1, 0) ∧ q = (0, 1) then 1
  else if p = (1, 0) ∧ q = (1, 0) then 1
  else 0

private def c1cDiagSInv : Matter := Matrix.of fun p q : Path =>
  if p = (0, 0) ∧ q = (0, 0) then 1
  else if p = (1, 1) ∧ q = (1, 1) then 1
  else if p = (0, 1) ∧ q = (0, 1) then (1 / 2 : ℂ) * Complex.I
  else if p = (0, 1) ∧ q = (1, 0) then (1 / 2 : ℂ)
  else if p = (1, 0) ∧ q = (0, 1) then (-1 / 2 : ℂ) * Complex.I
  else if p = (1, 0) ∧ q = (1, 0) then (1 / 2 : ℂ)
  else 0

private lemma c1cPT01_negativity : SixBirdsQGGR.negativity c1cPT01 = 16 / 125 := by
  have hHerm : c1cPT01.IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [c1cPT01, Matrix.conjTranspose_apply] <;> ring
  have hTr1 : c1cPT01.trace = 1 := by
    simp [c1cPT01, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hMulInv : c1cDiagSInv * c1cDiagS = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [c1cDiagS, c1cDiagSInv, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have hConj : c1cPT01 = c1cDiagS * Matrix.diagonal (fun p => (c1cPTEigVals p : ℂ)) * c1cDiagSInv := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [c1cPT01, c1cDiagS, c1cDiagSInv, c1cPTEigVals, Matrix.mul_apply, Matrix.diagonal_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have hChar : c1cPT01.charpoly = ∏ i : Path, (Polynomial.X - Polynomial.C (c1cPTEigVals i : ℂ)) := by
    rw [hConj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hMulInv, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  rw [SixBirdsQGGR.negativity_of_charpoly c1cPT01 hHerm hTr1 c1cPTEigVals hChar]
  simp [c1cPTEigVals, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num

private lemma c1cPT01_not_shifted_psd :
    ¬ (c1cPT01 + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
  intro hPos
  let v : Path → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then Complex.I else 0
  have hGe := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPos).2 v)).1
  have hVal : star v ⬝ᵥ ((c1cPT01 + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)) *ᵥ v) =
      (-117 / 500 : ℂ) := by
    simp [v, c1cPT01, dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    ring_nf; simp [Complex.I_sq]; norm_num
  rw [hVal] at hGe; norm_num at hGe

private lemma c1cPT01_not_psd : ¬ c1cPT01.PosSemidef := by
  intro hPos
  apply c1cPT01_not_shifted_psd
  exact hPos.add (Matrix.PosSemidef.one.smul (Complex.le_def.mpr ⟨by norm_num, rfl⟩))

/-- **Theorem 5 (`r1_1c_c1_abstract_TD_countermodel` — FS13 Information Obstruction on Abstract `⟨T, D⟩`):**
Exact `ℚ(i)` full-group strongly-NPT faithful mixed–mixed countermodel in `V2.V.ROWS.Q.1C` Cell `C1`
attaining exact rational negativity `16 / 125 > 11 / 1000` while EVERY basis diagonal is strictly
exact PPT! -/
theorem c1_abstract_TD_countermodel :
    ∃ (ctx : QuantumContext (Fin 3)) (σ τ : QMat) (f : L3 → ℂ) (H : B3) (ρ : Density L3),
      σ.PosSemidef ∧ τ.PosSemidef ∧ σ.det ≠ 0 ∧ τ.det ≠ 0 ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
      ¬ IsAliceEigenControlledT σ ctx.T ∧
      ¬ IsBobEigenControlledT τ ctx.T ∧
      ¬ IsUnitaryDressedT1C ctx ∧
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b : Fin 3, f (0, b) = -f (1, b)) ∧
      (1 : Matter).IsHermitian ∧ Commute (1 : Matter) ctx.ω.matrix ∧
      (1 : Matter) * 1 * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : B3)) =
        ((1 : Matter) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      (∀ i : L3, (terminalPT ctx (Matrix.single i i (1 : ℂ))).PosSemidef) ∧
      CellR1_1C_C1_DIAG_PPT_NONZERO_PHASE ctx H ∧
      ¬ (terminalPT ctx ρ.matrix + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef ∧
      ¬ (terminalPT ctx ρ.matrix).PosSemidef ∧
      SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix) = 16 / 125 ∧
      ConcreteSemantics.thresholdCompatible .pos
        (SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix)) (1 / 100) (1 / 1000) := by
  have hDetSig : c1cSigma.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp [c1cSigma]; norm_num
  have hDetTau : c1cTau.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp [c1cTau]; norm_num
  have hNotPT : ¬ (terminalPT c1cCounterContext c1cRho01.matrix).PosSemidef := by
    rw [c1cCounter_terminalPT_rho01_eq]; exact c1cPT01_not_psd
  have hNotAlice : ¬ IsAliceEigenControlledT c1cSigma c1cCounterContext.T := fun hA =>
    hNotPT (terminalPT_posSemidef_of_aliceEigenControlled c1cCounterContext c1cSigma c1cTau
      c1cSigma_psd c1cSigma_psd rfl hA c1cRho01.matrix c1cRho01.positive)
  have hNotBob : ¬ IsBobEigenControlledT c1cTau c1cCounterContext.T := fun hB =>
    hNotPT (terminalPT_posSemidef_of_bobEigenControlled c1cCounterContext c1cSigma c1cTau
      c1cSigma_psd c1cSigma_psd rfl hB c1cRho01.matrix c1cRho01.positive)
  have hNotDressed : ¬ IsUnitaryDressedT1C c1cCounterContext := by
    rintro ⟨V, U, _, ⟨hUu, _⟩, hT⟩
    apply c1cCounter_terminalMatterH_ne_zero
    unfold terminalMatter
    rw [hT, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hPtr : partialTraceRight ((V * c1cCounterContext.ω.matrix * Vᴴ) ⊗ₖ (U * c1cCounterH * Uᴴ)) =
        (U * c1cCounterH * Uᴴ).trace • (V * c1cCounterContext.ω.matrix * Vᴴ) := by
      ext p q
      simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hPtr, Matrix.trace_mul_cycle, hUu, Matrix.one_mul]
    have hTrH : c1cCounterH.trace = 0 := by
      simp [c1cCounterH, matUnit, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three]
    rw [hTrH, zero_smul]
  have hHermH : c1cCounterH.IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1cCounterH, matUnit, Matrix.conjTranspose_apply]
  have hDiagH : ∀ i : L3, c1cCounterH i i = 0 := fun ⟨q, b⟩ => by
    fin_cases q <;> fin_cases b <;> simp [c1cCounterH, matUnit]
  have hNeH : c1cCounterH ≠ 0 := fun h0 => by
    have := congrFun (congrFun h0 (0, 0)) (0, 1); simp [c1cCounterH, matUnit] at this
  have hNeg : SixBirdsQGGR.negativity (terminalPT c1cCounterContext c1cRho01.matrix) = 16 / 125 := by
    rw [c1cCounter_terminalPT_rho01_eq]; exact c1cPT01_negativity
  refine ⟨c1cCounterContext, c1cSigma, c1cTau, c1cCounterF, c1cCounterH, c1cRho01,
    c1cSigma_psd, c1cSigma_psd, hDetSig, hDetTau, rfl,
    hNotAlice, hNotBob, hNotDressed,
    fun x => by simp only [c1cCounterF]; split_ifs <;> simp,
    fun b => by fin_cases b <;> simp [c1cCounterF],
    Matrix.isHermitian_one, Commute.one_left _, by simp,
    c1cCounter_reached_comparison,
    hHermH, hDiagH, hNeH, c1cCounter_exact_ker_iff,
    c1cCounter_allDiagExactPPT, c1cCounter_in_cell1,
    by rw [c1cCounter_terminalPT_rho01_eq]; exact c1cPT01_not_shifted_psd,
    hNotPT, hNeg, ?_⟩
  rw [hNeg]; simp [ConcreteSemantics.thresholdCompatible]; norm_num

/-! ## Section 4: Literal Local-Clock Kill & Triviality of Local Letters in `Cell1C_BellGroup` -/

def c1cCounterDA : G3 :=
  localLiftA (pauliZ ⊗ₖ orderProj (B := Fin 3) 0 + pauliX ⊗ₖ orderProj (B := Fin 3) 1)

def c1cCounterDB : G3 :=
  localLiftB (pauliZ ⊗ₖ orderProj (B := Fin 3) 0 + pauliX ⊗ₖ orderProj (B := Fin 3) 1)

/-- **Theorem 6 (`r1_1c_c1_counter_killed_DA_DB`):**
Literal local clocks `D_A` and `D_B` immediately break `hAnn` on `M_1C_BELL_C1_INF_Q` at the
literal kernel probe `matUnit (0, 0) (1, 2)` (`4/25 ≠ 0` for both `T * D_A` and `T * D_B`), AND
every `.siteA` or `.siteB` matrix in `Cell1C_BellGroup` is trivial `(1 : Matter) ⊗ₖ U`! -/
theorem c1_counter_killed_DA_DB :
    InQuantumShadowKernel c1cCounterOmegaMat c1cCounterT (matUnit (0, 0) (1, 2)) ∧
    partialTraceRight ((c1cCounterT * c1cCounterDA) *
      (c1cCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1cCounterT * c1cCounterDA)ᴴ) (0, 1) (1, 1) =
      (4 / 25 : ℂ) ∧
    partialTraceRight ((c1cCounterT * c1cCounterDB) *
      (c1cCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1cCounterT * c1cCounterDB)ᴴ) (1, 0) (1, 1) =
      (4 / 25 : ℂ) ∧
    c1cCounterDA ∉ c1cCounterContext.G ∧
    c1cCounterDB ∉ c1cCounterContext.G ∧
    (∀ g : LocalGate (Fin 3), localLiftA g ∈ Cell1C_BellGroup → ∃ U : B3, localLiftA g = (1 : Matter) ⊗ₖ U) ∧
    (∀ h : LocalGate (Fin 3), localLiftB h ∈ Cell1C_BellGroup → ∃ U : B3, localLiftB h = (1 : Matter) ⊗ₖ U) := by
  have hKer : InQuantumShadowKernel c1cCounterOmegaMat c1cCounterT (matUnit (0, 0) (1, 2)) := by
    rw [c1cCounter_exact_ker_iff]
    refine ⟨fun ⟨q, b⟩ => by fin_cases q <;> fin_cases b <;> simp [matUnit], ?_⟩
    simp [c1cCounterH, matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  have hOrdProj_herm (c : Qubit) : (orderProj (B := Fin 3) c)ᴴ = orderProj (B := Fin 3) c := by
    ext i j; simp only [Matrix.conjTranspose_apply, orderProj, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; by_cases hc : j.1 = c <;> simp [hc]
    · simp [h, Ne.symm h]
  have hP0E : orderProj (B := Fin 3) 0 * matUnit (0, 0) (1, 2) = matUnit (0, 0) (1, 2) := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩; fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj, matUnit, Matrix.diagonal_mul]
  have hP1E : orderProj (B := Fin 3) 1 * matUnit (0, 0) (1, 2) = 0 := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩; fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj, matUnit, Matrix.diagonal_mul]
  have hEP0 : matUnit (0, 0) (1, 2) * orderProj (B := Fin 3) 0 = 0 := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩; fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj, matUnit, Matrix.mul_diagonal]
  have hEP1 : matUnit (0, 0) (1, 2) * orderProj (B := Fin 3) 1 = matUnit (0, 0) (1, 2) := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩; fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj, matUnit, Matrix.mul_diagonal]
  have hDA_eq : c1cCounterDA =
      (pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := Fin 3) 0 +
      (pauliX ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := Fin 3) 1 := by
    ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
    by_cases hb : b1 = b2 <;> simp [c1cCounterDA, localLiftA_apply, Matrix.kroneckerMap_apply, hb]
  have hDB_eq : c1cCounterDB =
      ((1 : QMat) ⊗ₖ pauliZ) ⊗ₖ orderProj (B := Fin 3) 0 +
      ((1 : QMat) ⊗ₖ pauliX) ⊗ₖ orderProj (B := Fin 3) 1 := by
    ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
    by_cases ha : a1 = a2 <;> simp [c1cCounterDB, localLiftB_apply, Matrix.kroneckerMap_apply, ha]
  have hDA_conj : c1cCounterDA * (c1cCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * c1cCounterDAᴴ =
      ((pauliZ * c1cSigma * pauliXᴴ) ⊗ₖ c1cTau) ⊗ₖ matUnit (0, 0) (1, 2) := by
    rw [hDA_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, hOrdProj_herm 0, hOrdProj_herm 1, Matrix.conjTranspose_one]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, c1cCounterOmegaMat,
      hP0E, hP1E, hEP0, hEP1, Matrix.kronecker_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  have hDB_conj : c1cCounterDB * (c1cCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * c1cCounterDBᴴ =
      (c1cSigma ⊗ₖ (pauliZ * c1cTau * pauliXᴴ)) ⊗ₖ matUnit (0, 0) (1, 2) := by
    rw [hDB_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, hOrdProj_herm 0, hOrdProj_herm 1, Matrix.conjTranspose_one]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, c1cCounterOmegaMat,
      hP0E, hP1E, hEP0, hEP1, Matrix.kronecker_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  have hTrE05 (A B : B3) : (A * matUnit (0, 0) (1, 2) * Bᴴ).trace = (Bᴴ * A) (1, 2) (0, 0) := by
    rw [Matrix.trace_mul_cycle]
    simp [matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  have hPtrBellEntry (M : Matter) (p : Path) (hp : p = (0, 1) ∨ p = (1, 0)) :
      partialTraceRight (c1cCounterT * (M ⊗ₖ matUnit (0, 0) (1, 2)) * c1cCounterTᴴ) p (1, 1) =
        ((bellProj 2 * M * bellProj 0) + (bellProj 2 * M * bellProj 1) +
         (bellProj 3 * M * bellProj 0) + (bellProj 3 * M * bellProj 1)) p (1, 1) := by
    have hPtrKron (A : Matter) (Y : B3) : partialTraceRight (A ⊗ₖ Y) = Y.trace • A := by
      ext r s
      simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hPtrAdd (A B : G3) : partialTraceRight (A + B) = partialTraceRight A + partialTraceRight B := by
      ext r s; simp [partialTraceRight, Finset.sum_add_distrib]
    have hRow0 (j : Fin 4) (hj : j = 0 ∨ j = 1) (N : Matter) : (bellProj j * N) p (1, 1) = 0 := by
      rcases hj with rfl | rfl <;> rcases hp with rfl | rfl <;>
        simp [bellProj, bellVec, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hCol0 (k : Fin 4) (hk : k = 2 ∨ k = 3) (N : Matter) : (N * bellProj k) p (1, 1) = 0 := by
      rcases hk with rfl | rfl <;>
        simp [bellProj, bellVec, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have e20 : (c1cSwap25ᴴ * c1cUpsi) (1, 2) (0, 0) = 1 := by
      simp [c1cSwap25, c1cUpsi, permMat, swap25Equiv, psiCycleEquiv, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    have e21 : (c1cUbmᴴ * c1cUpsi) (1, 2) (0, 0) = 1 := by
      simp [c1cUbm, c1cUpsi, permMat, swap25Equiv, psiCycleEquiv, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    rw [c1cCounterT, bellBlockGate_conjTranspose]
    simp only [bellBlockGate, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      hPtrAdd, hPtrKron, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_assoc, hRow0 0 (Or.inl rfl), hRow0 1 (Or.inr rfl), mul_zero, add_zero, zero_add]
    simp only [← Matrix.mul_assoc, hCol0 2 (Or.inl rfl), hCol0 3 (Or.inr rfl),
      hTrE05, e20, e21, mul_zero, one_mul, add_zero]; ring
  have hValDA :
      partialTraceRight ((c1cCounterT * c1cCounterDA) *
        (c1cCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1cCounterT * c1cCounterDA)ᴴ) (0, 1) (1, 1) =
        (4 / 25 : ℂ) := by
    have hAssoc : (c1cCounterT * c1cCounterDA) * (c1cCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) *
        (c1cCounterT * c1cCounterDA)ᴴ =
        c1cCounterT * (c1cCounterDA * (c1cCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * c1cCounterDAᴴ) *
          c1cCounterTᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, hDA_conj, hPtrBellEntry _ (0, 1) (Or.inl rfl)]
    simp [bellProj, bellVec, pauliZ, pauliX, c1cSigma, c1cTau, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
  have hValDB :
      partialTraceRight ((c1cCounterT * c1cCounterDB) *
        (c1cCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1cCounterT * c1cCounterDB)ᴴ) (1, 0) (1, 1) =
        (4 / 25 : ℂ) := by
    have hAssoc : (c1cCounterT * c1cCounterDB) * (c1cCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) *
        (c1cCounterT * c1cCounterDB)ᴴ =
        c1cCounterT * (c1cCounterDB * (c1cCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * c1cCounterDBᴴ) *
          c1cCounterTᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, hDB_conj, hPtrBellEntry _ (1, 0) (Or.inr rfl)]
    simp [bellProj, bellVec, pauliZ, pauliX, c1cSigma, c1cTau, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
  have hTrivA : ∀ g : LocalGate (Fin 3), localLiftA g ∈ Cell1C_BellGroup →
      ∃ U : B3, localLiftA g = (1 : Matter) ⊗ₖ U := by
    rintro g ⟨U1, U2, U3, U4, _, _, hEq⟩
    have h12 : U1 = U2 := by
      ext i j
      have h := congrFun (congrFun hEq ((0, 0), i)) ((1, 1), j)
      simp [localLiftA_apply, bellBlockGate, bellProj, bellVec, Matrix.vecMulVec_apply] at h
      linear_combination -2 * h
    have h34 : U3 = U4 := by
      ext i j
      have h := congrFun (congrFun hEq ((0, 1), i)) ((1, 0), j)
      simp [localLiftA_apply, bellBlockGate, bellProj, bellVec, Matrix.vecMulVec_apply] at h
      linear_combination -2 * h
    have h13 : U1 = U3 := by
      ext i j
      have h0 := congrFun (congrFun hEq ((0, 0), i)) ((0, 0), j)
      have h1 := congrFun (congrFun hEq ((0, 1), i)) ((0, 1), j)
      simp [localLiftA_apply, bellBlockGate, bellProj, bellVec, Matrix.vecMulVec_apply, h12, h34] at h0 h1
      linear_combination h0.symm - h1.symm
    refine ⟨U1, ?_⟩
    rw [hEq, ← h12, ← h34, ← h13]
    unfold bellBlockGate
    rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker, bellProj_sum_one]
  have hTrivB : ∀ h : LocalGate (Fin 3), localLiftB h ∈ Cell1C_BellGroup →
      ∃ U : B3, localLiftB h = (1 : Matter) ⊗ₖ U := by
    rintro h ⟨U1, U2, U3, U4, _, _, hEq⟩
    have h12 : U1 = U2 := by
      ext i j
      have h0 := congrFun (congrFun hEq ((0, 0), i)) ((1, 1), j)
      simp [localLiftB_apply, bellBlockGate, bellProj, bellVec, Matrix.vecMulVec_apply] at h0
      linear_combination -2 * h0
    have h34 : U3 = U4 := by
      ext i j
      have h0 := congrFun (congrFun hEq ((0, 1), i)) ((1, 0), j)
      simp [localLiftB_apply, bellBlockGate, bellProj, bellVec, Matrix.vecMulVec_apply] at h0
      linear_combination -2 * h0
    have h13 : U1 = U3 := by
      ext i j
      have h0 := congrFun (congrFun hEq ((0, 0), i)) ((0, 0), j)
      have h1 := congrFun (congrFun hEq ((1, 0), i)) ((1, 0), j)
      simp [localLiftB_apply, bellBlockGate, bellProj, bellVec, Matrix.vecMulVec_apply, h12, h34] at h0 h1
      linear_combination h0.symm - h1.symm
    refine ⟨U1, ?_⟩
    rw [hEq, ← h12, ← h34, ← h13]
    unfold bellBlockGate
    rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker, bellProj_sum_one]
  refine ⟨hKer, hValDA, hValDB, ?_, ?_, hTrivA, hTrivB⟩
  · intro hMem
    have h0 := (c1cCounterContext.hAnn (c1cCounterT * c1cCounterDA)
      (c1cCounterContext.hG_mul _ c1cCounterContext.hT_mem _ hMem) _ hKer).1
    have hE := congrFun (congrFun h0 (0, 1)) (1, 1)
    change partialTraceRight ((c1cCounterT * c1cCounterDA) *
      (c1cCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1cCounterT * c1cCounterDA)ᴴ) (0, 1) (1, 1) = 0 at hE
    rw [hValDA] at hE; norm_num at hE
  · intro hMem
    have h0 := (c1cCounterContext.hAnn (c1cCounterT * c1cCounterDB)
      (c1cCounterContext.hG_mul _ c1cCounterContext.hT_mem _ hMem) _ hKer).1
    have hE := congrFun (congrFun h0 (1, 0)) (1, 1)
    change partialTraceRight ((c1cCounterT * c1cCounterDB) *
      (c1cCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1cCounterT * c1cCounterDB)ᴴ) (1, 0) (1, 1) = 0 at hE
    rw [hValDB] at hE; norm_num at hE

end CountermodelConstruction

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CCell1Obstruction

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1CFinitePartition
open HeadlineShadowGQuantumB2NativeR1OnePureAdjointClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1CCell1Obstruction

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Short-name top-level export: exact `ℚ` refutation of Launch 1's Exhibit 1 (literally Diagonal B1). -/
theorem r1_1c_exhibit1_is_diagonalB1 := exhibit1_is_diagonalB1

/-- Short-name top-level export: universal faithful relative-clock factor linear independence & non-flatness. -/
theorem r1_1c_faithful_relClock_linIndep (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    LinearIndependent ℂ ![((ctx.LA 1)ᴴ * ctx.LA 0) * σ, σ * ((ctx.LA 1)ᴴ * ctx.LA 0)] ∧
    LinearIndependent ℂ ![((ctx.LB 1)ᴴ * ctx.LB 0) * τ, τ * ((ctx.LB 1)ᴴ * ctx.LB 0)] ∧
    σ ≠ ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix Qubit Qubit) ∧
    τ ≠ ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix Qubit Qubit) :=
  faithful_relClock_linIndep ctx σ τ hσ hτ hDetσ hDetτ hω

/-- Short-name top-level export: every `.siteA` and `.siteB` letter in `ctx.G` has vanishing
order-projected matter readout on every kernel probe `X` in both physical orders `c = 0, 1`. -/
theorem r1_1c_local_letter_orderProj_zero (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      localLiftA g ∈ ctx.G → ∀ c : Qubit, orderProjMatter ctx (localLiftA g) X c = 0) ∧
    (∀ h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      localLiftB h ∈ ctx.G → ∀ c : Qubit, orderProjMatter ctx (localLiftB h) X c = 0) :=
  local_letter_orderProj_zero ctx σ τ hσ hτ hDetσ hDetτ hω X hX

/-- Short-name top-level export: universal arbitrary-`B` shared-basis bus-monomial exact PPT
and `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` closure. -/
theorem r1_1c_bus_monomial_not_gie (m : ConcreteSemantics.Model)
    {rest : ℕ} (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    [Nonempty (Fin rest)] (ctx : QuantumContext (Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx (m.point.mediator.reindex e).matrix)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) (hBM : IsSharedBasisBusMonomialT ctx) :
    ¬ ConcreteSemantics.thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  bus_monomial_not_gie m e ctx hOut σ τ hσ hτ hω hBM

/-- Short-name top-level export: exact `ℚ(i)` full-group strongly-NPT faithful mixed–mixed
abstract `⟨T, D⟩` countermodel (`FS13` information obstruction) in `V2.V.ROWS.Q.1C` Cell `C1`
attaining exact rational negativity `16 / 125 > 11 / 1000`. -/
theorem r1_1c_c1_abstract_TD_countermodel :
    ∃ (ctx : QuantumContext (Fin 3)) (σ τ : CMatrix Qubit Qubit)
      (f : Qubit × Fin 3 → ℂ) (H : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))
      (ρ : Density (Qubit × Fin 3)),
      σ.PosSemidef ∧ τ.PosSemidef ∧ σ.det ≠ 0 ∧ τ.det ≠ 0 ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
      ¬ IsAliceEigenControlledT σ ctx.T ∧
      ¬ IsBobEigenControlledT τ ctx.T ∧
      ¬ IsUnitaryDressedT1C ctx ∧
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b : Fin 3, f (0, b) = -f (1, b)) ∧
      (1 : CMatrix Path Path).IsHermitian ∧ Commute (1 : CMatrix Path Path) ctx.ω.matrix ∧
      (1 : CMatrix Path Path) * 1 * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))) =
        ((1 : CMatrix Path Path) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      (∀ i : Qubit × Fin 3, (terminalPT ctx (Matrix.single i i (1 : ℂ))).PosSemidef) ∧
      CellR1_1C_C1_DIAG_PPT_NONZERO_PHASE ctx H ∧
      ¬ (terminalPT ctx ρ.matrix + ((11 / 1000 : ℝ) : ℂ) • (1 : CMatrix Path Path)).PosSemidef ∧
      ¬ (terminalPT ctx ρ.matrix).PosSemidef ∧
      SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix) = 16 / 125 ∧
      ConcreteSemantics.thresholdCompatible .pos
        (SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix)) (1 / 100) (1 / 1000) :=
  c1_abstract_TD_countermodel

/-- Short-name top-level export: literal local clocks `D_A, D_B` immediately kill
`M_1C_BELL_C1_INF_Q` at `matUnit (0, 0) (1, 2)` (`4/25 ≠ 0`), and every `.siteA`/`.siteB`
matrix in `Cell1C_BellGroup` is trivial `(1 : Matter) ⊗ₖ U`. -/
theorem r1_1c_c1_counter_killed_DA_DB :
    InQuantumShadowKernel c1cCounterContext.ω.matrix c1cCounterContext.T (matUnit (0, 0) (1, 2)) ∧
    partialTraceRight ((c1cCounterContext.T * c1cCounterDA) *
      (c1cCounterContext.ω.matrix ⊗ₖ matUnit (0, 0) (1, 2)) *
      (c1cCounterContext.T * c1cCounterDA)ᴴ) (0, 1) (1, 1) = (4 / 25 : ℂ) ∧
    partialTraceRight ((c1cCounterContext.T * c1cCounterDB) *
      (c1cCounterContext.ω.matrix ⊗ₖ matUnit (0, 0) (1, 2)) *
      (c1cCounterContext.T * c1cCounterDB)ᴴ) (1, 0) (1, 1) = (4 / 25 : ℂ) ∧
    c1cCounterDA ∉ c1cCounterContext.G ∧
    c1cCounterDB ∉ c1cCounterContext.G ∧
    (∀ g : CMatrix (Qubit × (Qubit × Fin 3)) (Qubit × (Qubit × Fin 3)),
      localLiftA g ∈ Cell1C_BellGroup → ∃ U : CMatrix (Qubit × Fin 3) (Qubit × Fin 3),
        localLiftA g = (1 : CMatrix Path Path) ⊗ₖ U) ∧
    (∀ h : CMatrix (Qubit × (Qubit × Fin 3)) (Qubit × (Qubit × Fin 3)),
      localLiftB h ∈ Cell1C_BellGroup → ∃ U : CMatrix (Qubit × Fin 3) (Qubit × Fin 3),
        localLiftB h = (1 : CMatrix Path Path) ⊗ₖ U) :=
  c1_counter_killed_DA_DB

end SixBirdsQGGR.Verdict
