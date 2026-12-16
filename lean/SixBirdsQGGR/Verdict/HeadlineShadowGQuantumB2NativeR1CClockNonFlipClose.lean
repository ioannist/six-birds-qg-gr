import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CClockFlip2CellPartition
import SixBirdsQGGR.Foundation.Negativity

/-!
# `R1_1C_C1_CLOCK_NONFLIP_V2` Universal Trace Equivalence, Local-Letter Cross-Order Population
Annihilation, and Exact `ℚ(i)` Full-`QuantumContext` Abstract `⟨T, D⟩` FS13 Obstruction

Strictly additive Lean 4 module under
`WAVE-20261204E-1C-CELL1-CLOCK-NONFLIP-WHOLE-CELL-CLOSE-NEON`
(`V2.V.ROWS.Q.1C`, route `ROUTE-R1-1C-SIGNED-WITNESS`, frozen 2-cell partition
`R1_1C_CLOCK_FLIP_2CELL_V2` / `SixBirdsQGGR.Verdict.r1_1c_clock_flip_2cell_partition`),
importing ONLY frozen verified
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CClockFlip2CellPartition` and
`SixBirdsQGGR.Foundation.Negativity`, with ZERO edits to any frozen upstream file and
strictly standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.

Establishes four verified theorems on `R1_1C_C1_CLOCK_NONFLIP_V2`:

1. **Universal `ClockNonFlip` Trace Equivalence (`r1_1c_nonflip_trace_iff`):**
   Across EVERY finite nonempty bus `B` and EVERY faithful mixed–mixed `QuantumContext B`
   (`ω = σ ⊗ₖ τ`, `σ, τ ⪰ 0`, `σ.det ≠ 0`, `τ.det ≠ 0`):
   `R1_1CCell_ClockNonFlip_V2 ctx σ τ ↔ (ctx.LA 0 * σ * (ctx.LA 1)ᴴ).trace ≠ 0 ∨ (ctx.LB 0 * τ * (ctx.LB 1)ᴴ).trace ≠ 0`.

2. **Universal `ClockNonFlip` Local-Letter Cross-Order Population Annihilation
   (`r1_1c_nonflip_letter_pop_zero`):**
   Across EVERY finite nonempty bus `B`, EVERY faithful mixed–mixed Strict-B2 `QuantumContext B`,
   EVERY `.siteA` letter `g` (`localLiftA g ∈ ctx.G`), EVERY output label `r : Label B`, and
   EVERY cross-order non-edge `(i, j)` (`i.1 ≠ j.1`, `H j i = 0`):
   whenever `¬ Commute (((ctx.LB 1)ᴴ * ctx.LB 0) * τ * ((ctx.LB 1)ᴴ * ctx.LB 0)ᴴ) τ` (`NonFlipB`),
   the individual-output clocked Alice population readout vanishes:
   `∑ a : Qubit, (g * ((ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ) ⊗ₖ matUnit i j) * gᴴ) (a, r) (a, r) = 0`
   (and symmetrically for every `.siteB` letter `h` under `NonFlipA`).

3. **Exact `ℚ(i)` Full-`QuantumContext` Strongly-NPT Abstract `⟨T, D⟩` Countermodel INSIDE
   `R1_1C_C1_CLOCK_NONFLIP_V2` (`r1_1c_nonflip_abstract_counter` — FS13 Obstruction):**
   Constructs `nfCounterContext : QuantumContext (Fin 3)` with faithful mixed–mixed
   `σ = τ = diag(4/5, 1/5)` (`σ.det = τ.det = 4/25 ≠ 0`),
   `LA = LB = ((3/5) Z + (4/5) X, Y)` (`hLA_sim`, `hLB_sim` via `(LA 0 + LA 1)/√2`),
   relative clock `R_A = R_B = (-4i/5) Z + (3i/5) X` satisfying strict `R1_1CCell_ClockNonFlip_V2`
   on BOTH Alice and Bob, `G = NonFlipBellGroup ⊇ ⟨T, Tᴴ, D⟩`, `H = X_{01}`, `K = 1`,
   `f = (1, 1, -1, -1, -1, 1)`, exact Case-K1 reached comparison, literal Strict-B2 rank-7 kernel,
   `¬ IsAliceEigenControlledT`, `¬ IsBobEigenControlledT`, `¬ IsUnitaryDressedT1C`,
   all 6 basis diagonals strictly exact PPT, `¬ AllDecoupledZeroPhase1C`,
   yet attaining **exact rational negativity `16 / 125 = 0.128 > 11 / 1000`** on valid bus
   density `ρ = |+_{01}⟩⟨+_{01}|` (`thresholdCompatible .pos ...` holds!). Permanently disproves
   every abstract `⟨T, D⟩`-only closure route on `R1_1C_C1_CLOCK_NONFLIP_V2` (and hence on BOTH
   cells of `R1_1C_CLOCK_FLIP_2CELL_V2`).

4. **Immediate Literal Local-Clock Kill & Local-Letter Triviality
   (`r1_1c_nonflip_counter_DA_DB_kill`):**
   Proves `matUnit (0, 0) (1, 2)` lies in the literal kernel of `nfCounterContext`, yet
   `T * D_A` gives nonzero matter entry `(6 / 125 : ℂ) * Complex.I` and `T * D_B` gives
   `(-6 / 125 : ℂ) * Complex.I` at `((0, 1), (0, 0))`, forcing `D_A ∉ G` and `D_B ∉ G`;
   moreover every `.siteA` or `.siteB` matrix in `NonFlipBellGroup` is trivial `(1 : Matter) ⊗ₖ U`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CClockNonFlipClose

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
open HeadlineShadowGQuantumB2NativeR1CCell1Close

private abbrev Label (B : Type) := Qubit × B
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev LocalGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Section 1: Universal Exact Trace Equivalence of `ClockNonFlip` -/

section NonFlipTraceEquiv

private lemma diag_nonflip_iff_trace_ne_zero
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (R : QMat) (hRu : Rᴴ * R = 1 ∧ R * Rᴴ = 1) (hb : R 0 1 ≠ 0) :
    ¬ Commute (R * Matrix.diagonal ![((p : ℂ)), ((q : ℂ))] * Rᴴ)
        (Matrix.diagonal ![((p : ℂ)), ((q : ℂ))]) ↔
      (R * Matrix.diagonal ![((p : ℂ)), ((q : ℂ))]).trace ≠ 0 := by
  set D : QMat := Matrix.diagonal ![((p : ℂ)), ((q : ℂ))]
  let a : ℂ := R 0 0
  let b : ℂ := R 0 1
  let c : ℂ := R 1 0
  let d : ℂ := R 1 1
  have hRow0 : a * star a + b * star b = 1 := by
    have h := congrFun (congrFun hRu.2 0) 0
    simpa [a, b, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hCol1 : star b * b + star d * d = 1 := by
    have h := congrFun (congrFun hRu.1 1) 1
    simpa [b, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hRow01 : a * star c + b * star d = 0 := by
    have h := congrFun (congrFun hRu.2 0) 1
    simpa [a, b, c, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hNormEq : Complex.normSq a = Complex.normSq d := by
    have hSub : a * star a = d * star d := by
      have h1 : star b * b = b * star b := mul_comm _ _
      have h2 : star d * d = d * star d := mul_comm _ _
      linear_combination hRow0 - hCol1 + h1 - h2
    have hRe := congrArg Complex.re hSub
    simpa only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re] using hRe
  have hd_zero_iff : d = 0 ↔ a = 0 := by
    rw [← Complex.normSq_eq_zero, ← Complex.normSq_eq_zero, hNormEq]
  have hM01 : (R * D * Rᴴ) 0 1 = ((q : ℂ) - (p : ℂ)) * b * star d := by
    have hEval : (R * D * Rᴴ) 0 1 = a * (p : ℂ) * star c + b * (q : ℂ) * star d := by
      simp [D, a, b, c, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rw [hEval]
    have hac : a * star c = -(b * star d) := by linear_combination hRow01
    calc
      a * (p : ℂ) * star c + b * (q : ℂ) * star d
          = (p : ℂ) * (a * star c) + (q : ℂ) * (b * star d) := by ring
      _ = (p : ℂ) * (-(b * star d)) + (q : ℂ) * (b * star d) := by rw [hac]
      _ = ((q : ℂ) - (p : ℂ)) * b * star d := by ring
  have hM10 : (R * D * Rᴴ) 1 0 = star ((R * D * Rᴴ) 0 1) := by
    have hD_herm : Dᴴ = D := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.conjTranspose_apply]
    have hHerm : (R * D * Rᴴ)ᴴ = R * D * Rᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hD_herm, Matrix.mul_assoc]
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHerm 1) 0).symm
  have hTrEq : (R * D).trace = a * (p : ℂ) + d * (q : ℂ) := by
    simp [D, a, d, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hComm_iff_a : Commute (R * D * Rᴴ) D ↔ a = 0 := by
    constructor
    · intro hComm
      have h01 := congrFun (congrFun hComm.eq 0) 1
      simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h01
      have hProd : ((q : ℂ) - (p : ℂ)) * (R * D * Rᴴ) 0 1 = 0 := by linear_combination h01
      have hqp : (q : ℂ) - (p : ℂ) ≠ 0 := by
        intro h0
        apply hpq
        have hre := congrArg Complex.re h0
        simp at hre
        linarith
      have hM0 : (R * D * Rᴴ) 0 1 = 0 := (mul_eq_zero.mp hProd).resolve_left hqp
      rw [hM01] at hM0
      have hsd : star d = 0 := (mul_eq_zero.mp hM0).resolve_left (mul_ne_zero hqp hb)
      exact hd_zero_iff.mp (star_eq_zero.mp hsd)
    · intro ha0
      have hd0 : d = 0 := hd_zero_iff.mpr ha0
      have h01_0 : (R * D * Rᴴ) 0 1 = 0 := by rw [hM01, hd0, star_zero, mul_zero]
      have h10_0 : (R * D * Rᴴ) 1 0 = 0 := by rw [hM10, h01_0, star_zero]
      set M : QMat := R * D * Rᴴ
      show M * D = D * M
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D, Matrix.mul_diagonal, Matrix.diagonal_mul, h01_0, h10_0]
      · ring
      · ring
  have hTr_iff_a : (R * D).trace = 0 ↔ a = 0 := by
    constructor
    · intro hTr0
      rw [hTrEq] at hTr0
      by_contra ha_ne
      have haPos : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha_ne
      have hEq : a * (p : ℂ) = -(d * (q : ℂ)) := by linear_combination hTr0
      have hNS := congrArg Complex.normSq hEq
      simp only [map_mul, Complex.normSq_neg, Complex.normSq_ofReal, hNormEq] at hNS
      have hdPos : 0 < Complex.normSq d := by rwa [← hNormEq]
      have hSq : (p * p - q * q) * Complex.normSq d = 0 := by linarith
      have hp2q2 : p * p = q * q := by
        have h1 := (mul_eq_zero.mp hSq).resolve_right (ne_of_gt hdPos)
        linarith
      have hSub : (p - q) * (p + q) = 0 := by nlinarith
      rcases mul_eq_zero.mp hSub with h1 | h2
      · exact hpq (by linarith)
      · linarith
    · intro ha0
      have hd0 : d = 0 := hd_zero_iff.mpr ha0
      rw [hTrEq, ha0, hd0]
      simp
  exact not_congr (hComm_iff_a.trans hTr_iff_a.symm)

/-- Universal `2 × 2` faithful relative-clock non-flip trace equivalence:
for any faithful PSD `M` (`M.PosSemidef`, `M.det ≠ 0`) and unitaries `L 0, L 1` with
`¬ Commute ((L 1)ᴴ * L 0) M`,
`¬ Commute (((L 1)ᴴ * L 0) * M * ((L 1)ᴴ * L 0)ᴴ) M ↔ (L 0 * M * (L 1)ᴴ).trace ≠ 0`. -/
theorem qubit_nonflip_iff_trace_ne_zero
    (M : QMat) (hM : M.PosSemidef) (hDet : M.det ≠ 0)
    (L : Qubit → QMat) (hLu : ∀ c, (L c)ᴴ * L c = 1 ∧ L c * (L c)ᴴ = 1)
    (hNC : ¬ Commute ((L 1)ᴴ * L 0) M) :
    ¬ Commute (((L 1)ᴴ * L 0) * M * ((L 1)ᴴ * L 0)ᴴ) M ↔
      (L 0 * M * (L 1)ᴴ).trace ≠ 0 := by
  let U : QMat := hM.isHermitian.eigenvectorUnitary
  let ev : Qubit → ℝ := hM.isHermitian.eigenvalues
  have hUu : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.mem_iff.mp hM.isHermitian.eigenvectorUnitary.2
  have hSpec : M = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM.isHermitian.spectral_theorem
  have hD_eq : Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] = Matrix.diagonal (fun i => (ev i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hDetEv : (ev 0 : ℂ) * (ev 1 : ℂ) ≠ 0 := by
    intro h0
    apply hDet
    rw [hSpec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two, h0]
    simp
  have hp : 0 < ev 0 := lt_of_le_of_ne (hM.eigenvalues_nonneg 0)
    (fun h => hDetEv (by simp [← h]))
  have hq : 0 < ev 1 := lt_of_le_of_ne (hM.eigenvalues_nonneg 1)
    (fun h => hDetEv (by simp [← h]))
  have hpq : ev 0 ≠ ev 1 := by
    intro heq
    apply hNC
    have hD : Matrix.diagonal (fun i => (ev i : ℂ)) = (ev 0 : ℂ) • (1 : QMat) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [heq]
    have hMSc : M = (ev 0 : ℂ) • (1 : QMat) := by
      rw [hSpec, hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUu.2]
    rw [hMSc]
    exact Commute.smul_right (Commute.one_right _) _
  let R : QMat := Uᴴ * ((L 1)ᴴ * L 0) * U
  have hUU (X : QMat) : U * (Uᴴ * X) = X := by rw [← Matrix.mul_assoc, hUu.2, Matrix.one_mul]
  have hL1r (X : QMat) : L 1 * ((L 1)ᴴ * X) = X := by rw [← Matrix.mul_assoc, (hLu 1).2, Matrix.one_mul]
  have hL0r (X : QMat) : L 0 * ((L 0)ᴴ * X) = X := by rw [← Matrix.mul_assoc, (hLu 0).2, Matrix.one_mul]
  have hL1l (X : QMat) : (L 1)ᴴ * (L 1 * X) = X := by rw [← Matrix.mul_assoc, (hLu 1).1, Matrix.one_mul]
  have hL0l (X : QMat) : (L 0)ᴴ * (L 0 * X) = X := by rw [← Matrix.mul_assoc, (hLu 0).1, Matrix.one_mul]
  have hRu : Rᴴ * R = 1 ∧ R * Rᴴ = 1 := by
    constructor
    · simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        hUU, hL1r, hL0l, hUu.1]
    · simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        hUU, hL0r, hL1l, hUu.1]
  have hRback : (L 1)ᴴ * L 0 = U * R * Uᴴ := by
    calc
      (L 1)ᴴ * L 0 = (U * Uᴴ) * ((L 1)ᴴ * L 0) * (U * Uᴴ) := by rw [hUu.2, Matrix.one_mul, Matrix.mul_one]
      _ = U * R * Uᴴ := by simp only [R, Matrix.mul_assoc]
  have hb : R 0 1 ≠ 0 := by
    intro h01
    have h00 : R 0 0 * star (R 0 0) = 1 := by
      have h := congrFun (congrFun hRu.2 0) 0
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01] using h
    have h10 : R 1 0 = 0 := by
      have h := congrFun (congrFun hRu.1 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
      have hsub : star (R 1 0) * R 1 0 = 0 := by linear_combination h - h00
      have hre : Complex.normSq (R 1 0) = 0 := by
        have h1 := congrArg Complex.re hsub
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at h1
        exact h1
      exact Complex.normSq_eq_zero.mp hre
    apply hNC
    have hDcomm : Commute R (Matrix.diagonal (fun i => (ev i : ℂ))) := by
      show R * Matrix.diagonal _ = Matrix.diagonal _ * R
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, mul_comm]
    show ((L 1)ᴴ * L 0) * M = M * ((L 1)ᴴ * L 0)
    rw [hRback, hSpec]
    calc
      U * R * Uᴴ * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ)
          = U * (R * (Uᴴ * U) * Matrix.diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * R) * Uᴴ := by
              rw [hUu.1, Matrix.mul_one, hDcomm.eq]
      _ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) * R * Uᴴ := by
              rw [hUu.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ * (U * R * Uᴴ) := by
              simp only [Matrix.mul_assoc]
  have hBase := diag_nonflip_iff_trace_ne_zero (ev 0) (ev 1) hp hq hpq R hRu hb
  set D : QMat := Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)]
  have hSpecD : M = U * D * Uᴴ := by rwa [hD_eq]
  have hConjEq : ((L 1)ᴴ * L 0) * M * ((L 1)ᴴ * L 0)ᴴ = U * (R * D * Rᴴ) * Uᴴ := by
    rw [hRback, hSpecD, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have h1 : Uᴴ * U = 1 := hUu.1
    calc
      U * R * Uᴴ * (U * D * Uᴴ) * (U * (Rᴴ * Uᴴ))
          = U * R * (Uᴴ * U) * D * (Uᴴ * U) * Rᴴ * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (R * D * Rᴴ) * Uᴴ := by rw [h1, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hCommEq : Commute (((L 1)ᴴ * L 0) * M * ((L 1)ᴴ * L 0)ᴴ) M ↔ Commute (R * D * Rᴴ) D := by
    rw [hConjEq, hSpecD]
    constructor
    · intro hC
      show (R * D * Rᴴ) * D = D * (R * D * Rᴴ)
      have h0 : Uᴴ * (U * (R * D * Rᴴ) * Uᴴ * (U * D * Uᴴ)) * U =
          Uᴴ * (U * D * Uᴴ * (U * (R * D * Rᴴ) * Uᴴ)) * U :=
        congrArg (fun X : QMat => Uᴴ * X * U) hC.eq
      have hL : Uᴴ * (U * (R * D * Rᴴ) * Uᴴ * (U * D * Uᴴ)) * U = (R * D * Rᴴ) * D := by
        calc
          Uᴴ * (U * (R * D * Rᴴ) * Uᴴ * (U * D * Uᴴ)) * U
              = (Uᴴ * U) * (R * D * Rᴴ) * (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = (R * D * Rᴴ) * D := by rw [hUu.1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      have hR : Uᴴ * (U * D * Uᴴ * (U * (R * D * Rᴴ) * Uᴴ)) * U = D * (R * D * Rᴴ) := by
        calc
          Uᴴ * (U * D * Uᴴ * (U * (R * D * Rᴴ) * Uᴴ)) * U
              = (Uᴴ * U) * D * (Uᴴ * U) * (R * D * Rᴴ) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = D * (R * D * Rᴴ) := by rw [hUu.1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      rw [hL, hR] at h0
      exact h0
    · intro hC
      show U * (R * D * Rᴴ) * Uᴴ * (U * D * Uᴴ) = U * D * Uᴴ * (U * (R * D * Rᴴ) * Uᴴ)
      calc
        U * (R * D * Rᴴ) * Uᴴ * (U * D * Uᴴ)
            = U * ((R * D * Rᴴ) * (Uᴴ * U) * D) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D * (R * D * Rᴴ)) * Uᴴ := by rw [hUu.1, Matrix.mul_one, hC.eq]
        _ = U * D * (Uᴴ * U) * (R * D * Rᴴ) * Uᴴ := by rw [hUu.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * D * Uᴴ * (U * (R * D * Rᴴ) * Uᴴ) := by simp only [Matrix.mul_assoc]
  have hTrEq : (L 0 * M * (L 1)ᴴ).trace = (R * D).trace := by
    calc
      (L 0 * M * (L 1)ᴴ).trace = ((L 1)ᴴ * (L 0 * M)).trace := by rw [Matrix.trace_mul_comm]
      _ = (((L 1)ᴴ * L 0) * M).trace := by rw [Matrix.mul_assoc]
      _ = ((U * R * Uᴴ) * (U * D * Uᴴ)).trace := by rw [hRback, hSpecD]
      _ = (U * (R * (Uᴴ * U) * D) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (U * (R * D) * Uᴴ).trace := by rw [hUu.1, Matrix.mul_one]
      _ = (Uᴴ * (U * (R * D))).trace := by rw [Matrix.trace_mul_comm]
      _ = ((Uᴴ * U) * (R * D)).trace := by rw [← Matrix.mul_assoc]
      _ = (R * D).trace := by rw [hUu.1, Matrix.one_mul]
  rw [hCommEq, hTrEq]
  exact hBase

private lemma faithful_relClock_not_commute {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    ¬ Commute ((ctx.LA 1)ᴴ * ctx.LA 0) σ ∧ ¬ Commute ((ctx.LB 1)ᴴ * ctx.LB 0) τ := by
  have hRank4 := r1_1c_clocked_factor_rank4 ctx σ τ hσ hτ hDetσ hDetτ hω
  constructor
  · intro hComm
    have hEq : ctx.LA 0 * σ * (ctx.LA 0)ᴴ = ctx.LA 1 * σ * (ctx.LA 1)ᴴ := by
      have h1 : ctx.LA 1 * (((ctx.LA 1)ᴴ * ctx.LA 0) * σ) * (ctx.LA 0)ᴴ =
          ctx.LA 1 * (σ * ((ctx.LA 1)ᴴ * ctx.LA 0)) * (ctx.LA 0)ᴴ :=
        congrArg (fun X : QMat => ctx.LA 1 * X * (ctx.LA 0)ᴴ) hComm.eq
      simp only [Matrix.mul_assoc] at h1
      have hL : ctx.LA 1 * ((ctx.LA 1)ᴴ * (ctx.LA 0 * (σ * (ctx.LA 0)ᴴ))) =
          ctx.LA 0 * σ * (ctx.LA 0)ᴴ := by
        rw [← Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.one_mul, Matrix.mul_assoc]
      have hR : ctx.LA 1 * (σ * ((ctx.LA 1)ᴴ * (ctx.LA 0 * (ctx.LA 0)ᴴ))) =
          ctx.LA 1 * σ * (ctx.LA 1)ᴴ := by
        rw [(ctx.hLA_unit 0).2, Matrix.mul_one, Matrix.mul_assoc]
      rw [hL, hR] at h1
      exact h1
    have hPair : ((0 : Qubit), (0 : Qubit)) = (1, 1) := hRank4.1.injective hEq
    exact absurd (congrArg Prod.fst hPair) (by decide)
  · intro hComm
    have hEq : ctx.LB 0 * τ * (ctx.LB 0)ᴴ = ctx.LB 1 * τ * (ctx.LB 1)ᴴ := by
      have h1 : ctx.LB 1 * (((ctx.LB 1)ᴴ * ctx.LB 0) * τ) * (ctx.LB 0)ᴴ =
          ctx.LB 1 * (τ * ((ctx.LB 1)ᴴ * ctx.LB 0)) * (ctx.LB 0)ᴴ :=
        congrArg (fun X : QMat => ctx.LB 1 * X * (ctx.LB 0)ᴴ) hComm.eq
      simp only [Matrix.mul_assoc] at h1
      have hL : ctx.LB 1 * ((ctx.LB 1)ᴴ * (ctx.LB 0 * (τ * (ctx.LB 0)ᴴ))) =
          ctx.LB 0 * τ * (ctx.LB 0)ᴴ := by
        rw [← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.one_mul, Matrix.mul_assoc]
      have hR : ctx.LB 1 * (τ * ((ctx.LB 1)ᴴ * (ctx.LB 0 * (ctx.LB 0)ᴴ))) =
          ctx.LB 1 * τ * (ctx.LB 1)ᴴ := by
        rw [(ctx.hLB_unit 0).2, Matrix.mul_one, Matrix.mul_assoc]
      rw [hL, hR] at h1
      exact h1
    have hPair : ((0 : Qubit), (0 : Qubit)) = (1, 1) := hRank4.2.injective hEq
    exact absurd (congrArg Prod.fst hPair) (by decide)

/-- **THEOREM 1 (`nonflip_trace_iff`):**
Across EVERY finite nonempty bus `B` and EVERY faithful mixed–mixed `QuantumContext B`
(`ω = σ ⊗ₖ τ`, `σ, τ ⪰ 0`, `σ.det ≠ 0`, `τ.det ≠ 0`), cell `R1_1C_C1_CLOCK_NONFLIP_V2`
is equivalent to at least one site having nonzero cross-order clock trace. -/
theorem nonflip_trace_iff {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    R1_1CCell_ClockNonFlip_V2 ctx σ τ ↔
      (ctx.LA 0 * σ * (ctx.LA 1)ᴴ).trace ≠ 0 ∨ (ctx.LB 0 * τ * (ctx.LB 1)ᴴ).trace ≠ 0 := by
  have hNC := faithful_relClock_not_commute ctx σ τ hσ hτ hDetσ hDetτ hω
  unfold R1_1CCell_ClockNonFlip_V2 R1_1C_BothClockFlip relClockA1C relClockB1C
  rw [not_and_or]
  exact or_congr
    (qubit_nonflip_iff_trace_ne_zero σ hσ hDetσ ctx.LA ctx.hLA_unit hNC.1)
    (qubit_nonflip_iff_trace_ne_zero τ hτ hDetτ ctx.LB ctx.hLB_unit hNC.2)

end NonFlipTraceEquiv

/-! ## Section 2: Universal `ClockNonFlip` Local-Letter Cross-Order Population Annihilation -/

section NonFlipLocalLetterPop

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private lemma compressedEffect_trace_eq_sum_diag (ω : Matter) (W : Gate B) (r : Label B) (X : BusMat B) :
    (compressedEffect ω W r * X).trace =
      ∑ p : Path, (W * (ω ⊗ₖ X) * Wᴴ) (p, r) (p, r) := by
  rw [compressedEffect_trace_duality]
  set M : Gate B := W * (ω ⊗ₖ X) * Wᴴ
  have hDiag (p : Path) (y : Label B) :
      (((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) * M) (p, y) (p, y) =
        if y = r then M (p, r) (p, r) else 0 := by
    rw [Matrix.mul_apply]
    by_cases hy : y = r
    · subst hy
      rw [Finset.sum_eq_single (p, y)]
      · simp [Matrix.kroneckerMap_apply]
      · rintro ⟨p', y'⟩ _ hne
        have h0 : ((1 : Matter) ⊗ₖ Matrix.single y y (1 : ℂ)) (p, y) (p', y') = 0 := by
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
          by_cases hp : p = p'
          · subst hp
            have hy' : y ≠ y' := fun h => hne (by subst h; rfl)
            simp [hy']
          · simp [hp]
        rw [h0, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun ⟨p', y'⟩ _ => ?_
      have h0 : ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) (p, y) (p', y') = 0 := by
        simp [Matrix.kroneckerMap_apply, Ne.symm hy]
      rw [h0, zero_mul]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_prod_type, hDiag]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single r.1]
  · rw [Finset.sum_eq_single r.2]
    · simp
    · intro y _ hy; simp [Prod.ext_iff, hy]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => by simp [Prod.ext_iff, hx]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

omit [Nonempty B] in
private lemma sharedTemporalOp_conj_matUnit
    (LA LB : Qubit → QMat) (σ τ : QMat) (i j : Label B) :
    sharedTemporalOp LA LB * ((σ ⊗ₖ τ) ⊗ₖ matUnit i j) * (sharedTemporalOp LA LB)ᴴ =
      ((LA i.1 * σ * (LA j.1)ᴴ) ⊗ₖ (LB i.1 * τ * (LB j.1)ᴴ)) ⊗ₖ matUnit i j := by
  have hOrdL (c : Qubit) :
      orderProj (B := B) c * matUnit i j = if c = i.1 then matUnit i j else 0 := by
    ext x y
    by_cases h : x = i ∧ y = j <;> by_cases hc : c = i.1
    · rcases h with ⟨rfl, rfl⟩; subst hc; simp [orderProj, matUnit, Matrix.diagonal_mul]
    · rcases h with ⟨rfl, rfl⟩; simp [orderProj, matUnit, Matrix.diagonal_mul, hc, Ne.symm hc]
    · subst hc; simp [orderProj, matUnit, Matrix.diagonal_mul, h]
    · simp [orderProj, matUnit, Matrix.diagonal_mul, h, hc]
  have hOrdR (c : Qubit) :
      matUnit i j * (orderProj (B := B) c)ᴴ = if c = j.1 then matUnit i j else 0 := by
    have hHerm : (orderProj (B := B) c)ᴴ = orderProj (B := B) c := by
      ext x y
      by_cases h : y = x
      · subst h; by_cases hc : y.1 = c <;> simp [orderProj, Matrix.conjTranspose_apply, hc]
      · simp [orderProj, Matrix.conjTranspose_apply, h, Ne.symm h]
    rw [hHerm]
    ext x y
    by_cases h : x = i ∧ y = j <;> by_cases hc : c = j.1
    · rcases h with ⟨rfl, rfl⟩; subst hc; simp [orderProj, matUnit, Matrix.mul_diagonal]
    · rcases h with ⟨rfl, rfl⟩; simp [orderProj, matUnit, Matrix.mul_diagonal, hc, Ne.symm hc]
    · subst hc; simp [orderProj, matUnit, Matrix.mul_diagonal, h]
    · simp [orderProj, matUnit, Matrix.mul_diagonal, h, hc]
  unfold sharedTemporalOp
  rw [Matrix.conjTranspose_sum, Finset.mul_sum]
  rw [Finset.sum_eq_single j.1]
  · rw [Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_eq_single i.1]
    · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        hOrdL i.1, if_pos rfl, hOrdR j.1, if_pos rfl]
    · intro c _ hc
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        hOrdL c, if_neg hc, Matrix.zero_mul, Matrix.kronecker_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro c _ hc
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_assoc (orderProj c'), hOrdR c, if_neg hc, Matrix.mul_zero, Matrix.kronecker_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

omit [DecidableEq B] [Nonempty B] in
private lemma localLiftA_pop_factor
    (g : LocalGate B) (M_A M_B : QMat) (X : BusMat B) (r : Label B) :
    (∑ p : Path,
      (localLiftA g * ((M_A ⊗ₖ M_B) ⊗ₖ X) * (localLiftA g)ᴴ) (p, r) (p, r)) =
    M_B.trace *
      (∑ a : Qubit, (g * (M_A ⊗ₖ X) * gᴴ) (a, r) (a, r)) := by
  have hEntry (a b : Qubit) :
      (localLiftA g * ((M_A ⊗ₖ M_B) ⊗ₖ X) * (localLiftA g)ᴴ) ((a, b), r) ((a, b), r) =
      M_B b b * (g * (M_A ⊗ₖ X) * gᴴ) (a, r) (a, r) := by
    have hInner (a' b' : Qubit) (y : Label B) :
        (localLiftA g * ((M_A ⊗ₖ M_B) ⊗ₖ X)) ((a, b), r) ((a', b'), y) =
        M_B b b' * (g * (M_A ⊗ₖ X)) (a, r) (a', y) := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type, Finset.mul_sum]
      simp only [localLiftA_apply, Matrix.kroneckerMap_apply]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x1 _ => by ring
      · intro b1 _ hb1; refine Finset.sum_eq_zero fun x1 _ => by simp [Ne.symm hb1]
      · intro hm; exact (hm (Finset.mem_univ b)).elim
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    simp only [hInner, Matrix.conjTranspose_apply, localLiftA_apply]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun y _ => by
        rw [if_neg (Ne.symm hb'), zero_mul, star_zero, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ b)).elim
  simp only [Fintype.sum_prod_type, hEntry, Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

omit [DecidableEq B] [Nonempty B] in
private lemma localLiftB_pop_factor
    (h : LocalGate B) (M_A M_B : QMat) (X : BusMat B) (r : Label B) :
    (∑ p : Path,
      (localLiftB h * ((M_A ⊗ₖ M_B) ⊗ₖ X) * (localLiftB h)ᴴ) (p, r) (p, r)) =
    M_A.trace *
      (∑ b : Qubit, (h * (M_B ⊗ₖ X) * hᴴ) (b, r) (b, r)) := by
  have hEntry (a b : Qubit) :
      (localLiftB h * ((M_A ⊗ₖ M_B) ⊗ₖ X) * (localLiftB h)ᴴ) ((a, b), r) ((a, b), r) =
      M_A a a * (h * (M_B ⊗ₖ X) * hᴴ) (b, r) (b, r) := by
    have hInner (a' b' : Qubit) (y : Label B) :
        (localLiftB h * ((M_A ⊗ₖ M_B) ⊗ₖ X)) ((a, b), r) ((a', b'), y) =
        M_A a a' * (h * (M_B ⊗ₖ X)) (b, r) (b', y) := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      simp only [localLiftB_apply, Matrix.kroneckerMap_apply]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun x1 _ => by ring
      · intro a1 _ ha1
        refine Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun x1 _ => by simp [Ne.symm ha1]
      · intro hm; exact (hm (Finset.mem_univ a)).elim
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [hInner, Matrix.conjTranspose_apply, localLiftB_apply]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun y _ => by ring
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun y _ => by
        rw [if_neg (Ne.symm ha'), zero_mul, star_zero, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ a)).elim
  simp only [Fintype.sum_prod_type, hEntry, Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

private lemma trace_cross_swap_ne_zero (M : QMat) (hM : M.IsHermitian) (L : Qubit → QMat)
    (h01 : (L 0 * M * (L 1)ᴴ).trace ≠ 0) (c₁ c₂ : Qubit) (hne : c₁ ≠ c₂) :
    (L c₁ * M * (L c₂)ᴴ).trace ≠ 0 := by
  fin_cases c₁ <;> fin_cases c₂
  · exact (hne rfl).elim
  · exact h01
  · intro h10
    change (L 1 * M * (L 0)ᴴ).trace = 0 at h10
    apply h01
    have hAdj : (L 1 * M * (L 0)ᴴ)ᴴ = L 0 * M * (L 1)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hM.eq, Matrix.mul_assoc]
    rw [← hAdj, Matrix.trace_conjTranspose, h10, star_zero]
  · exact (hne rfl).elim

/-- **THEOREM 2 (`nonflip_letter_pop_zero`):**
Across EVERY finite nonempty bus `B`, EVERY faithful mixed–mixed Strict-B2 `QuantumContext B`,
EVERY cross-order non-edge `(i, j)` (`i.1 ≠ j.1`, `H j i = 0`), and EVERY output label `r : Label B`:
- Under `NonFlipB`, EVERY `.siteA` letter `g` (`localLiftA g ∈ ctx.G`) satisfies individual-output
  clocked cross-order population annihilation;
- Symmetrically, under `NonFlipA`, EVERY `.siteB` letter `h` (`localLiftB h ∈ ctx.G`) satisfies
  individual-output clocked cross-order population annihilation. -/
theorem nonflip_letter_pop_zero
    (ctx : QuantumContext B) (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (H : BusMat B)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hCross : i.1 ≠ j.1) (hNonEdge : H j i = 0) (r : Label B) :
    (¬ Commute (((ctx.LB 1)ᴴ * ctx.LB 0) * τ * ((ctx.LB 1)ᴴ * ctx.LB 0)ᴴ) τ →
      ∀ g : LocalGate B, localLiftA g ∈ ctx.G →
        (∑ a : Qubit,
          (g * ((ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ) ⊗ₖ matUnit i j) * gᴴ) (a, r) (a, r)) = 0) ∧
    (¬ Commute (((ctx.LA 1)ᴴ * ctx.LA 0) * σ * ((ctx.LA 1)ᴴ * ctx.LA 0)ᴴ) σ →
      ∀ h : LocalGate B, localLiftB h ∈ ctx.G →
        (∑ b : Qubit,
          (h * ((ctx.LB i.1 * τ * (ctx.LB j.1)ᴴ) ⊗ₖ matUnit i j) * hᴴ) (b, r) (b, r)) = 0) := by
  have hij : i ≠ j := fun h => hCross (congrArg Prod.fst h)
  have hKerE : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) := by
    rw [hKer]
    refine ⟨fun k => by
      simp only [matUnit]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki], ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp [hNonEdge]
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    · intro y _ hy; refine Finset.sum_eq_zero fun x _ => by simp [hy]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  have hNC := faithful_relClock_not_commute ctx σ τ hσ hτ hDetσ hDetτ hω
  constructor
  · intro hNFB g hg
    have hTr01 : (ctx.LB 0 * τ * (ctx.LB 1)ᴴ).trace ≠ 0 :=
      (qubit_nonflip_iff_trace_ne_zero τ hτ hDetτ ctx.LB ctx.hLB_unit hNC.2).mp hNFB
    have hTrNe : (ctx.LB i.1 * τ * (ctx.LB j.1)ᴴ).trace ≠ 0 :=
      trace_cross_swap_ne_zero τ hτ.isHermitian ctx.LB hTr01 i.1 j.1 hCross
    have hMem : localLiftA g * sharedTemporalOp ctx.LA ctx.LB ∈ ctx.G :=
      ctx.hG_mul _ hg _ ctx.hD_mem
    have hPop := (ctx.hAnn _ hMem (matUnit i j) hKerE).2 r
    rw [compressedEffect_trace_eq_sum_diag, hω] at hPop
    have hAssoc :
        (localLiftA g * sharedTemporalOp ctx.LA ctx.LB) * ((σ ⊗ₖ τ) ⊗ₖ matUnit i j) *
          (localLiftA g * sharedTemporalOp ctx.LA ctx.LB)ᴴ =
        localLiftA g * (sharedTemporalOp ctx.LA ctx.LB * ((σ ⊗ₖ τ) ⊗ₖ matUnit i j) *
          (sharedTemporalOp ctx.LA ctx.LB)ᴴ) * (localLiftA g)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, sharedTemporalOp_conj_matUnit, localLiftA_pop_factor] at hPop
    exact (mul_eq_zero.mp hPop).resolve_left hTrNe
  · intro hNFA h hh
    have hTr01 : (ctx.LA 0 * σ * (ctx.LA 1)ᴴ).trace ≠ 0 :=
      (qubit_nonflip_iff_trace_ne_zero σ hσ hDetσ ctx.LA ctx.hLA_unit hNC.1).mp hNFA
    have hTrNe : (ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ).trace ≠ 0 :=
      trace_cross_swap_ne_zero σ hσ.isHermitian ctx.LA hTr01 i.1 j.1 hCross
    have hMem : localLiftB h * sharedTemporalOp ctx.LA ctx.LB ∈ ctx.G :=
      ctx.hG_mul _ hh _ ctx.hD_mem
    have hPop := (ctx.hAnn _ hMem (matUnit i j) hKerE).2 r
    rw [compressedEffect_trace_eq_sum_diag, hω] at hPop
    have hAssoc :
        (localLiftB h * sharedTemporalOp ctx.LA ctx.LB) * ((σ ⊗ₖ τ) ⊗ₖ matUnit i j) *
          (localLiftB h * sharedTemporalOp ctx.LA ctx.LB)ᴴ =
        localLiftB h * (sharedTemporalOp ctx.LA ctx.LB * ((σ ⊗ₖ τ) ⊗ₖ matUnit i j) *
          (sharedTemporalOp ctx.LA ctx.LB)ᴴ) * (localLiftB h)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, sharedTemporalOp_conj_matUnit, localLiftB_pop_factor] at hPop
    exact (mul_eq_zero.mp hPop).resolve_left hTrNe

end NonFlipLocalLetterPop

/-! ## Section 3: Exact `ℚ(i)` Full-`QuantumContext` Abstract `⟨T, D⟩` Countermodel INSIDE
`R1_1C_C1_CLOCK_NONFLIP_V2` (`FS13` Obstruction) -/

section NonFlipCountermodel

private abbrev L3 := Label (Fin 3)
private abbrev B3 := BusMat (Fin 3)
private abbrev G3 := Gate (Fin 3)

private def nfSigma : QMat := Matrix.of ![![(4 / 5 : ℂ), 0], ![0, (1 / 5 : ℂ)]]
private def nfTau : QMat := nfSigma
private def nfOmegaMat : Matter := nfSigma ⊗ₖ nfTau

private def nfL0 : QMat := Matrix.of ![![(3 / 5 : ℂ), (4 / 5 : ℂ)], ![(4 / 5 : ℂ), (-3 / 5 : ℂ)]]
private def nfL1 : QMat := Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]
private def nfLA : Qubit → QMat := fun c => if c = 0 then nfL0 else nfL1
private def nfLB : Qubit → QMat := nfLA

/-- Exact rational Bell-of-`U_C` orthogonal projectors `B[0], B[1], B[2], B[3]` (`ZERO` square roots!). -/
private def nfProj (k : Fin 4) : Matter :=
  match k with
  | 0 => Matrix.of fun p q : Path =>
      match p, q with
      | (0, 0), (0, 0) | (1, 1), (1, 1) => (9 / 50 : ℂ)
      | (0, 0), (1, 1) | (1, 1), (0, 0) => (-9 / 50 : ℂ)
      | (0, 0), (0, 1) | (0, 0), (1, 0) | (0, 1), (0, 0) | (1, 0), (0, 0) => (6 / 25 : ℂ)
      | (1, 1), (0, 1) | (1, 1), (1, 0) | (0, 1), (1, 1) | (1, 0), (1, 1) => (-6 / 25 : ℂ)
      | (0, 1), (0, 1) | (0, 1), (1, 0) | (1, 0), (0, 1) | (1, 0), (1, 0) => (8 / 25 : ℂ)
  | 1 => Matrix.of fun p q : Path =>
      match p, q with
      | (0, 0), (0, 0) | (0, 0), (1, 1) | (1, 1), (0, 0) | (1, 1), (1, 1) => (1 / 2 : ℂ)
      | _, _ => 0
  | 2 => Matrix.of fun p q : Path =>
      match p, q with
      | (0, 0), (0, 0) | (1, 1), (1, 1) => (8 / 25 : ℂ)
      | (0, 0), (1, 1) | (1, 1), (0, 0) => (-8 / 25 : ℂ)
      | (0, 0), (0, 1) | (0, 0), (1, 0) | (0, 1), (0, 0) | (1, 0), (0, 0) => (-6 / 25 : ℂ)
      | (1, 1), (0, 1) | (1, 1), (1, 0) | (0, 1), (1, 1) | (1, 0), (1, 1) => (6 / 25 : ℂ)
      | (0, 1), (0, 1) | (0, 1), (1, 0) | (1, 0), (0, 1) | (1, 0), (1, 0) => (9 / 50 : ℂ)
  | 3 => Matrix.of fun p q : Path =>
      match p, q with
      | (0, 1), (0, 1) | (1, 0), (1, 0) => (1 / 2 : ℂ)
      | (0, 1), (1, 0) | (1, 0), (0, 1) => (-1 / 2 : ℂ)
      | _, _ => 0

private lemma nfProj_herm (k : Fin 4) : (nfProj k)ᴴ = nfProj k := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases k <;> fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [nfProj, Matrix.conjTranspose_apply]

private lemma nfProj_mul (j k : Fin 4) :
    nfProj j * nfProj k = if j = k then nfProj j else 0 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases j <;> fin_cases k <;> fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [nfProj, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

private lemma nfProj_sum_one :
    nfProj 0 + nfProj 1 + nfProj 2 + nfProj 3 = (1 : Matter) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [nfProj] <;> norm_num

private lemma nfProj_omega_cross_zero (k : Fin 4) (hk : k ≠ 3) :
    nfProj 3 * nfOmegaMat * nfProj k = 0 ∧ nfProj k * nfOmegaMat * nfProj 3 = 0 := by
  constructor <;> (
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases k
    · fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [nfProj, nfOmegaMat, nfSigma, nfTau, Matrix.mul_apply, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
    · fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [nfProj, nfOmegaMat, nfSigma, nfTau, Matrix.mul_apply, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two]
    · fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [nfProj, nfOmegaMat, nfSigma, nfTau, Matrix.mul_apply, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
    · exact (hk rfl).elim)

private lemma nfL0_kron_eq :
    nfL0 ⊗ₖ nfL0 = nfProj 0 + nfProj 1 - nfProj 2 - nfProj 3 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [nfL0, nfProj, Matrix.kroneckerMap_apply] <;> norm_num

private lemma nfL1_kron_eq :
    nfL1 ⊗ₖ nfL1 = nfProj 0 - nfProj 1 + nfProj 2 - nfProj 3 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [nfL1, nfProj, Matrix.kroneckerMap_apply] <;> norm_num

private def nfBlockGate (U0 U1 U2 U3 : B3) : G3 :=
  nfProj 0 ⊗ₖ U0 + nfProj 1 ⊗ₖ U1 + nfProj 2 ⊗ₖ U2 + nfProj 3 ⊗ₖ U3

private lemma nfBlockGate_mul (U0 U1 U2 U3 V0 V1 V2 V3 : B3) :
    nfBlockGate U0 U1 U2 U3 * nfBlockGate V0 V1 V2 V3 =
      nfBlockGate (U0 * V0) (U1 * V1) (U2 * V2) (U3 * V3) := by
  unfold nfBlockGate
  simp [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, nfProj_mul]

private lemma nfBlockGate_conjTranspose (U0 U1 U2 U3 : B3) :
    (nfBlockGate U0 U1 U2 U3)ᴴ = nfBlockGate U0ᴴ U1ᴴ U2ᴴ U3ᴴ := by
  unfold nfBlockGate
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, nfProj_herm]

private lemma nfBlockGate_one : nfBlockGate 1 1 1 1 = (1 : G3) := by
  unfold nfBlockGate
  rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker,
    nfProj_sum_one, Matrix.one_kronecker_one]

private lemma nfBlockGate_partialTraceRight (U0 U1 U2 U3 : B3) (X : B3) :
    partialTraceRight (nfBlockGate U0 U1 U2 U3 * (nfOmegaMat ⊗ₖ X) * (nfBlockGate U0 U1 U2 U3)ᴴ) =
      (U0 * X * U0ᴴ).trace • (nfProj 0 * nfOmegaMat * nfProj 0) +
      (U0 * X * U1ᴴ).trace • (nfProj 0 * nfOmegaMat * nfProj 1) +
      (U0 * X * U2ᴴ).trace • (nfProj 0 * nfOmegaMat * nfProj 2) +
      (U1 * X * U0ᴴ).trace • (nfProj 1 * nfOmegaMat * nfProj 0) +
      (U1 * X * U1ᴴ).trace • (nfProj 1 * nfOmegaMat * nfProj 1) +
      (U1 * X * U2ᴴ).trace • (nfProj 1 * nfOmegaMat * nfProj 2) +
      (U2 * X * U0ᴴ).trace • (nfProj 2 * nfOmegaMat * nfProj 0) +
      (U2 * X * U1ᴴ).trace • (nfProj 2 * nfOmegaMat * nfProj 1) +
      (U2 * X * U2ᴴ).trace • (nfProj 2 * nfOmegaMat * nfProj 2) +
      (U3 * X * U3ᴴ).trace • (nfProj 3 * nfOmegaMat * nfProj 3) := by
  have hPtrKron (A : Matter) (Y : B3) : partialTraceRight (A ⊗ₖ Y) = Y.trace • A := by
    ext p q
    simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.trace,
      Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hPtrAdd (A B : G3) : partialTraceRight (A + B) = partialTraceRight A + partialTraceRight B := by
    ext p q; simp [partialTraceRight, Finset.sum_add_distrib]
  have hz03 := nfProj_omega_cross_zero 0 (by decide)
  have hz13 := nfProj_omega_cross_zero 1 (by decide)
  have hz23 := nfProj_omega_cross_zero 2 (by decide)
  rw [nfBlockGate_conjTranspose]
  unfold nfBlockGate
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    hPtrAdd, hPtrKron, hz03.1, hz03.2, hz13.1, hz13.2, hz23.1, hz23.2, smul_zero, add_zero, zero_add]
  abel

private lemma nfBlockGate_compressedEffect (U0 U1 U2 U3 : B3) (k : L3) :
    compressedEffect nfOmegaMat (nfBlockGate U0 U1 U2 U3) k =
      ((nfProj 0 * nfOmegaMat).trace • (U0ᴴ * Matrix.single k k (1 : ℂ) * U0)) +
      ((nfProj 1 * nfOmegaMat).trace • (U1ᴴ * Matrix.single k k (1 : ℂ) * U1)) +
      ((nfProj 2 * nfOmegaMat).trace • (U2ᴴ * Matrix.single k k (1 : ℂ) * U2)) +
      ((nfProj 3 * nfOmegaMat).trace • (U3ᴴ * Matrix.single k k (1 : ℂ) * U3)) := by
  have hQuad :
      (nfBlockGate U0 U1 U2 U3)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
        nfBlockGate U0 U1 U2 U3 =
      nfBlockGate (U0ᴴ * Matrix.single k k 1 * U0) (U1ᴴ * Matrix.single k k 1 * U1)
        (U2ᴴ * Matrix.single k k 1 * U2) (U3ᴴ * Matrix.single k k 1 * U3) := by
    have hMid :
        ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) =
          nfBlockGate (Matrix.single k k 1) (Matrix.single k k 1)
            (Matrix.single k k 1) (Matrix.single k k 1) := by
      unfold nfBlockGate
      rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker, nfProj_sum_one]
    rw [nfBlockGate_conjTranspose, hMid, nfBlockGate_mul, nfBlockGate_mul]
  ext a b
  unfold compressedEffect
  rw [hQuad]
  simp only [nfBlockGate, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [mul_add, Finset.sum_add_distrib]
  have hTerm (P : Matter) (c : ℂ) :
      (∑ p : Path, ∑ q : Path, nfOmegaMat p q * (P q p * c)) =
        (∑ q : Path, ∑ p : Path, P q p * nfOmegaMat p q) * c := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hTerm, hTerm, hTerm, hTerm]

private def nfIn01 (x : L3) : Bool := x.1 == 0 && (x.2 == 0 || x.2 == 1)

private def nfR01 : B3 := fun i j =>
  if i = (0, 0) ∧ j = (0, 0) then (7 / 25 : ℂ) * Complex.I
  else if i = (0, 0) ∧ j = (0, 1) then (24 / 25 : ℂ) * Complex.I
  else if i = (0, 1) ∧ j = (0, 0) then (24 / 25 : ℂ) * Complex.I
  else if i = (0, 1) ∧ j = (0, 1) then (-7 / 25 : ℂ) * Complex.I
  else if i = j then 1 else 0

private def nfSwap25Equiv : L3 ≃ L3 where
  toFun x := if x = (0, 2) then (1, 2) else if x = (1, 2) then (0, 2) else x
  invFun x := if x = (0, 2) then (1, 2) else if x = (1, 2) then (0, 2) else x
  left_inv x := by rcases x with ⟨q, b⟩; fin_cases q <;> fin_cases b <;> rfl
  right_inv x := by rcases x with ⟨q, b⟩; fin_cases q <;> fin_cases b <;> rfl

private def nfPsiCycleEquiv : L3 ≃ L3 where
  toFun x := if x = (0, 0) then (0, 2) else if x = (0, 2) then (1, 2)
    else if x = (1, 2) then (0, 0) else x
  invFun x := if x = (0, 2) then (0, 0) else if x = (1, 2) then (0, 2)
    else if x = (0, 0) then (1, 2) else x
  left_inv x := by rcases x with ⟨q, b⟩; fin_cases q <;> fin_cases b <;> rfl
  right_inv x := by rcases x with ⟨q, b⟩; fin_cases q <;> fin_cases b <;> rfl

private def nfPermMat (π : L3 ≃ L3) : B3 := fun i j => if i = π j then 1 else 0
private def nfSwap25 : B3 := nfPermMat nfSwap25Equiv
private def nfUbm : B3 := fun i j =>
  if i = (0, 0) ∧ j = (0, 0) then (7 / 25 : ℂ) * Complex.I
  else if i = (0, 0) ∧ j = (0, 1) then (24 / 25 : ℂ) * Complex.I
  else if i = (0, 1) ∧ j = (0, 0) then (24 / 25 : ℂ) * Complex.I
  else if i = (0, 1) ∧ j = (0, 1) then (-7 / 25 : ℂ) * Complex.I
  else if i = nfSwap25Equiv j then 1 else 0
private def nfUpsi : B3 := nfPermMat nfPsiCycleEquiv

private def nfCounterT : G3 := nfBlockGate nfSwap25 nfUbm nfSwap25 nfUpsi
private def nfCounterH : B3 := matUnit (0, 0) (0, 1) + matUnit (0, 1) (0, 0)
private def nfCounterF : L3 → ℂ := fun x =>
  if x = (0, 0) ∨ x = (0, 1) ∨ x = (1, 2) then 1 else -1
private def nfZord : B3 := Matrix.diagonal fun x : L3 => if x.1 = 0 then (1 : ℂ) else -1

private lemma nfR01_props :
    nfR01ᴴ * nfR01 = 1 ∧ nfR01 * nfR01ᴴ = 1 ∧
    (∀ i j, nfIn01 i = true → nfIn01 j = true → nfR01ᴴ i j = -nfR01 i j) ∧
    (∀ i j, nfIn01 i = true → nfIn01 j = true → (nfR01 * nfR01) i j = if i = j then -1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [nfR01, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three, map_div₀, map_mul, map_ofNat,
        Complex.conj_I] <;> ring_nf <;> simp [Complex.I_sq]
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [nfR01, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three, map_div₀, map_mul, map_ofNat,
        Complex.conj_I] <;> ring_nf <;> simp [Complex.I_sq]
  · intro ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [nfIn01, nfR01, Matrix.conjTranspose_apply] at h1 h2 ⊢
  · intro ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [nfIn01, nfR01, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three] at h1 h2 ⊢ <;> ring_nf <;> simp [Complex.I_sq]

private lemma nfUbm_eq_mul : nfUbm = nfSwap25 * nfR01 := by
  ext ⟨q1, b1⟩ ⟨q2, b2⟩
  fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
    simp [nfUbm, nfSwap25, nfR01, nfPermMat, nfSwap25Equiv, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]

/-- Algebraic subgroup `NonFlipBellGroup ⊆ U(ℂ⁴ ⊗ ℂ⁶)` containing `nfCounterT`, `nfCounterTᴴ`,
and `sharedTemporalOp nfLA nfLB`. -/
def NonFlipBellGroup : Set G3 :=
  { g | ∃ (U0 U1 U2 U3 : B3),
    (U0ᴴ * U0 = 1 ∧ U0 * U0ᴴ = 1) ∧
    (U1ᴴ * U1 = 1 ∧ U1 * U1ᴴ = 1) ∧
    (U2ᴴ * U2 = 1 ∧ U2 * U2ᴴ = 1) ∧
    (U3ᴴ * U3 = 1 ∧ U3 * U3ᴴ = 1) ∧
    (∃ (π σ : L3 ≃ L3) (s0 s2 : ℂ) (d0 d1 d2 d3 : L3 → ℂ),
      (∀ x, nfIn01 (π x) = nfIn01 x) ∧
      (∀ i j, nfIn01 i ≠ nfIn01 j → U0 i j = 0 ∧ U1 i j = 0 ∧ U2 i j = 0) ∧
      (∀ i j, nfIn01 i = true → nfIn01 j = true → U0 i j = if i = j then s0 else 0) ∧
      (∀ i j, nfIn01 i = true → nfIn01 j = true → U2 i j = if i = j then s2 else 0) ∧
      ((∃ s1 : ℂ, star s1 * s1 = 1 ∧ ∀ i j, nfIn01 i = true → nfIn01 j = true →
          U1 i j = if i = j then s1 else 0) ∨
       (∃ s1 : ℂ, star s1 * s1 = 1 ∧ ∀ i j, nfIn01 i = true → nfIn01 j = true →
          U1 i j = s1 * nfR01 i j)) ∧
      (∀ i j, nfIn01 i = false → nfIn01 j = false → U0 i j = if i = π j then d0 j else 0) ∧
      (∀ i j, nfIn01 i = false → nfIn01 j = false → U1 i j = if i = π j then d1 j else 0) ∧
      (∀ i j, nfIn01 i = false → nfIn01 j = false → U2 i j = if i = π j then d2 j else 0) ∧
      (∀ i j, U3 i j = if i = σ j then d3 j else 0)) ∧
    g = nfBlockGate U0 U1 U2 U3 }

private lemma nf_monomial_unitary (π : L3 ≃ L3) (d : L3 → ℂ) (hd : ∀ j, star (d j) * d j = 1)
    (U : B3) (hU : ∀ i j, U i j = if i = π j then d j else 0) :
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  have hd' (j : L3) : d j * star (d j) = 1 := by rw [mul_comm]; exact hd j
  constructor
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hU]
    rw [Finset.sum_eq_single (π i)]
    · by_cases hij : i = j
      · subst hij; simpa [Complex.star_def] using hd i
      · have hne : π i ≠ π j := fun h => hij (π.injective h)
        simp [hij, hne]
    · intro k _ hk; rw [if_neg hk, star_zero, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hU]
    rw [Finset.sum_eq_single (π.symm i)]
    · by_cases hij : i = j
      · subst hij; simpa [Complex.star_def] using hd' (π.symm i)
      · have hne : j ≠ π (π.symm i) := by simpa using Ne.symm hij
        rw [if_pos (by simp), if_neg hne, star_zero, mul_zero, if_neg hij]
    · intro k _ hk
      have hne : i ≠ π k := fun h => hk (by simp [h])
      rw [if_neg hne, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma nf_mul_unitary_pair {A B : B3}
    (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) (hB : Bᴴ * B = 1 ∧ B * Bᴴ = 1) :
    (A * B)ᴴ * (A * B) = 1 ∧ (A * B) * (A * B)ᴴ = 1 := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A B, hA.1,
      Matrix.one_mul, hB.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B Bᴴ Aᴴ, hB.2,
      Matrix.one_mul, hA.2]

private lemma nonFlipBellGroup_unit : ∀ g ∈ NonFlipBellGroup, gᴴ * g = 1 ∧ g * gᴴ = 1 := by
  rintro g ⟨U0, U1, U2, U3, h0, h1, h2, h3, _, rfl⟩
  exact ⟨by rw [nfBlockGate_conjTranspose, nfBlockGate_mul, h0.1, h1.1, h2.1, h3.1, nfBlockGate_one],
         by rw [nfBlockGate_conjTranspose, nfBlockGate_mul, h0.2, h1.2, h2.2, h3.2, nfBlockGate_one]⟩

private lemma nonFlipBellGroup_one : (1 : G3) ∈ NonFlipBellGroup := by
  refine ⟨1, 1, 1, 1, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩,
    ⟨Equiv.refl L3, Equiv.refl L3, 1, 1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1,
      fun _ => rfl,
      fun i j hne => by
        have hij : i ≠ j := fun h => hne (by rw [h])
        simp [hij],
      fun i j _ _ => by simp [Matrix.one_apply],
      fun i j _ _ => by simp [Matrix.one_apply],
      Or.inl ⟨1, by simp, fun i j _ _ => by simp [Matrix.one_apply]⟩,
      fun i j _ _ => by simp [Matrix.one_apply],
      fun i j _ _ => by simp [Matrix.one_apply],
      fun i j _ _ => by simp [Matrix.one_apply],
      fun i j => by simp [Matrix.one_apply]⟩, nfBlockGate_one.symm⟩

private lemma star_mul_self_one_mul {s t : ℂ} (hs : star s * s = 1) (ht : star t * t = 1) :
    star (s * t) * (s * t) = 1 := by
  rw [star_mul]
  calc
    star t * star s * (s * t) = (star s * s) * (star t * t) := by ring
    _ = 1 := by rw [hs, ht, mul_one]

private lemma nonFlipBellGroup_mul :
    ∀ g ∈ NonFlipBellGroup, ∀ h ∈ NonFlipBellGroup, g * h ∈ NonFlipBellGroup := by
  rintro g ⟨U0, U1, U2, U3, hU0, hU1, hU2, hU3,
    ⟨π, σ, s0, s2, d0, d1, d2, d3, hπ, hUblk, hU0_01, hU2_01, hU1_01, hU0_off, hU1_off, hU2_off, hU3_m⟩, rfl⟩
  rintro h ⟨V0, V1, V2, V3, hV0, hV1, hV2, hV3,
    ⟨π', σ', t0, t2, e0, e1, e2, e3, hπ', hVblk, hV0_01, hV2_01, hV1_01, hV0_off, hV1_off, hV2_off, hV3_m⟩, rfl⟩
  have hBlkMul (A B : B3) (hA : ∀ i j, nfIn01 i ≠ nfIn01 j → A i j = 0)
      (hB : ∀ i j, nfIn01 i ≠ nfIn01 j → B i j = 0) :
      ∀ i j, nfIn01 i ≠ nfIn01 j → (A * B) i j = 0 := by
    intro i j hij
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : nfIn01 i = nfIn01 k
    · rw [hB k j (hki ▸ hij), mul_zero]
    · rw [hA i k hki, zero_mul]
  have hOffMul (A B : B3) (f g : L3 → ℂ)
      (hAblk : ∀ i j, nfIn01 i ≠ nfIn01 j → A i j = 0)
      (hA : ∀ i j, nfIn01 i = false → nfIn01 j = false → A i j = if i = π j then f j else 0)
      (hB : ∀ i j, nfIn01 i = false → nfIn01 j = false → B i j = if i = π' j then g j else 0)
      (i j : L3) (hi : nfIn01 i = false) (hj : nfIn01 j = false) :
      (A * B) i j = if i = π (π' j) then f (π' j) * g j else 0 := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single (π' j)]
    · have hk : nfIn01 (π' j) = false := by rw [hπ', hj]
      rw [hA i (π' j) hi hk, hB (π' j) j hk hj]; simp
    · intro k _ hkne
      by_cases hk : nfIn01 k = false
      · rw [hB k j hk hj, if_neg hkne, mul_zero]
      · have hkt : nfIn01 k = true := Bool.eq_true_of_not_eq_false hk
        rw [hAblk i k (by rw [hi, hkt]; decide), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have h01ScalarMul (A B : B3) (s t : ℂ)
      (hAblk : ∀ i j, nfIn01 i ≠ nfIn01 j → A i j = 0)
      (hA : ∀ i j, nfIn01 i = true → nfIn01 j = true → A i j = if i = j then s else 0)
      (hB : ∀ i j, nfIn01 i = true → nfIn01 j = true → B i j = if i = j then t else 0)
      (i j : L3) (hi : nfIn01 i = true) (hj : nfIn01 j = true) :
      (A * B) i j = if i = j then s * t else 0 := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · rw [hA i i hi hi, hB i j hi hj]; simp
    · intro k _ hki
      by_cases hk : nfIn01 k = true
      · rw [hA i k hi hk, if_neg (Ne.symm hki), zero_mul]
      · rw [hAblk i k (by rw [hi, Bool.eq_false_iff.mpr hk]; decide), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have h1_01 :
      (∃ s : ℂ, star s * s = 1 ∧ ∀ i j, nfIn01 i = true → nfIn01 j = true →
          (U1 * V1) i j = if i = j then s else 0) ∨
      (∃ s : ℂ, star s * s = 1 ∧ ∀ i j, nfIn01 i = true → nfIn01 j = true →
          (U1 * V1) i j = s * nfR01 i j) := by
    rcases hU1_01 with ⟨s1, hs1, hU1s⟩ | ⟨s1, hs1, hU1r⟩ <;>
    rcases hV1_01 with ⟨t1, ht1, hV1s⟩ | ⟨t1, ht1, hV1r⟩
    · exact Or.inl ⟨s1 * t1, star_mul_self_one_mul hs1 ht1,
        h01ScalarMul U1 V1 s1 t1 (fun i j h => (hUblk i j h).2.1) hU1s hV1s⟩
    · refine Or.inr ⟨s1 * t1, star_mul_self_one_mul hs1 ht1, fun i j hi hj => ?_⟩
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single i]
      · rw [hU1s i i hi hi, hV1r i j hi hj]; simp [mul_assoc]
      · intro k _ hki
        by_cases hk : nfIn01 k = true
        · rw [hU1s i k hi hk, if_neg (Ne.symm hki), zero_mul]
        · rw [(hUblk i k (by rw [hi, Bool.eq_false_iff.mpr hk]; decide)).2.1, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · refine Or.inr ⟨s1 * t1, star_mul_self_one_mul hs1 ht1, fun i j hi hj => ?_⟩
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single j]
      · rw [hU1r i j hi hj, hV1s j j hj hj]; simp; ring
      · intro k _ hkj
        by_cases hk : nfIn01 k = true
        · rw [hV1s k j hk hj, if_neg hkj, mul_zero]
        · rw [(hVblk k j (by rw [hj, Bool.eq_false_iff.mpr hk]; decide)).2.1, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · refine Or.inl ⟨-(s1 * t1), by rw [star_neg, neg_mul_neg]; exact star_mul_self_one_mul hs1 ht1,
        fun i j hi hj => ?_⟩
      have hSq := nfR01_props.2.2.2 i j hi hj
      have hMulEq : (U1 * V1) i j = (s1 * t1) * (nfR01 * nfR01) i j := by
        simp only [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : nfIn01 k = true
        · rw [hU1r i k hi hk, hV1r k j hk hj]; ring
        · have hR0 : nfR01 i k = 0 := by
            rcases i with ⟨qi, bi⟩; rcases k with ⟨qk, bk⟩
            fin_cases qi <;> fin_cases bi <;> fin_cases qk <;> fin_cases bk <;>
              simp [nfIn01, nfR01] at hi hk ⊢
          rw [(hUblk i k (by rw [hi, Bool.eq_false_iff.mpr hk]; decide)).2.1, hR0]; ring
      rw [hMulEq, hSq]; split_ifs <;> ring
  refine ⟨U0 * V0, U1 * V1, U2 * V2, U3 * V3,
    nf_mul_unitary_pair hU0 hV0, nf_mul_unitary_pair hU1 hV1,
    nf_mul_unitary_pair hU2 hV2, nf_mul_unitary_pair hU3 hV3,
    ⟨π'.trans π, σ'.trans σ, s0 * t0, s2 * t2,
      fun j => d0 (π' j) * e0 j, fun j => d1 (π' j) * e1 j,
      fun j => d2 (π' j) * e2 j, fun j => d3 (σ' j) * e3 j,
      fun x => by simp [Equiv.trans_apply, hπ, hπ'],
      fun i j hij => ⟨hBlkMul U0 V0 (fun a b h => (hUblk a b h).1) (fun a b h => (hVblk a b h).1) i j hij,
        hBlkMul U1 V1 (fun a b h => (hUblk a b h).2.1) (fun a b h => (hVblk a b h).2.1) i j hij,
        hBlkMul U2 V2 (fun a b h => (hUblk a b h).2.2) (fun a b h => (hVblk a b h).2.2) i j hij⟩,
      h01ScalarMul U0 V0 s0 t0 (fun i j h => (hUblk i j h).1) hU0_01 hV0_01,
      h01ScalarMul U2 V2 s2 t2 (fun i j h => (hUblk i j h).2.2) hU2_01 hV2_01,
      h1_01,
      hOffMul U0 V0 d0 e0 (fun i j h => (hUblk i j h).1) hU0_off hV0_off,
      hOffMul U1 V1 d1 e1 (fun i j h => (hUblk i j h).2.1) hU1_off hV1_off,
      hOffMul U2 V2 d2 e2 (fun i j h => (hUblk i j h).2.2) hU2_off hV2_off,
      fun i j => by
        simp only [Matrix.mul_apply, hU3_m, hV3_m, Equiv.trans_apply]
        rw [Finset.sum_eq_single (σ' j)]
        · simp
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim⟩,
    nfBlockGate_mul U0 U1 U2 U3 V0 V1 V2 V3⟩

private lemma nonFlipBellGroup_adj : ∀ g ∈ NonFlipBellGroup, gᴴ ∈ NonFlipBellGroup := by
  rintro g ⟨U0, U1, U2, U3, hU0, hU1, hU2, hU3,
    ⟨π, σ, s0, s2, d0, d1, d2, d3, hπ, hUblk, hU0_01, hU2_01, hU1_01, hU0_off, hU1_off, hU2_off, hU3_m⟩, rfl⟩
  have hπSymm (x : L3) : nfIn01 (π.symm x) = nfIn01 x := by
    have h := hπ (π.symm x); simpa using h.symm
  have hAdjUnit (A : B3) (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) : Aᴴᴴ * Aᴴ = 1 ∧ Aᴴ * Aᴴᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact ⟨hA.2, hA.1⟩
  have hAdj1_01 :
      (∃ s : ℂ, star s * s = 1 ∧ ∀ i j, nfIn01 i = true → nfIn01 j = true →
          U1ᴴ i j = if i = j then s else 0) ∨
      (∃ s : ℂ, star s * s = 1 ∧ ∀ i j, nfIn01 i = true → nfIn01 j = true →
          U1ᴴ i j = s * nfR01 i j) := by
    rcases hU1_01 with ⟨s1, hs1, hU1s⟩ | ⟨s1, hs1, hU1r⟩
    · refine Or.inl ⟨star s1, by simpa [mul_comm] using hs1, fun i j hi hj => ?_⟩
      simp only [Matrix.conjTranspose_apply, hU1s j i hj hi]
      by_cases hij : i = j <;> simp [hij, Ne.symm]
    · refine Or.inr ⟨-star s1, by simpa [mul_comm] using hs1, fun i j hi hj => ?_⟩
      have hRh := nfR01_props.2.2.1 i j hi hj
      simp only [Matrix.conjTranspose_apply, hU1r j i hj hi, star_mul']
      have hEq : star (nfR01 j i) = nfR01ᴴ i j := rfl
      rw [hEq, hRh]; ring
  refine ⟨U0ᴴ, U1ᴴ, U2ᴴ, U3ᴴ,
    hAdjUnit U0 hU0, hAdjUnit U1 hU1, hAdjUnit U2 hU2, hAdjUnit U3 hU3,
    ⟨π.symm, σ.symm, star s0, star s2,
      fun j => star (d0 (π.symm j)), fun j => star (d1 (π.symm j)),
      fun j => star (d2 (π.symm j)), fun j => star (d3 (σ.symm j)),
      hπSymm,
      fun i j hij => by
        have h := hUblk j i (Ne.symm hij)
        exact ⟨by simp [Matrix.conjTranspose_apply, h.1],
               by simp [Matrix.conjTranspose_apply, h.2.1],
               by simp [Matrix.conjTranspose_apply, h.2.2]⟩,
      fun i j hi hj => by
        simp only [Matrix.conjTranspose_apply, hU0_01 j i hj hi]
        by_cases hij : i = j <;> simp [hij, Ne.symm],
      fun i j hi hj => by
        simp only [Matrix.conjTranspose_apply, hU2_01 j i hj hi]
        by_cases hij : i = j <;> simp [hij, Ne.symm],
      hAdj1_01,
      fun i j hi hj => by
        simp only [Matrix.conjTranspose_apply, hU0_off j i hj hi]
        by_cases h : i = π.symm j
        · subst h; simp
        · have h' : j ≠ π i := fun e => h (by simp [e])
          simp [h, h'],
      fun i j hi hj => by
        simp only [Matrix.conjTranspose_apply, hU1_off j i hj hi]
        by_cases h : i = π.symm j
        · subst h; simp
        · have h' : j ≠ π i := fun e => h (by simp [e])
          simp [h, h'],
      fun i j hi hj => by
        simp only [Matrix.conjTranspose_apply, hU2_off j i hj hi]
        by_cases h : i = π.symm j
        · subst h; simp
        · have h' : j ≠ π i := fun e => h (by simp [e])
          simp [h, h'],
      fun i j => by
        simp only [Matrix.conjTranspose_apply, hU3_m j i]
        by_cases h : i = σ.symm j
        · subst h; simp
        · have h' : j ≠ σ i := fun e => h (by simp [e])
          simp [h, h']⟩,
    nfBlockGate_conjTranspose U0 U1 U2 U3⟩

private lemma nonFlipBellGroup_T_mem : nfCounterT ∈ NonFlipBellGroup := by
  have hSwU := nf_monomial_unitary nfSwap25Equiv (fun _ => 1) (fun _ => by simp) nfSwap25 (fun _ _ => rfl)
  have hPsiU := nf_monomial_unitary nfPsiCycleEquiv (fun _ => 1) (fun _ => by simp) nfUpsi (fun _ _ => rfl)
  have hUbmU : nfUbmᴴ * nfUbm = 1 ∧ nfUbm * nfUbmᴴ = 1 := by
    rw [nfUbm_eq_mul]
    exact nf_mul_unitary_pair hSwU ⟨nfR01_props.1, nfR01_props.2.1⟩
  refine ⟨nfSwap25, nfUbm, nfSwap25, nfUpsi, hSwU, hUbmU, hSwU, hPsiU,
    ⟨nfSwap25Equiv, nfPsiCycleEquiv, 1, 1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1,
      fun ⟨q, b⟩ => by fin_cases q <;> fin_cases b <;> rfl,
      fun ⟨q1, b1⟩ ⟨q2, b2⟩ hne => by
        fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
          simp [nfIn01, nfSwap25, nfUbm, nfPermMat, nfSwap25Equiv] at hne ⊢,
      fun ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2 => by
        fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
          simp [nfIn01, nfSwap25, nfPermMat, nfSwap25Equiv] at h1 h2 ⊢,
      fun ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2 => by
        fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
          simp [nfIn01, nfSwap25, nfPermMat, nfSwap25Equiv] at h1 h2 ⊢,
      Or.inr ⟨1, by simp, fun ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2 => by
        fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
          simp [nfIn01, nfUbm, nfR01] at h1 h2 ⊢⟩,
      fun ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2 => by
        fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
          simp [nfIn01, nfSwap25, nfPermMat, nfSwap25Equiv] at h1 h2 ⊢,
      fun ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2 => by
        fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
          simp [nfIn01, nfUbm, nfSwap25Equiv] at h1 h2 ⊢,
      fun ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2 => by
        fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
          simp [nfIn01, nfSwap25, nfPermMat, nfSwap25Equiv] at h1 h2 ⊢,
      fun _ _ => rfl⟩, rfl⟩

private lemma nfSharedD_eq_blockGate :
    sharedTemporalOp nfLA nfLB = nfBlockGate 1 nfZord (-nfZord) (-1) := by
  have hD : sharedTemporalOp nfLA nfLB =
      (nfL0 ⊗ₖ nfL0) ⊗ₖ orderProj (B := Fin 3) 0 + (nfL1 ⊗ₖ nfL1) ⊗ₖ orderProj (B := Fin 3) 1 := by
    ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
    rcases x1 with ⟨q1, i1⟩; rcases x2 with ⟨q2, i2⟩
    fin_cases q1 <;> fin_cases q2 <;>
      by_cases h : i1 = i2 <;>
      simp [sharedTemporalOp, nfLA, nfLB, orderProj, Matrix.kroneckerMap_apply, h]
  have hP01 : orderProj (B := Fin 3) 0 + orderProj (B := Fin 3) 1 = (1 : B3) := by
    ext ⟨q1, i1⟩ ⟨q2, i2⟩
    fin_cases q1 <;> fin_cases q2 <;> by_cases h : i1 = i2 <;> simp [orderProj, Matrix.one_apply, h]
  have hP0m1 : orderProj (B := Fin 3) 0 - orderProj (B := Fin 3) 1 = nfZord := by
    ext ⟨q1, i1⟩ ⟨q2, i2⟩
    fin_cases q1 <;> fin_cases q2 <;> by_cases h : i1 = i2 <;> simp [orderProj, nfZord, h]
  rw [hD, nfL0_kron_eq, nfL1_kron_eq]
  unfold nfBlockGate
  have hEq :
      (nfProj 0 + nfProj 1 - nfProj 2 - nfProj 3) ⊗ₖ orderProj (B := Fin 3) 0 +
      (nfProj 0 - nfProj 1 + nfProj 2 - nfProj 3) ⊗ₖ orderProj (B := Fin 3) 1 =
      nfProj 0 ⊗ₖ (orderProj (B := Fin 3) 0 + orderProj (B := Fin 3) 1) +
      nfProj 1 ⊗ₖ (orderProj (B := Fin 3) 0 - orderProj (B := Fin 3) 1) +
      nfProj 2 ⊗ₖ (-(orderProj (B := Fin 3) 0 - orderProj (B := Fin 3) 1)) +
      nfProj 3 ⊗ₖ (-(orderProj (B := Fin 3) 0 + orderProj (B := Fin 3) 1)) := by
    have hNegL (A : Matter) (Y : B3) : (-A) ⊗ₖ Y = -(A ⊗ₖ Y) := by
      ext; simp [Matrix.kroneckerMap_apply]
    have hNegR (A : Matter) (Y : B3) : A ⊗ₖ (-Y) = -(A ⊗ₖ Y) := by
      ext; simp [Matrix.kroneckerMap_apply]
    simp only [sub_eq_add_neg, neg_add, neg_neg, Matrix.add_kronecker, hNegL,
      Matrix.kronecker_add, hNegR]
    abel
  rw [hEq, hP01, hP0m1]

private lemma nonFlipBellGroup_D_mem : sharedTemporalOp nfLA nfLB ∈ NonFlipBellGroup := by
  rw [nfSharedD_eq_blockGate]
  have hZU : nfZordᴴ * nfZord = 1 ∧ nfZord * nfZordᴴ = 1 :=
    nf_monomial_unitary (Equiv.refl L3) (fun x => if x.1 = 0 then (1 : ℂ) else -1)
      (fun ⟨q, _⟩ => by fin_cases q <;> simp) nfZord
      (fun i j => by
        by_cases h : i = j
        · subst h; simp [nfZord]
        · simp [nfZord, h])
  have hNegZU : (-nfZord)ᴴ * (-nfZord) = 1 ∧ (-nfZord) * (-nfZord)ᴴ = 1 := by
    simpa [Matrix.conjTranspose_neg, neg_mul_neg] using hZU
  refine ⟨1, nfZord, -nfZord, -1,
    ⟨by simp, by simp⟩, hZU, hNegZU, ⟨by simp, by simp⟩,
    ⟨Equiv.refl L3, Equiv.refl L3, 1, -1,
      fun _ => 1, fun x => if x.1 = 0 then 1 else -1,
      fun x => -(if x.1 = 0 then (1 : ℂ) else -1), fun _ => -1,
      fun _ => rfl,
      fun i j hne => by
        have hij : i ≠ j := fun h => hne (by rw [h])
        simp [nfZord, hij],
      fun i j _ _ => by simp [Matrix.one_apply],
      fun ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2 => by
        fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
          simp [nfIn01, nfZord] at h1 h2 ⊢,
      Or.inl ⟨1, by simp, fun ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2 => by
        fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
          simp [nfIn01, nfZord] at h1 h2 ⊢⟩,
      fun i j _ _ => by simp [Matrix.one_apply],
      fun i j _ _ => by
        by_cases h : i = j
        · subst h; simp [nfZord]
        · simp [nfZord, h],
      fun i j _ _ => by
        by_cases h : i = j
        · subst h; simp [nfZord]
        · simp [nfZord, h],
      fun i j => by by_cases h : i = j <;> simp [h]⟩, rfl⟩

private lemma nf_trace_eq_zero_of_symm01_ker {M X : B3}
    (hd : ∀ i : L3, X i i = 0)
    (hH : (nfCounterH * X).trace = 0)
    (hSymm : M (0, 0) (0, 1) = M (0, 1) (0, 0))
    (hOff : ∀ i j : L3, i ≠ j → ¬ ((i = (0, 0) ∧ j = (0, 1)) ∨ (i = (0, 1) ∧ j = (0, 0))) →
      M i j = 0) :
    (M * X).trace = 0 := by
  have hSum01 : X (0, 1) (0, 0) + X (0, 0) (0, 1) = 0 := by
    simpa [nfCounterH, matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three] using hH
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hTerm (i j : L3) : M i j * X j i =
      if (i = (0, 0) ∧ j = (0, 1)) ∨ (i = (0, 1) ∧ j = (0, 0)) then M i j * X j i else 0 := by
    by_cases h01 : (i = (0, 0) ∧ j = (0, 1)) ∨ (i = (0, 1) ∧ j = (0, 0))
    · simp [h01]
    · simp only [h01, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; rw [hd i, mul_zero]
      · rw [hOff i j hij h01, zero_mul]
  have hEq : (∑ i : L3, ∑ j : L3, M i j * X j i) =
      ∑ i : L3, ∑ j : L3,
        if (i = (0, 0) ∧ j = (0, 1)) ∨ (i = (0, 1) ∧ j = (0, 0))
        then M i j * X j i else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hTerm i j
  rw [hEq]
  rw [Finset.sum_eq_add (a := ((0 : Fin 2), (0 : Fin 3))) (b := ((0 : Fin 2), (1 : Fin 3))) (by decide)]
  · rw [Finset.sum_eq_single ((0 : Fin 2), (1 : Fin 3)),
        Finset.sum_eq_single ((0 : Fin 2), (0 : Fin 3))]
    · simp only [true_and, true_or, or_true, ↓reduceIte]
      rw [← hSymm]
      linear_combination M (0, 0) (0, 1) * hSum01
    · intro j _ hj; simp [hj]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro j _ hj; simp [hj]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro i _ ⟨hi0, hi1⟩
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi0, hi1]
  · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma nonFlipBellGroup_hAnn_symm01 (g : G3) (hg : g ∈ NonFlipBellGroup)
    (X : B3) (hd : ∀ i : L3, X i i = 0) (hH : (nfCounterH * X).trace = 0) :
    partialTraceRight (g * (nfOmegaMat ⊗ₖ X) * gᴴ) = 0 ∧
    ∀ k : L3, (compressedEffect nfOmegaMat g k * X).trace = 0 := by
  rcases hg with ⟨U0, U1, U2, U3, _, _, _, _,
    ⟨π, σ, s0, s2, d0, d1, d2, d3, _, hUblk, hU0_01, hU2_01, hU1_01, hU0_off, hU1_off, hU2_off, hU3_m⟩, rfl⟩
  have hMonPairTr (A B : B3) (fA fB : L3 → ℂ)
      (hA : ∀ i j, A i j = if i = σ j then fA j else 0)
      (hB : ∀ i j, B i j = if i = σ j then fB j else 0) :
      (A * X * Bᴴ).trace = 0 := by
    rw [Matrix.trace_mul_cycle]
    apply nf_trace_eq_zero_of_symm01_ker hd hH
    · have hOff (i j : L3) (hij : i ≠ j) : (Bᴴ * A) i j = 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hA, hB]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases h : k = σ i
        · subst h; have hne : σ i ≠ σ j := fun e => hij (σ.injective e); simp [hne]
        · simp [h]
      rw [hOff _ _ (by decide), hOff _ _ (by decide)]
    · intro i j hij _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hA, hB]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h : k = σ i
      · subst h; have hne : σ i ≠ σ j := fun e => hij (σ.injective e); simp [hne]
      · simp [h]
  have hPhiPairTr (A B : B3)
      (hAblk : ∀ i j, nfIn01 i ≠ nfIn01 j → A i j = 0)
      (hBblk : ∀ i j, nfIn01 i ≠ nfIn01 j → B i j = 0)
      (hA01 : (∃ s : ℂ, ∀ i j, nfIn01 i = true → nfIn01 j = true → A i j = if i = j then s else 0) ∨
        (∃ s : ℂ, ∀ i j, nfIn01 i = true → nfIn01 j = true → A i j = s * nfR01 i j))
      (hB01 : (∃ s : ℂ, ∀ i j, nfIn01 i = true → nfIn01 j = true → B i j = if i = j then s else 0) ∨
        (∃ s : ℂ, ∀ i j, nfIn01 i = true → nfIn01 j = true → B i j = s * nfR01 i j))
      (fA fB : L3 → ℂ)
      (hAoff : ∀ i j, nfIn01 i = false → nfIn01 j = false → A i j = if i = π j then fA j else 0)
      (hBoff : ∀ i j, nfIn01 i = false → nfIn01 j = false → B i j = if i = π j then fB j else 0) :
      (A * X * Bᴴ).trace = 0 := by
    rw [Matrix.trace_mul_cycle]
    apply nf_trace_eq_zero_of_symm01_ker hd hH
    · have hEval (i j : L3) (hi : nfIn01 i = true) (hj : nfIn01 j = true) :
          (Bᴴ * A) i j = ∑ k : L3, if nfIn01 k = true then star (B k i) * A k j else 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : nfIn01 k = true
        · simp [hk]
        · simp [hk, hBblk k i (by simp [Bool.eq_false_iff.mpr hk, hi])]
      rw [hEval (0, 0) (0, 1) rfl rfl, hEval (0, 1) (0, 0) rfl rfl]
      rcases hA01 with ⟨sA, hAs⟩ | ⟨sA, hAr⟩ <;> rcases hB01 with ⟨sB, hBs⟩ | ⟨sB, hBr⟩
      · refine Finset.sum_congr rfl fun ⟨qk, bk⟩ _ => ?_
        fin_cases qk <;> fin_cases bk <;> simp [nfIn01, hAs, hBs]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
        simp [nfIn01, hAs, hBr, nfR01]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
        simp [nfIn01, hAr, hBs, nfR01]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
        simp [nfIn01, hAr, hBr, nfR01]; ring
    · intro i j hij hnot
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hi : nfIn01 i = true
      · by_cases hj : nfIn01 j = true
        · exfalso; apply hnot
          rcases i with ⟨qi, bi⟩; rcases j with ⟨qj, bj⟩
          fin_cases qi <;> fin_cases bi <;> fin_cases qj <;> fin_cases bj <;>
            simp [nfIn01] at hi hj hij ⊢
        · have hjf : nfIn01 j = false := Bool.eq_false_iff.mpr hj
          by_cases hk : nfIn01 k = true
          · rw [hAblk k j (by simp [hk, hjf]), mul_zero]
          · rw [hBblk k i (by simp [Bool.eq_false_iff.mpr hk, hi]), star_zero, zero_mul]
      · have hif : nfIn01 i = false := Bool.eq_false_iff.mpr hi
        by_cases hk : nfIn01 k = false
        · by_cases hj : nfIn01 j = false
          · rw [hBoff k i hk hif, hAoff k j hk hj]
            by_cases hki : k = π i
            · subst hki; have hne : π i ≠ π j := fun e => hij (π.injective e); simp [hne]
            · simp [hki]
          · rw [hAblk k j (by simp [hk, Bool.eq_true_of_not_eq_false hj]), mul_zero]
        · rw [hBblk k i (by simp [Bool.eq_true_of_not_eq_false hk, hif]), star_zero, zero_mul]
  have hDiagSingleTr (A : B3) (k : L3)
      (hOff : ∀ i j, i ≠ j → (Aᴴ * Matrix.single k k (1 : ℂ) * A) i j = 0) :
      ((Aᴴ * Matrix.single k k (1 : ℂ) * A) * X).trace = 0 :=
    nf_trace_eq_zero_of_symm01_ker hd hH
      (by rw [hOff _ _ (by decide), hOff _ _ (by decide)]) (fun i j hij _ => hOff i j hij)
  have hU1_01' :
      (∃ s : ℂ, ∀ i j, nfIn01 i = true → nfIn01 j = true → U1 i j = if i = j then s else 0) ∨
      (∃ s : ℂ, ∀ i j, nfIn01 i = true → nfIn01 j = true → U1 i j = s * nfR01 i j) := by
    rcases hU1_01 with ⟨s, _, h⟩ | ⟨s, _, h⟩
    · exact Or.inl ⟨s, h⟩
    · exact Or.inr ⟨s, h⟩
  refine ⟨?_, fun k => ?_⟩
  · rw [nfBlockGate_partialTraceRight]
    have t00 := hPhiPairTr U0 U0 (fun i j h => (hUblk i j h).1) (fun i j h => (hUblk i j h).1)
      (Or.inl ⟨s0, hU0_01⟩) (Or.inl ⟨s0, hU0_01⟩) d0 d0 hU0_off hU0_off
    have t01 := hPhiPairTr U0 U1 (fun i j h => (hUblk i j h).1) (fun i j h => (hUblk i j h).2.1)
      (Or.inl ⟨s0, hU0_01⟩) hU1_01' d0 d1 hU0_off hU1_off
    have t02 := hPhiPairTr U0 U2 (fun i j h => (hUblk i j h).1) (fun i j h => (hUblk i j h).2.2)
      (Or.inl ⟨s0, hU0_01⟩) (Or.inl ⟨s2, hU2_01⟩) d0 d2 hU0_off hU2_off
    have t10 := hPhiPairTr U1 U0 (fun i j h => (hUblk i j h).2.1) (fun i j h => (hUblk i j h).1)
      hU1_01' (Or.inl ⟨s0, hU0_01⟩) d1 d0 hU1_off hU0_off
    have t11 := hPhiPairTr U1 U1 (fun i j h => (hUblk i j h).2.1) (fun i j h => (hUblk i j h).2.1)
      hU1_01' hU1_01' d1 d1 hU1_off hU1_off
    have t12 := hPhiPairTr U1 U2 (fun i j h => (hUblk i j h).2.1) (fun i j h => (hUblk i j h).2.2)
      hU1_01' (Or.inl ⟨s2, hU2_01⟩) d1 d2 hU1_off hU2_off
    have t20 := hPhiPairTr U2 U0 (fun i j h => (hUblk i j h).2.2) (fun i j h => (hUblk i j h).1)
      (Or.inl ⟨s2, hU2_01⟩) (Or.inl ⟨s0, hU0_01⟩) d2 d0 hU2_off hU0_off
    have t21 := hPhiPairTr U2 U1 (fun i j h => (hUblk i j h).2.2) (fun i j h => (hUblk i j h).2.1)
      (Or.inl ⟨s2, hU2_01⟩) hU1_01' d2 d1 hU2_off hU1_off
    have t22 := hPhiPairTr U2 U2 (fun i j h => (hUblk i j h).2.2) (fun i j h => (hUblk i j h).2.2)
      (Or.inl ⟨s2, hU2_01⟩) (Or.inl ⟨s2, hU2_01⟩) d2 d2 hU2_off hU2_off
    have t33 := hMonPairTr U3 U3 d3 d3 hU3_m hU3_m
    simp [t00, t01, t02, t10, t11, t12, t20, t21, t22, t33]
  · rw [nfBlockGate_compressedEffect]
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
    have hScalarDiag (A : B3) (s : ℂ) (fA : L3 → ℂ)
        (hAblk : ∀ i j, nfIn01 i ≠ nfIn01 j → A i j = 0)
        (hA01 : ∀ i j, nfIn01 i = true → nfIn01 j = true → A i j = if i = j then s else 0)
        (hAoff : ∀ i j, nfIn01 i = false → nfIn01 j = false → A i j = if i = π j then fA j else 0) :
        ((Aᴴ * Matrix.single k k 1 * A) * X).trace = 0 := by
      apply hDiagSingleTr A k
      intro i j hij; rw [hEntry]
      by_cases hk : nfIn01 k = true
      · by_cases hi : nfIn01 i = true
        · by_cases hj : nfIn01 j = true
          · rw [hA01 k i hk hi, hA01 k j hk hj]
            by_cases hki : k = i
            · subst hki; simp [hij]
            · simp [hki]
          · rw [hAblk k j (by simp [hk, Bool.eq_false_iff.mpr hj]), mul_zero]
        · rw [hAblk k i (by simp [hk, Bool.eq_false_iff.mpr hi]), star_zero, zero_mul]
      · have hkf : nfIn01 k = false := Bool.eq_false_iff.mpr hk
        by_cases hi : nfIn01 i = false
        · by_cases hj : nfIn01 j = false
          · rw [hAoff k i hkf hi, hAoff k j hkf hj]
            by_cases hki : k = π i
            · subst hki; have hne : π i ≠ π j := fun e => hij (π.injective e); simp [hne]
            · simp [hki]
          · rw [hAblk k j (by simp [hkf, Bool.eq_true_of_not_eq_false hj]), mul_zero]
        · rw [hAblk k i (by simp [hkf, Bool.eq_true_of_not_eq_false hi]), star_zero, zero_mul]
    have hP0 := hScalarDiag U0 s0 d0 (fun i j h => (hUblk i j h).1) hU0_01 hU0_off
    have hP2 := hScalarDiag U2 s2 d2 (fun i j h => (hUblk i j h).2.2) hU2_01 hU2_off
    have hP1 : ((U1ᴴ * Matrix.single k k 1 * U1) * X).trace = 0 := by
      apply nf_trace_eq_zero_of_symm01_ker hd hH
      · rw [hEntry, hEntry]
        by_cases hk : nfIn01 k = true
        · rcases hU1_01 with ⟨s1, _, hU1s⟩ | ⟨s1, _, hU1r⟩
          · rw [hU1s k (0, 0) hk rfl, hU1s k (0, 1) hk rfl]
            rcases k with ⟨qk, bk⟩; fin_cases qk <;> fin_cases bk <;> simp [nfIn01] at hk ⊢
          · rw [hU1r k (0, 0) hk rfl, hU1r k (0, 1) hk rfl]
            rcases k with ⟨qk, bk⟩; fin_cases qk <;> fin_cases bk <;>
              simp [nfIn01, nfR01] at hk ⊢ <;> ring
        · rw [(hUblk k (0, 0) (by rw [Bool.eq_false_iff.mpr hk]; decide)).2.1,
            star_zero, zero_mul, mul_zero]
      · intro i j hij hnot; rw [hEntry]
        by_cases hk : nfIn01 k = true
        · by_cases hi : nfIn01 i = true
          · by_cases hj : nfIn01 j = true
            · exfalso; apply hnot
              rcases i with ⟨qi, bi⟩; rcases j with ⟨qj, bj⟩
              fin_cases qi <;> fin_cases bi <;> fin_cases qj <;> fin_cases bj <;>
                simp [nfIn01] at hi hj hij ⊢
            · rw [(hUblk k j (by simp [hk, Bool.eq_false_iff.mpr hj])).2.1, mul_zero]
          · rw [(hUblk k i (by simp [hk, Bool.eq_false_iff.mpr hi])).2.1, star_zero, zero_mul]
        · have hkf : nfIn01 k = false := Bool.eq_false_iff.mpr hk
          by_cases hi : nfIn01 i = false
          · by_cases hj : nfIn01 j = false
            · rw [hU1_off k i hkf hi, hU1_off k j hkf hj]
              by_cases hki : k = π i
              · subst hki; have hne : π i ≠ π j := fun e => hij (π.injective e); simp [hne]
              · simp [hki]
            · rw [(hUblk k j (by simp [hkf, Bool.eq_true_of_not_eq_false hj])).2.1, mul_zero]
          · rw [(hUblk k i (by simp [hkf, Bool.eq_true_of_not_eq_false hi])).2.1, star_zero, zero_mul]
    have hP3 : ((U3ᴴ * Matrix.single k k 1 * U3) * X).trace = 0 := by
      apply hDiagSingleTr U3 k
      intro i j hij; rw [hEntry, hU3_m k i, hU3_m k j]
      by_cases hki : k = σ i
      · subst hki; have hne : σ i ≠ σ j := fun e => hij (σ.injective e); simp [hne]
      · simp [hki]
    simp [hP0, hP1, hP2, hP3]

private lemma nf_trace_conjSingle_mul (A X : B3) (k : L3) :
    ((Aᴴ * Matrix.single k k (1 : ℂ) * A) * X).trace =
      ∑ i : L3, ∑ j : L3, star (A k i) * A k j * X j i := by
  have hEntry (i j : L3) : (Aᴴ * Matrix.single k k (1 : ℂ) * A) i j = star (A k i) * A k j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]; simp; intro y _ hy; simp [Ne.symm hy]
      intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x _ hx
      have h0 : ∑ y : L3, star (A y i) * (if k = y ∧ k = x then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
      rw [h0, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hEntry]

private lemma nfCounter_exact_ker_iff (X : B3) :
    InQuantumShadowKernel nfOmegaMat nfCounterT X ↔
      (∀ i : L3, X i i = 0) ∧ (nfCounterH * X).trace = 0 := by
  have hT0 : (nfProj 0 * nfOmegaMat).trace = (281 / 1250 : ℂ) := by
    simp [nfProj, nfOmegaMat, nfSigma, nfTau, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hT1 : (nfProj 1 * nfOmegaMat).trace = (17 / 50 : ℂ) := by
    simp [nfProj, nfOmegaMat, nfSigma, nfTau, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hT2 : (nfProj 2 * nfOmegaMat).trace = (344 / 1250 : ℂ) := by
    simp [nfProj, nfOmegaMat, nfSigma, nfTau, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hT3 : (nfProj 3 * nfOmegaMat).trace = (4 / 25 : ℂ) := by
    simp [nfProj, nfOmegaMat, nfSigma, nfTau, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hD (k : L3) : (compressedEffect nfOmegaMat nfCounterT k * X).trace =
      (1 / 2 : ℂ) * (∑ i : L3, ∑ j : L3, star (nfSwap25 k i) * nfSwap25 k j * X j i) +
      (17 / 50 : ℂ) * (∑ i : L3, ∑ j : L3, star (nfUbm k i) * nfUbm k j * X j i) +
      (4 / 25 : ℂ) * (∑ i : L3, ∑ j : L3, star (nfUpsi k i) * nfUpsi k j * X j i) := by
    rw [nfCounterT, nfBlockGate_compressedEffect nfSwap25 nfUbm nfSwap25 nfUpsi k]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      nf_trace_conjSingle_mul, hT0, hT1, hT2, hT3]
    ring
  have hTr0 : (compressedEffect nfOmegaMat nfCounterT (0, 0) * X).trace =
      (8229 / 15625 : ℂ) * X (0, 0) (0, 0) +
      (4896 / 15625 : ℂ) * X (0, 1) (0, 1) +
      (4 / 25 : ℂ) * X (1, 2) (1, 2) +
      (1428 / 15625 : ℂ) * (X (0, 1) (0, 0) + X (0, 0) (0, 1)) := by
    rw [hD (0, 0)]
    simp [nfSwap25, nfUbm, nfUpsi, nfPermMat, nfSwap25Equiv, nfPsiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      map_div₀, map_mul, map_ofNat, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring
  have hTr1 : (compressedEffect nfOmegaMat nfCounterT (0, 1) * X).trace =
      (4896 / 15625 : ℂ) * X (0, 0) (0, 0) +
      (10729 / 15625 : ℂ) * X (0, 1) (0, 1) -
      (1428 / 15625 : ℂ) * (X (0, 1) (0, 0) + X (0, 0) (0, 1)) := by
    rw [hD (0, 1)]
    simp [nfSwap25, nfUbm, nfUpsi, nfPermMat, nfSwap25Equiv, nfPsiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      map_div₀, map_mul, map_ofNat, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring
  have hTr2 : (compressedEffect nfOmegaMat nfCounterT (0, 2) * X).trace =
      (4 / 25 : ℂ) * X (0, 0) (0, 0) + (21 / 25 : ℂ) * X (1, 2) (1, 2) := by
    rw [hD (0, 2)]
    simp [nfSwap25, nfUbm, nfUpsi, nfPermMat, nfSwap25Equiv, nfPsiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
  have hTr3 : (compressedEffect nfOmegaMat nfCounterT (1, 0) * X).trace = X (1, 0) (1, 0) := by
    rw [hD (1, 0)]
    simp [nfSwap25, nfUbm, nfUpsi, nfPermMat, nfSwap25Equiv, nfPsiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
  have hTr4 : (compressedEffect nfOmegaMat nfCounterT (1, 1) * X).trace = X (1, 1) (1, 1) := by
    rw [hD (1, 1)]
    simp [nfSwap25, nfUbm, nfUpsi, nfPermMat, nfSwap25Equiv, nfPsiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
  have hTr5 : (compressedEffect nfOmegaMat nfCounterT (1, 2) * X).trace = X (0, 2) (0, 2) := by
    rw [hD (1, 2)]
    simp [nfSwap25, nfUbm, nfUpsi, nfPermMat, nfSwap25Equiv, nfPsiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
  have hOrd0 : (orderProj (B := Fin 3) 0 * X).trace =
      X (0, 0) (0, 0) + X (0, 1) (0, 1) + X (0, 2) (0, 2) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  have hOrd1 : (orderProj (B := Fin 3) 1 * X).trace =
      X (1, 0) (1, 0) + X (1, 1) (1, 1) + X (1, 2) (1, 2) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  have hHX : (nfCounterH * X).trace = X (0, 1) (0, 0) + X (0, 0) (0, 1) := by
    simp [nfCounterH, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  constructor
  · rintro ⟨hPop, hOrd⟩
    have e0 := hTr0.symm.trans (hPop (0, 0))
    have e2 := hTr2.symm.trans (hPop (0, 2))
    have e3 := hTr3.symm.trans (hPop (1, 0))
    have e4 := hTr4.symm.trans (hPop (1, 1))
    have e5 := hTr5.symm.trans (hPop (1, 2))
    have o0 := hOrd0.symm.trans (hOrd 0)
    have o1 := hOrd1.symm.trans (hOrd 1)
    have x12 : X (1, 2) (1, 2) = 0 := by linear_combination o1 - e3 - e4
    have x00 : X (0, 0) (0, 0) = 0 := by linear_combination (25 / 4 : ℂ) * e2 - (21 / 4 : ℂ) * x12
    have x01 : X (0, 1) (0, 1) = 0 := by linear_combination o0 - x00 - e5
    have hH0 : X (0, 1) (0, 0) + X (0, 0) (0, 1) = 0 := by
      linear_combination (15625 / 1428 : ℂ) * e0 - (8229 / 1428 : ℂ) * x00 -
        (4896 / 1428 : ℂ) * x01 - (2500 / 1428 : ℂ) * x12
    refine ⟨fun ⟨q, b⟩ => ?_, hHX.trans hH0⟩
    fin_cases q <;> fin_cases b <;> assumption
  · rintro ⟨hd, hH⟩
    rw [hHX] at hH
    refine ⟨fun ⟨q, b⟩ => ?_, fun c => ?_⟩
    · fin_cases q <;> fin_cases b
      · change (compressedEffect nfOmegaMat nfCounterT (0, 0) * X).trace = 0
        rw [hTr0, hd, hd, hd, hH]; ring
      · change (compressedEffect nfOmegaMat nfCounterT (0, 1) * X).trace = 0
        rw [hTr1, hd, hd, hH]; ring
      · change (compressedEffect nfOmegaMat nfCounterT (0, 2) * X).trace = 0
        rw [hTr2, hd, hd]; ring
      · change (compressedEffect nfOmegaMat nfCounterT (1, 0) * X).trace = 0
        rw [hTr3, hd]
      · change (compressedEffect nfOmegaMat nfCounterT (1, 1) * X).trace = 0
        rw [hTr4, hd]
      · change (compressedEffect nfOmegaMat nfCounterT (1, 2) * X).trace = 0
        rw [hTr5, hd]
    · fin_cases c
      · change (orderProj (B := Fin 3) 0 * X).trace = 0; rw [hOrd0, hd, hd, hd]; ring
      · change (orderProj (B := Fin 3) 1 * X).trace = 0; rw [hOrd1, hd, hd, hd]; ring

private lemma nfSigma_psd : nfSigma.PosSemidef := by
  have h : nfSigma = Matrix.diagonal (fun b : Qubit => if b = 0 then (4 / 5 : ℂ) else 1 / 5) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [nfSigma]
  rw [h, Matrix.posSemidef_diagonal_iff]
  intro b; fin_cases b <;> (simp [Complex.le_def]; try norm_num)

private def nfSigmaDensity : Density Qubit where
  matrix := nfSigma
  positive := nfSigma_psd
  trace_one := by simp [nfSigma, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num

private def nfCounterOmega : Density Path where
  matrix := nfOmegaMat
  positive := nfSigma_psd.kronecker nfSigma_psd
  trace_one := by
    simp [nfOmegaMat, nfSigma, nfTau, Matrix.trace, Matrix.diag_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]; norm_num

private lemma nfClock_sim :
    ∃ U : QMat, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ nfL1 = U * nfL0 * Uᴴ := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let U : QMat := s • (nfL0 + nfL1)
  have hs_star : star s = s := by simp [s]
  have hs_sq : s * s = (2 : ℂ)⁻¹ := by
    dsimp only [s]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hL0h : nfL0ᴴ = nfL0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [nfL0, Matrix.conjTranspose_apply]
  have hL1h : nfL1ᴴ = nfL1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [nfL1, Matrix.conjTranspose_apply]
  have hL0sq : nfL0 * nfL0 = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [nfL0, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hL1sq : nfL1 * nfL1 = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [nfL1, Matrix.mul_apply, Fin.sum_univ_two]
  have hAnti : nfL0 * nfL1 + nfL1 * nfL0 = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [nfL0, nfL1] <;> ring
  have hUh : Uᴴ = U := by
    simp only [U, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hs_star, hL0h, hL1h]
  have hUsq : U * U = 1 := by
    calc
      U * U = (s * s) • ((nfL0 + nfL1) * (nfL0 + nfL1)) := by
          simp only [U, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (2 : ℂ)⁻¹ • (nfL0 * nfL0 + (nfL0 * nfL1 + nfL1 * nfL0) + nfL1 * nfL1) := by
          rw [hs_sq]; congr 1
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = (2 : ℂ)⁻¹ • ((1 : QMat) + 0 + 1) := by rw [hL0sq, hAnti, hL1sq]
      _ = 1 := by
          ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num
  refine ⟨U, by rw [hUh, hUsq], by rw [hUh, hUsq], ?_⟩
  rw [hUh]
  have h01 : nfL0 * nfL1 = -(nfL1 * nfL0) := by
    have h := congrArg (fun X : QMat => X - nfL1 * nfL0) hAnti
    simpa using h
  have hExp : (nfL0 + nfL1) * nfL0 * (nfL0 + nfL1) =
      (nfL0 * nfL0) * nfL0 + (nfL0 * nfL0) * nfL1 +
      (nfL1 * nfL0) * nfL0 + nfL1 * (nfL0 * nfL1) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  calc
    nfL1 = (2 : ℂ)⁻¹ • (nfL1 + nfL1) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [nfL1] <;> ring
    _ = (s * s) • ((nfL0 + nfL1) * nfL0 * (nfL0 + nfL1)) := by
        rw [hs_sq]; congr 1
        rw [hExp, hL0sq, Matrix.one_mul, Matrix.mul_assoc, hL0sq, Matrix.mul_one,
          h01, Matrix.mul_neg, ← Matrix.mul_assoc, hL1sq, Matrix.one_mul, Matrix.one_mul]
        abel
    _ = U * nfL0 * U := by
        simp only [U, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma nf_same_ray_linear_id (u : Qubit → ℂ)
    (hSame : ∃ μ : ℂ, nfL0 *ᵥ u = μ • (nfL1 *ᵥ u)) :
    (3 : ℂ) * (u 0 * star (u 0) - u 1 * star (u 1)) + (8 : ℂ) * (u 0 * star (u 1)) = 0 := by
  obtain ⟨μ, hμ⟩ := hSame
  have h0 := congrFun hμ 0
  have h1 := congrFun hμ 1
  simp only [nfL0, nfL1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, zero_add, add_zero] at h0 h1
  have hQuad : (3 : ℂ) * (u 0 * u 0) + (8 : ℂ) * (u 0 * u 1) - (3 : ℂ) * (u 1 * u 1) = 0 := by
    have hElim : ((3 / 5 : ℂ) * u 0 + (4 / 5 : ℂ) * u 1) * (Complex.I * u 0) -
        ((4 / 5 : ℂ) * u 0 + (-3 / 5 : ℂ) * u 1) * (-Complex.I * u 1) = 0 := by
      rw [h0, h1]; ring
    have hFac : ((3 / 5 : ℂ) * u 0 + (4 / 5 : ℂ) * u 1) * (Complex.I * u 0) -
        ((4 / 5 : ℂ) * u 0 + (-3 / 5 : ℂ) * u 1) * (-Complex.I * u 1) =
        (Complex.I / 5) * ((3 : ℂ) * (u 0 * u 0) + (8 : ℂ) * (u 0 * u 1) - (3 : ℂ) * (u 1 * u 1)) := by
      ring
    rw [hFac] at hElim
    exact (mul_eq_zero.mp hElim).resolve_left (by simp [Complex.I_ne_zero])
  have hFactor : (u 0 + (3 : ℂ) * u 1) * ((3 : ℂ) * u 0 - u 1) = 0 := by linear_combination hQuad
  rcases mul_eq_zero.mp hFactor with hCase1 | hCase2
  · have hu0 : u 0 = -(3 : ℂ) * u 1 := by linear_combination hCase1
    rw [hu0]; simp only [star_mul', star_neg, star_ofNat]; ring
  · have hu1 : u 1 = (3 : ℂ) * u 0 := by linear_combination -hCase2
    rw [hu1]; simp only [star_mul', star_ofNat]; ring

/-- Concrete faithful mixed–mixed `QuantumContext (Fin 3)` INSIDE `R1_1C_C1_CLOCK_NONFLIP_V2`! -/
def nfCounterContext : QuantumContext (Fin 3) where
  ω := nfCounterOmega
  hSep := by
    refine ⟨1, fun _ => (1 : ℝ), fun _ => nfSigmaDensity, fun _ => nfSigmaDensity,
      fun _ => by norm_num, by simp, ?_⟩
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [nfCounterOmega, nfOmegaMat, nfSigmaDensity, nfTau]
  LA := nfLA
  LB := nfLB
  hLA_unit := fun c => by
    fin_cases c <;> (refine ⟨?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [nfLA, nfL0, nfL1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        map_div₀, map_ofNat, Complex.conj_I] <;> norm_num)
  hLB_unit := fun c => by
    fin_cases c <;> (refine ⟨?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [nfLB, nfLA, nfL0, nfL1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        map_div₀, map_ofNat, Complex.conj_I] <;> norm_num)
  hLA_sim := nfClock_sim
  hLB_sim := nfClock_sim
  hTO_not_prop := by
    refine ⟨fun μ h => ?_, fun μ h => ?_⟩
    · have h00 := congrFun (congrFun h 0) 0; simp [nfLA, nfL0, nfL1] at h00
    · have h00 := congrFun (congrFun h 0) 0; simp [nfLB, nfLA, nfL0, nfL1] at h00
  hTO_not_same_ray_A := by
    intro u τ _ hDecomp hSame
    have hId (i : Qubit) :
        (3 : ℂ) * (u i 0 * star (u i 0) - u i 1 * star (u i 1)) + (8 : ℂ) * (u i 0 * star (u i 1)) = 0 :=
      nf_same_ray_linear_id (u i) (by simpa [nfLA] using hSame i)
    have h00 := congrFun (congrFun hDecomp (0, 0)) (0, 0)
    have h10 := congrFun (congrFun hDecomp (1, 0)) (1, 0)
    have h01 := congrFun (congrFun hDecomp (0, 0)) (1, 0)
    simp only [nfCounterOmega, nfOmegaMat, nfSigma, nfTau, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply] at h00 h10 h01
    have hSum :
        (3 : ℂ) * ((∑ i : Qubit, u i 0 * star (u i 0) * τ i 0 0) -
                   (∑ i : Qubit, u i 1 * star (u i 1) * τ i 0 0)) +
        (8 : ℂ) * (∑ i : Qubit, u i 0 * star (u i 1) * τ i 0 0) = 0 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi := hId i
      linear_combination τ i 0 0 * hi
    have hL : (4 / 5 : ℂ) * (4 / 5 : ℂ) = ∑ i : Qubit, u i 0 * star (u i 0) * τ i 0 0 := by
      simpa using h00
    have hR : (1 / 5 : ℂ) * (4 / 5 : ℂ) = ∑ i : Qubit, u i 1 * star (u i 1) * τ i 0 0 := by
      simpa using h10
    have hM : (0 : ℂ) = ∑ i : Qubit, u i 0 * star (u i 1) * τ i 0 0 := by
      simpa using h01
    rw [← hL, ← hR, ← hM] at hSum
    norm_num at hSum
  hTO_not_same_ray_B := by
    intro σ v _ hDecomp hSame
    have hId (i : Qubit) :
        (3 : ℂ) * (v i 0 * star (v i 0) - v i 1 * star (v i 1)) + (8 : ℂ) * (v i 0 * star (v i 1)) = 0 :=
      nf_same_ray_linear_id (v i) (by simpa [nfLB, nfLA] using hSame i)
    have h00 := congrFun (congrFun hDecomp (0, 0)) (0, 0)
    have h11 := congrFun (congrFun hDecomp (0, 1)) (0, 1)
    have h01 := congrFun (congrFun hDecomp (0, 0)) (0, 1)
    simp only [nfCounterOmega, nfOmegaMat, nfSigma, nfTau, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply] at h00 h11 h01
    have hSum :
        (3 : ℂ) * ((∑ i : Qubit, σ i 0 0 * (v i 0 * star (v i 0))) -
                   (∑ i : Qubit, σ i 0 0 * (v i 1 * star (v i 1)))) +
        (8 : ℂ) * (∑ i : Qubit, σ i 0 0 * (v i 0 * star (v i 1))) = 0 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi := hId i
      linear_combination σ i 0 0 * hi
    have hL : (4 / 5 : ℂ) * (4 / 5 : ℂ) = ∑ i : Qubit, σ i 0 0 * (v i 0 * star (v i 0)) := by
      simpa using h00
    have hR : (4 / 5 : ℂ) * (1 / 5 : ℂ) = ∑ i : Qubit, σ i 0 0 * (v i 1 * star (v i 1)) := by
      simpa using h11
    have hM : (0 : ℂ) = ∑ i : Qubit, σ i 0 0 * (v i 0 * star (v i 1)) := by
      simpa using h01
    rw [← hL, ← hR, ← hM] at hSum
    norm_num at hSum
  G := NonFlipBellGroup
  hG_unit := nonFlipBellGroup_unit
  hG_one := nonFlipBellGroup_one
  hG_mul := nonFlipBellGroup_mul
  hG_adj := nonFlipBellGroup_adj
  hD_mem := nonFlipBellGroup_D_mem
  T := nfCounterT
  hT_mem := nonFlipBellGroup_T_mem
  hAnn := by
    intro g hg X hX
    have ⟨hd, hH⟩ := (nfCounter_exact_ker_iff X).mp hX
    exact nonFlipBellGroup_hAnn_symm01 g hg X hd hH

private lemma nfCounter_both_nonflip :
    ¬ Commute (((nfCounterContext.LA 1)ᴴ * nfCounterContext.LA 0) * nfSigma *
      ((nfCounterContext.LA 1)ᴴ * nfCounterContext.LA 0)ᴴ) nfSigma ∧
    ¬ Commute (((nfCounterContext.LB 1)ᴴ * nfCounterContext.LB 0) * nfTau *
      ((nfCounterContext.LB 1)ᴴ * nfCounterContext.LB 0)ᴴ) nfTau := by
  have hOne : ¬ Commute (((nfLA 1)ᴴ * nfLA 0) * nfSigma * ((nfLA 1)ᴴ * nfLA 0)ᴴ) nfSigma := by
    intro hC
    have h01 := congrFun (congrFun hC.eq 0) 1
    simp [nfLA, nfL0, nfL1, nfSigma, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, map_div₀, map_ofNat, Complex.conj_I] at h01
    ring_nf at h01
    simp [Complex.I_sq] at h01
  exact ⟨hOne, hOne⟩

private lemma nfCounter_reached_comparison :
    reachedOrderReflection nfCounterContext * (nfCounterContext.ω.matrix ⊗ₖ (1 : B3)) =
      ((1 : Matter) * nfCounterContext.ω.matrix) ⊗ₖ Matrix.diagonal nfCounterF := by
  have hRefl : reachedOrderReflection nfCounterContext = (1 : Matter) ⊗ₖ Matrix.diagonal nfCounterF := by
    have hOut : outputOrderSign (Prod.fst : L3 → Qubit) = (1 : Matter) ⊗ₖ nfZord := by
      ext ⟨p1, x1⟩ ⟨p2, x2⟩
      by_cases hp : p1 = p2 <;> by_cases hx : x1 = x2
      · subst hp; subst hx; rcases x1 with ⟨q, b⟩; fin_cases q <;> simp [outputOrderSign, nfZord]
      · simp [outputOrderSign, nfZord, Matrix.kroneckerMap_apply, hx]
      · simp [outputOrderSign, nfZord, Matrix.kroneckerMap_apply, hp]
      · simp [outputOrderSign, nfZord, Matrix.kroneckerMap_apply, hp, hx]
    have hZ : (1 : Matter) ⊗ₖ nfZord = nfBlockGate nfZord nfZord nfZord nfZord := by
      unfold nfBlockGate
      rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker, nfProj_sum_one]
    have hSwZ : nfSwap25ᴴ * nfZord * nfSwap25 = Matrix.diagonal nfCounterF := by
      ext ⟨q1, b1⟩ ⟨q2, b2⟩
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [nfSwap25, nfPermMat, nfSwap25Equiv, nfZord, nfCounterF, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
    have hUbmZ : nfUbmᴴ * nfZord * nfUbm = Matrix.diagonal nfCounterF := by
      ext ⟨q1, b1⟩ ⟨q2, b2⟩
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [nfUbm, nfSwap25Equiv, nfZord, nfCounterF, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
          map_div₀, map_mul, map_ofNat, Complex.conj_I] <;> ring_nf <;> simp [Complex.I_sq]
    have hPsiZ : nfUpsiᴴ * nfZord * nfUpsi = Matrix.diagonal nfCounterF := by
      ext ⟨q1, b1⟩ ⟨q2, b2⟩
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [nfUpsi, nfPermMat, nfPsiCycleEquiv, nfZord, nfCounterF, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
    unfold reachedOrderReflection
    rw [show nfCounterContext.T = nfCounterT from rfl, hOut, hZ, nfCounterT,
      nfBlockGate_conjTranspose, nfBlockGate_mul, nfBlockGate_mul, hSwZ, hUbmZ, hPsiZ]
    unfold nfBlockGate
    rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker, nfProj_sum_one]
  rw [hRefl, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

private lemma nf_four_block_psd {d0 d3 a b : ℝ} {z : ℂ}
    (hd0 : 0 ≤ d0) (hd3 : 0 ≤ d3) (hb : 0 < b) (hDet : Complex.normSq z ≤ a * b)
    (M : Matter)
    (hM : M = Matrix.of (fun p q : Path =>
      if p = (0, 0) ∧ q = (0, 0) then (d0 : ℂ)
      else if p = (1, 1) ∧ q = (1, 1) then (d3 : ℂ)
      else if p = (0, 1) ∧ q = (0, 1) then (a : ℂ)
      else if p = (1, 0) ∧ q = (1, 0) then (b : ℂ)
      else if p = (0, 1) ∧ q = (1, 0) then z
      else if p = (1, 0) ∧ q = (0, 1) then star z
      else 0)) :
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

private lemma nfCounter_terminalPT_form (c12 c21 : ℂ) (d0 d3 a b : ℝ) (z : ℂ)
    (h00 : (17 / 50 : ℂ) + (3 / 20 : ℂ) * (c12 + c21) = (d0 : ℂ))
    (h11 : (17 / 50 : ℂ) - (3 / 20 : ℂ) * (c12 + c21) = (d3 : ℂ))
    (h01 : (3 / 20 : ℂ) * (c12 - c21) = z)
    (h10 : (3 / 20 : ℂ) * (c21 - c12) = star z)
    (ha : (4 / 25 : ℂ) = (a : ℂ))
    (hb : (4 / 25 : ℂ) = (b : ℂ)) :
    Classification.partialTranspose
        ((1 : ℂ) • (nfProj 0 * nfOmegaMat * nfProj 0) +
          c12 • (nfProj 0 * nfOmegaMat * nfProj 1) +
          (1 : ℂ) • (nfProj 0 * nfOmegaMat * nfProj 2) +
          c21 • (nfProj 1 * nfOmegaMat * nfProj 0) +
          (1 : ℂ) • (nfProj 1 * nfOmegaMat * nfProj 1) +
          c21 • (nfProj 1 * nfOmegaMat * nfProj 2) +
          (1 : ℂ) • (nfProj 2 * nfOmegaMat * nfProj 0) +
          c12 • (nfProj 2 * nfOmegaMat * nfProj 1) +
          (1 : ℂ) • (nfProj 2 * nfOmegaMat * nfProj 2) +
          (1 : ℂ) • (nfProj 3 * nfOmegaMat * nfProj 3)) =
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
    simp [Classification.partialTranspose, nfProj, nfOmegaMat, nfSigma, nfTau,
      Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    first | linear_combination h00 | linear_combination h11 | linear_combination h01
          | linear_combination h10 | linear_combination ha | linear_combination hb | ring

private lemma nfCounter_allDiagExactPPT :
    ∀ i : L3, (terminalPT nfCounterContext (Matrix.single i i (1 : ℂ))).PosSemidef := by
  have hTrSingle (A B : B3) (i : L3) : (A * Matrix.single i i (1 : ℂ) * Bᴴ).trace = (Bᴴ * A) i i := by
    rw [Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]; simp; intro x _ hx; simp [Ne.symm hx]
      intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hUnitDiag : ∀ i : L3,
      (nfSwap25ᴴ * nfSwap25) i i = 1 ∧ (nfUbmᴴ * nfUbm) i i = 1 ∧ (nfUpsiᴴ * nfUpsi) i i = 1 := by
    have hSwU : nfSwap25ᴴ * nfSwap25 = 1 :=
      (nf_monomial_unitary nfSwap25Equiv (fun _ => 1) (fun _ => by simp) nfSwap25 (fun _ _ => rfl)).1
    have hUbmU : nfUbmᴴ * nfUbm = 1 := by
      rw [nfUbm_eq_mul]
      exact (nf_mul_unitary_pair
        (nf_monomial_unitary nfSwap25Equiv (fun _ => 1) (fun _ => by simp) nfSwap25 (fun _ _ => rfl))
        ⟨nfR01_props.1, nfR01_props.2.1⟩).1
    have hPsiU : nfUpsiᴴ * nfUpsi = 1 :=
      (nf_monomial_unitary nfPsiCycleEquiv (fun _ => 1) (fun _ => by simp) nfUpsi (fun _ _ => rfl)).1
    intro i; simp [hSwU, hUbmU, hPsiU]
  have hEval (i : L3) :
      terminalPT nfCounterContext (Matrix.single i i (1 : ℂ)) =
        Classification.partialTranspose
          ((1 : ℂ) • (nfProj 0 * nfOmegaMat * nfProj 0) +
            ((nfUbmᴴ * nfSwap25) i i) • (nfProj 0 * nfOmegaMat * nfProj 1) +
            (1 : ℂ) • (nfProj 0 * nfOmegaMat * nfProj 2) +
            ((nfSwap25ᴴ * nfUbm) i i) • (nfProj 1 * nfOmegaMat * nfProj 0) +
            (1 : ℂ) • (nfProj 1 * nfOmegaMat * nfProj 1) +
            ((nfSwap25ᴴ * nfUbm) i i) • (nfProj 1 * nfOmegaMat * nfProj 2) +
            (1 : ℂ) • (nfProj 2 * nfOmegaMat * nfProj 0) +
            ((nfUbmᴴ * nfSwap25) i i) • (nfProj 2 * nfOmegaMat * nfProj 1) +
            (1 : ℂ) • (nfProj 2 * nfOmegaMat * nfProj 2) +
            (1 : ℂ) • (nfProj 3 * nfOmegaMat * nfProj 3)) := by
    unfold terminalPT terminalMatter
    rw [show nfCounterContext.T = nfCounterT from rfl,
      show nfCounterContext.ω.matrix = nfOmegaMat from rfl,
      nfCounterT, nfBlockGate_partialTraceRight]
    simp_rw [hTrSingle, (hUnitDiag i).1, (hUnitDiag i).2.1, (hUnitDiag i).2.2]
  intro ⟨q, b⟩
  fin_cases q <;> fin_cases b
  · change (terminalPT nfCounterContext (Matrix.single (0, 0) (0, 0) (1 : ℂ))).PosSemidef
    have hc12 : (nfUbmᴴ * nfSwap25) (0, 0) (0, 0) = (-7 / 25 : ℂ) * Complex.I := by
      simp [nfUbm, nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        map_div₀, map_mul, map_ofNat, Complex.conj_I]; ring
    have hc21 : (nfSwap25ᴴ * nfUbm) (0, 0) (0, 0) = (7 / 25 : ℂ) * Complex.I := by
      simp [nfUbm, nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    refine nf_four_block_psd (d0 := 17 / 50) (d3 := 17 / 50) (a := 4 / 25) (b := 4 / 25)
      (z := (-21 / 250 : ℂ) * Complex.I) (by norm_num) (by norm_num) (by norm_num)
      (by simp [Complex.normSq_mul, Complex.normSq_I]; norm_num) _ ?_
    rw [hEval (0, 0), hc12, hc21]
    exact nfCounter_terminalPT_form _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
      (by ring) (by simp; ring) (by push_cast; ring) (by push_cast; ring)
  · change (terminalPT nfCounterContext (Matrix.single (0, 1) (0, 1) (1 : ℂ))).PosSemidef
    have hc12 : (nfUbmᴴ * nfSwap25) (0, 1) (0, 1) = (7 / 25 : ℂ) * Complex.I := by
      simp [nfUbm, nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        map_div₀, map_mul, map_ofNat, Complex.conj_I]; ring
    have hc21 : (nfSwap25ᴴ * nfUbm) (0, 1) (0, 1) = (-7 / 25 : ℂ) * Complex.I := by
      simp [nfUbm, nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    refine nf_four_block_psd (d0 := 17 / 50) (d3 := 17 / 50) (a := 4 / 25) (b := 4 / 25)
      (z := (21 / 250 : ℂ) * Complex.I) (by norm_num) (by norm_num) (by norm_num)
      (by simp [Complex.normSq_mul, Complex.normSq_I]; norm_num) _ ?_
    rw [hEval (0, 1), hc12, hc21]
    exact nfCounter_terminalPT_form _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
      (by ring) (by simp; ring) (by push_cast; ring) (by push_cast; ring)
  · change (terminalPT nfCounterContext (Matrix.single (0, 2) (0, 2) (1 : ℂ))).PosSemidef
    have hc12 : (nfUbmᴴ * nfSwap25) (0, 2) (0, 2) = 1 := by
      simp [nfUbm, nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hc21 : (nfSwap25ᴴ * nfUbm) (0, 2) (0, 2) = 1 := by
      simp [nfUbm, nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine nf_four_block_psd (d0 := 16 / 25) (d3 := 1 / 25) (a := 4 / 25) (b := 4 / 25) (z := 0)
      (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num) _ ?_
    rw [hEval (0, 2), hc12, hc21]
    exact nfCounter_terminalPT_form _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
      (by ring) (by simp) (by push_cast; ring) (by push_cast; ring)
  · change (terminalPT nfCounterContext (Matrix.single (1, 0) (1, 0) (1 : ℂ))).PosSemidef
    have hc12 : (nfUbmᴴ * nfSwap25) (1, 0) (1, 0) = 1 := by
      simp [nfUbm, nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hc21 : (nfSwap25ᴴ * nfUbm) (1, 0) (1, 0) = 1 := by
      simp [nfUbm, nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine nf_four_block_psd (d0 := 16 / 25) (d3 := 1 / 25) (a := 4 / 25) (b := 4 / 25) (z := 0)
      (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num) _ ?_
    rw [hEval (1, 0), hc12, hc21]
    exact nfCounter_terminalPT_form _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
      (by ring) (by simp) (by push_cast; ring) (by push_cast; ring)
  · change (terminalPT nfCounterContext (Matrix.single (1, 1) (1, 1) (1 : ℂ))).PosSemidef
    have hc12 : (nfUbmᴴ * nfSwap25) (1, 1) (1, 1) = 1 := by
      simp [nfUbm, nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hc21 : (nfSwap25ᴴ * nfUbm) (1, 1) (1, 1) = 1 := by
      simp [nfUbm, nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine nf_four_block_psd (d0 := 16 / 25) (d3 := 1 / 25) (a := 4 / 25) (b := 4 / 25) (z := 0)
      (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num) _ ?_
    rw [hEval (1, 1), hc12, hc21]
    exact nfCounter_terminalPT_form _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
      (by ring) (by simp) (by push_cast; ring) (by push_cast; ring)
  · change (terminalPT nfCounterContext (Matrix.single (1, 2) (1, 2) (1 : ℂ))).PosSemidef
    have hc12 : (nfUbmᴴ * nfSwap25) (1, 2) (1, 2) = 1 := by
      simp [nfUbm, nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hc21 : (nfSwap25ᴴ * nfUbm) (1, 2) (1, 2) = 1 := by
      simp [nfUbm, nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine nf_four_block_psd (d0 := 16 / 25) (d3 := 1 / 25) (a := 4 / 25) (b := 4 / 25) (z := 0)
      (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num) _ ?_
    rw [hEval (1, 2), hc12, hc21]
    exact nfCounter_terminalPT_form _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)
      (by ring) (by simp) (by push_cast; ring) (by push_cast; ring)

private lemma nfCounter_terminalMatterH_ne_zero :
    terminalMatter nfCounterContext nfCounterH ≠ 0 := by
  have hTrH (A B : B3) : (A * nfCounterH * Bᴴ).trace =
      (Bᴴ * A) (0, 1) (0, 0) + (Bᴴ * A) (0, 0) (0, 1) := by
    rw [Matrix.trace_mul_cycle]
    simp [nfCounterH, matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
  intro h0
  have hEntry := congrFun (congrFun h0 (0, 0)) (1, 1)
  unfold terminalMatter at hEntry
  rw [show nfCounterContext.T = nfCounterT from rfl,
    show nfCounterContext.ω.matrix = nfOmegaMat from rfl,
    nfCounterT, nfBlockGate_partialTraceRight] at hEntry
  simp_rw [hTrH] at hEntry
  simp [nfProj, nfOmegaMat, nfSigma, nfTau, nfSwap25, nfUbm, nfUpsi, nfPermMat,
    nfSwap25Equiv, nfPsiCycleEquiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    map_div₀, map_mul, map_ofNat, Complex.conj_I] at hEntry
  ring_nf at hEntry
  have hIm := congrArg Complex.im hEntry
  simp at hIm

private lemma nfCounter_not_quadrant4 :
    ¬ (AllDiagShiftedPPT1C nfCounterContext ∧ AllDecoupledZeroPhase1C nfCounterContext nfCounterH) := by
  rintro ⟨_, hAllZero⟩
  have hSecNe : sectorH nfCounterH nfCounterF 1 ≠ 0 := by
    intro h0
    have hEntry := congrFun (congrFun h0 ⟨(0, 0), by simp [nfCounterF]⟩)
      ⟨(0, 1), by simp [nfCounterF]⟩
    simp [sectorH, nfCounterH, matUnit] at hEntry
  have hZeroPT := hAllZero nfCounterF 1
    (fun x => by simp only [nfCounterF]; split_ifs <;> simp)
    Matrix.isHermitian_one (by simp) (Commute.one_left _) nfCounter_reached_comparison
    (fun ⟨q1, b1⟩ ⟨q2, b2⟩ hne => by
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [nfCounterF, nfCounterH, matUnit] at hne ⊢)
    1 (Or.inl rfl) hSecNe
  have hEmbEq : embedSectorPhase nfCounterH nfCounterF 1 = nfCounterH := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [embedSectorPhase, nfCounterH, nfCounterF, matUnit]
  rw [hEmbEq] at hZeroPT
  apply nfCounter_terminalMatterH_ne_zero
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simpa [terminalPT, Classification.partialTranspose] using congrFun (congrFun hZeroPT (a1, b2)) (a2, b1)

private def nfRho01Vec : L3 → ℂ := fun x =>
  if x = (0, 0) ∨ x = (0, 1) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

private def nfRho01 : Density L3 where
  matrix := Matrix.vecMulVec nfRho01Vec (star nfRho01Vec)
  positive := Matrix.posSemidef_vecMulVec_self_star nfRho01Vec
  trace_one := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      nfRho01Vec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    simp [hsq]; norm_num

private def nfPT01 : Matter := Matrix.of fun p q : Path =>
  if p = (0, 0) ∧ q = (0, 0) then (17 / 50 : ℂ)
  else if p = (1, 1) ∧ q = (1, 1) then (17 / 50 : ℂ)
  else if p = (0, 1) ∧ q = (0, 1) then (4 / 25 : ℂ)
  else if p = (1, 0) ∧ q = (1, 0) then (4 / 25 : ℂ)
  else if p = (0, 1) ∧ q = (1, 0) then (-36 / 125 : ℂ) * Complex.I
  else if p = (1, 0) ∧ q = (0, 1) then (36 / 125 : ℂ) * Complex.I
  else 0

private lemma nfCounter_terminalPT_rho01_eq :
    terminalPT nfCounterContext nfRho01.matrix = nfPT01 := by
  have hRhoEntry (i j : L3) :
      nfRho01.matrix i j = if (i = (0, 0) ∨ i = (0, 1)) ∧ (j = (0, 0) ∨ j = (0, 1))
        then (1 / 2 : ℂ) else 0 := by
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    simp only [nfRho01, Matrix.vecMulVec_apply, Pi.star_apply, nfRho01Vec]
    by_cases hi : i = (0, 0) ∨ i = (0, 1) <;> by_cases hj : j = (0, 0) ∨ j = (0, 1) <;>
      simp [hi, hj, hsq]
  have hTrRho (A B : B3) : (A * nfRho01.matrix * Bᴴ).trace =
      (1 / 2 : ℂ) * ((Bᴴ * A) (0, 0) (0, 0) + (Bᴴ * A) (0, 0) (0, 1) +
        (Bᴴ * A) (0, 1) (0, 0) + (Bᴴ * A) (0, 1) (0, 1)) := by
    rw [Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hRhoEntry,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    simp; ring
  have hSwU : nfSwap25ᴴ * nfSwap25 = 1 :=
    (nf_monomial_unitary nfSwap25Equiv (fun _ => 1) (fun _ => by simp) nfSwap25 (fun _ _ => rfl)).1
  have hUbmU : nfUbmᴴ * nfUbm = 1 := by
    rw [nfUbm_eq_mul]
    exact (nf_mul_unitary_pair
      (nf_monomial_unitary nfSwap25Equiv (fun _ => 1) (fun _ => by simp) nfSwap25 (fun _ _ => rfl))
      ⟨nfR01_props.1, nfR01_props.2.1⟩).1
  have hPsiU : nfUpsiᴴ * nfUpsi = 1 :=
    (nf_monomial_unitary nfPsiCycleEquiv (fun _ => 1) (fun _ => by simp) nfUpsi (fun _ _ => rfl)).1
  have t11 : (nfSwap25 * nfRho01.matrix * nfSwap25ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hSwU, Matrix.one_mul, nfRho01.trace_one]
  have t22 : (nfUbm * nfRho01.matrix * nfUbmᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hUbmU, Matrix.one_mul, nfRho01.trace_one]
  have t33 : (nfUpsi * nfRho01.matrix * nfUpsiᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hPsiU, Matrix.one_mul, nfRho01.trace_one]
  have t12 : (nfSwap25 * nfRho01.matrix * nfUbmᴴ).trace = (-24 / 25 : ℂ) * Complex.I := by
    rw [hTrRho]
    simp [nfUbm, nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
      map_div₀, map_mul, map_ofNat, Complex.conj_I]; ring
  have t21 : (nfUbm * nfRho01.matrix * nfSwap25ᴴ).trace = (24 / 25 : ℂ) * Complex.I := by
    rw [hTrRho]
    simp [nfUbm, nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
  unfold terminalPT terminalMatter
  rw [show nfCounterContext.T = nfCounterT from rfl,
    show nfCounterContext.ω.matrix = nfOmegaMat from rfl,
    nfCounterT, nfBlockGate_partialTraceRight, t11, t12, t21, t22, t33]
  have hF := nfCounter_terminalPT_form
    ((-24 / 25 : ℂ) * Complex.I) ((24 / 25 : ℂ) * Complex.I)
    (17 / 50 : ℝ) (17 / 50 : ℝ) (4 / 25 : ℝ) (4 / 25 : ℝ) ((-36 / 125 : ℂ) * Complex.I)
    (by push_cast; ring) (by push_cast; ring) (by ring) (by simp; ring)
    (by push_cast; ring) (by push_cast; ring)
  rw [hF]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;> simp [nfPT01]
  all_goals ring

private def nfPTEigVals : Path → ℝ := fun p =>
  if p = (0, 0) then 17 / 50
  else if p = (0, 1) then -16 / 125
  else if p = (1, 0) then 56 / 125
  else 17 / 50

private def nfDiagS : Matter := Matrix.of fun p q : Path =>
  if p = (0, 0) ∧ q = (0, 0) then 1
  else if p = (1, 1) ∧ q = (1, 1) then 1
  else if p = (0, 1) ∧ q = (0, 1) then Complex.I
  else if p = (0, 1) ∧ q = (1, 0) then -Complex.I
  else if p = (1, 0) ∧ q = (0, 1) then 1
  else if p = (1, 0) ∧ q = (1, 0) then 1
  else 0

private def nfDiagSInv : Matter := Matrix.of fun p q : Path =>
  if p = (0, 0) ∧ q = (0, 0) then 1
  else if p = (1, 1) ∧ q = (1, 1) then 1
  else if p = (0, 1) ∧ q = (0, 1) then (-1 / 2 : ℂ) * Complex.I
  else if p = (0, 1) ∧ q = (1, 0) then (1 / 2 : ℂ)
  else if p = (1, 0) ∧ q = (0, 1) then (1 / 2 : ℂ) * Complex.I
  else if p = (1, 0) ∧ q = (1, 0) then (1 / 2 : ℂ)
  else 0

private lemma nfPT01_negativity : SixBirdsQGGR.negativity nfPT01 = 16 / 125 := by
  have hHerm : nfPT01.IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [nfPT01, Matrix.conjTranspose_apply] <;> ring
  have hTr1 : nfPT01.trace = 1 := by
    simp [nfPT01, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hMulInv : nfDiagSInv * nfDiagS = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [nfDiagS, nfDiagSInv, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have hConj : nfPT01 = nfDiagS * Matrix.diagonal (fun p => (nfPTEigVals p : ℂ)) * nfDiagSInv := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [nfPT01, nfDiagS, nfDiagSInv, nfPTEigVals, Matrix.mul_apply, Matrix.diagonal_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
    all_goals (ring_nf; try simp [Complex.I_sq]; try ring)
  have hChar : nfPT01.charpoly = ∏ i : Path, (Polynomial.X - Polynomial.C (nfPTEigVals i : ℂ)) := by
    rw [hConj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hMulInv, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  rw [SixBirdsQGGR.negativity_of_charpoly nfPT01 hHerm hTr1 nfPTEigVals hChar]
  simp [nfPTEigVals, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num

private lemma nfPT01_not_shifted_psd :
    ¬ (nfPT01 + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
  intro hPos
  let v : Path → ℂ := fun p => if p = (0, 1) then Complex.I else if p = (1, 0) then 1 else 0
  have hGe := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPos).2 v)).1
  have hVal : star v ⬝ᵥ ((nfPT01 + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)) *ᵥ v) =
      (-117 / 500 : ℂ) := by
    simp [v, nfPT01, dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    ring_nf; simp [Complex.I_sq]; norm_num
  rw [hVal] at hGe; norm_num at hGe

private lemma nfPT01_not_psd : ¬ nfPT01.PosSemidef := fun hPos =>
  nfPT01_not_shifted_psd
    (hPos.add (Matrix.PosSemidef.one.smul (Complex.le_def.mpr ⟨by norm_num, rfl⟩)))

/-- **THEOREM 3 (`nonflip_abstract_counter` — FS13 Information Obstruction on `R1_1C_C1_CLOCK_NONFLIP_V2`):**
Exact `ℚ(i)` full-`QuantumContext` strongly-NPT faithful mixed–mixed countermodel strictly INSIDE
`R1_1C_C1_CLOCK_NONFLIP_V2` (in fact BOTH Alice and Bob clocks are strictly non-flipping!),
attaining exact rational negativity `16 / 125 > 11 / 1000` while EVERY basis diagonal is strictly
exact PPT! Permanently proves NO abstract `⟨T, D⟩` route can close `R1_1C_C1_CLOCK_NONFLIP_V2`. -/
theorem nonflip_abstract_counter :
    ∃ (ctx : QuantumContext (Fin 3)) (σ τ : QMat) (f : L3 → ℂ) (H : B3) (ρ : Density L3),
      σ.PosSemidef ∧ τ.PosSemidef ∧ σ.det ≠ 0 ∧ τ.det ≠ 0 ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
      R1_1CCell_ClockNonFlip_V2 ctx σ τ ∧
      (¬ Commute (((ctx.LA 1)ᴴ * ctx.LA 0) * σ * ((ctx.LA 1)ᴴ * ctx.LA 0)ᴴ) σ ∧
       ¬ Commute (((ctx.LB 1)ᴴ * ctx.LB 0) * τ * ((ctx.LB 1)ᴴ * ctx.LB 0)ᴴ) τ) ∧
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
      ¬ (AllDiagShiftedPPT1C ctx ∧ AllDecoupledZeroPhase1C ctx H) ∧
      ¬ (terminalPT ctx ρ.matrix + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef ∧
      ¬ (terminalPT ctx ρ.matrix).PosSemidef ∧
      SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix) = 16 / 125 ∧
      ConcreteSemantics.thresholdCompatible .pos
        (SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix)) (1 / 100) (1 / 1000) := by
  have hDetSig : nfSigma.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp [nfSigma]
  have hDetTau : nfTau.det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp [nfTau, nfSigma]
  have hNotPT : ¬ (terminalPT nfCounterContext nfRho01.matrix).PosSemidef := by
    rw [nfCounter_terminalPT_rho01_eq]; exact nfPT01_not_psd
  have hNotAlice : ¬ IsAliceEigenControlledT nfSigma nfCounterContext.T := fun hA =>
    hNotPT (terminalPT_posSemidef_of_aliceEigenControlled nfCounterContext nfSigma nfTau
      nfSigma_psd nfSigma_psd rfl hA nfRho01.matrix nfRho01.positive)
  have hNotBob : ¬ IsBobEigenControlledT nfTau nfCounterContext.T := fun hB =>
    hNotPT (terminalPT_posSemidef_of_bobEigenControlled nfCounterContext nfSigma nfTau
      nfSigma_psd nfSigma_psd rfl hB nfRho01.matrix nfRho01.positive)
  have hNotDressed : ¬ IsUnitaryDressedT1C nfCounterContext := by
    rintro ⟨V, U, _, ⟨hUu, _⟩, hT⟩
    apply nfCounter_terminalMatterH_ne_zero
    unfold terminalMatter
    rw [hT, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hPtr : partialTraceRight ((V * nfCounterContext.ω.matrix * Vᴴ) ⊗ₖ (U * nfCounterH * Uᴴ)) =
        (U * nfCounterH * Uᴴ).trace • (V * nfCounterContext.ω.matrix * Vᴴ) := by
      ext p q
      simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hPtr, Matrix.trace_mul_cycle, hUu, Matrix.one_mul]
    have hTrH : nfCounterH.trace = 0 := by
      simp [nfCounterH, matUnit, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three]
    rw [hTrH, zero_smul]
  have hHermH : nfCounterH.IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [nfCounterH, matUnit, Matrix.conjTranspose_apply]
  have hDiagH : ∀ i : L3, nfCounterH i i = 0 := fun ⟨q, b⟩ => by
    fin_cases q <;> fin_cases b <;> simp [nfCounterH, matUnit]
  have hNeH : nfCounterH ≠ 0 := fun h0 => by
    have := congrFun (congrFun h0 (0, 0)) (0, 1); simp [nfCounterH, matUnit] at this
  have hNeg : SixBirdsQGGR.negativity (terminalPT nfCounterContext nfRho01.matrix) = 16 / 125 := by
    rw [nfCounter_terminalPT_rho01_eq]; exact nfPT01_negativity
  have hInCell1 : R1_1CCell_ClockNonFlip_V2 nfCounterContext nfSigma nfTau := by
    unfold R1_1CCell_ClockNonFlip_V2 R1_1C_BothClockFlip relClockA1C relClockB1C
    exact fun h => nfCounter_both_nonflip.1 h.1
  refine ⟨nfCounterContext, nfSigma, nfTau, nfCounterF, nfCounterH, nfRho01,
    nfSigma_psd, nfSigma_psd, hDetSig, hDetTau, rfl,
    hInCell1, nfCounter_both_nonflip,
    hNotAlice, hNotBob, hNotDressed,
    fun x => by simp only [nfCounterF]; split_ifs <;> simp,
    fun b => by fin_cases b <;> simp [nfCounterF],
    Matrix.isHermitian_one, Commute.one_left _, by simp,
    nfCounter_reached_comparison,
    hHermH, hDiagH, hNeH, nfCounter_exact_ker_iff,
    nfCounter_allDiagExactPPT, nfCounter_not_quadrant4,
    by rw [nfCounter_terminalPT_rho01_eq]; exact nfPT01_not_shifted_psd,
    hNotPT, hNeg, ?_⟩
  rw [hNeg]; simp [ConcreteSemantics.thresholdCompatible]; norm_num

/-! ## Section 4: Literal Local-Clock Kill (`D_A`, `D_B`) & Triviality of Local Letters -/

def nfCounterDA : G3 :=
  localLiftA (nfL0 ⊗ₖ orderProj (B := Fin 3) 0 + nfL1 ⊗ₖ orderProj (B := Fin 3) 1)

def nfCounterDB : G3 :=
  localLiftB (nfL0 ⊗ₖ orderProj (B := Fin 3) 0 + nfL1 ⊗ₖ orderProj (B := Fin 3) 1)

/-- **THEOREM 4 (`nonflip_counter_DA_DB_kill`):**
Literal local clocks `D_A` and `D_B` immediately break `hAnn` on `M_1C_NONFLIP_ABSTRACT_TD` at
the literal kernel probe `matUnit (0, 0) (1, 2)` (`+6i/125 ≠ 0` and `-6i/125 ≠ 0`), forcing
`D_A ∉ G` and `D_B ∉ G`; moreover every `.siteA` or `.siteB` matrix in `NonFlipBellGroup`
is trivial `(1 : Matter) ⊗ₖ U`. -/
theorem nonflip_counter_DA_DB_kill :
    InQuantumShadowKernel nfOmegaMat nfCounterT (matUnit (0, 0) (1, 2)) ∧
    partialTraceRight ((nfCounterT * nfCounterDA) *
      (nfOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (nfCounterT * nfCounterDA)ᴴ) (0, 1) (0, 0) =
      (6 / 125 : ℂ) * Complex.I ∧
    partialTraceRight ((nfCounterT * nfCounterDB) *
      (nfOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (nfCounterT * nfCounterDB)ᴴ) (0, 1) (0, 0) =
      (-6 / 125 : ℂ) * Complex.I ∧
    nfCounterDA ∉ nfCounterContext.G ∧
    nfCounterDB ∉ nfCounterContext.G ∧
    (∀ g : LocalGate (Fin 3), localLiftA g ∈ NonFlipBellGroup → ∃ U : B3, localLiftA g = (1 : Matter) ⊗ₖ U) ∧
    (∀ h : LocalGate (Fin 3), localLiftB h ∈ NonFlipBellGroup → ∃ U : B3, localLiftB h = (1 : Matter) ⊗ₖ U) := by
  have hKer : InQuantumShadowKernel nfOmegaMat nfCounterT (matUnit (0, 0) (1, 2)) := by
    rw [nfCounter_exact_ker_iff]
    refine ⟨fun ⟨q, b⟩ => by fin_cases q <;> fin_cases b <;> simp [matUnit], ?_⟩
    simp [nfCounterH, matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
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
  have hDA_eq : nfCounterDA =
      (nfL0 ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := Fin 3) 0 +
      (nfL1 ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := Fin 3) 1 := by
    ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
    by_cases hb : b1 = b2 <;> simp [nfCounterDA, localLiftA_apply, Matrix.kroneckerMap_apply, hb]
  have hDB_eq : nfCounterDB =
      ((1 : QMat) ⊗ₖ nfL0) ⊗ₖ orderProj (B := Fin 3) 0 +
      ((1 : QMat) ⊗ₖ nfL1) ⊗ₖ orderProj (B := Fin 3) 1 := by
    ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
    by_cases ha : a1 = a2 <;> simp [nfCounterDB, localLiftB_apply, Matrix.kroneckerMap_apply, ha]
  have hDA_conj : nfCounterDA * (nfOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * nfCounterDAᴴ =
      ((nfL0 * nfSigma * nfL1ᴴ) ⊗ₖ nfTau) ⊗ₖ matUnit (0, 0) (1, 2) := by
    rw [hDA_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, hOrdProj_herm 0, hOrdProj_herm 1, Matrix.conjTranspose_one]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, nfOmegaMat,
      hP0E, hP1E, hEP0, hEP1, Matrix.kronecker_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  have hDB_conj : nfCounterDB * (nfOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * nfCounterDBᴴ =
      (nfSigma ⊗ₖ (nfL0 * nfTau * nfL1ᴴ)) ⊗ₖ matUnit (0, 0) (1, 2) := by
    rw [hDB_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, hOrdProj_herm 0, hOrdProj_herm 1, Matrix.conjTranspose_one]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, nfOmegaMat,
      hP0E, hP1E, hEP0, hEP1, Matrix.kronecker_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  have hTrE05 (A B : B3) : (A * matUnit (0, 0) (1, 2) * Bᴴ).trace = (Bᴴ * A) (1, 2) (0, 0) := by
    rw [Matrix.trace_mul_cycle]
    simp [matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  have hPtrEntry (M : Matter) :
      partialTraceRight (nfCounterT * (M ⊗ₖ matUnit (0, 0) (1, 2)) * nfCounterTᴴ) (0, 1) (0, 0) =
        (nfProj 3 * M * (nfProj 0 + nfProj 1 + nfProj 2)) (0, 1) (0, 0) := by
    have hPtrKron (A : Matter) (Y : B3) : partialTraceRight (A ⊗ₖ Y) = Y.trace • A := by
      ext r s
      simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hPtrAdd (A B : G3) : partialTraceRight (A + B) = partialTraceRight A + partialTraceRight B := by
      ext r s; simp [partialTraceRight, Finset.sum_add_distrib]
    have eSwSw : (nfSwap25ᴴ * nfSwap25) (1, 2) (0, 0) = 0 := by
      simp [nfSwap25, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have eSwUbm : (nfSwap25ᴴ * nfUbm) (1, 2) (0, 0) = 0 := by
      simp [nfSwap25, nfUbm, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three]
    have eUbmSw : (nfUbmᴴ * nfSwap25) (1, 2) (0, 0) = 0 := by
      simp [nfSwap25, nfUbm, nfPermMat, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have eUbmUbm : (nfUbmᴴ * nfUbm) (1, 2) (0, 0) = 0 := by
      simp [nfUbm, nfSwap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three]
    have ePsiPsi : (nfUpsiᴴ * nfUpsi) (1, 2) (0, 0) = 0 := by
      simp [nfUpsi, nfPermMat, nfPsiCycleEquiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have eSwPsi : (nfSwap25ᴴ * nfUpsi) (1, 2) (0, 0) = 1 := by
      simp [nfSwap25, nfUpsi, nfPermMat, nfSwap25Equiv, nfPsiCycleEquiv, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    have eUbmPsi : (nfUbmᴴ * nfUpsi) (1, 2) (0, 0) = 1 := by
      simp [nfUbm, nfUpsi, nfPermMat, nfSwap25Equiv, nfPsiCycleEquiv, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    have hP3col0 (A : Matter) : (A * nfProj 3) (0, 1) (0, 0) = 0 := by
      simp [Matrix.mul_apply, nfProj]
    rw [nfCounterT, nfBlockGate_conjTranspose]
    simp only [nfBlockGate, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      hPtrAdd, hPtrKron, hTrE05, eSwSw, eSwUbm, eUbmSw, eUbmUbm, ePsiPsi, eSwPsi, eUbmPsi,
      zero_smul, one_smul, add_zero, zero_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hP3col0, mul_zero]
  have hValDA :
      partialTraceRight ((nfCounterT * nfCounterDA) *
        (nfOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (nfCounterT * nfCounterDA)ᴴ) (0, 1) (0, 0) =
        (6 / 125 : ℂ) * Complex.I := by
    have hAssoc : (nfCounterT * nfCounterDA) * (nfOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) *
        (nfCounterT * nfCounterDA)ᴴ =
        nfCounterT * (nfCounterDA * (nfOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * nfCounterDAᴴ) *
          nfCounterTᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, hDA_conj, hPtrEntry]
    simp [nfProj, nfL0, nfL1, nfSigma, nfTau, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hValDB :
      partialTraceRight ((nfCounterT * nfCounterDB) *
        (nfOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (nfCounterT * nfCounterDB)ᴴ) (0, 1) (0, 0) =
        (-6 / 125 : ℂ) * Complex.I := by
    have hAssoc : (nfCounterT * nfCounterDB) * (nfOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) *
        (nfCounterT * nfCounterDB)ᴴ =
        nfCounterT * (nfCounterDB * (nfOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * nfCounterDBᴴ) *
          nfCounterTᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, hDB_conj, hPtrEntry]
    simp [nfProj, nfL0, nfL1, nfSigma, nfTau, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  have hTrivA : ∀ g : LocalGate (Fin 3), localLiftA g ∈ NonFlipBellGroup →
      ∃ U : B3, localLiftA g = (1 : Matter) ⊗ₖ U := by
    rintro g ⟨U0, U1, U2, U3, _, _, _, _, _, hEq⟩
    have h02 : U0 = U2 := by
      ext i j
      have h := congrFun (congrFun hEq ((0, 0), i)) ((0, 1), j)
      simp [localLiftA_apply, nfBlockGate, nfProj] at h
      linear_combination -(25 / 6 : ℂ) * h
    have h01 : U0 = U1 := by
      ext i j
      have h := congrFun (congrFun hEq ((0, 0), i)) ((1, 1), j)
      simp [localLiftA_apply, nfBlockGate, nfProj, h02] at h
      rw [h02]
      linear_combination 2 * h
    have h23 : U2 = U3 := by
      ext i j
      have h := congrFun (congrFun hEq ((0, 1), i)) ((1, 0), j)
      simp [localLiftA_apply, nfBlockGate, nfProj, h02] at h
      linear_combination -2 * h
    refine ⟨U0, ?_⟩
    rw [hEq, ← h01, ← h02, ← h23, ← h02]
    unfold nfBlockGate
    rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker, nfProj_sum_one]
  have hTrivB : ∀ h : LocalGate (Fin 3), localLiftB h ∈ NonFlipBellGroup →
      ∃ U : B3, localLiftB h = (1 : Matter) ⊗ₖ U := by
    rintro h ⟨U0, U1, U2, U3, _, _, _, _, _, hEq⟩
    have h02 : U0 = U2 := by
      ext i j
      have h0 := congrFun (congrFun hEq ((0, 0), i)) ((1, 0), j)
      simp [localLiftB_apply, nfBlockGate, nfProj] at h0
      linear_combination -(25 / 6 : ℂ) * h0
    have h01 : U0 = U1 := by
      ext i j
      have h0 := congrFun (congrFun hEq ((0, 0), i)) ((1, 1), j)
      simp [localLiftB_apply, nfBlockGate, nfProj, h02] at h0
      rw [h02]
      linear_combination 2 * h0
    have h23 : U2 = U3 := by
      ext i j
      have h0 := congrFun (congrFun hEq ((0, 1), i)) ((1, 0), j)
      simp [localLiftB_apply, nfBlockGate, nfProj, h02] at h0
      linear_combination -2 * h0
    refine ⟨U0, ?_⟩
    rw [hEq, ← h01, ← h02, ← h23, ← h02]
    unfold nfBlockGate
    rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker, nfProj_sum_one]
  refine ⟨hKer, hValDA, hValDB, ?_, ?_, hTrivA, hTrivB⟩
  · intro hMem
    have h0 := (nfCounterContext.hAnn (nfCounterT * nfCounterDA)
      (nfCounterContext.hG_mul _ nfCounterContext.hT_mem _ hMem) _ hKer).1
    have hE := congrFun (congrFun h0 (0, 1)) (0, 0)
    change partialTraceRight ((nfCounterT * nfCounterDA) *
      (nfOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (nfCounterT * nfCounterDA)ᴴ) (0, 1) (0, 0) = 0 at hE
    rw [hValDA] at hE
    have hIm := congrArg Complex.im hE
    simp at hIm
  · intro hMem
    have h0 := (nfCounterContext.hAnn (nfCounterT * nfCounterDB)
      (nfCounterContext.hG_mul _ nfCounterContext.hT_mem _ hMem) _ hKer).1
    have hE := congrFun (congrFun h0 (0, 1)) (0, 0)
    change partialTraceRight ((nfCounterT * nfCounterDB) *
      (nfOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (nfCounterT * nfCounterDB)ᴴ) (0, 1) (0, 0) = 0 at hE
    rw [hValDB] at hE
    have hIm := congrArg Complex.im hE
    simp at hIm

end NonFlipCountermodel

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CClockNonFlipClose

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

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Short-name top-level export: universal faithful `ClockNonFlip` trace equivalence. -/
theorem r1_1c_nonflip_trace_iff
    (ctx : QuantumContext B) (σ τ : CMatrix Qubit Qubit)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    R1_1CCell_ClockNonFlip_V2 ctx σ τ ↔
      (ctx.LA 0 * σ * (ctx.LA 1)ᴴ).trace ≠ 0 ∨ (ctx.LB 0 * τ * (ctx.LB 1)ᴴ).trace ≠ 0 :=
  nonflip_trace_iff ctx σ τ hσ hτ hDetσ hDetτ hω

/-- Short-name top-level export: universal `ClockNonFlip` local-letter cross-order population
annihilation on individual output labels. -/
theorem r1_1c_nonflip_letter_pop_zero
    (ctx : QuantumContext B) (σ τ : CMatrix Qubit Qubit)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Qubit × B) (hCross : i.1 ≠ j.1) (hNonEdge : H j i = 0) (r : Qubit × B) :
    (¬ Commute (((ctx.LB 1)ᴴ * ctx.LB 0) * τ * ((ctx.LB 1)ᴴ * ctx.LB 0)ᴴ) τ →
      ∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)), localLiftA g ∈ ctx.G →
        (∑ a : Qubit,
          (g * ((ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ) ⊗ₖ matUnit i j) * gᴴ) (a, r) (a, r)) = 0) ∧
    (¬ Commute (((ctx.LA 1)ᴴ * ctx.LA 0) * σ * ((ctx.LA 1)ᴴ * ctx.LA 0)ᴴ) σ →
      ∀ h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)), localLiftB h ∈ ctx.G →
        (∑ b : Qubit,
          (h * ((ctx.LB i.1 * τ * (ctx.LB j.1)ᴴ) ⊗ₖ matUnit i j) * hᴴ) (b, r) (b, r)) = 0) :=
  nonflip_letter_pop_zero ctx σ τ hσ hτ hDetσ hDetτ hω H hKer i j hCross hNonEdge r

/-- Short-name top-level export: exact `ℚ(i)` full-`QuantumContext` strongly-NPT abstract `⟨T, D⟩`
countermodel (`FS13` obstruction) strictly INSIDE `R1_1C_C1_CLOCK_NONFLIP_V2` (`negativity = 16/125`). -/
theorem r1_1c_nonflip_abstract_counter :
    ∃ (ctx : QuantumContext (Fin 3)) (σ τ : CMatrix Qubit Qubit)
      (f : (Qubit × Fin 3) → ℂ) (H : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))
      (ρ : Density (Qubit × Fin 3)),
      σ.PosSemidef ∧ τ.PosSemidef ∧ σ.det ≠ 0 ∧ τ.det ≠ 0 ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
      R1_1CCell_ClockNonFlip_V2 ctx σ τ ∧
      (¬ Commute (((ctx.LA 1)ᴴ * ctx.LA 0) * σ * ((ctx.LA 1)ᴴ * ctx.LA 0)ᴴ) σ ∧
       ¬ Commute (((ctx.LB 1)ᴴ * ctx.LB 0) * τ * ((ctx.LB 1)ᴴ * ctx.LB 0)ᴴ) τ) ∧
      ¬ IsAliceEigenControlledT σ ctx.T ∧
      ¬ IsBobEigenControlledT τ ctx.T ∧
      ¬ IsUnitaryDressedT1C ctx ∧
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b : Fin 3, f (0, b) = -f (1, b)) ∧
      (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)).IsHermitian ∧
      Commute (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ctx.ω.matrix ∧
      (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) * 1 * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))) =
        ((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      (∀ i : Qubit × Fin 3, (terminalPT ctx (Matrix.single i i (1 : ℂ))).PosSemidef) ∧
      ¬ (AllDiagShiftedPPT1C ctx ∧ AllDecoupledZeroPhase1C ctx H) ∧
      ¬ (terminalPT ctx ρ.matrix +
          ((11 / 1000 : ℝ) : ℂ) • (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))).PosSemidef ∧
      ¬ (terminalPT ctx ρ.matrix).PosSemidef ∧
      SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix) = 16 / 125 ∧
      ConcreteSemantics.thresholdCompatible .pos
        (SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix)) (1 / 100) (1 / 1000) :=
  nonflip_abstract_counter

/-- Short-name top-level export: literal local clocks `D_A, D_B` immediately kill
`M_1C_NONFLIP_ABSTRACT_TD` at `±6i/125` and every `.siteA`/`.siteB` element of `NonFlipBellGroup`
is trivial `(1 : Matter) ⊗ₖ U`. -/
theorem r1_1c_nonflip_counter_DA_DB_kill :
    InQuantumShadowKernel nfCounterContext.ω.matrix nfCounterContext.T (matUnit (0, 0) (1, 2)) ∧
    partialTraceRight ((nfCounterContext.T * nfCounterDA) *
      (nfCounterContext.ω.matrix ⊗ₖ matUnit (0, 0) (1, 2)) * (nfCounterContext.T * nfCounterDA)ᴴ)
        (0, 1) (0, 0) = (6 / 125 : ℂ) * Complex.I ∧
    partialTraceRight ((nfCounterContext.T * nfCounterDB) *
      (nfCounterContext.ω.matrix ⊗ₖ matUnit (0, 0) (1, 2)) * (nfCounterContext.T * nfCounterDB)ᴴ)
        (0, 1) (0, 0) = (-6 / 125 : ℂ) * Complex.I ∧
    nfCounterDA ∉ nfCounterContext.G ∧
    nfCounterDB ∉ nfCounterContext.G ∧
    (∀ g : CMatrix (Qubit × (Qubit × Fin 3)) (Qubit × (Qubit × Fin 3)),
      localLiftA g ∈ NonFlipBellGroup →
      ∃ U : CMatrix (Qubit × Fin 3) (Qubit × Fin 3),
        localLiftA g = (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ U) ∧
    (∀ h : CMatrix (Qubit × (Qubit × Fin 3)) (Qubit × (Qubit × Fin 3)),
      localLiftB h ∈ NonFlipBellGroup →
      ∃ U : CMatrix (Qubit × Fin 3) (Qubit × Fin 3),
        localLiftB h = (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ U) :=
  nonflip_counter_DA_DB_kill

end SixBirdsQGGR.Verdict
