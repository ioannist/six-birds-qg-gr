import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BCell1SignedStruct
import SixBirdsQGGR.Foundation.Negativity

/-!
# Information Obstruction (`FS13`) on Abstract `⟨T, D⟩` for `V2.V.ROWS.Q.1B` Cell `C1`
& Universal Local-Letter Structural Laws

Strictly additive Lean 4 module under
`WAVE-20261203C-R1-1B-CELL1-LITERAL-WORD-CLOSE-NEON`
(`V2.V.ROWS.Q.1B`, route `ROUTE-R1-1B-SIGNED-WITNESS`), with ZERO edits to any frozen
upstream Lean file and ZERO extra axioms.

Establishes:

1. **Universal Relative-Clock Factor Independence (`r1_1b_relClock_factor_linIndep`):**
   Uniformly across EVERY finite nonempty bus `B` and EVERY `QuantumContext B` with product
   matter state `ω = σ ⊗ₖ τ` (`σ, τ ⪰ 0`, `σ ≠ 0`, `τ ≠ 0`), both pairs
   `![R_A * σ, σ * R_A]` and `![R_B * τ, τ * R_B]` (where `R_A = (LA 1)ᴴ * LA 0`,
   `R_B = (LB 1)ᴴ * LB 0`) are linearly independent over `ℂ`, and neither `σ` nor `τ` can equal
   `(1/2) • 1`.

2. **Universal Local-Letter Order-Projected Vanishing (`r1_1b_local_letter_orderProj_zero`):**
   Uniformly across EVERY finite nonempty bus `B`, EVERY `.siteA` letter `g` (`localLiftA g ∈ ctx.G`),
   EVERY `.siteB` letter `h` (`localLiftB h ∈ ctx.G`), and EVERY `X ∈ InQuantumShadowKernel`,
   `orderProjMatter ctx (localLiftA g) X c = 0` and `orderProjMatter ctx (localLiftB h) X c = 0`
   for BOTH `c = 0, 1`.

3. **Exact `ℚ(i)` Full-Group Strongly-NPT Countermodel on `B = Fin 3`
   (`r1_1b_c1_abstract_TD_countermodel` & mirror `r1_1b_c1_abstract_TD_mirror`):**
   Constructs `c1bCounterContext : QuantumContext (Fin 3)` (`ω = |0⟩⟨0| ⊗ diag(25/57, 32/57)`,
   `LA = LB = (Z, X)`, `G = Cell1B_BellGroup ⊇ ⟨T, Tᴴ, D⟩`, `H = X_{01}`, `K = 1`,
   `f = (1, 1, -1, -1, -1, 1)`) satisfying ALL abstract `⟨T, D⟩` hypotheses of
   `r1_1b_3cell_partition` Cell `C1` (`¬ IsAliceEigenControlledT`, `¬ IsBobEigenControlledT`,
   `¬ IsUnitaryDressedT1B`, exact Case-K1 reached comparison, exact Strict-B2 rank-7 kernel,
   `AllDiagShiftedPPT1B` at `11/1000`, `¬ AllDecoupledZeroPhase1B`), yet attaining exact
   rational negativity `4/57 > 11/1000` on valid bus density `ρ = |+_{01}⟩⟨+_{01}|` — in BOTH
   one-pure product orientations (`σ.det = 0 ∧ τ.det ≠ 0` and `σ.det ≠ 0 ∧ τ.det = 0`).
   Permanently proves (`FS13`) that NO abstract `⟨T, D⟩`-only route can close `1B` Cell `C1`.

4. **Immediate Kill by Literal Local Clocks `D_A` and `D_B` (`r1_1b_c1_counter_killed_DA_DB`):**
   Proves `matUnit (0, 0) (1, 2)` lies in the native kernel of `c1bCounterContext`, yet
   `T * D_A` produces exact nonzero matter entry `32 / 57 ≠ 0` and `T * D_B` produces exact
   nonzero matter entry `-32 / 57 ≠ 0`, showing `D_A ∉ c1bCounterContext.G` and
   `D_B ∉ c1bCounterContext.G`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BCell1LiteralClose

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR1SepClockBoundary
open HeadlineShadowGQuantumB2NativeR1LiteralPolytope
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1BFinitePartition
open HeadlineShadowGQuantumB2NativeR1OnePureCloseAll
open HeadlineShadowGQuantumB2NativeR1OnePureAdjointClose
open HeadlineShadowGQuantumB2NativeR1BCell1Obstruction
open HeadlineShadowGQuantumB2NativeR1BCell1SignedStruct

open private qubit_nonscalar_unitary_eigenbasis from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private kronecker_linIndep_two_left kronecker_linIndep_two_right from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureLetterRigid

private abbrev Label (B : Type) := Qubit × B
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev LocalGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Section 1: Universal Relative-Clock Factor Independence & Local-Letter `orderProjMatter = 0` -/

section UniversalLocalLetterLaws

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- A nonzero PSD `2 × 2` matrix has nonzero trace. -/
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

/-- In any `QuantumContext B` with product state `ω = σ ⊗ₖ τ` (`σ, τ ⪰ 0`, `σ ≠ 0`, `τ ≠ 0`),
the relative Bob clock `RB = (LB 1)ᴴ * LB 0` cannot commute with `τ`. -/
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
  · -- `τ = (ev 0) • 1`: use `qubit_nonscalar_unitary_eigenbasis` on `RB`!
    have hτScalar : τ = (ev 0 : ℂ) • (1 : QMat) := by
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
  · -- `ev 0 ≠ ev 1`: `Uᴴ * RB * U` commutes with `diag(ev 0, ev 1)`, so it is diagonal!
    let R' : QMat := Uᴴ * RB * U
    have hR'Diag : R' 0 1 = 0 ∧ R' 1 0 = 0 := by
      have hC' : R' * Matrix.diagonal (fun k => (ev k : ℂ)) =
          Matrix.diagonal (fun k => (ev k : ℂ)) * R' := by
        have hD : Matrix.diagonal (fun k => (ev k : ℂ)) = Uᴴ * τ * U := by
          rw [hSpec]
          calc
            Matrix.diagonal (fun k => (ev k : ℂ))
                = 1 * Matrix.diagonal (fun k => (ev k : ℂ)) * 1 := by simp
            _ = (Uᴴ * U) * Matrix.diagonal (fun k => (ev k : ℂ)) * (Uᴴ * U) := by
                  rw [hU_unit.1]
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
      have hDiff : (ev 0 : ℂ) - (ev 1 : ℂ) ≠ 0 := by
        intro h; apply hEqEv
        exact Complex.ofReal_injective (sub_eq_zero.mp h)
      refine ⟨?_, ?_⟩
      · have h0 : R' 0 1 * ((ev 0 : ℂ) - (ev 1 : ℂ)) = 0 := by linear_combination -h01
        exact (mul_eq_zero.mp h0).resolve_right hDiff
      · have h0 : R' 1 0 * ((ev 0 : ℂ) - (ev 1 : ℂ)) = 0 := by linear_combination h10
        exact (mul_eq_zero.mp h0).resolve_right hDiff
    -- Columns of `U` are eigenvectors of `RB` and diagonalize `τ`!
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

/-- Linear independence of `![RB * τ, τ * RB]` over `ℂ`. -/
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
    intro h0
    apply hτNe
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
        have := eq_neg_of_add_eq_zero_left hg
        simpa [neg_smul] using this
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
      apply mul_right_cancel₀ hTrNe
      rw [one_mul]; exact hTrEq.symm
    rw [hμ1, one_smul] at hProp
    exact relClockB_not_commute_tau ctx σ τ hσ hτ hω hProp

/-- **Theorem 1 (`r1_1b_relClock_factor_linIndep`):**
Uniformly across ALL finite nonempty `B` and ALL product contexts `ω = σ ⊗ₖ τ`
(`σ, τ ⪰ 0`, `σ ≠ 0`, `τ ≠ 0`), both relative-clock commutator pairs
`![R_A * σ, σ * R_A]` and `![R_B * τ, τ * R_B]` are linearly independent over `ℂ`,
and neither factor can be the maximally mixed state `(1/2) • 1`. -/
theorem relClock_factor_linIndep (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hσNe : σ ≠ 0) (hτNe : τ ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    LinearIndependent ℂ ![((ctx.LA 1)ᴴ * ctx.LA 0) * σ, σ * ((ctx.LA 1)ᴴ * ctx.LA 0)] ∧
    LinearIndependent ℂ ![((ctx.LB 1)ᴴ * ctx.LB 0) * τ, τ * ((ctx.LB 1)ᴴ * ctx.LB 0)] ∧
    σ ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat) ∧ τ ≠ ((1 / 2 : ℝ) : ℂ) • (1 : QMat) := by
  have hB := relClockB_tau_linIndep ctx σ τ hσ hτ hτNe hω
  have hωSwap : ctx.swap.ω.matrix = τ ⊗ₖ σ := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω, swapPathMatrix_kronecker]
  have hA : LinearIndependent ℂ ![((ctx.LA 1)ᴴ * ctx.LA 0) * σ, σ * ((ctx.LA 1)ᴴ * ctx.LA 0)] :=
    relClockB_tau_linIndep ctx.swap τ σ hτ hσ hσNe hωSwap
  refine ⟨hA, hB, ?_, ?_⟩
  · intro hEq
    apply relClockB_not_commute_tau ctx.swap τ σ hτ hσ hωSwap
    change ((ctx.LA 1)ᴴ * ctx.LA 0) * σ = σ * ((ctx.LA 1)ᴴ * ctx.LA 0)
    rw [hEq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · intro hEq
    apply relClockB_not_commute_tau ctx σ τ hσ hτ hω
    change ((ctx.LB 1)ᴴ * ctx.LB 0) * τ = τ * ((ctx.LB 1)ᴴ * ctx.LB 0)
    rw [hEq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- Factoring `orderProjMatter` of a `.siteA` letter as `(order-c Alice readout) ⊗ₖ τ`. -/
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

/-- **Theorem 2 (`r1_1b_local_letter_orderProj_zero`):**
Uniformly across ALL finite nonempty `B`, ALL product states `ω = σ ⊗ₖ τ` (`σ, τ ⪰ 0`, `σ, τ ≠ 0`),
ALL `.siteA` letters `g` (`localLiftA g ∈ ctx.G`), ALL `.siteB` letters `h` (`localLiftB h ∈ ctx.G`),
and ALL `X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`:
`orderProjMatter ctx (localLiftA g) X c = 0` and `orderProjMatter ctx (localLiftB h) X c = 0`
for BOTH `c = 0, 1`. -/
theorem local_letter_orderProj_zero (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hσNe : σ ≠ 0) (hτNe : τ ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (∀ g : LocalGate B, localLiftA g ∈ ctx.G → ∀ c : Qubit,
      orderProjMatter ctx (localLiftA g) X c = 0) ∧
    (∀ h : LocalGate B, localLiftB h ∈ ctx.G → ∀ c : Qubit,
      orderProjMatter ctx (localLiftB h) X c = 0) := by
  have hSiteA (ctx' : QuantumContext B) (σ' τ' : QMat)
      (hσ' : σ'.PosSemidef) (hτ' : τ'.PosSemidef) (hσNe' : σ' ≠ 0) (hτNe' : τ' ≠ 0)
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
    have hIndB := (relClock_factor_linIndep ctx' σ' τ' hσ' hτ' hσNe' hτNe' hω').2.1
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
  refine ⟨fun g hg c => hSiteA ctx σ τ hσ hτ hσNe hτNe hω X hX g hg c, fun h hh c => ?_⟩
  -- Transport `.siteB` via `ctx.swap`!
  have hωSwap : ctx.swap.ω.matrix = τ ⊗ₖ σ := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω, swapPathMatrix_kronecker]
  have hXSwap : InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X :=
    (inQuantumShadowKernel_swap_iff ctx X).mpr hX
  have hhSwap : localLiftA h ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA h) ∈ ctx.G
    have hEq : swapWholeMatrix (localLiftA h) = localLiftB h := by
      ext ⟨⟨a₁, b₁⟩, k₁⟩ ⟨⟨a₂, b₂⟩, k₂⟩
      simp [swapWholeMatrix, swapWholeEquiv]
    rwa [hEq]
  have hZeroSwap := hSiteA ctx.swap τ σ hτ hσ hτNe hσNe hωSwap X hXSwap h hhSwap c
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hEntry := congrFun (congrFun hZeroSwap (b₁, a₁)) (b₂, a₂)
  simp only [Matrix.zero_apply] at hEntry ⊢
  have hSwapOP : orderProjMatter ctx.swap (localLiftA h) X c (b₁, a₁) (b₂, a₂) =
      orderProjMatter ctx (localLiftB h) X c (a₁, b₁) (a₂, b₂) := by
    have hEq : localLiftA h = swapWholeMatrix (localLiftB h) := by
      ext ⟨⟨x₁, y₁⟩, k₁⟩ ⟨⟨x₂, y₂⟩, k₂⟩
      simp [swapWholeMatrix, swapWholeEquiv]
    simp only [orderProjMatter, hEq]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hConj : swapWholeMatrix (localLiftB h) * (ctx.swap.ω.matrix ⊗ₖ X) *
        (swapWholeMatrix (localLiftB h))ᴴ =
        swapWholeMatrix (localLiftB h * (ctx.ω.matrix ⊗ₖ X) * (localLiftB h)ᴴ) := by
      change swapWholeMatrix (localLiftB h) * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) *
        (swapWholeMatrix (localLiftB h))ᴴ = _
      rw [swapWholeMatrix_kronecker, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul,
        ← swapWholeMatrix_mul]
    rw [hConj]
    rfl
  rwa [hSwapOP] at hEntry

end UniversalLocalLetterLaws

/-! ## Section 2: Exact `ℚ(i)` Abstract `⟨T, D⟩` Strongly-NPT Countermodel `M_1B_BELL_C1_INF_Q` -/

section CountermodelConstruction

private abbrev L3 := Label (Fin 3)
private abbrev B3 := BusMat (Fin 3)
private abbrev G3 := Gate (Fin 3)

private def pauliZ : QMat := Matrix.of ![![1, 0], ![0, -1]]
private def pauliX : QMat := Matrix.of ![![0, 1], ![1, 0]]

private def c1bSigma : QMat := Matrix.of ![![1, 0], ![0, 0]]
private def c1bTau : QMat := Matrix.of ![![(25 / 57 : ℂ), 0], ![0, (32 / 57 : ℂ)]]
private def c1bCounterOmegaMat : Matter := c1bSigma ⊗ₖ c1bTau

/-- Bell projectors on `Path = Qubit × Qubit`. -/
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

/-- Membership in the active same-order edge pair `{(0, 0), (0, 1)}`. -/
private def in01 (x : L3) : Bool :=
  x.1 == 0 && (x.2 == 0 || x.2 == 1)

/-- Exact `ℚ(i)` `(7/25, 24/25)` rotation on `{(0,0), (0,1)}` (`R01ᴴ = -R01`, `R01^2 = -I` on `{0,1}`). -/
private def c1bR01 : B3 := fun i j =>
  if i = (0, 0) ∧ j = (0, 0) then (7 / 25 : ℂ) * Complex.I
  else if i = (0, 0) ∧ j = (0, 1) then (24 / 25 : ℂ) * Complex.I
  else if i = (0, 1) ∧ j = (0, 0) then (24 / 25 : ℂ) * Complex.I
  else if i = (0, 1) ∧ j = (0, 1) then (-7 / 25 : ℂ) * Complex.I
  else if i = j then 1 else 0

/-- Permutation swapping `(0, 2) ↔ (1, 2)` and fixing all other labels. -/
private def swap25Equiv : L3 ≃ L3 where
  toFun x := if x = (0, 2) then (1, 2) else if x = (1, 2) then (0, 2) else x
  invFun x := if x = (0, 2) then (1, 2) else if x = (1, 2) then (0, 2) else x
  left_inv x := by rcases x with ⟨q, b⟩; fin_cases q <;> fin_cases b <;> rfl
  right_inv x := by rcases x with ⟨q, b⟩; fin_cases q <;> fin_cases b <;> rfl

/-- 3-cycle `(0, 0) ↦ (0, 2) ↦ (1, 2) ↦ (0, 0)` fixing `(0, 1), (1, 0), (1, 1)`. -/
private def psiCycleEquiv : L3 ≃ L3 where
  toFun x := if x = (0, 0) then (0, 2) else if x = (0, 2) then (1, 2)
    else if x = (1, 2) then (0, 0) else x
  invFun x := if x = (0, 2) then (0, 0) else if x = (1, 2) then (0, 2)
    else if x = (0, 0) then (1, 2) else x
  left_inv x := by rcases x with ⟨q, b⟩; fin_cases q <;> fin_cases b <;> rfl
  right_inv x := by rcases x with ⟨q, b⟩; fin_cases q <;> fin_cases b <;> rfl

private def permMat (π : L3 ≃ L3) : B3 := fun i j => if i = π j then 1 else 0

private def c1bSwap25 : B3 := permMat swap25Equiv
private def c1bUbm : B3 := fun i j =>
  if i = (0, 0) ∧ j = (0, 0) then (7 / 25 : ℂ) * Complex.I
  else if i = (0, 0) ∧ j = (0, 1) then (24 / 25 : ℂ) * Complex.I
  else if i = (0, 1) ∧ j = (0, 0) then (24 / 25 : ℂ) * Complex.I
  else if i = (0, 1) ∧ j = (0, 1) then (-7 / 25 : ℂ) * Complex.I
  else if i = swap25Equiv j then 1 else 0
private def c1bUpsi : B3 := permMat psiCycleEquiv

private lemma c1bUbm_eq_mul : c1bUbm = c1bSwap25 * c1bR01 := by
  ext ⟨q1, b1⟩ ⟨q2, b2⟩
  fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
    simp [c1bUbm, c1bSwap25, c1bR01, permMat, swap25Equiv, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]

private def c1bCounterT : G3 := bellBlockGate c1bSwap25 c1bUbm c1bUpsi c1bUpsi
private def c1bCounterH : B3 := matUnit (0, 0) (0, 1) + matUnit (0, 1) (0, 0)
private def c1bCounterF : L3 → ℂ := fun x =>
  if x = (0, 0) ∨ x = (0, 1) ∨ x = (1, 2) then 1 else -1

private def c1bZord : B3 := Matrix.diagonal fun x : L3 => if x.1 = 0 then (1 : ℂ) else -1

private lemma c1bR01_props :
    c1bR01ᴴ * c1bR01 = 1 ∧ c1bR01 * c1bR01ᴴ = 1 ∧
    (∀ i j, in01 i = true → in01 j = true → c1bR01ᴴ i j = -c1bR01 i j) ∧
    (∀ i j, in01 i = true → in01 j = true → (c1bR01 * c1bR01) i j = if i = j then -1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1bR01, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three, map_div₀, map_mul, map_ofNat,
        Complex.conj_I] <;> ring_nf <;> simp [Complex.I_sq]
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1bR01, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three, map_div₀, map_mul, map_ofNat,
        Complex.conj_I] <;> ring_nf <;> simp [Complex.I_sq]
  · intro ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [in01, c1bR01, Matrix.conjTranspose_apply] at h1 h2 ⊢
  · intro ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [in01, c1bR01, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three] at h1 h2 ⊢ <;> ring_nf <;> simp [Complex.I_sq]

/-- Structural invariant for the `(Φ+, Φ-)` bus unitary pair in `Cell1B_BellGroup`. -/
private def IsPhiPair (U1 U2 : B3) : Prop :=
  (U1ᴴ * U1 = 1 ∧ U1 * U1ᴴ = 1) ∧
  (U2ᴴ * U2 = 1 ∧ U2 * U2ᴴ = 1) ∧
  (∀ i j, in01 i ≠ in01 j → U1 i j = 0 ∧ U2 i j = 0) ∧
  (∃ s1 : ℂ, (s1 = 1 ∨ s1 = -1) ∧
    ∀ i j, in01 i = true → in01 j = true → U1 i j = if i = j then s1 else 0) ∧
  ((∃ s2 : ℂ, (s2 = 1 ∨ s2 = -1) ∧
      ∀ i j, in01 i = true → in01 j = true → U2 i j = if i = j then s2 else 0) ∨
   (∃ s2 : ℂ, (s2 = 1 ∨ s2 = -1) ∧
      ∀ i j, in01 i = true → in01 j = true → U2 i j = s2 * c1bR01 i j)) ∧
  (∃ (π : L3 ≃ L3) (d1 d2 : L3 → ℂ),
    (∀ i, in01 i = false → in01 (π i) = false) ∧
    (∀ i, d1 i * star (d1 i) = 1) ∧
    (∀ i, d2 i * star (d2 i) = 1) ∧
    (∀ i j, in01 i = false → in01 j = false → U1 i j = if i = π j then d1 j else 0) ∧
    (∀ i j, in01 i = false → in01 j = false → U2 i j = if i = π j then d2 j else 0))

/-- Structural invariant for the `(Ψ+, Ψ-)` monomial bus unitary pair in `Cell1B_BellGroup`. -/
private def IsPsiPair (U3 U4 : B3) : Prop :=
  ∃ (σ : L3 ≃ L3) (d3 d4 : L3 → ℂ),
    (∀ i, d3 i * star (d3 i) = 1) ∧
    (∀ i, d4 i * star (d4 i) = 1) ∧
    (∀ i j, U3 i j = if i = σ j then d3 j else 0) ∧
    (∀ i j, U4 i j = if i = σ j then d4 j else 0)

/-- The closed Bell-block unitary subgroup `Cell1B_BellGroup ⊇ ⟨T, Tᴴ, D⟩`. -/
def Cell1B_BellGroup : Set G3 :=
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
      · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
        simp [hij, hne]
    · intro k _ hk; simp [hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hU]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j
      · subst hij; simp only [Equiv.apply_symm_apply, ↓reduceIte]; exact hd (σ.symm i)
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      have hne : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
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
    · have hne : j ≠ σ i := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
      simp [h, hne]
  · intro i j
    simp only [Matrix.conjTranspose_apply, hU4]
    by_cases h : i = σ.symm j
    · subst h; simp
    · have hne : j ≠ σ i := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
      simp [h, hne]

private lemma isPhiPair_one : IsPhiPair 1 1 := by
  refine ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ?_, ?_, Or.inl ?_, ?_⟩
  · intro i j hne
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    simp [hij]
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
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private lemma neg_sign {a : ℂ} (ha : a = 1 ∨ a = -1) : -a = 1 ∨ -a = -1 := by
  rcases ha with rfl | rfl <;> norm_num

private lemma isPhiPair_mul {U1 U2 V1 V2 : B3} (hU : IsPhiPair U1 U2) (hV : IsPhiPair V1 V2) :
    IsPhiPair (U1 * V1) (U2 * V2) := by
  rcases hU with ⟨hU1u, hU2u, hUblk, ⟨s1, hs1, hU1_01⟩, hU2_01, ⟨π₁, d1, d2, hπ₁, hd1, hd2, hU1_off, hU2_off⟩⟩
  rcases hV with ⟨hV1u, hV2u, hVblk, ⟨t1, ht1, hV1_01⟩, hV2_01, ⟨π₂, e1, e2, hπ₂, he1, he2, hV1_off, hV2_off⟩⟩
  refine ⟨mul_unitary_pair hU1u hV1u, mul_unitary_pair hU2u hV2u, ?_, ?_, ?_, ?_⟩
  · intro i j hne
    refine ⟨?_, ?_⟩
    · simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : in01 i = in01 k
      · have hkj : in01 k ≠ in01 j := hik ▸ hne
        rw [(hVblk k j hkj).1, mul_zero]
      · rw [(hUblk i k hik).1, zero_mul]
    · simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : in01 i = in01 k
      · have hkj : in01 k ≠ in01 j := hik ▸ hne
        rw [(hVblk k j hkj).2, mul_zero]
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
      have hSq := c1bR01_props.2.2.2 i j hi hj
      have hSum : (U2 * V2) i j = (s2 * t2) * (c1bR01 * c1bR01) i j := by
        simp only [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : in01 k = true
        · rw [hU2r i k hi hk, hV2r k j hk hj]; ring
        · have hkf : in01 k = false := Bool.eq_false_iff.mpr hk
          rw [(hUblk i k (by simp [hi, hkf])).2, zero_mul]
          have hR0 : c1bR01 i k = 0 := by
            rcases i with ⟨qi, bi⟩; rcases k with ⟨qk, bk⟩
            fin_cases qi <;> fin_cases bi <;> fin_cases qk <;> fin_cases bk <;>
              simp [in01, c1bR01] at hi hkf ⊢
          rw [hR0, zero_mul, mul_zero]
      rw [hSum, hSq]
      by_cases hij : i = j <;> simp [hij]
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
    -- Bijection `π` maps the 4-element finite set `{x | in01 x = false}` into itself, hence onto!
    have hInj : ∀ a b, in01 a = false → in01 b = false → π a = π b → a = b :=
      fun _ _ _ _ h => π.injective h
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
    have hxEq : π.symm i = x := by rw [← hxi, Equiv.symm_apply_apply]
    rw [hxEq]; exact (Finset.mem_filter.mp hx).2
  refine ⟨⟨by simpa using hU1u.2, by simpa using hU1u.1⟩,
    ⟨by simpa using hU2u.2, by simpa using hU2u.1⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hne
    simp only [Matrix.conjTranspose_apply]
    have hji := hUblk j i (Ne.symm hne)
    exact ⟨by rw [hji.1, star_zero], by rw [hji.2, star_zero]⟩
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
      simp only [Matrix.conjTranspose_apply, hU2r j i hj hi, star_mul', hStarSign s2 hs2]
      have hR := c1bR01_props.2.2.1 i j hi hj
      simp only [Matrix.conjTranspose_apply] at hR
      rw [hR]; ring
  · refine ⟨π.symm, fun j => star (d1 (π.symm j)), fun j => star (d2 (π.symm j)), hπSymm,
      fun j => by rw [star_star, mul_comm]; exact hd1 _,
      fun j => by rw [star_star, mul_comm]; exact hd2 _, ?_, ?_⟩
    · intro i j hi hj
      simp only [Matrix.conjTranspose_apply, hU1_off j i hj hi]
      by_cases h : i = π.symm j
      · subst h; simp
      · have hne : j ≠ π i := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
        simp [h, hne]
    · intro i j hi hj
      simp only [Matrix.conjTranspose_apply, hU2_off j i hj hi]
      by_cases h : i = π.symm j
      · subst h; simp
      · have hne : j ≠ π i := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
        simp [h, hne]

private lemma cell1B_bellGroup_unit : ∀ W ∈ Cell1B_BellGroup, Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  rintro W ⟨U1, U2, U3, U4, hPhi, hPsi, rfl⟩
  have hPsiU := isPsiPair_unitary hPsi
  refine ⟨?_, ?_⟩
  · rw [bellBlockGate_conjTranspose, bellBlockGate_mul, hPhi.1.1, hPhi.2.1.1,
      hPsiU.1.1, hPsiU.2.1, bellBlockGate_one]
  · rw [bellBlockGate_conjTranspose, bellBlockGate_mul, hPhi.1.2, hPhi.2.1.2,
      hPsiU.1.2, hPsiU.2.2, bellBlockGate_one]

private lemma cell1B_bellGroup_one : (1 : G3) ∈ Cell1B_BellGroup :=
  ⟨1, 1, 1, 1, isPhiPair_one, isPsiPair_one, bellBlockGate_one.symm⟩

private lemma cell1B_bellGroup_mul : ∀ W₁ ∈ Cell1B_BellGroup, ∀ W₂ ∈ Cell1B_BellGroup,
    W₁ * W₂ ∈ Cell1B_BellGroup := by
  rintro W₁ ⟨U1, U2, U3, U4, hP1, hQ1, rfl⟩ W₂ ⟨V1, V2, V3, V4, hP2, hQ2, rfl⟩
  exact ⟨U1 * V1, U2 * V2, U3 * V3, U4 * V4, isPhiPair_mul hP1 hP2, isPsiPair_mul hQ1 hQ2,
    bellBlockGate_mul U1 U2 U3 U4 V1 V2 V3 V4⟩

private lemma cell1B_bellGroup_adj : ∀ W ∈ Cell1B_BellGroup, Wᴴ ∈ Cell1B_BellGroup := by
  rintro W ⟨U1, U2, U3, U4, hP, hQ, rfl⟩
  exact ⟨U1ᴴ, U2ᴴ, U3ᴴ, U4ᴴ, isPhiPair_adj hP, isPsiPair_adj hQ,
    bellBlockGate_conjTranspose U1 U2 U3 U4⟩

private def c1bLA : Qubit → QMat := fun c => if c = 0 then pauliZ else pauliX
private def c1bLB : Qubit → QMat := fun c => if c = 0 then pauliZ else pauliX

private lemma c1bD_eq_bellBlockGate :
    sharedTemporalOp (B := Fin 3) c1bLA c1bLB =
      bellBlockGate 1 c1bZord (-c1bZord) (-1) := by
  ext ⟨⟨a1, b1⟩, ⟨q1, k1⟩⟩ ⟨⟨a2, b2⟩, ⟨q2, k2⟩⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    fin_cases q1 <;> fin_cases q2 <;>
    by_cases hk : k1 = k2 <;>
    simp [sharedTemporalOp, c1bLA, c1bLB, pauliZ, pauliX, orderProj, bellBlockGate, bellProj,
      bellVec, c1bZord, Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      hk] <;> norm_num

private lemma cell1B_bellGroup_D_mem :
    sharedTemporalOp (B := Fin 3) c1bLA c1bLB ∈ Cell1B_BellGroup := by
  rw [c1bD_eq_bellBlockGate]
  refine ⟨1, c1bZord, -c1bZord, -1, ?_, ?_, rfl⟩
  · have hZunit : c1bZordᴴ * c1bZord = 1 ∧ c1bZord * c1bZordᴴ = 1 := by
      refine ⟨?_, ?_⟩ <;> ext ⟨q1, b1⟩ ⟨q2, b2⟩ <;>
        by_cases h : (q1, b1) = (q2, b2) <;>
        (try rcases Prod.mk.inj h with ⟨rfl, rfl⟩; fin_cases q1) <;>
        simp [c1bZord, Matrix.mul_diagonal, h]
    refine ⟨⟨by simp, by simp⟩, hZunit, ?_, ⟨1, Or.inl rfl, fun i j _ _ => by simp [Matrix.one_apply]⟩,
      Or.inl ⟨1, Or.inl rfl, ?_⟩, ?_⟩
    · intro i j hne
      have hij : i ≠ j := fun h => hne (h ▸ rfl)
      simp [c1bZord, hij]
    · intro ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [in01, c1bZord] at h1 h2 ⊢
    · refine ⟨Equiv.refl _, fun _ => 1, fun x => if x.1 = 0 then (1 : ℂ) else -1, fun _ h => h,
        fun _ => by simp, fun x => by by_cases hx : x.1 = 0 <;> simp [hx],
        fun i j _ _ => by simp [Matrix.one_apply],
        fun i j _ _ => by by_cases hij : i = j <;> simp [c1bZord, hij]⟩
  · refine ⟨Equiv.refl _, fun x => if x.1 = 0 then (-1 : ℂ) else 1, fun _ => -1,
      fun x => by by_cases hx : x.1 = 0 <;> simp [hx], fun _ => by simp,
      fun i j => by
        by_cases hij : i = j
        · subst hij; by_cases hx : i.1 = 0 <;> simp [c1bZord, hx]
        · simp [c1bZord, hij],
      fun i j => by by_cases hij : i = j <;> simp [hij]⟩

private lemma cell1B_bellGroup_T_mem : c1bCounterT ∈ Cell1B_BellGroup := by
  refine ⟨c1bSwap25, c1bUbm, c1bUpsi, c1bUpsi, ?_, ?_, rfl⟩
  · have hSwU : c1bSwap25ᴴ * c1bSwap25 = 1 ∧ c1bSwap25 * c1bSwap25ᴴ = 1 :=
      monomial_unitary swap25Equiv (fun _ => 1) (fun _ => by simp) c1bSwap25 (fun _ _ => rfl)
    have hUbmU : c1bUbmᴴ * c1bUbm = 1 ∧ c1bUbm * c1bUbmᴴ = 1 := by
      rw [c1bUbm_eq_mul]; exact mul_unitary_pair hSwU ⟨c1bR01_props.1, c1bR01_props.2.1⟩
    refine ⟨hSwU, hUbmU, ?_, ⟨1, Or.inl rfl, ?_⟩, Or.inr ⟨1, Or.inl rfl, ?_⟩, ?_⟩
    · intro ⟨q1, b1⟩ ⟨q2, b2⟩ hne
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [in01, c1bSwap25, c1bUbm, permMat, swap25Equiv] at hne ⊢
    · intro ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [in01, c1bSwap25, permMat, swap25Equiv] at h1 h2 ⊢
    · intro ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [in01, c1bUbm, c1bR01] at h1 h2 ⊢
    · refine ⟨swap25Equiv, fun _ => 1, fun _ => 1, ?_, fun _ => by simp, fun _ => by simp,
        fun _ _ _ _ => rfl, ?_⟩
      · intro ⟨q, b⟩ h
        fin_cases q <;> fin_cases b <;> simp [in01, swap25Equiv] at h ⊢
      · intro ⟨q1, b1⟩ ⟨q2, b2⟩ h1 h2
        fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
          simp [in01, c1bUbm, swap25Equiv] at h1 h2 ⊢
  · exact ⟨psiCycleEquiv, fun _ => 1, fun _ => 1, fun _ => by simp, fun _ => by simp,
      fun _ _ => rfl, fun _ _ => rfl⟩

/-- Exact partial trace of `bellBlockGate U1 U2 U3 U4 * (ω ⊗ X) * (bellBlockGate U1 U2 U3 U4)ᴴ`. -/
private lemma bellBlockGate_partialTraceRight (U1 U2 U3 U4 X : B3) :
    partialTraceRight (bellBlockGate U1 U2 U3 U4 * (c1bCounterOmegaMat ⊗ₖ X) *
      (bellBlockGate U1 U2 U3 U4)ᴴ) =
      (U1 * X * U1ᴴ).trace • (bellProj 0 * c1bCounterOmegaMat * bellProj 0) +
      (U1 * X * U2ᴴ).trace • (bellProj 0 * c1bCounterOmegaMat * bellProj 1) +
      (U2 * X * U1ᴴ).trace • (bellProj 1 * c1bCounterOmegaMat * bellProj 0) +
      (U2 * X * U2ᴴ).trace • (bellProj 1 * c1bCounterOmegaMat * bellProj 1) +
      (U3 * X * U3ᴴ).trace • (bellProj 2 * c1bCounterOmegaMat * bellProj 2) +
      (U3 * X * U4ᴴ).trace • (bellProj 2 * c1bCounterOmegaMat * bellProj 3) +
      (U4 * X * U3ᴴ).trace • (bellProj 3 * c1bCounterOmegaMat * bellProj 2) +
      (U4 * X * U4ᴴ).trace • (bellProj 3 * c1bCounterOmegaMat * bellProj 3) := by
  have hCross0 : ∀ j k : Fin 4,
      ((j = 0 ∨ j = 1) ∧ (k = 2 ∨ k = 3)) ∨ ((j = 2 ∨ j = 3) ∧ (k = 0 ∨ k = 1)) →
      bellProj j * c1bCounterOmegaMat * bellProj k = 0 := by
    intro j k hjk
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases j <;> fin_cases k <;> simp at hjk <;>
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [bellProj, bellVec, c1bCounterOmegaMat, c1bSigma, c1bTau, Matrix.mul_apply,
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

/-- Exact compressed effect of `bellBlockGate U1 U2 U3 U4` on `c1bCounterOmegaMat`. -/
private lemma bellBlockGate_compressedEffect (U1 U2 U3 U4 : B3) (k : L3) :
    compressedEffect c1bCounterOmegaMat (bellBlockGate U1 U2 U3 U4) k =
      (25 / 114 : ℂ) • (U1ᴴ * Matrix.single k k 1 * U1 + U2ᴴ * Matrix.single k k 1 * U2) +
      (32 / 114 : ℂ) • (U3ᴴ * Matrix.single k k 1 * U3 + U4ᴴ * Matrix.single k k 1 * U4) := by
  have hTrBell (j : Fin 4) : (c1bCounterOmegaMat * bellProj j).trace =
      if j = 0 ∨ j = 1 then (25 / 114 : ℂ) else (32 / 114 : ℂ) := by
    fin_cases j <;>
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, c1bCounterOmegaMat, c1bSigma, c1bTau,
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
      (∑ p : Path, ∑ q : Path, c1bCounterOmegaMat p q * (M ⊗ₖ Y) (q, i) (p, j)) =
        (c1bCounterOmegaMat * M).trace * Y i j := by
    simp only [Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact Finset.sum_congr rfl fun q _ => by ring
  simp only [bellBlockGate, Matrix.add_apply, mul_add, Finset.sum_add_distrib, hComp, hTrBell]
  simp only [Matrix.smul_apply, smul_eq_mul, ↓reduceIte, or_true, true_or,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, or_self]
  norm_num; ring

/-- Helper: trace of `M * X` vanishes whenever `X` has zero diagonal and `(c1bCounterH * X).trace = 0`
and `M` is off-diagonally symmetric on `{(0,0), (0,1)}` and diagonal elsewhere. -/
private lemma trace_eq_zero_of_symm01_ker {M X : B3}
    (hd : ∀ i, X i i = 0) (hH : (c1bCounterH * X).trace = 0)
    (hSymm : M (0, 0) (0, 1) = M (0, 1) (0, 0))
    (hZeroOther : ∀ i j, i ≠ j → ¬ ((i = (0, 0) ∧ j = (0, 1)) ∨ (i = (0, 1) ∧ j = (0, 0))) →
      M i j = 0) :
    (M * X).trace = 0 := by
  have hHX : X (0, 1) (0, 0) + X (0, 0) (0, 1) = 0 := by
    simpa [c1bCounterH, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit,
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

/-- Exact Strict-B2 kernel characterization for `c1bCounterT`. -/
private lemma c1bCounter_exact_ker_iff (X : B3) :
    InQuantumShadowKernel c1bCounterOmegaMat c1bCounterT X ↔
      (∀ i, X i i = 0) ∧ (c1bCounterH * X).trace = 0 := by
  have hD (k : L3) : (compressedEffect c1bCounterOmegaMat c1bCounterT k * X).trace =
      (25 / 114 : ℂ) * ((∑ i : L3, ∑ j : L3, star (c1bSwap25 k i) * c1bSwap25 k j * X j i) +
        (∑ i : L3, ∑ j : L3, star (c1bUbm k i) * c1bUbm k j * X j i)) +
      (32 / 57 : ℂ) * (∑ i : L3, ∑ j : L3, star (c1bUpsi k i) * c1bUpsi k j * X j i) := by
    rw [c1bCounterT, bellBlockGate_compressedEffect c1bSwap25 c1bUbm c1bUpsi c1bUpsi k]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      trace_conjSingle_mul]
    ring
  have hTr0 : (compressedEffect c1bCounterOmegaMat c1bCounterT (0, 0) * X).trace =
      (25 / 114 * (1 + 49 / 625) : ℂ) * X (0, 0) (0, 0) +
      (25 / 114 * (576 / 625) : ℂ) * X (0, 1) (0, 1) +
      (32 / 57 : ℂ) * X (1, 2) (1, 2) +
      (28 / 475 : ℂ) * (X (0, 1) (0, 0) + X (0, 0) (0, 1)) := by
    rw [hD (0, 0)]
    simp [c1bSwap25, c1bUbm, c1bUpsi, permMat, swap25Equiv, psiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      map_div₀, map_mul, map_ofNat, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring
  have hTr1 : (compressedEffect c1bCounterOmegaMat c1bCounterT (0, 1) * X).trace =
      (25 / 114 * (576 / 625) : ℂ) * X (0, 0) (0, 0) +
      (25 / 114 * (1 + 49 / 625) + 32 / 57 : ℂ) * X (0, 1) (0, 1) -
      (28 / 475 : ℂ) * (X (0, 1) (0, 0) + X (0, 0) (0, 1)) := by
    rw [hD (0, 1)]
    simp [c1bSwap25, c1bUbm, c1bUpsi, permMat, swap25Equiv, psiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      map_div₀, map_mul, map_ofNat, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring
  have hTr2 : (compressedEffect c1bCounterOmegaMat c1bCounterT (0, 2) * X).trace =
      (32 / 57 : ℂ) * X (0, 0) (0, 0) + (25 / 57 : ℂ) * X (1, 2) (1, 2) := by
    rw [hD (0, 2)]
    simp [c1bSwap25, c1bUbm, c1bUpsi, permMat, swap25Equiv, psiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  have hTr3 : (compressedEffect c1bCounterOmegaMat c1bCounterT (1, 0) * X).trace = X (1, 0) (1, 0) := by
    rw [hD (1, 0)]
    simp [c1bSwap25, c1bUbm, c1bUpsi, permMat, swap25Equiv, psiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  have hTr4 : (compressedEffect c1bCounterOmegaMat c1bCounterT (1, 1) * X).trace = X (1, 1) (1, 1) := by
    rw [hD (1, 1)]
    simp [c1bSwap25, c1bUbm, c1bUpsi, permMat, swap25Equiv, psiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  have hTr5 : (compressedEffect c1bCounterOmegaMat c1bCounterT (1, 2) * X).trace = X (0, 2) (0, 2) := by
    rw [hD (1, 2)]
    simp [c1bSwap25, c1bUbm, c1bUpsi, permMat, swap25Equiv, psiCycleEquiv,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  have hOrd0 : (orderProj (B := Fin 3) 0 * X).trace =
      X (0, 0) (0, 0) + X (0, 1) (0, 1) + X (0, 2) (0, 2) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  have hOrd1 : (orderProj (B := Fin 3) 1 * X).trace =
      X (1, 0) (1, 0) + X (1, 1) (1, 1) + X (1, 2) (1, 2) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  have hHX : (c1bCounterH * X).trace = X (0, 1) (0, 0) + X (0, 0) (0, 1) := by
    simp [c1bCounterH, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit,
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
    have x00 : X (0, 0) (0, 0) = 0 := by linear_combination (57 / 32 : ℂ) * e2 - (25 / 32 : ℂ) * x12
    have x01 : X (0, 1) (0, 1) = 0 := by linear_combination o0 - x00 - e5
    have hH0 : X (0, 1) (0, 0) + X (0, 0) (0, 1) = 0 := by
      linear_combination (475 / 28 : ℂ) * e0 - (475 / 28 : ℂ) * (25 / 114 * (1 + 49 / 625)) * x00 -
        (475 / 28 : ℂ) * (25 / 114 * (576 / 625)) * x01 - (475 / 28 : ℂ) * (32 / 57) * x12
    refine ⟨fun ⟨q, b⟩ => ?_, hHX.trans hH0⟩
    fin_cases q <;> fin_cases b <;> assumption
  · rintro ⟨hd, hH⟩
    rw [hHX] at hH
    refine ⟨fun ⟨q, b⟩ => ?_, fun c => ?_⟩
    · fin_cases q <;> fin_cases b
      · change (compressedEffect c1bCounterOmegaMat c1bCounterT (0, 0) * X).trace = 0
        rw [hTr0, hd, hd, hd, hH]; ring
      · change (compressedEffect c1bCounterOmegaMat c1bCounterT (0, 1) * X).trace = 0
        rw [hTr1, hd, hd, hH]; ring
      · change (compressedEffect c1bCounterOmegaMat c1bCounterT (0, 2) * X).trace = 0
        rw [hTr2, hd, hd]; ring
      · change (compressedEffect c1bCounterOmegaMat c1bCounterT (1, 0) * X).trace = 0
        rw [hTr3, hd]
      · change (compressedEffect c1bCounterOmegaMat c1bCounterT (1, 1) * X).trace = 0
        rw [hTr4, hd]
      · change (compressedEffect c1bCounterOmegaMat c1bCounterT (1, 2) * X).trace = 0
        rw [hTr5, hd]
    · fin_cases c
      · change (orderProj (B := Fin 3) 0 * X).trace = 0
        rw [hOrd0, hd, hd, hd]; ring
      · change (orderProj (B := Fin 3) 1 * X).trace = 0
        rw [hOrd1, hd, hd, hd]; ring

/-- Full-group annihilation (`ctx.hAnn`) across ALL elements of `Cell1B_BellGroup`. -/
private lemma cell1B_bellGroup_hAnn :
    ∀ W ∈ Cell1B_BellGroup, ∀ X : B3, InQuantumShadowKernel c1bCounterOmegaMat c1bCounterT X →
      partialTraceRight (W * (c1bCounterOmegaMat ⊗ₖ X) * Wᴴ) = 0 ∧
      ∀ k : L3, (compressedEffect c1bCounterOmegaMat W k * X).trace = 0 := by
  rintro W ⟨U1, U2, U3, U4, hPhi, hPsi, rfl⟩ X hKer
  obtain ⟨hd, hH⟩ := (c1bCounter_exact_ker_iff X).mp hKer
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
        · subst h; have hne : σ (0, 0) ≠ σ (0, 1) := fun e => by cases σ.injective e
          simp [hne]
        · simp [h]
      · by_cases h : k = σ (0, 1)
        · subst h; have hne : σ (0, 1) ≠ σ (0, 0) := fun e => by cases σ.injective e
          simp [hne]
        · simp [h]
    · intro i j hij _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hA, hB]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h : k = σ i
      · subst h; have hne : σ i ≠ σ j := fun e => hij (σ.injective e)
        simp [hne]
      · simp [h]
  have hPhiPairTr (A B : B3)
      (hAblk : ∀ i j, in01 i ≠ in01 j → A i j = 0)
      (hBblk : ∀ i j, in01 i ≠ in01 j → B i j = 0)
      (hA01 : (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → A i j = if i = j then s else 0) ∨
        (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → A i j = s * c1bR01 i j))
      (hB01 : (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → B i j = if i = j then s else 0) ∨
        (∃ s : ℂ, ∀ i j, in01 i = true → in01 j = true → B i j = s * c1bR01 i j))
      (fA fB : L3 → ℂ)
      (hAoff : ∀ i j, in01 i = false → in01 j = false → A i j = if i = π j then fA j else 0)
      (hBoff : ∀ i j, in01 i = false → in01 j = false → B i j = if i = π j then fB j else 0) :
      (A * X * Bᴴ).trace = 0 := by
    rw [Matrix.trace_mul_cycle]
    apply trace_eq_zero_of_symm01_ker hd hH
    · -- Symmetry of `(Bᴴ * A)` on `((0,0), (0,1))` vs `((0,1), (0,0))`
      have hEval (i j : L3) (hi : in01 i = true) (hj : in01 j = true) :
          (Bᴴ * A) i j = ∑ k : L3, if in01 k = true then star (B k i) * A k j else 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : in01 k = true
        · simp [hk]
        · have hkf : in01 k = false := Bool.eq_false_iff.mpr hk
          simp [hk, hBblk k i (by simp [hkf, hi])]
      rw [hEval (0, 0) (0, 1) rfl rfl, hEval (0, 1) (0, 0) rfl rfl]
      rcases hA01 with ⟨sA, hAs⟩ | ⟨sA, hAr⟩ <;> rcases hB01 with ⟨sB, hBs⟩ | ⟨sB, hBr⟩
      · refine Finset.sum_congr rfl fun ⟨qk, bk⟩ _ => ?_
        fin_cases qk <;> fin_cases bk <;>
          simp [in01, hAs, hBs]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
        simp [in01, hAs, hBr, c1bR01]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
        simp [in01, hAr, hBs, c1bR01]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
        simp [in01, hAr, hBr, c1bR01]; ring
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
            · subst hki; have hne : π i ≠ π j := fun e => hij (π.injective e)
              simp [hne]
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
            · subst hki; have hne : π i ≠ π j := fun e => hij (π.injective e)
              simp [hne]
            · simp [hki]
          · rw [(hUblk k j (by simp [hkf, Bool.eq_true_of_not_eq_false hj])).1, mul_zero]
        · rw [(hUblk k i (by simp [hkf, Bool.eq_true_of_not_eq_false hi])).1, star_zero, zero_mul]
    have hP2 : ((U2ᴴ * Matrix.single k k 1 * U2) * X).trace = 0 := by
      apply trace_eq_zero_of_symm01_ker hd hH
      · rw [hEntry, hEntry]
        by_cases hk : in01 k = true
        · rcases hU2_01 with ⟨s2, _, hU2s⟩ | ⟨s2, hs2, hU2r⟩
          · rw [hU2s k (0, 0) hk rfl, hU2s k (0, 1) hk rfl]
            rcases k with ⟨qk, bk⟩; fin_cases qk <;> fin_cases bk <;> simp [in01] at hk ⊢
          · rw [hU2r k (0, 0) hk rfl, hU2r k (0, 1) hk rfl]
            rcases k with ⟨qk, bk⟩; fin_cases qk <;> fin_cases bk <;>
              simp [in01, c1bR01] at hk ⊢ <;> ring
        · have hkf : in01 k = false := Bool.eq_false_iff.mpr hk
          rw [(hUblk k (0, 0) (by rw [hkf]; decide)).2, star_zero, zero_mul, mul_zero]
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
              · subst hki; have hne : π i ≠ π j := fun e => hij (π.injective e)
                simp [hne]
              · simp [hki]
            · rw [(hUblk k j (by simp [hkf, Bool.eq_true_of_not_eq_false hj])).2, mul_zero]
          · rw [(hUblk k i (by simp [hkf, Bool.eq_true_of_not_eq_false hi])).2, star_zero, zero_mul]
    have hP3 : ((U3ᴴ * Matrix.single k k 1 * U3) * X).trace = 0 := by
      apply hDiagSingleTr U3 k
      intro i j hij; rw [hEntry, hU3 k i, hU3 k j]
      by_cases hki : k = σ i
      · subst hki; have hne : σ i ≠ σ j := fun e => hij (σ.injective e)
        simp [hne]
      · simp [hki]
    have hP4 : ((U4ᴴ * Matrix.single k k 1 * U4) * X).trace = 0 := by
      apply hDiagSingleTr U4 k
      intro i j hij; rw [hEntry, hU4 k i, hU4 k j]
      by_cases hki : k = σ i
      · subst hki; have hne : σ i ≠ σ j := fun e => hij (σ.injective e)
        simp [hne]
      · simp [hki]
    simp [hP1, hP2, hP3, hP4]

/-- Concrete `Density Path` for `ω = |0⟩⟨0| ⊗ diag(25/57, 32/57)`. -/
private def c1bCounterOmega : Density Path where
  matrix := c1bCounterOmegaMat
  positive := by
    have hSig : c1bSigma.PosSemidef := by
      have h : c1bSigma = Matrix.vecMulVec ![1, 0] (star ![1, 0]) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [c1bSigma, Matrix.vecMulVec_apply]
      rw [h]; exact Matrix.posSemidef_vecMulVec_self_star _
    have hTau : c1bTau.PosSemidef := by
      have h : c1bTau = Matrix.diagonal (fun b : Qubit => if b = 0 then (25 / 57 : ℂ) else 32 / 57) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [c1bTau]
      rw [h]; rw [Matrix.posSemidef_diagonal_iff]
      intro b; fin_cases b <;> simp [Complex.le_def] <;> norm_num
    exact hSig.kronecker hTau
  trace_one := by
    simp [c1bCounterOmegaMat, c1bSigma, c1bTau, Matrix.trace, Matrix.diag_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
    norm_num

private lemma c1bHad_sim :
    ∃ U : QMat, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ pauliX = U * pauliZ * Uᴴ := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let U : QMat := s • Matrix.of ![![1, 1], ![1, -1]]
  have hs_star : (starRingEnd ℂ) s = s := by simp [s]
  have hs_sq : s * s = (2 : ℂ)⁻¹ := by
    dsimp only [s]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨U, ?_, ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hs_star, hs_sq] <;>
      norm_num
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hs_star, hs_sq] <;>
      norm_num
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [U, pauliX, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        hs_star, hs_sq] <;>
      norm_num

private def c1bSigmaDensity : Density Qubit where
  matrix := c1bSigma
  positive := by
    have h : c1bSigma = Matrix.vecMulVec ![1, 0] (star ![1, 0]) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [c1bSigma, Matrix.vecMulVec_apply]
    rw [h]; exact Matrix.posSemidef_vecMulVec_self_star _
  trace_one := by
    simp [c1bSigma, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

private def c1bTauDensity : Density Qubit where
  matrix := c1bTau
  positive := by
    have h : c1bTau = Matrix.diagonal (fun b : Qubit => if b = 0 then (25 / 57 : ℂ) else 32 / 57) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [c1bTau]
    rw [h, Matrix.posSemidef_diagonal_iff]
    intro b; fin_cases b <;> simp [Complex.le_def] <;> norm_num
  trace_one := by
    simp [c1bTau, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num

/-- Concrete `QuantumContext (Fin 3)` for `M_1B_BELL_C1_INF_Q`. -/
def c1bCounterContext : QuantumContext (Fin 3) where
  ω := c1bCounterOmega
  hSep := by
    refine ⟨1, fun _ => (1 : ℝ), fun _ => c1bSigmaDensity, fun _ => c1bTauDensity,
      fun _ => by norm_num, by simp, ?_⟩
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [c1bCounterOmega, c1bCounterOmegaMat, c1bSigmaDensity, c1bTauDensity]
  LA := c1bLA
  LB := c1bLB
  hLA_unit := fun c => by
    fin_cases c <;> (refine ⟨?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [c1bLA, pauliZ, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two])
  hLB_unit := fun c => by
    fin_cases c <;> (refine ⟨?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [c1bLB, pauliZ, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two])
  hLA_sim := c1bHad_sim
  hLB_sim := c1bHad_sim
  hTO_not_prop := by
    refine ⟨fun μ h => ?_, fun μ h => ?_⟩
    · have h00 := congrFun (congrFun h 0) 0
      simp [c1bLA, pauliZ, pauliX] at h00
    · have h00 := congrFun (congrFun h 0) 0
      simp [c1bLB, pauliZ, pauliX] at h00
  hTO_not_same_ray_A := by
    intro u τ hτ hDecomp hSame
    -- Since `c1bLA 0 = Z` and `c1bLA 1 = X`, `Z u_i = μ_i X u_i` forces `|u_i 0| = |u_i 1|`,
    -- contradicting `ω((1, 0), (1, 0)) = 0` and `ω((0, 0), (0, 0)) = 25/57 > 0`!
    have hAbsEq (i : Qubit) : Complex.normSq (u i 0) = Complex.normSq (u i 1) := by
      obtain ⟨μ, hμ⟩ := hSame i
      have h0 := congrFun hμ 0
      have h1 := congrFun hμ 1
      simp only [c1bLA, pauliZ, pauliX, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, ↓reduceIte, Fin.isValue] at h0 h1
      have hu0 : u i 0 = μ * u i 1 := by simpa using h0
      have hu1 : -u i 1 = μ * u i 0 := by simpa using h1
      by_cases h10 : u i 1 = 0
      · rw [h10, mul_zero] at hu0; rw [hu0, h10]
      · have hμsq : μ * μ = -1 := by
          apply mul_right_cancel₀ h10
          calc
            μ * μ * u i 1 = μ * (μ * u i 1) := by ring
            _ = μ * u i 0 := by rw [← hu0]
            _ = -u i 1 := hu1.symm
            _ = -1 * u i 1 := by ring
        have hμN : Complex.normSq μ = 1 := by
          have h := congrArg Complex.normSq hμsq
          simp only [map_mul, Complex.normSq_neg, Complex.normSq_one] at h
          nlinarith [Complex.normSq_nonneg μ]
        rw [hu0, map_mul, hμN, one_mul]
    have h00 := congrFun (congrFun hDecomp (0, 0)) (0, 0)
    have h10 := congrFun (congrFun hDecomp (1, 0)) (1, 0)
    simp only [c1bCounterOmega, c1bCounterOmegaMat, c1bSigma, c1bTau, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply] at h00 h10
    have hEqSum :
        (∑ i : Qubit, u i 0 * star (u i 0) * τ i 0 0) =
          ∑ i : Qubit, u i 1 * star (u i 1) * τ i 0 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Complex.star_def, Complex.mul_conj, hAbsEq i]
    have hContra : (25 / 57 : ℂ) = 0 := by
      have hL : (1 : ℂ) * (25 / 57 : ℂ) = ∑ i : Qubit, u i 0 * star (u i 0) * τ i 0 0 := by
        simpa using h00
      have hR : (0 : ℂ) * (25 / 57 : ℂ) = ∑ i : Qubit, u i 1 * star (u i 1) * τ i 0 0 := by
        simpa using h10
      rw [← hEqSum, ← hL] at hR
      simpa using hR.symm
    norm_num at hContra
  hTO_not_same_ray_B := by
    intro σ v hσ hDecomp hSame
    have hAbsEq (i : Qubit) : Complex.normSq (v i 0) = Complex.normSq (v i 1) := by
      obtain ⟨μ, hμ⟩ := hSame i
      have h0 := congrFun hμ 0
      have h1 := congrFun hμ 1
      simp only [c1bLB, pauliZ, pauliX, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, ↓reduceIte, Fin.isValue] at h0 h1
      have hv0 : v i 0 = μ * v i 1 := by simpa using h0
      have hv1 : -v i 1 = μ * v i 0 := by simpa using h1
      by_cases h10 : v i 1 = 0
      · rw [h10, mul_zero] at hv0; rw [hv0, h10]
      · have hμsq : μ * μ = -1 := by
          apply mul_right_cancel₀ h10
          calc
            μ * μ * v i 1 = μ * (μ * v i 1) := by ring
            _ = μ * v i 0 := by rw [← hv0]
            _ = -v i 1 := hv1.symm
            _ = -1 * v i 1 := by ring
        have hμN : Complex.normSq μ = 1 := by
          have h := congrArg Complex.normSq hμsq
          simp only [map_mul, Complex.normSq_neg, Complex.normSq_one] at h
          nlinarith [Complex.normSq_nonneg μ]
        rw [hv0, map_mul, hμN, one_mul]
    have h00 := congrFun (congrFun hDecomp (0, 0)) (0, 0)
    have h01 := congrFun (congrFun hDecomp (0, 1)) (0, 1)
    simp only [c1bCounterOmega, c1bCounterOmegaMat, c1bSigma, c1bTau, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply] at h00 h01
    have hEqSum :
        (∑ i : Qubit, σ i 0 0 * (v i 0 * star (v i 0))) =
          ∑ i : Qubit, σ i 0 0 * (v i 1 * star (v i 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Complex.star_def, Complex.mul_conj, hAbsEq i]
    have hContra : (25 / 57 : ℂ) = (32 / 57 : ℂ) := by
      have hL : (1 : ℂ) * (25 / 57 : ℂ) = ∑ i : Qubit, σ i 0 0 * (v i 0 * star (v i 0)) := by
        simpa using h00
      have hR : (1 : ℂ) * (32 / 57 : ℂ) = ∑ i : Qubit, σ i 0 0 * (v i 1 * star (v i 1)) := by
        simpa using h01
      rw [← hEqSum, ← hL] at hR
      simp at hR
    norm_num at hContra
  G := Cell1B_BellGroup
  hG_unit := cell1B_bellGroup_unit
  hG_one := cell1B_bellGroup_one
  hG_mul := cell1B_bellGroup_mul
  hG_adj := cell1B_bellGroup_adj
  hD_mem := cell1B_bellGroup_D_mem
  T := c1bCounterT
  hT_mem := cell1B_bellGroup_T_mem
  hAnn := cell1B_bellGroup_hAnn

/-- Exact Case-K1 reached comparison on `c1bCounterContext`. -/
private lemma c1bCounter_reached_comparison :
    reachedOrderReflection c1bCounterContext * (c1bCounterOmegaMat ⊗ₖ (1 : B3)) =
      ((1 : Matter) * c1bCounterOmegaMat) ⊗ₖ Matrix.diagonal c1bCounterF := by
  have hZ : outputOrderSign (M := L3) Prod.fst =
      bellBlockGate c1bZord c1bZord c1bZord c1bZord := by
    unfold bellBlockGate
    rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker, bellProj_sum_one]
    ext ⟨p1, x1⟩ ⟨p2, x2⟩
    simp [outputOrderSign, c1bZord, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply]
    by_cases hp : p1 = p2 <;> by_cases hx : x1 = x2 <;> simp [hp, hx]
  have hSwapZ : c1bSwap25ᴴ * c1bZord * c1bSwap25 = Matrix.diagonal c1bCounterF := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1bSwap25, c1bZord, c1bCounterF, permMat, swap25Equiv, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  have hUbmZ : c1bUbmᴴ * c1bZord * c1bUbm = Matrix.diagonal c1bCounterF := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1bUbm, c1bZord, c1bCounterF, swap25Equiv, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three, map_div₀, map_mul, map_ofNat,
        Complex.conj_I] <;>
      ring_nf <;> simp [Complex.I_sq]
  have hUpsiZ : c1bUpsiᴴ * c1bZord * c1bUpsi = Matrix.diagonal c1bCounterF := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1bUpsi, c1bZord, c1bCounterF, permMat, psiCycleEquiv, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  have hJ : reachedOrderReflection c1bCounterContext = (1 : Matter) ⊗ₖ Matrix.diagonal c1bCounterF := by
    change c1bCounterTᴴ * outputOrderSign Prod.fst * c1bCounterT = _
    rw [hZ, c1bCounterT, bellBlockGate_conjTranspose, bellBlockGate_mul, bellBlockGate_mul,
      hSwapZ, hUbmZ, hUpsiZ]
    unfold bellBlockGate
    rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, ← Matrix.add_kronecker, bellProj_sum_one]
  rw [hJ, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Helper: `2 × 2` Hermitian block positivity by completing the square (zero square roots). -/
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
      field_simp [hbNe]
      ring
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

/-- `AllDiagShiftedPPT1B c1bCounterContext` at the literal `11 / 1000` threshold. -/
private lemma c1bCounter_allDiagShiftedPPT : AllDiagShiftedPPT1B c1bCounterContext := by
  have hForm (c12 c21 : ℂ) (d0 d3 a b : ℝ) (z : ℂ)
      (h00 : (25 / 114 : ℂ) * (1 + (c12 + c21) / 2) + (11 / 1000 : ℂ) = (d0 : ℂ))
      (h11 : (25 / 114 : ℂ) * (1 - (c12 + c21) / 2) + (11 / 1000 : ℂ) = (d3 : ℂ))
      (h01 : (25 / 114 : ℂ) * ((c21 - c12) / 2) = z)
      (h10 : (25 / 114 : ℂ) * ((c12 - c21) / 2) = star z)
      (ha : (32 / 57 : ℂ) + (11 / 1000 : ℂ) = (a : ℂ))
      (hb : (11 / 1000 : ℂ) = (b : ℂ)) :
      Classification.partialTranspose
          ((1 : ℂ) • (bellProj 0 * c1bCounterOmegaMat * bellProj 0) +
            c12 • (bellProj 0 * c1bCounterOmegaMat * bellProj 1) +
            c21 • (bellProj 1 * c1bCounterOmegaMat * bellProj 0) +
            (1 : ℂ) • (bellProj 1 * c1bCounterOmegaMat * bellProj 1) +
            (1 : ℂ) • (bellProj 2 * c1bCounterOmegaMat * bellProj 2) +
            (1 : ℂ) • (bellProj 2 * c1bCounterOmegaMat * bellProj 3) +
            (1 : ℂ) • (bellProj 3 * c1bCounterOmegaMat * bellProj 2) +
            (1 : ℂ) • (bellProj 3 * c1bCounterOmegaMat * bellProj 3)) +
        ((11 / 1000 : ℝ) : ℂ) • (1 : Matter) =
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
      simp [Classification.partialTranspose, bellProj, bellVec, c1bCounterOmegaMat, c1bSigma,
        c1bTau, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      first | linear_combination h00 | linear_combination h11 | linear_combination h01
            | linear_combination h10 | linear_combination ha | linear_combination hb
  have hTrSingle (A B : B3) (i : L3) : (A * Matrix.single i i (1 : ℂ) * Bᴴ).trace = (Bᴴ * A) i i := by
    rw [Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hUnitDiag : ∀ i : L3,
      (c1bSwap25ᴴ * c1bSwap25) i i = 1 ∧ (c1bUbmᴴ * c1bUbm) i i = 1 ∧ (c1bUpsiᴴ * c1bUpsi) i i = 1 := by
    have hSwU : c1bSwap25ᴴ * c1bSwap25 = 1 :=
      (monomial_unitary swap25Equiv (fun _ => 1) (fun _ => by simp) c1bSwap25 (fun _ _ => rfl)).1
    have hUbmU : c1bUbmᴴ * c1bUbm = 1 := by
      rw [c1bUbm_eq_mul]
      exact (mul_unitary_pair
        (monomial_unitary swap25Equiv (fun _ => 1) (fun _ => by simp) c1bSwap25 (fun _ _ => rfl))
        ⟨c1bR01_props.1, c1bR01_props.2.1⟩).1
    have hPsiU : c1bUpsiᴴ * c1bUpsi = 1 :=
      (monomial_unitary psiCycleEquiv (fun _ => 1) (fun _ => by simp) c1bUpsi (fun _ _ => rfl)).1
    intro i; simp [hSwU, hUbmU, hPsiU]
  have hEval (i : L3) :
      terminalPT c1bCounterContext (Matrix.single i i (1 : ℂ)) =
        Classification.partialTranspose
          ((1 : ℂ) • (bellProj 0 * c1bCounterOmegaMat * bellProj 0) +
            ((c1bUbmᴴ * c1bSwap25) i i) • (bellProj 0 * c1bCounterOmegaMat * bellProj 1) +
            ((c1bSwap25ᴴ * c1bUbm) i i) • (bellProj 1 * c1bCounterOmegaMat * bellProj 0) +
            (1 : ℂ) • (bellProj 1 * c1bCounterOmegaMat * bellProj 1) +
            (1 : ℂ) • (bellProj 2 * c1bCounterOmegaMat * bellProj 2) +
            (1 : ℂ) • (bellProj 2 * c1bCounterOmegaMat * bellProj 3) +
            (1 : ℂ) • (bellProj 3 * c1bCounterOmegaMat * bellProj 2) +
            (1 : ℂ) • (bellProj 3 * c1bCounterOmegaMat * bellProj 3)) := by
    unfold terminalPT terminalMatter
    rw [show c1bCounterContext.T = c1bCounterT from rfl,
      show c1bCounterContext.ω.matrix = c1bCounterOmegaMat from rfl,
      c1bCounterT, bellBlockGate_partialTraceRight]
    simp_rw [hTrSingle, (hUnitDiag i).1, (hUnitDiag i).2.1, (hUnitDiag i).2.2]
  intro ⟨q, b⟩
  fin_cases q <;> fin_cases b
  · -- `i = (0, 0)`
    have hc12 : (c1bUbmᴴ * c1bSwap25) (0, 0) (0, 0) = (-7 / 25 : ℂ) * Complex.I := by
      simp [c1bUbm, c1bSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        map_div₀, map_mul, map_ofNat, Complex.conj_I]; ring
    have hc21 : (c1bSwap25ᴴ * c1bUbm) (0, 0) (0, 0) = (7 / 25 : ℂ) * Complex.I := by
      simp [c1bUbm, c1bSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    refine four_block_psd (d0 := 25 / 114 + 11 / 1000) (d3 := 25 / 114 + 11 / 1000)
      (a := 32 / 57 + 11 / 1000) (b := 11 / 1000) (z := (7 / 114 : ℂ) * Complex.I)
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Complex.normSq_mul, Complex.normSq_I]; norm_num) _ ?_
    change terminalPT c1bCounterContext (Matrix.single (0, 0) (0, 0) (1 : ℂ)) + _ = _
    rw [hEval (0, 0), hc12, hc21]
    exact hForm _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by ring)
      (by simp; ring)
      (by push_cast; ring) (by push_cast; ring)
  · -- `i = (0, 1)`
    have hc12 : (c1bUbmᴴ * c1bSwap25) (0, 1) (0, 1) = (7 / 25 : ℂ) * Complex.I := by
      simp [c1bUbm, c1bSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        map_div₀, map_mul, map_ofNat, Complex.conj_I]; ring
    have hc21 : (c1bSwap25ᴴ * c1bUbm) (0, 1) (0, 1) = (-7 / 25 : ℂ) * Complex.I := by
      simp [c1bUbm, c1bSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    refine four_block_psd (d0 := 25 / 114 + 11 / 1000) (d3 := 25 / 114 + 11 / 1000)
      (a := 32 / 57 + 11 / 1000) (b := 11 / 1000) (z := (-7 / 114 : ℂ) * Complex.I)
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Complex.normSq_mul, Complex.normSq_I]; norm_num) _ ?_
    change terminalPT c1bCounterContext (Matrix.single (0, 1) (0, 1) (1 : ℂ)) + _ = _
    rw [hEval (0, 1), hc12, hc21]
    exact hForm _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by ring)
      (by simp; ring)
      (by push_cast; ring) (by push_cast; ring)
  · -- `i = (0, 2)`
    have hc12 : (c1bUbmᴴ * c1bSwap25) (0, 2) (0, 2) = 1 := by
      simp [c1bUbm, c1bSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hc21 : (c1bSwap25ᴴ * c1bUbm) (0, 2) (0, 2) = 1 := by
      simp [c1bUbm, c1bSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine four_block_psd (d0 := 25 / 57 + 11 / 1000) (d3 := 11 / 1000)
      (a := 32 / 57 + 11 / 1000) (b := 11 / 1000) (z := 0)
      (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num) _ ?_
    change terminalPT c1bCounterContext (Matrix.single (0, 2) (0, 2) (1 : ℂ)) + _ = _
    rw [hEval (0, 2), hc12, hc21]
    exact hForm _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by ring)
      (by simp) (by push_cast; ring) (by push_cast; ring)
  · -- `i = (1, 0)`
    have hc12 : (c1bUbmᴴ * c1bSwap25) (1, 0) (1, 0) = 1 := by
      simp [c1bUbm, c1bSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hc21 : (c1bSwap25ᴴ * c1bUbm) (1, 0) (1, 0) = 1 := by
      simp [c1bUbm, c1bSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine four_block_psd (d0 := 25 / 57 + 11 / 1000) (d3 := 11 / 1000)
      (a := 32 / 57 + 11 / 1000) (b := 11 / 1000) (z := 0)
      (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num) _ ?_
    change terminalPT c1bCounterContext (Matrix.single (1, 0) (1, 0) (1 : ℂ)) + _ = _
    rw [hEval (1, 0), hc12, hc21]
    exact hForm _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by ring)
      (by simp) (by push_cast; ring) (by push_cast; ring)
  · -- `i = (1, 1)`
    have hc12 : (c1bUbmᴴ * c1bSwap25) (1, 1) (1, 1) = 1 := by
      simp [c1bUbm, c1bSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hc21 : (c1bSwap25ᴴ * c1bUbm) (1, 1) (1, 1) = 1 := by
      simp [c1bUbm, c1bSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine four_block_psd (d0 := 25 / 57 + 11 / 1000) (d3 := 11 / 1000)
      (a := 32 / 57 + 11 / 1000) (b := 11 / 1000) (z := 0)
      (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num) _ ?_
    change terminalPT c1bCounterContext (Matrix.single (1, 1) (1, 1) (1 : ℂ)) + _ = _
    rw [hEval (1, 1), hc12, hc21]
    exact hForm _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by ring)
      (by simp) (by push_cast; ring) (by push_cast; ring)
  · -- `i = (1, 2)`
    have hc12 : (c1bUbmᴴ * c1bSwap25) (1, 2) (1, 2) = 1 := by
      simp [c1bUbm, c1bSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hc21 : (c1bSwap25ᴴ * c1bUbm) (1, 2) (1, 2) = 1 := by
      simp [c1bUbm, c1bSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine four_block_psd (d0 := 25 / 57 + 11 / 1000) (d3 := 11 / 1000)
      (a := 32 / 57 + 11 / 1000) (b := 11 / 1000) (z := 0)
      (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num) _ ?_
    change terminalPT c1bCounterContext (Matrix.single (1, 2) (1, 2) (1 : ℂ)) + _ = _
    rw [hEval (1, 2), hc12, hc21]
    exact hForm _ _ _ _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by ring)
      (by simp) (by push_cast; ring) (by push_cast; ring)

/-- Nonzero `terminalMatter c1bCounterContext c1bCounterH` (`entry (0,0)(1,1) = 8*I/19 ≠ 0`). -/
private lemma c1bCounter_terminalMatterH_ne_zero :
    terminalMatter c1bCounterContext c1bCounterH ≠ 0 := by
  have hTrH (A B : B3) : (A * c1bCounterH * Bᴴ).trace =
      (Bᴴ * A) (0, 1) (0, 0) + (Bᴴ * A) (0, 0) (0, 1) := by
    rw [Matrix.trace_mul_cycle]
    simp [c1bCounterH, matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  intro h0
  have hEntry := congrFun (congrFun h0 (0, 0)) (1, 1)
  unfold terminalMatter at hEntry
  rw [show c1bCounterContext.T = c1bCounterT from rfl,
    show c1bCounterContext.ω.matrix = c1bCounterOmegaMat from rfl,
    c1bCounterT, bellBlockGate_partialTraceRight] at hEntry
  simp_rw [hTrH] at hEntry
  simp [bellProj, bellVec, c1bCounterOmegaMat, c1bSigma, c1bTau,
    c1bSwap25, c1bUbm, c1bUpsi, permMat, swap25Equiv, psiCycleEquiv,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    map_div₀, map_mul, map_ofNat, Complex.conj_I] at hEntry
  ring_nf at hEntry
  have hIm := congrArg Complex.im hEntry
  simp at hIm

/-- `CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE c1bCounterContext c1bCounterH` holds! -/
private lemma c1bCounter_in_cell1 :
    CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE c1bCounterContext c1bCounterH := by
  refine ⟨c1bCounter_allDiagShiftedPPT, fun hAllZero => ?_⟩
  have hSecNe : sectorH c1bCounterH c1bCounterF 1 ≠ 0 := by
    intro h0
    have hEntry := congrFun (congrFun h0 ⟨(0, 0), by simp [c1bCounterF]⟩)
      ⟨(0, 1), by simp [c1bCounterF]⟩
    simp [sectorH, c1bCounterH, matUnit] at hEntry
  have hZeroPT := hAllZero c1bCounterF 1
    (fun x => by simp only [c1bCounterF]; split_ifs <;> simp)
    Matrix.isHermitian_one (by simp) (Commute.one_left _) c1bCounter_reached_comparison
    (fun ⟨q1, b1⟩ ⟨q2, b2⟩ hne => by
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [c1bCounterF, c1bCounterH, matUnit] at hne ⊢)
    1 (Or.inl rfl) hSecNe
  have hEmbEq : embedSectorPhase c1bCounterH c1bCounterF 1 = c1bCounterH := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [embedSectorPhase, c1bCounterH, c1bCounterF, matUnit]
  rw [hEmbEq] at hZeroPT
  apply c1bCounter_terminalMatterH_ne_zero
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simpa [terminalPT, Classification.partialTranspose] using congrFun (congrFun hZeroPT (a1, b2)) (a2, b1)

/-- Valid bus density matrix `ρ = |+_{01}⟩⟨+_{01}|` on `Qubit × Fin 3`. -/
private def c1bRho01Vec : L3 → ℂ := fun x =>
  if x = (0, 0) ∨ x = (0, 1) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

private def c1bRho01 : Density L3 where
  matrix := Matrix.vecMulVec c1bRho01Vec (star c1bRho01Vec)
  positive := Matrix.posSemidef_vecMulVec_self_star c1bRho01Vec
  trace_one := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      c1bRho01Vec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    simp [hsq]; norm_num

/-- Exact closed form of `terminalPT c1bCounterContext c1bRho01.matrix`. -/
private def c1bPT01 : Matter := Matrix.of fun p q : Path =>
  if p = (0, 0) ∧ q = (0, 0) then (25 / 114 : ℂ)
  else if p = (1, 1) ∧ q = (1, 1) then (25 / 114 : ℂ)
  else if p = (0, 1) ∧ q = (0, 1) then (32 / 57 : ℂ)
  else if p = (0, 1) ∧ q = (1, 0) then (12 / 57 : ℂ) * Complex.I
  else if p = (1, 0) ∧ q = (0, 1) then (-12 / 57 : ℂ) * Complex.I
  else 0

private lemma c1bCounter_terminalPT_rho01_eq :
    terminalPT c1bCounterContext c1bRho01.matrix = c1bPT01 := by
  have hRhoEntry (i j : L3) :
      c1bRho01.matrix i j = if (i = (0, 0) ∨ i = (0, 1)) ∧ (j = (0, 0) ∨ j = (0, 1))
        then (1 / 2 : ℂ) else 0 := by
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    simp only [c1bRho01, Matrix.vecMulVec_apply, Pi.star_apply, c1bRho01Vec]
    by_cases hi : i = (0, 0) ∨ i = (0, 1) <;> by_cases hj : j = (0, 0) ∨ j = (0, 1) <;>
      simp [hi, hj, hsq]
  have hTrRho (A B : B3) : (A * c1bRho01.matrix * Bᴴ).trace =
      (1 / 2 : ℂ) * ((Bᴴ * A) (0, 0) (0, 0) + (Bᴴ * A) (0, 0) (0, 1) +
        (Bᴴ * A) (0, 1) (0, 0) + (Bᴴ * A) (0, 1) (0, 1)) := by
    rw [Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hRhoEntry,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    simp; ring
  have hSwU : c1bSwap25ᴴ * c1bSwap25 = 1 :=
    (monomial_unitary swap25Equiv (fun _ => 1) (fun _ => by simp) c1bSwap25 (fun _ _ => rfl)).1
  have hUbmU : c1bUbmᴴ * c1bUbm = 1 := by
    rw [c1bUbm_eq_mul]
    exact (mul_unitary_pair
      (monomial_unitary swap25Equiv (fun _ => 1) (fun _ => by simp) c1bSwap25 (fun _ _ => rfl))
      ⟨c1bR01_props.1, c1bR01_props.2.1⟩).1
  have hPsiU : c1bUpsiᴴ * c1bUpsi = 1 :=
    (monomial_unitary psiCycleEquiv (fun _ => 1) (fun _ => by simp) c1bUpsi (fun _ _ => rfl)).1
  have t11 : (c1bSwap25 * c1bRho01.matrix * c1bSwap25ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hSwU, Matrix.one_mul, c1bRho01.trace_one]
  have t22 : (c1bUbm * c1bRho01.matrix * c1bUbmᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hUbmU, Matrix.one_mul, c1bRho01.trace_one]
  have t33 : (c1bUpsi * c1bRho01.matrix * c1bUpsiᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hPsiU, Matrix.one_mul, c1bRho01.trace_one]
  have t12 : (c1bSwap25 * c1bRho01.matrix * c1bUbmᴴ).trace = (-24 / 25 : ℂ) * Complex.I := by
    rw [hTrRho]
    simp [c1bUbm, c1bSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
      map_div₀, map_mul, map_ofNat, Complex.conj_I]
    ring
  have t21 : (c1bUbm * c1bRho01.matrix * c1bSwap25ᴴ).trace = (24 / 25 : ℂ) * Complex.I := by
    rw [hTrRho]
    simp [c1bUbm, c1bSwap25, permMat, swap25Equiv, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  unfold terminalPT terminalMatter
  rw [show c1bCounterContext.T = c1bCounterT from rfl,
    show c1bCounterContext.ω.matrix = c1bCounterOmegaMat from rfl,
    c1bCounterT, bellBlockGate_partialTraceRight, t11, t12, t21, t22, t33]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [Classification.partialTranspose, c1bPT01, bellProj, bellVec, c1bCounterOmegaMat,
      c1bSigma, c1bTau, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- Pure `ℚ(i)` similarity diagonalizing `c1bPT01` with rational eigenvalues
`{25/114, -4/57, 36/57, 25/114}`, yielding exact `negativity = 4/57` with zero square roots! -/
private def c1bPTEigVals : Path → ℝ := fun p =>
  if p = (0, 0) then 25 / 114
  else if p = (0, 1) then -4 / 57
  else if p = (1, 0) then 36 / 57
  else 25 / 114

private def c1bDiagS : Matter := Matrix.of fun p q : Path =>
  if p = (0, 0) ∧ q = (0, 0) then 1
  else if p = (1, 1) ∧ q = (1, 1) then 1
  else if p = (0, 1) ∧ q = (0, 1) then 1
  else if p = (0, 1) ∧ q = (1, 0) then 3
  else if p = (1, 0) ∧ q = (0, 1) then 3 * Complex.I
  else if p = (1, 0) ∧ q = (1, 0) then -Complex.I
  else 0

private def c1bDiagSInv : Matter := Matrix.of fun p q : Path =>
  if p = (0, 0) ∧ q = (0, 0) then 1
  else if p = (1, 1) ∧ q = (1, 1) then 1
  else if p = (0, 1) ∧ q = (0, 1) then (1 / 10 : ℂ)
  else if p = (0, 1) ∧ q = (1, 0) then (-3 / 10 : ℂ) * Complex.I
  else if p = (1, 0) ∧ q = (0, 1) then (3 / 10 : ℂ)
  else if p = (1, 0) ∧ q = (1, 0) then (1 / 10 : ℂ) * Complex.I
  else 0

private lemma c1bPT01_negativity : SixBirdsQGGR.negativity c1bPT01 = 4 / 57 := by
  have hHerm : c1bPT01.IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [c1bPT01, Matrix.conjTranspose_apply] <;> ring
  have hTr1 : c1bPT01.trace = 1 := by
    simp [c1bPT01, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hMulInv : c1bDiagSInv * c1bDiagS = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [c1bDiagS, c1bDiagSInv, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have hConj : c1bPT01 = c1bDiagS * Matrix.diagonal (fun p => (c1bPTEigVals p : ℂ)) * c1bDiagSInv := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [c1bPT01, c1bDiagS, c1bDiagSInv, c1bPTEigVals, Matrix.mul_apply, Matrix.diagonal_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      ring_nf
  have hChar : c1bPT01.charpoly = ∏ i : Path, (Polynomial.X - Polynomial.C (c1bPTEigVals i : ℂ)) := by
    rw [hConj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hMulInv, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  rw [SixBirdsQGGR.negativity_of_charpoly c1bPT01 hHerm hTr1 c1bPTEigVals hChar]
  simp [c1bPTEigVals, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

private lemma c1bPT01_not_shifted_psd :
    ¬ (c1bPT01 + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
  intro hPos
  let v : Path → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then 3 * Complex.I else 0
  have hGe := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPos).2 v)).1
  have hVal : star v ⬝ᵥ ((c1bPT01 + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)) *ᵥ v) =
      (-3373 / 5700 : ℂ) := by
    simp [v, c1bPT01, dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, map_ofNat]
    ring_nf; simp [Complex.I_sq]; norm_num
  rw [hVal] at hGe
  norm_num at hGe

private lemma c1bPT01_not_psd : ¬ c1bPT01.PosSemidef := by
  intro hPos
  apply c1bPT01_not_shifted_psd
  exact hPos.add (Matrix.PosSemidef.one.smul (Complex.le_def.mpr ⟨by norm_num, rfl⟩))

/-- **Theorem 3 (`r1_1b_c1_abstract_TD_countermodel` — FS13 Information Obstruction on Abstract `⟨T, D⟩`):**
There exists an explicit pure-`ℚ(i)` `QuantumContext (Fin 3)` (`c1bCounterContext`) satisfying ALL
abstract `⟨T, D⟩` hypotheses of `r1_1b_3cell_partition` Cell `C1` (`σ.det = 0 ∧ τ.det ≠ 0`,
`¬ IsAliceEigenControlledT`, `¬ IsBobEigenControlledT`, `¬ IsUnitaryDressedT1B`, exact Case-K1
reached comparison with `∀ b, f (0, b) = -f (1, b)`, exact Strict-B2 rank-7 kernel, full group
`Cell1B_BellGroup ⊇ ⟨T, Tᴴ, D⟩`, `CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H`), yet admitting a
valid bus density `ρ` whose terminal output violates shifted-PPT at `11/1000` with exact rational
negativity `4 / 57 > 11 / 1000`! -/
theorem c1_abstract_TD_countermodel :
    ∃ (ctx : QuantumContext (Fin 3)) (σ τ : QMat) (f : L3 → ℂ) (H : B3) (ρ : Density L3),
      σ.PosSemidef ∧ τ.PosSemidef ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
      σ.det = 0 ∧ τ.det ≠ 0 ∧
      ¬ IsAliceEigenControlledT σ ctx.T ∧
      ¬ IsBobEigenControlledT τ ctx.T ∧
      ¬ IsUnitaryDressedT1B ctx ∧
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b : Fin 3, f (0, b) = -f (1, b)) ∧
      (1 : Matter).IsHermitian ∧ Commute (1 : Matter) ctx.ω.matrix ∧
      (1 : Matter) * 1 * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : B3)) =
        ((1 : Matter) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H ∧
      ¬ (terminalPT ctx ρ.matrix + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef ∧
      ¬ (terminalPT ctx ρ.matrix).PosSemidef ∧
      SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix) = 4 / 57 ∧
      ConcreteSemantics.thresholdCompatible .pos
        (SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix)) (1 / 100) (1 / 1000) := by
  have hSigPSD : c1bSigma.PosSemidef := by
    have h : c1bSigma = Matrix.vecMulVec ![1, 0] (star ![1, 0]) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [c1bSigma, Matrix.vecMulVec_apply]
    rw [h]; exact Matrix.posSemidef_vecMulVec_self_star _
  have hTauPSD : c1bTau.PosSemidef := by
    have h : c1bTau = Matrix.diagonal (fun b : Qubit => if b = 0 then (25 / 57 : ℂ) else 32 / 57) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [c1bTau]
    rw [h, Matrix.posSemidef_diagonal_iff]
    intro b; fin_cases b <;> simp [Complex.le_def] <;> norm_num
  have hNotPT : ¬ (terminalPT c1bCounterContext c1bRho01.matrix).PosSemidef := by
    rw [c1bCounter_terminalPT_rho01_eq]; exact c1bPT01_not_psd
  have hNotAlice : ¬ IsAliceEigenControlledT c1bSigma c1bCounterContext.T := fun hA =>
    hNotPT (terminalPT_posSemidef_of_aliceEigenControlled c1bCounterContext c1bSigma c1bTau
      hSigPSD hTauPSD rfl hA c1bRho01.matrix c1bRho01.positive)
  have hNotBob : ¬ IsBobEigenControlledT c1bTau c1bCounterContext.T := fun hB =>
    hNotPT (terminalPT_posSemidef_of_bobEigenControlled c1bCounterContext c1bSigma c1bTau
      hSigPSD hTauPSD rfl hB c1bRho01.matrix c1bRho01.positive)
  have hNotDressed : ¬ IsUnitaryDressedT1B c1bCounterContext := by
    rintro ⟨V, U, _, ⟨hUu, _⟩, hT⟩
    apply c1bCounter_terminalMatterH_ne_zero
    unfold terminalMatter
    rw [hT, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hPtr : partialTraceRight ((V * c1bCounterContext.ω.matrix * Vᴴ) ⊗ₖ (U * c1bCounterH * Uᴴ)) =
        (U * c1bCounterH * Uᴴ).trace • (V * c1bCounterContext.ω.matrix * Vᴴ) := by
      ext p q
      simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hPtr, Matrix.trace_mul_cycle, hUu, Matrix.one_mul]
    have hTrH : c1bCounterH.trace = 0 := by
      simp [c1bCounterH, matUnit, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three]
    rw [hTrH, zero_smul]
  refine ⟨c1bCounterContext, c1bSigma, c1bTau, c1bCounterF, c1bCounterH, c1bRho01,
    hSigPSD, hTauPSD, rfl, ?_, ?_, hNotAlice, hNotBob, hNotDressed,
    fun x => by simp only [c1bCounterF]; split_ifs <;> simp,
    fun b => by fin_cases b <;> simp [c1bCounterF],
    Matrix.isHermitian_one, Commute.one_left _, by simp, c1bCounter_reached_comparison,
    ?_, ?_, ?_, c1bCounter_exact_ker_iff, c1bCounter_in_cell1, ?_, hNotPT, ?_, ?_⟩
  · simp [c1bSigma, Matrix.det_fin_two]
  · simp [c1bTau, Matrix.det_fin_two]
  · rw [Matrix.IsHermitian]; ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1bCounterH, matUnit, Matrix.conjTranspose_apply]
  · intro ⟨q, b⟩; fin_cases q <;> fin_cases b <;> simp [c1bCounterH, matUnit]
  · intro h0; have h01 := congrFun (congrFun h0 (0, 0)) (0, 1); simp [c1bCounterH, matUnit] at h01
  · rw [c1bCounter_terminalPT_rho01_eq]; exact c1bPT01_not_shifted_psd
  · rw [c1bCounter_terminalPT_rho01_eq]; exact c1bPT01_negativity
  · rw [c1bCounter_terminalPT_rho01_eq, c1bPT01_negativity]
    simp [ConcreteSemantics.thresholdCompatible]; norm_num

/-- **Theorem 4 (`r1_1b_c1_abstract_TD_mirror`):**
Symmetric mixed–pure orientation mirror (`σ.det ≠ 0 ∧ τ.det = 0`) of the `FS13` abstract `⟨T, D⟩`
Cell-`C1` strongly-NPT countermodel via `c1bCounterContext.swap`. -/
theorem c1_abstract_TD_mirror :
    ∃ (ctx : QuantumContext (Fin 3)) (σ τ : QMat) (f : L3 → ℂ) (H : B3) (ρ : Density L3),
      σ.PosSemidef ∧ τ.PosSemidef ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
      σ.det ≠ 0 ∧ τ.det = 0 ∧
      ¬ IsAliceEigenControlledT σ ctx.T ∧
      ¬ IsBobEigenControlledT τ ctx.T ∧
      ¬ IsUnitaryDressedT1B ctx ∧
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b : Fin 3, f (0, b) = -f (1, b)) ∧
      (1 : Matter).IsHermitian ∧ Commute (1 : Matter) ctx.ω.matrix ∧
      (1 : Matter) * 1 * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : B3)) =
        ((1 : Matter) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H ∧
      ¬ (terminalPT ctx ρ.matrix + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef ∧
      ¬ (terminalPT ctx ρ.matrix).PosSemidef ∧
      SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix) = 4 / 57 ∧
      ConcreteSemantics.thresholdCompatible .pos
        (SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix)) (1 / 100) (1 / 1000) := by
  obtain ⟨ctx, σ, τ, f, H, ρ, hσ, hτ, hω, hσ0, hτNe, _, _, _, hf, hfOpp,
    _, _, _, hCmp, hH, hd, hn, hk, hC1, hNotShift, hNotPT, hNeg, hThresh⟩ :=
    c1_abstract_TD_countermodel
  -- Notice `swapPathMatrix` commutes with `partialTranspose` up to `transpose` (`PT(swap M) = swap(PT(M)^T)`),
  -- wait: `PT_B(swap M) ((a1, b1), (a2, b2)) = (swap M) ((a1, b2), (a2, b1)) = M ((b2, a1), (b1, a2)) = (PT_B M)^T ((b1, a1), (b2, a2))`!
  -- And `M ↦ swap(M^T)` preserves `PosSemidef`, `IsHermitian`, `trace`, and `charpoly` (hence `negativity`)!
  have hSwapTM (X : B3) : terminalMatter ctx.swap X = swapPathMatrix (terminalMatter ctx X) := by
    change partialTraceRight (swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) *
      (swapWholeMatrix ctx.T)ᴴ) = swapPathMatrix (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ))
    have h1 : swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix ctx.T)ᴴ =
        swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) := by
      rw [swapWholeMatrix_kronecker, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul,
        ← swapWholeMatrix_mul]
    rw [h1]; rfl
  have hSwapPT (X : B3) :
      terminalPT ctx.swap X = (swapPathMatrix (terminalPT ctx X))ᵀ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [terminalPT, Classification.partialTranspose, hSwapTM, swapPathMatrix, Matrix.transpose_apply]
  have hSwapShiftPSD (X : B3) (η : ℝ) :
      (terminalPT ctx.swap X + ((η : ℝ) : ℂ) • (1 : Matter)).PosSemidef ↔
      (terminalPT ctx X + ((η : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
    have hEq : terminalPT ctx.swap X + ((η : ℝ) : ℂ) • (1 : Matter) =
        (swapPathMatrix (terminalPT ctx X + ((η : ℝ) : ℂ) • (1 : Matter)))ᵀ := by
      rw [hSwapPT]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
        simp [swapPathMatrix, Matrix.transpose_apply, ha, hb, Ne.symm]
    rw [hEq, Matrix.posSemidef_transpose_iff]
    constructor
    · intro h
      have hSub := h.submatrix (Equiv.prodComm Qubit Qubit)
      have hId : (swapPathMatrix (terminalPT ctx X + ((η : ℝ) : ℂ) • (1 : Matter))).submatrix
          (Equiv.prodComm Qubit Qubit) (Equiv.prodComm Qubit Qubit) =
          terminalPT ctx X + ((η : ℝ) : ℂ) • (1 : Matter) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩; rfl
      rwa [hId] at hSub
    · intro h
      exact h.submatrix (Equiv.prodComm Qubit Qubit)
  have hSwapNeg : SixBirdsQGGR.negativity (terminalPT ctx.swap ρ.matrix) =
      SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix) := by
    have hEq : terminalPT ctx.swap ρ.matrix = (swapPathMatrix (terminalPT ctx ρ.matrix))ᵀ := hSwapPT ρ.matrix
    have hCharEq : (terminalPT ctx.swap ρ.matrix).charpoly = (terminalPT ctx ρ.matrix).charpoly := by
      rw [hEq, Matrix.charpoly_transpose]
      let P : Matter := Equiv.Perm.permMatrix ℂ (Equiv.prodComm Qubit Qubit)
      have hSwP : swapPathMatrix (terminalPT ctx ρ.matrix) = P * terminalPT ctx ρ.matrix * P⁻¹ := by
        have hPinv : P⁻¹ = P := by
          have hP2 : P * P = 1 := by
            ext ⟨a1, b1⟩ ⟨a2, b2⟩
            fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
              simp [P, Equiv.Perm.permMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          exact Matrix.inv_eq_right_inv hP2
        rw [hPinv]
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
          simp [P, swapPathMatrix, Equiv.Perm.permMatrix, Matrix.mul_apply,
            Fintype.sum_prod_type, Fin.sum_univ_two]
      rw [hSwP, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
      have hP2 : P⁻¹ * P = 1 := by
        have hMul : P * P = 1 := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
            simp [P, Equiv.Perm.permMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
        rw [Matrix.inv_eq_right_inv hMul, hMul]
      rw [hP2, Matrix.one_mul]
    have hHerm1 : (terminalPT ctx ρ.matrix).IsHermitian := by
      rw [Matrix.IsHermitian]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      have hM := (partialTraceRight_posSemidef ((ctx.ω.positive.kronecker ρ.positive).mul_mul_conjTranspose_same ctx.T)).isHermitian
      simpa [terminalPT, terminalMatter, Classification.partialTranspose, Matrix.conjTranspose_apply] using
        congrFun (congrFun hM.eq (a1, b2)) (a2, b1)
    have hHerm2 : (terminalPT ctx.swap ρ.matrix).IsHermitian := by
      rw [hEq, Matrix.IsHermitian]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simpa [swapPathMatrix, Matrix.transpose_apply, Matrix.conjTranspose_apply] using
        congrFun (congrFun hHerm1.eq (b2, a2)) (b1, a1)
    have hTr1 : (terminalPT ctx ρ.matrix).trace = 1 := by
      have h1 : (terminalPT ctx ρ.matrix).trace = (terminalMatter ctx ρ.matrix).trace := by
        simp [terminalPT, Classification.partialTranspose, Matrix.trace, Matrix.diag_apply]
      rw [h1]
      have h2 : (terminalMatter ctx ρ.matrix).trace =
          (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ).trace := by
        simp [terminalMatter, partialTraceRight, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
      rw [h2, Matrix.trace_mul_cycle, (ctx.hG_unit ctx.T ctx.hT_mem).1, Matrix.one_mul,
        Matrix.trace_kronecker, ctx.ω.trace_one, ρ.trace_one, mul_one]
    have hTr2 : (terminalPT ctx.swap ρ.matrix).trace = 1 := by
      rw [hEq, Matrix.trace_transpose, ← hTr1]
      simp [swapPathMatrix, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
      ring
    have hChar2 : (terminalPT ctx.swap ρ.matrix).charpoly =
        ∏ i : Path, (Polynomial.X - Polynomial.C (hHerm1.eigenvalues i : ℂ)) := by
      rw [hCharEq]
      have hSpec1 := hHerm1.spectral_theorem
      let U1 : Matter := hHerm1.eigenvectorUnitary
      have hU1 : U1ᴴ * U1 = 1 := by
        simpa [U1, Matrix.star_eq_conjTranspose] using
          (Unitary.mem_iff.mp hHerm1.eigenvectorUnitary.2).1
      have hEq1 : terminalPT ctx ρ.matrix =
          U1 * Matrix.diagonal (fun k => (hHerm1.eigenvalues k : ℂ)) * U1ᴴ := by
        simpa only [U1, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hSpec1
      conv_lhs => rw [hEq1]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul,
        Matrix.charpoly_diagonal]
    rw [SixBirdsQGGR.negativity_of_charpoly _ hHerm2 hTr2 hHerm1.eigenvalues hChar2,
      SixBirdsQGGR.negativity_eq_sum_negative _ hHerm1 hTr1]
  have hSwapPathMul (A B : Matter) : swapPathMatrix A * swapPathMatrix B = swapPathMatrix (A * B) := by
    unfold swapPathMatrix
    exact Matrix.submatrix_mul_equiv A B _ (Equiv.prodComm Qubit Qubit) _
  have hSwapOrderSign : outputOrderSign (M := L3) Prod.fst = swapWholeMatrix (outputOrderSign Prod.fst) := by
    ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
    by_cases h1 : a1 = a2 <;> by_cases h2 : b1 = b2 <;> by_cases hx : x1 = x2 <;>
      simp [outputOrderSign, swapWholeMatrix, swapWholeEquiv, h1, h2, hx]
  have hKerSwap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 :=
    fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hk X)
  have hCmpSwap : reachedOrderReflection ctx.swap * (ctx.swap.ω.matrix ⊗ₖ (1 : B3)) =
      ((1 : Matter) * ctx.swap.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    have h1 : reachedOrderReflection ctx.swap = swapWholeMatrix (reachedOrderReflection ctx) := by
      change (swapWholeMatrix ctx.T)ᴴ * outputOrderSign Prod.fst * swapWholeMatrix ctx.T =
        swapWholeMatrix (ctx.Tᴴ * outputOrderSign Prod.fst * ctx.T)
      conv_lhs => rw [hSwapOrderSign]
      rw [← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
    rw [h1]
    have h2 : swapWholeMatrix (reachedOrderReflection ctx) * (swapPathMatrix ctx.ω.matrix ⊗ₖ (1 : B3)) =
        swapWholeMatrix (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : B3))) := by
      rw [swapWholeMatrix_kronecker, ← swapWholeMatrix_mul]
    change swapWholeMatrix (reachedOrderReflection ctx) * (swapPathMatrix ctx.ω.matrix ⊗ₖ (1 : B3)) =
      ((1 : Matter) * swapPathMatrix ctx.ω.matrix) ⊗ₖ Matrix.diagonal f
    rw [h2, hCmp, Matrix.one_mul, Matrix.one_mul, swapWholeMatrix_kronecker]
  have hωSwap : ctx.swap.ω.matrix = τ ⊗ₖ σ := by
    change swapPathMatrix ctx.ω.matrix = _; rw [hω, swapPathMatrix_kronecker]
  have hNotPTSwap : ¬ (terminalPT ctx.swap ρ.matrix).PosSemidef := by
    have h := hSwapShiftPSD ρ.matrix 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at h
    exact fun hp => hNotPT (h.mp hp)
  have hNotShiftSwap : ¬ (terminalPT ctx.swap ρ.matrix + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef :=
    fun hp => hNotShift ((hSwapShiftPSD ρ.matrix (11 / 1000)).mp hp)
  have hC1Swap : CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx.swap H := by
    refine ⟨fun i => (hSwapShiftPSD (Matrix.single i i 1) (11 / 1000)).mpr (hC1.1 i), fun hZero => ?_⟩
    apply hC1.2
    intro f' K' hf' hK' hK2 hKComm hKCmp hHOff s hs hSecNe
    have hZ := hZero f' (swapPathMatrix K') hf'
      (by
        rw [Matrix.IsHermitian]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simpa [swapPathMatrix, Matrix.conjTranspose_apply] using congrFun (congrFun hK'.eq (b1, a1)) (b2, a2))
      (by
        rw [hSwapPathMul, hK2]
        exact Matrix.submatrix_one_equiv (Equiv.prodComm Qubit Qubit))
      (by
        change swapPathMatrix K' * swapPathMatrix ctx.ω.matrix = swapPathMatrix ctx.ω.matrix * swapPathMatrix K'
        rw [hSwapPathMul, hSwapPathMul, hKComm.eq])
      (by
        have h1 : reachedOrderReflection ctx.swap = swapWholeMatrix (reachedOrderReflection ctx) := by
          change (swapWholeMatrix ctx.T)ᴴ * outputOrderSign Prod.fst * swapWholeMatrix ctx.T =
            swapWholeMatrix (ctx.Tᴴ * outputOrderSign Prod.fst * ctx.T)
          conv_lhs => rw [hSwapOrderSign]
          rw [← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
        rw [h1]
        have h2 : swapWholeMatrix (reachedOrderReflection ctx) * (swapPathMatrix ctx.ω.matrix ⊗ₖ (1 : B3)) =
            swapWholeMatrix (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : B3))) := by
          rw [swapWholeMatrix_kronecker, ← swapWholeMatrix_mul]
        change swapWholeMatrix (reachedOrderReflection ctx) * (swapPathMatrix ctx.ω.matrix ⊗ₖ (1 : B3)) =
          (swapPathMatrix K' * swapPathMatrix ctx.ω.matrix) ⊗ₖ Matrix.diagonal f'
        rw [h2, hKCmp, hSwapPathMul, swapWholeMatrix_kronecker])
      hHOff s hs hSecNe
    rw [hSwapPT] at hZ
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simpa [swapPathMatrix, Matrix.transpose_apply] using congrFun (congrFun hZ (b2, a2)) (b1, a1)
  have hNotAlice : ¬ IsAliceEigenControlledT τ ctx.swap.T := fun hA =>
    hNotPTSwap (terminalPT_posSemidef_of_aliceEigenControlled ctx.swap τ σ hτ hσ hωSwap hA
      ρ.matrix ρ.positive)
  have hNotBob : ¬ IsBobEigenControlledT σ ctx.swap.T := fun hB =>
    hNotPTSwap (terminalPT_posSemidef_of_bobEigenControlled ctx.swap τ σ hτ hσ hωSwap hB
      ρ.matrix ρ.positive)
  have hNotDressed : ¬ IsUnitaryDressedT1B ctx.swap := by
    rintro ⟨V, U, _, ⟨hUu, _⟩, hT⟩
    have hNeH := (cell1_phase_ne_zero ctx.swap H hH hd hn hKerSwap hC1Swap).1
    apply hNeH
    unfold terminalMatter
    rw [hT, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hPtr : partialTraceRight ((V * ctx.swap.ω.matrix * Vᴴ) ⊗ₖ (U * H * Uᴴ)) =
        (U * H * Uᴴ).trace • (V * ctx.swap.ω.matrix * Vᴴ) := by
      ext p q
      simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hPtr, Matrix.trace_mul_cycle, hUu, Matrix.one_mul]
    have hTrH : H.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, hd]
    rw [hTrH, zero_smul]
  refine ⟨ctx.swap, τ, σ, f, H, ρ, hτ, hσ, hωSwap, hτNe, hσ0,
    hNotAlice, hNotBob, hNotDressed, hf, hfOpp,
    Matrix.isHermitian_one, Commute.one_left _, by simp, hCmpSwap,
    hH, hd, hn, hKerSwap, hC1Swap, hNotShiftSwap, hNotPTSwap,
    hSwapNeg.trans hNeg, by rw [hSwapNeg]; exact hThresh⟩

/-- Local Alice and Bob clock gates `D_A` and `D_B` (`D = D_A * D_B`) on `Fin 3`. -/
def c1bCounterDA : G3 :=
  localLiftA (pauliZ ⊗ₖ orderProj (B := Fin 3) 0 + pauliX ⊗ₖ orderProj (B := Fin 3) 1)

def c1bCounterDB : G3 :=
  localLiftB (pauliZ ⊗ₖ orderProj (B := Fin 3) 0 + pauliX ⊗ₖ orderProj (B := Fin 3) 1)

/-- **Theorem 5 (`r1_1b_c1_counter_killed_DA_DB`):**
The literal local clocks `D_A` and `D_B` immediately break `hAnn` on `M_1B_BELL_C1_INF_Q` at the
native kernel probe `matUnit (0, 0) (1, 2)` (`E_{0, 5}`):
- `partialTraceRight ((T * D_A) (ω ⊗ E_{0, 5}) (T * D_A)ᴴ) (0, 1) (1, 1) = 32 / 57 ≠ 0`,
- `partialTraceRight ((T * D_B) (ω ⊗ E_{0, 5}) (T * D_B)ᴴ) (0, 1) (0, 0) = -32 / 57 ≠ 0`,
forcing `c1bCounterDA ∉ c1bCounterContext.G` and `c1bCounterDB ∉ c1bCounterContext.G`. -/
theorem c1_counter_killed_DA_DB :
    InQuantumShadowKernel c1bCounterOmegaMat c1bCounterT (matUnit (0, 0) (1, 2)) ∧
    partialTraceRight ((c1bCounterT * c1bCounterDA) *
      (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1bCounterT * c1bCounterDA)ᴴ) (0, 1) (1, 1) =
      (32 / 57 : ℂ) ∧
    partialTraceRight ((c1bCounterT * c1bCounterDB) *
      (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1bCounterT * c1bCounterDB)ᴴ) (0, 1) (0, 0) =
      (-32 / 57 : ℂ) ∧
    c1bCounterDA ∉ c1bCounterContext.G ∧
    c1bCounterDB ∉ c1bCounterContext.G := by
  have hKer : InQuantumShadowKernel c1bCounterOmegaMat c1bCounterT (matUnit (0, 0) (1, 2)) := by
    rw [c1bCounter_exact_ker_iff]
    refine ⟨fun ⟨q, b⟩ => by fin_cases q <;> fin_cases b <;> simp [matUnit], ?_⟩
    simp [c1bCounterH, matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  have hOrdProj_herm (c : Qubit) : (orderProj (B := Fin 3) c)ᴴ = orderProj (B := Fin 3) c := by
    ext i j
    simp only [Matrix.conjTranspose_apply, orderProj, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; by_cases hc : j.1 = c <;> simp [hc]
    · simp [h, Ne.symm h]
  have hP0E : orderProj (B := Fin 3) 0 * matUnit (0, 0) (1, 2) = matUnit (0, 0) (1, 2) := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj, matUnit, Matrix.diagonal_mul]
  have hP1E : orderProj (B := Fin 3) 1 * matUnit (0, 0) (1, 2) = 0 := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj, matUnit, Matrix.diagonal_mul]
  have hEP0 : matUnit (0, 0) (1, 2) * orderProj (B := Fin 3) 0 = 0 := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj, matUnit, Matrix.mul_diagonal]
  have hEP1 : matUnit (0, 0) (1, 2) * orderProj (B := Fin 3) 1 = matUnit (0, 0) (1, 2) := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj, matUnit, Matrix.mul_diagonal]
  have hDA_eq : c1bCounterDA =
      (pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := Fin 3) 0 +
      (pauliX ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := Fin 3) 1 := by
    ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
    by_cases hb : b1 = b2 <;>
      simp [c1bCounterDA, localLiftA_apply, Matrix.kroneckerMap_apply, hb]
  have hDB_eq : c1bCounterDB =
      ((1 : QMat) ⊗ₖ pauliZ) ⊗ₖ orderProj (B := Fin 3) 0 +
      ((1 : QMat) ⊗ₖ pauliX) ⊗ₖ orderProj (B := Fin 3) 1 := by
    ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
    by_cases ha : a1 = a2 <;>
      simp [c1bCounterDB, localLiftB_apply, Matrix.kroneckerMap_apply, ha]
  have hDA_conj : c1bCounterDA * (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * c1bCounterDAᴴ =
      ((pauliZ * c1bSigma * pauliXᴴ) ⊗ₖ c1bTau) ⊗ₖ matUnit (0, 0) (1, 2) := by
    rw [hDA_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, hOrdProj_herm 0, hOrdProj_herm 1,
      Matrix.conjTranspose_one]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, c1bCounterOmegaMat,
      hP0E, hP1E, hEP0, hEP1, Matrix.kronecker_zero, Matrix.one_mul, Matrix.mul_one,
      add_zero, zero_add]
  have hDB_conj : c1bCounterDB * (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * c1bCounterDBᴴ =
      (c1bSigma ⊗ₖ (pauliZ * c1bTau * pauliXᴴ)) ⊗ₖ matUnit (0, 0) (1, 2) := by
    rw [hDB_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, hOrdProj_herm 0, hOrdProj_herm 1,
      Matrix.conjTranspose_one]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, c1bCounterOmegaMat,
      hP0E, hP1E, hEP0, hEP1, Matrix.kronecker_zero, Matrix.one_mul, Matrix.mul_one,
      add_zero, zero_add]
  have hTrE05 (A B : B3) : (A * matUnit (0, 0) (1, 2) * Bᴴ).trace = (Bᴴ * A) (1, 2) (0, 0) := by
    rw [Matrix.trace_mul_cycle]
    simp [matUnit, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  have hPtrBellEntry (M : Matter) (q : Path) (hq : q = (0, 0) ∨ q = (1, 1)) :
      partialTraceRight (c1bCounterT * (M ⊗ₖ matUnit (0, 0) (1, 2)) * c1bCounterTᴴ) (0, 1) q =
        ((bellProj 2 * M * bellProj 0) + (bellProj 2 * M * bellProj 1) +
         (bellProj 3 * M * bellProj 0) + (bellProj 3 * M * bellProj 1)) (0, 1) q := by
    have hPtrKron (A : Matter) (Y : B3) : partialTraceRight (A ⊗ₖ Y) = Y.trace • A := by
      ext p r
      simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.trace,
        Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hPtrAdd (A B : G3) : partialTraceRight (A + B) = partialTraceRight A + partialTraceRight B := by
      ext p r; simp [partialTraceRight, Finset.sum_add_distrib]
    have hRow0 (j : Fin 4) (hj : j = 0 ∨ j = 1) (N : Matter) : (bellProj j * N) (0, 1) q = 0 := by
      rcases hj with rfl | rfl <;>
        simp [bellProj, bellVec, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hCol0 (k : Fin 4) (hk : k = 2 ∨ k = 3) (N : Matter) : (N * bellProj k) (0, 1) q = 0 := by
      rcases hk with rfl | rfl <;> rcases hq with rfl | rfl <;>
        simp [bellProj, bellVec, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have e20 : (c1bSwap25ᴴ * c1bUpsi) (1, 2) (0, 0) = 1 := by
      simp [c1bSwap25, c1bUpsi, permMat, swap25Equiv, psiCycleEquiv, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    have e21 : (c1bUbmᴴ * c1bUpsi) (1, 2) (0, 0) = 1 := by
      simp [c1bUbm, c1bUpsi, permMat, swap25Equiv, psiCycleEquiv, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    rw [c1bCounterT, bellBlockGate_conjTranspose]
    simp only [bellBlockGate, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      hPtrAdd, hPtrKron, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_assoc, hRow0 0 (Or.inl rfl), hRow0 1 (Or.inr rfl),
      mul_zero, add_zero, zero_add]
    simp only [← Matrix.mul_assoc, hCol0 2 (Or.inl rfl), hCol0 3 (Or.inr rfl),
      hTrE05, e20, e21, mul_zero, one_mul, add_zero]
    ring
  have hValDA :
      partialTraceRight ((c1bCounterT * c1bCounterDA) *
        (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1bCounterT * c1bCounterDA)ᴴ) (0, 1) (1, 1) =
        (32 / 57 : ℂ) := by
    have hAssoc : (c1bCounterT * c1bCounterDA) * (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) *
        (c1bCounterT * c1bCounterDA)ᴴ =
        c1bCounterT * (c1bCounterDA * (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * c1bCounterDAᴴ) *
          c1bCounterTᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, hDA_conj, hPtrBellEntry _ (1, 1) (Or.inr rfl)]
    simp [bellProj, bellVec, pauliZ, pauliX, c1bSigma, c1bTau, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hValDB :
      partialTraceRight ((c1bCounterT * c1bCounterDB) *
        (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1bCounterT * c1bCounterDB)ᴴ) (0, 1) (0, 0) =
        (-32 / 57 : ℂ) := by
    have hAssoc : (c1bCounterT * c1bCounterDB) * (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) *
        (c1bCounterT * c1bCounterDB)ᴴ =
        c1bCounterT * (c1bCounterDB * (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * c1bCounterDBᴴ) *
          c1bCounterTᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAssoc, hDB_conj, hPtrBellEntry _ (0, 0) (Or.inl rfl)]
    simp [bellProj, bellVec, pauliZ, pauliX, c1bSigma, c1bTau, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  refine ⟨hKer, hValDA, hValDB, ?_, ?_⟩
  · intro hMem
    have h0 := (c1bCounterContext.hAnn (c1bCounterT * c1bCounterDA)
      (c1bCounterContext.hG_mul _ c1bCounterContext.hT_mem _ hMem) _ hKer).1
    have hE := congrFun (congrFun h0 (0, 1)) (1, 1)
    change partialTraceRight ((c1bCounterT * c1bCounterDA) *
      (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1bCounterT * c1bCounterDA)ᴴ) (0, 1) (1, 1) = 0 at hE
    rw [hValDA] at hE; norm_num at hE
  · intro hMem
    have h0 := (c1bCounterContext.hAnn (c1bCounterT * c1bCounterDB)
      (c1bCounterContext.hG_mul _ c1bCounterContext.hT_mem _ hMem) _ hKer).1
    have hE := congrFun (congrFun h0 (0, 1)) (0, 0)
    change partialTraceRight ((c1bCounterT * c1bCounterDB) *
      (c1bCounterOmegaMat ⊗ₖ matUnit (0, 0) (1, 2)) * (c1bCounterT * c1bCounterDB)ᴴ) (0, 1) (0, 0) = 0 at hE
    rw [hValDB] at hE; norm_num at hE

end CountermodelConstruction

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BCell1LiteralClose

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1BFinitePartition
open HeadlineShadowGQuantumB2NativeR1OnePureAdjointClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1BCell1LiteralClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Short-name top-level export: uniform relative-clock factor linear independence & non-flatness. -/
theorem r1_1b_relClock_factor_linIndep (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hσNe : σ ≠ 0) (hτNe : τ ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    LinearIndependent ℂ ![((ctx.LA 1)ᴴ * ctx.LA 0) * σ, σ * ((ctx.LA 1)ᴴ * ctx.LA 0)] ∧
    LinearIndependent ℂ ![((ctx.LB 1)ᴴ * ctx.LB 0) * τ, τ * ((ctx.LB 1)ᴴ * ctx.LB 0)] ∧
    σ ≠ ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix Qubit Qubit) ∧
    τ ≠ ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix Qubit Qubit) :=
  relClock_factor_linIndep ctx σ τ hσ hτ hσNe hτNe hω

/-- Short-name top-level export: every `.siteA` and `.siteB` letter in `ctx.G` has vanishing
order-projected matter readout on every kernel probe `X` in both physical orders `c = 0, 1`. -/
theorem r1_1b_local_letter_orderProj_zero (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hσNe : σ ≠ 0) (hτNe : τ ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      localLiftA g ∈ ctx.G → ∀ c : Qubit, orderProjMatter ctx (localLiftA g) X c = 0) ∧
    (∀ h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      localLiftB h ∈ ctx.G → ∀ c : Qubit, orderProjMatter ctx (localLiftB h) X c = 0) :=
  local_letter_orderProj_zero ctx σ τ hσ hτ hσNe hτNe hω X hX

/-- Short-name top-level export: exact `ℚ(i)` full-group strongly-NPT abstract `⟨T, D⟩`
countermodel (`FS13` information obstruction) in `V2.V.ROWS.Q.1B` Cell `C1` (`σ.det = 0 ∧ τ.det ≠ 0`). -/
theorem r1_1b_c1_abstract_TD_countermodel :
    ∃ (ctx : QuantumContext (Fin 3)) (σ τ : CMatrix Qubit Qubit)
      (f : Qubit × Fin 3 → ℂ) (H : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))
      (ρ : Density (Qubit × Fin 3)),
      σ.PosSemidef ∧ τ.PosSemidef ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
      σ.det = 0 ∧ τ.det ≠ 0 ∧
      ¬ IsAliceEigenControlledT σ ctx.T ∧
      ¬ IsBobEigenControlledT τ ctx.T ∧
      ¬ IsUnitaryDressedT1B ctx ∧
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b : Fin 3, f (0, b) = -f (1, b)) ∧
      (1 : CMatrix Path Path).IsHermitian ∧ Commute (1 : CMatrix Path Path) ctx.ω.matrix ∧
      (1 : CMatrix Path Path) * 1 * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))) =
        ((1 : CMatrix Path Path) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H ∧
      ¬ (terminalPT ctx ρ.matrix + ((11 / 1000 : ℝ) : ℂ) • (1 : CMatrix Path Path)).PosSemidef ∧
      ¬ (terminalPT ctx ρ.matrix).PosSemidef ∧
      SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix) = 4 / 57 ∧
      ConcreteSemantics.thresholdCompatible .pos
        (SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix)) (1 / 100) (1 / 1000) :=
  c1_abstract_TD_countermodel

/-- Short-name top-level export: symmetric mixed–pure mirror (`σ.det ≠ 0 ∧ τ.det = 0`) of the
`FS13` abstract `⟨T, D⟩` Cell-`C1` strongly-NPT countermodel. -/
theorem r1_1b_c1_abstract_TD_mirror :
    ∃ (ctx : QuantumContext (Fin 3)) (σ τ : CMatrix Qubit Qubit)
      (f : Qubit × Fin 3 → ℂ) (H : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))
      (ρ : Density (Qubit × Fin 3)),
      σ.PosSemidef ∧ τ.PosSemidef ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
      σ.det ≠ 0 ∧ τ.det = 0 ∧
      ¬ IsAliceEigenControlledT σ ctx.T ∧
      ¬ IsBobEigenControlledT τ ctx.T ∧
      ¬ IsUnitaryDressedT1B ctx ∧
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b : Fin 3, f (0, b) = -f (1, b)) ∧
      (1 : CMatrix Path Path).IsHermitian ∧ Commute (1 : CMatrix Path Path) ctx.ω.matrix ∧
      (1 : CMatrix Path Path) * 1 * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))) =
        ((1 : CMatrix Path Path) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      CellR1_1B_C1_DIAG_PPT_NONZERO_PHASE ctx H ∧
      ¬ (terminalPT ctx ρ.matrix + ((11 / 1000 : ℝ) : ℂ) • (1 : CMatrix Path Path)).PosSemidef ∧
      ¬ (terminalPT ctx ρ.matrix).PosSemidef ∧
      SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix) = 4 / 57 ∧
      ConcreteSemantics.thresholdCompatible .pos
        (SixBirdsQGGR.negativity (terminalPT ctx ρ.matrix)) (1 / 100) (1 / 1000) :=
  c1_abstract_TD_mirror

/-- Short-name top-level export: literal local clocks `D_A` and `D_B` immediately kill
`M_1B_BELL_C1_INF_Q` at `matUnit (0, 0) (1, 2)` (`32/57 ≠ 0` and `-32/57 ≠ 0`). -/
theorem r1_1b_c1_counter_killed_DA_DB :
    InQuantumShadowKernel c1bCounterContext.ω.matrix c1bCounterContext.T (matUnit (0, 0) (1, 2)) ∧
    partialTraceRight ((c1bCounterContext.T * c1bCounterDA) *
      (c1bCounterContext.ω.matrix ⊗ₖ matUnit (0, 0) (1, 2)) *
      (c1bCounterContext.T * c1bCounterDA)ᴴ) (0, 1) (1, 1) = (32 / 57 : ℂ) ∧
    partialTraceRight ((c1bCounterContext.T * c1bCounterDB) *
      (c1bCounterContext.ω.matrix ⊗ₖ matUnit (0, 0) (1, 2)) *
      (c1bCounterContext.T * c1bCounterDB)ᴴ) (0, 1) (0, 0) = (-32 / 57 : ℂ) ∧
    c1bCounterDA ∉ c1bCounterContext.G ∧
    c1bCounterDB ∉ c1bCounterContext.G :=
  c1_counter_killed_DA_DB

end SixBirdsQGGR.Verdict
