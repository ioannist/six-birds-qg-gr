import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIACell1Close

/-!
# Cell-1 (`IGGI_A_C1_SCALAR_K_FULL_RANK`) Information-Obstruction No-Go Theorem & Local-Letter Pivot Laws

Strictly additive thin child module importing `HeadlineShadowGQuantumB2NativeR2IGGIACell1Close.lean`
(and transitively frozen `HeadlineShadowGQuantumB2NativeR2IGGIAFinitePartition.lean`) with ZERO edits
to any frozen upstream file, complete proofs, and strictly standard-3 Lean foundations
(`[propext, Classical.choice, Quot.sound]`).

**Wave:** `WAVE-20261203B-IGGI-A-CELL1-UNIFORM-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.2.IGGI_A`
**Route:** `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE`
**Target Cell:** `IGGI_A_C1_SCALAR_K_FULL_RANK` (`IsScalarKIGGI ctx Ktilde ∧ HasInvertibleOmega ctx`)

## Mathematical Contents

1. **Section 1 & 2 — Exact Pure-`ℚ(i)` Information-Obstruction Countermodel `M_BELL_NPT_INF_CELL1_Q`:**
   Constructs an explicit zero-radical `ℚ(i)` `QuantumContext (Fin 2)` (`c1CounterContext`) with:
   - Full-rank-4 invertible strictly separable matter state `c1CounterOmega` (8-term exact `ℚ(i)`
     product decomposition + explicit rational inverse `c1CounterOmegaInv`),
   - Valid temporal clocks `c1CounterLA = c1CounterLB = (X, Y)` satisfying `hLA_unit`, `hLB_unit`,
     `hLA_sim`, `hLB_sim`, `hTO_not_prop`, `hTO_not_same_ray_A`, and `hTO_not_same_ray_B`,
   - Exact unitary `c1CounterT` obeying the Cell-1 reached comparison `IGGIACell_C1_SCALAR_K_FULL_RANK`
     (`Ktilde = 1`, `ε = 1`, `f = (1, -1, -1, 1)`) and exact Strict-B2 native shadow kernel
     (`H = E_{(0,0),(1,1)} + E_{(1,1),(0,0)}`, `rank = 5 = 2|B| + 1`),
   - Full infinite unitary group `Cell1BellGroup ⊇ ⟨T, D⟩` satisfying **100% of `ctx.hAnn W X`**
     (both `partialTraceRight = 0` and `∀ r, Tr(compressedEffect ω W r * X) = 0`) for EVERY word
     `W ∈ Cell1BellGroup` of arbitrary length,
   - **Main No-Go Theorem (`iggi_a_c1_abstract_TD_group_npt_countermodel`):** For EVERY mediator
     density matrix `ρ : Density (Qubit × Fin 2)`,
     - `negativity (Classification.partialTranspose (terminalMatter ctx ρ.matrix)) = 17 / 80`,
     - `thresholdCompatible .pos (negativity (Classification.partialTranspose (terminalMatter ctx ρ.matrix))) (1 / 100) (1 / 1000)`,
     - `¬ (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef`.
   This proves mathematically (checked by the Lean 4 kernel!) that NO proof factoring through
   `(QuantumContext B, Strict B2, IGGI_A_C1_SCALAR_K_FULL_RANK, G = ⟨T, D⟩)` can ever prove
   `False`, `IsPPT`, or `negativity ≤ 11 / 1000`.

2. **Section 3 — Constructive Local-Letter Pivot Theorems (Breaking the Bell-Diagonal Obstruction):**
   - `c1_local_siteA_slice_annihilation`: Universal all-`|B|` law showing every `.siteA U` local
     letter obeying `hAnn` annihilates EVERY Alice slice `aliceSlice ctx.ω.matrix b₁ b₂` across
     all `E_{a, b} ∈ InQuantumShadowKernel`.
   - `c1_local_siteA_rank4_entry_orthogonality`: Universal all-`|B|` law showing that whenever
     `r_op(ω) = 4` (the Alice slices span `M_2(ℂ)`, as on `M_BELL_NPT_INF_CELL1_Q`), every `.siteA U`
     obeying `hAnn` satisfies exact entrywise bus-column orthogonality across `S_act × S_inact` and
     `S_inact` off-diagonals.
   - `c1_countermodel_killed_by_local_clock_DA`: Proves directly on `c1CounterContext` that adding
     the individual `.siteA` Alice clock `c1CounterDA` breaks `hAnn` on `c1CounterT * c1CounterDA`
     with exact nonzero readout `-72 * I / 125` on `E_{(0,0),(1,1)} - E_{(1,1),(0,0)}`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIACell1Finish

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2NativeR2IGGISupportRed
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2IGGIWordClosure
open HeadlineShadowGQuantumB2NativeR2IGGIPreservingAndLowRankClose
open HeadlineShadowGQuantumB2NativeR2IGGIExtractedWordExit
open HeadlineShadowGQuantumB2NativeR2IGGIHCompareAdjointClose
open HeadlineShadowGQuantumB2NativeR2IGGIUniformWordAdjointClose
open HeadlineShadowGQuantumB2NativeR2IGGIAFinitePartition
open HeadlineShadowGQuantumB2NativeR2IGGIACell1Close

open private matterBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private matterBlock_mul_eq from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIWordClosure

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Matter := CMatrix Path Path
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

private lemma trace_mul_single_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) (a b : ι) :
    Matrix.trace (A * Matrix.single a b (1 : ℂ)) = A b a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [Ne.symm hka]
    · intro h; exact (h (Finset.mem_univ a)).elim
  · intro r _ hrb
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [Ne.symm hrb]
  · intro h; exact (h (Finset.mem_univ b)).elim

private lemma trace_single_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) (a b : ι) :
    Matrix.trace (Matrix.single a b (1 : ℂ) * A) = A b a := by
  rw [Matrix.trace_mul_comm, trace_mul_single_eq]

/-! ## Section 1: Pure-`ℚ(i)` Bell-Block Countermodel Datum `M_BELL_NPT_INF_CELL1_Q` -/

section CountermodelDatum

private def pauliX : CMatrix Qubit Qubit :=
  fun i j => if i = j then 0 else 1

private def pauliY : CMatrix Qubit Qubit :=
  fun i j => if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0

private def pauliZ : CMatrix Qubit Qubit :=
  fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

private def phaseS : CMatrix Qubit Qubit :=
  fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then Complex.I else 0

private def bellProj (k : Fin 4) : Matter :=
  match k with
  | ⟨0, _⟩ => ((1 / 4 : ℂ)) • ((1 : Matter) + pauliX ⊗ₖ pauliX - pauliY ⊗ₖ pauliY + pauliZ ⊗ₖ pauliZ)
  | ⟨1, _⟩ => ((1 / 4 : ℂ)) • ((1 : Matter) - pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY + pauliZ ⊗ₖ pauliZ)
  | ⟨2, _⟩ => ((1 / 4 : ℂ)) • ((1 : Matter) + pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY - pauliZ ⊗ₖ pauliZ)
  | ⟨3, _⟩ => ((1 / 4 : ℂ)) • ((1 : Matter) - pauliX ⊗ₖ pauliX - pauliY ⊗ₖ pauliY - pauliZ ⊗ₖ pauliZ)

private def bellE23 : Matter :=
  bellProj 2 * (pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit) - (1 : CMatrix Qubit Qubit) ⊗ₖ pauliZ) * bellProj 3

private def bellE32 : Matter :=
  bellProj 3 * (pauliZ ⊗ₖ (1 : CMatrix Qubit Qubit) - (1 : CMatrix Qubit Qubit) ⊗ₖ pauliZ) * bellProj 2

/-- Pure-`ℚ(i)` full-rank-4 strictly separable matter state `ω` of `M_BELL_NPT_INF_CELL1_Q`. -/
def c1CounterOmega : Matter :=
  ((1 / 10 : ℂ)) • bellProj 0 + ((1 / 10 : ℂ)) • bellProj 1 +
  ((39 / 80 : ℂ)) • bellProj 2 + ((5 / 16 : ℂ)) • bellProj 3 +
  ((3 / 20 : ℂ)) • bellE23 + ((3 / 20 : ℂ)) • bellE32

private def c1CounterOmegaInv : Matter :=
  fun p q =>
    if p = (0, 0) ∧ q = (0, 0) then 10
    else if p = (0, 1) ∧ q = (0, 1) then 640 / 399
    else if p = (0, 1) ∧ q = (1, 0) then -80 / 57
    else if p = (1, 0) ∧ q = (0, 1) then -80 / 57
    else if p = (1, 0) ∧ q = (1, 0) then 640 / 57
    else if p = (1, 1) ∧ q = (1, 1) then 10
    else 0

/-- Pure-`ℚ(i)` terminal matter matrix `U_M * ω * U_Mᴴ` (independent of mediator state `ρ`!). -/
def c1CounterTerminal : Matter :=
  ((1 / 10 : ℂ)) • bellProj 0 + ((1 / 10 : ℂ)) • bellProj 1 +
  ((39 / 80 : ℂ)) • bellProj 2 + ((5 / 16 : ℂ)) • bellProj 3 +
  ((-3 * Complex.I / 20 : ℂ)) • bellE23 + ((3 * Complex.I / 20 : ℂ)) • bellE32

private def c1CounterF : Label (Fin 2) → ℂ :=
  fun i => if i.1 = i.2 then 1 else -1

private def c1CounterFbus : BusMat (Fin 2) :=
  Matrix.diagonal c1CounterF

private def c1CounterZord : BusMat (Fin 2) :=
  Matrix.diagonal (fun i : Label (Fin 2) => if i.1 = 0 then (1 : ℂ) else -1)

/-- Strict-B2 off-diagonal Hermitian witness `H = E_{(0,0),(1,1)} + E_{(1,1),(0,0)}`. -/
def c1CounterH : BusMat (Fin 2) :=
  Matrix.single (0, (0 : Fin 2)) (1, (1 : Fin 2)) (1 : ℂ) +
  Matrix.single (1, (1 : Fin 2)) (0, (0 : Fin 2)) (1 : ℂ)

private def c1CounterT1 : BusMat (Fin 2) :=
  fun r c =>
    if r = (0, 0) ∧ c = (0, 0) then 3 / 5
    else if r = (0, 0) ∧ c = (1, 1) then 4 / 5
    else if r = (0, 1) ∧ c = (0, 0) then 4 / 5
    else if r = (0, 1) ∧ c = (1, 1) then -3 / 5
    else if r = (1, 0) ∧ c = (1, 0) then 1
    else if r = (1, 1) ∧ c = (0, 1) then 1
    else 0

private def c1CounterT3 : BusMat (Fin 2) :=
  fun r c =>
    if r = (0, 0) ∧ c = (0, 0) then 1
    else if r = (0, 1) ∧ c = (1, 1) then 1
    else if r = (1, 0) ∧ c = (1, 0) then 1
    else if r = (1, 1) ∧ c = (0, 1) then 1
    else 0

/-- Parametric Bell-block unitary gate on `Whole (Qubit × Fin 2)`. -/
def bellBlockGate (W1 W3 : BusMat (Fin 2)) (s ζ : ℂ) : Gate (Fin 2) :=
  bellProj 0 ⊗ₖ W1 +
  bellProj 1 ⊗ₖ (s • (c1CounterFbus * W1 * c1CounterFbus)) +
  bellProj 2 ⊗ₖ W3 +
  bellProj 3 ⊗ₖ (ζ • W3)

/-- Exact infinite unitary subgroup containing `⟨c1CounterT, c1CounterD⟩`. -/
def Cell1BellGroup : Set (Gate (Fin 2)) :=
  { W | ∃ (W1 W3 : BusMat (Fin 2)) (s ζ : ℂ),
      W = bellBlockGate W1 W3 s ζ ∧
      W1ᴴ * W1 = 1 ∧ W1 * W1ᴴ = 1 ∧
      (∀ i j, star (W1 i j) = W1 i j) ∧
      (∀ r : Label (Fin 2), r ≠ (1, 0) → W1 r (1, 0) = 0 ∧ W1 (1, 0) r = 0) ∧
      (s = 1 ∨ s = -1) ∧
      W3ᴴ * W3 = 1 ∧ W3 * W3ᴴ = 1 ∧
      (∀ r a b : Label (Fin 2), a ≠ b → W3 r a * star (W3 r b) = 0) ∧
      ζ * star ζ = 1 }

/-- Countermodel unitary `T` of `M_BELL_NPT_INF_CELL1_Q`. -/
def c1CounterT : Gate (Fin 2) :=
  bellBlockGate c1CounterT1 c1CounterT3 1 Complex.I

/-- Countermodel local temporal branches `LA = LB = (X, Y)`. -/
def c1CounterL : Qubit → CMatrix Qubit Qubit :=
  fun c => if c = 0 then pauliX else pauliY

/-- Individual `.siteA` Alice clock `D_A = (X ⊗ I) ⊗ P_0 + (Y ⊗ I) ⊗ P_1` (outside `⟨T, D⟩`!). -/
def c1CounterDA : Gate (Fin 2) :=
  (pauliX ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := Fin 2) 0 +
  (pauliY ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj (B := Fin 2) 1

-- Basic finite `4 × 4` Bell-projector identities (pure `ℚ(i)`, instant by `fin_cases` + `norm_num`!)
private lemma bellProj_herm (k : Fin 4) : (bellProj k)ᴴ = bellProj k := by
  fin_cases k <;>
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [bellProj, pauliX, pauliY, pauliZ, Matrix.kroneckerMap_apply] <;> norm_num

private lemma bellProj_mul_eq (j k : Fin 4) :
    bellProj j * bellProj k = if j = k then bellProj j else 0 := by
  fin_cases j <;> fin_cases k <;>
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [bellProj, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.kroneckerMap_apply] <;> norm_num

private lemma bellProj_sum :
    bellProj 0 + bellProj 1 + bellProj 2 + bellProj 3 = (1 : Matter) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [bellProj, pauliX, pauliY, pauliZ, Matrix.kroneckerMap_apply] <;> norm_num

private lemma bellProj_trace (k : Fin 4) : Matrix.trace (bellProj k) = 1 := by
  fin_cases k <;>
  · simp [bellProj, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
    norm_num

private lemma bellE23_trace : Matrix.trace bellE23 = 0 := by
  simp [bellE23, bellProj, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
  norm_num

private lemma bellE32_trace : Matrix.trace bellE32 = 0 := by
  simp [bellE32, bellProj, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
  norm_num

private lemma bellProj_mul_E23 (k : Fin 4) :
    bellProj k * bellE23 = if k = 2 then bellE23 else 0 := by
  fin_cases k <;>
  · simp only [bellE23, ← Matrix.mul_assoc, bellProj_mul_eq]
    simp

private lemma E23_mul_bellProj (k : Fin 4) :
    bellE23 * bellProj k = if k = 3 then bellE23 else 0 := by
  fin_cases k <;>
  · simp only [bellE23, Matrix.mul_assoc, bellProj_mul_eq]
    simp

private lemma bellProj_mul_E32 (k : Fin 4) :
    bellProj k * bellE32 = if k = 3 then bellE32 else 0 := by
  fin_cases k <;>
  · simp only [bellE32, ← Matrix.mul_assoc, bellProj_mul_eq]
    simp

private lemma E32_mul_bellProj (k : Fin 4) :
    bellE32 * bellProj k = if k = 2 then bellE32 else 0 := by
  fin_cases k <;>
  · simp only [bellE32, Matrix.mul_assoc, bellProj_mul_eq]
    simp

private lemma c1CounterFbus_herm : c1CounterFbusᴴ = c1CounterFbus := by
  ext ⟨q1, b1⟩ ⟨q2, b2⟩
  fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
    simp [c1CounterFbus, c1CounterF]

private lemma c1CounterFbus_sq : c1CounterFbus * c1CounterFbus = 1 := by
  ext ⟨q1, b1⟩ ⟨q2, b2⟩
  fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
    simp [c1CounterFbus, c1CounterF, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

-- Pure-`ℚ(i)` single-qubit density states for the 8-term separable decomposition of `c1CounterOmega`
private def mkPureQubit (v : Qubit → ℂ) (hv : ∑ a, v a * star (v a) = 2) : Density Qubit where
  matrix := (1 / 2 : ℝ) • Matrix.vecMulVec v (star v)
  positive := (Matrix.posSemidef_vecMulVec_self_star v).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  trace_one := by
    rw [Matrix.trace_smul]
    have htr : Matrix.trace (Matrix.vecMulVec v (star v)) = 2 := by
      simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply] using hv
    rw [htr, Complex.real_smul]; norm_num

private def mkBasisQubit (q0 : Qubit) : Density Qubit where
  matrix := Matrix.vecMulVec (fun q => if q = q0 then (1 : ℂ) else 0)
    (star (fun q => if q = q0 then (1 : ℂ) else 0))
  positive := Matrix.posSemidef_vecMulVec_self_star _
  trace_one := by
    fin_cases q0 <;>
      simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply]

private def densXp : Density Qubit :=
  mkPureQubit (fun _ => 1) (by simp)

private def densXm : Density Qubit :=
  mkPureQubit (fun q => if q = 0 then 1 else -1) (by simp [Fin.sum_univ_two]; norm_num)

private def densYp : Density Qubit :=
  mkPureQubit (fun q => if q = 0 then 1 else Complex.I) (by simp [Fin.sum_univ_two]; norm_num)

private def densYm : Density Qubit :=
  mkPureQubit (fun q => if q = 0 then 1 else -Complex.I) (by simp [Fin.sum_univ_two]; norm_num)

private def densZ0 : Density Qubit := mkBasisQubit 0
private def densZ1 : Density Qubit := mkBasisQubit 1

private def sepW : Fin 8 → ℝ :=
  ![7 / 80, 7 / 80, 7 / 80, 7 / 80, 1 / 80, 49 / 80, 1 / 80, 1 / 80]

private def sepA : Fin 8 → Density Qubit :=
  ![densXp, densXm, densYp, densYm, densZ0, densZ0, densZ1, densZ1]

private def sepB : Fin 8 → Density Qubit :=
  ![densXp, densXm, densYp, densYm, densZ0, densZ1, densZ0, densZ1]

private lemma c1CounterOmega_eq_sep_sum :
    c1CounterOmega = ∑ i : Fin 8, (sepW i : ℝ) • ((sepA i).matrix ⊗ₖ (sepB i).matrix) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
  · simp [c1CounterOmega, bellProj, bellE23, bellE32, pauliX, pauliY, pauliZ,
      Fin.sum_univ_eight, sepW, sepA, sepB, densXp, densXm, densYp, densYm, densZ0, densZ1,
      mkPureQubit, mkBasisQubit, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.vecMulVec_apply,
      Complex.real_smul]
    try ring_nf
    try norm_num

private lemma c1CounterOmega_sep : Classification.SeparableMatrix c1CounterOmega := by
  refine ⟨8, sepW, sepA, sepB, ?_, ?_, c1CounterOmega_eq_sep_sum⟩
  · intro i; fin_cases i <;> simp [sepW] <;> norm_num
  · simp [Fin.sum_univ_eight, sepW]; norm_num

private lemma c1CounterOmega_posSemidef : c1CounterOmega.PosSemidef := by
  rw [c1CounterOmega_eq_sep_sum]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  have hw : 0 ≤ sepW i := by fin_cases i <;> simp [sepW] <;> norm_num
  exact ((sepA i).positive.kronecker (sepB i).positive).smul hw

private lemma c1CounterOmega_trace_one : Matrix.trace c1CounterOmega = 1 := by
  simp only [c1CounterOmega, Matrix.trace_add, Matrix.trace_smul, bellProj_trace,
    bellE23_trace, bellE32_trace, smul_eq_mul, mul_one, mul_zero, add_zero]
  norm_num

private def c1CounterOmegaDensity : Density Path where
  matrix := c1CounterOmega
  positive := c1CounterOmega_posSemidef
  trace_one := c1CounterOmega_trace_one

private lemma c1CounterOmega_mul_inv : c1CounterOmega * c1CounterOmegaInv = 1 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
  · simp [c1CounterOmega, c1CounterOmegaInv, bellProj, bellE23, bellE32, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
    try norm_num

-- Temporal clock properties (`LA = LB = (X, Y)`)
private lemma pauliX_unit : pauliXᴴ * pauliX = 1 ∧ pauliX * pauliXᴴ = 1 := by
  constructor <;>
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliY_unit : pauliYᴴ * pauliY = 1 ∧ pauliY * pauliYᴴ = 1 := by
  constructor <;>
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliY, Matrix.mul_apply]

private lemma phaseS_unit : phaseSᴴ * phaseS = 1 ∧ phaseS * phaseSᴴ = 1 := by
  constructor <;>
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [phaseS, Matrix.mul_apply]

private lemma pauliY_eq_conj_pauliX : pauliY = phaseS * pauliX * phaseSᴴ := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [pauliX, pauliY, phaseS, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliX_not_prop_pauliY : ∀ μ : ℂ, pauliX ≠ μ • pauliY := by
  intro μ hEq
  have h01 := congrFun (congrFun hEq 0) 1
  have h10 := congrFun (congrFun hEq 1) 0
  simp [pauliX, pauliY] at h01 h10
  have h2 : (2 : ℂ) = 0 := by linear_combination h01 + h10
  norm_num at h2

private lemma same_ray_XY_zero_coord (u : Qubit → ℂ) (μ : ℂ)
    (hSame : pauliX.mulVec u = μ • pauliY.mulVec u) :
    u 0 = 0 ∨ u 1 = 0 := by
  have h0 := congrFun hSame 0
  have h1 := congrFun hSame 1
  simp [pauliX, pauliY, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  by_cases hu0 : u 0 = 0
  · exact Or.inl hu0
  · right
    have hμI : μ * Complex.I = 1 := by
      have h1' : (μ * Complex.I) * u 0 = 1 * u 0 := by
        calc (μ * Complex.I) * u 0 = μ * (Complex.I * u 0) := by ring
          _ = u 0 := h1.symm
          _ = 1 * u 0 := (one_mul _).symm
      exact mul_right_cancel₀ hu0 h1'
    have h0' : u 1 = -(μ * Complex.I) * u 1 := by
      calc u 1 = -(μ * (Complex.I * u 1)) := h0
        _ = -(μ * Complex.I) * u 1 := by ring
    rw [hμI] at h0'
    have h2 : (2 : ℂ) * u 1 = 0 := by linear_combination h0'
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma c1CounterOmega_offdiag_entry :
    c1CounterOmega (0, 1) (1, 0) = 7 / 80 := by
  simp [c1CounterOmega, bellProj, bellE23, bellE32, pauliX, pauliY, pauliZ,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
  norm_num

private lemma c1Counter_hTO_not_same_ray_A :
    ∀ (u : Qubit → Qubit → ℂ) (τ : Qubit → CMatrix Qubit Qubit),
      (∀ i, (τ i).PosSemidef) →
      c1CounterOmega = ∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i →
      (∀ i, ∃ μ : ℂ, (c1CounterL 0).mulVec (u i) = μ • (c1CounterL 1).mulVec (u i)) → False := by
  intro u τ _ hω hSame
  have hZero : c1CounterOmega (0, 1) (1, 0) = 0 := by
    rw [hω, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨μ, hμ⟩ := hSame i
    simp only [c1CounterL, ite_true, one_ne_zero, ite_false] at hμ
    simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rcases same_ray_XY_zero_coord (u i) μ hμ with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  rw [c1CounterOmega_offdiag_entry] at hZero
  norm_num at hZero

private lemma c1Counter_hTO_not_same_ray_B :
    ∀ (σ : Qubit → CMatrix Qubit Qubit) (v : Qubit → Qubit → ℂ),
      (∀ i, (σ i).PosSemidef) →
      c1CounterOmega = ∑ i : Qubit, σ i ⊗ₖ Matrix.vecMulVec (v i) (star (v i)) →
      (∀ i, ∃ μ : ℂ, (c1CounterL 0).mulVec (v i) = μ • (c1CounterL 1).mulVec (v i)) → False := by
  intro σ v _ hω hSame
  have hZero : c1CounterOmega (0, 1) (1, 0) = 0 := by
    rw [hω, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨μ, hμ⟩ := hSame i
    simp only [c1CounterL, ite_true, one_ne_zero, ite_false] at hμ
    simp only [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rcases same_ray_XY_zero_coord (v i) μ hμ with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  rw [c1CounterOmega_offdiag_entry] at hZero
  norm_num at hZero

-- Exact Bell-block gate multiplication, adjoint, and group closure
private lemma bellBlockGate_mul (W1 W3 W1' W3' : BusMat (Fin 2)) (s ζ s' ζ' : ℂ) :
    bellBlockGate W1 W3 s ζ * bellBlockGate W1' W3' s' ζ' =
      bellBlockGate (W1 * W1') (W3 * W3') (s * s') (ζ * ζ') := by
  unfold bellBlockGate
  have hOrtho : ∀ j k : Fin 4, j ≠ k → ∀ A B : BusMat (Fin 2),
      (bellProj j ⊗ₖ A) * (bellProj k ⊗ₖ B) = 0 := by
    intro j k hjk A B
    rw [← Matrix.mul_kronecker_mul, bellProj_mul_eq, if_neg hjk, Matrix.zero_kronecker]
  have hDiag : ∀ j : Fin 4, ∀ A B : BusMat (Fin 2),
      (bellProj j ⊗ₖ A) * (bellProj j ⊗ₖ B) = bellProj j ⊗ₖ (A * B) := by
    intro j A B
    rw [← Matrix.mul_kronecker_mul, bellProj_mul_eq, if_pos rfl]
  simp only [Matrix.add_mul, Matrix.mul_add, hDiag,
    hOrtho 0 1 (by decide), hOrtho 0 2 (by decide), hOrtho 0 3 (by decide),
    hOrtho 1 0 (by decide), hOrtho 1 2 (by decide), hOrtho 1 3 (by decide),
    hOrtho 2 0 (by decide), hOrtho 2 1 (by decide), hOrtho 2 3 (by decide),
    hOrtho 3 0 (by decide), hOrtho 3 1 (by decide), hOrtho 3 2 (by decide),
    add_zero, zero_add]
  have hF1 : (s • (c1CounterFbus * W1 * c1CounterFbus)) *
      (s' • (c1CounterFbus * W1' * c1CounterFbus)) =
      (s * s') • (c1CounterFbus * (W1 * W1') * c1CounterFbus) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    calc c1CounterFbus * W1 * c1CounterFbus * (c1CounterFbus * W1' * c1CounterFbus)
        = c1CounterFbus * W1 * (c1CounterFbus * c1CounterFbus) * W1' * c1CounterFbus := by
            simp only [Matrix.mul_assoc]
      _ = c1CounterFbus * (W1 * W1') * c1CounterFbus := by
            rw [c1CounterFbus_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hZ : (ζ • W3) * (ζ' • W3') = (ζ * ζ') • (W3 * W3') := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hF1, hZ]

private lemma bellBlockGate_conjTranspose (W1 W3 : BusMat (Fin 2)) (s ζ : ℂ) :
    (bellBlockGate W1 W3 s ζ)ᴴ = bellBlockGate W1ᴴ W3ᴴ (star s) (star ζ) := by
  unfold bellBlockGate
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, bellProj_herm,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, c1CounterFbus_herm, Matrix.mul_assoc]

private lemma bellBlockGate_one : bellBlockGate 1 1 1 1 = (1 : Gate (Fin 2)) := by
  unfold bellBlockGate
  rw [Matrix.mul_one, c1CounterFbus_sq, one_smul]
  have hDist : ∀ A B : Matter, A ⊗ₖ (1 : BusMat (Fin 2)) + B ⊗ₖ (1 : BusMat (Fin 2)) =
      (A + B) ⊗ₖ (1 : BusMat (Fin 2)) := by
    intro A B; ext ⟨p1, r1⟩ ⟨p2, r2⟩; simp [Matrix.kroneckerMap_apply, add_mul]
  rw [hDist, hDist, hDist, bellProj_sum, Matrix.one_kronecker_one]

private lemma c1CounterD_eq_bellBlockGate :
    sharedTemporalOp (B := Fin 2) c1CounterL c1CounterL =
      bellBlockGate c1CounterZord 1 (-1) (-1) := by
  have hXX : pauliX ⊗ₖ pauliX = bellProj 0 - bellProj 1 + bellProj 2 - bellProj 3 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    · simp [bellProj, pauliX, pauliY, pauliZ, Matrix.kroneckerMap_apply]; try norm_num
  have hYY : pauliY ⊗ₖ pauliY = -bellProj 0 + bellProj 1 + bellProj 2 - bellProj 3 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    · simp [bellProj, pauliX, pauliY, pauliZ, Matrix.kroneckerMap_apply]; try norm_num
  have hFZF : c1CounterFbus * c1CounterZord * c1CounterFbus = c1CounterZord := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1CounterFbus, c1CounterF, c1CounterZord, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  have hP0subP1 : orderProj (B := Fin 2) 0 - orderProj (B := Fin 2) 1 = c1CounterZord := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj, c1CounterZord]
  have hP0addP1 : orderProj (B := Fin 2) 0 + orderProj (B := Fin 2) 1 = (1 : BusMat (Fin 2)) := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [orderProj]
  have hSh : sharedTemporalOp (B := Fin 2) c1CounterL c1CounterL =
      (pauliX ⊗ₖ pauliX) ⊗ₖ orderProj (B := Fin 2) 0 +
      (pauliY ⊗ₖ pauliY) ⊗ₖ orderProj (B := Fin 2) 1 := by
    simp [sharedTemporalOp, c1CounterL, Fin.sum_univ_two]
  rw [hSh, hXX, hYY, bellBlockGate, hFZF]
  ext ⟨p1, r1⟩ ⟨p2, r2⟩
  have hz := congrFun (congrFun hP0subP1 r1) r2
  have ho := congrFun (congrFun hP0addP1 r1) r2
  simp only [Matrix.sub_apply, Matrix.add_apply] at hz ho
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul]
  rw [← hz, ← ho]
  ring

private lemma c1CounterT1_props :
    c1CounterT1ᴴ * c1CounterT1 = 1 ∧ c1CounterT1 * c1CounterT1ᴴ = 1 ∧
    (∀ i j, star (c1CounterT1 i j) = c1CounterT1 i j) ∧
    (∀ r : Label (Fin 2), r ≠ (1, 0) → c1CounterT1 r (1, 0) = 0 ∧ c1CounterT1 (1, 0) r = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
    · simp [c1CounterT1, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        map_div₀, map_ofNat]; try norm_num
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
    · simp [c1CounterT1, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        map_div₀, map_ofNat]; try norm_num
  · intro ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
    · simp [c1CounterT1]
  · intro ⟨q, b⟩ hne
    fin_cases q <;> fin_cases b <;> simp [c1CounterT1] at hne ⊢

private lemma c1CounterT3_props :
    c1CounterT3ᴴ * c1CounterT3 = 1 ∧ c1CounterT3 * c1CounterT3ᴴ = 1 ∧
    (∀ r a b : Label (Fin 2), a ≠ b → c1CounterT3 r a * star (c1CounterT3 r b) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1CounterT3, Matrix.mul_apply]
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1CounterT3, Matrix.mul_apply]
  · intro ⟨qr, br⟩ ⟨qa, ba⟩ ⟨qb, bb⟩ hne
    fin_cases qr <;> fin_cases br <;> fin_cases qa <;> fin_cases ba <;>
      fin_cases qb <;> fin_cases bb <;> simp [c1CounterT3] at hne ⊢

-- Helper: monomial unitary matrices are closed under `*` and `ᴴ`!
private lemma monomial_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : CMatrix ι ι)
    (hU : ∀ r a b, a ≠ b → U r a * star (U r b) = 0)
    (hV : ∀ r a b, a ≠ b → V r a * star (V r b) = 0) :
    ∀ r a b, a ≠ b → (U * V) r a * star ((U * V) r b) = 0 := by
  intro r a b hab
  have hDisjU : ∀ r x y, x ≠ y → U r x = 0 ∨ U r y = 0 := by
    intro r x y hxy
    have h0 := hU r x y hxy
    rcases mul_eq_zero.mp h0 with hx | hy
    · exact Or.inl hx
    · exact Or.inr (star_eq_zero.mp hy)
  have hDisjV : ∀ t x y, x ≠ y → V t x = 0 ∨ V t y = 0 := by
    intro t x y hxy
    have h0 := hV t x y hxy
    rcases mul_eq_zero.mp h0 with hx | hy
    · exact Or.inl hx
    · exact Or.inr (star_eq_zero.mp hy)
  simp only [Matrix.mul_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun s _ => ?_
  by_cases hts : t = s
  · subst hts
    rcases hDisjV t a b hab with hVa | hVb
    · rw [hVa]; simp
    · rw [hVb]; simp
  · rcases hDisjU r t s hts with hUt | hUs
    · rw [hUt]; simp
    · rw [hUs]; simp

private lemma monomial_unitary_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : CMatrix ι ι) (hUUh : U * Uᴴ = 1)
    (hU : ∀ r a b, a ≠ b → U r a * star (U r b) = 0) :
    ∀ r a b, a ≠ b → Uᴴ r a * star (Uᴴ r b) = 0 := by
  intro r a b hab
  -- `Uᴴ r a = star (U a r)` and `star (Uᴴ r b) = U b r`.
  -- From `(U * Uᴴ) a b = 0`: `∑ k, U a k * star (U b k) = 0`.
  -- If BOTH `U a r ≠ 0` and `U b r ≠ 0`, then for every `k ≠ r`, `U a k = 0` (by `hU a r k`),
  -- so `0 = (U * Uᴴ) a b = U a r * star (U b r) ≠ 0`, contradiction!
  by_contra hNz
  simp only [Matrix.conjTranspose_apply, star_star] at hNz
  have hUa : U a r ≠ 0 := fun h => hNz (by rw [h, star_zero, zero_mul])
  have hUb : U b r ≠ 0 := fun h => hNz (by rw [h, mul_zero])
  have hOrt := congrFun (congrFun hUUh a) b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_neg hab] at hOrt
  rw [Finset.sum_eq_single r] at hOrt
  · rcases mul_eq_zero.mp hOrt with h1 | h2
    · exact hUa h1
    · exact hUb (star_eq_zero.mp h2)
  · intro k _ hkr
    have h0 := hU a r k (Ne.symm hkr)
    have hUk : U a k = 0 := star_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hUa)
    rw [hUk, zero_mul]
  · intro h; exact (h (Finset.mem_univ r)).elim

-- Group axioms of `Cell1BellGroup`
private lemma Cell1BellGroup_unit : ∀ W ∈ Cell1BellGroup, Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  rintro W ⟨W1, W3, s, ζ, rfl, h1L, h1R, _, _, hs, h3L, h3R, _, hζ⟩
  have hsSq : star s * s = 1 ∧ s * star s = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  have hζL : star ζ * ζ = 1 := by rw [mul_comm]; exact hζ
  constructor
  · rw [bellBlockGate_conjTranspose, bellBlockGate_mul, h1L, h3L, hsSq.1, hζL, bellBlockGate_one]
  · rw [bellBlockGate_conjTranspose, bellBlockGate_mul, h1R, h3R, hsSq.2, hζ, bellBlockGate_one]

private lemma Cell1BellGroup_one : (1 : Gate (Fin 2)) ∈ Cell1BellGroup := by
  refine ⟨1, 1, 1, 1, bellBlockGate_one.symm, by simp, by simp, ?_, ?_, Or.inl rfl,
    by simp, by simp, ?_, by norm_num⟩
  · intro i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · intro r hne; exact ⟨by simp [hne], by simp [Ne.symm hne]⟩
  · intro r a b hab
    by_cases hra : r = a
    · subst hra; simp [hab]
    · simp [hra]

private lemma Cell1BellGroup_mul :
    ∀ W₁ ∈ Cell1BellGroup, ∀ W₂ ∈ Cell1BellGroup, W₁ * W₂ ∈ Cell1BellGroup := by
  rintro _ ⟨W1, W3, s, ζ, rfl, h1L, h1R, h1Re, h1Fix, hs, h3L, h3R, h3Mon, hζ⟩
    _ ⟨W1', W3', s', ζ', rfl, h1L', h1R', h1Re', h1Fix', hs', h3L', h3R', h3Mon', hζ'⟩
  refine ⟨W1 * W1', W3 * W3', s * s', ζ * ζ', bellBlockGate_mul _ _ _ _ _ _ _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, monomial_unitary_mul W3 W3' h3Mon h3Mon', ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W1ᴴ, h1L, Matrix.one_mul, h1L']
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W1', h1R', Matrix.one_mul, h1R]
  · intro i j
    simp only [Matrix.mul_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h1Re i k, h1Re' k j, mul_comm]
  · intro r hne
    constructor
    · simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = (1, 0)
      · subst hk; rw [(h1Fix r hne).1, zero_mul]
      · rw [(h1Fix' k hk).1, mul_zero]
    · simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = (1, 0)
      · subst hk; rw [(h1Fix' r hne).2, mul_zero]
      · rw [(h1Fix k hk).2, zero_mul]
  · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W3ᴴ, h3L, Matrix.one_mul, h3L']
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W3', h3R', Matrix.one_mul, h3R]
  · calc (ζ * ζ') * star (ζ * ζ') = (ζ * star ζ) * (ζ' * star ζ') := by simp [star_mul']; ring
      _ = 1 := by rw [hζ, hζ', mul_one]

private lemma Cell1BellGroup_adj : ∀ W ∈ Cell1BellGroup, Wᴴ ∈ Cell1BellGroup := by
  rintro _ ⟨W1, W3, s, ζ, rfl, h1L, h1R, h1Re, h1Fix, hs, h3L, h3R, h3Mon, hζ⟩
  refine ⟨W1ᴴ, W3ᴴ, star s, star ζ, bellBlockGate_conjTranspose _ _ _ _,
    by simpa using h1R, by simpa using h1L, ?_, ?_, ?_,
    by simpa using h3R, by simpa using h3L,
    monomial_unitary_conjTranspose W3 h3R h3Mon, ?_⟩
  · intro i j; simp [Matrix.conjTranspose_apply, h1Re j i]
  · intro r hne
    exact ⟨by simp [Matrix.conjTranspose_apply, (h1Fix r hne).2],
           by simp [Matrix.conjTranspose_apply, (h1Fix r hne).1]⟩
  · rcases hs with rfl | rfl <;> simp
  · rw [star_star, mul_comm]; exact hζ

private lemma c1CounterD_mem : sharedTemporalOp (B := Fin 2) c1CounterL c1CounterL ∈ Cell1BellGroup := by
  rw [c1CounterD_eq_bellBlockGate]
  refine ⟨c1CounterZord, 1, -1, -1, rfl, ?_, ?_, ?_, ?_, Or.inr rfl,
    by simp, by simp, ?_, by norm_num⟩
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1CounterZord, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  · ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1CounterZord, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  · intro ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;> simp [c1CounterZord]
  · intro ⟨q, b⟩ hne
    fin_cases q <;> fin_cases b <;> simp [c1CounterZord] at hne ⊢
  · intro r a b hab
    by_cases hra : r = a
    · subst hra; simp [hab]
    · simp [hra]

private lemma c1CounterT_mem : c1CounterT ∈ Cell1BellGroup := by
  refine ⟨c1CounterT1, c1CounterT3, 1, Complex.I, rfl,
    c1CounterT1_props.1, c1CounterT1_props.2.1, c1CounterT1_props.2.2.1, c1CounterT1_props.2.2.2,
    Or.inl rfl, c1CounterT3_props.1, c1CounterT3_props.2.1, c1CounterT3_props.2.2, by simp⟩

-- Exact conjugation formula `W * (c1CounterOmega ⊗ₖ X) * Wᴴ` for EVERY `W ∈ Cell1BellGroup`!
private lemma bellBlockGate_conj_omega_kronecker
    (W1 W3 : BusMat (Fin 2)) (s ζ : ℂ) (hs : s = 1 ∨ s = -1) (hζ : ζ * star ζ = 1)
    (X : BusMat (Fin 2)) :
    bellBlockGate W1 W3 s ζ * (c1CounterOmega ⊗ₖ X) * (bellBlockGate W1 W3 s ζ)ᴴ =
      ((1 / 10 : ℂ)) • (bellProj 0 ⊗ₖ (W1 * X * W1ᴴ)) +
      ((1 / 10 : ℂ)) • (bellProj 1 ⊗ₖ (c1CounterFbus * W1 * c1CounterFbus * X *
        (c1CounterFbus * W1 * c1CounterFbus)ᴴ)) +
      ((39 / 80 : ℂ)) • (bellProj 2 ⊗ₖ (W3 * X * W3ᴴ)) +
      ((5 / 16 : ℂ)) • (bellProj 3 ⊗ₖ (W3 * X * W3ᴴ)) +
      ((3 / 20 : ℂ) * star ζ) • (bellE23 ⊗ₖ (W3 * X * W3ᴴ)) +
      ((3 / 20 : ℂ) * ζ) • (bellE32 ⊗ₖ (W3 * X * W3ᴴ)) := by
  have hsSq : s * star s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hAddK : ∀ (A B : Matter) (C : BusMat (Fin 2)), (A + B) ⊗ₖ C = A ⊗ₖ C + B ⊗ₖ C := by
    intro A B C; ext ⟨p1, r1⟩ ⟨p2, r2⟩; simp [Matrix.kroneckerMap_apply, add_mul]
  have hSmulK : ∀ (c : ℂ) (A : Matter) (C : BusMat (Fin 2)), (c • A) ⊗ₖ C = c • (A ⊗ₖ C) := by
    intro c A C; ext ⟨p1, r1⟩ ⟨p2, r2⟩; simp [Matrix.kroneckerMap_apply, mul_assoc]
  have hKrSmulR : ∀ (c : ℂ) (A : Matter) (C : BusMat (Fin 2)), A ⊗ₖ (c • C) = c • (A ⊗ₖ C) := by
    intro c A C; ext ⟨p1, r1⟩ ⟨p2, r2⟩; simp [Matrix.kroneckerMap_apply]; ring
  let W := bellBlockGate W1 W3 s ζ
  have hStep : ∀ (M : Matter) (k1 k2 : Fin 4)
      (hL : ∀ j, bellProj j * M = if j = k1 then M else 0)
      (hR : ∀ j, M * bellProj j = if j = k2 then M else 0),
      W * (M ⊗ₖ X) * Wᴴ =
        M ⊗ₖ ((if k1 = 0 then W1 else if k1 = 1 then s • (c1CounterFbus * W1 * c1CounterFbus)
               else if k1 = 2 then W3 else ζ • W3) * X *
              (if k2 = 0 then W1 else if k2 = 1 then s • (c1CounterFbus * W1 * c1CounterFbus)
               else if k2 = 2 then W3 else ζ • W3)ᴴ) := by
    intro M k1 k2 hL hR
    have hWL : W * (M ⊗ₖ X) =
        M ⊗ₖ ((if k1 = 0 then W1 else if k1 = 1 then s • (c1CounterFbus * W1 * c1CounterFbus)
               else if k1 = 2 then W3 else ζ • W3) * X) := by
      simp only [W, bellBlockGate, Matrix.add_mul, ← Matrix.mul_kronecker_mul, hL]
      fin_cases k1 <;> simp
    rw [hWL, bellBlockGate_conjTranspose]
    simp only [bellBlockGate, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hR]
    fin_cases k2 <;>
    · simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, c1CounterFbus_herm, Matrix.mul_assoc]
  have hBL : ∀ k j : Fin 4, bellProj j * bellProj k = if j = k then bellProj k else 0 := by
    intro k j; by_cases hjk : j = k <;> simp [bellProj_mul_eq, hjk]
  have hBR : ∀ k j : Fin 4, bellProj k * bellProj j = if j = k then bellProj k else 0 := by
    intro k j
    by_cases hjk : j = k
    · subst hjk; simp [bellProj_mul_eq]
    · simp [bellProj_mul_eq, hjk, Ne.symm hjk]
  have h0 := hStep (bellProj 0) 0 0 (hBL 0) (hBR 0)
  have h1 := hStep (bellProj 1) 1 1 (hBL 1) (hBR 1)
  have h2 := hStep (bellProj 2) 2 2 (hBL 2) (hBR 2)
  have h3 := hStep (bellProj 3) 3 3 (hBL 3) (hBR 3)
  have h23 := hStep bellE23 2 3 bellProj_mul_E23 E23_mul_bellProj
  have h32 := hStep bellE32 3 2 bellProj_mul_E32 E32_mul_bellProj
  simp only [c1CounterOmega, hAddK, hSmulK, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  change (1 / 10 : ℂ) • (W * (bellProj 0 ⊗ₖ X) * Wᴴ) +
      (1 / 10 : ℂ) • (W * (bellProj 1 ⊗ₖ X) * Wᴴ) +
      (39 / 80 : ℂ) • (W * (bellProj 2 ⊗ₖ X) * Wᴴ) +
      (5 / 16 : ℂ) • (W * (bellProj 3 ⊗ₖ X) * Wᴴ) +
      (3 / 20 : ℂ) • (W * (bellE23 ⊗ₖ X) * Wᴴ) +
      (3 / 20 : ℂ) • (W * (bellE32 ⊗ₖ X) * Wᴴ) = _
  rw [h0, h1, h2, h3, h23, h32]
  simp only [Fin.reduceEq, ite_true, ite_false]
  have hF1s : (s • (c1CounterFbus * W1 * c1CounterFbus)) * X *
      (s • (c1CounterFbus * W1 * c1CounterFbus))ᴴ =
      c1CounterFbus * W1 * c1CounterFbus * X * (c1CounterFbus * W1 * c1CounterFbus)ᴴ := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_comm (star s) s, hsSq, one_smul]
  have h3s : (ζ • W3) * X * (ζ • W3)ᴴ = W3 * X * W3ᴴ := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_comm (star ζ) ζ, hζ, one_smul]
  have h23s : W3 * X * (ζ • W3)ᴴ = (star ζ) • (W3 * X * W3ᴴ) := by
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul]
  have h32s : (ζ • W3) * X * W3ᴴ = ζ • (W3 * X * W3ᴴ) := by
    rw [Matrix.smul_mul, Matrix.smul_mul]
  rw [hF1s, h3s, h23s, h32s, hKrSmulR, hKrSmulR, smul_smul, smul_smul]

private lemma partialTraceRight_kronecker (M : Matter) (Y : BusMat (Fin 2)) :
    partialTraceRight (M ⊗ₖ Y) = (Matrix.trace Y) • M := by
  ext p q
  simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, ← Finset.mul_sum, mul_comm]

private lemma partialTraceRight_add (A B : Gate (Fin 2)) :
    partialTraceRight (A + B) = partialTraceRight A + partialTraceRight B := by
  ext p q; simp [partialTraceRight, Finset.sum_add_distrib]

private lemma partialTraceRight_smul (c : ℂ) (A : Gate (Fin 2)) :
    partialTraceRight (c • A) = c • partialTraceRight A := by
  ext p q; simp [partialTraceRight, Finset.mul_sum]

private lemma c1Counter_partialTraceRight_eq
    (W1 W3 : BusMat (Fin 2)) (s ζ : ℂ)
    (h1L : W1ᴴ * W1 = 1) (h3L : W3ᴴ * W3 = 1)
    (hs : s = 1 ∨ s = -1) (hζ : ζ * star ζ = 1) (X : BusMat (Fin 2)) :
    partialTraceRight (bellBlockGate W1 W3 s ζ * (c1CounterOmega ⊗ₖ X) *
      (bellBlockGate W1 W3 s ζ)ᴴ) =
      (Matrix.trace X) • (
        ((1 / 10 : ℂ)) • bellProj 0 + ((1 / 10 : ℂ)) • bellProj 1 +
        ((39 / 80 : ℂ)) • bellProj 2 + ((5 / 16 : ℂ)) • bellProj 3 +
        ((3 / 20 : ℂ) * star ζ) • bellE23 + ((3 / 20 : ℂ) * ζ) • bellE32) := by
  rw [bellBlockGate_conj_omega_kronecker W1 W3 s ζ hs hζ X]
  simp only [partialTraceRight_add, partialTraceRight_smul, partialTraceRight_kronecker]
  have hTr1 : Matrix.trace (W1 * X * W1ᴴ) = Matrix.trace X := by
    rw [Matrix.trace_mul_cycle, h1L, Matrix.one_mul]
  have hTrF : Matrix.trace (c1CounterFbus * W1 * c1CounterFbus * X *
      (c1CounterFbus * W1 * c1CounterFbus)ᴴ) = Matrix.trace X := by
    rw [Matrix.trace_mul_cycle]
    have hUnit : (c1CounterFbus * W1 * c1CounterFbus)ᴴ * (c1CounterFbus * W1 * c1CounterFbus) = 1 := by
      simp only [Matrix.conjTranspose_mul, c1CounterFbus_herm, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc c1CounterFbus c1CounterFbus, c1CounterFbus_sq, Matrix.one_mul,
        ← Matrix.mul_assoc W1ᴴ W1, h1L, Matrix.one_mul, c1CounterFbus_sq]
    rw [hUnit, Matrix.one_mul]
  have hTr3 : Matrix.trace (W3 * X * W3ᴴ) = Matrix.trace X := by
    rw [Matrix.trace_mul_cycle, h3L, Matrix.one_mul]
  rw [hTr1, hTrF, hTr3]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma c1Counter_pop_eq
    (W1 W3 : BusMat (Fin 2)) (s ζ : ℂ)
    (hs : s = 1 ∨ s = -1) (hζ : ζ * star ζ = 1) (X : BusMat (Fin 2)) (r : Label (Fin 2)) :
    Matrix.trace (compressedEffect c1CounterOmega (bellBlockGate W1 W3 s ζ) r * X) =
      (1 / 10 : ℂ) * ((W1 * X * W1ᴴ) r r +
        (c1CounterFbus * W1 * c1CounterFbus * X * (c1CounterFbus * W1 * c1CounterFbus)ᴴ) r r) +
      (4 / 5 : ℂ) * (W3 * X * W3ᴴ) r r := by
  rw [compressedEffect_trace_eq_diag_sum, bellBlockGate_conj_omega_kronecker W1 W3 s ζ hs hζ X]
  have hDiag : ∀ (M : Matter) (Y : BusMat (Fin 2)),
      (∑ q : Path, (M ⊗ₖ Y) (q, r) (q, r)) = Matrix.trace M * Y r r := by
    intro M Y
    simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hDiag, bellProj_trace, bellE23_trace, bellE32_trace]
  ring

private lemma c1Counter_exact_ker_iff (X : BusMat (Fin 2)) :
    InQuantumShadowKernel c1CounterOmega c1CounterT X ↔
      (∀ i, X i i = 0) ∧ (c1CounterH * X).trace = 0 := by
  have hTrH : (c1CounterH * X).trace = X (1, 1) (0, 0) + X (0, 0) (1, 1) := by
    simp only [c1CounterH, Matrix.add_mul, Matrix.trace_add, trace_single_mul_eq]
  have hPopT : ∀ r : Label (Fin 2),
      Matrix.trace (compressedEffect c1CounterOmega c1CounterT r * X) =
        (1 / 10 : ℂ) * ((c1CounterT1 * X * c1CounterT1ᴴ) r r +
          (c1CounterFbus * c1CounterT1 * c1CounterFbus * X *
            (c1CounterFbus * c1CounterT1 * c1CounterFbus)ᴴ) r r) +
        (4 / 5 : ℂ) * (c1CounterT3 * X * c1CounterT3ᴴ) r r :=
    fun r => c1Counter_pop_eq c1CounterT1 c1CounterT3 1 Complex.I (Or.inl rfl) (by simp) X r
  have hP00 := hPopT (0, 0)
  have hP01 := hPopT (0, 1)
  have hP10 := hPopT (1, 0)
  have hP11 := hPopT (1, 1)
  simp only [c1CounterT1, c1CounterT3, c1CounterFbus, c1CounterF, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two] at hP00 hP01 hP10 hP11
  -- Clean numeric simplification of the 4 rows of `D_r(T)`:
  have hR00 : Matrix.trace (compressedEffect c1CounterOmega c1CounterT (0, 0) * X) =
      (109 / 125 : ℂ) * X (0, 0) (0, 0) + (16 / 125 : ℂ) * X (1, 1) (1, 1) +
      (12 / 125 : ℂ) * (X (0, 0) (1, 1) + X (1, 1) (0, 0)) := by
    rw [hP00]; norm_num; ring
  have hR01 : Matrix.trace (compressedEffect c1CounterOmega c1CounterT (0, 1) * X) =
      (16 / 125 : ℂ) * X (0, 0) (0, 0) + (109 / 125 : ℂ) * X (1, 1) (1, 1) -
      (12 / 125 : ℂ) * (X (0, 0) (1, 1) + X (1, 1) (0, 0)) := by
    rw [hP01]; norm_num; ring
  have hR10 : Matrix.trace (compressedEffect c1CounterOmega c1CounterT (1, 0) * X) = X (1, 0) (1, 0) := by
    rw [hP10]; norm_num; ring
  have hR11 : Matrix.trace (compressedEffect c1CounterOmega c1CounterT (1, 1) * X) = X (0, 1) (0, 1) := by
    rw [hP11]; norm_num; ring
  have hO0 : Matrix.trace (orderProj (B := Fin 2) 0 * X) = X (0, 0) (0, 0) + X (0, 1) (0, 1) := by
    rw [trace_orderProj_mul, Fin.sum_univ_two]
  have hO1 : Matrix.trace (orderProj (B := Fin 2) 1 * X) = X (1, 0) (1, 0) + X (1, 1) (1, 1) := by
    rw [trace_orderProj_mul, Fin.sum_univ_two]
  constructor
  · rintro ⟨hD, hO⟩
    have h0 := hD (0, 0); rw [hR00] at h0
    have h1 := hD (0, 1); rw [hR01] at h1
    have h2 := hD (1, 0); rw [hR10] at h2
    have h3 := hD (1, 1); rw [hR11] at h3
    have ho0 := hO 0; rw [hO0] at ho0
    have ho1 := hO 1; rw [hO1] at ho1
    have hx00 : X (0, 0) (0, 0) = 0 := by linear_combination ho0 - h3
    have hx11 : X (1, 1) (1, 1) = 0 := by linear_combination ho1 - h2
    refine ⟨fun ⟨q, b⟩ => ?_, ?_⟩
    · fin_cases q <;> fin_cases b
      · exact hx00
      · exact h3
      · exact h2
      · exact hx11
    · rw [hTrH]
      rw [hx00, hx11] at h0
      linear_combination (125 / 12 : ℂ) * h0
  · rintro ⟨hDiag, hH⟩
    rw [hTrH] at hH
    refine ⟨fun ⟨q, b⟩ => ?_, fun c => ?_⟩
    · fin_cases q <;> fin_cases b
      · change Matrix.trace (compressedEffect c1CounterOmega c1CounterT (0, 0) * X) = 0
        rw [hR00, hDiag (0, 0), hDiag (1, 1)]; linear_combination (12 / 125 : ℂ) * hH
      · change Matrix.trace (compressedEffect c1CounterOmega c1CounterT (0, 1) * X) = 0
        rw [hR01, hDiag (0, 0), hDiag (1, 1)]; linear_combination -(12 / 125 : ℂ) * hH
      · change Matrix.trace (compressedEffect c1CounterOmega c1CounterT (1, 0) * X) = 0
        rw [hR10, hDiag (1, 0)]
      · change Matrix.trace (compressedEffect c1CounterOmega c1CounterT (1, 1) * X) = 0
        rw [hR11, hDiag (0, 1)]
    · fin_cases c
      · change Matrix.trace (orderProj (B := Fin 2) 0 * X) = 0
        rw [hO0, hDiag (0, 0), hDiag (0, 1), add_zero]
      · change Matrix.trace (orderProj (B := Fin 2) 1 * X) = 0
        rw [hO1, hDiag (1, 0), hDiag (1, 1), add_zero]

private lemma c1Counter_hAnn :
    ∀ W ∈ Cell1BellGroup, ∀ X : BusMat (Fin 2),
      InQuantumShadowKernel c1CounterOmega c1CounterT X →
      partialTraceRight (W * (c1CounterOmega ⊗ₖ X) * Wᴴ) = 0 ∧
      (∀ r : Label (Fin 2), Matrix.trace (compressedEffect c1CounterOmega W r * X) = 0) := by
  rintro _ ⟨W1, W3, s, ζ, rfl, h1L, _, h1Re, h1Fix, hs, h3L, _, h3Mon, hζ⟩ X hX
  obtain ⟨hDiag, hH⟩ := (c1Counter_exact_ker_iff X).mp hX
  have hTrX : Matrix.trace X = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_eq_zero fun i _ => hDiag i
  refine ⟨?_, fun r => ?_⟩
  · rw [c1Counter_partialTraceRight_eq W1 W3 s ζ h1L h3L hs hζ X, hTrX, zero_smul]
  · rw [c1Counter_pop_eq W1 W3 s ζ hs hζ X r]
    have hW3 : (W3 * X * W3ᴴ) r r = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
      by_cases hab : a = b
      · subst hab; rw [hDiag a, mul_zero, zero_mul]
      · calc W3 r a * X a b * star (W3 r b) = (W3 r a * star (W3 r b)) * X a b := by ring
          _ = 0 := by rw [h3Mon r a b hab, zero_mul]
    have hW1 : (W1 * X * W1ᴴ) r r +
        (c1CounterFbus * W1 * c1CounterFbus * X *
          (c1CounterFbus * W1 * c1CounterFbus)ᴴ) r r = 0 := by
      have hTerm : ∀ a b : Label (Fin 2),
          (c1CounterFbus * W1 * c1CounterFbus) r a * X a b *
            star ((c1CounterFbus * W1 * c1CounterFbus) r b) =
          c1CounterF a * c1CounterF b * (W1 r a * X a b * star (W1 r b)) := by
        intro a b
        have hEntry : ∀ u v, (c1CounterFbus * W1 * c1CounterFbus) u v =
            c1CounterF u * W1 u v * c1CounterF v := by
          intro u v
          simp only [c1CounterFbus, Matrix.mul_apply, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single v]
          · simp only [ite_true]
            rw [Finset.sum_eq_single u]
            · simp
            · intro k _ hku; simp [Ne.symm hku]
            · intro h; exact (h (Finset.mem_univ u)).elim
          · intro k _ hkv; simp [hkv]
          · intro h; exact (h (Finset.mem_univ v)).elim
        rw [hEntry r a, hEntry r b]
        have hFstar : ∀ u : Label (Fin 2), star (c1CounterF u) = c1CounterF u := by
          intro ⟨q, c⟩; fin_cases q <;> fin_cases c <;> simp [c1CounterF]
        have hFsq : c1CounterF r * c1CounterF r = 1 := by
          rcases r with ⟨q, c⟩; fin_cases q <;> fin_cases c <;> simp [c1CounterF]
        simp only [star_mul', hFstar]
        calc c1CounterF r * W1 r a * c1CounterF a * X a b *
              (c1CounterF r * star (W1 r b) * c1CounterF b)
            = (c1CounterF r * c1CounterF r) * (c1CounterF a * c1CounterF b) *
                (W1 r a * X a b * star (W1 r b)) := by ring
          _ = c1CounterF a * c1CounterF b * (W1 r a * X a b * star (W1 r b)) := by
                rw [hFsq, one_mul]
      have hSum : (W1 * X * W1ᴴ) r r +
          (c1CounterFbus * W1 * c1CounterFbus * X *
            (c1CounterFbus * W1 * c1CounterFbus)ᴴ) r r =
          ∑ b : Label (Fin 2), ∑ a : Label (Fin 2),
            (1 + c1CounterF a * c1CounterF b) * (W1 r a * X a b * W1 r b) := by
        let U : BusMat (Fin 2) := c1CounterFbus * W1 * c1CounterFbus
        change (W1 * X * W1ᴴ) r r + (U * X * Uᴴ) r r = _
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        have hT := hTerm a b
        change U r a * X a b * star (U r b) = _ at hT
        rw [hT, h1Re r b]; ring
      rw [hSum]
      have hTrH : X (1, 1) (0, 0) + X (0, 0) (1, 1) = 0 := by
        simpa [c1CounterH, Matrix.add_mul, Matrix.trace_add, trace_single_mul_eq] using hH
      have h10 : ∀ c : Label (Fin 2), c ≠ (1, 0) → W1 r (1, 0) * W1 r c = 0 := by
        intro c hc
        by_cases hr : r = (1, 0)
        · subst hr; rw [(h1Fix c hc).2, mul_zero]
        · rw [(h1Fix r hr).1, zero_mul]
      have h10_01 : W1 r (1, 0) * W1 r (0, 1) = 0 := h10 (0, 1) (by decide)
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, c1CounterF, hDiag]
      norm_num
      have hKill01 : W1 r (0, 1) * X (0, 1) (1, 0) * W1 r (1, 0) = 0 := by
        calc W1 r (0, 1) * X (0, 1) (1, 0) * W1 r (1, 0)
            = (W1 r (1, 0) * W1 r (0, 1)) * X (0, 1) (1, 0) := by ring
          _ = 0 := by rw [h10_01, zero_mul]
      have hKill10 : W1 r (1, 0) * X (1, 0) (0, 1) * W1 r (0, 1) = 0 := by
        calc W1 r (1, 0) * X (1, 0) (0, 1) * W1 r (0, 1)
            = (W1 r (1, 0) * W1 r (0, 1)) * X (1, 0) (0, 1) := by ring
          _ = 0 := by rw [h10_01, zero_mul]
      linear_combination 2 * hKill01 + 2 * hKill10 + 2 * W1 r (0, 0) * W1 r (1, 1) * hTrH
    rw [hW1, hW3, mul_zero, mul_zero, add_zero]

/-- **EXACT PURE-`ℚ(i)` `QuantumContext (Fin 2)` COUNTERMODEL `M_BELL_NPT_INF_CELL1_Q`:**
Carries ALL 10 fields of `QuantumContext (Fin 2)` simultaneously with full infinite unitary group
`Cell1BellGroup ⊇ ⟨T, D⟩`! -/
def c1CounterContext : QuantumContext (Fin 2) where
  ω := c1CounterOmegaDensity
  hSep := c1CounterOmega_sep
  LA := c1CounterL
  LB := c1CounterL
  hLA_unit := fun c => by fin_cases c <;> simp [c1CounterL, pauliX_unit, pauliY_unit]
  hLB_unit := fun c => by fin_cases c <;> simp [c1CounterL, pauliX_unit, pauliY_unit]
  hLA_sim := ⟨phaseS, phaseS_unit.1, phaseS_unit.2, by
    simpa [c1CounterL] using pauliY_eq_conj_pauliX⟩
  hLB_sim := ⟨phaseS, phaseS_unit.1, phaseS_unit.2, by
    simpa [c1CounterL] using pauliY_eq_conj_pauliX⟩
  hTO_not_prop := ⟨by simpa [c1CounterL] using pauliX_not_prop_pauliY,
                   by simpa [c1CounterL] using pauliX_not_prop_pauliY⟩
  hTO_not_same_ray_A := c1Counter_hTO_not_same_ray_A
  hTO_not_same_ray_B := c1Counter_hTO_not_same_ray_B
  G := Cell1BellGroup
  hG_unit := Cell1BellGroup_unit
  hG_one := Cell1BellGroup_one
  hG_mul := Cell1BellGroup_mul
  hG_adj := Cell1BellGroup_adj
  hD_mem := c1CounterD_mem
  T := c1CounterT
  hT_mem := c1CounterT_mem
  hAnn := c1Counter_hAnn

end CountermodelDatum

/-! ## Section 2: Main Lean-Proved Information-Obstruction No-Go Theorem (`negativity = 17 / 80`) -/

section CountermodelNoGoTheorem

private lemma c1Counter_reached_comparison :
    reachedOrderReflection c1CounterContext * (c1CounterContext.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
      ((1 : Matter) * c1CounterContext.ω.matrix) ⊗ₖ Matrix.diagonal c1CounterF := by
  have hOp : reachedOrderReflection c1CounterContext = (1 : Matter) ⊗ₖ c1CounterFbus := by
    change c1CounterTᴴ * outputOrderSign (Prod.fst : Label (Fin 2) → Qubit) * c1CounterT =
      (1 : Matter) ⊗ₖ c1CounterFbus
    have hZ : outputOrderSign (Prod.fst : Label (Fin 2) → Qubit) = (1 : Matter) ⊗ₖ c1CounterZord := by
      ext ⟨p1, r1⟩ ⟨p2, r2⟩
      by_cases hp : p1 = p2 <;> by_cases hr : r1 = r2 <;>
        simp [outputOrderSign, c1CounterZord, Matrix.kroneckerMap_apply, hp, hr]
    rw [hZ]
    have hMid : ((1 : Matter) ⊗ₖ c1CounterZord) = bellBlockGate c1CounterZord c1CounterZord 1 1 := by
      unfold bellBlockGate
      have hFZF : c1CounterFbus * c1CounterZord * c1CounterFbus = c1CounterZord := by
        ext ⟨q1, b1⟩ ⟨q2, b2⟩
        fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
          simp [c1CounterFbus, c1CounterF, c1CounterZord, Matrix.mul_apply,
            Fintype.sum_prod_type, Fin.sum_univ_two]
      rw [hFZF, one_smul]
      have hDist : ∀ A B : Matter, A ⊗ₖ c1CounterZord + B ⊗ₖ c1CounterZord = (A + B) ⊗ₖ c1CounterZord := by
        intro A B; ext ⟨p1, r1⟩ ⟨p2, r2⟩; simp [Matrix.kroneckerMap_apply, add_mul]
      rw [hDist, hDist, hDist, bellProj_sum]
    have hT1Z : c1CounterT1ᴴ * c1CounterZord * c1CounterT1 = c1CounterFbus := by
      ext ⟨q1, b1⟩ ⟨q2, b2⟩
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      · simp [c1CounterT1, c1CounterZord, c1CounterFbus, c1CounterF, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, map_div₀, map_ofNat]; try norm_num
    have hT3Z : c1CounterT3ᴴ * c1CounterZord * c1CounterT3 = c1CounterFbus := by
      ext ⟨q1, b1⟩ ⟨q2, b2⟩
      fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
        simp [c1CounterT3, c1CounterZord, c1CounterFbus, c1CounterF, Matrix.mul_apply]
    rw [hMid, c1CounterT, bellBlockGate_conjTranspose, bellBlockGate_mul, bellBlockGate_mul,
      hT1Z, hT3Z]
    have hF3 : c1CounterFbus * c1CounterFbus * c1CounterFbus = c1CounterFbus := by
      rw [c1CounterFbus_sq, Matrix.one_mul]
    have hII : star Complex.I * 1 * Complex.I = (1 : ℂ) := by simp
    rw [star_one, one_mul, one_mul, hII]
    unfold bellBlockGate
    simp only [hF3, one_smul]
    have hDist : ∀ A B : Matter, A ⊗ₖ c1CounterFbus + B ⊗ₖ c1CounterFbus = (A + B) ⊗ₖ c1CounterFbus := by
      intro A B; ext ⟨p1, r1⟩ ⟨p2, r2⟩; simp [Matrix.kroneckerMap_apply, add_mul]
    rw [hDist, hDist, hDist, bellProj_sum]
  rw [hOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rfl

-- Exact rational diagonalization of `PT(c1CounterTerminal)` giving `negativity = 17 / 80`!
private def ptEigVals : Path → ℝ :=
  fun p => if p = (0, 0) then 33 / 80 else if p = (1, 1) then -17 / 80 else 2 / 5

private def ptDiagS : Matter :=
  let u : ℂ := 7 / 25 - (24 / 25 : ℂ) * Complex.I
  fun p q =>
    if p = (0, 0) ∧ q = (0, 0) then 1
    else if p = (0, 0) ∧ q = (1, 1) then 1
    else if p = (0, 1) ∧ q = (0, 1) then 1
    else if p = (1, 0) ∧ q = (1, 0) then 1
    else if p = (1, 1) ∧ q = (0, 0) then u
    else if p = (1, 1) ∧ q = (1, 1) then -u
    else 0

private def ptDiagSInv : Matter :=
  let ubar : ℂ := 7 / 25 + (24 / 25 : ℂ) * Complex.I
  fun p q =>
    if p = (0, 0) ∧ q = (0, 0) then 1 / 2
    else if p = (0, 0) ∧ q = (1, 1) then ubar / 2
    else if p = (0, 1) ∧ q = (0, 1) then 1
    else if p = (1, 0) ∧ q = (1, 0) then 1
    else if p = (1, 1) ∧ q = (0, 0) then 1 / 2
    else if p = (1, 1) ∧ q = (1, 1) then -ubar / 2
    else 0

private lemma ptDiagS_mul_inv : ptDiagSInv * ptDiagS = 1 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
  · simp [ptDiagS, ptDiagSInv, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    try ring_nf; try norm_num

private lemma ptTerminal_eq_conj_diag :
    Classification.partialTranspose c1CounterTerminal =
      ptDiagS * Matrix.diagonal (fun p => (ptEigVals p : ℂ)) * ptDiagSInv := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
  · simp [Classification.partialTranspose, c1CounterTerminal, bellProj, bellE23, bellE32,
      pauliX, pauliY, pauliZ, ptDiagS, ptDiagSInv, ptEigVals, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
    try ring_nf; try norm_num

private lemma ptTerminal_isHermitian :
    (Classification.partialTranspose c1CounterTerminal).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
  · simp [Classification.partialTranspose, c1CounterTerminal, bellProj, bellE23, bellE32,
      pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply]
    try ring

private lemma ptTerminal_trace_one :
    Matrix.trace (Classification.partialTranspose c1CounterTerminal) = 1 := by
  simp [Classification.partialTranspose, c1CounterTerminal, bellProj, bellE23, bellE32,
    pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
  ring

private lemma ptTerminal_negativity :
    negativity (Classification.partialTranspose c1CounterTerminal) = 17 / 80 := by
  have hChar : (Classification.partialTranspose c1CounterTerminal).charpoly =
      ∏ i : Path, (Polynomial.X - Polynomial.C (ptEigVals i : ℂ)) := by
    rw [ptTerminal_eq_conj_diag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      ptDiagS_mul_inv, Matrix.one_mul, Matrix.charpoly_diagonal]
  rw [negativity_of_charpoly _ ptTerminal_isHermitian ptTerminal_trace_one ptEigVals hChar]
  simp [ptEigVals, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

private lemma ptTerminal_not_posSemidef :
    ¬ (Classification.partialTranspose c1CounterTerminal).PosSemidef := by
  intro hPos
  let v : Path → ℂ := fun p => if p = (0, 0) then 1 else if p = (1, 1) then Complex.I else 0
  have hGe := (Complex.nonneg_iff.mp (hPos.dotProduct_mulVec_nonneg v)).1
  have hVal : (star v ⬝ᵥ (Classification.partialTranspose c1CounterTerminal *ᵥ v)).re = -2 / 5 := by
    have hC : star v ⬝ᵥ (Classification.partialTranspose c1CounterTerminal *ᵥ v) = -2 / 5 := by
      simp [v, dotProduct, Matrix.mulVec, Classification.partialTranspose, c1CounterTerminal,
        bellProj, bellE23, bellE32, pauliX, pauliY, pauliZ, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
      ring_nf; norm_num
    rw [hC]; norm_num
  linarith

/-- **EXACT TERMINAL MATTER ON `M_BELL_NPT_INF_CELL1_Q` (INDEPENDENT OF MEDIATOR DENSITY `ρ`!):** -/
theorem c1_countermodel_terminalMatter_eq (ρ : Density (Qubit × Fin 2)) :
    terminalMatter c1CounterContext ρ.matrix = c1CounterTerminal := by
  change partialTraceRight (c1CounterT * (c1CounterOmega ⊗ₖ ρ.matrix) * c1CounterTᴴ) = c1CounterTerminal
  rw [c1CounterT, c1Counter_partialTraceRight_eq c1CounterT1 c1CounterT3 1 Complex.I
    c1CounterT1_props.1 c1CounterT3_props.1 (Or.inl rfl) (by simp) ρ.matrix,
    ρ.trace_one, one_smul]
  simp only [c1CounterTerminal, Complex.star_def, Complex.conj_I]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **EXACT INFORMATION-OBSTRUCTION NO-GO THEOREM ON ABSTRACT `⟨T, D⟩` FOR `IGGI_A_C1_SCALAR_K_FULL_RANK`:**
There exists an explicit pure-`ℚ(i)` `QuantumContext (Fin 2)` (`c1CounterContext`, carrying the full
infinite unitary group `Cell1BellGroup ⊇ ⟨T, D⟩` and all 10 `QuantumContext` fields simultaneously!)
satisfying:
1. Strict-B2 native shadow kernel with `H = E_{(0,0),(1,1)} + E_{(1,1),(0,0)}` (`rank = 5 = 2|B|+1`),
2. Exact Cell-1 reached comparison (`Ktilde = 1`, `ε = 1`, `f = (1, -1, -1, 1)`),
3. `IGGIACell_C1_SCALAR_K_FULL_RANK ctx 1` (scalar `K` AND invertible full-rank-4 `ω`), AND
4. For EVERY mediator density `ρ : Density (Qubit × Fin 2)`,
   - `negativity (Classification.partialTranspose (terminalMatter ctx ρ.matrix)) = 17 / 80`,
   - `thresholdCompatible .pos (negativity (Classification.partialTranspose (terminalMatter ctx ρ.matrix))) (1 / 100) (1 / 1000)` (`11/1000 < 17/80`!),
   - `¬ (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef`.

**Consequence:** NO proof whose hypotheses factor through `(QuantumContext B, Strict B2, IGGI_A_C1_SCALAR_K_FULL_RANK, G = ⟨T, D⟩)`
can EVER prove `False`, `IsPPT`, or `¬ thresholdCompatible .pos (negativity ...) (1/100) (1/1000)`.
Closing `IGGI_A_C1_SCALAR_K_FULL_RANK` REQUIRES using the literal local-letter structure
`T = localCircuit wordLetters` and/or `D = localCircuit temporalLetters` already exposed by
`SixBirdsQGGR.Verdict.iggi_a_3cell_partition`. -/
theorem iggi_a_c1_abstract_TD_group_npt_countermodel :
    ∃ (ctx : QuantumContext (Fin 2)) (H : BusMat (Fin 2)) (f : Label (Fin 2) → ℂ),
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b : Fin 2, f (0, b) = -f (1, b)) ∧
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin 2))) =
        ((1 : Matter) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      IGGIACell_C1_SCALAR_K_FULL_RANK ctx (1 : Matter) ∧
      (∀ ρ : Density (Qubit × Fin 2),
        negativity (Classification.partialTranspose (terminalMatter ctx ρ.matrix)) = 17 / 80 ∧
        thresholdCompatible .pos
          (negativity (Classification.partialTranspose (terminalMatter ctx ρ.matrix)))
          (1 / 100) (1 / 1000) ∧
        ¬ (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef) := by
  refine ⟨c1CounterContext, c1CounterH, c1CounterF, ?_, ?_, ?_,
    c1Counter_exact_ker_iff, ?_, ?_, c1Counter_reached_comparison, ?_, ?_⟩
  · rw [Matrix.IsHermitian]
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;> simp [c1CounterH]
  · intro ⟨q, b⟩; fin_cases q <;> fin_cases b <;> simp [c1CounterH]
  · intro h0
    have h03 := congrFun (congrFun h0 (0, 0)) (1, 1)
    simp [c1CounterH] at h03
  · intro ⟨q, b⟩; fin_cases q <;> fin_cases b <;> simp [c1CounterF]
  · intro b; fin_cases b <;> simp [c1CounterF]
  · exact ⟨⟨1, Or.inl rfl, by simp⟩, ⟨c1CounterOmegaInv, c1CounterOmega_mul_inv⟩⟩
  · intro ρ
    rw [c1_countermodel_terminalMatter_eq ρ, ptTerminal_negativity]
    exact ⟨rfl, by simp [thresholdCompatible]; norm_num, ptTerminal_not_posSemidef⟩

end CountermodelNoGoTheorem

/-! ## Section 3: Constructive Local-Letter Pivot Laws (Breaking the Bell-Diagonal Obstruction) -/

section LocalLetterPivotLaws

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The `(b₁, b₂)` Alice `2 × 2` slice of a `4 × 4` matter matrix `ω`. -/
def aliceSlice (ω : Matter) (b₁ b₂ : Qubit) : CMatrix Qubit Qubit :=
  fun a₁ a₂ => ω (a₁, b₁) (a₂, b₂)

/-- The `(r, c)` Alice `2 × 2` block of a `.siteA` unitary `U : CMatrix (Qubit × Label B) (Qubit × Label B)`. -/
def siteABlock (U : CMatrix (Qubit × Label B) (Qubit × Label B)) (r c : Label B) :
    CMatrix Qubit Qubit :=
  fun a₁ a₂ => U (a₁, r) (a₂, c)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma matterBlock_siteA_eq (U : CMatrix (Qubit × Label B) (Qubit × Label B))
    (r c : Label B) :
    matterBlock (LocalLetter.siteA U).toMatrix r c = siteABlock U r c ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [matterBlock, LocalLetter.toMatrix, localLiftA, agLayout, siteABlock,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- **UNIVERSAL ALL-`|B|` `.siteA` SLICE ANNIHILATION LAW:**
Whenever a local `.siteA U` letter lies in `ctx.G` (as guaranteed for every `.siteA` primitive of
`m.core.word` and `m.temporalWord` via `quantum_signed_word_annihilation`), EVERY Alice slice
`aliceSlice ctx.ω.matrix b₁ b₂` (`b₁, b₂ : Qubit`) is annihilated by `U` across every kernel
matrix unit `E_{a, b} ∈ InQuantumShadowKernel`! -/
theorem c1_local_siteA_slice_annihilation
    (ctx : QuantumContext B)
    (U : CMatrix (Qubit × Label B) (Qubit × Label B))
    (hU : (LocalLetter.siteA U).toMatrix ∈ ctx.G)
    {a b : Label B}
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single a b (1 : ℂ)))
    (b₁ b₂ : Qubit) :
    (∑ r : Label B, siteABlock U r a * aliceSlice ctx.ω.matrix b₁ b₂ * (siteABlock U r b)ᴴ) = 0 := by
  have hMat := ctx_hAnn_single_busPartialTrace_eq_zero ctx hU hX
  ext a₁ a₂
  have hEntry := congrFun (congrFun hMat (a₁, b₁)) (a₂, b₂)
  simp only [Matrix.zero_apply, Matrix.sum_apply, matterBlock_siteA_eq,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at hEntry
  rw [Matrix.sum_apply, Matrix.zero_apply, ← hEntry]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, aliceSlice,
    Fintype.sum_prod_type]
  symm
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single b₂]
  · simp only [ite_true, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ b₁)).elim
  · intro x _ hx; simp [hx]
  · intro h; exact (h (Finset.mem_univ b₂)).elim

/-- **UNIVERSAL ALL-`|B|` `r_op = 4` `.siteA` ENTRYWISE BUS-COLUMN ORTHOGONALITY:**
Whenever the 4 Alice slices of `ctx.ω` span `M_2(ℂ)` (`r_op = 4`, as holds on
`M_BELL_NPT_INF_CELL1_Q`!), EVERY `.siteA U` letter in `ctx.G` satisfies exact entrywise
bus-column orthogonality `∑ r, siteABlock U r a s p * star (siteABlock U r b t q) = 0` for ALL
`s, p, t, q : Qubit` and ALL `E_{a, b} ∈ InQuantumShadowKernel` (hence all `a ∈ S_act, b ∈ S_inact`
and all `b₁ ≠ b₂ ∈ S_inact` inside Cell 1!). -/
theorem c1_local_siteA_rank4_entry_orthogonality
    (ctx : QuantumContext B)
    (hSpan : ∀ M : CMatrix Qubit Qubit,
      ∃ c : Qubit → Qubit → ℂ, M = ∑ b₁ : Qubit, ∑ b₂ : Qubit, c b₁ b₂ • aliceSlice ctx.ω.matrix b₁ b₂)
    (U : CMatrix (Qubit × Label B) (Qubit × Label B))
    (hU : (LocalLetter.siteA U).toMatrix ∈ ctx.G)
    {a b : Label B}
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single a b (1 : ℂ)))
    (s p t q : Qubit) :
    (∑ r : Label B, siteABlock U r a s p * star (siteABlock U r b t q)) = 0 := by
  obtain ⟨c, hc⟩ := hSpan (Matrix.single p q (1 : ℂ))
  have hM : (∑ r : Label B, siteABlock U r a * Matrix.single p q (1 : ℂ) * (siteABlock U r b)ᴴ) = 0 := by
    rw [hc]
    have hDist : (∑ r : Label B, siteABlock U r a *
        (∑ b₁ : Qubit, ∑ b₂ : Qubit, c b₁ b₂ • aliceSlice ctx.ω.matrix b₁ b₂) *
        (siteABlock U r b)ᴴ) =
        ∑ b₁ : Qubit, ∑ b₂ : Qubit, c b₁ b₂ •
          (∑ r : Label B, siteABlock U r a * aliceSlice ctx.ω.matrix b₁ b₂ * (siteABlock U r b)ᴴ) := by
      simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
    rw [hDist]
    refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
    rw [c1_local_siteA_slice_annihilation ctx U hU hX b₁ b₂, smul_zero]
  have hEntry := congrFun (congrFun hM s) t
  simp only [Matrix.sum_apply, Matrix.zero_apply] at hEntry
  rw [← hEntry]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro k _ hkp; simp [Ne.symm hkp]
    · intro h; exact (h (Finset.mem_univ p)).elim
  · intro k _ hkq
    rw [Finset.sum_eq_zero]
    · simp
    · intro j _; simp [Ne.symm hkq]
  · intro h; exact (h (Finset.mem_univ q)).elim

/-- **LOCAL CLOCK `D_A` IMMEDIATELY KILLS `M_BELL_NPT_INF_CELL1_Q`:**
Adding the individual `.siteA` Alice clock `c1CounterDA` to `c1CounterContext` breaks `hAnn` on
`c1CounterT * c1CounterDA` at row `(0, 0)` on the kernel element
`X := E_{(0,0),(1,1)} - E_{(1,1),(0,0)} ∈ InQuantumShadowKernel c1CounterOmega c1CounterT`,
yielding exact nonzero population readout `-72 * I / 125 ≠ 0`! -/
theorem c1_countermodel_killed_by_local_clock_DA :
    let X : BusMat (Fin 2) :=
      Matrix.single (0, (0 : Fin 2)) (1, (1 : Fin 2)) (1 : ℂ) -
      Matrix.single (1, (1 : Fin 2)) (0, (0 : Fin 2)) (1 : ℂ)
    InQuantumShadowKernel c1CounterOmega c1CounterT X ∧
    Matrix.trace (compressedEffect c1CounterOmega (c1CounterT * c1CounterDA) (0, 0) * X) =
      (-72 * Complex.I / 125 : ℂ) ∧
    Matrix.trace (compressedEffect c1CounterOmega (c1CounterT * c1CounterDA) (0, 0) * X) ≠ 0 := by
  intro X
  have hKer : InQuantumShadowKernel c1CounterOmega c1CounterT X := by
    rw [c1Counter_exact_ker_iff]
    refine ⟨fun ⟨q, b⟩ => ?_, ?_⟩
    · fin_cases q <;> fin_cases b <;> simp [X]
    · simp only [c1CounterH, X, Matrix.mul_sub, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add,
        trace_mul_single_eq]
      simp
  have hVal : Matrix.trace (compressedEffect c1CounterOmega (c1CounterT * c1CounterDA) (0, 0) * X) =
      (-72 * Complex.I / 125 : ℂ) := by
    rw [compressedEffect_trace_eq_diag_sum]
    -- Direct finite pure-`ℚ(i)` computation via `matterBlock` on `X = E_{00,11} - E_{11,00}`:
    have hSub : compressedEffect c1CounterOmega (c1CounterT * c1CounterDA) (0, 0) (1, 1) (0, 0) -
        compressedEffect c1CounterOmega (c1CounterT * c1CounterDA) (0, 0) (0, 0) (1, 1) =
        ∑ q : Path, ((c1CounterT * c1CounterDA) * (c1CounterOmega ⊗ₖ X) *
          (c1CounterT * c1CounterDA)ᴴ) (q, (0, 0)) (q, (0, 0)) := by
      rw [← compressedEffect_trace_eq_diag_sum]
      simp only [X, Matrix.mul_sub, Matrix.trace_sub, trace_mul_single_eq]
    rw [← hSub, compressedEffect_entry_eq_trace_matterBlock,
      compressedEffect_entry_eq_trace_matterBlock]
    have hBlk : ∀ c : Label (Fin 2),
        matterBlock (c1CounterT * c1CounterDA) (0, 0) c =
          matterBlock c1CounterT (0, 0) c *
            ((if c.1 = 0 then pauliX else pauliY) ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
      intro c
      rw [matterBlock_mul_eq, Finset.sum_eq_single c]
      · congr 1
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        rcases c with ⟨q, s⟩
        fin_cases q <;> fin_cases s <;> fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
          simp [matterBlock, c1CounterDA, orderProj, pauliX, pauliY, Matrix.kroneckerMap_apply]
      · intro t _ htc
        have hZ : matterBlock c1CounterDA t c = 0 := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          simp [matterBlock, c1CounterDA, orderProj, Matrix.kroneckerMap_apply, htc]
        rw [hZ, Matrix.mul_zero]
      · intro h; exact (h (Finset.mem_univ c)).elim
    rw [hBlk (0, 0), hBlk (1, 1)]
    have hT00 : matterBlock c1CounterT (0, 0) (0, 0) =
        (3 / 5 : ℂ) • bellProj 0 + (3 / 5 : ℂ) • bellProj 1 +
        bellProj 2 + Complex.I • bellProj 3 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      · simp [matterBlock, c1CounterT, bellBlockGate, bellProj, c1CounterT1, c1CounterT3,
          c1CounterFbus, c1CounterF, pauliX, pauliY, pauliZ, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
        try ring
    have hT03 : matterBlock c1CounterT (0, 0) (1, 1) =
        (4 / 5 : ℂ) • bellProj 0 + (4 / 5 : ℂ) • bellProj 1 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      · simp [matterBlock, c1CounterT, bellBlockGate, bellProj, c1CounterT1, c1CounterT3,
          c1CounterFbus, c1CounterF, pauliX, pauliY, pauliZ, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
        try norm_num
    rw [hT00, hT03]
    simp [c1CounterOmega, bellProj, bellE23, bellE32, pauliX, pauliY, pauliZ,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply]
    ring_nf
  refine ⟨hKer, hVal, ?_⟩
  rw [hVal]
  intro h0
  have hIm := congrArg Complex.im h0
  simp at hIm

end LocalLetterPivotLaws

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIACell1Finish
