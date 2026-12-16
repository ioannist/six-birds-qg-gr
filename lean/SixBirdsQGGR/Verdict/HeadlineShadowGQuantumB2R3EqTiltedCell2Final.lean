import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell2Finish

/-!
# `V2.V.ROWS.Q.3.EQ_TILTED` — Complete `C2_REGIME2_V2` Whole-Cell Closure (`2 → 1` Open Cells)

Strictly additive NEW repo module importing `HeadlineShadowGQuantumB2R3EqTiltedCell2Finish`
(ZERO edits to any frozen module; ZERO `/scratch/` imports; ZERO `open private` dependencies!).

## Architecture (Independently Audited V11 Blueprint)
- **Section 0:** Core PUBLIC-API helpers, basis-independent `EquatorialTiltedMatchingContext`
  algebra (ZERO `[ρ_B, N_B] = 0` assumption: explicit 2×2 `ρ_B`-eigenbasis unitary `U_B`,
  `|c₁| ≠ |c₂|`, basis-independent sum-of-squares `K₀ K₀ᴴ = K₁ K₁ᴴ → b = 0`, Bob-slice rank
  `{0, 2}` vs `≤ 1` on `S_B ≅ sl₂(ℂ)`), and local PUBLIC contrast derivation
  (`c2_terminal_population_contrast`, `c2_cross_order_terminal_contradiction`).
- **Section 1:** Callback 1 (`hC2_Edge1_C0_NonPure`) — Open Lemmas 1A, 1B, 1C (`c2_edge1_c0_close`).
- **Section 2:** `siteB` Classification — Open Lemma 2A-0 (`c2_localB_orbit_and_projector_mixing_classification`).
- **Section 3:** Cross-Order Alice Inactivity & Coordinate-Monomiality — Open Lemmas 2A-1, 2A-2, 2A.
- **Section 4:** Callback 2 Branch II (`h.edgeCount = 1`, cross-order) — Open Lemma 2C.
- **Section 5:** Callback 2 Branch I (`2 ≤ h.edgeCount` or same-order `h.edgeCount = 1`) — Open Lemma 2B.
- **Section 6:** Top-level exports `SixBirdsQGGR.Verdict.eq_tilted_cell2_close` and
  `SixBirdsQGGR.Verdict.eq_tilted_v2_1cell_remaining` (`2 → 1` open cells on
  `EQ_TILTED_EDGE_REGIME_4CELL_V2`, zero unpaid callbacks).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell2Final

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3Le2Close
open HeadlineShadowGQuantumB2R3Le2Master HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose
open HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeFinish
open HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
open HeadlineShadowGQuantumB2R3EqTiltedFinitePartition
open HeadlineShadowGQuantumB2R3EqTiltedCell1Close
open HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open HeadlineShadowGQuantumB2R3EqTiltedCell4Finish
open HeadlineShadowGQuantumB2R3EqTiltedCell4BClose
open HeadlineShadowGQuantumB2R3EqTiltedCell4BFinish
open HeadlineShadowGQuantumB2R3EqTiltedCell2Close
open HeadlineShadowGQuantumB2R3EqTiltedCell2Finish
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ## Section 0: Core PUBLIC-API Helpers & Basis-Independent Slice/Gram/Rank Algebra -/

section Section0Core

abbrev QMat := CMatrix Qubit Qubit
abbrev Matter := CMatrix Path Path
abbrev Bus (B : Type) := Qubit × B
abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
abbrev Gate (M : Type) := CMatrix (Path × M) (Path × M)

lemma q_eq (a : Qubit) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma q_ne_of_eq_other {c0 c1 a : Qubit} (hc01 : c0 ≠ c1) (ha : a ≠ c1) : a = c0 := by
  fin_cases c0 <;> fin_cases c1 <;> fin_cases a <;>
    first | rfl | exact (hc01 rfl).elim | exact (ha rfl).elim

lemma pauliZ_sq : (pauliZ : QMat) * pauliZ = 1 := by
  ext a b
  rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl <;>
    simp [Matrix.mul_apply, pauliZ, Fin.sum_univ_two]

lemma pauliZ_herm : (pauliZ : QMat)ᴴ = pauliZ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]

lemma pauliZ_trace : (pauliZ : QMat).trace = 0 := by
  simp [Matrix.trace, Matrix.diag_apply, pauliZ, Fin.sum_univ_two]

def sBlock {B : Type} (M : SiteGate B) (u v : Bus B) : QMat :=
  fun a b => M (a, u) (b, v)

def mMat {B : Type} [Fintype B] [DecidableEq B] (g : SiteGate B) (O : QMat) : SiteGate B :=
  gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g

def sSupp {B : Type} [DecidableEq B] (S : Finset (Bus B)) : SiteGate B :=
  (1 : QMat) ⊗ₖ mediatorSupportProj S

/-- Exact bus-coordinate monomiality of a site gate `g : SiteGate B` (distinct from
`HasDiagonalMediatorOrbit`, which allows bus-only unitaries `V ⊗ Q`!). -/
def IsBusMonomial {B : Type} [Fintype B] [DecidableEq B] (g : SiteGate B) : Prop :=
  ∃ (σ : Bus B ≃ Bus B) (U : Bus B → QMat),
    (∀ i, (U i)ᴴ * U i = 1) ∧
    ∀ (a : Qubit) (m : Bus B) (b : Qubit) (i : Bus B),
      g (a, m) (b, i) = if m = σ i then U i a b else 0

/-- Exact bus-coordinate monomiality of `g` restricted to the 2-vertex set `{u, v}`. -/
def IsBusMonomialOn {B : Type} [Fintype B] [DecidableEq B] (g : SiteGate B) (u v : Bus B) : Prop :=
  ∀ w : Bus B, w = u ∨ w = v →
    ∃ w' : Bus B, (w' = u ∨ w' = v) ∧
      g * sSupp ({w} : Finset (Bus B)) * gᴴ = sSupp ({w'} : Finset (Bus B))

lemma mMat_mul {B : Type} [Fintype B] [DecidableEq B]
    (g : SiteGate B) (hgU : gᴴ * g = 1) (O₁ O₂ : QMat) :
    mMat g (O₁ * O₂) = mMat g O₁ * mMat g O₂ := by
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgU
  calc mMat g (O₁ * O₂)
      = gᴴ * ((O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * g := by
          simp only [mMat, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * gᴴ) *
          (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g := by
          rw [hgR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = mMat g O₁ * mMat g O₂ := by simp only [mMat, Matrix.mul_assoc]

lemma mMat_conjTranspose {B : Type} [Fintype B] [DecidableEq B]
    (g : SiteGate B) (O : QMat) :
    (mMat g O)ᴴ = mMat g Oᴴ := by
  simp only [mMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]

lemma localLiftA_unitary_left' {B : Type} [Fintype B] [DecidableEq B]
    (g : SiteGate B) (h : (localLiftA g)ᴴ * localLiftA g = 1) : gᴴ * g = 1 := by
  ext ⟨a, m⟩ ⟨b, n⟩
  have hL : localLiftA (gᴴ * g) = 1 := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_mul,
        ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact h
  have he := congrFun (congrFun hL ((a, 0), m)) ((b, 0), n)
  simpa [localLiftA, Matrix.one_apply] using he

lemma localLiftB_unitary_left' {B : Type} [Fintype B] [DecidableEq B]
    (g : SiteGate B) (h : (localLiftB g)ᴴ * localLiftB g = 1) : gᴴ * g = 1 := by
  ext ⟨a, m⟩ ⟨b, n⟩
  have hL : localLiftB (gᴴ * g) = 1 := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_mul,
        ← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact h
  have he := congrFun (congrFun hL ((0, a), m)) ((0, b), n)
  simpa [localLiftB, Matrix.one_apply] using he

lemma sliceA_annihilator_eq_smul_pauliZ (M : QMat)
    (hAnn : ∀ Y : QMat, Y 0 0 = Y 1 1 → (M * Y).trace = 0) :
    M = M 0 0 • pauliZ := by
  have h1 := hAnn 1 (by simp)
  have h01 := hAnn (Matrix.single 1 0 1) (by simp)
  have h10 := hAnn (Matrix.single 0 1 1) (by simp)
  simp only [Matrix.mul_one, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h1
  simp only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] at h01 h10
  ext a b
  rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl
  · simp [pauliZ]
  · simp [pauliZ, h01]
  · simp [pauliZ, h10]
  · simp [pauliZ]; linear_combination h1

lemma sliceB_annihilator_eq_smul_normal (lamB : ℝ) (M : QMat)
    (hAnn : ∀ Y : QMat, Y 0 0 + (lamB : ℂ) * Y 1 1 = 0 → (M * Y).trace = 0) :
    M = M 0 0 • Matrix.diagonal ![(1 : ℂ), (lamB : ℂ)] := by
  have h01 := hAnn (Matrix.single 1 0 1) (by simp)
  have h10 := hAnn (Matrix.single 0 1 1) (by simp)
  have hd := hAnn (Matrix.diagonal ![-(lamB : ℂ), 1]) (by simp)
  simp only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] at h01 h10
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_ite, mul_zero] at hd
  norm_num at hd
  ext a b
  rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl
  · simp
  · simp [h01]
  · simp [h10]
  · simp; linear_combination hd

/-! ### Basis-Independent `EquatorialTiltedMatchingContext` Algebra (V11 Suites 10A–10C) -/

section BasisIndependentSlice

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The 2×2 Bob block `ω_{a, b}` of `ctx.ω.matrix` in the Alice basis of `h.sliceA`. -/
def omBlk (ω : Matter) (a b : Qubit) : QMat :=
  fun b1 b2 => ω (a, b1) (b, b2)

/-- The Bob marginal `ρ_B = ω_{0,0} + ω_{1,1}` of `ω`. -/
def rhoBOf (ω : Matter) : QMat :=
  omBlk ω 0 0 + omBlk ω 1 1

lemma omBlk_00_eq_11 (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) :
    omBlk ctx.ω.matrix 0 0 = omBlk ctx.ω.matrix 1 1 := by
  ext b1 b2
  have hS : sliceA_r3 ctx.ω.matrix (Matrix.single b2 b1 (1 : ℂ)) ∈
      sliceSubspaceA_r3 ctx.ω.matrix := ⟨Matrix.single b2 b1 1, rfl⟩
  have hEq := (h.sliceA _).mp hS
  simp only [sliceA_r3, Matrix.single_apply, Fin.sum_univ_two] at hEq
  fin_cases b1 <;> fin_cases b2 <;> simpa [omBlk] using hEq

lemma omBlk_00_eq_half_rhoB (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) :
    omBlk ctx.ω.matrix 0 0 = (1 / 2 : ℂ) • rhoBOf ctx.ω.matrix ∧
    omBlk ctx.ω.matrix 1 1 = (1 / 2 : ℂ) • rhoBOf ctx.ω.matrix := by
  have hEq := omBlk_00_eq_11 ctx h
  constructor
  · ext b1 b2; simp only [rhoBOf, hEq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · ext b1 b2; simp only [rhoBOf, hEq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma omBlk_10_eq_conjTranspose_01 (ctx : QuantumContext B) :
    omBlk ctx.ω.matrix 1 0 = (omBlk ctx.ω.matrix 0 1)ᴴ := by
  have hH := ctx.ω.positive.isHermitian
  ext b1 b2
  have he := congrFun (congrFun hH.eq (1, b1)) (0, b2)
  simpa [omBlk, Matrix.conjTranspose_apply] using he.symm

lemma rhoBOf_isHermitian (ctx : QuantumContext B) :
    (rhoBOf ctx.ω.matrix).IsHermitian := by
  have hH := ctx.ω.positive.isHermitian
  ext b1 b2
  have h0 := congrFun (congrFun hH.eq (0, b1)) (0, b2)
  have h1 := congrFun (congrFun hH.eq (1, b1)) (1, b2)
  simp only [Matrix.conjTranspose_apply] at h0 h1 ⊢
  simp only [rhoBOf, omBlk, Matrix.add_apply, star_add, h0, h1]

lemma rhoBOf_trace_one (ctx : QuantumContext B) :
    (rhoBOf ctx.ω.matrix).trace = 1 := by
  have ht := ctx.ω.trace_one
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at ht ⊢
  simp only [rhoBOf, omBlk, Matrix.add_apply]
  linear_combination ht

private lemma swap_omega_apply (ctx : QuantumContext B) (b1 a1 b2 a2 : Qubit) :
    ctx.swap.ω.matrix (b1, a1) (b2, a2) = ctx.ω.matrix (a1, b1) (a2, b2) := rfl

lemma omBlk_mem_sliceB (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (a b : Qubit) :
    omBlk ctx.ω.matrix a b 0 0 + (h.lamB : ℂ) * omBlk ctx.ω.matrix a b 1 1 = 0 := by
  have hS : sliceA_r3 ctx.swap.ω.matrix (Matrix.single b a (1 : ℂ)) ∈
      sliceSubspaceA_r3 ctx.swap.ω.matrix := ⟨Matrix.single b a 1, rfl⟩
  have hEq := (h.sliceB _).mp hS
  have hIdent : sliceA_r3 ctx.swap.ω.matrix (Matrix.single b a (1 : ℂ)) = omBlk ctx.ω.matrix a b := by
    ext b1 b2
    simp only [sliceA_r3, omBlk, Matrix.single_apply, Fin.sum_univ_two, swap_omega_apply]
    fin_cases a <;> fin_cases b <;> simp
  rw [hIdent] at hEq
  exact hEq

lemma rhoBOf_mem_sliceB (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) :
    rhoBOf ctx.ω.matrix 0 0 + (h.lamB : ℂ) * rhoBOf ctx.ω.matrix 1 1 = 0 := by
  have h0 := omBlk_mem_sliceB ctx h 0 0
  have h1 := omBlk_mem_sliceB ctx h 1 1
  simp only [rhoBOf, Matrix.add_apply]
  linear_combination h0 + h1

/-- Linear independence of `{ρ_B, ω_{01}, ω_{10}}` directly from `h.sliceB` (`dim S_B = 3`). -/
lemma eq_tilted_omBlks_span_sliceB (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (Y : QMat)
    (hY : Y 0 0 + (h.lamB : ℂ) * Y 1 1 = 0) :
    ∃ α β γ : ℂ, Y = α • rhoBOf ctx.ω.matrix + β • omBlk ctx.ω.matrix 0 1 +
      γ • omBlk ctx.ω.matrix 1 0 := by
  obtain ⟨Z, hZ⟩ := (h.sliceB Y).mpr hY
  have hExpand : sliceA_r3 ctx.swap.ω.matrix Z =
      Z 0 0 • omBlk ctx.ω.matrix 0 0 + Z 1 1 • omBlk ctx.ω.matrix 1 1 +
      Z 1 0 • omBlk ctx.ω.matrix 0 1 + Z 0 1 • omBlk ctx.ω.matrix 1 0 := by
    ext b1 b2
    simp only [sliceA_r3, omBlk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, swap_omega_apply]
    ring
  have hZ' : sliceA_r3 ctx.swap.ω.matrix Z = Y := hZ
  rw [← hZ', hExpand, (omBlk_00_eq_half_rhoB ctx h).1, (omBlk_00_eq_half_rhoB ctx h).2]
  refine ⟨(Z 0 0 + Z 1 1) * (1 / 2), Z 1 0, Z 0 1, ?_⟩
  ext b1 b2
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The 3 generators `{ρ_B, ω_{01}, ω_{10}}` are `ℂ`-linearly independent (because they span
the 3-dimensional subspace `S_B = {Y : Y 0 0 + lamB * Y 1 1 = 0}`). -/
lemma eq_tilted_omBlks_linear_indep (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (α β γ : ℂ)
    (hZero : α • rhoBOf ctx.ω.matrix + β • omBlk ctx.ω.matrix 0 1 +
      γ • omBlk ctx.ω.matrix 1 0 = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  let B1 : QMat := Matrix.diagonal ![-(h.lamB : ℂ), 1]
  let B2 : QMat := Matrix.single 0 1 1
  let B3 : QMat := Matrix.single 1 0 1
  have hB1 : B1 0 0 + (h.lamB : ℂ) * B1 1 1 = 0 := by simp [B1]
  have hB2 : B2 0 0 + (h.lamB : ℂ) * B2 1 1 = 0 := by simp [B2]
  have hB3 : B3 0 0 + (h.lamB : ℂ) * B3 1 1 = 0 := by simp [B3]
  obtain ⟨a1, b1, c1, h1⟩ := eq_tilted_omBlks_span_sliceB ctx h B1 hB1
  obtain ⟨a2, b2, c2, h2⟩ := eq_tilted_omBlks_span_sliceB ctx h B2 hB2
  obtain ⟨a3, b3, c3, h3⟩ := eq_tilted_omBlks_span_sliceB ctx h B3 hB3
  let M3 : Matrix (Fin 3) (Fin 3) ℂ :=
    !![rhoBOf ctx.ω.matrix 1 1, omBlk ctx.ω.matrix 0 1 1 1, omBlk ctx.ω.matrix 1 0 1 1;
       rhoBOf ctx.ω.matrix 0 1, omBlk ctx.ω.matrix 0 1 0 1, omBlk ctx.ω.matrix 1 0 0 1;
       rhoBOf ctx.ω.matrix 1 0, omBlk ctx.ω.matrix 0 1 1 0, omBlk ctx.ω.matrix 1 0 1 0]
  let C3 : Matrix (Fin 3) (Fin 3) ℂ :=
    !![a1, a2, a3; b1, b2, b3; c1, c2, c3]
  have hMC : M3 * C3 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, M3, C3, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]
    · have := congrFun (congrFun h1 1) 1; simpa [B1, mul_comm] using this.symm
    · have := congrFun (congrFun h2 1) 1; simpa [B2, mul_comm] using this.symm
    · have := congrFun (congrFun h3 1) 1; simpa [B3, mul_comm] using this.symm
    · have := congrFun (congrFun h1 0) 1; simpa [B1, mul_comm] using this.symm
    · have := congrFun (congrFun h2 0) 1; simpa [B2, mul_comm] using this.symm
    · have := congrFun (congrFun h3 0) 1; simpa [B3, mul_comm] using this.symm
    · have := congrFun (congrFun h1 1) 0; simpa [B1, mul_comm] using this.symm
    · have := congrFun (congrFun h2 1) 0; simpa [B2, mul_comm] using this.symm
    · have := congrFun (congrFun h3 1) 0; simpa [B3, mul_comm] using this.symm
  have hCM : C3 * M3 = 1 := mul_eq_one_comm.mp hMC
  let v : Fin 3 → ℂ := ![α, β, γ]
  have hMv : M3.mulVec v = 0 := by
    ext i
    fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M3, v,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply]
    · have := congrFun (congrFun hZero 1) 1; simpa [mul_comm] using this
    · have := congrFun (congrFun hZero 0) 1; simpa [mul_comm] using this
    · have := congrFun (congrFun hZero 1) 0; simpa [mul_comm] using this
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (Fin 3) (Fin 3) ℂ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (C3 * M3).mulVec v := by rw [hCM]
      _ = C3.mulVec (M3.mulVec v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  exact ⟨congrFun hv0 0, congrFun hv0 1, congrFun hv0 2⟩

/-- Explicit 2×2 unitary eigenbasis of `ρ_B = rhoBOf ctx.ω.matrix`:
`U_Bᴴ * ρ_B * U_B = diag(p, 1 - p)` with `0 < p < 1/2` (ZERO `[ρ_B, N_B] = 0` assumption!). -/
theorem rhoBOf_diagonalize (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) :
    ∃ (U : QMat) (p : ℝ),
      Uᴴ * U = 1 ∧ 0 < p ∧ p < 1 / 2 ∧
      Uᴴ * rhoBOf ctx.ω.matrix * U = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] := by
  let ρ := rhoBOf ctx.ω.matrix
  have hHerm : ρ.IsHermitian := rhoBOf_isHermitian ctx
  have hTr : ρ.trace = 1 := rhoBOf_trace_one ctx
  have hSlice := rhoBOf_mem_sliceB ctx h
  -- `ρ` is PSD (sum of two principal 2×2 submatrices of PSD `ctx.ω.matrix`)
  have hPSD : ∀ v : Qubit → ℂ, 0 ≤ (star v ⬝ᵥ ρ.mulVec v).re := by
    intro v
    have h0 : 0 ≤ (star (fun p : Path => if p.1 = 0 then v p.2 else 0) ⬝ᵥ
        ctx.ω.matrix.mulVec (fun p : Path => if p.1 = 0 then v p.2 else 0)).re := by
      have := ctx.ω.positive.dotProduct_mulVec_nonneg (fun p : Path => if p.1 = 0 then v p.2 else 0)
      exact (Complex.nonneg_iff.mp this).1
    have h1 : 0 ≤ (star (fun p : Path => if p.1 = 1 then v p.2 else 0) ⬝ᵥ
        ctx.ω.matrix.mulVec (fun p : Path => if p.1 = 1 then v p.2 else 0)).re := by
      have := ctx.ω.positive.dotProduct_mulVec_nonneg (fun p : Path => if p.1 = 1 then v p.2 else 0)
      exact (Complex.nonneg_iff.mp this).1
    have hSum : star v ⬝ᵥ ρ.mulVec v =
        star (fun p : Path => if p.1 = 0 then v p.2 else 0) ⬝ᵥ
          ctx.ω.matrix.mulVec (fun p : Path => if p.1 = 0 then v p.2 else 0) +
        star (fun p : Path => if p.1 = 1 then v p.2 else 0) ⬝ᵥ
          ctx.ω.matrix.mulVec (fun p : Path => if p.1 = 1 then v p.2 else 0) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, ρ, rhoBOf, omBlk, Matrix.add_apply]
      norm_num; ring
    rw [hSum, Complex.add_re]
    linarith
  -- Real diagonal entries `a = ρ 0 0`, `1 - a = ρ 1 1`, off-diagonal `z = ρ 0 1`
  let a : ℝ := (ρ 0 0).re
  have ha_eq : ρ 0 0 = (a : ℂ) := by
    have he := congrFun (congrFun hHerm.eq 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at he
    have him : (ρ 0 0).im = 0 := by
      have := congrArg Complex.im he; simp at this; linarith
    exact Complex.ext rfl (by simp [him])
  have h11_eq : ρ 1 1 = ((1 - a : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hTr
    push_cast; linear_combination hTr - ha_eq
  let z : ℂ := ρ 0 1
  have h10_eq : ρ 1 0 = star z := by
    have he := congrFun (congrFun hHerm.eq 1) 0
    simpa [Matrix.conjTranspose_apply, z] using he.symm
  -- `ρ ≠ (1/2) • 1` because `1/2 + lamB * (1/2) = (1 + lamB)/2 > 0`
  have hNeHalf : a ≠ 1 / 2 ∨ z ≠ 0 := by
    by_contra hAll; push_neg at hAll
    rcases hAll with ⟨haHalf, _⟩
    have hZ : (1 / 2 : ℂ) + (h.lamB : ℂ) * (1 / 2 : ℂ) = 0 := by
      have h' : ρ 0 0 + (h.lamB : ℂ) * ρ 1 1 = 0 := hSlice
      rw [ha_eq, h11_eq, haHalf] at h'
      norm_num at h' ⊢; exact h'
    have hRe := congrArg Complex.re hZ
    simp at hRe; linarith [h.hloB]
  let δ : ℝ := a - 1 / 2
  let r : ℝ := Real.sqrt (δ ^ 2 + ‖z‖ ^ 2)
  have hr_pos : 0 < r := by
    apply Real.sqrt_pos.mpr
    rcases hNeHalf with haNe | hzNe
    · have hδ : δ ≠ 0 := sub_ne_zero.mpr haNe
      positivity
    · have hz : 0 < ‖z‖ := norm_pos_iff.mpr hzNe
      positivity
  have hr_sq : r ^ 2 = δ ^ 2 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  let p : ℝ := 1 / 2 - r
  have hp_lt : p < 1 / 2 := by dsimp [p]; linarith
  -- Construct unitary `U` explicitly
  have hU_exists : ∃ U : QMat, Uᴴ * U = 1 ∧
      Uᴴ * ρ * U = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] := by
    by_cases hz : z = 0
    · have hδ_ne : δ ≠ 0 := by
        rcases hNeHalf with haNe | hzNe
        · exact sub_ne_zero.mpr haNe
        · exact (hzNe hz).elim
      have hr_abs : r = |δ| := by
        dsimp [r]; rw [hz, norm_zero, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
      by_cases hδ_lt : δ < 0
      · refine ⟨1, by simp, ?_⟩
        have hr_eq : r = -δ := hr_abs.trans (abs_of_neg hδ_lt)
        ext i j
        rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl
        · simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ha_eq,
            Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
          exact_mod_cast (by dsimp [p, δ] at hr_eq ⊢; linarith : a = p)
        · simp [z, hz]
        · simp [h10_eq, hz]
        · simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, h11_eq,
            Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact_mod_cast (by dsimp [p, δ] at hr_eq ⊢; linarith : 1 - a = 1 - p)
      · push_neg at hδ_lt
        have hr_eq : r = δ := hr_abs.trans (abs_of_nonneg hδ_lt)
        refine ⟨pauliX, ?_, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, pauliX, Fin.sum_univ_two]
        · ext i j
          rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl
          · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliX, Fin.sum_univ_two,
              h11_eq, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
            norm_num
            exact_mod_cast (by dsimp [p, δ] at hr_eq ⊢; linarith : 1 - a = p)
          · simp [Matrix.mul_apply, pauliX, Fin.sum_univ_two, h10_eq, hz]
          · simp [Matrix.mul_apply, pauliX, Fin.sum_univ_two, z, hz]
          · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliX, Fin.sum_univ_two,
              ha_eq, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
            norm_num
            exact_mod_cast (by dsimp [p, δ] at hr_eq ⊢; linarith : a = 1 - p)
    · -- `z ≠ 0`: explicit closed-form unitary `U = !![c, s; -s * star e, c * star e]`
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hδ_lt_r : |δ| < r := by
        have h1 : δ ^ 2 < r ^ 2 := by rw [hr_sq]; nlinarith
        have h2 : Real.sqrt (δ ^ 2) < Real.sqrt (r ^ 2) := Real.sqrt_lt_sqrt (by positivity) h1
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr_pos.le] at h2
      have hrmδ : 0 ≤ r - δ := by linarith [(abs_lt.mp hδ_lt_r).2]
      have hrpδ : 0 ≤ r + δ := by linarith [(abs_lt.mp hδ_lt_r).1]
      let c : ℝ := Real.sqrt ((r - δ) / (2 * r))
      let s : ℝ := Real.sqrt ((r + δ) / (2 * r))
      let e : ℂ := z / (‖z‖ : ℂ)
      have hc_sq : c ^ 2 = (r - δ) / (2 * r) := Real.sq_sqrt (by positivity)
      have hs_sq : s ^ 2 = (r + δ) / (2 * r) := Real.sq_sqrt (by positivity)
      have hcs : 2 * r * (c * s) = ‖z‖ := by
        have h1 : (c * s) ^ 2 = (‖z‖ / (2 * r)) ^ 2 := by
          rw [mul_pow, hc_sq, hs_sq]
          have : (r - δ) * (r + δ) = ‖z‖ ^ 2 := by linarith [hr_sq]
          field_simp [hr_pos.ne']; linarith
        have h2 : c * s = ‖z‖ / (2 * r) := by
          have hnn1 : 0 ≤ c * s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hnn2 : 0 ≤ ‖z‖ / (2 * r) := by positivity
          nlinarith
        field_simp [hr_pos.ne'] at h2 ⊢; linarith
      have he_unit : e * star e = 1 := by
        dsimp [e]
        simp only [map_div₀, Complex.conj_ofReal]
        have hmul : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hnzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz.ne'
        field_simp [hnzC]
        simpa [sq] using hmul
      have hze : z * star e = (‖z‖ : ℂ) := by
        have hnzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz.ne'
        calc z * star e = ((‖z‖ : ℂ) * e) * star e := by
              dsimp [e]; rw [mul_div_cancel₀ _ hnzC]
          _ = (‖z‖ : ℂ) * (e * star e) := by ring
          _ = (‖z‖ : ℂ) := by rw [he_unit, mul_one]
      let U : QMat := !![(c : ℂ), (s : ℂ); -(s : ℂ) * star e, (c : ℂ) * star e]
      have hUU : Uᴴ * U = 1 := by
        have hc2s2 : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
          have : c ^ 2 + s ^ 2 = 1 := by rw [hc_sq, hs_sq]; field_simp [hr_pos.ne']; ring
          exact_mod_cast this
        have hSt1 : star (-(s : ℂ) * star e) = -(s : ℂ) * e := by
          rw [star_mul, star_neg, star_star, Complex.star_def, Complex.conj_ofReal, mul_comm]
        have hSt2 : star ((c : ℂ) * star e) = (c : ℂ) * e := by
          rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal, mul_comm]
        have hStc : star (c : ℂ) = (c : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
        have hSts : star (s : ℂ) = (s : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
        ext i j
        rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl
        · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.one_apply_eq, hSt1, hStc]
          linear_combination hc2s2 + (s : ℂ) ^ 2 * he_unit
        · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.one_apply_ne (show (0 : Qubit) ≠ 1 by decide), hSt1, hStc]
          linear_combination -(c : ℂ) * (s : ℂ) * he_unit
        · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.one_apply_ne (show (1 : Qubit) ≠ 0 by decide), hSt2, hSts]
          linear_combination -(c : ℂ) * (s : ℂ) * he_unit
        · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.one_apply_eq, hSt2, hSts]
          linear_combination hc2s2 + (c : ℂ) ^ 2 * he_unit
      -- Verify `ρ * U = U * diag(p, 1 - p)`
      have hρU : ρ * U = U * Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] := by
        have hnz_s : (‖z‖ : ℂ) * (s : ℂ) = ((r + δ : ℝ) : ℂ) * (c : ℂ) := by
          have : ‖z‖ * s = (r + δ) * c := by
            rw [← hcs]; calc 2 * r * (c * s) * s = 2 * r * c * s ^ 2 := by ring
              _ = 2 * r * c * ((r + δ) / (2 * r)) := by rw [hs_sq]
              _ = (r + δ) * c := by field_simp [hr_pos.ne']
          exact_mod_cast this
        have hnz_c : (‖z‖ : ℂ) * (c : ℂ) = ((r - δ : ℝ) : ℂ) * (s : ℂ) := by
          have : ‖z‖ * c = (r - δ) * s := by
            rw [← hcs]; calc 2 * r * (c * s) * c = 2 * r * s * c ^ 2 := by ring
              _ = 2 * r * s * ((r - δ) / (2 * r)) := by rw [hc_sq]
              _ = (r - δ) * s := by field_simp [hr_pos.ne']
          exact_mod_cast this
        have hsz_eq : star z = (‖z‖ : ℂ) * star e := by
          have hnzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz.ne'
          calc star z = star ((‖z‖ : ℂ) * e) := by dsimp [e]; rw [mul_div_cancel₀ _ hnzC]
            _ = (‖z‖ : ℂ) * star e := by
                rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
        ext i j
        rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl <;>
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, U, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            ha_eq, h11_eq, h10_eq, show ρ 0 1 = z from rfl]
        · simp only [↓reduceIte, show (1 : Qubit) ≠ 0 by decide, mul_zero, add_zero]
          push_cast [p, δ]
          have : z * (-(s : ℂ) * star e) = -((‖z‖ : ℂ) * (s : ℂ)) := by
            calc z * (-(s : ℂ) * star e) = -((z * star e) * (s : ℂ)) := by ring
              _ = -((‖z‖ : ℂ) * (s : ℂ)) := by rw [hze]
          rw [this, hnz_s]; push_cast [δ]; ring
        · simp only [show (0 : Qubit) ≠ 1 by decide, ↓reduceIte, mul_zero, zero_add]
          push_cast [p, δ]
          have : z * ((c : ℂ) * star e) = (‖z‖ : ℂ) * (c : ℂ) := by
            calc z * ((c : ℂ) * star e) = (z * star e) * (c : ℂ) := by ring
              _ = (‖z‖ : ℂ) * (c : ℂ) := by rw [hze]
          rw [this, hnz_c]; push_cast [δ]; ring
        · simp only [↓reduceIte, show (1 : Qubit) ≠ 0 by decide, mul_zero, add_zero]
          push_cast [p, δ]
          rw [hsz_eq]
          have : (‖z‖ : ℂ) * star e * (c : ℂ) = ((‖z‖ : ℂ) * (c : ℂ)) * star e := by ring
          rw [this, hnz_c]; push_cast [δ]; ring
        · simp only [show (0 : Qubit) ≠ 1 by decide, ↓reduceIte, mul_zero, zero_add]
          push_cast [p, δ]
          rw [hsz_eq]
          have : (‖z‖ : ℂ) * star e * (s : ℂ) = ((‖z‖ : ℂ) * (s : ℂ)) * star e := by ring
          rw [this, hnz_s]; push_cast [δ]; ring
      refine ⟨U, hUU, ?_⟩
      rw [Matrix.mul_assoc, hρU, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  obtain ⟨U, hUU, hDiag⟩ := hU_exists
  -- Prove `0 < p`: `p ≥ 0` by PSD of `ρ`, and if `p = 0` then `Uᴴ ρ U = diag(0, 1)` forces
  -- `Uᴴ ω_{01} U` to have zero row 0 and col 0 by PSD of `ctx.ω`, contradicting `dim S_B = 3`!
  have hp_nonneg : 0 ≤ p := by
    let v : Qubit → ℂ := fun b => U b 0
    have hPos := hPSD v
    have hVal : star v ⬝ᵥ ρ.mulVec v = (p : ℂ) := by
      have h00 := congrFun (congrFun hDiag 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
        Matrix.cons_val_zero] at h00
      rw [← h00]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, Fin.sum_univ_two]
      ring
    rw [hVal, Complex.ofReal_re] at hPos
    exact hPos
  have hp_pos : 0 < p := by
    by_contra hp0
    have hp_eq : p = 0 := le_antisymm (not_lt.mp hp0) hp_nonneg
    -- `Uᴴ * ρ * U = diag(0, 1)`, so `u := U · 0` satisfies `uᴴ ρ u = 0`, hence `(a, u)ᴴ ω (a, u) = 0`
    -- for both `a = 0, 1`; by Cauchy-Schwarz for PSD `ω`, `ω (a, u) (b, w) = 0` for all `a, b, w`!
    -- Therefore `(Uᴴ * omBlk ω a b * U) 0 k = 0` and `(Uᴴ * omBlk ω a b * U) k 0 = 0` for all `a, b, k`,
    -- so `Uᴴ * S_B * U ⊆ ℂ • E_{1, 1}` (1-dimensional), contradicting `dim S_B = 3`!
    have hDiag0 : Uᴴ * ρ * U = Matrix.diagonal ![(0 : ℂ), 1] := by
      simpa [hp_eq] using hDiag
    have hAnnCol (a : Qubit) :
        let v : Path → ℂ := fun q => if q.1 = a then U q.2 0 else 0
        ctx.ω.matrix.mulVec v = 0 := by
      intro v
      have h0 : star v ⬝ᵥ ctx.ω.matrix.mulVec v = 0 := by
        have hEq00 := congrFun (congrFun hDiag0 0) 0
        have hHalf := omBlk_00_eq_half_rhoB ctx h
        have hSub : Uᴴ * omBlk ctx.ω.matrix a a * U = (1 / 2 : ℂ) • (Uᴴ * ρ * U) := by
          rcases q_eq a with rfl | rfl
          · rw [hHalf.1, Matrix.mul_smul, Matrix.smul_mul]
          · rw [hHalf.2, Matrix.mul_smul, Matrix.smul_mul]
        have hA00 := congrFun (congrFun hSub 0) 0
        simp only [Matrix.smul_apply, smul_eq_mul] at hA00
        rw [hEq00, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, mul_zero] at hA00
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, omBlk] at hA00
        rw [← hA00]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, v]
        rcases q_eq a with rfl | rfl <;> (norm_num; ring)
      -- PSD kernel: `vᴴ ω v = 0 → ω v = 0` via `x = v + (ε * α) • w`
      ext q
      by_contra hq
      let w : Path → ℂ := Pi.single q 1
      let α : ℂ := ctx.ω.matrix.mulVec v q
      have hα_ne : α ≠ 0 := hq
      have hHermW := ctx.ω.positive.isHermitian
      have hWV : star w ⬝ᵥ ctx.ω.matrix.mulVec v = α := by
        simp [dotProduct, w, Pi.single_apply, α]
      have hVW : star v ⬝ᵥ ctx.ω.matrix.mulVec w = star α := by
        calc star v ⬝ᵥ ctx.ω.matrix.mulVec w
            = star (star w ⬝ᵥ ctx.ω.matrix.mulVec v) := by
                simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul,
                  star_star, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                have he := congrFun (congrFun hHermW.eq y) x
                simp only [Matrix.conjTranspose_apply] at he
                rw [← he]; ring
          _ = star α := by rw [hWV]
      let c_ww : ℝ := (star w ⬝ᵥ ctx.ω.matrix.mulVec w).re
      have hQuad (ε : ℝ) : 0 ≤ 2 * ε * ‖α‖ ^ 2 + ε ^ 2 * ‖α‖ ^ 2 * c_ww := by
        have hPos := (Complex.nonneg_iff.mp (ctx.ω.positive.dotProduct_mulVec_nonneg (v + ((ε : ℂ) * α) • w))).1
        have hLin : star (v + ((ε : ℂ) * α) • w) ⬝ᵥ
            ctx.ω.matrix.mulVec (v + ((ε : ℂ) * α) • w) =
            (star v ⬝ᵥ ctx.ω.matrix.mulVec v) +
            ((ε : ℂ) * α) * (star v ⬝ᵥ ctx.ω.matrix.mulVec w) +
            star ((ε : ℂ) * α) * (star w ⬝ᵥ ctx.ω.matrix.mulVec v) +
            (star ((ε : ℂ) * α) * ((ε : ℂ) * α)) * (star w ⬝ᵥ ctx.ω.matrix.mulVec w) := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul,
            add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
        rw [hLin, h0, hWV, hVW, zero_add] at hPos
        have hNorm : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hS1 : ((ε : ℂ) * α) * star α + star ((ε : ℂ) * α) * α =
            ((2 * ε * ‖α‖ ^ 2 : ℝ) : ℂ) := by
          rw [star_mul, Complex.star_def, Complex.conj_ofReal]
          have : (ε : ℂ) * α * starRingEnd ℂ α + starRingEnd ℂ α * (ε : ℂ) * α =
              2 * (ε : ℂ) * (α * starRingEnd ℂ α) := by ring
          rw [this, show α * starRingEnd ℂ α = ((‖α‖ ^ 2 : ℝ) : ℂ) from hNorm]
          push_cast; ring
        have hS2 : star ((ε : ℂ) * α) * ((ε : ℂ) * α) = ((ε ^ 2 * ‖α‖ ^ 2 : ℝ) : ℂ) := by
          rw [star_mul, Complex.star_def, Complex.conj_ofReal]
          have : starRingEnd ℂ α * (ε : ℂ) * ((ε : ℂ) * α) =
              (ε : ℂ) ^ 2 * (α * starRingEnd ℂ α) := by ring
          rw [this, show α * starRingEnd ℂ α = ((‖α‖ ^ 2 : ℝ) : ℂ) from hNorm]
          push_cast; ring
        rw [hS1, hS2, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero] at hPos
        exact hPos
      have hnα : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα_ne)
      have hNeg := hQuad (-1 / (|c_ww| + 1))
      have hDen : 0 < |c_ww| + 1 := by positivity
      have h1 : 2 * (-1 / (|c_ww| + 1)) * ‖α‖ ^ 2 +
          (-1 / (|c_ww| + 1)) ^ 2 * ‖α‖ ^ 2 * c_ww < 0 := by
        have hc_le : c_ww ≤ |c_ww| := le_abs_self c_ww
        have hNum : -2 * (|c_ww| + 1) + c_ww < 0 := by linarith [abs_nonneg c_ww]
        have hEq : 2 * (-1 / (|c_ww| + 1)) * ‖α‖ ^ 2 +
            (-1 / (|c_ww| + 1)) ^ 2 * ‖α‖ ^ 2 * c_ww =
            ‖α‖ ^ 2 * (-2 * (|c_ww| + 1) + c_ww) / (|c_ww| + 1) ^ 2 := by
          field_simp [hDen.ne']
        rw [hEq]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hnα hNum) (sq_pos_of_pos hDen)
      linarith
    -- Now `(Uᴴ * omBlk ω a b * U) k 0 = 0` for all `a, b, k`, hence `Uᴴ * omBlk ω 0 1 * U` has
    -- col 0 = 0 and row 0 = 0, so `Uᴴ * omBlk ω 0 1 * U = c • E_{1, 1}` = `c • (Uᴴ * ρ * U)`,
    -- contradicting linear independence of `{ρ_B, ω_{01}, ω_{10}}`!
    have hCol0 (a b k : Qubit) : (Uᴴ * omBlk ctx.ω.matrix a b * U) k 0 = 0 := by
      have hAv := hAnnCol b
      have hRow (b1 : Qubit) : (omBlk ctx.ω.matrix a b * U) b1 0 = 0 := by
        have he := congrFun hAv (a, b1)
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          Pi.zero_apply] at he
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        rcases q_eq b with rfl | rfl <;> simpa [omBlk] using he
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun b1 _ => by rw [hRow b1, mul_zero]
    have hRow0 (k : Qubit) : (Uᴴ * omBlk ctx.ω.matrix 0 1 * U) 0 k = 0 := by
      have hAdj : (Uᴴ * omBlk ctx.ω.matrix 0 1 * U)ᴴ = Uᴴ * omBlk ctx.ω.matrix 1 0 * U := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          omBlk_10_eq_conjTranspose_01, Matrix.mul_assoc]
      have hC := congrFun (congrFun hAdj k) 0
      simp only [Matrix.conjTranspose_apply] at hC
      rw [hCol0 1 0 k] at hC
      exact star_eq_zero.mp hC
    let c01 : ℂ := (Uᴴ * omBlk ctx.ω.matrix 0 1 * U) 1 1
    have hPropRot : Uᴴ * omBlk ctx.ω.matrix 0 1 * U = c01 • (Uᴴ * ρ * U) := by
      rw [hDiag0]
      ext i j
      rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl
      · simp [hCol0 0 1 0]
      · simp [hRow0 1]
      · simp [hCol0 0 1 1]
      · simp [c01]
    have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
    have hConjBack (M : QMat) : U * (Uᴴ * M * U) * Uᴴ = M := by
      calc U * (Uᴴ * M * U) * Uᴴ = (U * Uᴴ) * M * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hUR, Matrix.one_mul, Matrix.mul_one]
    have hProp : omBlk ctx.ω.matrix 0 1 = c01 • ρ := by
      calc omBlk ctx.ω.matrix 0 1
          = U * (Uᴴ * omBlk ctx.ω.matrix 0 1 * U) * Uᴴ := (hConjBack _).symm
        _ = U * (c01 • (Uᴴ * ρ * U)) * Uᴴ := by rw [hPropRot]
        _ = c01 • (U * (Uᴴ * ρ * U) * Uᴴ) := by rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = c01 • ρ := by rw [hConjBack]
    have hDep : (-c01) • ρ + (1 : ℂ) • omBlk ctx.ω.matrix 0 1 + (0 : ℂ) • omBlk ctx.ω.matrix 1 0 = 0 := by
      rw [hProp]; ext i j; simp
    have ⟨_, h1, _⟩ := eq_tilted_omBlks_linear_indep ctx h (-c01) 1 0 hDep
    exact one_ne_zero h1
  exact ⟨U, p, hUU, hp_pos, hp_lt, hDiag⟩

/-- **BASIS-INDEPENDENT `|c₁| ≠ |c₂|` IN THE `ρ_B`-EIGENBASIS (V11 Suite 10A — ZERO `[ρ_B, N_B] = 0`!):**
For ANY unitary `U` diagonalizing `ρ_B` (`Uᴴ * ρ_B * U = diag(p, 1 - p)`, `0 < p < 1/2`),
letting `ω₀₁' := Uᴴ * omBlk ctx.ω.matrix 0 1 * U`, we have `‖ω₀₁' 0 1‖ ≠ ‖ω₀₁' 1 0‖`! -/
theorem eq_tilted_rotated_c1_ne_c2 (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (U : QMat) (p : ℝ) (hUU : Uᴴ * U = 1) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hDiag : Uᴴ * rhoBOf ctx.ω.matrix * U = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)]) :
    let ω01' := Uᴴ * omBlk ctx.ω.matrix 0 1 * U
    ‖ω01' 0 1‖ ≠ ‖ω01' 1 0‖ := by
  intro ω01' hNormEq
  let N : QMat := Matrix.diagonal ![(1 : ℂ), (h.lamB : ℂ)]
  let N' : QMat := Uᴴ * N * U
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
  have hTrN' : N'.trace = (1 : ℂ) + (h.lamB : ℂ) := by
    calc N'.trace = (U * Uᴴ * N).trace := by
          rw [show N' = Uᴴ * N * U from rfl, Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = N.trace := by rw [hUR, Matrix.one_mul]
      _ = 1 + (h.lamB : ℂ) := by
          simp [N, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have hTrSlice (Y : QMat) (hY : Y 0 0 + (h.lamB : ℂ) * Y 1 1 = 0) :
      (N' * (Uᴴ * Y * U)).trace = 0 := by
    have hMul : N' * (Uᴴ * Y * U) = Uᴴ * (N * Y) * U := by
      calc N' * (Uᴴ * Y * U) = Uᴴ * N * (U * Uᴴ) * Y * U := by simp only [N', Matrix.mul_assoc]
        _ = Uᴴ * (N * Y) * U := by rw [hUR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hMul, Matrix.trace_mul_cycle, hUR, Matrix.one_mul]
    simp only [N, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ite_mul, zero_mul, one_mul]
    simpa [add_zero, zero_add] using hY
  have hTrRho : (N' * (Uᴴ * rhoBOf ctx.ω.matrix * U)).trace = 0 :=
    hTrSlice _ (rhoBOf_mem_sliceB ctx h)
  rw [hDiag] at hTrRho
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_ite, mul_zero] at hTrRho
  have hTrRho' : N' 0 0 * (p : ℂ) + N' 1 1 * ((1 - p : ℝ) : ℂ) = 0 := by
    simpa [add_zero, zero_add] using hTrRho
  have hTrN'_exp : N' 0 0 + N' 1 1 = 1 + (h.lamB : ℂ) := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hTrN'
  have hN00_eq : N' 0 0 * ((1 - 2 * p : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) * (1 + (h.lamB : ℂ)) := by
    have h1 := congrArg (· * ((1 - p : ℝ) : ℂ)) hTrN'_exp
    push_cast at h1 hTrRho' ⊢
    linear_combination h1 - hTrRho'
  have hN11_eq : N' 1 1 * ((1 - 2 * p : ℝ) : ℂ) = -(p : ℂ) * (1 + (h.lamB : ℂ)) := by
    have h1 := congrArg (· * (p : ℂ)) hTrN'_exp
    push_cast at h1 hTrRho' ⊢
    linear_combination hTrRho' - h1
  -- Any diagonal matrix `D = diag(x, y)` with `Tr(N' D) = 0` is a scalar multiple of `diag(p, 1 - p)`!
  have hDiagProp (D : QMat) (hD01 : D 0 1 = 0) (hD10 : D 1 0 = 0) (hTrD : (N' * D).trace = 0) :
      D = (D 0 0 / (p : ℂ)) • (Uᴴ * rhoBOf ctx.ω.matrix * U) := by
    have hEq : N' 0 0 * D 0 0 + N' 1 1 * D 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, hD01, hD10] using hTrD
    have h1m2p : ((1 - 2 * p : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith : (1 - 2 * p : ℝ) ≠ 0)
    have h1plam : (1 : ℂ) + (h.lamB : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith [h.hloB] : (1 + h.lamB : ℝ) ≠ 0)
    have hRel : ((1 - p : ℝ) : ℂ) * D 0 0 = (p : ℂ) * D 1 1 := by
      have hMul := congrArg (· * ((1 - 2 * p : ℝ) : ℂ)) hEq
      have hSub : (1 + (h.lamB : ℂ)) * (((1 - p : ℝ) : ℂ) * D 0 0 - (p : ℂ) * D 1 1) = 0 := by
        linear_combination hMul - D 0 0 * hN00_eq - D 1 1 * hN11_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left h1plam)
    have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
    rw [hDiag]
    ext i j
    rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl
    · simp [div_mul_cancel₀ _ hpC]
    · simp [hD01]
    · simp [hD10]
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      field_simp [hpC]; linear_combination -hRel
  -- From `‖c1‖ = ‖c2‖`, construct `(α, β) ≠ (0, 0)` with `α • ω01' + β • ω10'` diagonal!
  let c1 : ℂ := ω01' 0 1
  let c2 : ℂ := ω01' 1 0
  let ω10' : QMat := Uᴴ * omBlk ctx.ω.matrix 1 0 * U
  have hω10' : ω10' = ω01'ᴴ := by
    simp only [ω10', ω01', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      omBlk_10_eq_conjTranspose_01, Matrix.mul_assoc]
  have h10_01 : ω10' 0 1 = star c2 := by
    rw [hω10', Matrix.conjTranspose_apply]
  have h10_10 : ω10' 1 0 = star c1 := by
    rw [hω10', Matrix.conjTranspose_apply]
  have hDet : c1 * star c1 = c2 * star c2 := by
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, c1, c2, hNormEq]
  obtain ⟨α, β, hNe, hOff01, hOff10⟩ : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
      α * c1 + β * star c2 = 0 ∧ α * c2 + β * star c1 = 0 := by
    by_cases hc1 : c1 = 0
    · have hc2 : c2 = 0 := by
        apply norm_eq_zero.mp
        have : ‖c1‖ = ‖c2‖ := hNormEq
        rw [hc1, norm_zero] at this
        exact this.symm
      exact ⟨1, 0, Or.inl one_ne_zero, by simp [hc1, hc2], by simp [hc1, hc2]⟩
    · refine ⟨star c2, -c1, Or.inr (neg_ne_zero.mpr hc1), by ring, ?_⟩
      linear_combination -hDet
  let D : QMat := α • ω01' + β • ω10'
  have hD01 : D 0 1 = 0 := by simpa [D, c1, h10_01] using hOff01
  have hD10 : D 1 0 = 0 := by simpa [D, c2, h10_10] using hOff10
  have hTrD : (N' * D).trace = 0 := by
    have h1 := hTrSlice _ (omBlk_mem_sliceB ctx h 0 1)
    have h2 := hTrSlice _ (omBlk_mem_sliceB ctx h 1 0)
    change (N' * ω01').trace = 0 at h1
    change (N' * ω10').trace = 0 at h2
    simp only [D, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, h1, h2, mul_zero, add_zero]
  have hDProp := hDiagProp D hD01 hD10 hTrD
  let γ : ℂ := -(D 0 0 / (p : ℂ))
  have hZeroRot : γ • (Uᴴ * rhoBOf ctx.ω.matrix * U) + α • ω01' + β • ω10' = 0 := by
    rw [add_assoc, show α • ω01' + β • ω10' = D from rfl, hDProp]
    simp [γ]
  have hZero : γ • rhoBOf ctx.ω.matrix + α • omBlk ctx.ω.matrix 0 1 +
      β • omBlk ctx.ω.matrix 1 0 = 0 := by
    have hConj := congrArg (fun M => U * M * Uᴴ) hZeroRot
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul] at hConj
    have hBack (M : QMat) : U * (Uᴴ * M * U) * Uᴴ = M := by
      calc U * (Uᴴ * M * U) * Uᴴ = (U * Uᴴ) * M * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hUR, Matrix.one_mul, Matrix.mul_one]
    simpa only [ω01', ω10', hBack] using hConj
  have ⟨_, hα0, hβ0⟩ := eq_tilted_omBlks_linear_indep ctx h γ α β hZero
  rcases hNe with hα | hβ
  · exact hα hα0
  · exact hβ hβ0

/-- **BASIS-INDEPENDENT POSITIVE SUM-OF-SQUARES LAW `K₀ K₀ᴴ = K₁ K₁ᴴ → b = 0` (V11 Suite 10B —
ZERO `[ρ_B, N_B] = 0` ASSUMPTION!):**
For ANY `a, b : ℂ`, letting `K₀ = (star a / 2) • ρ_B + star b • ω_{10}` and
`K₁ = (a / 2) • ρ_B - b • ω_{01}`, equality `K₀ * K₀ᴴ = K₁ * K₁ᴴ` forces `b = 0`! -/
theorem eq_tilted_K0_K1_gram_forces_b_zero (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (a b : ℂ)
    (hGram :
      ((star a / 2) • rhoBOf ctx.ω.matrix + star b • omBlk ctx.ω.matrix 1 0) *
      ((star a / 2) • rhoBOf ctx.ω.matrix + star b • omBlk ctx.ω.matrix 1 0)ᴴ =
      ((a / 2) • rhoBOf ctx.ω.matrix - b • omBlk ctx.ω.matrix 0 1) *
      ((a / 2) • rhoBOf ctx.ω.matrix - b • omBlk ctx.ω.matrix 0 1)ᴴ) :
    b = 0 := by
  by_contra hb_ne
  obtain ⟨U₀, p, hU₀, hp0, hp1, hDiag₀⟩ := rhoBOf_diagonalize ctx h
  -- First align the off-diagonal phase of `N' = U₀ᴴ N U₀` via a diagonal phase unitary `Φ = diag(1, e^{iφ})`
  -- so `N'' = Uᴴ N U` has real nonnegative `(0, 1)` entry `r_w ≥ 0` while `Uᴴ ρ_B U = diag(p, 1 - p)`!
  let N : QMat := Matrix.diagonal ![(1 : ℂ), (h.lamB : ℂ)]
  let N₀ : QMat := U₀ᴴ * N * U₀
  let w0 : ℂ := N₀ 0 1
  let eφ : ℂ := if w0 = 0 then 1 else star w0 / (‖w0‖ : ℂ)
  have heφ_unit : star eφ * eφ = 1 := by
    dsimp [eφ]
    split_ifs with hw
    · simp
    · have hnw : 0 < ‖w0‖ := norm_pos_iff.mpr hw
      have hnwC : (‖w0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnw.ne'
      simp only [map_div₀, starRingEnd_self_apply, Complex.conj_ofReal]
      have hmul : w0 * starRingEnd ℂ w0 = ((‖w0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp [hnwC]
      simpa [sq] using hmul
  let Φ : QMat := Matrix.diagonal ![1, eφ]
  have hΦU : Φᴴ * Φ = 1 := by
    ext i j; rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl <;>
      simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]
    · exact heφ_unit
  let U : QMat := U₀ * Φ
  have hUU : Uᴴ * U = 1 := by
    calc Uᴴ * U = Φᴴ * (U₀ᴴ * U₀) * Φ := by simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU₀, Matrix.mul_one, hΦU]
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
  let ρ : QMat := Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)]
  have hDiag : Uᴴ * rhoBOf ctx.ω.matrix * U = ρ := by
    calc Uᴴ * rhoBOf ctx.ω.matrix * U = Φᴴ * (U₀ᴴ * rhoBOf ctx.ω.matrix * U₀) * Φ := by
          simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Φᴴ * ρ * Φ := by rw [hDiag₀]
      _ = ρ := by
          ext i j; rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl
          · simp [Φ, ρ, Matrix.mul_apply, Fin.sum_univ_two]
          · simp [Φ, ρ, Matrix.mul_apply, Fin.sum_univ_two]
          · simp [Φ, ρ, Matrix.mul_apply, Fin.sum_univ_two]
          · simp only [Φ, ρ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
              Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
              show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, mul_zero,
              zero_add, add_zero]
            calc star eφ * ((1 - p : ℝ) : ℂ) * eφ = ((1 - p : ℝ) : ℂ) * (star eφ * eφ) := by ring
              _ = ((1 - p : ℝ) : ℂ) := by rw [heφ_unit, mul_one]
  -- Compute `N' = Uᴴ N U`: trace `1 + lamB > 0`, `Tr(N' ρ) = 0`, and `N' 0 1 = ‖w0‖ ≥ 0`!
  let N' : QMat := Uᴴ * N * U
  have hN'_herm : N'.IsHermitian := by
    have hNH : Nᴴ = N := by
      ext i j; rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl <;>
        simp [N, Matrix.conjTranspose_apply]
    show N'ᴴ = N'
    simp only [N', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hNH, Matrix.mul_assoc]
  have hN'_01 : N' 0 1 = ((‖w0‖ : ℝ) : ℂ) := by
    have hEq : N' = Φᴴ * N₀ * Φ := by
      simp only [N', N₀, U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEq]
    simp only [Φ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, show N₀ 0 1 = w0 from rfl]
    simp only [↓reduceIte, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
      star_one, one_mul, mul_zero, zero_add]
    rw [star_zero, zero_mul, add_zero]
    dsimp [eφ]
    split_ifs with hw
    · simp [hw]
    · have hnw : 0 < ‖w0‖ := norm_pos_iff.mpr hw
      have hnwC : (‖w0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnw.ne'
      have hmul : w0 * starRingEnd ℂ w0 = ((‖w0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_div_assoc', hmul]
      field_simp [hnwC]; push_cast; rfl
  have hTrSlice (Y : QMat) (hY : Y 0 0 + (h.lamB : ℂ) * Y 1 1 = 0) :
      (N' * (Uᴴ * Y * U)).trace = 0 := by
    have hMul : N' * (Uᴴ * Y * U) = Uᴴ * (N * Y) * U := by
      calc N' * (Uᴴ * Y * U) = Uᴴ * N * (U * Uᴴ) * Y * U := by simp only [N', Matrix.mul_assoc]
        _ = Uᴴ * (N * Y) * U := by rw [hUR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hMul, Matrix.trace_mul_cycle, hUR, Matrix.one_mul]
    simp only [N, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ite_mul, zero_mul, one_mul]
    simpa [add_zero, zero_add] using hY
  have hTrN' : N' 0 0 + N' 1 1 = 1 + (h.lamB : ℂ) := by
    have hT : N'.trace = (1 : ℂ) + (h.lamB : ℂ) := by
      calc N'.trace = (U * Uᴴ * N).trace := by
            rw [show N' = Uᴴ * N * U from rfl, Matrix.trace_mul_cycle, Matrix.mul_assoc]
        _ = N.trace := by rw [hUR, Matrix.one_mul]
        _ = 1 + (h.lamB : ℂ) := by simp [N, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hT
  have hTrRho : (p : ℂ) * N' 0 0 + ((1 - p : ℝ) : ℂ) * N' 1 1 = 0 := by
    have hT := hTrSlice _ (rhoBOf_mem_sliceB ctx h)
    rw [hDiag] at hT
    simpa [ρ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, mul_comm] using hT
  let cN : ℝ := (1 + h.lamB) / (1 - 2 * p)
  have hcN_pos : 0 < cN := div_pos (by linarith [h.hloB]) (by linarith)
  let rw_val : ℝ := ‖w0‖ / cN
  have hN'_entries :
      N' 0 0 = (cN : ℂ) * ((1 - p : ℝ) : ℂ) ∧
      N' 1 1 = -(cN : ℂ) * (p : ℂ) ∧
      N' 0 1 = (cN : ℂ) * (rw_val : ℂ) ∧
      N' 1 0 = (cN : ℂ) * (rw_val : ℂ) := by
    have h1m2p : ((1 - 2 * p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 - 2 * p : ℝ) ≠ 0)
    have h00 : N' 0 0 = (cN : ℂ) * ((1 - p : ℝ) : ℂ) := by
      have h1 := congrArg (· * ((1 - p : ℝ) : ℂ)) hTrN'
      have hMul : N' 0 0 * ((1 - 2 * p : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) * (1 + (h.lamB : ℂ)) := by
        push_cast at h1 hTrRho ⊢; linear_combination h1 - hTrRho
      have h1m2p' : (1 : ℂ) - 2 * (p : ℂ) ≠ 0 := by simpa using h1m2p
      dsimp [cN]; push_cast; field_simp [h1m2p']
      push_cast at hMul; linear_combination hMul
    have h11 : N' 1 1 = -(cN : ℂ) * (p : ℂ) := by
      have h1 := congrArg (· * (p : ℂ)) hTrN'
      have hMul : N' 1 1 * ((1 - 2 * p : ℝ) : ℂ) = -(p : ℂ) * (1 + (h.lamB : ℂ)) := by
        push_cast at h1 hTrRho ⊢; linear_combination hTrRho - h1
      have h1m2p' : (1 : ℂ) - 2 * (p : ℂ) ≠ 0 := by simpa using h1m2p
      dsimp [cN]; push_cast; field_simp [h1m2p']
      push_cast at hMul; linear_combination hMul
    have h01 : N' 0 1 = (cN : ℂ) * (rw_val : ℂ) := by
      rw [hN'_01]; dsimp [rw_val]; push_cast
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hcN_pos.ne')]
    have h10 : N' 1 0 = (cN : ℂ) * (rw_val : ℂ) := by
      have he := congrFun (congrFun hN'_herm.eq 1) 0
      simp only [Matrix.conjTranspose_apply] at he
      rw [← he, h01]; simp
    exact ⟨h00, h11, h01, h10⟩
  let ω01' : QMat := Uᴴ * omBlk ctx.ω.matrix 0 1 * U
  let ω10' : QMat := Uᴴ * omBlk ctx.ω.matrix 1 0 * U
  have hω10'_adj : ω10' = ω01'ᴴ := by
    simp only [ω10', ω01', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      omBlk_10_eq_conjTranspose_01, Matrix.mul_assoc]
  let MX : QMat := (1 / 2 : ℂ) • (ω01' + ω10')
  let MY : QMat := (Complex.I / 2) • (ω01' - ω10')
  have hMX_herm : MXᴴ = MX := by
    simp only [MX, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hω10'_adj,
      Matrix.conjTranspose_conjTranspose]
    ext i j; simp [add_comm]
  have hMY_herm : MYᴴ = MY := by
    simp only [MY, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hω10'_adj,
      Matrix.conjTranspose_conjTranspose]
    ext i j; simp; ring
  have hω01'_eq : ω01' = MX - Complex.I • MY := by
    ext i j; simp only [MX, MY, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; rw [Complex.I_sq]; ring
  have hω10'_eq : ω10' = MX + Complex.I • MY := by
    ext i j; simp only [MX, MY, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; rw [Complex.I_sq]; ring
  have hRotGram :
      (((‖b‖ ^ 2 : ℝ) : ℂ) * (-2 * Complex.I)) • (MX * MY - MY * MX) +
      ((a * star b).re : ℂ) • (ρ * MX + MX * ρ) -
      ((a * star b).im : ℂ) • (ρ * MY + MY * ρ) = 0 := by
    let K₀' : QMat := (star a / 2) • ρ + star b • ω10'
    let K₁' : QMat := (a / 2) • ρ - b • ω01'
    have hK' : K₀' * K₀'ᴴ = K₁' * K₁'ᴴ := by
      have hC := congrArg (fun M => Uᴴ * M * U) hGram
      dsimp only at hC
      have hMulSplit (A B' : QMat) : Uᴴ * (A * B'ᴴ) * U = (Uᴴ * A * U) * (Uᴴ * B' * U)ᴴ := by
        calc Uᴴ * (A * B'ᴴ) * U = Uᴴ * A * (U * Uᴴ) * B'ᴴ * U := by
              rw [hUR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (Uᴴ * A * U) * (Uᴴ * B' * U)ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hMulSplit, hMulSplit] at hC
      have h0 : Uᴴ * ((star a / 2) • rhoBOf ctx.ω.matrix + star b • omBlk ctx.ω.matrix 1 0) * U = K₀' := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hDiag, K₀', ω10']
      have h1 : Uᴴ * ((a / 2) • rhoBOf ctx.ω.matrix - b • omBlk ctx.ω.matrix 0 1) * U = K₁' := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hDiag, K₁', ω01']
      rwa [h0, h1] at hC
    have hρH : ρᴴ = ρ := by
      ext i j; rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl <;>
        simp [ρ, Matrix.conjTranspose_apply]
    have hK0H : K₀'ᴴ = (a / 2) • ρ + b • ω01' := by
      simp only [K₀', Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hρH, hω10'_adj,
        Matrix.conjTranspose_conjTranspose, star_div₀, star_star]
      norm_num
    have hK1H : K₁'ᴴ = (star a / 2) • ρ - star b • ω10' := by
      simp only [K₁', Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hρH, hω10'_adj,
        star_div₀]
      norm_num
    have hDiff0 : K₀' * K₀'ᴴ - K₁' * K₁'ᴴ = 0 := sub_eq_zero.mpr hK'
    rw [hK0H, hK1H] at hDiff0
    have hSub : K₀' * ((a / 2) • ρ + b • ω01') - K₁' * ((star a / 2) • ρ - star b • ω10') =
        (star b * b) • (ω10' * ω01' - ω01' * ω10') +
        (star a * b / 2) • (ρ * ω01' + ω01' * ρ) +
        (a * star b / 2) • (ρ * ω10' + ω10' * ρ) := by
      simp only [K₀', K₁', Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hSub, hω01'_eq, hω10'_eq] at hDiff0
    have hComm : (MX + Complex.I • MY) * (MX - Complex.I • MY) -
        (MX - Complex.I • MY) * (MX + Complex.I • MY) = (-2 * Complex.I) • (MX * MY - MY * MX) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hNormB : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hzRe : a * star b + star a * b = 2 * ((a * star b).re : ℂ) := by
      have : star a * b = starRingEnd ℂ (a * star b) := by simp [mul_comm]
      rw [this, Complex.add_conj]; push_cast; ring
    have hzIm : a * star b - star a * b = 2 * Complex.I * ((a * star b).im : ℂ) := by
      have : star a * b = starRingEnd ℂ (a * star b) := by simp [mul_comm]
      rw [this, Complex.sub_conj]; push_cast; ring
    rw [hComm, hNormB] at hDiff0
    rw [← hDiff0]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    have hRe_sub : a * star b / 2 + star a * b / 2 = ((a * star b).re : ℂ) := by
      linear_combination hzRe / 2
    have hIm_sub : (a * star b / 2 - star a * b / 2) * Complex.I = -((a * star b).im : ℂ) := by
      have h1 := congrArg (· * Complex.I) hzIm
      ring_nf at h1 ⊢
      rw [Complex.I_sq] at h1
      linear_combination h1 / 2
    linear_combination
      -((ρ * MX) i j + (MX * ρ) i j) * hRe_sub
      - ((ρ * MY) i j + (MY * ρ) i j) * hIm_sub
  -- Express `MX, MY` in the `ℝ`-basis `{ρ, E₂, E₃}` of the Hermitian slice `{Y = Yᴴ : Tr(N' Y) = 0}`:
  let E₂ : QMat := !![0, -Complex.I; Complex.I, 0]
  let E₃ : QMat := !![-(rw_val : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (rw_val : ℂ)]
  have hHermDecomp (M : QMat) (hMH : Mᴴ = M) (hTrM : (N' * M).trace = 0) :
      ∃ c0 c2 c3 : ℝ, M = (c0 : ℂ) • ρ + (c2 : ℂ) • E₂ + (c3 : ℂ) • E₃ := by
    let c2 : ℝ := -(M 0 1).im
    let c3 : ℝ := 2 * (M 0 1).re
    let R : QMat := M - (c2 : ℂ) • E₂ - (c3 : ℂ) • E₃
    have hR01 : R 0 1 = 0 := by
      simp only [R, E₂, E₃, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, c2, c3]
      apply Complex.ext
      · simp; ring
      · simp
    have hR10 : R 1 0 = 0 := by
      have hE2H : E₂ᴴ = E₂ := by
        ext i j; rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl <;>
          simp [E₂, Matrix.conjTranspose_apply]
      have hE3H : E₃ᴴ = E₃ := by
        ext i j; rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl <;>
          simp [E₃, Matrix.conjTranspose_apply]
      have hRH : Rᴴ = R := by
        simp only [R, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hMH, hE2H, hE3H,
          Complex.star_def, Complex.conj_ofReal]
      have he := congrFun (congrFun hRH 1) 0
      simp only [Matrix.conjTranspose_apply, hR01, star_zero] at he
      exact he.symm
    have hTrE2 : (N' * E₂).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, E₂,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        hN'_entries.1, hN'_entries.2.1, hN'_entries.2.2.1, hN'_entries.2.2.2]
      ring
    have hTrE3 : (N' * E₃).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, E₃,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        hN'_entries.1, hN'_entries.2.1, hN'_entries.2.2.1, hN'_entries.2.2.2]
      push_cast; ring
    have hTrR : (N' * R).trace = 0 := by
      simp only [R, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, hTrM, hTrE2, hTrE3, mul_zero, sub_zero]
    have hR00_real : (R 0 0).im = 0 := by
      have hE2H : E₂ᴴ = E₂ := by
        ext i j; rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl <;>
          simp [E₂, Matrix.conjTranspose_apply]
      have hE3H : E₃ᴴ = E₃ := by
        ext i j; rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl <;>
          simp [E₃, Matrix.conjTranspose_apply]
      have hRH : Rᴴ = R := by
        simp only [R, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hMH, hE2H, hE3H,
          Complex.star_def, Complex.conj_ofReal]
      have he := congrFun (congrFun hRH 0) 0
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at he
      have := congrArg Complex.im he; simp at this; linarith
    have hR00_eq : R 0 0 = ((R 0 0).re : ℂ) := Complex.ext rfl (by simp [hR00_real])
    have hR_rel : ((1 - p : ℝ) : ℂ) * R 0 0 = (p : ℂ) * R 1 1 := by
      have hEq : N' 0 0 * R 0 0 + N' 1 1 * R 1 1 = 0 := by
        simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, hR01, hR10] using hTrR
      rw [hN'_entries.1, hN'_entries.2.1] at hEq
      have hFac : (cN : ℂ) * (((1 - p : ℝ) : ℂ) * R 0 0 - (p : ℂ) * R 1 1) = 0 := by
        linear_combination hEq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left (Complex.ofReal_ne_zero.mpr hcN_pos.ne'))
    let c0 : ℝ := (R 0 0).re / p
    refine ⟨c0, c2, c3, ?_⟩
    have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
    have hReq : R = (c0 : ℂ) • ρ := by
      ext i j; rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl
      · simp only [ρ, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
          Matrix.cons_val_zero, c0]
        push_cast; rw [div_mul_cancel₀ _ hpC]; exact hR00_eq
      · simp [ρ, hR01]
      · simp [ρ, hR10]
      · simp only [ρ, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
          Matrix.cons_val_one, Matrix.cons_val_zero, c0]
        push_cast; field_simp [hpC]; rw [← hR00_eq]; push_cast at hR_rel; linear_combination -hR_rel
    calc M = R + (c2 : ℂ) • E₂ + (c3 : ℂ) • E₃ := by
          ext i j; simp only [R, Matrix.add_apply, Matrix.sub_apply]; ring
      _ = (c0 : ℂ) • ρ + (c2 : ℂ) • E₂ + (c3 : ℂ) • E₃ := by rw [hReq]
  have hTrMX : (N' * MX).trace = 0 := by
    have h1 := hTrSlice _ (omBlk_mem_sliceB ctx h 0 1)
    have h2 := hTrSlice _ (omBlk_mem_sliceB ctx h 1 0)
    change (N' * ω01').trace = 0 at h1
    change (N' * ω10').trace = 0 at h2
    simp only [MX, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul, h1, h2, add_zero, mul_zero]
  have hTrMY : (N' * MY).trace = 0 := by
    have h1 := hTrSlice _ (omBlk_mem_sliceB ctx h 0 1)
    have h2 := hTrSlice _ (omBlk_mem_sliceB ctx h 1 0)
    change (N' * ω01').trace = 0 at h1
    change (N' * ω10').trace = 0 at h2
    simp only [MY, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
      smul_eq_mul, h1, h2, sub_zero, mul_zero]
  obtain ⟨x0, g11, g12, hMX_dec⟩ := hHermDecomp MX hMX_herm hTrMX
  obtain ⟨y0, g21, g22, hMY_dec⟩ := hHermDecomp MY hMY_herm hTrMY
  -- `det G = g11 * g22 - g12 * g21 ≠ 0` by linear independence of `{ρ_B, ω_{01}, ω_{10}}`!
  let detG : ℝ := g11 * g22 - g12 * g21
  have hDetG_ne : detG ≠ 0 := by
    intro hdet0
    -- Find `(α_r, β_r) ≠ (0, 0)` with `α_r * MX + β_r * MY = γ_r • ρ`
    obtain ⟨αr, βr, hNeR, hE2z, hE3z⟩ : ∃ αr βr : ℝ, (αr ≠ 0 ∨ βr ≠ 0) ∧
        αr * g11 + βr * g21 = 0 ∧ αr * g12 + βr * g22 = 0 := by
      by_cases hg11 : g11 = 0 ∧ g12 = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hg11.1], by simp [hg11.2]⟩
      · by_cases h1 : g11 ≠ 0
        · exact ⟨g21, -g11, Or.inr (neg_ne_zero.mpr h1), by ring, by dsimp [detG] at hdet0; linarith⟩
        · push_neg at h1
          have h2 : g12 ≠ 0 := by tauto
          exact ⟨g22, -g12, Or.inr (neg_ne_zero.mpr h2), by dsimp [detG] at hdet0; linarith, by ring⟩
    let γr : ℝ := -(αr * x0 + βr * y0)
    have hDepM : (γr : ℂ) • ρ + (αr : ℂ) • MX + (βr : ℂ) • MY = 0 := by
      rw [hMX_dec, hMY_dec]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      have h1 : (γr : ℂ) + (αr : ℂ) * (x0 : ℂ) + (βr : ℂ) * (y0 : ℂ) = 0 := by
        exact_mod_cast (by dsimp [γr]; ring : γr + αr * x0 + βr * y0 = 0)
      have h2 : (αr : ℂ) * (g11 : ℂ) + (βr : ℂ) * (g21 : ℂ) = 0 := by exact_mod_cast hE2z
      have h3 : (αr : ℂ) * (g12 : ℂ) + (βr : ℂ) * (g22 : ℂ) = 0 := by exact_mod_cast hE3z
      linear_combination ρ i j * h1 + E₂ i j * h2 + E₃ i j * h3
    -- Express `αr • MX + βr • MY` in terms of `ω01', ω10'` and conjugate back!
    have hZeroRot : (γr : ℂ) • (Uᴴ * rhoBOf ctx.ω.matrix * U) +
        (((αr : ℂ) + Complex.I * (βr : ℂ)) / 2) • ω01' +
        (((αr : ℂ) - Complex.I * (βr : ℂ)) / 2) • ω10' = 0 := by
      rw [hDiag, ← hDepM]
      ext i j
      simp only [MX, MY, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hZero : (γr : ℂ) • rhoBOf ctx.ω.matrix +
        (((αr : ℂ) + Complex.I * (βr : ℂ)) / 2) • omBlk ctx.ω.matrix 0 1 +
        (((αr : ℂ) - Complex.I * (βr : ℂ)) / 2) • omBlk ctx.ω.matrix 1 0 = 0 := by
      have hConj := congrArg (fun M => U * M * Uᴴ) hZeroRot
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul] at hConj
      have hBack (M : QMat) : U * (Uᴴ * M * U) * Uᴴ = M := by
        calc U * (Uᴴ * M * U) * Uᴴ = (U * Uᴴ) * M * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
          _ = M := by rw [hUR, Matrix.one_mul, Matrix.mul_one]
      simpa only [ω01', ω10', hBack] using hConj
    have ⟨_, hαβ, _⟩ := eq_tilted_omBlks_linear_indep ctx h _ _ _ hZero
    have h1 : (αr : ℂ) + Complex.I * (βr : ℂ) = 0 := by linear_combination 2 * hαβ
    have hRe := congrArg Complex.re h1
    have hIm := congrArg Complex.im h1
    simp at hRe hIm
    rcases hNeR with hα | hβ
    · exact hα hRe
    · exact hβ hIm
  -- Define `a1, a2, u, v ∈ ℝ` so `D := -2i [E₂ + a₁ ρ, E₃ + a₂ ρ] + u {ρ, E₂ + a₁ ρ} + v {ρ, E₃ + a₂ ρ} = 0`!
  let a1 : ℝ := (g22 * x0 - g12 * y0) / detG
  let a2 : ℝ := (-g21 * x0 + g11 * y0) / detG
  let F₂ : QMat := E₂ + (a1 : ℂ) • ρ
  let F₃ : QMat := E₃ + (a2 : ℂ) • ρ
  have hMX_F : MX = (g11 : ℂ) • F₂ + (g12 : ℂ) • F₃ := by
    rw [hMX_dec]
    have hx : g11 * a1 + g12 * a2 = x0 := by
      have hd : detG ≠ 0 := hDetG_ne
      dsimp [a1, a2]; field_simp [hd]; dsimp [detG]; ring
    ext i j; simp only [F₂, F₃, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hxC : (g11 : ℂ) * (a1 : ℂ) + (g12 : ℂ) * (a2 : ℂ) = (x0 : ℂ) := by exact_mod_cast hx
    linear_combination -ρ i j * hxC
  have hMY_F : MY = (g21 : ℂ) • F₂ + (g22 : ℂ) • F₃ := by
    rw [hMY_dec]
    have hy : g21 * a1 + g22 * a2 = y0 := by
      have hd : detG ≠ 0 := hDetG_ne
      dsimp [a1, a2]; field_simp [hd]; dsimp [detG]; ring
    ext i j; simp only [F₂, F₃, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hyC : (g21 : ℂ) * (a1 : ℂ) + (g22 : ℂ) * (a2 : ℂ) = (y0 : ℂ) := by exact_mod_cast hy
    linear_combination -ρ i j * hyC
  let u : ℝ := ((a * star b).re * g11 - (a * star b).im * g21) / (‖b‖ ^ 2 * detG)
  let v : ℝ := ((a * star b).re * g12 - (a * star b).im * g22) / (‖b‖ ^ 2 * detG)
  let D : QMat := (-2 * Complex.I) • (F₂ * F₃ - F₃ * F₂) +
      (u : ℂ) • (ρ * F₂ + F₂ * ρ) + (v : ℂ) • (ρ * F₃ + F₃ * ρ)
  have hD_zero : D = 0 := by
    have hDen : (‖b‖ ^ 2 * detG : ℝ) ≠ 0 := mul_ne_zero (sq_pos_of_pos (norm_pos_iff.mpr hb_ne)).ne' hDetG_ne
    have hDenC : ((‖b‖ ^ 2 * detG : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDen
    have hCommF : MX * MY - MY * MX = (detG : ℂ) • (F₂ * F₃ - F₃ * F₂) := by
      rw [hMX_F, hMY_F]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, detG]
      push_cast; ring
    have hEq : ((‖b‖ ^ 2 * detG : ℝ) : ℂ) • D = 0 := by
      rw [← hRotGram, hCommF, hMX_F, hMY_F]
      have hu : (‖b‖ ^ 2 * detG) * u = (a * star b).re * g11 - (a * star b).im * g21 := by
        dsimp [u]; field_simp [hDen]
      have hv : (‖b‖ ^ 2 * detG) * v = (a * star b).re * g12 - (a * star b).im * g22 := by
        dsimp [v]; field_simp [hDen]
      have huC : ((‖b‖ ^ 2 * detG : ℝ) : ℂ) * (u : ℂ) =
          ((a * star b).re : ℂ) * (g11 : ℂ) - ((a * star b).im : ℂ) * (g21 : ℂ) := by exact_mod_cast hu
      have hvC : ((‖b‖ ^ 2 * detG : ℝ) : ℂ) * (v : ℂ) =
          ((a * star b).re : ℂ) * (g12 : ℂ) - ((a * star b).im : ℂ) * (g22 : ℂ) := by exact_mod_cast hv
      ext i j
      simp only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hC1 : ((‖b‖ ^ 2 * detG : ℝ) : ℂ) = ((‖b‖ ^ 2 : ℝ) : ℂ) * (detG : ℂ) := by push_cast; rfl
      linear_combination
        ((-2 * Complex.I) * ((F₂ * F₃) i j - (F₃ * F₂) i j)) * hC1
        + ((ρ * F₂) i j + (F₂ * ρ) i j) * huC
        + ((ρ * F₃) i j + (F₃ * ρ) i j) * hvC
    exact (smul_eq_zero.mp hEq).resolve_left hDenC
  have hD01 := congrFun (congrFun hD_zero 0) 1
  have hD00 := congrFun (congrFun hD_zero 0) 0
  have hD11 := congrFun (congrFun hD_zero 1) 1
  simp only [D, F₂, F₃, E₂, E₃, ρ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    Matrix.zero_apply] at hD01 hD00 hD11
  have hRe01 := congrArg Complex.re hD01
  have hIm01 := congrArg Complex.im hD01
  have hRe00 := congrArg Complex.re hD00
  have hRe11 := congrArg Complex.re hD11
  simp at hRe01 hIm01 hRe00 hRe11
  have hu_eq : u = a1 * (1 - 2 * p) := by linarith
  have hv_eq : v = 4 * a2 * (1 - 2 * p) + 8 * rw_val := by linarith
  rw [hu_eq, hv_eq] at hRe00 hRe11
  have hSOS : (0 : ℝ) =
      2 * p * (1 - p) * (a1 ^ 2 * (1 - 2 * p) ^ 2 + 4 * (a2 * (1 - 2 * p) + 2 * rw_val) ^ 2) + 2 := by
    linear_combination -p * hRe11 + (1 - p) * hRe00
  have hPos : 0 < 2 * p * (1 - p) *
      (a1 ^ 2 * (1 - 2 * p) ^ 2 + 4 * (a2 * (1 - 2 * p) + 2 * rw_val) ^ 2) + 2 := by
    have h1mp : 0 < 1 - p := by linarith
    have hsq : 0 ≤ a1 ^ 2 * (1 - 2 * p) ^ 2 + 4 * (a2 * (1 - 2 * p) + 2 * rw_val) ^ 2 := by positivity
    have hprod : 0 ≤ 2 * p * (1 - p) *
        (a1 ^ 2 * (1 - 2 * p) ^ 2 + 4 * (a2 * (1 - 2 * p) + 2 * rw_val) ^ 2) := by positivity
    linarith
  linarith

/-- **BASIS-INDEPENDENT UNSPLIT BOB-SLICE RANK LAW `{0, 2}` vs `≤ 1` (V11 Suite 10C):**
If two Bob unitaries `U₁, U₂ ∈ U(2)` satisfy that the difference
`Φ(Y) := U₁ * Y * U₁ᴴ - U₂ * Y * U₂ᴴ` maps the 3D slice `S_B = {Y : Y 0 0 + lamB * Y 1 1 = 0}`
into a 1-dimensional subspace `ℂ • Δ₀`, then `U₁` and `U₂` are proportional and `Φ(Y) = 0`
for EVERY `Y ∈ M₂(ℂ)`! -/
theorem eq_tilted_unsplit_bob_slice_rank_le_one_forces_zero
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (U₁ U₂ Δ₀ : QMat) (hU₁ : U₁ᴴ * U₁ = 1) (hU₂ : U₂ᴴ * U₂ = 1)
    (hRank1 : ∀ Y : QMat, Y 0 0 + (h.lamB : ℂ) * Y 1 1 = 0 →
      ∃ c : ℂ, U₁ * Y * U₁ᴴ - U₂ * Y * U₂ᴴ = c • Δ₀) :
    ∀ Y : QMat, U₁ * Y * U₁ᴴ = U₂ * Y * U₂ᴴ := by
  have hU₁R : U₁ * U₁ᴴ = 1 := mul_eq_one_comm.mp hU₁
  have hU₂R : U₂ * U₂ᴴ = 1 := mul_eq_one_comm.mp hU₂
  -- Put `V := U₂ᴴ * U₁` (`Vᴴ * V = 1`), `Δ := U₂ᴴ * Δ₀ * U₂`.
  -- For EVERY `Y ∈ M₂(ℂ)`, write `Y = (Y - α • 1) + α • 1` where `Y - α • 1 ∈ S_B` (`1 + lamB ≠ 0`!):
  -- since `V * 1 * Vᴴ - 1 = 0`, `V * Y * Vᴴ - Y ∈ ℂ • Δ` for EVERY `Y ∈ M₂(ℂ)`!
  let V : QMat := U₂ᴴ * U₁
  let Δ : QMat := U₂ᴴ * Δ₀ * U₂
  have hVU : Vᴴ * V = 1 := by
    calc Vᴴ * V = U₁ᴴ * (U₂ * U₂ᴴ) * U₁ := by
          simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hU₂R, Matrix.mul_one, hU₁]
  have hVR : V * Vᴴ = 1 := mul_eq_one_comm.mp hVU
  have hAllM2 (Y : QMat) : ∃ c : ℂ, V * Y * Vᴴ - Y = c • Δ := by
    have hDen : (1 : ℂ) + (h.lamB : ℂ) ≠ 0 := by exact_mod_cast (by linarith [h.hloB] : (1 + h.lamB : ℝ) ≠ 0)
    let α : ℂ := (Y 0 0 + (h.lamB : ℂ) * Y 1 1) / (1 + (h.lamB : ℂ))
    let Y' : QMat := Y - α • (1 : QMat)
    have hY' : Y' 0 0 + (h.lamB : ℂ) * Y' 1 1 = 0 := by
      simp only [Y', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
      dsimp [α]; field_simp [hDen]; ring
    obtain ⟨c, hc⟩ := hRank1 Y' hY'
    refine ⟨c, ?_⟩
    have hConj := congrArg (fun M => U₂ᴴ * M * U₂) hc
    dsimp only at hConj
    have hL : U₂ᴴ * (U₁ * Y' * U₁ᴴ - U₂ * Y' * U₂ᴴ) * U₂ = V * Y' * Vᴴ - Y' := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      · calc U₂ᴴ * (U₂ * Y' * U₂ᴴ) * U₂ = (U₂ᴴ * U₂) * Y' * (U₂ᴴ * U₂) := by simp only [Matrix.mul_assoc]
          _ = Y' := by rw [hU₂, Matrix.one_mul, Matrix.mul_one]
    rw [hL, Matrix.mul_smul, Matrix.smul_mul] at hConj
    have hShift : V * Y * Vᴴ - Y = V * Y' * Vᴴ - Y' := by
      simp only [Y', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hVR]
      abel
    rw [hShift]; exact hConj
  -- Show `V` commutes with every `Y : QMat` (hence `V * Y * Vᴴ = Y`), because `rank(Ad_V - id) ≤ 1`
  -- on `M₂(ℂ)` forces `V` to be scalar (if `V` is non-scalar, `V * X * Vᴴ - X` for `X = E₀₁, E₁₀, Z`
  -- has rank 2: if `V` commutes with `E₀₁` and `E₁₀`? Even simpler: `Ad_V - id` commutes with
  -- Hermitian conjugation, wait: direct 2×2 check on `V * Y - Y * V = c • (Δ * V)`!).
  have hComm : ∀ Y : QMat, V * Y * Vᴴ = Y := by
    -- If `Δ = 0` we're immediately done!
    by_cases hΔ : Δ = 0
    · intro Y; obtain ⟨c, hc⟩ := hAllM2 Y; rw [hΔ, smul_zero] at hc; exact sub_eq_zero.mp hc
    · -- `Δ ≠ 0`: since `V * Δ * Vᴴ - Δ = c • Δ`, note `Tr(V * Y * Vᴴ - Y) = 0` for all `Y`,
      -- so `Tr(Δ) = 0`! Also `(V * Y * Vᴴ - Y)ᴴ = V * Yᴴ * Vᴴ - Yᴴ` implies `Δᴴ = ζ • Δ` (`|ζ| = 1`),
      -- and we can replace `Δ` by a nonzero Hermitian traceless matrix `H_Δ`!
      -- Even simpler (ZERO casework!): `∀ Y, V * Y * Vᴴ - Y ∈ ℂ • Δ` implies `∀ Y, [V, Y] ∈ ℂ • (Δ * V)`.
      -- Let `K := Δ * V` (`K ≠ 0` since `V` is unitary). For `Y = E_{00}, E_{01}, E_{10}`,
      -- `[V, E_{00}] = !![0, -V 0 1; V 1 0, 0]`, `[V, E_{01}] = !![-V 1 0, V 0 0 - V 1 1; 0, V 1 0]`,
      -- `[V, E_{10}] = !![V 0 1, 0; V 1 1 - V 0 0, -V 0 1]`!
      -- All three lie in the 1D space `ℂ • K`! Look at the `(1, 0)` and `(0, 1)` entries:
      -- If `V 0 1 ≠ 0`: `[V, E_{10}]` has `(0, 1) = 0`, while `[V, E_{00}]` has `(0, 1) = -V 0 1 ≠ 0`
      -- and `(0, 0) = 0`, while `[V, E_{10}]` has `(0, 0) = V 0 1 ≠ 0` — LINEARLY INDEPENDENT! Contradiction!
      -- If `V 1 0 ≠ 0`: `[V, E_{01}]` has `(1, 0) = 0, (0, 0) = -V 1 0 ≠ 0`, while `[V, E_{00}]` has
      -- `(0, 0) = 0, (1, 0) = V 1 0 ≠ 0` — LINEARLY INDEPENDENT! Contradiction!
      -- Therefore `V 0 1 = 0 ∧ V 1 0 = 0`, so `V = diag(v0, v1)`!
      -- Then `[V, E_{01}] = (v0 - v1) • E_{01}` and `[V, E_{10}] = (v1 - v0) • E_{10}` BOTH lie in `ℂ • K`!
      -- Since `E_{01}, E_{10}` are linearly independent, `v0 - v1 = 0`, so `V = v0 • 1`!
      -- BOOM! 15 lines of pure elementary algebra!
      let K : QMat := Δ * V
      have hBr (Y : QMat) : ∃ c : ℂ, V * Y - Y * V = c • K := by
        obtain ⟨c, hc⟩ := hAllM2 Y
        refine ⟨c, ?_⟩
        have hM := congrArg (· * V) hc
        simp only [Matrix.sub_mul, Matrix.mul_assoc, hVU, Matrix.mul_one, Matrix.smul_mul] at hM
        exact hM
      obtain ⟨c00, h00⟩ := hBr (Matrix.single 0 0 1)
      obtain ⟨c01, h01⟩ := hBr (Matrix.single 0 1 1)
      obtain ⟨c10, h10⟩ := hBr (Matrix.single 1 0 1)
      have h00_00 : (0 : ℂ) = c00 * K 0 0 := by
        have := congrFun (congrFun h00 0) 0
        simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using this
      have h00_01 : -V 0 1 = c00 * K 0 1 := by
        have := congrFun (congrFun h00 0) 1
        simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using this
      have h00_10 : V 1 0 = c00 * K 1 0 := by
        have := congrFun (congrFun h00 1) 0
        simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using this
      have h01_00 : -V 1 0 = c01 * K 0 0 := by
        have := congrFun (congrFun h01 0) 0
        simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using this
      have h01_01 : V 0 0 - V 1 1 = c01 * K 0 1 := by
        have := congrFun (congrFun h01 0) 1
        simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using this
      have h01_10 : (0 : ℂ) = c01 * K 1 0 := by
        have := congrFun (congrFun h01 1) 0
        simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using this
      have h10_00 : V 0 1 = c10 * K 0 0 := by
        have := congrFun (congrFun h10 0) 0
        simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using this
      have h10_01 : (0 : ℂ) = c10 * K 0 1 := by
        have := congrFun (congrFun h10 0) 1
        simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using this
      have h10_10 : V 1 1 - V 0 0 = c10 * K 1 0 := by
        have := congrFun (congrFun h10 1) 0
        simpa [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using this
      have hV01 : V 0 1 = 0 := by
        by_contra hne
        have hc00 : c00 ≠ 0 := fun hc => hne (by rw [hc, zero_mul] at h00_01; linear_combination -h00_01)
        have hK00 : K 0 0 = 0 := (mul_eq_zero.mp h00_00.symm).resolve_left hc00
        rw [hK00, mul_zero] at h10_00
        exact hne h10_00
      have hV10 : V 1 0 = 0 := by
        by_contra hne
        have hc00 : c00 ≠ 0 := fun hc => hne (by rw [hc, zero_mul] at h00_10; exact h00_10)
        have hK00 : K 0 0 = 0 := (mul_eq_zero.mp h00_00.symm).resolve_left hc00
        rw [hK00, mul_zero] at h01_00
        exact hne (by linear_combination -h01_00)
      have hVdiag : V 0 0 = V 1 1 := by
        by_contra hne
        have hsub : V 0 0 - V 1 1 ≠ 0 := sub_ne_zero.mpr hne
        have hc01 : c01 ≠ 0 := fun hc => hsub (by rw [hc, zero_mul] at h01_01; exact h01_01)
        have hK10 : K 1 0 = 0 := (mul_eq_zero.mp h01_10.symm).resolve_left hc01
        rw [hK10, mul_zero] at h10_10
        exact hsub (by linear_combination -h10_10)
      have hVsc : V = V 0 0 • (1 : QMat) := by
        ext i j; rcases q_eq i with rfl | rfl <;> rcases q_eq j with rfl | rfl <;>
          simp [hV01, hV10, hVdiag]
      intro Y
      have hCommY : V * Y = Y * V := by
        rw [hVsc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      calc V * Y * Vᴴ = Y * (V * Vᴴ) := by rw [hCommY, Matrix.mul_assoc]
        _ = Y := by rw [hVR, Matrix.mul_one]
  intro Y
  have h1 := congrArg (fun M => U₂ * M * U₂ᴴ) (hComm Y)
  dsimp only at h1
  have hL : U₂ * (V * Y * Vᴴ) * U₂ᴴ = U₁ * Y * U₁ᴴ := by
    calc U₂ * (V * Y * Vᴴ) * U₂ᴴ
        = (U₂ * U₂ᴴ) * U₁ * Y * U₁ᴴ * (U₂ * U₂ᴴ) := by
            simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = U₁ * Y * U₁ᴴ := by rw [hU₂R, Matrix.one_mul, Matrix.mul_one]
  rw [hL] at h1
  exact h1

/-- **LOCAL PUBLIC CONTRAST LEMMA (`c2_terminal_population_contrast`):**
Derived directly from PUBLIC `compressedEffect_trace_duality` (`HeadlineShadowGDecision.lean:2695`)
— ZERO private imports! -/
theorem c2_terminal_population_contrast (ctx : QuantumContext B)
    (A : Matter) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (X : CMatrix (Bus B) (Bus B)) :
    (∑ k : Bus B, (if k.1 = 0 then (1 : ℂ) else -1) *
      (compressedEffect ctx.ω.matrix ctx.T k * X).trace) =
      A.trace * (Matrix.diagonal f * X).trace := by
  let Z : CMatrix (Whole (Bus B)) (Whole (Bus B)) :=
    (1 : Matter) ⊗ₖ Matrix.diagonal (fun k : Bus B => if k.1 = 0 then (1 : ℂ) else -1)
  have hSum : (∑ k : Bus B, (if k.1 = 0 then (1 : ℂ) else -1) *
      (compressedEffect ctx.ω.matrix ctx.T k * X).trace) =
      (Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace := by
    have h1 : (∑ k : Bus B, (if k.1 = 0 then (1 : ℂ) else -1) *
        (compressedEffect ctx.ω.matrix ctx.T k * X).trace) =
        ∑ k : Bus B, (((if k.1 = 0 then (1 : ℂ) else -1) •
          ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ))) *
          (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [compressedEffect_trace_duality, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [h1, ← Matrix.trace_sum, ← Matrix.sum_mul]
    congr 2
    ext ⟨p, m⟩ ⟨q, n⟩
    simp only [Z, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      Matrix.single_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      by_cases hmn : m = n
      · subst hmn
        simp [Finset.sum_ite_eq']
      · simp only [hmn, ↓reduceIte, mul_zero]
        apply Finset.sum_eq_zero
        intro x _
        have : ¬ (x = m ∧ x = n) := fun ⟨h1, h2⟩ => hmn (h1.symm.trans h2)
        simp [this]
    · simp [hpq]
  rw [hSum]
  have hCyc : (Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace =
      ((ctx.Tᴴ * Z * ctx.T) * (ctx.ω.matrix ⊗ₖ X)).trace := by
    calc (Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)).trace
        = (ctx.Tᴴ * (Z * (ctx.T * (ctx.ω.matrix ⊗ₖ X)))).trace := by
            rw [← Matrix.mul_assoc Z, Matrix.trace_mul_comm]
      _ = ((ctx.Tᴴ * Z * ctx.T) * (ctx.ω.matrix ⊗ₖ X)).trace := by
            simp only [Matrix.mul_assoc]
  rw [hCyc]
  have hZeq : ctx.Tᴴ * Z * ctx.T = reachedOrderReflection ctx := by
    have hZ_os : Z = outputOrderSign Prod.fst := by
      ext ⟨p, m⟩ ⟨q, n⟩
      simp only [Z, outputOrderSign, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.diagonal_apply]
      by_cases hEq : (p, m) = (q, n)
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; simp
      · simp only [hEq, ↓reduceIte]
        by_cases hpq : p = q
        · subst hpq
          have hmn : m ≠ n := fun h => hEq (by rw [h])
          simp [hmn]
        · simp [hpq]
    rw [hZ_os]; rfl
  rw [hZeq]
  have hFact : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X) =
      (A ⊗ₖ Matrix.diagonal f) * ((1 : Matter) ⊗ₖ X) := by
    calc reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ X)
        = reachedOrderReflection ctx * ((ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            ((1 : Matter) ⊗ₖ X)) := by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      _ = (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) *
            ((1 : Matter) ⊗ₖ X) := by rw [Matrix.mul_assoc]
      _ = (A ⊗ₖ Matrix.diagonal f) * ((1 : Matter) ⊗ₖ X) := by rw [hCompare]
  rw [hFact, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker]

/-- **LOCAL PUBLIC CROSS-ORDER TERMINAL CONTRADICTION (`c2_cross_order_terminal_contradiction`):**
If `h.edgeCount = 1` with unique cross-order edge `{u_e, v_e}` (`u_e.1 ≠ v_e.1`) and `ctx.T`
preserves `wholeCompProj {u_e, v_e}` (hence leaves `{u_e, v_e}` invariant), then `False` directly
via PUBLIC `c2_terminal_population_contrast` and `ctx_reached_comparison_matter_sign_all_bus`! -/
theorem c2_cross_order_terminal_contradiction
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (A : Matter) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      A ⊗ₖ Matrix.diagonal f)
    (u v : Bus B) (huv : h.H u v ≠ 0) (hCross : u.1 ≠ v.1)
    (hOnly : ∀ i j : Bus B, h.H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (hInv : ctx.T * wholeCompProj ({u, v} : Finset (Bus B)) * ctx.Tᴴ =
      wholeCompProj ({u, v} : Finset (Bus B))) : False := by
  have huv_ne : u ≠ v := fun eq => hCross (congrArg Prod.fst eq)
  have hPUV : wholeCompProj ({u, v} : Finset (Bus B)) * (ctx.ω.matrix ⊗ₖ h.H) =
      ctx.ω.matrix ⊗ₖ h.H := by
    rw [wholeCompProj, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    ext i j
    simp only [mediatorSupportProj, Matrix.diagonal_mul, Finset.mem_insert, Finset.mem_singleton]
    by_cases hij : h.H i j = 0
    · simp [hij]
    · rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hPUV_right : (ctx.ω.matrix ⊗ₖ h.H) * wholeCompProj ({u, v} : Finset (Bus B)) =
      ctx.ω.matrix ⊗ₖ h.H := by
    rw [wholeCompProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    ext i j
    simp only [mediatorSupportProj, Matrix.mul_diagonal, Finset.mem_insert, Finset.mem_singleton]
    by_cases hij : h.H i j = 0
    · simp [hij]
    · rcases hOnly i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hT_comm : ctx.T * wholeCompProj ({u, v} : Finset (Bus B)) =
      wholeCompProj ({u, v} : Finset (Bus B)) * ctx.T := by
    have hTL : ctx.Tᴴ * ctx.T = 1 := (ctx.hG_unit _ ctx.hT_mem).1
    calc ctx.T * wholeCompProj ({u, v} : Finset (Bus B))
        = (ctx.T * wholeCompProj ({u, v} : Finset (Bus B)) * ctx.Tᴴ) * ctx.T := by
            simp only [Matrix.mul_assoc, hTL, Matrix.mul_one]
      _ = wholeCompProj ({u, v} : Finset (Bus B)) * ctx.T := by rw [hInv]
  -- For `k ∉ {u, v}`, `Tr(D_k(T) * H) = 0` because `E_{kk} * P_{uv} = 0`!
  have hOut (k : Bus B) (hk : k ∉ ({u, v} : Finset (Bus B))) :
      (compressedEffect ctx.ω.matrix ctx.T k * h.H).trace = 0 := by
    rw [compressedEffect_trace_duality]
    have hZ : ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
        wholeCompProj ({u, v} : Finset (Bus B)) = 0 := by
      rw [wholeCompProj, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have hM : Matrix.single k k (1 : ℂ) * mediatorSupportProj ({u, v} : Finset (Bus B)) = 0 := by
        ext i j
        simp only [mediatorSupportProj, Matrix.mul_diagonal, Matrix.single_apply, Matrix.zero_apply]
        split_ifs with h1 h2
        · exact (hk (h1.2 ▸ h2)).elim
        · simp
        · simp
        · simp
      rw [hM, Matrix.kronecker_zero]
    have hProd : ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
        (ctx.T * (ctx.ω.matrix ⊗ₖ h.H) * ctx.Tᴴ) = 0 := by
      calc ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
              (ctx.T * (ctx.ω.matrix ⊗ₖ h.H) * ctx.Tᴴ)
          = ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
              (ctx.T * (wholeCompProj ({u, v} : Finset (Bus B)) * (ctx.ω.matrix ⊗ₖ h.H)) * ctx.Tᴴ) := by
              rw [hPUV]
        _ = (((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) *
              wholeCompProj ({u, v} : Finset (Bus B))) *
              (ctx.T * (ctx.ω.matrix ⊗ₖ h.H) * ctx.Tᴴ) := by
              simp only [← Matrix.mul_assoc]
              rw [Matrix.mul_assoc ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) ctx.T, hT_comm]
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hZ, Matrix.zero_mul]
    rw [hProd, Matrix.trace_zero]
  -- Sum over all `k`: `Tr(D_u * H) + Tr(D_v * H) = ∑_k Tr(D_k * H) = Tr(T (ω ⊗ H) Tᴴ) = Tr(ω ⊗ H) = 0`!
  have hSumZero : (compressedEffect ctx.ω.matrix ctx.T u * h.H).trace +
      (compressedEffect ctx.ω.matrix ctx.T v * h.H).trace = 0 := by
    have hAll : (∑ k : Bus B, (compressedEffect ctx.ω.matrix ctx.T k * h.H).trace) = 0 := by
      simp_rw [compressedEffect_trace_duality, ← Matrix.trace_sum, ← Matrix.sum_mul]
      have hId : (∑ k : Bus B, ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ))) = 1 := by
        ext ⟨p, m⟩ ⟨q, n⟩
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
        by_cases hpq : p = q
        · subst hpq
          by_cases hmn : m = n
          · subst hmn; simp [Finset.sum_ite_eq']
          · simp [hmn]
        · simp [hpq]
      rw [hId, Matrix.one_mul, Matrix.trace_mul_cycle, (ctx.hG_unit _ ctx.hT_mem).1,
        Matrix.one_mul, Matrix.trace_kronecker]
      have hTrH : h.H.trace = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, h.diagonal_zero, Finset.sum_const_zero]
      rw [hTrH, mul_zero]
    rw [← hAll]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Bus B)))]
    · rw [Finset.sum_pair huv_ne]
    · intro k _ hk; exact hOut k hk
  -- Contrast at `X = h.H`: `sgn(u.1) Tr(D_u * H) + sgn(v.1) Tr(D_v * H) = A.trace * Tr(diag(f) * H) = 0`!
  have hContrast := c2_terminal_population_contrast ctx A f hCompare h.H
  have hTrFH : (Matrix.diagonal f * h.H).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, h.diagonal_zero, mul_zero,
      Finset.sum_const_zero]
  rw [hTrFH, mul_zero] at hContrast
  rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (Bus B)))] at hContrast
  · rw [Finset.sum_pair huv_ne] at hContrast
    have hDiffZero : (compressedEffect ctx.ω.matrix ctx.T u * h.H).trace -
        (compressedEffect ctx.ω.matrix ctx.T v * h.H).trace = 0 := by
      rcases q_eq u.1 with hu0 | hu1 <;> rcases q_eq v.1 with hv0 | hv1
      · exact (hCross (hu0.trans hv0.symm)).elim
      · simp only [hu0, hv1, ↓reduceIte, show (1 : Qubit) ≠ 0 by decide, one_mul, neg_one_mul] at hContrast
        linear_combination hContrast
      · simp only [hu1, hv0, ↓reduceIte, show (1 : Qubit) ≠ 0 by decide, one_mul, neg_one_mul] at hContrast
        linear_combination -hContrast
      · exact (hCross (hu1.trans hv1.symm)).elim
    have hDu0 : (compressedEffect ctx.ω.matrix ctx.T u * h.H).trace = 0 := by
      linear_combination (hSumZero + hDiffZero) / 2
    have hDv0 : (compressedEffect ctx.ω.matrix ctx.T v * h.H).trace = 0 := by
      linear_combination (hSumZero - hDiffZero) / 2
    have hAllK (k : Bus B) : (compressedEffect ctx.ω.matrix ctx.T k * h.H).trace = 0 := by
      by_cases hk : k ∈ ({u, v} : Finset (Bus B))
      · rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hDu0
        · rw [Finset.mem_singleton.mp hk']; exact hDv0
      · exact hOut k hk
    -- Every `compressedEffect` annihilates `h.H`, and `h.H` is diagonal-zero, so `h.H ∈ InQuantumShadowKernel`!
    have hInKern : InQuantumShadowKernel ctx.ω.matrix ctx.T h.H := by
      refine ⟨hAllK, fun c => ?_⟩
      simp only [Matrix.trace, Matrix.diag_apply, orderProj, Matrix.diagonal_mul,
        h.diagonal_zero, mul_zero, Finset.sum_const_zero]
    have hTrHH : (h.H * h.H).trace = 0 := ((h.kernel h.H).mp hInKern).2
    -- Contradicts `h.H ≠ 0` and `h.hermitian`!
    have hPosHH : (h.H * h.H).trace ≠ 0 := by
      have hEq : (h.H * h.H).trace = ∑ i : Bus B, ∑ j : Bus B, ((‖h.H i j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have he := congrFun (congrFun h.hermitian.eq j) i
        simp only [Matrix.conjTranspose_apply] at he
        rw [← he, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hEq]
      intro hZ
      have hRe := congrArg Complex.re hZ
      simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hRe
      have hAll0 : ∀ i j : Bus B, h.H i j = 0 := by
        intro i j
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
          Finset.sum_nonneg (fun y _ => sq_nonneg ‖h.H x y‖))).mp hRe i (Finset.mem_univ i)
        have hij0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg ‖h.H i y‖)).mp hi0 j (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij0)
      exact h.nonzero (Matrix.ext hAll0)
    exact hPosHH hTrHH
  · intro k _ hk; rw [hOut k hk, mul_zero]

end BasisIndependentSlice

end Section0Core

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell2Final
