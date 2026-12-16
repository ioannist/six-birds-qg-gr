import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16UncondClose

/-!
# Lean-Proved Word-Independent 2-Cell Finite Exhaustive Partition for `V2.V.ROWS.Q.3.G16`

Imports ONLY frozen Module #181 (`HeadlineShadowGQuantumB2R3G16UncondClose.lean`)
with ZERO edits to any frozen upstream module and ZERO extra axioms.

Establishes a frozen, word-independent, pairwise-disjoint 2-cell exhaustive Bob-slice partition
on the exact original strict-B2 `r = 3` `V2.V.ROWS.Q.3.G16` domain (with ZERO prior `hBobSlice`
assumption — derived constructively via Site-B local unitary gauge normalization
`ctxConjLocalAB_r3 ctx 1 UB`, which preserves Site-A's equatorial slice `hSlice`, the phase graph
`H`, `hKern`, the G16 witness gate `g` (`IsR3G16Gate`), and literal word admissibility!):
- `G16_C1_TILTED_B`:     `∃ lam : ℝ, -1 < lam ∧ lam < 0 ∧ ∀ Y, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 + lam * Y 1 1 = 0`
- `G16_C2_EQUATORIAL_B`: `∀ Y, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 + (-1 : ℝ) * Y 1 1 = 0`

Discharging both whole-cell obligations proves `False` and the native exclusion
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` unconditionally across
the entire original `V2.V.ROWS.Q.3.G16` domain (arbitrary finite bus `B`, arbitrary literal word
`word`, arbitrary number of 2-vertex components).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16FinitePartition

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3G16Close
open HeadlineShadowGQuantumB2R3G16Uncond HeadlineShadowGQuantumB2R3G16CloseAll
open HeadlineShadowGQuantumB2R3G16TiltedUncond
open HeadlineShadowGQuantumB2R3G16MatchingClose
open HeadlineShadowGQuantumB2R3G16UncondClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)

/-- Cell `G16_C1_TILTED_B`: Site-B slice is strictly tilted (`-1 < lam < 0`). -/
def G16Cell_TiltedB (ctx : QuantumContext B) : Prop :=
  ∃ lam : ℝ, -1 < lam ∧ lam < 0 ∧
    ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 + (lam : ℂ) * Y 1 1 = 0

/-- Cell `G16_C2_EQUATORIAL_B`: Site-B slice is equatorial (`lam = -1`). -/
def G16Cell_EquatorialB (ctx : QuantumContext B) : Prop :=
  ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0

/-- **Pairwise Disjointness of the 2 Word-Independent Bob-Slice Cells:** -/
theorem g16_two_bob_slice_cells_disjoint (ctx : QuantumContext B) :
    ¬ (G16Cell_TiltedB ctx ∧ G16Cell_EquatorialB ctx) := by
  rintro ⟨⟨lam, hlo, _, hTilt⟩, hEq⟩
  have h1Mem : (1 : QMat) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix := by
    rw [hEq]; simp
  have h0 := (hTilt 1).mp h1Mem
  simp only [Matrix.one_apply_eq] at h0
  have hRe := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, mul_one, Complex.zero_re] at hRe
  linarith

omit [Nonempty B] in
/-- Helper: local conjugation of `localCircuit` by `localLetterConjAB UA UB`. -/
private lemma localCircuit_map_conjAB
    (UA UB : QMat) (hUA : UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) (hUB : UBᴴ * UB = 1 ∧ UB * UBᴴ = 1)
    (word : List (LocalLetter B)) :
    localCircuit (word.map (localLetterConjAB UA UB)) =
      ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix M M)) * localCircuit word *
        ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix M M))ᴴ := by
  let V : CMatrix (Whole M) (Whole M) := (UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix M M)
  have hV_unit : Vᴴ * V = 1 ∧ V * Vᴴ = 1 := by
    constructor
    · simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hUA.1, hUB.1,
        Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    · simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hUA.2, hUB.2,
        Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  induction word with
  | nil =>
    change 1 = V * 1 * Vᴴ
    rw [Matrix.mul_one, hV_unit.2]
  | cons l tl ih =>
    simp only [List.map_cons, localCircuit]
    rw [ih, localLetterConjAB_toMatrix UA UB hUA hUB l]
    change (V * localCircuit tl * Vᴴ) * (V * l.toMatrix * Vᴴ) =
      V * (localCircuit tl * l.toMatrix) * Vᴴ
    calc (V * localCircuit tl * Vᴴ) * (V * l.toMatrix * Vᴴ)
        = V * localCircuit tl * ((Vᴴ * V) * l.toMatrix) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (localCircuit tl * l.toMatrix) * Vᴴ := by
          rw [hV_unit.1, Matrix.one_mul]; simp only [Matrix.mul_assoc]

/-- **Exhaustiveness of the 2-Cell Bob-Slice Partition Under Site-B Local Gauge Normalization:**
For ANY strict-B2 `r = 3` `G16` context (`hr3 : finrank (sliceSubspaceA_r3 ctx.ω.matrix) = 3`,
ZERO prior `hBobSlice` assumption!), there exists a Site-B local unitary `UB` whose conjugated
context `ctx'` preserves `H`, `hKern`, `hSlice`, `hr3`, the exact same G16 witness gate `g`,
admits a literal conjugated word `word'` with `localCircuit word' = ctx'.T`, and satisfies
either `G16Cell_TiltedB ctx'` or `G16Cell_EquatorialB ctx'`. -/
theorem g16_r3_bob_slice_local_gauge_exhaustive
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) :
    ∃ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 ∧
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 ∧
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) ∧
      localCircuit word' = ctx'.T ∧
      (G16Cell_TiltedB ctx' ∨ G16Cell_EquatorialB ctx') := by
  have hr3B : Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) = 3 := by
    change Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix)) = 3
    rw [finrank_sliceSubspaceA_r3_swap, hr3]
  obtain ⟨UB, lamB, hUB, hlamB_ge, hlamB_lt, hKerB⟩ := r3_exists_indefinite_kernel_A ctx.swap.ω hr3B
  have h1U : (1 : QMat)ᴴ * 1 = 1 ∧ (1 : QMat) * (1 : QMat)ᴴ = 1 := by simp
  let ctx' := ctxConjLocalAB_r3 ctx 1 UB h1U hUB
  have hProps := ctxConjLocalAB_r3_props ctx 1 UB h1U hUB
  have hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 :=
    fun X => (hProps.1 X).trans (hKern X)
  have hSlice' : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0 := by
    intro Y
    have hA := hProps.2.2.2.1 Y
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hA
    exact hA.trans (hSlice Y)
  have hr3' : Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 := by
    rw [hProps.2.2.1, hr3]
  have hr2' : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) := by omega
  have hg' : localLiftA g ∈ ctx'.G := by
    change (((1 : QMat) ⊗ₖ UB) ⊗ₖ (1 : CMatrix M M))ᴴ * localLiftA g *
      (((1 : QMat) ⊗ₖ UB) ⊗ₖ (1 : CMatrix M M)) ∈ ctx.G
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_one,
      Matrix.mul_assoc, localLiftA_comm_siteB g UB, ← Matrix.mul_assoc]
    have hInv : (((1 : QMat) ⊗ₖ UBᴴ) ⊗ₖ (1 : CMatrix M M)) *
        (((1 : QMat) ⊗ₖ UB) ⊗ₖ (1 : CMatrix M M)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUB.1,
        Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    rw [hInv, Matrix.one_mul]
    exact hg
  have hG' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 := by
    rcases r3_ge3_oneSite_dichotomy ctx' hr2' H hH hDiag hNe hKern' hSlice' c hc g hg' with hD | hG16'
    · exfalso
      obtain ⟨v₁, v₂, v₃, _, _, _, _, hcK3, _, _⟩ := hG
      let hF := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
      let hF' := r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg'
      have hZero' : hF'.1.cK v₃ = 0 := (hD v₃).1
      obtain ⟨i, j, hij⟩ : ∃ i j : M, H i j ≠ 0 := by
        by_contra hAll; push_neg at hAll; exact hNe (Matrix.ext hAll)
      have hne : i ≠ j := fun eq => hij (eq ▸ hDiag i)
      have hAeq : hF.1.A v₃ i j = hF'.1.A v₃ i j := by rw [hF.2.1, hF'.2.1]
      have hEeq : hF.1.E v₃ i j = hF'.1.E v₃ i j := by rw [hF.2.2.2, hF'.2.2.2]
      have hK1 := congrFun (congrFun (hF.1.hK v₃) i) j
      have hK2 := congrFun (congrFun (hF'.1.hK v₃) i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne,
        Matrix.smul_apply, smul_eq_mul, zero_add] at hK1 hK2
      rw [hAeq, hEeq, hK2, hZero'] at hK1
      have hZero : hF.1.cK v₃ = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (by simpa using hK1.symm)).resolve_right hij)
      exact hcK3 hZero
    · exact hG16'
  let word' : List (LocalLetter B) := word.map (localLetterConjAB 1 UB)
  have hWord' : ∀ l ∈ word', l.toMatrix ∈ ctx'.G := (hProps.2.2.2.2.2 word hWord).1
  have hT' : localCircuit word' = ctx'.T := by
    rw [localCircuit_map_conjAB 1 UB h1U hUB word, hT]
    rfl
  have hSliceB_lam : ∀ Z : QMat, Z ∈ sliceSubspaceA_r3 ctx'.swap.ω.matrix ↔
      Z 0 0 + (lamB : ℂ) * Z 1 1 = 0 := by
    have hr3B' : Module.finrank ℂ (sliceSubspaceA_r3 ctx'.swap.ω.matrix) = 3 := by
      change Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx'.ω.matrix)) = 3
      rw [finrank_sliceSubspaceA_r3_swap, hr3']
    let φ : QMat →ₗ[ℂ] ℂ :=
      { toFun := fun Z => Z 0 0 + (lamB : ℂ) * Z 1 1
        map_add' := fun Z₁ Z₂ => by simp only [Matrix.add_apply]; ring
        map_smul' := fun r Z => by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hLe : sliceSubspaceA_r3 ctx'.swap.ω.matrix ≤ LinearMap.ker φ := by
      intro Z hZ
      have hZ0 := (hProps.2.2.2.2.1 Z).mp hZ
      have h0 := hKerB (UBᴴ * Z * UB) hZ0
      have hEq : UB * (UBᴴ * Z * UB) * UBᴴ = Z := by
        simp only [Matrix.mul_assoc, hUB.2, Matrix.mul_one]
        rw [← Matrix.mul_assoc UB UBᴴ, hUB.2, Matrix.one_mul]
      simpa [φ, hEq] using h0
    have hSurj : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]; intro z _
      refine ⟨Matrix.single 0 0 z, ?_⟩
      simp [φ]
    have hRN := LinearMap.finrank_range_add_finrank_ker φ
    have hDim4 : Module.finrank ℂ QMat = 4 := by
      rw [Module.finrank_matrix]; simp
    have hRkRg : Module.finrank ℂ (LinearMap.range φ) = 1 := by
      rw [hSurj, finrank_top, Module.finrank_self]
    have hRkKer : Module.finrank ℂ (LinearMap.ker φ) = 3 := by omega
    have hEqSub : sliceSubspaceA_r3 ctx'.swap.ω.matrix = LinearMap.ker φ :=
      Submodule.eq_of_le_of_finrank_eq hLe (by rw [hr3B', hRkKer])
    intro Z; rw [hEqSub]; rfl
  have hCell : G16Cell_TiltedB ctx' ∨ G16Cell_EquatorialB ctx' := by
    by_cases hLamEq : lamB = -1
    · exact Or.inr (by simpa [G16Cell_EquatorialB, hLamEq] using hSliceB_lam)
    · exact Or.inl ⟨lamB, lt_of_le_of_ne hlamB_ge (Ne.symm hLamEq), hlamB_lt, hSliceB_lam⟩
  exact ⟨ctx', hKern', hSlice', hg', word', hr3', hG', hWord', hT', hCell⟩

/-- **Frozen Exhaustive 2-Cell Partition Return for `V2.V.ROWS.Q.3.G16` (`False`):**
On the exact original strict-B2 `r = 3` `G16` domain (arbitrary finite bus `B`, arbitrary literal
word `word`, ZERO prior `hBobSlice` assumption, ZERO `hAliceGood4`, ZERO `hNoEqBSplit`),
discharging the two word-independent Bob-slice cells `G16_C1_TILTED_B` and `G16_C2_EQUATORIAL_B`
proves `False` unconditionally across the entire leaf. -/
theorem r3_g16_exhaustive_bob_slice_partition
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hC1_TiltedB : ∀ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 →
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 →
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      localCircuit word' = ctx'.T →
      G16Cell_TiltedB ctx' → False)
    (hC2_EquatorialB : ∀ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 →
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 →
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      localCircuit word' = ctx'.T →
      G16Cell_EquatorialB ctx' → False) :
    False := by
  obtain ⟨ctx', hKern', hSlice', hg', word', hr3', hG', hWord', hT', hCell⟩ :=
    g16_r3_bob_slice_local_gauge_exhaustive ctx H hH hDiag hNe hKern hSlice hr3 c hc g hg hG
      word hWord hT
  rcases hCell with hTilt | hEq
  · exact hC1_TiltedB ctx' hKern' hSlice' hg' word' hr3' hG' hWord' hT' hTilt
  · exact hC2_EquatorialB ctx' hKern' hSlice' hg' word' hr3' hG' hWord' hT' hEq

/-- **Native `1/100, 1/1000` Exhaustive 2-Cell Partition Wrapper for `V2.V.ROWS.Q.3.G16`:** -/
theorem quantum_strict_b2_r3_g16_exhaustive_bob_slice_partition (m : Model)
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hC1_TiltedB : ∀ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 →
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 →
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      localCircuit word' = ctx'.T →
      G16Cell_TiltedB ctx' → False)
    (hC2_EquatorialB : ∀ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 →
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 →
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      localCircuit word' = ctx'.T →
      G16Cell_EquatorialB ctx' → False) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_g16_exhaustive_bob_slice_partition ctx H hH hDiag hNe hKern hSlice hr3 c hc g hg hG
    word hWord hT hC1_TiltedB hC2_EquatorialB).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16FinitePartition

namespace SixBirdsQGGR.Verdict

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16FinitePartition

/-- **Frozen Exhaustive 2-Cell Partition Return for `V2.V.ROWS.Q.3.G16` (`1/100, 1/1000`):** -/
theorem g16_2cell_partition
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] (m : Model)
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hC1_TiltedB : ∀ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 →
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 →
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      localCircuit word' = ctx'.T →
      G16Cell_TiltedB ctx' → False)
    (hC2_EquatorialB : ∀ (ctx' : QuantumContext B)
      (hKern' : ∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0)
      (hSlice' : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx'.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
      (hg' : localLiftA g ∈ ctx'.G)
      (word' : List (LocalLetter B)),
      Module.finrank ℂ (sliceSubspaceA_r3 ctx'.ω.matrix) = 3 →
      IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx' H hH hDiag hNe hKern' (-1) hSlice' g hg').1 →
      (∀ l ∈ word', l.toMatrix ∈ ctx'.G) →
      localCircuit word' = ctx'.T →
      G16Cell_EquatorialB ctx' → False) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  quantum_strict_b2_r3_g16_exhaustive_bob_slice_partition
    m ctx H hH hDiag hNe hKern hSlice hr3 c hc g hg hG word hWord hT hC1_TiltedB hC2_EquatorialB

end SixBirdsQGGR.Verdict
