import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MatchingResidual

/-!
# Matching-Image Closure Bridges & Four-Support Transport Pivot for Strict Rank-3 G16

This thin child module imports frozen Module #160
(`HeadlineShadowGQuantumB2R3G16MatchingResidual`) without modifying any frozen
upstream Lean file and establishes:

1. **Exact Cross-Block Pauli Anticommutation Obstruction (`r3_g16_matching_cross_pauli_structure`,
   `r3_g16_matching_cross_anticomm_zero_of_slice_orth`):**
   For any G16 Alice gate `a` and any `H`-closed union `T` of saturated 2-vertex edges,
   `Qproj Tᶜ * aᴴ (pauliZ ⊗ 1) a * Qproj T = 0`, while the `pauliX` and `pauliY` cross-blocks
   factor strictly as `pauliZ ⊗ J_X` and `pauliZ ⊗ J_Y` anticommuting with the saturated phase
   operator (`H_s * J * H_s = -J`). Consequently, conjugating `pauliZ ⊗ J` by any G16 Alice gate
   `g` produces an operator `M = gᴴ (pauliZ ⊗ J) g` that anticommutes with `pauliZ ⊗ 1` (vanishing
   diagonal Site-A blocks), so trace-orthogonality of `M`'s Site-A blocks to `sliceSubspaceA_r3`
   immediately forces `M = 0` and `J = 0`.
2. **Exact Step-2 Coordinate-Projector Collapse (`r3_g16_matching_commute_siteA_coord_proj`):**
   For any G16 Alice gate `a`, any large component `c`, and any 4-vertex set `T` disjoint from
   `compSet c`, if `a * Qproj T * aᴴ = 1_A ⊗ P_M`, then summing `compressedEffect` of `aᴴ` over `T`
   places `P_M ∈ InStrictB2L H`, and orthogonality against an edge in `a(compSet c)` forces `λ = 0`,
   collapsing `P_M = mediatorSupportProj U` for a unique 4-vertex support `U : Finset M`.
3. **Pivoted `Good4` (Four-Support) Terminal Consumer & Unconditional Active-Local Bob / Class-D
   Alice Transport (`r3_g16_terminal_false_of_four_support_transport`,
   `r3_g16_active_local_bob_preserves_good4`, `r3_g16_mixed_fourSupport_uncond_false`,
   `quantum_strict_b2_r3_g16_fourSupport_not_gie`):**
   Motivated by the exact Phase 0A `D_4 = ⟨G, B⟩` kill-criterion counterexample showing that
   `AliceOrbit(S) → AliceOrbit(b(S))` fails from `⟨G, B⟩ + hAnn` alone while 4-vertex coordinate
   projector transport (`Good4`) still holds and routes directly into
   `r3_ge3_g16A_terminal_no_four_label_transport`, this section proves that EVERY active-local Bob
   letter (both Tilted-B and active-local Equatorial-B) unconditionally preserves `Good4` (zero
   `hLarge`, zero `hNoThree`, zero `hLargeImg`), reducing `V2.V.ROWS.Q.3.G16` cleanly to the
   G16-on-matching `Good4` step and the doubly-swapped (`σ₁ = swap`) Equatorial-B split chart.
4. **Exact Doubly-Swapped (`σ₁ = swap`) `sectorGate` Pullback Algebra
   (`r3_g16_swap_sectorGate_pullback`):**
   Establishes the exact 4-block `sectorGate` pullback of `O_A ⊗ S_sw` across all four Site-A
   matrix units `E00, E11, E01, E10` and proves that `K_sw * (Q * Pᴴ)` and `(Q * Pᴴ)ᴴ * K_sw`
   are diagonal unitary matrices.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MatchingClose

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3G16Close
open HeadlineShadowGQuantumB2R3G16Uncond HeadlineShadowGQuantumB2R3G16CloseAll
open HeadlineShadowGQuantumB2R3G16Master HeadlineShadowGQuantumB2R3G16Complete
open HeadlineShadowGQuantumB2R3G16ShadowSum HeadlineShadowGQuantumB2R3G16AllLargeClose
open HeadlineShadowGQuantumB2R3G16CompleteClose HeadlineShadowGQuantumB2R3G16TiltedUncond
open HeadlineShadowGQuantumB2R3G16MixedEqB HeadlineShadowGQuantumB2R3G16LeafClose
open HeadlineShadowGQuantumB2R3G16OrbitClose HeadlineShadowGQuantumB2R3G16ActualBobOrbit
open HeadlineShadowGQuantumB2R3G16MatchingResidual

open private kronecker_support_diagonal compSet_map_edge_permutation
  exists_two_neighbors_in_large_component from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private whole_siteA_transport whole_siteB_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private phaseBasis phaseBasis_spec phaseBasis_entry sectorGate
  unit_diagonal anti_diagonal_pair anti_diagonal_product_diagonal qubit_cases from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
open private Matching EdgePair matching_map g16_image_shape from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
open private tiltedBob_columns bob_projector_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedUncond
open private e1Vec e2Vec e3Vec pauliVec_e1 pauliVec_e2 pauliVec_e3 herm_entry_ne_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "PMat" => CMatrix Path Path
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation "FrameIndex" => Qubit × Qubit × Qubit
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

/-! ## Section 1: Exact Cross-Block Pauli Anticommutation Obstruction -/

section MatchingCrossPauliAnticomm

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

private lemma pauliZ_mul_pauliX_mul_pauliZ :
    (pauliZ : QMat) * pauliX * pauliZ = -pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]

private lemma pauliZ_mul_pauliY_mul_pauliZ :
    (pauliZ : QMat) * pauliY * pauliZ = -pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, pauliY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]

private lemma pauliZ_mul_pauliZ_local : (pauliZ : QMat) * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]

include hDiag hNe hKern hSlice hr in
/-- **Exact Cross-Block Pauli Factorization & Anticommutation Structure:**
For ANY G16 Alice gate `a` and ANY `H`-closed set `T : Finset M` of saturated matching vertices
(every `x ∈ T` has a unique partner `y ∈ T` with `‖(F_a.cK e3Vec / 2) * H x y‖ = 1`),
the cross-block between `T` and `Tᶜ` of `aᴴ * (pauliVec v ⊗ 1_M) * a`:
1. vanishes identically for `v = e3Vec` (`pauliZ`),
2. factors strictly as `pauliZ ⊗ J_X` and `pauliZ ⊗ J_Y` for `v = e1Vec, e2Vec`
   (zero `B`, `E = -A`), and
3. whenever `y ∉ T` is also saturated under `a` (`(aᴴ (pauliZ ⊗ 1) a)` acts as `1_A ⊗ H_s`
   on row `y` and column `x`), satisfies the exact anticommutation law
   `(H_s * J_X * H_s) y x = - J_X y x` and `(H_s * J_Y * H_s) y x = - J_Y y x`. -/
theorem r3_g16_matching_cross_pauli_structure
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (T : Finset M)
    (hClosed : ∀ x ∈ T, ∀ y ∉ T, H y x = 0)
    (hSatT : ∀ x ∈ T, ∃ y ∈ T, x ≠ y ∧
      let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1
      ‖(((F.cK e3Vec / 2 : ℝ) : ℂ) * H x y)‖ = 1) :
    let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1
    let JX : CMatrix M M := fun y x => if y ∉ T ∧ x ∈ T then F.A e1Vec y x else 0
    let JY : CMatrix M M := fun y x => if y ∉ T ∧ x ∈ T then F.A e2Vec y x else 0
    (∀ y ∉ T, ∀ x ∈ T, ∀ r s : Qubit,
      (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) (r, y) (s, x) = 0) ∧
    (∀ y ∉ T, ∀ x ∈ T, ∀ r s : Qubit,
      (aᴴ * (pauliX ⊗ₖ (1 : CMatrix M M)) * a) (r, y) (s, x) = pauliZ r s * JX y x) ∧
    (∀ y ∉ T, ∀ x ∈ T, ∀ r s : Qubit,
      (aᴴ * (pauliY ⊗ₖ (1 : CMatrix M M)) * a) (r, y) (s, x) = pauliZ r s * JY y x) := by
  let Fpkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha
  let F := Fpkg.1
  dsimp only
  obtain ⟨hc1, hc2, _, _⟩ := r3_g16_xy_cK_DK_zero ctx H hH hDiag hNe hKern hSlice hr c hc a ha hA
  have hZzero : ∀ y ∉ T, ∀ x ∈ T, ∀ r s : Qubit,
      (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) (r, y) (s, x) = 0 := by
    intro y hy x hx r s
    obtain ⟨z, hzT, hxz, hSat⟩ := hSatT x hx
    have hExact := r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice a ha x z hxz hSat
    have hyz : y ≠ z := fun h => hy (h ▸ hzT)
    have hAxy : F.A e3Vec x y = 0 := (hExact.2.2.1 y hyz).1
    have hExy : F.E e3Vec x y = 0 := (hExact.2.2.1 y hyz).2
    have hAyx : F.A e3Vec y x = 0 := by
      have hh : F.A e3Vec y x = star (F.A e3Vec x y) :=
        (congrFun (congrFun (F.A_herm e3Vec).eq y) x).symm
      rw [hh, hAxy, star_zero]
    have hEyx : F.E e3Vec y x = 0 := by
      have hh : F.E e3Vec y x = star (F.E e3Vec x y) :=
        (congrFun (congrFun (F.E_herm e3Vec).eq y) x).symm
      rw [hh, hExy, star_zero]
    have hByx : F.B e3Vec y x = 0 := (hExact.2.2.2 y).2
    have hBxy : F.B e3Vec x y = 0 := (hExact.2.2.2 y).1
    have hHermPauli (v : Fin 3 → ℝ) :
        (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a).IsHermitian := by
      have hPv : (pauliVec v).IsHermitian := by
        rw [Matrix.IsHermitian]
        ext p q; fin_cases p <;> fin_cases q <;>
          simp [pauliVec, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, Matrix.add_apply]
      rw [Matrix.IsHermitian]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPv.eq, Matrix.mul_assoc]
    rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
    · rw [← pauliVec_e3, ← Fpkg.2.1]; exact hAyx
    · rw [← pauliVec_e3, ← Fpkg.2.2.1]; exact hByx
    · rw [← pauliVec_e3]
      have hSym := congrFun (congrFun (hHermPauli e3Vec).eq (1, y)) (0, x)
      change star ((aᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * a) (0, x) (1, y)) =
        (aᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * a) (1, y) (0, x) at hSym
      rw [← hSym, ← Fpkg.2.2.1, hBxy, star_zero]
    · rw [← pauliVec_e3, ← Fpkg.2.2.2]; exact hEyx
  have hXY_blk (v : Fin 3 → ℝ) (hcv : F.cK v = 0)
      (y : M) (hy : y ∉ T) (x : M) (hx : x ∈ T) (r s : Qubit) :
      (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) (r, y) (s, x) =
        pauliZ r s * F.A v y x := by
    have hyx : y ≠ x := fun h => hy (h ▸ hx)
    have hHyx : H y x = 0 := hClosed x hx y hy
    have hHxy : H x y = 0 := by
      have hh : H x y = star (H y x) := (congrFun (congrFun hH.eq x) y).symm
      rw [hh, hHyx, star_zero]
    have hByx : F.B v y x = 0 := by
      rw [F.hB v]
      simp [Matrix.add_apply, Matrix.diagonal_apply_ne _ hyx, Matrix.smul_apply, hHyx]
    have hBxy : F.B v x y = 0 := by
      rw [F.hB v]
      simp [Matrix.add_apply, Matrix.diagonal_apply_ne _ hyx.symm, Matrix.smul_apply, hHxy]
    have hEyx : F.E v y x = -(F.A v y x) := by
      have hk := congrFun (congrFun (F.hK v) y) x
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        Matrix.diagonal_apply_ne _ hyx, zero_add, hcv, Complex.ofReal_zero, zero_mul,
        Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hk
      linear_combination hk
    have hHermPauli : (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a).IsHermitian := by
      have hPv : (pauliVec v).IsHermitian := by
        rw [Matrix.IsHermitian]
        ext p q; fin_cases p <;> fin_cases q <;>
          simp [pauliVec, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, Matrix.add_apply]
      rw [Matrix.IsHermitian]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPv.eq, Matrix.mul_assoc]
    rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
    · rw [← Fpkg.2.1]; simp [pauliZ, Matrix.of_apply]; rfl
    · rw [← Fpkg.2.2.1]; simp [pauliZ, Matrix.of_apply]; exact hByx
    · have hSym := congrFun (congrFun hHermPauli.eq (1, y)) (0, x)
      change star ((aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) (0, x) (1, y)) =
        (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) (1, y) (0, x) at hSym
      rw [← hSym, ← Fpkg.2.2.1]; simp [pauliZ, Matrix.of_apply]; exact hBxy
    · rw [← Fpkg.2.2.2]; simp [pauliZ, Matrix.of_apply]; exact hEyx
  refine ⟨hZzero, ?_, ?_⟩
  · intro y hy x hx r s
    rw [← pauliVec_e1, hXY_blk e1Vec hc1 y hy x hx r s, if_pos ⟨hy, hx⟩]
  · intro y hy x hx r s
    rw [← pauliVec_e2, hXY_blk e2Vec hc2 y hy x hx r s, if_pos ⟨hy, hx⟩]

include hSlice in
/-- **4-Line Pauli Anticommutation Cross-Block Obstruction:**
Let `g : Gate` be any unitary (`gᴴ * g = 1`, `g * gᴴ = 1`) and `H_s : CMatrix M M` be any
mediator operator intertwining `pauliZ ⊗ 1` through `g` (`g * (pauliZ ⊗ 1) = (1 ⊗ H_s) * g`).
For ANY mediator operator `J : CMatrix M M` anticommuting with `H_s` (`H_s * J * H_s = -J`),
the conjugated operator `M0 := gᴴ * (pauliZ ⊗ₖ J) * g`:
1. anticommutes with `pauliZ ⊗ 1` (hence its `(0, 0)` and `(1, 1)` Site-A blocks are identically `0`),
2. therefore, if every Site-A block `fun r s => M0 (r, v) (s, u)` is trace-orthogonal to
   `sliceSubspaceA_r3 ctx.ω.matrix`, then **`M0 = 0` and `J = 0`**! -/
theorem r3_g16_matching_cross_anticomm_zero_of_slice_orth
    (g : Gate) (hgR : g * gᴴ = 1)
    (H_s J : CMatrix M M)
    (hInter : g * (pauliZ ⊗ₖ (1 : CMatrix M M)) = ((1 : QMat) ⊗ₖ H_s) * g)
    (hInterH : (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ = gᴴ * ((1 : QMat) ⊗ₖ H_s))
    (hAnti : H_s * J * H_s = -J) :
    let M0 : Gate := gᴴ * (pauliZ ⊗ₖ J) * g
    ((pauliZ ⊗ₖ (1 : CMatrix M M)) * M0 * (pauliZ ⊗ₖ (1 : CMatrix M M)) = -M0) ∧
    (∀ v u : M, M0 (0, v) (0, u) = 0 ∧ M0 (1, v) (1, u) = 0) ∧
    ((∀ v u : M, ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix →
        ((Matrix.of fun r s : Qubit => M0 (r, v) (s, u)) * Y).trace = 0) →
      M0 = 0 ∧ J = 0) := by
  intro M0
  have hAntiM : (pauliZ ⊗ₖ (1 : CMatrix M M)) * M0 * (pauliZ ⊗ₖ (1 : CMatrix M M)) = -M0 := by
    calc
      (pauliZ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (pauliZ ⊗ₖ J) * g) * (pauliZ ⊗ₖ (1 : CMatrix M M))
          = ((pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * (pauliZ ⊗ₖ J) * (g * (pauliZ ⊗ₖ (1 : CMatrix M M))) := by
              simp only [Matrix.mul_assoc]
      _ = (gᴴ * ((1 : QMat) ⊗ₖ H_s)) * (pauliZ ⊗ₖ J) * (((1 : QMat) ⊗ₖ H_s) * g) := by
              rw [hInterH, hInter]
      _ = gᴴ * (((1 : QMat) ⊗ₖ H_s) * (pauliZ ⊗ₖ J) * ((1 : QMat) ⊗ₖ H_s)) * g := by
              simp only [Matrix.mul_assoc]
      _ = gᴴ * (pauliZ ⊗ₖ (H_s * J * H_s)) * g := by
              simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      _ = gᴴ * (pauliZ ⊗ₖ (-J)) * g := by rw [hAnti]
      _ = -(gᴴ * (pauliZ ⊗ₖ J) * g) := by
              have hNeg : pauliZ ⊗ₖ (-J) = -(pauliZ ⊗ₖ J) := by
                ext ⟨r, y⟩ ⟨s, x⟩; simp [Matrix.kroneckerMap_apply]
              rw [hNeg, Matrix.mul_neg, Matrix.neg_mul]
  have hDiag0 : ∀ v u : M, M0 (0, v) (0, u) = 0 ∧ M0 (1, v) (1, u) = 0 := by
    intro v u
    have hEval (a : Qubit) :
        ((pauliZ ⊗ₖ (1 : CMatrix M M)) * M0 * (pauliZ ⊗ₖ (1 : CMatrix M M))) (a, v) (a, u) =
          M0 (a, v) (a, u) := by
      have hZdiag (p : Qubit × M) (q : Qubit × M) :
          (pauliZ ⊗ₖ (1 : CMatrix M M)) p q =
            if p = q then (if p.1 = 0 then (1 : ℂ) else -1) else 0 := by
        rcases p with ⟨r, y⟩; rcases q with ⟨s, x⟩
        by_cases hrs : r = s <;> by_cases hyx : y = x
        · subst s; subst x; fin_cases r <;> simp [pauliZ, Matrix.kroneckerMap_apply, Matrix.of_apply]
        · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hyx, Prod.mk.injEq, hrs, hyx]
        · fin_cases r <;> fin_cases s <;>
            simp [pauliZ, Matrix.kroneckerMap_apply, Matrix.of_apply, Prod.mk.injEq] at hrs ⊢
        · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hyx, Prod.mk.injEq, hrs, hyx]
      have hMulL : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * M0) (a, v) (a, u) =
          (if a = 0 then (1 : ℂ) else -1) * M0 (a, v) (a, u) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (a, v)]
        · rw [hZdiag]; simp
        · intro k _ hka; rw [hZdiag, if_neg (Ne.symm hka), zero_mul]
        · simp
      rw [Matrix.mul_apply, Finset.sum_eq_single (a, u)]
      · rw [hMulL, hZdiag]; fin_cases a <;> simp
      · intro k _ hka; rw [hZdiag, if_neg hka, mul_zero]
      · simp
    constructor
    · have h0 := congrFun (congrFun hAntiM (0, v)) (0, u)
      rw [hEval 0, Matrix.neg_apply] at h0
      have h2 : (2 : ℂ) * M0 (0, v) (0, u) = 0 := by linear_combination h0
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · have h1 := congrFun (congrFun hAntiM (1, v)) (1, u)
      rw [hEval 1, Matrix.neg_apply] at h1
      have h2 : (2 : ℂ) * M0 (1, v) (1, u) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  refine ⟨hAntiM, hDiag0, ?_⟩
  intro hOrth
  have hM0 : M0 = 0 := by
    ext ⟨r, v⟩ ⟨s, u⟩
    have hZ := (r3_sliceSubspaceA_orth_eq_smul_pauliZ ctx hSlice
      (Matrix.of fun p q : Qubit => M0 (p, v) (q, u)) (hOrth v u)).1
    have h00 : M0 (0, v) (0, u) = 0 := (hDiag0 v u).1
    have hEntry := congrFun (congrFun hZ r) s
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, h00, zero_mul] at hEntry
    exact hEntry
  have hJ0 : J = 0 := by
    have hConj : pauliZ ⊗ₖ J = g * M0 * gᴴ := by
      calc
        pauliZ ⊗ₖ J = (g * gᴴ) * (pauliZ ⊗ₖ J) * (g * gᴴ) := by rw [hgR, Matrix.one_mul, Matrix.mul_one]
        _ = g * (gᴴ * (pauliZ ⊗ₖ J) * g) * gᴴ := by simp only [Matrix.mul_assoc]
        _ = g * M0 * gᴴ := rfl
    rw [hM0, Matrix.mul_zero, Matrix.zero_mul] at hConj
    ext y x
    have h0 := congrFun (congrFun hConj (0, y)) (0, x)
    simpa [pauliZ, Matrix.kroneckerMap_apply, Matrix.of_apply] using h0
  exact ⟨hM0, hJ0⟩

end MatchingCrossPauliAnticomm

/-! ## Section 2: Exact Step-2 Coordinate-Projector Collapse -/

section MatchingCoordProjCollapse

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

include hH hDiag hNe hKern hSlice hr in
/-- **Exact Step-2 Coordinate-Projector Collapse (`r3_g16_matching_commute_siteA_coord_proj`):**
For ANY G16 Alice gate `a`, ANY large component `c` (`3 ≤ (compSet c).card`), and ANY 4-vertex
subset `T : Finset M` disjoint from `compSet c`:
if `a * Qproj T * aᴴ = (1 : QMat) ⊗ₖ P_M` for some mediator matrix `P_M : CMatrix M M`, then:
1. summing `compressedEffect` of `localLiftA aᴴ` over `x ∈ T` yields `P_M ∈ InStrictB2L H`,
2. orthogonality against `a * Qproj (compSet c) * aᴴ = Qproj S_c` (which contains an `H`-edge)
   forces the `H`-coefficient to vanish (`P_M = Matrix.diagonal μ`), and
3. idempotency `P_M * P_M = P_M` forces `μ i ∈ {0, 1}`, yielding a unique `U : Finset M` with
   `U.card = 4`, `P_M = mediatorSupportProj U`, and `a * Qproj T * aᴴ = Qproj U`! -/
theorem r3_g16_matching_commute_siteA_coord_proj
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (T : Finset M) (hTcard : T.card = 4) (hDisj : Disjoint T (compSet H hH c))
    (P_M : CMatrix M M)
    (hComm : a * Qproj T * aᴴ = (1 : QMat) ⊗ₖ P_M) :
    ∃ U : Finset M, U.card = 4 ∧ P_M = mediatorSupportProj U ∧ a * Qproj T * aᴴ = Qproj U := by
  have haUnit := ctx.hG_unit _ ha
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a haUnit.1
  have haR : a * aᴴ = 1 := localLiftA_unitary_right a haUnit.2
  have haAdj : localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ ha
  -- Step 1: Sum `compressedEffect ctx.ω.matrix (localLiftA aᴴ) x` over `x ∈ T` equals `P_M`!
  have hSumEq : ∑ x ∈ T, compressedEffect ctx.ω.matrix (localLiftA aᴴ) x = P_M := by
    have hEntry (m1 m2 : M) :
        (∑ x ∈ T, compressedEffect ctx.ω.matrix (localLiftA aᴴ) x) m1 m2 = P_M m1 m2 := by
      simp only [Matrix.sum_apply, compressedEffect]
      have hTerm (x : M) (p q : Path) :
          ((localLiftA aᴴ)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * localLiftA aᴴ) (q, m1) (p, m2) =
            if q.2 = p.2 then (a * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * aᴴ) (q.1, m1) (p.1, m2)
            else 0 := by
        rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, Matrix.conjTranspose_conjTranspose]
        have hSingleLift : ((1 : PMat) ⊗ₖ Matrix.single x x (1 : ℂ)) =
            localLiftA ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) := by
          ext ⟨⟨r1, s1⟩, i1⟩ ⟨⟨r2, s2⟩, i2⟩
          simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Matrix.single_apply, Prod.mk.injEq]
          by_cases hs : s1 = s2 <;> by_cases hr : r1 = r2 <;> simp [hs, hr]
        rw [hSingleLift, HeadlineShadowGQFTExclusion.localLiftA_mul,
          HeadlineShadowGQFTExclusion.localLiftA_mul]
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        simp [HeadlineShadowGQFTExclusion.localLiftA_apply]
      simp_rw [hTerm]
      rw [Finset.sum_comm]
      have hPull :
          ∑ p : Path, ∑ x ∈ T, ∑ q : Path,
            ctx.ω.matrix p q *
              (if q.2 = p.2 then (a * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * aᴴ) (q.1, m1) (p.1, m2) else 0) =
          ∑ p : Path, ∑ q : Path,
            ctx.ω.matrix p q *
              (if q.2 = p.2 then (a * Qproj T * aᴴ) (q.1, m1) (p.1, m2) else 0) := by
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro q _
        rw [← Finset.mul_sum]
        congr 1
        by_cases hqp : q.2 = p.2
        · rw [if_pos hqp]
          simp only [if_pos hqp]
          have hProjSum : Qproj T = ∑ x ∈ T, ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) := by
            ext ⟨r1, i1⟩ ⟨r2, i2⟩
            simp only [Matrix.sum_apply, mediatorSupportProj, Matrix.kroneckerMap_apply,
              Matrix.diagonal_apply, Matrix.single_apply]
            by_cases hi : i1 = i2
            · subst hi
              by_cases hmem : i1 ∈ T
              · rw [if_pos rfl, if_pos hmem, Finset.sum_eq_single i1]
                · simp
                · intro x _ hxi; simp [hxi]
                · intro h; exact (h hmem).elim
              · rw [if_pos rfl, if_neg hmem, mul_zero]
                symm
                apply Finset.sum_eq_zero; intro x hx
                have hxi : x ≠ i1 := fun h => hmem (h ▸ hx)
                simp [hxi]
            · rw [if_neg hi, mul_zero]
              symm
              apply Finset.sum_eq_zero; intro x _
              by_cases h1 : x = i1
              · subst h1; simp [hi]
              · simp [h1]
          rw [hProjSum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
        · simp [hqp]
      rw [hPull, hComm]
      have hTrOm : ∑ p : Path, ∑ q : Path,
          ctx.ω.matrix p q * (if q.2 = p.2 then ((1 : QMat) ⊗ₖ P_M) (q.1, m1) (p.1, m2) else 0) =
          ctx.ω.matrix.trace * P_M m1 m2 := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.sum_eq_single p]
        · simp [Matrix.kroneckerMap_apply]
        · intro q _ hqp
          by_cases h2 : q.2 = p.2
          · have h1 : q.1 ≠ p.1 := fun h => hqp (Prod.ext h h2)
            simp [h2, Matrix.kroneckerMap_apply, Matrix.one_apply_ne h1]
          · simp [h2]
        · simp
      rw [hTrOm, ctx.ω.trace_one, one_mul]
    ext m1 m2; exact hEntry m1 m2
  -- Step 2: Every `compressedEffect ctx.ω.matrix (localLiftA aᴴ) x` lies in `InStrictB2L H`, hence `P_M ∈ InStrictB2L H`!
  have hEachL (x : M) : InStrictB2L H (compressedEffect ctx.ω.matrix (localLiftA aᴴ) x) := by
    apply mem_L_complex_of_ann_kern H hDiag hNe
    intro X hXd hTrH
    exact (ctx.hAnn (localLiftA aᴴ) haAdj X ((hKern X).mpr ⟨hXd, hTrH⟩)).2 x
  have hPM_L : InStrictB2L H P_M := by
    rw [← hSumEq]
    refine Finset.induction_on T ?_ ?_
    · simpa using inStrictB2L_zero H
    · intro x s hx ih
      rw [Finset.sum_insert hx]
      exact inStrictB2L_add (hEachL x) ih
  obtain ⟨μ, lam, hPM_eq⟩ := hPM_L
  -- Step 3: `a * Qproj (compSet c) * aᴴ = Qproj S_c`, orthogonal to `1_A ⊗ P_M`, with an `H`-edge in `S_c`!
  obtain ⟨r0, hr0⟩ := compSet_nonempty H hH c
  obtain ⟨S_c, hMoveC, hShapeC⟩ := g16_image_shape ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 a ha hA
  dsimp only at hMoveC
  have hOrth : ((1 : QMat) ⊗ₖ P_M) * Qproj S_c = 0 := by
    rw [← hComm, ← hMoveC]
    have hProd0 : Qproj T * Qproj (compSet H hH c) = 0 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have hM0 : mediatorSupportProj T * mediatorSupportProj (compSet H hH c) = 0 := by
        ext i j
        simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
          Matrix.zero_apply]
        split_ifs with hij h1 h2
        · exact (Finset.disjoint_left.mp hDisj h1 h2).elim
        · simp
        · simp
        · simp
        · rfl
      rw [hM0, Matrix.kronecker_zero]
    calc
      a * Qproj T * aᴴ * (a * Qproj (compSet H hH c) * aᴴ)
          = a * Qproj T * (aᴴ * a) * Qproj (compSet H hH c) * aᴴ := by simp only [Matrix.mul_assoc]
      _ = a * (Qproj T * Qproj (compSet H hH c)) * aᴴ := by rw [haL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hProd0, Matrix.mul_zero, Matrix.zero_mul]
  have hEdgeSc : ∃ x ∈ S_c, ∃ y ∈ S_c, x ≠ y ∧ H x y ≠ 0 := by
    rcases hShapeC with ⟨e, he, rfl⟩ | ⟨i1, j1, i2, j2, ⟨hij1, hs1, _⟩, _, _, rfl⟩
    · obtain ⟨i, hi, j, _, hij, _, _, heij, _⟩ := exists_two_neighbors_in_large_component H hH e he
      have hj : j ∈ compSet H hH e := by
        have hie := (Finset.mem_filter.mp hi).2
        have hji := (compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, heij⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji.symm.trans hie⟩
      exact ⟨i, hi, j, hj, hij, heij⟩
    · have hij : i1 ≠ j1 := fun h => hij1 (h ▸ hDiag i1)
      exact ⟨i1, by simp, j1, by simp, hij, hij1⟩
  obtain ⟨x0, hx0, y0, hy0, hxy0, hH0⟩ := hEdgeSc
  have hLam0 : lam = 0 := by
    have h0 := congrFun (congrFun hOrth (0, x0)) (0, y0)
    simp only [← Matrix.mul_kronecker_mul, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, one_mul, Matrix.zero_apply] at h0
    have hMul : (P_M * mediatorSupportProj S_c) x0 y0 = P_M x0 y0 := by
      simp [mediatorSupportProj, Matrix.mul_diagonal, hy0]
    rw [hMul, hPM_eq] at h0
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hxy0, Matrix.smul_apply, smul_eq_mul,
      zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right hH0
  have hPM_diag : P_M = Matrix.diagonal μ := by
    rw [hPM_eq, hLam0, zero_smul, add_zero]
  -- Step 4: `P_M * P_M = P_M` forces `μ i ∈ {0, 1}`, and trace gives `U.card = 4`!
  have hIdem : P_M * P_M = P_M := by
    have hQidem : Qproj T * Qproj T = Qproj T := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst j; by_cases hi : i ∈ T <;> simp [mediatorSupportProj, hi]
      · simp [mediatorSupportProj, hij]
    have hL : ((1 : QMat) ⊗ₖ P_M) * ((1 : QMat) ⊗ₖ P_M) = (1 : QMat) ⊗ₖ P_M := by
      rw [← hComm]
      calc
        a * Qproj T * aᴴ * (a * Qproj T * aᴴ)
            = a * Qproj T * (aᴴ * a) * Qproj T * aᴴ := by simp only [Matrix.mul_assoc]
        _ = a * (Qproj T * Qproj T) * aᴴ := by rw [haL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = a * Qproj T * aᴴ := by rw [hQidem]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul] at hL
    ext i j
    have h0 := congrFun (congrFun hL (0, i)) (0, j)
    simpa [Matrix.kroneckerMap_apply] using h0
  have hμ01 (i : M) : μ i = 0 ∨ μ i = 1 := by
    have h0 := congrFun (congrFun hIdem i) i
    rw [hPM_diag, Matrix.diagonal_mul_diagonal] at h0
    simp only [Matrix.diagonal_apply_eq] at h0
    have hfac : μ i * (μ i - 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  let U : Finset M := Finset.univ.filter (fun i => μ i = 1)
  have hPM_U : P_M = mediatorSupportProj U := by
    rw [hPM_diag]
    ext i j
    by_cases hij : i = j
    · subst j
      rcases hμ01 i with h0 | h1
      · simp [mediatorSupportProj, U, h0]
      · simp [mediatorSupportProj, U, h1]
    · simp [mediatorSupportProj, hij]
  have hTrEq : (Qproj U).trace = (Qproj T).trace := by
    rw [← hPM_U, ← hComm, Matrix.trace_mul_comm, ← Matrix.mul_assoc, haL, Matrix.one_mul]
  have hTrProj (S : Finset M) : (Qproj S).trace = (2 : ℂ) * (S.card : ℂ) := by
    rw [Matrix.trace_kronecker, Matrix.trace_one]
    have hTrM : (mediatorSupportProj S).trace = (S.card : ℂ) := by
      simp [Matrix.trace, Matrix.diag_apply, mediatorSupportProj]
    rw [hTrM]; simp
  rw [hTrProj U, hTrProj T, hTcard] at hTrEq
  have hUcardC : (U.card : ℂ) = 4 := by
    have h2 : (2 : ℂ) * (U.card : ℂ) = (2 : ℂ) * (4 : ℂ) := by simpa using hTrEq
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  have hUcard : U.card = 4 := by exact_mod_cast hUcardC
  exact ⟨U, hUcard, hPM_U, by rw [hComm, hPM_U]⟩

end MatchingCoordProjCollapse

/-! ## Section 3: Pivoted `Good4` (Four-Support) Terminal Consumer & Unconditional Active-Local Bob Transport -/

section FourSupportTransport

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

/-- **Pivoted Four-Support Invariant (`Good4`):**
Either a large phase component `compSet d` (`3 ≤ (compSet d).card`), OR a weight-`w` 2-edge
matching `Matching H hH w S` (`S = {i, j} ∪ {x, y}` of two disjoint 2-vertex components of
equal squared edge weight `w`). Strictly weaker than `AliceOrbit` (survives the Phase 0A `D_4`
counterexample!) yet strictly sufficient to trigger `r3_ge3_g16A_terminal_no_four_label_transport`. -/
def Good4 (w : ℂ) (S : Finset M) : Prop :=
  (∃ d : GraphComp H hH, 3 ≤ (compSet H hH d).card ∧ S = compSet H hH d) ∨
  Matching H hH w S

include hDiag hNe hKern hSlice hr in
/-- Every `Good4` support has cardinality `4`. -/
theorem r3_g16_good4_card_eq_four
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (w : ℂ) {S : Finset M} (hS : Good4 H hH w S) :
    S.card = 4 := by
  rcases hS with ⟨d, hd, rfl⟩ | ⟨i, j, x, y, ⟨hij, hs1, _⟩, ⟨hxy, hs2, _⟩, hne, rfl⟩
  · exact (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd g hg hG).1
  · have hDisj : Disjoint ({i, j} : Finset M) {x, y} := by
      rw [← hs1, ← hs2, Finset.disjoint_left]
      intro u hu1 hu2
      exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
    have hij' : i ≠ j := fun h => hij (h ▸ hDiag i)
    have hxy' : x ≠ y := fun h => hxy (h ▸ hDiag x)
    rw [Finset.card_union_of_disjoint hDisj, Finset.card_pair hij', Finset.card_pair hxy']

include hDiag hNe hKern hSlice hr in
/-- Every vertex in a `Good4` support is active (`Active H i`). -/
theorem r3_g16_good4_all_active
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (w : ℂ) {S : Finset M} (hS : Good4 H hH w S) :
    ∀ u ∈ S, Active H u := by
  rcases hS with ⟨d, hd, rfl⟩ | ⟨i, j, x, y, ⟨hij, _, _⟩, ⟨hxy, _, _⟩, _, rfl⟩
  · intro u hu
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSq, _⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd g hg hG
    by_contra hIso
    have h0 : ∀ v, H u v = 0 := fun v => by by_contra h; exact hIso ⟨v, h⟩
    have huc : compOf H hH u = d := (Finset.mem_filter.mp hu).2
    have he := congrFun (congrFun hSq u) u
    simp [Matrix.mul_apply, huc, h0] at he
  · intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · rcases Finset.mem_insert.mp h with rfl | h'
      · exact ⟨j, hij⟩
      · rw [Finset.mem_singleton.mp h']; exact ⟨i, herm_entry_ne_zero H hH i j hij⟩
    · rcases Finset.mem_insert.mp h with rfl | h'
      · exact ⟨y, hxy⟩
      · rw [Finset.mem_singleton.mp h']; exact ⟨x, herm_entry_ne_zero H hH x y hxy⟩

omit [Nonempty B] in
private theorem compose_whole_projector_transport (W₁ W₂ : WMat) (S U V : Finset M)
    (h1 : W₁ * Wproj S * W₁ᴴ = Wproj U) (h2 : W₂ * Wproj U * W₂ᴴ = Wproj V) :
    (W₂ * W₁) * Wproj S * (W₂ * W₁)ᴴ = Wproj V := by
  rw [Matrix.conjTranspose_mul]
  calc
    (W₂ * W₁) * Wproj S * (W₁ᴴ * W₂ᴴ) = W₂ * (W₁ * Wproj S * W₁ᴴ) * W₂ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = W₂ * Wproj U * W₂ᴴ := by rw [h1]
    _ = Wproj V := h2

include hH hDiag hNe hKern hSlice hr in
/-- **Pivoted Four-Support Terminal Consumer (`r3_g16_terminal_false_of_four_support_transport`):**
Any literal word `word` whose letters preserve ANY predicate `Good : Finset M → Prop` containing
`compSet c` with `∀ S, Good S → S.card ≤ 4` yields `False` directly through
`r3_ge3_g16A_terminal_no_four_label_transport` (completely eliminating the overstrong `AliceOrbit`
requirement!). -/
theorem r3_g16_terminal_false_of_four_support_transport
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (Good : Finset M → Prop)
    (hInit : Good (compSet H hH c))
    (hCard : ∀ S, Good S → S.card ≤ 4)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hStep : ∀ l ∈ word, ∀ S, Good S →
      ∃ U, Good U ∧ l.toMatrix * Wproj S * l.toMatrixᴴ = Wproj U) :
    False := by
  have hRoute : ∀ (w : List (LocalLetter B)),
      (∀ l ∈ w, ∀ S, Good S → ∃ U, Good U ∧ l.toMatrix * Wproj S * l.toMatrixᴴ = Wproj U) →
      ∀ S, Good S → ∃ U, Good U ∧ localCircuit w * Wproj S * (localCircuit w)ᴴ = Wproj U := by
    intro w
    induction w with
    | nil => intro _ S hS; exact ⟨S, hS, by simp [localCircuit]⟩
    | cons l tail ih =>
      intro hSt S hS
      obtain ⟨U, hU, hMove1⟩ := hSt l (List.mem_cons_self ..) S hS
      obtain ⟨V, hV, hMove2⟩ := ih (fun l' hl' => hSt l' (List.mem_cons_of_mem _ hl')) U hU
      exact ⟨V, hV, by simpa [localCircuit] using compose_whole_projector_transport _ _ _ _ _ hMove1 hMove2⟩
  obtain ⟨U, hU, hMove⟩ := hRoute word hStep (compSet H hH c) hInit
  exact r3_ge3_g16A_terminal_no_four_label_transport ctx H hH hDiag hNe hKern hSlice hr c hc
    g hg hG U (hCard U hU) (by rwa [hT] at hMove)

include hH hDiag hNe hKern hSlice hr in
/-- **Unconditional Active-Local Bob `Good4` Transport (`r3_g16_active_local_bob_preserves_good4`):**
Every active-local Bob letter `b` — covering **100% of Tilted-B** (`hTiltB`) AND **100% of
active-local Equatorial-B** (`hEqB + hLocal`) — unconditionally preserves `Good4 H hH w S`
(ZERO `hLarge`, ZERO `hNoThree`, ZERO `hLargeImg`, ZERO Subcase I/II split on the Bob step!). -/
theorem r3_g16_active_local_bob_preserves_good4
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (b : Gate) (hb : localLiftB b ∈ ctx.G)
    (hActiveLocal :
      (∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn b i k U) ∨
      ∃ lam : ℝ, -1 < lam ∧ lam < 0 ∧ ∀ Y : QMat,
        Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (w : ℂ) (S : Finset M) (hS : Good4 H hH w S) :
    ∃ U : Finset M, Good4 H hH w U ∧ localLiftB b * Wproj S * (localLiftB b)ᴴ = Wproj U := by
  have hPermGood (π : M ≃ M) (hNorm : ∀ i j, ‖H (π i) (π j)‖ = ‖H i j‖) :
      Good4 H hH w (S.map π.toEmbedding) := by
    have hGraph (i j : M) : H (π i) (π j) ≠ 0 ↔ H i j ≠ 0 :=
      norm_ne_zero_iff.symm.trans (by rw [hNorm, norm_ne_zero_iff])
    have hProd (i j : M) : H (π i) (π j) * H (π j) (π i) = H i j * H j i := by
      have hMulNorm (x y : M) : H x y * H y x = ((‖H x y‖ ^ 2 : ℝ) : ℂ) := by
        have hh : H y x = star (H x y) := (congrFun (congrFun hH.eq y) x).symm
        rw [hh, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hMulNorm, hMulNorm, hNorm]
    rcases hS with ⟨d, hd, rfl⟩ | hM
    · obtain ⟨i0, hi0⟩ := compSet_nonempty H hH d
      have hImg : (compSet H hH d).map π.toEmbedding = compSet H hH (compOf H hH (π i0)) := by
        simpa only [(Finset.mem_filter.mp hi0).2] using compSet_map_edge_permutation H hH π hGraph i0
      refine Or.inl ⟨compOf H hH (π i0), ?_, hImg⟩
      rw [← hImg, Finset.card_map]; exact hd
    · exact Or.inr (matching_map H hH π hGraph hProd w hM)
  rcases hActiveLocal with hLocal | ⟨lam, hlo, hhi, hTiltB⟩
  · obtain ⟨π, hNorm, hMove⟩ := r3_g16_bob_active_support_transport ctx H hH hDiag hNe hKern
      hSlice hr g hg hG b hb hLocal
    exact ⟨S.map π.toEmbedding, hPermGood π hNorm,
      hMove S (r3_g16_good4_all_active ctx H hH hDiag hNe hKern hSlice hr g hg hG w hS)⟩
  · obtain ⟨π, V, hV, hCols⟩ := tiltedBob_columns ctx H hH hDiag hNe hKern hr c hc
      lam hlo hhi hTiltB b hb
    have hLocal : ∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn b i k U := by
      intro i _
      exact ⟨π i, V i, hV i, fun p j q => hCols p j q i⟩
    obtain ⟨π', hNorm', hMove'⟩ := r3_g16_bob_active_support_transport ctx H hH hDiag hNe hKern
      hSlice hr g hg hG b hb hLocal
    exact ⟨S.map π'.toEmbedding, hPermGood π' hNorm',
      hMove' S (r3_g16_good4_all_active ctx H hH hDiag hNe hKern hSlice hr g hg hG w hS)⟩

include hH hDiag hNe hKern hSlice hr in
/-- **Pivoted Unconditional Mixed-Size Closure Modulo Only G16-on-Matching & `σ₁ = swap`:**
Completely eliminates `hLarge`, `hNoThree`, `hLargeImg`, ALL Tilted-B Bob obligations, and ALL
active-local Equatorial-B Bob obligations by routing `Good4` transport directly into
`r3_ge3_g16A_terminal_no_four_label_transport`. -/
theorem r3_g16_mixed_fourSupport_uncond_false
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (r0 : M)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hBobSlice :
      (∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0) ∨
      ∃ lam : ℝ, -1 < lam ∧ lam < 0 ∧ ∀ Y : QMat,
        Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hNoEqBSplit : ∀ b, LocalLetter.siteB b ∈ word →
      (∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0) →
      ∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn b i k U)
    (hAliceGood4 : ∀ a, LocalLetter.siteA a ∈ word →
      let w : ℂ := ((mediatorSupportProj (compSet H hH c) * H *
        mediatorSupportProj (compSet H hH c)) ^ 2) r0 r0
      ∀ S, Good4 H hH w S →
        ∃ U, Good4 H hH w U ∧ localLiftA a * Wproj S * (localLiftA a)ᴴ = Wproj U) :
    False := by
  let w : ℂ := ((mediatorSupportProj (compSet H hH c) * H *
    mediatorSupportProj (compSet H hH c)) ^ 2) r0 r0
  refine r3_g16_terminal_false_of_four_support_transport ctx H hH hDiag hNe hKern hSlice hr
    c hc g hg hG (Good4 H hH w) (Or.inl ⟨c, hc, rfl⟩)
    (fun S hS => le_of_eq (r3_g16_good4_card_eq_four ctx H hH hDiag hNe hKern hSlice hr g hg hG w hS))
    word hT ?_
  intro l hl S hS
  cases l with
  | siteA a => exact hAliceGood4 a hl S hS
  | siteB b =>
    have hb : localLiftB b ∈ ctx.G := hWord _ hl
    have hActLoc :
        (∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn b i k U) ∨
        ∃ lam : ℝ, -1 < lam ∧ lam < 0 ∧ ∀ Y : QMat,
          Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 + (lam : ℂ) * Y 1 1 = 0 := by
      rcases hBobSlice with hEqB | hTiltB
      · exact Or.inl (hNoEqBSplit b hl hEqB)
      · exact Or.inr hTiltB
    exact r3_g16_active_local_bob_preserves_good4 ctx H hH hDiag hNe hKern hSlice hr
      c hc g hg hG b hb hActLoc w S hS

include hH hDiag hNe hKern hSlice hr in
/-- Native threshold exclusion wrapper for `r3_g16_mixed_fourSupport_uncond_false`. -/
theorem quantum_strict_b2_r3_g16_fourSupport_not_gie (m : Model)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (r0 : M)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hBobSlice :
      (∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0) ∨
      ∃ lam : ℝ, -1 < lam ∧ lam < 0 ∧ ∀ Y : QMat,
        Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 + (lam : ℂ) * Y 1 1 = 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hNoEqBSplit : ∀ b, LocalLetter.siteB b ∈ word →
      (∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
        Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0) →
      ∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn b i k U)
    (hAliceGood4 : ∀ a, LocalLetter.siteA a ∈ word →
      let w : ℂ := ((mediatorSupportProj (compSet H hH c) * H *
        mediatorSupportProj (compSet H hH c)) ^ 2) r0 r0
      ∀ S, Good4 H hH w S →
        ∃ U, Good4 H hH w U ∧ localLiftA a * Wproj S * (localLiftA a)ᴴ = Wproj U) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_g16_mixed_fourSupport_uncond_false ctx H hH hDiag hNe hKern hSlice hr c hc r0
    g hg hG hBobSlice word hWord hT hNoEqBSplit hAliceGood4).elim

end FourSupportTransport

/-! ## Section 4: Exact Doubly-Swapped (`σ₁ = swap`) `sectorGate` Pullback Algebra -/

section SwapPullbackAlgebra

/-- **Exact Doubly-Swapped (`σ₁ = swap`) `sectorGate` Pullback Law:**
Let `d_o : Qubit → ℂ` be unit phases, `D_sw : QMat` be an anti-diagonal unitary (`D_sw k k = 0`),
and `S_sw : CMatrix (Qubit × Qubit) (Qubit × Qubit)` be the color-`0 → 1` swap operator
`S_sw (r1, i) (r2, j) = if r1 = 1 ∧ r2 = 0 then D_sw i j else 0`.
Then:
1. In the `phaseBasis (Matrix.diagonal d_o) s` eigenbasis (`s * s = 1 / 2`),
   `Eoᴴ * S_sw * Eo` equals `(1 / 2) • ([[1, 1], [-1, -1]] ⊗ₖ K_sw)` where
   `K_sw := Matrix.diagonal d_o * D_sw` is anti-diagonal unitary.
2. Pulling `(Matrix.single a' b' 1) ⊗ₖ (Eoᴴ * S_sw * Eo)` back through `sectorGate P Q V`
   yields the exact four-block decomposition on `FrameIndex = Qubit × Qubit × Qubit` where
   `A₁ := Pᴴ * K_sw * Q = Pᴴ * (K_sw * (Q * Pᴴ)) * P` and
   `A₂ := Qᴴ * K_sw * P = Pᴴ * ((Q * Pᴴ)ᴴ * K_sw) * P` are diagonal-conjugate unitaries! -/
theorem r3_g16_swap_sectorGate_pullback
    (d_o : Qubit → ℂ)
    (D_sw P Q V : QMat) (s : ℝ) (hs : s * s = 1 / 2)
    (hDsw_anti : ∀ k, D_sw k k = 0)
    (hR0 : ∀ k, (Q * Pᴴ) k k = 0) :
    let Eo := phaseBasis (Matrix.diagonal d_o) s
    let S_sw : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
      fun u v => if u.1 = 1 ∧ v.1 = 0 then D_sw u.2 v.2 else 0
    let K_sw : QMat := Matrix.diagonal d_o * D_sw
    let R_sw : QMat := Matrix.of ![![(1 : ℂ), 1], ![-1, -1]]
    -- (1) Exact eigenbasis conjugation:
    Eoᴴ * S_sw * Eo = ((1 / 2 : ℂ) • (R_sw ⊗ₖ K_sw)) ∧
    -- (2) `K_sw * (Q * Pᴴ)` and `(Q * Pᴴ)ᴴ * K_sw` are diagonal unitaries:
    (∀ i j, i ≠ j → (K_sw * (Q * Pᴴ)) i j = 0 ∧ ((Q * Pᴴ)ᴴ * K_sw) i j = 0) ∧
    -- (3) Exact `sectorGate` pullback entries for all 4 Site-A matrix units `E_{a', b'}`:
    (∀ a' b' a1 r1 i1 a2 r2 i2 : Qubit,
      ((sectorGate P Q V)ᴴ * (Matrix.single a' b' (1 : ℂ) ⊗ₖ (Eoᴴ * S_sw * Eo)) * sectorGate P Q V)
        (a1, r1, i1) (a2, r2, i2) =
      if r1 = a' ∧ r2 = b' then
        (1 / 2 : ℂ) * R_sw a1 a2 *
          ((if r1 = 0 then (if a1 = 0 then P else Q) else (if a1 = 0 then P * V else -(Q * V)))ᴴ *
           K_sw *
           (if r2 = 0 then (if a2 = 0 then P else Q) else (if a2 = 0 then P * V else -(Q * V)))) i1 i2
      else 0) := by
  intro Eo S_sw K_sw R_sw
  have hs2 : ((s : ℂ) * (s : ℂ)) = 1 / 2 := by
    rw [← Complex.ofReal_mul, hs]; norm_num
  have hsStar : star (s : ℂ) = (s : ℂ) := by simp
  have hEo : Eoᴴ * S_sw * Eo = (1 / 2 : ℂ) • (R_sw ⊗ₖ K_sw) := by
    ext ⟨r1, i1⟩ ⟨r2, i2⟩
    simp only [Eo, S_sw, K_sw, R_sw, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, phaseBasis_entry, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply, Matrix.of_apply, smul_eq_mul, star_mul, hsStar]
    rcases qubit_cases r1 with rfl | rfl <;> rcases qubit_cases r2 with rfl | rfl <;>
      rcases qubit_cases i1 with rfl | rfl <;> rcases qubit_cases i2 with rfl | rfl <;>
      simp <;>
      linear_combination (d_o _ * D_sw _ _) * hs2
  have hKanti : ∀ k, K_sw k k = 0 := by
    intro k
    simp [K_sw, Matrix.diagonal_mul, hDsw_anti k]
  have hRanti : ∀ k, ((Q * Pᴴ)ᴴ) k k = 0 := by
    intro k
    simp [Matrix.conjTranspose_apply, hR0 k]
  have hDiagProd : ∀ i j, i ≠ j → (K_sw * (Q * Pᴴ)) i j = 0 ∧ ((Q * Pᴴ)ᴴ * K_sw) i j = 0 := by
    intro i j hij
    exact ⟨anti_diagonal_product_diagonal K_sw (Q * Pᴴ) hKanti hR0 i j hij,
      anti_diagonal_product_diagonal (Q * Pᴴ)ᴴ K_sw hRanti hKanti i j hij⟩
  have hPull : ∀ a' b' a1 r1 i1 a2 r2 i2 : Qubit,
      ((sectorGate P Q V)ᴴ * (Matrix.single a' b' (1 : ℂ) ⊗ₖ (Eoᴴ * S_sw * Eo)) * sectorGate P Q V)
        (a1, r1, i1) (a2, r2, i2) =
      if r1 = a' ∧ r2 = b' then
        (1 / 2 : ℂ) * R_sw a1 a2 *
          ((if r1 = 0 then (if a1 = 0 then P else Q) else (if a1 = 0 then P * V else -(Q * V)))ᴴ *
           K_sw *
           (if r2 = 0 then (if a2 = 0 then P else Q) else (if a2 = 0 then P * V else -(Q * V)))) i1 i2
      else 0 := by
    intro a' b' a1 r1 i1 a2 r2 i2
    rw [hEo]
    let M1 : QMat := if r1 = 0 then (if a1 = 0 then P else Q) else (if a1 = 0 then P * V else -(Q * V))
    let M2 : QMat := if r2 = 0 then (if a2 = 0 then P else Q) else (if a2 = 0 then P * V else -(Q * V))
    change _ = if r1 = a' ∧ r2 = b' then (1 / 2 : ℂ) * R_sw a1 a2 * (M1ᴴ * K_sw * M2) i1 i2 else 0
    have hSecL (x : FrameIndex) :
        (sectorGate P Q V)ᴴ (a1, r1, i1) x =
          if x.1 = r1 ∧ x.2.1 = a1 then M1ᴴ i1 x.2.2 else 0 := by
      rcases x with ⟨xa, xr, xi⟩
      simp only [Matrix.conjTranspose_apply, sectorGate, M1]
      by_cases h1 : xa = r1 ∧ xr = a1
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · simp [h1]
    have hSecR (y : FrameIndex) :
        sectorGate P Q V y (a2, r2, i2) =
          if y.1 = r2 ∧ y.2.1 = a2 then M2 y.2.2 i2 else 0 := by
      rcases y with ⟨ya, yr, yi⟩
      simp only [sectorGate, M2]
      by_cases h2 : ya = r2 ∧ yr = a2
      · rcases h2 with ⟨rfl, rfl⟩; simp
      · simp [h2]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, hSecL, hSecR]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r2]
    · rw [Finset.sum_eq_single a2]
      · simp only [true_and, if_true]
        have hInner (yi : Qubit) :
            (∑ xa : Qubit, ∑ xr : Qubit, ∑ xi : Qubit,
              (if xa = r1 ∧ xr = a1 then M1ᴴ i1 xi else 0) *
                (Matrix.single a' b' (1 : ℂ) ⊗ₖ ((1 / 2 : ℂ) • (R_sw ⊗ₖ K_sw)))
                  (xa, xr, xi) (r2, a2, yi)) =
            ∑ xi : Qubit,
              M1ᴴ i1 xi *
                (Matrix.single a' b' (1 : ℂ) ⊗ₖ ((1 / 2 : ℂ) • (R_sw ⊗ₖ K_sw)))
                  (r1, a1, xi) (r2, a2, yi) := by
          rw [Finset.sum_eq_single r1]
          · rw [Finset.sum_eq_single a1]
            · simp
            · intro xr _ hxr; apply Finset.sum_eq_zero; intro xi _; simp [hxr]
            · simp
          · intro xa _ hxa; apply Finset.sum_eq_zero; intro xr _; apply Finset.sum_eq_zero; intro xi _; simp [hxa]
          · simp
        simp_rw [hInner]
        by_cases hmatch : r1 = a' ∧ r2 = b'
        · rcases hmatch with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro yi _
          simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul,
            true_and, if_true, one_mul, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro xi _
          ring
        · rw [if_neg hmatch]
          have hmatch' : ¬(a' = r1 ∧ b' = r2) := fun ⟨h1, h2⟩ => hmatch ⟨h1.symm, h2.symm⟩
          apply Finset.sum_eq_zero; intro yi _
          rw [Finset.sum_eq_zero, zero_mul]
          intro xi _
          simp [Matrix.kroneckerMap_apply, hmatch']
      · intro yr _ hyr; apply Finset.sum_eq_zero; intro yi _; simp [hyr]
      · simp
    · intro ya _ hya; apply Finset.sum_eq_zero; intro yr _; apply Finset.sum_eq_zero; intro yi _; simp [hya]
    · simp
  exact ⟨hEo, hDiagProd, hPull⟩

end SwapPullbackAlgebra

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MatchingClose
