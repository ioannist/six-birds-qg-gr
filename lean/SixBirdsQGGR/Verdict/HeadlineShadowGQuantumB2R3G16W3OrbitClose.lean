import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16FourSupportClose

/-!
# Global G16 Active Pauli Triple, `W₃` Diagonal-Effect & Disconnected-Target Obstruction, and Unconditional Equatorial-B Active-Split Input-Packet, `Wproj`/`W₃` Transport, & `b²` Local Reduction

This thin child module imports frozen Module #169
(`HeadlineShadowGQuantumB2R3G16FourSupportClose`) without modifying any frozen
upstream Lean file (and leaving pre-existing `HeadlineShadowGQuantumB2R3G16LeafClose`
untouched) and establishes three coordinate-free closure layers on leaf
`V2.V.ROWS.Q.3.G16` under route `ROUTE-G16-FOUR-SUPPORT-TRANSPORT`:

1. **Section 1 — Global G16 Active-Vertex Pauli Triple & Single-Edge `P₀ - P₁ ∉ InStrictB2L H`:**
   - `r3_g16_e1_e2_cK_DK_zero`: Proves `e3Vec = ±v₃` via parallelogram-law saturation of
     `largeWeight`, yielding `F.cK e1Vec = 0`, `F.cK e2Vec = 0`, and `F.DK e1Vec i = 0 ∧
     F.DK e2Vec i = 0` on every active vertex `i` (`Active H i`).
   - `r3_g16_saturated_edge_pauliXY_tensor`: Using `F.hProd01 e3Vec e1Vec e2Vec` and
     `r3_g16_matching_edge_Z_exact`, proves `F.DB e1Vec y = 0 ∧ F.DB e2Vec y = 0` on every
     saturated matching-edge vertex `y`, hence `gᴴ * (pauliX ⊗ₖ 1_M) * g` and
     `gᴴ * (pauliY ⊗ₖ 1_M) * g` factor as pure `pauliZ ⊗ₖ F.A e1Vec` and `pauliZ ⊗ₖ F.A e2Vec`
     on all saturated rows and columns.
   - `r3_g16_edge_and_matching_proj_commutes_pauliZ`: For every single saturated edge `{u, v}`
     and every weight-`w` matching `T`, `gᴴ * Qproj {u, v} * g` and `gᴴ * Qproj T * g` commute
     with `pauliZ ⊗ₖ 1_M`.
   - `r3_g16_single_edge_proj_diff_not_in_L`: For every single saturated edge `{u, v}` inside a
     matching image `S_m = g(compSet d)`, writing `P := gᴴ * Qproj {u, v} * g` with Site-A
     blocks `(P₀, P₁)`, proves `(P₀ * H).trace = 0` via `Tr_A(pauliZ) = 0`, `P₀ * H = H * P₀`,
     and `¬ InStrictB2L H (P₀ - P₁)` unconditionally.

2. **Section 2 — `W₃` Diagonal-Effect Law, Uniform Disconnected-Target Exclusion, & `AliceOrbit` Return:**
   - `r3_g16_w3_compressedEffect_diagonal_on_large_of_constB`: For any active-local Bob gate `b`
     whose Site-B unitary `U_B` is constant on `S_m = g(compSet d)` (`∀ x ∈ S_m, LocalColumn b x (π x) U_B`)
     and `W₃ * Wproj (compSet d) * W₃ᴴ = Wproj U`, for every `m ∈ U` with zero `Z_A`-diagonal trace,
     `compressedEffect ctx.ω.matrix W₃ m` is supported on `compSet d`, has
     `(compressedEffect ctx.ω.matrix W₃ m * H).trace = 0`, and is purely diagonal on `M`.
   - `r3_g16_w3_no_disconnected_siteAB_trivial_split`: Uniformly for ANY admitted Bob gate `b`
     (active-local OR active-split, with ZERO constant-Site-B assumption!) transporting
     `Wproj S_m → Wproj U_out` and `W₃ * Wproj (compSet d) * W₃ᴴ = Wproj U`, any nontrivial
     split `U = U₁ ∪ U₂` whose pullback `W₃ᴴ * Wproj U₁ * W₃ = 1_{AB} ⊗ₖ P_M` is matter-trivial
     with `Qproj U₁` commuting with `gᴴ (pauliZ ⊗ₖ 1_M) g` and zero `Z_A`-diagonal trace on `U₁`
     yields `False` (contradicting connectedness of `compSet d`).
   - `r3_g16_aliceOrbit_of_connected_coord_target`: Returns `∃ e, 3 ≤ (compSet e).card ∧
     U = compSet e ∧ AliceOrbit ctx H hH T` whenever `gᴴ * Qproj T * g = Qproj U` with `H`-closed,
     4-vertex connected `U`.

3. **Section 3 — Unconditional Equatorial-B Active-Split Input-Packet Structure, `Wproj`/`W₃` Transport, & `b²` Active-Local Reduction:**
   - `r3_g16_equatorialB_active_split_matching_input_packets`: Applying Module #160 and Module #169
     to `bᴴ` via `adjointActiveSplitPacketChart` proves unconditionally that on every matching image
     `S_m = g(compSet c)`, `Set.range chart.output = S'`, every input packet intersecting `S_m` is
     contained in `S_m` and doubly-swapped (`σ₁ = swap`), and `S_m` is partitioned into exactly two
     disjoint input packets `q₀ ≠ q₁` of `b`.
   - `r3_g16_equatorialB_active_split_matching_wproj_and_w3_identity`: Proves unconditionally (ZERO
     callbacks, including the codimension-1 trace-zero `σ₁ = swap` slice!) that EVERY admitted
     Equatorial-B active-split Bob gate `b` transports `Qproj S_m` to a 4-vertex coordinate projector
     `Qproj U_out` (`U_out.card = 4`), `Wproj S_m` to `Wproj U_out`, and satisfies the EXACT same
     3-step `W₃` projector identity `W₃ * Wproj (compSet c) * W₃ᴴ = localLiftA (gᴴ * Qproj U_out * g)`
     as active-local Bob!
   - `r3_g16_equatorialB_active_split_sq_active_local_of_matched_packet`: Whenever an Equatorial-B
     active-split Bob gate `b` maps any active input packet `q` onto an input packet `p'`, its
     square `b * b` is unconditionally active-local on ALL active vertices of `M` (via
     `r3_g16_equatorialB_active_split_saturated`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16W3OrbitClose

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
open HeadlineShadowGQuantumB2R3G16MatchingResidual HeadlineShadowGQuantumB2R3G16MatchingClose
open HeadlineShadowGQuantumB2R3G16FourSupportClose

open private liftA_mem_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private exists_two_neighbors_in_large_component from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private whole_siteA_transport whole_siteB_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private qubit_cases from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
open private Matching EdgePair from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
open private largeWeight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
open private e1Vec e2Vec e3Vec pauliVec_e1 pauliVec_e2 pauliVec_e3 herm_entry_ne_zero
  vec3_onb_expand_local
  adjointActiveSplitPacketChart r3_g16_active_split_chart_proper_and_marginal
  active_chart_weight_unit from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "PMat" => CMatrix Path Path
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

/-! ## Section 1: Global G16 Active-Vertex Pauli Triple & Single-Edge `P₀ - P₁ ∉ InStrictB2L H` -/

section GlobalG16PauliTriple

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

private lemma vec3_e1_e2_e3_onb : IsOrientedONB e1Vec e2Vec e3Vec := by
  refine ⟨by simp [vec3Dot, e1Vec], by simp [vec3Dot, e2Vec], by simp [vec3Dot, e3Vec],
    by simp [vec3Dot, e1Vec, e2Vec], by simp [vec3Dot, e1Vec, e3Vec],
    by simp [vec3Dot, e2Vec, e3Vec], ?_⟩
  ext i; fin_cases i <;> simp [vec3Cross, e1Vec, e2Vec, e3Vec]

private lemma vec3_e3_e1_e2_onb : IsOrientedONB e3Vec e1Vec e2Vec := by
  refine ⟨by simp [vec3Dot, e3Vec], by simp [vec3Dot, e1Vec], by simp [vec3Dot, e2Vec],
    by simp [vec3Dot, e3Vec, e1Vec], by simp [vec3Dot, e3Vec, e2Vec],
    by simp [vec3Dot, e1Vec, e2Vec], ?_⟩
  ext i; fin_cases i <;> simp [vec3Cross, e1Vec, e2Vec, e3Vec]

private lemma vec3_e2_e3_e1_onb : IsOrientedONB e2Vec e3Vec e1Vec := by
  refine ⟨by simp [vec3Dot, e2Vec], by simp [vec3Dot, e3Vec], by simp [vec3Dot, e1Vec],
    by simp [vec3Dot, e2Vec, e3Vec], by simp [vec3Dot, e2Vec, e1Vec],
    by simp [vec3Dot, e3Vec, e1Vec], ?_⟩
  ext i; fin_cases i <;> simp [vec3Cross, e1Vec, e2Vec, e3Vec]

private lemma vec3_onb_sq_sum {v₁ v₂ v₃ : Fin 3 → ℝ} (hONB : IsOrientedONB v₁ v₂ v₃) (u : Fin 3 → ℝ) :
    (vec3Dot u v₁) ^ 2 + (vec3Dot u v₂) ^ 2 + (vec3Dot u v₃) ^ 2 = vec3Dot u u := by
  have hExp := vec3_onb_expand_local hONB u
  have h11 := hONB.1; have h22 := hONB.2.1; have h33 := hONB.2.2.1
  have h12 := hONB.2.2.2.1; have h13 := hONB.2.2.2.2.1; have h23 := hONB.2.2.2.2.2.1
  let c₁ := vec3Dot u v₁; let c₂ := vec3Dot u v₂; let c₃ := vec3Dot u v₃
  have hQuad : vec3Dot (c₁ • v₁ + c₂ • v₂ + c₃ • v₃) (c₁ • v₁ + c₂ • v₂ + c₃ • v₃) =
      c₁ ^ 2 * vec3Dot v₁ v₁ + c₂ ^ 2 * vec3Dot v₂ v₂ + c₃ ^ 2 * vec3Dot v₃ v₃ +
      2 * c₁ * c₂ * vec3Dot v₁ v₂ + 2 * c₁ * c₃ * vec3Dot v₁ v₃ + 2 * c₂ * c₃ * vec3Dot v₂ v₃ := by
    simp only [vec3Dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hL : vec3Dot u u = vec3Dot (c₁ • v₁ + c₂ • v₂ + c₃ • v₃) (c₁ • v₁ + c₂ • v₂ + c₃ • v₃) := by
    conv_lhs => rw [hExp]
  rw [hL, hQuad, h11, h22, h33, h12, h13, h23]; ring

private lemma normSq_add_le_two_mul (x y : ℂ) :
    Complex.normSq (x + y) ≤ 2 * (Complex.normSq x + Complex.normSq y) := by
  have h : Complex.normSq (x + y) + Complex.normSq (x - y) =
      2 * (Complex.normSq x + Complex.normSq y) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  linarith [Complex.normSq_nonneg (x - y)]

omit [Nonempty B] in
include hDiag in
private lemma cK_sq_mul_largeWeight_le_one
    (d : GraphComp H hH) (_hd : 3 ≤ (compSet H hH d).card)
    (r : M) (hrd : r ∈ compSet H hH d)
    (F : R3BlockFamily M H (-1)) (v : Fin 3 → ℝ) (hv : vec3Dot v v = 1) :
    ((F.cK v / 2) ^ 2) * (largeWeight H hH d r).re ≤ 1 := by
  have hrd' : compOf H hH r = d := (Finset.mem_filter.mp hrd).2
  have hLwRe : (largeWeight H hH d r).re =
      ∑ k : M, if compOf H hH k = d then Complex.normSq (H r k) else 0 := by
    have hLw : largeWeight H hH d r =
        ∑ k : M, if compOf H hH k = d then H r k * H k r else 0 := by
      rw [largeWeight, pow_two, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : compOf H hH k = d <;>
        simp [mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, compSet, hrd', hk]
    rw [hLw, Complex.re_sum]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : compOf H hH k = d
    · simp only [hk, if_true]
      have hSym : H k r = star (H r k) := (congrFun (congrFun hH.eq k) r).symm
      rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    · simp [hk]
  have hRowA : ∑ k : M, Complex.normSq (F.A v r k) ≤ 1 := by
    have h00 := congrArg Complex.re (congrFun (congrFun (F.hSq00 v) r) r)
    have hRe : (∑ k : M, Complex.normSq (F.A v r k)) + (∑ k : M, Complex.normSq (F.B v r k)) = 1 := by
      have hL : (∑ k : M, Complex.normSq (F.A v r k)) + (∑ k : M, Complex.normSq (F.B v r k)) =
          ((F.A v * F.A v + F.B v * (F.B v)ᴴ) r r).re := by
        simp only [Matrix.add_apply, Matrix.mul_apply, Complex.add_re, Complex.re_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro k _
        · have hAh : F.A v k r = star (F.A v r k) := (congrFun (congrFun (F.A_herm v).eq k) r).symm
          rw [hAh, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        · rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      rw [hL, h00]; simp [hv]
    linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => Complex.normSq_nonneg (F.B v r k))]
  have hRowE : ∑ k : M, Complex.normSq (F.E v r k) ≤ 1 := by
    have h11 := congrArg Complex.re (congrFun (congrFun (F.hSq11 v) r) r)
    have hRe : (∑ k : M, Complex.normSq (F.B v k r)) + (∑ k : M, Complex.normSq (F.E v r k)) = 1 := by
      have hL : (∑ k : M, Complex.normSq (F.B v k r)) + (∑ k : M, Complex.normSq (F.E v r k)) =
          (((F.B v)ᴴ * F.B v + F.E v * F.E v) r r).re := by
        simp only [Matrix.add_apply, Matrix.mul_apply, Complex.add_re, Complex.re_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro k _
        · rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        · have hEh : F.E v k r = star (F.E v r k) := (congrFun (congrFun (F.E_herm v).eq k) r).symm
          rw [hEh, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      rw [hL, h11]; simp [hv]
    linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => Complex.normSq_nonneg (F.B v k r))]
  have hSumLe : ∑ k : M, (if compOf H hH k = d then Complex.normSq ((F.cK v : ℂ) * H r k) else 0) ≤ 4 := by
    have hTerm (k : M) :
        (if compOf H hH k = d then Complex.normSq ((F.cK v : ℂ) * H r k) else 0) ≤
        2 * (Complex.normSq (F.A v r k) + Complex.normSq (F.E v r k)) := by
      by_cases hk : compOf H hH k = d
      · simp only [hk, if_true]
        by_cases hkr : r = k
        · subst hkr
          simp only [hDiag, mul_zero, Complex.normSq_zero]
          linarith [Complex.normSq_nonneg (F.A v r r), Complex.normSq_nonneg (F.E v r r)]
        · have hK := congrFun (congrFun (F.hK v) r) k
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
            Matrix.diagonal_apply_ne _ hkr, zero_add, smul_eq_mul,
            Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hK
          have hEq : (F.cK v : ℂ) * H r k = F.A v r k + F.E v r k := by linear_combination -hK
          rw [hEq]
          exact normSq_add_le_two_mul _ _
      · simp only [hk, if_false]
        linarith [Complex.normSq_nonneg (F.A v r k), Complex.normSq_nonneg (F.E v r k)]
    calc
      ∑ k : M, (if compOf H hH k = d then Complex.normSq ((F.cK v : ℂ) * H r k) else 0)
          ≤ ∑ k : M, 2 * (Complex.normSq (F.A v r k) + Complex.normSq (F.E v r k)) :=
            Finset.sum_le_sum (fun k _ => hTerm k)
      _ = 2 * ((∑ k : M, Complex.normSq (F.A v r k)) + (∑ k : M, Complex.normSq (F.E v r k))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (1 + 1) := by linarith
      _ = 4 := by norm_num
  have hFactor : ∑ k : M, (if compOf H hH k = d then Complex.normSq ((F.cK v : ℂ) * H r k) else 0) =
      (F.cK v) ^ 2 * (largeWeight H hH d r).re := by
    rw [hLwRe, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : compOf H hH k = d
    · simp only [hk, if_true, map_mul, Complex.normSq_ofReal]; ring
    · simp [hk]
  rw [hFactor] at hSumLe
  linarith

include hDiag hNe hKern hSlice hr in
/-- **Global `e1Vec`/`e2Vec` Kernel Alignment for Every G16 Gate:**
For any admitted G16 Alice gate `g` (`IsR3G16Gate F`) in the presence of a large component `c`,
`e3Vec = ±v₃`, hence `F.cK e1Vec = 0`, `F.cK e2Vec = 0`, `∀ v, F.b v = 0`, and on EVERY active
vertex `i` (`Active H i`), `F.DK e1Vec i = 0 ∧ F.DK e2Vec i = 0`. -/
theorem r3_g16_e1_e2_cK_DK_zero
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1) :
    let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
    F.cK e1Vec = 0 ∧ F.cK e2Vec = 0 ∧ (∀ v, F.b v = 0) ∧
    (∀ i, Active H i → F.DK e1Vec i = 0 ∧ F.DK e2Vec i = 0) := by
  let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
  dsimp only
  obtain ⟨r0, hr0⟩ := compSet_nonempty H hH c
  have hEq1 := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 g hg hG
  dsimp only at hEq1
  obtain ⟨v₁, v₂, v₃, hONB, hc1, hc2, hbAll, _, hNonIso, _⟩ := hG
  have hRe1 : ((F.cK e3Vec / 2) ^ 2) * (largeWeight H hH c r0).re = 1 := by
    have h := congrArg Complex.re hEq1
    have hIm : (largeWeight H hH c r0).im = 0 := by
      have hLw : largeWeight H hH c r0 =
          ∑ k : M, if compOf H hH k = c then H r0 k * H k r0 else 0 := by
        have hr0' : compOf H hH r0 = c := (Finset.mem_filter.mp hr0).2
        rw [largeWeight, pow_two, Matrix.mul_apply]
        apply Finset.sum_congr rfl; intro k _
        by_cases hk : compOf H hH k = c <;>
          simp [mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, compSet, hr0', hk]
      rw [hLw, Complex.im_sum]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : compOf H hH k = c
      · simp only [hk, if_true]
        have hSym : H k r0 = star (H r0 k) := (congrFun (congrFun hH.eq k) r0).symm
        rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
      · simp [hk]
    simpa [Complex.mul_re, hIm, pow_two] using h
  have hLeV3 : ((F.cK v₃ / 2) ^ 2) * (largeWeight H hH c r0).re ≤ 1 :=
    cK_sq_mul_largeWeight_le_one H hH hDiag c hc r0 hr0 F v₃ hONB.2.2.1
  have hcKe3_exp : F.cK e3Vec = vec3Dot e3Vec v₃ * F.cK v₃ := by
    have hExp := vec3_onb_expand_local hONB e3Vec
    conv_lhs => rw [hExp]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hc1, hc2]
    simp [smul_eq_mul]
  have hSqSum : (vec3Dot e3Vec v₁) ^ 2 + (vec3Dot e3Vec v₂) ^ 2 + (vec3Dot e3Vec v₃) ^ 2 = 1 := by
    simpa [vec3Dot, e3Vec] using vec3_onb_sq_sum hONB e3Vec
  have hDot3Sq : (vec3Dot e3Vec v₃) ^ 2 = 1 := by
    have h1 : (vec3Dot e3Vec v₃) ^ 2 * (((F.cK v₃ / 2) ^ 2) * (largeWeight H hH c r0).re) = 1 := by
      have : ((F.cK e3Vec / 2) ^ 2) * (largeWeight H hH c r0).re =
          (vec3Dot e3Vec v₃) ^ 2 * (((F.cK v₃ / 2) ^ 2) * (largeWeight H hH c r0).re) := by
        rw [hcKe3_exp]; ring
      linarith
    have hNonneg : 0 ≤ (vec3Dot e3Vec v₃) ^ 2 := sq_nonneg _
    have hLe1 : (vec3Dot e3Vec v₃) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (vec3Dot e3Vec v₁), sq_nonneg (vec3Dot e3Vec v₂)]
    nlinarith
  have hDot1 : vec3Dot e3Vec v₁ = 0 := by nlinarith [sq_nonneg (vec3Dot e3Vec v₁), sq_nonneg (vec3Dot e3Vec v₂)]
  have hDot2 : vec3Dot e3Vec v₂ = 0 := by nlinarith [sq_nonneg (vec3Dot e3Vec v₁), sq_nonneg (vec3Dot e3Vec v₂)]
  have he3_eq : e3Vec = vec3Dot e3Vec v₃ • v₃ := by
    have hExp := vec3_onb_expand_local hONB e3Vec
    rw [hDot1, hDot2] at hExp
    simpa using hExp
  have hv3_dot (u : Fin 3 → ℝ) (hu : vec3Dot u e3Vec = 0) : vec3Dot u v₃ = 0 := by
    have hne : vec3Dot e3Vec v₃ ≠ 0 := by intro h0; rw [h0] at hDot3Sq; norm_num at hDot3Sq
    have hEq : vec3Dot u e3Vec = vec3Dot e3Vec v₃ * vec3Dot u v₃ := by
      conv_lhs => rw [he3_eq]
      simp only [vec3Dot, Pi.smul_apply, smul_eq_mul]; ring
    rw [hu] at hEq
    exact (mul_eq_zero.mp hEq.symm).resolve_left hne
  have he1_v3 : vec3Dot e1Vec v₃ = 0 := hv3_dot e1Vec (by simp [vec3Dot, e1Vec, e3Vec])
  have he2_v3 : vec3Dot e2Vec v₃ = 0 := hv3_dot e2Vec (by simp [vec3Dot, e2Vec, e3Vec])
  have hcKe1 : F.cK e1Vec = 0 := by
    rw [vec3_onb_expand_local hONB e1Vec, he1_v3, map_add, map_add, map_smul, map_smul, map_smul, hc1, hc2]
    simp
  have hcKe2 : F.cK e2Vec = 0 := by
    rw [vec3_onb_expand_local hONB e2Vec, he2_v3, map_add, map_add, map_smul, map_smul, map_smul, hc1, hc2]
    simp
  refine ⟨hcKe1, hcKe2, hbAll, ?_⟩
  intro i ⟨j, hij⟩
  have hji : compOf H hH j = compOf H hH i :=
    ((compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨fun h => hij (h ▸ hDiag i), hij⟩)).symm
  have ⟨hDK1, hDK2⟩ := hNonIso (compOf H hH i) i j rfl hji hij i rfl
  constructor
  · have hExp := vec3_onb_expand_local hONB e1Vec
    rw [hExp, he1_v3, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hDK1, hDK2, mul_zero, zero_mul, add_zero]
  · have hExp := vec3_onb_expand_local hONB e2Vec
    rw [hExp, he2_v3, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hDK1, hDK2, mul_zero, zero_mul, add_zero]

include hDiag hNe hKern hSlice hr in
/-- **Global G16 Saturated-Edge `pauliX`/`pauliY` Tensor Factorization (`pauliZ ⊗ₖ F.A`):**
On EVERY saturated edge `(x, y)` (`x ≠ y`, `‖(F.cK e3Vec / 2) * H x y‖ = 1`),
`F.DB e1Vec y = 0 ∧ F.DB e2Vec y = 0`, so `F.B e1Vec` and `F.B e2Vec` vanish on row/col `y`,
`F.E e1Vec y k = -F.A e1Vec y k` and `F.E e2Vec y k = -F.A e2Vec y k` for ALL `k : M`, and
`(gᴴ * (pauliX ⊗ₖ 1_M) * g) (a1, y) (a2, k) = pauliZ a1 a2 * F.A e1Vec y k` (and same for `pauliY`)! -/
theorem r3_g16_saturated_edge_pauliXY_tensor
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (x y : M) (hxy : x ≠ y)
    (hSatNorm :
      let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
      ‖(((F.cK e3Vec / 2 : ℝ) : ℂ) * H x y)‖ = 1) :
    let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
    F.DB e1Vec y = 0 ∧ F.DB e2Vec y = 0 ∧
    (∀ k, F.B e1Vec y k = 0 ∧ F.B e1Vec k y = 0 ∧ F.B e2Vec y k = 0 ∧ F.B e2Vec k y = 0) ∧
    (∀ k, F.E e1Vec y k = -F.A e1Vec y k ∧ F.E e2Vec y k = -F.A e2Vec y k) ∧
    (∀ a1 a2 k, (gᴴ * (pauliX ⊗ₖ (1 : CMatrix M M)) * g) (a1, y) (a2, k) =
      pauliZ a1 a2 * F.A e1Vec y k) ∧
    (∀ a1 a2 k, (gᴴ * (pauliY ⊗ₖ (1 : CMatrix M M)) * g) (a1, y) (a2, k) =
      pauliZ a1 a2 * F.A e2Vec y k) := by
  let Fpkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
  let F := Fpkg.1
  dsimp only at hSatNorm ⊢
  obtain ⟨hcKe1, hcKe2, hbAll, hDKact⟩ := r3_g16_e1_e2_cK_DK_zero ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG
  obtain ⟨hAe3, _, _, hBe3⟩ := r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice g hg x y hxy hSatNorm
  have hAe3_ne : F.A e3Vec x y ≠ 0 := by
    rw [hAe3]
    intro h0; rw [h0, norm_zero] at hSatNorm; norm_num at hSatNorm
  have hHxy_ne : H x y ≠ 0 := by
    intro h0; rw [h0, mul_zero, norm_zero] at hSatNorm; norm_num at hSatNorm
  have hHyx_ne : H y x ≠ 0 := herm_entry_ne_zero H hH x y hHxy_ne
  have hBdiag (v : Fin 3 → ℝ) : F.B v = Matrix.diagonal (F.DB v) := by
    rw [F.hB v, hbAll v, zero_smul, add_zero]
  have hDB1 : F.DB e1Vec y = 0 := by
    have hP := congrFun (congrFun (F.hProd01 e3Vec e1Vec e2Vec vec3_e3_e1_e2_onb) x) y
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hP
    have hT2 : ∑ k : M, F.B e3Vec x k * F.E e1Vec k y = 0 :=
      Finset.sum_eq_zero (fun k _ => by rw [(hBe3 k).1, zero_mul])
    have hT1 : ∑ k : M, F.A e3Vec x k * F.B e1Vec k y = F.A e3Vec x y * F.DB e1Vec y := by
      rw [Finset.sum_eq_single y]
      · rw [hBdiag e1Vec, Matrix.diagonal_apply_eq]
      · intro k _ hky; rw [hBdiag e1Vec, Matrix.diagonal_apply_ne _ hky, mul_zero]
      · simp
    have hR : F.B e2Vec x y = 0 := by rw [hBdiag e2Vec, Matrix.diagonal_apply_ne _ hxy]
    rw [hT1, hT2, add_zero, hR, mul_zero] at hP
    exact (mul_eq_zero.mp hP).resolve_left hAe3_ne
  have hDB2 : F.DB e2Vec y = 0 := by
    have hP := congrFun (congrFun (F.hProd01 e2Vec e3Vec e1Vec vec3_e2_e3_e1_onb) x) y
    -- Note: `F.A e2Vec * F.B e3Vec + F.B e2Vec * F.E e3Vec = I • F.B e1Vec` at `(y, x)`!
    -- Even cleaner: use `F.hProd01 e3Vec e2Vec (-e1Vec)` or directly `A e3 * B e2 + B e3 * E e2` at `(x, y)` via `hAnti01`!
    have hA := congrFun (congrFun (F.hAnti01 e3Vec e1Vec e2Vec vec3_e3_e1_e2_onb) x) y
    -- Wait: simpler! Use `hProd01 e2Vec e3Vec e1Vec` at `(y, x)`:
    -- `(A e2 * B e3 + B e2 * E e3) y x = I * B e1 y x`!
    -- Wait: `(B e3) k x = 0` for all `k` (`(hBe3 k).2`!), `B e2 = diag(DB e2)`, `E e3 y x = star (E e3 x y) ≠ 0`!
    have hP' := congrFun (congrFun (F.hProd01 e2Vec e3Vec e1Vec vec3_e2_e3_e1_onb) y) x
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hP'
    have hT1 : ∑ k : M, F.A e2Vec y k * F.B e3Vec k x = 0 :=
      Finset.sum_eq_zero (fun k _ => by rw [(hBe3 k).2, mul_zero])
    have hT2 : ∑ k : M, F.B e2Vec y k * F.E e3Vec k x = F.DB e2Vec y * F.E e3Vec y x := by
      rw [Finset.sum_eq_single y]
      · rw [hBdiag e2Vec, Matrix.diagonal_apply_eq]
      · intro k _ hky; rw [hBdiag e2Vec, Matrix.diagonal_apply_ne _ (Ne.symm hky), zero_mul]
      · simp
    have hR : F.B e1Vec y x = 0 := by rw [hBdiag e1Vec, Matrix.diagonal_apply_ne _ (Ne.symm hxy)]
    have hEe3_yx : F.E e3Vec y x ≠ 0 := by
      have hSym : F.E e3Vec y x = star (F.E e3Vec x y) := (congrFun (congrFun (F.E_herm e3Vec).eq y) x).symm
      rw [hSym, (r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice g hg x y hxy hSatNorm).2.1]
      intro h0
      have h0' : (((F.cK e3Vec / 2 : ℝ) : ℂ) * H x y) = 0 := by
        simpa using congrArg star h0
      rw [h0', norm_zero] at hSatNorm; norm_num at hSatNorm
    rw [hT1, zero_add, hT2, hR, mul_zero] at hP'
    exact (mul_eq_zero.mp hP').resolve_right hEe3_yx
  have hBzero (k : M) :
      F.B e1Vec y k = 0 ∧ F.B e1Vec k y = 0 ∧ F.B e2Vec y k = 0 ∧ F.B e2Vec k y = 0 := by
    by_cases hky : y = k
    · subst hky; simp [hBdiag, hDB1, hDB2]
    · simp [hBdiag, Matrix.diagonal_apply_ne _ hky, Matrix.diagonal_apply_ne _ (Ne.symm hky)]
  have hEy (k : M) : F.E e1Vec y k = -F.A e1Vec y k ∧ F.E e2Vec y k = -F.A e2Vec y k := by
    have ⟨hDK1, hDK2⟩ := hDKact y ⟨x, hHyx_ne⟩
    have hcKe1' : F.cK e1Vec = 0 := hcKe1
    have hcKe2' : F.cK e2Vec = 0 := hcKe2
    have hDK1' : F.DK e1Vec y = 0 := hDK1
    have hDK2' : F.DK e2Vec y = 0 := hDK2
    constructor
    · have hk := congrFun (congrFun (F.hK e1Vec) y) k
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hk
      rw [hcKe1', Complex.ofReal_zero, zero_mul, add_zero] at hk
      by_cases hky : y = k
      · subst hky
        rw [Matrix.diagonal_apply_eq, hDK1', Complex.ofReal_zero] at hk
        exact eq_neg_of_add_eq_zero_left hk
      · rw [Matrix.diagonal_apply_ne _ hky] at hk
        exact eq_neg_of_add_eq_zero_left hk
    · have hk := congrFun (congrFun (F.hK e2Vec) y) k
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hk
      rw [hcKe2', Complex.ofReal_zero, zero_mul, add_zero] at hk
      by_cases hky : y = k
      · subst hky
        rw [Matrix.diagonal_apply_eq, hDK2', Complex.ofReal_zero] at hk
        exact eq_neg_of_add_eq_zero_left hk
      · rw [Matrix.diagonal_apply_ne _ hky] at hk
        exact eq_neg_of_add_eq_zero_left hk
  have hHermGate (v : Fin 3 → ℝ) (hP : (pauliVec v).IsHermitian) :
      (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g).IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hP.eq, Matrix.mul_assoc]
  have hPauliX_h : (pauliVec e1Vec).IsHermitian := by
    rw [pauliVec_e1, Matrix.IsHermitian]; ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX]
  have hPauliY_h : (pauliVec e2Vec).IsHermitian := by
    rw [pauliVec_e2, Matrix.IsHermitian]; ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY]
  refine ⟨hDB1, hDB2, hBzero, hEy, ?_, ?_⟩
  · intro a1 a2 k
    rw [← pauliVec_e1]
    rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl
    · simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, one_mul]; exact (Fpkg.2.1 e1Vec y k).symm
    · have hp : pauliZ 0 1 = 0 := by simp [pauliZ]
      rw [hp, zero_mul, ← Fpkg.2.2.1 e1Vec y k, (hBzero k).1]
    · have hp : pauliZ 1 0 = 0 := by simp [pauliZ]
      rw [hp, zero_mul]
      have hSym := (congrFun (congrFun (hHermGate e1Vec hPauliX_h).eq (1, y)) (0, k)).symm
      simp only [Matrix.conjTranspose_apply] at hSym
      rw [hSym, ← Fpkg.2.2.1 e1Vec k y, (hBzero k).2.1, star_zero]
    · have hp : pauliZ 1 1 = -1 := by simp [pauliZ]
      rw [hp, neg_one_mul, ← Fpkg.2.2.2 e1Vec y k, (hEy k).1]
  · intro a1 a2 k
    rw [← pauliVec_e2]
    rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl
    · simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, one_mul]; exact (Fpkg.2.1 e2Vec y k).symm
    · have hp : pauliZ 0 1 = 0 := by simp [pauliZ]
      rw [hp, zero_mul, ← Fpkg.2.2.1 e2Vec y k, (hBzero k).2.2.1]
    · have hp : pauliZ 1 0 = 0 := by simp [pauliZ]
      rw [hp, zero_mul]
      have hSym := (congrFun (congrFun (hHermGate e2Vec hPauliY_h).eq (1, y)) (0, k)).symm
      simp only [Matrix.conjTranspose_apply] at hSym
      rw [hSym, ← Fpkg.2.2.1 e2Vec k y, (hBzero k).2.2.2, star_zero]
    · have hp : pauliZ 1 1 = -1 := by simp [pauliZ]
      rw [hp, neg_one_mul, ← Fpkg.2.2.2 e2Vec y k, (hEy k).2]

include hDiag hNe hKern hSlice hr in
/-- **Exact `pauliZ`-Commutation for Every Weight-`w` Saturated Edge & Matching:**
For any G16 Alice gate `g`, any saturated edge `{u, v}` (`EdgePair H hH w u v`, `w = largeWeight c r0`),
`gᴴ * Qproj {u, v} * g` commutes with `pauliZ ⊗ₖ 1_M`. The same holds for every `Matching H hH w T`. -/
theorem r3_g16_edge_and_matching_proj_commutes_pauliZ
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (r0 : M) (hr0 : r0 ∈ compSet H hH c)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1) :
    let w := largeWeight H hH c r0
    (∀ u v, EdgePair H hH w u v →
      (gᴴ * Qproj ({u, v} : Finset M) * g) * (pauliZ ⊗ₖ (1 : CMatrix M M)) =
      (pauliZ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * Qproj ({u, v} : Finset M) * g)) ∧
    (∀ T, Matching H hH w T →
      (gᴴ * Qproj T * g) * (pauliZ ⊗ₖ (1 : CMatrix M M)) =
      (pauliZ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * Qproj T * g)) := by
  have hg' : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hG' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg').1 :=
    r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG
  have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  let Fpkg' := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg'
  let F' := Fpkg'.1
  have hSqW := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 gᴴ hg' hG'
  dsimp only at hSqW
  have hEdgeComm (u v : M) (hEp : EdgePair H hH (largeWeight H hH c r0) u v) :
      (gᴴ * Qproj ({u, v} : Finset M) * g) * (pauliZ ⊗ₖ (1 : CMatrix M M)) =
      (pauliZ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * Qproj ({u, v} : Finset M) * g) := by
    obtain ⟨hHuv, _, hWeight⟩ := hEp
    have huv : u ≠ v := fun h => hHuv (h ▸ hDiag u)
    have hSat (x y : M) (hxy : H x y * H y x = largeWeight H hH c r0) :
        ‖(((F'.cK e3Vec / 2 : ℝ) : ℂ) * H x y)‖ = 1 := by
      have hSym : H y x = star (H x y) := (congrFun (congrFun hH.eq y) x).symm
      have hProd : H x y * H y x = ((‖H x y‖ ^ 2 : ℝ) : ℂ) := by
        rw [hSym, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hSq : (((F'.cK e3Vec / 2 : ℝ) : ℂ) ^ 2) * ((‖H x y‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← hProd, hxy]; exact hSqW
      have hNormSq : (‖(((F'.cK e3Vec / 2 : ℝ) : ℂ) * H x y)‖ : ℝ) ^ 2 = 1 := by
        have hR := congrArg Complex.re hSq
        simp only [Complex.one_re, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hR ⊢
        simpa [pow_two, Complex.mul_re] using hR
      nlinarith [norm_nonneg (((F'.cK e3Vec / 2 : ℝ) : ℂ) * H x y)]
    have hSat_uv := hSat u v hWeight
    have hSat_vu := hSat v u (by rw [mul_comm]; exact hWeight)
    have hZ_uv := r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice gᴴ hg' u v huv hSat_uv
    have hZ_vu := r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice gᴴ hg' v u huv.symm hSat_vu
    -- Show `Qproj {u, v}` commutes with `M_Z := g * (pauliZ ⊗ₖ 1) * gᴴ`!
    let MZ : Gate := g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ
    have hMZ_eq : MZ = gᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * gᴴ := by
      rw [Matrix.conjTranspose_conjTranspose, pauliVec_e3]
    have hMZ_herm : MZ.IsHermitian := by
      have hPZ : pauliZ.IsHermitian := by
        rw [Matrix.IsHermitian]; ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ]
      rw [Matrix.IsHermitian]
      simp only [MZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPZ.eq, Matrix.mul_assoc]
    have hMZ_out (a1 a2 : Qubit) (x k : M) (hx : x ∈ ({u, v} : Finset M)) (hk : k ∉ ({u, v} : Finset M)) :
        MZ (a1, x) (a2, k) = 0 := by
      have hFrom (p q : M) (hZ : ∀ l, l ≠ q → F'.A e3Vec p l = 0 ∧ F'.E e3Vec p l = 0)
          (hB : ∀ l, F'.B e3Vec p l = 0 ∧ F'.B e3Vec l p = 0) (hkq : k ≠ q) :
          MZ (a1, p) (a2, k) = 0 := by
        rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl
        · rw [hMZ_eq, ← Fpkg'.2.1 e3Vec p k]; exact (hZ k hkq).1
        · rw [hMZ_eq, ← Fpkg'.2.2.1 e3Vec p k]; exact (hB k).1
        · have hSym := (congrFun (congrFun hMZ_herm.eq (1, p)) (0, k)).symm
          simp only [Matrix.conjTranspose_apply] at hSym
          rw [hSym, hMZ_eq, ← Fpkg'.2.2.1 e3Vec k p, (hB k).2, star_zero]
        · rw [hMZ_eq, ← Fpkg'.2.2.2 e3Vec p k]; exact (hZ k hkq).2
      rcases Finset.mem_insert.mp hx with hxu | hx'
      · rw [hxu]
        exact hFrom u v hZ_uv.2.2.1 hZ_uv.2.2.2 (fun h => hk (by simp [h]))
      · rw [Finset.mem_singleton.mp hx']
        exact hFrom v u hZ_vu.2.2.1 hZ_vu.2.2.2 (fun h => hk (by simp [h]))
    have hQdiag : Qproj ({u, v} : Finset M) =
        Matrix.diagonal (fun p : Qubit × M => if p.2 ∈ ({u, v} : Finset M) then (1 : ℂ) else 0) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
        simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Prod.mk.injEq, ha, hm]
    have hCommMZ : Qproj ({u, v} : Finset M) * MZ = MZ * Qproj ({u, v} : Finset M) := by
      rw [hQdiag]
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h1 : m1 ∈ ({u, v} : Finset M) <;> by_cases h2 : m2 ∈ ({u, v} : Finset M)
      · simp [h1, h2]
      · simp only [h1, h2, if_true, if_false, one_mul, mul_zero]
        exact hMZ_out a1 a2 m1 m2 h1 h2
      · simp only [h1, h2, if_true, if_false, zero_mul, mul_one]
        have hSym := (congrFun (congrFun hMZ_herm.eq (a1, m1)) (a2, m2)).symm
        simp only [Matrix.conjTranspose_apply] at hSym
        rw [hSym, hMZ_out a2 a1 m2 m1 h2 h1, star_zero]
      · simp [h1, h2]
    calc
      (gᴴ * Qproj ({u, v} : Finset M) * g) * (pauliZ ⊗ₖ (1 : CMatrix M M))
          = gᴴ * (Qproj ({u, v} : Finset M) * MZ) * g := by
            simp only [MZ, Matrix.mul_assoc, hgL, Matrix.mul_one]
      _ = gᴴ * (MZ * Qproj ({u, v} : Finset M)) * g := by rw [hCommMZ]
      _ = (pauliZ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * Qproj ({u, v} : Finset M) * g) := by
            simp only [MZ, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc gᴴ g, hgL, Matrix.one_mul]
  refine ⟨hEdgeComm, ?_⟩
  intro T ⟨u₁, v₁, u₂, v₂, hE1, hE2, hne12, hTeq⟩
  rw [hTeq]
  have hDisj : Disjoint ({u₁, v₁} : Finset M) {u₂, v₂} := by
    rw [← hE1.2.1, ← hE2.2.1, Finset.disjoint_left]
    intro x hx1 hx2
    exact hne12 ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hSplit : Qproj (({u₁, v₁} : Finset M) ∪ {u₂, v₂}) =
      Qproj ({u₁, v₁} : Finset M) + Qproj ({u₂, v₂} : Finset M) := by
    rw [← Matrix.kronecker_add]
    congr 1; ext i j
    simp only [Matrix.add_apply, mediatorSupportProj, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : i ∈ ({u₁, v₁} : Finset M)
      · have h2 : i ∉ ({u₂, v₂} : Finset M) := Finset.disjoint_left.mp hDisj h1
        simp only [Finset.mem_union, h1, h2, true_or, if_true, if_false, add_zero]
      · by_cases h2 : i ∈ ({u₂, v₂} : Finset M) <;>
          simp only [Finset.mem_union, h1, h2, false_or, or_false, if_true, if_false, zero_add, add_zero]
    · simp only [hij, if_false, add_zero]
  rw [hSplit, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add,
    hEdgeComm u₁ v₁ hE1, hEdgeComm u₂ v₂ hE2]

include hDiag hNe hKern hSlice hr in
/-- **Single-Edge `P₀ - P₁ ∉ InStrictB2L H` Obstruction (100% Coordinate-Free):**
For ANY matching image `S_m = g(compSet d)` of a large component `d`, and ANY single saturated
edge `E₁ = {u, v} ⊆ S_m`, writing `P := gᴴ * Qproj {u, v} * g` with Site-A blocks
`P₀ i j := P (0, i) (0, j)` and `P₁ i j := P (1, i) (1, j)`:
1. `(P₀ * H).trace = 0` (via `Tr_A(pauliZ) = 0`),
2. `P₀ * H = H * P₀`, and
3. `¬ InStrictB2L H (P₀ - P₁)`! -/
theorem r3_g16_single_edge_proj_diff_not_in_L
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (r0 : M) (hr0 : r0 ∈ compSet H hH d)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S_m : Finset M) (hMoveG : g * Qproj (compSet H hH d) * gᴴ = Qproj S_m)
    (u v : M) (hEp : EdgePair H hH (largeWeight H hH d r0) u v)
    (hSub : ({u, v} : Finset M) ⊆ S_m) :
    let P : Gate := gᴴ * Qproj ({u, v} : Finset M) * g
    let P₀ : CMatrix M M := fun i j => P (0, i) (0, j)
    let P₁ : CMatrix M M := fun i j => P (1, i) (1, j)
    (P₀ * H).trace = 0 ∧ P₀ * H = H * P₀ ∧ ¬ InStrictB2L H (P₀ - P₁) := by
  let P : Gate := gᴴ * Qproj ({u, v} : Finset M) * g
  let P₀ : CMatrix M M := fun i j => P (0, i) (0, j)
  let P₁ : CMatrix M M := fun i j => P (1, i) (1, j)
  dsimp only
  have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  have hPcommZ : P * (pauliZ ⊗ₖ (1 : CMatrix M M)) = (pauliZ ⊗ₖ (1 : CMatrix M M)) * P :=
    (r3_g16_edge_and_matching_proj_commutes_pauliZ ctx H hH hDiag hNe hKern hSlice hr d hd r0 hr0 g hg hG).1 u v hEp
  -- `P` is block-diagonal in Site A (`P (0, i) (1, j) = 0`, `P (1, i) (0, j) = 0`)!
  have hP_off (i j : M) : P (0, i) (1, j) = 0 ∧ P (1, i) (0, j) = 0 := by
    have h01 := congrFun (congrFun hPcommZ (0, i)) (1, j)
    have h10 := congrFun (congrFun hPcommZ (1, i)) (0, j)
    have hPZ_diag : (pauliZ ⊗ₖ (1 : CMatrix M M)) =
        Matrix.diagonal (fun p : Qubit × M => if p.1 = 0 then (1 : ℂ) else -1) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl <;>
        by_cases hm : m1 = m2 <;> simp [pauliZ, Matrix.kroneckerMap_apply, Prod.mk.injEq, hm]
    rw [hPZ_diag, Matrix.mul_diagonal, Matrix.diagonal_mul] at h01 h10
    simp only [one_ne_zero, if_false, if_true, mul_neg_one, one_mul, neg_one_mul, mul_one] at h01 h10
    exact ⟨by linear_combination -h01 / 2, by linear_combination h10 / 2⟩
  -- `P` is supported inside `compSet d`: `P * Qproj (compSet d) = P` and `Qproj (compSet d) * P = P`!
  have hQsub : Qproj ({u, v} : Finset M) * Qproj S_m = Qproj ({u, v} : Finset M) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1; ext i j
    simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ ({u, v} : Finset M)
      · simp [hi, hSub hi]
      · simp [hi]
    · simp [hij]
  have hP_suppR : P * Qproj (compSet H hH d) = P := by
    calc
      gᴴ * Qproj ({u, v} : Finset M) * g * Qproj (compSet H hH d)
          = gᴴ * Qproj ({u, v} : Finset M) * (g * Qproj (compSet H hH d) * gᴴ) * g := by
            simp only [Matrix.mul_assoc, hgL, Matrix.mul_one]
      _ = gᴴ * (Qproj ({u, v} : Finset M) * Qproj S_m) * g := by rw [hMoveG]; simp only [Matrix.mul_assoc]
      _ = P := by rw [hQsub]
  have hP_suppL : Qproj (compSet H hH d) * P = P := by
    have hP_herm : P.IsHermitian := by
      have hQh : (Qproj ({u, v} : Finset M)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        congr 1; ext i j
        simp only [Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      rw [Matrix.IsHermitian]
      simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQh.eq, Matrix.mul_assoc]
    have hQdh : (Qproj (compSet H hH d)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      congr 1; ext i j
      simp only [Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    calc
      Qproj (compSet H hH d) * P = (P * Qproj (compSet H hH d))ᴴ := by
        rw [Matrix.conjTranspose_mul, hP_herm.eq, hQdh.eq]
      _ = Pᴴ := by rw [hP_suppR]
      _ = P := hP_herm.eq
  have hP0_supp (i j : M) (h : i ∉ compSet H hH d ∨ j ∉ compSet H hH d) : P₀ i j = 0 := by
    have hQd_diag : Qproj (compSet H hH d) =
        Matrix.diagonal (fun p : Qubit × M => if p.2 ∈ compSet H hH d then (1 : ℂ) else 0) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
        simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Prod.mk.injEq, ha, hm]
    rcases h with hi | hj
    · have h0 := congrFun (congrFun hP_suppL (0, i)) (0, j)
      rw [hQd_diag, Matrix.diagonal_mul, if_neg hi, zero_mul] at h0; exact h0.symm
    · have h0 := congrFun (congrFun hP_suppR (0, i)) (0, j)
      rw [hQd_diag, Matrix.mul_diagonal, if_neg hj, mul_zero] at h0; exact h0.symm
  -- From `r3_g16_comp_structure`: `Kc` on `compSet d` satisfies `((1 ⊗ Pc) * gᴴ (pauliZ ⊗ 1) g) = ε_fwd • (1 ⊗ Kc)`!
  obtain ⟨hd4, hMargA, cK_fwd, _, ε_fwd, _, T_c, _, hcK_ne, _, _, hε_fwd, _, _, _, _, _, _, _,
    hPullZL, hPullZR, _⟩ := r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd g hg hG
  have hPc_eq : Matrix.diagonal (fun i : M => if compOf H hH i = d then (1 : ℂ) else 0) =
      mediatorSupportProj (compSet H hH d) := by
    ext i j; by_cases hij : i = j <;> simp [mediatorSupportProj, compSet, hij]
  rw [hPc_eq] at hPullZL hPullZR
  let Kc : CMatrix M M := fun i j =>
    if compOf H hH i = d ∧ compOf H hH j = d then ((cK_fwd / 2 : ℝ) : ℂ) * H i j else 0
  have hScaleNe : ((ε_fwd * (cK_fwd / 2) : ℝ) : ℂ) ≠ 0 := by
    have hεne : ε_fwd ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hεne (div_ne_zero hcK_ne two_ne_zero))
  -- Step 1: `P₀ * H = H * P₀` (since `Qproj {u,v}` commutes with `pauliZ ⊗ 1`!)
  have hP_comm_Kc : P * ((1 : QMat) ⊗ₖ Kc) = ((1 : QMat) ⊗ₖ Kc) * P := by
    have hQcommZ : Qproj ({u, v} : Finset M) * (pauliZ ⊗ₖ (1 : CMatrix M M)) =
        (pauliZ ⊗ₖ (1 : CMatrix M M)) * Qproj ({u, v} : Finset M) := by
      simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hP_Z : P * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) =
        (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * P := by
      calc
        gᴴ * Qproj ({u, v} : Finset M) * g * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g)
            = gᴴ * (Qproj ({u, v} : Finset M) * (pauliZ ⊗ₖ (1 : CMatrix M M))) * g := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgR, Matrix.one_mul]
        _ = gᴴ * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Qproj ({u, v} : Finset M)) * g := by rw [hQcommZ]
        _ = (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * P := by
              simp only [P, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgR, Matrix.one_mul]
    have hL : P * ((ε_fwd : ℂ) • ((1 : QMat) ⊗ₖ Kc)) =
        P * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) := by
      rw [← hPullZL, ← Matrix.mul_assoc, hP_suppR]
    have hR : ((ε_fwd : ℂ) • ((1 : QMat) ⊗ₖ Kc)) * P =
        (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * P := by
      rw [← hPullZR, Matrix.mul_assoc, hP_suppL]
    have hSm : (ε_fwd : ℂ) • (P * ((1 : QMat) ⊗ₖ Kc)) = (ε_fwd : ℂ) • (((1 : QMat) ⊗ₖ Kc) * P) := by
      rw [← Matrix.mul_smul, ← Matrix.smul_mul, hL, hR, hP_Z]
    have hεC : (ε_fwd : ℂ) ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
    exact smul_right_injective _ hεC hSm
  have hP0_comm_H : P₀ * H = H * P₀ := by
    ext i j
    have h0 := congrFun (congrFun hP_comm_Kc (0, i)) (0, j)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at h0
    have hL : ∑ a : Qubit, ∑ k : M, P (0, i) (a, k) * ((1 : QMat) ⊗ₖ Kc) (a, k) (0, j) =
        ((cK_fwd / 2 : ℝ) : ℂ) * (P₀ * H) i j := by
      rw [Finset.sum_eq_single (0 : Qubit)]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        by_cases hkd : compOf H hH k = d
        · by_cases hjd : compOf H hH j = d
          · simp only [Kc, hkd, hjd, and_self, if_true]; ring
          · have hHkj : H k j = 0 := by
              by_contra hne
              exact hjd (((compOf_eq_iff H hH k j).mpr (Relation.ReflTransGen.single
                ⟨fun h => hne (h ▸ hDiag k), hne⟩)).symm.trans hkd)
            simp [Kc, hjd, hHkj]
        · have hk' : k ∉ compSet H hH d := by simp [compSet, hkd]
          simp [Kc, hkd, P₀, hP0_supp i k (Or.inr hk')]
      · intro a _ ha; apply Finset.sum_eq_zero; intro k _
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne ha]
      · simp
    have hR : ∑ a : Qubit, ∑ k : M, ((1 : QMat) ⊗ₖ Kc) (0, i) (a, k) * P (a, k) (0, j) =
        ((cK_fwd / 2 : ℝ) : ℂ) * (H * P₀) i j := by
      rw [Finset.sum_eq_single (0 : Qubit)]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        by_cases hkd : compOf H hH k = d
        · by_cases hid : compOf H hH i = d
          · simp only [Kc, hid, hkd, and_self, if_true]; ring
          · have hHik : H i k = 0 := by
              by_contra hne
              exact hid (((compOf_eq_iff H hH i k).mpr (Relation.ReflTransGen.single
                ⟨fun h => hne (h ▸ hDiag i), hne⟩)).trans hkd)
            simp [Kc, hid, hHik]
        · have hk' : k ∉ compSet H hH d := by simp [compSet, hkd]
          simp [Kc, hkd, P₀, hP0_supp k j (Or.inl hk')]
      · intro a _ ha; apply Finset.sum_eq_zero; intro k _
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm ha)]
      · simp
    rw [hL, hR] at h0
    have hcK2 : ((cK_fwd / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hcK_ne two_ne_zero)
    exact mul_left_cancel₀ hcK2 h0
  -- Step 2: `(P₀ * H).trace = 0` via `Tr_A(pauliZ) = 0`!
  have hTrP0H : (P₀ * H).trace = 0 := by
    let E00 : QMat := Matrix.single 0 0 (1 : ℂ)
    have hLHS : ((E00 ⊗ₖ (1 : CMatrix M M)) * P * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g)).trace =
        ((ε_fwd * (cK_fwd / 2) : ℝ) : ℂ) * (P₀ * H).trace := by
      have hMid : P * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) =
          (ε_fwd : ℂ) • (P * ((1 : QMat) ⊗ₖ Kc)) := by
        calc
          P * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g)
              = (P * Qproj (compSet H hH d)) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) := by
                rw [hP_suppR]
          _ = P * (Qproj (compSet H hH d) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g)) :=
                Matrix.mul_assoc _ _ _
          _ = P * ((ε_fwd : ℂ) • ((1 : QMat) ⊗ₖ Kc)) := by rw [hPullZL]
          _ = (ε_fwd : ℂ) • (P * ((1 : QMat) ⊗ₖ Kc)) := Matrix.mul_smul _ _ _
      rw [Matrix.mul_assoc (E00 ⊗ₖ (1 : CMatrix M M)), hMid, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul]
      have hTr : ((E00 ⊗ₖ (1 : CMatrix M M)) * (P * ((1 : QMat) ⊗ₖ Kc))).trace =
          ((cK_fwd / 2 : ℝ) : ℂ) * (P₀ * H).trace := by
        rw [Matrix.trace, Fintype.sum_prod_type]
        simp only [Matrix.diag_apply]
        rw [Finset.sum_eq_single (0 : Qubit)]
        · rw [Matrix.trace, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (0 : Qubit)]
          · rw [Finset.sum_eq_single i]
            · simp only [E00, Matrix.kroneckerMap_apply, Matrix.single_apply_same, Matrix.one_apply_eq,
                one_mul]
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
              · simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro k _
                simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
                by_cases hkd : compOf H hH k = d
                · by_cases hid : compOf H hH i = d
                  · simp only [Kc, hkd, hid, and_self, if_true, P₀]; ring
                  · have hHki : H k i = 0 := by
                      by_contra hne
                      exact hid (((compOf_eq_iff H hH k i).mpr (Relation.ReflTransGen.single
                        ⟨fun h => hne (h ▸ hDiag k), hne⟩)).symm.trans hkd)
                    simp [Kc, hid, hHki]
                · have hk' : k ∉ compSet H hH d := by simp [compSet, hkd]
                  simp [Kc, hkd, P₀, hP0_supp i k (Or.inr hk')]
              · intro a _ ha; apply Finset.sum_eq_zero; intro k _
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne ha]
              · simp
            · intro k _ hki; simp [E00, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hki)]
            · simp
          · intro a _ ha; apply Finset.sum_eq_zero; intro k _
            simp [E00, Matrix.kroneckerMap_apply, Ne.symm ha]
          · simp
        · intro a _ ha; apply Finset.sum_eq_zero; intro i _
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro a' _; apply Finset.sum_eq_zero; intro k _
          simp [E00, Matrix.kroneckerMap_apply, Ne.symm ha]
        · simp
      rw [hTr, Complex.ofReal_mul]; ring
    -- Compute the SAME trace on `S_m` using cyclicity + `g (E00 ⊗ 1) gᴴ`!
    have hRHS : ((E00 ⊗ₖ (1 : CMatrix M M)) * P * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g)).trace = 0 := by
      have hg' : localLiftA gᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
      have hG' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg').1 :=
        r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice d hd g hg hG
      let Fpkg' := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg'
      let F' := Fpkg'.1
      have hSqW' := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr d hd r0 hr0 gᴴ hg' hG'
      dsimp only at hSqW'
      obtain ⟨hHuv, _, hWeight⟩ := hEp
      have huv : u ≠ v := fun h => hHuv (h ▸ hDiag u)
      have hSat (x y : M) (hxy : H x y * H y x = largeWeight H hH d r0) :
          ‖(((F'.cK e3Vec / 2 : ℝ) : ℂ) * H x y)‖ = 1 := by
        have hSym : H y x = star (H x y) := (congrFun (congrFun hH.eq y) x).symm
        have hProd : H x y * H y x = ((‖H x y‖ ^ 2 : ℝ) : ℂ) := by
          rw [hSym, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hSq : (((F'.cK e3Vec / 2 : ℝ) : ℂ) ^ 2) * ((‖H x y‖ ^ 2 : ℝ) : ℂ) = 1 := by
          rw [← hProd, hxy]; exact hSqW'
        have hNormSq : (‖(((F'.cK e3Vec / 2 : ℝ) : ℂ) * H x y)‖ : ℝ) ^ 2 = 1 := by
          have hR := congrArg Complex.re hSq
          simp only [Complex.one_re, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hR ⊢
          simpa [pow_two, Complex.mul_re] using hR
        nlinarith [norm_nonneg (((F'.cK e3Vec / 2 : ℝ) : ℂ) * H x y)]
      have hZ_uv := r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice gᴴ hg' u v huv (hSat u v hWeight)
      have hZ_vu := r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice gᴴ hg' v u huv.symm
        (hSat v u (by rw [mul_comm]; exact hWeight))
      -- `E00 = (1/2) (1 + pauliZ)`, so `g (E00 ⊗ 1) gᴴ * Qproj {u,v} = (1/2) (1_A ⊗ (Π_{u,v} + (cK'/2) H|_{u,v}))`!
      have hE00 : E00 = ((2 : ℂ)⁻¹) • ((1 : QMat) + pauliZ) := by
        ext a b; fin_cases a <;> fin_cases b <;> (simp [E00, pauliZ]; try ring)
      have hConj : ((E00 ⊗ₖ (1 : CMatrix M M)) * P * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g)).trace =
          ((g * (E00 ⊗ₖ (1 : CMatrix M M)) * gᴴ) * Qproj ({u, v} : Finset M) * (pauliZ ⊗ₖ (1 : CMatrix M M))).trace := by
        have h1 : (E00 ⊗ₖ (1 : CMatrix M M)) * P * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) =
            gᴴ * ((g * (E00 ⊗ₖ (1 : CMatrix M M)) * gᴴ) * Qproj ({u, v} : Finset M) * (pauliZ ⊗ₖ (1 : CMatrix M M))) * g := by
          simp only [P, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hgL, Matrix.one_mul,
            ← Matrix.mul_assoc g gᴴ, hgR]
        rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hgR, Matrix.one_mul]
      rw [hConj, hE00, Matrix.smul_kronecker, Matrix.add_kronecker, Matrix.one_kronecker_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hgR,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.add_mul,
        Matrix.trace_add]
      -- First term: `Tr(Qproj {u, v} * (pauliZ ⊗ 1)) = Tr(pauliZ) * Tr(Π_{u, v}) = 0`!
      have hTr1 : (Qproj ({u, v} : Finset M) * (pauliZ ⊗ₖ (1 : CMatrix M M))).trace = 0 := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_kronecker]
        have hPZ0 : pauliZ.trace = 0 := by simp [Matrix.trace, pauliZ]
        rw [hPZ0, zero_mul]
      -- Second term: `(g * (pauliZ ⊗ 1) * gᴴ) * Qproj {u, v}` is `1_A ⊗ (cK'/2 • H|_{u,v})`,
      -- whose product with `pauliZ ⊗ 1` has `Tr_A(pauliZ) = 0`!
      have hTr2 : ((g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * Qproj ({u, v} : Finset M) *
          (pauliZ ⊗ₖ (1 : CMatrix M M))).trace = 0 := by
        have hMZ_eq (a : Qubit) (m : M) (hm : m ∈ ({u, v} : Finset M)) :
            (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) (a, m) (a, m) = 0 := by
          have hMZ' : g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ =
              gᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * gᴴ := by
            rw [Matrix.conjTranspose_conjTranspose, pauliVec_e3]
          rw [hMZ']
          rcases Finset.mem_insert.mp hm with hmu | hm'
          · rw [hmu]
            rcases qubit_cases a with rfl | rfl
            · rw [← Fpkg'.2.1 e3Vec u u]; exact (hZ_uv.2.2.1 u huv).1
            · rw [← Fpkg'.2.2.2 e3Vec u u]; exact (hZ_uv.2.2.1 u huv).2
          · rw [Finset.mem_singleton.mp hm']
            rcases qubit_cases a with rfl | rfl
            · rw [← Fpkg'.2.1 e3Vec v v]; exact (hZ_vu.2.2.1 v huv.symm).1
            · rw [← Fpkg'.2.2.2 e3Vec v v]; exact (hZ_vu.2.2.1 v huv.symm).2
        rw [Matrix.trace, Fintype.sum_prod_type]
        simp only [Matrix.diag_apply]
        apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro m _
        have hQPZ : Qproj ({u, v} : Finset M) * (pauliZ ⊗ₖ (1 : CMatrix M M)) =
            Matrix.diagonal (fun p : Qubit × M =>
              if p.2 ∈ ({u, v} : Finset M) then (if p.1 = 0 then (1 : ℂ) else -1) else 0) := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl <;>
            by_cases hm : m1 = m2 <;>
            simp [← Matrix.mul_kronecker_mul, pauliZ, mediatorSupportProj, Matrix.kroneckerMap_apply,
              Prod.mk.injEq, hm]
        rw [Matrix.mul_assoc, hQPZ, Matrix.mul_diagonal]
        by_cases hm : m ∈ ({u, v} : Finset M)
        · rw [if_pos hm, hMZ_eq a m hm, zero_mul]
        · rw [if_neg hm, mul_zero]
      rw [Matrix.one_mul, hTr1, hTr2, add_zero, smul_zero]
    exact mul_left_cancel₀ hScaleNe (by rw [← hLHS, hRHS, mul_zero])
  -- Step 3: `¬ InStrictB2L H (P₀ - P₁)`!
  refine ⟨hTrP0H, hP0_comm_H, ?_⟩
  intro hDiffL
  -- First show `P₀ + P₁ ∈ InStrictB2L H` (via `compressedEffect ctx.ω.matrix (localLiftA g) u + ... v`)!
  have hEachL (x : M) : InStrictB2L H (compressedEffect ctx.ω.matrix (localLiftA g) x) := by
    apply mem_L_complex_of_ann_kern H hDiag hNe
    intro X hXd hTrH
    exact (ctx.hAnn (localLiftA g) hg X ((hKern X).mpr ⟨hXd, hTrH⟩)).2 x
  have hSumEff : compressedEffect ctx.ω.matrix (localLiftA g) u +
      compressedEffect ctx.ω.matrix (localLiftA g) v = ((2 : ℂ)⁻¹) • (P₀ + P₁) := by
    have huv : u ≠ v := fun h => hEp.1 (h ▸ hDiag u)
    ext i j
    have hEff (x : M) : compressedEffect ctx.ω.matrix (localLiftA g) x i j =
        ((2 : ℂ)⁻¹) * ((gᴴ * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * g) (0, i) (0, j) +
                       (gᴴ * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * g) (1, i) (1, j)) := by
      have hLift (Y : Gate) (a1 b1 a2 b2 : Qubit) (m1 m2 : M) :
          localLiftA Y ((a1, b1), m1) ((a2, b2), m2) = if b1 = b2 then Y (a1, m1) (a2, m2) else 0 := by
        simp [HeadlineShadowGQFTExclusion.localLiftA_apply]
      have hMid : (localLiftA g)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * localLiftA g =
          localLiftA (gᴴ * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * g) := by
        have hS : ((1 : PMat) ⊗ₖ Matrix.single x x (1 : ℂ)) =
            localLiftA ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) := by
          ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
          simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Prod.mk.injEq]
          by_cases hb : b1 = b2 <;> by_cases ha : a1 = a2 <;> simp [hb, ha]
        rw [hS, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
          HeadlineShadowGQFTExclusion.localLiftA_mul,
          HeadlineShadowGQFTExclusion.localLiftA_mul]
      rw [compressedEffect, hMid]
      simp only [Fintype.sum_prod_type, hLift]
      have hSumB (a1 a2 : Qubit) :
          ∑ b1 : Qubit, ∑ b2 : Qubit,
            ctx.ω.matrix (a1, b1) (a2, b2) *
              (if b2 = b1 then (gᴴ * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * g) (a2, i) (a1, j) else 0) =
          reducedA_r3 ctx.ω.matrix a1 a2 *
            (gᴴ * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * g) (a2, i) (a1, j) := by
        have hInner (b1 : Qubit) :
            ∑ b2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) *
              (if b2 = b1 then (gᴴ * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * g) (a2, i) (a1, j) else 0) =
            ctx.ω.matrix (a1, b1) (a2, b1) *
              (gᴴ * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * g) (a2, i) (a1, j) := by
          rw [Finset.sum_eq_single b1]
          · simp
          · intro b2 _ hb2; simp [hb2]
          · simp
        simp_rw [hInner, ← Finset.sum_mul]
        rfl
      have hSwap :
          ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
            ctx.ω.matrix (a1, b1) (a2, b2) *
              (if b2 = b1 then (gᴴ * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * g) (a2, i) (a1, j) else 0) =
          ∑ a1 : Qubit, ∑ a2 : Qubit,
            reducedA_r3 ctx.ω.matrix a1 a2 *
              (gᴴ * ((1 : QMat) ⊗ₖ Matrix.single x x (1 : ℂ)) * g) (a2, i) (a1, j) := by
        apply Finset.sum_congr rfl; intro a1 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a2 _
        exact hSumB a1 a2
      rw [hSwap, hMargA]
      simp [Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    rw [Matrix.add_apply, hEff u, hEff v]
    have hProjSum : Qproj ({u, v} : Finset M) =
        ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) + ((1 : QMat) ⊗ₖ Matrix.single v v (1 : ℂ)) := by
      rw [← Matrix.kronecker_add]
      congr 1; ext a b
      simp only [Matrix.add_apply, mediatorSupportProj, Matrix.diagonal_apply, Matrix.single_apply]
      by_cases hab : a = b
      · subst hab
        by_cases ha : u = a
        · subst ha; simp [huv.symm]
        · by_cases hv : v = a
          · subst hv; simp [huv]
          · simp [Ne.symm ha, Ne.symm hv, ha, hv]
      · have h1 : ¬ (u = a ∧ u = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
        have h2 : ¬ (v = a ∧ v = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
        simp [hab, h1, h2]
    have hPsum : P = gᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * g +
        gᴴ * ((1 : QMat) ⊗ₖ Matrix.single v v (1 : ℂ)) * g := by
      simp only [P, hProjSum, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, P₀, P₁, hPsum]
    ring
  have hSumL : InStrictB2L H (P₀ + P₁) := by
    have h2 : InStrictB2L H ((2 : ℂ) • (((2 : ℂ)⁻¹) • (P₀ + P₁))) := by
      rw [← hSumEff]
      exact inStrictB2L_smul (2 : ℂ) (inStrictB2L_add (hEachL u) (hEachL v))
    simpa [smul_smul] using h2
  have hP0L : InStrictB2L H P₀ := by
    have h := inStrictB2L_smul ((2 : ℂ)⁻¹) (inStrictB2L_add hSumL hDiffL)
    have hEq : ((2 : ℂ)⁻¹) • ((P₀ + P₁) + (P₀ - P₁)) = P₀ := by
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
    rwa [hEq] at h
  obtain ⟨μ, lam, hP0_eq⟩ := hP0L
  -- From `P₀ * H = H * P₀`, `μ` is constant on `compSet d`, so `P₀ = c₀ • 1_{d} + lam • H|_{d}`!
  have hLam0 : lam = 0 := by
    have hTrH2 : (H * H).trace ≠ 0 := by
      intro h0
      apply hNe; ext i j
      have hRe : ∑ a : M, ∑ b : M, Complex.normSq (H a b) = 0 := by
        have hR := congrArg Complex.re h0
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
          Complex.zero_re] at hR
        rw [← hR]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        have hSym : H b a = star (H a b) := (congrFun (congrFun hH.eq b) a).symm
        rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      have hEach := Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg (fun b _ => Complex.normSq_nonneg (H a b))) |>.mp hRe i (Finset.mem_univ i)
      have hEntry := Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Complex.normSq_nonneg (H i b))
        |>.mp hEach j (Finset.mem_univ j)
      exact Complex.normSq_eq_zero.mp hEntry
    have hTrDiag : (Matrix.diagonal μ * H).trace = 0 := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hDiag]
    rw [hP0_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, hTrDiag, zero_add] at hTrP0H
    exact (mul_eq_zero.mp hTrP0H).resolve_right hTrH2
  have hP0_diag : P₀ = Matrix.diagonal μ := by rw [hP0_eq, hLam0, zero_smul, add_zero]
  -- `P₀` is a diagonal projection (`P₀ * P₀ = P₀`) commuting with `H` on connected `compSet d`,
  -- with `Tr(P₀) = 2` (impossible on 4-vertex connected `compSet d`!)
  have hP_idem : P * P = P := by
    have hQidem : Qproj ({u, v} : Finset M) * Qproj ({u, v} : Finset M) = Qproj ({u, v} : Finset M) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      congr 1; ext i j
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ ({u, v} : Finset M) <;> simp [mediatorSupportProj]
      · simp [mediatorSupportProj, hij]
    calc
      gᴴ * Qproj ({u, v} : Finset M) * g * (gᴴ * Qproj ({u, v} : Finset M) * g)
          = gᴴ * (Qproj ({u, v} : Finset M) * (g * gᴴ) * Qproj ({u, v} : Finset M)) * g := by
            simp only [Matrix.mul_assoc]
      _ = gᴴ * (Qproj ({u, v} : Finset M) * Qproj ({u, v} : Finset M)) * g := by rw [hgR, Matrix.mul_one]
      _ = P := by rw [hQidem]
  have hP0_idem : P₀ * P₀ = P₀ := by
    ext i j
    have h0 := congrFun (congrFun hP_idem (0, i)) (0, j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h0
    rw [Finset.sum_eq_single (0 : Qubit)] at h0
    · exact h0
    · intro a _ ha
      rcases qubit_cases a with rfl | rfl
      · exact (ha rfl).elim
      · apply Finset.sum_eq_zero; intro k _; rw [(hP_off i k).1, zero_mul]
    · simp
  have hμ01 (i : M) : μ i = 0 ∨ μ i = 1 := by
    have h0 := congrFun (congrFun hP0_idem i) i
    rw [hP0_diag, Matrix.diagonal_mul_diagonal] at h0
    simp only [Matrix.diagonal_apply_eq] at h0
    rcases mul_eq_zero.mp (show μ i * (μ i - 1) = 0 by linear_combination h0) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hμConst (x y : M) (hxy : compOf H hH x = compOf H hH y) : μ x = μ y := by
    have hp := (compOf_eq_iff H hH x y).mp hxy
    clear hxy
    induction hp with
    | refl => rfl
    | @tail b z _ hbz ih =>
      have hc := congrFun (congrFun hP0_comm_H b) z
      rw [hP0_diag, Matrix.diagonal_mul, Matrix.mul_diagonal] at hc
      have hEq : (μ b - μ z) * H b z = 0 := by linear_combination hc
      have hbz' : μ b = μ z := sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right hbz.2)
      exact ih.trans hbz'
  have hμOut (i : M) (hi : i ∉ compSet H hH d) : μ i = 0 := by
    have h0 := congrFun (congrFun hP0_diag i) i
    simp only [Matrix.diagonal_apply_eq] at h0
    rw [hP0_supp i i (Or.inl hi)] at h0; exact h0.symm
  -- Compute `Tr(P₀) = 2` vs `Tr(P₀) ∈ {0, 4}`!
  have hTrP0 : P₀.trace = 2 := by
    have hTrP : P.trace = 4 := by
      have huv : u ≠ v := fun h => hEp.1 (h ▸ hDiag u)
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hgR, Matrix.one_mul,
        Matrix.trace_kronecker, Matrix.trace_one]
      have hTrM : (mediatorSupportProj ({u, v} : Finset M)).trace = 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, mediatorSupportProj, Matrix.diagonal_apply_eq,
          Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_pair huv]
        norm_num
      rw [hTrM]
      have hCardQ : (Fintype.card Qubit : ℂ) = 2 := by norm_num
      rw [hCardQ]; norm_num
    have hP1_eq : P₁.trace = P₀.trace := by
      have hZtr : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * P).trace = 0 := by
        have h1 : (pauliZ ⊗ₖ (1 : CMatrix M M)) * P =
            gᴴ * ((g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * Qproj ({u, v} : Finset M)) * g := by
          simp only [P, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hgL, Matrix.one_mul]
        rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hgR, Matrix.one_mul]
        have hg' : localLiftA gᴴ ∈ ctx.G := by
          rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
        have hG' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg').1 :=
          r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice d hd g hg hG
        let Fpkg' := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg'
        let F' := Fpkg'.1
        have hSqW' := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr d hd r0 hr0 gᴴ hg' hG'
        dsimp only at hSqW'
        obtain ⟨hHuv, _, hWeight⟩ := hEp
        have huv : u ≠ v := fun h => hHuv (h ▸ hDiag u)
        have hSat (x y : M) (hxy : H x y * H y x = largeWeight H hH d r0) :
            ‖(((F'.cK e3Vec / 2 : ℝ) : ℂ) * H x y)‖ = 1 := by
          have hSym : H y x = star (H x y) := (congrFun (congrFun hH.eq y) x).symm
          have hProd : H x y * H y x = ((‖H x y‖ ^ 2 : ℝ) : ℂ) := by
            rw [hSym, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hSq : (((F'.cK e3Vec / 2 : ℝ) : ℂ) ^ 2) * ((‖H x y‖ ^ 2 : ℝ) : ℂ) = 1 := by
            rw [← hProd, hxy]; exact hSqW'
          have hNormSq : (‖(((F'.cK e3Vec / 2 : ℝ) : ℂ) * H x y)‖ : ℝ) ^ 2 = 1 := by
            have hR := congrArg Complex.re hSq
            simp only [Complex.one_re, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hR ⊢
            simpa [pow_two, Complex.mul_re] using hR
          nlinarith [norm_nonneg (((F'.cK e3Vec / 2 : ℝ) : ℂ) * H x y)]
        have hZ_uv := r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice gᴴ hg' u v huv (hSat u v hWeight)
        have hZ_vu := r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice gᴴ hg' v u huv.symm
          (hSat v u (by rw [mul_comm]; exact hWeight))
        have hQd : Qproj ({u, v} : Finset M) =
            Matrix.diagonal (fun p : Qubit × M => if p.2 ∈ ({u, v} : Finset M) then (1 : ℂ) else 0) := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
            simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Prod.mk.injEq, ha, hm]
        rw [hQd, Matrix.trace, Fintype.sum_prod_type]
        simp only [Matrix.diag_apply, Matrix.mul_diagonal]
        apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro m _
        by_cases hm : m ∈ ({u, v} : Finset M)
        · rw [if_pos hm, mul_one]
          have hMZ' : g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ =
              gᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * gᴴ := by
            rw [Matrix.conjTranspose_conjTranspose, pauliVec_e3]
          rw [hMZ']
          rcases Finset.mem_insert.mp hm with hmu | hm'
          · rw [hmu]
            rcases qubit_cases a with rfl | rfl
            · rw [← Fpkg'.2.1 e3Vec u u]; exact (hZ_uv.2.2.1 u huv).1
            · rw [← Fpkg'.2.2.2 e3Vec u u]; exact (hZ_uv.2.2.1 u huv).2
          · rw [Finset.mem_singleton.mp hm']
            rcases qubit_cases a with rfl | rfl
            · rw [← Fpkg'.2.1 e3Vec v v]; exact (hZ_vu.2.2.1 v huv.symm).1
            · rw [← Fpkg'.2.2.2 e3Vec v v]; exact (hZ_vu.2.2.1 v huv.symm).2
        · rw [if_neg hm, mul_zero]
      have hZ_diff : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * P).trace = P₀.trace - P₁.trace := by
        have hPZ_diag : (pauliZ ⊗ₖ (1 : CMatrix M M)) =
            Matrix.diagonal (fun p : Qubit × M => if p.1 = 0 then (1 : ℂ) else -1) := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩
          rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl <;>
            by_cases hm : m1 = m2 <;> simp [pauliZ, Matrix.kroneckerMap_apply, Prod.mk.injEq, hm]
        rw [hPZ_diag, Matrix.trace, Fintype.sum_prod_type]
        simp only [Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_two, Fin.isValue,
          if_true, one_ne_zero, if_false, one_mul, neg_one_mul, Finset.sum_neg_distrib]
        rfl
      linear_combination -(hZ_diff.symm.trans hZtr)
    have hSumTr : P.trace = P₀.trace + P₁.trace := by
      rw [Matrix.trace, Fintype.sum_prod_type]
      simp only [Matrix.diag_apply, Fin.sum_univ_two]
      rfl
    linear_combination (hTrP - hSumTr - hP1_eq) / 2
  have hTrCalc : P₀.trace = (4 : ℂ) * μ r0 := by
    rw [hP0_diag, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq]
    have hSplit : ∑ i : M, μ i = ∑ i ∈ compSet H hH d, μ i := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi; exact hμOut i hi
    rw [hSplit]
    have hConst : ∀ i ∈ compSet H hH d, μ i = μ r0 := fun i hi =>
      hμConst i r0 ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hr0).2.symm)
    rw [Finset.sum_congr rfl hConst, Finset.sum_const, hd4, nsmul_eq_mul]; norm_num
  rcases hμ01 r0 with h0 | h1
  · rw [h0, mul_zero] at hTrCalc; rw [hTrP0] at hTrCalc; norm_num at hTrCalc
  · rw [h1, mul_one] at hTrCalc; rw [hTrP0] at hTrCalc; norm_num at hTrCalc

end GlobalG16PauliTriple

/-! ## Section 2: `W₃` Diagonal-Effect Law, Uniform Disconnected-Target Exclusion, & `AliceOrbit` Return -/

section W3DiagonalEffectsAndTargetConnectedness

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

omit [DecidableEq B] [Nonempty B] in
private lemma trace_H_mul_H_ne_zero (H : CMatrix M M) (hH : H.IsHermitian) (hNe : H ≠ 0) :
    (H * H).trace ≠ 0 := by
  intro h0
  apply hNe; ext i j
  have hRe : ∑ a : M, ∑ b : M, Complex.normSq (H a b) = 0 := by
    have hR := congrArg Complex.re h0
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
      Complex.zero_re] at hR
    rw [← hR]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    have hSym : H b a = star (H a b) := (congrFun (congrFun hH.eq b) a).symm
    rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hEach := Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    Finset.sum_nonneg (fun b _ => Complex.normSq_nonneg (H a b))) |>.mp hRe i (Finset.mem_univ i)
  have hEntry := Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Complex.normSq_nonneg (H i b))
    |>.mp hEach j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hEntry

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma localLiftA_smul (c : ℂ) (Y : Gate) : localLiftA (c • Y) = c • localLiftA Y := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Nonempty B] in
private lemma trace_mediatorSupportProj (S : Finset M) :
    (mediatorSupportProj S).trace = (S.card : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, mediatorSupportProj, Matrix.diagonal_apply_eq,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

omit [Fintype B] [Nonempty B] in
private lemma wproj_isHermitian (S : Finset M) : (Wproj S).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  congr 1; ext i j
  simp only [Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

omit [Nonempty B] in
private lemma wproj_mul_self (S : Finset M) : Wproj S * Wproj S = Wproj S := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  congr 1; ext i j
  simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ S <;> simp [hi]
  · simp [hij]

omit [Fintype B] [Nonempty B] in
private lemma wproj_eq_localLiftA (S : Finset M) : Wproj S = localLiftA (Qproj S) := by
  ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
  simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hb' : b1 = b2 <;> by_cases ha' : a1 = a2 <;> simp [hb', ha']

include hDiag hNe hKern hSlice hr in
private lemma w3_conjugate_Kc_eq
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (g b : Gate) (hg : localLiftA g ∈ ctx.G) (_hb : localLiftB b ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S_m U_out U : Finset M)
    (hMoveG : g * Qproj (compSet H hH d) * gᴴ = Qproj S_m)
    (hMoveB : localLiftB b * Wproj S_m * (localLiftB b)ᴴ = Wproj U_out)
    (hW3Move :
      let W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g
      W₃ * Wproj (compSet H hH d) * W₃ᴴ = Wproj U) :
    ∃ (cK_fwd ε_fwd : ℝ), cK_fwd ≠ 0 ∧ (ε_fwd = 1 ∨ ε_fwd = -1) ∧
      (compSet H hH d).card = 4 ∧
      reducedA_r3 ctx.ω.matrix = (1 / 2 : ℂ) • (1 : QMat) ∧
      (let W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g
       let Kc : CMatrix M M := fun i j =>
         if compOf H hH i = d ∧ compOf H hH j = d then ((cK_fwd / 2 : ℝ) : ℂ) * H i j else 0
       (ε_fwd : ℂ) • (W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ) =
         localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U) := by
  let W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g
  dsimp only at hW3Move
  have hgR : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  have hgLiftR : localLiftA g * (localLiftA g)ᴴ = 1 := (ctx.hG_unit _ hg).2
  obtain ⟨hd4, hMargA, cK_fwd, _, ε_fwd, _, _, _, hcK_ne, _, _, hε_fwd, _, _, _, _, _, _, _,
    hPullZL, _⟩ := r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd g hg hG
  have hPc_eq : Matrix.diagonal (fun i : M => if compOf H hH i = d then (1 : ℂ) else 0) =
      mediatorSupportProj (compSet H hH d) := by
    ext i j; by_cases hij : i = j <;> simp [mediatorSupportProj, compSet, hij]
  rw [hPc_eq] at hPullZL
  let Kc : CMatrix M M := fun i j =>
    if compOf H hH i = d ∧ compOf H hH j = d then ((cK_fwd / 2 : ℝ) : ℂ) * H i j else 0
  refine ⟨cK_fwd, ε_fwd, hcK_ne, hε_fwd, hd4, hMargA, ?_⟩
  dsimp only
  have hKcLift : ((1 : PMat) ⊗ₖ Kc) = localLiftA ((1 : QMat) ⊗ₖ Kc) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hb' : b1 = b2 <;> by_cases ha' : a1 = a2 <;> simp [hb', ha']
  have hLiftA_PZ : localLiftA (pauliZ ⊗ₖ (1 : CMatrix M M)) =
      (pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    by_cases hb' : b1 = b2 <;> by_cases hm' : m1 = m2 <;> simp [hb', hm']
  have hB_comm_PZ : localLiftB b * ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) =
      ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) * localLiftB b := by
    have hPZ_diag : ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) =
        Matrix.diagonal (fun p : Whole M => if p.1.1 = 0 then (1 : ℂ) else -1) := by
      ext ⟨⟨x1, y1⟩, z1⟩ ⟨⟨x2, y2⟩, z2⟩
      rcases qubit_cases x1 with rfl | rfl <;> rcases qubit_cases x2 with rfl | rfl <;>
        by_cases hy : y1 = y2 <;> by_cases hz : z1 = z2 <;>
        simp [pauliZ, Matrix.kroneckerMap_apply, Prod.mk.injEq, hy, hz]
    rw [hPZ_diag]
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [HeadlineShadowGQFTExclusion.localLiftB_apply]
    by_cases ha : a1 = a2
    · subst ha; simp only [if_true]; ring
    · simp [ha]
  have hStep1 : (ε_fwd : ℂ) • (localLiftA g * ((1 : PMat) ⊗ₖ Kc) * (localLiftA g)ᴴ) =
      ((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) * Wproj S_m := by
    have hInner : (ε_fwd : ℂ) • (g * ((1 : QMat) ⊗ₖ Kc) * gᴴ) =
        Qproj S_m * (pauliZ ⊗ₖ (1 : CMatrix M M)) := by
      have hSm : (ε_fwd : ℂ) • (g * ((1 : QMat) ⊗ₖ Kc) * gᴴ) =
          g * ((ε_fwd : ℂ) • ((1 : QMat) ⊗ₖ Kc)) * gᴴ := by
        simp only [Matrix.smul_mul, Matrix.mul_smul]
      rw [hSm, ← hPullZL]
      calc
        g * (Qproj (compSet H hH d) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g)) * gᴴ
            = (g * Qproj (compSet H hH d) * gᴴ) * (pauliZ ⊗ₖ (1 : CMatrix M M)) * (g * gᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = Qproj S_m * (pauliZ ⊗ₖ (1 : CMatrix M M)) := by rw [hMoveG, hgR, Matrix.mul_one]
    have hComm : Qproj S_m * (pauliZ ⊗ₖ (1 : CMatrix M M)) =
        (pauliZ ⊗ₖ (1 : CMatrix M M)) * Qproj S_m := by
      simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hComm] at hInner
    rw [hKcLift, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul,
      ← localLiftA_smul, hInner, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
      hLiftA_PZ, wproj_eq_localLiftA]
  have hStep2 : (ε_fwd : ℂ) • (W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ) =
      (localLiftA g)ᴴ * (((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) * Wproj U_out) * localLiftA g := by
    calc
      (ε_fwd : ℂ) • (W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ)
          = (localLiftA g)ᴴ * (localLiftB b * ((ε_fwd : ℂ) • (localLiftA g * ((1 : PMat) ⊗ₖ Kc) *
              (localLiftA g)ᴴ)) * (localLiftB b)ᴴ) * localLiftA g := by
            simp only [W₃, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (localLiftA g)ᴴ * (localLiftB b * (((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) *
              Wproj S_m) * (localLiftB b)ᴴ) * localLiftA g := by rw [hStep1]
      _ = (localLiftA g)ᴴ * (((pauliZ ⊗ₖ (1 : QMat)) ⊗ₖ (1 : CMatrix M M)) *
              (localLiftB b * Wproj S_m * (localLiftB b)ᴴ)) * localLiftA g := by
            rw [← Matrix.mul_assoc (localLiftB b), hB_comm_PZ]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hMoveB]
  have hWU : (localLiftA g)ᴴ * Wproj U_out * localLiftA g = Wproj U := by
    have hG_W : localLiftA g * Wproj (compSet H hH d) * (localLiftA g)ᴴ = Wproj S_m :=
      whole_siteA_transport g _ _ hMoveG
    rw [← hW3Move]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (localLiftA g), ← Matrix.mul_assoc (localLiftA g * _), hG_W,
      ← Matrix.mul_assoc (localLiftB b), ← Matrix.mul_assoc (localLiftB b * _), hMoveB]
  rw [hStep2, ← hWU, ← hLiftA_PZ]
  have hPullA : localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) =
      (localLiftA g)ᴴ * localLiftA (pauliZ ⊗ₖ (1 : CMatrix M M)) * localLiftA g := by
    rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul]
  rw [hPullA]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (localLiftA g) (localLiftA g)ᴴ, hgLiftR, Matrix.one_mul]

include hH hDiag hNe hKern hSlice hr in
/-- **`W₃` Diagonal-Effect Law on Large Components (Constant Site-B Unitary on `S_m`):**
For ANY active-local Bob gate `b` whose Site-B unitary `U_B` is constant across `S_m = g(compSet d)`
(`∀ x ∈ S_m, LocalColumn b x (π x) U_B`) and `W₃ := (localLiftA g)ᴴ * localLiftB b * localLiftA g`
satisfying `W₃ * Wproj (compSet d) * W₃ᴴ = Wproj U`:
for EVERY `m ∈ U` with zero `Z_A`-diagonal trace `(gᴴ (pauliZ ⊗ₖ 1_M) g)_{(0,m),(0,m)} +
(gᴴ (pauliZ ⊗ₖ 1_M) g)_{(1,m),(1,m)} = 0`, `compressedEffect ctx.ω.matrix W₃ m` is supported on
`compSet d`, satisfies `(compressedEffect ctx.ω.matrix W₃ m * H).trace = 0`, and is therefore
**purely diagonal** on `M`. -/
theorem r3_g16_w3_compressedEffect_diagonal_on_large_of_constB
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (g b : Gate) (hg : localLiftA g ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S_m : Finset M) (hMoveG : g * Qproj (compSet H hH d) * gᴴ = Qproj S_m)
    (π : M ≃ M) (U_B : QMat) (hUB_L : U_Bᴴ * U_B = 1) (hUB_R : U_B * U_Bᴴ = 1)
    (hConstB : ∀ x ∈ S_m, LocalColumn b x (π x) U_B)
    (U : Finset M)
    (hW3Move :
      let W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g
      W₃ * Wproj (compSet H hH d) * W₃ᴴ = Wproj U)
    (m : M) (hm : m ∈ U)
    (hZeroDiagZ :
      (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (0, m) (0, m) +
      (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (1, m) (1, m) = 0) :
    let W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g
    (∀ i j, (i ∉ compSet H hH d ∨ j ∉ compSet H hH d) →
      compressedEffect ctx.ω.matrix W₃ m i j = 0) ∧
    (compressedEffect ctx.ω.matrix W₃ m * H).trace = 0 ∧
    compressedEffect ctx.ω.matrix W₃ m =
      Matrix.diagonal (fun i => compressedEffect ctx.ω.matrix W₃ m i i) := by
  dsimp only at hW3Move ⊢
  set W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g with hW3_def
  have hW3_mem : W₃ ∈ ctx.G := by
    rw [hW3_def]; exact ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hg) _ hb) _ hg
  have hW3L : W₃ᴴ * W₃ = 1 := (ctx.hG_unit _ hW3_mem).1
  have hW3R : W₃ * W₃ᴴ = 1 := (ctx.hG_unit _ hW3_mem).2
  -- Step 1: On `S_m`, `localLiftB b * Wproj S_m = (((1 : QMat) ⊗ₖ U_B) ⊗ₖ P_π) * Wproj S_m`!
  let P_π : CMatrix M M := fun j i => if j = π i then (1 : ℂ) else 0
  have hMoveB_fac : localLiftB b * Wproj S_m = (((1 : QMat) ⊗ₖ U_B) ⊗ₖ P_π) * Wproj S_m := by
    have hWSm_diag : Wproj S_m =
        Matrix.diagonal (fun p : Whole M => if p.2 ∈ S_m then (1 : ℂ) else 0) := by
      ext ⟨p1, m1⟩ ⟨p2, m2⟩
      by_cases hp : p1 = p2 <;> by_cases hm' : m1 = m2 <;>
        simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Prod.mk.injEq, hp, hm']
    rw [hWSm_diag]
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    by_cases hm2 : m2 ∈ S_m
    · simp only [hm2, if_true, mul_one, HeadlineShadowGQFTExclusion.localLiftB_apply,
        Matrix.kroneckerMap_apply, P_π]
      rw [hConstB m2 hm2 b1 m1 b2]
      by_cases ha : a1 = a2
      · subst ha; by_cases hm1 : m1 = π m2 <;> simp [hm1]
      · simp [ha, Matrix.one_apply_ne ha]
    · simp [hm2]
  have hMoveB : localLiftB b * Wproj S_m * (localLiftB b)ᴴ = Wproj (S_m.map π.toEmbedding) := by
    calc
      localLiftB b * Wproj S_m * (localLiftB b)ᴴ
          = (localLiftB b * Wproj S_m) * (localLiftB b * Wproj S_m)ᴴ := by
            simp only [Matrix.conjTranspose_mul, (wproj_isHermitian S_m).eq, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (Wproj S_m), wproj_mul_self S_m]
      _ = (((1 : QMat) ⊗ₖ U_B) ⊗ₖ P_π) * Wproj S_m * ((((1 : QMat) ⊗ₖ U_B) ⊗ₖ P_π) * Wproj S_m)ᴴ := by
            rw [hMoveB_fac]
      _ = (((1 : QMat) ⊗ₖ U_B) ⊗ₖ P_π) * Wproj S_m * (((1 : QMat) ⊗ₖ U_B) ⊗ₖ P_π)ᴴ := by
            simp only [Matrix.conjTranspose_mul, (wproj_isHermitian S_m).eq, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (Wproj S_m), wproj_mul_self S_m]
      _ = Wproj (S_m.map π.toEmbedding) := by
            simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUB_R, Matrix.one_kronecker_one]
            congr 1; ext i j
            rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm i)]
            · simp only [mediatorSupportProj, Matrix.mul_diagonal, Matrix.conjTranspose_apply, P_π,
                Matrix.diagonal_apply, Equiv.apply_symm_apply, if_true, one_mul]
              by_cases hij : i = j
              · subst hij
                by_cases h1 : π.symm i ∈ S_m <;> simp [h1]
              · simp [hij, Ne.symm hij]
            · intro k _ hk
              have hne : i ≠ π k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
              simp [mediatorSupportProj, Matrix.mul_diagonal, P_π, hne]
            · simp
  -- Obtain `hW3_Kc` BEFORE clearing `W₃`'s value!
  obtain ⟨cK_fwd, ε_fwd, hcK_ne, hε_fwd, _, hMargA, hW3_Kc⟩ :=
    w3_conjugate_Kc_eq ctx H hH hDiag hNe hKern hSlice hr d hd g b hg hb hG S_m
      (S_m.map π.toEmbedding) U hMoveG hMoveB (by rw [← hW3_def]; exact hW3Move)
  dsimp only at hW3_Kc
  rw [← hW3_def] at hW3_Kc
  -- Factor `W₃ * Wproj (compSet d) = UB_lift * localLiftA R * Wproj (compSet d)` BEFORE clearing `W₃`!
  let UB_lift : WMat := ((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)
  let R : Gate := gᴴ * ((1 : QMat) ⊗ₖ P_π) * g
  have hUB_comm_liftA (Y : Gate) : UB_lift * localLiftA Y = localLiftA Y * UB_lift := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [UB_lift, HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single a1]
    · rw [Finset.sum_eq_single b2]
      · rw [Finset.sum_eq_single m1]
        · symm
          rw [Finset.sum_eq_single a2]
          · rw [Finset.sum_eq_single b1]
            · rw [Finset.sum_eq_single m2]
              · simp; ring
              · intro m' _ hm'; simp [Matrix.one_apply_ne hm']
              · simp
            · intro b' _ hb'; apply Finset.sum_eq_zero; intro m' _; simp [Ne.symm hb']
            · simp
          · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro m' _
            simp [Matrix.one_apply_ne ha']
          · simp
        · intro m' _ hm'; simp [Matrix.one_apply_ne (Ne.symm hm')]
        · simp
      · intro b' _ hb'; apply Finset.sum_eq_zero; intro m' _; simp [hb']
      · simp
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro m' _
      simp [Matrix.one_apply_ne (Ne.symm ha')]
    · simp
  have hUB_L : UB_liftᴴ * UB_lift = 1 := by
    simp only [UB_lift, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUB_L, Matrix.one_kronecker_one]
  have hUB_R : UB_lift * UB_liftᴴ = 1 := by
    simp only [UB_lift, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUB_R, Matrix.one_kronecker_one]
  have hFactorP : (((1 : QMat) ⊗ₖ U_B) ⊗ₖ P_π) = UB_lift * localLiftA ((1 : QMat) ⊗ₖ P_π) := by
    have hLiftP : localLiftA ((1 : QMat) ⊗ₖ P_π) = ((1 : QMat) ⊗ₖ (1 : QMat)) ⊗ₖ P_π := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      by_cases hb' : b1 = b2 <;> by_cases ha' : a1 = a2 <;> simp [hb', ha']
    rw [hLiftP]
    simp only [UB_lift, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hW3_fac : W₃ * Wproj (compSet H hH d) = UB_lift * localLiftA R * Wproj (compSet H hH d) := by
    have hG_W : localLiftA g * Wproj (compSet H hH d) = Wproj S_m * localLiftA g := by
      have h1 : localLiftA g * Wproj (compSet H hH d) * (localLiftA g)ᴴ = Wproj S_m :=
        whole_siteA_transport g _ _ hMoveG
      calc
        localLiftA g * Wproj (compSet H hH d)
            = (localLiftA g * Wproj (compSet H hH d) * (localLiftA g)ᴴ) * localLiftA g := by
              simp only [Matrix.mul_assoc, (ctx.hG_unit _ hg).1, Matrix.mul_one]
        _ = Wproj S_m * localLiftA g := by rw [h1]
    have hLiftR : localLiftA R = (localLiftA g)ᴴ * localLiftA ((1 : QMat) ⊗ₖ P_π) * localLiftA g := by
      rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
        HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul]
    rw [hW3_def]
    calc
      (localLiftA g)ᴴ * localLiftB b * localLiftA g * Wproj (compSet H hH d)
          = (localLiftA g)ᴴ * (localLiftB b * Wproj S_m) * localLiftA g := by
            simp only [Matrix.mul_assoc, hG_W]
      _ = (localLiftA g)ᴴ * (UB_lift * localLiftA ((1 : QMat) ⊗ₖ P_π) * Wproj S_m) * localLiftA g := by
            rw [hMoveB_fac, hFactorP]
      _ = ((localLiftA g)ᴴ * UB_lift) * localLiftA ((1 : QMat) ⊗ₖ P_π) * (Wproj S_m * localLiftA g) := by
            simp only [Matrix.mul_assoc]
      _ = UB_lift * ((localLiftA g)ᴴ * localLiftA ((1 : QMat) ⊗ₖ P_π) * localLiftA g) * Wproj (compSet H hH d) := by
            rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, ← hUB_comm_liftA,
              ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, ← hG_W]
            simp only [Matrix.mul_assoc]
      _ = UB_lift * localLiftA R * Wproj (compSet H hH d) := by rw [hLiftR]
  -- Now clear `W₃`'s definition so Lean NEVER unfolds `W₃` in the rest of the proof!
  clear hW3_def
  clear_value W₃
  -- Step 2: Support of `compressedEffect ω W₃ m` inside `compSet d`!
  have hEm_sub : ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Wproj U =
      ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1; ext i j
    simp only [mediatorSupportProj, Matrix.mul_diagonal, Matrix.single_apply]
    by_cases h1 : m = i ∧ m = j
    · rcases h1 with ⟨rfl, rfl⟩; simp [hm]
    · simp only [h1, if_false, zero_mul]
  have hInter : W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃ * Wproj (compSet H hH d) =
      W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃ := by
    have hInv : W₃ * Wproj (compSet H hH d) = Wproj U * W₃ := by
      rw [← hW3Move, Matrix.mul_assoc (W₃ * _), hW3L, Matrix.mul_one]
    calc
      W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃ * Wproj (compSet H hH d)
          = W₃ᴴ * (((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * (W₃ * Wproj (compSet H hH d))) := by
            simp only [Matrix.mul_assoc]
      _ = W₃ᴴ * (((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Wproj U) * W₃ := by
            rw [hInv]; simp only [Matrix.mul_assoc]
      _ = W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃ := by rw [hEm_sub]
  have hInterL : Wproj (compSet H hH d) * (W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃) =
      W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃ := by
    have hEh : ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      congr 1; ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
      by_cases hi : m = i <;> by_cases hj : m = j <;> simp [hi, hj]
    have hAh : (W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃).IsHermitian := by
      rw [Matrix.IsHermitian]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hEh.eq, Matrix.mul_assoc]
    calc
      Wproj (compSet H hH d) * (W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃)
          = ((W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃) * Wproj (compSet H hH d))ᴴ := by
            rw [Matrix.conjTranspose_mul, hAh.eq, (wproj_isHermitian (compSet H hH d)).eq]
      _ = _ := by rw [hInter, hAh.eq]
  have hWproj_diag : Wproj (compSet H hH d) =
      Matrix.diagonal (fun p : Whole M => if p.2 ∈ compSet H hH d then (1 : ℂ) else 0) := by
    ext ⟨p1, m1⟩ ⟨p2, m2⟩
    by_cases hp : p1 = p2 <;> by_cases hm' : m1 = m2 <;>
      simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Prod.mk.injEq, hp, hm']
  have hSupp : ∀ i j, (i ∉ compSet H hH d ∨ j ∉ compSet H hH d) →
      compressedEffect ctx.ω.matrix W₃ m i j = 0 := by
    intro i j hij
    rw [compressedEffect]
    apply Finset.sum_eq_zero; intro p _
    apply Finset.sum_eq_zero; intro q _
    rcases hij with hi | hj
    · have h0 := congrFun (congrFun hInterL (q, i)) (p, j)
      rw [hWproj_diag, Matrix.diagonal_mul, if_neg hi, zero_mul] at h0
      rw [← h0, mul_zero]
    · have h0 := congrFun (congrFun hInter (q, i)) (p, j)
      rw [hWproj_diag, Matrix.mul_diagonal, if_neg hj, mul_zero] at h0
      rw [← h0, mul_zero]
  -- Step 3: `(compressedEffect ω W₃ m * H).trace = 0` via `U_B`-decoupling + `hMargA`!
  let Kc : CMatrix M M := fun i j =>
    if compOf H hH i = d ∧ compOf H hH j = d then ((cK_fwd / 2 : ℝ) : ℂ) * H i j else 0
  have hScaleNe : ((ε_fwd * (cK_fwd / 2) : ℝ) : ℂ) ≠ 0 := by
    have hεne : ε_fwd ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hεne (div_ne_zero hcK_ne two_ne_zero))
  have hTrEff (X : CMatrix M M) :
      (compressedEffect ctx.ω.matrix W₃ m * X).trace =
      ((ctx.ω.matrix ⊗ₖ X) * (W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃)).trace := by
    let A : WMat := W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃
    have hL : (compressedEffect ctx.ω.matrix W₃ m * X).trace =
        ∑ p : Path, ∑ i : M, ∑ q : Path, ∑ j : M, ctx.ω.matrix p q * X i j * A (q, j) (p, i) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      change ∑ j : M, ∑ i : M, (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * A (q, j) (p, i)) * X i j = _
      rw [Finset.sum_comm]
      trans (∑ i : M, ∑ j : M, ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * X i j * A (q, j) (p, i))
      · apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        simp_rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        ring
      · trans (∑ i : M, ∑ p : Path, ∑ j : M, ∑ q : Path, ctx.ω.matrix p q * X i j * A (q, j) (p, i))
        · apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
    have hR : ((ctx.ω.matrix ⊗ₖ X) * A).trace =
        ∑ p : Path, ∑ i : M, ∑ q : Path, ∑ j : M, ctx.ω.matrix p q * X i j * A (q, j) (p, i) := by
      rw [Matrix.trace, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro i _
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro q _
      apply Finset.sum_congr rfl; intro j _
      simp only [Matrix.kroneckerMap_apply]
    exact hL.trans hR.symm
  have hTrH : (compressedEffect ctx.ω.matrix W₃ m * H).trace = 0 := by
    have hEqKc : ((cK_fwd / 2 : ℝ) : ℂ) * (compressedEffect ctx.ω.matrix W₃ m * H).trace =
        (compressedEffect ctx.ω.matrix W₃ m * Kc).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      by_cases hi : compOf H hH i = d
      · by_cases hj : compOf H hH j = d
        · simp only [Kc, hi, hj, and_self, if_true]; ring
        · have hj' : j ∉ compSet H hH d := by simp [compSet, hj]
          simp [Kc, hj, hSupp i j (Or.inr hj')]
      · have hi' : i ∉ compSet H hH d := by simp [compSet, hi]
        simp [Kc, hi, hSupp i j (Or.inl hi')]
    have hR_move : R * Qproj (compSet H hH d) * Rᴴ = Qproj U := by
      have hW_eq : localLiftA (R * Qproj (compSet H hH d) * Rᴴ) = localLiftA (Qproj U) := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_mul, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
          ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose, ← wproj_eq_localLiftA, ← wproj_eq_localLiftA]
        have hConj : UB_lift * (localLiftA R * Wproj (compSet H hH d) * (localLiftA R)ᴴ) * UB_liftᴴ = Wproj U := by
          have hStepL : (UB_lift * localLiftA R * Wproj (compSet H hH d)) *
              (UB_lift * localLiftA R * Wproj (compSet H hH d))ᴴ =
              UB_lift * (localLiftA R * Wproj (compSet H hH d) * (localLiftA R)ᴴ) * UB_liftᴴ := by
            simp only [Matrix.conjTranspose_mul, (wproj_isHermitian (compSet H hH d)).eq, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (Wproj (compSet H hH d)) (Wproj (compSet H hH d)), wproj_mul_self]
          have hStepR : (W₃ * Wproj (compSet H hH d)) * (W₃ * Wproj (compSet H hH d))ᴴ =
              W₃ * Wproj (compSet H hH d) * W₃ᴴ := by
            simp only [Matrix.conjTranspose_mul, (wproj_isHermitian (compSet H hH d)).eq, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (Wproj (compSet H hH d)) (Wproj (compSet H hH d)), wproj_mul_self]
          rw [← hStepL, ← hW3_fac, hStepR, hW3Move]
        calc
          localLiftA R * Wproj (compSet H hH d) * (localLiftA R)ᴴ
              = UB_liftᴴ * (UB_lift * (localLiftA R * Wproj (compSet H hH d) * (localLiftA R)ᴴ) *
                UB_liftᴴ) * UB_lift := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc UB_liftᴴ UB_lift, hUB_L,
                  Matrix.one_mul, Matrix.mul_one]
          _ = UB_liftᴴ * Wproj U * UB_lift := by rw [hConj]
          _ = Wproj U := by
                rw [wproj_eq_localLiftA U, Matrix.mul_assoc, ← hUB_comm_liftA, ← Matrix.mul_assoc,
                  hUB_L, Matrix.one_mul, ← wproj_eq_localLiftA]
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      have h0 := congrFun (congrFun hW_eq ((a1, 0), m1)) ((a2, 0), m2)
      simpa [HeadlineShadowGQFTExclusion.localLiftA_apply] using h0
    have hEpsTr : (ε_fwd : ℂ) * (compressedEffect ctx.ω.matrix W₃ m * Kc).trace = 0 := by
      have hOM_split : (ctx.ω.matrix ⊗ₖ Kc) =
          (ctx.ω.matrix ⊗ₖ mediatorSupportProj (compSet H hH d)) * ((1 : PMat) ⊗ₖ Kc) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        congr 1; ext i j
        simp only [mediatorSupportProj, Matrix.diagonal_mul]
        by_cases hi : compOf H hH i = d
        · simp [compSet, hi]
        · simp [compSet, Kc, hi]
      have hEm_lift : ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) =
          localLiftA ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Prod.mk.injEq]
        by_cases hb' : b1 = b2 <;> by_cases ha' : a1 = a2 <;> simp [hb', ha']
      have hOM_W : (ctx.ω.matrix ⊗ₖ mediatorSupportProj (compSet H hH d)) =
          Wproj (compSet H hH d) * (ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) * Wproj (compSet H hH d) := by
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        congr 1; ext i j
        simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; by_cases hi : i ∈ compSet H hH d <;> simp [hi]
        · simp [hij]
      have hStepA : (ε_fwd : ℂ) * (compressedEffect ctx.ω.matrix W₃ m * Kc).trace =
          ((W₃ * (ctx.ω.matrix ⊗ₖ mediatorSupportProj (compSet H hH d)) * W₃ᴴ) *
            (localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U) *
            ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ))).trace := by
        rw [hTrEff Kc, ← smul_eq_mul, ← Matrix.trace_smul, ← hW3_Kc]
        have hEq1 : (ε_fwd : ℂ) • ((ctx.ω.matrix ⊗ₖ Kc) * (W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃)) =
            W₃ᴴ * ((W₃ * (ctx.ω.matrix ⊗ₖ mediatorSupportProj (compSet H hH d)) * W₃ᴴ) *
              ((ε_fwd : ℂ) • (W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ)) *
              ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ))) * W₃ := by
          rw [hOM_split]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc W₃ᴴ W₃, hW3L, Matrix.one_mul,
            ← Matrix.mul_assoc W₃ᴴ W₃, hW3L, Matrix.one_mul]
        rw [hEq1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW3R, Matrix.one_mul]
      have hU_Em : Wproj U * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) =
          ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        congr 1; ext i j
        simp only [mediatorSupportProj, Matrix.diagonal_mul, Matrix.single_apply]
        by_cases h1 : m = i ∧ m = j
        · rcases h1 with ⟨rfl, rfl⟩; simp [hm]
        · simp only [h1, if_false, mul_zero]
      have hStepB :
          ((W₃ * (ctx.ω.matrix ⊗ₖ mediatorSupportProj (compSet H hH d)) * W₃ᴴ) *
            (localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U) *
            ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ))).trace =
          ((ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) *
            localLiftA (Qproj (compSet H hH d) * Rᴴ *
              (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) *
              ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * R * Qproj (compSet H hH d))).trace := by
        have hW3_om : W₃ * (ctx.ω.matrix ⊗ₖ mediatorSupportProj (compSet H hH d)) * W₃ᴴ =
            UB_lift * (localLiftA R * Wproj (compSet H hH d) * (ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) *
              Wproj (compSet H hH d) * (localLiftA R)ᴴ) * UB_liftᴴ := by
          rw [hOM_W]
          calc
            W₃ * (Wproj (compSet H hH d) * (ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) * Wproj (compSet H hH d)) * W₃ᴴ
                = (W₃ * Wproj (compSet H hH d)) * (ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) *
                  (W₃ * Wproj (compSet H hH d))ᴴ := by
                  simp only [Matrix.conjTranspose_mul, (wproj_isHermitian (compSet H hH d)).eq, Matrix.mul_assoc]
            _ = (UB_lift * localLiftA R * Wproj (compSet H hH d)) * (ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) *
                (UB_lift * localLiftA R * Wproj (compSet H hH d))ᴴ := by rw [hW3_fac]
            _ = _ := by simp only [Matrix.conjTranspose_mul, (wproj_isHermitian (compSet H hH d)).eq, Matrix.mul_assoc]
        let A_m : Gate := (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ))
        have hProdAm : (localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U) *
            ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) = localLiftA A_m := by
          rw [Matrix.mul_assoc, hU_Em, hEm_lift, HeadlineShadowGQFTExclusion.localLiftA_mul]
        have hRegroup :
            (W₃ * (ctx.ω.matrix ⊗ₖ mediatorSupportProj (compSet H hH d)) * W₃ᴴ) *
              (localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U) *
              ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) =
            (UB_lift * (localLiftA R * Wproj (compSet H hH d) * (ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) *
                Wproj (compSet H hH d) * (localLiftA R)ᴴ) * UB_liftᴴ) * localLiftA A_m := by
          rw [Matrix.mul_assoc, hProdAm, hW3_om]
        rw [hRegroup]
        have hCommH : UB_liftᴴ * localLiftA A_m = localLiftA A_m * UB_liftᴴ := by
          calc
            UB_liftᴴ * localLiftA A_m = UB_liftᴴ * (localLiftA A_m * UB_lift) * UB_liftᴴ := by
              simp only [Matrix.mul_assoc, hUB_R, Matrix.mul_one]
            _ = UB_liftᴴ * (UB_lift * localLiftA A_m) * UB_liftᴴ := by rw [← hUB_comm_liftA A_m]
            _ = localLiftA A_m * UB_liftᴴ := by simp only [← Matrix.mul_assoc, hUB_L, Matrix.one_mul]
        have hUB_cancel :
            (UB_lift * (localLiftA R * Wproj (compSet H hH d) * (ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) *
                Wproj (compSet H hH d) * (localLiftA R)ᴴ) * UB_liftᴴ * localLiftA A_m).trace =
            (localLiftA R * Wproj (compSet H hH d) * (ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) *
                Wproj (compSet H hH d) * (localLiftA R)ᴴ * localLiftA A_m).trace := by
          rw [Matrix.mul_assoc _ UB_liftᴴ, hCommH, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
            ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUB_L, Matrix.one_mul]
        rw [hUB_cancel]
        have hCyc :
            (localLiftA R * Wproj (compSet H hH d) * (ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) *
                Wproj (compSet H hH d) * (localLiftA R)ᴴ * localLiftA A_m).trace =
            ((ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) *
              (Wproj (compSet H hH d) * (localLiftA R)ᴴ * localLiftA A_m *
                localLiftA R * Wproj (compSet H hH d))).trace := by
          have h1 :
              localLiftA R * Wproj (compSet H hH d) * (ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) *
                Wproj (compSet H hH d) * (localLiftA R)ᴴ * localLiftA A_m =
              (localLiftA R * Wproj (compSet H hH d)) *
                ((ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) *
                  Wproj (compSet H hH d) * (localLiftA R)ᴴ * localLiftA A_m) := by
            simp only [Matrix.mul_assoc]
          rw [h1, Matrix.trace_mul_comm]
          congr 1; simp only [Matrix.mul_assoc]
        rw [hCyc, wproj_eq_localLiftA (compSet H hH d), HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
        simp only [HeadlineShadowGQFTExclusion.localLiftA_mul, A_m, Matrix.mul_assoc]
      have hTrLiftA (Y : Gate) :
          ((ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) * localLiftA Y).trace =
          (1 / 2 : ℂ) * Y.trace := by
        rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        have hInner (a1 b1 : Qubit) (i : M) :
            ∑ x : Whole M,
              (ctx.ω.matrix ⊗ₖ (1 : CMatrix M M)) ((a1, b1), i) x * localLiftA Y x ((a1, b1), i) =
            ∑ a2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b1) * Y (a2, i) (a1, i) := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp only [Matrix.kroneckerMap_apply, HeadlineShadowGQFTExclusion.localLiftA_apply]
          apply Finset.sum_congr rfl; intro a2 _
          rw [Finset.sum_eq_single b1]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [Matrix.one_apply_ne (Ne.symm hki)]
            · simp
          · intro b2 _ hb2; apply Finset.sum_eq_zero; intro k _; simp [hb2]
          · simp
        simp_rw [hInner]
        have hRearr :
            ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ i : M, ∑ a2 : Qubit,
              ctx.ω.matrix (a1, b1) (a2, b1) * Y (a2, i) (a1, i) =
            ∑ a1 : Qubit, ∑ i : M, ∑ a2 : Qubit,
              reducedA_r3 ctx.ω.matrix a1 a2 * Y (a2, i) (a1, i) := by
          apply Finset.sum_congr rfl; intro a1 _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a2 _
          rw [← Finset.sum_mul]; rfl
        rw [hRearr, hMargA]
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a1 _
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_eq_single a1]
        · simp only [Matrix.one_apply_eq, mul_one]
        · intro a2 _ ha2; simp [Matrix.one_apply_ne (Ne.symm ha2)]
        · simp
      rw [hStepA, hStepB, hTrLiftA]
      have hTrFinal :
          (Qproj (compSet H hH d) * Rᴴ * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) *
            ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * R * Qproj (compSet H hH d)).trace = 0 := by
        have hQ_d_idem : Qproj (compSet H hH d) * Qproj (compSet H hH d) = Qproj (compSet H hH d) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
          congr 1; ext i j
          simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij; by_cases hi : i ∈ compSet H hH d <;> simp [hi]
          · simp [hij]
        have hCyc2 :
            (Qproj (compSet H hH d) * Rᴴ * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) *
              ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * R * Qproj (compSet H hH d)).trace =
            ((R * Qproj (compSet H hH d) * Rᴴ) *
              ((gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)))).trace := by
          have h1 :
              Qproj (compSet H hH d) * Rᴴ * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) *
                ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * R * Qproj (compSet H hH d) =
              (Qproj (compSet H hH d) * Rᴴ *
                ((gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)))) *
              (R * Qproj (compSet H hH d)) := by simp only [Matrix.mul_assoc]
          rw [h1, Matrix.trace_mul_comm]
          congr 1
          simp only [Matrix.mul_assoc]
          congr 1; rw [← Matrix.mul_assoc (Qproj (compSet H hH d)), hQ_d_idem]
        rw [hCyc2, hR_move, Matrix.trace_mul_comm, Matrix.mul_assoc]
        have hEm_QU : ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Qproj U =
            ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
          congr 1; ext i j
          simp only [mediatorSupportProj, Matrix.mul_diagonal, Matrix.single_apply]
          by_cases h1 : m = i ∧ m = j
          · rcases h1 with ⟨rfl, rfl⟩; simp [hm]
          · simp only [h1, if_false, zero_mul]
        rw [hEm_QU]
        let GZ : Gate := gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g
        change (GZ * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ))).trace = 0
        rw [Matrix.trace, Fintype.sum_prod_type]
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        have hEach (a : Qubit) :
            ∑ i : M, ∑ x : Qubit × M,
              GZ (a, i) x * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) x (a, i) =
            GZ (a, m) (a, m) := by
          rw [Finset.sum_eq_single m]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single m]
              · simp [Matrix.kroneckerMap_apply]
              · intro j _ hj; simp [Matrix.kroneckerMap_apply, Ne.symm hj]
              · simp
            · intro b' _ hb'; apply Finset.sum_eq_zero; intro j _
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hb']
            · simp
          · intro i _ hi
            rw [Fintype.sum_prod_type]
            apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro j _
            simp [Matrix.kroneckerMap_apply, Ne.symm hi]
          · simp
        rw [Fin.sum_univ_two, hEach 0, hEach 1]
        exact hZeroDiagZ
      rw [hTrFinal, mul_zero]
    have hProd0 : ((ε_fwd * (cK_fwd / 2) : ℝ) : ℂ) * (compressedEffect ctx.ω.matrix W₃ m * H).trace = 0 := by
      rw [Complex.ofReal_mul, mul_assoc, hEqKc, hEpsTr]
    exact (mul_eq_zero.mp hProd0).resolve_left hScaleNe
  have hInL : InStrictB2L H (compressedEffect ctx.ω.matrix W₃ m) := by
    apply mem_L_complex_of_ann_kern H hDiag hNe
    intro X hXd hTrX
    exact (ctx.hAnn W₃ hW3_mem X ((hKern X).mpr ⟨hXd, hTrX⟩)).2 m
  obtain ⟨μ, lam, hEqL⟩ := hInL
  have hTrDiag : (Matrix.diagonal μ * H).trace = 0 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hDiag]
  have hLam0 : lam = 0 := by
    have h0 := hTrH
    rw [hEqL, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, hTrDiag, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right (trace_H_mul_H_ne_zero H hH hNe)
  refine ⟨hSupp, hTrH, ?_⟩
  rw [hEqL, hLam0, zero_smul, add_zero]
  ext i j
  by_cases hij : i = j <;> simp [hij]

include hH hDiag hNe hKern hSlice hr in
/-- **Uniform `W₃` Disconnected Site-AB-Trivial Split Exclusion (Zero Constant-Site-B Assumption):**
Uniformly for ANY admitted Bob gate `b` (active-local OR active-split!), if
`localLiftB b * Wproj S_m * (localLiftB b)ᴴ = Wproj U_out` and `W₃ := (localLiftA g)ᴴ * localLiftB b * localLiftA g`
satisfies `W₃ * Wproj (compSet d) * W₃ᴴ = Wproj U`, then `U` CANNOT admit a nontrivial split
`U = U₁ ∪ U₂` (`Disjoint U₁ U₂`, `U₁.Nonempty`, `U₂.Nonempty`) on which:
1. `W₃ᴴ * Wproj U₁ * W₃ = (1 : PMat) ⊗ₖ P_M` (Site-AB trivial pullback),
2. `gᴴ * (pauliZ ⊗ₖ 1_M) * g` commutes with `Qproj U₁`, and
3. `∀ m ∈ U₁, (gᴴ (pauliZ ⊗ₖ 1_M) g)_{(0,m),(0,m)} + (gᴴ (pauliZ ⊗ₖ 1_M) g)_{(1,m),(1,m)} = 0`. -/
theorem r3_g16_w3_no_disconnected_siteAB_trivial_split
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (g b : Gate) (hg : localLiftA g ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S_m U_out U U₁ U₂ : Finset M)
    (hMoveG : g * Qproj (compSet H hH d) * gᴴ = Qproj S_m)
    (hMoveB : localLiftB b * Wproj S_m * (localLiftB b)ᴴ = Wproj U_out)
    (hW3Move :
      let W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g
      W₃ * Wproj (compSet H hH d) * W₃ᴴ = Wproj U)
    (hDisj : Disjoint U₁ U₂) (hUnion : U₁ ∪ U₂ = U)
    (hNe1 : U₁.Nonempty) (hNe2 : U₂.Nonempty)
    (P_M : CMatrix M M)
    (hPull :
      let W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g
      W₃ᴴ * Wproj U₁ * W₃ = (1 : PMat) ⊗ₖ P_M)
    (hCommZ : (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Qproj U₁ =
      Qproj U₁ * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g))
    (hZeroDiagZ : ∀ m ∈ U₁,
      (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (0, m) (0, m) +
      (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (1, m) (1, m) = 0) : False := by
  dsimp only at hW3Move hPull
  set W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g with hW3_def
  have hW3_mem : W₃ ∈ ctx.G := by
    rw [hW3_def]; exact ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hg) _ hb) _ hg
  have hW3L : W₃ᴴ * W₃ = 1 := (ctx.hG_unit _ hW3_mem).1
  have hW3R : W₃ * W₃ᴴ = 1 := (ctx.hG_unit _ hW3_mem).2
  obtain ⟨cK_fwd, ε_fwd, hcK_ne, hε_fwd, hd4, _, hW3_Kc⟩ :=
    w3_conjugate_Kc_eq ctx H hH hDiag hNe hKern hSlice hr d hd g b hg hb hG S_m U_out U
      hMoveG hMoveB (by rw [← hW3_def]; exact hW3Move)
  dsimp only at hW3_Kc
  rw [← hW3_def] at hW3_Kc
  clear hW3_def
  clear_value W₃
  let Kc : CMatrix M M := fun i j =>
    if compOf H hH i = d ∧ compOf H hH j = d then ((cK_fwd / 2 : ℝ) : ℂ) * H i j else 0
  have hSub1 : U₁ ⊆ U := by rw [← hUnion]; exact Finset.subset_union_left
  -- 1. `P_M` is supported inside `compSet d`, Hermitian, idempotent, and `P_M.trace = U₁.card`!
  have hWU1_U : Wproj U₁ * Wproj U = Wproj U₁ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1; ext i j
    simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ U₁
      · simp [hi, hSub1 hi]
      · simp [hi]
    · simp [hij]
  have hPM_suppR : P_M * mediatorSupportProj (compSet H hH d) = P_M := by
    have hW : ((1 : PMat) ⊗ₖ P_M) * Wproj (compSet H hH d) = (1 : PMat) ⊗ₖ P_M := by
      have hInv : W₃ * Wproj (compSet H hH d) = Wproj U * W₃ := by
        rw [← hW3Move, Matrix.mul_assoc (W₃ * _), hW3L, Matrix.mul_one]
      calc
        ((1 : PMat) ⊗ₖ P_M) * Wproj (compSet H hH d)
            = W₃ᴴ * Wproj U₁ * (W₃ * Wproj (compSet H hH d)) := by rw [← hPull]; simp only [Matrix.mul_assoc]
        _ = W₃ᴴ * (Wproj U₁ * Wproj U) * W₃ := by rw [hInv]; simp only [Matrix.mul_assoc]
        _ = (1 : PMat) ⊗ₖ P_M := by rw [hWU1_U, hPull]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul] at hW
    ext i j
    have h0 := congrFun (congrFun hW ((0, 0), i)) ((0, 0), j)
    simpa [Matrix.kroneckerMap_apply] using h0
  have hPM_herm : P_M.IsHermitian := by
    have hH1 : ((1 : PMat) ⊗ₖ P_M).IsHermitian := by
      rw [← hPull, Matrix.IsHermitian]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (wproj_isHermitian U₁).eq, Matrix.mul_assoc]
    rw [Matrix.IsHermitian]
    ext i j
    have h0 := congrFun (congrFun hH1.eq ((0, 0), i)) ((0, 0), j)
    simpa [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply] using h0
  have hPM_suppL : mediatorSupportProj (compSet H hH d) * P_M = P_M := by
    have hPd_h : (mediatorSupportProj (compSet H hH d)).IsHermitian := by
      rw [Matrix.IsHermitian]; ext i j
      simp only [Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    calc
      mediatorSupportProj (compSet H hH d) * P_M = (P_M * mediatorSupportProj (compSet H hH d))ᴴ := by
        rw [Matrix.conjTranspose_mul, hPM_herm.eq, hPd_h.eq]
      _ = P_M := by rw [hPM_suppR, hPM_herm.eq]
  have hPM_supp (i j : M) (h : i ∉ compSet H hH d ∨ j ∉ compSet H hH d) : P_M i j = 0 := by
    rcases h with hi | hj
    · have h0 := congrFun (congrFun hPM_suppL i) j
      rw [mediatorSupportProj, Matrix.diagonal_mul, if_neg hi, zero_mul] at h0; exact h0.symm
    · have h0 := congrFun (congrFun hPM_suppR i) j
      rw [mediatorSupportProj, Matrix.mul_diagonal, if_neg hj, mul_zero] at h0; exact h0.symm
  have hPM_idem : P_M * P_M = P_M := by
    have hW : ((1 : PMat) ⊗ₖ (P_M * P_M)) = (1 : PMat) ⊗ₖ P_M := by
      calc
        ((1 : PMat) ⊗ₖ (P_M * P_M))
            = ((1 : PMat) ⊗ₖ P_M) * ((1 : PMat) ⊗ₖ P_M) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = W₃ᴴ * Wproj U₁ * W₃ * (W₃ᴴ * Wproj U₁ * W₃) := by rw [← hPull]
        _ = W₃ᴴ * (Wproj U₁ * (W₃ * W₃ᴴ) * Wproj U₁) * W₃ := by simp only [Matrix.mul_assoc]
        _ = W₃ᴴ * (Wproj U₁ * Wproj U₁) * W₃ := by rw [hW3R, Matrix.mul_one]
        _ = (1 : PMat) ⊗ₖ P_M := by rw [wproj_mul_self U₁, hPull]
    ext i j
    have h0 := congrFun (congrFun hW ((0, 0), i)) ((0, 0), j)
    simpa [Matrix.kroneckerMap_apply] using h0
  -- 2. `P_M = ∑ m ∈ U₁, compressedEffect ctx.ω.matrix W₃ m ∈ InStrictB2L H`!
  have hPM_eq_sum : P_M = ∑ m ∈ U₁, compressedEffect ctx.ω.matrix W₃ m := by
    have hSumProj : ∑ m ∈ U₁, ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) = Wproj U₁ := by
      ext ⟨p1, i1⟩ ⟨p2, i2⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
        mediatorSupportProj, Matrix.diagonal_apply]
      by_cases hp : p1 = p2
      · subst hp
        simp only [Matrix.one_apply_eq, one_mul]
        by_cases hi : i1 = i2
        · subst hi
          by_cases hm1 : i1 ∈ U₁
          · rw [Finset.sum_eq_single i1]
            · simp [hm1]
            · intro m _ hmi; simp [hmi]
            · intro h; exact (h hm1).elim
          · rw [Finset.sum_eq_zero]
            · simp [hm1]
            · intro m hm; have hne : m ≠ i1 := fun h => hm1 (h ▸ hm); simp [hne]
        · rw [Finset.sum_eq_zero]
          · simp [hi]
          · intro m _; by_cases h1 : m = i1
            · subst h1; simp [hi]
            · simp [h1]
      · simp [Matrix.one_apply_ne hp]
    have hSumPull : ∑ m ∈ U₁, (W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃) = (1 : PMat) ⊗ₖ P_M := by
      rw [← hPull, ← hSumProj, Matrix.mul_sum, Matrix.sum_mul]
    ext i j
    simp only [Matrix.sum_apply, compressedEffect]
    rw [Finset.sum_comm]
    have hSwap :
        ∑ p : Path, ∑ m ∈ U₁, ∑ q : Path,
          ctx.ω.matrix p q * (W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃) (q, i) (p, j) =
        ∑ p : Path, ∑ q : Path,
          ctx.ω.matrix p q * ((1 : PMat) ⊗ₖ P_M) (q, i) (p, j) := by
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      rw [← Finset.mul_sum, ← Matrix.sum_apply, hSumPull]
    rw [hSwap]
    have hTrW : ctx.ω.matrix.trace = 1 := ctx.ω.trace_one
    have hCalc : ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * ((1 : PMat) ⊗ₖ P_M) (q, i) (p, j) =
        ctx.ω.matrix.trace * P_M i j := by
      rw [Matrix.trace, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_eq_single p]
      · simp [Matrix.kroneckerMap_apply]
      · intro q _ hqp; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqp]
      · simp
    rw [hCalc, hTrW, one_mul]
  have hPM_inL : InStrictB2L H P_M := by
    rw [hPM_eq_sum]
    have hEach (m : M) : InStrictB2L H (compressedEffect ctx.ω.matrix W₃ m) := by
      apply mem_L_complex_of_ann_kern H hDiag hNe
      intro X hXd hTrX
      exact (ctx.hAnn W₃ hW3_mem X ((hKern X).mpr ⟨hXd, hTrX⟩)).2 m
    have hSumInL : ∀ S : Finset M, InStrictB2L H (∑ m ∈ S, compressedEffect ctx.ω.matrix W₃ m) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨0, 0, by simp⟩
      | @insert m s hm ih =>
        rw [Finset.sum_insert hm]
        exact inStrictB2L_add (hEach m) ih
    exact hSumInL U₁
  -- 3. `P_M * H = H * P_M` (from `hCommZ` and `hW3_Kc`)!
  have hPM_comm_Kc : P_M * Kc = Kc * P_M := by
    have hW_comm : Wproj U₁ * (localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U) =
        (localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U) * Wproj U₁ := by
      have hW_U1 : Wproj U₁ = localLiftA (Qproj U₁) := by
        ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
        simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Prod.mk.injEq]
        by_cases hb' : b1 = b2 <;> by_cases ha' : a1 = a2 <;> simp [hb', ha']
      have hCommW : Wproj U₁ * localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) =
          localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U₁ := by
        rw [hW_U1, HeadlineShadowGQFTExclusion.localLiftA_mul,
          HeadlineShadowGQFTExclusion.localLiftA_mul, hCommZ]
      have hU_U1 : Wproj U * Wproj U₁ = Wproj U₁ := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        congr 1; ext i j
        simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          by_cases hi : i ∈ U₁
          · simp [hi, hSub1 hi]
          · simp [hi]
        · simp [hij]
      calc
        Wproj U₁ * (localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U)
            = localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * (Wproj U₁ * Wproj U) := by
              rw [← Matrix.mul_assoc, hCommW, Matrix.mul_assoc]
        _ = localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * (Wproj U * Wproj U₁) := by
              rw [hWU1_U, hU_U1]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [← hW3_Kc] at hW_comm
    have hεC : (ε_fwd : ℂ) ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
    have hW_comm2 : Wproj U₁ * (W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ) =
        (W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ) * Wproj U₁ := by
      rw [Matrix.mul_smul, Matrix.smul_mul] at hW_comm
      exact smul_right_injective _ hεC hW_comm
    have hPull_comm : ((1 : PMat) ⊗ₖ (P_M * Kc)) = ((1 : PMat) ⊗ₖ (Kc * P_M)) := by
      have h1 : ((1 : PMat) ⊗ₖ P_M) * ((1 : PMat) ⊗ₖ Kc) = ((1 : PMat) ⊗ₖ Kc) * ((1 : PMat) ⊗ₖ P_M) := by
        rw [← hPull]
        calc
          W₃ᴴ * Wproj U₁ * W₃ * ((1 : PMat) ⊗ₖ Kc)
              = W₃ᴴ * (Wproj U₁ * (W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ)) * W₃ := by
                simp only [Matrix.mul_assoc, hW3L, Matrix.mul_one]
          _ = W₃ᴴ * ((W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ) * Wproj U₁) * W₃ := by rw [hW_comm2]
          _ = ((1 : PMat) ⊗ₖ Kc) * (W₃ᴴ * Wproj U₁ * W₃) := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc W₃ᴴ W₃, hW3L, Matrix.one_mul]
      simpa only [← Matrix.mul_kronecker_mul, Matrix.one_mul] using h1
    ext i j
    have h0 := congrFun (congrFun hPull_comm ((0, 0), i)) ((0, 0), j)
    simpa [Matrix.kroneckerMap_apply] using h0
  have hPM_comm_H : P_M * H = H * P_M := by
    have hcK2 : ((cK_fwd / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hcK_ne two_ne_zero)
    ext i j
    have h0 := congrFun (congrFun hPM_comm_Kc i) j
    simp only [Matrix.mul_apply] at h0 ⊢
    have hL : ∑ k : M, P_M i k * Kc k j = ((cK_fwd / 2 : ℝ) : ℂ) * ∑ k : M, P_M i k * H k j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      by_cases hkd : compOf H hH k = d
      · by_cases hjd : compOf H hH j = d
        · simp only [Kc, hkd, hjd, and_self, if_true]; ring
        · have hHkj : H k j = 0 := by
            by_contra hne
            exact hjd (((compOf_eq_iff H hH k j).mpr (Relation.ReflTransGen.single
              ⟨fun h => hne (h ▸ hDiag k), hne⟩)).symm.trans hkd)
          simp [Kc, hjd, hHkj]
      · have hk' : k ∉ compSet H hH d := by simp [compSet, hkd]
        simp [Kc, hkd, hPM_supp i k (Or.inr hk')]
    have hR : ∑ k : M, Kc i k * P_M k j = ((cK_fwd / 2 : ℝ) : ℂ) * ∑ k : M, H i k * P_M k j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      by_cases hkd : compOf H hH k = d
      · by_cases hid : compOf H hH i = d
        · simp only [Kc, hid, hkd, and_self, if_true]; ring
        · have hHik : H i k = 0 := by
            by_contra hne
            exact hid (((compOf_eq_iff H hH i k).mpr (Relation.ReflTransGen.single
              ⟨fun h => hne (h ▸ hDiag i), hne⟩)).trans hkd)
          simp [Kc, hid, hHik]
      · have hk' : k ∉ compSet H hH d := by simp [compSet, hkd]
        simp [Kc, hkd, hPM_supp k j (Or.inl hk')]
    rw [hL, hR] at h0
    exact mul_left_cancel₀ hcK2 h0
  -- 4. `(P_M * H).trace = 0` (ZERO `ω` needed!!)!
  have hTrPM_H : (P_M * H).trace = 0 := by
    have hScaleNe : ((4 : ℂ) * (ε_fwd : ℂ) * ((cK_fwd / 2 : ℝ) : ℂ)) ≠ 0 := by
      have hεne : (ε_fwd : ℂ) ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
      have hcK2 : ((cK_fwd / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hcK_ne two_ne_zero)
      exact mul_ne_zero (mul_ne_zero (by norm_num) hεne) hcK2
    have hTrKc : (P_M * Kc).trace = ((cK_fwd / 2 : ℝ) : ℂ) * (P_M * H).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro k _
      by_cases hi : compOf H hH i = d
      · by_cases hk : compOf H hH k = d
        · simp only [Kc, hi, hk, and_self, if_true]; ring
        · have hk' : k ∉ compSet H hH d := by simp [compSet, hk]
          simp [Kc, hk, hPM_supp i k (Or.inr hk')]
      · have hi' : i ∉ compSet H hH d := by simp [compSet, hi]
        simp [Kc, hi, hPM_supp i k (Or.inl hi')]
    have hTrW : (((1 : PMat) ⊗ₖ P_M) * ((ε_fwd : ℂ) • ((1 : PMat) ⊗ₖ Kc))).trace =
        ((4 : ℂ) * (ε_fwd : ℂ) * ((cK_fwd / 2 : ℝ) : ℂ)) * (P_M * H).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.trace_kronecker, Matrix.trace_one, hTrKc]
      have hCardP : (Fintype.card Path : ℂ) = 4 := by norm_num
      rw [hCardP]; ring
    have hTrW0 : (((1 : PMat) ⊗ₖ P_M) * ((ε_fwd : ℂ) • ((1 : PMat) ⊗ₖ Kc))).trace = 0 := by
      have hConj : ((1 : PMat) ⊗ₖ P_M) * ((ε_fwd : ℂ) • ((1 : PMat) ⊗ₖ Kc)) =
          W₃ᴴ * (Wproj U₁ * (localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U)) * W₃ := by
        rw [← hW3_Kc, ← hPull]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hW3L, Matrix.mul_one]
        rfl
      have hU_U1 : Wproj U * Wproj U₁ = Wproj U₁ := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        congr 1; ext i j
        simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          by_cases hi : i ∈ U₁
          · simp [hi, hSub1 hi]
          · simp [hi]
        · simp [hij]
      rw [hConj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW3R, Matrix.one_mul,
        Matrix.trace_mul_comm, Matrix.mul_assoc, hU_U1, Matrix.trace_mul_comm]
      have hWU1_diag : Wproj U₁ =
          Matrix.diagonal (fun p : Whole M => if p.2 ∈ U₁ then (1 : ℂ) else 0) := by
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        by_cases hp : p1 = p2 <;> by_cases hm' : m1 = m2 <;>
          simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Prod.mk.injEq, hp, hm']
      rw [hWU1_diag, Matrix.trace, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (f := fun p : Path => _)]
      simp only [Matrix.diag_apply, Matrix.diagonal_mul,
        HeadlineShadowGQFTExclusion.localLiftA_apply, if_true]
      trans (∑ b' : Qubit, ∑ m : M, if m ∈ U₁ then
          ((gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (0, m) (0, m) +
           (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) (1, m) (1, m)) else 0)
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b' _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [Fin.sum_univ_two]
        by_cases hm : m ∈ U₁ <;> simp [hm]
      · apply Finset.sum_eq_zero; intro b' _
        apply Finset.sum_eq_zero; intro m _
        by_cases hm : m ∈ U₁
        · rw [if_pos hm, hZeroDiagZ m hm]
        · rw [if_neg hm]
    exact (mul_eq_zero.mp (hTrW.symm.trans hTrW0)).resolve_left hScaleNe
  -- 5. Diagonal collapse on connected `compSet d`: `P_M.trace ∈ {0, 4}` vs `0 < U₁.card < 4`!
  obtain ⟨μ, lam, hPM_eq⟩ := hPM_inL
  have hTrDiag : (Matrix.diagonal μ * H).trace = 0 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hDiag]
  have hLam0 : lam = 0 := by
    have h0 := hTrPM_H
    rw [hPM_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, hTrDiag, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right (trace_H_mul_H_ne_zero H hH hNe)
  have hPM_diag : P_M = Matrix.diagonal μ := by rw [hPM_eq, hLam0, zero_smul, add_zero]
  have hμ01 (i : M) : μ i = 0 ∨ μ i = 1 := by
    have h0 := congrFun (congrFun hPM_idem i) i
    rw [hPM_diag, Matrix.diagonal_mul_diagonal] at h0
    simp only [Matrix.diagonal_apply_eq] at h0
    rcases mul_eq_zero.mp (show μ i * (μ i - 1) = 0 by linear_combination h0) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hμConst (x y : M) (hxy : compOf H hH x = compOf H hH y) : μ x = μ y := by
    have hp := (compOf_eq_iff H hH x y).mp hxy
    clear hxy
    induction hp with
    | refl => rfl
    | @tail b' z _ hbz ih =>
      have hc := congrFun (congrFun hPM_comm_H b') z
      rw [hPM_diag, Matrix.diagonal_mul, Matrix.mul_diagonal] at hc
      have hEq : (μ b' - μ z) * H b' z = 0 := by linear_combination hc
      have hbz' : μ b' = μ z := sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right hbz.2)
      exact ih.trans hbz'
  have hμOut (i : M) (hi : i ∉ compSet H hH d) : μ i = 0 := by
    have h0 := congrFun (congrFun hPM_diag i) i
    simp only [Matrix.diagonal_apply_eq] at h0
    rw [hPM_supp i i (Or.inl hi)] at h0; exact h0.symm
  obtain ⟨r0, hr0⟩ := compSet_nonempty H hH d
  have hTrCalc : P_M.trace = (4 : ℂ) * μ r0 := by
    rw [hPM_diag, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq]
    have hSplit : ∑ i : M, μ i = ∑ i ∈ compSet H hH d, μ i := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi; exact hμOut i hi
    rw [hSplit]
    have hConst : ∀ i ∈ compSet H hH d, μ i = μ r0 := fun i hi =>
      hμConst i r0 ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hr0).2.symm)
    rw [Finset.sum_congr rfl hConst, Finset.sum_const, hd4, nsmul_eq_mul]; norm_num
  have hTrU1 : P_M.trace = (U₁.card : ℂ) := by
    have hT : ((1 : PMat) ⊗ₖ P_M).trace = (Wproj U₁).trace := by
      rw [← hPull, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW3R, Matrix.one_mul]
    simp only [Matrix.trace_kronecker, Matrix.trace_one, trace_mediatorSupportProj] at hT
    have hCardP : (Fintype.card Path : ℂ) = 4 := by norm_num
    rw [hCardP] at hT
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hT
  have hCardU : U.card = 4 := by
    have hT : (Wproj U).trace = (Wproj (compSet H hH d)).trace := by
      rw [← hW3Move, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW3L, Matrix.one_mul]
    simp only [Matrix.trace_kronecker, Matrix.trace_one, trace_mediatorSupportProj] at hT
    have hCardP : (Fintype.card Path : ℂ) = 4 := by norm_num
    rw [hCardP, hd4] at hT
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hT)
  have hPos1 : 0 < U₁.card := Finset.card_pos.mpr hNe1
  have hLt4 : U₁.card < 4 := by
    have hSum : U₁.card + U₂.card = 4 := by
      rw [← Finset.card_union_of_disjoint hDisj, hUnion, hCardU]
    have hPos2 : 0 < U₂.card := Finset.card_pos.mpr hNe2
    omega
  rcases hμ01 r0 with h0 | h1
  · rw [h0, mul_zero] at hTrCalc
    have hC0 : (U₁.card : ℂ) = 0 := hTrU1.symm.trans hTrCalc
    have hN0 : U₁.card = 0 := by exact_mod_cast hC0
    omega
  · rw [h1, mul_one] at hTrCalc
    have hC4 : (U₁.card : ℂ) = 4 := hTrU1.symm.trans hTrCalc
    have hN4 : U₁.card = 4 := by exact_mod_cast hC4
    omega

/-- **`AliceOrbit` Return from Connected 4-Vertex Coordinate Target:**
Whenever `gᴴ * Qproj T * g = Qproj U` with `U` `H`-closed, 4-vertex, and connected
(`∀ x ∈ U, ∀ y ∈ U, compOf H hH x = compOf H hH y`), `U = compSet H hH e` for a large component
`e` (`3 ≤ (compSet e).card`), returning **`AliceOrbit ctx H hH T`** directly! -/
theorem r3_g16_aliceOrbit_of_connected_coord_target
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (T U : Finset M)
    (hConj : gᴴ * Qproj T * g = Qproj U)
    (hCard : U.card = 4)
    (hClosed : ∀ x ∈ U, ∀ y, H x y ≠ 0 → y ∈ U)
    (hConn : ∀ x ∈ U, ∀ y ∈ U, compOf H hH x = compOf H hH y) :
    ∃ e : GraphComp H hH, 3 ≤ (compSet H hH e).card ∧ U = compSet H hH e ∧
      AliceOrbit ctx H hH T := by
  have hNeU : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x0, hx0⟩ := hNeU
  let e := compOf H hH x0
  have hEq : U = compSet H hH e := by
    ext y
    constructor
    · intro hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hConn y hy x0 hx0⟩
    · intro hy
      have hPath := (compOf_eq_iff H hH x0 y).mp (Finset.mem_filter.mp hy).2.symm
      clear hy
      induction hPath with
      | refl => exact hx0
      | @tail a b _ hab ih => exact hClosed a ih b hab.2
  have he3 : 3 ≤ (compSet H hH e).card := by rw [← hEq, hCard]; omega
  have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  have hMove : g * Qproj (compSet H hH e) * gᴴ = Qproj T := by
    rw [← hEq, ← hConj]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgR, Matrix.one_mul, Matrix.mul_one]
  exact ⟨e, he3, hEq, ⟨e, he3, g, hg, hMove⟩⟩

end W3DiagonalEffectsAndTargetConnectedness

/-! ## Section 3: Unconditional Equatorial-B Active-Split Input-Packet Structure, `Wproj`/`W₃` Transport, & `b²` Local Reduction -/

section EquatorialBActiveSplitW3Transport

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

omit [Nonempty B] in
private lemma active_split_range_eq_S'
    (b : Gate) (hbR : b * bᴴ = 1)
    (S S' : Set M) (hSplit : IsR3SplitOrLocal b S) (hSplit' : IsR3SplitOrLocal bᴴ S')
    {Packet : Type} (chart : ActiveSplitPacketChart b S Packet) :
    Set.range chart.output = S' := by
  ext y
  constructor
  · rintro ⟨⟨p, r⟩, rfl⟩
    by_contra hy
    obtain ⟨v, V, _, _, hCol⟩ := hSplit'.1 (chart.output (p, r)) hy
    have hHit (a : Qubit) : (chart.input (p, a)).val = v := by
      by_contra hne
      have h0 := congrArg star (hCol r (chart.input (p, a)).val a)
      simp only [Matrix.conjTranspose_apply, star_star, if_neg hne, star_zero] at h0
      rw [chart.column, if_pos ⟨rfl, rfl⟩] at h0
      exact chart.weight_ne p a r h0
    have h01 : (0 : Qubit) = 1 :=
      congrArg Prod.snd (chart.input.injective (Subtype.ext ((hHit 0).trans (hHit 1).symm)))
    exact zero_ne_one h01
  · intro hy
    by_contra hNot
    have hRow := congrFun (congrFun hbR (0, y)) (0, y)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hRow
    obtain ⟨⟨a, u⟩, _, hHit⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (fun z => by rw [z] at hRow; exact zero_ne_one hRow)
    have huHit : b (0, y) (a, u) ≠ 0 := left_ne_zero_of_mul hHit
    by_cases hu : u ∈ S
    · obtain ⟨⟨p, e⟩, he⟩ := chart.input.surjective ⟨u, hu⟩
      have he' : (chart.input (p, e)).val = u := congrArg Subtype.val he
      rw [← he', chart.column] at huHit
      by_cases h : (0 : Qubit) = e ∧ y = chart.output (p, a)
      · exact hNot ⟨(p, a), h.2.symm⟩
      · exact huHit (if_neg h)
    · obtain ⟨x, U, _, hUR, hColU⟩ := hSplit.1 u hu
      have hxy : y = x := by
        by_contra hne; exact huHit (by simp [hColU, hne])
      subst x
      have hRows := (r3_3B2_g_row_sat b hbR S hSplit).1 u hu y U hUR hColU
      obtain ⟨_, p, m₀, m₁, f₀, f₁, _, _, _, _, hm, hf₀, hf₁, _, _, _, h₀, h₁, _, _⟩ := hSplit'.2 y hy
      have hNZ (z : ℂ) (hz : z * star z = 1) : z ≠ 0 := fun h => by simp [h] at hz
      have hColAdj (v : Qubit) (k : M) (r : Qubit) (hku : k ≠ u) : bᴴ (v, k) (r, y) = 0 := by
        rw [Matrix.conjTranspose_apply, hRows r v k hku, star_zero]
      have hm0 : m₀ = u := by
        by_contra hne
        have h0 := hColAdj p m₀ 0 hne
        rw [h₀, if_pos ⟨rfl, rfl⟩] at h0
        exact hNZ f₀ hf₀ h0
      have hm1 : m₁ = u := by
        by_contra hne
        have h1 := hColAdj p m₁ 1 hne
        rw [h₁, if_pos ⟨rfl, rfl⟩] at h1
        exact hNZ f₁ hf₁ h1
      exact hm (hm0.trans hm1.symm)

include hDiag hNe hKern hSlice hr in
/-- **Unconditional Equatorial-B Active-Split Input-Packet Decomposition on Every Matching Image:**
Applying Module #160 and Module #169 to `bᴴ` via `adjointActiveSplitPacketChart` proves
unconditionally (ZERO callbacks!) that on every matching image `S_m = g(compSet c)`:
1. `Set.range chart.output = S'`,
2. Every input packet of `b` intersecting `S_m` is contained in `S_m`
   (`(chart.input (q, 0)).val ∈ S_m ↔ (chart.input (q, 1)).val ∈ S_m`),
3. Every input packet of `b` inside `S_m` is doubly-swapped
   (`compOf ((chart.input (q, 0)).val) ≠ compOf ((chart.input (q, 1)).val)`), and
4. There exist two distinct packets `q₀ ≠ q₁ : Packet` partitioning `S_m`:
   `S_m = {(chart.input (q₀, 0)).val, (chart.input (q₀, 1)).val,
           (chart.input (q₁, 0)).val, (chart.input (q₁, 1)).val}`. -/
theorem r3_g16_equatorialB_active_split_matching_input_packets
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S_m : Finset M) (w : ℂ) (hMatch : Matching H hH w S_m)
    (hMoveCM : g * Qproj (compSet H hH c) * gᴴ = Qproj S_m)
    (b : Gate) (hb : localLiftB b ∈ ctx.G)
    (S S' : Set M) (hSplit : IsR3SplitOrLocal b S) (hSplit' : IsR3SplitOrLocal bᴴ S')
    (hSatPair : ∀ i j, H i j ≠ 0 → i ∈ S ∧ i ∈ S')
    (Packet : Type) (chart : ActiveSplitPacketChart b S Packet) :
    Set.range chart.output = S' ∧
    (∀ q : Packet, (chart.input (q, 0)).val ∈ S_m ↔ (chart.input (q, 1)).val ∈ S_m) ∧
    (∀ q : Packet, (chart.input (q, 0)).val ∈ S_m →
      compOf H hH (chart.input (q, 0)).val ≠ compOf H hH (chart.input (q, 1)).val) ∧
    ∃ q₀ q₁ : Packet, q₀ ≠ q₁ ∧
      S_m = ({(chart.input (q₀, 0)).val, (chart.input (q₀, 1)).val,
              (chart.input (q₁, 0)).val, (chart.input (q₁, 1)).val} : Finset M) := by
  have hb' : localLiftB bᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
    exact ctx.hG_adj _ hb
  have hbR : b * bᴴ = 1 := localLiftA_unitary_right b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).2
  have hRangeEq : Set.range chart.output = S' :=
    active_split_range_eq_S' b hbR S S' hSplit hSplit' chart
  have hSplitAdj : IsR3SplitOrLocal bᴴ (Set.range chart.output) := hRangeEq.symm ▸ hSplit'
  have hSplitAdj' : IsR3SplitOrLocal bᴴᴴ S := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hSplit
  have hSatAdj : ∀ i j, H i j ≠ 0 → i ∈ Set.range chart.output ∧ i ∈ S := fun i j hij =>
    ⟨hRangeEq.symm ▸ (hSatPair i j hij).2, (hSatPair i j hij).1⟩
  let chartAdj := adjointActiveSplitPacketChart b S hbR chart
  have hAdjOut (q : Packet) (a : Qubit) : chartAdj.output (q, a) = (chart.input (q, a)).val := rfl
  -- Apply Module #160 (`r3_g16_matching_no_crossing_output_packet`) and Module #169 to `chartAdj`!
  have hNoCross01 : ∀ q : Packet, (chart.input (q, 0)).val ∈ S_m → (chart.input (q, 1)).val ∈ S_m := by
    intro q hq0
    exact r3_g16_matching_no_crossing_output_packet ctx H hH hDiag hNe hKern hSlice hr hSliceB
      c hc g hg hG S_m w hMatch hMoveCM bᴴ hb' (Set.range chart.output) S hSplitAdj hSplitAdj'
      hSatAdj Packet chartAdj q hq0
  have hSwapIn : ∀ q : Packet, (chart.input (q, 0)).val ∈ S_m →
      compOf H hH (chart.input (q, 0)).val ≠ compOf H hH (chart.input (q, 1)).val := by
    intro q hq0
    exact (r3_g16_matching_equatorialB_active_split_forces_swap_and_orth ctx H hH hDiag hNe hKern
      hSlice hr hSliceB c hc g hg hG S_m w hMatch hMoveCM bᴴ hb' (Set.range chart.output) S
      hSplitAdj hSplitAdj' hSatAdj Packet chartAdj).1 q hq0
  -- Proper input coloring of `S_m` (two edges `E₁ = {u₁, v₁}`, `E₂ = {u₂, v₂}`)!
  have hSat : ∀ i, Active H i → i ∈ S := fun i ⟨j, hij⟩ => (hSatPair i j hij).1
  obtain ⟨_, hInProper, _⟩ := r3_g16_active_split_chart_proper_and_marginal ctx H hH hDiag hNe
    hKern hSlice hr c hc g hg hG b hb S S' hSplit hSplit' hSat chart
  obtain ⟨u₁, v₁, u₂, v₂, hE1, hE2, hCompNe, hSmEq⟩ := hMatch
  have hEdgeColor (u v : M) (hHuv : H u v ≠ 0) :
      ∃ q : Packet, (chart.input (q, 0)).val = u ∨ (chart.input (q, 0)).val = v := by
    have huS : u ∈ S := (hSatPair u v hHuv).1
    have hvS : v ∈ S := (hSatPair v u (herm_entry_ne_zero H hH u v hHuv)).1
    obtain ⟨⟨qu, au⟩, hau⟩ := chart.input.surjective ⟨u, huS⟩
    obtain ⟨⟨qv, av⟩, hav⟩ := chart.input.surjective ⟨v, hvS⟩
    have hau' : (chart.input (qu, au)).val = u := congrArg Subtype.val hau
    have hav' : (chart.input (qv, av)).val = v := congrArg Subtype.val hav
    rcases qubit_cases au with rfl | rfl
    · exact ⟨qu, Or.inl hau'⟩
    · rcases qubit_cases av with rfl | rfl
      · exact ⟨qv, Or.inr hav'⟩
      · exfalso; exact hHuv (by rw [← hau', ← hav']; exact hInProper qu qv 1)
  obtain ⟨q₀, hq₀⟩ := hEdgeColor u₁ v₁ hE1.1
  obtain ⟨q₁, hq₁⟩ := hEdgeColor u₂ v₂ hE2.1
  have hq0_mem0 : (chart.input (q₀, 0)).val ∈ S_m := by
    rw [hSmEq]; rcases hq₀ with h | h <;> simp [h]
  have hq1_mem0 : (chart.input (q₁, 0)).val ∈ S_m := by
    rw [hSmEq]; rcases hq₁ with h | h <;> simp [h]
  have hq0_comp : compOf H hH (chart.input (q₀, 0)).val = compOf H hH u₁ := by
    rcases hq₀ with h | h
    · rw [h]
    · rw [h]; exact (compOf_eq_iff H hH v₁ u₁).mpr (Relation.ReflTransGen.single
        ⟨fun e => hE1.1 (e.symm ▸ hDiag u₁), herm_entry_ne_zero H hH u₁ v₁ hE1.1⟩)
  have hq1_comp : compOf H hH (chart.input (q₁, 0)).val = compOf H hH u₂ := by
    rcases hq₁ with h | h
    · rw [h]
    · rw [h]; exact (compOf_eq_iff H hH v₂ u₂).mpr (Relation.ReflTransGen.single
        ⟨fun e => hE2.1 (e.symm ▸ hDiag u₂), herm_entry_ne_zero H hH u₂ v₂ hE2.1⟩)
  have hq01 : q₀ ≠ q₁ := by
    intro h; subst h; exact hCompNe (hq0_comp.symm.trans hq1_comp)
  have hq0_mem1 : (chart.input (q₀, 1)).val ∈ S_m := hNoCross01 q₀ hq0_mem0
  have hq1_mem1 : (chart.input (q₁, 1)).val ∈ S_m := hNoCross01 q₁ hq1_mem0
  -- The 4 elements `{(q₀,0), (q₀,1), (q₁,0), (q₁,1)}` are pairwise distinct and all lie in `S_m`,
  -- while `S_m.card = 4`!
  let T4 : Finset M :=
    {(chart.input (q₀, 0)).val, (chart.input (q₀, 1)).val,
     (chart.input (q₁, 0)).val, (chart.input (q₁, 1)).val}
  have hInjVal : Function.Injective (fun p : Packet × Qubit => (chart.input p).val) := fun x y h =>
    chart.input.injective (Subtype.ext h)
  have hT4_card : T4.card = 4 := by
    have h1 : (chart.input (q₀, 0)).val ≠ (chart.input (q₀, 1)).val := fun h => by
      have := hInjVal h; exact zero_ne_one (congrArg Prod.snd this)
    have h2 : (chart.input (q₀, 0)).val ≠ (chart.input (q₁, 0)).val := fun h =>
      hq01 (congrArg Prod.fst (hInjVal h))
    have h3 : (chart.input (q₀, 0)).val ≠ (chart.input (q₁, 1)).val := fun h =>
      hq01 (congrArg Prod.fst (hInjVal h))
    have h4 : (chart.input (q₀, 1)).val ≠ (chart.input (q₁, 0)).val := fun h =>
      hq01 (congrArg Prod.fst (hInjVal h))
    have h5 : (chart.input (q₀, 1)).val ≠ (chart.input (q₁, 1)).val := fun h =>
      hq01 (congrArg Prod.fst (hInjVal h))
    have h6 : (chart.input (q₁, 0)).val ≠ (chart.input (q₁, 1)).val := fun h => by
      have := hInjVal h; exact zero_ne_one (congrArg Prod.snd this)
    simp [T4, h1, h2, h3, h4, h5, h6]
  have hSm_card : S_m.card = 4 := by
    have huv1 : u₁ ≠ v₁ := fun h => hE1.1 (h ▸ hDiag u₁)
    have huv2 : u₂ ≠ v₂ := fun h => hE2.1 (h ▸ hDiag u₂)
    have hDisj12 : Disjoint ({u₁, v₁} : Finset M) {u₂, v₂} := by
      rw [← hE1.2.1, ← hE2.2.1, Finset.disjoint_left]
      intro x hx1 hx2
      exact hCompNe ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    rw [hSmEq, Finset.card_union_of_disjoint hDisj12, Finset.card_pair huv1, Finset.card_pair huv2]
  have hT4_sub : T4 ⊆ S_m := by
    intro x hx
    simp only [T4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hSm_eq_T4 : S_m = T4 := (Finset.eq_of_subset_of_card_le hT4_sub (by rw [hT4_card, hSm_card])).symm
  -- Hence `(chart.input (q, 1)).val ∈ S_m → (chart.input (q, 0)).val ∈ S_m` too!
  have hIff : ∀ q : Packet, (chart.input (q, 0)).val ∈ S_m ↔ (chart.input (q, 1)).val ∈ S_m := by
    intro q
    refine ⟨hNoCross01 q, fun hq1' => ?_⟩
    rw [hSm_eq_T4] at hq1'
    simp only [T4, Finset.mem_insert, Finset.mem_singleton] at hq1'
    rcases hq1' with h | h | h | h
    · exact (zero_ne_one (congrArg Prod.snd (hInjVal h)).symm).elim
    · have hqq : q = q₀ := congrArg Prod.fst (hInjVal h); subst hqq; exact hq0_mem0
    · exact (zero_ne_one (congrArg Prod.snd (hInjVal h)).symm).elim
    · have hqq : q = q₁ := congrArg Prod.fst (hInjVal h); subst hqq; exact hq1_mem0
  exact ⟨hRangeEq, hIff, hSwapIn, q₀, q₁, hq01, hSm_eq_T4⟩

include hDiag hNe hKern hSlice hr in
/-- **Unconditional Equatorial-B Active-Split `Wproj` & `W₃` Projector Identity (Zero Callbacks!):**
For EVERY admitted Equatorial-B active-split Bob gate `b` (including the codimension-1 trace-zero
`σ₁ = swap` slice!) and EVERY matching image `S_m = g(compSet c)`:
there exists a 4-vertex coordinate set `U_out : Finset M` (`U_out.card = 4`, the union of the two
output packets of `q₀, q₁`) such that:
1. `b * Qproj S_m * bᴴ = Qproj U_out`,
2. `localLiftB b * Wproj S_m * (localLiftB b)ᴴ = Wproj U_out`, and
3. `W₃ * Wproj (compSet H hH c) * W₃ᴴ = localLiftA (gᴴ * Qproj U_out * g)`,
unifying active-split Equatorial-B Bob and active-local Bob under the EXACT SAME 3-step `W₃`
projector-conjugation identity! -/
theorem r3_g16_equatorialB_active_split_matching_wproj_and_w3_identity
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S_m : Finset M) (w : ℂ) (hMatch : Matching H hH w S_m)
    (hMoveCM : g * Qproj (compSet H hH c) * gᴴ = Qproj S_m)
    (b : Gate) (hb : localLiftB b ∈ ctx.G)
    (S S' : Set M) (hSplit : IsR3SplitOrLocal b S) (hSplit' : IsR3SplitOrLocal bᴴ S')
    (hSatPair : ∀ i j, H i j ≠ 0 → i ∈ S ∧ i ∈ S')
    (Packet : Type) (chart : ActiveSplitPacketChart b S Packet) :
    let W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g
    ∃ U_out : Finset M, U_out.card = 4 ∧
      b * Qproj S_m * bᴴ = Qproj U_out ∧
      localLiftB b * Wproj S_m * (localLiftB b)ᴴ = Wproj U_out ∧
      W₃ * Wproj (compSet H hH c) * W₃ᴴ = localLiftA (gᴴ * Qproj U_out * g) := by
  obtain ⟨_, _, _, q₀, q₁, hq01, hSmEq⟩ :=
    r3_g16_equatorialB_active_split_matching_input_packets ctx H hH hDiag hNe hKern hSlice hr
      hSliceB c hc g hg hG S_m w hMatch hMoveCM b hb S S' hSplit hSplit' hSatPair Packet chart
  have hbL : bᴴ * b = 1 := localLiftA_unitary_left b
    (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx b).mpr hb)).1
  have hWtUnit (p : Packet) (a r : Qubit) : chart.weight p a r * star (chart.weight p a r) = 1 :=
    active_chart_weight_unit b hbL S chart p a r
  let U_out : Finset M :=
    {chart.output (q₀, 0), chart.output (q₀, 1), chart.output (q₁, 0), chart.output (q₁, 1)}
  have hUout_card : U_out.card = 4 := by
    have h1 : chart.output (q₀, 0) ≠ chart.output (q₀, 1) := fun h =>
      zero_ne_one (congrArg Prod.snd (chart.output.injective h))
    have h2 : chart.output (q₀, 0) ≠ chart.output (q₁, 0) := fun h =>
      hq01 (congrArg Prod.fst (chart.output.injective h))
    have h3 : chart.output (q₀, 0) ≠ chart.output (q₁, 1) := fun h =>
      hq01 (congrArg Prod.fst (chart.output.injective h))
    have h4 : chart.output (q₀, 1) ≠ chart.output (q₁, 0) := fun h =>
      hq01 (congrArg Prod.fst (chart.output.injective h))
    have h5 : chart.output (q₀, 1) ≠ chart.output (q₁, 1) := fun h =>
      hq01 (congrArg Prod.fst (chart.output.injective h))
    have h6 : chart.output (q₁, 0) ≠ chart.output (q₁, 1) := fun h =>
      zero_ne_one (congrArg Prod.snd (chart.output.injective h))
    simp [U_out, h1, h2, h3, h4, h5, h6]
  have hInjVal : Function.Injective (fun p : Packet × Qubit => (chart.input p).val) := fun x y h =>
    chart.input.injective (Subtype.ext h)
  -- Direct entrywise proof of `b * Qproj S_m * bᴴ = Qproj U_out`!
  have hMoveQ : b * Qproj S_m * bᴴ = Qproj U_out := by
    have hQSm_diag : Qproj S_m =
        Matrix.diagonal (fun p : Qubit × M => if p.2 ∈ S_m then (1 : ℂ) else 0) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
        simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Prod.mk.injEq, ha, hm]
    have hQU_diag : Qproj U_out =
        Matrix.diagonal (fun p : Qubit × M => if p.2 ∈ U_out then (1 : ℂ) else 0) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;>
        simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Prod.mk.injEq, ha, hm]
    rw [hQSm_diag, hQU_diag]
    ext ⟨v1, j1⟩ ⟨v2, j2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    -- Restrict the `M`-sum to `S_m = {input(q₀,0), input(q₀,1), input(q₁,0), input(q₁,1)}`!
    have hSumSm (r : Qubit) :
        ∑ k : M, b (v1, j1) (r, k) * (if k ∈ S_m then (1 : ℂ) else 0) * star (b (v2, j2) (r, k)) =
        ∑ q ∈ ({q₀, q₁} : Finset Packet), ∑ a : Qubit,
          b (v1, j1) (r, (chart.input (q, a)).val) * star (b (v2, j2) (r, (chart.input (q, a)).val)) := by
      have hSub : ∑ k : M, b (v1, j1) (r, k) * (if k ∈ S_m then (1 : ℂ) else 0) * star (b (v2, j2) (r, k)) =
          ∑ k ∈ S_m, b (v1, j1) (r, k) * star (b (v2, j2) (r, k)) := by
        trans (∑ k ∈ S_m, b (v1, j1) (r, k) * (if k ∈ S_m then (1 : ℂ) else 0) * star (b (v2, j2) (r, k)))
        · symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro k _ hk; simp [hk]
        · apply Finset.sum_congr rfl; intro k hk; simp [hk]
      rw [hSub, hSmEq]
      have h1 : (chart.input (q₀, 0)).val ≠ (chart.input (q₀, 1)).val := fun h =>
        zero_ne_one (congrArg Prod.snd (hInjVal h))
      have h2 : (chart.input (q₀, 0)).val ≠ (chart.input (q₁, 0)).val := fun h =>
        hq01 (congrArg Prod.fst (hInjVal h))
      have h3 : (chart.input (q₀, 0)).val ≠ (chart.input (q₁, 1)).val := fun h =>
        hq01 (congrArg Prod.fst (hInjVal h))
      have h4 : (chart.input (q₀, 1)).val ≠ (chart.input (q₁, 0)).val := fun h =>
        hq01 (congrArg Prod.fst (hInjVal h))
      have h5 : (chart.input (q₀, 1)).val ≠ (chart.input (q₁, 1)).val := fun h =>
        hq01 (congrArg Prod.fst (hInjVal h))
      have h6 : (chart.input (q₁, 0)).val ≠ (chart.input (q₁, 1)).val := fun h =>
        zero_ne_one (congrArg Prod.snd (hInjVal h))
      simp [Finset.sum_pair hq01, Fin.sum_univ_two, h1, h2, h3, h4, h5, h6]
      ring
    simp_rw [hSumSm]
    have hSwap :
        ∑ r : Qubit, ∑ q ∈ ({q₀, q₁} : Finset Packet), ∑ a : Qubit,
          b (v1, j1) (r, (chart.input (q, a)).val) * star (b (v2, j2) (r, (chart.input (q, a)).val)) =
        ∑ q ∈ ({q₀, q₁} : Finset Packet), ∑ r : Qubit,
          (if v1 = v2 ∧ j1 = chart.output (q, r) ∧ j2 = chart.output (q, r) then (1 : ℂ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      apply Finset.sum_congr rfl; intro r _
      simp_rw [chart.column]
      rw [Finset.sum_eq_single v1]
      · by_cases h1 : j1 = chart.output (q, r)
        · by_cases h2 : v2 = v1 ∧ j2 = chart.output (q, r)
          · rcases h2 with ⟨hv, h2'⟩
            rw [hv, h1, h2']
            simp only [and_self, if_true]
            exact hWtUnit q v1 r
          · have h2' : ¬ (v1 = v2 ∧ j1 = chart.output (q, r) ∧ j2 = chart.output (q, r)) := by
              intro ⟨hv, _, hj2⟩; exact h2 ⟨hv.symm, hj2⟩
            rw [if_pos ⟨rfl, h1⟩, if_neg h2, star_zero, mul_zero, if_neg h2']
        · simp [h1]
      · intro a _ hav; simp [Ne.symm hav]
      · simp
    rw [hSwap]
    by_cases hEq : (v1, j1) = (v2, j2)
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      simp only [Matrix.diagonal_apply_eq]
      by_cases hj : j1 ∈ U_out
      · simp only [hj, if_true]
        simp only [U_out, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · rw [Finset.sum_pair hq01, Fin.sum_univ_two, Fin.sum_univ_two]
          have h01 : chart.output (q₀, 0) ≠ chart.output (q₀, 1) := fun h =>
            zero_ne_one (congrArg Prod.snd (chart.output.injective h))
          have h10 : chart.output (q₀, 0) ≠ chart.output (q₁, 0) := fun h =>
            hq01 (congrArg Prod.fst (chart.output.injective h))
          have h11 : chart.output (q₀, 0) ≠ chart.output (q₁, 1) := fun h =>
            hq01 (congrArg Prod.fst (chart.output.injective h))
          simp [h01, h10, h11]
        · rw [Finset.sum_pair hq01, Fin.sum_univ_two, Fin.sum_univ_two]
          have h01 : chart.output (q₀, 1) ≠ chart.output (q₀, 0) := fun h =>
            zero_ne_one (congrArg Prod.snd (chart.output.injective h)).symm
          have h10 : chart.output (q₀, 1) ≠ chart.output (q₁, 0) := fun h =>
            hq01 (congrArg Prod.fst (chart.output.injective h))
          have h11 : chart.output (q₀, 1) ≠ chart.output (q₁, 1) := fun h =>
            hq01 (congrArg Prod.fst (chart.output.injective h))
          simp [h01, h10, h11]
        · rw [Finset.sum_pair hq01, Fin.sum_univ_two, Fin.sum_univ_two]
          have h00 : chart.output (q₁, 0) ≠ chart.output (q₀, 0) := fun h =>
            hq01 (congrArg Prod.fst (chart.output.injective h)).symm
          have h01 : chart.output (q₁, 0) ≠ chart.output (q₀, 1) := fun h =>
            hq01 (congrArg Prod.fst (chart.output.injective h)).symm
          have h11 : chart.output (q₁, 0) ≠ chart.output (q₁, 1) := fun h =>
            zero_ne_one (congrArg Prod.snd (chart.output.injective h))
          simp [h00, h01, h11]
        · rw [Finset.sum_pair hq01, Fin.sum_univ_two, Fin.sum_univ_two]
          have h00 : chart.output (q₁, 1) ≠ chart.output (q₀, 0) := fun h =>
            hq01 (congrArg Prod.fst (chart.output.injective h)).symm
          have h01 : chart.output (q₁, 1) ≠ chart.output (q₀, 1) := fun h =>
            hq01 (congrArg Prod.fst (chart.output.injective h)).symm
          have h10 : chart.output (q₁, 1) ≠ chart.output (q₁, 0) := fun h =>
            zero_ne_one (congrArg Prod.snd (chart.output.injective h)).symm
          simp [h00, h01, h10]
      · simp only [hj, if_false]
        apply Finset.sum_eq_zero; intro q hq
        apply Finset.sum_eq_zero; intro r _
        have hne : j1 ≠ chart.output (q, r) := by
          intro h; apply hj; subst h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;> simp [U_out]
        simp [hne]
    · simp only [Matrix.diagonal_apply_ne _ hEq]
      apply Finset.sum_eq_zero; intro q _
      apply Finset.sum_eq_zero; intro r _
      have hN : ¬ (v1 = v2 ∧ j1 = chart.output (q, r) ∧ j2 = chart.output (q, r)) := by
        intro ⟨hv, h1, h2⟩
        exact hEq (Prod.ext hv (h1.trans h2.symm))
      simp [hN]
  have hMoveW : localLiftB b * Wproj S_m * (localLiftB b)ᴴ = Wproj U_out :=
    whole_siteB_transport b _ _ hMoveQ
  have hW3 : ((localLiftA g)ᴴ * localLiftB b * localLiftA g) * Wproj (compSet H hH c) *
      ((localLiftA g)ᴴ * localLiftB b * localLiftA g)ᴴ = localLiftA (gᴴ * Qproj U_out * g) := by
    have hG_W : localLiftA g * Wproj (compSet H hH c) * (localLiftA g)ᴴ = Wproj S_m :=
      whole_siteA_transport g _ _ hMoveCM
    have hWU : Wproj U_out = localLiftA (Qproj U_out) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Prod.mk.injEq]
      by_cases hb' : b1 = b2 <;> by_cases ha' : a1 = a2 <;> simp [hb', ha']
    calc
      ((localLiftA g)ᴴ * localLiftB b * localLiftA g) * Wproj (compSet H hH c) *
          ((localLiftA g)ᴴ * localLiftB b * localLiftA g)ᴴ
          = (localLiftA g)ᴴ * (localLiftB b * (localLiftA g * Wproj (compSet H hH c) * (localLiftA g)ᴴ) *
              (localLiftB b)ᴴ) * localLiftA g := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (localLiftA g)ᴴ * Wproj U_out * localLiftA g := by rw [hG_W, hMoveW]
      _ = localLiftA (gᴴ * Qproj U_out * g) := by
            rw [hWU, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
              HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul]
  exact ⟨U_out, hUout_card, hMoveQ, hMoveW, hW3⟩

include hDiag hNe hKern hSlice hr in
/-- **Matched-Packet `b²` Active-Local Reduction (via `r3_g16_equatorialB_active_split_saturated`):**
Whenever an admitted Equatorial-B active-split Bob gate `b` maps ANY active input packet `q`
(`Active H (chart.input (q, 0)).val`) onto an input packet `p'`
(`∀ r : Qubit, ∃ a' : Qubit, chart.output (q, r) = (chart.input (p', a')).val`),
its square `b * b` (`localLiftB (b * b) ∈ ctx.G`) has a `LocalColumn` at `(chart.input (q, 0)).val`,
and therefore by `r3_g16_equatorialB_active_split_saturated` is unconditionally **active-local on
ALL active vertices of `M`**! -/
theorem r3_g16_equatorialB_active_split_sq_active_local_of_matched_packet
    (hSliceB : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (b : Gate) (hb : localLiftB b ∈ ctx.G)
    (S : Set M) {Packet : Type} (chart : ActiveSplitPacketChart b S Packet)
    (q p' : Packet) (hAct : Active H (chart.input (q, 0)).val)
    (hMatched : ∀ r : Qubit, ∃ a' : Qubit, chart.output (q, r) = (chart.input (p', a')).val) :
    ∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn (b * b) i k U := by
  have hb2 : localLiftB (b * b) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftB_mul]
    exact ctx.hG_mul _ hb _ hb
  obtain ⟨S2, S2', hSp2, _, hDich⟩ :=
    r3_g16_equatorialB_active_split_saturated ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG
      hSliceB (b * b) hb2
  -- Show `(chart.input (q, 0)).val ∉ S2` because `(b * b)` maps `(r, input(q, 0))` ONLY to vertex `chart.output (p', 0)`!
  have hNotSplit : (chart.input (q, 0)).val ∉ S2 := by
    intro hMem
    obtain ⟨_, col, m₀, m₁, f₀, f₁, _, _, _, _, hmNe, hf₀, hf₁, _, _, _, h₀, h₁, _, _⟩ :=
      hSp2.2 (chart.input (q, 0)).val hMem
    have hNZ (z : ℂ) (hz : z * star z = 1) : z ≠ 0 := fun h => by simp [h] at hz
    have hTarget (r v : Qubit) (j : M) (hj : j ≠ chart.output (p', 0)) :
        (b * b) (v, j) (r, (chart.input (q, 0)).val) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : Qubit)]
      · rw [Finset.sum_eq_single (chart.output (q, r))]
        · obtain ⟨a', ha'⟩ := hMatched r
          rw [ha', chart.column, if_neg (fun h => hj h.2), zero_mul]
        · intro k _ hk; rw [chart.column, if_neg (fun h => hk h.2), mul_zero]
        · simp
      · intro v' _ hv'; apply Finset.sum_eq_zero; intro k _
        rw [chart.column, if_neg (fun h => hv' h.1), mul_zero]
      · simp
    have hm0 : m₀ = chart.output (p', 0) := by
      by_contra hne
      have h0 := hTarget 0 col m₀ hne
      rw [h₀, if_pos ⟨rfl, rfl⟩] at h0
      exact hNZ f₀ hf₀ h0
    have hm1 : m₁ = chart.output (p', 0) := by
      by_contra hne
      have h1 := hTarget 1 col m₁ hne
      rw [h₁, if_pos ⟨rfl, rfl⟩] at h1
      exact hNZ f₁ hf₁ h1
    exact hmNe (hm0.trans hm1.symm)
  obtain ⟨y, hy⟩ := hAct
  have hAllLocal : ∀ i j, H i j ≠ 0 → i ∉ S2 ∧ i ∉ S2' := by
    rcases hDich with hLoc | hSpl
    · exact hLoc
    · exact (hNotSplit (hSpl _ y hy).1).elim
  intro i ⟨j, hij⟩
  obtain ⟨k, U, hU, _, hCol⟩ := hSp2.1 i (hAllLocal i j hij).1
  exact ⟨k, U, hU, hCol⟩

end EquatorialBActiveSplitW3Transport

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16W3OrbitClose
