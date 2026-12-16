import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PinchTileClose3B3

/-! # Signed-Orbit Tile Closure, Positive-Weight Lemma & Reduced Pinching/Column Discharge (`V2.V.ROWS.Q.3.3B3`)

Mechanizes `ROUTE-B2-R3-3B3-SIGNED-ORBIT-TILE-CLOSURE` on arbitrary finite nonempty bus `B`,
covering BOTH faithful and singular rank-3 Eq–Eq `ω`, strictly on top of frozen Module #121
(`HeadlineShadowGQuantumB2R3PinchTileClose3B3.lean`, ZERO edits to upstream modules).

## Main Unconditional Results
1. **Codex's 3-Line Positive-Weight Lemma (BOTH Faithful & Singular Rank-3 `ω`, Arbitrary `B`):**
   - `r3_3B3_product_ray_weight_pos`: from `ctx.hSep` (`SeparableMatrix ctx.ω.matrix`) and
     `hSliceA` (`finrank (sliceSubspaceA_r3 ctx.ω.matrix) = 3`), EVERY nonzero product ray
     `x ⊗ y` has strictly positive weight `0 < (vᴴ ω v).re`, via the exact `sliceRank ≤ 2`
     contradiction (ZERO `PosDef` needed!).
   - `r3_3B3_controlled_frame_weights_pos` & `r3_3B3_T4AGen_of_rectangular_cross_responses_singular_safe`:
     discharges ALL positive-weight hypotheses of `r3_3B3_T4AGen_of_rectangular_cross_responses`
     (`Uncond.lean:2254`) unconditionally for both faithful and singular rank-3 `ω`.

2. **Unconditional Forward-Pinching Closures for `Is3B3ExteriorLockedPinchingA`:**
   - `r3_3B3_siteA_forward_pinch_of_T4A_component`: closes single-tile `T4AGen` components
     (`|c₀| ≥ 3` → pigeonhole on `Q(e, 0), Q(e, 1)` → orthogonal Bob rays → `PinchTileClose3B3.lean:530`).
   - `r3_3B3_siteA_forward_pinch_of_single_tile_component`: closes ALL single-tile `|c₀| ≥ 3`
     components (`T4AGen` + `T4BGen`).
   - `r3_3B3_siteA_forward_pinch_of_all_pairA_component`: closes ALL all-`PairFixedA` components
     (deriving `hSplit` and `hExterior` unconditionally from `FinishAll.lean:1843`, then calling
     `FinishAll.lean:2535`).
   - `r3_3B3_siteA_forward_pinch_cross_tile_zero_diagA` &
     `r3_3B3_siteA_forward_pinch_of_exterior_sameTile_and_crossTile_edges`:
     proves that any cross-tile `H`-edge kills both diagonal Alice blocks of `C_+`, and any
     simultaneous exterior same-tile `H`-edge forces `C_+ = 0`.

3. **Unconditional `3c-same` Rival Classification & Saturated Paired-B Rectangle Closure:**
   - `r3_3B3_pairFixedB_twin_or_cross_ne_zero`: proves the exact 1-line algebraic identity
     `A_twin + A_cross(0, 1) = 2 D_0 E_{0, 1} ≠ 0` (using `r3_3B3_equatorial_block_isUnit`,
     valid for BOTH faithful & singular rank-3 `ω`).
   - `r3_3B3_pairFixedB_3c_same_rival_is_pairFixedB`: unconditionally excludes ALL FOUR
     non-`PairFixedB` rival tile types (`T1` via `rank 2 ≠ rank 1`, `PairFixedA` via twin +
     `IsZNorm2` cross-`d` vanishing, `T4AGen` & `T4BGen` via twin vanishing + `L₀(0) ⊥ L₀(1)`
     rank-1 line obstruction), proving both `P₀.partner` and `P₁.partner` MUST lie in `PairFixedB`!
   - `r3_3B3_pairFixedB_3c_same_sameTile_to_T4AGen`: when `SameTileRow W P₀.partner P₁.partner`
     (the `2`-cycle case), constructs all hypotheses of `r3_3B3_pairedB_exterior_rectangle`
     (`Master.lean:2855`) and proves `Is3B3T4AGen ctx (w ++ [.siteA g]) u` unconditionally!
   - Note (Phase 0A Suite 6 discovery): when `DisjointTileRow W P₀.partner P₁.partner`
     (`2k`-cycle, `k ≥ 2`, e.g. 8-label 4-cycle `W = sB(01, 24, 53, 76)`, `g = sA(02, 13, 64, 75)`),
     `hFwd = 0` and `hAdj = 0` hold while `V = g * W` is NOT `Is3B3PairWord` (requiring
     higher-order `InSignedPacketSpan ctx` products!).

4. **Unconditional `4bB-re` Internal `T4BGen` Re-Merge Constructor (`T4B → PairFixedB`):**
   - `r3_3B3_T4BGen_siteA_internal_remerge_pairFixedB`: constructs `Is3B3PairFixedB ctx (w ++ [.siteA g]) u`
     directly from two internal split packets pairing the rows of a `T4BGen` tile with aligned
     computational/Z-normalized Alice frames (exact `4bB-re` constructor!).

5. **Strictly Reduced Master Assembly (`r3_3B3_finalClose_not_gie`):**
   - Calls `r3_3B3_pinchTile_not_gie` (`PinchTileClose3B3.lean:2216`) directly on `ctx` and `ctx.swap`,
     discharging all proved subcases and exposing ONLY the exact remaining open sub-clauses with
     100% FS1 honesty.
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinalClose3B3

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQFTExclusion hiding localLiftA_apply localLiftB_apply
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3Close HeadlineShadowGQuantumB2R3Uncond
open HeadlineShadowGQuantumB2R3Master HeadlineShadowGQuantumB2R3FinishAll
open HeadlineShadowGQuantumB2R3Finish3B3 HeadlineShadowGQuantumB2R3Finish
open HeadlineShadowGQuantumB2R3PrefixMatter3B3 HeadlineShadowGQuantumB2R3SplitProj3B3
open HeadlineShadowGQuantumB2R3PairAppend3B3 HeadlineShadowGQuantumB2R3PinchTileClose3B3

open private paired_on_row_saturation phase_neighbor_mem split_packet_targets_disjoint
  t4_row_factors_through_line t4_row_factors_through_line_swap
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinishAll
open private pair_leg_coisometries siteA_product_entry siteA_split_selected_entry
  columnBlock_eq_zero_of_entries forward_readout adjoint_readout component_incident
  finrank_of_equatorial_slice
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Master
open private unitary_column_ne_zero unitary_mul_left localCircuit_append_siteA
  localCircuit_append_siteB admitted_word_swap swap_matter_readout
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond
open private siteA_mul_fixed_B from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Close
open private localCircuit_swap_entry columnBlock_swap_eq_zero_iff pairFixedA_col_block_ne_zero
  t4AGen_row_sat_and_ne_zero phase_ne_zero'
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PinchTileClose3B3

private abbrev Bus (B : Type) := Qubit × B
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))
private abbrev PMat := CMatrix Path Path

private lemma adjoint_readout_eq {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M)) (u v : M) :
    partialTraceRight (Wᴴ * (ω ⊗ₖ Matrix.single u v (1 : ℂ)) * W) =
      ∑ t : M, (columnBlock W u t)ᴴ * ω * columnBlock W v t := by
  simpa only [Matrix.conjTranspose_conjTranspose] using adjoint_readout ω W u v

private def flipSplitPacket {B : Type} [Fintype B] [DecidableEq B] {g : SiteGate B} {m : Bus B}
    (P : R3SplitPacket g m) : R3SplitPacket g P.partner where
  partner := m
  different := P.different.symm
  color := 1 - P.color
  target := P.target
  distinct := P.distinct
  leftPhase := P.rightPhase
  rightPhase := P.leftPhase
  leftUnit := P.rightUnit
  rightUnit := P.leftUnit
  opposite := by
    simpa only [star_mul, star_star, star_neg, mul_comm] using congrArg star P.opposite
  leftColumn := P.rightColumn
  rightColumn := by
    intro a k d
    have hc : 1 - (1 - P.color) = P.color := by generalize P.color = x; fin_cases x <;> decide
    rw [hc, P.leftColumn]
  row := by
    intro d a x r
    have hc : a = 1 - P.color ↔ a ≠ P.color := by
      generalize P.color = x; fin_cases x <;> fin_cases a <;> decide
    have hr := P.row d a x r
    by_cases h : a = P.color
    · have hn : a ≠ 1 - P.color := fun he => (hc.mp he) h
      simpa only [if_pos h, if_neg hn] using hr
    · have he := hc.mpr h
      simpa only [if_neg h, if_pos he] using hr

private def castSplitPacket {B : Type} [Fintype B] [DecidableEq B] {g : SiteGate B} {m m' : Bus B}
    (h : m = m') (P : R3SplitPacket g m) : R3SplitPacket g m' where
  partner := P.partner
  different := h ▸ P.different
  color := P.color
  target := P.target
  distinct := P.distinct
  leftPhase := P.leftPhase
  rightPhase := P.rightPhase
  leftUnit := P.leftUnit
  rightUnit := P.rightUnit
  opposite := P.opposite
  leftColumn := h ▸ P.leftColumn
  rightColumn := P.rightColumn
  row := fun d a x r => by subst h; exact P.row d a x r

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Codex's 3-Line Positive-Weight Lemma (Faithful & Singular Rank-3 `ω`) -/

private def perpQubit (x : Qubit → ℂ) : Qubit → ℂ :=
  fun a => if a = 0 then -star (x 1) else star (x 0)

private lemma hermitian_mulVec_zero_eq_smul_perp (M : CMatrix Qubit Qubit)
    (hH : M.IsHermitian) (x : Qubit → ℂ) (hx : ∃ a, x a ≠ 0)
    (hZero : M.mulVec x = 0) :
    ∃ c : ℂ, M = c • Matrix.vecMulVec (perpQubit x) (star (perpQubit x)) := by
  have hRow0 : M 0 0 * x 0 + M 0 1 * x 1 = 0 := by
    have h := congrFun hZero 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hRow1 : M 1 0 * x 0 + M 1 1 * x 1 = 0 := by
    have h := congrFun hZero 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have h01 : M 1 0 = star (M 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq 1) 0).symm
  have h00 : star (M 0 0) = M 0 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq 0) 0
  have h11 : star (M 1 1) = M 1 1 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq 1) 1
  have hCol0 : M 0 0 * star (x 0) + M 1 0 * star (x 1) = 0 := by
    have h := congrArg star hRow0
    simp only [star_add, star_mul', star_zero, h00, ← h01] at h
    exact h
  have hCol1 : M 0 1 * star (x 0) + M 1 1 * star (x 1) = 0 := by
    have h := congrArg star hRow1
    simp only [star_add, star_mul', star_zero, h11, h01, star_star] at h
    exact h
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := by
      obtain ⟨a, ha⟩ := hx
      fin_cases a
      · exact (ha hx0).elim
      · exact ha
    have hM01 : M 0 1 = 0 := by
      rw [hx0, mul_zero, zero_add] at hRow0
      exact (mul_eq_zero.mp hRow0).resolve_right hx1
    have hM11 : M 1 1 = 0 := by
      rw [hx0, mul_zero, zero_add] at hRow1
      exact (mul_eq_zero.mp hRow1).resolve_right hx1
    have hM10 : M 1 0 = 0 := by rw [h01, hM01, star_zero]
    refine ⟨M 0 0 / (star (x 1) * x 1), ?_⟩
    have hsx1 : star (x 1) ≠ 0 := star_ne_zero.mpr hx1
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.vecMulVec, perpQubit, hx0, hM01, hM10, hM11]
    field_simp [hx1, hsx1]
  · refine ⟨M 1 1 / (star (x 0) * x 0), ?_⟩
    have hsx0 : star (x 0) ≠ 0 := star_ne_zero.mpr hx0
    have hM01_eq : M 0 1 = -(M 1 1 * star (x 1)) / star (x 0) := by
      field_simp [hsx0]
      linear_combination hCol1
    have hM10_eq : M 1 0 = -(M 1 1 * x 1) / x 0 := by
      field_simp [hx0]
      linear_combination hRow1
    have hM00_eq : M 0 0 = M 1 1 * (star (x 1) * x 1) / (star (x 0) * x 0) := by
      field_simp [hx0, hsx0]
      have h1 : M 0 0 * (star (x 0) * x 0) = -(M 0 1 * star (x 0)) * x 1 := by
        linear_combination star (x 0) * hRow0
      have h2 : M 0 1 * star (x 0) = -(M 1 1 * star (x 1)) := by
        linear_combination hCol1
      rw [h2] at h1
      linear_combination h1
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
        Pi.star_apply, perpQubit, Fin.isValue, ↓reduceIte, one_ne_zero, star_neg, star_star]
    · rw [hM00_eq]; field_simp [hx0, hsx0]
    · rw [hM01_eq]; field_simp [hx0, hsx0]
    · rw [hM10_eq]; field_simp [hx0, hsx0]
    · field_simp [hx0, hsx0]

private lemma sliceA_r3_kron (A B_mat O : CMatrix Qubit Qubit) :
    sliceA_r3 (A ⊗ₖ B_mat) O =
      (∑ b1 : Qubit, ∑ b2 : Qubit, B_mat b1 b2 * O b2 b1) • A := by
  ext a1 a2
  simp only [sliceA_r3, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring

private lemma sliceA_r3_add (R₁ R₂ : CMatrix Path Path) (O : CMatrix Qubit Qubit) :
    sliceA_r3 (R₁ + R₂) O = sliceA_r3 R₁ O + sliceA_r3 R₂ O := by
  ext a1 a2
  simp only [sliceA_r3, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma sliceA_r3_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → CMatrix Path Path)
    (O : CMatrix Qubit Qubit) :
    sliceA_r3 (∑ i ∈ s, f i) O = ∑ i ∈ s, sliceA_r3 (f i) O := by
  induction s using Finset.induction_on with
  | empty =>
    ext a1 a2; simp [sliceA_r3]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, sliceA_r3_add, ih]

private lemma sliceA_r3_smul_real (c : ℝ) (R : CMatrix Path Path) (O : CMatrix Qubit Qubit) :
    sliceA_r3 (c • R) O = (c : ℂ) • sliceA_r3 R O := by
  ext a1 a2
  simp only [sliceA_r3, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring

/-- **Codex's 3-Line Positive-Weight Lemma (Uniformly for BOTH Faithful & Singular Rank-3 `ω`):**
If `ctx.ω.matrix` is separable (`ctx.hSep`) and has `A`-slice rank `3` (`hSliceA`), then EVERY
nonzero product ray `x ⊗ y` has strictly positive real weight `0 < ⟨x ⊗ y | ω | x ⊗ y⟩.re`!
Proof: a product null ray forces every positive product summand `(α_i ⊗ β_i)` to vanish on
`x` (so `α_i ∝ |x⊥⟩⟨x⊥|`) or on `y` (so `β_i ∝ |y⊥⟩⟨y⊥|`). Grouping the two sides writes
`ω = |x⊥⟩⟨x⊥| ⊗ ρ_B + ρ_A ⊗ |y⊥⟩⟨y⊥|`, whose `A`-slice subspace has `finrank ≤ 2 < 3`! -/
theorem r3_3B3_product_ray_weight_pos (ctx : QuantumContext B)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (x y : Qubit → ℂ) (hx : ∃ a, x a ≠ 0) (hy : ∃ b, y b ≠ 0) :
    0 < (∑ i : Path, ∑ j : Path,
          star (x i.1 * y i.2) * ctx.ω.matrix i j * (x j.1 * y j.2)).re ∧
        (∑ i : Path, ∑ j : Path,
          star (x i.1 * y i.2) * ctx.ω.matrix i j * (x j.1 * y j.2)).im = 0 := by
  let v : Path → ℂ := fun p => x p.1 * y p.2
  have hQuadEq : (∑ i : Path, ∑ j : Path,
      star (x i.1 * y i.2) * ctx.ω.matrix i j * (x j.1 * y j.2)) =
      star v ⬝ᵥ ctx.ω.matrix.mulVec v := by
    simp only [v, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hNN := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ctx.ω.positive).2 v
  have hReNN : 0 ≤ (star v ⬝ᵥ ctx.ω.matrix.mulVec v).re := (RCLike.nonneg_iff.mp hNN).1
  have hIm0 : (star v ⬝ᵥ ctx.ω.matrix.mulVec v).im = 0 := (RCLike.nonneg_iff.mp hNN).2
  rw [hQuadEq]
  refine ⟨lt_of_le_of_ne hReNN ?_, hIm0⟩
  intro hReZero
  have hZeroC : star v ⬝ᵥ ctx.ω.matrix.mulVec v = 0 :=
    Complex.ext hReZero.symm hIm0
  obtain ⟨n, p, α, β, hp, _, hω⟩ := ctx.hSep
  -- Expand `star v ⬝ᵥ ω.mulVec v` over the separable decomposition:
  have hTermFact (k : Fin n) :
      star v ⬝ᵥ ((α k).matrix ⊗ₖ (β k).matrix).mulVec v =
        (star x ⬝ᵥ (α k).matrix.mulVec x) * (star y ⬝ᵥ (β k).matrix.mulVec y) := by
    simp only [v, dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, star_mul']
    calc
      ∑ a1 : Qubit, ∑ b1 : Qubit,
          star (x a1) * star (y b1) *
            ∑ a2 : Qubit, ∑ b2 : Qubit, (α k).matrix a1 a2 * (β k).matrix b1 b2 * (x a2 * y b2)
          = ∑ a1 : Qubit, ∑ b1 : Qubit,
              (star (x a1) * ∑ a2 : Qubit, (α k).matrix a1 a2 * x a2) *
              (star (y b1) * ∑ b2 : Qubit, (β k).matrix b1 b2 * y b2) := by
            refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun a2 _ => by ring
      _ = (∑ a1 : Qubit, star (x a1) * ∑ a2 : Qubit, (α k).matrix a1 a2 * x a2) *
          (∑ b1 : Qubit, star (y b1) * ∑ b2 : Qubit, (β k).matrix b1 b2 * y b2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a1 _ => (Finset.mul_sum _ _ _).symm
  have hSumZero :
      ∑ k : Fin n, p k * (star x ⬝ᵥ (α k).matrix.mulVec x).re *
        (star y ⬝ᵥ (β k).matrix.mulVec y).re = 0 := by
    have hExpand :
        star v ⬝ᵥ ctx.ω.matrix.mulVec v =
          ∑ k : Fin n, (p k : ℂ) * ((star x ⬝ᵥ (α k).matrix.mulVec x) *
            (star y ⬝ᵥ (β k).matrix.mulVec y)) := by
      have hLin : ∀ (s : Finset (Fin n)),
          star v ⬝ᵥ (∑ k ∈ s, p k • ((α k).matrix ⊗ₖ (β k).matrix)).mulVec v =
            ∑ k ∈ s, (p k : ℂ) * (star v ⬝ᵥ ((α k).matrix ⊗ₖ (β k).matrix).mulVec v) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [dotProduct, Matrix.mulVec]
        | @insert k s hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, Matrix.add_mulVec, dotProduct_add, ih]
          congr 1
          simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hω, hLin Finset.univ]
      refine Finset.sum_congr rfl fun k _ => by rw [hTermFact k]
    rw [hExpand] at hZeroC
    have hRe := congrArg Complex.re hZeroC
    simp only [Complex.re_sum, Complex.zero_re] at hRe
    rw [← hRe]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hA_im : (star x ⬝ᵥ (α k).matrix.mulVec x).im = 0 :=
      (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (α k).positive).2 x)).2
    have hB_im : (star y ⬝ᵥ (β k).matrix.mulVec y).im = 0 :=
      (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (β k).positive).2 y)).2
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hA_im, hB_im]; ring
  have hEachZero (k : Fin n) :
      p k = 0 ∨ star x ⬝ᵥ (α k).matrix.mulVec x = 0 ∨ star y ⬝ᵥ (β k).matrix.mulVec y = 0 := by
    have hNNk (j : Fin n) : 0 ≤ p j * (star x ⬝ᵥ (α j).matrix.mulVec x).re *
        (star y ⬝ᵥ (β j).matrix.mulVec y).re :=
      mul_nonneg (mul_nonneg (hp j)
        (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (α j).positive).2 x)).1)
        (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (β j).positive).2 y)).1
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hNNk j).mp hSumZero k (Finset.mem_univ k)
    rcases mul_eq_zero.mp h0 with h1 | hBy
    · rcases mul_eq_zero.mp h1 with hpk | hAx
      · exact Or.inl hpk
      · right; left
        exact Complex.ext hAx
          (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (α k).positive).2 x)).2
    · right; right
      exact Complex.ext hBy
        (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (β k).positive).2 y)).2
  -- Group summands into `SA` (where `α k ∝ |x⊥⟩⟨x⊥|`) and `SB` (where `p k = 0` or `β k ∝ |y⊥⟩⟨y⊥|`):
  let PA : CMatrix Qubit Qubit := Matrix.vecMulVec (perpQubit x) (star (perpQubit x))
  let PB : CMatrix Qubit Qubit := Matrix.vecMulVec (perpQubit y) (star (perpQubit y))
  let SA : Finset (Fin n) := Finset.univ.filter fun k => star x ⬝ᵥ (α k).matrix.mulVec x = 0
  let SB : Finset (Fin n) := Finset.univ.filter fun k => star x ⬝ᵥ (α k).matrix.mulVec x ≠ 0
  have hAlphaFactor (k : Fin n) (hk : k ∈ SA) : ∃ c : ℂ, (α k).matrix = c • PA := by
    have hq : star x ⬝ᵥ (α k).matrix.mulVec x = 0 := (Finset.mem_filter.mp hk).2
    have hmv : (α k).matrix.mulVec x = 0 := ((α k).positive.dotProduct_mulVec_zero_iff x).mp hq
    exact hermitian_mulVec_zero_eq_smul_perp (α k).matrix (α k).positive.isHermitian x hx hmv
  have hBetaFactor (k : Fin n) (hk : k ∈ SB) :
      ∃ d : ℂ, p k • ((α k).matrix ⊗ₖ (β k).matrix) = ((d • (α k).matrix) ⊗ₖ PB) := by
    have hne : star x ⬝ᵥ (α k).matrix.mulVec x ≠ 0 := (Finset.mem_filter.mp hk).2
    rcases hEachZero k with hpk | hAx | hBy
    · refine ⟨0, ?_⟩
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [hpk, Matrix.kroneckerMap_apply]
    · exact (hne hAx).elim
    · have hmv : (β k).matrix.mulVec y = 0 := ((β k).positive.dotProduct_mulVec_zero_iff y).mp hBy
      obtain ⟨d, hd⟩ := hermitian_mulVec_zero_eq_smul_perp (β k).matrix (β k).positive.isHermitian y hy hmv
      refine ⟨(p k : ℂ) * d, ?_⟩
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp [hd, Matrix.kroneckerMap_apply, Complex.real_smul]; ring
  choose cA hcA using fun k (hk : k ∈ SA) => hAlphaFactor k hk
  choose dB hdB using fun k (hk : k ∈ SB) => hBetaFactor k hk
  let ρA : CMatrix Qubit Qubit := ∑ k ∈ SB.attach, dB k.1 k.2 • (α k.1).matrix
  -- Every `sliceA_r3 ctx.ω.matrix O` lies in `Submodule.span ℂ {PA, ρA}`!
  have hRangeLe : sliceSubspaceA_r3 ctx.ω.matrix ≤ Submodule.span ℂ ({PA, ρA} : Set (CMatrix Qubit Qubit)) := by
    rintro _ ⟨O, rfl⟩
    change sliceA_r3 ctx.ω.matrix O ∈ _
    rw [hω]
    have hSplit :
        (∑ k : Fin n, p k • ((α k).matrix ⊗ₖ (β k).matrix)) =
          (∑ k ∈ SA, p k • ((α k).matrix ⊗ₖ (β k).matrix)) +
          (∑ k ∈ SB, p k • ((α k).matrix ⊗ₖ (β k).matrix)) := by
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k => star x ⬝ᵥ (α k).matrix.mulVec x = 0) _).symm
    rw [hSplit, sliceA_r3_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [sliceA_r3_sum]
      refine Submodule.sum_mem _ fun k hk => ?_
      rw [sliceA_r3_smul_real, hcA k hk]
      have hEqK : ((cA k hk • PA) ⊗ₖ (β k).matrix) = PA ⊗ₖ (cA k hk • (β k).matrix) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply]; ring
      rw [hEqK, sliceA_r3_kron, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have hSumB :
          ∑ k ∈ SB, p k • ((α k).matrix ⊗ₖ (β k).matrix) = ρA ⊗ₖ PB := by
        rw [← Finset.sum_attach SB]
        calc
          ∑ k ∈ SB.attach, p k.1 • ((α k.1).matrix ⊗ₖ (β k.1).matrix)
              = ∑ k ∈ SB.attach, ((dB k.1 k.2 • (α k.1).matrix) ⊗ₖ PB) :=
                Finset.sum_congr rfl fun k _ => hdB k.1 k.2
          _ = ρA ⊗ₖ PB := by
                ext ⟨a1, b1⟩ ⟨a2, b2⟩
                simp [ρA, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
      rw [hSumB, sliceA_r3_kron]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hLe2 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) ≤ 2 := by
    calc Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix)
        ≤ Module.finrank ℂ (Submodule.span ℂ ({PA, ρA} : Set (CMatrix Qubit Qubit))) :=
          Submodule.finrank_mono hRangeLe
      _ ≤ ({PA, ρA} : Finset (CMatrix Qubit Qubit)).card := by
          simpa using finrank_span_le_card ({PA, ρA} : Set (CMatrix Qubit Qubit))
      _ ≤ 2 := Finset.card_le_two
  have hEq3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3 :=
    finrank_of_equatorial_slice ctx.ω.matrix hSliceA
  omega

/-- **Unconditional Positive Weights for ANY Controlled Product Frame (Faithful & Singular `ω`):**
Supplies all weight hypotheses of `r3_3B3_T4AGen_of_rectangular_cross_responses` (`Uncond.lean:2254`)
uniformly for BOTH faithful and singular rank-3 Eq–Eq `ω`! -/
theorem r3_3B3_controlled_frame_weights_pos (ctx : QuantumContext B)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (F : Qubit → CMatrix Qubit Qubit) (hF : ∀ c, (F c)ᴴ * F c = 1 ∧ F c * (F c)ᴴ = 1) :
    ∃ weight : Path → ℝ, (∀ q, 0 < weight q) ∧ (∑ q, weight q) = 1 ∧
      ∀ q : Path, (∑ i : Path, ∑ j : Path,
        star (U i.1 q.1 * F q.1 i.2 q.2) * ctx.ω.matrix i j *
          (U j.1 q.1 * F q.1 j.2 q.2)) = (weight q : ℂ) := by
  let raw (q : Path) : ℂ := ∑ i : Path, ∑ j : Path,
    star (U i.1 q.1 * F q.1 i.2 q.2) * ctx.ω.matrix i j * (U j.1 q.1 * F q.1 j.2 q.2)
  have hRawPos (q : Path) : 0 < (raw q).re ∧ (raw q).im = 0 := by
    obtain ⟨a, ha⟩ : ∃ a, U a q.1 ≠ 0 := by
      by_contra! h; exact unitary_column_ne_zero U hU q.1 (funext h)
    obtain ⟨b, hb⟩ : ∃ b, F q.1 b q.2 ≠ 0 := by
      by_contra! h; exact unitary_column_ne_zero (F q.1) (hF q.1).1 q.2 (funext h)
    exact r3_3B3_product_ray_weight_pos ctx hSliceA (fun i => U i q.1) (fun j => F q.1 j q.2)
      ⟨a, ha⟩ ⟨b, hb⟩
  -- Build the 4×4 unitary `W_frame p q := U p.1 q.1 * F q.1 p.2 q.2` to get `∑ q, raw q = Tr(ω) = 1`:
  let Wf : CMatrix Path Path := Matrix.of fun p q => U p.1 q.1 * F q.1 p.2 q.2
  have hWfUnit : Wf * Wfᴴ = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Wf, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, star_mul']
    have hInner (c : Qubit) :
        ∑ d : Qubit, U a1 c * F c b1 d * (star (U a2 c) * star (F c b2 d)) =
          (U a1 c * star (U a2 c)) * (if b1 = b2 then 1 else 0) := by
      have hFc : ∑ d : Qubit, F c b1 d * star (F c b2 d) = if b1 = b2 then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun (hF c).2 b1) b2
      rw [← hFc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hInner]
    by_cases hb : b1 = b2
    · subst hb
      simp only [↓reduceIte, mul_one]
      have hUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
      have hUe : ∑ c : Qubit, U a1 c * star (U a2 c) = if a1 = a2 then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun hUr a1) a2
      rw [hUe]
      by_cases ha : a1 = a2 <;> simp [ha, Matrix.one_apply]
    · simp [hb]
  have hSumC : ∑ q : Path, raw q = 1 := by
    have hTr : (Wfᴴ * ctx.ω.matrix * Wf).trace = 1 := by
      rw [Matrix.trace_mul_comm (Wfᴴ * ctx.ω.matrix) Wf, ← Matrix.mul_assoc, hWfUnit,
        Matrix.one_mul, ctx.ω.trace_one]
    rw [← hTr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Wf, Matrix.of_apply, raw, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
  refine ⟨fun q => (raw q).re, fun q => (hRawPos q).1, ?_, fun q => ?_⟩
  · have hRe := congrArg Complex.re hSumC
    simpa [Complex.re_sum] using hRe
  · exact Complex.ext rfl (by rw [(hRawPos q).2, Complex.ofReal_im])

/-- **Singular-Safe Wrapper of `Uncond.lean:2254` (`r3_3B3_T4AGen_of_rectangular_cross_responses`):**
Eliminates ALL manual weight-positivity obligations for BOTH faithful and singular rank-3 `ω`! -/
theorem r3_3B3_T4AGen_of_rectangular_cross_responses_singular_safe
    (ctx : QuantumContext B)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (w : List (LocalLetter B)) (u : Bus B) (m Q : Path → Bus B)
    (hm : Function.Injective m) (hQ : Function.Injective Q) (hQu : Q (0, 0) = u)
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (F : Qubit → CMatrix Qubit Qubit) (hF : ∀ c, (F c)ᴴ * F c = 1 ∧ F c * (F c)ᴴ = 1)
    (Ξ : Path → CMatrix Path Path) (hΞ : ∀ q, Ξ q * (Ξ q)ᴴ = 1)
    (hIn : ∀ q p : Path, ∀ a b : Qubit, ∀ r : Path,
      localCircuit w ((a, b), m p) (r, Q q) = U a q.1 * F q.1 b q.2 * Ξ q p r)
    (hOut : ∀ q k, (∀ p, k ≠ m p) → ∀ a b r, localCircuit w ((a, b), k) (r, Q q) = 0)
    (hSat : ∀ p t, (∀ q, t ≠ Q q) → columnBlock (localCircuit w) (m p) t = 0)
    (hFwd : ∀ q q' : Path, q ≠ q' →
      partialTraceRight (localCircuit w * (ctx.ω.matrix ⊗ₖ Matrix.single (Q q) (Q q') 1) *
        (localCircuit w)ᴴ) = 0)
    (hAdj : ∀ p p' : Path, p ≠ p' →
      partialTraceRight ((localCircuit w)ᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single (m p) (m p') 1) *
        localCircuit w) = 0) :
    Is3B3T4AGen ctx w u := by
  obtain ⟨weight, hPos, hSum, hWeight⟩ :=
    r3_3B3_controlled_frame_weights_pos ctx hSliceA U hU F hF
  exact r3_3B3_T4AGen_of_rectangular_cross_responses ctx w u m Q hm hQ hQu U hU F hF Ξ hΞ
    hIn hOut hSat weight hPos hSum hWeight hFwd hAdj

/-! ## Section 2: Unconditional Forward-Pinching Closures for `Is3B3ExteriorLockedPinchingA` -/

/-- **Unconditional Single-Tile `T4AGen` Component Forward Pinching:**
If a `|c₀| ≥ 3` phase component is contained in a single `T4AGen` tile, pigeonhole yields
two `H`-incident columns `Q (e, 0)` and `Q (e, 1)` with orthogonal Bob rays `VB e (:, 0) ⊥ VB e (:, 1)`,
forcing `C_+ = 0` globally via `PinchTileClose3B3.lean:530`. -/
theorem r3_3B3_siteA_forward_pinch_of_T4A_component (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (m Q : Path → Bus B) (hm : Function.Injective m)
    (UA : CMatrix Qubit Qubit) (VB : Qubit → CMatrix Qubit Qubit)
    (hVB : ∀ a, (VB a)ᴴ * VB a = 1 ∧ VB a * (VB a)ᴴ = 1)
    (Ψ : CMatrix Path Path) (φ : Path → Path → ℂ)
    (hIn : ∀ q p : Path, ∀ a b : Qubit, ∀ r : Path,
      localCircuit w ((a, b), m p) (r, Q q) = UA a q.1 * VB q.1 b q.2 * φ q p * Ψ p r)
    (hOut : ∀ (q : Path) (k : Bus B), (∀ p, k ≠ m p) → ∀ a b r,
      localCircuit w ((a, b), k) (r, Q q) = 0)
    (hCover : ∀ t ∈ compSet H hH c₀, ∃ q : Path, t = Q q) :
    let V := localLiftA g * localCircuit w
    ∀ i j : Bus B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  -- Pigeonhole on `{Q (0, 0), Q (0, 1), Q (1, 0), Q (1, 1)}` with `|c₀| ≥ 3`:
  -- some `e : Qubit` has BOTH `Q (e, 0) ∈ c₀` and `Q (e, 1) ∈ c₀`!
  have hPair : ∃ e : Qubit, Q (e, 0) ∈ compSet H hH c₀ ∧ Q (e, 1) ∈ compSet H hH c₀ := by
    by_contra! hNone
    have hSub : compSet H hH c₀ ⊆
        ({Q (0, 0), Q (0, 1), Q (1, 0), Q (1, 1)} : Finset (Bus B)) := by
      intro t ht
      obtain ⟨⟨e, f⟩, rfl⟩ := hCover t ht
      fin_cases e <;> fin_cases f <;> simp
    have hCardLe2 : (compSet H hH c₀).card ≤ 2 := by
      have h0 : ¬ (Q (0, 0) ∈ compSet H hH c₀ ∧ Q (0, 1) ∈ compSet H hH c₀) := fun h => hNone 0 h.1 h.2
      have h1 : ¬ (Q (1, 0) ∈ compSet H hH c₀ ∧ Q (1, 1) ∈ compSet H hH c₀) := fun h => hNone 1 h.1 h.2
      by_cases h00 : Q (0, 0) ∈ compSet H hH c₀ <;>
        by_cases h10 : Q (1, 0) ∈ compSet H hH c₀
      · have h01 : Q (0, 1) ∉ compSet H hH c₀ := fun h => h0 ⟨h00, h⟩
        have h11 : Q (1, 1) ∉ compSet H hH c₀ := fun h => h1 ⟨h10, h⟩
        have hS2 : compSet H hH c₀ ⊆ ({Q (0, 0), Q (1, 0)} : Finset (Bus B)) := by
          intro t ht
          have ht4 := hSub ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht4 ⊢
          rcases ht4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (h01 ht).elim
          · exact Or.inr rfl
          · exact (h11 ht).elim
        exact (Finset.card_le_card hS2).trans Finset.card_le_two
      · have h01 : Q (0, 1) ∉ compSet H hH c₀ := fun h => h0 ⟨h00, h⟩
        have hS2 : compSet H hH c₀ ⊆ ({Q (0, 0), Q (1, 1)} : Finset (Bus B)) := by
          intro t ht
          have ht4 := hSub ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht4 ⊢
          rcases ht4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (h01 ht).elim
          · exact (h10 ht).elim
          · exact Or.inr rfl
        exact (Finset.card_le_card hS2).trans Finset.card_le_two
      · have h11 : Q (1, 1) ∉ compSet H hH c₀ := fun h => h1 ⟨h10, h⟩
        have hS2 : compSet H hH c₀ ⊆ ({Q (0, 1), Q (1, 0)} : Finset (Bus B)) := by
          intro t ht
          have ht4 := hSub ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht4 ⊢
          rcases ht4 with rfl | rfl | rfl | rfl
          · exact (h00 ht).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (h11 ht).elim
        exact (Finset.card_le_card hS2).trans Finset.card_le_two
      · have hS2 : compSet H hH c₀ ⊆ ({Q (0, 1), Q (1, 1)} : Finset (Bus B)) := by
          intro t ht
          have ht4 := hSub ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht4 ⊢
          rcases ht4 with rfl | rfl | rfl | rfl
          · exact (h00 ht).elim
          · exact Or.inl rfl
          · exact (h10 ht).elim
          · exact Or.inr rfl
        exact (Finset.card_le_card hS2).trans Finset.card_le_two
    omega
  obtain ⟨e, h0, h1⟩ := hPair
  obtain ⟨v₀, hv₀⟩ := component_incident H hH c₀ (by omega) _ h0
  obtain ⟨v₁, hv₁⟩ := component_incident H hH c₀ (by omega) _ h1
  let W := localCircuit w
  let V := localLiftA g * W
  have hVG : V ∈ ctx.G := ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)
  have hFix (f : Qubit) : ∃ K : Bus B → Matrix Qubit Path ℂ,
      ∀ a b k p, V ((a, b), k) (p, Q (e, f)) = K k a p * VB e b f := by
    let L (k : Bus B) : Matrix Qubit Path ℂ := Matrix.of fun a r =>
      ∑ p : Path, if k = m p then UA a e * φ (e, f) p * Ψ p r else 0
    apply siteA_mul_fixed_B g W (Q (e, f)) (fun b => VB e b f) L
    intro a b k r
    by_cases hk : ∃ p, k = m p
    · obtain ⟨p, rfl⟩ := hk
      rw [show W ((a, b), m p) (r, Q (e, f)) = UA a e * VB e b f * φ (e, f) p * Ψ p r from
        hIn (e, f) p a b r]
      change _ = (∑ q : Path, if m p = m q then UA a e * φ (e, f) q * Ψ q r else 0) * VB e b f
      rw [Finset.sum_eq_single p]
      · simp; ring
      · intro q _ hqp; simp [Ne.symm hqp, hm.eq_iff]
      · simp
    · push_neg at hk
      rw [show W ((a, b), k) (r, Q (e, f)) = 0 from hOut (e, f) k hk a b r]
      simp [L, hk]
  obtain ⟨K₀, hK₀⟩ := hFix 0
  obtain ⟨K₁, hK₁⟩ := hFix 1
  have hN (f : Qubit) : ∑ b : Qubit, VB e b f * star (VB e b f) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using
      congrFun (congrFun (hVB e).1 f) f
  have hDet : VB e 0 0 * VB e 1 1 - VB e 1 0 * VB e 0 1 ≠ 0 := by
    have h1' : ((VB e)ᴴ * VB e).det = 1 := by rw [(hVB e).1, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_conjTranspose] at h1'
    have hne : (VB e).det ≠ 0 := fun hz => by rw [hz, mul_zero] at h1'; exact zero_ne_one h1'
    rw [Matrix.det_fin_two] at hne
    intro hz; apply hne; linear_combination hz
  exact r3_3B3_siteA_forward_pinch_of_noncollinear_fixedB_rays ctx H hH hDiag hNe hKern V hVG
    (Q (e, 0)) (Q (e, 1)) v₀ v₁ hv₀ hv₁ (fun b => VB e b 0) (fun b => VB e b 1)
    (hN 0) (hN 1) hDet K₀ K₁ hK₀ hK₁

/-- Two columns `u, v` lie in the same old tile of `W` (`SameTileCol W u v`). -/
def SameTileCol (W : Gate B) (u v : Bus B) : Prop :=
  ∀ k, columnBlock W k u = 0 ↔ columnBlock W k v = 0

/-- Two columns `u, v` lie in disjoint old tiles of `W` (`DisjointTileCol W u v`). -/
def DisjointTileCol (W : Gate B) (u v : Bus B) : Prop :=
  ∀ k, columnBlock W k u = 0 ∨ columnBlock W k v = 0

/-- Universal column-support dichotomy for `Is3B3PairWord`: any two columns either share
identical row support (same tile) or have disjoint row supports (disjoint tiles). -/
theorem r3_3B3_pairWord_col_supp_dichotomy (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w) (u v : Bus B) :
    SameTileCol (localCircuit w) u v ∨ DisjointTileCol (localCircuit w) u v := by
  let W := localCircuit w
  by_cases hShare : ∃ k, columnBlock W k u ≠ 0 ∧ columnBlock W k v ≠ 0
  · left
    obtain ⟨k₀, hu₀, hv₀⟩ := hShare
    intro k
    have hDich := r3_3B3_pairWord_row_supp_dichotomy ctx w hMem hPair k k₀
    rcases hDich with hSame | hDisj
    · constructor <;> intro hz
      · exact (hSame v).mpr (by exfalso; exact hu₀ ((hSame u).mp hz))
      · exact (hSame u).mpr (by exfalso; exact hv₀ ((hSame v).mp hz))
    · constructor <;> intro _
      · exact (hDisj v).resolve_right hv₀
      · exact (hDisj u).resolve_right hu₀
  · right
    push_neg at hShare
    intro k
    by_cases hu : columnBlock W k u = 0
    · exact Or.inl hu
    · exact Or.inr (hShare k hu)

/-- **Unconditional Single-Tile Forward Pinching (`T1`-free, `|c₀| ≥ 3`):**
Whenever ALL vertices of `c₀` (`|c₀| ≥ 3`) lie in the SAME old tile of `W` (`∀ u v ∈ c₀, SameTileCol W u v`),
`C_+ = 0` holds unconditionally! -/
theorem r3_3B3_siteA_forward_pinch_of_single_tile_component (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hSingle : ∀ u ∈ compSet H hH c₀, ∀ v ∈ compSet H hH c₀, SameTileCol (localCircuit w) u v) :
    let V := localLiftA g * localCircuit w
    ∀ i j : Bus B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  let W := localCircuit w
  have hWr : W * Wᴴ = 1 := (ctx.hG_unit _ (localCircuit_mem_G_of_3B3 ctx w hMem)).2
  have hWr' : localCircuit (w.map LocalLetter.swap) * (localCircuit (w.map LocalLetter.swap))ᴴ = 1 :=
    (ctx.swap.hG_unit _ (localCircuit_mem_G_of_3B3 ctx.swap _ (admitted_word_swap ctx w hMem))).2
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < (compSet H hH c₀).card)
  rcases hPair u₀ with hT1 | hPA | hPB | hT4A | hT4B
  · -- `T1` has only 1 column, impossible for `|c₀| ≥ 3`!
    exfalso
    obtain ⟨k, U, hUl, hUr, _, hCol⟩ := hT1
    have hNZ0 : columnBlock W k u₀ ≠ 0 := by
      intro hz
      obtain ⟨p, hp⟩ : ∃ p, U p (0, 0) ≠ 0 := by
        by_contra! h
        have h1 := congrFun (congrFun hUl (0, 0)) (0, 0)
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
      have he := congrFun (congrFun hz p) (0, 0)
      change localCircuit w (p, k) ((0, 0), u₀) = 0 at he
      rw [hCol, if_pos rfl] at he
      exact hp he
    have hSub : compSet H hH c₀ ⊆ ({u₀} : Finset (Bus B)) := by
      intro v hv
      rw [Finset.mem_singleton]
      by_contra hne
      have hvNZ : columnBlock W k v ≠ 0 := mt (hSingle u₀ hu₀ v hv k).mpr hNZ0
      apply hvNZ
      apply columnBlock_eq_zero_of_entries
      intro p r
      -- Since row `k` is saturated by column `u₀` (`hUr`), `W (p, k) (r, v) = 0`!
      have hRow1 := congrFun (congrFun hWr (p, k)) (p, k)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hRow1
      have hRe := congrArg Complex.re hRow1
      rw [Fintype.sum_prod_type, Finset.sum_comm] at hRe
      have hSumU : ∑ r' : Path, (W (p, k) (r', u₀) * star (W (p, k) (r', u₀))).re = 1 := by
        have h1 := congrFun (congrFun hUr p) p
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
        have h1r := congrArg Complex.re h1
        simpa [Complex.re_sum, W, hCol] using h1r
      have hNN : ∀ t : Bus B, ∀ r' : Path, 0 ≤ (W (p, k) (r', t) * star (W (p, k) (r', t))).re :=
        fun t r' => by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
      have hFull : ∑ t : Bus B, ∑ r' : Path, (W (p, k) (r', t) * star (W (p, k) (r', t))).re = 1 := by
        simpa [Complex.re_sum] using hRe
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀), hSumU] at hFull
      have hErase0 : ∑ t ∈ Finset.univ.erase u₀, ∑ r' : Path,
          (W (p, k) (r', t) * star (W (p, k) (r', t))).re = 0 := by linarith
      have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => Finset.sum_nonneg fun r' _ => hNN t r').mp
        hErase0 v (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hNN v r').mp hv0 r (Finset.mem_univ r)
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hr0
      exact hr0
    have hLe : (compSet H hH c₀).card ≤ 1 := (Finset.card_le_card hSub).trans (by simp)
    omega
  · -- `PairFixedA` has only 2 columns `{u₀, v}`, impossible for `|c₀| ≥ 3`!
    exfalso
    obtain ⟨m₀, m₁, v, U, J, L₀, L₁, hm, hvu, hU, hJ, hComp, _, hu, hv⟩ := hPA
    obtain ⟨hL₀, _, _, _⟩ := pair_leg_coisometries L₀ L₁ hComp
    have hNZ := (pairFixedA_col_block_ne_zero ctx w u₀ m₀ m₁ v U J L₀ L₁ hm hU hComp hu).1
    have hSat0 := paired_on_row_saturation w hWr m₀ u₀ v hvu U J L₀ hU hJ hL₀
      (fun a b p => by simp [hu]) (fun a b p => by simp [hv])
    have hSub : compSet H hH c₀ ⊆ ({u₀, v} : Finset (Bus B)) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra! hne
      have htNZ : columnBlock W m₀ t ≠ 0 := mt (hSingle u₀ hu₀ t ht m₀).mpr hNZ
      exact htNZ (hSat0 t hne.1 hne.2)
    have hLe := (Finset.card_le_card hSub).trans Finset.card_le_two
    omega
  · -- `PairFixedB` has only 2 columns `{u₀, v}`, impossible for `|c₀| ≥ 3`!
    exfalso
    obtain ⟨m₀, m₁, v, U, J, L₀, L₁, hm, hvu, hU, hJ, hComp, _, hu, hv⟩ := hPB
    obtain ⟨hL₀, _, _, _⟩ := pair_leg_coisometries L₀ L₁ hComp
    have hNZ' := (pairFixedA_col_block_ne_zero ctx.swap (w.map LocalLetter.swap) u₀ m₀ m₁ v U J L₀ L₁ hm hU hComp hu).1
    have hNZ : columnBlock W m₀ u₀ ≠ 0 := mt (columnBlock_swap_eq_zero_iff w m₀ u₀).mpr hNZ'
    have hSat0 := paired_on_row_saturation (w.map LocalLetter.swap) hWr' m₀ u₀ v hvu U J L₀ hU hJ hL₀
      (fun a b p => by simp [hu]) (fun a b p => by simp [hv])
    have hSub : compSet H hH c₀ ⊆ ({u₀, v} : Finset (Bus B)) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra! hne
      have htNZ : columnBlock W m₀ t ≠ 0 := mt (hSingle u₀ hu₀ t ht m₀).mpr hNZ
      exact htNZ ((columnBlock_swap_eq_zero_iff w m₀ t).mp (hSat0 t hne.1 hne.2))
    have hLe := (Finset.card_le_card hSub).trans Finset.card_le_two
    omega
  · -- `T4AGen`: call `r3_3B3_siteA_forward_pinch_of_T4A_component`!
    obtain ⟨m, Q, UA, VB, Ψ, φ, hm, hQ, hQu, hUAl, hUAr, hVB, _, hΨr, hφ, _, _, hIn, hOut⟩ := hT4A
    have hNZ0 : columnBlock W (m (0, 0)) u₀ ≠ 0 := by
      intro hz
      obtain ⟨a0, ha0⟩ : ∃ a, UA a 0 ≠ 0 := by
        by_contra! h; exact unitary_column_ne_zero UA hUAl 0 (funext h)
      obtain ⟨b0, hb0⟩ : ∃ b, VB 0 b 0 ≠ 0 := by
        by_contra! h; exact unitary_column_ne_zero (VB 0) (hVB 0).1 0 (funext h)
      obtain ⟨r0, hr0⟩ : ∃ r, Ψ (0, 0) r ≠ 0 := by
        by_contra! h
        have h1 := congrFun (congrFun hΨr (0, 0)) (0, 0)
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
      have hφne : φ (0, 0) (0, 0) ≠ 0 := phase_ne_zero' (hφ (0, 0) (0, 0))
      have he := congrFun (congrFun hz (a0, b0)) r0
      change localCircuit w ((a0, b0), m (0, 0)) (r0, u₀) = 0 at he
      rw [← hQu, hIn] at he
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hb0) hφne) hr0 he
    have hCoverQ : ∀ t ∈ compSet H hH c₀, ∃ q : Path, t = Q q := by
      intro t ht
      by_contra! hne
      have htNZ : columnBlock W (m (0, 0)) t ≠ 0 := mt (hSingle u₀ hu₀ t ht (m (0, 0))).mpr hNZ0
      apply htNZ
      apply columnBlock_eq_zero_of_entries
      rintro ⟨a, b⟩ r
      have hRow1 := congrFun (congrFun hWr ((a, b), m (0, 0))) ((a, b), m (0, 0))
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hRow1
      have hSumQ : ∑ q : Path, ∑ r' : Path,
          W ((a, b), m (0, 0)) (r', Q q) * star (W ((a, b), m (0, 0)) (r', Q q)) = 1 := by
        have hInner (q : Path) :
            ∑ r' : Path, W ((a, b), m (0, 0)) (r', Q q) * star (W ((a, b), m (0, 0)) (r', Q q)) =
              (UA a q.1 * star (UA a q.1)) * (VB q.1 b q.2 * star (VB q.1 b q.2)) := by
          have hΨ1 : ∑ r' : Path, Ψ (0, 0) r' * star (Ψ (0, 0) r') = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hΨr (0, 0)) (0, 0)
          calc
            _ = (UA a q.1 * star (UA a q.1)) * (VB q.1 b q.2 * star (VB q.1 b q.2)) *
                  (φ q (0, 0) * star (φ q (0, 0))) * ∑ r' : Path, Ψ (0, 0) r' * star (Ψ (0, 0) r') := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => by simp only [W, hIn, star_mul']; ring
            _ = _ := by rw [hφ q (0, 0), hΨ1, mul_one, mul_one]
        simp_rw [hInner, Fintype.sum_prod_type]
        have hBsum (e : Qubit) : ∑ f : Qubit, VB e b f * star (VB e b f) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hVB e).2 b) b
        have hAsum : ∑ e : Qubit, UA a e * star (UA a e) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUAr a) a
        simp_rw [← Finset.mul_sum, hBsum, mul_one]; exact hAsum
      have hRe := congrArg Complex.re hRow1
      rw [Fintype.sum_prod_type, Finset.sum_comm] at hRe
      have hReFull : ∑ y : Bus B, ∑ r' : Path,
          (W ((a, b), m (0, 0)) (r', y) * star (W ((a, b), m (0, 0)) (r', y))).re = 1 := by
        simpa [Complex.re_sum] using hRe
      have hReQ : ∑ y ∈ Finset.univ.image Q, ∑ r' : Path,
          (W ((a, b), m (0, 0)) (r', y) * star (W ((a, b), m (0, 0)) (r', y))).re = 1 := by
        rw [Finset.sum_image (fun _ _ _ _ he => hQ he)]
        simpa [Complex.re_sum] using congrArg Complex.re hSumQ
      have hSplit :
          (∑ y : Bus B, ∑ r' : Path, (W ((a, b), m (0, 0)) (r', y) * star (W ((a, b), m (0, 0)) (r', y))).re) =
          (∑ y ∈ Finset.univ.image Q, ∑ r' : Path, (W ((a, b), m (0, 0)) (r', y) * star (W ((a, b), m (0, 0)) (r', y))).re) +
          (∑ y ∈ Finset.univ \ Finset.univ.image Q, ∑ r' : Path, (W ((a, b), m (0, 0)) (r', y) * star (W ((a, b), m (0, 0)) (r', y))).re) := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image Q))]
      have hRest0 : ∑ y ∈ Finset.univ \ Finset.univ.image Q, ∑ r' : Path,
          (W ((a, b), m (0, 0)) (r', y) * star (W ((a, b), m (0, 0)) (r', y))).re = 0 := by linarith
      have hNN : ∀ y : Bus B, ∀ r' : Path,
          0 ≤ (W ((a, b), m (0, 0)) (r', y) * star (W ((a, b), m (0, 0)) (r', y))).re := fun y r' => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
      have htMem : t ∈ Finset.univ \ Finset.univ.image Q := by
        rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ t, fun hm' => ?_⟩
        obtain ⟨q, _, hqt⟩ := Finset.mem_image.mp hm'; exact hne q hqt.symm
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Finset.sum_nonneg fun r' _ => hNN y r').mp hRest0 t htMem
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hNN t r').mp ht0 r (Finset.mem_univ r)
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hr0
      exact hr0
    exact r3_3B3_siteA_forward_pinch_of_T4A_component ctx H hH hDiag hNe hKern c₀ hCard
      w hMem g hg m Q hm UA VB hVB Ψ φ hIn hOut hCoverQ
  · -- `T4BGen`: call `r3_3B3_siteA_forward_pinch_of_T4B_component` (`FinishAll.lean:1092`)!
    obtain ⟨m, Q, UB, VA, Ψ, φ, hm, hQ, hQu, hUBl, hUBr, hVA, _, hΨr, hφ, _, _, hIn, hOut⟩ := hT4B
    let W' := localCircuit (w.map LocalLetter.swap)
    have hNZ0' : columnBlock W' (m (0, 0)) u₀ ≠ 0 := by
      intro hz
      obtain ⟨b0, hb0⟩ : ∃ b, UB b 0 ≠ 0 := by
        by_contra! h; exact unitary_column_ne_zero UB hUBl 0 (funext h)
      obtain ⟨a0, ha0⟩ : ∃ a, VA 0 a 0 ≠ 0 := by
        by_contra! h; exact unitary_column_ne_zero (VA 0) (hVA 0).1 0 (funext h)
      obtain ⟨r0, hr0⟩ : ∃ r, Ψ (0, 0) r ≠ 0 := by
        by_contra! h
        have h1 := congrFun (congrFun hΨr (0, 0)) (0, 0)
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
      have hφne : φ (0, 0) (0, 0) ≠ 0 := phase_ne_zero' (hφ (0, 0) (0, 0))
      have he := congrFun (congrFun hz (b0, a0)) r0
      change localCircuit (w.map LocalLetter.swap) ((b0, a0), m (0, 0)) (r0, u₀) = 0 at he
      rw [← hQu, hIn] at he
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 ha0) hφne) hr0 he
    have hNZ0 : columnBlock W (m (0, 0)) u₀ ≠ 0 :=
      mt (columnBlock_swap_eq_zero_iff w (m (0, 0)) u₀).mpr hNZ0'
    have hCoverQ : ∀ t ∈ compSet H hH c₀, ∃ q : Path, t = Q q := by
      intro t ht
      by_contra! hne
      have htNZ' : columnBlock W' (m (0, 0)) t ≠ 0 :=
        mt (columnBlock_swap_eq_zero_iff w (m (0, 0)) t).mp (mt (hSingle u₀ hu₀ t ht (m (0, 0))).mpr hNZ0)
      apply htNZ'
      apply columnBlock_eq_zero_of_entries
      rintro ⟨b, a⟩ r
      have hRow1 := congrFun (congrFun hWr' ((b, a), m (0, 0))) ((b, a), m (0, 0))
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hRow1
      have hSumQ : ∑ q : Path, ∑ r' : Path,
          W' ((b, a), m (0, 0)) (r', Q q) * star (W' ((b, a), m (0, 0)) (r', Q q)) = 1 := by
        have hInner (q : Path) :
            ∑ r' : Path, W' ((b, a), m (0, 0)) (r', Q q) * star (W' ((b, a), m (0, 0)) (r', Q q)) =
              (UB b q.1 * star (UB b q.1)) * (VA q.1 a q.2 * star (VA q.1 a q.2)) := by
          have hΨ1 : ∑ r' : Path, Ψ (0, 0) r' * star (Ψ (0, 0) r') = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hΨr (0, 0)) (0, 0)
          calc
            _ = (UB b q.1 * star (UB b q.1)) * (VA q.1 a q.2 * star (VA q.1 a q.2)) *
                  (φ q (0, 0) * star (φ q (0, 0))) * ∑ r' : Path, Ψ (0, 0) r' * star (Ψ (0, 0) r') := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => by simp only [W', hIn, star_mul']; ring
            _ = _ := by rw [hφ q (0, 0), hΨ1, mul_one, mul_one]
        simp_rw [hInner, Fintype.sum_prod_type]
        have hAsum (e : Qubit) : ∑ f : Qubit, VA e a f * star (VA e a f) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hVA e).2 a) a
        have hBsum : ∑ e : Qubit, UB b e * star (UB b e) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUBr b) b
        simp_rw [← Finset.mul_sum, hAsum, mul_one]; exact hBsum
      have hRe := congrArg Complex.re hRow1
      rw [Fintype.sum_prod_type, Finset.sum_comm] at hRe
      have hReFull : ∑ y : Bus B, ∑ r' : Path,
          (W' ((b, a), m (0, 0)) (r', y) * star (W' ((b, a), m (0, 0)) (r', y))).re = 1 := by
        simpa [Complex.re_sum] using hRe
      have hReQ : ∑ y ∈ Finset.univ.image Q, ∑ r' : Path,
          (W' ((b, a), m (0, 0)) (r', y) * star (W' ((b, a), m (0, 0)) (r', y))).re = 1 := by
        rw [Finset.sum_image (fun _ _ _ _ he => hQ he)]
        simpa [Complex.re_sum] using congrArg Complex.re hSumQ
      have hSplit :
          (∑ y : Bus B, ∑ r' : Path, (W' ((b, a), m (0, 0)) (r', y) * star (W' ((b, a), m (0, 0)) (r', y))).re) =
          (∑ y ∈ Finset.univ.image Q, ∑ r' : Path, (W' ((b, a), m (0, 0)) (r', y) * star (W' ((b, a), m (0, 0)) (r', y))).re) +
          (∑ y ∈ Finset.univ \ Finset.univ.image Q, ∑ r' : Path, (W' ((b, a), m (0, 0)) (r', y) * star (W' ((b, a), m (0, 0)) (r', y))).re) := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image Q))]
      have hRest0 : ∑ y ∈ Finset.univ \ Finset.univ.image Q, ∑ r' : Path,
          (W' ((b, a), m (0, 0)) (r', y) * star (W' ((b, a), m (0, 0)) (r', y))).re = 0 := by linarith
      have hNN : ∀ y : Bus B, ∀ r' : Path,
          0 ≤ (W' ((b, a), m (0, 0)) (r', y) * star (W' ((b, a), m (0, 0)) (r', y))).re := fun y r' => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
      have htMem : t ∈ Finset.univ \ Finset.univ.image Q := by
        rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ t, fun hm' => ?_⟩
        obtain ⟨q, _, hqt⟩ := Finset.mem_image.mp hm'; exact hne q hqt.symm
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Finset.sum_nonneg fun r' _ => hNN y r').mp hRest0 t htMem
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hNN t r').mp ht0 r (Finset.mem_univ r)
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hr0
      exact hr0
    exact r3_3B3_siteA_forward_pinch_of_T4B_component ctx H hH hDiag hNe hKern c₀ hCard
      w hMem g hg m Q hm hQ hCoverQ UB hUBl VA Ψ φ hIn hOut

/-- **Unconditional All-`PairFixedA` Component Forward Pinching:**
If EVERY vertex of `c₀` (`|c₀| ≥ 3`) is `PairFixedA`, then `C_+ = 0` holds unconditionally
(automatically deriving `hSplit` and `hExterior` from `r3_3B3_siteA_forward_pinch_of_crossing_edge`,
then calling `r3_3B3_siteA_forward_pinch_of_pairedA_phase_component`, `FinishAll.lean:2535`). -/
theorem r3_3B3_siteA_forward_pinch_of_all_pairA_component (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0, b) (0, b') = ctx.ω.matrix (1, b) (1, b'))
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (hAllA : ∀ u ∈ compSet H hH c₀, Is3B3PairFixedA ctx w u)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S) :
    let V := localLiftA g * localCircuit w
    ∀ i j : Bus B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  let W := localCircuit w
  let V := localLiftA g * W
  have hW := localCircuit_mem_G_of_3B3 ctx w hMem
  have hWr : W * Wᴴ = 1 := (ctx.hG_unit _ hW).2
  have hV := ctx.hG_mul _ hg _ hW
  have hGr : g * gᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  by_cases hPinch : ∀ i j : Bus B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0
  · exact hPinch
  · -- Derive `hSplit` and `hExterior` for EVERY `u ∈ c₀` (since each `PairFixedA` tile has only 2 cols,
    -- connectedness of `|c₀| ≥ 3` forces an `H`-edge leaving `{u, v}`, which needs BOTH rows `m₀, m₁`
    -- to be exteriorly split into `S`!).
    have hTileProps (u : Bus B) (hu : u ∈ compSet H hH c₀) :
        (∀ k, columnBlock W k u ≠ 0 → k ∈ S) ∧
        (∀ m j, m ≠ j → (∃ k a a' d d', g (a, k) (d, m) ≠ 0 ∧ g (a', k) (d', j) ≠ 0) →
          columnBlock W m u = 0 ∨ columnBlock W j u = 0) := by
      obtain ⟨m₀, m₁, v, U, J, L₀, L₁, hm, hvu, hU, hJ, hComp, _, huW, hvW⟩ := hAllA u hu
      obtain ⟨hL₀, hL₁, _, _⟩ := pair_leg_coisometries L₀ L₁ hComp
      have hNZ := pairFixedA_col_block_ne_zero ctx w u m₀ m₁ v U J L₀ L₁ hm hU hComp huW
      have hOnly (k : Bus B) (hk : columnBlock W k u ≠ 0) : k = m₀ ∨ k = m₁ := by
        by_contra! hne
        exact hk (columnBlock_eq_zero_of_entries fun ⟨a, b⟩ p => by simp [W, huW, hne.1, hne.2])
      -- Since `|c₀| ≥ 3`, there is a vertex `t ∈ c₀` outside `{u, v}`, and along a path from `u` to `t`
      -- there is an `H`-edge from `{u, v}` to some `z ∈ c₀ \ {u, v}`!
      have hExit : ∃ x ∈ ({u, v} : Finset (Bus B)), ∃ z ∈ compSet H hH c₀,
          z ≠ u ∧ z ≠ v ∧ H z x ≠ 0 := by
        have hNotSub : ¬ (compSet H hH c₀ ⊆ ({u, v} : Finset (Bus B))) := fun hSub => by
          have := (Finset.card_le_card hSub).trans Finset.card_le_two; omega
        rw [Finset.not_subset] at hNotSub
        obtain ⟨t, ht, htNot⟩ := hNotSub
        have hr := (compOf_eq_iff H hH u t).mp
          ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp ht).2.symm)
        have hStep : ∀ y, graphReach H u y → y ∈ compSet H hH c₀ → y ∉ ({u, v} : Finset (Bus B)) →
            ∃ x ∈ ({u, v} : Finset (Bus B)), ∃ z ∈ compSet H hH c₀, z ≠ u ∧ z ≠ v ∧ H z x ≠ 0 := by
          intro y hry
          induction hry with
          | refl => intro _ hno; exact (hno (by simp)).elim
          | @tail a b hpre hadj ih =>
            intro hb hnotb
            have ha : a ∈ compSet H hH c₀ := by
              rw [compSet, Finset.mem_filter]
              exact ⟨Finset.mem_univ a,
                ((compOf_eq_iff H hH u a).mpr hpre).symm.trans (Finset.mem_filter.mp hu).2⟩
            by_cases haIn : a ∈ ({u, v} : Finset (Bus B))
            · have hne' : b ≠ u ∧ b ≠ v := by simpa [Finset.mem_insert, Finset.mem_singleton] using hnotb
              exact ⟨a, haIn, b, hb, hne'.1, hne'.2, (graphAdj_symm H hH hadj).2⟩
            · exact ih ha haIn
        exact hStep t hr ht htNot
      obtain ⟨x, hxIn, z, _, hzu, hzv, hHzx⟩ := hExit
      have hxz : x ≠ z := fun h => hHzx (by simpa [h] using hDiag z)
      -- Every row `m` of `x` is in `{m₀, m₁}`, and `z` has ZERO support on `{m₀, m₁}`!
      have hSat0 := paired_on_row_saturation w hWr m₀ u v hvu U J L₀ hU hJ hL₀
        (fun a b p => by simp [huW]) (fun a b p => by simp [hvW]) z hzu hzv
      have hSat1 := paired_on_row_saturation w hWr m₁ u v hvu U (-J) L₁ hU (by simp [hJ]) hL₁
        (fun a b p => by simp [huW, hm.symm])
        (fun a b p => by simp [hvW, hm.symm, Matrix.neg_mul, Matrix.neg_apply]) z hzu hzv
      have hXOnly (m : Bus B) (hmNZ : columnBlock W m x ≠ 0) : m = m₀ ∨ m = m₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxIn
        rcases hxIn with rfl | rfl
        · exact hOnly m hmNZ
        · by_contra! hne
          exact hmNZ (columnBlock_eq_zero_of_entries fun ⟨a, b⟩ p => by simp [W, hvW, hne.1, hne.2])
      -- Helper: if ANY row `r ∈ {m₀, m₁}` either has `r ∉ S` or `P.partner ∈ {m₀, m₁}`, then the OTHER
      -- row `r'` (at most 1!) gives at most ONE color crossing on `x — z`, triggering `FinishAll.lean:1843`!
      have hNoSingleColor (r_bad r_ok : Bus B) (hPairSet : ∀ m, (m = m₀ ∨ m = m₁) → m = r_bad ∨ m = r_ok)
          (hBad : ∀ k l a a' d d', columnBlock W l z ≠ 0 → g (a, k) (d, r_bad) ≠ 0 →
            g (a', k) (d', l) ≠ 0 → False) : False := by
        -- Only `r_ok` can cross with `z`; if `r_ok ∉ S`, zero crossing; if `r_ok ∈ S`, single color `P.color`!
        by_cases hOkS : r_ok ∈ S
        · obtain ⟨P⟩ := r3_splitPacket g hGr S hS r_ok hOkS
          apply hPinch
          apply r3_3B3_siteA_forward_pinch_of_crossing_edge ctx H hH hDiag hNe hKern W hW g hg x z hxz hHzx P.color
          intro k m l a a' d d' hmX hlZ hgM hgL
          rcases hPairSet m (hXOnly m hmX) with hmr | hmr
          · subst hmr; exact (hBad k l a a' d d' hlZ hgM hgL).elim
          · subst hmr
            have hlm : l ≠ m := by
              intro hEq; subst hEq
              rcases hXOnly l hmX with rfl | rfl
              · exact hlZ hSat0
              · exact hlZ hSat1
            have ha : a = P.color ∧ k = P.target d := by
              by_contra hn; exact hgM (by rw [P.leftColumn, if_neg hn])
            have ha' : a' ≠ P.color := by
              intro hEq
              apply hgL
              have hr := P.row d a' d' l
              rw [← ha.2, if_pos hEq] at hr
              by_cases hd : d' = d
              · subst hd; simp [hlm] at hr; exact hr
              · simp [hd] at hr; exact hr
            have hOpp : ∀ c1 c2 : Qubit, c2 ≠ c1 → c2 = 1 - c1 := by decide
            exact ⟨ha.1, hOpp P.color a' ha'⟩
        · -- `r_ok ∉ S` too: ZERO cross-overlap between `x` and `z`!
          apply hPinch
          apply r3_3B3_siteA_forward_pinch_of_crossing_edge ctx H hH hDiag hNe hKern W hW g hg x z hxz hHzx 0
          intro k m l a a' d d' hmX hlZ hgM hgL
          rcases hPairSet m (hXOnly m hmX) with hmr | hmr
          · subst hmr; exact (hBad k l a a' d d' hlZ hgM hgL).elim
          · subst hmr
            obtain ⟨n, D, _, hDr, hLoc⟩ := hS.1 m hOkS
            have hk : k = n := by by_contra hn; exact hgM (by simp [hLoc, hn])
            subst hk
            have hlm : l ≠ m := by
              intro hEq; subst hEq
              rcases hXOnly l hmX with rfl | rfl
              · exact hlZ hSat0
              · exact hlZ hSat1
            exact (hgL ((r3_3B2_g_row_sat g hGr S hS).1 m hOkS k D hDr hLoc a' d' l hlm)).elim
      have hm0S : m₀ ∈ S := by
        by_contra hNot
        obtain ⟨n, D, _, hDr, hLoc⟩ := hS.1 m₀ hNot
        exact hNoSingleColor m₀ m₁ (fun _ h => h) fun k l a a' d d' hlZ hgM hgL => by
          have hk : k = n := by by_contra hn; exact hgM (by simp [hLoc, hn])
          subst hk
          have hl0 : l ≠ m₀ := fun h => hlZ (h ▸ hSat0)
          exact hgL ((r3_3B2_g_row_sat g hGr S hS).1 m₀ hNot k D hDr hLoc a' d' l hl0)
      have hm1S : m₁ ∈ S := by
        by_contra hNot
        obtain ⟨n, D, _, hDr, hLoc⟩ := hS.1 m₁ hNot
        exact hNoSingleColor m₁ m₀ (fun _ h => h.symm) fun k l a a' d d' hlZ hgM hgL => by
          have hk : k = n := by by_contra hn; exact hgM (by simp [hLoc, hn])
          subst hk
          have hl1 : l ≠ m₁ := fun h => hlZ (h ▸ hSat1)
          exact hgL ((r3_3B2_g_row_sat g hGr S hS).1 m₁ hNot k D hDr hLoc a' d' l hl1)
      constructor
      · intro k hk
        rcases hOnly k hk with rfl | rfl
        · exact hm0S
        · exact hm1S
      · intro m j hmj ⟨k, a, a', d, d', hgM, hgJ⟩
        by_contra! hBoth
        -- Both `m` and `j` are in `{m₀, m₁}` with `m ≠ j`, so `{m, j} = {m₀, m₁}` (internal split!):
        have hm01 : m = m₀ ∨ m = m₁ := hOnly m hBoth.1
        have hj01 : j = m₀ ∨ j = m₁ := hOnly j hBoth.2
        have hBadInt : ∀ k' l' a₁ a₂ d₁ d₂, columnBlock W l' z ≠ 0 →
            g (a₁, k') (d₁, m₀) ≠ 0 → g (a₂, k') (d₂, l') ≠ 0 → False := by
          intro k' l' a₁ a₂ d₁ d₂ hl' hg1 hg2
          obtain ⟨P₀⟩ := r3_splitPacket g hGr S hS m₀ hm0S
          have hP0part : P₀.partner = m₁ := by
            rcases hm01 with hm0 | hm1 <;> rcases hj01 with hj0 | hj1
            · exact (hmj (hm0.trans hj0.symm)).elim
            · subst hm0; subst hj1
              have ha : a = P₀.color ∧ k = P₀.target d := by
                by_contra hn; exact hgM (by rw [P₀.leftColumn, if_neg hn])
              by_contra hne
              apply hgJ
              have hr := P₀.row d a' d' j
              rw [← ha.2] at hr
              by_cases h1 : a' = P₀.color
              · rw [if_pos h1] at hr
                by_cases hd : d' = d
                · subst hd; simp [hm.symm] at hr; exact hr
                · simp [hd] at hr; exact hr
              · rw [if_neg h1] at hr
                by_cases hd : d' = d
                · subst hd; simp [Ne.symm hne] at hr; exact hr
                · simp [hd] at hr; exact hr
            · subst hm1; subst hj0
              have ha' : a' = P₀.color ∧ k = P₀.target d' := by
                by_contra hn; exact hgJ (by rw [P₀.leftColumn, if_neg hn])
              by_contra hne
              apply hgM
              have hr := P₀.row d' a d m
              rw [← ha'.2] at hr
              by_cases h1 : a = P₀.color
              · rw [if_pos h1] at hr
                by_cases hd : d = d'
                · subst hd; simp [hm.symm] at hr; exact hr
                · simp [hd] at hr; exact hr
              · rw [if_neg h1] at hr
                by_cases hd : d = d'
                · subst hd; simp [Ne.symm hne] at hr; exact hr
                · simp [hd] at hr; exact hr
            · exact (hmj (hm1.trans hj1.symm)).elim
          have ha1 : a₁ = P₀.color ∧ k' = P₀.target d₁ := by
            by_contra hn; exact hg1 (by rw [P₀.leftColumn, if_neg hn])
          have hl0 : l' ≠ m₀ := fun h => hl' (h ▸ hSat0)
          have hl1 : l' ≠ m₁ := fun h => hl' (h ▸ hSat1)
          apply hg2
          have hr := P₀.row d₁ a₂ d₂ l'
          rw [← ha1.2, hP0part] at hr
          simp [hl0, hl1] at hr; exact hr
        exact hNoSingleColor m₀ m₁ (fun _ h => h) hBadInt
    exact r3_3B3_siteA_forward_pinch_of_pairedA_phase_component ctx H hH hDiag hNe hKern c₀ hCard
      hEq w hMem hPair hAllA g hg S hS (fun u hu => (hTileProps u hu).1)
      (fun u hu => (hTileProps u hu).2)

/-- **Cross-Tile Zero-Diagonal Alice Block Law:**
For ANY `H`-edge `u — v` between disjoint old tiles of `W`, if `C_+ ≠ 0`, then EVERY
shared output between `u` and `v` crosses Alice colors `(c, 1 - c)`, so BOTH diagonal Alice
blocks of `C_+` vanish identically (`∀ a b b', C_+ (a, b) (a, b') = 0`). -/
theorem r3_3B3_siteA_forward_pinch_cross_tile_zero_diagA (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (w : List (LocalLetter B))
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (u v : Bus B) (he : H v u ≠ 0) (hDisj : DisjointTileCol (localCircuit w) u v)
    (C : PMat) (hOff : ∀ i j : Bus B, i ≠ j →
      partialTraceRight ((localLiftA g * localCircuit w) *
        (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * (localLiftA g * localCircuit w)ᴴ) = H j i • C) :
    ∀ a b b' : Qubit, C (a, b) (a, b') = 0 := by
  let W := localCircuit w
  let V := localLiftA g * W
  have hGr : g * gᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have huv : u ≠ v := fun h => he (by simpa [h] using hDiag v)
  intro a b b'
  have hR := congrFun (congrFun (hOff u v huv) (a, b)) (a, b')
  rw [forward_readout] at hR
  have hZero : (∑ k : Bus B, columnBlock V k u * ctx.ω.matrix * (columnBlock V k v)ᴴ) (a, b) (a, b') = 0 := by
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    -- At each output `k`, `V ((a, b), k) (p, u)` and `V ((a, b'), k) (q, v)` cannot BOTH be nonzero
    -- with the SAME Alice color `a` (since `g` row `(a, k)` receives AT MOST ONE old row `m`!).
    have hAtMostOne : ∀ p q : Path, V ((a, b), k) (p, u) = 0 ∨ V ((a, b'), k) (q, v) = 0 := by
      intro p q
      by_contra hBoth
      push_neg at hBoth
      rcases r3_3B3_splitOrLocal_output_classify g hGr S hS k with
        ⟨m, hm, D, _, hDr, hLoc⟩ | ⟨m, hm, P, d, rfl⟩
      · -- Local output `k`: row `(a, k)` receives ONLY old row `m`, contradicting `hDisj m`!
        have hVloc (t : Bus B) (b₀ : Qubit) (r : Path) (h0 : columnBlock W m t = 0) :
            V ((a, b₀), k) (r, t) = 0 := by
          change (localLiftA g * W) ((a, b₀), k) (r, t) = 0
          rw [siteA_product_entry]
          refine Finset.sum_eq_zero fun d₀ _ => Finset.sum_eq_zero fun l _ => ?_
          by_cases hlm : l = m
          · subst hlm
            have he0 := congrFun (congrFun h0 (d₀, b₀)) r
            change W ((d₀, b₀), l) (r, t) = 0 at he0
            rw [he0, mul_zero]
          · rw [(r3_3B2_g_row_sat g hGr S hS).1 m hm k D hDr hLoc a d₀ l hlm, zero_mul]
        rcases hDisj m with hu0 | hv0
        · exact hBoth.1 (hVloc u b p hu0)
        · exact hBoth.2 (hVloc v b' q hv0)
      · -- Split output `k = P.target d`: row `(a, P.target d)` receives ONLY `m` (if `a = P.color`)
        -- OR ONLY `P.partner` (if `a ≠ P.color`) — strictly ONE old row, contradicting `hDisj`!
        by_cases ha : a = P.color
        · have hVspl (t : Bus B) (b₀ : Qubit) (r : Path) (h0 : columnBlock W m t = 0) :
              V ((a, b₀), P.target d) (r, t) = 0 := by
            change (localLiftA g * W) ((a, b₀), P.target d) (r, t) = 0
            rw [siteA_split_selected_entry W g (P.target d) m P.partner P.color d
              (P.leftPhase d) (P.rightPhase d) (P.row d), if_pos ha]
            have he0 := congrFun (congrFun h0 (d, b₀)) r
            change W ((d, b₀), m) (r, t) = 0 at he0
            rw [he0, mul_zero]
          rcases hDisj m with hu0 | hv0
          · exact hBoth.1 (hVspl u b p hu0)
          · exact hBoth.2 (hVspl v b' q hv0)
        · have hVspl (t : Bus B) (b₀ : Qubit) (r : Path) (h0 : columnBlock W P.partner t = 0) :
              V ((a, b₀), P.target d) (r, t) = 0 := by
            change (localLiftA g * W) ((a, b₀), P.target d) (r, t) = 0
            rw [siteA_split_selected_entry W g (P.target d) m P.partner P.color d
              (P.leftPhase d) (P.rightPhase d) (P.row d), if_neg ha]
            have he0 := congrFun (congrFun h0 (d, b₀)) r
            change W ((d, b₀), P.partner) (r, t) = 0 at he0
            rw [he0, mul_zero]
          rcases hDisj P.partner with hu0 | hv0
          · exact hBoth.1 (hVspl u b p hu0)
          · exact hBoth.2 (hVspl v b' q hv0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, columnBlock, Matrix.of_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases hAtMostOne p q with h0 | h0
    · simp [h0]
    · simp [h0]
  rw [hZero] at hR
  simp only [Matrix.smul_apply, smul_eq_mul] at hR
  exact (mul_eq_zero.mp hR.symm).resolve_left he

/-! ## Section 3: Unconditional `3c-same` Rival Classification & Saturated Paired-B Rectangle Closure -/

/-- Exact `2×2` Alice-space twin and cross-packet blocks for an exterior same-color
`PairFixedB` tile `(u, v)` on `{m₀, m₁}` (`P₁.color = P₀.color = c`).
Proves the 1-line algebraic identity `A_twin + A_cross(0, 1) = 2 D_0 E_{0, 1} ≠ 0`
uniformly for BOTH faithful and singular rank-3 `ω`! -/
theorem r3_3B3_pairFixedB_twin_or_cross_ne_zero (ctx : QuantumContext B)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (c : Qubit) (U J : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) :
    let D₀ : ℂ := ∑ b₁ : Qubit, ∑ b₂ : Qubit,
      star (U b₁ 0) * ctx.ω.matrix (c, b₁) (c, b₂) * U b₂ 0
    let D₁ : ℂ := ∑ b₁ : Qubit, ∑ b₂ : Qubit,
      star (U b₁ 1) * ctx.ω.matrix (c, b₁) (c, b₂) * U b₂ 1
    let Atwin : CMatrix Qubit Qubit :=
      D₀ • Matrix.single (0 : Qubit) (1 : Qubit) 1 +
      D₁ • (Jᴴ * Matrix.single (0 : Qubit) (1 : Qubit) 1 * J)
    let Across (d₀ d₁ : Qubit) : CMatrix Qubit Qubit :=
      D₀ • Matrix.single d₀ d₁ 1 -
      D₁ • (Jᴴ * Matrix.single d₀ d₁ 1 * J)
    D₀ ≠ 0 ∧ D₀.im = 0 ∧ D₁.im = 0 ∧
    Atwin + Across 0 1 = (2 * D₀) • Matrix.single (0 : Qubit) (1 : Qubit) 1 ∧
    (Atwin ≠ 0 ∨ (Across 0 1 = (2 * D₀) • Matrix.single (0 : Qubit) (1 : Qubit) 1 ∧
      Across 1 0 = (2 * D₀) • Matrix.single (1 : Qubit) (0 : Qubit) 1)) := by
  intro D₀ D₁ Atwin Across
  have hDpos (f : Qubit) :
      0 < (∑ b₁ : Qubit, ∑ b₂ : Qubit,
            star (U b₁ f) * ctx.ω.matrix (c, b₁) (c, b₂) * U b₂ f).re ∧
          (∑ b₁ : Qubit, ∑ b₂ : Qubit,
            star (U b₁ f) * ctx.ω.matrix (c, b₁) (c, b₂) * U b₂ f).im = 0 := by
    obtain ⟨b, hb⟩ : ∃ b, U b f ≠ 0 := by
      by_contra! h; exact unitary_column_ne_zero U hU f (funext h)
    have hW := r3_3B3_product_ray_weight_pos ctx hSliceA (Pi.single c (1 : ℂ)) (fun b => U b f)
      ⟨c, by simp⟩ ⟨b, hb⟩
    have hEq : (∑ i : Path, ∑ j : Path,
        star ((Pi.single c (1 : ℂ) : Qubit → ℂ) i.1 * U i.2 f) * ctx.ω.matrix i j *
          ((Pi.single c (1 : ℂ) : Qubit → ℂ) j.1 * U j.2 f)) =
        ∑ b₁ : Qubit, ∑ b₂ : Qubit, star (U b₁ f) * ctx.ω.matrix (c, b₁) (c, b₂) * U b₂ f := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
      · refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
        · refine Finset.sum_congr rfl fun b₂ _ => by simp
        · intro a _ ha; refine Finset.sum_eq_zero fun b₂ _ => by simp [ha]
        · simp
      · intro a _ ha; refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun j _ => by simp [ha]
      · simp
    rwa [hEq] at hW
  have hD0_ne : D₀ ≠ 0 := fun hz => by
    have hp : 0 < D₀.re := (hDpos 0).1
    rw [hz] at hp
    simp at hp
  have hSumEq : Atwin + Across 0 1 = (2 * D₀) • Matrix.single (0 : Qubit) (1 : Qubit) 1 := by
    ext a b
    simp only [Atwin, Across, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨hD0_ne, (hDpos 0).2, (hDpos 1).2, hSumEq, ?_⟩
  by_cases hT : Atwin = 0
  · right
    have h01 : Across 0 1 = (2 * D₀) • Matrix.single (0 : Qubit) (1 : Qubit) 1 := by
      simpa [hT] using hSumEq
    -- Taking conjugate transpose of `Atwin = 0` (using real `D₀, D₁`!) gives
    -- `D₀ E_{1, 0} + D₁ (Jᴴ E_{1, 0} J) = 0`, hence `Across 1 0 = (2 * D₀) • E_{1, 0}`!
    have hStarD0 : star D₀ = D₀ := by
      apply Complex.ext
      · rfl
      · have hi : D₀.im = 0 := (hDpos 0).2
        simp only [Complex.star_def, Complex.conj_im, hi, neg_zero]
    have hStarD1 : star D₁ = D₁ := by
      apply Complex.ext
      · rfl
      · have hi : D₁.im = 0 := (hDpos 1).2
        simp only [Complex.star_def, Complex.conj_im, hi, neg_zero]
    have hAtwinH : (Atwinᴴ) =
        D₀ • Matrix.single (1 : Qubit) (0 : Qubit) 1 +
        D₁ • (Jᴴ * Matrix.single (1 : Qubit) (0 : Qubit) 1 * J) := by
      have hS01H : (Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ))ᴴ =
          Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply, Matrix.single]
      simp only [Atwin, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hStarD0, hStarD1, hS01H,
        Matrix.mul_assoc]
    have hT' : D₀ • Matrix.single (1 : Qubit) (0 : Qubit) 1 +
        D₁ • (Jᴴ * Matrix.single (1 : Qubit) (0 : Qubit) 1 * J) = 0 := by
      rw [← hAtwinH, hT, Matrix.conjTranspose_zero]
    have h10 : Across 1 0 = (2 * D₀) • Matrix.single (1 : Qubit) (0 : Qubit) 1 := by
      ext a b
      have he := congrFun (congrFun hT' a) b
      simp only [Across, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at he ⊢
      linear_combination -he
    exact ⟨h01, h10⟩
  · exact Or.inl hT

set_option maxHeartbeats 400000 in
/-- **Unconditional Exclusion of ALL Four Non-`PairFixedB` Rival Tile Types in `3c-same`:**
For an exterior same-color `PairFixedB` column `(u, v)` on `{m₀, m₁}` (`P₁.color = P₀.color`),
under `hAdj`, EVERY column `t₀` touching `l₀ = P₀.partner` MUST be `Is3B3PairFixedB ctx w t₀`!
Excludes:
  - `T1` via `rank 2 ≠ rank 1` (`M² = 0 ⟹ det M = 0` vs `det(γ D_{1-c}) ≠ 0`),
  - `PairFixedA` via twin vanishing (`PinchTileClose3B3.lean:1242`) + `IsZNorm2` cross-`d` vanishing,
  - `T4AGen` & `T4BGen` via twin vanishing (`PinchTileClose3B3.lean:992,1132`) + `L₀(0) ⊥ L₀(1)` rank-1 line! -/
theorem r3_3B3_pairFixedB_3c_same_rival_is_pairFixedB (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0, b) (0, b') = ctx.ω.matrix (1, b) (1, b'))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (u m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ)
    (hm : m₀ ≠ m₁) (hvu : v ≠ u) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hu : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, u) =
      if k = m₀ then U b 0 * L₀ a p else if k = m₁ then U b 0 * L₁ a p else 0)
    (hv : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, v) =
      if k = m₀ then U b 1 * (J * L₀) a p else if k = m₁ then -(U b 1 * (J * L₁) a p) else 0)
    (P₀ : R3SplitPacket g m₀) (P₁ : R3SplitPacket g m₁)
    (hExt₀ : P₀.partner ≠ m₁) (hExt₁ : P₁.partner ≠ m₀)
    (hSameC : P₁.color = P₀.color)
    (hAdj : let V := localLiftA g * localCircuit w
      ∀ i j : Bus B, i ≠ j →
        partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0)
    (t₀ : Bus B) (ht₀ : columnBlock (localCircuit w) P₀.partner t₀ ≠ 0) :
    Is3B3PairFixedB ctx w t₀ := by
  let W := localCircuit w
  let W' := localCircuit (w.map LocalLetter.swap)
  let V := localLiftA g * W
  let c := P₀.color
  let l₀ := P₀.partner
  let l₁ := P₁.partner
  have hW := localCircuit_mem_G_of_3B3 ctx w hMem
  have hWr : W * Wᴴ = 1 := (ctx.hG_unit _ hW).2
  have hWr' : W' * W'ᴴ = 1 :=
    (ctx.swap.hG_unit _ (localCircuit_mem_G_of_3B3 ctx.swap _ (admitted_word_swap ctx w hMem))).2
  obtain ⟨hL₀, hL₁, _, _⟩ := pair_leg_coisometries L₀ L₁ hComp
  -- Row saturation of `m₀, m₁` by `{u, v}`:
  have hSat0 : ∀ t, t ≠ u → t ≠ v → columnBlock W m₀ t = 0 := fun t htu htv =>
    (columnBlock_swap_eq_zero_iff w m₀ t).mp
      (paired_on_row_saturation (w.map LocalLetter.swap) hWr' m₀ u v hvu U J L₀ hU hJ hL₀
        (fun b a p => by simp [hu]) (fun b a p => by simp [hv]) t htu htv)
  have hSat1 : ∀ t, t ≠ u → t ≠ v → columnBlock W m₁ t = 0 := fun t htu htv =>
    (columnBlock_swap_eq_zero_iff w m₁ t).mp
      (paired_on_row_saturation (w.map LocalLetter.swap) hWr' m₁ u v hvu U (-J) L₁ hU (by simp [hJ]) hL₁
        (fun b a p => by simp [hu, hm.symm])
        (fun b a p => by simp [hv, hm.symm, Matrix.neg_mul, Matrix.neg_apply]) t htu htv)
  have hDisj0 (t : Bus B) (ht : t = u ∨ t = v) : columnBlock W l₀ t = 0 := by
    apply (columnBlock_swap_eq_zero_iff w l₀ t).mp
    apply columnBlock_eq_zero_of_entries; rintro ⟨b, a⟩ p
    change localCircuit (w.map LocalLetter.swap) ((b, a), P₀.partner) (p, t) = 0
    rcases ht with rfl | rfl
    · simp [hu, P₀.different, hExt₀]
    · simp [hv, P₀.different, hExt₀]
  have hDisj1 (t : Bus B) (ht : t = u ∨ t = v) : columnBlock W l₁ t = 0 := by
    apply (columnBlock_swap_eq_zero_iff w l₁ t).mp
    apply columnBlock_eq_zero_of_entries; rintro ⟨b, a⟩ p
    change localCircuit (w.map LocalLetter.swap) ((b, a), P₁.partner) (p, t) = 0
    rcases ht with rfl | rfl
    · simp [hu, hExt₁, P₁.different]
    · simp [hv, hExt₁, P₁.different]
  have ht0_ne_u : t₀ ≠ u := fun h => ht₀ (h ▸ hDisj0 u (Or.inl rfl))
  have ht0_ne_v : t₀ ≠ v := fun h => ht₀ (h ▸ hDisj0 v (Or.inr rfl))
  -- Exact `{u, v}` entries at `P₀.target d` and `P₁.target d`:
  have hVu0 (d a b : Qubit) (p : Path) :
      V ((a, b), P₀.target d) (p, u) =
        if a = c then P₀.leftPhase d * (U b 0 * L₀ d (p.2, p.1)) else 0 := by
    change (localLiftA g * W) ((a, b), P₀.target d) (p, u) = _
    rw [siteA_split_selected_entry W g (P₀.target d) m₀ l₀ c d (P₀.leftPhase d) (P₀.rightPhase d) (P₀.row d)]
    have h0 := congrFun (congrFun (hDisj0 u (Or.inl rfl)) (d, b)) p
    change W ((d, b), l₀) (p, u) = 0 at h0
    have hw := hu b d m₀ (p.2, p.1)
    rw [localCircuit_swap_entry] at hw; simp only [↓reduceIte] at hw
    by_cases ha : a = c <;> simp [W, ha, h0, hw]
  have hVv0 (d a b : Qubit) (p : Path) :
      V ((a, b), P₀.target d) (p, v) =
        if a = c then P₀.leftPhase d * (U b 1 * (J * L₀) d (p.2, p.1)) else 0 := by
    change (localLiftA g * W) ((a, b), P₀.target d) (p, v) = _
    rw [siteA_split_selected_entry W g (P₀.target d) m₀ l₀ c d (P₀.leftPhase d) (P₀.rightPhase d) (P₀.row d)]
    have h0 := congrFun (congrFun (hDisj0 v (Or.inr rfl)) (d, b)) p
    change W ((d, b), l₀) (p, v) = 0 at h0
    have hw := hv b d m₀ (p.2, p.1)
    rw [localCircuit_swap_entry] at hw; simp only [↓reduceIte] at hw
    by_cases ha : a = c <;> simp [W, ha, h0, hw]
  have hVu1 (d a b : Qubit) (p : Path) :
      V ((a, b), P₁.target d) (p, u) =
        if a = c then P₁.leftPhase d * (U b 0 * L₁ d (p.2, p.1)) else 0 := by
    change (localLiftA g * W) ((a, b), P₁.target d) (p, u) = _
    rw [siteA_split_selected_entry W g (P₁.target d) m₁ l₁ P₁.color d
      (P₁.leftPhase d) (P₁.rightPhase d) (P₁.row d), hSameC]
    have h0 := congrFun (congrFun (hDisj1 u (Or.inl rfl)) (d, b)) p
    change W ((d, b), l₁) (p, u) = 0 at h0
    have hw := hu b d m₁ (p.2, p.1)
    rw [localCircuit_swap_entry] at hw; simp only [hm.symm, ↓reduceIte] at hw
    by_cases ha : a = c <;> simp [W, c, ha, h0, hw]
  have hVv1 (d a b : Qubit) (p : Path) :
      V ((a, b), P₁.target d) (p, v) =
        if a = c then -(P₁.leftPhase d * (U b 1 * (J * L₁) d (p.2, p.1))) else 0 := by
    change (localLiftA g * W) ((a, b), P₁.target d) (p, v) = _
    rw [siteA_split_selected_entry W g (P₁.target d) m₁ l₁ P₁.color d
      (P₁.leftPhase d) (P₁.rightPhase d) (P₁.row d), hSameC]
    have h0 := congrFun (congrFun (hDisj1 v (Or.inr rfl)) (d, b)) p
    change W ((d, b), l₁) (p, v) = 0 at h0
    have hw := hv b d m₁ (p.2, p.1)
    rw [localCircuit_swap_entry] at hw; simp only [hm.symm, ↓reduceIte] at hw
    by_cases ha : a = c <;> simp [W, c, ha, h0, hw]
  -- Exact `{u, v}` twin and cross-packet formulas using swapped coisometries `L₀s, L₁s`:
  let L₀s : CMatrix Qubit Path := L₀.submatrix id (Equiv.prodComm Qubit Qubit)
  let L₁s : CMatrix Qubit Path := L₁.submatrix id (Equiv.prodComm Qubit Qubit)
  have hL₀s : L₀s * L₀sᴴ = 1 := by
    ext a b
    simpa [L₀s, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply] using
      (Fintype.sum_equiv (Equiv.prodComm Qubit Qubit)
        (fun p => L₀ a (p.2, p.1) * star (L₀ b (p.2, p.1)))
        (fun p => L₀ a p * star (L₀ b p)) fun _ => rfl).trans
        (congrFun (congrFun hL₀ a) b)
  have hL₁s : L₁s * L₁sᴴ = 1 := by
    ext a b
    simpa [L₁s, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply] using
      (Fintype.sum_equiv (Equiv.prodComm Qubit Qubit)
        (fun p => L₁ a (p.2, p.1) * star (L₁ b (p.2, p.1)))
        (fun p => L₁ a p * star (L₁ b p)) fun _ => rfl).trans
        (congrFun (congrFun hL₁ a) b)
  let D₀ : ℂ := ∑ b₁ : Qubit, ∑ b₂ : Qubit, star (U b₁ 0) * ctx.ω.matrix (c, b₁) (c, b₂) * U b₂ 0
  let D₁ : ℂ := ∑ b₁ : Qubit, ∑ b₂ : Qubit, star (U b₁ 1) * ctx.ω.matrix (c, b₁) (c, b₂) * U b₂ 1
  let Atwin : CMatrix Qubit Qubit :=
    D₀ • Matrix.single (0 : Qubit) (1 : Qubit) 1 +
    D₁ • (Jᴴ * Matrix.single (0 : Qubit) (1 : Qubit) 1 * J)
  let Across (d₀ d₁ : Qubit) : CMatrix Qubit Qubit :=
    D₀ • Matrix.single d₀ d₁ 1 -
    D₁ • (Jᴴ * Matrix.single d₀ d₁ 1 * J)
  have hTwinUV :
      (columnBlock V (P₀.target 0) u)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) u +
      (columnBlock V (P₀.target 0) v)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) v =
        (star (P₀.leftPhase 0) * P₀.leftPhase 1) • (L₀sᴴ * Atwin * L₀s) := by
    ext r₁ r₂
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      columnBlock, Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
    have hTermU :
        (∑ a₂ : Qubit, ∑ b₂ : Qubit,
          (∑ a₁ : Qubit, ∑ b₁ : Qubit, star (V ((a₁, b₁), P₀.target 0) (r₁, u)) * ctx.ω.matrix (a₁, b₁) (a₂, b₂)) *
            V ((a₂, b₂), P₀.target 1) (r₂, u)) =
        (star (P₀.leftPhase 0) * P₀.leftPhase 1) * D₀ * (star (L₀s 0 r₁) * L₀s 1 r₂) := by
      rw [Finset.sum_eq_single c]
      · have hIn (b₂ : Qubit) :
            (∑ a₁ : Qubit, ∑ b₁ : Qubit, star (V ((a₁, b₁), P₀.target 0) (r₁, u)) * ctx.ω.matrix (a₁, b₁) (c, b₂)) =
            ∑ b₁ : Qubit, star (V ((c, b₁), P₀.target 0) (r₁, u)) * ctx.ω.matrix (c, b₁) (c, b₂) := by
          rw [Finset.sum_eq_single c]
          · intro a₁ _ ha₁; refine Finset.sum_eq_zero fun b₁ _ => by simp [hVu0, ha₁]
          · simp
        simp_rw [hIn, hVu0]
        simp only [↓reduceIte, star_mul', D₀, L₀s, Matrix.submatrix_apply, id_eq, Equiv.prodComm_apply]
        calc
          ∑ b₂ : Qubit, (∑ b₁ : Qubit, star (P₀.leftPhase 0) * (star (U b₁ 0) * star (L₀ 0 (r₁.2, r₁.1))) * ctx.ω.matrix (c, b₁) (c, b₂)) *
              (P₀.leftPhase 1 * (U b₂ 0 * L₀ 1 (r₂.2, r₂.1)))
              = ∑ b₂ : Qubit, ∑ b₁ : Qubit,
                  star (P₀.leftPhase 0) * (star (U b₁ 0) * star (L₀ 0 (r₁.2, r₁.1))) * ctx.ω.matrix (c, b₁) (c, b₂) *
                  (P₀.leftPhase 1 * (U b₂ 0 * L₀ 1 (r₂.2, r₂.1))) :=
                Finset.sum_congr rfl fun b₂ _ => Finset.sum_mul _ _ _
          _ = ∑ b₁ : Qubit, ∑ b₂ : Qubit,
                  star (P₀.leftPhase 0) * (star (U b₁ 0) * star (L₀ 0 (r₁.2, r₁.1))) * ctx.ω.matrix (c, b₁) (c, b₂) *
                  (P₀.leftPhase 1 * (U b₂ 0 * L₀ 1 (r₂.2, r₂.1))) := Finset.sum_comm
          _ = (star (P₀.leftPhase 0) * P₀.leftPhase 1) *
                (∑ b₁ : Qubit, ∑ b₂ : Qubit, star (U b₁ 0) * ctx.ω.matrix (c, b₁) (c, b₂) * U b₂ 0) *
                (star (L₀ 0 (r₁.2, r₁.1)) * L₀ 1 (r₂.2, r₂.1)) := by
                simp only [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
      · intro a₂ _ ha₂; refine Finset.sum_eq_zero fun b₂ _ => by simp [hVu0, ha₂]
      · simp
    have hTermV :
        (∑ a₂ : Qubit, ∑ b₂ : Qubit,
          (∑ a₁ : Qubit, ∑ b₁ : Qubit, star (V ((a₁, b₁), P₀.target 0) (r₁, v)) * ctx.ω.matrix (a₁, b₁) (a₂, b₂)) *
            V ((a₂, b₂), P₀.target 1) (r₂, v)) =
        (star (P₀.leftPhase 0) * P₀.leftPhase 1) * D₁ *
          (star ((J * L₀s) 0 r₁) * (J * L₀s) 1 r₂) := by
      have hJL (d : Qubit) (r : Path) : (J * L₀s) d r = (J * L₀) d (r.2, r.1) := by
        simp [L₀s, Matrix.mul_apply, Prod.swap]
      rw [hJL 0 r₁, hJL 1 r₂, Finset.sum_eq_single c]
      · have hIn (b₂ : Qubit) :
            (∑ a₁ : Qubit, ∑ b₁ : Qubit, star (V ((a₁, b₁), P₀.target 0) (r₁, v)) * ctx.ω.matrix (a₁, b₁) (c, b₂)) =
            ∑ b₁ : Qubit, star (V ((c, b₁), P₀.target 0) (r₁, v)) * ctx.ω.matrix (c, b₁) (c, b₂) := by
          rw [Finset.sum_eq_single c]
          · intro a₁ _ ha₁; refine Finset.sum_eq_zero fun b₁ _ => by simp [hVv0, ha₁]
          · simp
        simp_rw [hIn, hVv0]
        simp only [↓reduceIte, star_mul', D₁]
        calc
          ∑ b₂ : Qubit, (∑ b₁ : Qubit, star (P₀.leftPhase 0) * (star (U b₁ 1) * star ((J * L₀) 0 (r₁.2, r₁.1))) * ctx.ω.matrix (c, b₁) (c, b₂)) *
              (P₀.leftPhase 1 * (U b₂ 1 * (J * L₀) 1 (r₂.2, r₂.1)))
              = ∑ b₂ : Qubit, ∑ b₁ : Qubit,
                  star (P₀.leftPhase 0) * (star (U b₁ 1) * star ((J * L₀) 0 (r₁.2, r₁.1))) * ctx.ω.matrix (c, b₁) (c, b₂) *
                  (P₀.leftPhase 1 * (U b₂ 1 * (J * L₀) 1 (r₂.2, r₂.1))) :=
                Finset.sum_congr rfl fun b₂ _ => Finset.sum_mul _ _ _
          _ = ∑ b₁ : Qubit, ∑ b₂ : Qubit,
                  star (P₀.leftPhase 0) * (star (U b₁ 1) * star ((J * L₀) 0 (r₁.2, r₁.1))) * ctx.ω.matrix (c, b₁) (c, b₂) *
                  (P₀.leftPhase 1 * (U b₂ 1 * (J * L₀) 1 (r₂.2, r₂.1))) := Finset.sum_comm
          _ = (star (P₀.leftPhase 0) * P₀.leftPhase 1) *
                (∑ b₁ : Qubit, ∑ b₂ : Qubit, star (U b₁ 1) * ctx.ω.matrix (c, b₁) (c, b₂) * U b₂ 1) *
                (star ((J * L₀) 0 (r₁.2, r₁.1)) * (J * L₀) 1 (r₂.2, r₂.1)) := by
                simp only [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
      · intro a₂ _ ha₂; refine Finset.sum_eq_zero fun b₂ _ => by simp [hVv0, ha₂]
      · simp
    rw [hTermU, hTermV]
    simp only [Atwin, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      star_add, star_mul']
    ring
  have hCrossUV (d₀ d₁ : Qubit) :
      (columnBlock V (P₀.target d₀) u)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target d₁) u +
      (columnBlock V (P₀.target d₀) v)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target d₁) v =
        (star (P₀.leftPhase d₀) * P₁.leftPhase d₁) • (L₀sᴴ * Across d₀ d₁ * L₁s) := by
    ext r₁ r₂
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      columnBlock, Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
    have hTermU :
        (∑ a₂ : Qubit, ∑ b₂ : Qubit,
          (∑ a₁ : Qubit, ∑ b₁ : Qubit, star (V ((a₁, b₁), P₀.target d₀) (r₁, u)) * ctx.ω.matrix (a₁, b₁) (a₂, b₂)) *
            V ((a₂, b₂), P₁.target d₁) (r₂, u)) =
        (star (P₀.leftPhase d₀) * P₁.leftPhase d₁) * D₀ * (star (L₀s d₀ r₁) * L₁s d₁ r₂) := by
      rw [Finset.sum_eq_single c]
      · have hIn (b₂ : Qubit) :
            (∑ a₁ : Qubit, ∑ b₁ : Qubit, star (V ((a₁, b₁), P₀.target d₀) (r₁, u)) * ctx.ω.matrix (a₁, b₁) (c, b₂)) =
            ∑ b₁ : Qubit, star (V ((c, b₁), P₀.target d₀) (r₁, u)) * ctx.ω.matrix (c, b₁) (c, b₂) := by
          rw [Finset.sum_eq_single c]
          · intro a₁ _ ha₁; refine Finset.sum_eq_zero fun b₁ _ => by simp [hVu0, ha₁]
          · simp
        simp_rw [hIn, hVu0, hVu1]
        simp only [↓reduceIte, star_mul', D₀, L₀s, L₁s, Matrix.submatrix_apply, id_eq, Equiv.prodComm_apply]
        calc
          ∑ b₂ : Qubit, (∑ b₁ : Qubit, star (P₀.leftPhase d₀) * (star (U b₁ 0) * star (L₀ d₀ (r₁.2, r₁.1))) * ctx.ω.matrix (c, b₁) (c, b₂)) *
              (P₁.leftPhase d₁ * (U b₂ 0 * L₁ d₁ (r₂.2, r₂.1)))
              = ∑ b₂ : Qubit, ∑ b₁ : Qubit,
                  star (P₀.leftPhase d₀) * (star (U b₁ 0) * star (L₀ d₀ (r₁.2, r₁.1))) * ctx.ω.matrix (c, b₁) (c, b₂) *
                  (P₁.leftPhase d₁ * (U b₂ 0 * L₁ d₁ (r₂.2, r₂.1))) :=
                Finset.sum_congr rfl fun b₂ _ => Finset.sum_mul _ _ _
          _ = ∑ b₁ : Qubit, ∑ b₂ : Qubit,
                  star (P₀.leftPhase d₀) * (star (U b₁ 0) * star (L₀ d₀ (r₁.2, r₁.1))) * ctx.ω.matrix (c, b₁) (c, b₂) *
                  (P₁.leftPhase d₁ * (U b₂ 0 * L₁ d₁ (r₂.2, r₂.1))) := Finset.sum_comm
          _ = (star (P₀.leftPhase d₀) * P₁.leftPhase d₁) *
                (∑ b₁ : Qubit, ∑ b₂ : Qubit, star (U b₁ 0) * ctx.ω.matrix (c, b₁) (c, b₂) * U b₂ 0) *
                (star (L₀ d₀ (r₁.2, r₁.1)) * L₁ d₁ (r₂.2, r₂.1)) := by
                simp only [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
      · intro a₂ _ ha₂; refine Finset.sum_eq_zero fun b₂ _ => by simp [hVu1, ha₂]
      · simp
    have hTermV :
        (∑ a₂ : Qubit, ∑ b₂ : Qubit,
          (∑ a₁ : Qubit, ∑ b₁ : Qubit, star (V ((a₁, b₁), P₀.target d₀) (r₁, v)) * ctx.ω.matrix (a₁, b₁) (a₂, b₂)) *
            V ((a₂, b₂), P₁.target d₁) (r₂, v)) =
        -((star (P₀.leftPhase d₀) * P₁.leftPhase d₁) * D₁ *
          (star ((J * L₀s) d₀ r₁) * (J * L₁s) d₁ r₂)) := by
      have hJL0 : (J * L₀s) d₀ r₁ = (J * L₀) d₀ (r₁.2, r₁.1) := by simp [L₀s, Matrix.mul_apply, Prod.swap]
      have hJL1 : (J * L₁s) d₁ r₂ = (J * L₁) d₁ (r₂.2, r₂.1) := by simp [L₁s, Matrix.mul_apply, Prod.swap]
      rw [hJL0, hJL1, Finset.sum_eq_single c]
      · have hIn (b₂ : Qubit) :
            (∑ a₁ : Qubit, ∑ b₁ : Qubit, star (V ((a₁, b₁), P₀.target d₀) (r₁, v)) * ctx.ω.matrix (a₁, b₁) (c, b₂)) =
            ∑ b₁ : Qubit, star (V ((c, b₁), P₀.target d₀) (r₁, v)) * ctx.ω.matrix (c, b₁) (c, b₂) := by
          rw [Finset.sum_eq_single c]
          · intro a₁ _ ha₁; refine Finset.sum_eq_zero fun b₁ _ => by simp [hVv0, ha₁]
          · simp
        simp_rw [hIn, hVv0, hVv1]
        simp only [↓reduceIte, star_mul', D₁]
        calc
          ∑ b₂ : Qubit, (∑ b₁ : Qubit, star (P₀.leftPhase d₀) * (star (U b₁ 1) * star ((J * L₀) d₀ (r₁.2, r₁.1))) * ctx.ω.matrix (c, b₁) (c, b₂)) *
              (-(P₁.leftPhase d₁ * (U b₂ 1 * (J * L₁) d₁ (r₂.2, r₂.1))))
              = ∑ b₂ : Qubit, ∑ b₁ : Qubit,
                  star (P₀.leftPhase d₀) * (star (U b₁ 1) * star ((J * L₀) d₀ (r₁.2, r₁.1))) * ctx.ω.matrix (c, b₁) (c, b₂) *
                  (-(P₁.leftPhase d₁ * (U b₂ 1 * (J * L₁) d₁ (r₂.2, r₂.1)))) :=
                Finset.sum_congr rfl fun b₂ _ => Finset.sum_mul _ _ _
          _ = ∑ b₁ : Qubit, ∑ b₂ : Qubit,
                  star (P₀.leftPhase d₀) * (star (U b₁ 1) * star ((J * L₀) d₀ (r₁.2, r₁.1))) * ctx.ω.matrix (c, b₁) (c, b₂) *
                  (-(P₁.leftPhase d₁ * (U b₂ 1 * (J * L₁) d₁ (r₂.2, r₂.1)))) := Finset.sum_comm
          _ = -((star (P₀.leftPhase d₀) * P₁.leftPhase d₁) *
                (∑ b₁ : Qubit, ∑ b₂ : Qubit, star (U b₁ 1) * ctx.ω.matrix (c, b₁) (c, b₂) * U b₂ 1) *
                (star ((J * L₀) d₀ (r₁.2, r₁.1)) * (J * L₁) d₁ (r₂.2, r₂.1))) := by
                simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
      · intro a₂ _ ha₂; refine Finset.sum_eq_zero fun b₂ _ => by simp [hVv1, ha₂]
      · simp
    rw [hTermU, hTermV]
    fin_cases d₀ <;> fin_cases d₁ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Across, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.single_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
        zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, star_add, star_mul'] <;> ring
  obtain ⟨hD0_ne, _, _, _, hDich⟩ := r3_3B3_pairFixedB_twin_or_cross_ne_zero ctx hSliceA c U J hU
  -- Helper: `P₀.target d₀ ≠ P₁.target d₁` (from `hm : m₀ ≠ m₁` and `hExt₀ : l₀ ≠ m₁`)!
  have hTargDisj (d₀ d₁ : Qubit) : P₀.target d₀ ≠ P₁.target d₁ := by
    intro hEq
    have hNZ1 : g (P₁.color, P₁.target d₁) (d₁, m₁) ≠ 0 := by
      rw [P₁.leftColumn]; simp [phase_ne_zero' (P₁.leftUnit d₁)]
    rw [← hEq] at hNZ1
    have hr := P₀.row d₀ P₁.color d₁ m₁
    simp [hm.symm, hExt₀.symm] at hr
    exact hNZ1 hr
  -- Now inspect the tile type of `t₀` from `hPair t₀`!
  rcases hPair t₀ with hT1 | hPA | hPB | hT4A | hT4B
  · -- **Exclude `T1` (`M² = 0 ⟹ det M = 0` vs `det(γ D_{1-c}) ≠ 0`):**
    exfalso
    obtain ⟨k, U_t, hUtl, hUtr, _, hCol⟩ := hT1
    have hk : k = l₀ := by
      by_contra hne
      exact ht₀ (columnBlock_eq_zero_of_entries fun p r => by
        change localCircuit w (p, l₀) (r, t₀) = 0; rw [hCol, if_neg (Ne.symm hne)])
    subst hk
    -- Every `t ∉ {u, v, t₀}` has `columnBlock V (P₀.target d) t = 0`:
    have hOnly3 (d : Qubit) (t : Bus B) (htu : t ≠ u) (htv : t ≠ v) (htt0 : t ≠ t₀) :
        columnBlock V (P₀.target d) t = 0 := by
      apply columnBlock_eq_zero_of_entries; rintro ⟨a, b⟩ r
      change (localLiftA g * W) ((a, b), P₀.target d) (r, t) = 0
      rw [siteA_split_selected_entry W g (P₀.target d) m₀ l₀ c d
        (P₀.leftPhase d) (P₀.rightPhase d) (P₀.row d)]
      have h0m := congrFun (congrFun (hSat0 t htu htv) (d, b)) r
      change W ((d, b), m₀) (r, t) = 0 at h0m
      -- Row `l₀` is saturated by `t₀` (`hUtr`), so `W ((d, b), l₀) (r, t) = 0`!
      have h0l : W ((d, b), l₀) (r, t) = 0 := by
        have hRow1 := congrFun (congrFun hWr ((d, b), l₀)) ((d, b), l₀)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hRow1
        have hRe := congrArg Complex.re hRow1
        rw [Fintype.sum_prod_type, Finset.sum_comm] at hRe
        have hSumT : ∑ r' : Path, (W ((d, b), l₀) (r', t₀) * star (W ((d, b), l₀) (r', t₀))).re = 1 := by
          have h1 := congrFun (congrFun hUtr (d, b)) (d, b)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
          simpa [Complex.re_sum, W, hCol] using congrArg Complex.re h1
        have hNN : ∀ y : Bus B, ∀ r' : Path, 0 ≤ (W ((d, b), l₀) (r', y) * star (W ((d, b), l₀) (r', y))).re :=
          fun y r' => by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
        have hFull : ∑ y : Bus B, ∑ r' : Path, (W ((d, b), l₀) (r', y) * star (W ((d, b), l₀) (r', y))).re = 1 := by
          simpa [Complex.re_sum] using hRe
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀), hSumT] at hFull
        have hRest0 : ∑ y ∈ Finset.univ.erase t₀, ∑ r' : Path,
            (W ((d, b), l₀) (r', y) * star (W ((d, b), l₀) (r', y))).re = 0 := by linarith
        have ht0' := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Finset.sum_nonneg fun r' _ => hNN y r').mp
          hRest0 t (Finset.mem_erase.mpr ⟨htt0, Finset.mem_univ t⟩)
        have hr0 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hNN t r').mp ht0' r (Finset.mem_univ r)
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hr0
        exact hr0
      simp [h0m, h0l]
    -- Compute `hAdj` at `(P₀.target 0, P₀.target 1)`:
    have hAdj01 := hAdj (P₀.target 0) (P₀.target 1) (fun h => zero_ne_one (P₀.distinct h))
    rw [adjoint_readout_eq] at hAdj01
    have hSum3 :
        (∑ t : Bus B, (columnBlock V (P₀.target 0) t)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) t) =
        ((columnBlock V (P₀.target 0) u)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) u +
         (columnBlock V (P₀.target 0) v)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) v) +
        (columnBlock V (P₀.target 0) t₀)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) t₀ := by
      have hSub : ({u, v, t₀} : Finset (Bus B)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hSub]
      · rw [Finset.sum_insert (by simp [hvu.symm, ht0_ne_u.symm]),
            Finset.sum_insert (by simp [ht0_ne_v.symm]), Finset.sum_singleton]
        abel
      · intro t _ htNot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htNot
        simp [hOnly3 0 t htNot.1 htNot.2.1 htNot.2.2]
    rw [hSum3, hTwinUV] at hAdj01
    -- Compute the `t₀` term explicitly: `T₁ = (star (ψ₀ 0) * ψ₀ 1) • (U_tᴴ * (|0⟩⟨1| ⊗ D_{1-c}) * U_t)`!
    let D_opp : CMatrix Qubit Qubit := ctx.ω.matrix.submatrix (fun b => (1 - c, b)) (fun b => (1 - c, b))
    let Nmat : CMatrix Path Path := Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ D_opp
    have hVt0 (d a b : Qubit) (r : Path) :
        V ((a, b), P₀.target d) (r, t₀) =
          if a = c then 0 else P₀.rightPhase d * U_t (d, b) r := by
      change (localLiftA g * W) ((a, b), P₀.target d) (r, t₀) = _
      rw [siteA_split_selected_entry W g (P₀.target d) m₀ l₀ c d
        (P₀.leftPhase d) (P₀.rightPhase d) (P₀.row d)]
      have h0m := congrFun (congrFun (hSat0 t₀ ht0_ne_u ht0_ne_v) (d, b)) r
      change W ((d, b), m₀) (r, t₀) = 0 at h0m
      by_cases ha : a = c
      · simp [ha, h0m]
      · simp [ha, W, hCol]
    have hT1Eq :
        (columnBlock V (P₀.target 0) t₀)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) t₀ =
          (star (P₀.rightPhase 0) * P₀.rightPhase 1) • (U_tᴴ * Nmat * U_t) := by
      ext r₁ r₂
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, columnBlock,
        Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
      have hNeC : 1 - c ≠ c := by generalize c = x; fin_cases x <;> decide
      have hOnlyOpp : ∀ a : Qubit, a ≠ c → a = 1 - c := by
        have h : ∀ x a : Qubit, a ≠ x → a = 1 - x := by decide
        exact h c
      rw [Finset.sum_eq_single (1 - c)]
      · have hIn (b₂ : Qubit) :
            (∑ a₁ : Qubit, ∑ b₁ : Qubit, star (V ((a₁, b₁), P₀.target 0) (r₁, t₀)) * ctx.ω.matrix (a₁, b₁) (1 - c, b₂)) =
            ∑ b₁ : Qubit, star (V ((1 - c, b₁), P₀.target 0) (r₁, t₀)) * ctx.ω.matrix (1 - c, b₁) (1 - c, b₂) := by
          rw [Finset.sum_eq_single (1 - c)]
          · intro a₁ _ ha₁
            have ha1c : a₁ = c := by by_contra h; exact ha₁ (hOnlyOpp a₁ h)
            refine Finset.sum_eq_zero fun b₁ _ => by simp [hVt0, ha1c]
          · simp
        simp_rw [hIn, hVt0, if_neg hNeC]
        simp only [Nmat, D_opp, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.single_apply,
          Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
          ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, one_mul, star_mul']
        ring
      · intro a₂ _ ha₂
        have ha2c : a₂ = c := by by_contra h; exact ha₂ (hOnlyOpp a₂ h)
        refine Finset.sum_eq_zero fun b₂ _ => by simp [hVt0, ha2c]
      · simp
    rw [hT1Eq] at hAdj01
    let M2 : CMatrix Qubit Qubit := (star (P₀.leftPhase 0) * P₀.leftPhase 1) • Atwin
    let γ : ℂ := star (P₀.rightPhase 0) * P₀.rightPhase 1
    have hγ : γ ≠ 0 := mul_ne_zero (star_ne_zero.mpr (phase_ne_zero' (P₀.rightUnit 0)))
      (phase_ne_zero' (P₀.rightUnit 1))
    have hEqMat : γ • (U_tᴴ * Nmat * U_t) = -(L₀sᴴ * M2 * L₀s) := by
      apply eq_neg_of_add_eq_zero_right
      simpa only [M2, Matrix.mul_smul, Matrix.smul_mul] using hAdj01
    -- Since `Nmat * Nmat = 0`, we get `M2 * M2 = 0`, hence `M2.det = 0`!
    have hN2 : Nmat * Nmat = 0 := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Nmat, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.single, Matrix.zero_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases a₁ <;> fin_cases a₂ <;> simp
    have hM2_sq : M2 * M2 = 0 := by
      have hSq : (-(L₀sᴴ * M2 * L₀s)) * (-(L₀sᴴ * M2 * L₀s)) = 0 := by
        rw [← hEqMat]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
          ← Matrix.mul_assoc U_t U_tᴴ, hUtr, Matrix.one_mul, ← Matrix.mul_assoc Nmat Nmat,
          hN2, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
        ← Matrix.mul_assoc L₀s L₀sᴴ, hL₀s, Matrix.one_mul] at hSq
      have hC := congrArg (fun X : CMatrix Path Path => L₀s * X * L₀sᴴ) hSq
      simpa only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc L₀s L₀sᴴ, hL₀s, Matrix.one_mul, Matrix.mul_one] using hC
    have hM2_det : M2.det = 0 := by
      have h1 : (M2 * M2).det = 0 := by rw [hM2_sq]; exact Matrix.det_zero ⟨0⟩
      rw [Matrix.det_mul] at h1
      exact mul_self_eq_zero.mp h1
    -- Compress `γ • (U_tᴴ * Nmat * U_t) = -(L₀sᴴ * M2 * L₀s)` to the `(0, 1)` Alice block → `γ • D_opp`!
    let E₀ : CMatrix Qubit Path := Matrix.of fun b p => U_t (0, b) p
    let E₁ : CMatrix Path Qubit := Matrix.of fun p b => star (U_t (1, b) p)
    have hLHS : E₀ * (γ • (U_tᴴ * Nmat * U_t)) * E₁ = γ • D_opp := by
      have hE₀U : E₀ * U_tᴴ = Matrix.of fun b p => if p = (0, b) then 1 else 0 := by
        ext b p
        have h := congrFun (congrFun hUtr (0, b)) p
        simpa [E₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm] using h
      have hUE₁ : U_t * E₁ = Matrix.of fun p b => if p = (1, b) then 1 else 0 := by
        ext p b
        have h := congrFun (congrFun hUtr p) (1, b)
        simpa [E₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc E₀ * (U_tᴴ * Nmat * U_t) * E₁
          = (E₀ * U_tᴴ) * Nmat * (U_t * E₁) := by simp only [Matrix.mul_assoc]
        _ = D_opp := by
            rw [hE₀U, hUE₁]
            ext b₁ b₂
            fin_cases b₁ <;> fin_cases b₂ <;>
              simp [Nmat, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
                Matrix.single_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hDetZero : (γ • D_opp).det = 0 := by
      rw [← hLHS, hEqMat]
      have hRHS : E₀ * -(L₀sᴴ * M2 * L₀s) * E₁ = -((E₀ * L₀sᴴ) * M2 * (L₀s * E₁)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [hRHS, Matrix.det_neg, Matrix.det_mul, Matrix.det_mul, hM2_det, mul_zero, zero_mul,
        mul_zero]
    have hDoppUnit : IsUnit D_opp.det := by
      have hEqD : D_opp = ctx.ω.matrix.submatrix (fun b => (0, b)) (fun b => (0, b)) := by
        ext b₁ b₂; simp only [D_opp, Matrix.submatrix_apply]
        generalize 1 - c = x
        fin_cases x
        · rfl
        · exact (hEqA b₁ b₂).symm
      rw [hEqD]
      exact r3_3B3_equatorial_block_isUnit ctx hEqA hSliceB
    rw [Matrix.det_smul, Fintype.card_fin] at hDetZero
    exact mul_ne_zero (pow_ne_zero 2 hγ) (isUnit_iff_ne_zero.mp hDoppUnit) hDetZero
  · -- **Exclude `PairFixedA`:** twin-vanishing (`PinchTileClose3B3.lean:1242`) forces `Atwin = 0`,
    -- hence `Across 0 1 ≠ 0`, contradicted by `IsZNorm2` cross-`d` vanishing on `R_-(P₀(0), P₁(1)) = 0`!
    exfalso
    obtain ⟨n₀, n₁, t₁, UA, JA, KA₀, KA₁, hneN, ht10, hUA, hJA, hCompA, _, ht0W, ht1W⟩ := hPA
    obtain ⟨hKA₀, hKA₁, _, _⟩ := pair_leg_coisometries KA₀ KA₁ hCompA
    have hl0In : l₀ = n₀ ∨ l₀ = n₁ := by
      by_contra! hne
      exact ht₀ (columnBlock_eq_zero_of_entries fun ⟨a, b⟩ p => by
        change localCircuit w ((a, b), l₀) (p, t₀) = 0; simp [ht0W, hne.1, hne.2])
    -- WLOG orient `n₀ = l₀` (swapping `n₀ ↔ n₁` with `-JA` if needed):
    have hOrient : ∃ (n_other : Bus B) (JA' : CMatrix Qubit Qubit) (K₀' K₁' : Matrix Qubit Path ℂ),
        l₀ ≠ n_other ∧ JA'ᴴ * JA' = 1 ∧ K₀'ᴴ * K₀' + K₁'ᴴ * K₁' = 1 ∧
        (∀ a b k p, localCircuit w ((a, b), k) (p, t₀) =
          if k = l₀ then UA a 0 * K₀' b p else if k = n_other then UA a 0 * K₁' b p else 0) ∧
        (∀ a b k p, localCircuit w ((a, b), k) (p, t₁) =
          if k = l₀ then UA a 1 * (JA' * K₀') b p else if k = n_other then -(UA a 1 * (JA' * K₁') b p) else 0) := by
      rcases hl0In with h0 | h1
      · subst h0; exact ⟨n₁, JA, KA₀, KA₁, hneN, hJA, hCompA, ht0W, ht1W⟩
      · subst h1
        refine ⟨n₀, -JA, KA₁, KA₀, hneN.symm, by simp [hJA], by rwa [add_comm], ?_, ?_⟩
        · intro a b k p; rw [ht0W]; by_cases h : k = n₀ <;> by_cases h' : k = l₀ <;> simp [h, h', hneN, hneN.symm]
        · intro a b k p; rw [ht1W]; by_cases h : k = n₀ <;> by_cases h' : k = l₀ <;>
            simp [h, h', hneN, hneN.symm, Matrix.neg_mul, Matrix.neg_apply]
    obtain ⟨n_other, JA', K₀', K₁', hln, hJA', hCompA', ht0W', ht1W'⟩ := hOrient
    obtain ⟨hK0', _, _, _⟩ := pair_leg_coisometries K₀' K₁' hCompA'
    -- `P₀.flip` is an exterior `R3SplitPacket` on `l₀` with partner `m₀ ≠ n_other`!
    have hm0_ne_nother : m₀ ≠ n_other := by
      intro hEq; subst hEq
      have hNZ := (pairFixedA_col_block_ne_zero ctx w t₀ l₀ m₀ t₁ UA JA' K₀' K₁' hln hUA hCompA' ht0W').2
      exact hNZ (hSat0 t₀ ht0_ne_u ht0_ne_v)
    let P₀f : R3SplitPacket g l₀ := flipSplitPacket P₀
    have hPairATwin := r3_3B3_siteA_adjoint_twin_term_zero_of_PairA ctx H hH hDiag hNe hKern c₀ hCard
      hEqA w hMem hPair g hg S hS t₀ l₀ n_other t₁ UA JA' K₀' K₁' hln ht10 hUA hJA' hCompA'
      ht0W' ht1W' P₀f hm0_ne_nother
    -- Every column `t ∉ {u, v, t₀, t₁}` vanishes on `P₀.target d` (by saturation of `m₀` and `l₀`)!
    have hSatL0 := paired_on_row_saturation w hWr l₀ t₀ t₁ ht10 UA JA' K₀' hUA hJA' hK0'
      (fun a b p => by simp [ht0W']) (fun a b p => by simp [ht1W'])
    have ht1_ne_u : t₁ ≠ u := fun h => by
      have hNZ := (pairFixedA_col_block_ne_zero ctx w t₀ l₀ n_other t₁ UA JA' K₀' K₁' hln hUA hCompA' ht0W').1
      -- Actually `t₁` touches `l₀` (since `v = t₁` has nonzero block at `l₀`), while `u` does not!
      have ht1l0 : columnBlock W l₀ t₁ ≠ 0 := by
        intro hz
        obtain ⟨a1, ha1⟩ : ∃ a, UA a 1 ≠ 0 := by by_contra! h'; exact unitary_column_ne_zero UA hUA 1 (funext h')
        have hJKr : (JA' * K₀') * (JA' * K₀')ᴴ = 1 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K₀' K₀'ᴴ, hK0',
            Matrix.one_mul, mul_eq_one_comm.mp hJA']
        obtain ⟨b0, p0, hbp⟩ : ∃ b p, (JA' * K₀') b p ≠ 0 := by
          by_contra! h'; have h1 := congrFun (congrFun hJKr 0) 0
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h'] at h1
        have he := congrFun (congrFun hz (a1, b0)) p0
        change W ((a1, b0), l₀) (p0, t₁) = 0 at he
        rw [show W ((a1, b0), l₀) (p0, t₁) = UA a1 1 * (JA' * K₀') b0 p0 by simp [W, ht1W']] at he
        exact mul_ne_zero ha1 hbp he
      exact ht1l0 (h ▸ hDisj0 u (Or.inl rfl))
    have ht1_ne_v : t₁ ≠ v := fun h => by
      have ht1l0 : columnBlock W l₀ t₁ ≠ 0 := by
        intro hz
        obtain ⟨a1, ha1⟩ : ∃ a, UA a 1 ≠ 0 := by by_contra! h'; exact unitary_column_ne_zero UA hUA 1 (funext h')
        have hJKr : (JA' * K₀') * (JA' * K₀')ᴴ = 1 := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K₀' K₀'ᴴ, hK0',
            Matrix.one_mul, mul_eq_one_comm.mp hJA']
        obtain ⟨b0, p0, hbp⟩ : ∃ b p, (JA' * K₀') b p ≠ 0 := by
          by_contra! h'; have h1 := congrFun (congrFun hJKr 0) 0
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h'] at h1
        have he := congrFun (congrFun hz (a1, b0)) p0
        change W ((a1, b0), l₀) (p0, t₁) = 0 at he
        rw [show W ((a1, b0), l₀) (p0, t₁) = UA a1 1 * (JA' * K₀') b0 p0 by simp [W, ht1W']] at he
        exact mul_ne_zero ha1 hbp he
      exact ht1l0 (h ▸ hDisj0 v (Or.inr rfl))
    have hOnly4 (d : Qubit) (t : Bus B) (htu : t ≠ u) (htv : t ≠ v) (ht0 : t ≠ t₀) (ht1 : t ≠ t₁) :
        columnBlock V (P₀.target d) t = 0 := by
      apply columnBlock_eq_zero_of_entries; rintro ⟨a, b⟩ r
      change (localLiftA g * W) ((a, b), P₀.target d) (r, t) = 0
      rw [siteA_split_selected_entry W g (P₀.target d) m₀ l₀ c d
        (P₀.leftPhase d) (P₀.rightPhase d) (P₀.row d)]
      have h0m := congrFun (congrFun (hSat0 t htu htv) (d, b)) r
      have h0l := congrFun (congrFun (hSatL0 t ht0 ht1) (d, b)) r
      change W ((d, b), m₀) (r, t) = 0 at h0m
      change W ((d, b), l₀) (r, t) = 0 at h0l
      simp [h0m, h0l]
    -- Therefore `hAdj (P₀.target 0) (P₀.target 1)` forces `Atwin = 0`!
    have hAdj01 := hAdj (P₀.target 0) (P₀.target 1) (fun h => zero_ne_one (P₀.distinct h))
    rw [adjoint_readout_eq] at hAdj01
    have hSum4 :
        (∑ t : Bus B, (columnBlock V (P₀.target 0) t)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) t) =
        ((columnBlock V (P₀.target 0) u)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) u +
         (columnBlock V (P₀.target 0) v)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) v) +
        ((columnBlock V (P₀.target 0) t₀)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) t₀ +
         (columnBlock V (P₀.target 0) t₁)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) t₁) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v, t₀, t₁} : Finset (Bus B)))]
      · rw [Finset.sum_insert (by simp [hvu.symm, ht0_ne_u.symm, ht1_ne_u.symm]),
            Finset.sum_insert (by simp [ht0_ne_v.symm, ht1_ne_v.symm]),
            Finset.sum_insert (by simp [ht10.symm]), Finset.sum_singleton]
        abel
      · intro t _ htNot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htNot
        simp [hOnly4 0 t htNot.1 htNot.2.1 htNot.2.2.1 htNot.2.2.2]
    have hPairATwin' :
        (columnBlock V (P₀.target 0) t₀)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) t₀ +
        (columnBlock V (P₀.target 0) t₁)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) t₁ = 0 :=
      hPairATwin
    rw [hSum4, hTwinUV, hPairATwin', add_zero] at hAdj01
    have hAtwin0 : Atwin = 0 := by
      have hC := congrArg (fun X : CMatrix Path Path => L₀s * X * L₀sᴴ) hAdj01
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc L₀s L₀sᴴ, hL₀s, Matrix.one_mul, Matrix.mul_one] at hC
      exact (smul_eq_zero.mp hC).resolve_left
        (mul_ne_zero (star_ne_zero.mpr (phase_ne_zero' (P₀.leftUnit 0))) (phase_ne_zero' (P₀.leftUnit 1)))
    have hAcross01 : Across 0 1 = (2 * D₀) • Matrix.single (0 : Qubit) (1 : Qubit) 1 :=
      (hDich.resolve_left (fun h => h hAtwin0)).1
    -- Now check `hAdj (P₀.target 0) (P₁.target 1)`!
    -- By `r3_3B3_exterior_split_forces_ZNorm`, `IsZNorm2 UA` holds, so for `t ∈ {t₀, t₁}` EITHER
    -- `columnBlock V (P₀.target 0) t = 0` OR `columnBlock V (P₁.target 1) t = 0`!
    have hZ : IsZNorm2 UA :=
      r3_3B3_exterior_split_forces_ZNorm ctx H hH hDiag hNe hKern c₀ hCard hEqA
        w hMem hPair g hg S hS t₀ l₀ m₀ P₀f.color P₀f.target
        (fun he => zero_ne_one (P₀f.distinct he)) P₀f.leftPhase P₀f.rightPhase
        (fun a => phase_ne_zero' (P₀f.leftUnit a)) P₀f.row UA hUA K₀' hK0'
        (fun a b p => by simp [ht0W']) (fun a b p => congrFun (congrFun (hSat0 t₀ ht0_ne_u ht0_ne_v) (a, b)) p)
    have hCrossPairA0 (t : Bus B) (ht : t = t₀ ∨ t = t₁) :
        (columnBlock V (P₀.target 0) t)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target 1) t = 0 := by
      -- For `t ∈ {t₀, t₁}`, `columnBlock V (P₀.target 0) t` only sees `W ((0, b), l₀) (p, t)`,
      -- and `columnBlock V (P₁.target 1) t` only sees `W ((1, b), l₁) (p, t)`!
      -- By `hZ`, for `t₀` either `UA 0 0 = 0` or `UA 1 0 = 0`; for `t₁` either `UA 0 1 = 0` or `UA 1 1 = 0`!
      have hCol0 (t' : Bus B) (ht'u : t' ≠ u) (ht'v : t' ≠ v) (h0 : ∀ b p, W ((0, b), l₀) (p, t') = 0) :
          columnBlock V (P₀.target 0) t' = 0 := by
        apply columnBlock_eq_zero_of_entries; rintro ⟨a, b⟩ r
        change (localLiftA g * W) ((a, b), P₀.target 0) (r, t') = 0
        rw [siteA_split_selected_entry W g (P₀.target 0) m₀ l₀ c 0
          (P₀.leftPhase 0) (P₀.rightPhase 0) (P₀.row 0)]
        have h0m := congrFun (congrFun (hSat0 t' ht'u ht'v) (0, b)) r
        change W ((0, b), m₀) (r, t') = 0 at h0m
        simp [h0m, h0 b r]
      have hCol1 (t' : Bus B) (ht'u : t' ≠ u) (ht'v : t' ≠ v) (h1 : ∀ b p, W ((1, b), l₁) (p, t') = 0) :
          columnBlock V (P₁.target 1) t' = 0 := by
        apply columnBlock_eq_zero_of_entries; rintro ⟨a, b⟩ r
        change (localLiftA g * W) ((a, b), P₁.target 1) (r, t') = 0
        rw [siteA_split_selected_entry W g (P₁.target 1) m₁ l₁ P₁.color 1
          (P₁.leftPhase 1) (P₁.rightPhase 1) (P₁.row 1)]
        have h0m := congrFun (congrFun (hSat1 t' ht'u ht'v) (1, b)) r
        change W ((1, b), m₁) (r, t') = 0 at h0m
        simp [h0m, h1 b r]
      rcases ht with rfl | rfl
      · rcases hZ with ⟨h00, _⟩ | ⟨_, h10⟩
        · rw [hCol0 t ht0_ne_u ht0_ne_v (fun b p => by simp [W, ht0W', h00])]; simp
        · rw [hCol1 t ht0_ne_u ht0_ne_v (fun b p => by
            by_cases h1 : l₁ = l₀ <;> by_cases h2 : l₁ = n_other <;> simp [W, ht0W', h1, h2, h10])]; simp
      · rcases hZ with ⟨_, h11⟩ | ⟨h01, _⟩
        · rw [hCol1 t ht1_ne_u ht1_ne_v (fun b p => by
            by_cases h1 : l₁ = l₀ <;> by_cases h2 : l₁ = n_other <;> simp [W, ht1W', h1, h2, h11])]; simp
        · rw [hCol0 t ht1_ne_u ht1_ne_v (fun b p => by simp [W, ht1W', h01])]; simp
    have hAdjCross := hAdj (P₀.target 0) (P₁.target 1) (hTargDisj 0 1)
    rw [adjoint_readout_eq] at hAdjCross
    have hSumC :
        (∑ t : Bus B, (columnBlock V (P₀.target 0) t)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target 1) t) =
        ((columnBlock V (P₀.target 0) u)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target 1) u +
         (columnBlock V (P₀.target 0) v)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target 1) v) +
        ((columnBlock V (P₀.target 0) t₀)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target 1) t₀ +
         (columnBlock V (P₀.target 0) t₁)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target 1) t₁) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v, t₀, t₁} : Finset (Bus B)))]
      · rw [Finset.sum_insert (by simp [hvu.symm, ht0_ne_u.symm, ht1_ne_u.symm]),
            Finset.sum_insert (by simp [ht0_ne_v.symm, ht1_ne_v.symm]),
            Finset.sum_insert (by simp [ht10.symm]), Finset.sum_singleton]
        abel
      · intro t _ htNot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htNot
        simp [hOnly4 0 t htNot.1 htNot.2.1 htNot.2.2.1 htNot.2.2.2]
    rw [hSumC, hCrossUV 0 1, hCrossPairA0 t₀ (Or.inl rfl), hCrossPairA0 t₁ (Or.inr rfl),
      add_zero, add_zero] at hAdjCross
    have hC := congrArg (fun X : CMatrix Path Path => L₀s * X * L₁sᴴ) hAdjCross
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc L₀s L₀sᴴ, hL₀s, hL₁s,
      Matrix.one_mul, Matrix.mul_one] at hC
    have hA0 := (smul_eq_zero.mp hC).resolve_left
      (mul_ne_zero (star_ne_zero.mpr (phase_ne_zero' (P₀.leftUnit 0))) (phase_ne_zero' (P₁.leftUnit 1)))
    rw [hAcross01] at hA0
    have he := congrFun (congrFun hA0 0) 1
    simp [Matrix.single] at he
    exact hD0_ne he
  · -- **`PairFixedB`:** the desired conclusion!
    exact hPB
  · -- **Exclude `T4AGen` & `T4BGen` (first `T4AGen`):**
    exfalso
    have hT4A_keep := hT4A
    obtain ⟨mF, QF, UA, VB, Ψ, φ, hmF, hQF, hQFu, hUAl, hUAr, hVB, _, hΨr, hφ, _, _, hIn, hOut⟩ := hT4A
    have hp0_ex : ∃ p₀ : Path, l₀ = mF p₀ := by
      by_contra! hne
      have h0 : columnBlock W l₀ (QF (0, 0)) = 0 :=
        columnBlock_eq_zero_of_entries fun ⟨a, b⟩ r => hOut (0, 0) l₀ hne a b r
      rw [hQFu] at h0; exact ht₀ h0
    obtain ⟨p₀, hp0⟩ := hp0_ex
    have hNZq (q : Path) : columnBlock W l₀ (QF q) ≠ 0 := by
      rw [hp0]; intro hz
      obtain ⟨a0, ha0⟩ : ∃ a, UA a q.1 ≠ 0 := by by_contra! h'; exact unitary_column_ne_zero UA hUAl q.1 (funext h')
      obtain ⟨b0, hb0⟩ : ∃ b, VB q.1 b q.2 ≠ 0 := by by_contra! h'; exact unitary_column_ne_zero (VB q.1) (hVB q.1).1 q.2 (funext h')
      obtain ⟨r0, hr0⟩ : ∃ r, Ψ p₀ r ≠ 0 := by
        by_contra! h'; have h1 := congrFun (congrFun hΨr p₀) p₀
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h'] at h1
      have he := congrFun (congrFun hz (a0, b0)) r0
      change localCircuit w ((a0, b0), mF p₀) (r0, QF q) = 0 at he
      rw [hIn] at he
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hb0) (phase_ne_zero' (hφ q p₀))) hr0 he
    have hQneUV (q : Path) : QF q ≠ u ∧ QF q ≠ v :=
      ⟨fun h => hNZq q (h ▸ hDisj0 u (Or.inl rfl)), fun h => hNZq q (h ▸ hDisj0 v (Or.inr rfl))⟩
    -- Row `l₀ = mF p₀` is saturated by `{QF q}` (`∀ t, (∀ q, t ≠ QF q) → columnBlock W l₀ t = 0`):
    have hSatL0 : ∀ t, (∀ q, t ≠ QF q) → columnBlock W l₀ t = 0 := by
      intro t ht; rw [hp0]
      apply columnBlock_eq_zero_of_entries; rintro ⟨a, b⟩ r
      have hRow1 := congrFun (congrFun hWr ((a, b), mF p₀)) ((a, b), mF p₀)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hRow1
      have hSumQ : ∑ q : Path, ∑ r' : Path,
          W ((a, b), mF p₀) (r', QF q) * star (W ((a, b), mF p₀) (r', QF q)) = 1 := by
        have hInner (q : Path) :
            ∑ r' : Path, W ((a, b), mF p₀) (r', QF q) * star (W ((a, b), mF p₀) (r', QF q)) =
              (UA a q.1 * star (UA a q.1)) * (VB q.1 b q.2 * star (VB q.1 b q.2)) := by
          have hΨ1 : ∑ r' : Path, Ψ p₀ r' * star (Ψ p₀ r') = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hΨr p₀) p₀
          calc
            _ = (UA a q.1 * star (UA a q.1)) * (VB q.1 b q.2 * star (VB q.1 b q.2)) *
                  (φ q p₀ * star (φ q p₀)) * ∑ r' : Path, Ψ p₀ r' * star (Ψ p₀ r') := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => by simp only [W, hIn, star_mul']; ring
            _ = _ := by rw [hφ q p₀, hΨ1, mul_one, mul_one]
        simp_rw [hInner, Fintype.sum_prod_type]
        have hBsum (e : Qubit) : ∑ f : Qubit, VB e b f * star (VB e b f) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hVB e).2 b) b
        have hAsum : ∑ e : Qubit, UA a e * star (UA a e) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUAr a) a
        simp_rw [← Finset.mul_sum, hBsum, mul_one]; exact hAsum
      have hRe := congrArg Complex.re hRow1
      rw [Fintype.sum_prod_type, Finset.sum_comm] at hRe
      have hReFull : ∑ y : Bus B, ∑ r' : Path,
          (W ((a, b), mF p₀) (r', y) * star (W ((a, b), mF p₀) (r', y))).re = 1 := by
        simpa [Complex.re_sum] using hRe
      have hReQ : ∑ y ∈ Finset.univ.image QF, ∑ r' : Path,
          (W ((a, b), mF p₀) (r', y) * star (W ((a, b), mF p₀) (r', y))).re = 1 := by
        rw [Finset.sum_image (fun _ _ _ _ he => hQF he)]
        simpa [Complex.re_sum] using congrArg Complex.re hSumQ
      have hSplit :
          (∑ y : Bus B, ∑ r' : Path, (W ((a, b), mF p₀) (r', y) * star (W ((a, b), mF p₀) (r', y))).re) =
          (∑ y ∈ Finset.univ.image QF, ∑ r' : Path, (W ((a, b), mF p₀) (r', y) * star (W ((a, b), mF p₀) (r', y))).re) +
          (∑ y ∈ Finset.univ \ Finset.univ.image QF, ∑ r' : Path, (W ((a, b), mF p₀) (r', y) * star (W ((a, b), mF p₀) (r', y))).re) := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image QF))]
      have hRest0 : ∑ y ∈ Finset.univ \ Finset.univ.image QF, ∑ r' : Path,
          (W ((a, b), mF p₀) (r', y) * star (W ((a, b), mF p₀) (r', y))).re = 0 := by linarith
      have hNN : ∀ y : Bus B, ∀ r' : Path,
          0 ≤ (W ((a, b), mF p₀) (r', y) * star (W ((a, b), mF p₀) (r', y))).re := fun y r' => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
      have htMem : t ∈ Finset.univ \ Finset.univ.image QF := by
        rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ t, fun hm' => ?_⟩
        obtain ⟨q, _, hqt⟩ := Finset.mem_image.mp hm'; exact ht q hqt.symm
      have ht0' := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Finset.sum_nonneg fun r' _ => hNN y r').mp hRest0 t htMem
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hNN t r').mp ht0' r (Finset.mem_univ r)
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hr0
      exact hr0
    let P₀f : R3SplitPacket g (mF p₀) := castSplitPacket hp0 (flipSplitPacket P₀)
    have hT4Twin := r3_3B3_siteA_adjoint_twin_term_zero_of_T4A ctx w g mF QF hmF UA hUAr VB
      (fun a => (hVB a).2) Ψ φ hφ hIn p₀ P₀f (fun q => hSat0 (QF q) (hQneUV q).1 (hQneUV q).2)
    -- `hAdj (P₀.target 0) (P₀.target 1)` splits into `{u, v}` + `image QF`, forcing `Atwin = 0`!
    have hAdj01 := hAdj (P₀.target 0) (P₀.target 1) (fun h => zero_ne_one (P₀.distinct h))
    rw [adjoint_readout_eq] at hAdj01
    have hDisjFin : Disjoint ({u, v} : Finset (Bus B)) (Finset.univ.image QF) := by
      rw [Finset.disjoint_left]
      intro t ht hIm
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hIm
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h
      · exact (hQneUV q).1 h
      · exact (hQneUV q).2 h
    have hSumU :
        (∑ t : Bus B, (columnBlock V (P₀.target 0) t)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) t) =
        ((columnBlock V (P₀.target 0) u)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) u +
         (columnBlock V (P₀.target 0) v)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) v) +
        ∑ q : Path, (columnBlock V (P₀.target 0) (QF q))ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) (QF q) := by
      rw [← Finset.sum_subset (Finset.subset_univ (({u, v} : Finset (Bus B)) ∪ Finset.univ.image QF))]
      · rw [Finset.sum_union hDisjFin, Finset.sum_insert (by simp [hvu.symm]), Finset.sum_singleton,
            Finset.sum_image (fun _ _ _ _ he => hQF he)]
      · intro t _ htNot
        rw [Finset.mem_union, not_or] at htNot
        have htu : t ≠ u := fun h => htNot.1 (by simp [h])
        have htv : t ≠ v := fun h => htNot.1 (by simp [h])
        have htQ : ∀ q, t ≠ QF q := fun q h => htNot.2 (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, h.symm⟩)
        have hV0 : columnBlock V (P₀.target 0) t = 0 := by
          apply columnBlock_eq_zero_of_entries; rintro ⟨a, b⟩ r
          change (localLiftA g * W) ((a, b), P₀.target 0) (r, t) = 0
          rw [siteA_split_selected_entry W g (P₀.target 0) m₀ l₀ c 0 (P₀.leftPhase 0) (P₀.rightPhase 0) (P₀.row 0)]
          have h0m := congrFun (congrFun (hSat0 t htu htv) (0, b)) r
          have h0l := congrFun (congrFun (hSatL0 t htQ) (0, b)) r
          change W ((0, b), m₀) (r, t) = 0 at h0m; change W ((0, b), l₀) (r, t) = 0 at h0l
          simp [h0m, h0l]
        simp [hV0]
    have hT4Twin' :
        ∑ q : Path, (columnBlock V (P₀.target 0) (QF q))ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) (QF q) = 0 :=
      hT4Twin
    rw [hSumU, hTwinUV, hT4Twin', add_zero] at hAdj01
    have hAtwin0 : Atwin = 0 := by
      have hC := congrArg (fun X : CMatrix Path Path => L₀s * X * L₀sᴴ) hAdj01
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc L₀s L₀sᴴ, hL₀s, Matrix.one_mul, Matrix.mul_one] at hC
      exact (smul_eq_zero.mp hC).resolve_left
        (mul_ne_zero (star_ne_zero.mpr (phase_ne_zero' (P₀.leftUnit 0))) (phase_ne_zero' (P₀.leftUnit 1)))
    obtain ⟨hA01, hA10⟩ := hDich.resolve_left (fun h => h hAtwin0)
    have hA01' : Across 0 1 = (2 * D₀) • Matrix.single (0 : Qubit) (1 : Qubit) 1 := hA01
    have hA10' : Across 1 0 = (2 * D₀) • Matrix.single (1 : Qubit) (0 : Qubit) 1 := hA10
    -- Now use `t4_row_factors_through_line` on row `l₀` to expose the rank-1 left vector `Ψ_rowᴴ`!
    obtain ⟨Ψrow, hΨrow⟩ := t4_row_factors_through_line ctx w l₀ t₀ hWr hT4A_keep ht₀
    have hFactorCross (d₀ d₁ : Qubit) :
        ∃ Cmat : CMatrix Unit Qubit,
          (star (P₀.leftPhase d₀) * P₁.leftPhase d₁) • Across d₀ d₁ = -((L₀s * Ψrowᴴ) * Cmat) := by
      have hAdjC := hAdj (P₀.target d₀) (P₁.target d₁) (hTargDisj d₀ d₁)
      rw [adjoint_readout_eq] at hAdjC
      have hSplit :
          (∑ t : Bus B, (columnBlock V (P₀.target d₀) t)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target d₁) t) =
          ((columnBlock V (P₀.target d₀) u)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target d₁) u +
           (columnBlock V (P₀.target d₀) v)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target d₁) v) +
          ∑ t ∈ (Finset.univ.erase u).erase v,
            (columnBlock V (P₀.target d₀) t)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target d₁) t := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩), add_assoc]
      rw [hSplit, hCrossUV d₀ d₁] at hAdjC
      -- For every `t ∉ {u, v}`, `columnBlock V (P₀.target d₀) t = F_t * Ψrow`!
      have hFt (t : Bus B) (htu : t ≠ u) (htv : t ≠ v) :
          ∃ F : CMatrix Path Unit, columnBlock V (P₀.target d₀) t = F * Ψrow := by
        obtain ⟨A, hA⟩ := hΨrow t
        let F : CMatrix Path Unit := Matrix.of fun ab i => if ab.1 = c then 0 else P₀.rightPhase d₀ * A (d₀, ab.2) i
        refine ⟨F, ?_⟩
        ext ⟨a, b⟩ r
        change (localLiftA g * W) ((a, b), P₀.target d₀) (r, t) = _
        rw [siteA_split_selected_entry W g (P₀.target d₀) m₀ l₀ c d₀
          (P₀.leftPhase d₀) (P₀.rightPhase d₀) (P₀.row d₀)]
        have h0m := congrFun (congrFun (hSat0 t htu htv) (d₀, b)) r
        change W ((d₀, b), m₀) (r, t) = 0 at h0m
        have he := congrFun (congrFun hA (d₀, b)) r
        change W ((d₀, b), l₀) (r, t) = (A * Ψrow) (d₀, b) r at he
        by_cases ha : a = c <;> simp [F, ha, h0m, he, Matrix.mul_apply, mul_assoc]
      choose Fmat hFmat using fun t (ht : t ∈ (Finset.univ.erase u).erase v) =>
        hFt t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Finset.mem_erase.mp ht).1
      let Ctot : CMatrix Unit Path :=
        ∑ t ∈ ((Finset.univ.erase u).erase v).attach,
          (Fmat t.1 t.2)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target d₁) t.1
      have hRestEq :
          (∑ t ∈ (Finset.univ.erase u).erase v,
            (columnBlock V (P₀.target d₀) t)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target d₁) t) =
          Ψrowᴴ * Ctot := by
        rw [← Finset.sum_attach ((Finset.univ.erase u).erase v), Matrix.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hFmat t.1 t.2]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hRestEq] at hAdjC
      have hEq1 := eq_neg_of_add_eq_zero_left hAdjC
      have hC := congrArg (fun X : CMatrix Path Path => L₀s * X * L₁sᴴ) hEq1
      refine ⟨Ctot * L₁sᴴ, ?_⟩
      simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc L₀s L₀sᴴ, hL₀s, hL₁s,
        Matrix.one_mul, Matrix.mul_one] using hC
    obtain ⟨C01, hC01⟩ := hFactorCross 0 1
    obtain ⟨C10, hC10⟩ := hFactorCross 1 0
    rw [hA01', smul_smul] at hC01
    rw [hA10', smul_smul] at hC10
    have hNZ01 : (star (P₀.leftPhase 0) * P₁.leftPhase 1) * (2 * D₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (phase_ne_zero' (P₀.leftUnit 0)))
        (phase_ne_zero' (P₁.leftUnit 1))) (mul_ne_zero (by norm_num) hD0_ne)
    have hNZ10 : (star (P₀.leftPhase 1) * P₁.leftPhase 0) * (2 * D₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (phase_ne_zero' (P₀.leftUnit 1)))
        (phase_ne_zero' (P₁.leftUnit 0))) (mul_ne_zero (by norm_num) hD0_ne)
    have he01 := congrFun (congrFun hC01 0) 1
    have he11 := congrFun (congrFun hC01 1) 1
    have he10 := congrFun (congrFun hC10 1) 0
    simp only [Matrix.smul_apply, Matrix.single_apply, Matrix.neg_apply, Matrix.mul_apply,
      Fintype.sum_unique, Fin.isValue, zero_ne_one, and_self, false_and,
      ↓reduceIte, smul_eq_mul, mul_one, mul_zero] at he01 he11 he10
    have hC01_ne : C01 default 1 ≠ 0 := fun hz => by rw [hz, mul_zero, neg_zero] at he01; exact hNZ01 he01
    have hLine1 : (∑ j, L₀s 1 j * Ψrowᴴ j default) = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp he11.symm)).resolve_right hC01_ne
    rw [hLine1, zero_mul, neg_zero] at he10
    exact hNZ10 he10
  · -- **Exclude `T4BGen`:** exact mirror of `T4AGen`!
    exfalso
    have hT4B_keep := hT4B
    obtain ⟨mF, QF, UB, VA, Ψ, φ, hmF, hQF, hQFu, hUBl, hUBr, hVA, _, hΨr, hφ, _, _, hIn, hOut⟩ := hT4B
    have hp0_ex : ∃ p₀ : Path, l₀ = mF p₀ := by
      by_contra! hne
      have h0' : columnBlock W' l₀ (QF (0, 0)) = 0 :=
        columnBlock_eq_zero_of_entries fun ⟨b, a⟩ r => hOut (0, 0) l₀ hne b a r
      have h0 := (columnBlock_swap_eq_zero_iff w l₀ (QF (0, 0))).mp h0'
      rw [hQFu] at h0; exact ht₀ h0
    obtain ⟨p₀, hp0⟩ := hp0_ex
    have hNZq (q : Path) : columnBlock W l₀ (QF q) ≠ 0 := by
      apply mt (columnBlock_swap_eq_zero_iff w l₀ (QF q)).mpr
      rw [hp0]; intro hz
      obtain ⟨b0, hb0⟩ : ∃ b, UB b q.1 ≠ 0 := by by_contra! h'; exact unitary_column_ne_zero UB hUBl q.1 (funext h')
      obtain ⟨a0, ha0⟩ : ∃ a, VA q.1 a q.2 ≠ 0 := by by_contra! h'; exact unitary_column_ne_zero (VA q.1) (hVA q.1).1 q.2 (funext h')
      obtain ⟨r0, hr0⟩ : ∃ r, Ψ p₀ r ≠ 0 := by
        by_contra! h'; have h1 := congrFun (congrFun hΨr p₀) p₀
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h'] at h1
      have he := congrFun (congrFun hz (b0, a0)) r0
      change localCircuit (w.map LocalLetter.swap) ((b0, a0), mF p₀) (r0, QF q) = 0 at he
      rw [hIn] at he
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 ha0) (phase_ne_zero' (hφ q p₀))) hr0 he
    have hQneUV (q : Path) : QF q ≠ u ∧ QF q ≠ v :=
      ⟨fun h => hNZq q (h ▸ hDisj0 u (Or.inl rfl)), fun h => hNZq q (h ▸ hDisj0 v (Or.inr rfl))⟩
    have hSatL0 : ∀ t, (∀ q, t ≠ QF q) → columnBlock W l₀ t = 0 := by
      intro t ht
      apply (columnBlock_swap_eq_zero_iff w l₀ t).mp
      rw [hp0]; apply columnBlock_eq_zero_of_entries; rintro ⟨b, a⟩ r
      have hRow1 := congrFun (congrFun hWr' ((b, a), mF p₀)) ((b, a), mF p₀)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hRow1
      have hSumQ : ∑ q : Path, ∑ r' : Path,
          W' ((b, a), mF p₀) (r', QF q) * star (W' ((b, a), mF p₀) (r', QF q)) = 1 := by
        have hInner (q : Path) :
            ∑ r' : Path, W' ((b, a), mF p₀) (r', QF q) * star (W' ((b, a), mF p₀) (r', QF q)) =
              (UB b q.1 * star (UB b q.1)) * (VA q.1 a q.2 * star (VA q.1 a q.2)) := by
          have hΨ1 : ∑ r' : Path, Ψ p₀ r' * star (Ψ p₀ r') = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hΨr p₀) p₀
          calc
            _ = (UB b q.1 * star (UB b q.1)) * (VA q.1 a q.2 * star (VA q.1 a q.2)) *
                  (φ q p₀ * star (φ q p₀)) * ∑ r' : Path, Ψ p₀ r' * star (Ψ p₀ r') := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => by simp only [W', hIn, star_mul']; ring
            _ = _ := by rw [hφ q p₀, hΨ1, mul_one, mul_one]
        simp_rw [hInner, Fintype.sum_prod_type]
        have hAsum (e : Qubit) : ∑ f : Qubit, VA e a f * star (VA e a f) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hVA e).2 a) a
        have hBsum : ∑ e : Qubit, UB b e * star (UB b e) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUBr b) b
        simp_rw [← Finset.mul_sum, hAsum, mul_one]; exact hBsum
      have hRe := congrArg Complex.re hRow1
      rw [Fintype.sum_prod_type, Finset.sum_comm] at hRe
      have hReFull : ∑ y : Bus B, ∑ r' : Path,
          (W' ((b, a), mF p₀) (r', y) * star (W' ((b, a), mF p₀) (r', y))).re = 1 := by
        simpa [Complex.re_sum] using hRe
      have hReQ : ∑ y ∈ Finset.univ.image QF, ∑ r' : Path,
          (W' ((b, a), mF p₀) (r', y) * star (W' ((b, a), mF p₀) (r', y))).re = 1 := by
        rw [Finset.sum_image (fun _ _ _ _ he => hQF he)]
        simpa [Complex.re_sum] using congrArg Complex.re hSumQ
      have hSplit :
          (∑ y : Bus B, ∑ r' : Path, (W' ((b, a), mF p₀) (r', y) * star (W' ((b, a), mF p₀) (r', y))).re) =
          (∑ y ∈ Finset.univ.image QF, ∑ r' : Path, (W' ((b, a), mF p₀) (r', y) * star (W' ((b, a), mF p₀) (r', y))).re) +
          (∑ y ∈ Finset.univ \ Finset.univ.image QF, ∑ r' : Path, (W' ((b, a), mF p₀) (r', y) * star (W' ((b, a), mF p₀) (r', y))).re) := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image QF))]
      have hRest0 : ∑ y ∈ Finset.univ \ Finset.univ.image QF, ∑ r' : Path,
          (W' ((b, a), mF p₀) (r', y) * star (W' ((b, a), mF p₀) (r', y))).re = 0 := by linarith
      have hNN : ∀ y : Bus B, ∀ r' : Path,
          0 ≤ (W' ((b, a), mF p₀) (r', y) * star (W' ((b, a), mF p₀) (r', y))).re := fun y r' => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
      have htMem : t ∈ Finset.univ \ Finset.univ.image QF := by
        rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ t, fun hm' => ?_⟩
        obtain ⟨q, _, hqt⟩ := Finset.mem_image.mp hm'; exact ht q hqt.symm
      have ht0' := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Finset.sum_nonneg fun r' _ => hNN y r').mp hRest0 t htMem
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hNN t r').mp ht0' r (Finset.mem_univ r)
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hr0
      exact hr0
    let P₀f : R3SplitPacket g (mF p₀) := castSplitPacket hp0 (flipSplitPacket P₀)
    have hT4Twin := r3_3B3_siteA_adjoint_twin_term_zero_of_T4B ctx w g mF QF UB VA
      (fun e => (hVA e).2) Ψ φ hφ hIn p₀ P₀f (fun q => hSat0 (QF q) (hQneUV q).1 (hQneUV q).2)
    have hAdj01 := hAdj (P₀.target 0) (P₀.target 1) (fun h => zero_ne_one (P₀.distinct h))
    rw [adjoint_readout_eq] at hAdj01
    have hDisjFin : Disjoint ({u, v} : Finset (Bus B)) (Finset.univ.image QF) := by
      rw [Finset.disjoint_left]
      intro t ht hIm
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hIm
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h
      · exact (hQneUV q).1 h
      · exact (hQneUV q).2 h
    have hSumU :
        (∑ t : Bus B, (columnBlock V (P₀.target 0) t)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) t) =
        ((columnBlock V (P₀.target 0) u)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) u +
         (columnBlock V (P₀.target 0) v)ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) v) +
        ∑ q : Path, (columnBlock V (P₀.target 0) (QF q))ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) (QF q) := by
      rw [← Finset.sum_subset (Finset.subset_univ (({u, v} : Finset (Bus B)) ∪ Finset.univ.image QF))]
      · rw [Finset.sum_union hDisjFin, Finset.sum_insert (by simp [hvu.symm]), Finset.sum_singleton,
            Finset.sum_image (fun _ _ _ _ he => hQF he)]
      · intro t _ htNot
        rw [Finset.mem_union, not_or] at htNot
        have htu : t ≠ u := fun h => htNot.1 (by simp [h])
        have htv : t ≠ v := fun h => htNot.1 (by simp [h])
        have htQ : ∀ q, t ≠ QF q := fun q h => htNot.2 (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, h.symm⟩)
        have hV0 : columnBlock V (P₀.target 0) t = 0 := by
          apply columnBlock_eq_zero_of_entries; rintro ⟨a, b⟩ r
          change (localLiftA g * W) ((a, b), P₀.target 0) (r, t) = 0
          rw [siteA_split_selected_entry W g (P₀.target 0) m₀ l₀ c 0 (P₀.leftPhase 0) (P₀.rightPhase 0) (P₀.row 0)]
          have h0m := congrFun (congrFun (hSat0 t htu htv) (0, b)) r
          have h0l := congrFun (congrFun (hSatL0 t htQ) (0, b)) r
          change W ((0, b), m₀) (r, t) = 0 at h0m; change W ((0, b), l₀) (r, t) = 0 at h0l
          simp [h0m, h0l]
        simp [hV0]
    have hT4Twin' :
        ∑ q : Path, (columnBlock V (P₀.target 0) (QF q))ᴴ * ctx.ω.matrix * columnBlock V (P₀.target 1) (QF q) = 0 :=
      hT4Twin
    rw [hSumU, hTwinUV, hT4Twin', add_zero] at hAdj01
    have hAtwin0 : Atwin = 0 := by
      have hC := congrArg (fun X : CMatrix Path Path => L₀s * X * L₀sᴴ) hAdj01
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc L₀s L₀sᴴ, hL₀s, Matrix.one_mul, Matrix.mul_one] at hC
      exact (smul_eq_zero.mp hC).resolve_left
        (mul_ne_zero (star_ne_zero.mpr (phase_ne_zero' (P₀.leftUnit 0))) (phase_ne_zero' (P₀.leftUnit 1)))
    obtain ⟨hA01, hA10⟩ := hDich.resolve_left (fun h => h hAtwin0)
    have hA01' : Across 0 1 = (2 * D₀) • Matrix.single (0 : Qubit) (1 : Qubit) 1 := hA01
    have hA10' : Across 1 0 = (2 * D₀) • Matrix.single (1 : Qubit) (0 : Qubit) 1 := hA10
    obtain ⟨Ψrow, hΨrow⟩ := t4_row_factors_through_line_swap ctx w l₀ t₀ hWr hT4B_keep ht₀
    have hFactorCross (d₀ d₁ : Qubit) :
        ∃ Cmat : CMatrix Unit Qubit,
          (star (P₀.leftPhase d₀) * P₁.leftPhase d₁) • Across d₀ d₁ = -((L₀s * Ψrowᴴ) * Cmat) := by
      have hAdjC := hAdj (P₀.target d₀) (P₁.target d₁) (hTargDisj d₀ d₁)
      rw [adjoint_readout_eq] at hAdjC
      have hSplit :
          (∑ t : Bus B, (columnBlock V (P₀.target d₀) t)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target d₁) t) =
          ((columnBlock V (P₀.target d₀) u)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target d₁) u +
           (columnBlock V (P₀.target d₀) v)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target d₁) v) +
          ∑ t ∈ (Finset.univ.erase u).erase v,
            (columnBlock V (P₀.target d₀) t)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target d₁) t := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩), add_assoc]
      rw [hSplit, hCrossUV d₀ d₁] at hAdjC
      have hFt (t : Bus B) (htu : t ≠ u) (htv : t ≠ v) :
          ∃ F : CMatrix Path Unit, columnBlock V (P₀.target d₀) t = F * Ψrow := by
        obtain ⟨A, hA⟩ := hΨrow t
        let F : CMatrix Path Unit := Matrix.of fun ab i => if ab.1 = c then 0 else P₀.rightPhase d₀ * A (d₀, ab.2) i
        refine ⟨F, ?_⟩
        ext ⟨a, b⟩ r
        change (localLiftA g * W) ((a, b), P₀.target d₀) (r, t) = _
        rw [siteA_split_selected_entry W g (P₀.target d₀) m₀ l₀ c d₀
          (P₀.leftPhase d₀) (P₀.rightPhase d₀) (P₀.row d₀)]
        have h0m := congrFun (congrFun (hSat0 t htu htv) (d₀, b)) r
        change W ((d₀, b), m₀) (r, t) = 0 at h0m
        have he := congrFun (congrFun hA (d₀, b)) r
        change W ((d₀, b), l₀) (r, t) = (A * Ψrow) (d₀, b) r at he
        by_cases ha : a = c <;> simp [F, ha, h0m, he, Matrix.mul_apply, mul_assoc]
      choose Fmat hFmat using fun t (ht : t ∈ (Finset.univ.erase u).erase v) =>
        hFt t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Finset.mem_erase.mp ht).1
      let Ctot : CMatrix Unit Path :=
        ∑ t ∈ ((Finset.univ.erase u).erase v).attach,
          (Fmat t.1 t.2)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target d₁) t.1
      have hRestEq :
          (∑ t ∈ (Finset.univ.erase u).erase v,
            (columnBlock V (P₀.target d₀) t)ᴴ * ctx.ω.matrix * columnBlock V (P₁.target d₁) t) =
          Ψrowᴴ * Ctot := by
        rw [← Finset.sum_attach ((Finset.univ.erase u).erase v), Matrix.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hFmat t.1 t.2]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hRestEq] at hAdjC
      have hEq1 := eq_neg_of_add_eq_zero_left hAdjC
      have hC := congrArg (fun X : CMatrix Path Path => L₀s * X * L₁sᴴ) hEq1
      refine ⟨Ctot * L₁sᴴ, ?_⟩
      simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc L₀s L₀sᴴ, hL₀s, hL₁s,
        Matrix.one_mul, Matrix.mul_one] using hC
    obtain ⟨C01, hC01⟩ := hFactorCross 0 1
    obtain ⟨C10, hC10⟩ := hFactorCross 1 0
    rw [hA01', smul_smul] at hC01
    rw [hA10', smul_smul] at hC10
    have hNZ01 : (star (P₀.leftPhase 0) * P₁.leftPhase 1) * (2 * D₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (phase_ne_zero' (P₀.leftUnit 0)))
        (phase_ne_zero' (P₁.leftUnit 1))) (mul_ne_zero (by norm_num) hD0_ne)
    have hNZ10 : (star (P₀.leftPhase 1) * P₁.leftPhase 0) * (2 * D₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (phase_ne_zero' (P₀.leftUnit 1)))
        (phase_ne_zero' (P₁.leftUnit 0))) (mul_ne_zero (by norm_num) hD0_ne)
    have he01 := congrFun (congrFun hC01 0) 1
    have he11 := congrFun (congrFun hC01 1) 1
    have he10 := congrFun (congrFun hC10 1) 0
    simp only [Matrix.smul_apply, Matrix.single_apply, Matrix.neg_apply, Matrix.mul_apply,
      Fintype.sum_unique, Fin.isValue, zero_ne_one, and_self, false_and,
      ↓reduceIte, smul_eq_mul, mul_one, mul_zero] at he01 he11 he10
    have hC01_ne : C01 default 1 ≠ 0 := fun hz => by rw [hz, mul_zero, neg_zero] at he01; exact hNZ01 he01
    have hLine1 : (∑ j, L₀s 1 j * Ψrowᴴ j default) = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp he11.symm)).resolve_right hC01_ne
    rw [hLine1, zero_mul, neg_zero] at he10
    exact hNZ10 he10

/-- **Unconditional `3c-same` Closure on `SameTileRow` (`2`-Cycle) via `Master.lean:2855`:**
When `l₀ = P₀.partner` and `l₁ = P₁.partner` belong to the same old tile (`SameTileRow W l₀ l₁`)
under `3c-same` (`P₁.color = P₀.color`), `r3_3B3_pairFixedB_3c_same_rival_is_pairFixedB` proves
that rival tile MUST be `PairFixedB`, and `r3_3B3_pairedB_exterior_rectangle` (`Master.lean:2855`)
unconditionally constructs `Is3B3T4AGen ctx (w ++ [.siteA g]) u`! -/
theorem r3_3B3_pairFixedB_3c_same_sameTile_to_T4AGen (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0, b) (0, b') = ctx.ω.matrix (1, b) (1, b'))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (u m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ)
    (hm : m₀ ≠ m₁) (hvu : v ≠ u) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hu : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, u) =
      if k = m₀ then U b 0 * L₀ a p else if k = m₁ then U b 0 * L₁ a p else 0)
    (hv : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, v) =
      if k = m₀ then U b 1 * (J * L₀) a p else if k = m₁ then -(U b 1 * (J * L₁) a p) else 0)
    (P₀ : R3SplitPacket g m₀) (P₁ : R3SplitPacket g m₁)
    (hExt₀ : P₀.partner ≠ m₁) (hExt₁ : P₁.partner ≠ m₀)
    (hSameC : P₁.color = P₀.color)
    (hSameRival : SameTileRow (localCircuit w) P₀.partner P₁.partner)
    (hFwd : let V := localLiftA g * localCircuit w
      ∀ i j : Bus B, i ≠ j →
        partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0)
    (hAdj : let V := localLiftA g * localCircuit w
      ∀ i j : Bus B, i ≠ j →
        partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0) :
    Is3B3T4AGen ctx (w ++ [.siteA g]) u := by
  let W := localCircuit w
  let W' := localCircuit (w.map LocalLetter.swap)
  have hW := localCircuit_mem_G_of_3B3 ctx w hMem
  have hWr : W * Wᴴ = 1 := (ctx.hG_unit _ hW).2
  have hWr' : W' * W'ᴴ = 1 :=
    (ctx.swap.hG_unit _ (localCircuit_mem_G_of_3B3 ctx.swap _ (admitted_word_swap ctx w hMem))).2
  -- Locate a column `u'` touching `P₀.partner`:
  obtain ⟨u', hu'⟩ : ∃ t, columnBlock W P₀.partner t ≠ 0 := by
    by_contra! hz
    have he := congrFun (congrFun hWr ((0, 0), P₀.partner)) ((0, 0), P₀.partner)
    have hz' (x : Whole (Bus B)) : W ((0, 0), P₀.partner) x = 0 := congrFun (congrFun (hz x.2) (0, 0)) x.1
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hz'] at he
  have hPB' : Is3B3PairFixedB ctx w u' :=
    r3_3B3_pairFixedB_3c_same_rival_is_pairFixedB ctx H hH hDiag hNe hKern c₀ hCard hEqA hSliceA
      hSliceB w hMem hPair g hg S hS u m₀ m₁ v U J L₀ L₁ hm hvu hU hJ hComp hu hv P₀ P₁ hExt₀
      hExt₁ hSameC hAdj u' hu'
  obtain ⟨r₀, r₁, v', U', J', K₀, K₁, hrne, hv'u', hU', hJ', hComp', _, hu'W, hv'W⟩ := hPB'
  -- Since `P₀.partner ≠ P₁.partner` (different packets!) and BOTH touch `u'` (by `hSameRival`),
  -- `{r₀, r₁} = {P₀.partner, P₁.partner}`!
  have hTargDisj (d₀ d₁ : Qubit) : P₀.target d₀ ≠ P₁.target d₁ := by
    intro hEq
    have hNZ1 : g (P₁.color, P₁.target d₁) (d₁, m₁) ≠ 0 := by
      rw [P₁.leftColumn]; simp [phase_ne_zero' (P₁.leftUnit d₁)]
    rw [← hEq] at hNZ1
    have hr := P₀.row d₀ P₁.color d₁ m₁
    simp [hm.symm, hExt₀.symm] at hr; exact hNZ1 hr
  have hlne : P₀.partner ≠ P₁.partner := by
    intro hEq
    have hNZ0 : g (1 - P₀.color, P₀.target 0) (0, P₀.partner) ≠ 0 := by
      rw [P₀.rightColumn]; simp [phase_ne_zero' (P₀.rightUnit 0)]
    rw [hEq, P₁.rightColumn] at hNZ0
    simp [hTargDisj 0 0] at hNZ0
  have hu'0' : columnBlock W' P₀.partner u' ≠ 0 := mt (columnBlock_swap_eq_zero_iff w P₀.partner u').mp hu'
  have hu'1' : columnBlock W' P₁.partner u' ≠ 0 :=
    mt (columnBlock_swap_eq_zero_iff w P₁.partner u').mp (mt (hSameRival u').mpr hu')
  have hInR (k : Bus B) (hk : columnBlock W' k u' ≠ 0) : k = r₀ ∨ k = r₁ := by
    by_contra! hne
    exact hk (columnBlock_eq_zero_of_entries fun ⟨b, a⟩ p => by simp [W', hu'W, hne.1, hne.2])
  -- Orient `(K₀', K₁', J'')` so row 0 is `P₀.partner` and row 1 is `P₁.partner`:
  have hOrientR : ∃ (J'' : CMatrix Qubit Qubit) (K₀' K₁' : Matrix Qubit Path ℂ),
      J''ᴴ * J'' = 1 ∧ K₀'ᴴ * K₀' + K₁'ᴴ * K₁' = 1 ∧
      (∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, u') =
        if k = P₀.partner then U' b 0 * K₀' a p else if k = P₁.partner then U' b 0 * K₁' a p else 0) ∧
      (∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, v') =
        if k = P₀.partner then U' b 1 * (J'' * K₀') a p else if k = P₁.partner then -(U' b 1 * (J'' * K₁') a p) else 0) := by
    rcases hInR P₀.partner hu'0' with h0 | h0 <;> rcases hInR P₁.partner hu'1' with h1 | h1
    · exact (hlne (h0.trans h1.symm)).elim
    · rw [← h0, ← h1] at hu'W hv'W; exact ⟨J', K₀, K₁, hJ', hComp', hu'W, hv'W⟩
    · rw [← h1, ← h0] at hu'W hv'W
      refine ⟨-J', K₁, K₀, by simp [hJ'], by rwa [add_comm], ?_, ?_⟩
      · intro b a k p; rw [hu'W]; by_cases ha : k = P₀.partner <;> by_cases hb : k = P₁.partner <;>
          simp [ha, hb, hlne, hlne.symm]
      · intro b a k p; rw [hv'W]; by_cases ha : k = P₀.partner <;> by_cases hb : k = P₁.partner <;>
          simp [ha, hb, hlne, hlne.symm, Matrix.neg_mul, Matrix.neg_apply]
    · exact (hlne (h0.trans h1.symm)).elim
  obtain ⟨J'', K₀', K₁', hJ'', hComp'', hu'W', hv'W'⟩ := hOrientR
  obtain ⟨hL₀, hL₁, _, _⟩ := pair_leg_coisometries L₀ L₁ hComp
  obtain ⟨hK₀', hK₁', _, _⟩ := pair_leg_coisometries K₀' K₁' hComp''
  -- Build the exact inputs for `r3_3B3_pairedB_exterior_rectangle` (`Master.lean:2855`)!
  let mMap : Path → Bus B
    | (0, 0) => m₀
    | (0, 1) => m₁
    | (1, 0) => P₀.partner
    | (1, 1) => P₁.partner
  let nMap : Path → Bus B
    | (0, d) => P₀.target d
    | (1, d) => P₁.target d
  let QMap : Path → Bus B
    | (0, 0) => u
    | (0, 1) => v
    | (1, 0) => u'
    | (1, 1) => v'
  have hmInj : Function.Injective mMap := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ he
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [mMap, hm, hm.symm, P₀.different, P₀.different.symm, P₁.different, P₁.different.symm,
        hExt₀, hExt₀.symm, hExt₁, hExt₁.symm, hlne, hlne.symm] at he ⊢
  have hnInj : Function.Injective nMap := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ he
    fin_cases a1 <;> fin_cases a2
    · exact Prod.ext rfl (P₀.distinct he)
    · exact (hTargDisj b1 b2 he).elim
    · exact (hTargDisj b2 b1 he.symm).elim
    · exact Prod.ext rfl (P₁.distinct he)
  -- Distinctness of `{u, v}` from `{u', v'}`:
  have hUV_disj : u' ≠ u ∧ u' ≠ v ∧ v' ≠ u ∧ v' ≠ v := by
    have hDisj0 (t : Bus B) (ht : t = u ∨ t = v) : columnBlock W' P₀.partner t = 0 := by
      apply columnBlock_eq_zero_of_entries; rintro ⟨b, a⟩ p
      rcases ht with rfl | rfl
      · simp [W', hu, P₀.different, hExt₀]
      · simp [W', hv, P₀.different, hExt₀]
    have hv'0' : columnBlock W' P₀.partner v' ≠ 0 := by
      intro hz
      obtain ⟨b1, hb1⟩ : ∃ b, U' b 1 ≠ 0 := by by_contra! h'; exact unitary_column_ne_zero U' hU' 1 (funext h')
      have hJKr : (J'' * K₀') * (J'' * K₀')ᴴ = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K₀' K₀'ᴴ, hK₀',
          Matrix.one_mul, mul_eq_one_comm.mp hJ'']
      obtain ⟨a0, p0, hap⟩ : ∃ a p, (J'' * K₀') a p ≠ 0 := by
        by_contra! h'; have h1 := congrFun (congrFun hJKr 0) 0
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h'] at h1
      have he := congrFun (congrFun hz (b1, a0)) p0
      change W' ((b1, a0), P₀.partner) (p0, v') = 0 at he
      rw [show W' ((b1, a0), P₀.partner) (p0, v') = U' b1 1 * (J'' * K₀') a0 p0 by simp [W', hv'W']] at he
      exact mul_ne_zero hb1 hap he
    exact ⟨fun h => hu'0' (h ▸ hDisj0 u (Or.inl rfl)),
           fun h => hu'0' (h ▸ hDisj0 v (Or.inr rfl)),
           fun h => hv'0' (h ▸ hDisj0 u (Or.inl rfl)),
           fun h => hv'0' (h ▸ hDisj0 v (Or.inr rfl))⟩
  have hQInj : Function.Injective QMap := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ he
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [QMap, hvu, hvu.symm, hv'u', hv'u'.symm, hUV_disj.1, hUV_disj.1.symm,
        hUV_disj.2.1, hUV_disj.2.1.symm, hUV_disj.2.2.1, hUV_disj.2.2.1.symm,
        hUV_disj.2.2.2, hUV_disj.2.2.2.symm] at he ⊢
  let Fmap : Qubit → CMatrix Qubit Qubit := fun e => if e = 0 then U else U'
  have hFmap : ∀ e, (Fmap e)ᴴ * Fmap e = 1 ∧ Fmap e * (Fmap e)ᴴ = 1 := fun e => by
    fin_cases e
    · exact ⟨hU, mul_eq_one_comm.mp hU⟩
    · exact ⟨hU', mul_eq_one_comm.mp hU'⟩
  -- Build the 4 unitary `Path × Path` matrices `Lmap q`:
  let stackL (A₀ A₁ : Matrix Qubit Path ℂ) : CMatrix Path Path :=
    Matrix.of fun p r => if p.1 = 0 then A₀ p.2 (r.2, r.1) else A₁ p.2 (r.2, r.1)
  have hStackUnit (A₀ A₁ : Matrix Qubit Path ℂ) (hC : A₀ᴴ * A₀ + A₁ᴴ * A₁ = 1) :
      stackL A₀ A₁ * (stackL A₀ A₁)ᴴ = 1 := by
    obtain ⟨h0, h1, h01, _⟩ := pair_leg_coisometries A₀ A₁ hC
    ext ⟨i1, a1⟩ ⟨i2, a2⟩
    simp only [stackL, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have hEqSum (f : Path → ℂ) : (∑ r : Path, f (r.2, r.1)) = ∑ r : Path, f r :=
      Fintype.sum_equiv (Equiv.prodComm Qubit Qubit) (fun r => f (r.2, r.1)) f fun _ => rfl
    fin_cases i1 <;> fin_cases i2 <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero]
    · rw [hEqSum (fun r => A₀ a1 r * star (A₀ a2 r))]
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun h0 a1) a2
    · rw [hEqSum (fun r => A₀ a1 r * star (A₁ a2 r))]
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Prod.mk.injEq] using congrFun (congrFun h01 a1) a2
    · rw [hEqSum (fun r => A₁ a1 r * star (A₀ a2 r))]
      have h10 : A₁ * A₀ᴴ = 0 := by
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose h01
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Prod.mk.injEq] using congrFun (congrFun h10 a1) a2
    · rw [hEqSum (fun r => A₁ a1 r * star (A₁ a2 r))]
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun h1 a1) a2
  let Lmap : Path → CMatrix Path Path
    | (0, 0) => stackL L₀ L₁
    | (0, 1) => stackL (J * L₀) (-(J * L₁))
    | (1, 0) => stackL K₀' K₁'
    | (1, 1) => stackL (J'' * K₀') (-(J'' * K₁'))
  have hLmap : ∀ q, Lmap q * (Lmap q)ᴴ = 1 := by
    rintro ⟨e, f⟩; fin_cases e <;> fin_cases f
    · exact hStackUnit L₀ L₁ hComp
    · apply hStackUnit
      simpa only [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul] using hComp
    · exact hStackUnit K₀' K₁' hComp''
    · apply hStackUnit
      simpa only [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc J''ᴴ J'', hJ'', Matrix.one_mul] using hComp''
  have hOld : ∀ (q : Path) (a b : Qubit) (k : Bus B) (r : Path),
      localCircuit w ((a, b), k) (r, QMap q) =
        if k = mMap (q.1, 0) then Fmap q.1 b q.2 * Lmap q (0, a) r
        else if k = mMap (q.1, 1) then Fmap q.1 b q.2 * Lmap q (1, a) r else 0 := by
    rintro ⟨e, f⟩ a b k r
    rw [← localCircuit_swap_entry w a b k (QMap (e, f)) r]
    fin_cases e <;> fin_cases f
    · simpa [QMap, mMap, Fmap, Lmap, stackL] using hu b a k (r.2, r.1)
    · simpa [QMap, mMap, Fmap, Lmap, stackL, mul_neg] using hv b a k (r.2, r.1)
    · simpa [QMap, mMap, Fmap, Lmap, stackL] using hu'W' b a k (r.2, r.1)
    · simpa [QMap, mMap, Fmap, Lmap, stackL, mul_neg] using hv'W' b a k (r.2, r.1)
  have hOldSat : ∀ (p : Path) (t : Bus B), (∀ q, t ≠ QMap q) →
      ∀ a b r, localCircuit w ((a, b), mMap p) (r, t) = 0 := by
    rintro ⟨e, f⟩ t ht a b r
    have h0 : columnBlock W (mMap (e, f)) t = 0 := by
      apply (columnBlock_swap_eq_zero_iff w (mMap (e, f)) t).mp
      fin_cases e <;> fin_cases f
      · exact paired_on_row_saturation (w.map LocalLetter.swap) hWr' m₀ u v hvu U J L₀ hU hJ hL₀
          (fun b' a' p' => by simp [hu]) (fun b' a' p' => by simp [hv]) t (ht (0, 0)) (ht (0, 1))
      · exact paired_on_row_saturation (w.map LocalLetter.swap) hWr' m₁ u v hvu U (-J) L₁ hU (by simp [hJ]) hL₁
          (fun b' a' p' => by simp [hu, hm.symm]) (fun b' a' p' => by simp [hv, hm.symm, Matrix.neg_mul, Matrix.neg_apply])
          t (ht (0, 0)) (ht (0, 1))
      · exact paired_on_row_saturation (w.map LocalLetter.swap) hWr' P₀.partner u' v' hv'u' U' J'' K₀' hU' hJ'' hK₀'
          (fun b' a' p' => by simp [hu'W']) (fun b' a' p' => by simp [hv'W']) t (ht (1, 0)) (ht (1, 1))
      · exact paired_on_row_saturation (w.map LocalLetter.swap) hWr' P₁.partner u' v' hv'u' U' (-J'') K₁' hU' (by simp [hJ'']) hK₁'
          (fun b' a' p' => by simp [hu'W', hlne.symm]) (fun b' a' p' => by simp [hv'W', hlne.symm, Matrix.neg_mul, Matrix.neg_apply])
          t (ht (1, 0)) (ht (1, 1))
    exact congrFun (congrFun h0 (a, b)) r
  let φMap : Path → ℂ
    | (0, d) => P₀.leftPhase d
    | (1, d) => P₁.leftPhase d
  let ψMap : Path → ℂ
    | (0, d) => P₀.rightPhase d
    | (1, d) => P₁.rightPhase d
  have hφMap : ∀ p, φMap p * star (φMap p) = 1 := by
    rintro ⟨e, d⟩; fin_cases e
    · exact P₀.leftUnit d
    · exact P₁.leftUnit d
  have hψMap : ∀ p, ψMap p * star (ψMap p) = 1 := by
    rintro ⟨e, d⟩; fin_cases e
    · exact P₀.rightUnit d
    · exact P₁.rightUnit d
  have hRowMap : ∀ p : Path, Is3B3ASplitOutput g (nMap p) (mMap (0, p.1)) (mMap (1, p.1))
      P₀.color p.2 (φMap p) (ψMap p) := by
    rintro ⟨e, d⟩; fin_cases e
    · exact P₀.row d
    · simpa only [hSameC] using P₁.row d
  have hOutMap : ∀ k, (∀ p, k ≠ nMap p) → ∀ p a d, g (a, k) (d, mMap p) = 0 := by
    intro k hk ⟨e, f⟩ a d
    fin_cases e <;> fin_cases f
    · rw [P₀.leftColumn]; simp [hk (0, d), nMap]
    · rw [P₁.leftColumn]; simp [hk (1, d), nMap]
    · rw [P₀.rightColumn]; simp [hk (0, d), nMap]
    · rw [P₁.rightColumn]; simp [hk (1, d), nMap]
  exact r3_3B3_pairedB_exterior_rectangle ctx hEqA hSliceB w g u mMap nMap QMap hmInj hnInj hQInj
    rfl P₀.color Fmap hFmap Lmap hLmap hOld hOldSat φMap ψMap hφMap hψMap hRowMap hOutMap
    (fun q q' hqq => hFwd (QMap q) (QMap q') (fun h => hqq (hQInj h)))
    (fun p p' hpp => hAdj (nMap p) (nMap p') (fun h => hpp (hnInj h)))

/-! ## Section 4: Unconditional `4bB-re` Internal `T4BGen` Re-Merge Constructor (`T4B → PairFixedB`) -/

/-- **Unconditional `4bB-re` Constructor (`T4BGen` + Internal Split → `PairFixedB`):**
When an admitted `siteA` split gate `g` internally pairs the four rows `m (0, 0) ↔ m (0, 1)`
(`P₀`) and `m (1, 0) ↔ m (1, 1)` (`P₁`) of a `T4BGen` tile whose Alice frames `VA 0, VA 1`
select computational color `d₀` on column `f = 0` (`VA e (1 - d₀) 0 = 0`), column `u = Q (0, 0)`
re-merges cleanly into a two-leg `Is3B3PairFixedB ctx (w ++ [.siteA g]) u` tile with signed
partner `v = Q (1, 0)` and Bob unitary `UB`! -/
theorem r3_3B3_T4BGen_siteA_internal_remerge_pairFixedB (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (u : Bus B) (m Q : Path → Bus B)
    (hm : Function.Injective m) (hQ : Function.Injective Q) (hQu : Q (0, 0) = u)
    (UB : CMatrix Qubit Qubit) (hUBl : UBᴴ * UB = 1)
    (VA : Qubit → CMatrix Qubit Qubit) (hVA : ∀ e, (VA e)ᴴ * VA e = 1 ∧ VA e * (VA e)ᴴ = 1)
    (Ψ : CMatrix Path Path) (hΨl : Ψᴴ * Ψ = 1)
    (φ : Path → Path → ℂ) (hφ : ∀ q p, φ q p * star (φ q p) = 1)
    (hIn : ∀ q p : Path, ∀ b a : Qubit, ∀ r : Path,
      localCircuit (w.map LocalLetter.swap) ((b, a), m p) (r, Q q) =
        UB b q.1 * VA q.1 a q.2 * φ q p * Ψ p r)
    (hOut : ∀ (q : Path) (k : Bus B), (∀ p, k ≠ m p) → ∀ b a : Qubit, ∀ r : Path,
      localCircuit (w.map LocalLetter.swap) ((b, a), k) (r, Q q) = 0)
    (g : SiteGate B)
    (P₀ : R3SplitPacket g (m (0, 0))) (P₁ : R3SplitPacket g (m (1, 0)))
    (hPart0 : P₀.partner = m (0, 1)) (hPart1 : P₁.partner = m (1, 1))
    (d₀ : Qubit) (hVA0 : ∀ e, VA e (1 - d₀) 0 = 0)
    -- Two-leg phase sign matching between `Q (0, 0)` and `Q (1, 0)` (holds automatically for `4bB-re`):
    (J : CMatrix Qubit Qubit) (hJ : Jᴴ * J = 1)
    (hLeg0 : ∀ a r,
      (if a = P₀.color then P₀.leftPhase d₀ * (VA 1 d₀ 0 * φ (1, 0) (0, 0) * Ψ (0, 0) r)
       else P₀.rightPhase d₀ * (VA 1 d₀ 0 * φ (1, 0) (0, 1) * Ψ (0, 1) r)) =
      ∑ x : Qubit, J a x *
        (if x = P₀.color then P₀.leftPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (0, 0) * Ψ (0, 0) r)
         else P₀.rightPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (0, 1) * Ψ (0, 1) r)))
    (hLeg1 : ∀ a r,
      (if a = P₁.color then P₁.leftPhase d₀ * (VA 1 d₀ 0 * φ (1, 0) (1, 0) * Ψ (1, 0) r)
       else P₁.rightPhase d₀ * (VA 1 d₀ 0 * φ (1, 0) (1, 1) * Ψ (1, 1) r)) =
      -(∑ x : Qubit, J a x *
        (if x = P₁.color then P₁.leftPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (1, 0) * Ψ (1, 0) r)
         else P₁.rightPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (1, 1) * Ψ (1, 1) r))))
    (hEqDens :
      let L₀ : Matrix Qubit Path ℂ := Matrix.of fun a r =>
        if a = P₀.color then P₀.leftPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (0, 0) * Ψ (0, 0) r)
        else P₀.rightPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (0, 1) * Ψ (0, 1) r)
      let L₁ : Matrix Qubit Path ℂ := Matrix.of fun a r =>
        if a = P₁.color then P₁.leftPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (1, 0) * Ψ (1, 0) r)
        else P₁.rightPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (1, 1) * Ψ (1, 1) r)
      L₀ * ctx.swap.ω.matrix * L₀ᴴ = L₁ * ctx.swap.ω.matrix * L₁ᴴ) :
    Is3B3PairFixedB ctx (w ++ [.siteA g]) u := by
  let W' := localCircuit (w.map LocalLetter.swap)
  let V' := localLiftB g * W'
  let n₀ := P₀.target d₀
  let n₁ := P₁.target d₀
  let v := Q (1, 0)
  have hvu : v ≠ u := fun h => by
    have hEq := hQ (h.trans hQu.symm); exact one_ne_zero (congrArg Prod.fst hEq)
  have hn : n₀ ≠ n₁ := by
    intro hEq
    have hNZ1 : g (P₁.color, n₁) (d₀, m (1, 0)) ≠ 0 := by
      rw [P₁.leftColumn]; simp [n₁, phase_ne_zero' (P₁.leftUnit d₀)]
    rw [← hEq] at hNZ1
    have hr := P₀.row d₀ P₁.color d₀ (m (1, 0))
    have hne0 : m (1, 0) ≠ m (0, 0) := fun h => one_ne_zero (congrArg Prod.fst (hm h))
    have hne1 : m (1, 0) ≠ P₀.partner := by rw [hPart0]; exact fun h => one_ne_zero (congrArg Prod.fst (hm h))
    simp [hne0, hne1] at hr; exact hNZ1 hr
  have hVA_unit (e : Qubit) : VA e d₀ 0 * star (VA e d₀ 0) = 1 := by
    have h1 := congrFun (congrFun (hVA e).1 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h1
    fin_cases d₀
    · have hz := hVA0 e; simp only [Fin.zero_eta, Fin.isValue, sub_zero] at hz ⊢
      simpa [hz, mul_comm] using h1
    · have hz := hVA0 e; simp only [Fin.mk_one, Fin.isValue, sub_self] at hz ⊢
      simpa [hz, mul_comm] using h1
  let L₀ : Matrix Qubit Path ℂ := Matrix.of fun a r =>
    if a = P₀.color then P₀.leftPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (0, 0) * Ψ (0, 0) r)
    else P₀.rightPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (0, 1) * Ψ (0, 1) r)
  let L₁ : Matrix Qubit Path ℂ := Matrix.of fun a r =>
    if a = P₁.color then P₁.leftPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (1, 0) * Ψ (1, 0) r)
    else P₁.rightPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (1, 1) * Ψ (1, 1) r)
  have hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1 := by
    ext r₁ r₂
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, L₀, L₁,
      Matrix.of_apply, Fin.sum_univ_two]
    have hRow0 :
        (star (if (0 : Qubit) = P₀.color then P₀.leftPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (0, 0) * Ψ (0, 0) r₁)
               else P₀.rightPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (0, 1) * Ψ (0, 1) r₁)) *
          (if (0 : Qubit) = P₀.color then P₀.leftPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (0, 0) * Ψ (0, 0) r₂)
           else P₀.rightPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (0, 1) * Ψ (0, 1) r₂))) +
        (star (if (1 : Qubit) = P₀.color then P₀.leftPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (0, 0) * Ψ (0, 0) r₁)
               else P₀.rightPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (0, 1) * Ψ (0, 1) r₁)) *
          (if (1 : Qubit) = P₀.color then P₀.leftPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (0, 0) * Ψ (0, 0) r₂)
           else P₀.rightPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (0, 1) * Ψ (0, 1) r₂))) =
        star (Ψ (0, 0) r₁) * Ψ (0, 0) r₂ + star (Ψ (0, 1) r₁) * Ψ (0, 1) r₂ := by
      have h1a := P₀.leftUnit d₀; have h1b := P₀.rightUnit d₀; have h1v := hVA_unit 0
      have h1p0 := hφ (0, 0) (0, 0); have h1p1 := hφ (0, 0) (0, 1)
      generalize P₀.color = c0
      fin_cases c0 <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, star_mul']
      · calc _ = (P₀.leftPhase d₀ * star (P₀.leftPhase d₀)) * (VA 0 d₀ 0 * star (VA 0 d₀ 0)) *
                   (φ (0, 0) (0, 0) * star (φ (0, 0) (0, 0))) * (star (Ψ (0, 0) r₁) * Ψ (0, 0) r₂) +
                 (P₀.rightPhase d₀ * star (P₀.rightPhase d₀)) * (VA 0 d₀ 0 * star (VA 0 d₀ 0)) *
                   (φ (0, 0) (0, 1) * star (φ (0, 0) (0, 1))) * (star (Ψ (0, 1) r₁) * Ψ (0, 1) r₂) := by ring
          _ = _ := by rw [h1a, h1b, h1v, h1p0, h1p1]; ring
      · calc _ = (P₀.rightPhase d₀ * star (P₀.rightPhase d₀)) * (VA 0 d₀ 0 * star (VA 0 d₀ 0)) *
                   (φ (0, 0) (0, 1) * star (φ (0, 0) (0, 1))) * (star (Ψ (0, 1) r₁) * Ψ (0, 1) r₂) +
                 (P₀.leftPhase d₀ * star (P₀.leftPhase d₀)) * (VA 0 d₀ 0 * star (VA 0 d₀ 0)) *
                   (φ (0, 0) (0, 0) * star (φ (0, 0) (0, 0))) * (star (Ψ (0, 0) r₁) * Ψ (0, 0) r₂) := by ring
          _ = _ := by rw [h1a, h1b, h1v, h1p0, h1p1]; ring
    have hRow1 :
        (star (if (0 : Qubit) = P₁.color then P₁.leftPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (1, 0) * Ψ (1, 0) r₁)
               else P₁.rightPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (1, 1) * Ψ (1, 1) r₁)) *
          (if (0 : Qubit) = P₁.color then P₁.leftPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (1, 0) * Ψ (1, 0) r₂)
           else P₁.rightPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (1, 1) * Ψ (1, 1) r₂))) +
        (star (if (1 : Qubit) = P₁.color then P₁.leftPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (1, 0) * Ψ (1, 0) r₁)
               else P₁.rightPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (1, 1) * Ψ (1, 1) r₁)) *
          (if (1 : Qubit) = P₁.color then P₁.leftPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (1, 0) * Ψ (1, 0) r₂)
           else P₁.rightPhase d₀ * (VA 0 d₀ 0 * φ (0, 0) (1, 1) * Ψ (1, 1) r₂))) =
        star (Ψ (1, 0) r₁) * Ψ (1, 0) r₂ + star (Ψ (1, 1) r₁) * Ψ (1, 1) r₂ := by
      have h1a := P₁.leftUnit d₀; have h1b := P₁.rightUnit d₀; have h1v := hVA_unit 0
      have h1p0 := hφ (0, 0) (1, 0); have h1p1 := hφ (0, 0) (1, 1)
      generalize P₁.color = c1
      fin_cases c1 <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, star_mul']
      · calc _ = (P₁.leftPhase d₀ * star (P₁.leftPhase d₀)) * (VA 0 d₀ 0 * star (VA 0 d₀ 0)) *
                   (φ (0, 0) (1, 0) * star (φ (0, 0) (1, 0))) * (star (Ψ (1, 0) r₁) * Ψ (1, 0) r₂) +
                 (P₁.rightPhase d₀ * star (P₁.rightPhase d₀)) * (VA 0 d₀ 0 * star (VA 0 d₀ 0)) *
                   (φ (0, 0) (1, 1) * star (φ (0, 0) (1, 1))) * (star (Ψ (1, 1) r₁) * Ψ (1, 1) r₂) := by ring
          _ = _ := by rw [h1a, h1b, h1v, h1p0, h1p1]; ring
      · calc _ = (P₁.rightPhase d₀ * star (P₁.rightPhase d₀)) * (VA 0 d₀ 0 * star (VA 0 d₀ 0)) *
                   (φ (0, 0) (1, 1) * star (φ (0, 0) (1, 1))) * (star (Ψ (1, 1) r₁) * Ψ (1, 1) r₂) +
                 (P₁.leftPhase d₀ * star (P₁.leftPhase d₀)) * (VA 0 d₀ 0 * star (VA 0 d₀ 0)) *
                   (φ (0, 0) (1, 0) * star (φ (0, 0) (1, 0))) * (star (Ψ (1, 0) r₁) * Ψ (1, 0) r₂) := by ring
          _ = _ := by rw [h1a, h1b, h1v, h1p0, h1p1]; ring
    rw [hRow0, hRow1]
    have hΨe := congrFun (congrFun hΨl r₁) r₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two] using hΨe
  have hV'_entry (b a : Qubit) (k : Bus B) (e : Qubit) (r : Path) :
      V' ((b, a), k) (r, Q (e, 0)) =
        ∑ p : Path, g (a, k) (d₀, m p) * (UB b e * VA e d₀ 0 * φ (e, 0) p * Ψ p r) := by
    change (localLiftB g * W') ((b, a), k) (r, Q (e, 0)) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    have hExpPath :
        (∑ j : Bus B, ∑ p : Path, localLiftB g ((b, a), k) (p, j) * W' (p, j) (r, Q (e, 0))) =
        ∑ j : Bus B, ∑ x : Qubit, ∑ y : Qubit,
          localLiftB g ((b, a), k) ((x, y), j) * W' ((x, y), j) (r, Q (e, 0)) :=
      Finset.sum_congr rfl fun j _ => Fintype.sum_prod_type _
    rw [hExpPath]
    have hBus : (∑ j : Bus B, ∑ x : Qubit, ∑ y : Qubit,
          localLiftB g ((b, a), k) ((x, y), j) * W' ((x, y), j) (r, Q (e, 0))) =
        ∑ p : Path, ∑ x : Qubit, ∑ y : Qubit,
          localLiftB g ((b, a), k) ((x, y), m p) * W' ((x, y), m p) (r, Q (e, 0)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image m))]
      · exact Finset.sum_image (fun _ _ _ _ he => hm he)
      · intro j _ hj
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        rw [show W' ((x, y), j) (r, Q (e, 0)) = 0 from
          hOut (e, 0) j (fun p hp => hj (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp.symm⟩)) x y r,
          mul_zero]
    rw [hBus]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single d₀]
      · simp [W', hIn]
      · intro y _ hyd
        have hy1 : y = 1 - d₀ := by
          have h : ∀ z w : Qubit, w ≠ z → w = 1 - z := by decide
          exact h d₀ y hyd
        subst hy1; simp [W', hIn, hVA0 e]
      · simp
    · intro x _ hxb; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hxb]
    · simp
  have hColEval (e : Qubit) (b a : Qubit) (k : Bus B) (r : Path) :
      V' ((b, a), k) (r, Q (e, 0)) =
        if k = n₀ then
          UB b e * (if a = P₀.color then P₀.leftPhase d₀ * (VA e d₀ 0 * φ (e, 0) (0, 0) * Ψ (0, 0) r)
                    else P₀.rightPhase d₀ * (VA e d₀ 0 * φ (e, 0) (0, 1) * Ψ (0, 1) r))
        else if k = n₁ then
          UB b e * (if a = P₁.color then P₁.leftPhase d₀ * (VA e d₀ 0 * φ (e, 0) (1, 0) * Ψ (1, 0) r)
                    else P₁.rightPhase d₀ * (VA e d₀ 0 * φ (e, 0) (1, 1) * Ψ (1, 1) r))
        else 0 := by
    rw [hV'_entry, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hc0 : a = 1 - P₀.color ↔ a ≠ P₀.color := by generalize P₀.color = c; fin_cases c <;> fin_cases a <;> decide
    have hc1 : a = 1 - P₁.color ↔ a ≠ P₁.color := by generalize P₁.color = c; fin_cases c <;> fin_cases a <;> decide
    rw [P₀.leftColumn, ← hPart0, P₀.rightColumn, P₁.leftColumn, ← hPart1, P₁.rightColumn]
    have hn' : P₀.target d₀ ≠ P₁.target d₀ := hn
    by_cases hk0 : k = n₀
    · subst hk0
      simp only [n₀, ↓reduceIte, hn', hc0, and_true, and_false]
      by_cases ha : a = P₀.color <;> simp [ha] <;> ring
    · by_cases hk1 : k = n₁
      · subst hk1
        simp only [n₁, hk0, hn'.symm, ↓reduceIte, hc1, and_true, and_false]
        by_cases ha : a = P₁.color <;> simp [ha] <;> ring
      · simp [n₀, n₁, hk0, hk1]
  refine ⟨n₀, n₁, v, UB, J, L₀, L₁, hn, hvu, hUBl, hJ, hComp, hEqDens, ?_, ?_⟩
  · intro b a k r
    simp only [List.map_append, List.map_cons, List.map_nil, LocalLetter.swap, localCircuit_append_siteB]
    change V' ((b, a), k) (r, u) = _
    rw [← hQu, hColEval 0 b a k r]
    by_cases hk0 : k = n₀
    · subst hk0; simp [L₀]
    · by_cases hk1 : k = n₁
      · subst hk1; simp [hk0, L₁]
      · simp [hk0, hk1]
  · intro b a k r
    simp only [List.map_append, List.map_cons, List.map_nil, LocalLetter.swap, localCircuit_append_siteB]
    change V' ((b, a), k) (r, v) = _
    rw [hColEval 1 b a k r]
    by_cases hk0 : k = n₀
    · subst hk0; simp only [↓reduceIte, Matrix.mul_apply, L₀, Matrix.of_apply]; rw [hLeg0 a r]
    · by_cases hk1 : k = n₁
      · subst hk1; simp only [hk0, ↓reduceIte, Matrix.mul_apply, L₁, Matrix.of_apply]; rw [hLeg1 a r]; ring
      · simp [hk0, hk1]

/-! ## Section 5: Strictly Reduced Residual Predicates & Master Native Consumer Assembly -/

/-- **Narrowed Pinching Residual (`Is3B3NarrowedPinchingResidualA`):**
After unconditionally discharging:
  - ALL `T1`-in-`c₀`, local-output-in-`c₀`, internal-split-in-`c₀`, and cross-tile-pair-edge cases
    (Module #121 `r3_3B3_mixedSplitPinchingA_of_exteriorLocked`),
  - ALL single-tile `|c₀| ≥ 3` forward components (`T4AGen` & `T4BGen`,
    `r3_3B3_siteA_forward_pinch_of_single_tile_component`), and
  - ALL all-`PairFixedA` forward components (`r3_3B3_siteA_forward_pinch_of_all_pairA_component`),
ONLY multi-tile forward components containing at least one fixed-Bob-ray vertex (`PairFixedB`,
`T4AGen`, or `T4BGen`) AND exterior-locked adjoint tile pairs remain! -/
def Is3B3NarrowedPinchingResidualA (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (c₀ : GraphComp H hH) : Prop :=
  ∀ w : List (LocalLetter B), Is3B3LegalWord ctx w → Is3B3PairWord ctx w →
    (¬ ∀ u, Is3B3T1 ctx w u) →
    ∀ g, localLiftA g ∈ ctx.G → (¬ IsR3SplitOrLocal g ∅) →
      ∀ S, IsR3SplitOrLocal g S →
      let W := localCircuit w
      let V := localLiftA g * W
      (((∀ u ∈ compSet H hH c₀, ¬ Is3B3T1 ctx w u) ∧
        (∃ u ∈ compSet H hH c₀, ∃ v ∈ compSet H hH c₀, ¬ SameTileCol W u v) ∧
        (∃ u ∈ compSet H hH c₀, ¬ Is3B3PairFixedA ctx w u)) →
        ∀ i j : Bus B, i ≠ j →
          partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0) ∧
      ((∃ m₀ l₀ : Bus B, DisjointTileRow W m₀ l₀ ∧
          ∀ i ∈ compSet H hH c₀,
            ∃ m ∈ S, ∃ P : R3SplitPacket g m, ∃ d : Qubit,
              i = P.target d ∧ DisjointTileRow W m P.partner ∧
              ((SameTileRow W m m₀ ∧ SameTileRow W P.partner l₀) ∨
               (SameTileRow W m l₀ ∧ SameTileRow W P.partner m₀))) →
        ∀ i j : Bus B, i ≠ j →
          partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0)

/-- **Narrowed Residual Column Premise (`Is3B3NarrowedSplitColumnResidualA`):**
After unconditionally discharging `3c-same` on ALL non-`PairFixedB` rivals AND ALL `SameTileRow`
(`2`-cycle) `PairFixedB` rivals (`r3_3B3_pairFixedB_3c_same_sameTile_to_T4AGen` via `Master.lean:2855`),
ONLY:
  (1a) `3c-same` with `DisjointTileRow W P₀.partner P₁.partner` (`2k`-cycle, `k ≥ 2`, where Phase 0A
       Suite 6 proved `hFwd = hAdj = 0` alone is insufficient without `InSignedPacketSpan ctx`!),
  (1b) `3c-oppC` at `Tr(L₀ ω_swap L₀ᴴ Jᴴ) = 0` (where Phase 0A Suite 2 confirmed multi-step orbit
       separation in `InSignedPacketSpan ctx`), and
  (2) genuinely split `T4AGen` / `T4BGen` columns
remain! -/
def Is3B3NarrowedSplitColumnResidualA (ctx : QuantumContext B) : Prop :=
  ∀ w : List (LocalLetter B), Is3B3LegalWord ctx w → Is3B3PairWord ctx w →
    (¬ ∀ u, Is3B3T1 ctx w u) →
    ∀ g, localLiftA g ∈ ctx.G → (¬ IsR3SplitOrLocal g ∅) →
      ∀ S, IsR3SplitOrLocal g S →
      let W := localCircuit w
      let V := localLiftA g * W
      (∀ i j : Bus B, i ≠ j →
        partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0) →
      (∀ i j : Bus B, i ≠ j →
        partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0) →
      ∀ u, ¬ Is3B3T1 ctx w u → ¬ Is3B3PairFixedA ctx w u → ¬ Is3B3InternalSplitColumnA ctx w g u →
        ((∃ (m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ),
            m₀ ≠ m₁ ∧ v ≠ u ∧ Uᴴ * U = 1 ∧ Jᴴ * J = 1 ∧
            L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1 ∧ L₀ * ctx.swap.ω.matrix * L₀ᴴ = L₁ * ctx.swap.ω.matrix * L₁ᴴ ∧
            (∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, u) =
              if k = m₀ then U b 0 * L₀ a p else if k = m₁ then U b 0 * L₁ a p else 0) ∧
            (∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, v) =
              if k = m₀ then U b 1 * (J * L₀) a p else if k = m₁ then -(U b 1 * (J * L₁) a p) else 0) ∧
            m₀ ∈ S ∧ m₁ ∈ S ∧
            (∃ (P₀ : R3SplitPacket g m₀) (P₁ : R3SplitPacket g m₁),
              P₀.partner ≠ m₁ ∧ P₁.partner ≠ m₀ ∧
              ((P₁.color = P₀.color ∧ DisjointTileRow W P₀.partner P₁.partner) ∨
               (P₁.color = 1 - P₀.color ∧ Matrix.trace (L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ) = 0)))) ∨
         ((Is3B3T4AGen ctx w u ∨ Is3B3T4AGen ctx.swap (w.map LocalLetter.swap) u) ∧
          ∃ k, columnBlock W k u ≠ 0 ∧ k ∈ S)) →
        Is3B3T1 ctx (w ++ [.siteA g]) u ∨
        Is3B3PairFixedA ctx (w ++ [.siteA g]) u ∨
        Is3B3PairFixedB ctx (w ++ [.siteA g]) u ∨
        Is3B3T4AGen ctx (w ++ [.siteA g]) u ∨
        Is3B3T4AGen ctx.swap ((w ++ [LocalLetter.siteA g]).map LocalLetter.swap) u

/-- **Pinching Narrowing Theorem (`Is3B3NarrowedPinchingResidualA → Is3B3ExteriorLockedPinchingA`):** -/
theorem r3_3B3_exteriorLockedPinchingA_of_narrowed (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0, b) (0, b') = ctx.ω.matrix (1, b) (1, b'))
    (hNarrow : Is3B3NarrowedPinchingResidualA ctx H hH c₀) :
    Is3B3ExteriorLockedPinchingA ctx H hH c₀ := by
  intro w hLegal hPair hMixed g hg hGenuine S hS
  obtain ⟨hFwdN, hAdjN⟩ := hNarrow w hLegal hPair hMixed g hg hGenuine S hS
  refine ⟨?_, hAdjN⟩
  intro hNoT1
  by_cases hSingle : ∀ u ∈ compSet H hH c₀, ∀ v ∈ compSet H hH c₀, SameTileCol (localCircuit w) u v
  · exact r3_3B3_siteA_forward_pinch_of_single_tile_component ctx H hH hDiag hNe hKern c₀ hCard
      w hLegal.1 hPair g hg hSingle
  · push_neg at hSingle
    by_cases hAllA : ∀ u ∈ compSet H hH c₀, Is3B3PairFixedA ctx w u
    · exact r3_3B3_siteA_forward_pinch_of_all_pairA_component ctx H hH hDiag hNe hKern c₀ hCard
        hEqA w hLegal.1 hPair hAllA g hg S hS
    · push_neg at hAllA
      exact hFwdN ⟨hNoT1, hSingle, hAllA⟩

/-- **Split-Column Narrowing Theorem (`Is3B3NarrowedSplitColumnResidualA → Is3B3SplitT4AndPairBExtResidualA`):** -/
theorem r3_3B3_splitT4AndPairBExtResidualA_of_narrowed (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0, b) (0, b') = ctx.ω.matrix (1, b) (1, b'))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (hNarrow : Is3B3NarrowedSplitColumnResidualA ctx) :
    Is3B3SplitT4AndPairBExtResidualA ctx := by
  intro w hLegal hPair hMixed g hg hGenuine S hS
  dsimp only; intro hFwd hAdj u hNotT1 hNotPA hNotInt hCase
  rcases hCase with
    ⟨m₀, m₁, v, U, J, L₀, L₁, hm, hvu, hU, hJ, hComp, hEq, hu, hv, hm₀, hm₁,
      P₀, P₁, hExt₀, hExt₁, hTrCond⟩ | hT4
  · by_cases hSameC : P₁.color = P₀.color
    · rcases r3_3B3_pairWord_row_supp_dichotomy ctx w hLegal.1 hPair P₀.partner P₁.partner with hSame | hDisj
      · exact Or.inr (Or.inr (Or.inr (Or.inl (r3_3B3_pairFixedB_3c_same_sameTile_to_T4AGen ctx H hH
          hDiag hNe hKern c₀ hCard hEqA hSliceA hSliceB w hLegal.1 hPair g hg S hS u m₀ m₁ v U J
          L₀ L₁ hm hvu hU hJ hComp hu hv P₀ P₁ hExt₀ hExt₁ hSameC hSame hFwd hAdj))))
      · exact hNarrow w hLegal hPair hMixed g hg hGenuine S hS hFwd hAdj u hNotT1 hNotPA hNotInt
          (Or.inl ⟨m₀, m₁, v, U, J, L₀, L₁, hm, hvu, hU, hJ, hComp, hEq, hu, hv, hm₀, hm₁,
            P₀, P₁, hExt₀, hExt₁, Or.inl ⟨hSameC, hDisj⟩⟩)
    · have hOpp : P₁.color = 1 - P₀.color := by
        generalize P₀.color = c0 at hSameC ⊢; generalize P₁.color = c1 at hSameC ⊢
        fin_cases c0 <;> fin_cases c1 <;> simp_all
      exact hNarrow w hLegal hPair hMixed g hg hGenuine S hS hFwd hAdj u hNotT1 hNotPA hNotInt
        (Or.inl ⟨m₀, m₁, v, U, J, L₀, L₁, hm, hvu, hU, hJ, hComp, hEq, hu, hv, hm₀, hm₁,
          P₀, P₁, hExt₀, hExt₁, Or.inr ⟨hOpp, hTrCond hOpp⟩⟩)
  · exact hNarrow w hLegal hPair hMixed g hg hGenuine S hS hFwd hAdj u hNotT1 hNotPA hNotInt (Or.inr hT4)

/-- **Strictly Reduced Native Headline Consumer (`V2.V.ROWS.Q.3.3B3`, Both Orientations):**
Calls `r3_3B3_pinchTile_not_gie` (`PinchTileClose3B3.lean:2216`) directly on `ctx` and `ctx.swap`,
discharging ALL single-tile & all-`PairFixedA` forward pinches AND ALL `3c-same` non-`PairB` &
`SameTileRow` `2`-cycle `PairB` columns unconditionally across arbitrary finite nonempty `B`
and BOTH faithful and singular rank-3 Eq–Eq `ω`! -/
theorem r3_3B3_finalClose_not_gie (m : Model) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0, b) (0, b') = ctx.ω.matrix (1, b) (1, b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a, 0) (a', 0) = ctx.ω.matrix (a, 1) (a', 1))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hPinchA : Is3B3NarrowedPinchingResidualA ctx H hH c₀)
    (hPinchB : Is3B3NarrowedPinchingResidualA ctx.swap H hH c₀)
    (hSplitA : Is3B3NarrowedSplitColumnResidualA ctx)
    (hSplitB : Is3B3NarrowedSplitColumnResidualA ctx.swap) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hSwap : ctx.swap.swap = ctx := by cases ctx; rfl
  have hKernSwap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0 :=
    fun X => (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)
  have hSliceA' : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.swap.ω.matrix := by
    rw [hSwap]; exact (hSliceA 1).mpr (by simp)
  exact r3_3B3_pinchTile_not_gie m ctx H hH hDiag hNe hKern c₀ hCard hEqA hEqB hSliceA hSliceB
    w hLeg hTerm ρ hρ hNative
    (r3_3B3_exteriorLockedPinchingA_of_narrowed ctx H hH hDiag hNe hKern c₀ hCard hEqA hPinchA)
    (r3_3B3_exteriorLockedPinchingA_of_narrowed ctx.swap H hH hDiag hNe hKernSwap c₀ hCard hEqB hPinchB)
    (r3_3B3_splitT4AndPairBExtResidualA_of_narrowed ctx H hH hDiag hNe hKern c₀ hCard hEqA hSliceA
      ((hSliceB 1).mpr (by simp)) hSplitA)
    (r3_3B3_splitT4AndPairBExtResidualA_of_narrowed ctx.swap H hH hDiag hNe hKernSwap c₀ hCard hEqB
      hSliceB hSliceA' hSplitB)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinalClose3B3

