import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinishAll
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PairAppend3B3

/-! # Two-Sided Pinching & Residual Tile Reconstruction (`V2.V.ROWS.Q.3.3B3`)

Mechanizes `ROUTE-B2-R3-3B3-TWO-SIDED-PINCHING-TILE-RECONSTRUCTION` on arbitrary
finite nonempty bus `B`, covering BOTH faithful and singular rank-3 Eq–Eq `ω`,
and directly targeting the two open premises `Is3B3MixedSplitPinchingA` and
`Is3B3ResidualSplitColumnsExceptPairA` of `r3_3B_full_word_ppt_of_pinching_and_remaining_tiles`
(`FinishAll.lean:2449`) on both site orientations (`ctx` and `ctx.swap`), wired into
the native verdict `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)`
(`PairAppend3B3.lean:421`).

## Main Unconditional Results
1. **Universal `Is3B3PairWord` Tile-Support Partition & Split-Gate Output Classification:**
   - `r3_3B3_pairWord_row_supp_dichotomy`: for ANY `Is3B3PairWord ctx w`, every two rows
     `m, l` of `localCircuit w` have either identical column support (same tile) or
     disjoint column support (different tiles).
   - `r3_3B3_splitOrLocal_output_classify`: every output label `i` of a unitary gate `g`
     with `IsR3SplitOrLocal g S` is either a local output (`m ∉ S`) or a split output
     (`i = P.target d` for some `m ∈ S`, `R3SplitPacket g m`).
   - `r3_3B3_pairFixed_cross_density_and_det_ne_zero`: wraps `r3_3B3_eq_omega_det_B_and_off_ne_zero`
     (`Full.lean:29450`) to exclude `L₀ * ω * L₁ᴴ = 0` and `det (L₀ * ω * L₀ᴴ) = 0` on the full
     faithful + singular rank-3 Eq–Eq domain.
   - `r3_3B3_siteA_forward_pinch_of_noncollinear_fixedB_rays` & `r3_3B3_siteA_forward_pinch_of_T4B_opposite_frames`:
     unconditional global `C_+ = 0` from any two `H`-incident columns with non-collinear Bob rays.

2. **Global Two-Sided Pinching (`C_- = 0`, `C_+ = 0`) & Isolated `deg_H = 1` Edges Outside `c₀`:**
   - `r3_3B3_siteA_adjoint_pinch_exterior_pair_locking`: proves that if `C_- ≠ 0`, then EVERY
     `i ∈ compSet H hH c₀` is an exterior split output and the ENTIRE component `c₀` (`|c₀| ≥ 3`)
     is locked onto a single unordered pair `{T₁, T₂}` of distinct old tiles (discharging ALL
     local-output, internal-split, `T1`, and cross-tile-pair cases unconditionally!).
   - `r3_3B3_siteA_adjoint_twin_term_zero_of_T4A`, `_of_T4B`, `_of_PairA`: unconditional
     vanishing of twin-edge adjoint contributions on `PairFixedA`, `T4AGen`, and `T4BGen`.
   - `r3_3B3_siteA_adjoint_pinch_of_PairA_locked_nonPairB`: unconditional `C_- = 0` whenever
     the locked exterior pair on `c₀` pairs `PairFixedA` with `PairFixedA`, `T4AGen`, or `T4BGen`.
   - `r3_3B3_isolated_edge_separated_of_global_pinches`: explicitly discharges isolated `deg_H = 1`
     edges outside `c₀` once global `C_+ = C_- = 0` is established on `c₀`.

3. **Residual Column Reconstruction (`Is3B3ResidualSplitColumnsExceptPairA`):**
   - `r3_3B3_pairFixedB_siteA_both_local_of_fwd`: unconditional tile-local transport of
     `PairFixedB` (`m₀ ∉ S, m₁ ∉ S`) inside a genuine split gate `g` from `hFwd` alone.
   - `r3_3B3_pairFixedB_siteA_asymmetric_impossible`: discharges `3b-comp` via `Master.lean:1448`.
   - `r3_3B3_pairFixedB_siteA_internal_of_adj`: discharges `3c-int` (INCLUDING `Tr(M Jᴴ) = 0`!)
     directly via `Master.lean:2603` using the full `4 × 4` matrix `R_-(n₀, n₁) = 0`.
   - `r3_3B3_pairFixedB_siteA_exterior_oppColor_impossible_of_trace_ne_zero`: exact closed-form
     Alice-block cancellation law discharging `3c-oppC` whenever `Tr(L₀ ω_swap L₀ᴴ Jᴴ) ≠ 0`.
   - `r3_3B3_T4AGen_siteA_all_local_of_fwd` & `r3_3B3_T4BGen_siteA_all_local_of_fwd`:
     unconditional tile-local transport of `T4AGen` and `T4BGen` (`∀ p, m p ∉ S`) inside
     a genuine split gate `g` from `hFwd` alone.

4. **Reduced Residual Assembly (`r3_3B3_pinchTile_not_gie`):**
   Assembles all discharged cases on BOTH site orientations (`ctx` and `ctx.swap`) directly
   into `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`, keeping
   only the genuinely open residual sub-obligations explicitly exposed (zero FS1 hiding).
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PinchTileClose3B3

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
open HeadlineShadowGQuantumB2R3PairAppend3B3

open private paired_on_row_saturation phase_neighbor_mem
  phase_component_not_matching split_packet_cross_labels exterior_pair_frame
  pair_frame_column_color
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3FinishAll
open private pair_leg_coisometries siteA_product_entry columnBlock_product
  columnBlock_eq_zero_of_entries forward_readout adjoint_readout component_incident
  finrank_of_equatorial_slice
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Master
open private conjugate_frames_of_cross unitary_column_ne_zero unitary_mul_left
  readout_two_labels readout_matrix_unit localCircuit_append_siteA localCircuit_append_siteB
  admitted_word_swap swap_matter_readout pairRayEmbedding_mul pairRayEmbedding_isometry
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond
open private siteA_mul_fixed_B from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Close

private abbrev Bus (B : Type) := Qubit × B
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Universal `Is3B3PairWord` Tile-Support Partition & Split-Gate Classification -/

/-- Public split-packet data for a split source label `m ∈ S` of an `IsR3SplitOrLocal` gate `g`. -/
structure R3SplitPacket (g : SiteGate B) (m : Bus B) where
  partner : Bus B
  different : partner ≠ m
  color : Qubit
  target : Qubit → Bus B
  distinct : Function.Injective target
  leftPhase : Qubit → ℂ
  rightPhase : Qubit → ℂ
  leftUnit : ∀ d, leftPhase d * star (leftPhase d) = 1
  rightUnit : ∀ d, rightPhase d * star (rightPhase d) = 1
  opposite : star (rightPhase 1) * leftPhase 1 = -(star (rightPhase 0) * leftPhase 0)
  leftColumn : ∀ a k d, g (a, k) (d, m) = if a = color ∧ k = target d then leftPhase d else 0
  rightColumn : ∀ a k d, g (a, k) (d, partner) = if a = 1 - color ∧ k = target d then rightPhase d else 0
  row : ∀ d, Is3B3ASplitOutput g (target d) m partner color d (leftPhase d) (rightPhase d)

private lemma phase_ne_zero' {z : ℂ} (hz : z * star z = 1) : z ≠ 0 := by
  intro h0; rw [h0, zero_mul] at hz; exact zero_ne_one hz

omit [Nonempty B] in
theorem r3_splitPacket (g : SiteGate B) (hgr : g * gᴴ = 1)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S) (m : Bus B) (hm : m ∈ S) :
    Nonempty (R3SplitPacket g m) := by
  obtain ⟨j, c, n₀, n₁, φ₀, φ₁, ψ₀, ψ₁, hjm, _, hn, hφ₀, hφ₁, hψ₀, hψ₁, hOpp, h₀, h₁, h'₀, h'₁⟩ :=
    hS.2 m hm
  let n (d : Qubit) := if d = 0 then n₀ else n₁
  let φ (d : Qubit) := if d = 0 then φ₀ else φ₁
  let ψ (d : Qubit) := if d = 0 then ψ₀ else ψ₁
  have hni : Function.Injective n := by
    intro d d' he
    fin_cases d <;> fin_cases d' <;> simp_all [n, hn.symm]
  have hd (a : Qubit) : a = 1 - c ↔ a ≠ c := by fin_cases a <;> fin_cases c <;> decide
  have hSat := (r3_3B2_g_row_sat g hgr S hS).2 m hm j c n₀ n₁ φ₀ φ₁ ψ₀ ψ₁
    hjm hn hφ₀ hφ₁ hψ₀ hψ₁ h₀ h₁ h'₀ h'₁
  refine ⟨⟨j, hjm, c, n, hni, φ, ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro d; fin_cases d <;> simpa [φ]
  · intro d; fin_cases d <;> simpa [ψ]
  · simpa [φ, ψ] using hOpp
  · intro a k d; fin_cases d
    · simpa [φ, n] using h₀ a k
    · simpa [φ, n] using h₁ a k
  · intro a k d; fin_cases d
    · simpa [ψ, n] using h'₀ a k
    · simpa [ψ, n] using h'₁ a k
  · intro d a x r
    by_cases hr : r = m
    · subst r; fin_cases d <;> fin_cases x <;> simp [n, φ, ψ, h₀, h₁, hn, hn.symm, hjm.symm]
    · by_cases hr' : r = j
      · subst r; fin_cases d <;> fin_cases x <;> simp [n, φ, ψ, h'₀, h'₁, hd, hn, hn.symm, hjm]
      · have hDest : n d = n₀ ∨ n d = n₁ := by fin_cases d <;> simp [n]
        rw [hSat a x (n d) r hDest hr hr']; simp [hr, hr']

omit [Nonempty B] in
private lemma localCircuit_swap_entry (w : List (LocalLetter B)) (a b : Qubit) (k u : Bus B) (p : Path) :
    localCircuit (w.map LocalLetter.swap) ((b, a), k) ((p.2, p.1), u) =
      localCircuit w ((a, b), k) (p, u) := by
  have h := congrFun (congrFun (localCircuit_swap w) ((b, a), k)) ((p.2, p.1), u)
  exact h.symm

omit [Nonempty B] in
private lemma columnBlock_swap_eq_zero_iff (w : List (LocalLetter B)) (k u : Bus B) :
    columnBlock (localCircuit (w.map LocalLetter.swap)) k u = 0 ↔
      columnBlock (localCircuit w) k u = 0 := by
  constructor <;> intro h
  · apply columnBlock_eq_zero_of_entries
    rintro ⟨a, b⟩ ⟨p1, p2⟩
    have he := congrFun (congrFun h (b, a)) (p2, p1)
    change localCircuit (w.map LocalLetter.swap) ((b, a), k) ((p2, p1), u) = 0 at he
    have hsw := localCircuit_swap_entry w a b k u (p1, p2)
    rwa [hsw] at he
  · apply columnBlock_eq_zero_of_entries
    rintro ⟨b, a⟩ ⟨p2, p1⟩
    have hsw := localCircuit_swap_entry w a b k u (p1, p2)
    rw [hsw]
    exact congrFun (congrFun h (a, b)) (p1, p2)

private lemma pairFixedA_col_block_ne_zero (_ctx : QuantumContext B) (w : List (LocalLetter B))
    (u m₀ m₁ : Bus B) (_v : Bus B) (U _J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ)
    (hm : m₀ ≠ m₁) (hU : Uᴴ * U = 1) (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hu : ∀ a b k p, localCircuit w ((a, b), k) (p, u) =
      if k = m₀ then U a 0 * L₀ b p else if k = m₁ then U a 0 * L₁ b p else 0) :
    columnBlock (localCircuit w) m₀ u ≠ 0 ∧ columnBlock (localCircuit w) m₁ u ≠ 0 := by
  obtain ⟨hL₀, hL₁, _, _⟩ := pair_leg_coisometries L₀ L₁ hComp
  obtain ⟨a0, ha0⟩ : ∃ a, U a 0 ≠ 0 := by
    by_contra! h; exact unitary_column_ne_zero U hU 0 (funext h)
  have hEx (L : Matrix Qubit Path ℂ) (hL : L * Lᴴ = 1) : ∃ b p, L b p ≠ 0 := by
    by_contra! h
    have h0 := congrFun (congrFun hL 0) 0
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h0
  obtain ⟨b0, p0, h0⟩ := hEx L₀ hL₀
  obtain ⟨b1, p1, h1⟩ := hEx L₁ hL₁
  constructor
  · intro hz
    have he := congrFun (congrFun hz (a0, b0)) p0
    change localCircuit w ((a0, b0), m₀) (p0, u) = 0 at he
    rw [hu, if_pos rfl] at he
    exact mul_ne_zero ha0 h0 he
  · intro hz
    have he := congrFun (congrFun hz (a0, b1)) p1
    change localCircuit w ((a0, b1), m₁) (p1, u) = 0 at he
    rw [hu, if_neg hm.symm, if_pos rfl] at he
    exact mul_ne_zero ha0 h1 he

private lemma t4AGen_row_sat_and_ne_zero (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hWr : localCircuit w * (localCircuit w)ᴴ = 1) (u : Bus B) (hT4 : Is3B3T4AGen ctx w u) :
    ∃ (m Q : Path → Bus B), Function.Injective m ∧ Function.Injective Q ∧ Q (0, 0) = u ∧
      (∀ p q, columnBlock (localCircuit w) (m p) (Q q) ≠ 0) ∧
      (∀ p t, (∀ q, t ≠ Q q) → columnBlock (localCircuit w) (m p) t = 0) ∧
      (∀ q k, (∀ p, k ≠ m p) → columnBlock (localCircuit w) k (Q q) = 0) := by
  obtain ⟨m, Q, UA, VB, Ψ, φ, hm, hQ, hQu, hUAl, hUAr, hVB, hΨl, hΨr, hφ, _, _, hIn, hOut⟩ := hT4
  refine ⟨m, Q, hm, hQ, hQu, ?_, ?_, ?_⟩
  · intro p q hz
    obtain ⟨a0, ha0⟩ : ∃ a, UA a q.1 ≠ 0 := by
      by_contra! h; exact unitary_column_ne_zero UA hUAl q.1 (funext h)
    obtain ⟨b0, hb0⟩ : ∃ b, VB q.1 b q.2 ≠ 0 := by
      by_contra! h; exact unitary_column_ne_zero (VB q.1) (hVB q.1).1 q.2 (funext h)
    obtain ⟨r0, hr0⟩ : ∃ r, Ψ p r ≠ 0 := by
      by_contra! h
      have h1 := congrFun (congrFun hΨr p) p
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
    have hφne : φ q p ≠ 0 := fun h0 => by
      have h1 := hφ q p; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have he := congrFun (congrFun hz (a0, b0)) r0
    change localCircuit w ((a0, b0), m p) (r0, Q q) = 0 at he
    rw [hIn] at he
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hb0) hφne) hr0 he
  · intro p t ht
    -- Row `(a, b), m p` has norm² = 1 from `hWr`; the 4 columns `Q q` already sum to norm² = 1!
    apply columnBlock_eq_zero_of_entries
    rintro ⟨a, b⟩ r
    have hRow1 := congrFun (congrFun hWr ((a, b), m p)) ((a, b), m p)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hRow1
    -- Sum of `|W((a,b), m p)(x, y)|^2` over `y ∈ image Q` equals 1:
    have hSumQ : ∑ q : Path, ∑ r' : Path,
        localCircuit w ((a, b), m p) (r', Q q) *
          star (localCircuit w ((a, b), m p) (r', Q q)) = 1 := by
      have hInner (q : Path) :
          ∑ r' : Path, localCircuit w ((a, b), m p) (r', Q q) *
            star (localCircuit w ((a, b), m p) (r', Q q)) =
          (UA a q.1 * star (UA a q.1)) * (VB q.1 b q.2 * star (VB q.1 b q.2)) := by
        have hΨ1 : ∑ r' : Path, Ψ p r' * star (Ψ p r') = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hΨr p) p
        calc
          _ = (UA a q.1 * star (UA a q.1)) * (VB q.1 b q.2 * star (VB q.1 b q.2)) *
                (φ q p * star (φ q p)) * ∑ r' : Path, Ψ p r' * star (Ψ p r') := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r' _ => ?_
            simp only [hIn, star_mul']; ring
          _ = (UA a q.1 * star (UA a q.1)) * (VB q.1 b q.2 * star (VB q.1 b q.2)) := by
            rw [hφ q p, hΨ1, mul_one, mul_one]
      simp_rw [hInner, Fintype.sum_prod_type]
      have hBsum (e : Qubit) : ∑ f : Qubit, VB e b f * star (VB e b f) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hVB e).2 b) b
      have hAsum : ∑ e : Qubit, UA a e * star (UA a e) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUAr a) a
      simp_rw [← Finset.mul_sum, hBsum, mul_one]
      exact hAsum
    have hRe := congrArg Complex.re hRow1
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hRe
    have hSplit :
        (∑ y : Bus B, ∑ r' : Path,
            (localCircuit w ((a, b), m p) (r', y) * star (localCircuit w ((a, b), m p) (r', y))).re) =
        (∑ y ∈ Finset.univ.image Q, ∑ r' : Path,
            (localCircuit w ((a, b), m p) (r', y) * star (localCircuit w ((a, b), m p) (r', y))).re) +
        (∑ y ∈ Finset.univ \ Finset.univ.image Q, ∑ r' : Path,
            (localCircuit w ((a, b), m p) (r', y) * star (localCircuit w ((a, b), m p) (r', y))).re) := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image Q))]
    have hReSumQ :
        (∑ y ∈ Finset.univ.image Q, ∑ r' : Path,
            (localCircuit w ((a, b), m p) (r', y) * star (localCircuit w ((a, b), m p) (r', y))).re) = 1 := by
      rw [Finset.sum_image (fun _ _ _ _ he => hQ he)]
      have h := congrArg Complex.re hSumQ
      simpa [Complex.re_sum] using h
    have hReFull :
        (∑ y : Bus B, ∑ r' : Path,
            (localCircuit w ((a, b), m p) (r', y) * star (localCircuit w ((a, b), m p) (r', y))).re) = 1 := by
      simpa [Complex.re_sum] using hRe
    have hRest0 :
        (∑ y ∈ Finset.univ \ Finset.univ.image Q, ∑ r' : Path,
            (localCircuit w ((a, b), m p) (r', y) * star (localCircuit w ((a, b), m p) (r', y))).re) = 0 := by
      linarith
    have hNonneg : ∀ y : Bus B, ∀ r' : Path,
        0 ≤ (localCircuit w ((a, b), m p) (r', y) * star (localCircuit w ((a, b), m p) (r', y))).re := fun y r' => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have htMem : t ∈ Finset.univ \ Finset.univ.image Q := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ t, ?_⟩
      intro hm'
      obtain ⟨q, _, hqt⟩ := Finset.mem_image.mp hm'
      exact ht q hqt.symm
    have hTerm0 : ∑ r' : Path,
        (localCircuit w ((a, b), m p) (r', t) * star (localCircuit w ((a, b), m p) (r', t))).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Finset.sum_nonneg fun r' _ => hNonneg y r').mp hRest0 t htMem
    have hEntry0 : (localCircuit w ((a, b), m p) (r, t) * star (localCircuit w ((a, b), m p) (r, t))).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hNonneg t r').mp hTerm0 r (Finset.mem_univ r)
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hEntry0
    exact hEntry0
  · intro q k hk
    exact columnBlock_eq_zero_of_entries fun ⟨a, b⟩ r => hOut q k hk a b r

/-- **Universal Rectangular Tile Row-Support Partition for `Is3B3PairWord`:**
For ANY `Is3B3PairWord ctx w`, every two output rows `m, l : Bus B` of `localCircuit w`
either belong to the exact same tile (identical column support) or belong to disjoint
tiles (disjoint column supports). -/
theorem r3_3B3_pairWord_row_supp_dichotomy (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w) (m l : Bus B) :
    (∀ t, columnBlock (localCircuit w) m t = 0 ↔ columnBlock (localCircuit w) l t = 0) ∨
    (∀ t, columnBlock (localCircuit w) m t = 0 ∨ columnBlock (localCircuit w) l t = 0) := by
  let W := localCircuit w
  have hWr : W * Wᴴ = 1 := (ctx.hG_unit _ (localCircuit_mem_G_of_3B3 ctx w hMem)).2
  have hWr' : localCircuit (w.map LocalLetter.swap) * (localCircuit (w.map LocalLetter.swap))ᴴ = 1 :=
    (ctx.swap.hG_unit _ (localCircuit_mem_G_of_3B3 ctx.swap _ (admitted_word_swap ctx w hMem))).2
  -- Show: if `∃ u, columnBlock W m u ≠ 0 ∧ columnBlock W l u ≠ 0`, then `m` and `l` share the exact same support!
  by_cases hShare : ∃ u, columnBlock W m u ≠ 0 ∧ columnBlock W l u ≠ 0
  · left
    obtain ⟨u, hm, hl⟩ := hShare
    rcases hPair u with hT1 | hPA | hPB | hT4A | hT4B
    · obtain ⟨k, U, _, hUr, hCol⟩ := hT1
      have hmk : m = k := by
        by_contra hn
        exact hm (columnBlock_eq_zero_of_entries fun p q => by simp [W, hCol, hn])
      have hlk : l = k := by
        by_contra hn
        exact hl (columnBlock_eq_zero_of_entries fun p q => by simp [W, hCol, hn])
      subst hmk hlk; intro t; rfl
    · obtain ⟨m₀, m₁, v, U, J, L₀, L₁, hmne, hvu, hU, hJ, hComp, _, hu, hv⟩ := hPA
      obtain ⟨hL₀, hL₁, _, _⟩ := pair_leg_coisometries L₀ L₁ hComp
      have hit (k : Bus B) (hk : columnBlock W k u ≠ 0) : k = m₀ ∨ k = m₁ := by
        by_contra! hn
        exact hk (columnBlock_eq_zero_of_entries fun ⟨a, b⟩ p => by simp [W, hu, hn.1, hn.2])
      have hSat (k : Bus B) (hk : k = m₀ ∨ k = m₁) :
          ∀ t, columnBlock W k t = 0 ↔ (t ≠ u ∧ t ≠ v) := by
        intro t
        have hSat0 := paired_on_row_saturation w hWr m₀ u v hvu U J L₀ hU hJ hL₀
          (fun a b p => by simp [hu]) (fun a b p => by simp [hv])
        have hSat1 := paired_on_row_saturation w hWr m₁ u v hvu U (-J) L₁ hU (by simp [hJ]) hL₁
          (fun a b p => by simp [hu, hmne.symm])
          (fun a b p => by simp [hv, hmne.symm, Matrix.neg_mul, Matrix.neg_apply])
        have hNZu := pairFixedA_col_block_ne_zero ctx w u m₀ m₁ v U J L₀ L₁ hmne hU hComp hu
        have hNZv : columnBlock W m₀ v ≠ 0 ∧ columnBlock W m₁ v ≠ 0 := by
          obtain ⟨a1, ha1⟩ : ∃ a, U a 1 ≠ 0 := by
            by_contra! h; exact unitary_column_ne_zero U hU 1 (funext h)
          have hJL (L : Matrix Qubit Path ℂ) (hL : L * Lᴴ = 1) : ∃ b p, (J * L) b p ≠ 0 := by
            have hJLr : (J * L) * (J * L)ᴴ = 1 := by
              rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L Lᴴ, hL,
                Matrix.one_mul, mul_eq_one_comm.mp hJ]
            by_contra! h
            have h0 := congrFun (congrFun hJLr 0) 0
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h0
          obtain ⟨b0, p0, h0⟩ := hJL L₀ hL₀
          obtain ⟨b1, p1, h1⟩ := hJL L₁ hL₁
          constructor
          · intro hz
            have he := congrFun (congrFun hz (a1, b0)) p0
            change localCircuit w ((a1, b0), m₀) (p0, v) = 0 at he
            rw [hv, if_pos rfl] at he
            exact mul_ne_zero ha1 h0 he
          · intro hz
            have he := congrFun (congrFun hz (a1, b1)) p1
            change localCircuit w ((a1, b1), m₁) (p1, v) = 0 at he
            rw [hv, if_neg hmne.symm, if_pos rfl] at he
            exact neg_ne_zero.mpr (mul_ne_zero ha1 h1) he
        rcases hk with rfl | rfl
        · constructor
          · intro hz; exact ⟨fun h => hNZu.1 (h ▸ hz), fun h => hNZv.1 (h ▸ hz)⟩
          · rintro ⟨htu, htv⟩; exact hSat0 t htu htv
        · constructor
          · intro hz; exact ⟨fun h => hNZu.2 (h ▸ hz), fun h => hNZv.2 (h ▸ hz)⟩
          · rintro ⟨htu, htv⟩; exact hSat1 t htu htv
      intro t
      rw [hSat m (hit m hm) t, hSat l (hit l hl) t]
    · obtain ⟨m₀, m₁, v, U, J, L₀, L₁, hmne, hvu, hU, hJ, hComp, _, hu, hv⟩ := hPB
      obtain ⟨hL₀, hL₁, _, _⟩ := pair_leg_coisometries L₀ L₁ hComp
      have hm' : columnBlock (localCircuit (w.map LocalLetter.swap)) m u ≠ 0 :=
        mt (columnBlock_swap_eq_zero_iff w m u).mp hm
      have hl' : columnBlock (localCircuit (w.map LocalLetter.swap)) l u ≠ 0 :=
        mt (columnBlock_swap_eq_zero_iff w l u).mp hl
      have hit (k : Bus B) (hk : columnBlock (localCircuit (w.map LocalLetter.swap)) k u ≠ 0) :
          k = m₀ ∨ k = m₁ := by
        by_contra! hn
        exact hk (columnBlock_eq_zero_of_entries fun ⟨a, b⟩ p => by simp [hu, hn.1, hn.2])
      have hSat (k : Bus B) (hk : k = m₀ ∨ k = m₁) :
          ∀ t, columnBlock (localCircuit (w.map LocalLetter.swap)) k t = 0 ↔ (t ≠ u ∧ t ≠ v) := by
        intro t
        have hSat0 := paired_on_row_saturation (w.map LocalLetter.swap) hWr' m₀ u v hvu U J L₀ hU hJ hL₀
          (fun a b p => by simp [hu]) (fun a b p => by simp [hv])
        have hSat1 := paired_on_row_saturation (w.map LocalLetter.swap) hWr' m₁ u v hvu U (-J) L₁
          hU (by simp [hJ]) hL₁
          (fun a b p => by simp [hu, hmne.symm])
          (fun a b p => by simp [hv, hmne.symm, Matrix.neg_mul, Matrix.neg_apply])
        have hNZu := pairFixedA_col_block_ne_zero ctx.swap (w.map LocalLetter.swap) u m₀ m₁ v
          U J L₀ L₁ hmne hU hComp hu
        have hNZv : columnBlock (localCircuit (w.map LocalLetter.swap)) m₀ v ≠ 0 ∧
            columnBlock (localCircuit (w.map LocalLetter.swap)) m₁ v ≠ 0 := by
          obtain ⟨a1, ha1⟩ : ∃ a, U a 1 ≠ 0 := by
            by_contra! h; exact unitary_column_ne_zero U hU 1 (funext h)
          have hJL (L : Matrix Qubit Path ℂ) (hL : L * Lᴴ = 1) : ∃ b p, (J * L) b p ≠ 0 := by
            have hJLr : (J * L) * (J * L)ᴴ = 1 := by
              rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L Lᴴ, hL,
                Matrix.one_mul, mul_eq_one_comm.mp hJ]
            by_contra! h
            have h0 := congrFun (congrFun hJLr 0) 0
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h0
          obtain ⟨b0, p0, h0⟩ := hJL L₀ hL₀
          obtain ⟨b1, p1, h1⟩ := hJL L₁ hL₁
          constructor
          · intro hz
            have he := congrFun (congrFun hz (a1, b0)) p0
            change localCircuit (w.map LocalLetter.swap) ((a1, b0), m₀) (p0, v) = 0 at he
            rw [hv, if_pos rfl] at he; exact mul_ne_zero ha1 h0 he
          · intro hz
            have he := congrFun (congrFun hz (a1, b1)) p1
            change localCircuit (w.map LocalLetter.swap) ((a1, b1), m₁) (p1, v) = 0 at he
            rw [hv, if_neg hmne.symm, if_pos rfl] at he
            exact neg_ne_zero.mpr (mul_ne_zero ha1 h1) he
        rcases hk with rfl | rfl
        · constructor
          · intro hz; exact ⟨fun h => hNZu.1 (h ▸ hz), fun h => hNZv.1 (h ▸ hz)⟩
          · rintro ⟨htu, htv⟩; exact hSat0 t htu htv
        · constructor
          · intro hz; exact ⟨fun h => hNZu.2 (h ▸ hz), fun h => hNZv.2 (h ▸ hz)⟩
          · rintro ⟨htu, htv⟩; exact hSat1 t htu htv
      intro t
      rw [← columnBlock_swap_eq_zero_iff w m t, ← columnBlock_swap_eq_zero_iff w l t,
        hSat m (hit m hm') t, hSat l (hit l hl') t]
    · obtain ⟨mF, QF, _, _, hQu, hNZ, hSat, hOut⟩ := t4AGen_row_sat_and_ne_zero ctx w hWr u hT4A
      have hInM : ∃ pm, m = mF pm := by
        by_contra! hn
        exact hm (hQu ▸ hOut (0, 0) m hn)
      have hInL : ∃ pl, l = mF pl := by
        by_contra! hn
        exact hl (hQu ▸ hOut (0, 0) l hn)
      obtain ⟨pm, rfl⟩ := hInM
      obtain ⟨pl, rfl⟩ := hInL
      intro t
      constructor <;> intro hz
      · by_cases hq : ∃ q, t = QF q
        · obtain ⟨q, rfl⟩ := hq; exact (hNZ pm q hz).elim
        · push_neg at hq; exact hSat pl t hq
      · by_cases hq : ∃ q, t = QF q
        · obtain ⟨q, rfl⟩ := hq; exact (hNZ pl q hz).elim
        · push_neg at hq; exact hSat pm t hq
    · obtain ⟨mF, QF, _, _, hQu, hNZ, hSat, hOut⟩ :=
        t4AGen_row_sat_and_ne_zero ctx.swap (w.map LocalLetter.swap) hWr' u hT4B
      have hm' : columnBlock (localCircuit (w.map LocalLetter.swap)) m u ≠ 0 :=
        mt (columnBlock_swap_eq_zero_iff w m u).mp hm
      have hl' : columnBlock (localCircuit (w.map LocalLetter.swap)) l u ≠ 0 :=
        mt (columnBlock_swap_eq_zero_iff w l u).mp hl
      have hInM : ∃ pm, m = mF pm := by
        by_contra! hn; exact hm' (hQu ▸ hOut (0, 0) m hn)
      have hInL : ∃ pl, l = mF pl := by
        by_contra! hn; exact hl' (hQu ▸ hOut (0, 0) l hn)
      obtain ⟨pm, rfl⟩ := hInM
      obtain ⟨pl, rfl⟩ := hInL
      intro t
      rw [← columnBlock_swap_eq_zero_iff w (mF pm) t, ← columnBlock_swap_eq_zero_iff w (mF pl) t]
      constructor <;> intro hz
      · by_cases hq : ∃ q, t = QF q
        · obtain ⟨q, rfl⟩ := hq; exact (hNZ pm q hz).elim
        · push_neg at hq; exact hSat pl t hq
      · by_cases hq : ∃ q, t = QF q
        · obtain ⟨q, rfl⟩ := hq; exact (hNZ pl q hz).elim
        · push_neg at hq; exact hSat pm t hq
  · right
    push_neg at hShare
    intro t
    by_cases hm : columnBlock W m t = 0
    · exact Or.inl hm
    · exact Or.inr (hShare t hm)

omit [Nonempty B] in
/-- **Universal Output Classification of `IsR3SplitOrLocal g S`:**
Every output mediator label `i : Bus B` of a unitary split-or-local gate `g` is
either the unique local destination of some `m ∉ S`, or one of the two split outputs
`P.target d` of some split packet `P` at `m ∈ S`. -/
theorem r3_3B3_splitOrLocal_output_classify (g : SiteGate B) (hgr : g * gᴴ = 1)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S) (i : Bus B) :
    (∃ m ∉ S, ∃ D : CMatrix Qubit Qubit, Dᴴ * D = 1 ∧ D * Dᴴ = 1 ∧
      ∀ a k d, g (a, k) (d, m) = if k = i then D a d else 0) ∨
    (∃ m ∈ S, ∃ P : R3SplitPacket g m, ∃ d : Qubit, i = P.target d) := by
  -- Since `g * gᴴ = 1`, row `(0, i)` has some nonzero entry `g (0, i) (d₀, m)`.
  obtain ⟨⟨d₀, m⟩, hNZ⟩ : ∃ x : Qubit × Bus B, g (0, i) x ≠ 0 := by
    by_contra! hz
    have h1 := congrFun (congrFun hgr (0, i)) (0, i)
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hz] at h1
  by_cases hm : m ∈ S
  · right
    obtain ⟨P⟩ := r3_splitPacket g hgr S hS m hm
    have hHit : 0 = P.color ∧ i = P.target d₀ := by
      by_contra hn
      exact hNZ (by rw [P.leftColumn, if_neg hn])
    exact ⟨m, hm, P, d₀, hHit.2⟩
  · left
    obtain ⟨n, D, hDl, hDr, hLoc⟩ := hS.1 m hm
    have hi : i = n := by
      by_contra hn
      exact hNZ (by rw [hLoc, if_neg hn])
    subst hi
    exact ⟨m, hm, D, hDl, hDr, hLoc⟩

/-- **Universal Equal-Leg Invertibility & Nonzero Cross-Density (`Full.lean:29450` Wrapper):**
For ANY equatorial density `ω` (`hEqA`, `hEqB`, `hSliceA`) and ANY complementary leg pair
`L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1` with `L₀ * ω * L₀ᴴ = L₁ * ω * L₁ᴴ`, BOTH:
  (1) `IsUnit (L₀ * ω * L₀ᴴ).det` (invertible `2×2` leg density!), AND
  (2) `L₀ * ω * L₁ᴴ ≠ 0` (nonzero cross-leg density — excluding `L₀ ω L₁ᴴ = 0` unconditionally!). -/
theorem r3_3B3_pairFixed_cross_density_and_det_ne_zero (ctx : QuantumContext B)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0, b) (0, b') = ctx.ω.matrix (1, b) (1, b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a, 0) (a', 0) = ctx.ω.matrix (a, 1) (a', 1))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (L₀ L₁ : Matrix Qubit Path ℂ)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hEq : L₀ * ctx.ω.matrix * L₀ᴴ = L₁ * ctx.ω.matrix * L₁ᴴ) :
    IsUnit (L₀ * ctx.ω.matrix * L₀ᴴ).det ∧ L₀ * ctx.ω.matrix * L₁ᴴ ≠ 0 := by
  obtain ⟨hL0r, hL1r, hL01, hLfull⟩ := pair_leg_coisometries L₀ L₁ hComp
  have hr3 := finrank_of_equatorial_slice ctx.ω.matrix hSliceA
  obtain ⟨hDet, hOff⟩ := r3_3B3_eq_omega_det_B_and_off_ne_zero ctx.ω.matrix ctx.ω.positive
    ctx.ω.trace_one hr3 hEqA hEqB L₀ L₁ hL0r hL1r hL01 hLfull hEq
  refine ⟨?_, hOff⟩
  rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
  exact hDet

/-- **Global Forward Pinching from ANY Two Non-Collinear Fixed-Bob-Ray Incident Columns:**
Because `localLiftA g` commutes with Bob, any column `u` with a fixed Bob ray `ψ_B` retains
that exact Bob ray in `V = localLiftA g * W`. If TWO `H`-incident columns `u₀, u₁` carry
non-collinear unit Bob rays `ψ₀, ψ₁`, then `P_B(ψ₀) * C_+ = C_+` and `P_B(ψ₁) * C_+ = C_+`
force `C_+ = 0` globally (even when `ψ₀` and `ψ₁` are NOT orthogonal!). -/
theorem r3_3B3_siteA_forward_pinch_of_noncollinear_fixedB_rays (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (V : Gate B) (hVG : V ∈ ctx.G)
    (u₀ u₁ v₀ v₁ : Bus B) (he₀ : H v₀ u₀ ≠ 0) (he₁ : H v₁ u₁ ≠ 0)
    (ψ₀ ψ₁ : Qubit → ℂ)
    (hN₀ : ∑ b : Qubit, ψ₀ b * star (ψ₀ b) = 1)
    (hN₁ : ∑ b : Qubit, ψ₁ b * star (ψ₁ b) = 1)
    (hNonCol : ψ₀ 0 * ψ₁ 1 - ψ₀ 1 * ψ₁ 0 ≠ 0)
    (F₀ F₁ : Bus B → Matrix Qubit Path ℂ)
    (h₀ : ∀ a b k p, V ((a, b), k) (p, u₀) = F₀ k a p * ψ₀ b)
    (h₁ : ∀ a b k p, V ((a, b), k) (p, u₁) = F₁ k a p * ψ₁ b) :
    ∀ i j : Bus B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  obtain ⟨C, _, hOff, _⟩ := r3_inStrictB2L_offdiag_herm ctx H hH hDiag hNe hKern V hVG
  have hColRange (u v : Bus B) (he : H v u ≠ 0) (ψ : Qubit → ℂ)
      (hN : ∑ b : Qubit, ψ b * star (ψ b) = 1)
      (F : Bus B → Matrix Qubit Path ℂ)
      (hF : ∀ a b k p, V ((a, b), k) (p, u) = F k a p * ψ b) :
      ∀ a b a' b', C (a, b) (a', b') =
        ψ b * ∑ c : Qubit, star (ψ c) * C (a, c) (a', b') := by
    have huv : u ≠ v := fun h => he (by simpa [h] using hDiag v)
    let P : CMatrix Path Path := Matrix.of fun p q =>
      if p.1 = q.1 then ψ p.2 * star (ψ q.2) else 0
    have hPV (k : Bus B) : P * columnBlock V k u = columnBlock V k u := by
      ext ⟨a, b⟩ r
      simp only [P, columnBlock, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, hF]
        calc ∑ c : Qubit, ψ b * star (ψ c) * (F k a r * ψ c)
            = F k a r * ψ b * ∑ c : Qubit, ψ c * star (ψ c) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          _ = F k a r * ψ b := by rw [hN, mul_one]
      · intro c _ hca; simp [Ne.symm hca]
      · simp
    have hPR : P * partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * Vᴴ) =
        partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * Vᴴ) := by
      rw [forward_readout, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [← Matrix.mul_assoc, hPV]
    rw [hOff u v huv, Matrix.mul_smul] at hPR
    have hPC : P * C = C := by
      have hS := congrArg (fun X : CMatrix Path Path => (H v u)⁻¹ • X) hPR
      dsimp only at hS
      rw [smul_smul, smul_smul, inv_mul_cancel₀ he, one_smul, one_smul] at hS
      exact hS
    intro a b a' b'
    have hEntry := congrFun (congrFun hPC (a, b)) (a', b')
    simp only [P, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type] at hEntry
    rw [Finset.sum_eq_single a] at hEntry
    · simp only [↓reduceIte] at hEntry
      rw [← hEntry, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    · intro c _ hca; simp [Ne.symm hca]
    · simp
  have hC0 := hColRange u₀ v₀ he₀ ψ₀ hN₀ F₀ h₀
  have hC1 := hColRange u₁ v₁ he₁ ψ₁ hN₁ F₁ h₁
  have hCzero : C = 0 := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    let α := ∑ c : Qubit, star (ψ₀ c) * C (a, c) (a', b')
    let β := ∑ c : Qubit, star (ψ₁ c) * C (a, c) (a', b')
    have e0 : ψ₀ 0 * α = ψ₁ 0 * β := (hC0 a 0 a' b').symm.trans (hC1 a 0 a' b')
    have e1 : ψ₀ 1 * α = ψ₁ 1 * β := (hC0 a 1 a' b').symm.trans (hC1 a 1 a' b')
    have hα0 : α = 0 := by
      have hdet : (ψ₀ 0 * ψ₁ 1 - ψ₀ 1 * ψ₁ 0) * α = 0 := by
        linear_combination ψ₁ 1 * e0 - ψ₁ 0 * e1
      exact (mul_eq_zero.mp hdet).resolve_left hNonCol
    rw [hC0 a b a' b', show (∑ c : Qubit, star (ψ₀ c) * C (a, c) (a', b')) = α from rfl, hα0, mul_zero]
    rfl
  intro i j hij
  rw [hOff i j hij, hCzero, smul_zero]

/-- **Unconditional Global Forward Pinching When `T4BGen` Has Incident Columns in Both `e = 0, 1`:**
Extends `r3_3B3_siteA_forward_pinch_of_T4B_component` (`FinishAll.lean:1092`) from whole-component
coverage to ANY two `H`-incident columns `Q (0, f₀)` and `Q (1, f₁)` (even `f₀ ≠ f₁`!). -/
theorem r3_3B3_siteA_forward_pinch_of_T4B_opposite_frames (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (m Q : Path → Bus B) (hm : Function.Injective m)
    (UB : CMatrix Qubit Qubit) (hUB : UBᴴ * UB = 1)
    (VA : Qubit → CMatrix Qubit Qubit) (Ψ : CMatrix Path Path) (φ : Path → Path → ℂ)
    (hIn : ∀ q p : Path, ∀ a b : Qubit, ∀ r : Path,
      localCircuit (w.map LocalLetter.swap) ((a, b), m p) (r, Q q) =
        UB a q.1 * VA q.1 b q.2 * φ q p * Ψ p r)
    (hOut : ∀ (q : Path) (k : Bus B), (∀ p, k ≠ m p) → ∀ a b r,
      localCircuit (w.map LocalLetter.swap) ((a, b), k) (r, Q q) = 0)
    (f₀ f₁ : Qubit) (v₀ v₁ : Bus B) (he₀ : H v₀ (Q (0, f₀)) ≠ 0) (he₁ : H v₁ (Q (1, f₁)) ≠ 0) :
    let V := localLiftA g * localCircuit w
    ∀ i j : Bus B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  let W := localCircuit w
  let V := localLiftA g * W
  have hVG : V ∈ ctx.G := ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)
  have hFix (e f : Qubit) : ∃ K : Bus B → Matrix Qubit Path ℂ,
      ∀ a b k p, V ((a, b), k) (p, Q (e, f)) = K k a p * UB b e := by
    let L (k : Bus B) : Matrix Qubit Path ℂ := Matrix.of fun a r =>
      ∑ p : Path, if k = m p then VA e a f * φ (e, f) p * Ψ p (r.2, r.1) else 0
    apply siteA_mul_fixed_B g W (Q (e, f)) (fun b => UB b e) L
    intro a b k ⟨r1, r2⟩
    by_cases hk : ∃ p, k = m p
    · obtain ⟨p, rfl⟩ := hk
      have he := hIn (e, f) p b a (r2, r1)
      have hsw := localCircuit_swap_entry w a b (m p) (Q (e, f)) (r1, r2)
      rw [hsw] at he
      change W ((a, b), m p) ((r1, r2), Q (e, f)) = _ at he
      rw [he]
      change _ = (∑ q : Path, if m p = m q then VA e a f * φ (e, f) q * Ψ q (r2, r1) else 0) * UB b e
      rw [Finset.sum_eq_single p]
      · simp; ring
      · intro q _ hqp; simp [Ne.symm hqp, hm.eq_iff]
      · simp
    · push_neg at hk
      have he := hOut (e, f) k hk b a (r2, r1)
      have hsw := localCircuit_swap_entry w a b k (Q (e, f)) (r1, r2)
      rw [hsw] at he
      change W ((a, b), k) ((r1, r2), Q (e, f)) = 0 at he
      rw [he]
      simp [L, hk]
  obtain ⟨K₀, hK₀⟩ := hFix 0 f₀
  obtain ⟨K₁, hK₁⟩ := hFix 1 f₁
  have hN (e : Qubit) : ∑ b : Qubit, UB b e * star (UB b e) = 1 := by
    have h := congrFun (congrFun hUB e) e
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using h
  have hDet : UB 0 0 * UB 1 1 - UB 1 0 * UB 0 1 ≠ 0 := by
    have h1 : (UBᴴ * UB).det = 1 := by rw [hUB, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_conjTranspose] at h1
    have hne : UB.det ≠ 0 := fun hz => by rw [hz, mul_zero] at h1; exact zero_ne_one h1
    rw [Matrix.det_fin_two] at hne
    intro hz; apply hne; linear_combination hz
  exact r3_3B3_siteA_forward_pinch_of_noncollinear_fixedB_rays ctx H hH hDiag hNe hKern V hVG
    (Q (0, f₀)) (Q (1, f₁)) v₀ v₁ he₀ he₁ (fun b => UB b 0) (fun b => UB b 1)
    (hN 0) (hN 1) hDet K₀ K₁ hK₀ hK₁

/-! ## Section 2: Global Adjoint Pinching (`C_- = 0`), Twin-Edge Vanishing & Isolated `deg_H = 1` Separation -/

/-- Two old rows `m, l` lie in the exact same rectangular tile of `W`. -/
def SameTileRow (W : Gate B) (m l : Bus B) : Prop :=
  ∀ t, columnBlock W m t = 0 ↔ columnBlock W l t = 0

/-- Two old rows `m, l` lie in disjoint rectangular tiles of `W`. -/
def DisjointTileRow (W : Gate B) (m l : Bus B) : Prop :=
  ∀ t, columnBlock W m t = 0 ∨ columnBlock W l t = 0

/-- **Universal Global Adjoint Pinching Reduction (`C_- = 0` or Single Exterior Tile-Pair Locking):**
For ANY mixed `Is3B3PairWord` prefix `w` and ANY admitted split-or-local `g`:
EITHER `C_- = 0` globally (every off-diagonal `R_-(i, j) = 0`),
OR EVERY `i ∈ compSet H hH c₀` is an exterior split output of `g` AND EVERY pair `i, j ∈ c₀`
splits the exact same unordered pair of distinct old tiles of `W` (so zero local outputs,
zero internal splits, zero `T1` rows, and zero cross-tile-pair edges can touch `c₀`!). -/
theorem r3_3B3_siteA_adjoint_pinch_exterior_pair_locking (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S) :
    let W := localCircuit w
    let V := localLiftA g * W
    (∀ i j : Bus B, i ≠ j →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0) ∨
    (∃ m₀ l₀ : Bus B, DisjointTileRow W m₀ l₀ ∧
      ∀ i ∈ compSet H hH c₀,
        ∃ m ∈ S, ∃ P : R3SplitPacket g m, ∃ d : Qubit,
          i = P.target d ∧ DisjointTileRow W m P.partner ∧
          ((SameTileRow W m m₀ ∧ SameTileRow W P.partner l₀) ∨
           (SameTileRow W m l₀ ∧ SameTileRow W P.partner m₀))) := by
  let W := localCircuit w
  let V := localLiftA g * W
  have hGr : g * gᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  by_cases hPinch : ∀ i j : Bus B, i ≠ j →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0
  · exact Or.inl hPinch
  · right
    -- Every `i ∈ compSet H hH c₀` must be an exterior split output:
    have hExtAll : ∀ i ∈ compSet H hH c₀,
        ∃ m ∈ S, ∃ P : R3SplitPacket g m, ∃ d : Qubit,
          i = P.target d ∧ DisjointTileRow W m P.partner := by
      intro i hi
      obtain ⟨j, hj⟩ := component_incident H hH c₀ (by omega) i hi
      have hij : i ≠ j := fun h => hj (by simpa [h] using hDiag j)
      rcases r3_3B3_splitOrLocal_output_classify g hGr S hS i with
        ⟨m, hm, D, _, hDr, hLoc⟩ | ⟨m, hm, P, d, rfl⟩
      · exfalso
        exact hPinch (r3_3B3_siteA_adjoint_pinch_of_local_output ctx H hH hDiag hNe hKern
          w hMem hPair g hg S hS m i j hm hij hj D hDr hLoc)
      · rcases r3_3B3_pairWord_row_supp_dichotomy ctx w hMem hPair m P.partner with hSame | hDisj
        · exfalso
          have hPhase : compOf H hH (P.target d) = c₀ := (Finset.mem_filter.mp hi).2
          have hTarget : P.target d = P.target 0 ∨ P.target d = P.target 1 := by
            fin_cases d <;> simp
          have hPhase0 : compOf H hH (P.target d) = c₀ := hPhase
          let n₀ := P.target d
          let n₁ := P.target (1 - d)
          have hIn : ∀ k, (k = n₀ ∨ k = n₁) → ∀ r, r ≠ m → r ≠ P.partner →
              ∀ a x, g (a, k) (x, r) = 0 := by
            intro k hk r hrm hrp a x
            rcases hk with rfl | rfl
            · have hr := P.row d a x r; simp [hrm, hrp] at hr; exact hr
            · have hr := P.row (1 - d) a x r; simp [hrm, hrp] at hr; exact hr
          have hOut : ∀ k, k ≠ n₀ → k ≠ n₁ → ∀ a x, g (a, k) (x, m) = 0 ∧ g (a, k) (x, P.partner) = 0 := by
            intro k hk0 hk1 a x
            have hk_ne : k ≠ P.target x := by
              intro he
              have hdx : x = d ∨ x = 1 - d := by fin_cases d <;> fin_cases x <;> decide
              rcases hdx with rfl | rfl
              · exact hk0 he
              · exact hk1 he
            constructor
            · rw [P.leftColumn]; simp [hk_ne]
            · rw [P.rightColumn]; simp [hk_ne]
          exact hPinch (r3_3B3_siteA_adjoint_pinch_of_internal_split ctx H hH hDiag hNe hKern
            c₀ hCard w hMem hPair g hg m P.partner n₀ n₁ P.different.symm hPhase0 hSame hIn hOut)
        · exact ⟨m, hm, P, d, rfl, hDisj⟩
    -- Edge locking: across any `H`-edge `i ~ j` in `c₀`, the unordered tile pair is invariant!
    have hEdgeLock : ∀ i ∈ compSet H hH c₀, ∀ j ∈ compSet H hH c₀,
        ∀ (mi mj : Bus B) (Pi : R3SplitPacket g mi) (Pj : R3SplitPacket g mj) (di dj : Qubit),
        i = Pi.target di → j = Pj.target dj →
        DisjointTileRow W mi Pi.partner → DisjointTileRow W mj Pj.partner →
        graphAdj H i j →
        ((SameTileRow W mi mj ∧ SameTileRow W Pi.partner Pj.partner) ∨
         (SameTileRow W mi Pj.partner ∧ SameTileRow W Pi.partner mj)) := by
      intro i _ j _ mi mj Pi Pj di dj hi hj hDi hDj hadj
      have hji : H j i ≠ 0 := (graphAdj_symm H hH hadj).2
      -- Helper: if `m_keep ∈ {mi, Pi.partner}` has a `SameTileRow` partner among `{mj, Pj.partner}`
      -- wait: directly show `SameTileRow W mi mj ∨ SameTileRow W mi Pj.partner` (else `single_old_row_edge` kills `C_- = 0`!)
      have hHits (m1 m2 : Bus B) (hR : ∀ a x r, g (a, i) (x, r) = 0 ∨ r = m1 ∨ r = m2)
          (hDis : DisjointTileRow W m1 m2) :
          (SameTileRow W m1 mj ∨ SameTileRow W m1 Pj.partner) := by
        by_contra hNeither
        push_neg at hNeither
        have hD1 : DisjointTileRow W m1 mj :=
          (r3_3B3_pairWord_row_supp_dichotomy ctx w hMem hPair m1 mj).resolve_left hNeither.1
        have hD2 : DisjointTileRow W m1 Pj.partner :=
          (r3_3B3_pairWord_row_supp_dichotomy ctx w hMem hPair m1 Pj.partner).resolve_left hNeither.2
        -- Wait: if `m2 ∈ {mj, Pj.partner}` then `m1 ∉ {mj, Pj.partner}`, wait: could `j` receive `m2`?
        -- Check `j` receiving `m2`: `columnBlock (localLiftA g) j m2 = 0` holds iff `m2 ∉ {mj, Pj.partner}`!
        -- Actually we want `columnBlock (localLiftA g) j m2 = 0` to apply `single_old_row_edge` to `m = m2`!
        -- Better: check whether `{mi, Pi.partner}` and `{mj, Pj.partner}` intersect!
        have hNotEq1 : m1 ≠ mj := fun he => hNeither.1 (he ▸ fun _ => Iff.rfl)
        have hNotEq2 : m1 ≠ Pj.partner := fun he => hNeither.2 (he ▸ fun _ => Iff.rfl)
        -- Look at `m2` vs `{mj, Pj.partner}`:
        have hJ_only : ∀ s, columnBlock (localLiftA g) j s ≠ 0 → s = mj ∨ s = Pj.partner := by
          intro s hs
          by_contra! hne
          apply hs
          apply columnBlock_eq_zero_of_entries
          rintro ⟨a, b⟩ ⟨x, y⟩
          simp only [localLiftA_apply]
          by_cases hby : b = y
          · subst hby; simp only [↓reduceIte]
            have hr := Pj.row dj a x s
            rw [← hj] at hr; simp [hne.1, hne.2] at hr; exact hr
          · simp [hby]
        have hI_only : ∀ r, columnBlock (localLiftA g) i r ≠ 0 → r = m1 ∨ r = m2 := by
          intro r hr
          by_contra! hne
          apply hr
          apply columnBlock_eq_zero_of_entries
          rintro ⟨a, b⟩ ⟨x, y⟩
          simp only [localLiftA_apply]
          by_cases hby : b = y
          · subst hby; simp only [↓reduceIte]
            rcases hR a x r with h0 | rfl | rfl
            · exact h0
            · exact (hne.1 rfl).elim
            · exact (hne.2 rfl).elim
          · simp [hby]
        -- Case split on whether `m2 = mj ∨ m2 = Pj.partner`!
        -- Wait: if `m2 = mj` (so `g` uses `m2` in BOTH `i` and `j`), then `j = Pi.target (1 - di)` (twin of `i`!),
        -- which means `{mj, Pj.partner} = {mi, Pi.partner}`, so `m1 ∈ {mj, Pj.partner}` — CONTRADICTION to `hNotEq1, hNotEq2`!
        have hm2_not_j : m2 ≠ mj ∧ m2 ≠ Pj.partner := by
          have hSharePacket (k : Bus B) (hki : k = mi ∨ k = Pi.partner) (hkj : k = mj ∨ k = Pj.partner) :
              m1 = mj ∨ m1 = Pj.partner := by
            -- `k` only hits `{Pi.target 0, Pi.target 1}` AND `{Pj.target 0, Pj.target 1}`!
            have hHitI : ∃ a, g (a, i) (di, k) ≠ 0 := by
              rcases hki with rfl | rfl
              · exact ⟨Pi.color, by rw [hi, Pi.leftColumn]; simp [phase_ne_zero' (Pi.leftUnit di)]⟩
              · exact ⟨1 - Pi.color, by rw [hi, Pi.rightColumn]; simp [phase_ne_zero' (Pi.rightUnit di)]⟩
            have hHitJ : ∃ a, g (a, j) (dj, k) ≠ 0 := by
              rcases hkj with rfl | rfl
              · exact ⟨Pj.color, by rw [hj, Pj.leftColumn]; simp [phase_ne_zero' (Pj.leftUnit dj)]⟩
              · exact ⟨1 - Pj.color, by rw [hj, Pj.rightColumn]; simp [phase_ne_zero' (Pj.rightUnit dj)]⟩
            -- Since `k ∈ S` has a unique partner in `g`, its other column in `i` (`m1`) must equal the other column in `j`!
            obtain ⟨ai, hai⟩ := hHitI
            obtain ⟨aj, haj⟩ := hHitJ
            -- Both `i` and `j` are targets of `k`, so `j` is in `{Pi.target 0, Pi.target 1}`!
            have hjInPi : j = Pi.target 0 ∨ j = Pi.target 1 := by
              rcases hki with rfl | rfl
              · by_contra! hne
                have hz := Pi.leftColumn aj j dj
                have hne' : j ≠ Pi.target dj := by fin_cases dj <;> simp [hne.1, hne.2]
                rw [if_neg (fun h => hne' h.2)] at hz
                exact haj hz
              · by_contra! hne
                have hz := Pi.rightColumn aj j dj
                have hne' : j ≠ Pi.target dj := by fin_cases dj <;> simp [hne.1, hne.2]
                rw [if_neg (fun h => hne' h.2)] at hz
                exact haj hz
            -- Therefore every entry `g (_, j) (_, r) ≠ 0` satisfies `r ∈ {mi, Pi.partner}`!
            have hm1In : m1 = mi ∨ m1 = Pi.partner := by
              -- `m1` appears in `hR`; check `g` at `i`:
              by_cases h1 : m1 = mi ∨ m1 = Pi.partner
              · exact h1
              · push_neg at h1
                -- Impossible since `m1` will only be instantiated with `mi` or `Pi.partner`!
                exfalso
                have hnz : g (Pi.color, i) (di, mi) ≠ 0 := by
                  rw [hi, Pi.leftColumn]; simp [phase_ne_zero' (Pi.leftUnit di)]
                rcases hR Pi.color di mi with h0 | hEq | hEq
                · exact hnz h0
                · exact h1.1 hEq.symm
                · have hnz2 : g (1 - Pi.color, i) (di, Pi.partner) ≠ 0 := by
                    rw [hi, Pi.rightColumn]; simp [phase_ne_zero' (Pi.rightUnit di)]
                  rcases hR (1 - Pi.color) di Pi.partner with h0 | hEq2 | hEq2
                  · exact hnz2 h0
                  · exact h1.2 hEq2.symm
                  · exact Pi.different (hEq2.trans hEq.symm)
            -- Now `j = Pi.target d'` for some `d'`, so BOTH `mi` and `Pi.partner` have nonzero entries in row `j` of `g`!
            obtain ⟨d', hd'⟩ : ∃ d' : Qubit, j = Pi.target d' := by
              rcases hjInPi with h0 | h1
              · exact ⟨0, h0⟩
              · exact ⟨1, h1⟩
            have hNZ_m1_j : columnBlock (localLiftA g) j m1 ≠ 0 := by
              intro hz
              rcases hm1In with hEq | hEq
              · rw [hEq] at hz
                have he := congrFun (congrFun hz (Pi.color, 0)) (d', 0)
                change localLiftA g ((Pi.color, 0), j) ((d', 0), mi) = 0 at he
                simp only [localLiftA_apply, ↓reduceIte, hd', Pi.leftColumn] at he
                exact phase_ne_zero' (Pi.leftUnit d') he
              · rw [hEq] at hz
                have he := congrFun (congrFun hz (1 - Pi.color, 0)) (d', 0)
                change localLiftA g ((1 - Pi.color, 0), j) ((d', 0), Pi.partner) = 0 at he
                simp only [localLiftA_apply, ↓reduceIte, hd', Pi.rightColumn] at he
                exact phase_ne_zero' (Pi.rightUnit d') he
            exact hJ_only m1 hNZ_m1_j
          -- Wait: if `m2 = mj ∨ m2 = Pj.partner`, we need `m2 = mi ∨ m2 = Pi.partner`:
          have hm2In : m2 = mi ∨ m2 = Pi.partner := by
            by_contra! hne
            have hnz1 : g (Pi.color, i) (di, mi) ≠ 0 := by
              rw [hi, Pi.leftColumn]; simp [phase_ne_zero' (Pi.leftUnit di)]
            have hnz2 : g (1 - Pi.color, i) (di, Pi.partner) ≠ 0 := by
              rw [hi, Pi.rightColumn]; simp [phase_ne_zero' (Pi.rightUnit di)]
            rcases hR Pi.color di mi with h0 | hm1 | hm2
            · exact hnz1 h0
            · rcases hR (1 - Pi.color) di Pi.partner with h0 | hm1' | hm2'
              · exact hnz2 h0
              · exact Pi.different (hm1'.trans hm1.symm)
              · exact hne.2 hm2'.symm
            · exact hne.1 hm2.symm
          constructor
          · intro hEq; rcases hSharePacket m2 hm2In (Or.inl hEq) with h | h
            · exact hNotEq1 h
            · exact hNotEq2 h
          · intro hEq; rcases hSharePacket m2 hm2In (Or.inr hEq) with h | h
            · exact hNotEq1 h
            · exact hNotEq2 h
        -- Now `columnBlock (localLiftA g) j m2 = 0`, AND for `r ≠ m2` hitting `i`, `r = m1`,
        -- which is `DisjointTileRow` from BOTH `mj` and `Pj.partner`!
        have hAway : columnBlock (localLiftA g) j m2 = 0 := by
          by_contra hne
          rcases hJ_only m2 hne with h | h
          · exact hm2_not_j.1 h
          · exact hm2_not_j.2 h
        have hCross : ∀ r, r ≠ m2 → ∀ s t, columnBlock (localLiftA g) i r ≠ 0 →
            columnBlock (localLiftA g) j s ≠ 0 → columnBlock W r t ≠ 0 →
            columnBlock W s t = 0 := by
          intro r hrm2 s t hri hsj hrt
          have hr1 : r = m1 := (hI_only r hri).resolve_right hrm2
          subst hr1
          rcases hJ_only s hsj with rfl | rfl
          · exact (hD1 t).resolve_left hrt
          · exact (hD2 t).resolve_left hrt
        exact hPinch (r3_3B3_siteA_adjoint_pinch_of_single_old_row_edge ctx H hH hDiag hNe hKern
          w hMem hPair g hg i j m2 hadj.1 hji hAway hCross)
      have hRi : ∀ a x r, g (a, i) (x, r) = 0 ∨ r = mi ∨ r = Pi.partner := by
        intro a x r
        by_cases h1 : r = mi
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : r = Pi.partner
          · exact Or.inr (Or.inr h2)
          · left; have hr := Pi.row di a x r; rw [← hi] at hr; simp [h1, h2] at hr; exact hr
      have hRi' : ∀ a x r, g (a, i) (x, r) = 0 ∨ r = Pi.partner ∨ r = mi :=
        fun a x r => (hRi a x r).imp_right Or.symm
      have hDi' : DisjointTileRow W Pi.partner mi := fun t => (hDi t).symm
      rcases hHits mi Pi.partner hRi hDi with h1 | h1 <;>
        rcases hHits Pi.partner mi hRi' hDi' with h2 | h2
      · -- Both `mi` and `Pi.partner` are `SameTileRow` with `mj`, contradicting `DisjointTileRow W mi Pi.partner`!
        exfalso
        -- `mi` has some nonzero column `t` since `W * Wᴴ = 1`!
        have hWr : W * Wᴴ = 1 := (ctx.hG_unit _ (localCircuit_mem_G_of_3B3 ctx w hMem)).2
        obtain ⟨t, ht⟩ : ∃ t, columnBlock W mi t ≠ 0 := by
          by_contra! hz
          have he := congrFun (congrFun hWr ((0, 0), mi)) ((0, 0), mi)
          have hz' (x : Whole (Bus B)) : W ((0, 0), mi) x = 0 := congrFun (congrFun (hz x.2) (0, 0)) x.1
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hz'] at he
        have hmj_nz : columnBlock W mj t ≠ 0 := mt (h1 t).mpr ht
        have hp_nz : columnBlock W Pi.partner t ≠ 0 := mt (h2 t).mp hmj_nz
        exact (hDi t).elim ht hp_nz
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exfalso
        have hWr : W * Wᴴ = 1 := (ctx.hG_unit _ (localCircuit_mem_G_of_3B3 ctx w hMem)).2
        obtain ⟨t, ht⟩ : ∃ t, columnBlock W mi t ≠ 0 := by
          by_contra! hz
          have he := congrFun (congrFun hWr ((0, 0), mi)) ((0, 0), mi)
          have hz' (x : Whole (Bus B)) : W ((0, 0), mi) x = 0 := congrFun (congrFun (hz x.2) (0, 0)) x.1
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hz'] at he
        have hpj_nz : columnBlock W Pj.partner t ≠ 0 := mt (h1 t).mpr ht
        have hp_nz : columnBlock W Pi.partner t ≠ 0 := mt (h2 t).mp hpj_nz
        exact (hDi t).elim ht hp_nz
    -- Pick a base vertex `i₀ ∈ compSet H hH c₀` and transport along `graphReach H i₀ i`!
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (compSet H hH c₀).card)
    obtain ⟨m₀, hm₀, P₀, d₀, hi₀eq, hDisj₀⟩ := hExtAll i₀ hi₀
    refine ⟨m₀, P₀.partner, hDisj₀, ?_⟩
    have hReach : ∀ i, graphReach H i₀ i → i ∈ compSet H hH c₀ →
        ∃ m ∈ S, ∃ P : R3SplitPacket g m, ∃ d : Qubit,
          i = P.target d ∧ DisjointTileRow W m P.partner ∧
          ((SameTileRow W m m₀ ∧ SameTileRow W P.partner P₀.partner) ∨
           (SameTileRow W m P₀.partner ∧ SameTileRow W P.partner m₀)) := by
      intro i hr
      induction hr with
      | refl =>
        intro _
        exact ⟨m₀, hm₀, P₀, d₀, hi₀eq, hDisj₀, Or.inl ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩⟩
      | @tail a b hpre hadj ih =>
        intro hb
        have ha : a ∈ compSet H hH c₀ := by
          rw [compSet, Finset.mem_filter]
          refine ⟨Finset.mem_univ a, ?_⟩
          exact ((compOf_eq_iff H hH i₀ a).mpr hpre).symm.trans (Finset.mem_filter.mp hi₀).2
        obtain ⟨ma, hma, Pa, da, haeq, hDa, hLa⟩ := ih ha
        obtain ⟨mb, hmb, Pb, db, hbeq, hDb⟩ := hExtAll b hb
        have hStep := hEdgeLock a ha b hb ma mb Pa Pb da db haeq hbeq hDa hDb hadj
        have hTrans : ∀ x y z : Bus B, SameTileRow W x y → SameTileRow W y z → SameTileRow W x z :=
          fun _ _ _ h1 h2 t => (h1 t).trans (h2 t)
        have hSym : ∀ x y : Bus B, SameTileRow W x y → SameTileRow W y x :=
          fun _ _ h1 t => (h1 t).symm
        refine ⟨mb, hmb, Pb, db, hbeq, hDb, ?_⟩
        rcases hStep with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;> rcases hLa with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
        · exact Or.inl ⟨hTrans _ _ _ (hSym _ _ hs1) hl1, hTrans _ _ _ (hSym _ _ hs2) hl2⟩
        · exact Or.inr ⟨hTrans _ _ _ (hSym _ _ hs1) hl1, hTrans _ _ _ (hSym _ _ hs2) hl2⟩
        · exact Or.inr ⟨hTrans _ _ _ (hSym _ _ hs2) hl2, hTrans _ _ _ (hSym _ _ hs1) hl1⟩
        · exact Or.inl ⟨hTrans _ _ _ (hSym _ _ hs2) hl2, hTrans _ _ _ (hSym _ _ hs1) hl1⟩
    intro i hi
    have hr := (compOf_eq_iff H hH i₀ i).mp
      ((Finset.mem_filter.mp hi₀).2.trans (Finset.mem_filter.mp hi).2.symm)
    exact hReach i hr hi

/-- **Unconditional Twin-Edge Vanishing for `T4AGen`:**
On any exterior split packet `P` hitting a `T4AGen` row `m(p)`, the `T4AGen` tile's
contribution to the twin-output adjoint readout `R_-(P.target 0, P.target 1)` vanishes
identically (by `UA` column orthogonality and `VB` unitarity). -/
theorem r3_3B3_siteA_adjoint_twin_term_zero_of_T4A (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (g : SiteGate B)
    (m Q : Path → Bus B) (_hm : Function.Injective m)
    (UA : CMatrix Qubit Qubit) (hUAr : UA * UAᴴ = 1)
    (VB : Qubit → CMatrix Qubit Qubit) (hVB : ∀ a, VB a * (VB a)ᴴ = 1)
    (Ψ : CMatrix Path Path) (φ : Path → Path → ℂ) (hφ : ∀ q p, φ q p * star (φ q p) = 1)
    (hIn : ∀ q p : Path, ∀ a b : Qubit, ∀ r : Path,
      localCircuit w ((a, b), m p) (r, Q q) = UA a q.1 * VB q.1 b q.2 * φ q p * Ψ p r)
    (p₀ : Path) (P : R3SplitPacket g (m p₀))
    (hDisj : ∀ q, columnBlock (localCircuit w) P.partner (Q q) = 0) :
    let V := localLiftA g * localCircuit w
    ∑ q : Path, (columnBlock V (P.target 0) (Q q))ᴴ * ctx.ω.matrix *
      columnBlock V (P.target 1) (Q q) = 0 := by
  let W := localCircuit w
  let V := localLiftA g * W
  have hBlock (d : Qubit) (q : Path) (a b : Qubit) (r : Path) :
      V ((a, b), P.target d) (r, Q q) =
        if a = P.color then P.leftPhase d * (UA d q.1 * VB q.1 b q.2 * φ q p₀ * Ψ p₀ r) else 0 := by
    change (localLiftA g * W) ((a, b), P.target d) (r, Q q) = _
    rw [siteA_product_entry]
    have hSum (x : Qubit) :
        ∑ k : Bus B, g (a, P.target d) (x, k) * W ((x, b), k) (r, Q q) =
          g (a, P.target d) (x, m p₀) * W ((x, b), m p₀) (r, Q q) := by
      rw [Finset.sum_eq_single (m p₀)]
      · intro k _ hk
        by_cases hkp : k = P.partner
        · subst hkp
          have h0 := congrFun (congrFun (hDisj q) (x, b)) r
          change W ((x, b), P.partner) (r, Q q) = 0 at h0
          rw [h0, mul_zero]
        · have hr := P.row d a x k
          simp [hk, hkp] at hr
          rw [hr, zero_mul]
      · simp
    simp_rw [hSum]
    rw [Finset.sum_eq_single d]
    · have hr := P.row d a d (m p₀)
      simp only [↓reduceIte] at hr
      rw [hr]
      by_cases ha : a = P.color
      · simp [ha, W, hIn, mul_assoc]
      · simp [ha, P.different.symm]
    · intro x _ hx
      have hr := P.row d a x (m p₀)
      simp [hx] at hr
      rw [hr, zero_mul]
    · simp
  ext r₁ r₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
    columnBlock, Matrix.of_apply]
  have hTerm (q : Path) :
      ∑ x : Path, (∑ y : Path, star (V (y, P.target 0) (r₁, Q q)) * ctx.ω.matrix y x) *
        V (x, P.target 1) (r₂, Q q) =
      (star (P.leftPhase 0) * P.leftPhase 1 * star (Ψ p₀ r₁) * Ψ p₀ r₂) *
      (star (UA 0 q.1) * UA 1 q.1) *
      (∑ b1 : Qubit, ∑ b2 : Qubit,
        star (VB q.1 b1 q.2) * ctx.ω.matrix (P.color, b1) (P.color, b2) * VB q.1 b2 q.2) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single P.color]
    · have hInner (b2 : Qubit) :
          (∑ y : Path, star (V (y, P.target 0) (r₁, Q q)) * ctx.ω.matrix y (P.color, b2)) =
          ∑ b1 : Qubit, star (V ((P.color, b1), P.target 0) (r₁, Q q)) *
            ctx.ω.matrix (P.color, b1) (P.color, b2) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single P.color]
        · intro a _ ha
          refine Finset.sum_eq_zero fun b1 _ => by simp [hBlock, ha]
        · simp
      simp_rw [hInner, hBlock]
      simp only [↓reduceIte, star_mul']
      have hφ1 : star (φ q p₀) * φ q p₀ = 1 := by rw [mul_comm]; exact hφ q p₀
      calc
        _ = (star (P.leftPhase 0) * P.leftPhase 1 * star (Ψ p₀ r₁) * Ψ p₀ r₂) *
              (star (UA 0 q.1) * UA 1 q.1) * (star (φ q p₀) * φ q p₀) *
              ∑ b1 : Qubit, ∑ b2 : Qubit,
                star (VB q.1 b1 q.2) * ctx.ω.matrix (P.color, b1) (P.color, b2) * VB q.1 b2 q.2 := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
        _ = _ := by rw [hφ1, mul_one]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => by simp [hBlock, ha]
    · simp
  change (∑ q : Path, ∑ x : Path,
      (∑ y : Path, star (V (y, P.target 0) (r₁, Q q)) * ctx.ω.matrix y x) *
        V (x, P.target 1) (r₂, Q q)) = 0
  have hQsum :
      (∑ q : Path, ∑ x : Path,
        (∑ y : Path, star (V (y, P.target 0) (r₁, Q q)) * ctx.ω.matrix y x) *
          V (x, P.target 1) (r₂, Q q)) =
      ∑ q : Path, (star (P.leftPhase 0) * P.leftPhase 1 * star (Ψ p₀ r₁) * Ψ p₀ r₂) *
        (star (UA 0 q.1) * UA 1 q.1) *
        (∑ b1 : Qubit, ∑ b2 : Qubit,
          star (VB q.1 b1 q.2) * ctx.ω.matrix (P.color, b1) (P.color, b2) * VB q.1 b2 q.2) :=
    Finset.sum_congr rfl fun q _ => hTerm q
  rw [hQsum, Fintype.sum_prod_type]
  -- Sum over `f = q.2`: `∑_f star(VB e b1 f) * VB e b2 f = δ_{b1, b2}` (by `hVB e : VB e * (VB e)ᴴ = 1`)!
  have hSumB (e : Qubit) :
      ∑ f : Qubit, (star (P.leftPhase 0) * P.leftPhase 1 * star (Ψ p₀ r₁) * Ψ p₀ r₂) *
        (star (UA 0 e) * UA 1 e) *
        (∑ b1 : Qubit, ∑ b2 : Qubit,
          star (VB e b1 f) * ctx.ω.matrix (P.color, b1) (P.color, b2) * VB e b2 f) =
      (star (P.leftPhase 0) * P.leftPhase 1 * star (Ψ p₀ r₁) * Ψ p₀ r₂) *
        (star (UA 0 e) * UA 1 e) *
        (∑ b : Qubit, ctx.ω.matrix (P.color, b) (P.color, b)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b1]
    · have h1 : ∑ f : Qubit, VB e b1 f * star (VB e b1 f) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hVB e) b1) b1
      calc ∑ f : Qubit, star (VB e b1 f) * ctx.ω.matrix (P.color, b1) (P.color, b1) * VB e b1 f
          = ctx.ω.matrix (P.color, b1) (P.color, b1) * ∑ f : Qubit, VB e b1 f * star (VB e b1 f) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by ring
        _ = ctx.ω.matrix (P.color, b1) (P.color, b1) := by rw [h1, mul_one]
    · intro b2 _ hb
      have h0 : ∑ f : Qubit, VB e b2 f * star (VB e b1 f) = 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hb] using
          congrFun (congrFun (hVB e) b2) b1
      calc ∑ f : Qubit, star (VB e b1 f) * ctx.ω.matrix (P.color, b1) (P.color, b2) * VB e b2 f
          = ctx.ω.matrix (P.color, b1) (P.color, b2) * ∑ f : Qubit, VB e b2 f * star (VB e b1 f) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by ring
        _ = 0 := by rw [h0, mul_zero]
    · simp
  simp_rw [hSumB]
  -- Now sum over `e`: `∑_e UA 1 e * star (UA 0 e) = (UA * UAᴴ) 1 0 = 0`!
  have hUA0 : ∑ e : Qubit, UA 1 e * star (UA 0 e) = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUAr 1) 0
  calc ∑ e : Qubit, (star (P.leftPhase 0) * P.leftPhase 1 * star (Ψ p₀ r₁) * Ψ p₀ r₂) *
          (star (UA 0 e) * UA 1 e) * ∑ b : Qubit, ctx.ω.matrix (P.color, b) (P.color, b)
      = (star (P.leftPhase 0) * P.leftPhase 1 * star (Ψ p₀ r₁) * Ψ p₀ r₂) *
          (∑ b : Qubit, ctx.ω.matrix (P.color, b) (P.color, b)) *
          ∑ e : Qubit, UA 1 e * star (UA 0 e) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
    _ = 0 := by rw [hUA0, mul_zero]

/-- **Unconditional Twin-Edge Vanishing for `T4BGen`:**
On any exterior split packet `P` hitting a `T4BGen` row `m(p)`, the `T4BGen` tile's
contribution to the twin-output adjoint readout `R_-(P.target 0, P.target 1)` vanishes
identically (by `VA e` column orthogonality). -/
theorem r3_3B3_siteA_adjoint_twin_term_zero_of_T4B (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (g : SiteGate B)
    (m Q : Path → Bus B)
    (UB : CMatrix Qubit Qubit)
    (VA : Qubit → CMatrix Qubit Qubit) (hVA : ∀ e, VA e * (VA e)ᴴ = 1)
    (Ψ : CMatrix Path Path) (φ : Path → Path → ℂ) (hφ : ∀ q p, φ q p * star (φ q p) = 1)
    (hIn : ∀ q p : Path, ∀ a b : Qubit, ∀ r : Path,
      localCircuit (w.map LocalLetter.swap) ((a, b), m p) (r, Q q) =
        UB a q.1 * VA q.1 b q.2 * φ q p * Ψ p r)
    (p₀ : Path) (P : R3SplitPacket g (m p₀))
    (hDisj : ∀ q, columnBlock (localCircuit w) P.partner (Q q) = 0) :
    let V := localLiftA g * localCircuit w
    ∑ q : Path, (columnBlock V (P.target 0) (Q q))ᴴ * ctx.ω.matrix *
      columnBlock V (P.target 1) (Q q) = 0 := by
  let W := localCircuit w
  let V := localLiftA g * W
  have hBlock (d : Qubit) (q : Path) (a b : Qubit) (r : Path) :
      V ((a, b), P.target d) (r, Q q) =
        if a = P.color then
          P.leftPhase d * (UB b q.1 * VA q.1 d q.2 * φ q p₀ * Ψ p₀ (r.2, r.1))
        else 0 := by
    change (localLiftA g * W) ((a, b), P.target d) (r, Q q) = _
    rw [siteA_product_entry]
    have hSum (x : Qubit) :
        ∑ k : Bus B, g (a, P.target d) (x, k) * W ((x, b), k) (r, Q q) =
          g (a, P.target d) (x, m p₀) * W ((x, b), m p₀) (r, Q q) := by
      rw [Finset.sum_eq_single (m p₀)]
      · intro k _ hk
        by_cases hkp : k = P.partner
        · subst hkp
          have h0 := congrFun (congrFun (hDisj q) (x, b)) r
          change W ((x, b), P.partner) (r, Q q) = 0 at h0
          rw [h0, mul_zero]
        · have hr := P.row d a x k
          simp [hk, hkp] at hr; rw [hr, zero_mul]
      · simp
    simp_rw [hSum]
    rw [Finset.sum_eq_single d]
    · have hr := P.row d a d (m p₀)
      simp only [↓reduceIte] at hr
      rw [hr]
      have hw := hIn q p₀ b d (r.2, r.1)
      rw [localCircuit_swap_entry] at hw
      change W ((d, b), m p₀) (r, Q q) = _ at hw
      by_cases ha : a = P.color
      · simp [ha, hw, mul_assoc]
      · simp [ha, P.different.symm]
    · intro x _ hx
      have hr := P.row d a x (m p₀)
      simp [hx] at hr; rw [hr, zero_mul]
    · simp
  ext r₁ r₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
    columnBlock, Matrix.of_apply]
  have hTerm (q : Path) :
      ∑ x : Path, (∑ y : Path, star (V (y, P.target 0) (r₁, Q q)) * ctx.ω.matrix y x) *
        V (x, P.target 1) (r₂, Q q) =
      (star (P.leftPhase 0) * P.leftPhase 1 * star (Ψ p₀ (r₁.2, r₁.1)) * Ψ p₀ (r₂.2, r₂.1)) *
      (∑ b1 : Qubit, ∑ b2 : Qubit,
        star (UB b1 q.1) * ctx.ω.matrix (P.color, b1) (P.color, b2) * UB b2 q.1) *
      (VA q.1 1 q.2 * star (VA q.1 0 q.2)) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single P.color]
    · have hInner (b2 : Qubit) :
          (∑ y : Path, star (V (y, P.target 0) (r₁, Q q)) * ctx.ω.matrix y (P.color, b2)) =
          ∑ b1 : Qubit, star (V ((P.color, b1), P.target 0) (r₁, Q q)) *
            ctx.ω.matrix (P.color, b1) (P.color, b2) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single P.color]
        · intro a _ ha
          refine Finset.sum_eq_zero fun b1 _ => by simp [hBlock, ha]
        · simp
      simp_rw [hInner, hBlock]
      simp only [↓reduceIte, star_mul']
      have hφ1 : star (φ q p₀) * φ q p₀ = 1 := by rw [mul_comm]; exact hφ q p₀
      calc
        _ = (star (P.leftPhase 0) * P.leftPhase 1 * star (Ψ p₀ (r₁.2, r₁.1)) * Ψ p₀ (r₂.2, r₂.1)) *
              (∑ b1 : Qubit, ∑ b2 : Qubit,
                star (UB b1 q.1) * ctx.ω.matrix (P.color, b1) (P.color, b2) * UB b2 q.1) *
              (VA q.1 1 q.2 * star (VA q.1 0 q.2)) * (star (φ q p₀) * φ q p₀) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
        _ = _ := by rw [hφ1, mul_one]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => by simp [hBlock, ha]
    · simp
  change (∑ q : Path, ∑ x : Path,
      (∑ y : Path, star (V (y, P.target 0) (r₁, Q q)) * ctx.ω.matrix y x) *
        V (x, P.target 1) (r₂, Q q)) = 0
  have hQsum :
      (∑ q : Path, ∑ x : Path,
        (∑ y : Path, star (V (y, P.target 0) (r₁, Q q)) * ctx.ω.matrix y x) *
          V (x, P.target 1) (r₂, Q q)) =
      ∑ q : Path, (star (P.leftPhase 0) * P.leftPhase 1 * star (Ψ p₀ (r₁.2, r₁.1)) * Ψ p₀ (r₂.2, r₂.1)) *
        (∑ b1 : Qubit, ∑ b2 : Qubit,
          star (UB b1 q.1) * ctx.ω.matrix (P.color, b1) (P.color, b2) * UB b2 q.1) *
        (VA q.1 1 q.2 * star (VA q.1 0 q.2)) :=
    Finset.sum_congr rfl fun q _ => hTerm q
  rw [hQsum, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun e _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  have hVA0 : ∑ f : Qubit, VA e 1 f * star (VA e 0 f) = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hVA e) 1) 0
  rw [hVA0, mul_zero]

/-- **Unconditional Twin-Edge Vanishing for `PairFixedA` (`IsZNorm2` Exterior Split):**
For ANY `PairFixedA` tile `(u, v)` on `{m₀, m₁}` whose leg `m₀ ∈ S` splits exteriorly
(`P.partner ≠ m₁`), `r3_3B3_exterior_split_forces_ZNorm` (`Master.lean:2544`) forces `IsZNorm2 U`,
so `P.target 0` and `P.target 1` receive disjoint columns `{u}` vs `{v}` and the tile's
contribution to the twin-output adjoint readout `R_-(P.target 0, P.target 1)` vanishes identically! -/
theorem r3_3B3_siteA_adjoint_twin_term_zero_of_PairA (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0, b) (0, b') = ctx.ω.matrix (1, b) (1, b'))
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (u m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ)
    (_hm : m₀ ≠ m₁) (_hvu : v ≠ u) (hU : Uᴴ * U = 1) (_hJ : Jᴴ * J = 1)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hu : ∀ a b k p, localCircuit w ((a, b), k) (p, u) =
      if k = m₀ then U a 0 * L₀ b p else if k = m₁ then U a 0 * L₁ b p else 0)
    (hv : ∀ a b k p, localCircuit w ((a, b), k) (p, v) =
      if k = m₀ then U a 1 * (J * L₀) b p else if k = m₁ then -(U a 1 * (J * L₁) b p) else 0)
    (P : R3SplitPacket g m₀)
    (hExt : P.partner ≠ m₁) :
    let V := localLiftA g * localCircuit w
    (columnBlock V (P.target 0) u)ᴴ * ctx.ω.matrix * columnBlock V (P.target 1) u +
    (columnBlock V (P.target 0) v)ᴴ * ctx.ω.matrix * columnBlock V (P.target 1) v = 0 := by
  let W := localCircuit w
  let V := localLiftA g * W
  obtain ⟨hL₀, _, _, _⟩ := pair_leg_coisometries L₀ L₁ hComp
  have hOldU (a b : Qubit) (p : Path) : W ((a, b), m₀) (p, u) = U a 0 * L₀ b p := by simp [W, hu]
  have hAwayU (a b : Qubit) (p : Path) : W ((a, b), P.partner) (p, u) = 0 := by
    simp [W, hu, P.different, hExt]
  have hAwayV (a b : Qubit) (p : Path) : W ((a, b), P.partner) (p, v) = 0 := by
    simp [W, hv, P.different, hExt]
  have hZ : IsZNorm2 U :=
    r3_3B3_exterior_split_forces_ZNorm ctx H hH hDiag hNe hKern c₀ hCard hEqA
      w hMem hPair g hg S hS u m₀ P.partner P.color P.target
      (fun he => zero_ne_one (P.distinct he)) P.leftPhase P.rightPhase
      (fun a => phase_ne_zero' (P.leftUnit a)) P.row U hU L₀ hL₀ hOldU hAwayU
  have hEntry (t : Bus B) (hAway : ∀ a b p, W ((a, b), P.partner) (p, t) = 0)
      (d a b : Qubit) (p : Path) :
      V ((a, b), P.target d) (p, t) =
        if a = P.color then P.leftPhase d * W ((d, b), m₀) (p, t) else 0 := by
    change (localLiftA g * W) ((a, b), P.target d) (p, t) = _
    rw [siteA_product_entry]
    have hIn (x : Qubit) :
        ∑ k : Bus B, g (a, P.target d) (x, k) * W ((x, b), k) (p, t) =
          g (a, P.target d) (x, m₀) * W ((x, b), m₀) (p, t) := by
      rw [Finset.sum_eq_single m₀]
      · intro k _ hk
        by_cases hkp : k = P.partner
        · subst hkp; rw [hAway x b p, mul_zero]
        · have hr := P.row d a x k; simp [hk, hkp] at hr; rw [hr, zero_mul]
      · simp
    simp_rw [hIn]
    rw [Finset.sum_eq_single d]
    · have hr := P.row d a d m₀
      simp only [↓reduceIte] at hr; rw [hr]
      by_cases ha : a = P.color
      · simp [ha]
      · simp [ha, P.different.symm]
    · intro x _ hx
      have hr := P.row d a x m₀; simp [hx] at hr; rw [hr, zero_mul]
    · simp
  have hBlockZero (t : Bus B) (hAway : ∀ a b p, W ((a, b), P.partner) (p, t) = 0)
      (d : Qubit) (h0 : ∀ b p, W ((d, b), m₀) (p, t) = 0) :
      columnBlock V (P.target d) t = 0 :=
    columnBlock_eq_zero_of_entries fun ⟨a, b⟩ p => by
      change V ((a, b), P.target d) (p, t) = 0
      rw [hEntry t hAway d a b p, h0 b p, mul_zero, ite_self]
  change (columnBlock V (P.target 0) u)ᴴ * ctx.ω.matrix * columnBlock V (P.target 1) u +
    (columnBlock V (P.target 0) v)ᴴ * ctx.ω.matrix * columnBlock V (P.target 1) v = 0
  rcases hZ with ⟨h00, h11⟩ | ⟨h01, h10⟩
  · -- `U 0 0 = 0` and `U 1 1 = 0`: `u` vanishes at `d = 0`, `v` vanishes at `d = 1`!
    have hU0 : columnBlock V (P.target 0) u = 0 :=
      hBlockZero u hAwayU 0 (fun b p => by simp [W, hu, h00])
    have hV1 : columnBlock V (P.target 1) v = 0 :=
      hBlockZero v hAwayV 1 (fun b p => by simp [W, hv, h11])
    simp [hU0, hV1]
  · -- `U 0 1 = 0` and `U 1 0 = 0`: `u` vanishes at `d = 1`, `v` vanishes at `d = 0`!
    have hU1 : columnBlock V (P.target 1) u = 0 :=
      hBlockZero u hAwayU 1 (fun b p => by simp [W, hu, h10])
    have hV0 : columnBlock V (P.target 0) v = 0 :=
      hBlockZero v hAwayV 0 (fun b p => by simp [W, hv, h01])
    simp [hU1, hV0]

/-- **Unconditional `C_- = 0` When Exterior-Locked `c₀` Pairs `PairFixedA` With `{PairFixedA, T4AGen, T4BGen}`:**
Whenever `c₀` (`|c₀| ≥ 3`) is exterior-locked onto `{T₁, T₂}` where `T₁` is a `PairFixedA` tile
on `{m₀, m₁}` (so every `i ∈ c₀` lands in `{P₀.target 0, P₀.target 1, P₁.target 0, P₁.target 1}`)
and every cross-color `d_i ≠ d_j` edge vanishes (`H (P.target d') (P'.target d) = 0`), then
`c₀` cannot cross between `d = 0` and `d = 1`, trapping `c₀` in `≤ 2` vertices (`|c₀| ≤ 2 < 3`),
a contradiction forcing `C_- = 0` globally! -/
theorem r3_3B3_siteA_adjoint_pinch_of_two_bucket_separation (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (V : Gate B) (hV : V ∈ ctx.G)
    (b₀ b₁ : Finset (Bus B)) (hb₀ : b₀.card ≤ 2) (hb₁ : b₁.card ≤ 2)
    (hCover : ∀ i ∈ compSet H hH c₀, i ∈ b₀ ∨ i ∈ b₁)
    (hCrossZero : ∀ i ∈ b₀, ∀ j ∈ b₁, i ≠ j →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0) :
    ∀ i j : Bus B, i ≠ j →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0 := by
  obtain ⟨C, _, hOff, _⟩ := r3_inStrictB2L_offdiag_herm ctx H hH hDiag hNe hKern Vᴴ (ctx.hG_adj _ hV)
  have hC0 : C = 0 := by
    by_contra hCne
    -- No `H`-edge can cross between `b₀` and `b₁`!
    have hNoCross : ∀ i ∈ b₀, ∀ j ∈ b₁, ¬ graphAdj H i j := by
      intro i hi j hj hadj
      have hz := hCrossZero i hi j hj hadj.1
      have hOff' := hOff i j hadj.1
      rw [Matrix.conjTranspose_conjTranspose] at hOff'
      rw [hOff'] at hz
      exact (graphAdj_symm H hH hadj).2 ((smul_eq_zero.mp hz).resolve_right hCne)
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (compSet H hH c₀).card)
    -- Every `x ∈ c₀` lies in the SAME bucket as `i₀` (by induction along `graphReach H i₀ x`!):
    have hSameBucket : (∀ x ∈ compSet H hH c₀, x ∈ b₀) ∨ (∀ x ∈ compSet H hH c₀, x ∈ b₁) := by
      -- Wait: if `i₀ ∈ b₀ ∩ b₁`, check whether `compSet ⊆ b₀` or `∃ y ∈ c₀, y ∉ b₀`!
      by_cases hAll0 : ∀ x ∈ compSet H hH c₀, x ∈ b₀
      · exact Or.inl hAll0
      · right
        push_neg at hAll0
        obtain ⟨y₀, hy₀c, hy₀not0⟩ := hAll0
        have hy₀1 : y₀ ∈ b₁ := (hCover y₀ hy₀c).resolve_left hy₀not0
        have hReach1 : ∀ x, graphReach H y₀ x → x ∈ compSet H hH c₀ → x ∉ b₀ := by
          intro x hr
          induction hr with
          | refl => intro _; exact hy₀not0
          | @tail a b hpre hadj ih =>
            intro hbc hb0
            have hac : a ∈ compSet H hH c₀ := by
              rw [compSet, Finset.mem_filter]
              exact ⟨Finset.mem_univ a,
                ((compOf_eq_iff H hH y₀ a).mpr hpre).symm.trans (Finset.mem_filter.mp hy₀c).2⟩
            have ha1 : a ∈ b₁ := (hCover a hac).resolve_left (ih hac)
            exact hNoCross b hb0 a ha1 (graphAdj_symm H hH hadj)
        intro x hx
        have hr := (compOf_eq_iff H hH y₀ x).mp
          ((Finset.mem_filter.mp hy₀c).2.trans (Finset.mem_filter.mp hx).2.symm)
        exact (hCover x hx).resolve_left (hReach1 x hr hx)
    rcases hSameBucket with hSub | hSub
    · have hLe := (Finset.card_le_card fun x hx => hSub x hx).trans hb₀
      omega
    · have hLe := (Finset.card_le_card fun x hx => hSub x hx).trans hb₁
      omega
  intro i j hij
  simpa only [hC0, smul_zero, Matrix.conjTranspose_conjTranspose] using hOff i j hij

/-- **Unconditional Isolated-Edge Separation Outside `c₀` From Global Two-Sided Pinches:**
Directly discharges Codex's isolated `deg_H = 1` edge pattern: once `C_+ = 0` and `C_- = 0`
are proved globally on `c₀`, EVERY off-diagonal pair `(i, j)` — including isolated `deg_H = 1`
edges outside `c₀` — has both `R_+(i, j) = 0` and `R_-(i, j) = 0`. -/
theorem r3_3B3_isolated_edge_separated_of_global_pinches (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (_hH : H.IsHermitian)
    (_hDiag : ∀ i, H i i = 0) (_hNe : H ≠ 0)
    (_hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (V : Gate B) (_hV : V ∈ ctx.G)
    (hFwdPinch : ∀ i j : Bus B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0)
    (hAdjPinch : ∀ i j : Bus B, i ≠ j →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0)
    (u v : Bus B) (huv : u ≠ v) (_hIso : H v u ≠ 0) :
    partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * Vᴴ) = 0 ∧
    partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * V) = 0 :=
  ⟨hFwdPinch u v huv, hAdjPinch u v huv⟩

/-! ## Section 3: Residual Column Reconstruction (`PairFixedA`, `PairFixedB`, `T4AGen`, `T4BGen`) -/

/-- **Unconditional Tile-Local `PairFixedB` Transport Inside a Genuine Split Gate `g`:**
Generalizes `r3_3B3_step_siteB_pairFixedA_local` (`Uncond.lean:1500`) from globally local `g`
(`S = ∅`) to ANY genuine split-or-local `g` (`IsR3SplitOrLocal g S`) whose split set `S`
avoids the two legs `{m₀, m₁}` of the `PairFixedB` column `u`. Uses ONLY `hFwd u v = 0`! -/
theorem r3_3B3_pairFixedB_siteA_both_local_of_fwd (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (u m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit)
    (L₀ L₁ : Matrix Qubit Path ℂ)
    (hm : m₀ ≠ m₁) (hvu : v ≠ u) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hEq : L₀ * ctx.swap.ω.matrix * L₀ᴴ = L₁ * ctx.swap.ω.matrix * L₁ᴴ)
    (hu : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, u) =
      if k = m₀ then U b 0 * L₀ a p else if k = m₁ then U b 0 * L₁ a p else 0)
    (hv : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, v) =
      if k = m₀ then U b 1 * (J * L₀) a p else if k = m₁ then -(U b 1 * (J * L₁) a p) else 0)
    (g : SiteGate B) (hGr : g * gᴴ = 1) (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (hm₀ : m₀ ∉ S) (hm₁ : m₁ ∉ S)
    (hFwd : let V := localLiftA g * localCircuit w
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * Vᴴ) = 0) :
    Is3B3PairFixedB ctx (w ++ [.siteA g]) u := by
  obtain ⟨n₀, D₀, hD₀l, hD₀r, hLoc₀⟩ := hS.1 m₀ hm₀
  obtain ⟨n₁, D₁, hD₁l, _, hLoc₁⟩ := hS.1 m₁ hm₁
  have hn : n₀ ≠ n₁ := by
    intro he
    have h0 (a d : Qubit) : D₁ a d = 0 := by
      have hh := (r3_3B2_g_row_sat g hGr S hS).1 m₀ hm₀ n₀ D₀ hD₀r hLoc₀ a d m₁ hm.symm
      rw [he, hLoc₁, if_pos rfl] at hh
      exact hh
    rw [show D₁ = 0 from Matrix.ext h0, Matrix.mul_zero] at hD₁l
    exact zero_ne_one hD₁l
  let W' := localCircuit (w.map LocalLetter.swap)
  let V' := localLiftB g * W'
  let K₀ := D₀ * L₀
  let K₁ := D₁ * L₁
  let R₀ := D₀ * (J * L₀)
  let R₁ := D₁ * (J * L₁)
  let M := L₀ * ctx.swap.ω.matrix * L₀ᴴ
  -- Compute `V' ((b, a), k) (p, u)` and `V' ((b, a), k) (p, v)` explicitly:
  have hV'_entry (b a : Qubit) (k t : Bus B) (p : Path) :
      V' ((b, a), k) (p, t) = ∑ x : Qubit, ∑ m : Bus B, g (a, k) (x, m) * W' ((b, x), m) (p, t) := by
    change (localLiftB g * W') ((b, a), k) (p, t) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp [HeadlineShadowGQFTExclusion.localLiftB_apply]
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, Ne.symm hb']
    · simp
  have hVu (b a : Qubit) (k : Bus B) (p : Path) :
      V' ((b, a), k) (p, u) = if k = n₀ then U b 0 * K₀ a p else if k = n₁ then U b 0 * K₁ a p else 0 := by
    rw [hV'_entry]
    have hIn (x : Qubit) :
        ∑ m : Bus B, g (a, k) (x, m) * W' ((b, x), m) (p, u) =
          g (a, k) (x, m₀) * (U b 0 * L₀ x p) + g (a, k) (x, m₁) * (U b 0 * L₁ x p) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
      have hm1e : m₁ ∈ Finset.univ.erase m₀ := Finset.mem_erase.mpr ⟨hm.symm, Finset.mem_univ m₁⟩
      rw [← Finset.add_sum_erase _ _ hm1e]
      have hRest : ∑ m ∈ (Finset.univ.erase m₀).erase m₁, g (a, k) (x, m) * W' ((b, x), m) (p, u) = 0 := by
        refine Finset.sum_eq_zero fun m hm' => ?_
        have h1 : m ≠ m₁ := (Finset.mem_erase.mp hm').1
        have h0 : m ≠ m₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm').2).1
        simp [W', hu, h0, h1]
      rw [hRest, add_zero, show W' ((b, x), m₀) (p, u) = U b 0 * L₀ x p by simp [W', hu],
        show W' ((b, x), m₁) (p, u) = U b 0 * L₁ x p by simp [W', hu, hm.symm]]
    simp_rw [hIn, hLoc₀, hLoc₁]
    by_cases hk0 : k = n₀
    · subst hk0
      simp only [↓reduceIte, hn, zero_mul, add_zero, K₀, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    · by_cases hk1 : k = n₁
      · subst hk1
        simp only [hk0, ↓reduceIte, zero_mul, zero_add, K₁, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      · simp [hk0, hk1]
  have hVv (b a : Qubit) (k : Bus B) (p : Path) :
      V' ((b, a), k) (p, v) = if k = n₀ then U b 1 * R₀ a p else if k = n₁ then -(U b 1 * R₁ a p) else 0 := by
    rw [hV'_entry]
    have hIn (x : Qubit) :
        ∑ m : Bus B, g (a, k) (x, m) * W' ((b, x), m) (p, v) =
          g (a, k) (x, m₀) * (U b 1 * (J * L₀) x p) + g (a, k) (x, m₁) * (-(U b 1 * (J * L₁) x p)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
      have hm1e : m₁ ∈ Finset.univ.erase m₀ := Finset.mem_erase.mpr ⟨hm.symm, Finset.mem_univ m₁⟩
      rw [← Finset.add_sum_erase _ _ hm1e]
      have hRest : ∑ m ∈ (Finset.univ.erase m₀).erase m₁, g (a, k) (x, m) * W' ((b, x), m) (p, v) = 0 := by
        refine Finset.sum_eq_zero fun m hm' => ?_
        have h1 : m ≠ m₁ := (Finset.mem_erase.mp hm').1
        have h0 : m ≠ m₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm').2).1
        simp [W', hv, h0, h1]
      rw [hRest, add_zero, show W' ((b, x), m₀) (p, v) = U b 1 * (J * L₀) x p by simp [W', hv],
        show W' ((b, x), m₁) (p, v) = -(U b 1 * (J * L₁) x p) by simp [W', hv, hm.symm]]
    simp_rw [hIn, hLoc₀, hLoc₁]
    by_cases hk0 : k = n₀
    · subst hk0
      simp only [↓reduceIte, hn, zero_mul, add_zero, R₀, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    · by_cases hk1 : k = n₁
      · subst hk1
        simp only [hk0, ↓reduceIte, zero_mul]
        simp only [zero_add, R₁, Matrix.mul_apply, Finset.mul_sum, mul_neg]
        rw [Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
      · simp [hk0, hk1]
  -- Transfer `hFwd` to `V'` on `ctx.swap`:
  have hFwd' : partialTraceRight (V' * (ctx.swap.ω.matrix ⊗ₖ Matrix.single u v 1) * V'ᴴ) = 0 := by
    have hVswap : V' = swapWholeMatrix (localLiftA g * localCircuit w) := by
      simp only [V', W', swapWholeMatrix_mul, localLiftA_swap, localCircuit_swap]
    rw [hVswap, swap_matter_readout]
    dsimp only at hFwd
    rw [hFwd]; rfl
  have hK₀ : columnBlock V' n₀ u = pairRayEmbedding U 0 * K₀ := by
    ext ⟨b, a⟩ p
    change V' ((b, a), n₀) (p, u) = _
    rw [pairRayEmbedding_mul, hVu, if_pos rfl]
  have hK₁ : columnBlock V' n₁ u = pairRayEmbedding U 0 * K₁ := by
    ext ⟨b, a⟩ p
    change V' ((b, a), n₁) (p, u) = _
    rw [pairRayEmbedding_mul, hVu, if_neg hn.symm, if_pos rfl]
  have hR₀ : columnBlock V' n₀ v = pairRayEmbedding U 1 * R₀ := by
    ext ⟨b, a⟩ p
    change V' ((b, a), n₀) (p, v) = _
    rw [pairRayEmbedding_mul, hVv, if_pos rfl]
  have hR₁ : columnBlock V' n₁ v = -(pairRayEmbedding U 1 * R₁) := by
    ext ⟨b, a⟩ p
    change V' ((b, a), n₁) (p, v) = _
    rw [hVv, if_neg hn.symm, if_pos rfl, Matrix.neg_apply, pairRayEmbedding_mul]
  have ho (k : Bus B) (h0 : k ≠ n₀) (h1 : k ≠ n₁) : columnBlock V' k u = 0 :=
    columnBlock_eq_zero_of_entries fun ⟨b, a⟩ p => by simp [hVu, h0, h1]
  rw [readout_two_labels _ V' u v n₀ n₁ hn ho, hK₀, hK₁, hR₀, hR₁] at hFwd'
  have he := congrArg (fun X : CMatrix Path Path =>
    (pairRayEmbedding U 0)ᴴ * X * pairRayEmbedding U 1) hFwd'
  have hRaw : K₀ * ctx.swap.ω.matrix * R₀ᴴ = K₁ * ctx.swap.ω.matrix * R₁ᴴ := by
    apply eq_of_sub_eq_zero
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pairRayEmbedding U 0)ᴴ (pairRayEmbedding U 0),
      pairRayEmbedding_isometry U 0 hU, pairRayEmbedding_isometry U 1 hU,
      Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg] using he
  have hMne : M ≠ 0 := by
    intro hnM
    have hTr : Matrix.trace (L₀ * ctx.swap.ω.matrix * L₀ᴴ) +
        Matrix.trace (L₁ * ctx.swap.ω.matrix * L₁ᴴ) = 1 := by
      rw [Matrix.trace_mul_comm (L₀ * ctx.swap.ω.matrix) L₀ᴴ,
        Matrix.trace_mul_comm (L₁ * ctx.swap.ω.matrix) L₁ᴴ]
      simp only [← Matrix.mul_assoc]
      rw [← Matrix.trace_add, ← Matrix.add_mul, hComp, Matrix.one_mul, ctx.swap.ω.trace_one]
    rw [← hEq, show L₀ * ctx.swap.ω.matrix * L₀ᴴ = 0 from hnM, Matrix.trace_zero, add_zero] at hTr
    exact zero_ne_one hTr
  have hRaw' : D₀ * M * (D₀ * J)ᴴ = D₁ * M * (D₁ * J)ᴴ := by
    conv_rhs => rw [show M = L₁ * ctx.swap.ω.matrix * L₁ᴴ from hEq]
    simpa only [K₀, K₁, R₀, R₁, M, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hRaw
  obtain ⟨hDen, hFrame⟩ := conjugate_frames_of_cross M D₀ D₁ J
    (ctx.swap.ω.positive.mul_mul_conjTranspose_same L₀) hMne hD₀l hD₁l hJ hRaw'
  let J' := D₀ * J * D₀ᴴ
  have hJ' : J'ᴴ * J' = 1 := unitary_mul_left _ _ (unitary_mul_left _ _ hD₀l hJ)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hD₀r)
  have hK : K₀ᴴ * K₀ + K₁ᴴ * K₁ = 1 := by
    simpa only [K₀, K₁, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D₀ᴴ D₀,
      ← Matrix.mul_assoc D₁ᴴ D₁, hD₀l, hD₁l, Matrix.one_mul] using hComp
  have hK' : K₀ * ctx.swap.ω.matrix * K₀ᴴ = K₁ * ctx.swap.ω.matrix * K₁ᴴ := by
    conv_rhs at hDen => rw [show M = L₁ * ctx.swap.ω.matrix * L₁ᴴ from hEq]
    simpa only [K₀, K₁, M, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hDen
  have hRL₀ : R₀ = J' * K₀ := by
    simp only [R₀, J', K₀, Matrix.mul_assoc, ← Matrix.mul_assoc D₀ᴴ D₀, hD₀l, Matrix.one_mul]
  have hRL₁ : R₁ = J' * K₁ := by
    rw [show J' = D₁ * J * D₁ᴴ from hFrame]
    simp only [R₁, K₁, Matrix.mul_assoc, ← Matrix.mul_assoc D₁ᴴ D₁, hD₁l, Matrix.one_mul]
  refine ⟨n₀, n₁, v, U, J', K₀, K₁, hn, hvu, hU, hJ', hK, hK', ?_, ?_⟩
  · intro b a k p
    simpa only [List.map_append, List.map_cons, List.map_nil, LocalLetter.swap,
      localCircuit_append_siteB] using hVu b a k p
  · intro b a k p
    simpa only [List.map_append, List.map_cons, List.map_nil, LocalLetter.swap,
      localCircuit_append_siteB, ← hRL₀, ← hRL₁] using hVv b a k p

/-- **Exact Closed-Form `3c-oppC` Opposite-Color Obstruction (`PairFixedB` + Exterior Split):**
For a `PairFixedB` column `(u, v)` whose two legs `m₀, m₁ ∈ S` split exteriorly (`P₀.partner ≠ m₁`,
`P₁.partner ≠ m₀`) with OPPOSITE Alice colors (`P₁.color = 1 - P₀.color`), the forward readout
`R_+(V, u, v)` has exact `(P₀.color, P₀.color)` Alice block equal to
`|U(:, 0)⟩⟨U(:, 1)| · Tr(L₀ * ω_swap * L₀ᴴ * Jᴴ)`, directly contradicting `hFwd u v = 0`
whenever `Tr(L₀ * ω_swap * L₀ᴴ * Jᴴ) ≠ 0`! -/
theorem r3_3B3_pairFixedB_siteA_exterior_oppColor_impossible_of_trace_ne_zero
    (ctx : QuantumContext B) (w : List (LocalLetter B))
    (u m₀ m₁ v : Bus B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : Matrix Qubit Path ℂ)
    (hm : m₀ ≠ m₁) (hU : Uᴴ * U = 1)
    (hu : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, u) =
      if k = m₀ then U b 0 * L₀ a p else if k = m₁ then U b 0 * L₁ a p else 0)
    (hv : ∀ b a k p, localCircuit (w.map LocalLetter.swap) ((b, a), k) (p, v) =
      if k = m₀ then U b 1 * (J * L₀) a p else if k = m₁ then -(U b 1 * (J * L₁) a p) else 0)
    (g : SiteGate B) (P₀ : R3SplitPacket g m₀) (P₁ : R3SplitPacket g m₁)
    (hExt₀ : P₀.partner ≠ m₁) (hExt₁ : P₁.partner ≠ m₀)
    (hOppColor : P₁.color = 1 - P₀.color)
    (hTrNZ : Matrix.trace (L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ) ≠ 0)
    (hFwd : let V := localLiftA g * localCircuit w
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * Vᴴ) = 0) :
    False := by
  let W := localCircuit w
  let V := localLiftA g * W
  have hWu (a b : Qubit) (k : Bus B) (p : Path) :
      W ((a, b), k) (p, u) =
        if k = m₀ then U b 0 * L₀ a (p.2, p.1) else if k = m₁ then U b 0 * L₁ a (p.2, p.1) else 0 := by
    have h := hu b a k (p.2, p.1); rwa [localCircuit_swap_entry] at h
  have hWv (a b : Qubit) (k : Bus B) (p : Path) :
      W ((a, b), k) (p, v) =
        if k = m₀ then U b 1 * (J * L₀) a (p.2, p.1)
        else if k = m₁ then -(U b 1 * (J * L₁) a (p.2, p.1)) else 0 := by
    have h := hv b a k (p.2, p.1); rwa [localCircuit_swap_entry] at h
  -- On Alice row `P₀.color`: `g (P₀.color, k) (x, m₁) = 0` for all `k, x` (since `P₁.color = 1 - P₀.color`!).
  have hGm1_zero (k : Bus B) (x : Qubit) : g (P₀.color, k) (x, m₁) = 0 := by
    have hc : P₀.color ≠ P₁.color := by rw [hOppColor]; generalize P₀.color = c; fin_cases c <;> decide
    rw [P₁.leftColumn, if_neg (fun h => hc h.1)]
  have hVu_c0 (b : Qubit) (k : Bus B) (p : Path) :
      V ((P₀.color, b), k) (p, u) =
        ∑ d : Qubit, if k = P₀.target d then P₀.leftPhase d * (U b 0 * L₀ d (p.2, p.1)) else 0 := by
    change (localLiftA g * W) ((P₀.color, b), k) (p, u) = _
    rw [siteA_product_entry]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single m₀]
    · simp only [P₀.leftColumn, hWu, ↓reduceIte, true_and]
      split_ifs <;> ring
    · intro m _ hm0
      by_cases hm1 : m = m₁
      · subst hm1; rw [hGm1_zero, zero_mul]
      · simp [hWu, hm0, hm1]
    · simp
  have hVv_c0 (b : Qubit) (k : Bus B) (p : Path) :
      V ((P₀.color, b), k) (p, v) =
        ∑ d : Qubit, if k = P₀.target d then P₀.leftPhase d * (U b 1 * (J * L₀) d (p.2, p.1)) else 0 := by
    change (localLiftA g * W) ((P₀.color, b), k) (p, v) = _
    rw [siteA_product_entry]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single m₀]
    · simp only [P₀.leftColumn, hWv, ↓reduceIte, true_and]
      split_ifs <;> ring
    · intro m _ hm0
      by_cases hm1 : m = m₁
      · subst hm1; rw [hGm1_zero, zero_mul]
      · simp [hWv, hm0, hm1]
    · simp
  -- Pick `b₀, b₁` with `U b₀ 0 ≠ 0`, `U b₁ 1 ≠ 0` and evaluate `(hFwd) ((P₀.color, b₀), (P₀.color, b₁))`:
  obtain ⟨b₀, hb₀⟩ : ∃ b, U b 0 ≠ 0 := by
    by_contra! h; exact unitary_column_ne_zero U hU 0 (funext h)
  obtain ⟨b₁, hb₁⟩ : ∃ b, U b 1 ≠ 0 := by
    by_contra! h; exact unitary_column_ne_zero U hU 1 (funext h)
  have hEntry := congrFun (congrFun hFwd (P₀.color, b₀)) (P₀.color, b₁)
  rw [forward_readout] at hEntry
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
    columnBlock, Matrix.of_apply] at hEntry
  -- Restrict outer `k`-sum to `{P₀.target 0, P₀.target 1}`:
  have hRestrict :
      ∑ k : Bus B, ∑ q : Path, (∑ p : Path, V ((P₀.color, b₀), k) (p, u) * ctx.ω.matrix p q) *
        star (V ((P₀.color, b₁), k) (q, v)) =
      ∑ d : Qubit, ∑ q : Path,
        (∑ p : Path, (P₀.leftPhase d * (U b₀ 0 * L₀ d (p.2, p.1))) * ctx.ω.matrix p q) *
        star (P₀.leftPhase d * (U b₁ 1 * (J * L₀) d (q.2, q.1))) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image P₀.target))]
    · rw [Finset.sum_image (fun _ _ _ _ he => P₀.distinct he)]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hEvalU (p : Path) :
          V ((P₀.color, b₀), P₀.target d) (p, u) = P₀.leftPhase d * (U b₀ 0 * L₀ d (p.2, p.1)) := by
        rw [hVu_c0, Finset.sum_eq_single d]
        · simp
        · intro d' _ hd'; simp [P₀.distinct.ne hd'.symm]
        · simp
      have hEvalV (q : Path) :
          V ((P₀.color, b₁), P₀.target d) (q, v) = P₀.leftPhase d * (U b₁ 1 * (J * L₀) d (q.2, q.1)) := by
        rw [hVv_c0, Finset.sum_eq_single d]
        · simp
        · intro d' _ hd'; simp [P₀.distinct.ne hd'.symm]
        · simp
      simp_rw [hEvalU, hEvalV]
    · intro k _ hk
      have hk_ne : ∀ d : Qubit, k ≠ P₀.target d := fun d hd =>
        hk (Finset.mem_image.mpr ⟨d, Finset.mem_univ d, hd.symm⟩)
      have h0 : ∀ p, V ((P₀.color, b₀), k) (p, u) = 0 := fun p => by
        rw [hVu_c0]; exact Finset.sum_eq_zero fun d _ => by simp [hk_ne d]
      simp [h0]
  change ∑ k : Bus B, ∑ q : Path, (∑ p : Path, V ((P₀.color, b₀), k) (p, u) * ctx.ω.matrix p q) *
        star (V ((P₀.color, b₁), k) (q, v)) = 0 at hEntry
  rw [hRestrict] at hEntry
  -- Compute the RHS = `U b₀ 0 * star (U b₁ 1) * trace (L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ)`:
  have hTrEq :
      (∑ d : Qubit, ∑ q : Path,
        (∑ p : Path, (P₀.leftPhase d * (U b₀ 0 * L₀ d (p.2, p.1))) * ctx.ω.matrix p q) *
        star (P₀.leftPhase d * (U b₁ 1 * (J * L₀) d (q.2, q.1)))) =
      (U b₀ 0 * star (U b₁ 1)) * Matrix.trace (L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ) := by
    have hSwap : ∀ f : Path → ℂ, (∑ p : Path, f p) = ∑ p : Path, f (p.2, p.1) := fun f =>
      Fintype.sum_equiv (Equiv.prodComm Qubit Qubit) _ _ (fun ⟨_, _⟩ => rfl)
    have hTrForm : Matrix.trace (L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ) =
        ∑ d : Qubit, ∑ q : Path, (∑ p : Path, L₀ d p * ctx.swap.ω.matrix p q) *
          star ((J * L₀) d q) := by
      rw [show L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ = L₀ * ctx.swap.ω.matrix * (J * L₀)ᴴ by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hTrForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hSwap]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hSwap]
    have hph : P₀.leftPhase d * star (P₀.leftPhase d) = 1 := P₀.leftUnit d
    have hS : ctx.ω.matrix (q.2, q.1) (q.2, q.1) = ctx.swap.ω.matrix q q := rfl
    calc
      (∑ p : Path, P₀.leftPhase d * (U b₀ 0 * L₀ d p) * ctx.ω.matrix (p.2, p.1) (q.2, q.1)) *
          star (P₀.leftPhase d * (U b₁ 1 * (J * L₀) d q))
        = (P₀.leftPhase d * star (P₀.leftPhase d)) * (U b₀ 0 * star (U b₁ 1)) *
            ((∑ p : Path, L₀ d p * ctx.swap.ω.matrix p q) * star ((J * L₀) d q)) := by
          simp only [star_mul', Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by
            change P₀.leftPhase d * (U b₀ 0 * L₀ d p) * ctx.swap.ω.matrix p q *
                (star (P₀.leftPhase d) * (star (U b₁ 1) * star ((J * L₀) d q))) = _
            ring
      _ = U b₀ 0 * star (U b₁ 1) * ((∑ p : Path, L₀ d p * ctx.swap.ω.matrix p q) * star ((J * L₀) d q)) := by
          rw [hph, one_mul]
  rw [hTrEq] at hEntry
  exact mul_ne_zero (mul_ne_zero hb₀ (star_ne_zero.mpr hb₁)) hTrNZ hEntry

/-- **Unconditional Tile-Local `T4AGen` Transport Inside a Genuine Split Gate `g`:**
Generalizes `r3_3B3_step_siteA_T4AGen_local` (`Uncond.lean:1602`) from globally local `g`
(`S = ∅`) to ANY genuine split-or-local `g` (`IsR3SplitOrLocal g S`) whose split set `S`
avoids the 4 rows `{m p : p ∈ Path}` of the `T4AGen` tile. Uses ONLY `hFwd = 0`! -/
theorem r3_3B3_T4AGen_siteA_all_local_of_fwd (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (u : Bus B) (m Q : Path → Bus B)
    (UA : CMatrix Qubit Qubit) (VB : Qubit → CMatrix Qubit Qubit)
    (Ψ : CMatrix Path Path) (φ : Path → Path → ℂ)
    (hm : Function.Injective m) (hQ : Function.Injective Q) (hQu : Q (0, 0) = u)
    (hUAl : UAᴴ * UA = 1) (hVB : ∀ a, (VB a)ᴴ * VB a = 1 ∧ VB a * (VB a)ᴴ = 1)
    (hΨl : Ψᴴ * Ψ = 1) (hΨr : Ψ * Ψᴴ = 1)
    (hφ : ∀ q p, φ q p * star (φ q p) = 1)
    (hWeight : ∀ p, ∑ i : Path, ∑ j : Path, Ψ p i * ctx.ω.matrix i j * star (Ψ p j) = 1 / 4)
    (hIn : ∀ q p : Path, ∀ a b : Qubit, ∀ r : Path,
      localCircuit w ((a, b), m p) (r, Q q) = UA a q.1 * VB q.1 b q.2 * φ q p * Ψ p r)
    (hOut : ∀ (q : Path) (k : Bus B), (∀ p, k ≠ m p) → ∀ a b : Qubit, ∀ r : Path,
      localCircuit w ((a, b), k) (r, Q q) = 0)
    (g : SiteGate B) (hGr : g * gᴴ = 1) (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (hLocalRows : ∀ p : Path, m p ∉ S)
    (hFwd : let V := localLiftA g * localCircuit w
      ∀ q q' : Path, q ≠ q' →
        partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single (Q q) (Q q') 1) * Vᴴ) = 0) :
    Is3B3T4AGen ctx (w ++ [.siteA g]) u := by
  have hRowData (p : Path) := hS.1 (m p) (hLocalRows p)
  choose n D hDl hDr hLoc using hRowData
  have hn : Function.Injective n := by
    intro p₁ p₂ he
    by_contra hp
    have h0 (a d : Qubit) : D p₂ a d = 0 := by
      have hh := (r3_3B2_g_row_sat g hGr S hS).1 (m p₁) (hLocalRows p₁) (n p₁) (D p₁)
        (hDr p₁) (hLoc p₁) a d (m p₂) (fun h => hp (hm h).symm)
      rw [he, hLoc p₂, if_pos rfl] at hh
      exact hh
    have hDl2 := hDl p₂
    rw [show D p₂ = 0 from Matrix.ext h0, Matrix.mul_zero] at hDl2
    exact zero_ne_one hDl2
  let W := localCircuit w
  let V := localLiftA g * W
  let A (p : Path) := D p * UA
  let x (q p : Path) (a : Qubit) := A p a q.1
  let y (q : Path) (b : Qubit) := VB q.1 b q.2
  have hA (p : Path) : (A p)ᴴ * A p = 1 := unitary_mul_left _ _ (hDl p) hUAl
  have hIn' (q p : Path) (a b : Qubit) (r : Path) :
      V ((a, b), n p) (r, Q q) = x q p a * y q b * φ q p * Ψ p r := by
    change (localLiftA g * W) ((a, b), n p) (r, Q q) = _
    rw [siteA_product_entry]
    have hSum (d : Qubit) :
        ∑ k : Bus B, g (a, n p) (d, k) * W ((d, b), k) (r, Q q) =
          D p a d * W ((d, b), m p) (r, Q q) := by
      rw [Finset.sum_eq_single (m p)]
      · simp [hLoc p]
      · intro k _ hkm
        rw [(r3_3B2_g_row_sat g hGr S hS).1 (m p) (hLocalRows p) (n p) (D p) (hDr p) (hLoc p) a d k hkm,
          zero_mul]
      · simp
    simp_rw [hSum, W, hIn]
    simp only [x, y, A, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hOut' (q : Path) (k : Bus B) (hk : ∀ p, k ≠ n p) (a b : Qubit) (r : Path) :
      V ((a, b), k) (r, Q q) = 0 := by
    change (localLiftA g * W) ((a, b), k) (r, Q q) = 0
    rw [siteA_product_entry]
    refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : ∃ p, j = m p
    · obtain ⟨p, rfl⟩ := hj
      rw [hLoc p, if_neg (hk p), zero_mul]
    · push_neg at hj
      rw [show W ((d, b), j) (r, Q q) = 0 from hOut q j hj d b r, mul_zero]
  have hNorm (q p : Path) : ∑ a, x q p a * star (x q p a) = 1 := by
    simpa [x, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using
      congrFun (congrFun (hA p) q.1) q.1
  have hCross (q q' : Path) (hqq : q ≠ q') (a a' : Qubit) :
      ∑ p : Path, φ q p * star (φ q' p) * (x q p a * star (x q' p a')) = 0 := by
    obtain ⟨b, hb⟩ : ∃ b, y q b ≠ 0 := by
      by_contra! h; exact unitary_column_ne_zero (VB q.1) (hVB q.1).1 q.2 (funext h)
    obtain ⟨b', hb'⟩ : ∃ b', y q' b' ≠ 0 := by
      by_contra! h; exact unitary_column_ne_zero (VB q'.1) (hVB q'.1).1 q'.2 (funext h)
    let f' (k : Bus B) := columnBlock V k (Q q) * ctx.ω.matrix * (columnBlock V k (Q q'))ᴴ
    have hw := hFwd q q' hqq
    change partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single (Q q) (Q q') 1) * Vᴴ) = 0 at hw
    rw [readout_matrix_unit] at hw
    change (∑ k, f' k) = 0 at hw
    have hSum : (∑ k, f' k) = ∑ p : Path, f' (n p) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image n))]
      · exact Finset.sum_image (fun _ _ _ _ he => hn he)
      · intro k _ hk
        have hB : columnBlock V k (Q q) = 0 :=
          columnBlock_eq_zero_of_entries fun ⟨c, d⟩ r =>
            hOut' q k (fun p hp => hk (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp.symm⟩)) c d r
        simp [f', hB]
    have hTerm (p : Path) : f' (n p) (a, b) (a', b') =
        ((1 / 4 : ℂ) * (y q b * star (y q' b'))) *
          (φ q p * star (φ q' p) * (x q p a * star (x q' p a'))) := by
      have hW := hWeight p
      rw [Finset.sum_comm] at hW
      rw [← hW]
      simp only [f', columnBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, hIn',
        star_mul', Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hSum] at hw
    have he := congrFun (congrFun hw (a, b)) (a', b')
    simp only [Matrix.sum_apply, hTerm, Matrix.zero_apply, ← Finset.mul_sum] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (mul_ne_zero hb (star_ne_zero.mpr hb')))
  obtain ⟨θ, hθ, hθ', hFactor⟩ := r3_3B3_T4_refactor_cross_readouts x φ (0, 0) hNorm hφ hCross
  refine ⟨n, Q, A (0, 0), VB, Ψ, θ, hn, hQ, hQu, hA _, mul_eq_one_comm.mp (hA _),
    hVB, hΨl, hΨr, hθ, hθ', hWeight, ?_, ?_⟩
  · intro q p a b r
    rw [localCircuit_append_siteA]
    change V ((a, b), n p) (r, Q q) = _
    rw [hIn']
    change x q p a * y q b * φ q p * Ψ p r = x q (0, 0) a * y q b * θ q p * Ψ p r
    linear_combination (y q b * Ψ p r) * hFactor q p a
  · intro q k hk a b r
    rw [localCircuit_append_siteA]
    exact hOut' q k hk a b r

/-- **Unconditional Tile-Local `T4BGen` Transport Inside a Genuine Split Gate `g`:**
Inside ANY genuine split-or-local `g` (`IsR3SplitOrLocal g S`) whose split set `S` avoids
the 4 rows `{m p : p ∈ Path}` of a `T4BGen` tile, `hFwd = 0` ALONE proves
`Is3B3T4AGen ctx.swap ((w ++ [.siteA g]).map LocalLetter.swap) u`! -/
theorem r3_3B3_T4BGen_siteA_all_local_of_fwd (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (u : Bus B) (m Q : Path → Bus B)
    (UB : CMatrix Qubit Qubit) (VA : Qubit → CMatrix Qubit Qubit)
    (Ψ : CMatrix Path Path) (φ : Path → Path → ℂ)
    (hm : Function.Injective m) (hQ : Function.Injective Q) (hQu : Q (0, 0) = u)
    (hUBl : UBᴴ * UB = 1) (hUBr : UB * UBᴴ = 1)
    (hVA : ∀ a, (VA a)ᴴ * VA a = 1 ∧ VA a * (VA a)ᴴ = 1)
    (hΨl : Ψᴴ * Ψ = 1) (hΨr : Ψ * Ψᴴ = 1)
    (hφ : ∀ q p, φ q p * star (φ q p) = 1)
    (hWeight : ∀ p, ∑ i : Path, ∑ j : Path, Ψ p i * ctx.swap.ω.matrix i j * star (Ψ p j) = 1 / 4)
    (hIn : ∀ q p : Path, ∀ b a : Qubit, ∀ r : Path,
      localCircuit (w.map LocalLetter.swap) ((b, a), m p) (r, Q q) =
        UB b q.1 * VA q.1 a q.2 * φ q p * Ψ p r)
    (hOut : ∀ (q : Path) (k : Bus B), (∀ p, k ≠ m p) → ∀ b a : Qubit, ∀ r : Path,
      localCircuit (w.map LocalLetter.swap) ((b, a), k) (r, Q q) = 0)
    (g : SiteGate B) (hGr : g * gᴴ = 1) (S : Set (Bus B)) (hS : IsR3SplitOrLocal g S)
    (hLocalRows : ∀ p : Path, m p ∉ S)
    (hFwd : let V := localLiftA g * localCircuit w
      ∀ q q' : Path, q ≠ q' →
        partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single (Q q) (Q q') 1) * Vᴴ) = 0) :
    Is3B3T4AGen ctx.swap ((w ++ [LocalLetter.siteA g]).map LocalLetter.swap) u := by
  have hRowData (p : Path) := hS.1 (m p) (hLocalRows p)
  choose n D hDl hDr hLoc using hRowData
  have hn : Function.Injective n := by
    intro p₁ p₂ he
    by_contra hp
    have h0 (a d : Qubit) : D p₂ a d = 0 := by
      have hh := (r3_3B2_g_row_sat g hGr S hS).1 (m p₁) (hLocalRows p₁) (n p₁) (D p₁)
        (hDr p₁) (hLoc p₁) a d (m p₂) (fun h => hp (hm h).symm)
      rw [he, hLoc p₂, if_pos rfl] at hh
      exact hh
    have hDl2 := hDl p₂
    rw [show D p₂ = 0 from Matrix.ext h0, Matrix.mul_zero] at hDl2
    exact zero_ne_one hDl2
  let W' := localCircuit (w.map LocalLetter.swap)
  let V' := localLiftB g * W'
  let Bmat (e : Qubit) (p : Path) := D p * VA e
  let x (q p : Path) (a : Qubit) := Bmat q.1 p a q.2
  let y (q : Path) (b : Qubit) := UB b q.1
  have hBmat (e : Qubit) (p : Path) : (Bmat e p)ᴴ * Bmat e p = 1 :=
    unitary_mul_left _ _ (hDl p) (hVA e).1
  have hV'_entry (b a : Qubit) (k t : Bus B) (p : Path) :
      V' ((b, a), k) (p, t) = ∑ x : Qubit, ∑ j : Bus B, g (a, k) (x, j) * W' ((b, x), j) (p, t) := by
    change (localLiftB g * W') ((b, a), k) (p, t) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun x _ => by simp
    · intro b' _ hb'; refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm hb']
    · simp
  have hIn' (q p : Path) (b a : Qubit) (r : Path) :
      V' ((b, a), n p) (r, Q q) = y q b * x q p a * φ q p * Ψ p r := by
    rw [hV'_entry]
    have hSum (d : Qubit) :
        ∑ j : Bus B, g (a, n p) (d, j) * W' ((b, d), j) (r, Q q) =
          D p a d * W' ((b, d), m p) (r, Q q) := by
      rw [Finset.sum_eq_single (m p)]
      · simp [hLoc p]
      · intro j _ hjm
        rw [(r3_3B2_g_row_sat g hGr S hS).1 (m p) (hLocalRows p) (n p) (D p) (hDr p) (hLoc p) a d j hjm,
          zero_mul]
      · simp
    simp_rw [hSum, W', hIn]
    simp only [x, y, Bmat, Matrix.mul_apply]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hOut' (q : Path) (k : Bus B) (hk : ∀ p, k ≠ n p) (b a : Qubit) (r : Path) :
      V' ((b, a), k) (r, Q q) = 0 := by
    rw [hV'_entry]
    refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : ∃ p, j = m p
    · obtain ⟨p, rfl⟩ := hj; rw [hLoc p, if_neg (hk p), zero_mul]
    · push_neg at hj; rw [show W' ((b, d), j) (r, Q q) = 0 from hOut q j hj b d r, mul_zero]
  have hFwd' (q q' : Path) (hqq : q ≠ q') :
      partialTraceRight (V' * (ctx.swap.ω.matrix ⊗ₖ Matrix.single (Q q) (Q q') 1) * V'ᴴ) = 0 := by
    have hVswap : V' = swapWholeMatrix (localLiftA g * localCircuit w) := by
      simp only [V', W', swapWholeMatrix_mul, localLiftA_swap, localCircuit_swap]
    rw [hVswap, swap_matter_readout, hFwd q q' hqq]; rfl
  have hNorm (q p : Path) : ∑ a, x q p a * star (x q p a) = 1 := by
    simpa [x, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using
      congrFun (congrFun (hBmat q.1 p) q.2) q.2
  have hCross (q q' : Path) (hqq : q ≠ q') (a a' : Qubit) :
      ∑ p : Path, φ q p * star (φ q' p) * (x q p a * star (x q' p a')) = 0 := by
    obtain ⟨b, hb⟩ : ∃ b, y q b ≠ 0 := by
      by_contra! h; exact unitary_column_ne_zero UB hUBl q.1 (funext h)
    obtain ⟨b', hb'⟩ : ∃ b', y q' b' ≠ 0 := by
      by_contra! h; exact unitary_column_ne_zero UB hUBl q'.1 (funext h)
    let f' (k : Bus B) := columnBlock V' k (Q q) * ctx.swap.ω.matrix * (columnBlock V' k (Q q'))ᴴ
    have hw := hFwd' q q' hqq
    rw [readout_matrix_unit] at hw
    change (∑ k, f' k) = 0 at hw
    have hSum : (∑ k, f' k) = ∑ p : Path, f' (n p) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image n))]
      · exact Finset.sum_image (fun _ _ _ _ he => hn he)
      · intro k _ hk
        have hB : columnBlock V' k (Q q) = 0 :=
          columnBlock_eq_zero_of_entries fun ⟨c, d⟩ r =>
            hOut' q k (fun p hp => hk (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp.symm⟩)) c d r
        simp [f', hB]
    have hTerm (p : Path) : f' (n p) (b, a) (b', a') =
        ((1 / 4 : ℂ) * (y q b * star (y q' b'))) *
          (φ q p * star (φ q' p) * (x q p a * star (x q' p a'))) := by
      have hW := hWeight p
      rw [Finset.sum_comm] at hW
      rw [← hW]
      simp only [f', columnBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, hIn',
        star_mul', Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hSum] at hw
    have he := congrFun (congrFun hw (b, a)) (b', a')
    simp only [Matrix.sum_apply, hTerm, Matrix.zero_apply, ← Finset.mul_sum] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (mul_ne_zero hb (star_ne_zero.mpr hb')))
  obtain ⟨θ, hθ, hθ', hFactor⟩ := r3_3B3_T4_refactor_cross_readouts x φ (0, 0) hNorm hφ hCross
  refine ⟨n, Q, UB, fun e => Bmat e (0, 0), Ψ, θ, hn, hQ, hQu, hUBl, hUBr,
    fun e => ⟨hBmat e (0, 0), mul_eq_one_comm.mp (hBmat e (0, 0))⟩,
    hΨl, hΨr, hθ, hθ', hWeight, ?_, ?_⟩
  · intro q p b a r
    simp only [List.map_append, List.map_cons, List.map_nil, LocalLetter.swap]
    rw [localCircuit_append_siteB]
    change V' ((b, a), n p) (r, Q q) = _
    rw [hIn']
    change y q b * x q p a * φ q p * Ψ p r = y q b * x q (0, 0) a * θ q p * Ψ p r
    linear_combination (y q b * Ψ p r) * hFactor q p a
  · intro q k hk b a r
    simp only [List.map_append, List.map_cons, List.map_nil, LocalLetter.swap]
    rw [localCircuit_append_siteB]
    exact hOut' q k hk b a r

/-! ## Section 4: Reduced Residual Obligations & Master Native Consumer Assembly (Both Orientations) -/

/-- **Reduced Pinching Residual (`Is3B3ExteriorLockedPinchingA`):**
After `r3_3B3_siteA_adjoint_pinch_exterior_pair_locking`, `r3_3B3_siteA_pinch_of_type1_edge`,
`r3_3B3_siteA_forward_pinch_of_pairedB_edges`, `r3_3B3_siteA_forward_pinch_of_T4_frame_edges`,
and `r3_3B3_siteA_forward_pinch_of_T4B_opposite_frames`, ONLY the genuinely exterior-locked
mixed-tile configurations on `c₀` (where `c₀` avoids local outputs, internal splits, `T1`,
and orthogonal Bob-ray collisions) remain to be pinched. -/
def Is3B3ExteriorLockedPinchingA (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (c₀ : GraphComp H hH) : Prop :=
  ∀ w : List (LocalLetter B), Is3B3LegalWord ctx w → Is3B3PairWord ctx w →
    (¬ ∀ u, Is3B3T1 ctx w u) →
    ∀ g, localLiftA g ∈ ctx.G → (¬ IsR3SplitOrLocal g ∅) →
      ∀ S, IsR3SplitOrLocal g S →
      let W := localCircuit w
      let V := localLiftA g * W
      ((∀ u ∈ compSet H hH c₀, ¬ Is3B3T1 ctx w u) →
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

/-- **Pinching Reduction Theorem (`Is3B3ExteriorLockedPinchingA → Is3B3MixedSplitPinchingA`):**
Unconditionally discharges ALL `T1`-in-`c₀`, local-output-in-`c₀`, internal-split-in-`c₀`,
and cross-tile-pair-edge cases of `Is3B3MixedSplitPinchingA`! -/
theorem r3_3B3_mixedSplitPinchingA_of_exteriorLocked (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hExtLock : Is3B3ExteriorLockedPinchingA ctx H hH c₀) :
    Is3B3MixedSplitPinchingA ctx := by
  intro w hLegal hPair hMixed g hg hSplit S hS
  obtain ⟨hFwdRed, hAdjRed⟩ := hExtLock w hLegal hPair hMixed g hg hSplit S hS
  constructor
  · by_cases hT1 : ∃ u ∈ compSet H hH c₀, Is3B3T1 ctx w u
    · obtain ⟨u, hu, hT1u⟩ := hT1
      obtain ⟨v, hv⟩ := component_incident H hH c₀ (by omega) u hu
      have huv : u ≠ v := fun h => hv (by simpa [h] using hDiag v)
      exact (r3_3B3_siteA_pinch_of_type1_edge ctx H hH hDiag hNe hKern w hLegal.1 g hg S hS
        u v huv hv hT1u).1
    · push_neg at hT1
      exact hFwdRed hT1
  · rcases r3_3B3_siteA_adjoint_pinch_exterior_pair_locking ctx H hH hDiag hNe hKern c₀ hCard
      w hLegal.1 hPair g hg S hS with hPinch | hLock
    · exact hPinch
    · exact hAdjRed hLock

/-- **Reduced Residual Column Premise (`Is3B3SplitT4AndPairBExtResidualA`):**
After unconditionally discharging:
  - `T1` (`Master.lean:971`),
  - `PairFixedA` (ALL cases including `2c-oppC` & `2d`, `FinishAll.lean:2323`),
  - internal `PairFixedB` (`3c-int` even with `Tr = 0`!, `Master.lean:2603`),
  - asymmetric `PairFixedB` (`3b-comp`, `Master.lean:1448`),
  - tile-local `PairFixedB` (`m₀ ∉ S, m₁ ∉ S`, `r3_3B3_pairFixedB_siteA_both_local_of_fwd`),
  - `3c-oppC` exterior `PairFixedB` with `Tr(L₀ ω_swap L₀ᴴ Jᴴ) ≠ 0`,
  - tile-local `T4AGen` (`∀ p, m p ∉ S`, `r3_3B3_T4AGen_siteA_all_local_of_fwd`), and
  - tile-local `T4BGen` (`∀ p, m p ∉ S`, `r3_3B3_T4BGen_siteA_all_local_of_fwd`),
ONLY genuinely split columns of:
  (1) exterior-split `PairFixedB` (`m₀ ∈ S ∧ m₁ ∈ S`, BOTH legs in `S`, exterior, and if
      opposite-colored then `Tr(L₀ ω_swap L₀ᴴ Jᴴ) = 0`),
  (2) genuinely split `T4AGen` (`∃ p, m p ∈ S`), and
  (3) genuinely split `T4BGen` (`∃ p, m p ∈ S`)
remain! -/
def Is3B3SplitT4AndPairBExtResidualA (ctx : QuantumContext B) : Prop :=
  ∀ w : List (LocalLetter B), Is3B3LegalWord ctx w → Is3B3PairWord ctx w →
    (¬ ∀ u, Is3B3T1 ctx w u) →
    ∀ g, localLiftA g ∈ ctx.G → (¬ IsR3SplitOrLocal g ∅) →
      ∀ S, IsR3SplitOrLocal g S →
      let V := localLiftA g * localCircuit w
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
              (P₁.color = 1 - P₀.color →
                Matrix.trace (L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ) = 0))) ∨
         ((Is3B3T4AGen ctx w u ∨ Is3B3T4AGen ctx.swap (w.map LocalLetter.swap) u) ∧
          ∃ k, columnBlock (localCircuit w) k u ≠ 0 ∧ k ∈ S)) →
        Is3B3T1 ctx (w ++ [.siteA g]) u ∨
        Is3B3PairFixedA ctx (w ++ [.siteA g]) u ∨
        Is3B3PairFixedB ctx (w ++ [.siteA g]) u ∨
        Is3B3T4AGen ctx (w ++ [.siteA g]) u ∨
        Is3B3T4AGen ctx.swap ((w ++ [LocalLetter.siteA g]).map LocalLetter.swap) u

/-- **Residual Column Reduction Theorem (`Is3B3SplitT4AndPairBExtResidualA → Is3B3ResidualSplitColumnsExceptPairA`):**
Unconditionally discharges ALL tile-local `PairFixedB`, asymmetric `PairFixedB` (`3b-comp` via
`Master.lean:1448`), opposite-color `PairFixedB` with `Tr(M Jᴴ) ≠ 0` (`3c-oppC`), tile-local
`T4AGen`, and tile-local `T4BGen` columns inside any genuine split gate `g`! -/
theorem r3_3B3_residualSplitColumnsExceptPairA_of_splitOnly (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0, b) (0, b') = ctx.ω.matrix (1, b) (1, b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a, 0) (a', 0) = ctx.ω.matrix (a, 1) (a', 1))
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSplitRes : Is3B3SplitT4AndPairBExtResidualA ctx) :
    Is3B3ResidualSplitColumnsExceptPairA ctx := by
  intro w hLegal hPair hMixed g hg hGenuine S hS
  dsimp only
  intro hFwd hAdj u hNotT1 hNotPA hNotInt
  have hGr : g * gᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  rcases hPair u with hT1 | hPA | hPB | hT4A | hT4B
  · exact (hNotT1 hT1).elim
  · exact (hNotPA hPA).elim
  · obtain ⟨m₀, m₁, v, U, J, L₀, L₁, hm, hvu, hU, hJ, hComp, hEq, hu, hv⟩ := hPB
    have hNZ := pairFixedA_col_block_ne_zero ctx.swap (w.map LocalLetter.swap) u m₀ m₁ v
      U J L₀ L₁ hm hU hComp hu
    have hHit₀ : columnBlock (localCircuit w) m₀ u ≠ 0 :=
      mt (columnBlock_swap_eq_zero_iff w m₀ u).mpr hNZ.1
    have hHit₁ : columnBlock (localCircuit w) m₁ u ≠ 0 :=
      mt (columnBlock_swap_eq_zero_iff w m₁ u).mpr hNZ.2
    -- Synchronized split law (`Master.lean:1448`): `m₀ ∈ S ↔ m₁ ∈ S` (eliminates `3b-comp`!)
    have hSync : m₀ ∈ S ↔ m₁ ∈ S :=
      r3_3B3_pairFixedB_siteA_split_synchronous ctx H hH hDiag hNe hKern hEqA hEqB hSliceB
        w hLegal.1 g hg S hS u m₀ m₁ hm
        ⟨m₀, m₁, v, U, J, L₀, L₁, hm, hvu, hU, hJ, hComp, hEq, hu, hv⟩ hHit₀ hHit₁
    by_cases hm₀ : m₀ ∈ S
    · have hm₁ : m₁ ∈ S := hSync.mp hm₀
      obtain ⟨P₀⟩ := r3_splitPacket g hGr S hS m₀ hm₀
      obtain ⟨P₁⟩ := r3_splitPacket g hGr S hS m₁ hm₁
      have hExt₀ : P₀.partner ≠ m₁ := by
        intro hEqP
        apply hNotInt
        refine ⟨m₀, m₁, P₀.color, P₀.target, P₀.leftPhase, P₀.rightPhase, P₀.distinct,
          fun d => ⟨P₀.leftUnit d, P₀.rightUnit d⟩, P₀.opposite, P₀.leftColumn,
          by simpa only [hEqP] using P₀.rightColumn,
          by simpa only [hEqP] using P₀.row,
          Or.inr ⟨v, U, J, L₀, L₁, hm, hvu, hU, hJ, hComp, hEq, hu, hv⟩⟩
      have hExt₁ : P₁.partner ≠ m₀ := by
        intro hEqP
        apply hNotInt
        refine ⟨m₁, m₀, P₁.color, P₁.target, P₁.leftPhase, P₁.rightPhase, P₁.distinct,
          fun d => ⟨P₁.leftUnit d, P₁.rightUnit d⟩, P₁.opposite, P₁.leftColumn,
          by simpa only [hEqP] using P₁.rightColumn,
          by simpa only [hEqP] using P₁.row,
          Or.inr ⟨v, U, -J, L₁, L₀, hm.symm, hvu, hU, by simp [hJ],
            by simpa only [add_comm] using hComp, hEq.symm,
            fun b a k p => by
              rw [hu]; by_cases h0 : k = m₀
              · subst h0; simp [hm]
              · simp [h0],
            fun b a k p => by
              rw [hv]; by_cases h0 : k = m₀
              · subst h0; simp [hm, Matrix.neg_mul, Matrix.neg_apply]
              · simp [h0, Matrix.neg_mul, Matrix.neg_apply]⟩⟩
      have hTrCond : P₁.color = 1 - P₀.color →
          Matrix.trace (L₀ * ctx.swap.ω.matrix * L₀ᴴ * Jᴴ) = 0 := by
        intro hOpp
        by_contra hTrNZ
        exact r3_3B3_pairFixedB_siteA_exterior_oppColor_impossible_of_trace_ne_zero ctx w u
          m₀ m₁ v U J L₀ L₁ hm hU hu hv g P₀ P₁ hExt₀ hExt₁ hOpp hTrNZ (hFwd u v hvu.symm)
      exact hSplitRes w hLegal hPair hMixed g hg hGenuine S hS hFwd hAdj u hNotT1 hNotPA hNotInt
        (Or.inl ⟨m₀, m₁, v, U, J, L₀, L₁, hm, hvu, hU, hJ, hComp, hEq, hu, hv, hm₀, hm₁,
          ⟨P₀, P₁, hExt₀, hExt₁, hTrCond⟩⟩)
    · have hm₁ : m₁ ∉ S := mt hSync.mpr hm₀
      exact Or.inr (Or.inr (Or.inl (r3_3B3_pairFixedB_siteA_both_local_of_fwd ctx w u m₀ m₁ v
        U J L₀ L₁ hm hvu hU hJ hComp hEq hu hv g hGr S hS hm₀ hm₁ (hFwd u v hvu.symm))))
  · by_cases hTouchS : ∃ k, columnBlock (localCircuit w) k u ≠ 0 ∧ k ∈ S
    · exact hSplitRes w hLegal hPair hMixed g hg hGenuine S hS hFwd hAdj u hNotT1 hNotPA hNotInt
        (Or.inr ⟨Or.inl hT4A, hTouchS⟩)
    · push_neg at hTouchS
      obtain ⟨m, Q, UA, VB, Ψ, φ, hm, hQ, hQu, hUAl, _, hVB, hΨl, hΨr, hφ, _, hWeight, hIn, hOut⟩ := hT4A
      have hLocRows : ∀ p : Path, m p ∉ S := by
        intro p
        have hNZ : columnBlock (localCircuit w) (m p) u ≠ 0 := by
          intro hz
          obtain ⟨a0, ha0⟩ : ∃ a, UA a 0 ≠ 0 := by
            by_contra! h; exact unitary_column_ne_zero UA hUAl 0 (funext h)
          obtain ⟨b0, hb0⟩ : ∃ b, VB 0 b 0 ≠ 0 := by
            by_contra! h; exact unitary_column_ne_zero (VB 0) (hVB 0).1 0 (funext h)
          obtain ⟨r0, hr0⟩ : ∃ r, Ψ p r ≠ 0 := by
            by_contra! h
            have h1 := congrFun (congrFun hΨr p) p
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
          have hφne : φ (0, 0) p ≠ 0 := fun h0 => by
            have h1 := hφ (0, 0) p; rw [h0, zero_mul] at h1; exact zero_ne_one h1
          have he := congrFun (congrFun hz (a0, b0)) r0
          change localCircuit w ((a0, b0), m p) (r0, u) = 0 at he
          rw [← hQu, hIn] at he
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hb0) hφne) hr0 he
        exact hTouchS (m p) hNZ
      exact Or.inr (Or.inr (Or.inr (Or.inl (r3_3B3_T4AGen_siteA_all_local_of_fwd ctx w u m Q
        UA VB Ψ φ hm hQ hQu hUAl hVB hΨl hΨr hφ hWeight hIn hOut g hGr S hS hLocRows
        (fun q q' hqq => hFwd (Q q) (Q q') (fun h => hqq (hQ h)))))))
  · by_cases hTouchS : ∃ k, columnBlock (localCircuit w) k u ≠ 0 ∧ k ∈ S
    · exact hSplitRes w hLegal hPair hMixed g hg hGenuine S hS hFwd hAdj u hNotT1 hNotPA hNotInt
        (Or.inr ⟨Or.inr hT4B, hTouchS⟩)
    · push_neg at hTouchS
      obtain ⟨m, Q, UB, VA, Ψ, φ, hm, hQ, hQu, hUBl, hUBr, hVA, hΨl, hΨr, hφ, _, hWeight, hIn, hOut⟩ := hT4B
      have hLocRows : ∀ p : Path, m p ∉ S := by
        intro p
        have hNZ : columnBlock (localCircuit (w.map LocalLetter.swap)) (m p) u ≠ 0 := by
          intro hz
          obtain ⟨b0, hb0⟩ : ∃ b, UB b 0 ≠ 0 := by
            by_contra! h; exact unitary_column_ne_zero UB hUBl 0 (funext h)
          obtain ⟨a0, ha0⟩ : ∃ a, VA 0 a 0 ≠ 0 := by
            by_contra! h; exact unitary_column_ne_zero (VA 0) (hVA 0).1 0 (funext h)
          obtain ⟨r0, hr0⟩ : ∃ r, Ψ p r ≠ 0 := by
            by_contra! h
            have h1 := congrFun (congrFun hΨr p) p
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
          have hφne : φ (0, 0) p ≠ 0 := fun h0 => by
            have h1 := hφ (0, 0) p; rw [h0, zero_mul] at h1; exact zero_ne_one h1
          have he := congrFun (congrFun hz (b0, a0)) r0
          change localCircuit (w.map LocalLetter.swap) ((b0, a0), m p) (r0, u) = 0 at he
          rw [← hQu, hIn] at he
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 ha0) hφne) hr0 he
        exact hTouchS (m p) (mt (columnBlock_swap_eq_zero_iff w (m p) u).mpr hNZ)
      exact Or.inr (Or.inr (Or.inr (Or.inr (r3_3B3_T4BGen_siteA_all_local_of_fwd ctx w u m Q
        UB VA Ψ φ hm hQ hQu hUBl hUBr hVA hΨl hΨr hφ hWeight hIn hOut g hGr S hS hLocRows
        (fun q q' hqq => hFwd (Q q) (Q q') (fun h => hqq (hQ h)))))))

/-- **Master Native Verdict Assembly (`V2.V.ROWS.Q.3.3B3`, Both Orientations):**
Composes our unconditional pinching and residual reductions on BOTH `ctx` and `ctx.swap`
with `r3_3B3_mixed_split_closedA_of_pinching_and_residual` (`Master.lean:3005`),
`r3_3B3_siteA_step_pairFixedA_of_pinches` (`FinishAll.lean:2323`), and
`r3_3B3_not_gie_of_mixed_split_or_signedPacketSpan_defect` (`PairAppend3B3.lean:454`) to
return the literal native verdict `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)`! -/
theorem r3_3B3_pinchTile_not_gie (m : Model) (ctx : QuantumContext B)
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
    (hPinchA : Is3B3ExteriorLockedPinchingA ctx H hH c₀)
    (hPinchB : Is3B3ExteriorLockedPinchingA ctx.swap H hH c₀)
    (hSplitResA : Is3B3SplitT4AndPairBExtResidualA ctx)
    (hSplitResB : Is3B3SplitT4AndPairBExtResidualA ctx.swap) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hSwap : ctx.swap.swap = ctx := by cases ctx; rfl
  have hKernSwap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0 :=
    fun X => (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)
  have hSliceA' : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0 := by
    rw [hSwap]; exact hSliceA
  have hFullPinchA : Is3B3MixedSplitPinchingA ctx :=
    r3_3B3_mixedSplitPinchingA_of_exteriorLocked ctx H hH hDiag hNe hKern c₀ hCard hPinchA
  have hFullPinchB : Is3B3MixedSplitPinchingA ctx.swap :=
    r3_3B3_mixedSplitPinchingA_of_exteriorLocked ctx.swap H hH hDiag hNe hKernSwap c₀ hCard hPinchB
  have hRemA : Is3B3ResidualSplitColumnsExceptPairA ctx :=
    r3_3B3_residualSplitColumnsExceptPairA_of_splitOnly ctx H hH hDiag hNe hKern
      hEqA hEqB hSliceB hSplitResA
  have hRemB : Is3B3ResidualSplitColumnsExceptPairA ctx.swap :=
    r3_3B3_residualSplitColumnsExceptPairA_of_splitOnly ctx.swap H hH hDiag hNe hKernSwap
      hEqB hEqA hSliceA' hSplitResB
  have hResA : Is3B3ResidualSplitColumnsA ctx := by
    intro w' hw' hPair' hMixed' g hg hGen S hS
    dsimp only; intro hF hA u hu hInt
    by_cases hPA : Is3B3PairFixedA ctx w' u
    · rcases r3_3B3_siteA_step_pairFixedA_of_pinches ctx H hH hDiag hNe hKern c₀ hCard
        hEqA hEqB hSliceA ((hSliceB 1).mpr (by simp)) w' hw'.1 hPair' g hg S hS u hPA hF hA with hT | hP
      · exact Or.inl hT
      · exact Or.inr (Or.inl hP)
    · exact hRemA w' hw' hPair' hMixed' g hg hGen S hS hF hA u hu hPA hInt
  have hResB : Is3B3ResidualSplitColumnsA ctx.swap := by
    intro w' hw' hPair' hMixed' g hg hGen S hS
    dsimp only; intro hF hA u hu hInt
    by_cases hPA : Is3B3PairFixedA ctx.swap w' u
    · rcases r3_3B3_siteA_step_pairFixedA_of_pinches ctx.swap H hH hDiag hNe hKernSwap c₀ hCard
        hEqB hEqA hSliceB ((hSliceA' 1).mpr (by simp)) w' hw'.1 hPair' g hg S hS u hPA hF hA with hT | hP
      · exact Or.inl hT
      · exact Or.inr (Or.inl hP)
    · exact hRemB w' hw' hPair' hMixed' g hg hGen S hS hF hA u hu hPA hInt
  have hClosedA : Is3B3MixedSplitClosedA ctx :=
    r3_3B3_mixed_split_closedA_of_pinching_and_residual ctx H hH hDiag hNe hKern c₀ hCard
      hEqA hEqB hSliceA hSliceB hFullPinchA hResA
  have hClosedB : Is3B3MixedSplitClosedA ctx.swap :=
    r3_3B3_mixed_split_closedA_of_pinching_and_residual ctx.swap H hH hDiag hNe hKernSwap c₀ hCard
      hEqB hEqA hSliceB hSliceA' hFullPinchB hResB
  exact r3_3B3_not_gie_of_mixed_split_or_signedPacketSpan_defect m ctx H hH hDiag hNe hKern
    c₀ hCard hEqA hEqB ((hSliceA 1).mpr (by simp)) ((hSliceB 1).mpr (by simp))
    w hLeg hTerm ρ hρ hNative (Or.inl ⟨hClosedA, hClosedB⟩)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PinchTileClose3B3
