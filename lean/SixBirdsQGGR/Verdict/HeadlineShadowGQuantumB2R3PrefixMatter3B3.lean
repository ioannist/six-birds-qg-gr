import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PrefixSplit3B3
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Finish3B3
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3

/-! # Full-Sum Prefix Matter Resolution & `T · Π_t` Pullback Bridges for `3B-III`

Mechanizes the uniform arbitrary-bus (`[Fintype B] [DecidableEq B] [Nonempty B]`)
algebraic bridges of `ROUTE-B2-R3-3B3-PREFIX-MATTER-RESOLUTION`:

- **Full-sum matter readout (`fullMatterBlock`, `partialTraceRight_matrixUnit_eq_fullMatterBlock`,
  `wordObservable_matter_eq_trace_fullMatterBlock`):**
  Identifies `partialTraceRight (W * (ω ⊗ₖ E_{r, s}) * Wᴴ)` with the full output sum
  `∑ m, matterBlock ω W m r s`, and `wordObservable ω W (A ⊗ₖ 1) s r` with its trace
  against `A`.
- **Strict-kernel Hermitian-factor law (`fullMatterBlock_eq_phase_smul`,
  `fullMatterBlock_factor_isHermitian`, `fullMatterBlock_entry_zero_of_transpose_zero`):**
  Every `W ∈ ctx.G` satisfies `fullMatterBlock ω W i j = H j i • A_W` (`i ≠ j`) with a
  single **Hermitian** `4×4` factor `A_W`. Consequently, any entry `(p, q)` whose
  transpose entry `(q, p)` vanishes must itself vanish identically.
- **Full-sum L3-MAT first-split exact `Z_site`-balance law (`first_splitA_z_balanced`,
  `first_splitB_z_balanced`):**
  Applies Module #91's L3-MAT to the full output sum after a bus-monomial prefix `W`
  and proves that every split pair `(r, s)` at the first split satisfies
  `activeSliceA (U r * ω * (U s)ᴴ) 0 0 = activeSliceA (U r * ω * (U s)ᴴ) 1 1`
  (and the Bob counterpart).
- **Zero-free rank-3 slice lemma (`sliceA_r3_rankOne_ne_zero`):**
  Under equatorial rank-3 Alice slices (`sliceSubspaceA_r3 ω = {M | M 0 0 = M 1 1}`),
  `ker(sliceA_r3 ω) = span{Z_2}` (rank 2), so no nonzero rank-1 operator `|v⟩⟨u|`
  can be annihilated by `sliceA_r3 ω`.
- **Frozen family `ℱ = {Π_t, T · Π_t, T²}` pullback & 3-branch return bridge
  (`terminal_prefix_seed_pullback_in_strict`, `terminal_prefix_reached_pullback_in_strict`,
  `r3_3B3_no_terminal_of_frozen_family_defect`, `r3_3B3_not_gie_of_multisplit_trichotomy`):**
  Pulls every native seed (including `outputOrderSign Prod.fst`) through `T · Π_t` via
  `mixed_word_observable_in_strict` and assembles the three multisplit endpoints with
  `r3_3B3_at_most_one_split_no_terminal_word` into `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)`.
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PrefixMatter3B3

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3Uncond (columnBlock)
open HeadlineShadowGQuantumB2R3CloseAll
open HeadlineShadowGQuantumB2R3Finish3B3
open HeadlineShadowGQuantumB2R3Defect3B3
open HeadlineShadowGQuantumB2R3PrefixSplit3B3

open private clock_block_mul from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll
open private matterBlock_localLiftA_split_entry matterBlock_localLiftB_split_entry
  qubit_one_sub_ne from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PrefixSplit3B3

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

variable {B : Type} [Fintype B] [DecidableEq B]

/-! ## Full-Sum Matter Readout & Strict-Kernel Hermitian-Factor Law -/

/-- Full output-sum matter readout `M(W)_{r, s} = ∑ m, matterBlock ω W m r s`. -/
def fullMatterBlock (ω : PMat) (W : Gate B) (r s : Bus B) : PMat :=
  ∑ m : Bus B, matterBlock ω W m r s

/-- The partial trace over the bus of `W * (ω ⊗ₖ E_{r, s}) * Wᴴ` equals `fullMatterBlock ω W r s`. -/
theorem partialTraceRight_matrixUnit_eq_fullMatterBlock (ω : PMat) (W : Gate B) (r s : Bus B) :
    partialTraceRight (W * (ω ⊗ₖ Matrix.single r s (1 : ℂ)) * Wᴴ) = fullMatterBlock ω W r s := by
  ext p q
  simp only [partialTraceRight, fullMatterBlock, Matrix.sum_apply, matterBlock,
    Matrix.mul_apply, Matrix.conjTranspose_apply, columnBlock, Matrix.of_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun y _ => ?_
      simp [Matrix.kroneckerMap_apply]
    · intro k _ hkr
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm hkr]
    · simp
  · intro l _ hls
    refine Finset.sum_eq_zero fun x _ => ?_
    have hZero : (W * (ω ⊗ₖ Matrix.single r s (1 : ℂ))) (p, m) (x, l) = 0 := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm hls]
    rw [← Matrix.mul_apply, hZero, zero_mul]
  · simp

/-- Exact trace pairing between a matter seed `A ⊗ₖ 1` pulled back by `W` and `fullMatterBlock`. -/
theorem wordObservable_matter_eq_trace_fullMatterBlock (ω : PMat) (W : Gate B)
    (A : PMat) (r s : Bus B) :
    wordObservable ω W (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) s r =
      (A * fullMatterBlock ω W r s).trace := by
  have hL : wordObservable ω W (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) s r =
      (wordObservable ω W (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        Matrix.single r s (1 : ℂ)).trace := by
    simp [Matrix.trace_mul_single]
  rw [hL]
  have hTr : (wordObservable ω W (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
      Matrix.single r s (1 : ℂ)).trace =
      ((A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        (W * (ω ⊗ₖ Matrix.single r s (1 : ℂ)) * Wᴴ)).trace := by
    let V : Gate B := Wᴴ * (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W
    have h1 : (wordObservable ω W (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
        Matrix.single r s (1 : ℂ)).trace =
        (V * (ω ⊗ₖ Matrix.single r s (1 : ℂ))).trace := by
      change (∑ i : Bus B, ∑ j : Bus B, (ω * columnBlock V i j).trace *
          Matrix.single r s (1 : ℂ) j i) =
        ∑ a : Whole (Bus B), (V * (ω ⊗ₖ Matrix.single r s (1 : ℂ))) a a
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single r]
        · simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one]
          conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
          rw [Finset.sum_eq_single s]
          · change (ω * columnBlock V s r).trace =
              (columnBlock (V * (ω ⊗ₖ Matrix.single r s (1 : ℂ))) s s).trace
            conv_rhs => rw [clock_block_mul]
            rw [Finset.sum_eq_single r]
            · have hBlk : columnBlock (ω ⊗ₖ Matrix.single r s (1 : ℂ)) r s = ω := by
                ext p q; simp [columnBlock, Matrix.kroneckerMap_apply]
              rw [hBlk, Matrix.trace_mul_comm]
            · intro k _ hkr
              have hBlk : columnBlock (ω ⊗ₖ Matrix.single r s (1 : ℂ)) k s = 0 := by
                ext p q; simp [columnBlock, Matrix.kroneckerMap_apply, Ne.symm hkr]
              rw [hBlk, Matrix.mul_zero]
            · simp
          · intro l _ hls
            have hZero : ∀ p : Path, (V * (ω ⊗ₖ Matrix.single r s (1 : ℂ))) (p, l) (p, l) = 0 := by
              intro p
              simp only [Matrix.mul_apply, Fintype.sum_prod_type]
              refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k _ => ?_
              simp [Matrix.kroneckerMap_apply, Ne.symm hls]
            exact Finset.sum_eq_zero fun p _ => hZero p
          · simp
        · intro j _ hjr; simp [Ne.symm hjr]
        · simp
      · intro i _ his
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [Ne.symm his]
      · simp
    rw [h1]
    change (Wᴴ * (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W *
        (ω ⊗ₖ Matrix.single r s (1 : ℂ))).trace = _
    rw [Matrix.mul_assoc Wᴴ _ W, Matrix.mul_assoc Wᴴ, Matrix.trace_mul_comm Wᴴ]
    simp only [Matrix.mul_assoc]
  rw [hTr, ← partialTraceRight_matrixUnit_eq_fullMatterBlock]
  let Z : Gate B := W * (ω ⊗ₖ Matrix.single r s (1 : ℂ)) * Wᴴ
  change ((A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * Z).trace = (A * partialTraceRight Z).trace
  change (∑ a : Whole (Bus B), ∑ b : Whole (Bus B),
      (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) a b * Z b a) =
    ∑ p : Path, ∑ q : Path, A p q * ∑ k : Bus B, Z (q, k) (p, k)
  conv_lhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  trans ∑ k : Bus B, ∑ q : Path, A p q * Z (q, k) (p, k)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single k]
    · simp [Matrix.kroneckerMap_apply]
    · intro j _ hj; simp [Matrix.kroneckerMap_apply, Ne.symm hj]
    · simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]

omit [DecidableEq B] in
/-- Hermitian symmetry of `fullMatterBlock` under swapping `(r, s)`. -/
theorem fullMatterBlock_conjTranspose (ω : PMat) (hω : ω.IsHermitian) (W : Gate B) (r s : Bus B) :
    (fullMatterBlock ω W r s)ᴴ = fullMatterBlock ω W s r := by
  simp only [fullMatterBlock, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [matterBlock, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hω.eq, Matrix.mul_assoc]

/-- **Independent Law 1A (Full-Sum Matter Strict-Kernel Proportionality):**
For every `W ∈ ctx.G` and any nonzero pivot `H r₀ s₀ ≠ 0`, every off-diagonal
`fullMatterBlock ctx.ω.matrix W i j` (`i ≠ j`) equals `H j i` times ONE fixed `4×4`
matrix `(H r₀ s₀)⁻¹ • fullMatterBlock ctx.ω.matrix W s₀ r₀`. -/
theorem fullMatterBlock_eq_phase_smul [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (r₀ s₀ : Bus B) (hPivot : H r₀ s₀ ≠ 0)
    (i j : Bus B) (hij : i ≠ j) :
    fullMatterBlock ctx.ω.matrix W i j =
      H j i • ((H r₀ s₀)⁻¹ • fullMatterBlock ctx.ω.matrix W s₀ r₀) := by
  have hrs : r₀ ≠ s₀ := fun h => hPivot (h ▸ hDiag r₀)
  ext p q
  let A : PMat := Matrix.single q p (1 : ℂ)
  let C : CMatrix (Bus B) (Bus B) :=
    wordObservable ctx.ω.matrix W (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))
  have hC_eval (a b : Bus B) : C b a = fullMatterBlock ctx.ω.matrix W a b p q := by
    change wordObservable ctx.ω.matrix W (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) b a = _
    rw [wordObservable_matter_eq_trace_fullMatterBlock, Matrix.trace_mul_comm]
    simp [A, Matrix.trace_mul_single]
  have hAnnC : ∀ X : CMatrix (Bus B) (Bus B), (∀ k, X k k = 0) → (H * X).trace = 0 →
      (C * X).trace = 0 := by
    intro X hXd hXt
    have h0 := wordObservable_ann ctx W hW A 0 X ((hKern X).mpr ⟨hXd, hXt⟩)
    have hZ : (1 : PMat) ⊗ₖ Matrix.diagonal (0 : Bus B → ℂ) = 0 := by
      ext ⟨x, y⟩ ⟨z, w⟩; simp [Matrix.kroneckerMap_apply]
    rw [hZ, add_zero] at h0
    exact h0
  have hDef := (strict_defects_iff_ann C H r₀ s₀ hrs hPivot).mpr hAnnC j i hij.symm
  rw [hC_eval i j, hC_eval s₀ r₀] at hDef
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hEq : H r₀ s₀ * fullMatterBlock ctx.ω.matrix W i j p q =
      H j i * fullMatterBlock ctx.ω.matrix W s₀ r₀ p q := sub_eq_zero.mp hDef
  calc
    fullMatterBlock ctx.ω.matrix W i j p q
        = (H r₀ s₀)⁻¹ * (H r₀ s₀ * fullMatterBlock ctx.ω.matrix W i j p q) := by
          rw [← mul_assoc, inv_mul_cancel₀ hPivot, one_mul]
    _ = (H r₀ s₀)⁻¹ * (H j i * fullMatterBlock ctx.ω.matrix W s₀ r₀ p q) := by rw [hEq]
    _ = H j i * ((H r₀ s₀)⁻¹ * fullMatterBlock ctx.ω.matrix W s₀ r₀ p q) := by ring

/-- **Independent Law 1B (Hermiticity of the Common Matter Factor):**
For Hermitian `H`, the common `4×4` matter factor `A_W = (H r₀ s₀)⁻¹ • fullMatterBlock ω W s₀ r₀`
is Hermitian (`A_W.IsHermitian`). -/
theorem fullMatterBlock_factor_isHermitian [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (r₀ s₀ : Bus B) (hPivot : H r₀ s₀ ≠ 0) :
    ((H r₀ s₀)⁻¹ • fullMatterBlock ctx.ω.matrix W s₀ r₀).IsHermitian := by
  have hrs : r₀ ≠ s₀ := fun h => hPivot (h ▸ hDiag r₀)
  have hSym := fullMatterBlock_eq_phase_smul ctx H hDiag hKern W hW r₀ s₀ hPivot r₀ s₀ hrs
  have hHconj : star (H r₀ s₀) = H s₀ r₀ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq s₀) r₀
  have hS0ne : H s₀ r₀ ≠ 0 := by
    rw [← hHconj]; exact star_ne_zero.mpr hPivot
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
    fullMatterBlock_conjTranspose ctx.ω.matrix ctx.ω.positive.isHermitian W s₀ r₀,
    hSym, smul_smul, star_inv₀, hHconj, inv_mul_cancel₀ hS0ne, one_smul]

/-- **Zero-Transpose Rigidity Corollary:**
For any `W ∈ ctx.G` and `i ≠ j`, if entry `(q, p)` of `fullMatterBlock ctx.ω.matrix W i j`
vanishes, then entry `(p, q)` MUST also vanish! -/
theorem fullMatterBlock_entry_zero_of_transpose_zero [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (i j : Bus B) (hij : i ≠ j) (p q : Path)
    (hZero : fullMatterBlock ctx.ω.matrix W i j q p = 0) :
    fullMatterBlock ctx.ω.matrix W i j p q = 0 := by
  have hPivotEx : ∃ r₀ s₀ : Bus B, H r₀ s₀ ≠ 0 := by
    by_contra hAll
    push_neg at hAll
    apply hNe; ext a b; exact hAll a b
  obtain ⟨r₀, s₀, hPivot⟩ := hPivotEx
  let A : PMat := (H r₀ s₀)⁻¹ • fullMatterBlock ctx.ω.matrix W s₀ r₀
  have hA_herm : A.IsHermitian :=
    fullMatterBlock_factor_isHermitian ctx H hH hDiag hKern W hW r₀ s₀ hPivot
  have hFac : fullMatterBlock ctx.ω.matrix W i j = H j i • A :=
    fullMatterBlock_eq_phase_smul ctx H hDiag hKern W hW r₀ s₀ hPivot i j hij
  rw [hFac] at hZero ⊢
  simp only [Matrix.smul_apply, smul_eq_mul] at hZero ⊢
  rcases mul_eq_zero.mp hZero with hH0 | hA0
  · rw [hH0, zero_mul]
  · have hConj : star (A p q) = A q p := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA_herm.eq q) p
    have hApq : A p q = 0 := star_eq_zero.mp (hConj.trans hA0)
    rw [hApq, mul_zero]

/-! ## Full-Sum L3-MAT & First-Split Exact `Z_site`-Balance Law -/

private lemma columnBlock_localLiftA_split_zero_outside (W : Gate B) (g : SiteGate B)
    (σ : Equiv.Perm (Bus B)) (U : Bus B → PMat)
    (hW : ∀ m x, columnBlock W m x = if m = σ x then U x else 0)
    (u m0 m1 : Bus B) (cu : Qubit) (φ : Qubit → ℂ)
    (hColU : ∀ a k t, g (a, k) (t, u) = if a = cu ∧ k = (if t = 0 then m0 else m1) then φ t else 0)
    (m : Bus B) (hm0 : m ≠ m0) (hm1 : m ≠ m1) :
    columnBlock (localLiftA g * W) m (σ.symm u) = 0 := by
  rw [clock_block_mul, Finset.sum_eq_single u]
  · have hZeroG : columnBlock (localLiftA g) m u = 0 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [columnBlock, Matrix.of_apply, localLiftA_apply, Matrix.zero_apply]
      have hG0 : g (a1, m) (a2, u) = 0 := by
        rw [hColU]
        fin_cases a2 <;> simp [hm0, hm1]
      rw [hG0, mul_zero]
    rw [hZeroG, Matrix.zero_mul]
  · intro x _ hxu
    have hne : x ≠ σ (σ.symm u) := by simpa using hxu
    rw [hW x (σ.symm u), if_neg hne, Matrix.mul_zero]
  · simp

private lemma columnBlock_localLiftB_split_zero_outside (W : Gate B) (h : SiteGate B)
    (σ : Equiv.Perm (Bus B)) (U : Bus B → PMat)
    (hW : ∀ m x, columnBlock W m x = if m = σ x then U x else 0)
    (u m0 m1 : Bus B) (cu : Qubit) (φ : Qubit → ℂ)
    (hColU : ∀ a k t, h (a, k) (t, u) = if a = cu ∧ k = (if t = 0 then m0 else m1) then φ t else 0)
    (m : Bus B) (hm0 : m ≠ m0) (hm1 : m ≠ m1) :
    columnBlock (localLiftB h * W) m (σ.symm u) = 0 := by
  rw [clock_block_mul, Finset.sum_eq_single u]
  · have hZeroH : columnBlock (localLiftB h) m u = 0 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [columnBlock, Matrix.of_apply, localLiftB_apply, Matrix.zero_apply]
      have hH0 : h (b1, m) (b2, u) = 0 := by
        rw [hColU]
        fin_cases b2 <;> simp [hm0, hm1]
      rw [hH0, mul_zero]
    rw [hZeroH, Matrix.zero_mul]
  · intro x _ hxu
    have hne : x ≠ σ (σ.symm u) := by simpa using hxu
    rw [hW x (σ.symm u), if_neg hne, Matrix.mul_zero]
  · simp

/-- **Full-Sum L3-MAT Reduction After a Bus-Monomial Prefix (Alice):**
For a bus-monomial prefix `W` and a split pair `(u, j) ↦ (m₀, m₁)` of `localLiftA g`,
every output `m ∉ {m₀, m₁}` vanishes identically, so `fullMatterBlock` collapses
to the exact L3-MAT two-output sum `matterBlock m₀ + matterBlock m₁`. -/
theorem fullMatterBlock_left_splitA_eq_pair_sum (ω : PMat) (W : Gate B) (g : SiteGate B)
    (σ : Equiv.Perm (Bus B)) (U : Bus B → PMat)
    (hW : ∀ m x, columnBlock W m x = if m = σ x then U x else 0)
    (u m0 m1 : Bus B) (hm : m0 ≠ m1) (cu : Qubit) (φ : Qubit → ℂ)
    (hColU : ∀ a k t, g (a, k) (t, u) = if a = cu ∧ k = (if t = 0 then m0 else m1) then φ t else 0)
    (s : Bus B) :
    fullMatterBlock ω (localLiftA g * W) (σ.symm u) s =
      matterBlock ω (localLiftA g * W) m0 (σ.symm u) s +
      matterBlock ω (localLiftA g * W) m1 (σ.symm u) s := by
  unfold fullMatterBlock
  rw [← Finset.sum_subset (Finset.subset_univ ({m0, m1} : Finset (Bus B)))]
  · exact Finset.sum_pair hm
  · intro m _ hmNot
    have hm0 : m ≠ m0 := fun h => hmNot (by simp [h])
    have hm1 : m ≠ m1 := fun h => hmNot (by simp [h])
    simp [matterBlock,
      columnBlock_localLiftA_split_zero_outside W g σ U hW u m0 m1 cu φ hColU m hm0 hm1]

/-- **Full-Sum L3-MAT Reduction After a Bus-Monomial Prefix (Bob):** -/
theorem fullMatterBlock_left_splitB_eq_pair_sum (ω : PMat) (W : Gate B) (h : SiteGate B)
    (σ : Equiv.Perm (Bus B)) (U : Bus B → PMat)
    (hW : ∀ m x, columnBlock W m x = if m = σ x then U x else 0)
    (u m0 m1 : Bus B) (hm : m0 ≠ m1) (cu : Qubit) (φ : Qubit → ℂ)
    (hColU : ∀ a k t, h (a, k) (t, u) = if a = cu ∧ k = (if t = 0 then m0 else m1) then φ t else 0)
    (s : Bus B) :
    fullMatterBlock ω (localLiftB h * W) (σ.symm u) s =
      matterBlock ω (localLiftB h * W) m0 (σ.symm u) s +
      matterBlock ω (localLiftB h * W) m1 (σ.symm u) s := by
  unfold fullMatterBlock
  rw [← Finset.sum_subset (Finset.subset_univ ({m0, m1} : Finset (Bus B)))]
  · exact Finset.sum_pair hm
  · intro m _ hmNot
    have hm0 : m ≠ m0 := fun h => hmNot (by simp [h])
    have hm1 : m ≠ m1 := fun h => hmNot (by simp [h])
    simp [matterBlock,
      columnBlock_localLiftB_split_zero_outside W h σ U hW u m0 m1 cu φ hColU m hm0 hm1]

/-- **Independent Law 2A (First-Split Exact `Z_A`-Balance Law):**
If `W` is bus-monomial (`columnBlock W m x = δ_{m, σ x} U x`) and a unitary Alice split `g`
with split pair `(u, j) ↦ (m₀, m₁)` satisfies `localLiftA g * W ∈ ctx.G`, then the full-sum
L3-MAT cross-term combined with Hermiticity of the common matter factor forces
`activeSliceA (U (σ.symm u) * ω * (U (σ.symm j))ᴴ) 0 0 = activeSliceA (U (σ.symm u) * ω * (U (σ.symm j))ᴴ) 1 1`! -/
theorem first_splitA_z_balanced [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (σ : Equiv.Perm (Bus B)) (U : Bus B → PMat)
    (hW : ∀ m x, columnBlock W m x = if m = σ x then U x else 0)
    (g : SiteGate B) (hg : g * gᴴ = 1) (hgW : localLiftA g * W ∈ ctx.G)
    (u j m0 m1 : Bus B) (huj : u ≠ j) (hm : m0 ≠ m1) (cu : Qubit) (φ ψ : Qubit → ℂ)
    (hφ0 : φ 0 * star (φ 0) = 1) (hφ1 : φ 1 * star (φ 1) = 1)
    (hψ0 : ψ 0 * star (ψ 0) = 1) (hψ1 : ψ 1 * star (ψ 1) = 1)
    (hOpp : star (ψ 1) * φ 1 = -(star (ψ 0) * φ 0))
    (hColU : ∀ a k t, g (a, k) (t, u) = if a = cu ∧ k = (if t = 0 then m0 else m1) then φ t else 0)
    (hGj0 : g (1 - cu, m0) (0, j) = ψ 0) (hGj1 : g (1 - cu, m1) (1, j) = ψ 1) :
    activeSliceA (U (σ.symm u) * ctx.ω.matrix * (U (σ.symm j))ᴴ) 0 0 =
      activeSliceA (U (σ.symm u) * ctx.ω.matrix * (U (σ.symm j))ᴴ) 1 1 := by
  let r : Bus B := σ.symm u
  let s : Bus B := σ.symm j
  have hrs : r ≠ s := fun h => huj (by simpa [r, s] using congrArg σ h)
  have hGu0 : g (cu, m0) (0, u) = φ 0 := by simpa using hColU cu m0 0
  have hGu1 : g (cu, m1) (1, u) = φ 1 := by simpa using hColU cu m1 1
  have hSum := fullMatterBlock_left_splitA_eq_pair_sum ctx.ω.matrix W g σ U hW u m0 m1 hm cu φ hColU s
  ext b1 b2
  -- First prove the transpose entry `(1 - cu, b2), (cu, b1)` is identically 0!
  have hOppZero : fullMatterBlock ctx.ω.matrix (localLiftA g * W) r s (1 - cu, b2) (cu, b1) = 0 := by
    rw [show r = σ.symm u from rfl, hSum, Matrix.add_apply]
    rw [matterBlock_localLiftA_split_entry ctx.ω.matrix W g hg u j m0 cu 0 (φ 0) (ψ 0)
          hφ0 hψ0 hGu0 hGj0 (σ.symm u) s (1 - cu) b2 cu b1,
        matterBlock_localLiftA_split_entry ctx.ω.matrix W g hg u j m1 cu 1 (φ 1) (ψ 1)
          hφ1 hψ1 hGu1 hGj1 (σ.symm u) s (1 - cu) b2 cu b1]
    have hWjr : columnBlock W j (σ.symm u) = 0 := by
      rw [hW j (σ.symm u), Equiv.apply_symm_apply, if_neg huj.symm]
    simp [hWjr, qubit_one_sub_ne cu]
  -- By Hermiticity of the common matter factor, `(cu, b1), (1 - cu, b2)` MUST vanish too!
  have hZero : fullMatterBlock ctx.ω.matrix (localLiftA g * W) r s (cu, b1) (1 - cu, b2) = 0 :=
    fullMatterBlock_entry_zero_of_transpose_zero ctx H hH hDiag hNe hKern
      (localLiftA g * W) hgW r s hrs (cu, b1) (1 - cu, b2) hOppZero
  -- Evaluate `(cu, b1), (1 - cu, b2)` via Module #91's L3-MAT!
  rw [show r = σ.symm u from rfl, hSum] at hZero
  rw [matterBlock_splitA_sum_offdiag ctx.ω.matrix W g hg u j m0 m1 cu (φ 0) (φ 1) (ψ 0) (ψ 1)
        hφ0 hφ1 hψ0 hψ1 hOpp hGu0 hGu1 hGj0 hGj1 (σ.symm u) s b1 b2] at hZero
  have hWur : columnBlock W u (σ.symm u) = U r := by
    rw [hW u (σ.symm u), Equiv.apply_symm_apply, if_pos rfl]
  have hWjs : columnBlock W j s = U s := by
    rw [hW j s, show σ s = j from Equiv.apply_symm_apply σ j, if_pos rfl]
  rw [hWur, hWjs] at hZero
  have hPhaseNe : φ 0 * star (ψ 0) ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rw [h1, zero_mul] at hφ0; norm_num at hφ0
    · rw [h2, mul_zero] at hψ0; norm_num at hψ0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left hPhaseNe)

/-- **Independent Law 2B (First-Split Exact `Z_B`-Balance Law):** -/
theorem first_splitB_z_balanced [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (σ : Equiv.Perm (Bus B)) (U : Bus B → PMat)
    (hW : ∀ m x, columnBlock W m x = if m = σ x then U x else 0)
    (h : SiteGate B) (hh : h * hᴴ = 1) (hhW : localLiftB h * W ∈ ctx.G)
    (u j m0 m1 : Bus B) (huj : u ≠ j) (hm : m0 ≠ m1) (cu : Qubit) (φ ψ : Qubit → ℂ)
    (hφ0 : φ 0 * star (φ 0) = 1) (hφ1 : φ 1 * star (φ 1) = 1)
    (hψ0 : ψ 0 * star (ψ 0) = 1) (hψ1 : ψ 1 * star (ψ 1) = 1)
    (hOpp : star (ψ 1) * φ 1 = -(star (ψ 0) * φ 0))
    (hColU : ∀ a k t, h (a, k) (t, u) = if a = cu ∧ k = (if t = 0 then m0 else m1) then φ t else 0)
    (hHj0 : h (1 - cu, m0) (0, j) = ψ 0) (hHj1 : h (1 - cu, m1) (1, j) = ψ 1) :
    activeSliceB (U (σ.symm u) * ctx.ω.matrix * (U (σ.symm j))ᴴ) 0 0 =
      activeSliceB (U (σ.symm u) * ctx.ω.matrix * (U (σ.symm j))ᴴ) 1 1 := by
  let r : Bus B := σ.symm u
  let s : Bus B := σ.symm j
  have hrs : r ≠ s := fun h => huj (by simpa [r, s] using congrArg σ h)
  have hHu0 : h (cu, m0) (0, u) = φ 0 := by simpa using hColU cu m0 0
  have hHu1 : h (cu, m1) (1, u) = φ 1 := by simpa using hColU cu m1 1
  have hSum := fullMatterBlock_left_splitB_eq_pair_sum ctx.ω.matrix W h σ U hW u m0 m1 hm cu φ hColU s
  ext a1 a2
  have hOppZero : fullMatterBlock ctx.ω.matrix (localLiftB h * W) r s (a2, 1 - cu) (a1, cu) = 0 := by
    rw [show r = σ.symm u from rfl, hSum, Matrix.add_apply]
    rw [matterBlock_localLiftB_split_entry ctx.ω.matrix W h hh u j m0 cu 0 (φ 0) (ψ 0)
          hφ0 hψ0 hHu0 hHj0 (σ.symm u) s a2 (1 - cu) a1 cu,
        matterBlock_localLiftB_split_entry ctx.ω.matrix W h hh u j m1 cu 1 (φ 1) (ψ 1)
          hφ1 hψ1 hHu1 hHj1 (σ.symm u) s a2 (1 - cu) a1 cu]
    have hWjr : columnBlock W j (σ.symm u) = 0 := by
      rw [hW j (σ.symm u), Equiv.apply_symm_apply, if_neg huj.symm]
    simp [hWjr, qubit_one_sub_ne cu]
  have hZero : fullMatterBlock ctx.ω.matrix (localLiftB h * W) r s (a1, cu) (a2, 1 - cu) = 0 :=
    fullMatterBlock_entry_zero_of_transpose_zero ctx H hH hDiag hNe hKern
      (localLiftB h * W) hhW r s hrs (a1, cu) (a2, 1 - cu) hOppZero
  rw [show r = σ.symm u from rfl, hSum] at hZero
  rw [matterBlock_splitB_sum_offdiag ctx.ω.matrix W h hh u j m0 m1 cu (φ 0) (φ 1) (ψ 0) (ψ 1)
        hφ0 hφ1 hψ0 hψ1 hOpp hHu0 hHu1 hHj0 hHj1 (σ.symm u) s a1 a2] at hZero
  have hWur : columnBlock W u (σ.symm u) = U r := by
    rw [hW u (σ.symm u), Equiv.apply_symm_apply, if_pos rfl]
  have hWjs : columnBlock W j s = U s := by
    rw [hW j s, show σ s = j from Equiv.apply_symm_apply σ j, if_pos rfl]
  rw [hWur, hWjs] at hZero
  have hPhaseNe : φ 0 * star (ψ 0) ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rw [h1, zero_mul] at hφ0; norm_num at hφ0
    · rw [h2, mul_zero] at hψ0; norm_num at hψ0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left hPhaseNe)

/-! ## Independent Law 3: Zero-Free Rank-3 Slice Lemma -/

private def p3 : Fin 3 → QMat
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]

private def pZ : QMat := !![1, 0; 0, -1]

private lemma sliceA_r3_pZ_eq_zero (ω : PMat)
    (hEqB : ∀ a1 a2 : Qubit, ω (a1, 0) (a2, 0) = ω (a1, 1) (a2, 1)) :
    sliceA_r3 ω pZ = 0 := by
  ext a1 a2
  simp only [sliceA_r3, pZ, Matrix.zero_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination hEqB a1 a2

private lemma qmat_decomp_p3_pZ (O : QMat) :
    O = ((O 0 0 + O 1 1) / 2) • p3 0 +
        ((O 0 1 + O 1 0) / 2) • p3 1 +
        ((Complex.I * (O 0 1 - O 1 0)) / 2) • p3 2 +
        ((O 0 0 - O 1 1) / 2) • pZ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [p3, pZ] <;>
    ring_nf <;>
    simp only [Complex.I_sq] <;>
    ring

/-- **Independent Law 3 (Zero-Free Rank-3 Slice Lemma):**
When `ω` has equal Bob-diagonal slices (`∀ a1 a2, ω (a1, 0) (a2, 0) = ω (a1, 1) (a2, 1)`)
and rank-3 Alice slice subspace (`sliceSubspaceA_r3 ω = {M | M 0 0 = M 1 1}`), the kernel of
`sliceA_r3 ω` is spanned by the rank-2 Pauli `Z` matrix `pZ`. Consequently, NO nonzero
rank-1 matrix `Matrix.vecMulVec v u` can satisfy `sliceA_r3 ω (Matrix.vecMulVec v u) = 0`. -/
theorem sliceA_r3_rankOne_ne_zero (ω : PMat)
    (hEqB : ∀ a1 a2 : Qubit, ω (a1, 0) (a2, 0) = ω (a1, 1) (a2, 1))
    (hSliceA : ∀ M : QMat, M ∈ sliceSubspaceA_r3 ω ↔ M 0 0 = M 1 1)
    (u v : Qubit → ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    sliceA_r3 ω (Matrix.vecMulVec v u) ≠ 0 := by
  -- Step 1: Extract preimages of `p3 0, p3 1, p3 2` in `sliceALinear_r3 ω`.
  have hSurj (k : Fin 3) : ∃ O : QMat, sliceA_r3 ω O = p3 k := by
    have hDiag : p3 k 0 0 = p3 k 1 1 := by fin_cases k <;> simp [p3]
    exact (hSliceA (p3 k)).mpr hDiag
  choose O hO using hSurj
  -- Each `sliceA_r3 ω (O k)` equals a linear combination of `sliceA_r3 ω (p3 0, 1, 2)` since `pZ ↦ 0`.
  let c (k j : Fin 3) : ℂ :=
    match j with
    | 0 => (O k 0 0 + O k 1 1) / 2
    | 1 => (O k 0 1 + O k 1 0) / 2
    | 2 => Complex.I * (O k 0 1 - O k 1 0) / 2
  have hSpan (k : Fin 3) :
      p3 k = c k 0 • sliceA_r3 ω (p3 0) + c k 1 • sliceA_r3 ω (p3 1) +
        c k 2 • sliceA_r3 ω (p3 2) := by
    rw [← hO k]
    have hD := congrArg (sliceALinear_r3 ω) (qmat_decomp_p3_pZ (O k))
    simp only [map_add, map_smul, sliceALinear_r3, LinearMap.coe_mk, AddHom.coe_mk] at hD
    rw [sliceA_r3_pZ_eq_zero ω hEqB, smul_zero, add_zero] at hD
    simpa only [c] using hD
  -- Step 2: Therefore `sliceA_r3 ω (p3 0), (p3 1), (p3 2)` are linearly independent over `ℂ`!
  -- Specifically, `C_mat : Matrix (Fin 3) (Fin 3) ℂ` sending `p3` to `sliceA_r3 ω (p3)` has left inverse `c`.
  let S (j : Fin 3) : QMat := sliceA_r3 ω (p3 j)
  have hS_diag (j : Fin 3) : S j 0 0 = S j 1 1 := (hSliceA (S j)).mp ⟨p3 j, rfl⟩
  let coords (M : QMat) : Fin 3 → ℂ := ![M 0 0, M 0 1, M 1 0]
  have hBasis (k : Fin 3) :
      coords (p3 k) = c k 0 • coords (S 0) + c k 1 • coords (S 1) + c k 2 • coords (S 2) := by
    have hk := hSpan k
    funext i
    fin_cases i <;>
      simp [coords, hk, Matrix.add_apply, Matrix.smul_apply, S]
  -- Build 3x3 matrices `A_m` (rows = `c k`), `B_m` (rows = `coords (S j)`), `P_m` (rows = `coords (p3 k)`).
  let A_m : Matrix (Fin 3) (Fin 3) ℂ := fun k j => c k j
  let B_m : Matrix (Fin 3) (Fin 3) ℂ := fun j i => coords (S j) i
  let P_m : Matrix (Fin 3) (Fin 3) ℂ := fun k i => coords (p3 k) i
  have hAB : A_m * B_m = P_m := by
    ext k i
    simp only [Matrix.mul_apply, A_m, B_m, P_m, Fin.sum_univ_three]
    have hki := congrFun (hBasis k) i
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hki.symm
  have hDetP : P_m.det ≠ 0 := by
    have hVal : P_m.det = 2 * Complex.I := by
      rw [Matrix.det_fin_three]
      simp [P_m, coords, p3]
      ring
    rw [hVal]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hDetB : B_m.det ≠ 0 := by
    intro h0
    have hP0 : P_m.det = 0 := by rw [← hAB, Matrix.det_mul, h0, mul_zero]
    exact hDetP hP0
  -- Step 3: If `sliceA_r3 ω (vecMulVec v u) = 0`, its `p3`-coefficients vanish, so `vecMulVec v u = d • pZ`.
  intro hZero
  let M : QMat := Matrix.vecMulVec v u
  let w : Fin 3 → ℂ := ![(M 0 0 + M 1 1) / 2, (M 0 1 + M 1 0) / 2, Complex.I * (M 0 1 - M 1 0) / 2]
  have hM_comb : w 0 • S 0 + w 1 • S 1 + w 2 • S 2 = 0 := by
    have hD := congrArg (sliceALinear_r3 ω) (qmat_decomp_p3_pZ M)
    simp only [map_add, map_smul, sliceALinear_r3, LinearMap.coe_mk, AddHom.coe_mk] at hD
    rw [hZero, sliceA_r3_pZ_eq_zero ω hEqB, smul_zero, add_zero] at hD
    simpa [w, S] using hD.symm
  have hVecMul : B_mᵀ.mulVec w = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B_m, Fin.sum_univ_three,
      Pi.zero_apply]
    have hEq := congrFun (congrFun hM_comb
      (match i with | 0 => 0 | 1 => 0 | 2 => 1))
      (match i with | 0 => 0 | 1 => 1 | 2 => 0)
    fin_cases i <;>
      simpa [coords, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using hEq
  have hwZero : w = 0 := by
    by_contra hwNe
    have hDetBT : B_mᵀ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hwNe, hVecMul⟩
    rw [Matrix.det_transpose] at hDetBT
    exact hDetB hDetBT
  have hM_eq_pZ : M = ((M 0 0 - M 1 1) / 2) • pZ := by
    have h0 : w 0 = 0 := congrFun hwZero 0
    have h1 : w 1 = 0 := congrFun hwZero 1
    have h2 : w 2 = 0 := congrFun hwZero 2
    have hD := qmat_decomp_p3_pZ M
    rw [show (M 0 0 + M 1 1) / 2 = w 0 from rfl,
        show (M 0 1 + M 1 0) / 2 = w 1 from rfl,
        show Complex.I * (M 0 1 - M 1 0) / 2 = w 2 from rfl,
        h0, h1, h2] at hD
    simpa using hD
  -- Step 4: `M = vecMulVec v u` has `det M = 0`, whereas `det (d • pZ) = -d^2`, so `M = 0`.
  have hDetM : M.det = 0 := by
    simp only [M, Matrix.det_fin_two, Matrix.vecMulVec_apply]
    ring
  have hDetZ : (((M 0 0 - M 1 1) / 2) • pZ).det = -(((M 0 0 - M 1 1) / 2) ^ 2) := by
    simp only [Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul, pZ, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hM_eq_pZ, hDetZ] at hDetM
  have hdZero : (M 0 0 - M 1 1) / 2 = 0 := sq_eq_zero_iff.mp (neg_eq_zero.mp hDetM)
  have hM0 : M = 0 := by rw [hM_eq_pZ, hdZero, zero_smul]
  -- Step 5: Contradict `u ≠ 0` and `v ≠ 0`.
  obtain ⟨a, ha⟩ : ∃ a : Qubit, v a ≠ 0 := by
    by_contra hAll; push_neg at hAll; exact hv (funext hAll)
  obtain ⟨b, hb⟩ : ∃ b : Qubit, u b ≠ 0 := by
    by_contra hAll; push_neg at hAll; exact hu (funext hAll)
  have hab : v a * u b = 0 := by
    simpa [M, Matrix.vecMulVec_apply] using congrFun (congrFun hM0 a) b
  exact mul_ne_zero ha hb hab

/-! ## Frozen Prefix Family `ℱ = {Π_t, T · Π_t, T²}` Pullback & 3-Branch Return Bridge -/

/-- Frozen test family `ℱ = {Π_t, T · Π_t, T² : t : ℕ}` for `ROUTE-B2-R3-3B3-PREFIX-MATTER-RESOLUTION`. -/
def InFrozenPrefixFamily3B3 [Nonempty B] (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (W : Gate B) : Prop :=
  (∃ t : ℕ, W = localCircuit (w.take t)) ∨
  (∃ t : ℕ, W = ctx.T * localCircuit (w.take t)) ∨
  W = ctx.T * ctx.T

/-- Every element of `ℱ = {Π_t, T · Π_t, T²}` lies in `ctx.G`. -/
theorem mem_G_of_inFrozenPrefixFamily3B3 [Nonempty B] (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w)
    (W : Gate B) (hW : InFrozenPrefixFamily3B3 ctx w W) :
    W ∈ ctx.G := by
  rcases hW with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl
  · exact prefix_mem_G_of_3B3 ctx w hLeg t
  · exact terminal_mul_prefix_mem_G_of_3B3 ctx w hLeg t
  · exact ctx.hG_mul _ ctx.hT_mem _ ctx.hT_mem

/-- **Independent Law 4A (`T · Π_t` Exact Native-Seed Pullback):**
For every prefix `Π_t = localCircuit (w.take t)` and every native seed
`O = A ⊗ₖ 1 + 1 ⊗ₖ diag(f)`, `wordObservable ω (T * Π_t) O` equals the exact pullback
`compressedObservable ω (Π_tᴴ * (Tᴴ * O * T) * Π_t)` and lies in `InStrictB2L H`. -/
theorem terminal_prefix_seed_pullback_in_strict [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (t : ℕ)
    (A : PMat) (f : Bus B → ℂ) :
    let O : Gate B := A ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) + (1 : PMat) ⊗ₖ Matrix.diagonal f
    wordObservable ctx.ω.matrix (ctx.T * localCircuit (w.take t)) O =
      compressedObservable ctx.ω.matrix
        ((localCircuit (w.take t))ᴴ * (ctx.Tᴴ * O * ctx.T) * localCircuit (w.take t)) ∧
    InStrictB2L H
      (compressedObservable ctx.ω.matrix
        ((localCircuit (w.take t))ᴴ * (ctx.Tᴴ * O * ctx.T) * localCircuit (w.take t))) := by
  intro O
  have hEq : wordObservable ctx.ω.matrix (ctx.T * localCircuit (w.take t)) O =
      compressedObservable ctx.ω.matrix
        ((localCircuit (w.take t))ᴴ * (ctx.Tᴴ * O * ctx.T) * localCircuit (w.take t)) := by
    simp only [wordObservable, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨hEq, ?_⟩
  rw [← hEq]
  exact mixed_word_observable_in_strict ctx H hDiag hNe hKern ctx.T (localCircuit (w.take t))
    ctx.hT_mem (prefix_mem_G_of_3B3 ctx w hLeg t) A f

/-- **Independent Law 4B (`T · Π_t` Exact Reached-Comparison Pullback):**
Specializing `O = outputOrderSign Prod.fst` yields
`compressedObservable ω (Π_tᴴ * reachedOrderReflection ctx * Π_t) ∈ InStrictB2L H`
for every `t : ℕ`. -/
theorem terminal_prefix_reached_pullback_in_strict [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (t : ℕ) :
    InStrictB2L H
      (compressedObservable ctx.ω.matrix
        ((localCircuit (w.take t))ᴴ * reachedOrderReflection ctx * localCircuit (w.take t))) := by
  have hP := terminal_prefix_seed_pullback_in_strict ctx H hDiag hNe hKern w hLeg t
    0 (fun i : Bus B => if i.1 = 0 then (1 : ℂ) else -1)
  have hO : (0 : PMat) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) +
      (1 : PMat) ⊗ₖ Matrix.diagonal (fun i : Bus B => if i.1 = 0 then (1 : ℂ) else -1) =
      outputOrderSign Prod.fst := by
    ext ⟨p, i⟩ ⟨q, j⟩
    by_cases hij : i = j <;> by_cases hpq : p = q <;>
      simp [outputOrderSign, Matrix.kroneckerMap_apply, hij, hpq]
  simpa only [hO, reachedOrderReflection] using hP.2

/-- **Strict-Kernel Defect Return on `ℱ = {Π_t, T · Π_t, T²}`:**
Any population defect OR full-sum matter defect on any `W ∈ ℱ(ctx, w)` against a
strict-kernel probe `X_{ij} = H r₀ s₀ • E_{j,i} - H i j • E_{s₀,r₀}` immediately
yields `False` via `ctx.hAnn`. -/
theorem r3_3B3_no_terminal_of_frozen_family_defect [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w)
    (W : Gate B) (hW : InFrozenPrefixFamily3B3 ctx w W)
    (r₀ s₀ i j : Bus B) (hPivot : H r₀ s₀ ≠ 0) (hij : i ≠ j)
    (hDef :
      (∃ k : Bus B,
        H r₀ s₀ * compressedEffect ctx.ω.matrix W k i j -
          H i j * compressedEffect ctx.ω.matrix W k r₀ s₀ ≠ 0) ∨
      H r₀ s₀ • fullMatterBlock ctx.ω.matrix W j i -
        H i j • fullMatterBlock ctx.ω.matrix W s₀ r₀ ≠ 0) :
    False := by
  have hWG : W ∈ ctx.G := mem_G_of_inFrozenPrefixFamily3B3 ctx w hLeg W hW
  have hrs : r₀ ≠ s₀ := fun h => hPivot (h ▸ hDiag r₀)
  rcases hDef with ⟨k, hk⟩ | hMat
  · apply hk
    exact (strict_defects_iff_ann (compressedEffect ctx.ω.matrix W k) H r₀ s₀ hrs hPivot).mpr
      (fun X hd ht => (ctx.hAnn W hWG X ((hKern X).mpr ⟨hd, ht⟩)).2 k) i j hij
  · apply hMat
    have hEq := fullMatterBlock_eq_phase_smul ctx H hDiag hKern W hWG r₀ s₀ hPivot j i hij.symm
    rw [hEq, smul_smul, smul_smul]
    have hCoeff : H r₀ s₀ * H i j * (H r₀ s₀)⁻¹ = H i j := by
      rw [mul_comm (H r₀ s₀), mul_assoc, mul_inv_cancel₀ hPivot, mul_one]
    rw [hCoeff, sub_self]

/-- **Unified Return Bridge (`r3_3B3_not_gie_of_multisplit_trichotomy`):**
Assembles the already-proved at-most-one-split exclusion (`CloseAll.lean:2017`) with
Codex's three multisplit endpoints — (i) strict-kernel defect on `ℱ = {Π_t, T · Π_t, T²}`,
(ii) scalar adjoint-order reflection `T Z_ord Tᴴ`, or (iii) `IsPPT` of the original
native output — to directly prove `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)`. -/
theorem r3_3B3_not_gie_of_multisplit_trichotomy [Nonempty B]
    (m : Model) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (hMulti :
      ¬ ((∀ l ∈ w, match l with | .siteA g | .siteB g => IsR3SplitOrLocal g ∅) ∨
          ∃ (pre : List (LocalLetter B)) (l : LocalLetter B) (post : List (LocalLetter B)),
            w = pre ++ l :: post ∧
            ∀ v ∈ pre ++ post, match v with | .siteA g | .siteB g => IsR3SplitOrLocal g ∅) →
      (∃ (W : Gate B) (_ : InFrozenPrefixFamily3B3 ctx w W)
         (r₀ s₀ i j : Bus B) (_ : H r₀ s₀ ≠ 0) (_ : i ≠ j),
         (∃ k : Bus B,
            H r₀ s₀ * compressedEffect ctx.ω.matrix W k i j -
              H i j * compressedEffect ctx.ω.matrix W k r₀ s₀ ≠ 0) ∨
         H r₀ s₀ • fullMatterBlock ctx.ω.matrix W j i -
           H i j • fullMatterBlock ctx.ω.matrix W s₀ r₀ ≠ 0) ∨
      (∃ f : Bus B → Qubit,
         ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ =
           Matrix.diagonal (fun i : Whole (Bus B) => if f i.2 = 0 then 1 else -1)) ∨
      (Classification.partialTranspose
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  by_cases hAtMostOne :
      (∀ l ∈ w, match l with | .siteA g | .siteB g => IsR3SplitOrLocal g ∅) ∨
      ∃ (pre : List (LocalLetter B)) (l : LocalLetter B) (post : List (LocalLetter B)),
        w = pre ++ l :: post ∧
        ∀ v ∈ pre ++ post, match v with | .siteA g | .siteB g => IsR3SplitOrLocal g ∅
  · exact (r3_3B3_at_most_one_split_no_terminal_word ctx H hH hDiag hNe hKern c₀ hCard
      hEqA hEqB w hLeg hTerm hAtMostOne).elim
  · rcases hMulti hAtMostOne with
      ⟨W, hW, r₀, s₀, i, j, hPivot, hij, hDef⟩ | ⟨f, hScalar⟩ | hPPT
    · exact (r3_3B3_no_terminal_of_frozen_family_defect ctx H hDiag hKern w hLeg
        W hW r₀ s₀ i j hPivot hij hDef).elim
    · exact (r3_3B3_no_terminal_of_block_scalar ctx H hDiag hNe hKern f hScalar).elim
    · exact not_gie_of_ppt_return m hPPT

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PrefixMatter3B3
