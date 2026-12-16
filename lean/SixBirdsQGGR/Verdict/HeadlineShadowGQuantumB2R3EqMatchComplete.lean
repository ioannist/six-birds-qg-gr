import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinish
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinish

/-! Exact order and PPT returns for two active-A Eq–Tilted matching subcases. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchComplete

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Le2FinishAll HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqMatchFinish HeadlineShadowGQuantumB2R3EqEqFinish
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private compressedEffect_zero_of_column comparisonReflection_sq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private reflection_preserves_matter_labels from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinish
open private PreservesMatterLabels matter_diagonal_gate_ppt from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private equal_diagonal_blocks_of_equatorial from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private abbrev Label (B : Type) := Qubit × B

/-- The full terminal columns of an input pair have support in the named
two mediator outputs. This is a condition on the actual circuit matrix. -/
def ArrivesInPair (ctx : QuantumContext B) (i j u v : Label B) : Prop :=
  ∀ k, k ≠ u → k ≠ v → ∀ p q : Path,
    ctx.T (p,k) (q,i) = 0 ∧ ctx.T (p,k) (q,j) = 0

/-- A phase edge with two output labels crosses input orders and its two
outputs have the same physical order. This holds for singular preparations. -/
theorem phase_pair_arrival_orders (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (A : CMatrix Path Path) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) = A ⊗ₖ Matrix.diagonal f)
    (i j u v : Label B) (hEdge : h.H i j ≠ 0) (huv : u ≠ v)
    (hRoute : ArrivesInPair ctx i j u v) :
    i.1 ≠ j.1 ∧ u.1 = v.1 := by
  have hij : i ≠ j := fun he => hEdge (he ▸ h.diagonal_zero j)
  constructor
  · intro hOrder
    obtain ⟨k,hku,hkv,p,q,hArr⟩ := r3_terminal_same_order_edge_requires_third_arrival_label
      ctx h.H h.diagonal_zero h.kernel j i u v hEdge hOrder.symm huv
    exact hArr.elim (fun hn => hn (hRoute k hku hkv p q).2)
      (fun hn => hn (hRoute k hku hkv p q).1)
  let E := compressedEffect ctx.ω.matrix ctx.T
  have hOutside (k : Label B) (hku : k ≠ u) (hkv : k ≠ v) : E k i j = 0 :=
    compressedEffect_zero_of_column ctx.ω.matrix ctx.T k i j
      (fun p q => (hRoute k hku hkv p q).1)
  obtain ⟨k,a,b,hab,hPop⟩ := r3_terminal_has_nondiagonal_population ctx h.H
    h.diagonal_zero h.nonzero h.kernel
  obtain ⟨d,c,hEff⟩ := compressedEffect_in_L_real ctx h.H h.hermitian h.diagonal_zero h.nonzero
    h.kernel ctx.T ctx.hT_mem k
  have hEntry (a b : Label B) (hab : a ≠ b) : E k a b = (c : ℂ) * h.H a b := by
    change compressedEffect ctx.ω.matrix ctx.T k a b = _
    rw [hEff]
    simp [Matrix.diagonal_apply_ne _ hab]
  have hc : (c : ℂ) ≠ 0 := by
    intro hz
    exact hPop (by rw [show compressedEffect ctx.ω.matrix ctx.T k a b = E k a b from rfl,
      hEntry a b hab, hz, zero_mul])
  have hk : E k i j ≠ 0 := by rw [hEntry i j hij]; exact mul_ne_zero hc hEdge
  obtain ⟨b',hb',hOther⟩ : ∃ d : B, d ≠ k.2 ∧ E (k.1,d) i j ≠ 0 := by
    by_contra! hNone
    have hs := terminal_offdiagonal_population_sum_within_order ctx A f hCompare i j hij k.1
    change ∑ d : B, E (k.1,d) i j = 0 at hs
    rw [Finset.sum_eq_single k.2 (fun d _ hd => hNone d hd) (by simp)] at hs
    exact hk hs
  let l : Label B := (k.1,b')
  have hkl : k ≠ l := fun he => hb' (congrArg Prod.snd he).symm
  have hPair (r : Label B) (hr : E r i j ≠ 0) : r = u ∨ r = v := by
    by_contra! hBoth
    exact hr (hOutside r hBoth.1 hBoth.2)
  have hOrder : k.1 = l.1 := rfl
  rcases hPair k hk with hku | hkv
  · rcases hPair l hOther with hlu | hlv
    · exact (hkl (hku.trans hlu.symm)).elim
    · exact (congrArg Prod.fst hku).symm.trans
        (hOrder.trans (congrArg Prod.fst hlv))
  · rcases hPair l hOther with hlu | hlv
    · exact (congrArg Prod.fst hlu).symm.trans
        (hOrder.symm.trans (congrArg Prod.fst hkv))
    · exact (hkl (hkv.trans hlv.symm)).elim

/-- Routing a phase edge into a phase edge that also has only two
coordinate arrivals is incompatible with exact strictness and comparison. -/
theorem no_consecutive_phase_pair_routings (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (A : CMatrix Path Path) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) = A ⊗ₖ Matrix.diagonal f)
    (i j u v x y : Label B)
    (hEdge : h.H i j ≠ 0) (hDest : h.H u v ≠ 0) (hxy : x ≠ y)
    (hFirst : ArrivesInPair ctx i j u v) (hSecond : ArrivesInPair ctx u v x y) : False := by
  have huv : u ≠ v := fun he => hDest (he ▸ h.diagonal_zero v)
  exact (phase_pair_arrival_orders ctx h A f hCompare u v x y hDest hxy hSecond).1
    (phase_pair_arrival_orders ctx h A f hCompare i j u v hEdge huv hFirst).2

private theorem equatorial_blocks (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (b d : Qubit) : ctx.ω.matrix (0,b) (0,d) = ctx.ω.matrix (1,b) (1,d) :=
  equal_diagonal_blocks_of_equatorial ctx.ω.matrix (fun Y => (h.sliceA Y).trans sub_eq_zero.symm) b d

private theorem tilted_blocks (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (a c : Qubit) : ctx.ω.matrix (a,0) (c,0) = -(h.lamB : ℂ) * ctx.ω.matrix (a,1) (c,1) := by
  let O : CMatrix Qubit Qubit := Matrix.single c a 1
  have hh := (h.sliceB (sliceA_r3 ctx.swap.ω.matrix O)).mp ⟨O, rfl⟩
  change sliceA_r3 (swapPathMatrix ctx.ω.matrix) O 0 0 +
    (h.lamB : ℂ) * sliceA_r3 (swapPathMatrix ctx.ω.matrix) O 1 1 = 0 at hh
  have hes : ctx.ω.matrix (a,0) (c,0) + (h.lamB : ℂ) * ctx.ω.matrix (a,1) (c,1) = 0 := by
    revert hh
    fin_cases a <;> fin_cases c <;>
      simp [sliceA_r3, O, Matrix.single_apply, swapPathMatrix, Matrix.submatrix_apply]
  linear_combination hes

private theorem native_path_mass_ne (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx) (a b : Qubit) : ctx.ω.matrix (a,b) (a,b) ≠ 0 := by
  have hl : (h.lamB : ℂ) ≠ 0 := by exact_mod_cast h.hhiB.ne
  have hOne : ctx.ω.matrix (0,1) (0,1) ≠ 0 := by
    intro hz
    have ht := ctx.ω.trace_one
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at ht
    rw [← equatorial_blocks ctx h 0 0, ← equatorial_blocks ctx h 1 1,
      tilted_blocks ctx h 0 0, hz] at ht
    norm_num at ht
  fin_cases a <;> fin_cases b
  · change ctx.ω.matrix (0,0) (0,0) ≠ 0
    rw [tilted_blocks ctx h]
    exact mul_ne_zero (neg_ne_zero.mpr hl) hOne
  · exact hOne
  · change ctx.ω.matrix (1,0) (1,0) ≠ 0
    rw [← equatorial_blocks ctx h, tilted_blocks ctx h]
    exact mul_ne_zero (neg_ne_zero.mpr hl) hOne
  · change ctx.ω.matrix (1,1) (1,1) ≠ 0
    rwa [← equatorial_blocks ctx h]

private theorem reached_comparison_matter_row_signs
    (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hT : PreservesMatterLabels ctx.T)
    (A : CMatrix Path Path) (hA : A.IsHermitian) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      A ⊗ₖ Matrix.diagonal f) :
    ∃ ε : Path → ℂ, (∀ p, ε p = 1 ∨ ε p = -1) ∧
      (∀ p q, A p q = ε p * ctx.ω.matrix p q) ∧
      ∀ p q, ctx.ω.matrix p q ≠ 0 → ε p = ε q := by
  let J := reachedOrderReflection ctx
  have hJ := reflection_preserves_matter_labels ctx hT
  have hEntry (p q : Path) (i j : Label B) :
      J (p,i) (p,j) * ctx.ω.matrix p q = A p q * Matrix.diagonal f i j := by
    have he := congrFun (congrFun hCompare (p,i)) (q,j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at he
    change (∑ r : Path, ∑ k : Label B, J (p,i) (r,k) *
      (ctx.ω.matrix r q * (1 : CMatrix (Label B) (Label B)) k j)) =
      A p q * Matrix.diagonal f i j at he
    rw [Finset.sum_eq_single p] at he
    · rw [Finset.sum_eq_single j] at he
      · simpa using he
      · intro k _ hk
        rw [Matrix.one_apply_ne hk, mul_zero, mul_zero]
      · simp
    · intro r _ hr
      exact Finset.sum_eq_zero fun k _ => by
        change reachedOrderReflection ctx (p,i) (r,k) * _ = 0
        rw [hJ p r i k hr.symm, zero_mul]
    · simp
  have hDiag (p q : Path) (i j : Label B) (hne : (p,i) ≠ (q,j)) : J (p,i) (q,j) = 0 := by
    by_cases hpq : p = q
    · subst q
      have hij : i ≠ j := fun e => hne (Prod.ext rfl e)
      have he := hEntry p p i j
      rw [Matrix.diagonal_apply_ne _ hij, mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (native_path_mass_ne ctx h p.1 p.2)
    · exact hJ p q i j hpq
  have hSq (p : Path) (i : Label B) : J (p,i) (p,i) * J (p,i) (p,i) = 1 := by
    have he := congrFun (congrFun (comparisonReflection_sq ctx) (p,i)) (p,i)
    change (J * J) (p,i) (p,i) = _ at he
    rw [Matrix.mul_apply, Finset.sum_eq_single (p,i)] at he
    · simpa using he
    · rintro ⟨q,j⟩ _ hn
      rw [hDiag p q i j hn.symm, zero_mul]
    · simp
  let k : Label B := (0, Classical.choice inferInstance)
  let ε (p : Path) := f k * J (p,k) (p,k)
  have hF : f k * f k = 1 := mul_self_eq_one_iff.mpr (hf k)
  have hε (p : Path) : ε p = 1 ∨ ε p = -1 := by
    apply mul_self_eq_one_iff.mp
    dsimp only [ε]
    calc
      _ = (f k * f k) * (J (p,k) (p,k) * J (p,k) (p,k)) := by ring
      _ = 1 := by rw [hF, hSq, mul_one]
  have hLeft (p q : Path) : A p q = ε p * ctx.ω.matrix p q := by
    have he := hEntry p q k k
    rw [Matrix.diagonal_apply_eq] at he
    dsimp only [ε]
    rw [mul_assoc, he, ← mul_assoc (f k) (A p q), mul_comm (f k) (A p q),
      mul_assoc, hF, mul_one]
  refine ⟨ε, hε, hLeft, fun p q hn => ?_⟩
  have hReal : star (ε q) = ε q := by rcases hε q with he | he <;> simp [he]
  have hRight : A p q = ε q * ctx.ω.matrix p q := by
    have he := congrArg star (hLeft q p)
    rw [star_mul', hReal] at he
    have hAH := congrFun (congrFun hA.eq p) q
    have hωH := congrFun (congrFun ctx.ω.positive.isHermitian.eq p) q
    rw [Matrix.conjTranspose_apply] at hAH hωH
    rw [hAH, hωH] at he
    exact he
  exact mul_right_cancel₀ hn ((hLeft p q).symm.trans hRight)

private theorem cross_link_of_slice (ω : CMatrix Path Path)
    (hSlice : Matrix.single (0 : Qubit) 1 (1 : ℂ) ∈ sliceSubspaceA_r3 ω) :
    ∃ b d : Qubit, ω (0,b) (1,d) ≠ 0 := by
  by_contra! hZero
  obtain ⟨O,hO⟩ := hSlice
  have he := congrFun (congrFun hO 0) 1
  change sliceA_r3 ω O 0 1 = (Matrix.single (0 : Qubit) 1 1 : CMatrix Qubit Qubit) 0 1 at he
  simp [sliceA_r3, hZero] at he

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem uniform_of_parallel_links (ω : CMatrix Path Path) (ε : Path → ℂ)
    (hSign : ∀ p q, ω p q ≠ 0 → ε p = ε q)
    (hWithin : ∀ a : Qubit, ω (a,0) (a,1) ≠ 0)
    (hAcross : ∃ b d : Qubit, ω (0,b) (1,d) ≠ 0) :
    ∀ p : Path, ε p = ε (0,0) := by
  have hRow (a b : Qubit) : ε (a,b) = ε (a,0) := by
    fin_cases b
    · rfl
    · exact (hSign _ _ (hWithin a)).symm
  obtain ⟨b,d,hd⟩ := hAcross
  have hLink : ε (0,0) = ε (1,0) :=
    (hRow 0 b).symm.trans ((hSign _ _ hd).trans (hRow 1 d))
  rintro ⟨a,b⟩
  rw [hRow a b]
  fin_cases a
  · rfl
  · exact hLink.symm

/-- In a native-label-preserving terminal, a genuinely mixed weighted
comparison forces X-state support and allows at most one nonzero corner. -/
theorem mixed_matter_sign_forces_xstate_and_one_corner (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hT : PreservesMatterLabels ctx.T)
    (A : CMatrix Path Path) (hA : A.IsHermitian) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) = A ⊗ₖ Matrix.diagonal f)
    (hPlus : A ≠ ctx.ω.matrix) (hMinus : A ≠ -ctx.ω.matrix) :
    (∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0) ∧
      (ctx.ω.matrix (0,0) (1,1) = 0 ∨ ctx.ω.matrix (0,1) (1,0) = 0) := by
  obtain ⟨ε,hε,hLeft,hEqual⟩ :=
    reached_comparison_matter_row_signs ctx h hT A hA f hf hCompare
  have hNonuniform : ¬ ∀ p, ε p = ε (0,0) := by
    intro hU
    rcases hε (0,0) with hp | hm
    · apply hPlus
      ext p q
      rw [hLeft, hU p, hp, one_mul]
    · apply hMinus
      ext p q
      rw [hLeft, hU p, hm, neg_one_mul, Matrix.neg_apply]
  have hAcrossA := cross_link_of_slice ctx.ω.matrix ((h.sliceA _).mpr (by simp))
  have hAcrossB := cross_link_of_slice ctx.swap.ω.matrix ((h.sliceB _).mpr (by simp))
  have hB0 : ctx.ω.matrix (0,0) (0,1) = 0 := by
    by_contra hb
    apply hNonuniform
    refine uniform_of_parallel_links ctx.ω.matrix ε hEqual (fun a => ?_) hAcrossA
    fin_cases a
    · exact hb
    · change ctx.ω.matrix (1,0) (1,1) ≠ 0
      rwa [← equatorial_blocks ctx h]
  have hA1 : ctx.ω.matrix (0,1) (1,1) = 0 := by
    by_contra ha
    apply hNonuniform
    have hSwap := uniform_of_parallel_links ctx.swap.ω.matrix (fun p => ε (p.2,p.1))
      (fun ⟨a,b⟩ ⟨c,d⟩ hn => hEqual (b,a) (d,c) hn) (fun b => ?_) hAcrossB
    · intro p
      exact hSwap (p.2,p.1)
    · fin_cases b
      · change ctx.ω.matrix (0,0) (1,0) ≠ 0
        rw [tilted_blocks ctx h]
        have hl : (h.lamB : ℂ) ≠ 0 := by exact_mod_cast h.hhiB.ne
        exact mul_ne_zero (neg_ne_zero.mpr hl) ha
      · exact ha
  have hB1 : ctx.ω.matrix (1,0) (1,1) = 0 := (equatorial_blocks ctx h 0 1).symm.trans hB0
  have hA0 : ctx.ω.matrix (0,0) (1,0) = 0 := by rw [tilted_blocks ctx h, hA1, mul_zero]
  have hRev (p q : Path) (hz : ctx.ω.matrix p q = 0) : ctx.ω.matrix q p = 0 := by
    have he := congrFun (congrFun ctx.ω.positive.isHermitian.eq q) p
    simpa [Matrix.conjTranspose_apply, hz] using he.symm
  refine ⟨?_,?_⟩
  · have hB0r := hRev _ _ hB0
    have hB1r := hRev _ _ hB1
    have hA0r := hRev _ _ hA0
    have hA1r := hRev _ _ hA1
    rintro ⟨a,b⟩ ⟨c,d⟩ hn hc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | contradiction | exact hB0 | exact hB1 | exact hA0 | exact hA1 |
        exact hB0r | exact hB1r | exact hA0r | exact hA1r
  · by_contra! hCorners
    have he := hEqual (0,0) (1,1) hCorners.1
    have ho := hEqual (0,1) (1,0) hCorners.2
    have hDiff : ε (0,0) ≠ ε (0,1) := by
      intro hs
      apply hNonuniform
      rintro ⟨a,b⟩
      fin_cases a <;> fin_cases b
      · rfl
      · exact hs.symm
      · exact ho.symm.trans hs.symm
      · exact he.symm
    have hs : ε (0,0) + ε (0,1) = 0 := by
      rcases hε (0,0) with h0 | h0 <;> rcases hε (0,1) with h1 | h1
      · exact (hDiff (h0.trans h1.symm)).elim
      · rw [h0,h1]; norm_num
      · rw [h0,h1]; norm_num
      · exact (hDiff (h0.trans h1.symm)).elim
    have hTrace : A.trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hLeft]
      rw [← he, ← ho, ← equatorial_blocks ctx h 0 0, ← equatorial_blocks ctx h 1 1]
      linear_combination (ctx.ω.matrix (0,0) (0,0) + ctx.ω.matrix (0,1) (0,1)) * hs
    have hB1 := ctx_zero_weighted_comparison_bias_isDiagonalB1 ctx A f hCompare hTrace
    obtain ⟨k,i,j,hij,hPop⟩ := r3_terminal_has_nondiagonal_population ctx h.H
      h.diagonal_zero h.nonzero h.kernel
    exact hPop ((isDiagonalB1_iff_effects_diag ctx).mp hB1 k i j hij)

/-- With both comparison signs on phase edges, every native-label-preserving
terminal has PPT output on all positive inputs, regardless of the depth and
the activity of its individual letters. -/
theorem eq_tilted_two_reached_signs_native_labels_ppt (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hT : ∀ p q : Path, ∀ i j : Label B, p ≠ q → ctx.T (p,i) (q,j) = 0)
    (K : CMatrix Path Path) (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hPlus : ∃ i j, h.H i j ≠ 0 ∧ f i = 1 ∧ f j = 1)
    (hMinus : ∃ i j, h.H i j ≠ 0 ∧ f i = -1 ∧ f j = -1)
    (ρ : CMatrix (Label B) (Label B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef := by
  have hA : (K * ctx.ω.matrix).IsHermitian := by
    show (K * ctx.ω.matrix)ᴴ = _
    rw [Matrix.conjTranspose_mul, hK.eq, ctx.ω.positive.isHermitian.eq, ← hComm.eq]
  have hMixed := strict_phase_not_single_matter_sign ctx h.H h.hermitian
    h.diagonal_zero h.nonzero h.kernel K f hCompare hPlus hMinus
  have hX := mixed_matter_sign_forces_xstate_and_one_corner ctx h hT _ hA f hf hCompare
    (by simpa only [one_smul] using hMixed 1 (Or.inl rfl))
    (by simpa only [neg_one_smul] using hMixed (-1) (Or.inr rfl))
  exact matter_diagonal_gate_ppt ctx hX.1 ctx.T (ctx.hG_unit _ ctx.hT_mem).1 hT ρ hρ

/-- An alphabet achieving consecutive two-label phase-edge routes cannot
realize the literal strict branch of the original positive threshold. -/
theorem quantum_strict_b2_r3_eq_tilted_pair_routing_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Label (Fin rest)) (ctx : QuantumContext (Fin rest)),
        ctx.ω = m.point.matter → ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          ∃ i j u v x y, h.H i j ≠ 0 ∧ h.H u v ≠ 0 ∧ x ≠ y ∧
            ArrivesInPair ctx i j u v ∧ ArrivesInPair ctx u v x y) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest,hrest,e,ctx,_word,hLayout,hω,_hWord,_hT,hCirc,_hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h,i,j,u,v,x,y,hEdge,hDest,hxy,hFirst,hSecond⟩ := hBranch rest hrest e ctx hω hCirc
  obtain ⟨K,f,_,_,_,_,_,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  exact (no_consecutive_phase_pair_routings ctx h (K * ctx.ω.matrix) f hCompare i j u v x y
    hEdge hDest hxy hFirst hSecond).elim

/-- A strict Eq–Tilted matching with every vertex on a phase edge and
native terminal matter-label preservation fails the literal GIE threshold. -/
theorem quantum_strict_b2_r3_eq_tilted_nonsingleton_native_labels_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Label (Fin rest)) (ctx : QuantumContext (Fin rest)),
        ctx.ω = m.point.matter → ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialTiltedMatchingContext ctx,
          (∀ c, 2 ≤ (compSet h.H h.hermitian c).card) ∧ PreservesMatterLabels ctx.T) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest,hrest,e,ctx,_word,hLayout,hω,_hWord,_hT,hCirc,hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h,hSize,hPreserves⟩ := hBranch rest hrest e ctx hω hCirc
  obtain ⟨K,f,hf,hOpp,hK,hComm,hSq,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  have hA : (K * ctx.ω.matrix).IsHermitian := by
    show (K * ctx.ω.matrix)ᴴ = _
    rw [Matrix.conjTranspose_mul, hK.eq, ctx.ω.positive.isHermitian.eq, ← hComm.eq]
  have hMixed := strict_phase_not_single_matter_sign_of_nonsingleton_components
    ctx h.H h.hermitian h.diagonal_zero h.nonzero h.kernel hSize K f hf hOpp hK hComm hSq hCompare
  have hX := mixed_matter_sign_forces_xstate_and_one_corner ctx h hPreserves _ hA f hf hCompare
    (by simpa only [one_smul] using hMixed 1 (Or.inl rfl))
    (by simpa only [neg_one_smul] using hMixed (-1) (Or.inr rfl))
  apply not_gie_of_ppt_return m
  rw [← hOut]
  exact matter_diagonal_gate_ppt ctx hX.1 ctx.T (ctx.hG_unit _ ctx.hT_mem).1 hPreserves
    _ (m.point.mediator.reindex e).positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchComplete
