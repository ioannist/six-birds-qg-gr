import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMatchCloseAll
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinish

/-! Population transport and finite sign capacity for strict Eq–Eq matchings. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinish

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private sign_card comparisonReflection_hermitian comparisonReflection_sq from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private small_component_vertices equal_diagonal_blocks_of_equatorial from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private compressedEffect_zero_of_column from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private PreservesMatterLabels preservesMatterLabels_mul matter_diagonal_gate_ppt from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private offdiag_contrast literal_matching_sign
  same_order_edge_excluded_on_two_buses cross_order_compressed_population_zero
  faithful_reached_order_factor from
    SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMatchCloseAll

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private abbrev Label (B : Type) := Qubit × B

/-- The edge count of the exact strict phase graph. -/
def edgeCount {ctx : QuantumContext B} (h : EquatorialMatchingContext ctx) : ℕ :=
  ((Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
    fun c => (compSet h.H h.hermitian c).card = 2).card

/-- Each matched pair uses two distinct labels in the single balanced source
sign. The bound includes singular preparations and arbitrary active letters. -/
theorem uniform_matter_sign_edge_capacity
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (K : CMatrix Path Path) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hUniform : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) :
    2 * edgeCount h ≤ Fintype.card B := by
  obtain ⟨s, hs, hEdges, _, _⟩ := ctx_uniform_comparison_single_sign_edges ctx h.H
    h.hermitian h.diagonal_zero h.nonzero h.kernel K f hf hOpp hCompare hUniform
  let components := (Finset.univ : Finset (GraphComp h.H h.hermitian)).filter
    fun c => (compSet h.H h.hermitian c).card = 2
  let vertices := compSet h.H h.hermitian
  let sector := (Finset.univ : Finset (Label B)).filter fun i => f i = s
  have hSubset : components.biUnion vertices ⊆ sector := by
    intro i hi
    obtain ⟨c, hc, hi⟩ := Finset.mem_biUnion.mp hi
    have hCard : (vertices c).card = 2 := (Finset.mem_filter.mp hc).2
    have hSign : f i = s := by
      rcases small_component_vertices h.H h.hermitian c (h.small c) with
        ⟨j, hj⟩ | ⟨j, k, _, he, hjk⟩
      · change vertices c = {j} at hj
        rw [hj, Finset.card_singleton] at hCard
        omega
      · change vertices c = {j, k} at hjk
        rw [hjk] at hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact (hEdges _ _ he).1
        · rw [Finset.mem_singleton.mp hi]
          exact (hEdges _ _ he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSign⟩
  have hDisjoint : (↑components : Set (GraphComp h.H h.hermitian)).PairwiseDisjoint vertices := by
    intro c _ d _ hcd
    exact Finset.disjoint_left.mpr fun i hi hj => hcd
      (((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hj).2)
  have hCount : (components.biUnion vertices).card = 2 * edgeCount h := by
    rw [Finset.card_biUnion hDisjoint]
    calc
      _ = ∑ _c ∈ components, (2 : ℕ) :=
        Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2
      _ = _ := by simp [edgeCount, components, mul_comm]
  have hSize : sector.card = Fintype.card B := by
    rw [← Finset.card_subtype]
    simpa [sector] using sign_card f hf hOpp s hs
  simpa only [hCount, hSize] using Finset.card_le_card hSubset

/-- In particular a multi-edge phase on two or three buses requires a mixed
matter sign. This excludes the entire uniform branch for those bus sizes. -/
theorem small_bus_multi_edge_requires_mixed_matter_sign
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hBus : Fintype.card B ≤ 3) (hMulti : 2 ≤ edgeCount h)
    (K : CMatrix Path Path) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    K * ctx.ω.matrix ≠ ctx.ω.matrix ∧ K * ctx.ω.matrix ≠ -ctx.ω.matrix := by
  have hFalse (hU : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) :
      False := by
    have := uniform_matter_sign_edge_capacity ctx h K f hf hOpp hCompare hU
    omega
  exact ⟨fun hp => hFalse (Or.inl hp), fun hm => hFalse (Or.inr hm)⟩

private theorem compressed_population_phase
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (W : CMatrix (Whole (Label B)) (Whole (Label B))) (hW : W ∈ ctx.G) (k : Label B) :
    ∃ c : ℂ, ∀ i j : Label B, i ≠ j →
      compressedEffect ctx.ω.matrix W k i j = c * h.H i j := by
  obtain ⟨d, c, hE⟩ :=
    compressedEffect_in_L_real ctx h.H h.hermitian h.diagonal_zero h.nonzero h.kernel W hW k
  exact ⟨c, fun i j hij => by rw [hE]; simp [Matrix.diagonal_apply_ne _ hij]⟩

/-- A crossed phase edge tests the full population projectors of every
admitted word, including clocked and adjoint words. Physical-order block
diagonality at one projector forces that entire compressed effect diagonal. -/
theorem admitted_population_diagonal_of_order_commutation
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (i j : Label B) (hCross : i.1 ≠ j.1) (hEdge : h.H i j ≠ 0)
    (W : CMatrix (Whole (Label B)) (Whole (Label B))) (hW : W ∈ ctx.G)
    (k : Label B)
    (hComm : Commute
      (Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ)) * W)
      (outputOrderSign (M := Label B) Prod.fst)) :
    ∀ u v : Label B, u ≠ v → compressedEffect ctx.ω.matrix W k u v = 0 := by
  obtain ⟨c, hE⟩ := compressed_population_phase ctx h W hW k
  have hz := cross_order_compressed_population_zero ctx.ω.matrix W k hComm i j hCross
  rw [hE i j (fun e => hCross (congrArg Prod.fst e))] at hz
  intro u v huv
  rw [hE u v huv, (mul_eq_zero.mp hz).resolve_right hEdge, zero_mul]

/-- For every terminal edge the coefficient sums to zero within each
physical output order. This uses the exact, possibly singular, comparison. -/
theorem terminal_offdiagonal_population_sum_within_order
    (ctx : QuantumContext B) (Kω : CMatrix Path Path) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      Kω ⊗ₖ Matrix.diagonal f)
    (i j : Label B) (hij : i ≠ j) (a : Qubit) :
    ∑ b : B, compressedEffect ctx.ω.matrix ctx.T (a,b) i j = 0 := by
  have hSum := congrFun (congrFun
    (sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T (ctx.hG_unit _ ctx.hT_mem).1)
    i) j
  simp only [Matrix.sum_apply, Matrix.one_apply_ne hij, Fintype.sum_prod_type, Fin.sum_univ_two]
    at hSum
  have hSigned := offdiag_contrast ctx Kω f hCompare hij
  have hOne : (1 : Qubit) ≠ 0 := by decide
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, if_true, if_neg hOne,
    one_mul, neg_one_mul, Finset.sum_neg_distrib] at hSigned
  rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl | rfl
  · linear_combination (hSum + hSigned) / 2
  · linear_combination (hSum - hSigned) / 2

/-- Every order with a visible terminal phase has two distinct population
labels receiving every phase edge. The coefficients are witnessed at both
labels, a stronger condition than support of the terminal entries alone. -/
theorem two_common_population_arrivals_in_used_order
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (Kω : CMatrix Path Path) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      Kω ⊗ₖ Matrix.diagonal f)
    (k i j : Label B) (hij : i ≠ j) (hRead : compressedEffect ctx.ω.matrix ctx.T k i j ≠ 0) :
    ∃ l : Label B, l.1 = k.1 ∧ l ≠ k ∧
      ∀ a b : Label B, h.H a b ≠ 0 →
        compressedEffect ctx.ω.matrix ctx.T k a b ≠ 0 ∧
        compressedEffect ctx.ω.matrix ctx.T l a b ≠ 0 ∧
        ∀ r ∈ ({k,l} : Finset (Label B)),
          (∃ p q : Path, ctx.T (p,r) (q,a) ≠ 0) ∧ (∃ p q : Path, ctx.T (p,r) (q,b) ≠ 0) := by
  let E := compressedEffect ctx.ω.matrix ctx.T
  obtain ⟨d, hdk, hD⟩ : ∃ d : B, d ≠ k.2 ∧ E (k.1,d) i j ≠ 0 := by
    by_contra! hn
    have hs := terminal_offdiagonal_population_sum_within_order ctx Kω f hCompare i j hij k.1
    change ∑ b : B, E (k.1,b) i j = 0 at hs
    rw [Finset.sum_eq_single k.2 (fun b _ hb => hn b hb) (by simp)] at hs
    exact hRead hs
  let l : Label B := (k.1,d)
  have hCoe (r : Label B) (hr : E r i j ≠ 0) {a b : Label B} (he : h.H a b ≠ 0) :
      E r a b ≠ 0 := by
    obtain ⟨c, hc⟩ := compressed_population_phase ctx h ctx.T ctx.hT_mem r
    change compressedEffect ctx.ω.matrix ctx.T r i j ≠ 0 at hr
    have hc0 : c ≠ 0 := fun hz => hr (by rw [hc i j hij, hz, zero_mul])
    have hab : a ≠ b := fun e => he (e ▸ h.diagonal_zero b)
    change compressedEffect ctx.ω.matrix ctx.T r a b ≠ 0
    rw [hc a b hab]
    exact mul_ne_zero hc0 he
  have hArrival (r a b : Label B) (hr : E r a b ≠ 0) :
      ∃ p q : Path, ctx.T (p,r) (q,a) ≠ 0 := by
    by_contra! hz
    exact hr (compressedEffect_zero_of_column ctx.ω.matrix ctx.T r a b hz)
  refine ⟨l, rfl, fun hl => hdk (congrArg Prod.snd hl), fun a b he =>
    ⟨hCoe k hRead he, hCoe l hD he, ?_⟩⟩
  have hEdgeRev : h.H b a ≠ 0 := by
    intro hz
    have hs := congrFun (congrFun h.hermitian.eq a) b
    rw [Matrix.conjTranspose_apply, hz, star_zero] at hs
    exact he hs.symm
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with hEq | hEq
  · subst r
    exact ⟨hArrival k a b (hCoe k hRead he), hArrival k b a (hCoe k hRead hEdgeRev)⟩
  · subst r
    exact ⟨hArrival l a b (hCoe l hD he), hArrival l b a (hCoe l hD hEdgeRev)⟩

/-- A word realizing a strict multi-edge terminal uses an active letter
from at least one site. Activity is the actual Heisenberg-orbit condition. -/
theorem multi_edge_terminal_has_active_letter
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) (hMulti : 2 ≤ edgeCount h)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) :
    ∃ l ∈ word, match l with
      | .siteA g => ¬ HasDiagonalMediatorOrbit g
      | .siteB g => ¬ HasDiagonalMediatorOrbit g := by
  by_contra! hNo
  apply inactive_letters_matching_no_terminal ctx h hMulti word hWord _ hT
  intro l hl
  cases l <;> simpa using hNo _ hl

/-- A strict, literal two-bus terminal has only cross-order phase edges.
No faithfulness, activity or uniformity hypothesis is needed. -/
theorem literal_two_bus_matching_edges_cross_order
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hLayout : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (h : EquatorialMatchingContext ctx) (hBus : rest = 2)
    (i j : Label (Fin rest)) (hEdge : h.H i j ≠ 0) : i.1 ≠ j.1 := by
  obtain ⟨_, f, _, hOpp, _, hEdges, hVar, _⟩ :=
    literal_matching_sign kappa m hBase hShadow hBg e hLayout ctx hω hT h
  exact fun ho => same_order_edge_excluded_on_two_buses f hOpp hVar
    (by simpa using hBus) i j (fun eq => hEdge (eq ▸ h.diagonal_zero j)) ho (hEdges i j hEdge)

private theorem equatorial_diagonal_pair (ω : CMatrix Path Path)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ω ↔ Y 0 0 = Y 1 1) :
    ∀ b d : Qubit, ω (0,b) (0,d) = ω (1,b) (1,d) :=
  equal_diagonal_blocks_of_equatorial ω (fun Y => (hSlice Y).trans sub_eq_zero.symm)

private theorem eqeq_source_uniform_diagonal (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (p : Path) : ctx.ω.matrix p p = 1 / 4 := by
  have hA := equatorial_diagonal_pair ctx.ω.matrix h.sliceA
  have hB (a c : Qubit) : ctx.ω.matrix (a,0) (c,0) = ctx.ω.matrix (a,1) (c,1) :=
    equatorial_diagonal_pair ctx.swap.ω.matrix h.sliceB a c
  have hTr := ctx.ω.trace_one
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at hTr
  rw [← hA 0 0, ← hA 1 1, ← hB 0 0] at hTr
  have h0 : ctx.ω.matrix (0,0) (0,0) = 1 / 4 := by linear_combination hTr / 4
  rcases p with ⟨a,b⟩
  fin_cases a <;> fin_cases b
  · exact h0
  · exact (hB 0 0).symm.trans h0
  · exact (hA 0 0).symm.trans h0
  · exact ((hA 1 1).symm.trans (hB 0 0).symm).trans h0

private theorem reflection_preserves_matter_labels (ctx : QuantumContext B)
    (hT : PreservesMatterLabels ctx.T) : PreservesMatterLabels (reachedOrderReflection ctx) := by
  have hAdj : PreservesMatterLabels ctx.Tᴴ := by
    intro p q i j hpq
    rw [Matrix.conjTranspose_apply, hT q p j i hpq.symm, star_zero]
  have hZ : PreservesMatterLabels (outputOrderSign (M := Label B) Prod.fst) := by
    intro p q i j hpq
    exact Matrix.diagonal_apply_ne _ (fun e => hpq (congrArg Prod.fst e))
  exact preservesMatterLabels_mul _ _ (preservesMatterLabels_mul _ _ hAdj hZ) hT

private theorem reached_comparison_matter_row_signs
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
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
      rw [Matrix.diagonal_apply_ne _ hij, mul_zero, eqeq_source_uniform_diagonal ctx h p] at he
      exact (mul_eq_zero.mp he).resolve_right (by norm_num)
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

private theorem sign_uniform_of_single_flip
    (ω : CMatrix Path Path)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ω ↔ Y 0 0 = Y 1 1)
    (ε : Path → ℂ) (hε : ∀ p q, ω p q ≠ 0 → ε p = ε q)
    (h0 : ω (0,0) (0,1) ≠ 0) :
    ∀ p : Path, ε p = ε (0,0) := by
  have hb (a : Qubit) : ε (a,1) = ε (a,0) := by
    fin_cases a
    · exact (hε _ _ h0).symm
    · exact (hε _ _ ((equatorial_diagonal_pair ω hSlice 0 1) ▸ h0)).symm
  have ha (a b : Qubit) : ε (a,b) = ε (a,0) := by
    rcases (show b = 0 ∨ b = 1 by fin_cases b <;> decide) with rfl | rfl
    · rfl
    · exact hb a
  have hAcross : ε (0,0) = ε (1,0) := by
    by_contra hn
    have hz (b d : Qubit) : ω (0,b) (1,d) = 0 := by
      by_contra hv
      exact hn ((ha 0 b).symm.trans ((hε _ _ hv).trans (ha 1 d)))
    have hMat : (Matrix.single 0 1 (1 : ℂ) : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ω :=
      (hSlice _).mpr (by simp)
    obtain ⟨O,hO⟩ := hMat
    have he := congrFun (congrFun hO 0) 1
    change sliceA_r3 ω O 0 1 = (Matrix.single 0 1 (1 : ℂ) : CMatrix Qubit Qubit) 0 1 at he
    simp [sliceA_r3, hz] at he
  rintro ⟨a,b⟩
  rw [ha a b]
  rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl | rfl
  · rfl
  · exact hAcross.symm

/-- A mixed weighted matter sign forces an X-state when the actual terminal
preserves native matter labels. The argument uses no inverse of the preparation. -/
theorem mixed_matter_sign_forces_xstate_of_matter_label_preserving_terminal
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hT : ∀ p q : Path, ∀ i j : Label B, p ≠ q → ctx.T (p,i) (q,j) = 0)
    (A : CMatrix Path Path) (hA : A.IsHermitian) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hPlus : A ≠ ctx.ω.matrix) (hMinus : A ≠ -ctx.ω.matrix) :
    ∀ p q : Path, p ≠ q → ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) → ctx.ω.matrix p q = 0 := by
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
  have hB : ctx.ω.matrix (0,0) (0,1) = 0 := by
    by_contra hb
    exact hNonuniform (sign_uniform_of_single_flip ctx.ω.matrix h.sliceA ε hEqual hb)
  have hA0 : ctx.ω.matrix (0,0) (1,0) = 0 := by
    by_contra ha
    have h := sign_uniform_of_single_flip ctx.swap.ω.matrix h.sliceB (fun p => ε (p.2,p.1))
      (fun ⟨a,b⟩ ⟨c,d⟩ hn => hEqual (b,a) (d,c) hn) ha
    exact hNonuniform fun ⟨a,b⟩ => h (b,a)
  have hB1 : ctx.ω.matrix (1,0) (1,1) = 0 :=
    (equatorial_diagonal_pair ctx.ω.matrix h.sliceA 0 1).symm.trans hB
  have hA1 : ctx.ω.matrix (0,1) (1,1) = 0 :=
    (equatorial_diagonal_pair ctx.swap.ω.matrix h.sliceB 0 1).symm.trans hA0
  have hRev (p q : Path) (hz : ctx.ω.matrix p q = 0) : ctx.ω.matrix q p = 0 := by
    have he := congrFun (congrFun ctx.ω.positive.isHermitian.eq q) p
    simpa [Matrix.conjTranspose_apply, hz] using he.symm
  have hBr := hRev _ _ hB
  have hB1r := hRev _ _ hB1
  have hAr := hRev _ _ hA0
  have hA1r := hRev _ _ hA1
  rintro ⟨a,b⟩ ⟨c,d⟩ hn hc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first | contradiction | exact hB | exact hB1 | exact hA0 | exact hA1 |
      exact hBr | exact hB1r | exact hAr | exact hA1r

/-- On any finite bus, the mixed-sign branch with native matter-label
preservation has PPT output for every positive mediator input. The terminal's
intermediate local letters can act nontrivially on the matter labels. -/
theorem mixed_matter_sign_matter_label_preserving_terminal_ppt
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hT : ∀ p q : Path, ∀ i j : Label B, p ≠ q → ctx.T (p,i) (q,j) = 0)
    (A : CMatrix Path Path) (hA : A.IsHermitian) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      A ⊗ₖ Matrix.diagonal f)
    (hPlus : A ≠ ctx.ω.matrix) (hMinus : A ≠ -ctx.ω.matrix)
    (ρ : CMatrix (Label B) (Label B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef := by
  have hX := mixed_matter_sign_forces_xstate_of_matter_label_preserving_terminal
    ctx h hT A hA f hf hCompare hPlus hMinus
  exact matter_diagonal_gate_ppt ctx hX ctx.T (ctx.hG_unit _ ctx.hT_mem).1 hT ρ hρ

/-- With faithful preparation and a uniform matter sign, all phase edges
physically reach only a single terminal order. This is a support statement
for the full matrix, not a statement about averaged populations. -/
theorem faithful_uniform_matter_sign_phase_routes_to_one_order
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hFaithful : IsUnit ctx.ω.matrix.det) (K : CMatrix Path Path) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hUniform : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) :
    ∃ a : Qubit, ∀ i j : Label B, h.H i j ≠ 0 → ∀ k : Label B, k.1 ≠ a →
      ∀ p q : Path, ctx.T (p,k) (q,i) = 0 ∧ ctx.T (p,k) (q,j) = 0 := by
  obtain ⟨s, _, hEdgeSigns, _, _⟩ := ctx_uniform_comparison_single_sign_edges ctx h.H
    h.hermitian h.diagonal_zero h.nonzero h.kernel K f hf hOpp hCompare hUniform
  obtain ⟨ε, hε⟩ : ∃ ε : ℂ, K * ctx.ω.matrix = ε • ctx.ω.matrix := by
    rcases hUniform with hp | hm
    · exact ⟨1, by simpa only [one_smul] using hp⟩
    · exact ⟨-1, by simpa only [neg_one_smul] using hm⟩
  have hWeighted : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (((ε • 1 : CMatrix Path Path) * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) := by
    rw [hCompare, hε, Matrix.smul_mul, Matrix.one_mul]
  have hJ := faithful_reached_order_factor ctx hFaithful _ f hWeighted
  let Z := outputOrderSign (M := Label B) Prod.fst
  have hMove : Z * ctx.T = ctx.T * reachedOrderReflection ctx := by
    change _ = ctx.T * (ctx.Tᴴ * Z * ctx.T)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (ctx.hG_unit _ ctx.hT_mem).2, Matrix.one_mul]
  rw [hJ, Matrix.smul_kronecker, ← Matrix.diagonal_one,
    Matrix.diagonal_kronecker_diagonal, Matrix.mul_smul] at hMove
  have hRoute (i k : Label B) (p q : Path) :
      (physicalSign k - ε * f i) * ctx.T (p,k) (q,i) = 0 := by
    have he := congrFun (congrFun hMove (p,k)) (q,i)
    simp only [Z, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      smul_eq_mul, one_mul] at he
    rw [sub_mul]
    apply sub_eq_zero.mpr
    rw [mul_comm (ctx.T (p,k) (q,i)) (f i), ← mul_assoc] at he
    exact he
  obtain ⟨k,hk⟩ := terminal_matching_common_arrival ctx h
  obtain ⟨i,j,he⟩ : ∃ i j, h.H i j ≠ 0 := by
    by_contra! hn
    exact h.nonzero (Matrix.ext hn)
  obtain ⟨p,q,hn⟩ := (hk i j he).1
  have hAt : physicalSign k = ε * s := by
    have hz := (mul_eq_zero.mp (hRoute i k p q)).resolve_right hn
    exact (sub_eq_zero.mp hz).trans (congrArg (ε * ·) (hEdgeSigns _ _ he).1)
  refine ⟨k.1, fun i j he l hl p q => ?_⟩
  have hSign : physicalSign l ≠ physicalSign k := by
    have hCases (x : Qubit) : x = 0 ∨ x = 1 := by fin_cases x <;> decide
    rcases hCases l.1 with hl0 | hl1 <;> rcases hCases k.1 with hk0 | hk1
    · exact (hl (hl0.trans hk0.symm)).elim
    · norm_num [physicalSign, hl0, hk1]
    · norm_num [physicalSign, hl1, hk0]
    · exact (hl (hl1.trans hk1.symm)).elim
  obtain ⟨hi,hj⟩ := hEdgeSigns _ _ he
  exact ⟨(mul_eq_zero.mp (hRoute i l p q)).resolve_left
      (sub_ne_zero.mpr (by rwa [hi, ← hAt])),
    (mul_eq_zero.mp (hRoute j l p q)).resolve_left
      (sub_ne_zero.mpr (by rwa [hj, ← hAt]))⟩

/-- The full support bound gives a direct cross-order conclusion on two
buses with faithful, uniform comparison, even before literal extraction. -/
theorem faithful_uniform_two_bus_matching_edges_cross_order
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) (hCard : Fintype.card B = 2)
    (hFaithful : IsUnit ctx.ω.matrix.det) (K : CMatrix Path Path) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hUniform : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix)
    (i j : Label B) (he : h.H i j ≠ 0) : i.1 ≠ j.1 := by
  obtain ⟨a, hRoute⟩ := faithful_uniform_matter_sign_phase_routes_to_one_order
    ctx h hFaithful K f hf hOpp hCompare hUniform
  have hTwo : ∃ b d : B, b ≠ d ∧ ({b,d} : Finset B) = Finset.univ := by
    obtain ⟨b,d,hbd,hAll⟩ := Finset.card_eq_two.mp
      (show (Finset.univ : Finset B).card = 2 by simpa only [Finset.card_univ] using hCard)
    exact ⟨b,d,hbd,hAll.symm⟩
  obtain ⟨b,d,hbd,hAll⟩ := hTwo
  intro hSame
  obtain ⟨k,hkb,hkd,p,q,hArr⟩ :=
    r3_terminal_same_order_edge_requires_third_arrival_label
      ctx h.H h.diagonal_zero h.kernel j i (a,b) (a,d) he hSame.symm
      (fun eq => hbd (congrArg Prod.snd eq))
  have hk : k.1 ≠ a := by
    intro ha
    have hMem : k.2 ∈ ({b,d} : Finset B) := by rw [hAll]; exact Finset.mem_univ _
    rcases Finset.mem_insert.mp hMem with hb | hd
    · exact hkb (Prod.ext ha hb)
    · exact hkd (Prod.ext ha (Finset.mem_singleton.mp hd))
  have hZero := hRoute i j he k hk p q
  exact hArr.elim (fun hn => hn hZero.2) (fun hn => hn hZero.1)

/-- On two or three buses, multiple strict edges force the mixed-sign PPT
return for any terminal preserving the native matter labels. -/
theorem small_bus_multi_edge_matter_label_preserving_terminal_ppt
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hBus : Fintype.card B ≤ 3) (hMulti : 2 ≤ edgeCount h)
    (hT : ∀ p q : Path, ∀ i j : Label B, p ≠ q → ctx.T (p,i) (q,j) = 0)
    (K : CMatrix Path Path) (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ρ : CMatrix (Label B) (Label B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef := by
  have hA : (K * ctx.ω.matrix).IsHermitian := by
    show (K * ctx.ω.matrix)ᴴ = _
    rw [Matrix.conjTranspose_mul, hK.eq, ctx.ω.positive.isHermitian.eq, ← hComm.eq]
  obtain ⟨hp,hm⟩ :=
    small_bus_multi_edge_requires_mixed_matter_sign ctx h hBus hMulti K f hf hOpp hCompare
  exact mixed_matter_sign_matter_label_preserving_terminal_ppt
    ctx h hT _ hA f hf hCompare hp hm ρ hρ

/-- When both comparison signs carry an edge, the mixed-sign PPT return
needs no bound on the original bus size. -/
theorem two_reached_signs_matter_label_preserving_terminal_ppt
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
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
  exact mixed_matter_sign_matter_label_preserving_terminal_ppt
    ctx h hT _ hA f hf hCompare
    (by simpa only [one_smul] using hMixed 1 (Or.inl rfl))
    (by simpa only [neg_one_smul] using hMixed (-1) (Or.inr rfl)) ρ hρ

/-- For the literal small-bus, multi-edge branch with matter labels
preserved at the terminal, the exact PPT result excludes GIE+. -/
theorem quantum_strict_b2_r3_eq_eq_small_bus_multi_edge_matter_label_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter → ctx.T = reindexedCircuit m e m.core.word →
        ∃ h : EquatorialMatchingContext ctx, rest ≤ 3 ∧ 2 ≤ edgeCount h ∧
          ∀ p q : Path, ∀ i j : Label (Fin rest), p ≠ q → ctx.T (p,i) (q,j) = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest,hrest,e,ctx,_word,hLayout,hω,_hWord,_hT,hCirc,hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h,hBus,hMulti,hPres⟩ := hBranch rest hrest e ctx hLayout hω hCirc
  obtain ⟨K,f,hf,hOpp,hK,hComm,_,hCompare⟩ :=
    ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
  apply not_gie_of_ppt_return m
  rw [← hOut]
  exact small_bus_multi_edge_matter_label_preserving_terminal_ppt ctx h
    (by simpa only [Fintype.card_fin] using hBus) hMulti hPres K hK hComm f hf hOpp hCompare
    _ (m.point.mediator.reindex e).positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinish
