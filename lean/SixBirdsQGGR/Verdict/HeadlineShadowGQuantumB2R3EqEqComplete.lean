import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinish
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchComplete
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedComplete
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1

/-! Order transport and PPT returns for the exact rank-three Eq–Eq matching branch. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 700000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqComplete

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll HeadlineShadowGQuantumB2R3EqEqFinish
open HeadlineShadowGQuantumB2R3EqMatchComplete HeadlineShadowGQuantumB2NativeR1MixedComplete
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private eqeq_source_uniform_diagonal equatorial_diagonal_pair sign_uniform_of_single_flip from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFinish
open private strict_not_diagonal faithful_reached_order_factor from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqMatchCloseAll
open private comparisonReflection_sq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private PreservesMatterLabels preservesMatterLabels_mul matterControlledGate matterControlledGate_readout from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close
open private unit_entry_monomial matter_unit_minor_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedComplete

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private abbrev Bus (B : Type) := Qubit × B
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

/-- Exact strictness requires a physical input order observation independent
of all the terminal population observations. -/
theorem terminal_forward_order_projection_not_native
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (S : Finset (Bus B)) :
    ctx.T * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0) * ctx.Tᴴ ≠
      (1 : CMatrix Path Path) ⊗ₖ diagProj S := by
  intro hEq
  apply strict_not_diagonal ctx h
  apply orderPreserving_implies_diagonalB1 ctx S
  rw [← hEq]
  calc
    _ = (ctx.Tᴴ * ctx.T) * ((1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0) *
        (ctx.Tᴴ * ctx.T) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [(ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul, Matrix.mul_one]

omit [Nonempty B] in
private theorem native_sign_add_one (f : Bus B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) :
    ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal f) + 1 =
      (2 : ℂ) • ((1 : CMatrix Path Path) ⊗ₖ diagProj (Finset.univ.filter fun i => f i = 1)) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hp : p = q <;> by_cases hi : i = j
  · subst q j
    rcases hf i with he | he <;>
      norm_num [Matrix.kroneckerMap_apply, diagProj, he]
  · simp [Matrix.kroneckerMap_apply, diagProj, hi]
  · simp [Matrix.kroneckerMap_apply, diagProj, Matrix.one_apply_ne hp, hp]
  · simp [Matrix.kroneckerMap_apply, diagProj, Matrix.one_apply_ne hp, hp]

omit [Fintype B] [Nonempty B] in
private theorem order_sign_tensor :
    outputOrderSign (M := Bus B) Prod.fst =
      (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal (physicalSign (B := B)) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hp : p = q <;> by_cases hi : i = j
  · subst q j
    simp [outputOrderSign, physicalSign, Matrix.kroneckerMap_apply]
  · simp [outputOrderSign, Matrix.kroneckerMap_apply, hp, hi]
  · simp [outputOrderSign, Matrix.kroneckerMap_apply, hp, hi]
  · simp [outputOrderSign, Matrix.kroneckerMap_apply, hp, hi]

/-- Any unitary interposer commuting with the native reached reflection fails to
make a faithful, uniformly signed terminal normalize physical order on its
second visit. No phase-edge orientation or bound on the bus size is required. -/
theorem faithful_uniform_interposed_square_not_order_normalizing
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hFaithful : IsUnit ctx.ω.matrix.det)
    (f : Bus B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      ctx.ω.matrix ⊗ₖ Matrix.diagonal f)
    (C : Gate B) (hC : Cᴴ * C = 1)
    (hComm : Commute C ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal f))
    (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (ctx.T * C * ctx.T)ᴴ * outputOrderSign (M := Bus B) Prod.fst * (ctx.T * C * ctx.T) ≠
      s • outputOrderSign (M := Bus B) Prod.fst := by
  intro hNorm
  let P : Gate B := (1 : CMatrix Path Path) ⊗ₖ orderProj (B := B) 0
  let Z : Gate B := outputOrderSign (M := Bus B) Prod.fst
  let J : Gate B := (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal f
  have hPull : ctx.Tᴴ * Z * ctx.T = J :=
    faithful_reached_order_factor ctx hFaithful 1 f (by simpa only [Matrix.one_mul] using hCompare)
  change Commute C J at hComm
  have hWith : ctx.Tᴴ * J * ctx.T = s • Z := by
    change (ctx.T * C * ctx.T)ᴴ * Z * (ctx.T * C * ctx.T) = s • Z at hNorm
    calc
      _ = ctx.Tᴴ * (Cᴴ * (C * J)) * ctx.T := by rw [← Matrix.mul_assoc Cᴴ C J, hC, Matrix.one_mul]
      _ = (ctx.T * C * ctx.T)ᴴ * Z * (ctx.T * C * ctx.T) := by
        rw [hComm.eq, ← hPull]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := hNorm
  have hsSq : s * s = 1 := mul_self_eq_one_iff.mpr hs
  have hPush : ctx.T * Z * ctx.Tᴴ = s • J := by
    have hz : ctx.T * (ctx.Tᴴ * J * ctx.T) * ctx.Tᴴ = J := by
      calc
        _ = (ctx.T * ctx.Tᴴ) * J * (ctx.T * ctx.Tᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [(ctx.hG_unit _ ctx.hT_mem).2, Matrix.one_mul, Matrix.mul_one]
    rw [hWith, Matrix.mul_smul, Matrix.smul_mul] at hz
    have he := congrArg (fun W : Gate B => s • W) hz
    simpa only [smul_smul, hsSq, one_smul] using he
  have hZP : Z + 1 = (2 : ℂ) • P := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases hp : p = q <;> by_cases hi : i = j
    · subst q j
      by_cases ho : i.1 = 0 <;>
        norm_num [Z, P, outputOrderSign, orderProj, Matrix.kroneckerMap_apply, ho]
    · simp [Z, P, outputOrderSign, orderProj, Matrix.kroneckerMap_apply, hi]
    · simp [Z, P, outputOrderSign, Matrix.kroneckerMap_apply, hp]
    · simp [Z, P, outputOrderSign, Matrix.kroneckerMap_apply, hp]
  let S := Finset.univ.filter fun i : Bus B => s * f i = 1
  have hJP : s • J + 1 = (2 : ℂ) • ((1 : CMatrix Path Path) ⊗ₖ diagProj S) := by
    rw [show J = _ from rfl, ← Matrix.kronecker_smul]
    have he : s • Matrix.diagonal f = Matrix.diagonal (fun i => s * f i) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, smul_eq_mul]
    rw [he]
    exact native_sign_add_one _ fun i => by
      rcases hs with h₁ | h₁ <;> rcases hf i with h₂ | h₂ <;> simp [h₁,h₂]
  have hEq : (2 : ℂ) • (ctx.T * P * ctx.Tᴴ) =
      (2 : ℂ) • ((1 : CMatrix Path Path) ⊗ₖ diagProj S) := by
    calc
      _ = ctx.T * (Z + 1) * ctx.Tᴴ := by rw [hZP, Matrix.mul_smul, Matrix.smul_mul]
      _ = s • J + 1 := by rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hPush,
        (ctx.hG_unit _ ctx.hT_mem).2]
      _ = _ := hJP
  apply terminal_forward_order_projection_not_native ctx h S
  ext i j
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    (congrFun (congrFun hEq i) j)

private theorem clock_commutes_native_sign (ctx : QuantumContext B) (f : Bus B → ℂ) :
    Commute (sharedTemporalOp ctx.LA ctx.LB) ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal f) := by
  unfold sharedTemporalOp
  change (∑ a : Qubit, _) * _ = _ * (∑ a : Qubit, _)
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, orderProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  exact mul_comm _ _

/-- A left clock cannot reintroduce a phase into the faithful adjoint
population readout. The matter readout still has the joint rank bound. -/
theorem faithful_cross_order_edge_clocked_adjoint_populations_diagonal
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hFaithful : IsUnit ctx.ω.matrix.det)
    (K : CMatrix Path Path) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (i j : Bus B) (hOrder : i.1 ≠ j.1) (hEdge : h.H i j ≠ 0)
    (k u v : Bus B) (huv : u ≠ v) :
    compressedEffect ctx.ω.matrix ((sharedTemporalOp ctx.LA ctx.LB) * ctx.Tᴴ) k u v = 0 := by
  let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
  let P : Gate B := (1 : CMatrix Path Path) ⊗ₖ Matrix.single k k 1
  have hDiag : Matrix.diagonal (fun a : Bus B => if a = k then (1 : ℂ) else 0) =
      Matrix.single k k 1 := by
    ext a b
    by_cases hab : a = b
    · subst b
      by_cases ha : a = k <;> simp [Matrix.single_apply, ha, eq_comm]
    · simp [hab, show ¬(k = a ∧ k = b) from
        fun hn => hab (hn.1.symm.trans hn.2)]
  have hComm := clock_commutes_native_sign ctx (fun a => if a = k then 1 else 0)
  rw [hDiag] at hComm
  change Commute D P at hComm
  have hProjector : Dᴴ * P * D = P := by
    rw [Matrix.mul_assoc, ← hComm.eq, ← Matrix.mul_assoc,
      (ctx.hG_unit _ ctx.hD_mem).1, Matrix.one_mul]
  have hPulled : (D * ctx.Tᴴ)ᴴ * P * (D * ctx.Tᴴ) = ctx.T * P * ctx.Tᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = ctx.T * (Dᴴ * P * D) * ctx.Tᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hProjector]
  have hEff : compressedEffect ctx.ω.matrix (D * ctx.Tᴴ) k u v =
      compressedEffect ctx.ω.matrix ctx.Tᴴ k u v := by
    change (∑ p : Path, ∑ q : Path,
        ctx.ω.matrix p q * ((D * ctx.Tᴴ)ᴴ * P * (D * ctx.Tᴴ)) (q,u) (p,v)) =
      ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * ((ctx.Tᴴ)ᴴ * P * ctx.Tᴴ) (q,u) (p,v)
    rw [hPulled, Matrix.conjTranspose_conjTranspose]
  rw [hEff]
  exact faithful_cross_order_edge_adjoint_populations_diagonal ctx h hFaithful K f
    hCompare i j hOrder hEdge k u v huv

omit [Fintype B] [Nonempty B] in
private theorem neg_matter_kronecker_diagonal (A : CMatrix Path Path) (f : Bus B → ℂ) :
    (-A) ⊗ₖ Matrix.diagonal f = A ⊗ₖ Matrix.diagonal (fun i => -f i) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hij : i = j <;> simp [Matrix.kroneckerMap_apply, hij]

/-- The ordinary square and the single-clock interposed square both break
signed order normalization in the faithful uniform comparison branch. -/
theorem faithful_uniform_square_and_clock_break_order
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hFaithful : IsUnit ctx.ω.matrix.det)
    (K : CMatrix Path Path) (f : Bus B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hUniform : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix)
    (s : ℂ) (hs : s = 1 ∨ s = -1) :
    let Z := outputOrderSign (M := Bus B) Prod.fst
    let D := sharedTemporalOp ctx.LA ctx.LB
    ((ctx.T * ctx.T)ᴴ * Z * (ctx.T * ctx.T) ≠ s • Z) ∧
    ((ctx.T * D * ctx.T)ᴴ * Z * (ctx.T * D * ctx.T) ≠ s • Z) := by
  dsimp only
  obtain ⟨f',hf',hCompare'⟩ : ∃ f' : Bus B → ℂ, (∀ i, f' i = 1 ∨ f' i = -1) ∧
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
        ctx.ω.matrix ⊗ₖ Matrix.diagonal f' := by
    rcases hUniform with hp | hm
    · exact ⟨f,hf,by simpa only [hp] using hCompare⟩
    · refine ⟨fun i => -f i, fun i => ?_, ?_⟩
      · rcases hf i with hp | hm
        · exact Or.inr (congrArg Neg.neg hp)
        · exact Or.inl (by simp [hm])
      · exact hCompare.trans (hm ▸ neg_matter_kronecker_diagonal ctx.ω.matrix f)
  constructor
  · simpa only [Matrix.mul_one] using
      (faithful_uniform_interposed_square_not_order_normalizing ctx h hFaithful f' hf' hCompare'
        1 (by simp) (Commute.one_left _) s hs)
  · exact faithful_uniform_interposed_square_not_order_normalizing ctx h hFaithful f' hf' hCompare'
      _ (ctx.hG_unit _ ctx.hD_mem).1 (clock_commutes_native_sign ctx f') s hs

/-- Eq–Eq version of the exact two-arrival law. -/
theorem eqeq_phase_pair_arrival_orders (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx)
    (A : CMatrix Path Path) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = A ⊗ₖ Matrix.diagonal f)
    (i j u v : Bus B) (hEdge : h.H i j ≠ 0) (huv : u ≠ v)
    (hRoute : ArrivesInPair ctx i j u v) :
    i.1 ≠ j.1 ∧ u.1 = v.1 := by
  constructor
  · intro hOrder
    obtain ⟨k,hku,hkv,p,q,hArr⟩ := r3_terminal_same_order_edge_requires_third_arrival_label
      ctx h.H h.diagonal_zero h.kernel j i u v hEdge hOrder.symm huv
    exact hArr.elim (fun hn => hn (hRoute k hku hkv p q).2)
      (fun hn => hn (hRoute k hku hkv p q).1)
  · obtain ⟨k,a,b,hab,hPop⟩ := r3_terminal_has_nondiagonal_population ctx h.H
      h.diagonal_zero h.nonzero h.kernel
    obtain ⟨l,hlo,hlk,hBoth⟩ := two_common_population_arrivals_in_used_order ctx h A f
      hCompare k a b hab hPop
    have hIn (r : Bus B) (hr : r ∈ ({k,l} : Finset (Bus B))) : r = u ∨ r = v := by
      by_contra! hOut
      obtain ⟨p,q,hn⟩ := ((hBoth i j hEdge).2.2 r hr).1
      exact hn (hRoute r hOut.1 hOut.2 p q).1
    rcases hIn k (by simp) with hk | hk <;> rcases hIn l (by simp) with hl | hl
    · exact (hlk (hl.trans hk.symm)).elim
    · exact (congrArg Prod.fst hk).symm.trans (hlo.symm.trans (congrArg Prod.fst hl))
    · exact (congrArg Prod.fst hl).symm.trans (hlo.trans (congrArg Prod.fst hk))
    · exact (hlk (hl.trans hk.symm)).elim

/-- Same-order arrivals of a two-label phase route cannot serve as inputs for
a second such phase route. -/
theorem eqeq_no_consecutive_phase_pair_routings (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) (A : CMatrix Path Path) (f : Bus B → ℂ)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = A ⊗ₖ Matrix.diagonal f)
    (i j u v x y : Bus B) (hEdge : h.H i j ≠ 0) (hDest : h.H u v ≠ 0) (hxy : x ≠ y)
    (hFirst : ArrivesInPair ctx i j u v) (hSecond : ArrivesInPair ctx u v x y) : False := by
  have huv : u ≠ v := fun he => hDest (he ▸ h.diagonal_zero v)
  exact (eqeq_phase_pair_arrival_orders ctx h A f hCompare u v x y hDest hxy hSecond).1
    (eqeq_phase_pair_arrival_orders ctx h A f hCompare i j u v hEdge huv hFirst).2

/-- The full joint readout remains at most one-dimensional on the exact
phase line for the adjoint, square, and their two indicated clock placements. -/
theorem eqeq_joint_rank_for_terminal_clock_words (ctx : QuantumContext B)
    (h : EquatorialMatchingContext ctx) :
    let D := sharedTemporalOp ctx.LA ctx.LB
    ∀ W ∈ [ctx.Tᴴ, ctx.T * ctx.T, D * ctx.Tᴴ, ctx.T * D * ctx.T],
      Module.finrank ℂ ((zeroDiagonal (Bus B)).map
        ((matterReadout ctx W).prod (populationReadout ctx W))) ≤ 1 := by
  dsimp only
  intro W hW
  apply strictB2_joint_readout_rank_le_one ctx W _ h.H h.diagonal_zero h.nonzero h.kernel
  have ht := ctx.hT_mem
  have hd := ctx.hD_mem
  have ha := ctx.hG_adj _ ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
  rcases hW with rfl | rfl | rfl | rfl
  · exact ha
  · exact ctx.hG_mul _ ht _ ht
  · exact ctx.hG_mul _ hd _ ha
  · exact ctx.hG_mul _ (ctx.hG_mul _ ht _ hd) _ ht

/-- A literal local realization by an exact exchange of Alice and an
encoded mediator qubit conflicts with Eq–Eq strictness. This uses the
actual correlated source and does not require a product preparation. -/
theorem eqeq_isolated_exchangeA_excluded
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (W : Gate B) (hW : W ∈ ctx.G)
    (label : Qubit → Bus B) (hl : Function.Injective label)
    (hRoute : ∀ (a : Qubit) (p : Path) (x : Whole (Bus B)),
      W x (p,label a) = if x = ((a,p.2),label p.1) then 1 else 0) : False := by
  have hR (a b r s : Qubit) :
      matterReadout ctx W (matUnit (label a) (label b)) (r,0) (s,0) =
        if r = a ∧ s = b then (1 / 2 : ℂ) else 0 := by
    rw [unit_entry_monomial ctx W (label a) (label b)
      (fun p => ((a,p.2),label p.1)) (fun p => ((b,p.2),label p.1))
      (hRoute a) (hRoute b)]
    by_cases hr : r = a <;> by_cases hs : s = b
    all_goals
      simp [Prod.mk.injEq, hl.eq_iff, hr, hs, Fintype.sum_prod_type, Fin.sum_univ_two,
        eqeq_source_uniform_diagonal ctx h]
    norm_num
  have hm := matter_unit_minor_zero ctx W hW h.H h.diagonal_zero h.nonzero h.kernel
    (label 0) (label 1) (fun e => zero_ne_one (hl e)) (0,0) (1,0) (1,0) (0,0)
  rw [hR 0 1 0 1, hR 1 0 1 0, hR 1 0 0 1, hR 0 1 1 0] at hm
  norm_num at hm

private theorem matter_preserving_terminal_entries
    (ctx : QuantumContext B) (W : Gate B) (hW : Wᴴ * W = 1)
    (hDiag : PreservesMatterLabels W) (ρ : CMatrix (Bus B) (Bus B)) :
    let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ)
    (∀ p, R p p = ctx.ω.matrix p p * ρ.trace) ∧
    ∀ p q, ctx.ω.matrix p q = 0 → R p q = 0 := by
  dsimp only
  let V (p : Path) : CMatrix (Bus B) (Bus B) := fun i j => W (p,i) (p,j)
  have hV (p : Path) : (V p)ᴴ * V p = 1 := by
    ext i j
    have he := congrFun (congrFun hW (p,i)) (p,j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p] at he
    · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using he
    · intro q _ hqp
      exact Finset.sum_eq_zero fun k _ => by
        rw [Matrix.conjTranspose_apply, hDiag q p k i hqp, star_zero, zero_mul]
    · simp
  have hForm : W = matterControlledGate V := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases he : p = q
    · subst q
      simp [matterControlledGate, V]
    · simp [matterControlledGate, he, hDiag p q i j he]
  constructor
  · intro p
    conv_lhs => rw [hForm, matterControlledGate_readout]
    rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul]
  · intro p q hz
    rw [hForm, matterControlledGate_readout, hz, zero_mul]

/-- Equal source matter diagonals and either missing single flip suffice.
The terminal preserves equal diagonal blocks on one of the two matter sites. -/
theorem eqeq_missing_single_flip_label_preserving_ppt
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (W : Gate B) (hW : Wᴴ * W = 1) (hDiag : PreservesMatterLabels W)
    (hZero : ctx.ω.matrix (0,0) (0,1) = 0 ∨ ctx.ω.matrix (0,0) (1,0) = 0)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ)
  obtain ⟨hD,hZ⟩ := matter_preserving_terminal_entries ctx W hW hDiag ρ
  change ∀ p, R p p = ctx.ω.matrix p p * ρ.trace at hD
  change ∀ p q, ctx.ω.matrix p q = 0 → R p q = 0 at hZ
  have hMass (p q : Path) : R p p = R q q := by
    rw [hD, hD, eqeq_source_uniform_diagonal ctx h p, eqeq_source_uniform_diagonal ctx h q]
  have hRev (p q : Path) (hz : ctx.ω.matrix p q = 0) : ctx.ω.matrix q p = 0 := by
    have he := congrFun (congrFun ctx.ω.positive.isHermitian.eq q) p
    simpa [Matrix.conjTranspose_apply, hz] using he.symm
  apply ppt_of_equal_matter_diagonal_blocks R
    (partialTraceRight_posSemidef ((ctx.ω.positive.kronecker hρ).mul_mul_conjTranspose_same W))
  rcases hZero with hz | hz
  · left
    have hz' : ctx.ω.matrix (1,0) (1,1) = 0 :=
      (equatorial_diagonal_pair ctx.ω.matrix h.sliceA 0 1).symm.trans hz
    intro b d
    fin_cases b <;> fin_cases d
    · exact hMass _ _
    · exact (hZ _ _ hz).trans (hZ _ _ hz').symm
    · exact (hZ _ _ (hRev _ _ hz)).trans (hZ _ _ (hRev _ _ hz')).symm
    · exact hMass _ _
  · right
    have hz' : ctx.ω.matrix (0,1) (1,1) = 0 :=
      (equatorial_diagonal_pair ctx.swap.ω.matrix h.sliceB 0 1).symm.trans hz
    intro a c
    fin_cases a <;> fin_cases c
    · exact hMass _ _
    · exact (hZ _ _ hz).trans (hZ _ _ hz').symm
    · exact (hZ _ _ (hRev _ _ hz)).trans (hZ _ _ (hRev _ _ hz')).symm
    · exact hMass _ _

/-- The mixed-sign conclusion only depends on preservation of the matter
labels by the pulled reflection. That reflection is insensitive to a
common change of the output matter frame. -/
theorem mixed_matter_sign_reflection_forces_missing_single_flips
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hJ : PreservesMatterLabels (reachedOrderReflection ctx))
    (K : CMatrix Path Path) (hA : (K * ctx.ω.matrix).IsHermitian) (f : Bus B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hPlus : K * ctx.ω.matrix ≠ ctx.ω.matrix) (hMinus : K * ctx.ω.matrix ≠ -ctx.ω.matrix) :
    ctx.ω.matrix (0,0) (0,1) = 0 ∧ ctx.ω.matrix (0,0) (1,0) = 0 := by
  let J := reachedOrderReflection ctx
  let A := K * ctx.ω.matrix
  have hEntry (p q : Path) (i j : Bus B) :
      J (p,i) (p,j) * ctx.ω.matrix p q = if i = j then f i * A p q else 0 := by
    have he := congrFun (congrFun
      (ctx_reached_comparison_weighted_blocks ctx K f hCompare i j) p) q
    rw [Matrix.mul_apply, Finset.sum_eq_single p] at he
    · by_cases hij : i = j <;>
        simpa [J, A, hij, Matrix.submatrix_apply, smul_eq_mul] using he
    · intro r _ hr
      change reachedOrderReflection ctx (p,i) (r,j) * _ = 0
      rw [hJ p r i j hr.symm, zero_mul]
    · simp
  have hDiag (p q : Path) (i j : Bus B) (hne : (p,i) ≠ (q,j)) : J (p,i) (q,j) = 0 := by
    by_cases hpq : p = q
    · subst q
      have hij : i ≠ j := fun e => hne (Prod.ext rfl e)
      have he := hEntry p p i j
      rw [if_neg hij, eqeq_source_uniform_diagonal ctx h p] at he
      exact (mul_eq_zero.mp he).resolve_right (by norm_num)
    · exact hJ p q i j hpq
  let j : Bus B := (0, Classical.choice inferInstance)
  have hSq (p : Path) : J (p,j) (p,j) * J (p,j) (p,j) = 1 := by
    have he := congrFun (congrFun (comparisonReflection_sq ctx) (p,j)) (p,j)
    change (J * J) (p,j) (p,j) = _ at he
    rw [Matrix.mul_apply, Finset.sum_eq_single (p,j)] at he
    · simpa using he
    · rintro ⟨q,k⟩ _ hn
      rw [hDiag p q j k hn.symm, zero_mul]
    · simp
  let ε (p : Path) := f j * J (p,j) (p,j)
  have hFSq : f j * f j = 1 := mul_self_eq_one_iff.mpr (hf j)
  have hε (p : Path) : ε p = 1 ∨ ε p = -1 := by
    apply mul_self_eq_one_iff.mp
    dsimp only [ε]
    calc
      _ = (f j * f j) * (J (p,j) (p,j) * J (p,j) (p,j)) := by ring
      _ = 1 := by rw [hFSq, hSq, mul_one]
  have hLeft (p q : Path) : A p q = ε p * ctx.ω.matrix p q := by
    dsimp only [ε]
    rw [mul_assoc, hEntry, if_pos rfl, ← mul_assoc, hFSq, one_mul]
  have hSame (p q : Path) (hn : ctx.ω.matrix p q ≠ 0) : ε p = ε q := by
    have hReal : star (ε q) = ε q := by rcases hε q with he | he <;> simp [he]
    have he := congrArg star (hLeft q p)
    rw [star_mul', hReal] at he
    have hAH := congrFun (congrFun hA.eq p) q
    have hωH := congrFun (congrFun ctx.ω.positive.isHermitian.eq p) q
    rw [Matrix.conjTranspose_apply] at hAH hωH
    rw [show star (A q p) = A p q from hAH, hωH] at he
    exact mul_right_cancel₀ hn ((hLeft p q).symm.trans he)
  have hNonuniform : ¬ ∀ p, ε p = ε (0,0) := by
    intro hUni
    rcases hε (0,0) with hp | hm
    · apply hPlus
      ext p q
      change A p q = ctx.ω.matrix p q
      rw [hLeft, hUni p, hp, one_mul]
    · apply hMinus
      ext p q
      change A p q = _
      rw [hLeft, hUni p, hm, neg_one_mul, Matrix.neg_apply]
  constructor
  · by_contra hn
    exact hNonuniform (sign_uniform_of_single_flip ctx.ω.matrix h.sliceA ε hSame hn)
  · by_contra hn
    have he := sign_uniform_of_single_flip ctx.swap.ω.matrix h.sliceB (fun p => ε (p.2,p.1))
      (fun ⟨a,b⟩ ⟨c,d⟩ he => hSame (b,a) (d,c) he) hn
    exact hNonuniform fun ⟨a,b⟩ => he (b,a)

/-- A terminal may mix the native matter labels in its output frame.
If it becomes label-preserving after undoing a common product unitary,
either a missing input single flip or a mixed reached sign gives PPT. -/
theorem eqeq_product_output_frame_ppt
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (UA UB : CMatrix Qubit Qubit) (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1)
    (W : Gate B) (hW : PreservesMatterLabels W)
    (hT : ctx.T = ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * W)
    (hCase : (ctx.ω.matrix (0,0) (0,1) = 0 ∨ ctx.ω.matrix (0,0) (1,0) = 0) ∨
      ∃ (K : CMatrix Path Path) (f : Bus B → ℂ),
        (K * ctx.ω.matrix).IsHermitian ∧ (∀ i, f i = 1 ∨ f i = -1) ∧
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
        K * ctx.ω.matrix ≠ ctx.ω.matrix ∧ K * ctx.ω.matrix ≠ -ctx.ω.matrix)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef := by
  let U : CMatrix Path Path := UA ⊗ₖ UB
  let V : Gate B := U ⊗ₖ (1 : CMatrix (Bus B) (Bus B))
  have hU : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA, hUB,
      Matrix.one_kronecker_one]
  have hV : Vᴴ * V = 1 := by
    simp only [V, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul, Matrix.one_kronecker_one]
  have hTV : ctx.T = V * W := hT
  have hWU : Wᴴ * W = 1 := by
    have he := (ctx.hG_unit _ ctx.hT_mem).1
    rw [hTV, Matrix.conjTranspose_mul] at he
    calc
      _ = Wᴴ * (Vᴴ * V) * W := by rw [hV, Matrix.mul_one]
      _ = _ := by simpa only [Matrix.mul_assoc] using he
  have hZero : ctx.ω.matrix (0,0) (0,1) = 0 ∨ ctx.ω.matrix (0,0) (1,0) = 0 := by
    rcases hCase with hZero | ⟨K,f,hA,hf,hCompare,hPlus,hMinus⟩
    · exact hZero
    let Z : Gate B := outputOrderSign (M := Bus B) Prod.fst
    have hComm : Commute Z V := by
      change outputOrderSign Prod.fst * V = V * outputOrderSign Prod.fst
      rw [order_sign_tensor, show V = _ from rfl,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    have hJ : reachedOrderReflection ctx = Wᴴ * Z * W := by
      change ctx.Tᴴ * Z * ctx.T = _
      rw [hTV, Matrix.conjTranspose_mul]
      calc
        _ = Wᴴ * (Vᴴ * (Z * V)) * W := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hComm.eq, ← Matrix.mul_assoc Vᴴ V Z, hV, Matrix.one_mul]
    have hWadj : PreservesMatterLabels Wᴴ := by
      intro p q i j hpq
      rw [Matrix.conjTranspose_apply, hW q p j i hpq.symm, star_zero]
    have hZ : PreservesMatterLabels Z := by
      intro p q i j hpq
      exact Matrix.diagonal_apply_ne _ (fun e => hpq (congrArg Prod.fst e))
    have hPres : PreservesMatterLabels (reachedOrderReflection ctx) := by
      rw [hJ]
      exact preservesMatterLabels_mul _ _ (preservesMatterLabels_mul _ _ hWadj hZ) hW
    exact Or.inl (mixed_matter_sign_reflection_forces_missing_single_flips ctx h
      hPres K hA f hf hCompare hPlus hMinus).1
  have hp := eqeq_missing_single_flip_label_preserving_ppt ctx h W hWU hW hZero ρ hρ
  have hOutput : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      U * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ) * Uᴴ := by
    rw [hTV]
    calc
      _ = partialTraceRight (V * (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ) * Vᴴ) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := partialTraceRight_conj_left U _
  rw [hOutput]
  exact partialTranspose_conj_local_posSemidef UA UB _ hp

/-- Literal GIE exclusion for the all-bus product-output-frame branch.
The source condition tests either a missing single-flip family or the
failure of the uniform weighted comparison. -/
theorem quantum_strict_b2_r3_eq_eq_product_output_frame_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter → ctx.T = reindexedCircuit m e m.core.word →
        ∃ (_h : EquatorialMatchingContext ctx) (UA UB : CMatrix Qubit Qubit) (W : Gate (Fin rest)),
          UAᴴ * UA = 1 ∧ UBᴴ * UB = 1 ∧ PreservesMatterLabels W ∧
          ctx.T = ((UA ⊗ₖ UB) ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) * W ∧
          ((ctx.ω.matrix (0,0) (0,1) = 0 ∨ ctx.ω.matrix (0,0) (1,0) = 0) ∨
            ∀ f : Bus (Fin rest) → ℂ, reachedOrderReflection ctx *
              (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) ≠
              ctx.ω.matrix ⊗ₖ Matrix.diagonal f)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest,hrest,e,ctx,_word,hLayout,hω,_hWord,_hT,hCirc,hOut⟩ :=
    quantum_model_to_context_with_native_layout kappa m hBase hShadow hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨h,UA,UB,W,hUA,hUB,hW,hFrame,hCase⟩ := hBranch rest hrest e ctx hLayout hω hCirc
  apply not_gie_of_ppt_return m
  rw [← hOut]
  refine eqeq_product_output_frame_ppt ctx h UA UB hUA hUB W hW hFrame ?_ _
    (m.point.mediator.reindex e).positive
  rcases hCase with hFlip | hMixed
  · exact Or.inl hFlip
  · obtain ⟨K,f,hf,_,hK,hComm,_,hCompare⟩ :=
      ctx_reached_comparison_matter_sign_all_bus kappa m hBase hShadow hBg e hLayout ctx hω hCirc
    have hA : (K * ctx.ω.matrix).IsHermitian := by
      show (K * ctx.ω.matrix)ᴴ = _
      rw [Matrix.conjTranspose_mul, hK.eq, ctx.ω.positive.isHermitian.eq, ← hComm.eq]
    refine Or.inr ⟨K,f,hA,hf,hCompare,?_,?_⟩
    · intro he
      exact hMixed f (by rwa [he] at hCompare)
    · intro he
      apply hMixed (fun i => -f i)
      rw [hCompare, he, neg_matter_kronecker_diagonal]

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqComplete
