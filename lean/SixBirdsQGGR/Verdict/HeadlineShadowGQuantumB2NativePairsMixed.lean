import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs

/-! Rank-independent temporal constraints and four-label mixed-matter
exclusions for the native quantum comparison.

Exact controls use order-first labels `00,01,10,11`, the parity sign
`diag(1,-1,-1,1)`, and a site-A controlled mediator router followed by
a matter Bell encoder. The router uses permutations with column destinations
`[0,2,3,1]` and either `[0,2,3,1]` or `[2,0,1,3]`, with real Hadamards
on the selected input parity pairs. For computational matter weights
`(3/4,0,1/4,0)`, `(3/4,0,0,1/4)` and `(3/4,1/8,0,1/8)`, the one-edge
uniform-sign and one- or two-edge mixed-sign controls have negativity
`1/4`. The inverse of the router leaks a same-order unit. The two-edge
uniform-sign controls already fail annihilation at the identity.

A uniform-sign control with two overlapping arms has inverse overlaps
`1/6` and `-1/2` on the same column. Their weighted sum vanishes at
`(3/4,1/4)`. A temporal Hadamard branch changes the weights to
`(1/2,1/2)`, giving an inverse population leak of magnitude `1/6`.
This motivates testing the inverse after right temporal multiplication.

For nonorthogonal Type II, the equal mixture of the product kets
`(√3|0⟩ ± |1⟩)⊗(√3|0⟩ ± |1⟩)/4` has two entangled matter sign
eigenvectors with weights `5/8` and `3/8`. Routing in their eigenbasis
gives relaxed negativity `1/8`. The one-edge word passes the two terminal
temporal tests but its site-B bus swap prefix transfers a forbidden
same-order coherence to matter. These finite controls isolate failures
of the signed-word law. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairsMixed

open ConcreteSemantics Mediation Process
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativePairs
open FixedMediatorWords hiding Qubit

open private matterBlock matterBlock_mul matterBlock_kronecker
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs
open private native_extract_context_with_layout native_one_visible_edge_of_pure_sign
  controlled_population_formula controlWeight trace_mul_unit unit_diag_zero
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private abbrev M (B : Type) := Qubit × B

private abbrev L (ctx : QuantumContext B) (c : Qubit) : CMatrix Path Path :=
  ctx.LA c ⊗ₖ ctx.LB c

private abbrev D (ctx : QuantumContext B) : CMatrix (Whole (M B)) (Whole (M B)) :=
  sharedTemporalOp ctx.LA ctx.LB

private theorem temporal_pow_mem (ctx : QuantumContext B) (n : ℕ) : D ctx ^ n ∈ ctx.G := by
  induction n with
  | zero => simpa only [pow_zero] using ctx.hG_one
  | succ n ih =>
    rw [pow_succ]
    exact ctx.hG_mul _ ih _ ctx.hD_mem

private theorem temporal_block (ctx : QuantumContext B) (i j : M B) :
    matterBlock (D ctx) i j = if i = j then L ctx i.1 else 0 := by
  ext p q
  by_cases h : i = j
  · subst j
    rcases i with ⟨c, b⟩
    fin_cases c <;> simp [matterBlock, D, sharedTemporalOp, Matrix.kroneckerMap_apply, orderProj]
  · simp [matterBlock, D, sharedTemporalOp, Matrix.kroneckerMap_apply, orderProj, h]

private theorem temporal_power_block (ctx : QuantumContext B) (n : ℕ) (i j : M B) :
    matterBlock (D ctx ^ n) i j = if i = j then L ctx i.1 ^ n else 0 := by
  induction n generalizing i j with
  | zero =>
    ext p q
    by_cases h : i = j <;> simp [matterBlock, Matrix.one_apply, h]
  | succ n ih =>
    rw [pow_succ, matterBlock_mul]
    simp_rw [ih, temporal_block]
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j <;> simp [h, pow_succ]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

private theorem temporal_conj_block (ctx : QuantumContext B) (n : ℕ)
    (A : CMatrix (Whole (M B)) (Whole (M B))) (i j : M B) :
    matterBlock (D ctx ^ n * A * (D ctx ^ n)ᴴ) i j =
      L ctx i.1 ^ n * matterBlock A i j * (L ctx j.1 ^ n)ᴴ := by
  have hLeft (k l : M B) : matterBlock (D ctx ^ n * A) k l =
      L ctx k.1 ^ n * matterBlock A k l := by
    rw [matterBlock_mul]
    simp_rw [temporal_power_block]
    rw [Finset.sum_eq_single k]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  have hAdj (k l : M B) : matterBlock (D ctx ^ n)ᴴ k l = (matterBlock (D ctx ^ n) l k)ᴴ :=
    rfl
  rw [matterBlock_mul]
  simp_rw [hLeft, hAdj, temporal_power_block]
  rw [Finset.sum_eq_single j]
  · simp
  · intro t _ ht
    simp [Ne.symm ht]
  · exact fun h => (h (Finset.mem_univ j)).elim

/-- The reduced matter matrix in a single physical output order. -/
def orderMatter (A : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (c : Qubit) :
    CMatrix Path Path :=
  ∑ b : B, matterBlock A (c, b) (c, b)

omit [DecidableEq B] [Nonempty B] in
private theorem partialTrace_orderMatter (A : CMatrix (Whole (M B)) (Whole (M B))) :
    partialTraceRight A = orderMatter A 0 + orderMatter A 1 := by
  ext p q
  simp [partialTraceRight, orderMatter, matterBlock, Matrix.sum_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem orderMatter_temporal_conj (ctx : QuantumContext B) (n : ℕ)
    (A : CMatrix (Whole (M B)) (Whole (M B))) (c : Qubit) :
    orderMatter (D ctx ^ n * A * (D ctx ^ n)ᴴ) c =
      L ctx c ^ n * orderMatter A c * (L ctx c ^ n)ᴴ := by
  simp only [orderMatter, temporal_conj_block, Matrix.mul_sum, Matrix.sum_mul]

private theorem branch_unitary (ctx : QuantumContext B) (c : Qubit) :
    (L ctx c)ᴴ * L ctx c = 1 ∧ L ctx c * (L ctx c)ᴴ = 1 := by
  constructor <;> simp [L, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    (ctx.hLA_unit c).1, (ctx.hLA_unit c).2, (ctx.hLB_unit c).1, (ctx.hLB_unit c).2]

/-- Left temporal multiplication forces the order-zero matter contribution
of every invisible input to commute with the relative matter unitary. -/
theorem ctx_temporal_output_commutes (ctx : QuantumContext B)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    Commute ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 0 ⊗ₖ ctx.LB 0))
      (orderMatter (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) 0) := by
  let A := W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ
  let R := orderMatter A 0
  have hA : partialTraceRight A = 0 := (ctx.hAnn W hW X hX).1
  have hNeg : orderMatter A 1 = -R := by
    rw [partialTrace_orderMatter] at hA
    exact eq_neg_of_add_eq_zero_right hA
  have hDW := (ctx.hAnn _ (ctx.hG_mul _ ctx.hD_mem W hW) X hX).1
  have hConj : partialTraceRight (D ctx ^ 1 * A * (D ctx ^ 1)ᴴ) = 0 := by
    simpa only [A, pow_one, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hDW
  rw [partialTrace_orderMatter, orderMatter_temporal_conj, orderMatter_temporal_conj,
    pow_one, pow_one, hNeg, mul_neg, neg_mul, ← sub_eq_add_neg] at hConj
  have hEq := sub_eq_zero.mp hConj
  show (L ctx 1)ᴴ * L ctx 0 * R = R * ((L ctx 1)ᴴ * L ctx 0)
  calc
    _ = (L ctx 1)ᴴ * (L ctx 0 * R * (L ctx 0)ᴴ) * L ctx 0 := by
      simp only [Matrix.mul_assoc, (branch_unitary ctx 0).1, Matrix.mul_one]
    _ = (L ctx 1)ᴴ * (L ctx 1 * R * (L ctx 1)ᴴ) * L ctx 0 := by rw [hEq]
    _ = _ := by
      rw [Matrix.mul_assoc (L ctx 1) R, ← Matrix.mul_assoc (L ctx 1)ᴴ (L ctx 1),
        (branch_unitary ctx 1).1, Matrix.one_mul, Matrix.mul_assoc]

/-- The input before (W) in the word (W D^n), with each input order block
evaluated using its own left and right matter branches. -/
def temporalInput (ctx : QuantumContext B) (n : ℕ)
    (X : CMatrix (Qubit × B) (Qubit × B)) :
    CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)) :=
  Matrix.of fun u v => X u.2 v.2 *
    (((ctx.LA u.2.1 ⊗ₖ ctx.LB u.2.1) ^ n) * ctx.ω.matrix *
      ((ctx.LA v.2.1 ⊗ₖ ctx.LB v.2.1) ^ n)ᴴ) u.1 v.1

private theorem temporalInput_eq (ctx : QuantumContext B) (n : ℕ)
    (X : CMatrix (Qubit × B) (Qubit × B)) :
    temporalInput ctx n X = D ctx ^ n * (ctx.ω.matrix ⊗ₖ X) * (D ctx ^ n)ᴴ := by
  ext ⟨p,i⟩ ⟨q,j⟩
  have h := temporal_conj_block ctx n (ctx.ω.matrix ⊗ₖ X) i j
  rw [matterBlock_kronecker, Matrix.mul_smul, Matrix.smul_mul] at h
  simpa only [temporalInput, Matrix.of_apply, matterBlock, Matrix.submatrix_apply,
    Matrix.smul_apply, smul_eq_mul] using (congrFun (congrFun h p) q).symm

/-- All signed-word readouts annihilate the temporally twisted kernel input.
Same-order blocks use conjugation and opposite-order blocks use distinct
left and right branches. -/
theorem ctx_temporal_input_annihilation (ctx : QuantumContext B) (n : ℕ)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    partialTraceRight (W * temporalInput ctx n X * Wᴴ) = 0 ∧
      ∀ j : Qubit × B,
        (∑ p : Path, (W * temporalInput ctx n X * Wᴴ) (p, j) (p, j)) = 0 := by
  obtain ⟨hm, hp⟩ := ctx.hAnn _ (ctx.hG_mul W hW _ (temporal_pow_mem ctx n)) X hX
  simp_rw [compressedEffect_trace_eq_diag_sum] at hp
  simpa only [temporalInput_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc] using And.intro hm hp


private theorem hermitian_projector_trace {P : CMatrix Path Path}
    (hP : P.IsHermitian) (hIdem : P * P = P) :
    ∃ r : ℕ, P.trace = (r : ℂ) ∧ (r = 0 → P = 0) := by
  let V := Unitary.conjStarAlgAut ℂ _ (star hP.eigenvectorUnitary)
  let g (i : Path) := (hP.eigenvalues i : ℂ)
  have hDiag : V P = Matrix.diagonal g := hP.conjStarAlgAut_star_eigenvectorUnitary
  have hg (i : Path) : g i = 0 ∨ g i = 1 := by
    have h := congrArg V hIdem
    rw [map_mul, hDiag, Matrix.diagonal_mul_diagonal] at h
    have hi : g i * g i = g i := by
      simpa only [Matrix.diagonal_apply_eq] using congrFun (congrFun h i) i
    have hz : g i * (g i - 1) = 0 := by linear_combination hi
    exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp
  classical
  let r := (Finset.univ.filter fun i : Path => g i = 1).card
  refine ⟨r, ?_, ?_⟩
  · rw [hP.trace_eq_sum_eigenvalues]
    change ∑ i, g i = (r : ℂ)
    have he (i : Path) : g i = if g i = 1 then 1 else 0 := by
      rcases hg i with h | h <;> simp [h]
    calc
      _ = ∑ i : Path, (if g i = 1 then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl fun i _ => he i
      _ = _ := by rw [← Finset.sum_filter]; simp [r]
  · intro hr
    have hNo (i : Path) : g i ≠ 1 := by
      intro hi
      have mem : i ∈ Finset.univ.filter (fun j : Path => g j = 1) := by simp [hi]
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, mem⟩)) hr
    apply V.injective
    change V P = V 0
    rw [map_zero, hDiag]
    have he : g = 0 := funext fun i => (hg i).resolve_right (hNo i)
    simp [he]

private theorem comparison_sign_of_flat_matter (ω K : CMatrix Path Path)
    (hω : ω.IsHermitian) (hTr : ω.trace = 1) (hFlat : ω * ω = (1 / 2 : ℂ) • ω)
    (hK : K.IsHermitian) (hComm : Commute K ω) (hSq : K * K * ω = ω) :
    K * ω = ω ∨ K * ω = -ω ∨ (K * ω).trace = 0 := by
  let A := K * ω
  have hAH : A.IsHermitian := by
    show (K * ω)ᴴ = K * ω
    rw [Matrix.conjTranspose_mul, hK.eq, hω.eq, hComm.eq]
  have hL : ω * A = (1 / 2 : ℂ) • A := by
    change ω * (K * ω) = _
    rw [← Matrix.mul_assoc, ← hComm.eq, Matrix.mul_assoc, hFlat, Matrix.mul_smul]
  have hR : A * ω = (1 / 2 : ℂ) • A := by
    change (K * ω) * ω = _
    rw [Matrix.mul_assoc, hFlat, Matrix.mul_smul]
  have hA : A * A = (1 / 2 : ℂ) • ω := by
    calc
      _ = (K * K * ω) * ω := by
        dsimp only [A]
        rw [← Matrix.mul_assoc (K * ω), Matrix.mul_assoc K ω K, ← hComm.eq, ← Matrix.mul_assoc]
      _ = _ := by rw [hSq, hFlat]
  have hPlus : (ω + A) * (ω + A) = ω + A := by
    simp only [Matrix.mul_add, Matrix.add_mul, hFlat, hL, hR, hA]
    module
  have hMinus : (ω - A) * (ω - A) = ω - A := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, hFlat, hL, hR, hA]
    module
  obtain ⟨p, hp, hpz⟩ := hermitian_projector_trace (hω.add hAH) hPlus
  obtain ⟨q, hq, hqz⟩ := hermitian_projector_trace (hω.sub hAH) hMinus
  rw [Matrix.trace_add, hTr] at hp
  rw [Matrix.trace_sub, hTr] at hq
  have hTotal : (p + q : ℕ) = 2 := by
    exact_mod_cast (show (p : ℂ) + (q : ℂ) = 2 by linear_combination -hp - hq)
  by_cases hP : p = 0
  · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_right (hpz hP)))
  by_cases hQ : q = 0
  · exact Or.inl (sub_eq_zero.mp (hqz hQ)).symm
  have hp1 : p = 1 := by omega
  right; right
  rw [hp1, Nat.cast_one] at hp
  exact add_left_cancel (hp.trans (add_zero (1 : ℂ)).symm)

/-- With equal nonzero matter eigenvalues at rank two, strict B2 excludes
a nonuniform reached matter sign. The normalization of the density and
`ω² = ω/2` encode the two equal eigenvalues. -/
theorem ctx_flat_rank_two_comparison_uniform (ctx : QuantumContext B)
    (hFlat : ctx.ω.matrix * ctx.ω.matrix = (1 / 2 : ℂ) • ctx.ω.matrix)
    (K : CMatrix Path Path) (F : Qubit × B → ℂ)
    (hK : K.IsHermitian) (hComm : Commute K ctx.ω.matrix)
    (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj 0 - orderProj 1)) * ctx.T *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal F)
    (hStrict : ¬ IsDiagonalB1 ctx) :
    K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix := by
  rcases comparison_sign_of_flat_matter ctx.ω.matrix K ctx.ω.positive.isHermitian
    ctx.ω.trace_one hFlat hK hComm hSq with hp | hm | hzero
  · exact Or.inl hp
  · exact Or.inr hm
  · exact (hStrict (ctx_zero_comparison_bias_isDiagonalB1 ctx K F hCompare hzero)).elim

/-- A uniform weighted comparison sign forces exactly one visible edge.
The matter density can be mixed and the intermediate letters can mix
the mediator components. -/
theorem ctx_uniform_comparison_one_edge (ctx : QuantumContext Qubit)
    (H : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : CMatrix Path Path) (f : Qubit × Qubit → ℂ)
    (hCompare : ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj 0 - orderProj 1)) * ctx.T *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hEdgeSign : ∀ i j, H i j ≠ 0 → f i = f j)
    (hUniform : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix) :
    ∃ e : Fin 4 ≃ Qubit × Qubit, H (e 0) (e 1) ≠ 0 ∧
      (∀ i j : Fin 4, i ≠ j → (2 ≤ i.val ∨ 2 ≤ j.val) → H (e i) (e j) = 0) :=
  native_one_visible_edge_of_pure_sign ctx H hDiag hNe hKern K f
    hCompare hf hOpp hEdgeSign hUniform

/-- In the physical four-label model, an equally weighted rank-two
matter support has either a diagonal shadow or exactly one visible edge.
The extraction uses the same order layout for the terminal word and
its comparison. -/
theorem quantum_model_flat_rank_two_four_label_shadow (kappa : Comparator)
    (m : Model) (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCard : m.core.mediatorSize = 4)
    (hFlat : m.point.matter.matrix * m.point.matter.matrix = (1 / 2 : ℂ) • m.point.matter.matrix) :
    ∃ (lay : Fin m.core.mediatorSize ≃ Qubit × Qubit) (ctx : QuantumContext Qubit),
      m.core.order = .shared 2 lay ∧ ctx.ω = m.point.matter ∧
      ctx.T = reindexedCircuit m lay m.core.word ∧
      (IsDiagonalB1 ctx ∨
        ∃ (H : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (e : Fin 4 ≃ Qubit × Qubit),
          H.IsHermitian ∧ H (e 0) (e 1) ≠ 0 ∧
          (∀ i j : Fin 4, i ≠ j → (2 ≤ i.val ∨ 2 ≤ j.val) → H (e i) (e j) = 0) ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0)) := by
  obtain ⟨rest, _, lay, ctx, _, hOrd, hMatter, _, _, hT, _⟩ :=
    native_extract_context_with_layout kappa m hB hG hBg
  have hSize := Fintype.card_congr lay
  simp only [Fintype.card_fin, Fintype.card_prod, hCard] at hSize
  have hTwo : rest = 2 := by
    change 4 = 2 * rest at hSize
    omega
  subst rest
  refine ⟨lay, ctx, hOrd, hMatter, hT, ?_⟩
  rcases quantum_shadow_dichotomy ctx with h | ⟨H, hH, hDiag, hNe, hSpan, hKern, _⟩
  · exact Or.inl h
  by_cases hD : IsDiagonalB1 ctx
  · exact Or.inl hD
  have hHMem : H ∈ actualShadowSubspace ctx := by
    rw [hSpan]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton H))
  obtain ⟨f, _, rfl, hf, hOpp, _, _, _, _, hSign, K, hCompare, _, hK, hComm, hSq⟩ :=
    native_reached_comparison_sign kappa m hB hG hBg lay hOrd ctx hMatter hT H hHMem
  have hUniform := ctx_flat_rank_two_comparison_uniform ctx (by rw [hMatter]; exact hFlat)
    K f hK hComm hSq hCompare hD
  obtain ⟨e, hEdge, hIso⟩ := ctx_uniform_comparison_one_edge ctx H hDiag hNe hKern K f
    hCompare hf hOpp (by simpa only [Matrix.diagonal_apply_eq] using hSign) hUniform
  exact Or.inr ⟨H, e, hH, hEdge, hIso, hKern⟩


section ControlledRouter

private abbrev Labels := Qubit × Qubit

private theorem native_same_order_unit_in_kernel (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Labels) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (i j : Labels) (hij : i ≠ j) (hOrd : i.1 = j.1) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i) := by
  by_cases hB1 : IsDiagonalB1 ctx
  · exact hB1 _ _ hij.symm
  have hParity := native_reached_parity_commutation kappa m hB hG hBg e hOrder ctx hω hT hB1
  rcases quantum_shadow_dichotomy ctx with h | ⟨H, _, hDiag, _, _, hKern, _⟩
  · exact (hB1 h).elim
  have hz : H i j = 0 := by
    by_contra he
    exact (ctx_four_label_edges_cross_both_coordinates ctx H hDiag hKern hParity i j he).1 hOrd
  exact (hKern _).mpr ⟨unit_diag_zero hij.symm, by rw [trace_mul_unit, hz]⟩

/-- Population of the indicated site-A control state after the temporal
power in one input order. -/
def siteAOrderWeight (ctx : QuantumContext Qubit) (n : ℕ) (c a : Qubit) : ℂ :=
  ∑ b : Qubit, (L ctx c ^ n * ctx.ω.matrix * (L ctx c ^ n)ᴴ) (a,b) (a,b)

private theorem orderWeight_sum (ctx : QuantumContext Qubit) (n : ℕ) (c : Qubit) :
    siteAOrderWeight ctx n c 0 + siteAOrderWeight ctx n c 1 = 1 := by
  have hu : (L ctx c ^ n)ᴴ * L ctx c ^ n = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (L ctx c),
        ih, Matrix.one_mul, (branch_unitary ctx c).1]
  have ht : (L ctx c ^ n * ctx.ω.matrix * (L ctx c ^ n)ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul, ctx.ω.trace_one]
  simpa only [siteAOrderWeight, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two] using ht

private theorem inverse_router_overlap (ctx : QuantumContext Qubit)
    (V : CMatrix (Whole Labels) (Whole Labels)) (hVmem : V ∈ ctx.G)
    (U : Qubit → CMatrix Labels Labels)
    (hV : ∀ (p q : Path) (i j : Labels),
      V (p,i) (q,j) = if p = q then U p.1 i j else 0)
    (n : ℕ) (k i j : Labels) (hOrd : i.1 = j.1)
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i)) :
    ∑ a : Qubit, siteAOrderWeight ctx n i.1 a * U a i k * star (U a j k) = 0 := by
  let ω' := L ctx i.1 ^ n * ctx.ω.matrix * (L ctx i.1 ^ n)ᴴ
  have hTwist : temporalInput ctx n (matUnit j i) = ω' ⊗ₖ matUnit j i := by
    ext ⟨p,x⟩ ⟨q,y⟩
    by_cases hx : x = j <;> by_cases hy : y = i <;>
      simp [temporalInput, ω', matUnit, Matrix.kroneckerMap_apply, hx, hy, hOrd]
  have hVadj (p q : Path) (x y : Labels) :
      Vᴴ (p,x) (q,y) = if p = q then (U p.1)ᴴ x y else 0 := by
    by_cases hp : p = q
    · subst q
      simp [Matrix.conjTranspose_apply, hV]
    · simp [Matrix.conjTranspose_apply, hV, hp, Ne.symm hp]
  have hp := (ctx_temporal_input_annihilation ctx n Vᴴ (ctx.hG_adj V hVmem) _ hX).2 k
  rw [hTwist] at hp
  rw [← compressedEffect_trace_eq_diag_sum ω' Vᴴ k (matUnit j i)] at hp
  rw [trace_mul_unit,
    controlled_population_formula ω' Vᴴ (fun a => (U a)ᴴ) hVadj] at hp
  simpa only [siteAOrderWeight, controlWeight,
    ω', Matrix.conjTranspose_apply, star_star] using hp

/-- A four-label terminal word whose populations are those of an admitted
site-A controlled router has diagonal shadow under the following inverse
test. Each control branch sends a column to one output order. Whenever
both arms can contribute to an off-diagonal inverse overlap, an admitted
temporal power must change the first control weight in that order.

In particular, the extra weight test is vacuous for a single mixing arm
and for arms that route each column to opposite orders. -/
theorem native_reached_controlled_router_isDiagonalB1
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Qubit) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (V : CMatrix (Whole (Qubit × Qubit)) (Whole (Qubit × Qubit))) (hVmem : V ∈ ctx.G)
    (hPop : ∀ k, compressedEffect ctx.ω.matrix ctx.T k = compressedEffect ctx.ω.matrix V k)
    (U : Qubit → CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hV : ∀ (p q : Path) (i j : Qubit × Qubit),
      V (p,i) (q,j) = if p = q then U p.1 i j else 0)
    (hU : ∀ a, (U a)ᴴ * U a = 1)
    (hRoute : ∀ a k (i j : Qubit × Qubit), U a i k ≠ 0 → U a j k ≠ 0 → i.1 = j.1)
    (hSeparate : ∀ k (i j : Qubit × Qubit), i ≠ j → i.1 = j.1 →
      U 0 i k * star (U 0 j k) ≠ 0 → U 1 i k * star (U 1 j k) ≠ 0 →
      ∃ n, siteAOrderWeight ctx n i.1 0 ≠ siteAOrderWeight ctx 0 i.1 0) :
    IsDiagonalB1 ctx := by
  have hKer := native_same_order_unit_in_kernel kappa m hB hG hBg e hOrder ctx hω hT
  let w (a : Qubit) := ∑ b : Qubit, ctx.ω.matrix (a,b) (a,b)
  have hw (c a : Qubit) : siteAOrderWeight ctx 0 c a = w a := by
    simp [siteAOrderWeight, w]
  have hCol (a : Qubit) (ha : w a ≠ 0) (k i j : Labels) (hij : i ≠ j) :
      U a i k * star (U a j k) = 0 := by
    by_contra h
    have hOrd := hRoute a k i j (mul_ne_zero_iff.mp h).1
      (star_ne_zero.mp (mul_ne_zero_iff.mp h).2)
    let x (b : Qubit) := U b i k * star (U b j k)
    have hn : x a ≠ 0 := h
    have hEq (n : ℕ) : siteAOrderWeight ctx n i.1 0 * x 0 + siteAOrderWeight ctx n i.1 1 * x 1 = 0 := by
      simpa only [x, Fin.sum_univ_two, Matrix.mul_assoc, mul_assoc] using
        inverse_router_overlap ctx V hVmem U hV n k i j hOrd (hKer i j hij hOrd)
    have hInit := hEq 0
    simp only [hw] at hInit
    have hBoth : x 0 ≠ 0 ∧ x 1 ≠ 0 := by
      fin_cases a
      · refine ⟨hn, ?_⟩
        intro he
        rw [he, mul_zero, add_zero] at hInit
        exact (mul_ne_zero ha hn) hInit
      · refine ⟨?_, hn⟩
        intro he
        rw [he, mul_zero, zero_add] at hInit
        exact (mul_ne_zero ha hn) hInit
    obtain ⟨n, hChanged⟩ := hSeparate k i j hij hOrd hBoth.1 hBoth.2
    let q := siteAOrderWeight ctx n i.1
    have hq : q 0 + q 1 = 1 := orderWeight_sum ctx n i.1
    have hw' : w 0 + w 1 = 1 := by simpa only [hw] using orderWeight_sum ctx 0 i.1
    have heq : q 0 * x 0 + q 1 * x 1 = 0 := hEq n
    have hd : (q 0 - w 0) * (x 0 - x 1) = 0 := by
      linear_combination heq - hInit - x 1 * hq + x 1 * hw'
    have hxx : x 0 = x 1 := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left
      (sub_ne_zero.mpr (by simpa only [hw] using hChanged)))
    apply hBoth.1
    linear_combination hInit - x 0 * hw' + w 1 * hxx
  apply (isDiagonalB1_iff_effects_diag ctx).mpr
  intro k i j hij
  rw [hPop, controlled_population_formula _ _ _ hV]
  apply Finset.sum_eq_zero
  intro a _
  change w a * star (U a k i) * U a k j = 0
  by_cases ha : w a = 0
  · simp [ha]
  by_contra hn
  have hi : U a k i ≠ 0 := star_ne_zero.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
  have hz (l : Labels) (hl : l ≠ k) : U a l i = 0 :=
    (mul_eq_zero.mp (hCol a ha i l k hl)).resolve_right (star_ne_zero.mpr hi)
  have hu := congrFun (congrFun (hU a) i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hij] at hu
  rw [Finset.sum_eq_single k] at hu
  · exact hn (by rw [mul_assoc, hu, mul_zero])
  · intro l _ hl
    simp [hz l hl]
  · simp

end ControlledRouter


private def swapBus (x : Whole (Qubit × Qubit)) : Whole (Qubit × Qubit) :=
  ((x.1.1, x.2.2), (x.2.1, x.1.2))

/-- The site-B letter that exchanges site B with the bus qubit and
leaves the physical order qubit unchanged. -/
def siteBBusSwap : CMatrix (Whole (Qubit × Qubit)) (Whole (Qubit × Qubit)) :=
  localLiftB (Matrix.of fun i j : Qubit × (Qubit × Qubit) =>
    if i = (j.2.2, (j.2.1, j.1)) then 1 else 0)

private theorem siteBBusSwap_entry (x y : Whole (Qubit × Qubit)) :
    siteBBusSwap x y = if y = swapBus x then 1 else 0 := by
  rcases x with ⟨⟨a, b⟩, c, d⟩
  rcases y with ⟨⟨a', b'⟩, c', d'⟩
  simp only [siteBBusSwap, localLiftB_apply, Matrix.of_apply, swapBus, Prod.mk.injEq]
  split_ifs <;> simp_all [eq_comm, and_comm, and_left_comm]

private theorem swap_bus_conjugation
    (A : CMatrix (Whole (Qubit × Qubit)) (Whole (Qubit × Qubit))) (x y : Whole (Qubit × Qubit)) :
    (siteBBusSwap * A * siteBBusSwapᴴ) x y = A (swapBus x) (swapBus y) := by
  have hL (i j : Whole (Qubit × Qubit)) :
      (siteBBusSwap * A) i j = A (swapBus i) j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (swapBus i)]
    · simp [siteBBusSwap_entry]
    · intro k _ hk
      simp [siteBBusSwap_entry, hk]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapBus y)]
  · simp [hL, Matrix.conjTranspose_apply, siteBBusSwap_entry]
  · intro k _ hk
    simp [Matrix.conjTranspose_apply, siteBBusSwap_entry, hk]
  · simp

/-- A literal four-label context cannot admit the site-B bus swap.
The swap transfers a same-order bus coherence into the matter readout
with coefficient equal to the unit trace of the input matter. -/
theorem native_reached_siteB_bus_swap_not_mem (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Qubit) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word) :
    siteBBusSwap ∉ ctx.G := by
  intro hSwap
  let X : CMatrix (Qubit × Qubit) (Qubit × Qubit) := matUnit (0, 0) (0, 1)
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X :=
    native_same_order_unit_in_kernel kappa m hB hG hBg e hOrder ctx hω hT (0,1) (0,0)
      (by decide) rfl
  have h := (ctx.hAnn _ hSwap X hX).1
  have hSum (a : Qubit) :
      (partialTraceRight (siteBBusSwap * (ctx.ω.matrix ⊗ₖ X) * siteBBusSwapᴴ)) (a,0) (a,1) =
        ∑ b : Qubit, ctx.ω.matrix (a,b) (a,b) := by
    simp only [partialTraceRight, swap_bus_conjugation, Fintype.sum_prod_type, swapBus,
      Matrix.kroneckerMap_apply, Fin.sum_univ_two]
    simp [X, matUnit]
  have hZero (a : Qubit) : ∑ b : Qubit, ctx.ω.matrix (a,b) (a,b) = 0 := by
    rw [← hSum, h, Matrix.zero_apply]
  have ht := ctx.ω.trace_one
  rw [Matrix.trace, Fintype.sum_prod_type] at ht
  simp only [Matrix.diag_apply, hZero, Finset.sum_const_zero] at ht
  exact zero_ne_one ht


section SpectatorSplitting

open private partialTraceRight_localLiftA_kron_prod
  from SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion

/-- A single-site matter readout, linear in the mediator probe. -/
def localLetterReadout {M : Type*} [Fintype M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (A : CMatrix Qubit Qubit) :
    CMatrix M M →ₗ[ℂ] CMatrix Qubit Qubit where
  toFun X := partialTraceRight (g * (A ⊗ₖ X) * gᴴ)
  map_add' X Y := by
    simp only [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
    ext a b
    simp [partialTraceRight, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
    ext a b
    simp [partialTraceRight, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem partialTrace_linear_sum {I N : Type*} [Fintype I] [Fintype N]
    (Y : I → CMatrix (Path × N) (Path × N)) :
    partialTraceRight (∑ r, Y r) = ∑ r, partialTraceRight (Y r) :=
  map_sum (partialTraceRightLinear N) _ _

private theorem spectator_summands_zero {I : Type*} [Fintype I]
    (A S : I → CMatrix Qubit Qubit) (hS : LinearIndependent ℂ S)
    (h : (∑ r, A r ⊗ₖ S r : CMatrix Path Path) = 0) :
    ∀ r, A r = 0 := by
  intro r
  ext a b
  have he : ∑ i, A i a b • S i = 0 := by
    ext c d
    have hh := congrFun (congrFun h (a,c)) (b,d)
    simpa only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply] using hh
  simpa only [Matrix.zero_apply] using Fintype.linearIndependent_iff.mp hS _ he r

private theorem localLiftA_sum_terms {I M : Type*} [Fintype I] [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (A S : I → CMatrix Qubit Qubit)
    (X : I → CMatrix M M) :
    partialTraceRight
      (localLiftA g * (∑ r, (A r ⊗ₖ S r) ⊗ₖ X r) * (localLiftA g)ᴴ) =
      ∑ r, localLetterReadout g (A r) (X r) ⊗ₖ S r := by
  rw [Matrix.mul_sum, Matrix.sum_mul, partialTrace_linear_sum]
  exact Finset.sum_congr rfl fun r _ =>
    partialTraceRight_localLiftA_kron_prod g (A r) (S r) (X r)

private theorem localLiftA_sum_readout {I M : Type*} [Fintype I] [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (A S : I → CMatrix Qubit Qubit)
    (X : CMatrix M M) :
    partialTraceRight
      (localLiftA g * ((∑ r, A r ⊗ₖ S r : CMatrix Path Path) ⊗ₖ X) * (localLiftA g)ᴴ) =
      ∑ r, localLetterReadout g (A r) X ⊗ₖ S r := by
  have hk :
      ((∑ r, A r ⊗ₖ S r : CMatrix Path Path) ⊗ₖ X) =
        ∑ r, (A r ⊗ₖ S r) ⊗ₖ X := by
    ext i j
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [hk]
  exact localLiftA_sum_terms g A S (fun _ => X)

private theorem shadowKernel_swap (ctx : QuantumContext B)
    (X : CMatrix (M B) (M B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X := by
  refine ⟨fun j => ?_, hX.2⟩
  rw [compressedEffect_trace_eq_diag_sum]
  have he :
      ctx.swap.T * (ctx.swap.ω.matrix ⊗ₖ X) * ctx.swap.Tᴴ =
      swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) := by
    rw [swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose]
    rfl
  rw [he]
  exact (Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
    (fun q => (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) (q,j) (q,j))).trans
      ((compressedEffect_trace_eq_diag_sum _ _ _ _).symm.trans (hX.1 j))

/-- Split each active-site matter summand against independent spectator
matrices. This applies to every admitted site-A letter and its adjoint.
Weights may be included in the active factors. -/
theorem ctx_localLiftA_spectator_split (ctx : QuantumContext B)
    {I : Type*} [Fintype I] (A S : I → CMatrix Qubit Qubit)
    (hω : ctx.ω.matrix = ∑ r, A r ⊗ₖ S r) (hS : LinearIndependent ℂ S)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    ∀ r, localLetterReadout g (A r) X = 0 ∧ localLetterReadout gᴴ (A r) X = 0 := by
  have split (u : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hu : localLiftA u ∈ ctx.G) :
      ∀ r, localLetterReadout u (A r) X = 0 := by
    have h := (ctx.hAnn (localLiftA u) hu X hX).1
    rw [hω, localLiftA_sum_readout] at h
    exact spectator_summands_zero _ S hS h
  have hadj : localLiftA gᴴ ∈ ctx.G := by
    rw [← localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  exact fun r => ⟨split g hg r, split gᴴ hadj r⟩

/-- Site-B spectator splitting with the original shadow kernel. -/
theorem ctx_localLiftB_spectator_split (ctx : QuantumContext B)
    {I : Type*} [Fintype I] (A S : I → CMatrix Qubit Qubit)
    (hω : ctx.ω.matrix = ∑ r, S r ⊗ₖ A r) (hS : LinearIndependent ℂ S)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    ∀ r, localLetterReadout g (A r) X = 0 ∧ localLetterReadout gᴴ (A r) X = 0 := by
  apply ctx_localLiftA_spectator_split ctx.swap A S _ hS g _ X (shadowKernel_swap ctx X hX)
  · change swapPathMatrix ctx.ω.matrix = _
    rw [hω]
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [swapPathMatrix, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_comm]
  · change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [localLiftA_swap]

/-- Product matter gives separate local inputs to the two sites. In the
Type-I case this yields the full-rank input at the mixed site. -/
theorem ctx_product_matter_local_letters (ctx : QuantumContext B)
    (A S : CMatrix Qubit Qubit) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (localLiftA g ∈ ctx.G → localLetterReadout g A X = 0 ∧ localLetterReadout gᴴ A X = 0) ∧
    (localLiftB g ∈ ctx.G → localLetterReadout g S X = 0 ∧ localLetterReadout gᴴ S X = 0) := by
  have hA : A ≠ 0 := by
    intro hz
    have ht := ctx.ω.trace_one
    rw [hω, hz, Matrix.zero_kronecker, Matrix.trace_zero] at ht
    exact zero_ne_one ht
  have hS : S ≠ 0 := by
    intro hz
    have ht := ctx.ω.trace_one
    rw [hω, hz, Matrix.kronecker_zero, Matrix.trace_zero] at ht
    exact zero_ne_one ht
  have li (P : CMatrix Qubit Qubit) (hP : P ≠ 0) :
      LinearIndependent ℂ (fun _ : Unit => P) := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    simpa [hP] using hf
  exact ⟨fun hg => ctx_localLiftA_spectator_split ctx (fun _ : Unit => A)
      (fun _ => S) (by simpa using hω) (li S hS) g hg X hX (),
    fun hg => ctx_localLiftB_spectator_split ctx (fun _ : Unit => S)
      (fun _ => A) (by simpa using hω) (li A hA) g hg X hX ()⟩

end SpectatorSplitting


section GeneratorEquations

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [Nonempty B] in
private theorem matrix_unit_expansion (X : CMatrix (M B) (M B)) :
    X = ∑ i, ∑ j, X i j • matUnit i j := by
  classical
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

omit [DecidableEq B] [Nonempty B] in
private theorem trace_matrix_entries (H X : CMatrix (M B) (M B)) :
    (H * X).trace = ∑ i, ∑ j, X i j * H j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mul_comm]
  exact Finset.sum_comm

/-- Complete finite coefficient test for a linear readout at strict B2.
A single coefficient determines its action on all off-diagonal units.
Taking the readout at a gate and at its adjoint gives the signed one-letter
test, for the matter map and for every population coordinate. -/
theorem shadow_kernel_linear_readout_iff (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {a b : Qubit × B} (hab : a ≠ b) (hEdge : H b a ≠ 0)
    (P : CMatrix (Qubit × B) (Qubit × B) →ₗ[ℂ] V) :
    (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X → P X = 0) ↔
      ∃ Y : V, ∀ i j, i ≠ j → P (matUnit i j) = H j i • Y := by
  constructor
  · intro h
    refine ⟨(H b a)⁻¹ • P (matUnit a b), fun i j hij => ?_⟩
    let X := H b a • matUnit i j - H j i • matUnit a b
    have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      refine (hKern X).mpr ⟨fun k => ?_, ?_⟩
      · simp [X, unit_diag_zero hij k, unit_diag_zero hab k]
      · simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          trace_mul_unit, smul_eq_mul]
        ring
    have he := h X hX
    simp only [X, map_sub, map_smul, sub_eq_zero] at he
    calc
      _ = (H b a)⁻¹ • (H b a • P (matUnit i j)) := by
        rw [smul_smul, inv_mul_cancel₀ hEdge, one_smul]
      _ = _ := by rw [he, smul_comm]
  · rintro ⟨Y, hY⟩ X hX
    obtain ⟨hd, ht⟩ := (hKern X).mp hX
    have hTerm (i j : M B) : X i j • P (matUnit i j) = (X i j * H j i) • Y := by
      by_cases he : i = j
      · subst j
        rw [hd, zero_smul, zero_mul, zero_smul]
      · rw [hY _ _ he, smul_smul]
    calc
      P X = ∑ i, ∑ j, X i j • P (matUnit i j) := by
        conv_lhs => rw [matrix_unit_expansion X]
        simp only [map_sum, map_smul]
      _ = (H * X).trace • Y := by
        simp only [hTerm, trace_matrix_entries, Finset.sum_smul]
      _ = 0 := by rw [ht, zero_smul]

end GeneratorEquations


section TemporalSpectators

private theorem rank_one_family_independent {I : Type*} [Fintype I]
    (u v : I → Qubit → ℂ) (hu : LinearIndependent ℂ u) (hv : ∀ i, v i ≠ 0) :
    LinearIndependent ℂ (fun i => Matrix.vecMulVec (u i) (v i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (hv i)
  have hh : ∑ r, (a r * v r j) • u r = 0 := by
    funext p
    have h := congrFun (congrFun ha p) j
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Matrix.zero_apply,
      mul_left_comm, mul_comm, mul_assoc] using h
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hu _ hh i)).resolve_right hj

private theorem letter_readout_smul {N : Type*} [Fintype N]
    (g : CMatrix (Qubit × N) (Qubit × N)) (A : CMatrix Qubit Qubit)
    (z : ℂ) (X : CMatrix N N) :
    localLetterReadout g (z • A) X = z • localLetterReadout g A X := by
  change partialTraceRight (g * ((z • A) ⊗ₖ X) * gᴴ) = _
  simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp [localLetterReadout, partialTraceRight, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Type-II splitting on each original product ket at both sites. The two
local ray families are independent and each preparation weight is nonzero. -/
theorem ctx_typeII_local_letters (ctx : QuantumContext B)
    (u v : Qubit → Qubit → ℂ) (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v)
    (p : Qubit → ℂ) (hp : ∀ i, p i ≠ 0)
    (hω : ctx.ω.matrix = ∑ r, p r • (Matrix.vecMulVec (u r) (star (u r)) ⊗ₖ
      Matrix.vecMulVec (v r) (star (v r))))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (localLiftA g ∈ ctx.G → ∀ r, localLetterReadout g (Matrix.vecMulVec (u r) (star (u r))) X = 0 ∧
      localLetterReadout gᴴ (Matrix.vecMulVec (u r) (star (u r))) X = 0) ∧
    (localLiftB g ∈ ctx.G → ∀ r, localLetterReadout g (Matrix.vecMulVec (v r) (star (v r))) X = 0 ∧
      localLetterReadout gᴴ (Matrix.vecMulVec (v r) (star (v r))) X = 0) := by
  let U (r : Qubit) := Matrix.vecMulVec (u r) (star (u r))
  let V (r : Qubit) := Matrix.vecMulVec (v r) (star (v r))
  have hU : LinearIndependent ℂ U := rank_one_family_independent u _ hu
    (fun i => star_ne_zero.mpr (hu.ne_zero i))
  have hV : LinearIndependent ℂ V := rank_one_family_independent v _ hv
    (fun i => star_ne_zero.mpr (hv.ne_zero i))
  constructor
  · intro hg r
    have hh := ctx_localLiftA_spectator_split ctx (fun i => p i • U i) V
      (by simpa only [Matrix.smul_kronecker] using hω) hV g hg X hX r
    simp only [letter_readout_smul, smul_eq_zero, hp r, false_or] at hh
    exact hh
  · intro hg r
    have hh := ctx_localLiftB_spectator_split ctx (fun i => p i • V i) U
      (by simpa only [Matrix.kronecker_smul] using hω) hU g hg X hX r
    simp only [letter_readout_smul, smul_eq_zero, hp r, false_or] at hh
    exact hh

private theorem temporalInput_one_block (ctx : QuantumContext B) (n : ℕ)
    (X : CMatrix (M B) (M B)) (c d : Qubit)
    (hXd : ∀ i j, X i j ≠ 0 → i.1 = c ∧ j.1 = d) :
    temporalInput ctx n X = (L ctx c ^ n * ctx.ω.matrix * (L ctx d ^ n)ᴴ) ⊗ₖ X := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hz : X i j = 0
  · simp [temporalInput, Matrix.kroneckerMap_apply, hz]
  · obtain ⟨hi, hj⟩ := hXd i j hz
    simp only [temporalInput, Matrix.of_apply, Matrix.kroneckerMap_apply, hi, hj, L]
    ring

private theorem tensor_power (A S : CMatrix Qubit Qubit) (n : ℕ) :
    (A ⊗ₖ S) ^ n = (A ^ n) ⊗ₖ (S ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, ih, Matrix.mul_kronecker_mul]

private theorem paired_power_cancellation (A : CMatrix Qubit Qubit)
    (hA : Aᴴ * A = 1) (n : ℕ) : (A ^ n)ᴴ * A ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (A ^ n)ᴴ (A ^ n), ih, Matrix.one_mul, hA]

private theorem twist_spectators_independent {I : Type*} [Fintype I]
    (S : I → CMatrix Qubit Qubit) (hS : LinearIndependent ℂ S)
    (U V : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    LinearIndependent ℂ (fun r => U * S r * Vᴴ) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  apply Fintype.linearIndependent_iff.mp hS a
  have h := congrArg (fun Z => Uᴴ * Z * V) ha
  dsimp only at h
  rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_sum, Matrix.sum_mul] at h
  convert h using 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  symm
  calc
    Uᴴ * (U * S r * Vᴴ) * V = (Uᴴ * U) * S r * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
    _ = S r := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]

/-- On a probe supported in a single ordered input block, right temporal
powers preserve independence of the spectator factors. Both the local
letter and its adjoint admit this split. -/
theorem ctx_localLiftA_temporal_spectator_block (ctx : QuantumContext B)
    {I : Type*} [Fintype I] (A S : I → CMatrix Qubit Qubit)
    (hω : ctx.ω.matrix = ∑ r, A r ⊗ₖ S r) (hS : LinearIndependent ℂ S)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (n : ℕ) (c d : Qubit)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hXd : ∀ i j, X i j ≠ 0 → i.1 = c ∧ j.1 = d) :
    ∀ r, localLetterReadout g (ctx.LA c ^ n * A r * (ctx.LA d ^ n)ᴴ) X = 0 ∧
      localLetterReadout gᴴ (ctx.LA c ^ n * A r * (ctx.LA d ^ n)ᴴ) X = 0 := by
  let U r := ctx.LA c ^ n * A r * (ctx.LA d ^ n)ᴴ
  let V r := ctx.LB c ^ n * S r * (ctx.LB d ^ n)ᴴ
  have hV : LinearIndependent ℂ V := twist_spectators_independent S hS _ _
    (paired_power_cancellation _ (ctx.hLB_unit c).1 n)
    (paired_power_cancellation _ (ctx.hLB_unit d).1 n)
  have hTwist :
      temporalInput ctx n X = (∑ r, U r ⊗ₖ V r : CMatrix Path Path) ⊗ₖ X := by
    rw [temporalInput_one_block ctx n X c d hXd]
    congr 1
    simp only [hω, L, tensor_power, Matrix.conjTranspose_kronecker, Matrix.mul_sum,
      Matrix.sum_mul, ← Matrix.mul_kronecker_mul, U, V]
  have split (w : CMatrix (Qubit × M B) (Qubit × M B)) (hw : localLiftA w ∈ ctx.G) :
      ∀ r, localLetterReadout w (U r) X = 0 := by
    have h := (ctx_temporal_input_annihilation ctx n _ hw X hX).1
    rw [hTwist, localLiftA_sum_readout] at h
    exact spectator_summands_zero _ V hV h
  have hadj : localLiftA gᴴ ∈ ctx.G := by
    rw [← localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  exact fun r => ⟨split g hg r, split gᴴ hadj r⟩

/-- The corresponding ordered-block temporal splitting for site B. -/
theorem ctx_localLiftB_temporal_spectator_block (ctx : QuantumContext B)
    {I : Type*} [Fintype I] (A S : I → CMatrix Qubit Qubit)
    (hω : ctx.ω.matrix = ∑ r, S r ⊗ₖ A r) (hS : LinearIndependent ℂ S)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (n : ℕ) (c d : Qubit)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hXd : ∀ i j, X i j ≠ 0 → i.1 = c ∧ j.1 = d) :
    ∀ r, localLetterReadout g (ctx.LB c ^ n * A r * (ctx.LB d ^ n)ᴴ) X = 0 ∧
      localLetterReadout gᴴ (ctx.LB c ^ n * A r * (ctx.LB d ^ n)ᴴ) X = 0 := by
  apply ctx_localLiftA_temporal_spectator_block ctx.swap A S _ hS g _ n c d X
    (shadowKernel_swap ctx X hX) hXd
  · change swapPathMatrix ctx.ω.matrix = _
    rw [hω]
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [swapPathMatrix, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_comm]
  · change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [localLiftA_swap]

end TemporalSpectators


section LabelPermutingWords

open HeadlineShadowGQuantumB2R12PairsD2 (IsComponentMonomial localCircuit_componentMonomial)
open private effect_zero_of_output_column_zero
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs

/-- Matter-independent permutations of individual mediator labels compose
at any depth and force a diagonal terminal shadow. Letters may move labels
between different input shadow components. -/
theorem ctx_label_permuting_word_isDiagonalB1 (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (hT : localCircuit word = ctx.T)
    (hLetter : ∀ l ∈ word, IsComponentMonomial (id : (Qubit × B) → Qubit × B) l.toMatrix) :
    IsDiagonalB1 ctx := by
  obtain ⟨π, hπ⟩ := localCircuit_componentMonomial id word hLetter
  rw [hT] at hπ
  have hzero (k j : M B) (hk : k ≠ π j) (p q : Path) :
      (ctx.T * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (M B) (M B)))) (p,k) (q,j) = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    rintro ⟨r,l⟩ _
    by_cases hl : l = j
    · subst l
      rw [hπ p r k j hk, zero_mul]
    · simp [Matrix.kroneckerMap_apply, hl]
  apply (isDiagonalB1_iff_effects_diag ctx).mpr
  intro k i j hij
  by_cases hk : k = π j
  · have hi : k ≠ π i := fun he => hij (π.injective (he.symm.trans hk))
    have hh := effect_zero_of_output_column_zero ctx.ω.matrix ctx.T k j i (hzero k i hi)
    have hHerm := compressedEffect_isHermitian ctx.ω.matrix ctx.ω.positive.isHermitian ctx.T k
    have hEntry := congrFun (congrFun hHerm.eq i) j
    rw [Matrix.conjTranspose_apply, hh, star_zero] at hEntry
    exact hEntry.symm
  · exact effect_zero_of_output_column_zero ctx.ω.matrix ctx.T k i j (hzero k j hk)

end LabelPermutingWords


section SliceRows

open scoped InnerProductSpace
open private row basisColumn basisColumn_ne_zero basisColumn_not_smul
  pure_matUnit_conjugation rank_pos_of_nonzero_rows pair_row_rank kron_sub_right
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs

/-- The mediator row space of one output column on a matter ket. -/
def sliceMediatorRows (ψ : Path → ℂ) (W : CMatrix (Whole (Qubit × Qubit)) (Whole (Qubit × Qubit)))
    (i : Qubit × Qubit) : Submodule ℂ (EuclideanSpace ℂ (Qubit × Qubit)) :=
  Submodule.span ℂ (Set.range (row (basisColumn ψ W i)))

/-- The exact four-label row-space budget for a single pure matter slice
annihilating the original kernel. The two sectors are orthogonal. A
visible second pair consumes two dimensions, and two isolated labels
consume one each. -/
theorem ctx_pure_slice_row_dimensions (ctx : QuantumContext Qubit)
    (H : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (e : Fin 4 ≃ Qubit × Qubit) (hEdge : H (e 0) (e 1) ≠ 0)
    (hCross : ∀ i j : Fin 4, i.val < 2 → 2 ≤ j.val → H (e i) (e j) = 0)
    (ψ : Path → ℂ) (hψ : ψ ≠ 0)
    (W : CMatrix (Whole (Qubit × Qubit)) (Whole (Qubit × Qubit))) (hW : W ∈ ctx.G)
    (hSlice : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      partialTraceRight (W * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ X) * Wᴴ) = 0) :
    let R := fun i : Fin 4 => sliceMediatorRows ψ W (e i)
    (R 0 ⊔ R 1) ⟂ (R 2 ⊔ R 3) ∧ Module.finrank ℂ ↥(R 0 ⊔ R 1) = 2 ∧
      ((H (e 2) (e 3) ≠ 0 ∧ Module.finrank ℂ ↥(R 2 ⊔ R 3) = 2) ∨
        (H (e 2) (e 3) = 0 ∧ R 2 ⟂ R 3 ∧ Module.finrank ℂ (R 2) = 1 ∧ Module.finrank ℂ (R 3) = 1)) := by
  intro R
  let φ (i : Fin 4) := basisColumn ψ W (e i)
  have hu := (ctx.hG_unit W hW).1
  have hRow (i : Fin 4) (a : Path) : row (φ i) a ∈ R i := Submodule.subset_span ⟨a, rfl⟩
  have hd (i : Fin 4) : 0 < Module.finrank ℂ (R i) :=
    rank_pos_of_nonzero_rows _ _ (basisColumn_ne_zero ψ hψ W hu (e i)) (hRow i)
  have hOrth (i j : Fin 4) (hij : i ≠ j) (hz : H (e i) (e j) = 0) : R i ⟂ R j := by
    have hk := (hKern _).mpr ⟨unit_diag_zero (e.injective.ne hij.symm),
      by rw [trace_mul_unit, hz]⟩
    have h := hSlice (matUnit (e j) (e i)) hk
    apply Submodule.isOrtho_span.mpr
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    have h' := congrFun (congrFun h q) p
    simpa only [pure_matUnit_conjugation _ ψ rfl, partialTraceRight,
      Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, row, WithLp.ofLp_toLp,
      mul_comm] using h'
  have hPair (i j : Fin 4) (hij : i ≠ j) (he : H (e i) (e j) ≠ 0) :
      2 ≤ Module.finrank ℂ ↥(R i ⊔ R j) := by
    apply pair_row_rank (R i ⊔ R j) (φ i) (φ j)
      (basisColumn_ne_zero ψ hψ W hu _)
      (fun p => (le_sup_left : R i ≤ R i ⊔ R j) (hRow i p))
      (fun p => (le_sup_right : R j ≤ R i ⊔ R j) (hRow j p))
      (basisColumn_not_smul ψ hψ W hu _ _ (e.injective.ne hij)) _ (H (e j) (e i)) he
    let X := H (e i) (e j) • matUnit (e i) (e j) - H (e j) (e i) • matUnit (e j) (e i)
    have hk : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      refine (hKern X).mpr ⟨fun k => ?_, ?_⟩
      · simp [X, unit_diag_zero (e.injective.ne hij) k, unit_diag_zero (e.injective.ne hij.symm) k]
      · simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          trace_mul_unit, smul_eq_mul]
        ring
    intro p q
    have h := congrFun (congrFun (hSlice X hk) p) q
    simpa only [X, kron_sub_right, Matrix.kronecker_smul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, pure_matUnit_conjugation _ ψ rfl, partialTraceRight,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Matrix.zero_apply, sub_eq_zero, φ] using h
  have hSep : (R 0 ⊔ R 1) ⟂ (R 2 ⊔ R 3) := by
    dsimp only [R, sliceMediatorRows]
    rw [← Submodule.span_union, ← Submodule.span_union, Submodule.isOrtho_span]
    rintro x (hx | hx) y (hy | hy)
    · exact (hOrth 0 2 (by decide) (hCross 0 2 (by decide) (by decide))).inner_eq
        (Submodule.subset_span hx) (Submodule.subset_span hy)
    · exact (hOrth 0 3 (by decide) (hCross 0 3 (by decide) (by decide))).inner_eq
        (Submodule.subset_span hx) (Submodule.subset_span hy)
    · exact (hOrth 1 2 (by decide) (hCross 1 2 (by decide) (by decide))).inner_eq
        (Submodule.subset_span hx) (Submodule.subset_span hy)
    · exact (hOrth 1 3 (by decide) (hCross 1 3 (by decide) (by decide))).inner_eq
        (Submodule.subset_span hx) (Submodule.subset_span hy)
  have hsum := Submodule.finrank_add_finrank_le_of_disjoint hSep.disjoint
  rw [(WithLp.linearEquiv 2 ℂ ((Qubit × Qubit) → ℂ)).finrank_eq, Module.finrank_pi,
    show Fintype.card (Qubit × Qubit) = 4 from rfl] at hsum
  have h01 := hPair 0 1 (by decide) hEdge
  change (R 0 ⊔ R 1) ⟂ (R 2 ⊔ R 3) ∧ _
  by_cases h23 : H (e 2) (e 3) = 0
  · have ho := hOrth 2 3 (by decide) h23
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (R 2) (R 3)
    rw [ho.disjoint.eq_bot, finrank_bot, add_zero] at hs
    have h2 := hd 2
    have h3 := hd 3
    exact ⟨hSep, by omega, Or.inr ⟨h23, ho, by omega, by omega⟩⟩
  · have h := hPair 2 3 (by decide) h23
    exact ⟨hSep, by omega, Or.inl ⟨h23, by omega⟩⟩

end SliceRows


section PureSpectatorTemporal

/-- Keep just one ordered block of a mediator probe. -/
def orderedProbe (X : CMatrix (Qubit × B) (Qubit × B)) (c d : Qubit) :
    CMatrix (Qubit × B) (Qubit × B) :=
  Matrix.of fun i j => if i.1 = c ∧ j.1 = d then X i j else 0

private theorem rank_one_pairs_independent (v : Qubit → Qubit → ℂ)
    (hv : LinearIndependent ℂ v) :
    LinearIndependent ℂ (fun r : Qubit × Qubit => Matrix.vecMulVec (v r.1) (star (v r.2))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro k hk ⟨c,d⟩
  have hcol (q : Qubit) : ∑ a : Qubit, (∑ b : Qubit, k (a,b) * star (v b q)) • v a = 0 := by
    funext p
    have h := congrFun (congrFun hk p) q
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.zero_apply, Fintype.sum_prod_type] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.zero_apply]
    exact (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring).trans h
  have hrow : ∑ b : Qubit, star (k (c,b)) • v b = 0 := by
    funext q
    have h := congrArg star (Fintype.linearIndependent_iff.mp hv _ (hcol q) c)
    simpa only [star_sum, star_mul', star_star, star_zero, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, mul_comm] using h
  exact star_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hrow d)

private theorem localLiftA_product_temporal_split (ctx : QuantumContext B)
    (A S : CMatrix Qubit Qubit) (hω : ctx.ω.matrix = A ⊗ₖ S)
    (hInd : LinearIndependent ℂ (fun r : Qubit × Qubit => ctx.LB r.1 * S * (ctx.LB r.2)ᴴ))
    (g : CMatrix (Qubit × M B) (Qubit × M B)) (hg : localLiftA g ∈ ctx.G)
    (X : CMatrix (M B) (M B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    ∀ c d, localLetterReadout g (ctx.LA c * A * (ctx.LA d)ᴴ) (orderedProbe X c d) = 0 := by
  let U (r : Qubit × Qubit) := ctx.LA r.1 * A * (ctx.LA r.2)ᴴ
  let V (r : Qubit × Qubit) := ctx.LB r.1 * S * (ctx.LB r.2)ᴴ
  let P (r : Qubit × Qubit) := orderedProbe X r.1 r.2
  have hTwist : temporalInput ctx 1 X = ∑ r, (U r ⊗ₖ V r) ⊗ₖ P r := by
    classical
    ext ⟨p,i⟩ ⟨q,j⟩
    rw [Matrix.sum_apply, Finset.sum_eq_single (i.1,j.1)]
    · simp only [temporalInput, Matrix.of_apply, pow_one, hω, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, U, V, P, orderedProbe, eq_self, and_self, if_true,
        Matrix.kroneckerMap_apply]
      ring
    · intro r _ hr
      have hh : ¬ (i.1 = r.1 ∧ j.1 = r.2) := fun h => hr (Prod.ext h.1.symm h.2.symm)
      simp [P, orderedProbe, Matrix.kroneckerMap_apply, hh]
    · simp
  have h := (ctx_temporal_input_annihilation ctx 1 _ hg X hX).1
  rw [hTwist, localLiftA_sum_terms] at h
  intro c d
  exact spectator_summands_zero _ V hInd h (c,d)

private theorem pure_spectator_branch_rays (ctx : QuantumContext B)
    (A : CMatrix Qubit Qubit) (hA : A.PosSemidef) (v : Qubit → ℂ)
    (hω : ctx.ω.matrix = A ⊗ₖ Matrix.vecMulVec v (star v)) :
    LinearIndependent ℂ (fun c : Qubit => (ctx.LB c) *ᵥ v) := by
  let v' (c : Qubit) := (ctx.LB c) *ᵥ v
  have hDistinct (z : ℂ) : z • v' 1 ≠ v' 0 := by
    intro hz
    let σ (i : Qubit) := if i = 0 then A else 0
    apply ctx.hTO_not_same_ray_B σ (fun _ => v)
    · intro i
      by_cases hi : i = 0 <;> simp [σ, hi, hA, Matrix.PosSemidef.zero]
    · simpa [σ, Fin.sum_univ_two] using hω
    · intro _
      exact ⟨z, hz.symm⟩
  have hv : v ≠ 0 := by
    intro h
    exact hDistinct 0 (by simp [v', h])
  have hv1 : v' 1 ≠ 0 := by
    intro h
    apply hv
    have he := congrArg ((ctx.LB 1)ᴴ *ᵥ ·) h
    simpa only [v', Matrix.mulVec_mulVec, (ctx.hLB_unit 1).1, Matrix.one_mulVec, Matrix.mulVec_zero] using he
  exact linearIndependent_fin2.mpr ⟨hv1, hDistinct⟩

/-- When site B is pure, the no-same-ray condition separates all four
ordered pieces of an arbitrary kernel probe after a right temporal step.
The active site-A input in each piece is the corresponding twisted
mixed matrix. Both the letter and its adjoint satisfy the equations. -/
theorem ctx_localLiftA_pure_spectator_temporal_split (ctx : QuantumContext B)
    (A : CMatrix Qubit Qubit) (hA : A.PosSemidef) (v : Qubit → ℂ)
    (hω : ctx.ω.matrix = A ⊗ₖ Matrix.vecMulVec v (star v))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    ∀ c d,
      localLetterReadout g (ctx.LA c * A * (ctx.LA d)ᴴ) (orderedProbe X c d) = 0 ∧
      localLetterReadout gᴴ (ctx.LA c * A * (ctx.LA d)ᴴ) (orderedProbe X c d) = 0 := by
  let v' (c : Qubit) := (ctx.LB c) *ᵥ v
  have hInd : LinearIndependent ℂ v' := pure_spectator_branch_rays ctx A hA v hω
  have he (r : Qubit × Qubit) :
      ctx.LB r.1 * Matrix.vecMulVec v (star v) * (ctx.LB r.2)ᴴ =
      Matrix.vecMulVec (v' r.1) (star (v' r.2)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  have hInd' : LinearIndependent ℂ (fun r : Qubit × Qubit =>
      ctx.LB r.1 * Matrix.vecMulVec v (star v) * (ctx.LB r.2)ᴴ) := by
    simpa only [he] using rank_one_pairs_independent v' hInd
  have hadj : localLiftA gᴴ ∈ ctx.G := by
    rw [← localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  exact fun c d => ⟨localLiftA_product_temporal_split ctx A _ hω hInd' g hg X hX c d,
    localLiftA_product_temporal_split ctx A _ hω hInd' gᴴ hadj X hX c d⟩

/-- Type-I right temporal splitting with site A pure and site B active. -/
theorem ctx_localLiftB_pure_spectator_temporal_split (ctx : QuantumContext B)
    (A : CMatrix Qubit Qubit) (hA : A.PosSemidef) (v : Qubit → ℂ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec v (star v) ⊗ₖ A)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    ∀ c d,
      localLetterReadout g (ctx.LB c * A * (ctx.LB d)ᴴ) (orderedProbe X c d) = 0 ∧
      localLetterReadout gᴴ (ctx.LB c * A * (ctx.LB d)ᴴ) (orderedProbe X c d) = 0 := by
  apply ctx_localLiftA_pure_spectator_temporal_split ctx.swap A hA v _ g _ X
    (shadowKernel_swap ctx X hX)
  · change swapPathMatrix ctx.ω.matrix = _
    rw [hω, swapPathMatrix_kronecker]
  · change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [localLiftA_swap]

end PureSpectatorTemporal


section NativeTemporalUnits

omit [Fintype B] [Nonempty B] in
private theorem orderedProbe_on_unit (i j : Qubit × B) (c d : Qubit) :
    orderedProbe (matUnit i j) c d =
      if i.1 = c ∧ j.1 = d then matUnit i j else 0 := by
  classical
  ext a b
  by_cases h : i.1 = c ∧ j.1 = d <;>
    by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [orderedProbe, matUnit, h, ha, hb]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem orderedProbe_sub_smul (X Y : CMatrix (M B) (M B)) (z : ℂ) (c d : Qubit) :
    orderedProbe (X - z • Y) c d = orderedProbe X c d - z • orderedProbe Y c d := by
  ext i j
  by_cases h : i.1 = c ∧ j.1 = d <;> simp [orderedProbe, h]

private theorem native_cross_order_probe_extension (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Qubit) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (i j : Qubit × Qubit) (hij : i.1 ≠ j.1) :
    ∃ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
      orderedProbe X i.1 j.1 = matUnit i j ∧ (∀ a b, a.1 = b.1 → X a b = 0) := by
  by_cases hB1 : IsDiagonalB1 ctx
  · refine ⟨matUnit i j, hB1 i j (fun he => hij (congrArg Prod.fst he)),
      by simp [orderedProbe_on_unit], ?_⟩
    intro a b h
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp_all [matUnit]
  have hComm := native_reached_parity_commutation kappa m hB hG hBg e hOrder ctx hω hT hB1
  rcases quantum_shadow_dichotomy ctx with h | ⟨H, hHerm, hDiag, hNe, _, hKern, _⟩
  · exact (hB1 h).elim
  obtain ⟨a,b,he⟩ : ∃ a b, H a b ≠ 0 := by
    by_contra! hn
    exact hNe (funext fun a => funext fun b => hn a b)
  have hab := (ctx_four_label_edges_cross_both_coordinates ctx H hDiag hKern hComm a b he).1
  have hor (a b i j : Qubit) (ha : a ≠ b) (hi : i ≠ j) :
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp_all
  have he' : H b a ≠ 0 := by
    have hs := congrFun (congrFun hHerm.eq a) b
    rw [Matrix.conjTranspose_apply] at hs
    exact fun h => he (hs.symm.trans (by simp [h]))
  obtain ⟨a', b', ha', hb', hEdge⟩ :
      ∃ x y : Qubit × Qubit, x.1 = j.1 ∧ y.1 = i.1 ∧ H y x ≠ 0 := by
    rcases hor a.1 b.1 i.1 j.1 hab hij with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨b,a,h₂,h₁,he⟩
    · exact ⟨a,b,h₁,h₂,he'⟩
  let z := H j i / H b' a'
  let X := matUnit i j - z • matUnit a' b'
  have hn : a' ≠ b' := by
    intro hh
    exact hij (hb'.symm.trans ((congrArg Prod.fst hh).symm.trans ha'))
  refine ⟨X, (hKern X).mpr ⟨fun k => ?_, ?_⟩, ?_, ?_⟩
  · simp [X, unit_diag_zero (fun he => hij (congrArg Prod.fst he) : i ≠ j) k, unit_diag_zero hn k]
  · simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      trace_mul_unit, smul_eq_mul, z, div_mul_cancel₀ _ hEdge, sub_self]
  · simpa [orderedProbe_sub_smul, orderedProbe_on_unit, ha', Ne.symm hij] using
      (show orderedProbe X i.1 j.1 = orderedProbe (matUnit i j - z • matUnit a' b') i.1 j.1 from rfl)

  · intro a b h
    have h1 : matUnit i j a b = 0 := by
      by_cases ha : a = i <;> by_cases hb : b = j <;> simp_all [matUnit]
    have h2 : matUnit a' b' a b = 0 := by
      by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp_all [matUnit, Ne.symm hij]
    simp [X, h1, h2]

/-- In the literal four-label model with pure site B, every cross-order
matrix unit is tested separately by the active site's right-temporal
readout. The two-order probe extension uses the actual reached parity. -/
theorem native_typeI_siteA_temporal_cross_units (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Qubit) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (A : CMatrix Qubit Qubit) (hA : A.PosSemidef) (v : Qubit → ℂ)
    (hProd : ctx.ω.matrix = A ⊗ₖ Matrix.vecMulVec v (star v))
    (g : CMatrix (Qubit × (Qubit × Qubit)) (Qubit × (Qubit × Qubit))) (hg : localLiftA g ∈ ctx.G)
    (i j : Qubit × Qubit) (hij : i.1 ≠ j.1) :
    localLetterReadout g (ctx.LA i.1 * A * (ctx.LA j.1)ᴴ) (matUnit i j) = 0 ∧
      localLetterReadout gᴴ (ctx.LA i.1 * A * (ctx.LA j.1)ᴴ) (matUnit i j) = 0 := by
  obtain ⟨X, hX, hBlock, _⟩ := native_cross_order_probe_extension kappa m hB hG hBg
    e hOrder ctx hω hT i j hij
  simpa only [hBlock] using ctx_localLiftA_pure_spectator_temporal_split ctx A hA v hProd g hg X hX i.1 j.1

end NativeTemporalUnits


section ControlledTypeI

open scoped MatrixOrder
open HeadlineShadowGQuantumB2R12PairsD2 (unitary_fin2_eigenbasis)

private theorem unitary_conjugate_square (U A : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) :
    (U * A * Uᴴ) ^ 2 = U * A ^ 2 * Uᴴ := by
  rw [pow_two, pow_two]
  calc
    _ = U * A * (Uᴴ * U) * A * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U A A]

private theorem product_relative_cannot_commute (ctx : QuantumContext B)
    (A : CMatrix Qubit Qubit) (hA : A.PosSemidef) (B₀ : CMatrix Qubit Qubit) (hB₀ : B₀.PosSemidef)
    (hω : ctx.ω.matrix = A ⊗ₖ B₀) :
    ¬ Commute ((ctx.LA 1)ᴴ * ctx.LA 0) A := by
  intro hComm
  let R := (ctx.LA 1)ᴴ * ctx.LA 0
  have hR : Rᴴ * R = 1 := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ctx.LA 1), (ctx.hLA_unit 1).2,
      Matrix.one_mul, (ctx.hLA_unit 0).1]
  have hR' := mul_eq_one_comm.mp hR
  let S := CFC.sqrt A
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hSq : S ^ 2 = A := CFC.sq_sqrt A hA.nonneg
  have hRAR : R * A * Rᴴ = A := by
    have hh : R * A = A * R := hComm.eq
    rw [hh, Matrix.mul_assoc, hR', Matrix.mul_one]
  have hConj : R * S * Rᴴ = S := by
    apply (CFC.sq_eq_sq_iff (R * S * Rᴴ) S
      (hS.mul_mul_conjTranspose_same R).nonneg hS.nonneg).mp
    rw [unitary_conjugate_square R S hR, hSq, hRAR]
  have hRS : R * S = S * R := by
    calc
      _ = (R * S * Rᴴ) * R := by rw [Matrix.mul_assoc (R * S), hR, Matrix.mul_one]
      _ = _ := by rw [hConj]
  obtain ⟨u, μ, hU, hEig⟩ := unitary_fin2_eigenbasis R ⟨hR,hR'⟩
  let w (i : Qubit) := S *ᵥ u i
  have hFac : (∑ i : Qubit, Matrix.vecMulVec (w i) (star (w i))) = A := by
    have eq (i : Qubit) : Matrix.vecMulVec (w i) (star (w i)) =
        S * Matrix.vecMulVec (u i) (star (u i)) * Sᴴ := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    simp_rw [eq]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hU, Matrix.mul_one, hS.isHermitian.eq, ← pow_two, hSq]
  apply ctx.hTO_not_same_ray_A w (fun _ => B₀) (fun _ => hB₀)
  · rw [hω]
    conv_lhs => rw [← hFac]
    ext a b
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, add_mul]
  · intro i
    refine ⟨μ i, ?_⟩
    have hStep : R *ᵥ w i = μ i • w i := by
      change R *ᵥ (S *ᵥ u i) = _
      rw [Matrix.mulVec_mulVec, hRS, ← Matrix.mulVec_mulVec, hEig, Matrix.mulVec_smul]
    have h := congrArg ((ctx.LA 1) *ᵥ ·) hStep
    have hMul : ctx.LA 1 * R = ctx.LA 0 := by
      dsimp [R]
      rw [← Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.one_mul]
    change ctx.LA 1 *ᵥ (R *ᵥ w i) = ctx.LA 1 *ᵥ (μ i • w i) at h
    rw [Matrix.mulVec_mulVec, hMul, Matrix.mulVec_smul] at h
    exact h

private theorem product_cross_twist_not_normal (ctx : QuantumContext B)
    (A : CMatrix Qubit Qubit) (hA : A.PosSemidef) (B₀ : CMatrix Qubit Qubit) (hB₀ : B₀.PosSemidef)
    (hω : ctx.ω.matrix = A ⊗ₖ B₀) :
    ¬ Commute (ctx.LA 0 * A * (ctx.LA 1)ᴴ) (ctx.LA 0 * A * (ctx.LA 1)ᴴ)ᴴ := by
  intro hNorm
  let U := ctx.LA 0
  let V := ctx.LA 1
  have hU : Uᴴ * U = 1 := (ctx.hLA_unit 0).1
  have hV : Vᴴ * V = 1 := (ctx.hLA_unit 1).1
  have h : (U * A * Vᴴ) * (V * A * Uᴴ) = (V * A * Uᴴ) * (U * A * Vᴴ) := by
    have hh := hNorm.eq
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.isHermitian.eq] at hh
    simpa only [U,V,Matrix.mul_assoc] using hh
  have hSq : (U * A * Uᴴ) ^ 2 = (V * A * Vᴴ) ^ 2 := by
    rw [unitary_conjugate_square U A hU, unitary_conjugate_square V A hV]
    calc
      _ = (U * A * Vᴴ) * (V * A * Uᴴ) := by
        calc
          _ = U * A * (Vᴴ * V) * A * Uᴴ := by rw [hV, Matrix.mul_one, pow_two, Matrix.mul_assoc U A A]
          _ = _ := by simp only [Matrix.mul_assoc]
      _ = (V * A * Uᴴ) * (U * A * Vᴴ) := h
      _ = V * A * (Uᴴ * U) * A * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, pow_two, Matrix.mul_assoc V A A]
  have he : U * A * Uᴴ = V * A * Vᴴ :=
    (CFC.sq_eq_sq_iff _ _ (hA.mul_mul_conjTranspose_same U).nonneg
      (hA.mul_mul_conjTranspose_same V).nonneg).mp hSq
  apply product_relative_cannot_commute ctx A hA B₀ hB₀ hω
  show (Vᴴ * U) * A = A * (Vᴴ * U)
  calc
    _ = Vᴴ * (U * A * Uᴴ) * U := by
      simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
    _ = Vᴴ * (V * A * Vᴴ) * U := by rw [he]
    _ = _ := by
      rw [Matrix.mul_assoc V A, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, Matrix.mul_assoc]

end ControlledTypeI


section TypeIOrderRelative

private theorem controlled_letter_unit_readout {N : Type*} [Fintype N] [DecidableEq N]
    (g : CMatrix (Qubit × N) (Qubit × N)) (U : Qubit → CMatrix N N)
    (hg : ∀ (a b : Qubit) (k l : N), g (a,k) (b,l) = if a = b then U a k l else 0)
    (A : CMatrix Qubit Qubit) (i j : N) (a b : Qubit) :
    localLetterReadout g A (matUnit i j) a b = A a b * ((U b)ᴴ * U a) j i := by
  have hLeft (k l : N) (c : Qubit) :
      (g * (A ⊗ₖ matUnit i j)) (a,k) (c,l) =
        if l = j then A a c * U a k i else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single i]
      · simp [hg, Matrix.kroneckerMap_apply, matUnit, mul_comm]
      · intro l' _ hl
        simp [hg, Matrix.kroneckerMap_apply, matUnit, hl]
      · simp
    · intro a' _ ha
      exact Finset.sum_eq_zero fun l' _ => by simp [hg, Ne.symm ha]
    · simp
  have hFull (k : N) :
      (g * (A ⊗ₖ matUnit i j) * gᴴ) (a,k) (b,k) =
      A a b * (star (U b k j) * U a k i) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single j]
      · simp only [hLeft, eq_self, if_true, Matrix.conjTranspose_apply, hg]
        ring
      · intro l _ hl
        simp [hLeft, hl]
      · simp
    · intro b' _ hb
      exact Finset.sum_eq_zero fun l _ => by simp [Matrix.conjTranspose_apply, hg, Ne.symm hb]
    · simp
  change (∑ k, (g * (A ⊗ₖ matUnit i j) * gᴴ) (a,k) (b,k)) = _
  simp only [hFull, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]

private theorem unitary_one_cross_block_zero (V : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) (c d : Qubit) (hc : c ≠ d)
    (hz : ∀ x y : Qubit, V (d,x) (c,y) = 0) :
    ∀ x y : Qubit, V (c,x) (d,y) = 0 := by
  let A : CMatrix Qubit Qubit := fun x y => V (c,x) (c,y)
  let C : CMatrix Qubit Qubit := fun x y => V (c,x) (d,y)
  have hA : Aᴴ * A = 1 := by
    ext a b
    have h := congrFun (congrFun hV.1 (c,a)) (c,b)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c] at h
    · simpa [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    · intro r _ hr
      have he : r = d := by
        fin_cases r <;> fin_cases c <;> fin_cases d <;> simp_all
      subst r
      simp [Matrix.conjTranspose_apply, hz]
    · simp
  have hAA := mul_eq_one_comm.mp hA
  have hC : C * Cᴴ = 0 := by
    ext a b
    have h := congrFun (congrFun hV.2 (c,a)) (c,b)
    have hE : (A * Aᴴ + C * Cᴴ) a b = (1 : CMatrix Qubit Qubit) a b := by
      fin_cases c <;> fin_cases d <;> try contradiction
      all_goals
        simpa [A, C, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.conjTranspose_apply, Matrix.one_apply, add_comm] using h
    rw [hAA, Matrix.add_apply, add_eq_left] at hE
    exact hE
  intro x y
  exact congrFun (congrFun (Matrix.self_mul_conjTranspose_eq_zero.mp hC) x) y

private theorem controlled_relative_order_of_temporal_units
    (C : CMatrix Qubit Qubit) (hNormal : ¬ Commute C Cᴴ)
    (g : CMatrix (Qubit × (Qubit × Qubit)) (Qubit × (Qubit × Qubit)))
    (U : Qubit → CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hCtrl : ∀ (a b : Qubit) (k l : Qubit × Qubit), g (a,k) (b,l) = if a = b then U a k l else 0)
    (hU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1)
    (hRead : ∀ x y : Qubit, localLetterReadout g C (matUnit (0,x) (1,y)) = 0) :
    ∀ i j : Qubit × Qubit, i.1 ≠ j.1 → ((U 1)ᴴ * U 0) i j = 0 := by
  let V := (U 1)ᴴ * U 0
  have hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1 := by
    constructor
    · simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U 1), (hU 1).2, Matrix.one_mul, (hU 0).1]
    · simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U 0), (hU 0).2, Matrix.one_mul, (hU 1).1]
  have hOff : C 0 1 ≠ 0 ∨ C 1 0 ≠ 0 := by
    by_contra! hz
    have he : C = Matrix.diagonal (fun a => C a a) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hz.1, hz.2]
    apply hNormal
    rw [he, Matrix.diagonal_conjTranspose]
    exact Matrix.commute_diagonal _ _
  have hEq (x y a b : Qubit) : C a b * ((U b)ᴴ * U a) (1,y) (0,x) = 0 := by
    have hh := congrFun (congrFun (hRead x y) a) b
    rw [controlled_letter_unit_readout g U hCtrl] at hh
    exact hh
  have hBoth : (∀ x y : Qubit, V (1,y) (0,x) = 0) ∧ (∀ x y : Qubit, V (0,x) (1,y) = 0) := by
    rcases hOff with h | h
    · have hb (x y : Qubit) : V (1,y) (0,x) = 0 :=
        (mul_eq_zero.mp (hEq x y 0 1)).resolve_left h
      exact ⟨hb, fun x y => unitary_one_cross_block_zero V hV 0 1 (by decide)
        (fun u t => hb t u) x y⟩
    · have hb (x y : Qubit) : V (0,x) (1,y) = 0 := by
        have hz := (mul_eq_zero.mp (hEq x y 1 0)).resolve_left h
        have he := congrArg (fun Z : CMatrix (Qubit × Qubit) (Qubit × Qubit) => Z (1,y) (0,x))
          (show Vᴴ = (U 0)ᴴ * U 1 by simp [V, Matrix.conjTranspose_mul])
        exact star_eq_zero.mp (he.trans hz)
      exact ⟨fun x y => unitary_one_cross_block_zero V hV 1 0 (by decide) hb y x, hb⟩
  rintro ⟨c,x⟩ ⟨d,y⟩ hcd
  fin_cases c <;> fin_cases d
  · exact (hcd rfl).elim
  · exact hBoth.2 x y
  · exact hBoth.1 y x
  · exact (hcd rfl).elim

/-- For a Type-I source with site B pure, an admitted site-A letter
controlled by the site-A basis has relative mediator unitary preserving
physical order. The individual arms can still move the labels. -/
theorem native_typeI_siteA_controlled_relative_order (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Qubit) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (A : CMatrix Qubit Qubit) (hA : A.PosSemidef) (v : Qubit → ℂ)
    (hProd : ctx.ω.matrix = A ⊗ₖ Matrix.vecMulVec v (star v))
    (g : CMatrix (Qubit × (Qubit × Qubit)) (Qubit × (Qubit × Qubit))) (hg : localLiftA g ∈ ctx.G)
    (U : Qubit → CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hCtrl : ∀ (a b : Qubit) (k l : Qubit × Qubit), g (a,k) (b,l) = if a = b then U a k l else 0)
    (hU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1) :
    ∀ i j : Qubit × Qubit, i.1 ≠ j.1 → ((U 1)ᴴ * U 0) i j = 0 := by
  exact controlled_relative_order_of_temporal_units _
    (product_cross_twist_not_normal ctx A hA _ (Matrix.posSemidef_vecMulVec_self_star _) hProd)
    g U hCtrl hU (fun x y => (native_typeI_siteA_temporal_cross_units kappa m hB hG hBg
      e hOrder ctx hω hT A hA v hProd g hg (0,x) (1,y) (show (0 : Qubit) ≠ 1 by decide)).1)

/-- With coherence in the active control basis, the two controlled arms
differ by a diagonal mediator unitary. Same-order units use the original
kernel and opposite-order units use the temporal split. -/
theorem native_typeI_siteA_controlled_relative_diagonal (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Qubit) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (A : CMatrix Qubit Qubit) (hA : A.PosSemidef) (hCoh : A 0 1 ≠ 0) (v : Qubit → ℂ)
    (hProd : ctx.ω.matrix = A ⊗ₖ Matrix.vecMulVec v (star v))
    (g : CMatrix (Qubit × (Qubit × Qubit)) (Qubit × (Qubit × Qubit))) (hg : localLiftA g ∈ ctx.G)
    (U : Qubit → CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hCtrl : ∀ (a b : Qubit) (k l : Qubit × Qubit), g (a,k) (b,l) = if a = b then U a k l else 0)
    (hU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1) :
    (U 1)ᴴ * U 0 = Matrix.diagonal (fun i => ((U 1)ᴴ * U 0) i i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  rw [Matrix.diagonal_apply_ne _ hij]
  by_cases hOrd : i.1 = j.1
  · have hX := native_same_order_unit_in_kernel kappa m hB hG hBg e hOrder ctx hω hT i j hij hOrd
    have h := (ctx_product_matter_local_letters ctx A _ hProd g (matUnit j i) hX).1 hg
    have he := congrFun (congrFun h.1 (0 : Qubit)) (1 : Qubit)
    rw [controlled_letter_unit_readout g U hCtrl, Matrix.zero_apply] at he
    exact (mul_eq_zero.mp he).resolve_left hCoh
  · exact native_typeI_siteA_controlled_relative_order kappa m hB hG hBg e hOrder
      ctx hω hT A hA v hProd g hg U hCtrl hU i j hOrd

end TypeIOrderRelative


section PureSliceApplicability

open private partialTraceRight_localLiftA_kron_prod
  from SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion

private theorem pure_product_density (u v : Qubit → ℂ) :
    Matrix.vecMulVec (fun p : Path => u p.1 * v p.2) (star (fun p : Path => u p.1 * v p.2)) =
      Matrix.vecMulVec u (star u) ⊗ₖ Matrix.vecMulVec v (star v) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, Pi.star_apply, star_mul']
  ring

omit [Nonempty B] in
private theorem localLiftB_product_readout
    (g : CMatrix (Qubit × M B) (Qubit × M B)) (A S : CMatrix Qubit Qubit)
    (X : CMatrix (M B) (M B)) :
    partialTraceRight (localLiftB g * ((A ⊗ₖ S) ⊗ₖ X) * (localLiftB g)ᴴ) =
      A ⊗ₖ localLetterReadout g S X := by
  let Y := localLiftB g * ((A ⊗ₖ S) ⊗ₖ X) * (localLiftB g)ᴴ
  have he : swapWholeMatrix Y = localLiftA g * ((S ⊗ₖ A) ⊗ₖ X) * (localLiftA g)ᴴ := by
    simp only [Y, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose, localLiftB_swap]
    congr 1
    congr 1
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
    simp [swapWholeMatrix, swapWholeEquiv, Matrix.kroneckerMap_apply, mul_comm]
  have hr := congrArg partialTraceRight he
  rw [partialTraceRight_localLiftA_kron_prod] at hr
  ext ⟨a,b⟩ ⟨c,d⟩
  have h := congrFun (congrFun hr (b,a)) (d,c)
  simpa [Y, partialTraceRight, swapWholeMatrix, swapWholeEquiv, Matrix.kroneckerMap_apply,
    localLetterReadout, mul_comm] using h

/-- The original Type-II product slices annihilate the full matter readout
at every signed single-site letter. This supplies the pure-slice hypothesis
of the four-label row-dimension theorem without requiring a new context. -/
theorem ctx_typeII_letter_pure_slice (ctx : QuantumContext B)
    (u v : Qubit → Qubit → ℂ) (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v)
    (p : Qubit → ℂ) (hp : ∀ i, p i ≠ 0)
    (hω : ctx.ω.matrix = ∑ r, p r • (Matrix.vecMulVec (u r) (star (u r)) ⊗ₖ
      Matrix.vecMulVec (v r) (star (v r))))
    (l : LocalLetter B) (hl : l.toMatrix ∈ ctx.G)
    (r : Qubit) (X : CMatrix (Qubit × B) (Qubit × B))
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    let ψ : Path → ℂ := fun a => u r a.1 * v r a.2
    let Ω := Matrix.vecMulVec ψ (star ψ)
    partialTraceRight (l.toMatrix * (Ω ⊗ₖ X) * l.toMatrixᴴ) = 0 ∧
      partialTraceRight (l.toMatrixᴴ * (Ω ⊗ₖ X) * l.toMatrix) = 0 := by
  dsimp only
  rw [pure_product_density]
  cases l with
  | siteA g =>
    obtain ⟨h, h'⟩ := (ctx_typeII_local_letters ctx u v hu hv p hp hω g X hX).1 hl r
    change partialTraceRight (localLiftA g * _ * (localLiftA g)ᴴ) = 0 ∧
      partialTraceRight ((localLiftA g)ᴴ * _ * localLiftA g) = 0
    constructor
    · rw [partialTraceRight_localLiftA_kron_prod]
      change localLetterReadout g _ X ⊗ₖ _ = 0
      rw [h, Matrix.zero_kronecker]
    · have he : (localLiftA gᴴ)ᴴ = localLiftA g := by
        rw [← localLiftA_conjTranspose, Matrix.conjTranspose_conjTranspose]
      rw [localLiftA_conjTranspose, ← he, partialTraceRight_localLiftA_kron_prod]
      change localLetterReadout gᴴ _ X ⊗ₖ _ = 0
      rw [h', Matrix.zero_kronecker]
  | siteB g =>
    obtain ⟨h, h'⟩ := (ctx_typeII_local_letters ctx u v hu hv p hp hω g X hX).2 hl r
    change partialTraceRight (localLiftB g * _ * (localLiftB g)ᴴ) = 0 ∧
      partialTraceRight ((localLiftB g)ᴴ * _ * localLiftB g) = 0
    constructor
    · rw [localLiftB_product_readout, h, Matrix.kronecker_zero]
    · have he : (localLiftB gᴴ)ᴴ = localLiftB g := by
        rw [← localLiftB_conjTranspose, Matrix.conjTranspose_conjTranspose]
      rw [localLiftB_conjTranspose, ← he, localLiftB_product_readout, h', Matrix.kronecker_zero]

end PureSliceApplicability


section ProductControlledAlphabet

open HeadlineShadowGQuantumB2R12PairsD2 (IsComponentMonomial)

private theorem cross_spectators_independent (C : CMatrix Qubit Qubit)
    (h : ¬ Commute C Cᴴ) :
    LinearIndependent ℂ (fun r : Qubit => if r = 0 then C else Cᴴ) := by
  apply linearIndependent_fin2.mpr
  simp only [show (1 : Qubit) ≠ 0 by decide, if_false]
  constructor
  · intro hz
    apply h
    rw [hz]
    exact Commute.zero_right C
  · intro z hz
    apply h
    calc
      C * Cᴴ = (z • Cᴴ) * Cᴴ := congrArg (· * Cᴴ) hz.symm
      _ = Cᴴ * (z • Cᴴ) := by rw [Matrix.smul_mul, Matrix.mul_smul]
      _ = Cᴴ * C := congrArg (Cᴴ * ·) hz

private theorem localLiftA_cross_product_temporal_readout (ctx : QuantumContext B)
    (A S : CMatrix Qubit Qubit) (hA : A.PosSemidef) (hS : S.PosSemidef)
    (hω : ctx.ω.matrix = A ⊗ₖ S)
    (g : CMatrix (Qubit × M B) (Qubit × M B)) (hg : localLiftA g ∈ ctx.G)
    (X : CMatrix (M B) (M B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hz : ∀ i j, i.1 = j.1 → X i j = 0) :
    localLetterReadout g (ctx.LA 0 * A * (ctx.LA 1)ᴴ) (orderedProbe X 0 1) = 0 := by
  let C := ctx.LB 0 * S * (ctx.LB 1)ᴴ
  let V (r : Qubit) := if r = 0 then C else Cᴴ
  let U (r : Qubit) := if r = 0 then ctx.LA 0 * A * (ctx.LA 1)ᴴ else ctx.LA 1 * A * (ctx.LA 0)ᴴ
  let P (r : Qubit) := if r = 0 then orderedProbe X 0 1 else orderedProbe X 1 0
  have hswap : ctx.swap.ω.matrix = S ⊗ₖ A := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω, swapPathMatrix_kronecker]
  have hV : LinearIndependent ℂ V :=
    cross_spectators_independent C (product_cross_twist_not_normal ctx.swap S hS A hA hswap)
  have hC : Cᴴ = ctx.LB 1 * S * (ctx.LB 0)ᴴ := by
    simp [C, Matrix.conjTranspose_mul, hS.isHermitian.eq, Matrix.mul_assoc]
  have hDecomp : temporalInput ctx 1 X = ∑ r, (U r ⊗ₖ V r) ⊗ₖ P r := by
    ext ⟨p,c,b⟩ ⟨q,d,b'⟩
    have h00 : X (0,b) (0,b') = 0 := hz _ _ rfl
    have h11 : X (1,b) (1,b') = 0 := hz _ _ rfl
    simp only [temporalInput, Matrix.of_apply, pow_one, hω, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, Matrix.kroneckerMap_apply, Matrix.sum_apply, Fin.sum_univ_two,
      U, V, P, orderedProbe, show (1 : Qubit) ≠ 0 by decide, if_false, C, hC]
    fin_cases c <;> fin_cases d <;> simp [h00,h11] <;> ring
  have h := (ctx_temporal_input_annihilation ctx 1 _ hg X hX).1
  rw [hDecomp, localLiftA_sum_terms] at h
  exact spectator_summands_zero _ V hV h 0

private theorem product_controlled_relative_diagonal
    (ctx : QuantumContext Qubit)
    (A S : CMatrix Qubit Qubit) (hA : A.PosSemidef) (hS : S.PosSemidef) (hCoh : A 0 1 ≠ 0)
    (hω : ctx.ω.matrix = A ⊗ₖ S)
    (g : CMatrix (Qubit × (Qubit × Qubit)) (Qubit × (Qubit × Qubit))) (hg : localLiftA g ∈ ctx.G)
    (U : Qubit → CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hCtrl : ∀ (a b : Qubit) (k l : Qubit × Qubit), g (a,k) (b,l) = if a = b then U a k l else 0)
    (hU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1)
    (hExt : ∀ x y : Qubit, ∃ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
      orderedProbe X 0 1 = matUnit (0,x) (1,y) ∧ (∀ i j, i.1 = j.1 → X i j = 0))
    (hSame : ∀ i j : Qubit × Qubit, i ≠ j → i.1 = j.1 →
      InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i)) :
    (U 1)ᴴ * U 0 = Matrix.diagonal (fun i => ((U 1)ᴴ * U 0) i i) := by
  have hOrder := controlled_relative_order_of_temporal_units _
    (product_cross_twist_not_normal ctx A hA S hS hω) g U hCtrl hU (by
      intro x y
      obtain ⟨X,hX,hProjection,hZero⟩ := hExt x y
      rw [← hProjection]
      exact localLiftA_cross_product_temporal_readout ctx A S hA hS hω g hg X hX hZero)
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  rw [Matrix.diagonal_apply_ne _ hij]
  by_cases ht : i.1 = j.1
  · have h := (ctx_product_matter_local_letters ctx A S hω g _ (hSame i j hij ht)).1 hg
    have he := congrFun (congrFun h.1 (0 : Qubit)) (1 : Qubit)
    rw [controlled_letter_unit_readout g U hCtrl, Matrix.zero_apply] at he
    exact (mul_eq_zero.mp he).resolve_left hCoh
  · exact hOrder i j ht

/-- A site-controlled letter with unitary arms, whose first mediator arm
permutes physical labels up to phases. The controlled arms may originally
have different mediator matrices. -/
def HasControlledPermutingArm (g : CMatrix (Qubit × (Qubit × Qubit)) (Qubit × (Qubit × Qubit))) : Prop :=
  ∃ U : Qubit → CMatrix (Qubit × Qubit) (Qubit × Qubit),
    (∀ (a b : Qubit) (k l : Qubit × Qubit), g (a,k) (b,l) = if a = b then U a k l else 0) ∧
    (∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1) ∧
    ∃ π : Equiv.Perm (Qubit × Qubit), ∀ k l, k ≠ π l → U 0 k l = 0

private theorem controlled_diagonal_arms_same_support
    (U : Qubit → CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (h0 : U 0 * (U 0)ᴴ = 1)
    (hDiag : (U 1)ᴴ * U 0 = Matrix.diagonal (fun i => ((U 1)ᴴ * U 0) i i))
    (π : Equiv.Perm (Qubit × Qubit)) (hπ : ∀ k l, k ≠ π l → U 0 k l = 0) :
    ∀ a k l, k ≠ π l → U a k l = 0 := by
  have h : U 1 = U 0 * (Matrix.diagonal (fun i => ((U 1)ᴴ * U 0) i i))ᴴ := by
    rw [← hDiag, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, h0, Matrix.one_mul]
  intro a k l hkl
  fin_cases a
  · exact hπ k l hkl
  · simpa only [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, hπ k l hkl, zero_mul] using
      congrFun (congrFun h k) l

/-- A controlled letter on either site has diagonal relative arms when
the active factor has coherence in the control basis. The spectator
factor may be mixed. -/
theorem native_product_controlled_relative_diagonal (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Qubit) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (A S : CMatrix Qubit Qubit) (hA : A.PosSemidef) (hS : S.PosSemidef)
    (hProd : ctx.ω.matrix = A ⊗ₖ S)
    (g : CMatrix (Qubit × (Qubit × Qubit)) (Qubit × (Qubit × Qubit)))
    (U : Qubit → CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hCtrl : ∀ (a b : Qubit) (k l : Qubit × Qubit), g (a,k) (b,l) = if a = b then U a k l else 0)
    (hU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1)
    (hActive : (localLiftA g ∈ ctx.G ∧ A 0 1 ≠ 0) ∨ (localLiftB g ∈ ctx.G ∧ S 0 1 ≠ 0)) :
    (U 1)ᴴ * U 0 = Matrix.diagonal (fun i => ((U 1)ᴴ * U 0) i i) := by
  have hExt (x y : Qubit) : ∃ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
      orderedProbe X 0 1 = matUnit (0,x) (1,y) ∧ (∀ i j, i.1 = j.1 → X i j = 0) :=
    native_cross_order_probe_extension kappa m hB hG hBg e hOrder ctx hω hT
      (0,x) (1,y) (show (0 : Qubit) ≠ 1 by decide)
  have hSame := native_same_order_unit_in_kernel kappa m hB hG hBg e hOrder ctx hω hT
  rcases hActive with ⟨hg, hCoh⟩ | ⟨hg, hCoh⟩
  · exact product_controlled_relative_diagonal ctx A S hA hS hCoh hProd g hg U hCtrl hU hExt hSame
  · have hωS : ctx.swap.ω.matrix = S ⊗ₖ A := by
      change swapPathMatrix ctx.ω.matrix = _
      rw [hProd, swapPathMatrix_kronecker]
    have hg' : localLiftA g ∈ ctx.swap.G := by
      change swapWholeMatrix (localLiftA g) ∈ ctx.G
      rwa [localLiftA_swap]
    exact product_controlled_relative_diagonal ctx.swap S A hS hA hCoh hωS g hg'
      U hCtrl hU (by
        intro x y
        obtain ⟨X,hX,hP,hZ⟩ := hExt x y
        exact ⟨X,shadowKernel_swap ctx X hX,hP,hZ⟩)
      (fun i j h d => shadowKernel_swap ctx _ (hSame i j h d))

/-- A literal product-matter subbranch closes at arbitrary depth.
When each factor has coherence in its site's control basis, every
admitted controlled letter with a permuting first arm has a common
mediator-label permutation on both arms. Their full terminal word
has a diagonal shadow, allowing permutations between shadow components. -/
theorem native_product_controlled_permutation_word_isDiagonalB1 (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Qubit) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (A S : CMatrix Qubit Qubit) (hA : A.PosSemidef) (hS : S.PosSemidef)
    (hCohA : A 0 1 ≠ 0) (hCohB : S 0 1 ≠ 0)
    (hProd : ctx.ω.matrix = A ⊗ₖ S)
    (word : List (LocalLetter Qubit)) (hw : localCircuit word = ctx.T)
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hLetter : ∀ l ∈ word, match l with
      | .siteA g => HasControlledPermutingArm g
      | .siteB g => HasControlledPermutingArm g) :
    IsDiagonalB1 ctx := by
  have hRelative := native_product_controlled_relative_diagonal kappa m hB hG hBg
    e hOrder ctx hω hT A S hA hS hProd
  apply ctx_label_permuting_word_isDiagonalB1 ctx word hw
  intro l hl
  have hG' := hMem l hl
  have hC := hLetter l hl
  cases l with
  | siteA g =>
    obtain ⟨U, hCtrl, hU, π, hπ⟩ := hC
    have hd := hRelative g U hCtrl hU (Or.inl ⟨hG', hCohA⟩)
    have hz := controlled_diagonal_arms_same_support U (hU 0).2 hd π hπ
    refine ⟨π, ?_⟩
    rintro ⟨p₀,p₁⟩ ⟨q₀,q₁⟩ i j hij
    simp [LocalLetter.toMatrix, hCtrl, hz p₀ i j hij]
  | siteB g =>
    obtain ⟨U, hCtrl, hU, π, hπ⟩ := hC
    have hd := hRelative g U hCtrl hU (Or.inr ⟨hG', hCohB⟩)
    have hz := controlled_diagonal_arms_same_support U (hU 0).2 hd π hπ
    refine ⟨π, ?_⟩
    rintro ⟨p₀,p₁⟩ ⟨q₀,q₁⟩ i j hij
    simp [LocalLetter.toMatrix, hCtrl, hz p₁ i j hij]

end ProductControlledAlphabet


section LeftTemporalSplitting

/-- A single-site matter readout restricted to one physical output order. -/
def localOrderReadout (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (A : CMatrix Qubit Qubit) (X : CMatrix (Qubit × B) (Qubit × B)) (c : Qubit) :
    CMatrix Qubit Qubit :=
  localLetterReadout (((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj c) * g) A X

omit [Nonempty B] in
private theorem orderMatter_via_projection (Y : CMatrix (Whole (M B)) (Whole (M B))) (c : Qubit) :
    let P := (1 : CMatrix Path Path) ⊗ₖ orderProj c
    orderMatter Y c = partialTraceRight (P * Y * Pᴴ) := by
  intro P
  have hp : P = Matrix.diagonal (fun x : Whole (M B) => if x.2.1 = c then 1 else 0) := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases h₁ : p = q <;> by_cases h₂ : i = j <;>
      simp [P, Matrix.kroneckerMap_apply, orderProj, Prod.mk.injEq, h₁, h₂]
  ext x y
  rw [hp]
  simp only [partialTraceRight, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Fintype.sum_prod_type, Pi.star_apply, orderMatter, Matrix.sum_apply,
    matterBlock, Matrix.submatrix_apply]
  symm
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hd
    simp [hd]
  · simp

omit [Nonempty B] in
private theorem orderMatter_liftA_sum_terms {I : Type*} [Fintype I]
    (g : CMatrix (Qubit × M B) (Qubit × M B)) (A S : I → CMatrix Qubit Qubit)
    (X : I → CMatrix (M B) (M B)) (c : Qubit) :
    orderMatter (localLiftA g * (∑ r, (A r ⊗ₖ S r) ⊗ₖ X r) * (localLiftA g)ᴴ) c =
      ∑ r, localOrderReadout g (A r) (X r) c ⊗ₖ S r := by
  rw [orderMatter_via_projection]
  dsimp only
  let P₀ := (1 : CMatrix Qubit Qubit) ⊗ₖ (orderProj c : CMatrix (M B) (M B))
  let P := (1 : CMatrix Path Path) ⊗ₖ (orderProj c : CMatrix (M B) (M B))
  have hP : localLiftA P₀ = P := by
    simp [P₀,P,localLiftA_kronecker]
  have he :
      P * (localLiftA g * (∑ r, (A r ⊗ₖ S r) ⊗ₖ X r) * (localLiftA g)ᴴ) * Pᴴ =
      localLiftA (P₀ * g) * (∑ r, (A r ⊗ₖ S r) ⊗ₖ X r) *
        (localLiftA (P₀ * g))ᴴ := by
    rw [← localLiftA_mul, hP, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  change partialTraceRight (P * _ * Pᴴ) = _
  rw [he, localLiftA_sum_terms]
  rfl

omit [Nonempty B] in
private theorem orderMatter_liftA_sum {I : Type*} [Fintype I]
    (g : CMatrix (Qubit × M B) (Qubit × M B)) (A S : I → CMatrix Qubit Qubit)
    (X : CMatrix (M B) (M B)) (c : Qubit) :
    orderMatter (localLiftA g * ((∑ r, A r ⊗ₖ S r : CMatrix Path Path) ⊗ₖ X) * (localLiftA g)ᴴ) c =
      ∑ r, localOrderReadout g (A r) X c ⊗ₖ S r := by
  have h :
      ((∑ r, A r ⊗ₖ S r : CMatrix Path Path) ⊗ₖ X) =
        ∑ r, (A r ⊗ₖ S r) ⊗ₖ X := by
    ext i j
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [h, orderMatter_liftA_sum_terms]

/-- Left temporal powers split the output-order contributions when the
transported spectator factors are jointly independent across matter
summands and output orders. The independence test belongs to the
transported factors. -/
theorem ctx_localLiftA_left_temporal_spectator_split (ctx : QuantumContext B)
    {I : Type*} [Fintype I] (A S : I → CMatrix Qubit Qubit)
    (hω : ctx.ω.matrix = ∑ r, A r ⊗ₖ S r)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (n : ℕ)
    (hS : LinearIndependent ℂ (fun z : Qubit × I =>
      ctx.LB z.1 ^ n * S z.2 * (ctx.LB z.1 ^ n)ᴴ))
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    ∀ c r, localOrderReadout g (A r) X c = 0 := by
  let Y := localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ
  have h := (ctx.hAnn _ (ctx.hG_mul _ (temporal_pow_mem ctx n) _ hg) X hX).1
  have hConj : partialTraceRight (D ctx ^ n * Y * (D ctx ^ n)ᴴ) = 0 := by
    simpa only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  have hsum : (∑ c : Qubit, (L ctx c ^ n) * orderMatter Y c * (L ctx c ^ n)ᴴ) = 0 := by
    simpa only [Fin.sum_univ_two, partialTrace_orderMatter, orderMatter_temporal_conj] using hConj
  have he (c : Qubit) :
      orderMatter Y c = ∑ r, localOrderReadout g (A r) X c ⊗ₖ S r := by
    dsimp only [Y]
    rw [hω, orderMatter_liftA_sum]
  simp only [he, L, tensor_power, Matrix.conjTranspose_kronecker, Matrix.mul_sum,
    Matrix.sum_mul, ← Matrix.mul_kronecker_mul] at hsum
  have hFin : (∑ z : Qubit × I,
      (ctx.LA z.1 ^ n * localOrderReadout g (A z.2) X z.1 * (ctx.LA z.1 ^ n)ᴴ) ⊗ₖ
        (ctx.LB z.1 ^ n * S z.2 * (ctx.LB z.1 ^ n)ᴴ)) = 0 := by
    rw [Fintype.sum_prod_type]
    exact hsum
  intro c r
  have hZ := spectator_summands_zero _ _ hS hFin (c,r)
  change ctx.LA c ^ n * localOrderReadout g (A r) X c * (ctx.LA c ^ n)ᴴ = 0 at hZ
  have hu := paired_power_cancellation (ctx.LA c) (ctx.hLA_unit c).1 n
  have hBack := congrArg (fun Q => (ctx.LA c ^ n)ᴴ * Q * ctx.LA c ^ n) hZ
  calc
    _ = ((ctx.LA c ^ n)ᴴ * ctx.LA c ^ n) * localOrderReadout g (A r) X c *
        ((ctx.LA c ^ n)ᴴ * ctx.LA c ^ n) := by rw [hu, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by
      simpa only [Matrix.mul_assoc, Matrix.mul_zero, Matrix.zero_mul] using hBack

/-- Site-B version with the corresponding transported spectator family. -/
theorem ctx_localLiftB_left_temporal_spectator_split (ctx : QuantumContext B)
    {I : Type*} [Fintype I] (A S : I → CMatrix Qubit Qubit)
    (hω : ctx.ω.matrix = ∑ r, S r ⊗ₖ A r)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (n : ℕ)
    (hS : LinearIndependent ℂ (fun z : Qubit × I =>
      ctx.LA z.1 ^ n * S z.2 * (ctx.LA z.1 ^ n)ᴴ))
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    ∀ c r, localOrderReadout g (A r) X c = 0 := by
  apply ctx_localLiftA_left_temporal_spectator_split ctx.swap A S _ g _ n hS X
    (shadowKernel_swap ctx X hX)
  · change swapPathMatrix ctx.ω.matrix = _
    rw [hω]
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [swapPathMatrix, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_comm]
  · change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [localLiftA_swap]

end LeftTemporalSplitting


section TwoSidedTemporal

private theorem pure_spectator_projectors (ctx : QuantumContext B)
    (A : CMatrix Qubit Qubit) (hA : A.PosSemidef) (v : Qubit → ℂ)
    (hω : ctx.ω.matrix = A ⊗ₖ Matrix.vecMulVec v (star v)) :
    LinearIndependent ℂ (fun z : Qubit × Unit =>
      ctx.LB z.1 ^ (1 : ℕ) * Matrix.vecMulVec v (star v) * (ctx.LB z.1 ^ (1 : ℕ))ᴴ) := by
  let w (c : Qubit) := (ctx.LB c) *ᵥ v
  have hw : LinearIndependent ℂ w := pure_spectator_branch_rays ctx A hA v hω
  have hp := rank_one_family_independent w (fun i => star (w i))
    hw (fun i => star_ne_zero.mpr (hw.ne_zero i))
  have hf : Function.Injective (Prod.fst : Qubit × Unit → Qubit) := by
    rintro ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩ h
    exact Prod.ext h rfl
  simpa only [Function.comp_def, w, pow_one, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec] using hp.comp _ hf

/-- A pure spectator gives order-by-order output annihilation for every active
site-A letter and its adjoint. The no-same-ray hypothesis supplies independence
of the two transported spectator projectors. -/
theorem ctx_localLiftA_pure_spectator_left_temporal_split (ctx : QuantumContext B)
    (A : CMatrix Qubit Qubit) (hA : A.PosSemidef) (v : Qubit → ℂ)
    (hω : ctx.ω.matrix = A ⊗ₖ Matrix.vecMulVec v (star v))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    ∀ c, localOrderReadout g A X c = 0 ∧ localOrderReadout gᴴ A X c = 0 := by
  have hSum : ctx.ω.matrix = ∑ _ : Unit, A ⊗ₖ Matrix.vecMulVec v (star v) := by
    simpa using hω
  have hInd := pure_spectator_projectors ctx A hA v hω
  have hg' : localLiftA gᴴ ∈ ctx.G := by
    rw [← localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  intro c
  exact ⟨ctx_localLiftA_left_temporal_spectator_split ctx _ _ hSum g hg 1 hInd X hX c (),
    ctx_localLiftA_left_temporal_spectator_split ctx _ _ hSum gᴴ hg' 1 hInd X hX c ()⟩

/-- Type-I output-order splitting with site A pure and site B active. -/
theorem ctx_localLiftB_pure_spectator_left_temporal_split (ctx : QuantumContext B)
    (A : CMatrix Qubit Qubit) (hA : A.PosSemidef) (v : Qubit → ℂ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec v (star v) ⊗ₖ A)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    ∀ c, localOrderReadout g A X c = 0 ∧ localOrderReadout gᴴ A X c = 0 := by
  apply ctx_localLiftA_pure_spectator_left_temporal_split ctx.swap A hA v _ g _ X
    (shadowKernel_swap ctx X hX)
  · change swapPathMatrix ctx.ω.matrix = _
    rw [hω, swapPathMatrix_kronecker]
  · change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [localLiftA_swap]

private theorem temporalInput_spectator_sum {I : Type*} [Fintype I]
    (ctx : QuantumContext B) (n : ℕ) (A S : I → CMatrix Qubit Qubit)
    (hω : ctx.ω.matrix = ∑ r, A r ⊗ₖ S r) (X : CMatrix (M B) (M B)) :
    temporalInput ctx n X = ∑ z : (Qubit × Qubit) × I,
      ((ctx.LA z.1.1 ^ n * A z.2 * (ctx.LA z.1.2 ^ n)ᴴ) ⊗ₖ
        (ctx.LB z.1.1 ^ n * S z.2 * (ctx.LB z.1.2 ^ n)ᴴ)) ⊗ₖ
          orderedProbe X z.1.1 z.1.2 := by
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single (i.1,j.1)]
  · simp only [temporalInput, Matrix.of_apply, hω, tensor_power, Matrix.conjTranspose_kronecker,
      Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.sum_apply,
      orderedProbe, eq_self, and_self, if_true, Matrix.kroneckerMap_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro r _ hr
    have hh : ¬ (i.1 = r.1 ∧ j.1 = r.2) := fun h => hr (Prod.ext h.1.symm h.2.symm)
    simp [orderedProbe, Matrix.kroneckerMap_apply, hh]
  · simp

/-- The exact joint input and output order equation for a two-sided temporal
word. It applies to arbitrary local letters and any finite tensor decomposition
of the matter input. Each spectator factor carries both temporal transports. -/
theorem ctx_localLiftA_two_sided_temporal (ctx : QuantumContext B)
    {I : Type*} [Fintype I] (A S : I → CMatrix Qubit Qubit)
    (hω : ctx.ω.matrix = ∑ r, A r ⊗ₖ S r)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (left right : ℕ) (X : CMatrix (Qubit × B) (Qubit × B))
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (∑ c : Qubit, ∑ z : (Qubit × Qubit) × I,
      (ctx.LA c ^ left *
        localOrderReadout g (ctx.LA z.1.1 ^ right * A z.2 * (ctx.LA z.1.2 ^ right)ᴴ)
          (orderedProbe X z.1.1 z.1.2) c * (ctx.LA c ^ left)ᴴ) ⊗ₖ
      (ctx.LB c ^ left *
        (ctx.LB z.1.1 ^ right * S z.2 * (ctx.LB z.1.2 ^ right)ᴴ) * (ctx.LB c ^ left)ᴴ)) = 0 := by
  let Y := localLiftA g * temporalInput ctx right X * (localLiftA g)ᴴ
  have h := (ctx_temporal_input_annihilation ctx right _
    (ctx.hG_mul _ (temporal_pow_mem ctx left) _ hg) X hX).1
  have hConj : partialTraceRight (D ctx ^ left * Y * (D ctx ^ left)ᴴ) = 0 := by
    simpa only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  have hsum : (∑ c : Qubit, (L ctx c ^ left) * orderMatter Y c * (L ctx c ^ left)ᴴ) = 0 := by
    simpa only [Fin.sum_univ_two, partialTrace_orderMatter, orderMatter_temporal_conj] using hConj
  have he (c : Qubit) : orderMatter Y c =
      ∑ z : (Qubit × Qubit) × I,
        localOrderReadout g (ctx.LA z.1.1 ^ right * A z.2 * (ctx.LA z.1.2 ^ right)ᴴ)
          (orderedProbe X z.1.1 z.1.2) c ⊗ₖ
          (ctx.LB z.1.1 ^ right * S z.2 * (ctx.LB z.1.2 ^ right)ᴴ) := by
    dsimp only [Y]
    rw [temporalInput_spectator_sum ctx right A S hω, orderMatter_liftA_sum_terms]
  simpa only [he, L, tensor_power, Matrix.conjTranspose_kronecker, Matrix.mul_sum,
    Matrix.sum_mul, ← Matrix.mul_kronecker_mul] using hsum

/-- Site-B version of the joint input and output order equation. -/
theorem ctx_localLiftB_two_sided_temporal (ctx : QuantumContext B)
    {I : Type*} [Fintype I] (A S : I → CMatrix Qubit Qubit)
    (hω : ctx.ω.matrix = ∑ r, S r ⊗ₖ A r)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (left right : ℕ) (X : CMatrix (Qubit × B) (Qubit × B))
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (∑ c : Qubit, ∑ z : (Qubit × Qubit) × I,
      (ctx.LB c ^ left *
        localOrderReadout g (ctx.LB z.1.1 ^ right * A z.2 * (ctx.LB z.1.2 ^ right)ᴴ)
          (orderedProbe X z.1.1 z.1.2) c * (ctx.LB c ^ left)ᴴ) ⊗ₖ
      (ctx.LA c ^ left *
        (ctx.LA z.1.1 ^ right * S z.2 * (ctx.LA z.1.2 ^ right)ᴴ) * (ctx.LA c ^ left)ᴴ)) = 0 := by
  apply ctx_localLiftA_two_sided_temporal ctx.swap A S _ g _ left right X
    (shadowKernel_swap ctx X hX)
  · change swapPathMatrix ctx.ω.matrix = _
    rw [hω]
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [swapPathMatrix, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_comm]
  · change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [localLiftA_swap]

end TwoSidedTemporal

section TwoSiteComposition

/-- A mediator block of a single-site letter, acting on its active matter qubit. -/
def localLetterBlock {N : Type*} (g : CMatrix (Qubit × N) (Qubit × N)) (i j : N) :
    CMatrix Qubit Qubit :=
  g.submatrix (fun a => (a,i)) (fun b => (b,j))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem liftA_matterBlock (g : CMatrix (Qubit × M B) (Qubit × M B)) (i j : M B) :
    matterBlock (localLiftA g) i j =
      localLetterBlock g i j ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  by_cases he : b = b' <;> simp [matterBlock, localLetterBlock, Matrix.kroneckerMap_apply, he]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem liftB_matterBlock (h : CMatrix (Qubit × M B) (Qubit × M B)) (i j : M B) :
    matterBlock (localLiftB h) i j =
      (1 : CMatrix Qubit Qubit) ⊗ₖ localLetterBlock h i j := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  by_cases he : a = a' <;> simp [matterBlock, localLetterBlock, Matrix.kroneckerMap_apply, he]

omit [DecidableEq B] [Nonempty B] in
private theorem pair_letter_matterBlock
    (g h : CMatrix (Qubit × M B) (Qubit × M B)) (m i : M B) :
    matterBlock (localLiftA g * localLiftB h) m i =
      ∑ k : M B, localLetterBlock g m k ⊗ₖ localLetterBlock h k i := by
  rw [matterBlock_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [liftA_matterBlock, liftB_matterBlock, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

omit [Nonempty B] in
/-- The matrix-unit readout of two letters on opposite sites retains both
intermediate mediator labels. The left letter acts at A after the right
letter acts at B. -/
theorem localLiftAB_unit_readout
    (g h : CMatrix (Qubit × M B) (Qubit × M B)) (A S : CMatrix Qubit Qubit)
    (i j : M B) :
    let W := localLiftA g * localLiftB h
    partialTraceRight (W * ((A ⊗ₖ S) ⊗ₖ matUnit i j) * Wᴴ) =
      ∑ m : M B, ∑ k : M B, ∑ l : M B,
        (localLetterBlock g m k * A * (localLetterBlock g m l)ᴴ) ⊗ₖ
          (localLetterBlock h k i * S * (localLetterBlock h l j)ᴴ) := by
  intro W
  have hAdj (m : M B) : matterBlock Wᴴ j m = (matterBlock W m j)ᴴ := by
    ext a b
    rfl
  have hLeft (m d : M B) : matterBlock (W * ((A ⊗ₖ S) ⊗ₖ matUnit i j)) m d =
      if d = j then matterBlock W m i * (A ⊗ₖ S) else 0 := by
    rw [matterBlock_mul]
    simp only [matterBlock_kronecker]
    rw [Finset.sum_eq_single i]
    · by_cases hd : d = j <;> simp [matUnit, hd]
    · intro k _ hk
      simp [matUnit, hk]
    · simp
  have hOut (m : M B) :
      matterBlock (W * ((A ⊗ₖ S) ⊗ₖ matUnit i j) * Wᴴ) m m =
        ∑ k : M B, ∑ l : M B,
          (localLetterBlock g m k * A * (localLetterBlock g m l)ᴴ) ⊗ₖ
            (localLetterBlock h k i * S * (localLetterBlock h l j)ᴴ) := by
    rw [matterBlock_mul, Finset.sum_eq_single j]
    · rw [hLeft, if_pos rfl, hAdj]
      simp only [W, pair_letter_matterBlock, Matrix.conjTranspose_sum, Matrix.sum_mul,
        Matrix.mul_sum, Matrix.conjTranspose_kronecker]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    · intro k _ hk
      simp [hLeft, hk]
    · simp
  ext a b
  simp only [partialTraceRight, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro m _
  simpa only [matterBlock, Matrix.submatrix_apply, Matrix.sum_apply] using
    congrFun (congrFun (hOut m) a) b

/-- The mixed two-letter constraint on every invisible matrix unit. It includes
arbitrary finite decompositions of the source, in particular the two rank-one
product terms of Type II. -/
theorem ctx_localLiftAB_unit_contraction (ctx : QuantumContext B)
    {I : Type*} [Fintype I] (A S : I → CMatrix Qubit Qubit)
    (hω : ctx.ω.matrix = ∑ r, A r ⊗ₖ S r)
    (g h : CMatrix (Qubit × M B) (Qubit × M B))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (i j : M B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j)) :
    (∑ r : I, ∑ m : M B, ∑ k : M B, ∑ l : M B,
      (localLetterBlock g m k * A r * (localLetterBlock g m l)ᴴ) ⊗ₖ
        (localLetterBlock h k i * S r * (localLetterBlock h l j)ᴴ)) = 0 := by
  let W := localLiftA g * localLiftB h
  have hz := (ctx.hAnn W (ctx.hG_mul _ hg _ hh) _ hX).1
  have hk : ctx.ω.matrix ⊗ₖ matUnit i j = ∑ r : I, (A r ⊗ₖ S r) ⊗ₖ matUnit i j := by
    rw [hω]
    ext a b
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [hk, Matrix.mul_sum, Matrix.sum_mul, partialTrace_linear_sum] at hz
  simpa only [W, localLiftAB_unit_readout] using hz

/-- Two opposite-site letters must annul the sum of their intermediate
mediator contractions on every kernel probe. In particular this tests
the edge phase and the edge-ratio probes, as well as invisible units. -/
theorem ctx_localLiftAB_kernel_contraction (ctx : QuantumContext B)
    {I : Type*} [Fintype I] (A S : I → CMatrix Qubit Qubit)
    (hω : ctx.ω.matrix = ∑ r, A r ⊗ₖ S r)
    (g h : CMatrix (Qubit × M B) (Qubit × M B))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (X : CMatrix (M B) (M B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (∑ r : I, ∑ i : M B, ∑ j : M B, X i j •
      (∑ m : M B, ∑ k : M B, ∑ l : M B,
      (localLetterBlock g m k * A r * (localLetterBlock g m l)ᴴ) ⊗ₖ
        (localLetterBlock h k i * S r * (localLetterBlock h l j)ᴴ))) = 0 := by
  let W := localLiftA g * localLiftB h
  let F (R : CMatrix Path Path) : CMatrix (M B) (M B) →ₗ[ℂ] CMatrix Path Path :=
    { toFun := fun Y => partialTraceRightLinear (M B) (W * (R ⊗ₖ Y) * Wᴴ)
      map_add' := by
        intro Y Z
        simp only [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := by
        intro c Y
        simp only [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul]
        rfl }
  have hk : ctx.ω.matrix ⊗ₖ X = ∑ r : I, (A r ⊗ₖ S r) ⊗ₖ X := by
    rw [hω]
    ext a b
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  have hz := (ctx.hAnn W (ctx.hG_mul _ hg _ hh) X hX).1
  rw [hk, Matrix.mul_sum, Matrix.sum_mul, partialTrace_linear_sum] at hz
  have hRead (r : I) :
      partialTraceRight (W * ((A r ⊗ₖ S r) ⊗ₖ X) * Wᴴ) =
        ∑ i : M B, ∑ j : M B, X i j •
        (∑ m : M B, ∑ k : M B, ∑ l : M B,
          (localLetterBlock g m k * A r * (localLetterBlock g m l)ᴴ) ⊗ₖ
            (localLetterBlock h k i * S r * (localLetterBlock h l j)ᴴ)) := by
    have he := congrArg (F (A r ⊗ₖ S r)) (matrix_unit_expansion X)
    simp only [map_sum, map_smul] at he
    change partialTraceRight (W * ((A r ⊗ₖ S r) ⊗ₖ X) * Wᴴ) =
      ∑ i : M B, ∑ j : M B, X i j •
        partialTraceRight (W * ((A r ⊗ₖ S r) ⊗ₖ matUnit i j) * Wᴴ) at he
    simpa only [W, localLiftAB_unit_readout] using he
  simpa only [hRead] using hz

end TwoSiteComposition

section OrderPermutingWords

open HeadlineShadowGQuantumB2R12PairsD2 (IsComponentMonomial localCircuit_componentMonomial)
open private effect_zero_of_output_column_zero
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs

/-- Uniform physical order permutations exclude strict B2 in a literal
four-label quantum model. The letters may mix the two bus labels within the
destination order, with arbitrary matter dependence. -/
theorem native_order_permuting_word_isDiagonalB1 (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Qubit) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (word : List (LocalLetter Qubit)) (hWord : localCircuit word = ctx.T)
    (hLetter : ∀ l ∈ word, IsComponentMonomial (Prod.fst : Qubit × Qubit → Qubit) l.toMatrix) :
    IsDiagonalB1 ctx := by
  obtain ⟨π, hπ⟩ := localCircuit_componentMonomial
    (Prod.fst : Qubit × Qubit → Qubit) word hLetter
  rw [hWord] at hπ
  have hzero (k j : Labels) (hk : k.1 ≠ π j.1) (p q : Path) :
      (ctx.T * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Labels Labels))) (p,k) (q,j) = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    rintro ⟨r,l⟩ _
    by_cases hl : l = j
    · subst l
      rw [hπ p r k j hk, zero_mul]
    · simp [Matrix.kroneckerMap_apply, hl]
  apply (isDiagonalB1_iff_effects_diag ctx).mpr
  intro k i j hij
  by_cases hOrd : i.1 = j.1
  · have hX := native_same_order_unit_in_kernel kappa m hB hG hBg e hOrder ctx hω hT i j hij hOrd
    have hz := (ctx.hAnn ctx.T ctx.hT_mem _ hX).2 k
    simpa only [trace_mul_unit] using hz
  · by_cases hk : k.1 = π j.1
    · have hi : k.1 ≠ π i.1 := fun he => hOrd (π.injective (he.symm.trans hk))
      have hh := effect_zero_of_output_column_zero ctx.ω.matrix ctx.T k j i (hzero k i hi)
      have hHerm := compressedEffect_isHermitian ctx.ω.matrix ctx.ω.positive.isHermitian ctx.T k
      have he := congrFun (congrFun hHerm.eq i) j
      rw [Matrix.conjTranspose_apply, hh, star_zero] at he
      exact he.symm
    · exact effect_zero_of_output_column_zero ctx.ω.matrix ctx.T k i j (hzero k j hk)

end OrderPermutingWords

section MatterFrame

open HeadlineShadowGQuantumB2R12PairsD2 (partialTranspose_posSemidef_of_conj_local)

omit [Nonempty B] in
private theorem localCircuit_rotate_B
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (word : List (LocalLetter B)) :
    let V := U ⊗ₖ (1 : CMatrix (M B) (M B))
    let P := ((1 : CMatrix Qubit Qubit) ⊗ₖ U) ⊗ₖ (1 : CMatrix (M B) (M B))
    let rotate : LocalLetter B → LocalLetter B := fun l => match l with
      | .siteA g => .siteA g
      | .siteB g => .siteB (V * g * Vᴴ)
    localCircuit (word.map rotate) * P = P * localCircuit word := by
  intro V P rotate
  have hV : Vᴴ * V = 1 := by
    rw [show V = U ⊗ₖ (1 : CMatrix (M B) (M B)) from rfl,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hU, Matrix.one_mul, Matrix.one_kronecker_one]
  have hP : localLiftB V = P := localLiftB_kronecker U _
  have hl (l : LocalLetter B) : (rotate l).toMatrix * P = P * l.toMatrix := by
    cases l with
    | siteA g => exact localLiftA_comm_siteB g U
    | siteB g =>
      change localLiftB (V * g * Vᴴ) * P = P * localLiftB g
      rw [← hP, localLiftB_mul (V * g * Vᴴ) V,
        Matrix.mul_assoc (V * g), hV, Matrix.mul_one, localLiftB_mul V g]
  induction word with
  | nil => simp [localCircuit]
  | cons l s ih =>
    simp only [List.map_cons, localCircuit]
    rw [Matrix.mul_assoc, hl, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

omit [Nonempty B] in
/-- Theorem 11A in any site-B frame, for arbitrary circuit depth and
arbitrary site-A letters. A site-B letter may also interchange the
two sectors uniformly. -/
theorem oneSite_B_frame_word_ppt (ω : CMatrix Path Path) (hω : ω.PosSemidef)
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (hDiag : ∀ (a a' b b' : Qubit), b ≠ b' →
      (((1 : CMatrix Qubit Qubit) ⊗ₖ U) * ω * ((1 : CMatrix Qubit Qubit) ⊗ₖ U)ᴴ)
        (a,b) (a',b') = 0)
    (word : List (LocalLetter B))
    (hWord : ∀ g, LocalLetter.siteB g ∈ word →
      PreservesZOnA ((U ⊗ₖ (1 : CMatrix (M B) (M B))) * g *
        (U ⊗ₖ (1 : CMatrix (M B) (M B)))ᴴ))
    (ρ : CMatrix (M B) (M B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ω ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  let V := U ⊗ₖ (1 : CMatrix (M B) (M B))
  let Q := (1 : CMatrix Qubit Qubit) ⊗ₖ U
  let P := Q ⊗ₖ (1 : CMatrix (M B) (M B))
  let rotate : LocalLetter B → LocalLetter B := fun l => match l with
    | .siteA g => .siteA g
    | .siteB g => .siteB (V * g * Vᴴ)
  let W := localCircuit word
  let W' := localCircuit (word.map rotate)
  have hMove : W' * P = P * W := localCircuit_rotate_B U hU word
  have hMoveAdj : Pᴴ * W'ᴴ = Wᴴ * Pᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hMove
  have hGate : ∀ g, LocalLetter.siteB g ∈ word.map rotate → PreservesZOnA g := by
    intro g hg
    obtain ⟨l, hl, he⟩ := List.mem_map.mp hg
    cases l with
    | siteA u => simp [rotate] at he
    | siteB u =>
      simp only [rotate, LocalLetter.siteB.injEq] at he
      rw [← he]
      exact hWord u hl
  have hConj : P * (ω ⊗ₖ ρ) * Pᴴ = (Q * ω * Qᴴ) ⊗ₖ ρ := by
    dsimp only [P]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have he : W' * ((Q * ω * Qᴴ) ⊗ₖ ρ) * W'ᴴ =
      P * (W * (ω ⊗ₖ ρ) * Wᴴ) * Pᴴ := by
    rw [← hConj]
    calc
      _ = (W' * P) * (ω ⊗ₖ ρ) * (Pᴴ * W'ᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hMove, hMoveAdj]; simp only [Matrix.mul_assoc]
  have hSep := oneSite_Z_invariance_B_sep (Q * ω * Qᴴ)
    (hω.mul_mul_conjTranspose_same Q) hDiag (word.map rotate) hGate ρ hρ
  have hPT := isPSDProductSum_ppt hSep
  change (Classification.partialTranspose (partialTraceRight (W' * _ * W'ᴴ))).PosSemidef at hPT
  rw [he] at hPT
  have ht := HeadlineShadowGQFTExclusion.partialTraceRight_conj_left Q Qᴴ (W * (ω ⊗ₖ ρ) * Wᴴ)
  simp only [P, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at hPT
  rw [ht] at hPT
  exact partialTranspose_posSemidef_of_conj_local _ 1 U (by simp) hU hPT

private theorem reindex_B_frame {N N' : Type*} [Fintype N] [DecidableEq N]
    [Fintype N'] [DecidableEq N'] (e : N ≃ N')
    (U : CMatrix Qubit Qubit) (g : CMatrix (Qubit × N) (Qubit × N))
    (h : PreservesZOnA ((U ⊗ₖ (1 : CMatrix N N)) * g * (U ⊗ₖ (1 : CMatrix N N))ᴴ)) :
    PreservesZOnA ((U ⊗ₖ (1 : CMatrix N' N')) *
      g.submatrix (Equiv.prodCongr (Equiv.refl Qubit) e.symm)
        (Equiv.prodCongr (Equiv.refl Qubit) e.symm) * (U ⊗ₖ (1 : CMatrix N' N'))ᴴ) := by
  let f := Equiv.prodCongr (Equiv.refl Qubit) e.symm
  have hRot : (U ⊗ₖ (1 : CMatrix N N)).submatrix f f = U ⊗ₖ (1 : CMatrix N' N') := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp [f, Matrix.kroneckerMap_apply, Matrix.one_apply]
  obtain ⟨π, hπ⟩ := h
  refine ⟨π, fun a b i j hab => ?_⟩
  have he := hπ a b (e.symm i) (e.symm j) hab
  change (((U ⊗ₖ (1 : CMatrix N N)) * g * (U ⊗ₖ (1 : CMatrix N N))ᴴ).submatrix f f)
    (a,i) (b,j) = 0 at he
  rw [← Matrix.submatrix_mul_equiv _ _ f f f, ← Matrix.submatrix_mul_equiv _ _ f f f,
    ← Matrix.conjTranspose_submatrix, hRot] at he
  exact he

/-- Literal native output PPT in a common site-B frame. The frame
diagonalizes site B in the input and the actual native site-B letters
preserve its sectors. This holds at every shared bus size. -/
theorem quantum_model_B_frame_ppt (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (hDiag : ∀ a a' b b' : Qubit, b ≠ b' →
      (((1 : CMatrix Qubit Qubit) ⊗ₖ U) * m.point.matter.matrix *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ U)ᴴ) (a,b) (a',b') = 0)
    (hFrame : ∀ c ∈ m.core.word, m.core.alphabet.lab c = .b →
      let V := U ⊗ₖ (1 : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))
      PreservesZOnA (V * m.core.alphabet.operation c * Vᴴ)) :
    (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
  obtain ⟨rest, hrest, e, ctx, _, hOrder, hMatter, _, _, hT, hOut⟩ :=
    native_extract_context_with_layout kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  let mkLetter : Fin m.core.primitiveCount → LocalLetter (Fin rest) := fun c =>
    let f := Equiv.prodCongr (Equiv.refl Qubit) e.symm
    let g := (m.core.alphabet.operation c).submatrix f f
    match m.core.alphabet.lab c with
    | .a => .siteA g
    | .b => .siteB g
  have hLetter (c : Fin m.core.primitiveCount) : (mkLetter c).toMatrix = reindexedCircuit m e [c] := by
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩
    dsimp only [mkLetter]
    simp only [reindexedCircuit, ProcessEmbedding.circuit, Matrix.one_mul,
      ProcessEmbedding.globalOperation]
    cases m.core.alphabet.lab c <;>
      simp [LocalLetter.toMatrix, localLiftA, localLiftB, agLayout, bgLayout,
        Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hCirc (word : List (Fin m.core.primitiveCount)) :
      localCircuit (word.map mkLetter) = reindexedCircuit m e word := by
    induction word with
    | nil => simp only [List.map_nil, localCircuit, reindexedCircuit_nil]
    | cons c tail ih =>
      rw [List.map_cons, localCircuit, ih, hLetter,
        show c :: tail = [c] ++ tail from rfl, reindexedCircuit_append]
  have hWord (g) (hg : LocalLetter.siteB g ∈ m.core.word.map mkLetter) :
      PreservesZOnA ((U ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * g *
        (U ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)))ᴴ) := by
    obtain ⟨c, hc, hcg⟩ := List.mem_map.mp hg
    cases hLab : m.core.alphabet.lab c with
    | a => simp [mkLetter, hLab] at hcg
    | b =>
      simp only [mkLetter, hLab, LocalLetter.siteB.injEq] at hcg
      rw [← hcg]
      exact reindex_B_frame e U _ (hFrame c hc hLab)
  have hZ (a a' b b' : Qubit) (hb : b ≠ b') :
      (((1 : CMatrix Qubit Qubit) ⊗ₖ U) * ctx.ω.matrix *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ U)ᴴ) (a,b) (a',b') = 0 := by
    rw [hMatter]
    exact hDiag a a' b b' hb
  rw [← hOut, hT, ← hCirc]
  exact oneSite_B_frame_word_ppt ctx.ω.matrix ctx.ω.positive U hU hZ _ hWord _
    (m.point.mediator.reindex e).positive

/-- Type-I native PPT when the actual site-B letters preserve a fixed
eigenframe of the mixed site-B input. -/
theorem quantum_model_typeI_B_frame_ppt (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (v : Qubit → ℂ) (τ U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (hω : m.point.matter.matrix = Matrix.vecMulVec v (star v) ⊗ₖ τ)
    (hDiag : ∀ b b' : Qubit, b ≠ b' → (U * τ * Uᴴ) b b' = 0)
    (hFrame : ∀ c ∈ m.core.word, m.core.alphabet.lab c = .b →
      let V := U ⊗ₖ (1 : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))
      PreservesZOnA (V * m.core.alphabet.operation c * Vᴴ)) :
    (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
  apply quantum_model_B_frame_ppt kappa m hB hG hBg U hU _ hFrame
  intro a a' b b' hb
  rw [hω, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  simp [Matrix.kroneckerMap_apply, hDiag b b' hb]

/-- Exclusion at the native GIE threshold under the common site-B frame
hypothesis. -/
theorem quantum_model_typeI_B_frame_not_gie (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (v : Qubit → ℂ) (τ U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (hω : m.point.matter.matrix = Matrix.vecMulVec v (star v) ⊗ₖ τ)
    (hDiag : ∀ b b' : Qubit, b ≠ b' → (U * τ * Uᴴ) b b' = 0)
    (hFrame : ∀ c ∈ m.core.word, m.core.alphabet.lab c = .b →
      let V := U ⊗ₖ (1 : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))
      PreservesZOnA (V * m.core.alphabet.operation c * Vᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  not_gie_of_ppt m (quantum_model_typeI_B_frame_ppt kappa m hB hG hBg v τ U hU hω hDiag hFrame)

end MatterFrame

section TypeICrossOrder

/-- Each native cross-order matrix unit is individually tested by the
right-temporal site-B readout against its twisted active state. -/
theorem native_typeI_siteB_temporal_cross_units (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Qubit) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (τ : CMatrix Qubit Qubit) (hτ : τ.PosSemidef) (u : Qubit → ℂ)
    (hProd : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (g : CMatrix (Qubit × (Qubit × Qubit)) (Qubit × (Qubit × Qubit))) (hg : localLiftB g ∈ ctx.G)
    (i j : Qubit × Qubit) (hij : i.1 ≠ j.1) :
    localLetterReadout g (ctx.LB i.1 * τ * (ctx.LB j.1)ᴴ) (matUnit i j) = 0 ∧
      localLetterReadout gᴴ (ctx.LB i.1 * τ * (ctx.LB j.1)ᴴ) (matUnit i j) = 0 := by
  obtain ⟨X, hX, hBlock, _⟩ := native_cross_order_probe_extension kappa m hB hG hBg
    e hOrder ctx hω hT i j hij
  simpa only [hBlock] using ctx_localLiftB_pure_spectator_temporal_split
    ctx τ hτ u hProd g hg X hX i.1 j.1

/-- A spectator functional that distinguishes a selected cross-order block
of the two-sided temporal equation gives a single-output-order test of the
corresponding matrix unit. Only the four opposite-order factors enter
the functional hypothesis. -/
theorem native_typeI_siteB_cross_unit_of_spectator_functional
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Qubit × Qubit) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (τ : CMatrix Qubit Qubit) (u : Qubit → ℂ)
    (hProd : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (g : CMatrix (Qubit × (Qubit × Qubit)) (Qubit × (Qubit × Qubit))) (hg : localLiftB g ∈ ctx.G)
    (i j : Qubit × Qubit) (hij : i.1 ≠ j.1) (c₀ : Qubit) (left : ℕ)
    (φ : CMatrix Qubit Qubit →ₗ[ℂ] ℂ)
    (hφ : ∀ c d f : Qubit, d ≠ f →
      φ (ctx.LA c ^ left * (ctx.LA d * Matrix.vecMulVec u (star u) * (ctx.LA f)ᴴ) *
        (ctx.LA c ^ left)ᴴ) = if c = c₀ ∧ d = i.1 ∧ f = j.1 then 1 else 0) :
    localOrderReadout g (ctx.LB i.1 * τ * (ctx.LB j.1)ᴴ) (matUnit i j) c₀ = 0 := by
  obtain ⟨X, hX, hBlock, hDiag⟩ := native_cross_order_probe_extension kappa m hB hG hBg
    e hOrder ctx hω hT i j hij
  let S := Matrix.vecMulVec u (star u)
  let P (c : Qubit) := ctx.LB c ^ left
  let A (c d f : Qubit) :=
    P c * localOrderReadout g (ctx.LB d * τ * (ctx.LB f)ᴴ) (orderedProbe X d f) c * (P c)ᴴ
  let V (c d f : Qubit) := ctx.LA c ^ left * (ctx.LA d * S * (ctx.LA f)ᴴ) * (ctx.LA c ^ left)ᴴ
  have hSum : ctx.ω.matrix = ∑ _ : Unit, S ⊗ₖ τ := by simpa using hProd
  have h := ctx_localLiftB_two_sided_temporal ctx (fun _ : Unit => τ) (fun _ => S)
    hSum g hg left 1 X hX
  have hz : (∑ c : Qubit, ∑ d : Qubit, ∑ f : Qubit, A c d f ⊗ₖ V c d f) = 0 := by
    simpa only [A, V, P, Fintype.sum_prod_type, Fintype.sum_unique, pow_one] using h
  have hEmpty (d : Qubit) : orderedProbe X d d = 0 := by
    ext a b
    by_cases he : a.1 = d ∧ b.1 = d
    · simp [orderedProbe, he, hDiag a b (he.1.trans he.2.symm)]
    · simp [orderedProbe, he]
  have hTerm (c d f a b : Qubit) :
      A c d f a b * φ (V c d f) =
        if c = c₀ ∧ d = i.1 ∧ f = j.1 then A c d f a b else 0 := by
    by_cases hd : d = f
    · subst f
      have hn : ¬ (c = c₀ ∧ d = i.1 ∧ d = j.1) := fun he => hij (he.2.1.symm.trans he.2.2)
      simp [A, hEmpty d, localOrderReadout, hn]
    · rw [show φ (V c d f) = _ from hφ c d f hd]
      split <;> simp
  have hOne (a b : Qubit) : A c₀ i.1 j.1 a b = 0 := by
    let slice : CMatrix Path Path →ₗ[ℂ] CMatrix Qubit Qubit :=
      { toFun := fun T => T.submatrix (fun x => (a,x)) (fun x => (b,x))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hh := congrArg (φ.comp slice) hz
    have hSlice (c d f : Qubit) : slice (A c d f ⊗ₖ V c d f) = A c d f a b • V c d f := by
      ext p q
      rfl
    simp only [map_sum, LinearMap.comp_apply, hSlice, map_smul, smul_eq_mul, map_zero, hTerm] at hh
    simp_rw [ite_and] at hh
    simpa using hh
  have ha : A c₀ i.1 j.1 = 0 := funext fun a => funext fun b => hOne a b
  have hu : (P c₀)ᴴ * P c₀ = 1 := paired_power_cancellation (ctx.LB c₀) (ctx.hLB_unit c₀).1 left
  have hb := congrArg (fun Z => (P c₀)ᴴ * Z * P c₀) ha
  dsimp only at hb
  rw [Matrix.mul_zero, Matrix.zero_mul] at hb
  calc
    _ = ((P c₀)ᴴ * P c₀) *
        localOrderReadout g (ctx.LB i.1 * τ * (ctx.LB j.1)ᴴ) (matUnit i j) c₀ *
        ((P c₀)ᴴ * P c₀) := by rw [hu, Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by simpa only [A, hBlock, Matrix.mul_assoc] using hb

end TypeICrossOrder

section PauliPopulation

open HeadlineShadowGQuantumB2R12PairsD2 (pauli4 pauliI pauliX pauliY pauliZ)
open private outputProj traceMatter effect_eq_traceMatter from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs

private abbrev PauliPair := Fin 4 × Fin 4

private def pairPauli (p : PauliPair) : CMatrix Labels Labels :=
  pauli4 p.1 ⊗ₖ pauli4 p.2

/-- Conjugation by the adjoint of a four-qubit circuit sends every tensor
Pauli to a scalar multiple of a tensor Pauli. For a unitary this is the
Clifford normalizer condition. -/
def NormalizesFourQubitPaulis (W : CMatrix (Whole Labels) (Whole Labels)) : Prop :=
  ∀ p q : PauliPair, ∃ (z : ℂ) (p' q' : PauliPair),
    Wᴴ * (pairPauli p ⊗ₖ pairPauli q) * W = z • (pairPauli p' ⊗ₖ pairPauli q')

private theorem pauliNormalizer_one :
    NormalizesFourQubitPaulis (1 : CMatrix (Whole Labels) (Whole Labels)) := by
  intro p q
  exact ⟨1,p,q,by simp⟩

private theorem pauliNormalizer_mul {U V : CMatrix (Whole Labels) (Whole Labels)}
    (hU : NormalizesFourQubitPaulis U) (hV : NormalizesFourQubitPaulis V) :
    NormalizesFourQubitPaulis (U * V) := by
  intro p q
  obtain ⟨a,r,s,h₁⟩ := hU p q
  obtain ⟨b,t,u,h₂⟩ := hV r s
  refine ⟨a * b,t,u,?_⟩
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Vᴴ * (Uᴴ * (pairPauli p ⊗ₖ pairPauli q) * U) * V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h₁, Matrix.mul_smul, Matrix.smul_mul, h₂, smul_smul]

/-- The Pauli normalizer condition propagates through local circuits of
arbitrary depth. -/
theorem localCircuit_normalizes_four_qubit_paulis (word : List (LocalLetter Qubit))
    (hWord : ∀ l ∈ word, NormalizesFourQubitPaulis l.toMatrix) :
    NormalizesFourQubitPaulis (localCircuit word) := by
  induction word with
  | nil => exact pauliNormalizer_one
  | cons l rest ih =>
    exact pauliNormalizer_mul (ih fun k hk => hWord k (List.mem_cons_of_mem l hk))
      (hWord l List.mem_cons_self)

private def pulledPopulation (ctx : QuantumContext Qubit) :
    CMatrix (Whole Labels) (Whole Labels) →ₗ[ℂ] CMatrix Labels Labels where
  toFun P := traceMatter (ctx.Tᴴ * P * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : CMatrix Labels Labels)))
  map_add' P Q := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    ext i j
    simp [traceMatter, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    ext i j
    simp [traceMatter, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private def walshPauli (r : Labels) : PauliPair :=
  (if r.1 = 0 then 0 else 3, if r.2 = 0 then 0 else 3)

private theorem pairPauli_diagonal_of_factors (a b : Fin 4)
    (ha : ∀ i j : Qubit, i ≠ j → pauli4 a i j = 0)
    (hb : ∀ i j : Qubit, i ≠ j → pauli4 b i j = 0) :
    ∀ i j : Labels, i ≠ j → pairPauli (a,b) i j = 0 := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  change pauli4 a i j * pauli4 b k l = 0
  by_cases hij : i = j
  · rw [hb k l (fun hkl => h (Prod.ext hij hkl)), mul_zero]
  · rw [ha i j hij, zero_mul]

private theorem walsh_factor_diagonal (a i j : Qubit) (h : i ≠ j) :
    pauli4 (if a = 0 then 0 else 3) i j = 0 := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp_all [pauli4, pauliI, pauliZ]

private theorem walshPauli_diagonal (r : Labels) :
    ∀ i j : Labels, i ≠ j → pairPauli (walshPauli r) i j = 0 :=
  pairPauli_diagonal_of_factors _ _ (walsh_factor_diagonal r.1) (walsh_factor_diagonal r.2)

private theorem lifted_diagonal_eq_population_sum (Q : CMatrix Labels Labels)
    (hQ : ∀ i j, i ≠ j → Q i j = 0) :
    ((1 : CMatrix Path Path) ⊗ₖ Q) = ∑ k : Labels, Q k k • outputProj k := by
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst j
      simp [outputProj, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    · simp [outputProj, Matrix.kroneckerMap_apply, Matrix.smul_apply, hij, hQ i j hij]
  · intro k _ hi
    simp [outputProj, Matrix.kroneckerMap_apply, Matrix.smul_apply, hi]
  · simp

private theorem walsh_population_expansion (k : Labels) :
    (outputProj k : CMatrix (Whole Labels) (Whole Labels)) =
      (1 / 4 : ℂ) • ∑ r : Labels, pairPauli (walshPauli r) k k •
        ((1 : CMatrix Path Path) ⊗ₖ pairPauli (walshPauli r)) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hp : p = q
  · subst q
    by_cases he : i = j
    · subst j
      rcases k with ⟨a,b⟩
      rcases i with ⟨c,d⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, outputProj, Matrix.kroneckerMap_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.single_apply, pairPauli,
          walshPauli, pauli4, pauliI, pauliZ]
    · have hh : k = i → k ≠ j := fun h => h.symm ▸ he
      simp [outputProj, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.single_apply, walshPauli_diagonal _ _ _ he]
      exact hh
  · simp [outputProj, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.sum_apply, hp]

private def pauliRow : Fin 4 → Qubit → Qubit
  | 0 => id
  | 1 => fun i => if i = 0 then 1 else 0
  | 2 => fun i => if i = 0 then 1 else 0
  | 3 => id

private theorem pauliRow_nonzero (a : Fin 4) (j : Qubit) :
    pauli4 a (pauliRow a j) j ≠ 0 := by
  fin_cases a
  · change (1 : CMatrix Qubit Qubit) j j ≠ 0
    simp
  · fin_cases j <;> norm_num [pauli4, pauliRow, pauliX]
  · fin_cases j <;> norm_num [pauli4, pauliRow, pauliY, Complex.I_ne_zero]
  · fin_cases j <;> norm_num [pauli4, pauliRow, pauliZ]

private theorem oneQubitPauli_column (a : Fin 4) :
    (∀ i j : Qubit, i ≠ j → pauli4 a i j = 0) ∨ (∀ j : Qubit, pauliRow a j ≠ j) := by
  fin_cases a
  · exact Or.inl (walsh_factor_diagonal 0)
  · right
    intro j
    fin_cases j <;> decide
  · right
    intro j
    fin_cases j <;> decide
  · exact Or.inl (walsh_factor_diagonal 1)

private theorem pairPauli_column (q : PauliPair) (j : Labels) :
    (∀ i k, i ≠ k → pairPauli q i k = 0) ∨
      ∃ i, i ≠ j ∧ pairPauli q i j ≠ 0 := by
  obtain ⟨a,b⟩ := q
  let i : Labels := (pauliRow a j.1, pauliRow b j.2)
  have hn : pairPauli (a,b) i j ≠ 0 :=
    mul_ne_zero (pauliRow_nonzero a j.1) (pauliRow_nonzero b j.2)
  rcases oneQubitPauli_column a with hA | hA
  · rcases oneQubitPauli_column b with hB | hB
    · exact Or.inl (pairPauli_diagonal_of_factors a b hA hB)
    · exact Or.inr ⟨i, fun he => hB j.2 (congrArg Prod.snd he), hn⟩
  · exact Or.inr ⟨i, fun he => hA j.1 (congrArg Prod.fst he), hn⟩

private theorem pulledPopulation_walsh_pauli (ctx : QuantumContext Qubit)
    (hT : NormalizesFourQubitPaulis ctx.T) (r : Labels) :
    ∃ (z : ℂ) (q : PauliPair),
      pulledPopulation ctx ((1 : CMatrix Path Path) ⊗ₖ pairPauli (walshPauli r)) =
        z • pairPauli q := by
  obtain ⟨z,p,q,hN⟩ := hT (0,0) (walshPauli r)
  have hp : pairPauli (0,0) = (1 : CMatrix Path Path) := by
    simp [pairPauli, pauli4, pauliI]
  rw [hp] at hN
  have hF : pulledPopulation ctx ((1 : CMatrix Path Path) ⊗ₖ pairPauli (walshPauli r)) =
      (z * (pairPauli p * ctx.ω.matrix).trace) • pairPauli q := by
    change traceMatter (ctx.Tᴴ * _ * ctx.T * _) = _
    rw [hN, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    ext a b
    simp [traceMatter, Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  exact ⟨_,q,hF⟩

private theorem diagonalB1_of_walsh (ctx : QuantumContext Qubit)
    (hWalsh : ∀ r i l : Labels, i ≠ l →
      pulledPopulation ctx ((1 : CMatrix Path Path) ⊗ₖ pairPauli (walshPauli r)) i l = 0) :
    IsDiagonalB1 ctx := by
  apply (isDiagonalB1_iff_effects_diag ctx).mpr
  intro k i l hil
  rw [effect_eq_traceMatter]
  change pulledPopulation ctx (outputProj k) i l = 0
  rw [walsh_population_expansion k, map_smul, map_sum]
  simp only [map_smul, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hWalsh _ i l hil,
    mul_zero, Finset.sum_const_zero]

/-- A single isolated input label forces a diagonal shadow whenever the
terminal four-qubit unitary normalizes the tensor Paulis. An off-diagonal
mediator Pauli has a nonzero entry in every column, so its coefficient in
each pulled population character must vanish at the isolated label. -/
theorem ctx_pauli_normalizer_isDiagonalB1_of_isolated (ctx : QuantumContext Qubit)
    (hT : NormalizesFourQubitPaulis ctx.T) (j : Labels)
    (hj : ∀ i : Labels, i ≠ j → InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit j i)) :
    IsDiagonalB1 ctx := by
  let P := pulledPopulation ctx
  have hWalsh (r : Labels) (i k : Labels) (hik : i ≠ k) :
      P ((1 : CMatrix Path Path) ⊗ₖ pairPauli (walshPauli r)) i k = 0 := by
    obtain ⟨z,q,hF⟩ := pulledPopulation_walsh_pauli ctx hT r
    change P _ = _ at hF
    rcases pairPauli_column q j with hd | ⟨l,hl,hn⟩
    · simp [hF, hd i k hik]
    · have hz (x : Labels) : compressedEffect ctx.ω.matrix ctx.T x l j = 0 := by
        simpa only [trace_mul_unit] using (ctx.hAnn _ ctx.hT_mem _ (hj l hl)).2 x
      have hEntry : P ((1 : CMatrix Path Path) ⊗ₖ pairPauli (walshPauli r)) l j = 0 := by
        rw [lifted_diagonal_eq_population_sum _ (walshPauli_diagonal r)]
        simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        apply Finset.sum_eq_zero
        intro k _
        have hk : P (outputProj k) l j = 0 := by
          change traceMatter (ctx.Tᴴ * outputProj k * ctx.T * _) l j = 0
          rw [← effect_eq_traceMatter]
          exact hz k
        rw [hk, mul_zero]
      rw [hF, Matrix.smul_apply, smul_eq_mul] at hEntry
      simp [hF, (mul_eq_zero.mp hEntry).resolve_right hn]
  exact diagonalB1_of_walsh ctx hWalsh

private theorem pairPauli_diagonal_zero_or_diagonal (q : PauliPair) :
    (∀ i : Labels, pairPauli q i i = 0) ∨ (∀ i j : Labels, i ≠ j → pairPauli q i j = 0) := by
  have h (a : Fin 4) :
      (∀ i : Qubit, pauli4 a i i = 0) ∨ (∀ i j : Qubit, i ≠ j → pauli4 a i j = 0) := by
    fin_cases a
    · exact Or.inr (walsh_factor_diagonal 0)
    · left; intro i; fin_cases i <;> norm_num [pauli4, pauliX]
    · left; intro i; fin_cases i <;> norm_num [pauli4, pauliY]
    · exact Or.inr (walsh_factor_diagonal 1)
  rcases q with ⟨a,b⟩
  rcases h a with ha | ha
  · left; intro i; simp [pairPauli, Matrix.kroneckerMap_apply, ha]
  · rcases h b with hb | hb
    · left; intro i; simp [pairPauli, Matrix.kroneckerMap_apply, hb]
    · exact Or.inr (pairPauli_diagonal_of_factors a b ha hb)

/-- A strict four-label shadow of a Pauli-normalizing terminal circuit has a
single tensor-Pauli direction. This restricts two-edge shadows as well as
one-edge shadows, without a rank assumption on the matter input. -/
theorem ctx_pauli_normalizer_strict_shadow_is_pauli (ctx : QuantumContext Qubit)
    (hT : NormalizesFourQubitPaulis ctx.T) (hStrict : ¬ IsDiagonalB1 ctx)
    (H : CMatrix Labels Labels) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ (z : ℂ) (a b : Fin 4), z ≠ 0 ∧ H = z • (pauli4 a ⊗ₖ pauli4 b) := by
  obtain ⟨r,i,j,hij,hEntry⟩ : ∃ r i j : Labels, i ≠ j ∧
      pulledPopulation ctx ((1 : CMatrix Path Path) ⊗ₖ pairPauli (walshPauli r)) i j ≠ 0 := by
    by_contra! h
    exact hStrict (diagonalB1_of_walsh ctx h)
  let E := pulledPopulation ctx ((1 : CMatrix Path Path) ⊗ₖ pairPauli (walshPauli r))
  obtain ⟨z,q,hE⟩ := pulledPopulation_walsh_pauli ctx hT r
  change E = _ at hE
  have hEn : E i j ≠ 0 := hEntry
  have hz : z ≠ 0 := fun he => hEn (by simp [hE, he])
  have hQD : ∀ k, pairPauli q k k = 0 := by
    rcases pairPauli_diagonal_zero_or_diagonal q with h | h
    · exact h
    · exact (hEn (by simp [hE, h i j hij])).elim
  obtain ⟨b,a,hab⟩ : ∃ b a, H b a ≠ 0 := by
    by_contra! h
    exact hNe (funext fun b => funext fun a => h b a)
  have hba : a ≠ b := fun he => hab (he ▸ hDiag a)
  let F : CMatrix Labels Labels →ₗ[ℂ] ℂ :=
    { toFun := fun X => (E * X).trace
      map_add' := by intros; simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := by intros; simp [Matrix.trace_smul] }
  have hAnn (X : CMatrix Labels Labels) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
      F X = 0 := by
    change (E * X).trace = 0
    dsimp only [E]
    rw [lifted_diagonal_eq_population_sum _ (walshPauli_diagonal r), map_sum]
    simp only [map_smul, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul]
    apply Finset.sum_eq_zero
    intro k _
    have hk := (ctx.hAnn _ ctx.hT_mem X hX).2 k
    rw [effect_eq_traceMatter] at hk
    change (pulledPopulation ctx (outputProj k) * X).trace = 0 at hk
    rw [hk, smul_zero]
  obtain ⟨y,hy⟩ := (shadow_kernel_linear_readout_iff ctx H hKern hba hab F).mp hAnn
  have hend (k l : Labels) (hkl : k ≠ l) : E k l = H k l * y := by
    have h := hy l k hkl.symm
    change (E * matUnit l k).trace = H k l * y at h
    rwa [trace_mul_unit] at h
  have hyn : y ≠ 0 := fun he => hEn (by rw [hend i j hij, he, mul_zero])
  refine ⟨z / y,q.1,q.2,div_ne_zero hz hyn,?_⟩
  ext k l
  change H k l = ((z / y) • pairPauli q) k l
  by_cases hkl : k = l
  · subst l
    simp [hDiag, hQD]
  · have he := hend k l hkl
    rw [hE, Matrix.smul_apply, smul_eq_mul] at he
    rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hyn]
    exact he.symm

/-- The flat rank-two four-label branch cannot be strict B2 when the
reindexed terminal circuit is in the four-qubit Clifford normalizer. -/
theorem quantum_model_flat_rank_two_pauli_normalizer_isDiagonalB1
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCard : m.core.mediatorSize = 4)
    (hFlat : m.point.matter.matrix * m.point.matter.matrix = (1 / 2 : ℂ) • m.point.matter.matrix)
    (hPauli : ∀ (lay : Fin m.core.mediatorSize ≃ Qubit × Qubit),
      m.core.order = .shared 2 lay → NormalizesFourQubitPaulis (reindexedCircuit m lay m.core.word)) :
    ∃ (lay : Fin m.core.mediatorSize ≃ Qubit × Qubit) (ctx : QuantumContext Qubit),
      m.core.order = .shared 2 lay ∧ ctx.ω = m.point.matter ∧
      ctx.T = reindexedCircuit m lay m.core.word ∧ IsDiagonalB1 ctx := by
  obtain ⟨lay,ctx,hOrd,hω,hT,hShadow⟩ :=
    quantum_model_flat_rank_two_four_label_shadow kappa m hB hG hBg hCard hFlat
  refine ⟨lay,ctx,hOrd,hω,hT,?_⟩
  rcases hShadow with h | ⟨H,e,_,_,hIso,hKern⟩
  · exact h
  apply ctx_pauli_normalizer_isDiagonalB1_of_isolated ctx (by rw [hT]; exact hPauli lay hOrd) (e 2)
  intro i hi
  obtain ⟨j,rfl⟩ := e.surjective i
  have hj : j ≠ 2 := fun he => hi (congrArg e he)
  exact (hKern _).mpr ⟨unit_diag_zero hi.symm,
    by rw [trace_mul_unit, hIso j 2 hj (Or.inr (by decide))]⟩

/-- The same literal flat rank-two exclusion from a condition on each
native primitive in the word. No bound on circuit depth is needed. -/
theorem quantum_model_flat_rank_two_pauli_word_isDiagonalB1
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCard : m.core.mediatorSize = 4)
    (hFlat : m.point.matter.matrix * m.point.matter.matrix = (1 / 2 : ℂ) • m.point.matter.matrix)
    (hPauli : ∀ (lay : Fin m.core.mediatorSize ≃ Qubit × Qubit),
      m.core.order = .shared 2 lay → ∀ c ∈ m.core.word,
        NormalizesFourQubitPaulis (reindexedCircuit m lay [c])) :
    ∃ (lay : Fin m.core.mediatorSize ≃ Qubit × Qubit) (ctx : QuantumContext Qubit),
      m.core.order = .shared 2 lay ∧ ctx.ω = m.point.matter ∧
      ctx.T = reindexedCircuit m lay m.core.word ∧ IsDiagonalB1 ctx := by
  apply quantum_model_flat_rank_two_pauli_normalizer_isDiagonalB1 kappa m hB hG hBg hCard hFlat
  intro lay hOrd
  have hWord (word : List (Fin m.core.primitiveCount))
      (hLetters : ∀ c ∈ word, NormalizesFourQubitPaulis (reindexedCircuit m lay [c])) :
      NormalizesFourQubitPaulis (reindexedCircuit m lay word) := by
    induction word with
    | nil =>
      rw [reindexedCircuit_nil]
      exact pauliNormalizer_one
    | cons c rest ih =>
      rw [show c :: rest = [c] ++ rest from rfl, reindexedCircuit_append]
      exact pauliNormalizer_mul (ih fun k hk => hLetters k (List.mem_cons_of_mem c hk))
        (hLetters c List.mem_cons_self)
  exact hWord m.core.word (hPauli lay hOrd)

end PauliPopulation

/-!
## Exact single-letter controls

Use the physical label order `00,01,10,11`. In the one-edge test let
`H = E₀₃ + E₃₀`, the controlled permutation `P = (0 3)`, and the
diagonal sign `J = diag(1,1,1,-1)`. In the two-edge test add
`E₁₂ + E₂₁` to `H`, take `P = (0 3)(1 2)`, and set
`J = diag(1,1,-1,-1)`. Take site-A letter `diag(I,J)` and site-B
letter `diag(I,P)`. Their lifts and their adjoints individually
annihilate the 11-dimensional complex kernel in the matter and population
readouts for the following two states. Here `P₊,P₋` project onto the two
Pauli-X rays.

* Type I uses `P₊ ⊗ (3 P₊/4 + P₋/4)`.
* Type II uses `3(P₊ ⊗ P₊)/4 + (P₋ ⊗ P₋)/4`.

The commutator word returns partial-transpose eigenvalues
`-1/4, 1/4, 1/2, 1/2` on mediator input `E₀₀`. Each two-letter
ordering already leaks the invisible `E₃₀ - E₀₃`, with an entry of
magnitude `1/4` for Type I or `1/2` for Type II. The temporal branches
`Z ⊗ Z` and `X ⊗ X` also expose the site-B letter in both temporal
orderings. These are tests of fixed one-phase kernels and short words.
The generated alphabets fail the full group law.

Among the 576 unsigned two-arm permutation letters, for an active
matter input with nonzero control-basis coherence, exact enumeration of
the forward and inverse constraints gives 28 solutions for the first
kernel and 32 for the second. There are 24 equal-arm solutions in each
case. Unequal arms differ by the visible transposition pattern, and the
first arm must centralize that pattern for the inverse constraint.

For a balanced Type-II source and the site-A controlled `(0 3)` letter,
the mixed right temporal word annihilates every kernel probe. On
`E₃₀ - E₀₃`, the two pure readouts cancel with entries of magnitude
`1/2`. This same control fails the left temporal test. The individual
split of an arbitrary two-orientation probe therefore requires a joint
spectator test in addition to the mixed right-transport equation.
-/

/-!
## Temporal and two-letter controls

The kernel tests below use the exact complex null space of the four diagonal
coordinates and the functional `X ↦ trace (H * X)`. The one-edge and
two-edge choices of `H` are as above. All lengths refer to products of
the lifted local letters and the shared temporal operator.

For Type I, take site A in `|+⟩`, site B in `diag(3/4,1/4)`, and
temporal branches `Z ⊗ Z` and `X ⊗ X`. Use a site-B gate which acts
as `Z` and `X` on the respective bus labels of order zero and performs
B-controlled bus NOT on order one. This gate passes the matter and
population checks on all 12 off-diagonal matrix units for the gate,
its adjoint, and left, right, and two-sided temporal multiplication
of either. The two order-zero blocks restrict a common matter operator
commuting with the gate to scalars. Order one can move a visible edge
label to an isolate of the one-edge kernel. The gate preserves physical
order, so the order-permuting word theorem applies to alphabets of
this form.

A one-edge Type-I control with visible populations uses
`S₀ = diag(1,i)`, `S₁ = diag(i,1)`, both sites' branches `S₀,S₁`,
and input `|+⟩⟨+| ⊗ (I+X/2)/2`. On labels `00,11`, use the
tensor of a matter Hadamard and the Hadamard on that label pair.
On labels `01,10` use the matter gates `X,Z`, respectively.
The gate and its adjoint pass the same short temporal test on the
11-dimensional one-edge kernel. On `H/2` the population vector is
`(1/2,0,0,-1/2)`. For `DhD` on `E₀₃-E₃₀` the two order
matrices sum to zero with entries `-i/8` and `i/8` at `(00,00)`.
The four transported opposite-order spectator factors have rank two.
The longer word `(Dh)^2` leaks `E₃₀-E₀₃` with matter entries of
magnitude `1/4`. Thus the exact short-word tests admit cancellation
across output orders even when the original spectator rays are independent.

For orthogonal Type II, use `|++⟩, |--⟩`, weights `(p,1-p)`,
and branches `Z ⊗ Z, X ⊗ X`. There are exact examples for both kernels
and both `p=1/2, 3/4` where the letters and adjoints pass all eight
single-letter temporal checks and one two-letter ordering leaks a kernel
probe. For example with two edges and `p=1/2`, the site-A circuit is
`[8,0,10,5,5]` and the site-B circuit is `[10,2,8,10]`. Indices
0–2 denote Hadamards and 3–5 phase gates `diag(1,i)` in the order
matter, order, bus. Indices 6–11 denote the CNOTs on ordered pairs
`(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)`. Lists are in application
order. The A-after-B word sends `E₀₁` to the matter diagonal
`(1,1,-1,-1)/4`, and the B-after-A word passes the kernel tests.
The contraction theorem retains both intermediate mediator labels,
which are summed out in the tests on the individual letters.

For the phase clock and Type-I input above, further exact examples
pass the five short checks on each letter and both pair orders.
The one-edge A and B lists `[4,10]` and `[2,3,4,10,3,7]` leak
`E₀₁` at B-after-A-after-B with entries of magnitude `1/8`.
The two-edge lists `[2,10,9,7,3,4,0,9]` and
`[10,10,0,9,8,0,9,9]` leak `E₀₁` at A-after-B-after-A, with
a matter diagonal entry `1/4`.

For the two-edge `H = X ⊗ X`, an exact finite test used the eleven
off-diagonal mediator Paulis other than `H`. It examined all 1,451,520
three-qubit symplectic actions at each site. Pauli signs do not affect
this test because the input Pauli terms are distinct and the matter and
population readouts retain independent subfamilies. The preparations
were the clock-dependent Type-I sources above and their mirrors, both
orthogonal Type-II weights, and both weights on the nonorthogonal
rays `|++⟩, ((3,4)/5) ⊗ ((4,3)/5)`. With the first clock the
balanced orthogonal source had 8 visible actions after all eight
short checks per site. With the second clock it had 76 visible
actions after five checks and 0 after eight. In each tested cell,
closing the invisible Pauli supports under the individual letter
and the clock removed all visible generators. Closing the supports
of `ω ⊗ H` for every remaining group found no word returning a visible
population. This finite test uses the group generated by one local
letter and the clock. The literal terminal comparison also constrains
the support and the full alphabet.

-/

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairsMixed
