import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureLetterRigid
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureDirect
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureFinal

/-! # Signed-Orbit Order Transport & Master Dispatch for Strict `r = 1` `(1b)` One-Pure Contexts

Implements `ROUTE-B2-R1-1B-SIGNED-ORBIT-ORDER-TRANSPORT` uniformly across every finite nonempty
bus `B` (`V2.V.ROWS.Q.1B`):

1. **Piece 1A (Marked Cross-Order Edge Kill & Multi-Block Order-Normalizing Words):**
   - `ctx_false_of_marked_edge_terminal_pop_zero`: vanishing terminal populations at ANY single
     marked edge `H i₀ j₀ ≠ 0` (even with mixed same- and cross-order multi-edge `H`!) forces
     `IsDiagonalB1 ctx`, contradicting strictness (`OnePureDirect.lean:38`).
   - `quantum_strict_b2_r1_1b_order_normalizing_word_not_gie`: arbitrary-length (`3+`-block)
     local words whose letters normalize physical order cannot support any cross-order edge.
2. **Piece 1B (`ℂ^{|B|} ⊕ ℂ^{|B|}` Order-Separation Counting & Universal `D * g * D` Law):**
   - `onePure_letterA_order_separation_exact`: exact `ℂ^{|B|} ⊕ ℂ^{|B|}` dimension counting
     showing every off-edge vector `m i` is 100% order-pure, `dim(S_edge 0) + dim(S_edge 1) = 2`,
     and non-collinear edge Alice rays force edge order-purity too.
   - `onePure_letterA_DGD_spectator_identity` & `onePure_letterB_DHD_spectator_identity`:
     universal 4-term Bob/Alice-spectator tensor law from `D * localLiftA g * D` and
     `D * localLiftB h * D` on `A_H`, yielding immediate order-mixing vanishing for rank-4
     (non-involutive) clock spectators and exact clock-anticommutation for `C₁ = C₀ᴴ`.
3. **Piece 2 (Unconditional Non-Eigenbasis Clock Support Cover):**
   - `ctx_onePureA_nonEigen_support_sum_isUnit` & `ctx_onePureB_nonEigen_support_sum_isUnit`:
     for EVERY non-eigenbasis clock (`∀ c z, LA c *ᵥ u ≠ z • u`, faithful `τ`), BOTH physical
     orders have invertible preparation sums, giving `IsUnit (Ω + D Ω Dᴴ)` unconditionally and
     feeding `OnePureComplete.lean:209` and `OnePureFinal.lean:355`.
4. **Piece 3 (Reached-Diagonal Identity & Same-Order Linear / Subset-Sum Rank Collapse):**
   - `sum_order_zero_compressedEffect_eq_reached_diag`: unconditional identity
     `∑_{k.1 = 0} E_k(T) = (1/2) I + (Tr(K ω)/2) diag(f)`.
   - `ctx_strict_b2_false_of_real_linear_order_proj` & `ctx_strict_b2_same_order_orderSeparated_false`:
     any real linear combination `∑_k s_k E_k(T) = orderProj 0` (and in particular every
     order-separated purely same-order terminal at arbitrary `|B| ≥ 2`) contradicts strict rank
     `N + 1` (`quantum_shadow_dichotomy`).
5. **Master Assembly (`quantum_strict_b2_r1_1b_master_dispatch`):**
   Combines all closed branches uniformly across finite nonempty `B` (both pure–mixed and
   mixed–pure orientations via `ctx.swap`). -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureCloseAll

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12Master HeadlineShadowGQuantumB2NativeR1MixedClose
open HeadlineShadowGQuantumB2NativeR1CloseAll HeadlineShadowGQuantumB2NativeR1OnePureClose
open HeadlineShadowGQuantumB2NativeR1OnePureComplete HeadlineShadowGQuantumB2NativeR1OnePureDirect
open HeadlineShadowGQuantumB2NativeR1OnePureFinal HeadlineShadowGQuantumB2NativeR1OnePureSignBlock
open HeadlineShadowGQuantumB2NativeR1OnePureTwoSite
open HeadlineShadowGQuantumB2NativeR1OnePureLetterRigid HeadlineShadowGQuantumB2R3

open private strict_phase_not_diagonal
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose
open private frame_unit_of_not_scalar
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureFinal
open private order_sign_ne
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedTwoBusClose
open private diagonal_commute_entry matterBlock
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private temporalInput temporalInput_unit clockedMatter_product orderMatter orderMatter_liftA_unit
  spectator_summands_zero L
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose
open private inQuantumShadowKernel_swap_iff swapWholeMatrix_localLiftA
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private siteA_product_readout siteB_product_readout
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private localCircuit_siteA_map localCircuit_siteB_map
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closing
open private busInner_zero_left busInner_zero_right busInner_add_left busInner_add_right
  busInner_smul_left busInner_smul_right busInner_conj_symm busInner_self_eq_zero_iff
  matUnit_eq_single letterAGram_apply unitary_mulVec_ne_zero localLiftA_unitary_of_mem
  kronecker_linIndep_two_left linearIndependent_swap_pair
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureLetterRigid

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev LocalGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## §1. Piece 1A: Marked-Edge Strictness Kill & Multi-Block Order-Normalizing Words -/

/-- **Marked-Edge Strictness Contradiction (`OnePureDirect.lean:38`):**
If every terminal compressed effect `E_k(T)` vanishes at even ONE marked edge `H i₀ j₀ ≠ 0`
(allowing arbitrary mixed same- and cross-order multi-edge `H` and arbitrary finite bus `B`),
then every phase coefficient vanishes, forcing `IsDiagonalB1 ctx` and `False`. -/
theorem ctx_false_of_marked_edge_terminal_pop_zero (ctx : QuantumContext B)
    (H : BusMat B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hEdge : H i₀ j₀ ≠ 0)
    (hZero : ∀ k : Label B, compressedEffect ctx.ω.matrix ctx.T k i₀ j₀ = 0) :
    False := by
  have hne : i₀ ≠ j₀ := fun h => hEdge (h ▸ hDiag j₀)
  have hB1 : IsDiagonalB1 ctx := by
    rw [isDiagonalB1_iff_effects_diag]
    intro k i j hij
    obtain ⟨d, z, hEq⟩ := signed_compressedEffect_in_phase ctx H hDiag hNe hKer ctx.T ctx.hT_mem k
    have h0 := congrFun (congrFun hEq i₀) j₀
    simp only [hZero k, Matrix.add_apply, Matrix.diagonal_apply, if_neg hne, zero_add,
      Matrix.smul_apply, smul_eq_mul] at h0
    have hz : z = 0 := (mul_eq_zero.mp h0.symm).resolve_right hEdge
    have hij' := congrFun (congrFun hEq i) j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, if_neg hij, zero_add,
      Matrix.smul_apply, smul_eq_mul, hz, zero_mul] at hij'
    exact hij'
  exact strict_phase_not_diagonal ctx H hDiag hNe hKer hB1

omit [Nonempty B] in
/-- `NormalizesPhysicalOrder` is preserved under unitary multiplication. -/
theorem normalizesPhysicalOrder_mul {U V : Gate B}
    (hU : NormalizesPhysicalOrder U) (hV : NormalizesPhysicalOrder V) :
    NormalizesPhysicalOrder (U * V) := by
  rcases hU with ⟨s, hs, hUs⟩
  rcases hV with ⟨t, ht, hVt⟩
  refine ⟨s * t, mul_ne_zero hs ht, ?_⟩
  calc
    (U * V)ᴴ * outputOrderSign Prod.fst * (U * V)
        = Vᴴ * (Uᴴ * outputOrderSign Prod.fst * U) * V := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Vᴴ * (s • outputOrderSign Prod.fst) * V := by rw [hUs]
    _ = s • (Vᴴ * outputOrderSign Prod.fst * V) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (s * t) • outputOrderSign Prod.fst := by rw [hVt, smul_smul]

omit [Nonempty B] in
/-- **Inductive Multi-Block Word Transport (`3+` blocks, arbitrary length):**
If every letter `l ∈ word` normalizes physical order, then `localCircuit word` normalizes
physical order. -/
theorem localCircuit_normalizesPhysicalOrder_of_letters (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, NormalizesPhysicalOrder l.toMatrix) :
    NormalizesPhysicalOrder (localCircuit word) := by
  induction word with
  | nil =>
    refine ⟨1, one_ne_zero, ?_⟩
    simp [localCircuit]
  | cons l rest ih =>
    change NormalizesPhysicalOrder (localCircuit rest * l.toMatrix)
    exact normalizesPhysicalOrder_mul
      (ih fun x hx => hWord x (List.mem_cons_of_mem l hx))
      (hWord l (List.mem_cons_self ..))

/-- If `ctx.T` normalizes physical order, then `compressedEffect ω ctx.T k i j = 0` at every
output label `k` and every cross-order pair `i.1 ≠ j.1`. -/
theorem compressedEffect_cross_order_zero_of_normalizesPhysicalOrder (ctx : QuantumContext B)
    (hNorm : NormalizesPhysicalOrder ctx.T)
    (k i j : Label B) (hCross : i.1 ≠ j.1) :
    compressedEffect ctx.ω.matrix ctx.T k i j = 0 := by
  rcases hNorm with ⟨s, hs, hEq⟩
  let Z : Gate B := outputOrderSign Prod.fst
  let E : Gate B := (1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)
  have hTU : ctx.T * ctx.Tᴴ = 1 := (ctx.hG_unit _ ctx.hT_mem).2
  have hZE : Commute Z E := by
    change Z * E = E * Z
    ext ⟨p, x⟩ ⟨q, y⟩
    by_cases hxy : x = y
    · subst y
      simp [Z, E, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
    · have hnk : ¬ (k = x ∧ k = y) := fun ⟨h1, h2⟩ => hxy (h1.symm.trans h2)
      simp [Z, E, outputOrderSign, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.kroneckerMap_apply, hnk]
  have hComm : Commute Z (ctx.Tᴴ * E * ctx.T) := by
    change Z * (ctx.Tᴴ * E * ctx.T) = (ctx.Tᴴ * E * ctx.T) * Z
    have hS : s • (Z * (ctx.Tᴴ * E * ctx.T)) = s • ((ctx.Tᴴ * E * ctx.T) * Z) := by
      calc
        s • (Z * (ctx.Tᴴ * E * ctx.T))
            = (s • Z) * (ctx.Tᴴ * E * ctx.T) := by rw [Matrix.smul_mul]
        _ = (ctx.Tᴴ * Z * ctx.T) * (ctx.Tᴴ * E * ctx.T) := by rw [hEq]
        _ = ctx.Tᴴ * Z * (ctx.T * ctx.Tᴴ) * E * ctx.T := by simp only [Matrix.mul_assoc]
        _ = ctx.Tᴴ * (Z * E) * ctx.T := by rw [hTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ctx.Tᴴ * (E * Z) * ctx.T := by rw [hZE.eq]
        _ = ctx.Tᴴ * E * (ctx.T * ctx.Tᴴ) * Z * ctx.T := by
              rw [hTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (ctx.Tᴴ * E * ctx.T) * (ctx.Tᴴ * Z * ctx.T) := by simp only [Matrix.mul_assoc]
        _ = (ctx.Tᴴ * E * ctx.T) * (s • Z) := by rw [hEq]
        _ = s • ((ctx.Tᴴ * E * ctx.T) * Z) := by rw [Matrix.mul_smul]
    have hSub : s • (Z * (ctx.Tᴴ * E * ctx.T) - (ctx.Tᴴ * E * ctx.T) * Z) = 0 := by
      rw [smul_sub, hS, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hSub).resolve_left hs)
  have hZeroEntry (p q : Path) : (ctx.Tᴴ * E * ctx.T) (q, i) (p, j) = 0 := by
    by_contra hnz
    exact order_sign_ne hCross (diagonal_commute_entry (show Commute (Matrix.diagonal _) _ from hComm) hnz)
  change (∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * (ctx.Tᴴ * E * ctx.T) (q, i) (p, j)) = 0
  simp only [hZeroEntry, mul_zero, Finset.sum_const_zero]

/-- **Multi-Block (`3+`-block) Order-Normalizing Closure (Uniform in ALL finite nonempty `B`):**
Any local word of arbitrary length whose letters normalize physical order excludes the native
`GIE+` threshold whenever `H` has at least one cross-order edge (even with mixed same- and
cross-order multi-edge support!). -/
theorem quantum_strict_b2_r1_1b_order_normalizing_word_not_gie (m : Model) (ctx : QuantumContext B)
    (H : BusMat B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hCross : i₀.1 ≠ j₀.1) (hEdge : H i₀ j₀ ≠ 0)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hNorm : ∀ l ∈ word, NormalizesPhysicalOrder l.toMatrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  exfalso
  have hTNorm : NormalizesPhysicalOrder ctx.T :=
    hT ▸ localCircuit_normalizesPhysicalOrder_of_letters word hNorm
  exact ctx_false_of_marked_edge_terminal_pop_zero ctx H hDiag hNe hKer i₀ j₀ hEdge
    (fun k => compressedEffect_cross_order_zero_of_normalizesPhysicalOrder ctx hTNorm k i₀ j₀ hCross)

/-! ## §2. Piece 1B: `ℂ^{|B|} ⊕ ℂ^{|B|}` Order-Separation Counting & Universal `D * g * D` Law -/

/-- Projection of a bus vector `v : Label B → ℂ` onto physical output order `c ∈ {0, 1}`. -/
def orderVec (v : Label B → ℂ) (c : Qubit) : B → ℂ := fun b => v (c, b)

/-- Standard sesquilinear inner product on a single physical output order `B → ℂ`. -/
def orderBusInner (v w : B → ℂ) : ℂ := ∑ b : B, v b * star (w b)

omit [DecidableEq B] [Nonempty B] in
private theorem orderBusInner_self_eq_zero_iff (v : B → ℂ) :
    orderBusInner v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hre : (∑ b : B, (v b * star (v b)).re) = 0 := by
      simpa [orderBusInner, Complex.re_sum] using congrArg Complex.re h
    have hnn : ∀ b ∈ (Finset.univ : Finset B), 0 ≤ (v b * star (v b)).re := by
      intro b _
      change 0 ≤ (v b * starRingEnd ℂ (v b)).re
      rw [Complex.mul_conj]
      simpa using Complex.normSq_nonneg (v b)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre
    funext b
    have hb := h0 b (Finset.mem_univ b)
    change (v b * starRingEnd ℂ (v b)).re = 0 at hb
    rw [Complex.mul_conj] at hb
    exact Complex.normSq_eq_zero.mp (by simpa using hb)
  · rintro rfl; simp [orderBusInner]

omit [DecidableEq B] [Nonempty B] in
private theorem busInner_eq_sum_orderBusInner (v w : Label B → ℂ) :
    busInner v w = orderBusInner (orderVec v 0) (orderVec w 0) +
      orderBusInner (orderVec v 1) (orderVec w 1) := by
  simp only [busInner, orderBusInner, orderVec]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]

omit [DecidableEq B] [Nonempty B] in
private theorem orderBusInner_add_left (v₁ v₂ w : B → ℂ) :
    orderBusInner (v₁ + v₂) w = orderBusInner v₁ w + orderBusInner v₂ w := by
  simp [orderBusInner, add_mul, Finset.sum_add_distrib]

omit [DecidableEq B] [Nonempty B] in
private theorem orderBusInner_add_right (v w₁ w₂ : B → ℂ) :
    orderBusInner v (w₁ + w₂) = orderBusInner v w₁ + orderBusInner v w₂ := by
  simp [orderBusInner, star_add, mul_add, Finset.sum_add_distrib]

omit [DecidableEq B] [Nonempty B] in
private theorem orderBusInner_smul_left (z : ℂ) (v w : B → ℂ) :
    orderBusInner (z • v) w = z * orderBusInner v w := by
  simp only [orderBusInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq B] [Nonempty B] in
private theorem orderBusInner_smul_right (z : ℂ) (v w : B → ℂ) :
    orderBusInner v (z • w) = star z * orderBusInner v w := by
  simp only [orderBusInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq B] [Nonempty B] in
private theorem orderBusInner_conj_symm (v w : B → ℂ) :
    star (orderBusInner v w) = orderBusInner w v := by
  simp only [orderBusInner, star_sum, star_mul, star_star]

omit [DecidableEq B] [Nonempty B] in
private theorem orderOrth_submodules_finrank_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Submodule ℂ (B → ℂ))
    (hOrth : ∀ r s, r ≠ s → ∀ v ∈ S r, ∀ w ∈ S s, orderBusInner v w = 0) :
    ∑ r : ι, Module.finrank ℂ (S r) ≤ Fintype.card B := by
  have hSup : ∀ T : Finset ι,
      Module.finrank ℂ (T.sup S : Submodule ℂ (B → ℂ)) = ∑ r ∈ T, Module.finrank ℂ (S r) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      have hDisj : Disjoint (S a) (T.sup S) := by
        rw [Submodule.disjoint_def]
        intro x hxa hxT
        have hOrthT : ∀ U : Finset ι, a ∉ U → ∀ w ∈ (U.sup S : Submodule ℂ (B → ℂ)),
            orderBusInner x w = 0 := by
          intro U
          induction U using Finset.induction_on with
          | empty =>
            intro _ w hw
            simp only [Finset.sup_empty, Submodule.mem_bot] at hw
            subst hw; simp [orderBusInner]
          | @insert b U' hb ihU =>
            intro haU w hw
            have hab : a ≠ b := fun h => haU (h ▸ Finset.mem_insert_self b U')
            have ha' : a ∉ U' := fun h => haU (Finset.mem_insert_of_mem h)
            rw [Finset.sup_insert, Submodule.mem_sup] at hw
            rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
            rw [orderBusInner_add_right, hOrth a b hab x hxa w₁ hw₁, ihU ha' w₂ hw₂, add_zero]
        exact (orderBusInner_self_eq_zero_iff x).mp (hOrthT T ha x hxT)
      have hEq := Submodule.finrank_sup_add_finrank_inf_eq (S a) (T.sup S)
      rw [hDisj.eq_bot, finrank_bot, add_zero] at hEq
      omega
  calc
    ∑ r : ι, Module.finrank ℂ (S r)
        = Module.finrank ℂ ((Finset.univ : Finset ι).sup S : Submodule ℂ (B → ℂ)) :=
          (hSup Finset.univ).symm
    _ ≤ Module.finrank ℂ (B → ℂ) := Submodule.finrank_le _
    _ = Fintype.card B := Module.finrank_pi ℂ

omit [Nonempty B] in
private theorem onePure_all_orth_product_decomposition (g : LocalGate B) (hgU : gᴴ * g = 1)
    (u : Qubit → ℂ) (hu : ∑ a : Qubit, u a * star (u a) = 1)
    (hAllOrth : ∀ i j : Label B, i ≠ j → letterAGram g u u i j = 0) :
    ∃ (α : Label B → Qubit → ℂ) (m : Label B → Label B → ℂ),
      (∀ i, ∑ a : Qubit, α i a * star (α i a) = 1) ∧
      (∀ i j, busInner (m i) (m j) = if i = j then 1 else 0) ∧
      (∀ i a k, letterACol g u i a k = α i a * m i k) := by
  have huNe : u ≠ 0 := by
    rintro rfl; simp at hu
  -- Each `letterASubspace g u i` has dimension `1` (by `2|B|` orthogonal subspaces of dim ≥ 1)
  let S : Label B → Submodule ℂ (Label B → ℂ) := fun i => letterASubspace g u i
  have hOrth : ∀ i j, i ≠ j → ∀ v ∈ S i, ∀ w ∈ S j, busInner v w = 0 := fun i j hij =>
    (letterAGram_eq_zero_iff_subspace_orth g u u i j).mp (hAllOrth i j hij)
  have hGe1 (i : Label B) : 1 ≤ Module.finrank ℂ (S i) := by
    have hNonzero : ∃ a : Qubit, letterACol g u i a ≠ 0 := by
      by_contra! hz
      have hNorm : ∑ a : Qubit, busInner (letterACol g u i a) (letterACol g u i a) = 1 := by
        have h1 : ∑ a : Qubit, busInner (letterACol g u i a) (letterACol g u i a) =
            ∑ a : Qubit, u a * star (u a) := by
          have hExpand :
              ∑ a : Qubit, busInner (letterACol g u i a) (letterACol g u i a) =
                ∑ p : Qubit × Label B,
                  (∑ a1 : Qubit, g p (a1, i) * u a1) * star (∑ a2 : Qubit, g p (a2, i) * u a2) := by
            rw [Fintype.sum_prod_type]; rfl
          rw [hExpand]
          calc
            _ = ∑ a1 : Qubit, ∑ a2 : Qubit,
                  (∑ p : Qubit × Label B, star (g p (a2, i)) * g p (a1, i)) *
                    (u a1 * star (u a2)) := by
                  simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a1 _ => ?_
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun p _ => by ring
            _ = ∑ a1 : Qubit, ∑ a2 : Qubit,
                  (1 : LocalGate B) (a2, i) (a1, i) * (u a1 * star (u a2)) := by
                  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
                  have hgu := congrFun (congrFun hgU (a2, i)) (a1, i)
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
                    congrArg (· * (u a1 * star (u a2))) hgu
            _ = ∑ a : Qubit, u a * star (u a) := by
                  refine Finset.sum_congr rfl fun a1 _ => ?_
                  rw [Finset.sum_eq_single a1]
                  · simp
                  · intro a2 _ h2; simp [h2]
                  · intro hm; exact (hm (Finset.mem_univ a1)).elim
        rw [h1, hu]
      simp [hz, busInner_zero_left] at hNorm
    rcases hNonzero with ⟨a, ha⟩
    have hMem : letterACol g u i a ∈ S i := by
      fin_cases a <;> exact Submodule.subset_span (by simp)
    have hNeBot : S i ≠ ⊥ := fun hb => ha (by rwa [hb, Submodule.mem_bot] at hMem)
    exact Nat.pos_of_ne_zero (fun h0 => hNeBot (Submodule.finrank_eq_zero.mp h0))
  have hSumLe : ∑ i : Label B, Module.finrank ℂ (S i) ≤ Fintype.card (Label B) := by
    have hSup : ∀ T : Finset (Label B),
        Module.finrank ℂ (T.sup S : Submodule ℂ (Label B → ℂ)) = ∑ r ∈ T, Module.finrank ℂ (S r) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.sup_insert, Finset.sum_insert ha]
        have hDisj : Disjoint (S a) (T.sup S) := by
          rw [Submodule.disjoint_def]
          intro x hxa hxT
          have hOrthT : ∀ U : Finset (Label B), a ∉ U →
              ∀ w ∈ (U.sup S : Submodule ℂ (Label B → ℂ)), busInner x w = 0 := by
            intro U
            induction U using Finset.induction_on with
            | empty =>
              intro _ w hw
              simp only [Finset.sup_empty, Submodule.mem_bot] at hw
              subst hw; exact busInner_zero_right x
            | @insert b U' hb ihU =>
              intro haU w hw
              have hab : a ≠ b := fun h => haU (h ▸ Finset.mem_insert_self b U')
              have ha' : a ∉ U' := fun h => haU (Finset.mem_insert_of_mem h)
              rw [Finset.sup_insert, Submodule.mem_sup] at hw
              rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
              rw [busInner_add_right, hOrth a b hab x hxa w₁ hw₁, ihU ha' w₂ hw₂, add_zero]
          exact (busInner_self_eq_zero_iff x).mp (hOrthT T ha x hxT)
        have hEq := Submodule.finrank_sup_add_finrank_inf_eq (S a) (T.sup S)
        rw [hDisj.eq_bot, finrank_bot, add_zero] at hEq
        omega
    calc
      ∑ i : Label B, Module.finrank ℂ (S i)
          = Module.finrank ℂ ((Finset.univ : Finset (Label B)).sup S : Submodule ℂ (Label B → ℂ)) :=
            (hSup Finset.univ).symm
      _ ≤ Module.finrank ℂ (Label B → ℂ) := Submodule.finrank_le _
      _ = Fintype.card (Label B) := Module.finrank_pi ℂ
  have hDim1 (i : Label B) : Module.finrank ℂ (S i) = 1 := by
    by_contra hne1
    have hgt : 1 < Module.finrank ℂ (S i) := Nat.lt_of_le_of_ne (hGe1 i) (Ne.symm hne1)
    have hStrict : Fintype.card (Label B) < ∑ j : Label B, Module.finrank ℂ (S j) := by
      calc
        Fintype.card (Label B) = ∑ _j : Label B, (1 : ℕ) := by simp
        _ < ∑ j : Label B, Module.finrank ℂ (S j) :=
            Finset.sum_lt_sum (fun j _ => hGe1 j) ⟨i, Finset.mem_univ i, hgt⟩
    exact (not_le_of_gt hStrict) hSumLe
  -- Pick a unit generator `m i ∈ S i` for each `i`:
  have hGen (i : Label B) : ∃ v : Label B → ℂ, v ∈ S i ∧ busInner v v = 1 := by
    have hNeBot : S i ≠ ⊥ := fun hb => by have := hDim1 i; rw [hb, finrank_bot] at this; omega
    obtain ⟨w, hwMem, hwNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeBot
    have hInnPos : 0 < (busInner w w).re := by
      have hnn : 0 ≤ (busInner w w).re := by
        rw [busInner, Complex.re_sum]
        refine Finset.sum_nonneg fun k _ => ?_
        change 0 ≤ (w k * starRingEnd ℂ (w k)).re
        rw [Complex.mul_conj]; exact Complex.normSq_nonneg _
      have hne0 : (busInner w w).re ≠ 0 := by
        intro hre0
        have him0 : (busInner w w).im = 0 := by
          rw [busInner, Complex.im_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          change (w k * starRingEnd ℂ (w k)).im = 0
          rw [Complex.mul_conj]; exact Complex.ofReal_im _
        exact hwNe ((busInner_self_eq_zero_iff w).mp (Complex.ext hre0 him0))
      exact lt_of_le_of_ne hnn (Ne.symm hne0)
    let r : ℝ := Real.sqrt (busInner w w).re
    have hrPos : 0 < r := Real.sqrt_pos.mpr hInnPos
    refine ⟨((r⁻¹ : ℝ) : ℂ) • w, (S i).smul_mem _ hwMem, ?_⟩
    rw [busInner_smul_left, busInner_smul_right, Complex.star_def, Complex.conj_ofReal]
    have hReal : busInner w w = ((busInner w w).re : ℂ) := by
      apply Complex.ext
      · simp
      · rw [Complex.ofReal_im, busInner, Complex.im_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        change (w k * starRingEnd ℂ (w k)).im = 0
        rw [Complex.mul_conj]; exact Complex.ofReal_im _
    rw [hReal]
    norm_cast
    have hrSq : r * r = (busInner w w).re := Real.mul_self_sqrt hInnPos.le
    have hrNe : r ≠ 0 := ne_of_gt hrPos
    field_simp [hrNe]
    linarith
  choose m hmMem hmUnit using hGen
  have hmSpan (i : Label B) : S i = ℂ ∙ m i := by
    have hLe : ℂ ∙ m i ≤ S i := Submodule.span_singleton_le_iff_mem _ _ |>.mpr (hmMem i)
    have hmNe : m i ≠ 0 := fun h0 => by
      have := hmUnit i; rw [h0, busInner_zero_left] at this; exact zero_ne_one this
    exact (Submodule.eq_of_le_of_finrank_eq hLe (by rw [finrank_span_singleton hmNe, hDim1 i])).symm
  let α : Label B → Qubit → ℂ := fun i a => busInner (letterACol g u i a) (m i)
  have hColEq (i : Label B) (a : Qubit) : letterACol g u i a = α i a • m i := by
    have hMem : letterACol g u i a ∈ ℂ ∙ m i := by
      rw [← hmSpan i]
      fin_cases a <;> exact Submodule.subset_span (by simp)
    rcases Submodule.mem_span_singleton.mp hMem with ⟨c, hc⟩
    have hcEq : α i a = c := by
      dsimp only [α]
      rw [← hc, busInner_smul_left, hmUnit i, mul_one]
    rw [hcEq, hc]
  refine ⟨α, m, ?_, ?_, ?_⟩
  · intro i
    have hNorm : ∑ a : Qubit, busInner (letterACol g u i a) (letterACol g u i a) = 1 := by
      have hExpand :
          ∑ a : Qubit, busInner (letterACol g u i a) (letterACol g u i a) =
            ∑ p : Qubit × Label B,
              (∑ a1 : Qubit, g p (a1, i) * u a1) * star (∑ a2 : Qubit, g p (a2, i) * u a2) := by
        rw [Fintype.sum_prod_type]; rfl
      rw [hExpand]
      calc
        _ = ∑ a1 : Qubit, ∑ a2 : Qubit,
              (∑ p : Qubit × Label B, star (g p (a2, i)) * g p (a1, i)) *
                (u a1 * star (u a2)) := by
              simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun p _ => by ring
        _ = ∑ a1 : Qubit, ∑ a2 : Qubit,
              (1 : LocalGate B) (a2, i) (a1, i) * (u a1 * star (u a2)) := by
              refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
              have hgu := congrFun (congrFun hgU (a2, i)) (a1, i)
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
                congrArg (· * (u a1 * star (u a2))) hgu
        _ = ∑ a : Qubit, u a * star (u a) := by
              refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_eq_single a1]
              · simp
              · intro a2 _ h2; simp [h2]
              · intro hm; exact (hm (Finset.mem_univ a1)).elim
        _ = 1 := hu
    simpa only [hColEq, busInner_smul_left, busInner_smul_right, hmUnit i, mul_one, one_mul,
      mul_comm] using hNorm
  · intro i j
    by_cases hij : i = j
    · subst hij; simp [hmUnit i]
    · simp [hij, hOrth i j hij (m i) (hmMem i) (m j) (hmMem j)]
  · intro i a k
    exact congrFun (hColEq i a) k

omit [DecidableEq B] [Nonempty B] in
private theorem orderUnitReadout_of_product_cols (g : LocalGate B) (u : Qubit → ℂ)
    (α : Label B → Qubit → ℂ) (m : Label B → Label B → ℂ)
    (hCol : ∀ i a k, letterACol g u i a k = α i a * m i k)
    (i j : Label B) (c : Qubit) :
    orderUnitReadout g (Matrix.vecMulVec u (star u)) i j c =
      orderBusInner (orderVec (m i) c) (orderVec (m j) c) • Matrix.vecMulVec (α i) (star (α j)) := by
  ext a b
  simp only [orderUnitReadout, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.star_apply, orderBusInner, orderVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 :
      (localLetterBlock g (c, s) i * Matrix.vecMulVec u (star u) *
          (localLetterBlock g (c, s) j)ᴴ) a b =
        letterACol g u i a (c, s) * star (letterACol g u j b (c, s)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    rfl
  rw [h1, hCol i a (c, s), hCol j b (c, s), star_mul]
  ring

/-- **Exact `ℂ^{|B|} ⊕ ℂ^{|B|}` Order-Separation Counting Theorem (Uniform in ALL finite `B`):**
Under any single cross-order edge `(i₀, j₀)` (`i₀.1 ≠ j₀.1`, `H i₀ j₀ ≠ 0`) with a fixed clock
order `ctx.LA c₀ *ᵥ u = z • u`, EVERY admitted Alice letter `g` (`localLiftA g ∈ ctx.G`)
decomposes as `g(u ⊗ e_i) = α i ⊗ m i` where:
1. Every off-edge vector `m i` (`i ∉ {i₀, j₀}`) is **100% order-pure**:
   `orderVec (m i) 0 = 0 ∨ orderVec (m i) 1 = 0`,
2. On `{i₀, j₀}`, `dim(span{orderVec (m i₀) 0, orderVec (m j₀) 0}) +
   dim(span{orderVec (m i₀) 1, orderVec (m j₀) 1}) = 2`,
3. Whenever `α i₀` and `α j₀` are NOT collinear, `orderBusInner (orderVec (m i₀) c) (orderVec (m j₀) c) = 0`
   for BOTH `c = 0, 1` (zero order-mixing on the edge pair too!). -/
theorem onePure_letterA_order_separation_exact (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : ∑ a : Qubit, u a * star (u a) = 1)
    (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hCross : i₀.1 ≠ j₀.1) (hEdge : H i₀ j₀ ≠ 0)
    (hSingle : ∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))
    (c₀ : Qubit) (z : ℂ) (hFixed : ctx.LA c₀ *ᵥ u = z • u)
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G) :
    ∃ (α : Label B → Qubit → ℂ) (m : Label B → Label B → ℂ),
      (∀ i, ∑ a : Qubit, α i a * star (α i a) = 1) ∧
      (∀ i j, busInner (m i) (m j) = if i = j then 1 else 0) ∧
      (∀ i a k, letterACol g u i a k = α i a * m i k) ∧
      (∀ i, i ≠ i₀ → i ≠ j₀ → orderVec (m i) 0 = 0 ∨ orderVec (m i) 1 = 0) ∧
      (Module.finrank ℂ (Submodule.span ℂ {orderVec (m i₀) 0, orderVec (m j₀) 0}) +
        Module.finrank ℂ (Submodule.span ℂ {orderVec (m i₀) 1, orderVec (m j₀) 1}) = 2) ∧
      ((∀ lam : ℂ, α j₀ ≠ lam • α i₀) →
        ∀ c : Qubit, orderBusInner (orderVec (m i₀) c) (orderVec (m j₀) c) = 0) := by
  have huNe : u ≠ 0 := by rintro rfl; simp at hu
  have hNe : i₀ ≠ j₀ := fun h => hCross (congrArg Prod.fst h)
  have hAllOrth := onePure_letterA_all_orth_of_fixed_clock_cross_edge ctx u huNe τ hτ hτne hω
    H hH hDiag hKer i₀ j₀ hCross hEdge hSingle c₀ z hFixed g hg
  have hgU : gᴴ * g = 1 := (localLiftA_unitary_of_mem ctx g hg).1
  obtain ⟨α, m, hαNorm, hmONB, hCol⟩ :=
    onePure_all_orth_product_decomposition g hgU u hu hAllOrth
  have hαNe (i : Label B) : α i ≠ 0 := by
    intro h0; have := hαNorm i; simp [h0] at this
  -- Order-resolved orthogonality on every non-edge `(i, j)` via `r1_siteA_order_separation`:
  have hNonEdgeOrderOrth (i j : Label B) (hij : i ≠ j)
      (hnot : ¬ ((i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))) (c : Qubit) :
      orderBusInner (orderVec (m i) c) (orderVec (m j) c) = 0 := by
    have hHji : H j i = 0 := by
      by_contra hnz; exact hnot (hSingle i j hij hnz)
    have hProbe : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) := by
      rw [matUnit_eq_single]
      exact offdiag_unit_kernel ctx H hKer i j hij hHji
    have hSep := r1_siteA_order_separation ctx (Matrix.vecMulVec u (star u)) τ
      (Matrix.posSemidef_vecMulVec_self_star u) hτ hω g hg (matUnit i j) hProbe c
    have hRead : orderReadout g (Matrix.vecMulVec u (star u)) (matUnit i j) c =
        orderUnitReadout g (Matrix.vecMulVec u (star u)) i j c := by
      rw [orderReadout, matUnit_eq_single]
      simp only [Matrix.single_apply, ite_and, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [hRead, orderUnitReadout_of_product_cols g u α m hCol i j c] at hSep
    have hMatNe : Matrix.vecMulVec (α i) (star (α j)) ≠ 0 := by
      obtain ⟨a, ha⟩ : ∃ a, α i a ≠ 0 := by by_contra! h; exact hαNe i (funext h)
      obtain ⟨b, hb⟩ : ∃ b, α j b ≠ 0 := by by_contra! h; exact hαNe j (funext h)
      intro h0
      exact mul_ne_zero ha (star_ne_zero.mpr hb) (congrFun (congrFun h0 a) b)
    exact (smul_eq_zero.mp hSep).resolve_right hMatNe
  -- Dimension counting in `ℂ^{|B|}` for `c = 0` and `c = 1`:
  let Off := {i : Label B // i ≠ i₀ ∧ i ≠ j₀}
  let Sc (c : Qubit) : Option Off → Submodule ℂ (B → ℂ)
    | none => Submodule.span ℂ {orderVec (m i₀) c, orderVec (m j₀) c}
    | some x => ℂ ∙ orderVec (m x.1) c
  have hOrthC (c : Qubit) : ∀ r s, r ≠ s → ∀ v ∈ Sc c r, ∀ w ∈ Sc c s, orderBusInner v w = 0 := by
    intro r s hrs v hv w hw
    cases r with
    | none =>
      cases s with
      | none => exact (hrs rfl).elim
      | some y =>
        rcases Submodule.mem_span_singleton.mp hw with ⟨cy, rfl⟩
        rw [orderBusInner_smul_right]
        have hzero : orderBusInner v (orderVec (m y.1) c) = 0 := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · intro z hz
            rcases hz with rfl | rfl
            · exact hNonEdgeOrderOrth i₀ y.1 y.2.1.symm
                (by intro h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact y.2.2 h2; exact hNe h1) c
            · exact hNonEdgeOrderOrth j₀ y.1 y.2.2.symm
                (by intro h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hNe h1.symm; exact y.2.1 h2) c
          · simp [orderBusInner]
          · intro z₁ z₂ _ _ h₁ h₂; rw [orderBusInner_add_left, h₁, h₂, add_zero]
          · intro a z _ hz; rw [orderBusInner_smul_left, hz, mul_zero]
        rw [hzero, mul_zero]
    | some x =>
      cases s with
      | none =>
        rcases Submodule.mem_span_singleton.mp hv with ⟨cx, rfl⟩
        rw [orderBusInner_smul_left]
        have hzero : orderBusInner (orderVec (m x.1) c) w = 0 := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · intro z hz
            rcases hz with rfl | rfl
            · exact hNonEdgeOrderOrth x.1 i₀ x.2.1
                (by intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact x.2.1 h1; exact x.2.2 h1) c
            · exact hNonEdgeOrderOrth x.1 j₀ x.2.2
                (by intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact x.2.1 h1; exact x.2.2 h1) c
          · simp [orderBusInner]
          · intro z₁ z₂ _ _ h₁ h₂; rw [orderBusInner_add_right, h₁, h₂, add_zero]
          · intro a z _ hz; rw [orderBusInner_smul_right, hz, mul_zero]
        rw [hzero, mul_zero]
      | some y =>
        have hxy : x.1 ≠ y.1 := fun h => hrs (congrArg some (Subtype.ext h))
        rcases Submodule.mem_span_singleton.mp hv with ⟨cx, rfl⟩
        rcases Submodule.mem_span_singleton.mp hw with ⟨cy, rfl⟩
        rw [orderBusInner_smul_left, orderBusInner_smul_right]
        have ho := hNonEdgeOrderOrth x.1 y.1 hxy
          (by intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact x.2.1 h1; exact x.2.2 h1) c
        rw [ho, mul_zero, mul_zero]
  have hLeB (c : Qubit) :
      Module.finrank ℂ (Sc c none) + ∑ x : Off, Module.finrank ℂ (Sc c (some x)) ≤ Fintype.card B := by
    have h := orderOrth_submodules_finrank_sum_le (Sc c) (hOrthC c)
    rwa [Fintype.sum_option] at h
  -- Lower bound: each off-edge `m x.1` is nonzero in at least one order (`dim 0 + dim 1 ≥ 1`):
  have hOffGe1 (x : Off) :
      1 ≤ Module.finrank ℂ (Sc 0 (some x)) + Module.finrank ℂ (Sc 1 (some x)) := by
    by_contra hlt
    push_neg at hlt
    have h0 : Module.finrank ℂ (Sc 0 (some x)) = 0 := by omega
    have h1 : Module.finrank ℂ (Sc 1 (some x)) = 0 := by omega
    have hv0 : orderVec (m x.1) 0 = 0 := by
      have hb := Submodule.finrank_eq_zero.mp h0
      have hm : orderVec (m x.1) 0 ∈ (⊥ : Submodule ℂ (B → ℂ)) :=
        hb ▸ Submodule.mem_span_singleton_self _
      rwa [Submodule.mem_bot] at hm
    have hv1 : orderVec (m x.1) 1 = 0 := by
      have hb := Submodule.finrank_eq_zero.mp h1
      have hm : orderVec (m x.1) 1 ∈ (⊥ : Submodule ℂ (B → ℂ)) :=
        hb ▸ Submodule.mem_span_singleton_self _
      rwa [Submodule.mem_bot] at hm
    have hnorm := hmONB x.1 x.1
    rw [if_pos rfl, busInner_eq_sum_orderBusInner, hv0, hv1] at hnorm
    simp [orderBusInner] at hnorm
  -- Lower bound on edge span: `dim(Sc 0 none) + dim(Sc 1 none) ≥ 2` via linear map `v ↦ (orderVec v 0, orderVec v 1)`:
  have hEdgeGe2 : 2 ≤ Module.finrank ℂ (Sc 0 none) + Module.finrank ℂ (Sc 1 none) := by
    let E_full : Submodule ℂ (Label B → ℂ) := Submodule.span ℂ {m i₀, m j₀}
    have hInd : LinearIndependent ℂ ![m i₀, m j₀] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have h0 : c 0 = 0 := by
        have hi := congrArg (fun v => busInner v (m i₀)) hc
        dsimp only at hi
        rw [busInner_add_left, busInner_smul_left, busInner_smul_left,
          hmONB i₀ i₀, hmONB j₀ i₀, if_pos rfl, if_neg hNe.symm, mul_one, mul_zero, add_zero,
          busInner_zero_left] at hi
        exact hi
      have h1 : c 1 = 0 := by
        have hi := congrArg (fun v => busInner v (m j₀)) hc
        dsimp only at hi
        rw [busInner_add_left, busInner_smul_left, busInner_smul_left,
          hmONB i₀ j₀, hmONB j₀ j₀, if_neg hNe, if_pos rfl, mul_zero, mul_one, zero_add,
          busInner_zero_left] at hi
        exact hi
      intro i; fin_cases i; exact h0; exact h1
    have hEfull_dim : Module.finrank ℂ E_full = 2 := by
      have hRange : Set.range ![m i₀, m j₀] = ({m i₀, m j₀} : Set (Label B → ℂ)) := by
        ext v; simp; tauto
      change Module.finrank ℂ (Submodule.span ℂ ({m i₀, m j₀} : Set (Label B → ℂ))) = 2
      rw [← hRange, finrank_span_eq_card hInd, Fintype.card_fin]
    let φ : E_full →ₗ[ℂ] (Sc 0 none × Sc 1 none) :=
      { toFun := fun v =>
          (⟨orderVec v.1 0, by
              refine Submodule.span_induction ?_ ?_ ?_ ?_ v.2
              · intro z hz; rcases hz with rfl | rfl <;> exact Submodule.subset_span (by simp)
              · exact (Sc 0 none).zero_mem
              · intro z₁ z₂ _ _ h₁ h₂; exact (Sc 0 none).add_mem h₁ h₂
              · intro a z _ hz; exact (Sc 0 none).smul_mem a hz⟩,
           ⟨orderVec v.1 1, by
              refine Submodule.span_induction ?_ ?_ ?_ ?_ v.2
              · intro z hz; rcases hz with rfl | rfl <;> exact Submodule.subset_span (by simp)
              · exact (Sc 1 none).zero_mem
              · intro z₁ z₂ _ _ h₁ h₂; exact (Sc 1 none).add_mem h₁ h₂
              · intro a z _ hz; exact (Sc 1 none).smul_mem a hz⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hInj : Function.Injective φ := by
      intro x y hxy
      apply Subtype.ext
      funext ⟨q, b⟩
      fin_cases q
      · exact congrFun (congrArg (fun p : Sc 0 none × Sc 1 none => p.1.1) hxy) b
      · exact congrFun (congrArg (fun p : Sc 0 none × Sc 1 none => p.2.1) hxy) b
    have hLe := LinearMap.finrank_le_finrank_of_injective hInj
    rw [hEfull_dim, Module.finrank_prod] at hLe
    exact hLe
  -- Cardinality of `Off` is `2 * |B| - 2`:
  have hCardOff : Fintype.card Off + 2 = 2 * Fintype.card B := by
    have h1 : Fintype.card Off = ((Finset.univ.erase i₀).erase j₀).card := by
      apply Fintype.card_of_subtype ((Finset.univ.erase i₀).erase j₀)
      intro i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hNe.symm, Finset.mem_univ j₀⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
    have hPos : 1 ≤ Fintype.card B := Fintype.card_pos
    omega
  have hSumOffGe : Fintype.card Off ≤
      ∑ x : Off, (Module.finrank ℂ (Sc 0 (some x)) + Module.finrank ℂ (Sc 1 (some x))) := by
    calc
      Fintype.card Off = ∑ _x : Off, (1 : ℕ) := by simp
      _ ≤ ∑ x : Off, (Module.finrank ℂ (Sc 0 (some x)) + Module.finrank ℂ (Sc 1 (some x))) :=
          Finset.sum_le_sum fun x _ => hOffGe1 x
  have hTotalLe :
      (Module.finrank ℂ (Sc 0 none) + Module.finrank ℂ (Sc 1 none)) +
      ∑ x : Off, (Module.finrank ℂ (Sc 0 (some x)) + Module.finrank ℂ (Sc 1 (some x))) ≤
        2 * Fintype.card B := by
    rw [Finset.sum_add_distrib]
    have h0 := hLeB 0
    have h1 := hLeB 1
    omega
  have hEdgeEq2 : Module.finrank ℂ (Sc 0 none) + Module.finrank ℂ (Sc 1 none) = 2 := by omega
  have hSumOffEq :
      ∑ x : Off, (Module.finrank ℂ (Sc 0 (some x)) + Module.finrank ℂ (Sc 1 (some x))) =
        Fintype.card Off := by omega
  -- Every off-edge `x : Off` has `dim(Sc 0 (some x)) + dim(Sc 1 (some x)) = 1`:
  have hOffPure (i : Label B) (hi₀ : i ≠ i₀) (hj₀ : i ≠ j₀) :
      orderVec (m i) 0 = 0 ∨ orderVec (m i) 1 = 0 := by
    let x : Off := ⟨i, hi₀, hj₀⟩
    have hEq1 : Module.finrank ℂ (Sc 0 (some x)) + Module.finrank ℂ (Sc 1 (some x)) = 1 := by
      by_contra hne1
      have hgt : 1 < Module.finrank ℂ (Sc 0 (some x)) + Module.finrank ℂ (Sc 1 (some x)) :=
        Nat.lt_of_le_of_ne (hOffGe1 x) (Ne.symm hne1)
      have hStrict : Fintype.card Off <
          ∑ y : Off, (Module.finrank ℂ (Sc 0 (some y)) + Module.finrank ℂ (Sc 1 (some y))) := by
        calc
          Fintype.card Off = ∑ _y : Off, (1 : ℕ) := by simp
          _ < _ := Finset.sum_lt_sum (fun y _ => hOffGe1 y) ⟨x, Finset.mem_univ x, hgt⟩
      omega
    by_cases h0 : orderVec (m i) 0 = 0
    · exact Or.inl h0
    · right
      have hd0 : Module.finrank ℂ (Sc 0 (some x)) = 1 := finrank_span_singleton h0
      have hd1 : Module.finrank ℂ (Sc 1 (some x)) = 0 := by omega
      have hb := Submodule.finrank_eq_zero.mp hd1
      have hm : orderVec (m i) 1 ∈ (⊥ : Submodule ℂ (B → ℂ)) :=
        hb ▸ Submodule.mem_span_singleton_self _
      rwa [Submodule.mem_bot] at hm
  -- Non-collinear `α i₀, α j₀` kills edge order-mixing via `r1_siteA_order_separation` on `A_H`:
  have hNonCol (hNC : ∀ lam : ℂ, α j₀ ≠ lam • α i₀) (c : Qubit) :
      orderBusInner (orderVec (m i₀) c) (orderVec (m j₀) c) = 0 := by
    have hProbe := singleEdgeAntisymProbe_mem_kernel ctx H hKer i₀ j₀ hNe
    have hSep := r1_siteA_order_separation ctx (Matrix.vecMulVec u (star u)) τ
      (Matrix.posSemidef_vecMulVec_self_star u) hτ hω g hg (singleEdgeAntisymProbe H i₀ j₀) hProbe c
    have hRead : orderReadout g (Matrix.vecMulVec u (star u)) (singleEdgeAntisymProbe H i₀ j₀) c =
        H j₀ i₀ • orderUnitReadout g (Matrix.vecMulVec u (star u)) j₀ i₀ c -
        H i₀ j₀ • orderUnitReadout g (Matrix.vecMulVec u (star u)) i₀ j₀ c := by
      have hLin : ∀ (a b : ℂ) (X Y : BusMat B),
          orderReadout g (Matrix.vecMulVec u (star u)) (a • X - b • Y) c =
            a • orderReadout g (Matrix.vecMulVec u (star u)) X c -
            b • orderReadout g (Matrix.vecMulVec u (star u)) Y c := by
        intro a b X Y
        simp only [orderReadout, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_smul,
          mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
      have hUnit (p q : Label B) :
          orderReadout g (Matrix.vecMulVec u (star u)) (matUnit p q) c =
            orderUnitReadout g (Matrix.vecMulVec u (star u)) p q c := by
        rw [orderReadout, matUnit_eq_single]
        simp only [Matrix.single_apply, ite_and, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
      rw [singleEdgeAntisymProbe, hLin, hUnit, hUnit]
    rw [hRead, orderUnitReadout_of_product_cols g u α m hCol j₀ i₀ c,
      orderUnitReadout_of_product_cols g u α m hCol i₀ j₀ c] at hSep
    -- Linear independence of `|α j₀⟩⟨α i₀|` and `|α i₀⟩⟨α j₀|` when `α j₀` is not a scalar multiple of `α i₀`:
    have hInd : LinearIndependent ℂ
        ![Matrix.vecMulVec (α j₀) (star (α i₀)), Matrix.vecMulVec (α i₀) (star (α j₀))] := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hcomb
      rw [Fin.sum_univ_two] at hcomb
      have hc0 : coeff 0 = 0 := by
        by_contra h0
        -- Apply `hcomb` to `α i₀`: `coeff 0 * ‖α i₀‖² • α j₀ + coeff 1 * ⟨α j₀, α i₀⟩ • α i₀ = 0`!
        have hmul := congrArg (fun M : QMat => M *ᵥ α i₀) hcomb
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_mulVec,
          Matrix.smul_mulVec, Matrix.zero_mulVec] at hmul
        have hvv (x y : Qubit → ℂ) :
            Matrix.vecMulVec x (star y) *ᵥ α i₀ = (∑ r : Qubit, α i₀ r * star (y r)) • x := by
          funext a
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
            Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ => by ring
        rw [hvv (α j₀) (α i₀), hvv (α i₀) (α j₀), hαNorm i₀, one_smul] at hmul
        have hCol' : α j₀ = (-(coeff 1 * ∑ r : Qubit, α i₀ r * star (α j₀ r)) / coeff 0) • α i₀ := by
          have h1 : coeff 0 • α j₀ = (-(coeff 1 * ∑ r : Qubit, α i₀ r * star (α j₀ r))) • α i₀ := by
            rw [smul_smul] at hmul
            rw [neg_smul]
            exact eq_neg_of_add_eq_zero_left hmul
          calc
            α j₀ = (coeff 0)⁻¹ • (coeff 0 • α j₀) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
            _ = _ := by rw [h1, smul_smul, div_eq_inv_mul]
        exact hNC _ hCol'
      have hc1 : coeff 1 = 0 := by
        rw [hc0, zero_smul, zero_add] at hcomb
        have hMatNe : Matrix.vecMulVec (α i₀) (star (α j₀)) ≠ 0 := by
          obtain ⟨a, ha⟩ : ∃ a, α i₀ a ≠ 0 := by by_contra! h; exact hαNe i₀ (funext h)
          obtain ⟨b, hb⟩ : ∃ b, α j₀ b ≠ 0 := by by_contra! h; exact hαNe j₀ (funext h)
          intro hz
          exact mul_ne_zero ha (star_ne_zero.mpr hb) (congrFun (congrFun hz a) b)
        exact (smul_eq_zero.mp hcomb).resolve_right hMatNe
      intro k; fin_cases k; exact hc0; exact hc1
    have hComb :
        ∑ k : Qubit,
          (![H j₀ i₀ * orderBusInner (orderVec (m j₀) c) (orderVec (m i₀) c),
             -(H i₀ j₀ * orderBusInner (orderVec (m i₀) c) (orderVec (m j₀) c))] : Qubit → ℂ) k •
          (![Matrix.vecMulVec (α j₀) (star (α i₀)),
             Matrix.vecMulVec (α i₀) (star (α j₀))] : Qubit → QMat) k = 0 := by
      rw [Fin.sum_univ_two]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, smul_smul, ← sub_eq_add_neg]
        using hSep
    have hz1 := Fintype.linearIndependent_iff.mp hInd _ hComb 1
    dsimp only [Matrix.cons_val_one] at hz1
    exact (mul_eq_zero.mp (neg_eq_zero.mp hz1)).resolve_left hEdge
  exact ⟨α, m, hαNorm, hmONB, hCol, hOffPure, hEdgeEq2, hNonCol⟩

omit [DecidableEq B] [Nonempty B] in
private theorem orderUnitReadout_conjTranspose (g : LocalGate B) (A : QMat) (i j : Label B) (c : Qubit) :
    (orderUnitReadout g A i j c)ᴴ = orderUnitReadout g Aᴴ j i c := by
  simp only [orderUnitReadout, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem kronecker_sub_right {m n p q : Type*} (A : CMatrix m n) (X Y : CMatrix p q) :
    A ⊗ₖ (X - Y) = A ⊗ₖ X - A ⊗ₖ Y := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply, mul_sub]

private theorem kronecker_neg_left {m n p q : Type*} (A : CMatrix m n) (X : CMatrix p q) :
    (-A) ⊗ₖ X = -(A ⊗ₖ X) := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]

/-- **Universal `D * localLiftA g * D` Bob-Spectator Tensor Identity (ALL finite nonempty `B`,
arbitrary multi-edge Hermitian `H`, arbitrary clocks!):**
Expanding `D * localLiftA g * D` on `A_H = H_{j₀ i₀} E_{j₀ i₀} - H_{i₀ j₀} E_{i₀ j₀}` at ANY
cross-order edge `(i₀, j₀)` (`i₀.1 = 0, j₀.1 = 1, H i₀ j₀ ≠ 0`) and substituting
`onePure_letterA_cross_order_n1_orth` (`X₁ = -X₀`) yields the exact 4-term tensor identity
between `(LA 0 * Y * LA 0ᴴ, LA 1 * Y * LA 1ᴴ)` and the Bob clock spectators `(C₀, C₁, C₀ᴴ, C₁ᴴ)`. -/
theorem onePure_letterA_DGD_spectator_identity (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G)
    (i₀ j₀ : Label B) (hi₀ : i₀.1 = 0) (hj₀ : j₀.1 = 1) :
    let A₁ : QMat := Matrix.vecMulVec (ctx.LA 0 *ᵥ u) (star (ctx.LA 1 *ᵥ u))
    let B₁ : QMat := ctx.LB 0 * τ * (ctx.LB 1)ᴴ
    let Y : QMat := H i₀ j₀ • orderUnitReadout g A₁ i₀ j₀ 0
    let C₀ : QMat := ctx.LB 0 * B₁ * (ctx.LB 0)ᴴ
    let C₁ : QMat := ctx.LB 1 * B₁ * (ctx.LB 1)ᴴ
    (ctx.LA 0 * Y * (ctx.LA 0)ᴴ) ⊗ₖ C₀ - (ctx.LA 1 * Y * (ctx.LA 1)ᴴ) ⊗ₖ C₁ =
      (ctx.LA 0 * Yᴴ * (ctx.LA 0)ᴴ) ⊗ₖ C₀ᴴ - (ctx.LA 1 * Yᴴ * (ctx.LA 1)ᴴ) ⊗ₖ C₁ᴴ := by
  intro A₁ B₁ Y C₀ C₁
  have hCross : i₀.1 ≠ j₀.1 := by rw [hi₀, hj₀]; decide
  have hNe : i₀ ≠ j₀ := fun h => hCross (congrArg Prod.fst h)
  -- `n = 1` cross-order sum vanishes by Module #88's `onePure_letterA_cross_order_n1_orth`:
  have hSumZero :
      orderUnitReadout g A₁ i₀ j₀ 0 + orderUnitReadout g A₁ i₀ j₀ 1 = 0 := by
    have hGram := onePure_letterA_cross_order_n1_orth ctx u τ hτ hτne hω H hH hKer g hg i₀ j₀ hCross
    have hEq : letterAGram g (ctx.LA i₀.1 *ᵥ u) (ctx.LA j₀.1 *ᵥ u) i₀ j₀ =
        orderUnitReadout g A₁ i₀ j₀ 0 + orderUnitReadout g A₁ i₀ j₀ 1 := by
      ext a b
      rw [letterAGram_apply, busInner_eq_sum_orderBusInner]
      simp only [Matrix.add_apply, orderUnitReadout, Matrix.sum_apply, orderBusInner, orderVec]
      congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_
      · have h : (localLetterBlock g (0, s) i₀ * A₁ * (localLetterBlock g (0, s) j₀)ᴴ) a b =
            letterACol g (ctx.LA 0 *ᵥ u) i₀ a (0, s) * star (letterACol g (ctx.LA 1 *ᵥ u) j₀ b (0, s)) := by
          dsimp only [A₁]
          rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]; rfl
        rw [h, hi₀, hj₀]
      · have h : (localLetterBlock g (1, s) i₀ * A₁ * (localLetterBlock g (1, s) j₀)ᴴ) a b =
            letterACol g (ctx.LA 0 *ᵥ u) i₀ a (1, s) * star (letterACol g (ctx.LA 1 *ᵥ u) j₀ b (1, s)) := by
          dsimp only [A₁]
          rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]; rfl
        rw [h, hi₀, hj₀]
    rw [← hEq]; exact hGram
  have hX1 : orderUnitReadout g A₁ i₀ j₀ 1 = -orderUnitReadout g A₁ i₀ j₀ 0 :=
    eq_neg_of_add_eq_zero_right hSumZero
  -- Expand `ctx_two_sided_order_sum` at `m = 1, n = 1` on `singleEdgeAntisymProbe H i₀ j₀`:
  have hTwo := ctx_two_sided_order_sum ctx (localLiftA g) hg
    (singleEdgeAntisymProbe H i₀ j₀) (singleEdgeAntisymProbe_mem_kernel ctx H hKer i₀ j₀ hNe) 1 1
  simp only [Fin.sum_univ_two, pow_one] at hTwo
  -- Evaluate `orderMatter (localLiftA g * temporalInput ctx 1 (singleEdgeAntisymProbe H i₀ j₀) * (localLiftA g)ᴴ) c`:
  have hTempProbe :
      temporalInput ctx 1 (singleEdgeAntisymProbe H i₀ j₀) =
        H j₀ i₀ • temporalInput ctx 1 (Matrix.single j₀ i₀ (1 : ℂ)) -
        H i₀ j₀ • temporalInput ctx 1 (Matrix.single i₀ j₀ (1 : ℂ)) := by
    simp only [temporalInput, singleEdgeAntisymProbe, matUnit_eq_single,
      kronecker_sub_right, Matrix.kronecker_smul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hRay01 : ctx.LA 0 * Matrix.vecMulVec u (star u) * (ctx.LA 1)ᴴ = A₁ := by
    dsimp only [A₁]
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  have hRay10 : ctx.LA 1 * Matrix.vecMulVec u (star u) * (ctx.LA 0)ᴴ = A₁ᴴ := by
    rw [← hRay01, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hUh : (Matrix.vecMulVec u (star u))ᴴ = Matrix.vecMulVec u (star u) :=
      (Matrix.posSemidef_vecMulVec_self_star u).isHermitian.eq
    rw [hUh]
  have hB10 : ctx.LB 1 * τ * (ctx.LB 0)ᴴ = B₁ᴴ := by
    dsimp only [B₁]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hτ.isHermitian.eq, Matrix.mul_assoc]
  have hOrderEval (c : Qubit) :
      orderMatter (localLiftA g * temporalInput ctx 1 (singleEdgeAntisymProbe H i₀ j₀) * (localLiftA g)ᴴ) c =
        (H j₀ i₀ • orderUnitReadout g A₁ᴴ j₀ i₀ c) ⊗ₖ B₁ᴴ -
        (H i₀ j₀ • orderUnitReadout g A₁ i₀ j₀ c) ⊗ₖ B₁ := by
    rw [hTempProbe, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    have hLin (M₁ M₂ : Gate B) (a b : ℂ) :
        orderMatter (a • M₁ - b • M₂) c = a • orderMatter M₁ c - b • orderMatter M₂ c := by
      ext p q
      simp only [orderMatter, matterBlock, Matrix.sum_apply, Matrix.submatrix_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hLin, temporalInput_unit, temporalInput_unit,
      clockedMatter_product ctx _ τ hω, clockedMatter_product ctx _ τ hω]
    simp only [pow_one, hi₀, hj₀, hRay01, hRay10, hB10]
    rw [orderMatter_liftA_unit, orderMatter_liftA_unit,
      Matrix.smul_kronecker, Matrix.smul_kronecker]
  have hHji : H j₀ i₀ = star (H i₀ j₀) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j₀) i₀).symm
  have hAdj0 : H j₀ i₀ • orderUnitReadout g A₁ᴴ j₀ i₀ 0 = Yᴴ := by
    dsimp only [Y]
    rw [Matrix.conjTranspose_smul, orderUnitReadout_conjTranspose, hHji]
  have hAdj1 : H j₀ i₀ • orderUnitReadout g A₁ᴴ j₀ i₀ 1 = -Yᴴ := by
    rw [← orderUnitReadout_conjTranspose, hX1, Matrix.conjTranspose_neg, smul_neg,
      orderUnitReadout_conjTranspose, hAdj0]
  have hY1 : H i₀ j₀ • orderUnitReadout g A₁ i₀ j₀ 1 = -Y := by
    dsimp only [Y]; rw [hX1, smul_neg]
  rw [hOrderEval 0, hOrderEval 1, hAdj0, hAdj1, hY1] at hTwo
  simp only [L, Matrix.conjTranspose_kronecker, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_kronecker_mul, kronecker_neg_left, Matrix.mul_neg, Matrix.neg_mul] at hTwo
  have hC0Adj : ctx.LB 0 * B₁ᴴ * (ctx.LB 0)ᴴ = C₀ᴴ := by
    symm
    dsimp only [C₀]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hC1Adj : ctx.LB 1 * B₁ᴴ * (ctx.LB 1)ᴴ = C₁ᴴ := by
    symm
    dsimp only [C₁]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hC0Adj, hC1Adj] at hTwo
  exact sub_eq_zero.mp (by
    calc
      ((ctx.LA 0 * Y * (ctx.LA 0)ᴴ) ⊗ₖ C₀ - (ctx.LA 1 * Y * (ctx.LA 1)ᴴ) ⊗ₖ C₁) -
          ((ctx.LA 0 * Yᴴ * (ctx.LA 0)ᴴ) ⊗ₖ C₀ᴴ - (ctx.LA 1 * Yᴴ * (ctx.LA 1)ᴴ) ⊗ₖ C₁ᴴ)
          = -(((ctx.LA 0 * Yᴴ * (ctx.LA 0)ᴴ) ⊗ₖ C₀ᴴ - (ctx.LA 0 * Y * (ctx.LA 0)ᴴ) ⊗ₖ C₀) +
              (-((ctx.LA 1 * Yᴴ * (ctx.LA 1)ᴴ) ⊗ₖ C₁ᴴ) - -((ctx.LA 1 * Y * (ctx.LA 1)ᴴ) ⊗ₖ C₁))) := by
            abel
      _ = 0 := by rw [hTwo, neg_zero])

/-- **Rank-4 Bob-Spectator Order-Mixing Kill (`D * localLiftA g * D`, uniform in `B` & multi-edge `H`):**
Whenever the four Bob clock spectators `![C₀, C₁, C₀ᴴ, C₁ᴴ]` are linearly independent over `ℂ`
(e.g. non-involutive clocks verified in Phase 0A), EVERY admitted Alice letter `g` satisfies
`orderUnitReadout g (|LA 0 u⟩⟨LA 1 u|) i₀ j₀ c = 0` for BOTH `c = 0` and `c = 1`! -/
theorem onePure_letterA_DGD_orderUnitReadout_zero_of_linIndep (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G)
    (i₀ j₀ : Label B) (hi₀ : i₀.1 = 0) (hj₀ : j₀.1 = 1) (hEdge : H i₀ j₀ ≠ 0)
    (hInd : let B₁ : QMat := ctx.LB 0 * τ * (ctx.LB 1)ᴴ
      let C₀ : QMat := ctx.LB 0 * B₁ * (ctx.LB 0)ᴴ
      let C₁ : QMat := ctx.LB 1 * B₁ * (ctx.LB 1)ᴴ
      LinearIndependent ℂ ![C₀, C₁, C₀ᴴ, C₁ᴴ]) :
    ∀ c : Qubit,
      orderUnitReadout g (Matrix.vecMulVec (ctx.LA 0 *ᵥ u) (star (ctx.LA 1 *ᵥ u))) i₀ j₀ c = 0 := by
  let A₁ : QMat := Matrix.vecMulVec (ctx.LA 0 *ᵥ u) (star (ctx.LA 1 *ᵥ u))
  let B₁ : QMat := ctx.LB 0 * τ * (ctx.LB 1)ᴴ
  let Y : QMat := H i₀ j₀ • orderUnitReadout g A₁ i₀ j₀ 0
  let C₀ : QMat := ctx.LB 0 * B₁ * (ctx.LB 0)ᴴ
  let C₁ : QMat := ctx.LB 1 * B₁ * (ctx.LB 1)ᴴ
  have hId := onePure_letterA_DGD_spectator_identity ctx u τ hτ hτne hω H hH hKer g hg i₀ j₀ hi₀ hj₀
  have hSum :
      (∑ r : Fin 4,
        (![ctx.LA 0 * Y * (ctx.LA 0)ᴴ, -(ctx.LA 1 * Y * (ctx.LA 1)ᴴ),
           -(ctx.LA 0 * Yᴴ * (ctx.LA 0)ᴴ), ctx.LA 1 * Yᴴ * (ctx.LA 1)ᴴ] : Fin 4 → QMat) r ⊗ₖ
        (![C₀, C₁, C₀ᴴ, C₁ᴴ] : Fin 4 → QMat) r) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, kronecker_neg_left]
    calc
      (ctx.LA 0 * Y * (ctx.LA 0)ᴴ) ⊗ₖ C₀ + -((ctx.LA 1 * Y * (ctx.LA 1)ᴴ) ⊗ₖ C₁) +
          -((ctx.LA 0 * Yᴴ * (ctx.LA 0)ᴴ) ⊗ₖ C₀ᴴ) + (ctx.LA 1 * Yᴴ * (ctx.LA 1)ᴴ) ⊗ₖ C₁ᴴ
          = ((ctx.LA 0 * Y * (ctx.LA 0)ᴴ) ⊗ₖ C₀ - (ctx.LA 1 * Y * (ctx.LA 1)ᴴ) ⊗ₖ C₁) -
            ((ctx.LA 0 * Yᴴ * (ctx.LA 0)ᴴ) ⊗ₖ C₀ᴴ - (ctx.LA 1 * Yᴴ * (ctx.LA 1)ᴴ) ⊗ₖ C₁ᴴ) := by
          abel
      _ = 0 := sub_eq_zero.mpr hId
  have hZero0 : ctx.LA 0 * Y * (ctx.LA 0)ᴴ = 0 := by
    simpa only [Matrix.cons_val_zero] using spectator_summands_zero _ _ hInd hSum 0
  have hY0 : Y = 0 := by
    calc
      Y = (ctx.LA 0)ᴴ * (ctx.LA 0 * Y * (ctx.LA 0)ᴴ) * ctx.LA 0 := by
            simp only [← Matrix.mul_assoc, (ctx.hLA_unit 0).1, Matrix.one_mul]
            rw [Matrix.mul_assoc, (ctx.hLA_unit 0).1, Matrix.mul_one]
      _ = 0 := by rw [hZero0, Matrix.mul_zero, Matrix.zero_mul]
  have hX0 : orderUnitReadout g A₁ i₀ j₀ 0 = 0 := (smul_eq_zero.mp hY0).resolve_left hEdge
  have hCross : i₀.1 ≠ j₀.1 := by rw [hi₀, hj₀]; decide
  have hSumZero : orderUnitReadout g A₁ i₀ j₀ 0 + orderUnitReadout g A₁ i₀ j₀ 1 = 0 := by
    have hGram := onePure_letterA_cross_order_n1_orth ctx u τ hτ hτne hω H hH hKer g hg i₀ j₀ hCross
    have hEq : letterAGram g (ctx.LA i₀.1 *ᵥ u) (ctx.LA j₀.1 *ᵥ u) i₀ j₀ =
        orderUnitReadout g A₁ i₀ j₀ 0 + orderUnitReadout g A₁ i₀ j₀ 1 := by
      ext a b
      rw [letterAGram_apply, busInner_eq_sum_orderBusInner]
      simp only [Matrix.add_apply, orderUnitReadout, Matrix.sum_apply, orderBusInner, orderVec]
      congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_
      · have h : (localLetterBlock g (0, s) i₀ * A₁ * (localLetterBlock g (0, s) j₀)ᴴ) a b =
            letterACol g (ctx.LA 0 *ᵥ u) i₀ a (0, s) * star (letterACol g (ctx.LA 1 *ᵥ u) j₀ b (0, s)) := by
          dsimp only [A₁]
          rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]; rfl
        rw [h, hi₀, hj₀]
      · have h : (localLetterBlock g (1, s) i₀ * A₁ * (localLetterBlock g (1, s) j₀)ᴴ) a b =
            letterACol g (ctx.LA 0 *ᵥ u) i₀ a (1, s) * star (letterACol g (ctx.LA 1 *ᵥ u) j₀ b (1, s)) := by
          dsimp only [A₁]
          rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]; rfl
        rw [h, hi₀, hj₀]
    rw [← hEq]; exact hGram
  intro c
  fin_cases c
  · exact hX0
  · rwa [hX0, zero_add] at hSumZero

/-- **Involutive-Clock `C₁ = C₀ᴴ` Reduction of `D * localLiftA g * D` (uniform in `B` & multi-edge `H`):**
Whenever `C₁ = C₀ᴴ` (as holds for `LB = (Z, X)` on every `τ`), `D * localLiftA g * D` forces
`LA 0 * Y * (LA 0)ᴴ + LA 1 * Yᴴ * (LA 1)ᴴ = 0` for `Y = H i₀ j₀ • orderUnitReadout g A₁ i₀ j₀ 0`. -/
theorem onePure_letterA_DGD_anticomm_of_swap_spectator (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G)
    (i₀ j₀ : Label B) (hi₀ : i₀.1 = 0) (hj₀ : j₀.1 = 1)
    (hSwapC : let B₁ : QMat := ctx.LB 0 * τ * (ctx.LB 1)ᴴ
      ctx.LB 1 * B₁ * (ctx.LB 1)ᴴ = (ctx.LB 0 * B₁ * (ctx.LB 0)ᴴ)ᴴ) :
    let A₁ : QMat := Matrix.vecMulVec (ctx.LA 0 *ᵥ u) (star (ctx.LA 1 *ᵥ u))
    let Y : QMat := H i₀ j₀ • orderUnitReadout g A₁ i₀ j₀ 0
    ctx.LA 0 * Y * (ctx.LA 0)ᴴ + ctx.LA 1 * Yᴴ * (ctx.LA 1)ᴴ = 0 := by
  let A₁ : QMat := Matrix.vecMulVec (ctx.LA 0 *ᵥ u) (star (ctx.LA 1 *ᵥ u))
  let B₁ : QMat := ctx.LB 0 * τ * (ctx.LB 1)ᴴ
  let Y : QMat := H i₀ j₀ • orderUnitReadout g A₁ i₀ j₀ 0
  let C₀ : QMat := ctx.LB 0 * B₁ * (ctx.LB 0)ᴴ
  have hId := onePure_letterA_DGD_spectator_identity ctx u τ hτ hτne hω H hH hKer g hg i₀ j₀ hi₀ hj₀
  dsimp only at hId hSwapC
  rw [hSwapC, Matrix.conjTranspose_conjTranspose] at hId
  have hSum :
      (ctx.LA 0 * Y * (ctx.LA 0)ᴴ + ctx.LA 1 * Yᴴ * (ctx.LA 1)ᴴ) ⊗ₖ C₀ +
      (-(ctx.LA 1 * Y * (ctx.LA 1)ᴴ + ctx.LA 0 * Yᴴ * (ctx.LA 0)ᴴ)) ⊗ₖ C₀ᴴ = 0 := by
    simp only [Matrix.add_kronecker, kronecker_neg_left]
    calc
      (ctx.LA 0 * Y * (ctx.LA 0)ᴴ) ⊗ₖ C₀ + (ctx.LA 1 * Yᴴ * (ctx.LA 1)ᴴ) ⊗ₖ C₀ +
          -((ctx.LA 1 * Y * (ctx.LA 1)ᴴ) ⊗ₖ C₀ᴴ + (ctx.LA 0 * Yᴴ * (ctx.LA 0)ᴴ) ⊗ₖ C₀ᴴ)
          = ((ctx.LA 0 * Y * (ctx.LA 0)ᴴ) ⊗ₖ C₀ - (ctx.LA 1 * Y * (ctx.LA 1)ᴴ) ⊗ₖ C₀ᴴ) -
            ((ctx.LA 0 * Yᴴ * (ctx.LA 0)ᴴ) ⊗ₖ C₀ᴴ - (ctx.LA 1 * Yᴴ * (ctx.LA 1)ᴴ) ⊗ₖ C₀) := by
          abel
      _ = 0 := sub_eq_zero.mpr hId
  -- `C₀` and `C₀ᴴ` are linearly independent because `B₁` and `B₁ᴴ` are (conjugated by unitary `LB 0`!):
  have hIndB := onePure_bob_cross_clock_linIndep ctx u τ hτ hτne hω
  have hIndC : LinearIndependent ℂ ![C₀, C₀ᴴ] := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hcomb
    rw [Fin.sum_univ_two] at hcomb
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcomb
    have hC0H : C₀ᴴ = ctx.LB 0 * B₁ᴴ * (ctx.LB 0)ᴴ := by
      dsimp only [C₀]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have hUnconj : coeff 0 • B₁ + coeff 1 • B₁ᴴ = 0 := by
      have h1 := congrArg (fun M : QMat => (ctx.LB 0)ᴴ * M * ctx.LB 0) hcomb
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_zero, Matrix.zero_mul, hC0H] at h1
      have hCancel (M : QMat) : (ctx.LB 0)ᴴ * (ctx.LB 0 * M * (ctx.LB 0)ᴴ) * ctx.LB 0 = M := by
        calc
          _ = ((ctx.LB 0)ᴴ * ctx.LB 0) * M * ((ctx.LB 0)ᴴ * ctx.LB 0) := by
                simp only [Matrix.mul_assoc]
          _ = M := by rw [(ctx.hLB_unit 0).1, Matrix.one_mul, Matrix.mul_one]
      simpa only [C₀, hCancel] using h1
    exact Fintype.linearIndependent_iff.mp hIndB coeff (by rw [Fin.sum_univ_two]; exact hUnconj)
  exact (kronecker_linIndep_two_left hIndC hSum).1

/-- **Exact Site-B Mirror (`D * localLiftB h * D` via `ctx.swap`):**
For a mixed–pure source `ω = τ ⊗ₖ |u⟩⟨u|`, every admitted Bob letter `h` satisfies the exact
Alice-spectator 4-term tensor identity on every cross-order edge `(i₀, j₀)`. -/
theorem onePure_letterB_DHD_spectator_identity (ctx : QuantumContext B)
    (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0) (u : Qubit → ℂ)
    (hω : ctx.ω.matrix = τ ⊗ₖ Matrix.vecMulVec u (star u))
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (h : LocalGate B) (hh : localLiftB h ∈ ctx.G)
    (i₀ j₀ : Label B) (hi₀ : i₀.1 = 0) (hj₀ : j₀.1 = 1) :
    let B₁ : QMat := Matrix.vecMulVec (ctx.LB 0 *ᵥ u) (star (ctx.LB 1 *ᵥ u))
    let A₁ : QMat := ctx.LA 0 * τ * (ctx.LA 1)ᴴ
    let Y : QMat := H i₀ j₀ • orderUnitReadout h B₁ i₀ j₀ 0
    let C₀ : QMat := ctx.LA 0 * A₁ * (ctx.LA 0)ᴴ
    let C₁ : QMat := ctx.LA 1 * A₁ * (ctx.LA 1)ᴴ
    (ctx.LB 0 * Y * (ctx.LB 0)ᴴ) ⊗ₖ C₀ - (ctx.LB 1 * Y * (ctx.LB 1)ᴴ) ⊗ₖ C₁ =
      (ctx.LB 0 * Yᴴ * (ctx.LB 0)ᴴ) ⊗ₖ C₀ᴴ - (ctx.LB 1 * Yᴴ * (ctx.LB 1)ᴴ) ⊗ₖ C₁ᴴ := by
  have hωSwap : ctx.swap.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω, swapPathMatrix_kronecker]
  have hKerSwap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := fun X => by
    rw [inQuantumShadowKernel_swap_iff ctx X, hKer X]
  have hhSwap : localLiftA h ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA h) ∈ ctx.G
    rwa [swapWholeMatrix_localLiftA]
  exact onePure_letterA_DGD_spectator_identity ctx.swap u τ hτ hτne hωSwap H hH hKerSwap h hhSwap
    i₀ j₀ hi₀ hj₀

/-! ## §3. Piece 2: Unconditional Non-Eigenbasis Clock Support Cover (All Finite Buses `B`) -/

/-- **Unconditional Non-Eigenbasis Clock Support Cover (Pure–Mixed, ALL finite nonempty `B`):**
Whenever `u` is NOT an eigenray of EITHER physical-order Alice clock (`∀ c z, LA c *ᵥ u ≠ z • u`,
the exact complement of Module #88's `hFixed`!) and `τ` is faithful (`IsUnit τ`), the preparation
sum `Ω + D Ω Dᴴ` is unconditionally invertible across EVERY label (covering rational-tilt and
non-involutive clocks uniformly). -/
theorem ctx_onePureA_nonEigen_support_sum_isUnit (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτunit : IsUnit τ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (hNonEigen : ∀ (c : Qubit) (z : ℂ), ctx.LA c *ᵥ u ≠ z • u) :
    let Ω := ctx.ω.matrix ⊗ₖ (1 : BusMat B)
    let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
    IsUnit (Ω + D * Ω * Dᴴ) := by
  apply ctx_clock_support_sum_isUnit ctx
  intro c
  dsimp only
  rw [hω]
  exact onePure_clock_matter_support_sum_isUnit u τ (ctx.LA c) (ctx.LB c) hτunit
    (isUnit_iff_exists_inv.mpr ⟨_, (ctx.hLB_unit c).2⟩)
    (frame_unit_of_not_scalar u (ctx.LA c *ᵥ u) hu (hNonEigen c))

/-- **Unconditional Non-Eigenbasis Clock Support Cover (Mixed–Pure, ALL finite nonempty `B`):** -/
theorem ctx_onePureB_nonEigen_support_sum_isUnit (ctx : QuantumContext B)
    (τ : QMat) (hτunit : IsUnit τ) (u : Qubit → ℂ) (hu : u ≠ 0)
    (hω : ctx.ω.matrix = τ ⊗ₖ Matrix.vecMulVec u (star u))
    (hNonEigen : ∀ (c : Qubit) (z : ℂ), ctx.LB c *ᵥ u ≠ z • u) :
    let Ω := ctx.ω.matrix ⊗ₖ (1 : BusMat B)
    let D : Gate B := sharedTemporalOp ctx.LA ctx.LB
    IsUnit (Ω + D * Ω * Dᴴ) := by
  apply ctx_clock_support_sum_isUnit ctx
  intro c
  dsimp only
  rw [hω]
  exact onePure_clock_matter_support_sum_isUnit_swap u τ (ctx.LB c) (ctx.LA c) hτunit
    (isUnit_iff_exists_inv.mpr ⟨_, (ctx.hLA_unit c).2⟩)
    (frame_unit_of_not_scalar u (ctx.LB c *ᵥ u) hu (hNonEigen c))

/-- **Non-Eigenbasis Clock Native Return (Pure–Mixed, ALL finite nonempty `B`):**
Directly feeds our unconditional `ctx_onePureA_nonEigen_support_sum_isUnit` into
`OnePureComplete.ctx_cross_phase_zero_of_clock_support_cover` (`L209`) for any multi-edge
Hermitian `H` with at least one cross-order edge under explicit paired order covariance. -/
theorem quantum_strict_b2_r1_1b_nonEigen_of_order_cov_not_gie (m : Model) (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτunit : IsUnit τ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (hNonEigen : ∀ (c : Qubit) (z : ℂ), ctx.LA c *ᵥ u ≠ z • u)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hSquare : NormalizesPhysicalOrder (ctx.T * ctx.T))
    (hClock : NormalizesPhysicalOrder (ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T))
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hCross : i₀.1 ≠ j₀.1) (hEdge : H i₀ j₀ ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (hEdge (ctx_cross_phase_zero_of_clock_support_cover ctx K f hCompare
    (ctx_onePureA_nonEigen_support_sum_isUnit ctx u hu τ hτunit hω hNonEigen)
    hSquare hClock H hH hKer i₀ j₀ hCross)).elim

/-- **Non-Eigenbasis Clock Native Return (Mixed–Pure, ALL finite nonempty `B`):** -/
theorem quantum_strict_b2_r1_1b_mixedPure_nonEigen_of_order_cov_not_gie (m : Model)
    (ctx : QuantumContext B)
    (τ : QMat) (hτunit : IsUnit τ) (u : Qubit → ℂ) (hu : u ≠ 0)
    (hω : ctx.ω.matrix = τ ⊗ₖ Matrix.vecMulVec u (star u))
    (hNonEigen : ∀ (c : Qubit) (z : ℂ), ctx.LB c *ᵥ u ≠ z • u)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hSquare : NormalizesPhysicalOrder (ctx.T * ctx.T))
    (hClock : NormalizesPhysicalOrder (ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T))
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hCross : i₀.1 ≠ j₀.1) (hEdge : H i₀ j₀ ≠ 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (hEdge (ctx_cross_phase_zero_of_clock_support_cover ctx K f hCompare
    (ctx_onePureB_nonEigen_support_sum_isUnit ctx τ hτunit u hu hω hNonEigen)
    hSquare hClock H hH hKer i₀ j₀ hCross)).elim

/-! ## §4. Piece 3: Reached-Diagonal Identity & Same-Order Linear / Subset-Sum Rank Collapse -/

/-- **Unconditional Reached-Diagonal Sum Identity (ALL `QuantumContext B`, ALL `|B|`):**
Summing the terminal compressed effects over physical output order `0` always yields the diagonal
matrix `(1/2) • 1 + ((Tr(K ω))/2) • diag(f)`. In particular, the order-0 sum of phase coefficients
vanishes identically! -/
theorem sum_order_zero_compressedEffect_eq_reached_diag (ctx : QuantumContext B)
    (K : Matter) (f : Label B → ℂ)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    ∑ b : B, compressedEffect ctx.ω.matrix ctx.T ((0 : Qubit), b) =
      (1 / 2 : ℂ) • (1 : BusMat B) + ((K * ctx.ω.matrix).trace / 2) • Matrix.diagonal f := by
  let Z : Gate B := outputOrderSign Prod.fst
  let P0G : Gate B := (1 : Matter) ⊗ₖ orderProj (B := B) 0
  have hP0Eq : (2 : ℂ) • P0G = (1 : Gate B) + Z := by
    ext ⟨p, ⟨c, b⟩⟩ ⟨q, ⟨d, e⟩⟩
    by_cases hpq : p = q <;> by_cases hcd : c = d <;> by_cases hbe : b = e
    · subst hpq; subst hcd; subst hbe
      fin_cases c
      · simp [P0G, Z, outputOrderSign, orderProj, Matrix.kroneckerMap_apply]; norm_num
      · simp [P0G, Z, outputOrderSign, orderProj, Matrix.kroneckerMap_apply]
    · simp [P0G, Z, outputOrderSign, orderProj, Matrix.kroneckerMap_apply, Matrix.one_apply, hbe]
    · simp [P0G, Z, outputOrderSign, orderProj, Matrix.kroneckerMap_apply, Matrix.one_apply, hcd]
    · simp [P0G, Z, outputOrderSign, orderProj, Matrix.kroneckerMap_apply, Matrix.one_apply, hcd]
    · simp [P0G, Z, outputOrderSign, orderProj, Matrix.kroneckerMap_apply, hpq]
    · simp [P0G, Z, outputOrderSign, orderProj, Matrix.kroneckerMap_apply, hpq]
    · simp [P0G, Z, outputOrderSign, orderProj, Matrix.kroneckerMap_apply, hpq]
    · simp [P0G, Z, outputOrderSign, orderProj, Matrix.kroneckerMap_apply, hpq]
  have hPull : (2 : ℂ) • (ctx.Tᴴ * P0G * ctx.T) = (1 : Gate B) + reachedOrderReflection ctx := by
    calc
      (2 : ℂ) • (ctx.Tᴴ * P0G * ctx.T) = ctx.Tᴴ * ((2 : ℂ) • P0G) * ctx.T := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = ctx.Tᴴ * ((1 : Gate B) + Z) * ctx.T := by rw [hP0Eq]
      _ = ctx.Tᴴ * ctx.T + ctx.Tᴴ * Z * ctx.T := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
      _ = (1 : Gate B) + reachedOrderReflection ctx := by
            rw [(ctx.hG_unit _ ctx.hT_mem).1]; rfl
  have hPullω :
      (2 : ℂ) • (ctx.Tᴴ * P0G * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) =
        ctx.ω.matrix ⊗ₖ (1 : BusMat B) + (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    rw [← Matrix.smul_mul, hPull, Matrix.add_mul, Matrix.one_mul, hCompare]
  have hSumP0 :
      ∑ b : B, ((1 : Matter) ⊗ₖ Matrix.single ((0 : Qubit), b) ((0 : Qubit), b) (1 : ℂ)) = P0G := by
    ext ⟨p, ⟨c, s⟩⟩ ⟨q, ⟨d, t⟩⟩
    simp only [P0G, orderProj, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
      Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases hc : c = 0
    · subst hc
      by_cases hd : d = 0
      · subst hd
        by_cases hst : s = t
        · subst hst
          rw [Finset.sum_eq_single s]
          · simp
          · intro b _ hbs; simp [hbs]
          · intro hm; exact (hm (Finset.mem_univ s)).elim
        · refine (Finset.sum_eq_zero fun b _ => ?_).trans ?_
          · by_cases hbs : b = s
            · subst hbs; simp [hst]
            · simp [hbs]
          · simp [hst]
      · refine (Finset.sum_eq_zero fun b _ => ?_).trans ?_
        · simp [Ne.symm hd]
        · simp [Ne.symm hd]
    · refine (Finset.sum_eq_zero fun b _ => ?_).trans ?_
      · simp [Ne.symm hc]
      · simp [hc]
  have hLHS (i j : Label B) :
      (∑ b : B, compressedEffect ctx.ω.matrix ctx.T ((0 : Qubit), b)) i j =
        ∑ p : Path, (ctx.Tᴴ * P0G * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) (p, i) (p, j) := by
    simp only [Matrix.sum_apply, compressedEffect]
    have hSwap :
        ∑ b : B, ∑ p : Path, ∑ q : Path,
            ctx.ω.matrix p q * (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single ((0 : Qubit), b) ((0 : Qubit), b) (1 : ℂ)) * ctx.T) (q, i) (p, j) =
        ∑ p : Path, ∑ q : Path,
            ctx.ω.matrix p q * ∑ b : B,
              (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single ((0 : Qubit), b) ((0 : Qubit), b) (1 : ℂ)) * ctx.T) (q, i) (p, j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
    rw [hSwap]
    have hMat :
        ∑ b : B, (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single ((0 : Qubit), b) ((0 : Qubit), b) (1 : ℂ)) * ctx.T) =
          ctx.Tᴴ * P0G * ctx.T := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hSumP0]
    have hEntry (q p : Path) :
        (∑ b : B, (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single ((0 : Qubit), b) ((0 : Qubit), b) (1 : ℂ)) * ctx.T) (q, i) (p, j)) =
          (ctx.Tᴴ * P0G * ctx.T) (q, i) (p, j) := by
      simpa only [Matrix.sum_apply] using congrFun (congrFun hMat (q, i)) (p, j)
    simp_rw [hEntry]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    symm
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
      ring
    · intro k _ hkj
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hkj]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  ext i j
  have h2 : (2 : ℂ) * (∑ b : B, compressedEffect ctx.ω.matrix ctx.T ((0 : Qubit), b)) i j =
      (2 : ℂ) * (((1 / 2 : ℂ) • (1 : BusMat B) + ((K * ctx.ω.matrix).trace / 2) • Matrix.diagonal f) i j) := by
    rw [hLHS i j, Finset.mul_sum]
    have hTerm (p : Path) :
        (2 : ℂ) * (ctx.Tᴴ * P0G * ctx.T * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) (p, i) (p, j) =
          ctx.ω.matrix p p * (1 : BusMat B) i j + (K * ctx.ω.matrix) p p * Matrix.diagonal f i j := by
      have hp := congrFun (congrFun hPullω (p, i)) (p, j)
      simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.kroneckerMap_apply] using hp
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.sum_mul]
    have htr1 : ∑ p : Path, ctx.ω.matrix p p = 1 := ctx.ω.trace_one
    have htrK : ∑ p : Path, (K * ctx.ω.matrix) p p = (K * ctx.ω.matrix).trace := rfl
    rw [htr1, htrK, one_mul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2

/-- **General Real-Linear Same-Order Rank Collapse (Direct Return into `quantum_shadow_dichotomy` &
`HeadlineShadowGDecision.lean:2787`):**
If ANY real coefficients `s : Label B → ℝ` satisfy `∑_k s_k • E_k(T) = orderProj 0`
(equivalently `∑ s_k a_k = diag(orderProj 0)` and `∑ s_k b_k = 0`), then `orderProj 0` lies in
the real population span, contradicting `LinearIndependent ℝ (Option.elim' (orderProj 0) E)`
and excluding every strict B2 context (`False`)! -/
theorem ctx_strict_b2_false_of_real_linear_order_proj (ctx : QuantumContext B)
    (H : BusMat B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (s : Label B → ℝ)
    (hComb : ∑ k : Label B, s k • compressedEffect ctx.ω.matrix ctx.T k = orderProj (B := B) 0) :
    False := by
  rcases quantum_shadow_dichotomy ctx with hB1 | ⟨_, _, _, _, _, _, hInd⟩
  · exact strict_phase_not_diagonal ctx H hDiag hNe hKer hB1
  · let coeff : Option (Label B) → ℝ
      | none => -1
      | some k => s k
    have hZero :
        ∑ x : Option (Label B),
          coeff x • Option.elim' (orderProj (B := B) 0) (compressedEffect ctx.ω.matrix ctx.T) x = 0 := by
      rw [Fintype.sum_option]
      simp only [coeff, Option.elim'_none, Option.elim'_some, neg_one_smul, hComb, neg_add_cancel]
    have hNone := Fintype.linearIndependent_iff.mp hInd coeff hZero none
    norm_num [coeff] at hNone

private theorem compressedEffect_posSemidef (ctx : QuantumContext B) (k : Label B) :
    (compressedEffect ctx.ω.matrix ctx.T k).PosSemidef := by
  let hωh := ctx.ω.positive.isHermitian
  let U : Matter := hωh.eigenvectorUnitary
  let lam : Path → ℝ := hωh.eigenvalues
  let v (p : Path) : Path → ℂ := fun q => U q p
  have hωDecomp : ctx.ω.matrix = ∑ p : Path, (lam p : ℂ) • Matrix.vecMulVec (v p) (star (v p)) := by
    have hSpec : ctx.ω.matrix = U * Matrix.diagonal (fun p => (lam p : ℂ)) * Uᴴ := by
      simpa only [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hωh.spectral_theorem
    rw [hSpec]
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, Matrix.conjTranspose_apply, v]
    exact Finset.sum_congr rfl fun p _ => by ring
  let w (p : Path) (q : Path) : Label B → ℂ := fun i =>
    star (∑ r : Path, ctx.T (q, k) (r, i) * v p r)
  have hDecomp :
      compressedEffect ctx.ω.matrix ctx.T k =
        ∑ p : Path, ∑ q : Path, (lam p : ℂ) • Matrix.vecMulVec (w p q) (star (w p q)) := by
    ext i j
    simp only [compressedEffect, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, w, star_star]
    rw [hωDecomp]
    have hBlock (r₁ r₂ : Path) :
        (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) * ctx.T) (r₂, i) (r₁, j) =
          ∑ q : Path, star (ctx.T (q, k) (r₂, i)) * ctx.T (q, k) (r₁, j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk; simp [hlk.symm]
          · intro hm; exact (hm (Finset.mem_univ k)).elim
        · intro q' _ hq'
          apply Finset.sum_eq_zero; intro l _
          simp [hq']
        · intro hm; exact (hm (Finset.mem_univ q)).elim
      · intro l _ hlk
        have hz : (∑ x : Whole (Label B), star (ctx.T x (r₂, i)) *
            ((if x.1 = q then (1 : ℂ) else 0) * if k = x.2 ∧ k = l then 1 else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro x _; simp [hlk.symm]
        rw [hz, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ k)).elim
    simp_rw [hBlock, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul]
    simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    -- Reorder 4-fold sum `(r₁, r₂, p, q)` to `(p, q, r₂, r₁)`:
    trans (∑ p : Path, ∑ r₁ : Path, ∑ r₂ : Path, ∑ q : Path,
      (lam p : ℂ) * (v p r₁ * star (v p r₂)) * (star (ctx.T (q, k) (r₂, i)) * ctx.T (q, k) (r₁, j)))
    · trans (∑ r₁ : Path, ∑ p : Path, ∑ r₂ : Path, ∑ q : Path,
        (lam p : ℂ) * (v p r₁ * star (v p r₂)) * (star (ctx.T (q, k) (r₂, i)) * ctx.T (q, k) (r₁, j)))
      · refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun p _ => ?_
      trans (∑ q : Path, ∑ r₁ : Path, ∑ r₂ : Path,
        (lam p : ℂ) * (v p r₁ * star (v p r₂)) * (star (ctx.T (q, k) (r₂, i)) * ctx.T (q, k) (r₁, j)))
      · trans (∑ r₁ : Path, ∑ q : Path, ∑ r₂ : Path,
          (lam p : ℂ) * (v p r₁ * star (v p r₂)) * (star (ctx.T (q, k) (r₂, i)) * ctx.T (q, k) (r₁, j)))
        · refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        ring
  rw [hDecomp]
  have hSumPsd {ι : Type} (s : Finset ι) (f : ι → BusMat B)
      (hf : ∀ x ∈ s, (f x).PosSemidef) : (∑ x ∈ s, f x).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  refine hSumPsd Finset.univ _ fun p _ => hSumPsd Finset.univ _ fun q _ => ?_
  exact (Matrix.posSemidef_vecMulVec_self_star (w p q)).smul
    (by exact_mod_cast ctx.ω.positive.eigenvalues_nonneg p)

private theorem posSemidef_entry_zero_of_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι ι) (hM : M.PosSemidef) (i j : ι) (hi : M i i = 0) : M i j = 0 := by
  by_contra hnz
  have hji : M j i = star (M i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM.isHermitian.eq j) i).symm
  have hij : i ≠ j := fun h => hnz (h ▸ hi)
  let r : ℝ := (M j j).re + 1
  have hrPos : 0 < r := by
    let ej : ι → ℂ := Pi.single j (1 : ℂ)
    have hnn := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg ej)).1
    have hEq : dotProduct (star ej) (M *ᵥ ej) = M j j := by
      simp [ej, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hEq] at hnn
    linarith
  let t : ℂ := -((r : ℂ) / star (M i j))
  let ei : ι → ℂ := Pi.single i (1 : ℂ)
  let ej : ι → ℂ := Pi.single j (1 : ℂ)
  let v : ι → ℂ := t • ei + ej
  have hnn := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1
  have hQuad : dotProduct (star v) (M *ᵥ v) =
      star t * M i j + t * star (M i j) + M j j := by
    have hMv (a : ι) : (M *ᵥ v) a = t * M a i + M a j := by
      simp only [Matrix.mulVec, dotProduct, v, ei, ej, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero]
      have hs1 : ∑ x : ι, M a x * (if x = i then t else 0) = t * M a i := by
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro x _ hx; simp [hx]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      have hs2 : ∑ x : ι, M a x * (if x = j then (1 : ℂ) else 0) = M a j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro x _ hx; simp [hx]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, hs1, hs2]
    simp only [dotProduct, Pi.star_apply, hMv, v, ei, ej, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      star_add, star_mul, Pi.single_apply]
    have hsplit : ∀ a : ι,
        (star (if a = i then (1 : ℂ) else 0) * star t + star (if a = j then (1 : ℂ) else 0)) *
          (t * M a i + M a j) =
        (if a = i then star t * (t * M i i + M i j) else 0) +
        (if a = j then t * M j i + M j j else 0) := by
      intro a
      by_cases hai : a = i <;> by_cases haj : a = j
      · exact (hij (hai.symm.trans haj)).elim
      · subst hai; simp [hij]
      · subst haj; simp [hij.symm]
      · simp [hai, haj]
    rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hi, mul_zero, zero_add, hji]
    ring
  rw [hQuad] at hnn
  have hVal : (star t * M i j + t * star (M i j) + M j j).re = -r - 1 := by
    have ht1 : star t * M i j = -(r : ℂ) := by
      dsimp only [t]
      rw [star_neg, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, neg_mul,
        div_mul_cancel₀ _ hnz]
    have ht2 : t * star (M i j) = -(r : ℂ) := by
      dsimp only [t]
      rw [neg_mul, div_mul_cancel₀ _ (star_ne_zero.mpr hnz)]
    rw [ht1, ht2]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, r]
    linarith
  linarith

/-- **Order-Separated Terminal Collapse (`|B| ≥ 2`, arbitrary `H ≠ 0`, arbitrary word length!):**
Whenever every terminal effect `E_k(T)` is supported in a single input physical order (covering
both order-preserving and bus-permutation-routed circuits like `3a`, `3b`, for ALL `H` whether
same-order or cross-order), summing `E_k(T)` over the order-0-supported subset equals `orderProj 0`
identically, excluding strict B2 (`False`) uniformly in `B`! -/
theorem ctx_strict_b2_orderSeparated_false (ctx : QuantumContext B)
    (H : BusMat B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSepOrd : ∀ k : Label B,
      (∀ i : Label B, i.1 = 1 → compressedEffect ctx.ω.matrix ctx.T k i i = 0) ∨
      (∀ i : Label B, i.1 = 0 → compressedEffect ctx.ω.matrix ctx.T k i i = 0)) :
    False := by
  let S : Label B → Prop := fun k =>
    ∀ i : Label B, i.1 = 1 → compressedEffect ctx.ω.matrix ctx.T k i i = 0
  let s : Label B → ℝ := fun k => if S k then 1 else 0
  apply ctx_strict_b2_false_of_real_linear_order_proj ctx H hDiag hNe hKer s
  have hSumAll : ∑ k : Label B, compressedEffect ctx.ω.matrix ctx.T k = 1 :=
    sum_compressedEffect_univ ctx.ω.matrix ctx.ω.trace_one ctx.T (ctx.hG_unit _ ctx.hT_mem).1
  have hEntryZero (k i j : Label B) (hii : compressedEffect ctx.ω.matrix ctx.T k i i = 0) :
      compressedEffect ctx.ω.matrix ctx.T k i j = 0 :=
    posSemidef_entry_zero_of_diag_zero _ (compressedEffect_posSemidef ctx k) i j hii
  -- Every `k` with `¬ S k` vanishes on all `i` with `i.1 = 0`:
  have hNotS (k : Label B) (hk : ¬ S k) :
      ∀ i : Label B, i.1 = 0 → compressedEffect ctx.ω.matrix ctx.T k i i = 0 :=
    (hSepOrd k).resolve_left hk
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, s]
  by_cases hi : i.1 = 0
  · -- Row `i` is in order 0: every `k` with `¬ S k` has `E_k i j = 0`!
    have hEqAll :
        (∑ k : Label B, ((if S k then (1 : ℝ) else 0 : ℝ) : ℂ) * compressedEffect ctx.ω.matrix ctx.T k i j) =
          (∑ k : Label B, compressedEffect ctx.ω.matrix ctx.T k i j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : S k
      · simp [hk]
      · simp [hk, hEntryZero k i j (hNotS k hk i hi)]
    rw [hEqAll]
    have h1 := congrFun (congrFun hSumAll i) j
    rw [Matrix.sum_apply] at h1
    rw [h1]
    by_cases hij : i = j
    · subst hij; simp [orderProj, hi]
    · simp [orderProj, hij]
  · -- Row `i` is in order 1: every `k` with `S k` has `E_k i j = 0`!
    have hi1 : i.1 = 1 := by
      rcases i with ⟨ia, ib⟩; dsimp only at hi ⊢; fin_cases ia; exact (hi rfl).elim; rfl
    have hZero :
        (∑ k : Label B, ((if S k then (1 : ℝ) else 0 : ℝ) : ℂ) * compressedEffect ctx.ω.matrix ctx.T k i j) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : S k
      · simp [hk, hEntryZero k i j (hk i hi1)]
      · simp [hk]
    rw [hZero]
    by_cases hij : i = j
    · subst hij; simp [orderProj, hi]
    · simp [orderProj, hij]

/-! ## §5. Unified Master Dispatch (`V2.V.ROWS.Q.1B`, Uniform in Every Finite Nonempty `B`) -/

/-- **Master Dispatch for Strict `r = 1` `(1b)` Pure–Mixed Contexts (Uniform in ALL finite nonempty `B`):**
Unifies all proved native closures for `ω = |u⟩⟨u| ⊗ τ` (`u ≠ 0` unit, faithful `τ ≻ 0`):
1. Single-site words (`onePure_single_site_word_not_gie`),
2. Genuine two-block `AB`/`BA` words under single cross-order edge & fixed clock order (Module #88),
3. Arbitrary-length `3+`-block words whose letters normalize physical order (any cross-order edge),
4. Non-eigenbasis clocks (`∀ c z, LA c *ᵥ u ≠ z • u`) with paired order covariance (`OnePureComplete:209`),
5. Arbitrary-length terminals admitting a real linear order-projector combination `∑ s_k E_k = P_0`
   (including all order-separated purely same-order terminals at arbitrary `|B| ≥ 2`). -/
theorem quantum_strict_b2_r1_1b_master_dispatch (m : Model) (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hτunit : IsUnit τ)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hLetters : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hBranch :
      -- Branch 1: Single-site word (any `B`, any `H`, any clocks)
      ((∃ gs : List (LocalGate B), word = gs.map LocalLetter.siteA) ∨
       (∃ gs : List (LocalGate B), word = gs.map LocalLetter.siteB)) ∨
      -- Branch 2: Two-block `AB`/`BA` word with single cross-order edge & fixed clock order
      (∃ (i₀ j₀ : Label B), i₀.1 ≠ j₀.1 ∧ H i₀ j₀ ≠ 0 ∧
        (∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)) ∧
        (∃ (c : Qubit) (z : ℂ), ctx.LA c *ᵥ u = z • u) ∧
        ((∃ as bs : List (LocalGate B), word = bs.map LocalLetter.siteB ++ as.map LocalLetter.siteA) ∨
         (∃ as bs : List (LocalGate B), word = as.map LocalLetter.siteA ++ bs.map LocalLetter.siteB))) ∨
      -- Branch 3: Arbitrary-length `3+`-block word with order-normalizing letters & any cross-order edge
      ((∃ i₀ j₀ : Label B, i₀.1 ≠ j₀.1 ∧ H i₀ j₀ ≠ 0) ∧
        (∀ l ∈ word, NormalizesPhysicalOrder l.toMatrix)) ∨
      -- Branch 4: Non-eigenbasis clock (`∀ c z, LA c *ᵥ u ≠ z • u`) with paired covariance & any cross-order edge
      ((∀ (c : Qubit) (z : ℂ), ctx.LA c *ᵥ u ≠ z • u) ∧
        (∃ K f, reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) ∧
        NormalizesPhysicalOrder (ctx.T * ctx.T) ∧
        NormalizesPhysicalOrder (ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T) ∧
        (∃ i₀ j₀ : Label B, i₀.1 ≠ j₀.1 ∧ H i₀ j₀ ≠ 0)) ∨
      -- Branch 5: Real-linear order-projector collapse `∑ s_k E_k = P_0` (or order-separated terminal)
      (∃ s : Label B → ℝ,
        ∑ k : Label B, s k • compressedEffect ctx.ω.matrix ctx.T k = orderProj (B := B) 0) ∨
      (∀ k : Label B,
        (∀ i : Label B, i.1 = 1 → compressedEffect ctx.ω.matrix ctx.T k i i = 0) ∨
        (∀ i : Label B, i.1 = 0 → compressedEffect ctx.ω.matrix ctx.T k i i = 0))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hBranch with h1 | h2 | h3 | h4 | h5 | h6
  · exact onePure_single_site_word_not_gie m ctx u τ hτ hω word hT h1 ρ hOut
  · rcases h2 with ⟨i₀, j₀, hCross, hEdge, hSingle, ⟨c, z, hFixed⟩, hTwo⟩
    exact quantum_strict_b2_r1_1b_two_block_not_gie m ctx u hu τ hτ hτne hω H hH hDiag hKer
      i₀ j₀ hCross hEdge hSingle c z hFixed word hT hLetters hTwo ρ hOut
  · rcases h3 with ⟨⟨i₀, j₀, hCross, hEdge⟩, hNorm⟩
    exact quantum_strict_b2_r1_1b_order_normalizing_word_not_gie m ctx H hDiag hNe hKer
      i₀ j₀ hCross hEdge word hT hNorm
  · rcases h4 with ⟨hNE, ⟨K, f, hCmp⟩, hSq, hClk, ⟨i₀, j₀, hCross, hEdge⟩⟩
    exact quantum_strict_b2_r1_1b_nonEigen_of_order_cov_not_gie m ctx u hu τ hτunit hω
      hNE K f hCmp hSq hClk H hH hKer i₀ j₀ hCross hEdge
  · rcases h5 with ⟨s, hs⟩
    exact (ctx_strict_b2_false_of_real_linear_order_proj ctx H hDiag hNe hKer s hs).elim
  · exact (ctx_strict_b2_orderSeparated_false ctx H hDiag hNe hKer h6).elim

/-- **Master Dispatch Mirror for Strict `r = 1` `(1b)` Mixed–Pure Contexts (`τ ⊗ |u⟩⟨u|`, uniform in `B`):** -/
theorem quantum_strict_b2_r1_1b_mixedPure_master_dispatch (m : Model) (ctx : QuantumContext B)
    (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0) (hτunit : IsUnit τ)
    (u : Qubit → ℂ) (hu : u ≠ 0)
    (hω : ctx.ω.matrix = τ ⊗ₖ Matrix.vecMulVec u (star u))
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hLetters : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hBranch :
      ((∃ gs : List (LocalGate B), word = gs.map LocalLetter.siteA) ∨
       (∃ gs : List (LocalGate B), word = gs.map LocalLetter.siteB)) ∨
      (∃ (i₀ j₀ : Label B), i₀.1 ≠ j₀.1 ∧ H i₀ j₀ ≠ 0 ∧
        (∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)) ∧
        (∃ (c : Qubit) (z : ℂ), ctx.LB c *ᵥ u = z • u) ∧
        ((∃ as bs : List (LocalGate B), word = bs.map LocalLetter.siteB ++ as.map LocalLetter.siteA) ∨
         (∃ as bs : List (LocalGate B), word = as.map LocalLetter.siteA ++ bs.map LocalLetter.siteB))) ∨
      ((∃ i₀ j₀ : Label B, i₀.1 ≠ j₀.1 ∧ H i₀ j₀ ≠ 0) ∧
        (∀ l ∈ word, NormalizesPhysicalOrder l.toMatrix)) ∨
      ((∀ (c : Qubit) (z : ℂ), ctx.LB c *ᵥ u ≠ z • u) ∧
        (∃ K f, reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) ∧
        NormalizesPhysicalOrder (ctx.T * ctx.T) ∧
        NormalizesPhysicalOrder (ctx.T * sharedTemporalOp ctx.LA ctx.LB * ctx.T) ∧
        (∃ i₀ j₀ : Label B, i₀.1 ≠ j₀.1 ∧ H i₀ j₀ ≠ 0)) ∨
      (∃ s : Label B → ℝ,
        ∑ k : Label B, s k • compressedEffect ctx.ω.matrix ctx.T k = orderProj (B := B) 0) ∨
      (∀ k : Label B,
        (∀ i : Label B, i.1 = 1 → compressedEffect ctx.ω.matrix ctx.T k i i = 0) ∨
        (∀ i : Label B, i.1 = 0 → compressedEffect ctx.ω.matrix ctx.T k i i = 0))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hBranch with h1 | h2 | h3 | h4 | h5 | h6
  · apply not_gie_of_ppt_return m
    rw [hOut]
    change (Classification.partialTranspose (nativeMatterReadout ctx.T ctx.ω.matrix ρ.matrix)).PosSemidef
    rcases h1 with ⟨gs, rfl⟩ | ⟨gs, rfl⟩
    · rw [hT, localCircuit_siteA_map, hω, siteA_product_readout,
        Classification.partialTranspose_kronecker]
      exact (partialTraceRight_posSemidef
        ((hτ.kronecker ρ.positive).mul_mul_conjTranspose_same _)).kronecker
          (Matrix.posSemidef_transpose_iff.mpr (Matrix.posSemidef_vecMulVec_self_star u))
    · rw [hT, localCircuit_siteB_map, hω, siteB_product_readout,
        Classification.partialTranspose_kronecker]
      exact hτ.kronecker
        (Matrix.posSemidef_transpose_iff.mpr
          (partialTraceRight_posSemidef
            (((Matrix.posSemidef_vecMulVec_self_star u).kronecker ρ.positive).mul_mul_conjTranspose_same _)))
  · rcases h2 with ⟨i₀, j₀, hCross, hEdge, hSingle, ⟨c, z, hFixed⟩, hTwo⟩
    exact quantum_strict_b2_r1_1b_mixedPure_two_block_not_gie m ctx τ hτ hτne u hu hω H hH hDiag hKer
      i₀ j₀ hCross hEdge hSingle c z hFixed word hT hLetters hTwo ρ hOut
  · rcases h3 with ⟨⟨i₀, j₀, hCross, hEdge⟩, hNorm⟩
    exact quantum_strict_b2_r1_1b_order_normalizing_word_not_gie m ctx H hDiag hNe hKer
      i₀ j₀ hCross hEdge word hT hNorm
  · rcases h4 with ⟨hNE, ⟨K, f, hCmp⟩, hSq, hClk, ⟨i₀, j₀, hCross, hEdge⟩⟩
    exact quantum_strict_b2_r1_1b_mixedPure_nonEigen_of_order_cov_not_gie m ctx τ hτunit u hu hω
      hNE K f hCmp hSq hClk H hH hKer i₀ j₀ hCross hEdge
  · rcases h5 with ⟨s, hs⟩
    exact (ctx_strict_b2_false_of_real_linear_order_proj ctx H hDiag hNe hKer s hs).elim
  · exact (ctx_strict_b2_orderSeparated_false ctx H hDiag hNe hKer h6).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureCloseAll
