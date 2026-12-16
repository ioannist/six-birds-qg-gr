import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IGGIAOpRankLe3Close
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossOpRankLe3Close

/-!
# Cell 2 (`IGGI_A_C2_OPRANK_LE3_V2`, `r_op ≤ 3`) Clocked Full-Slice Branch B Closure,
# Cross-Site Shared-Basis `O` Alignment, & Multi-Edge Zero-Transfer / Deg-1 Closure

Strictly additive repository Lean 4 module (ZERO `/scratch/` imports, ZERO edits to ANY frozen
file) advancing the sole remaining open cell `IGGI_A_C2_OPRANK_LE3_V2` of `V2.V.ROWS.Q.2.IGGI_A`
under `ROUTE-IGGI-A-SIGNED-CLOCK-CAPTURE` (arbitrary cross-order `H` admitted; ZERO `hNoCross`!):

1. **Section 1 (Clocked Full-Slice Inactive Product & Clique + Shared-Basis `O` Monomiality):**
   - `clockedFullA_inactive_product_and_clique` / `clockedFullB_inactive_product_and_clique`:
     upgrades `ctx_fullSliceA_inactive_product_and_clique` from `HasFullAliceSliceSpan` (`r_op = 4`)
     to `HasClockedFullSliceA / B` (`r_op ∈ {2, 3, 4}`, ZERO `hNoCross`!).
   - `clockedFullA_siteA_isBusMonomialInBasis_O`: upgrades `siteA_isBusMonomialInBasis_O` from
     `HasFullAliceSliceSpan` to `HasClockedFullSliceA` for BOTH same-order and cross-order
     single-edge `H`!
2. **Section 2 (Open Lemma 0C — Order-Pure Disjoint-Support Cancellation & Complete Regime-1 Branch B Closure):**
   - `clockedFullB_siteB_ann_AB_eq_zero`: proves `∀ X : QMat, ∑ k, (A k)ᴴ * X * B_op k = 0` from
     `HasClockedFullSliceB` ALONE (covering ALL single-edge `H` — BOTH same-order `u.1 = v.1` and
     cross-order `u.1 ≠ v.1` — using signed clock powers `D^s` on order-pure probes `E_{a₀, c₁}` /
     `E_{a₀, u}` and unitary `O_B`-basis trace invariance for disjoint-support cancellation!).
   - `clockedFull_siteB_isBusMonomialInBasis_O`: upgrades `siteB_isBusMonomialInBasis_O` from
     `r_op = 4` to `HasClockedFullSliceA ∧ HasClockedFullSliceB` (using `V * D^s` clocked-full
     commutant scalar capture for ALL `r_op ∈ {1, 2, 3, 4}`!).
   - `iggi_a_clockedFull_branchB_ppt`: closes **100% of `IsSingleEdge H ∧ HasClockedFullSliceA ∧
     HasClockedFullSliceB`** (BOTH same-order and cross-order `H`, ZERO `hNoCross`!) to
     unconditional PPT!
3. **Section 3 (Open Lemma 0A — Multi-Edge Zero-Transfer, All-Zero-OffDiag, & Disjoint-Edge Deg-1 Closure):**
   - `iggi_a_clockedFullA_edge_zero_transfer`: for arbitrary multi-order multi-edge `H` under
     `HasClockedFullSliceA`, `(gᴴ (E ⊗ 1) g)_{i₁, j₁} = 0 ↔ (gᴴ (E ⊗ 1) g)_{i₂, j₂} = 0` across
     EVERY pair of edges `(i₁, j₁), (i₂, j₂)` of `H`!
   - `iggi_a_clockedFullA_preservesDiag_of_no_activeOffDiag` &
     `iggi_a_clockedFull_notSingleEdge_allNoActiveOffDiag_false`.
   - `iggi_a_clockedFull_notSingleEdge_deg1_false`: closes **100% of disjoint-edge (`deg ≤ 1`)
     `¬ IsSingleEdge H` under `HasClockedFullSliceA ∧ HasClockedFullSliceB`** (arbitrary mixed/cross
     orders, ZERO `hNoCross`!).
4. **Section 4 (Short-Name `< 55`-char Consumer Exports & Bridge into `iggi_a_v2_1cell_remaining`).**
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2IGGIACell1SignedClose
open HeadlineShadowGQuantumB2NativeR2NoCrossGradedContrast
open HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close
open HeadlineShadowGQuantumB2NativeR2IGGICommutantGuard
open HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder
open NoCrossOpRank4Close
open IGGIAOpRank4Close
open IGGIAOpRankLe3Close

namespace IGGIAOpRankLe3Finish

abbrev QMat := CMatrix Qubit Qubit
abbrev Matter := CMatrix Path Path
abbrev BusLabel (B : Type) := Qubit × B
abbrev BusMat (B : Type) := CMatrix (BusLabel B) (BusLabel B)
abbrev Gate (B : Type) := CMatrix (Whole (BusLabel B)) (Whole (BusLabel B))
abbrev SiteGate (B : Type) := CMatrix (Qubit × BusLabel B) (Qubit × BusLabel B)

/-! ## Section 1: Clocked Full-Slice Inactive Product & Clique + Shared-Basis `O` Monomiality -/

section ClockedInactiveAndBasisO

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private def colBusSpace (U : SiteGate B) (a : BusLabel B) : Submodule ℂ (BusLabel B → ℂ) :=
  Submodule.span ℂ (Set.range fun pq : Qubit × Qubit => fun r : BusLabel B => U (pq.1, r) (pq.2, a))

omit [DecidableEq B] [Nonempty B] in
private lemma orth_iSup_finset {ι : Type*} (s : Finset ι)
    (V : ι → Submodule ℂ (BusLabel B → ℂ)) (u : BusLabel B → ℂ)
    (hOrth : ∀ i ∈ s, ∀ v ∈ V i, star u ⬝ᵥ v = 0) :
    ∀ w ∈ ⨆ i ∈ s, V i, star u ⬝ᵥ w = 0 := by
  let L : (BusLabel B → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => star u ⬝ᵥ v
      map_add' := fun v₁ v₂ => dotProduct_add _ _ _
      map_smul' := fun c v => by simp [dotProduct_smul] }
  have hLe : (⨆ i ∈ s, V i) ≤ LinearMap.ker L := by
    refine iSup₂_le fun i hi v hv => ?_
    exact hOrth i hi v hv
  intro w hw
  exact hLe hw

omit [DecidableEq B] [Nonempty B] in
private lemma finrank_sum_le_of_pairwise_orth {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (V : ι → Submodule ℂ (BusLabel B → ℂ))
    (hOrth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ V i, ∀ v ∈ V j, star u ⬝ᵥ v = 0) :
    ∑ i ∈ s, Module.finrank ℂ (V i) ≤ Module.finrank ℂ (BusLabel B → ℂ) := by
  suffices h : ∑ i ∈ s, Module.finrank ℂ (V i) = Module.finrank ℂ (⨆ i ∈ s, V i : Submodule ℂ (BusLabel B → ℂ)) by
    rw [h]; exact Submodule.finrank_le _
  induction s using Finset.induction with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), V i : Submodule ℂ (BusLabel B → ℂ)) = ⊥ := by simp
    rw [Finset.sum_empty, hbot]
    exact (finrank_bot ℂ (BusLabel B → ℂ)).symm
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.iSup_insert]
    have hDisj : Disjoint (V a) (⨆ i ∈ s, V i) := by
      rw [Submodule.disjoint_def]
      intro x hxa hxs
      have hDot0 : star x ⬝ᵥ x = 0 :=
        orth_iSup_finset s V x (fun i hi v hv =>
          hOrth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
            (fun h => ha (h ▸ hi)) x hxa v hv) x hxs
      ext r
      have hSum0 : ∑ k : BusLabel B, Complex.normSq (x k) = 0 := by
        have hRe := congrArg Complex.re hDot0
        have hT : ∀ k, (star (x k) * x k).re = Complex.normSq (x k) := fun k => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        simpa [dotProduct, Pi.star_apply, Complex.re_sum, hT] using hRe
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hSum0 r (Finset.mem_univ r))
    have hSub := Submodule.finrank_sup_add_finrank_inf_eq (V a) (⨆ i ∈ s, V i)
    rw [Disjoint.eq_bot hDisj, finrank_bot, add_zero] at hSub
    rw [hSub, ih (fun i hi j hj => hOrth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

omit [Nonempty B] in
private lemma compressedEffect_trace_eq_diag_sum_f (ω : Matter) (W : Gate B) (a : BusLabel B) (X : BusMat B) :
    (compressedEffect ω W a * X).trace =
      ∑ q : Path, (W * (ω ⊗ₖ X) * Wᴴ) (q, a) (q, a) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, compressedEffect,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply,
    Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  have hL : ∀ i j : BusLabel B,
      (∑ p : Path, ∑ q : Path, ω p q *
        ∑ x : Path, ∑ k : BusLabel B,
          (∑ y : Path, ∑ l : BusLabel B,
            star (W (y, l) (q, i)) * ((if y = x then (1 : ℂ) else 0) * (if a = l ∧ a = k then 1 else 0))) *
          W (x, k) (p, j)) =
      ∑ q : Path, ∑ p : Path, ∑ r : Path,
        W (q, a) (p, j) * ω p r * star (W (q, a) (r, i)) := by
    intro i j
    have hIn : ∀ p q : Path,
        (∑ x : Path, ∑ k : BusLabel B,
          (∑ y : Path, ∑ l : BusLabel B,
            star (W (y, l) (q, i)) * ((if y = x then (1 : ℂ) else 0) * (if a = l ∧ a = k then 1 else 0))) *
          W (x, k) (p, j)) =
        ∑ x : Path, star (W (x, a) (q, i)) * W (x, a) (p, j) := by
      intro p q
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single a]
      · congr 1
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro l _ hl; simp [Ne.symm hl]
          · intro hm; exact (hm (Finset.mem_univ a)).elim
        · intro y _ hy; refine Finset.sum_eq_zero fun l _ => by simp [hy]
        · intro hm; exact (hm (Finset.mem_univ x)).elim
      · intro k _ hk
        rw [Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]), zero_mul]
      · intro hm; exact (hm (Finset.mem_univ a)).elim
    simp_rw [hIn, Finset.mul_sum]
    trans ∑ q : Path, ∑ p : Path, ∑ r : Path, ω p r * (star (W (q, a) (r, i)) * W (q, a) (p, j))
    · trans ∑ p : Path, ∑ x : Path, ∑ q : Path, ω p q * (star (W (x, a) (q, i)) * W (x, a) (p, j))
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun r _ => by ring
  simp_rw [hL, Finset.sum_mul]
  trans ∑ q : Path, ∑ i : BusLabel B, ∑ j : BusLabel B, ∑ p : Path, ∑ r : Path,
      W (q, a) (p, j) * ω p r * star (W (q, a) (r, i)) * X j i
  · trans ∑ i : BusLabel B, ∑ q : Path, ∑ j : BusLabel B, ∑ p : Path, ∑ r : Path,
        W (q, a) (p, j) * ω p r * star (W (q, a) (r, i)) * X j i
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_comm
    · rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun q _ => ?_
    symm
    trans ∑ i : BusLabel B, ∑ j : BusLabel B, ∑ p : Path, ∑ r : Path,
        W (q, a) (p, j) * (ω p r * X j i) * star (W (q, a) (r, i))
    · trans ∑ r : Path, ∑ i : BusLabel B, ∑ p : Path, ∑ j : BusLabel B,
          W (q, a) (p, j) * (ω p r * X j i) * star (W (q, a) (r, i))
      · rfl
      · trans ∑ i : BusLabel B, ∑ r : Path, ∑ p : Path, ∑ j : BusLabel B,
            W (q, a) (p, j) * (ω p r * X j i) * star (W (q, a) (r, i))
        · rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl fun i _ => ?_
          trans ∑ r : Path, ∑ j : BusLabel B, ∑ p : Path,
              W (q, a) (p, j) * (ω p r * X j i) * star (W (q, a) (r, i))
          · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring

/-- **CLOCKED FULL-SLICE INACTIVE PRODUCT & CLIQUE THEOREM (SITE A, ZERO `r_op = 4`, ZERO `hNoCross`):**
Upgrades `ctx_fullSliceA_inactive_product_and_clique` from `HasFullAliceSliceSpan` to
`HasClockedFullSliceA` using ONLY `clockedFullSlice_nonedge_colVec_orth_A` and `ctx.hAnn.2`! -/
theorem clockedFullA_inactive_product_and_clique (ctx : QuantumContext B)
    (hFull : HasClockedFullSliceA ctx)
    (H : BusMat B) (_hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (U : SiteGate B) (hU : localLiftA U ∈ ctx.G) (hUadj : (localLiftA U)ᴴ ∈ ctx.G)
    (a : BusLabel B) (haInact : ∀ b : BusLabel B, H a b = 0) :
    ∃ (v : BusLabel B → ℂ) (W : QMat),
      (star v ⬝ᵥ v = 1) ∧ Wᴴ * W = 1 ∧
      (∀ p q : Qubit, ∀ r : BusLabel B, U (p, r) (q, a) = v r * W p q) ∧
      (∀ r s : BusLabel B, r ≠ s → H r s = 0 → v r = 0 ∨ v s = 0) := by
  have hUnit : Uᴴ * U = 1 := (localLiftA_unitary_pair ctx U hU).1
  let I₀ : Finset (BusLabel B) := Finset.univ.filter fun x => ∀ y : BusLabel B, H x y = 0
  let A_H : Finset (BusLabel B) := Finset.univ.filter fun x => ∃ y : BusLabel B, H x y ≠ 0
  have hCardPart : I₀.card + A_H.card = Fintype.card (BusLabel B) := by
    have hDisj : Disjoint I₀ A_H := by
      rw [Finset.disjoint_filter]
      intro x _ h1 ⟨y, hy⟩; exact hy (h1 y)
    have hUnion : I₀ ∪ A_H = Finset.univ := by
      ext x; simp only [I₀, A_H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h : ∀ y, H x y = 0
      · exact Or.inl h
      · push_neg at h; exact Or.inr h
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, Finset.card_univ]
  have hOrthXY : ∀ x ∈ I₀, ∀ y : BusLabel B, x ≠ y →
      ∀ u ∈ colBusSpace U x, ∀ v ∈ colBusSpace U y, star u ⬝ᵥ v = 0 := by
    intro x hx y hxy u hu v hv
    have hGen : ∀ (p₁ q₁ p₂ q₂ : Qubit),
        star (fun r : BusLabel B => U (p₁, r) (q₁, x)) ⬝ᵥ (fun r : BusLabel B => U (p₂, r) (q₂, y)) = 0 := by
      intro p₁ q₁ p₂ q₂
      have hC := clockedFullSlice_nonedge_colVec_orth_A ctx H hKern U hU y x hxy.symm
        ((Finset.mem_filter.mp hx).2 y) (hFull y.1 x.1) p₂ p₁ q₂ q₁
      simpa [dotProduct, Pi.star_apply, mul_comm] using hC
    refine Submodule.span_induction (p := fun u _ => star u ⬝ᵥ v = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨⟨p₁, q₁⟩, rfl⟩
      refine Submodule.span_induction (p := fun v _ => star (fun r => U (p₁, r) (q₁, x)) ⬝ᵥ v = 0)
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨⟨p₂, q₂⟩, rfl⟩; exact hGen p₁ q₁ p₂ q₂
      · simp
      · intro w₁ w₂ _ _ h₁ h₂; rw [dotProduct_add, h₁, h₂, add_zero]
      · intro c w _ hw; rw [dotProduct_smul, hw, smul_zero]
    · simp
    · intro w₁ w₂ _ _ h₁ h₂; rw [star_add, add_dotProduct, h₁, h₂, add_zero]
    · intro c w _ hw; rw [star_smul, smul_dotProduct, hw, smul_zero]
  have hGe1 : ∀ x ∈ I₀, 1 ≤ Module.finrank ℂ (colBusSpace U x) := by
    intro x _
    have hUnit0 := congrFun (congrFun hUnit (0, x)) (0, x)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hUnit0
    have hNe0 : ∃ p : Qubit, ∃ r : BusLabel B, U (p, r) (0, x) ≠ 0 := by
      by_contra hall; push_neg at hall
      have h0 : (∑ y : Qubit × BusLabel B, star (U y (0, x)) * U y (0, x)) = 0 :=
        Finset.sum_eq_zero fun ⟨p, r⟩ _ => by rw [hall p r, mul_zero]
      rw [h0] at hUnit0; exact zero_ne_one hUnit0
    obtain ⟨p₀, r₀, hp₀⟩ := hNe0
    have hMem : (fun r : BusLabel B => U (p₀, r) (0, x)) ∈ colBusSpace U x :=
      Submodule.subset_span ⟨(p₀, 0), rfl⟩
    have hVecNe : (⟨fun r => U (p₀, r) (0, x), hMem⟩ : colBusSpace U x) ≠ 0 := by
      intro h0; exact hp₀ (congrFun (congrArg Subtype.val h0) r₀)
    have hNontriv : Nontrivial (colBusSpace U x) := ⟨⟨_, 0, hVecNe⟩⟩
    exact Module.finrank_pos.nat_succ_le
  let E_act : Submodule ℂ (BusLabel B → ℂ) := ⨆ y ∈ A_H, colBusSpace U y
  have hActGe : A_H.card ≤ Module.finrank ℂ E_act := by
    let cols : Qubit × A_H → (Qubit → E_act) := fun ⟨q, y⟩ p =>
      ⟨fun r => U (p, r) (q, y.1),
        Submodule.mem_iSup_of_mem y.1 (Submodule.mem_iSup_of_mem y.2
          (Submodule.subset_span ⟨(p, q), rfl⟩))⟩
    have hLI : LinearIndependent ℂ cols := by
      rw [Fintype.linearIndependent_iff]
      intro g hg ⟨q₀, y₀⟩
      have hDot : ∑ p : Qubit, ∑ r : BusLabel B,
          star (U (p, r) (q₀, y₀.1)) * (∑ idx : Qubit × A_H, g idx * U (p, r) (idx.1, idx.2.1)) = 0 := by
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => ?_
        have hp := congrFun (congrArg Subtype.val (congrFun hg p)) r
        simp only [Finset.sum_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, cols] at hp
        rw [hp, mul_zero]
      have hSwap :
          (∑ p : Qubit, ∑ r : BusLabel B,
            star (U (p, r) (q₀, y₀.1)) * (∑ idx : Qubit × A_H, g idx * U (p, r) (idx.1, idx.2.1))) =
          ∑ idx : Qubit × A_H, g idx *
            (∑ x : Qubit × BusLabel B, star (U x (q₀, y₀.1)) * U x (idx.1, idx.2.1)) := by
        simp_rw [Finset.mul_sum, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        calc
          ∑ p, ∑ r, ∑ idx, star (U (p, r) (q₀, y₀.1)) * (g idx * U (p, r) (idx.1, idx.2.1))
              = ∑ p, ∑ idx, ∑ r, star (U (p, r) (q₀, y₀.1)) * (g idx * U (p, r) (idx.1, idx.2.1)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ idx, ∑ p, ∑ r, star (U (p, r) (q₀, y₀.1)) * (g idx * U (p, r) (idx.1, idx.2.1)) :=
                Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun p _ =>
                Finset.sum_congr rfl fun r _ => by ring
      rw [hSwap] at hDot
      have hEval : ∀ idx : Qubit × A_H,
          (∑ x : Qubit × BusLabel B, star (U x (q₀, y₀.1)) * U x (idx.1, idx.2.1)) =
          if idx = (q₀, y₀) then 1 else 0 := by
        intro ⟨q, y⟩
        have hE := congrFun (congrFun hUnit (q₀, y₀.1)) (q, y.1)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hE
        rw [hE]
        by_cases hEq : (q, y) = (q₀, y₀)
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; simp
        · have hNe : (q₀, y₀.1) ≠ (q, y.1) := by
            intro h; apply hEq
            exact Prod.ext (congrArg Prod.fst h).symm (Subtype.ext (congrArg Prod.snd h).symm)
          simp [hEq, hNe]
      simp_rw [hEval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at hDot
      simpa only [Finset.mem_univ, ↓reduceIte] using hDot
    have hLe := hLI.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_coe, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at hLe
    have hCardQ : Fintype.card Qubit = 2 := by decide
    rw [hCardQ] at hLe
    omega
  let Vfam : Option (BusLabel B) → Submodule ℂ (BusLabel B → ℂ) := fun o =>
    match o with
    | some x => colBusSpace U x
    | none => E_act
  let sfam : Finset (Option (BusLabel B)) := insert none (I₀.image some)
  have hOrthFam : ∀ i ∈ sfam, ∀ j ∈ sfam, i ≠ j →
      ∀ u ∈ Vfam i, ∀ v ∈ Vfam j, star u ⬝ᵥ v = 0 := by
    intro i hi j hj hij u hu v hv
    have hDotSymm : ∀ x y : BusLabel B → ℂ, star y ⬝ᵥ x = 0 → star x ⬝ᵥ y = 0 := by
      intro x y h0
      have hs := congrArg star h0
      rw [star_zero] at hs
      have hEq : star (star y ⬝ᵥ x) = star x ⬝ᵥ y := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      rwa [hEq] at hs
    have hOrthAct : ∀ x ∈ I₀, ∀ u ∈ colBusSpace U x, ∀ w ∈ E_act, star u ⬝ᵥ w = 0 := by
      intro x hx u hu w hw
      exact orth_iSup_finset A_H (colBusSpace U) u (fun y hy z hz => by
        have hxy : x ≠ y := by
          rintro rfl
          obtain ⟨z₀, hz₀⟩ := (Finset.mem_filter.mp hy).2
          exact hz₀ ((Finset.mem_filter.mp hx).2 z₀)
        exact hOrthXY x hx y hxy u hu z hz) w hw
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some y =>
        have hy : y ∈ I₀ := by
          simp only [sfam, Finset.mem_insert, Finset.mem_image, Option.some.injEq,
            reduceCtorEq, false_or] at hj
          obtain ⟨y', hy', rfl⟩ := hj; exact hy'
        exact hDotSymm u v (hOrthAct y hy v hv u hu)
    | some x =>
      have hx : x ∈ I₀ := by
        simp only [sfam, Finset.mem_insert, Finset.mem_image, Option.some.injEq,
          reduceCtorEq, false_or] at hi
        obtain ⟨x', hx', rfl⟩ := hi; exact hx'
      cases j with
      | none => exact hOrthAct x hx u hu v hv
      | some y =>
        have hxy : x ≠ y := fun h => hij (congrArg some h)
        exact hOrthXY x hx y hxy u hu v hv
  have hSumLe := finrank_sum_le_of_pairwise_orth sfam Vfam hOrthFam
  have hNoneNotMem : (none : Option (BusLabel B)) ∉ I₀.image some := by simp
  rw [Finset.sum_insert hNoneNotMem, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at hSumLe
  simp only [Vfam, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] at hSumLe
  have haMem : a ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, haInact⟩
  have hFinrankA : Module.finrank ℂ (colBusSpace U a) = 1 := by
    have hGeSum : I₀.card ≤ ∑ x ∈ I₀, Module.finrank ℂ (colBusSpace U x) := by
      calc I₀.card = ∑ _x ∈ I₀, 1 := by simp
        _ ≤ ∑ x ∈ I₀, Module.finrank ℂ (colBusSpace U x) := Finset.sum_le_sum hGe1
    have hEqSum : ∑ x ∈ I₀, Module.finrank ℂ (colBusSpace U x) = I₀.card := by omega
    have hSplitA : ∑ x ∈ I₀, Module.finrank ℂ (colBusSpace U x) =
        Module.finrank ℂ (colBusSpace U a) + ∑ x ∈ I₀.erase a, Module.finrank ℂ (colBusSpace U x) :=
      (Finset.add_sum_erase I₀ _ haMem).symm
    have hEraseGe : (I₀.erase a).card ≤ ∑ x ∈ I₀.erase a, Module.finrank ℂ (colBusSpace U x) := by
      calc (I₀.erase a).card = ∑ _x ∈ I₀.erase a, 1 := by simp
        _ ≤ ∑ x ∈ I₀.erase a, Module.finrank ℂ (colBusSpace U x) :=
            Finset.sum_le_sum fun x hx => hGe1 x (Finset.mem_of_mem_erase hx)
    have hCardErase : (I₀.erase a).card + 1 = I₀.card := by
      rw [Finset.card_erase_of_mem haMem]
      have hPos : 0 < I₀.card := Finset.card_pos.mpr ⟨a, haMem⟩
      omega
    have hA1 : 1 ≤ Module.finrank ℂ (colBusSpace U a) := hGe1 a haMem
    omega
  have hPosDim : 0 < Module.finrank ℂ (colBusSpace U a) := by omega
  haveI : Nontrivial (colBusSpace U a) := Module.nontrivial_of_finrank_pos hPosDim
  obtain ⟨⟨v₀, hv₀Mem⟩, hv₀Ne⟩ := exists_ne (0 : colBusSpace U a)
  have hv₀VecNe : v₀ ≠ 0 := fun h => hv₀Ne (Subtype.ext h)
  have hNormSqPos : 0 < ∑ r : BusLabel B, Complex.normSq (v₀ r) := by
    have ⟨r₀, hr₀⟩ : ∃ r₀, v₀ r₀ ≠ 0 := by
      by_contra h; push_neg at h; exact hv₀VecNe (funext h)
    exact Finset.sum_pos' (fun r _ => Complex.normSq_nonneg _) ⟨r₀, Finset.mem_univ r₀, Complex.normSq_pos.mpr hr₀⟩
  let nrm : ℝ := Real.sqrt (∑ r : BusLabel B, Complex.normSq (v₀ r))
  have hnrmPos : 0 < nrm := Real.sqrt_pos.mpr hNormSqPos
  let v : BusLabel B → ℂ := ((nrm⁻¹ : ℝ) : ℂ) • v₀
  have hvMem : v ∈ colBusSpace U a := Submodule.smul_mem _ _ hv₀Mem
  have hvUnit : star v ⬝ᵥ v = 1 := by
    have hSumEq : star v₀ ⬝ᵥ v₀ = ((∑ r : BusLabel B, Complex.normSq (v₀ r) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hSq : nrm ^ 2 = ∑ r : BusLabel B, Complex.normSq (v₀ r) := Real.sq_sqrt hNormSqPos.le
    calc star v ⬝ᵥ v
        = ((nrm⁻¹ : ℝ) : ℂ) * ((nrm⁻¹ : ℝ) : ℂ) * (star v₀ ⬝ᵥ v₀) := by
          simp only [v, star_smul, smul_dotProduct, dotProduct_smul, Complex.star_def,
            Complex.conj_ofReal, smul_eq_mul]; ring
      _ = ((nrm⁻¹ * nrm⁻¹ * nrm ^ 2 : ℝ) : ℂ) := by
          rw [hSumEq, ← hSq]; push_cast; ring
      _ = 1 := by
          have hn : nrm ≠ 0 := hnrmPos.ne'
          rw [show nrm⁻¹ * nrm⁻¹ * nrm ^ 2 = 1 by field_simp [hn], Complex.ofReal_one]
  have hSpanV : ∀ u ∈ colBusSpace U a, u = (star v ⬝ᵥ u) • v := by
    intro u hu
    have hSpanTop : Submodule.span ℂ ({⟨v, hvMem⟩} : Set (colBusSpace U a)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hvSubNe : (⟨v, hvMem⟩ : colBusSpace U a) ≠ 0 := by
        intro h0
        have h1 : v = 0 := congrArg Subtype.val h0
        rw [h1, star_zero, zero_dotProduct] at hvUnit
        exact zero_ne_one hvUnit
      rw [finrank_span_singleton hvSubNe, hFinrankA]
    have hMemS : (⟨u, hu⟩ : colBusSpace U a) ∈ Submodule.span ℂ ({⟨v, hvMem⟩} : Set (colBusSpace U a)) := by
      rw [hSpanTop]; trivial
    rw [Submodule.mem_span_singleton] at hMemS
    obtain ⟨c, hc⟩ := hMemS
    have huEq : u = c • v := (congrArg Subtype.val hc).symm
    have hcEq : star v ⬝ᵥ u = c := by
      rw [huEq, dotProduct_smul, hvUnit, smul_eq_mul, mul_one]
    rw [hcEq]; exact huEq
  let W : QMat := fun p q => star v ⬝ᵥ (fun r : BusLabel B => U (p, r) (q, a))
  have hFact : ∀ p q : Qubit, ∀ r : BusLabel B, U (p, r) (q, a) = v r * W p q := by
    intro p q r
    have hEq := congrFun (hSpanV (fun r => U (p, r) (q, a)) (Submodule.subset_span ⟨(p, q), rfl⟩)) r
    simpa [W, Pi.smul_apply, smul_eq_mul, mul_comm] using hEq
  have hWUnit : Wᴴ * W = 1 := by
    ext q₁ q₂
    have hE := congrFun (congrFun hUnit (q₁, a)) (q₂, a)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hE ⊢
    simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B), hFact, star_mul'] at hE
    have hPull :
        (∑ p : Qubit, ∑ r : BusLabel B, star (v r) * star (W p q₁) * (v r * W p q₂)) =
        (star v ⬝ᵥ v) * ∑ p : Qubit, star (W p q₁) * W p q₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hPull, hvUnit, one_mul] at hE
    simpa only [Prod.mk.injEq, and_true] using hE
  have hClique : ∀ r s : BusLabel B, r ≠ s → H r s = 0 → v r = 0 ∨ v s = 0 := by
    intro r s hrs hHrs
    have hInK : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single s r (1 : ℂ)) := by
      rw [hKern]
      refine ⟨fun i => ?_, ?_⟩
      · simp only [Matrix.single_apply]
        have h : ¬ (s = i ∧ r = i) := fun ⟨hs, hr⟩ => hrs (hr.trans hs.symm)
        simp [h]
      · rw [Matrix.trace_mul_single]; simp [hHrs]
    have hPop := (ctx.hAnn (localLiftA U)ᴴ hUadj _ hInK).2 a
    rw [compressedEffect_trace_eq_diag_sum_f] at hPop
    have hLiftAdj : (localLiftA U)ᴴ = localLiftA Uᴴ := HeadlineShadowGQFTExclusion.localLiftA_conjTranspose U
    have hWRight : W * Wᴴ = 1 := mul_eq_one_comm.mp hWUnit
    have hDiagVal :
        (∑ q : Path, ((localLiftA U)ᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single s r (1 : ℂ)) *
            ((localLiftA U)ᴴ)ᴴ) (q, a) (q, a)) =
          star (v s) * v r := by
      rw [Matrix.conjTranspose_conjTranspose, hLiftAdj]
      have hBack : localLiftA U = (localLiftA Uᴴ)ᴴ := by rw [← hLiftAdj, Matrix.conjTranspose_conjTranspose]
      rw [hBack]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.single_apply, Fintype.sum_prod_type (α₁ := Path),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), HeadlineShadowGQFTExclusion.localLiftA_apply]
      have hTerm (q_a q_b : Qubit) :
          (∑ r_a : Qubit, ∑ r_b : Qubit, ∑ j : BusLabel B,
            (∑ p_a : Qubit, ∑ p_b : Qubit, ∑ i : BusLabel B,
              ((if q_b = p_b then (1 : ℂ) else 0) * star (U (p_a, i) (q_a, a))) *
                (ctx.ω.matrix (p_a, p_b) (r_a, r_b) * (if s = i ∧ r = j then 1 else 0))) *
            star ((if q_b = r_b then (1 : ℂ) else 0) * star (U (r_a, j) (q_a, a)))) =
          star (v s) * v r *
            ∑ p_a : Qubit, ∑ r_a : Qubit,
              (W r_a q_a * star (W p_a q_a)) * ctx.ω.matrix (p_a, q_b) (r_a, q_b) := by
        have hInner (r_a r_b : Qubit) (j : BusLabel B) :
            (∑ p_a : Qubit, ∑ p_b : Qubit, ∑ i : BusLabel B,
              ((if q_b = p_b then (1 : ℂ) else 0) * star (U (p_a, i) (q_a, a))) *
                (ctx.ω.matrix (p_a, p_b) (r_a, r_b) * (if s = i ∧ r = j then 1 else 0))) =
            if j = r then ∑ p_a : Qubit, star (U (p_a, s) (q_a, a)) * ctx.ω.matrix (p_a, q_b) (r_a, r_b)
            else 0 := by
          by_cases hjr : j = r
          · subst hjr; simp only [↓reduceIte, and_true]
            refine Finset.sum_congr rfl fun p_a _ => ?_
            rw [Finset.sum_eq_single q_b]
            · rw [Finset.sum_eq_single s]
              · simp
              · intro i _ his; simp [Ne.symm his]
              · intro hm; exact (hm (Finset.mem_univ s)).elim
            · intro p_b _ hpb; refine Finset.sum_eq_zero fun i _ => by simp [Ne.symm hpb]
            · intro hm; exact (hm (Finset.mem_univ q_b)).elim
          · simp only [hjr, ↓reduceIte]
            refine Finset.sum_eq_zero fun p_a _ => Finset.sum_eq_zero fun p_b _ =>
              Finset.sum_eq_zero fun i _ => by simp [Ne.symm hjr]
        simp_rw [hInner]
        trans ∑ r_a : Qubit, ∑ p_a : Qubit,
            star (U (p_a, s) (q_a, a)) * ctx.ω.matrix (p_a, q_b) (r_a, q_b) * U (r_a, r) (q_a, a)
        · refine Finset.sum_congr rfl fun r_a _ => ?_
          rw [Finset.sum_eq_single q_b]
          · rw [Finset.sum_eq_single r]
            · simp only [↓reduceIte, one_mul, star_star, Finset.sum_mul]
            · intro j _ hj; simp [hj]
            · intro hm; exact (hm (Finset.mem_univ r)).elim
          · intro r_b _ hrb; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hrb]
          · intro hm; exact (hm (Finset.mem_univ q_b)).elim
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p_a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r_a _ => ?_
          rw [hFact p_a q_a s, hFact r_a q_a r, star_mul']; ring
      simp_rw [hTerm]
      have hSumQ :
          (∑ q_a : Qubit, ∑ q_b : Qubit, star (v s) * v r *
            ∑ p_a : Qubit, ∑ r_a : Qubit, (W r_a q_a * star (W p_a q_a)) * ctx.ω.matrix (p_a, q_b) (r_a, q_b)) =
          star (v s) * v r *
            ∑ q_b : Qubit, ∑ p_a : Qubit, ∑ r_a : Qubit,
              (∑ q_a : Qubit, W r_a q_a * star (W p_a q_a)) * ctx.ω.matrix (p_a, q_b) (r_a, q_b) := by
        simp_rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q_b _ => ?_
        trans ∑ p_a : Qubit, ∑ r_a : Qubit, ∑ q_a : Qubit,
            (W r_a q_a * star (W p_a q_a)) * ctx.ω.matrix (p_a, q_b) (r_a, q_b)
        · trans ∑ p_a : Qubit, ∑ q_a : Qubit, ∑ r_a : Qubit,
              (W r_a q_a * star (W p_a q_a)) * ctx.ω.matrix (p_a, q_b) (r_a, q_b)
          · rw [Finset.sum_comm]
          · refine Finset.sum_congr rfl fun p_a _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun p_a _ => Finset.sum_congr rfl fun r_a _ => by rw [Finset.sum_mul]
      rw [hSumQ]
      have hWR : ∀ r_a p_a : Qubit, (∑ q_a : Qubit, W r_a q_a * star (W p_a q_a)) = if r_a = p_a then 1 else 0 := fun r_a p_a => by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun hWRight r_a) p_a
      simp_rw [hWR]
      have hTr1 : ∑ q_b : Qubit, ∑ p_a : Qubit, ∑ r_a : Qubit,
          (if r_a = p_a then (1 : ℂ) else 0) * ctx.ω.matrix (p_a, q_b) (r_a, q_b) = 1 := by
        have hIn : ∀ q_b p_a : Qubit, ∑ r_a : Qubit,
            (if r_a = p_a then (1 : ℂ) else 0) * ctx.ω.matrix (p_a, q_b) (r_a, q_b) =
            ctx.ω.matrix (p_a, q_b) (p_a, q_b) := fun q_b p_a => by
          rw [Finset.sum_eq_single p_a]
          · simp
          · intro r_a _ hr; simp [hr]
          · intro hm; exact (hm (Finset.mem_univ p_a)).elim
        simp_rw [hIn]
        rw [Finset.sum_comm]
        simpa [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] using ctx.ω.trace_one
      rw [hTr1, mul_one]
    rw [hDiagVal] at hPop
    rcases mul_eq_zero.mp hPop with hs0 | hr0
    · exact Or.inr (star_eq_zero.mp hs0)
    · exact Or.inl hr0
  exact ⟨v, W, hvUnit, hWUnit, hFact, hClique⟩

/-- Exact `A ↔ B` mirror of `clockedFullA_inactive_product_and_clique`. -/
theorem clockedFullB_inactive_product_and_clique (ctx : QuantumContext B)
    (hFull : HasClockedFullSliceB ctx)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (V : SiteGate B) (hV : localLiftB V ∈ ctx.G) (hVadj : (localLiftB V)ᴴ ∈ ctx.G)
    (a : BusLabel B) (haInact : ∀ b : BusLabel B, H a b = 0) :
    ∃ (v : BusLabel B → ℂ) (W : QMat),
      (star v ⬝ᵥ v = 1) ∧ Wᴴ * W = 1 ∧
      (∀ p q : Qubit, ∀ r : BusLabel B, V (p, r) (q, a) = v r * W p q) ∧
      (∀ r s : BusLabel B, r ≠ s → H r s = 0 → v r = 0 ∨ v s = 0) :=
  clockedFullA_inactive_product_and_clique ctx.swap hFull H hH (ctx_swap_kern ctx H hKern)
    V (ctx_swap_liftA_mem ctx V hV)
    (by
      rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      exact ctx_swap_liftA_mem ctx Vᴴ (by simpa [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose] using hVadj))
    a haInact

/-- **CLOCKED FULL-SLICE SHARED-BASIS `O` MONOMIALITY (SITE A, ZERO `r_op = 4`, ZERO `hNoCross`):**
Upgrades `siteA_isBusMonomialInBasis_O` from `HasFullAliceSliceSpan` to `HasClockedFullSliceA`! -/
theorem clockedFullA_siteA_isBusMonomialInBasis_O (ctx : QuantumContext B)
    (hFullA : HasClockedFullSliceA ctx)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (u v a₀ : BusLabel B) (huv : u ≠ v) (ha₀u : a₀ ≠ u) (ha₀v : a₀ ≠ v)
    (hSE : ∀ i j : BusLabel B, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (g₀ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G) (hg₀H : (localLiftA g₀)ᴴ ∈ ctx.G)
    (w₀ : BusLabel B → ℂ) (W₀ : QMat)
    (hw₀_unit : star w₀ ⬝ᵥ w₀ = 1) (hw₀_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → w₀ k = 0)
    (hW₀L : W₀ᴴ * W₀ = 1)
    (hg₀_col : ∀ (p q : Qubit) (r : BusLabel B), g₀ (p, r) (q, a₀) = w₀ r * W₀ p q)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hgH : (localLiftA g)ᴴ ∈ ctx.G) :
    ∃ (σ : Equiv.Perm (BusLabel B)) (U : BusLabel B → QMat),
      (∀ j, (U j)ᴴ * U j = 1 ∧ U j * (U j)ᴴ = 1) ∧
      ∀ (p q : Qubit) (r j : BusLabel B),
        (((1 : QMat) ⊗ₖ (singleEdgeBasisO u v w₀)ᴴ) * g * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀))
          (p, r) (q, j) = if r = σ j then U j p q else 0 := by
  let O := singleEdgeBasisO u v w₀
  have ⟨hOL, hOR⟩ := singleEdgeBasisO_unitary u v huv w₀ hw₀_unit hw₀_supp
  have hW₀R : W₀ * W₀ᴴ = 1 := mul_eq_one_comm.mp hW₀L
  have hInact_H0 : ∀ a : BusLabel B, a ≠ u → a ≠ v → ∀ b : BusLabel B, H a b = 0 := by
    intro a hau hav b; by_contra h0
    rcases hSE a b h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hau rfl
    · exact hav rfl
  have hInactCol : ∀ (g' : SiteGate B), localLiftA g' ∈ ctx.G → (localLiftA g')ᴴ ∈ ctx.G →
      ∀ a : BusLabel B, a ≠ u → a ≠ v →
      ∃ (r_a : BusLabel B) (U_a : QMat),
        (U_aᴴ * U_a = 1 ∧ U_a * U_aᴴ = 1) ∧
        ∀ (p q : Qubit) (r : BusLabel B),
          (((1 : QMat) ⊗ₖ Oᴴ) * g') (p, r) (q, a) = if r = r_a then U_a p q else 0 := by
    intro g' hg' hg'H a hau hav
    obtain ⟨vg, Wg, hvgU, hWgL, hg'_fac, hClique⟩ :=
      clockedFullA_inactive_product_and_clique ctx hFullA H hH hKern g' hg' hg'H a (hInact_H0 a hau hav)
    have hWgR : Wg * Wgᴴ = 1 := mul_eq_one_comm.mp hWgL
    let c_vec : BusLabel B → ℂ := fun r => ∑ s : BusLabel B, star (O s r) * vg s
    have hProdEntry : ∀ (p q : Qubit) (r : BusLabel B),
        (((1 : QMat) ⊗ₖ Oᴴ) * g') (p, r) (q, a) = c_vec r * Wg p q := fun p q r => by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, one_mul, hg'_fac, c_vec, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
      · intro x _ hx; refine Finset.sum_eq_zero fun s _ => by simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ p)).elim
    have hc_unit : star c_vec ⬝ᵥ c_vec = 1 := by
      have h1 : ∑ r : BusLabel B, star (c_vec r) * c_vec r = ∑ s : BusLabel B, star (vg s) * vg s := by
        have hT : ∀ r : BusLabel B, star (c_vec r) * c_vec r =
            ∑ s₁ : BusLabel B, ∑ s₂ : BusLabel B, star (vg s₁) * vg s₂ * (O s₁ r * star (O s₂ r)) := fun r => by
          simp only [c_vec, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => by ring
        simp_rw [hT]; rw [Finset.sum_comm]
        trans ∑ s₁ : BusLabel B, ∑ s₂ : BusLabel B, star (vg s₁) * vg s₂ *
            (∑ r : BusLabel B, O s₁ r * star (O s₂ r))
        · refine Finset.sum_congr rfl fun s₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₂ _ => by rw [← Finset.mul_sum]
        · refine Finset.sum_congr rfl fun s₁ _ => ?_
          rw [Finset.sum_eq_single s₁]
          · have hO1 : ∑ r : BusLabel B, O s₁ r * star (O s₁ r) = 1 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hOR s₁) s₁
            rw [hO1, mul_one]
          · intro s₂ _ hs2
            have hO0 : ∑ r : BusLabel B, O s₁ r * star (O s₂ r) = 0 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Ne.symm hs2] using congrFun (congrFun hOR s₁) s₂
            rw [hO0, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ s₁)).elim
      simpa [dotProduct, Pi.star_apply] using h1.trans hvgU
    have hSingle : ∃ r_a : BusLabel B, ∀ r : BusLabel B, r ≠ r_a → c_vec r = 0 := by
      by_cases hUV : vg u = 0 ∧ vg v = 0
      · obtain ⟨r₀, hr₀⟩ : ∃ r : BusLabel B, vg r ≠ 0 := by
          by_contra h; push_neg at h
          have h0 : star vg ⬝ᵥ vg = 0 := Finset.sum_eq_zero fun r _ => by simp [h r]
          rw [h0] at hvgU; exact zero_ne_one hvgU
        have hr₀u : r₀ ≠ u := fun h => hr₀ (h ▸ hUV.1)
        have hr₀v : r₀ ≠ v := fun h => hr₀ (h ▸ hUV.2)
        have hvg0 : ∀ s : BusLabel B, s ≠ r₀ → vg s = 0 := fun s hs => by
          rcases hClique s r₀ hs (by
            have hSym : H s r₀ = star (H r₀ s) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq s) r₀).symm
            rw [hSym, hInact_H0 r₀ hr₀u hr₀v s, star_zero]) with h1 | h2
          · exact h1
          · exact (hr₀ h2).elim
        refine ⟨r₀, fun r hr => ?_⟩
        simp only [c_vec]
        rw [Finset.sum_eq_single r₀]
        · simp only [O, singleEdgeBasisO]
          by_cases hru : r = u
          · subst hru; simp [hw₀_supp r₀ hr₀u hr₀v]
          · by_cases hrv : r = v
            · subst hrv; simp [hru, hr₀u, hr₀v]
            · simp [hru, hrv, Ne.symm hr]
        · intro s _ hs; simp [hvg0 s hs]
        · intro hm; exact (hm (Finset.mem_univ r₀)).elim
      · have hvg_out : ∀ s : BusLabel B, s ≠ u → s ≠ v → vg s = 0 := fun s hsu hsv => by
          have hExUV : ∃ t : BusLabel B, (t = u ∨ t = v) ∧ vg t ≠ 0 := by
            by_cases hu : vg u ≠ 0
            · exact ⟨u, Or.inl rfl, hu⟩
            · push_neg at hu; exact ⟨v, Or.inr rfl, fun hv => hUV ⟨hu, hv⟩⟩
          obtain ⟨t, ht, hvt⟩ := hExUV
          have hst : s ≠ t := by rcases ht with rfl | rfl <;> assumption
          rcases hClique s t hst (hInact_H0 s hsu hsv t) with h1 | h2
          · exact h1
          · exact (hvt h2).elim
        have hc_out : ∀ r : BusLabel B, r ≠ u → r ≠ v → c_vec r = 0 := fun r hru hrv => by
          simp only [c_vec]
          refine Finset.sum_eq_zero fun s _ => ?_
          by_cases hs : s = u ∨ s = v
          · rcases hs with rfl | rfl <;> simp [O, singleEdgeBasisO, hru, hrv, Ne.symm hru, Ne.symm hrv]
          · push_neg at hs; simp [hvg_out s hs.1 hs.2]
        have hg0g' : localLiftA (g₀ᴴ * g') ∈ ctx.G := by
          have hEq : localLiftA (g₀ᴴ * g') = (localLiftA g₀)ᴴ * localLiftA g' := by
            rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
            ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
            simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.mul_apply,
              Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
            symm
            by_cases hb : b₁ = b₂
            · subst hb; simp only [↓reduceIte, one_mul]
              trans ∑ y : Qubit, ∑ x : Qubit, ∑ k : BusLabel B,
                  (if b₁ = y then (1 : ℂ) else 0) * g₀ᴴ (a₁, m₁) (x, k) *
                  ((if y = b₁ then (1 : ℂ) else 0) * g' (x, k) (a₂, m₂))
              · rw [Finset.sum_comm]
              · rw [Finset.sum_eq_single b₁]
                · simp [Fintype.sum_prod_type]
                · intro y _ hy; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => by simp [hy]
                · intro hm; exact (hm (Finset.mem_univ b₁)).elim
            · simp only [hb, ↓reduceIte, zero_mul]
              refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
              by_cases h1 : b₁ = y
              · subst h1; simp [hb]
              · simp [h1]
          rw [hEq]; exact ctx.hG_mul _ hg₀H _ hg'
        have hg0g'H : (localLiftA (g₀ᴴ * g'))ᴴ ∈ ctx.G := ctx.hG_adj _ hg0g'
        obtain ⟨v', W', hv'U, hW'L, hg0g'_fac, hClique'⟩ :=
          clockedFullA_inactive_product_and_clique ctx hFullA H hH hKern (g₀ᴴ * g') hg0g' hg0g'H a
            (hInact_H0 a hau hav)
        have hEntry_a0 : ∀ p q : Qubit, v' a₀ * W' p q = c_vec u * (W₀ᴴ * Wg) p q := fun p q => by
          rw [← hg0g'_fac p q a₀]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B), hg₀_col, hg'_fac, star_mul, c_vec,
            O, singleEdgeBasisO, ↓reduceIte]
          rw [Finset.sum_mul]
          trans ∑ s : BusLabel B, ∑ x : Qubit, (star (w₀ s) * vg s) * (star (W₀ x p) * Wg x q)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => by ring
          · refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
        have hNormEq : Complex.normSq (v' a₀) = Complex.normSq (c_vec u) := by
          have hSum : ∑ p : Qubit, ∑ q : Qubit, Complex.normSq (v' a₀ * W' p q) =
              ∑ p : Qubit, ∑ q : Qubit, Complex.normSq (c_vec u * (W₀ᴴ * Wg) p q) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hEntry_a0 p q]
          have hUnit2 : ∀ U : QMat, Uᴴ * U = 1 → ∑ p : Qubit, ∑ q : Qubit, Complex.normSq (U p q) = 2 := by
            intro U hUL
            have hCol : ∀ q : Qubit, ∑ p : Qubit, Complex.normSq (U p q) = 1 := fun q => by
              have h1 := congrFun (congrFun hUL q) q
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
              have hRe := congrArg Complex.re h1
              have hT : ∀ p, (star (U p q) * U p q).re = Complex.normSq (U p q) := fun p => by
                rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
              simpa [Complex.re_sum, hT] using hRe
            rw [Finset.sum_comm]; simp_rw [hCol, Finset.sum_const, Finset.card_univ]; norm_num
          have hW0WgL : (W₀ᴴ * Wg)ᴴ * (W₀ᴴ * Wg) = 1 := by
            calc _ = Wgᴴ * (W₀ * W₀ᴴ) * Wg := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
              _ = 1 := by rw [hW₀R, Matrix.mul_one, hWgL]
          simp_rw [map_mul, ← Finset.mul_sum] at hSum
          rw [hUnit2 W' hW'L, hUnit2 (W₀ᴴ * Wg) hW0WgL] at hSum
          linarith
        by_cases hcu : c_vec u = 0
        · refine ⟨v, fun r hr => ?_⟩
          by_cases hru : r = u
          · subst hru; exact hcu
          · exact hc_out r hru hr
        · have hv'a0 : v' a₀ ≠ 0 := by
            intro h0; rw [h0, map_zero] at hNormEq
            exact hcu (Complex.normSq_eq_zero.mp hNormEq.symm)
          have hv'0 : ∀ s : BusLabel B, s ≠ a₀ → v' s = 0 := fun s hs => by
            rcases hClique' s a₀ hs (by
              have hSym : H s a₀ = star (H a₀ s) := by
                simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq s) a₀).symm
              rw [hSym, hInact_H0 a₀ ha₀u ha₀v s, star_zero]) with h1 | h2
            · exact h1
            · exact (hv'a0 h2).elim
          have hv'1 : Complex.normSq (v' a₀) = 1 := by
            simp only [dotProduct, Pi.star_apply] at hv'U
            rw [Finset.sum_eq_single a₀] at hv'U
            · have hRe := congrArg Complex.re hv'U
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at hRe
              exact hRe
            · intro s _ hs; simp [hv'0 s hs]
            · intro hm; exact (hm (Finset.mem_univ a₀)).elim
          have hcu1 : Complex.normSq (c_vec u) = 1 := hNormEq.symm.trans hv'1
          have hcv0 : c_vec v = 0 := by
            have hSumC : Complex.normSq (c_vec u) + Complex.normSq (c_vec v) = 1 := by
              simp only [dotProduct, Pi.star_apply] at hc_unit
              rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B))), Finset.sum_pair huv] at hc_unit
              · have hRe := congrArg Complex.re hc_unit
                have hN : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
                  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
                simpa [Complex.add_re, hN] using hRe
              · intro r _ hr
                have hru : r ≠ u := fun h => hr (by simp [h])
                have hrv : r ≠ v := fun h => hr (by simp [h])
                simp [hc_out r hru hrv]
            exact Complex.normSq_eq_zero.mp (by linarith)
          refine ⟨u, fun r hr => ?_⟩
          by_cases hrv : r = v
          · subst hrv; exact hcv0
          · exact hc_out r hr hrv
    obtain ⟨r_a, hr_a⟩ := hSingle
    have hcr1 : star (c_vec r_a) * c_vec r_a = 1 := by
      simp only [dotProduct, Pi.star_apply] at hc_unit
      rw [Finset.sum_eq_single r_a] at hc_unit
      · exact hc_unit
      · intro r _ hr; simp [hr_a r hr]
      · intro hm; exact (hm (Finset.mem_univ r_a)).elim
    refine ⟨r_a, c_vec r_a • Wg, ?_, ?_⟩
    · constructor
      · calc (c_vec r_a • Wg)ᴴ * (c_vec r_a • Wg) = (star (c_vec r_a) * c_vec r_a) • (Wgᴴ * Wg) := by
              rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = 1 := by rw [hcr1, hWgL, one_smul]
      · calc (c_vec r_a • Wg) * (c_vec r_a • Wg)ᴴ = (c_vec r_a * star (c_vec r_a)) • (Wg * Wgᴴ) := by
              rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = 1 := by rw [mul_comm, hcr1, hWgR, one_smul]
    · intro p q r
      rw [hProdEntry p q r]
      by_cases hr : r = r_a
      · subst hr; simp [Matrix.smul_apply]
      · simp [hr, hr_a r hr]
  let G_O : SiteGate B := ((1 : QMat) ⊗ₖ Oᴴ) * g * ((1 : QMat) ⊗ₖ O)
  have hgU := localLiftA_unitary_pair ctx g hg
  have hG_OU : G_Oᴴ * G_O = 1 ∧ G_O * G_Oᴴ = 1 := by
    have hOL' : ((1 : QMat) ⊗ₖ Oᴴ) * ((1 : QMat) ⊗ₖ O) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOL, Matrix.one_kronecker_one]
    have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
    constructor
    · calc G_Oᴴ * G_O = ((1 : QMat) ⊗ₖ Oᴴ) * gᴴ * (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * g * ((1 : QMat) ⊗ₖ O) := by
            simp [G_O, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ Oᴴ) * (gᴴ * g) * ((1 : QMat) ⊗ₖ O) := by rw [hOR']; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hgU.1, Matrix.mul_one, hOL']
    · calc G_O * G_Oᴴ = ((1 : QMat) ⊗ₖ Oᴴ) * g * (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * gᴴ * ((1 : QMat) ⊗ₖ O) := by
            simp [G_O, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ Oᴴ) * (g * gᴴ) * ((1 : QMat) ⊗ₖ O) := by rw [hOR']; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hgU.2, Matrix.mul_one, hOL']
  have hColNotV : ∀ j : BusLabel B, j ≠ v →
      ∃ (r_j : BusLabel B) (U_j : QMat),
        (U_jᴴ * U_j = 1 ∧ U_j * U_jᴴ = 1) ∧
        ∀ (p q : Qubit) (r : BusLabel B), G_O (p, r) (q, j) = if r = r_j then U_j p q else 0 := by
    intro j hjv
    by_cases hju : j = u
    · subst j
      have hgg0 : localLiftA (g * g₀) ∈ ctx.G := by
        have hEq : localLiftA (g * g₀) = localLiftA g * localLiftA g₀ := by
          ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
          simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.mul_apply,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          symm
          by_cases hb : b₁ = b₂
          · subst hb; simp only [↓reduceIte, one_mul]
            trans ∑ y : Qubit, ∑ x : Qubit, ∑ k : BusLabel B,
                (if b₁ = y then (1 : ℂ) else 0) * g (a₁, m₁) (x, k) *
                ((if y = b₁ then (1 : ℂ) else 0) * g₀ (x, k) (a₂, m₂))
            · rw [Finset.sum_comm]
            · rw [Finset.sum_eq_single b₁]
              · simp [Fintype.sum_prod_type]
              · intro y _ hy; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => by simp [hy]
              · intro hm; exact (hm (Finset.mem_univ b₁)).elim
          · simp only [hb, ↓reduceIte, zero_mul]
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
            by_cases h1 : b₁ = y
            · subst h1; simp [hb]
            · simp [h1]
        rw [hEq]; exact ctx.hG_mul _ hg _ hg₀
      obtain ⟨r_u, U_u, hUuU, hCol_a0⟩ := hInactCol (g * g₀) hgg0 (ctx.hG_adj _ hgg0) a₀ ha₀u ha₀v
      have hRel : ∀ (p q : Qubit) (r : BusLabel B),
          ∑ a : Qubit, G_O (p, r) (a, u) * W₀ a q = if r = r_u then U_u p q else 0 := fun p q r => by
        rw [← hCol_a0 p q r]
        have hAssoc : ((1 : QMat) ⊗ₖ Oᴴ) * (g * g₀) = (((1 : QMat) ⊗ₖ Oᴴ) * g) * g₀ := by simp [Matrix.mul_assoc]
        rw [hAssoc]
        let M : SiteGate B := ((1 : QMat) ⊗ₖ Oᴴ) * g
        change ∑ a : Qubit, (M * ((1 : QMat) ⊗ₖ O)) (p, r) (a, u) * W₀ a q = (M * g₀) (p, r) (q, a₀)
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hIn : (∑ x : Qubit, ∑ k : BusLabel B,
            M (p, r) (x, k) * ((if x = a then (1 : ℂ) else 0) * O k u)) =
            ∑ k : BusLabel B, M (p, r) (a, k) * w₀ k := by
          rw [Finset.sum_eq_single a]
          · simp [O, singleEdgeBasisO]
          · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ a)).elim
        rw [hIn, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hg₀_col a q s]; ring
      refine ⟨r_u, U_u * W₀ᴴ, ?_, fun p q r => ?_⟩
      · constructor
        · calc (U_u * W₀ᴴ)ᴴ * (U_u * W₀ᴴ) = W₀ * (U_uᴴ * U_u) * W₀ᴴ := by
                simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hUuU.1, Matrix.mul_one, hW₀R]
        · calc (U_u * W₀ᴴ) * (U_u * W₀ᴴ)ᴴ = U_u * (W₀ᴴ * W₀) * U_uᴴ := by
                simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hW₀L, Matrix.mul_one, hUuU.2]
      · have hSum : ∑ b : Qubit, (∑ a : Qubit, G_O (p, r) (a, u) * W₀ a b) * star (W₀ q b) =
            G_O (p, r) (q, u) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          rw [Finset.sum_eq_single q]
          · have h1 : ∑ b : Qubit, G_O (p, r) (q, u) * W₀ q b * star (W₀ q b) =
                G_O (p, r) (q, u) * ∑ b : Qubit, W₀ q b * star (W₀ q b) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
            have hW1 : ∑ b : Qubit, W₀ q b * star (W₀ q b) = 1 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hW₀R q) q
            rw [h1, hW1, mul_one]
          · intro a _ ha
            have h1 : ∑ b : Qubit, G_O (p, r) (a, u) * W₀ a b * star (W₀ q b) =
                G_O (p, r) (a, u) * ∑ b : Qubit, W₀ a b * star (W₀ q b) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
            have hW0 : ∑ b : Qubit, W₀ a b * star (W₀ q b) = 0 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, ha] using congrFun (congrFun hW₀R a) q
            rw [h1, hW0, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ q)).elim
        rw [← hSum]
        simp_rw [hRel p _ r]
        by_cases hr : r = r_u
        · subst hr; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        · simp [hr]
    · obtain ⟨r_j, U_j, hUjU, hGj⟩ := hInactCol g hg hgH j hju hjv
      refine ⟨r_j, U_j, hUjU, fun p q r => ?_⟩
      rw [← hGj p q r]
      simp only [G_O, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single j]
        · simp [O, singleEdgeBasisO, hju, hjv]
        · intro k _ hk; simp [O, singleEdgeBasisO, hju, hjv, hk]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [hx]
      · intro hm; exact (hm (Finset.mem_univ q)).elim
  let S_col : Finset (BusLabel B) := Finset.univ.erase v
  let f : BusLabel B → BusLabel B := fun j => if hj : j ≠ v then Classical.choose (hColNotV j hj) else v
  have hf_inj : Set.InjOn f (S_col : Set (BusLabel B)) := by
    intro j₁ hj₁ j₂ hj₂ hEq
    by_contra hne12
    have h1v : j₁ ≠ v := (Finset.mem_erase.mp hj₁).1
    have h2v : j₂ ≠ v := (Finset.mem_erase.mp hj₂).1
    simp only [f, dif_pos h1v, dif_pos h2v] at hEq
    let U₁ := (Classical.choose_spec (hColNotV j₁ h1v)).choose
    let U₂ := (Classical.choose_spec (hColNotV j₂ h2v)).choose
    obtain ⟨hU1U, hG1⟩ := (Classical.choose_spec (hColNotV j₁ h1v)).choose_spec
    obtain ⟨hU2U, hG2⟩ := (Classical.choose_spec (hColNotV j₂ h2v)).choose_spec
    have hOrth : U₁ᴴ * U₂ = 0 := by
      ext p q
      have h0 := congrFun (congrFun hG_OU.1 (p, j₁)) (q, j₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
        hne12, and_false, ↓reduceIte,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h0
      rw [Matrix.mul_apply, Matrix.zero_apply, ← h0]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (Classical.choose (hColNotV j₁ h1v))]
      · rw [hG1 x p (Classical.choose (hColNotV j₁ h1v)), hG2 x q (Classical.choose (hColNotV j₁ h1v)),
          if_pos rfl, if_pos hEq]; rfl
      · intro r _ hr; rw [hG1 x p r, if_neg hr, star_zero, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have h1 : (U₁ᴴ * U₂) * (U₂ᴴ * U₁) = 1 := by
      calc _ = U₁ᴴ * (U₂ * U₂ᴴ) * U₁ := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hU2U.2, Matrix.mul_one, hU1U.1]
    rw [hOrth, Matrix.zero_mul] at h1; exact zero_ne_one (congrFun (congrFun h1 0) 0)
  have hImgCard : (S_col.image f).card = Fintype.card (BusLabel B) - 1 := by
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hComplNonempty : (Finset.univ \ S_col.image f).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hImgCard]
    have hPos : 0 < Fintype.card (BusLabel B) := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  obtain ⟨r_v, hr_v_mem⟩ := hComplNonempty
  have hr_v_not : r_v ∉ S_col.image f := (Finset.mem_sdiff.mp hr_v_mem).2
  have hr_v_unique : ∀ r : BusLabel B, r ∉ S_col.image f → r = r_v := by
    intro r hr
    have hCard1 : (Finset.univ \ S_col.image f).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hImgCard]
      have hPos : 0 < Fintype.card (BusLabel B) := Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hCard1
    have h1 : r ∈ ({w} : Finset (BusLabel B)) := hw ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩
    have h2 : r_v ∈ ({w} : Finset (BusLabel B)) := hw ▸ hr_v_mem
    exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
  have hColV_zero : ∀ (p q : Qubit) (r : BusLabel B), r ≠ r_v → G_O (p, r) (q, v) = 0 := by
    intro p q r hrv
    have hr_in : r ∈ S_col.image f := by by_contra h; exact hrv (hr_v_unique r h)
    obtain ⟨j, hjS, hfj⟩ := Finset.mem_image.mp hr_in
    have hjv : j ≠ v := (Finset.mem_erase.mp hjS).1
    simp only [f, dif_pos hjv] at hfj
    let U_j := (Classical.choose_spec (hColNotV j hjv)).choose
    obtain ⟨hUjU, hGj⟩ := (Classical.choose_spec (hColNotV j hjv)).choose_spec
    have hSumJ : ∑ q' : Qubit, Complex.normSq (G_O (p, r) (q', j)) = 1 := by
      have h1 := congrFun (congrFun hUjU.2 p) p
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hRe := congrArg Complex.re h1
      have hT : ∀ q', (U_j p q' * star (U_j p q')).re = Complex.normSq (U_j p q') := fun q' => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      have hW : ∑ q' : Qubit, Complex.normSq (U_j p q') = 1 := by simpa [Complex.re_sum, hT] using hRe
      rw [← hW]; refine Finset.sum_congr rfl fun q' _ => by rw [hGj p q' r, if_pos hfj.symm]
    have hRow1 : ∑ q' : Qubit, ∑ k : BusLabel B, Complex.normSq (G_O (p, r) (q', k)) = 1 := by
      have h1 := congrFun (congrFun hG_OU.2 (p, r)) (p, r)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
      have hRe := congrArg Complex.re h1
      have hT : ∀ (q' : Qubit) (k : BusLabel B), (G_O (p, r) (q', k) * star (G_O (p, r) (q', k))).re =
          Complex.normSq (G_O (p, r) (q', k)) := fun q' k => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      simpa [Complex.re_sum, hT] using hRe
    have hRest0 : ∑ q' : Qubit, ∑ k : BusLabel B,
        (if k = j then 0 else Complex.normSq (G_O (p, r) (q', k))) = 0 := by
      have hSplit : ∑ q' : Qubit, ∑ k : BusLabel B, Complex.normSq (G_O (p, r) (q', k)) =
          (∑ q' : Qubit, Complex.normSq (G_O (p, r) (q', j))) +
          (∑ q' : Qubit, ∑ k : BusLabel B, if k = j then 0 else Complex.normSq (G_O (p, r) (q', k))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q' _ => Finset.sum_nonneg fun k _ => by
      by_cases hk : k = j <;> simp [hk, Complex.normSq_nonneg])).mp hRest0 q (Finset.mem_univ q)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
      by_cases hk : k = j <;> simp [hk, Complex.normSq_nonneg])).mp h0 v (Finset.mem_univ v)
    simp only [hjv.symm, ↓reduceIte] at h1
    exact Complex.normSq_eq_zero.mp h1
  let U_v : QMat := fun p q => G_O (p, r_v) (q, v)
  have hUvL : U_vᴴ * U_v = 1 := by
    ext p q
    have h1 := congrFun (congrFun hG_OU.1 (p, v)) (q, v)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
    rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single r_v]
    · rfl
    · intro r _ hr; simp [hColV_zero x p r hr]
    · intro hm; exact (hm (Finset.mem_univ r_v)).elim
  have hUvR : U_v * U_vᴴ = 1 := mul_eq_one_comm.mp hUvL
  let σ_fn : BusLabel B → BusLabel B := fun j => if j = v then r_v else f j
  have hσ_inj : Function.Injective σ_fn := by
    intro j₁ j₂ hEq
    by_cases h1 : j₁ = v <;> by_cases h2 : j₂ = v
    · exact h1.trans h2.symm
    · simp only [σ_fn, h1, h2, ↓reduceIte] at hEq
      exact (hr_v_not (Finset.mem_image.mpr ⟨j₂, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩, hEq.symm⟩)).elim
    · simp only [σ_fn, h1, h2, ↓reduceIte] at hEq
      exact (hr_v_not (Finset.mem_image.mpr ⟨j₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, hEq⟩)).elim
    · simp only [σ_fn, h1, h2, ↓reduceIte] at hEq
      exact hf_inj (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩) (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩) hEq
  let σ : Equiv.Perm (BusLabel B) := Equiv.ofBijective σ_fn (Finite.injective_iff_bijective.mp hσ_inj)
  let U : BusLabel B → QMat := fun j => if hj : j = v then U_v else (Classical.choose_spec (hColNotV j hj)).choose
  refine ⟨σ, U, ?_, ?_⟩
  · intro j
    by_cases hj : j = v
    · simp only [U, dif_pos hj]; exact ⟨hUvL, hUvR⟩
    · simp only [U, dif_neg hj]; exact (Classical.choose_spec (hColNotV j hj)).choose_spec.1
  · intro p q r j
    by_cases hj : j = v
    · subst hj
      have hσv : σ j = r_v := by simp [σ, σ_fn]
      simp only [hσv, U, dif_pos rfl]
      by_cases hr : r = r_v
      · subst hr; simp [U_v, G_O, O]
      · simp [hr]; exact hColV_zero p q r hr
    · have hσj : σ j = Classical.choose (hColNotV j hj) := by simp [σ, σ_fn, f, hj]
      simp only [hσj, U, dif_neg hj]
      exact (Classical.choose_spec (hColNotV j hj)).choose_spec.2 p q r

end ClockedInactiveAndBasisO

/-! ## Section 2: Open Lemma 0C — Cross-Site Shared-Basis `O` Alignment & Complete Regime-1 Branch B Closure -/

section ClockedBranchBClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private lemma sharedTemporalOp_apply_f (ctx : QuantumContext B)
    (p₁ p₂ : Path) (m₁ m₂ : BusLabel B) :
    sharedTemporalOp (B := B) ctx.LA ctx.LB (p₁, m₁) (p₂, m₂) =
      if m₁ = m₂ then (ctx.LA m₁.1 ⊗ₖ ctx.LB m₁.1) p₁ p₂ else 0 := by
  simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
    Matrix.diagonal_apply, Fin.sum_univ_two]
  by_cases hm : m₁ = m₂
  · subst hm
    have h01 : (0 : Qubit) ≠ 1 := by decide
    obtain ⟨o₁, b₁⟩ := m₁
    fin_cases o₁
    · simp [h01]
    · simp [h01.symm]
  · simp [hm]

private lemma sharedTemporalOp_pow_apply_f (ctx : QuantumContext B) (s : ℕ)
    (p₁ p₂ : Path) (m₁ m₂ : BusLabel B) :
    (sharedTemporalOp (B := B) ctx.LA ctx.LB ^ s) (p₁, m₁) (p₂, m₂) =
      if m₁ = m₂ then ((ctx.LA m₁.1 ^ s) ⊗ₖ (ctx.LB m₁.1 ^ s)) p₁ p₂ else 0 := by
  induction s generalizing p₁ p₂ m₁ m₂ with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq, Matrix.one_kronecker_one]
    by_cases hm : m₁ = m₂ <;> simp [hm]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
    simp_rw [ih, sharedTemporalOp_apply_f]
    by_cases hm : m₁ = m₂
    · subst hm; simp only [↓reduceIte]
      have hInner (q : Path) :
          (∑ k : BusLabel B,
            (if m₁ = k then ((ctx.LA m₁.1 ^ n) ⊗ₖ (ctx.LB m₁.1 ^ n)) p₁ q else 0) *
            (if k = m₁ then (ctx.LA k.1 ⊗ₖ ctx.LB k.1) q p₂ else 0)) =
          ((ctx.LA m₁.1 ^ n) ⊗ₖ (ctx.LB m₁.1 ^ n)) p₁ q * (ctx.LA m₁.1 ⊗ₖ ctx.LB m₁.1) q p₂ := by
        rw [Finset.sum_eq_single m₁]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hm0; exact (hm0 (Finset.mem_univ m₁)).elim
      simp_rw [hInner]
      change (((ctx.LA m₁.1 ^ n) ⊗ₖ (ctx.LB m₁.1 ^ n)) * (ctx.LA m₁.1 ⊗ₖ ctx.LB m₁.1)) p₁ p₂ = _
      rw [← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ]
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : m₁ = k
      · subst h1; simp [hm]
      · simp [h1]

private lemma sharedTemporalOp_pow_mem_G_f (ctx : QuantumContext B) (s : ℕ) :
    (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ s ∈ ctx.G ∧
    ((sharedTemporalOp (B := B) ctx.LA ctx.LB)ᴴ) ^ s ∈ ctx.G := by
  constructor
  · induction s with
    | zero =>
      have h1 : (sharedTemporalOp (B := B) ctx.LA ctx.LB) ^ 0 =
          (sharedTemporalOp (B := B) ctx.LA ctx.LB)ᴴ * sharedTemporalOp (B := B) ctx.LA ctx.LB := by
        rw [pow_zero, (ctx.hG_unit _ ctx.hD_mem).1]
      rw [h1]; exact ctx.hG_mul _ (ctx.hG_adj _ ctx.hD_mem) _ ctx.hD_mem
    | succ n ih => rw [pow_succ]; exact ctx.hG_mul _ ih _ ctx.hD_mem
  · induction s with
    | zero =>
      have h1 : ((sharedTemporalOp (B := B) ctx.LA ctx.LB)ᴴ) ^ 0 =
          (sharedTemporalOp (B := B) ctx.LA ctx.LB)ᴴ * sharedTemporalOp (B := B) ctx.LA ctx.LB := by
        rw [pow_zero, (ctx.hG_unit _ ctx.hD_mem).1]
      rw [h1]; exact ctx.hG_mul _ (ctx.hG_adj _ ctx.hD_mem) _ ctx.hD_mem
    | succ n ih => rw [pow_succ]; exact ctx.hG_mul _ ih _ (ctx.hG_adj _ ctx.hD_mem)

private lemma sharedTemporalOp_pow_conj_orderPure_f (ctx : QuantumContext B) (s : ℕ)
    (c₁ c₂ : Qubit) (X : BusMat B)
    (hPure : ∀ i j : BusLabel B, X i j ≠ 0 → i.1 = c₁ ∧ j.1 = c₂) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let C₁ : Matter := (ctx.LA c₁ ^ s) ⊗ₖ (ctx.LB c₁ ^ s)
    let C₂ : Matter := (ctx.LA c₂ ^ s) ⊗ₖ (ctx.LB c₂ ^ s)
    (D ^ s) * (ctx.ω.matrix ⊗ₖ X) * (D ^ s)ᴴ = (C₁ * ctx.ω.matrix * C₂ᴴ) ⊗ₖ X := by
  intro D C₁ C₂
  ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
  have h1 : (D ^ s * (ctx.ω.matrix ⊗ₖ X) * (D ^ s)ᴴ) (p₁, m₁) (p₂, m₂) =
      ∑ q₂ : Path, ∑ k₂ : BusLabel B,
        (∑ q₁ : Path, ∑ k₁ : BusLabel B,
          (D ^ s) (p₁, m₁) (q₁, k₁) * (ctx.ω.matrix q₁ q₂ * X k₁ k₂)) *
        star ((D ^ s) (p₂, m₂) (q₂, k₂)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  rw [h1]
  have hInner (q₂ : Path) (k₂ : BusLabel B) :
      (∑ q₁ : Path, ∑ k₁ : BusLabel B,
        (D ^ s) (p₁, m₁) (q₁, k₁) * (ctx.ω.matrix q₁ q₂ * X k₁ k₂)) =
      (∑ q₁ : Path, ((ctx.LA m₁.1 ^ s) ⊗ₖ (ctx.LB m₁.1 ^ s)) p₁ q₁ * ctx.ω.matrix q₁ q₂) * X m₁ k₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_eq_single m₁]
    · simp [D, sharedTemporalOp_pow_apply_f, mul_assoc]
    · intro k₁ _ hk; simp [D, sharedTemporalOp_pow_apply_f, Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ m₁)).elim
  simp_rw [hInner]
  have hOuter :
      (∑ q₂ : Path, ∑ k₂ : BusLabel B,
        ((∑ q₁ : Path, ((ctx.LA m₁.1 ^ s) ⊗ₖ (ctx.LB m₁.1 ^ s)) p₁ q₁ * ctx.ω.matrix q₁ q₂) * X m₁ k₂) *
          star ((D ^ s) (p₂, m₂) (q₂, k₂))) =
      (∑ q₂ : Path,
        (∑ q₁ : Path, ((ctx.LA m₁.1 ^ s) ⊗ₖ (ctx.LB m₁.1 ^ s)) p₁ q₁ * ctx.ω.matrix q₁ q₂) *
          star (((ctx.LA m₂.1 ^ s) ⊗ₖ (ctx.LB m₂.1 ^ s)) p₂ q₂)) * X m₁ m₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.sum_eq_single m₂]
    · simp [D, sharedTemporalOp_pow_apply_f, mul_assoc, mul_comm, mul_left_comm]
    · intro k₂ _ hk; simp [D, sharedTemporalOp_pow_apply_f, Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ m₂)).elim
  rw [hOuter]
  by_cases hX0 : X m₁ m₂ = 0
  · simp [hX0]
  · obtain ⟨hc₁, hc₂⟩ := hPure m₁ m₂ hX0
    subst hc₁; subst hc₂
    simp only [C₁, C₂, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma sharedTemporalOp_adj_pow_conj_orderPure_f (ctx : QuantumContext B) (s : ℕ)
    (c₁ c₂ : Qubit) (X : BusMat B)
    (hPure : ∀ i j : BusLabel B, X i j ≠ 0 → i.1 = c₁ ∧ j.1 = c₂) :
    let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
    let C₁ : Matter := (ctx.LA c₁ ^ s) ⊗ₖ (ctx.LB c₁ ^ s)
    let C₂ : Matter := (ctx.LA c₂ ^ s) ⊗ₖ (ctx.LB c₂ ^ s)
    (Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ X) * (Dᴴ ^ s)ᴴ = (C₁ᴴ * ctx.ω.matrix * C₂) ⊗ₖ X := by
  intro D C₁ C₂
  have hAdj : Dᴴ ^ s = (D ^ s)ᴴ := (Matrix.conjTranspose_pow D s).symm
  rw [hAdj, Matrix.conjTranspose_conjTranspose]
  ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
  have h1 : ((D ^ s)ᴴ * (ctx.ω.matrix ⊗ₖ X) * D ^ s) (p₁, m₁) (p₂, m₂) =
      ∑ q₂ : Path, ∑ k₂ : BusLabel B,
        (∑ q₁ : Path, ∑ k₁ : BusLabel B,
          star ((D ^ s) (q₁, k₁) (p₁, m₁)) * (ctx.ω.matrix q₁ q₂ * X k₁ k₂)) *
        (D ^ s) (q₂, k₂) (p₂, m₂) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
  rw [h1]
  have hInner (q₂ : Path) (k₂ : BusLabel B) :
      (∑ q₁ : Path, ∑ k₁ : BusLabel B,
        star ((D ^ s) (q₁, k₁) (p₁, m₁)) * (ctx.ω.matrix q₁ q₂ * X k₁ k₂)) =
      (∑ q₁ : Path, star (((ctx.LA m₁.1 ^ s) ⊗ₖ (ctx.LB m₁.1 ^ s)) q₁ p₁) * ctx.ω.matrix q₁ q₂) * X m₁ k₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_eq_single m₁]
    · simp [D, sharedTemporalOp_pow_apply_f, mul_assoc]
    · intro k₁ _ hk; simp [D, sharedTemporalOp_pow_apply_f, hk]
    · intro hm; exact (hm (Finset.mem_univ m₁)).elim
  simp_rw [hInner]
  have hOuter :
      (∑ q₂ : Path, ∑ k₂ : BusLabel B,
        ((∑ q₁ : Path, star (((ctx.LA m₁.1 ^ s) ⊗ₖ (ctx.LB m₁.1 ^ s)) q₁ p₁) * ctx.ω.matrix q₁ q₂) * X m₁ k₂) *
          (D ^ s) (q₂, k₂) (p₂, m₂)) =
      (∑ q₂ : Path,
        (∑ q₁ : Path, star (((ctx.LA m₁.1 ^ s) ⊗ₖ (ctx.LB m₁.1 ^ s)) q₁ p₁) * ctx.ω.matrix q₁ q₂) *
          ((ctx.LA m₂.1 ^ s) ⊗ₖ (ctx.LB m₂.1 ^ s)) q₂ p₂) * X m₁ m₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.sum_eq_single m₂]
    · simp [D, sharedTemporalOp_pow_apply_f, mul_assoc, mul_comm, mul_left_comm]
    · intro k₂ _ hk; simp [D, sharedTemporalOp_pow_apply_f, hk]
    · intro hm; exact (hm (Finset.mem_univ m₂)).elim
  rw [hOuter]
  by_cases hX0 : X m₁ m₂ = 0
  · simp [hX0]
  · obtain ⟨hc₁, hc₂⟩ := hPure m₁ m₂ hX0
    subst hc₁; subst hc₂
    simp only [C₁, C₂, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma unitary_pow_qmat (U : QMat) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (s : ℕ) :
    (U ^ s)ᴴ * (U ^ s) = 1 ∧ (U ^ s) * (U ^ s)ᴴ = 1 := by
  induction s with
  | zero => simp
  | succ n ih =>
    constructor
    · rw [pow_succ, Matrix.conjTranspose_mul]
      calc Uᴴ * (U ^ n)ᴴ * (U ^ n * U) = Uᴴ * ((U ^ n)ᴴ * U ^ n) * U := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [ih.1, Matrix.mul_one, hU.1]
    · rw [pow_succ, Matrix.conjTranspose_mul]
      calc (U ^ n * U) * (Uᴴ * (U ^ n)ᴴ) = U ^ n * (U * Uᴴ) * (U ^ n)ᴴ := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hU.2, Matrix.mul_one, ih.2]

private lemma orderPure_clocked_ann_all (ctx : QuantumContext B)
    (U : Gate B) (hU : U ∈ ctx.G)
    (c₁ c₂ : Qubit) (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hPure : ∀ i j : BusLabel B, X i j ≠ 0 → i.1 = c₁ ∧ j.1 = c₂) :
    (∀ s : ℕ, partialTraceRight (U *
      ((((ctx.LA c₁ ^ s) ⊗ₖ (ctx.LB c₁ ^ s)) * ctx.ω.matrix * ((ctx.LA c₂ ^ s) ⊗ₖ (ctx.LB c₂ ^ s))ᴴ) ⊗ₖ X) *
      Uᴴ) = 0) ∧
    (∀ s : ℕ, partialTraceRight (U *
      ((((ctx.LA c₁ ^ s)ᴴ ⊗ₖ (ctx.LB c₁ ^ s)ᴴ) * ctx.ω.matrix * ((ctx.LA c₂ ^ s) ⊗ₖ (ctx.LB c₂ ^ s))) ⊗ₖ X) *
      Uᴴ) = 0) := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  constructor
  · intro s
    have hUD : U * D ^ s ∈ ctx.G := ctx.hG_mul _ hU _ (sharedTemporalOp_pow_mem_G_f ctx s).1
    have hAnn := (ctx.hAnn _ hUD X hX).1
    have hConj := sharedTemporalOp_pow_conj_orderPure_f ctx s c₁ c₂ X hPure
    dsimp only at hConj
    have hEq : (U * D ^ s) * (ctx.ω.matrix ⊗ₖ X) * (U * D ^ s)ᴴ =
        U * ((((ctx.LA c₁ ^ s) ⊗ₖ (ctx.LB c₁ ^ s)) * ctx.ω.matrix *
          ((ctx.LA c₂ ^ s) ⊗ₖ (ctx.LB c₂ ^ s))ᴴ) ⊗ₖ X) * Uᴴ := by
      dsimp only [D]
      rw [Matrix.conjTranspose_mul, ← hConj]; simp only [Matrix.mul_assoc]
    rwa [hEq] at hAnn
  · intro s
    have hUD : U * Dᴴ ^ s ∈ ctx.G := ctx.hG_mul _ hU _ (sharedTemporalOp_pow_mem_G_f ctx s).2
    have hAnn := (ctx.hAnn _ hUD X hX).1
    have hConj := sharedTemporalOp_adj_pow_conj_orderPure_f ctx s c₁ c₂ X hPure
    dsimp only at hConj
    have hAdjK : ((ctx.LA c₁ ^ s) ⊗ₖ (ctx.LB c₁ ^ s))ᴴ = (ctx.LA c₁ ^ s)ᴴ ⊗ₖ (ctx.LB c₁ ^ s)ᴴ :=
      Matrix.conjTranspose_kronecker _ _
    rw [hAdjK] at hConj
    have hEq : (U * Dᴴ ^ s) * (ctx.ω.matrix ⊗ₖ X) * (U * Dᴴ ^ s)ᴴ =
        U * ((((ctx.LA c₁ ^ s)ᴴ ⊗ₖ (ctx.LB c₁ ^ s)ᴴ) * ctx.ω.matrix *
          ((ctx.LA c₂ ^ s) ⊗ₖ (ctx.LB c₂ ^ s))) ⊗ₖ X) * Uᴴ := by
      dsimp only [D]
      rw [Matrix.conjTranspose_mul, ← hConj]; simp only [Matrix.mul_assoc]
    rwa [hEq] at hAnn

/-- Generic Bob clocked-slice lifting: if a linear map `F : QMat →ₗ[ℂ] QMat` vanishes on every
`LB c₁ ^ s * siteBSlice ω a₁ a₂ * (LB c₂ ^ s)ᴴ` and `(LB c₁ ^ s)ᴴ * siteBSlice ω a₁ a₂ * LB c₂ ^ s`,
then `F` vanishes on all of `clockedSliceSpanA ctx.swap c₁ c₂`. -/
private lemma linearMap_zero_on_clockedSliceSpanB (ctx : QuantumContext B) (c₁ c₂ : Qubit)
    (F : QMat →ₗ[ℂ] QMat)
    (hPos : ∀ (s : ℕ) (a₁ a₂ : Qubit), F ((ctx.LB c₁ ^ s) * siteBSlice ctx.ω.matrix a₁ a₂ * (ctx.LB c₂ ^ s)ᴴ) = 0)
    (hNeg : ∀ (s : ℕ) (a₁ a₂ : Qubit), F ((ctx.LB c₁ ^ s)ᴴ * siteBSlice ctx.ω.matrix a₁ a₂ * (ctx.LB c₂ ^ s)) = 0) :
    ∀ S ∈ clockedSliceSpanA ctx.swap c₁ c₂, F S = 0 := by
  intro S hS
  have hSl : ∀ a₁ a₂ : Qubit, siteASlice ctx.swap.ω.matrix a₁ a₂ = siteBSlice ctx.ω.matrix a₁ a₂ := fun a₁ a₂ => by
    ext b₁ b₂; rfl
  have hLe : clockedSliceSpanA ctx.swap c₁ c₂ ≤ LinearMap.ker F := by
    rw [clockedSliceSpanA, Submodule.span_le]
    rintro M (⟨s, a₁, a₂, rfl⟩ | ⟨s, a₁, a₂, rfl⟩)
    · simpa only [LinearMap.mem_ker, QuantumContext.swap, hSl] using hPos s a₁ a₂
    · simpa only [LinearMap.mem_ker, QuantumContext.swap, hSl] using hNeg s a₁ a₂
  exact hLe hS

/-- Generic Alice clocked-slice lifting: mirror of `linearMap_zero_on_clockedSliceSpanB`. -/
private lemma linearMap_zero_on_clockedSliceSpanA (ctx : QuantumContext B) (c₁ c₂ : Qubit)
    (F : QMat →ₗ[ℂ] QMat)
    (hPos : ∀ (s : ℕ) (b₁ b₂ : Qubit), F ((ctx.LA c₁ ^ s) * siteASlice ctx.ω.matrix b₁ b₂ * (ctx.LA c₂ ^ s)ᴴ) = 0)
    (hNeg : ∀ (s : ℕ) (b₁ b₂ : Qubit), F ((ctx.LA c₁ ^ s)ᴴ * siteASlice ctx.ω.matrix b₁ b₂ * (ctx.LA c₂ ^ s)) = 0) :
    ∀ S ∈ clockedSliceSpanA ctx c₁ c₂, F S = 0 := by
  intro S hS
  have hLe : clockedSliceSpanA ctx c₁ c₂ ≤ LinearMap.ker F := by
    rw [clockedSliceSpanA, Submodule.span_le]
    rintro M (⟨s, b₁, b₂, rfl⟩ | ⟨s, b₁, b₂, rfl⟩)
    · exact hPos s b₁ b₂
    · exact hNeg s b₁ b₂
  exact hLe hS

omit [DecidableEq B] [Nonempty B] in
/-- Helper extracting `∀ a₁ a₂, ∑ k, (A k)ᴴ * (V₁ * siteBSlice ω a₁ a₂ * V₂ᴴ) * B k = 0` from
`∑ k, ((W₀ * U₁) ⊗ (A k)ᴴ) * ω * ((W₁ * U₂)ᴴ ⊗ B k) = 0` when `W₀, W₁, U₁, U₂` are unitary. -/
private lemma bob_slice_ann_of_sum_kron_zero (ω : Matter)
    (W₀ W₁ U₁ U₂ V₁ V₂ : QMat)
    (hW₀L : W₀ᴴ * W₀ = 1) (hW₁L : W₁ᴴ * W₁ = 1)
    (hU₁L : U₁ᴴ * U₁ = 1) (hU₂L : U₂ᴴ * U₂ = 1)
    (A B_op : BusLabel B → QMat)
    (hSum0 : ∑ k : BusLabel B, (W₀ ⊗ₖ (A k)ᴴ) * ((U₁ ⊗ₖ V₁) * ω * (U₂ ⊗ₖ V₂)ᴴ) * (W₁ᴴ ⊗ₖ B_op k) = 0) :
    ∀ a₁ a₂ : Qubit, ∑ k : BusLabel B, (A k)ᴴ * (V₁ * siteBSlice ω a₁ a₂ * V₂ᴴ) * B_op k = 0 := by
  have hConj0 : ((U₁ᴴ * W₀ᴴ) ⊗ₖ (1 : QMat)) *
      (∑ k : BusLabel B, (W₀ ⊗ₖ (A k)ᴴ) * ((U₁ ⊗ₖ V₁) * ω * (U₂ ⊗ₖ V₂)ᴴ) * (W₁ᴴ ⊗ₖ B_op k)) *
      ((W₁ * U₂) ⊗ₖ (1 : QMat)) = 0 := by
    rw [hSum0, Matrix.mul_zero, Matrix.zero_mul]
  rw [Matrix.mul_sum, Matrix.sum_mul] at hConj0
  have hTerm (k : BusLabel B) :
      ((U₁ᴴ * W₀ᴴ) ⊗ₖ (1 : QMat)) * ((W₀ ⊗ₖ (A k)ᴴ) * ((U₁ ⊗ₖ V₁) * ω * (U₂ ⊗ₖ V₂)ᴴ) * (W₁ᴴ ⊗ₖ B_op k)) *
        ((W₁ * U₂) ⊗ₖ (1 : QMat)) =
      ((1 : QMat) ⊗ₖ ((A k)ᴴ * V₁)) * ω * ((1 : QMat) ⊗ₖ (V₂ᴴ * B_op k)) := by
    have hL : ((U₁ᴴ * W₀ᴴ) ⊗ₖ (1 : QMat)) * (W₀ ⊗ₖ (A k)ᴴ) * (U₁ ⊗ₖ V₁) =
        (1 : QMat) ⊗ₖ ((A k)ᴴ * V₁) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      congr 1
      · calc U₁ᴴ * W₀ᴴ * W₀ * U₁ = U₁ᴴ * (W₀ᴴ * W₀) * U₁ := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hW₀L, Matrix.mul_one, hU₁L]
      · simp
    have hR : (U₂ ⊗ₖ V₂)ᴴ * (W₁ᴴ ⊗ₖ B_op k) * ((W₁ * U₂) ⊗ₖ (1 : QMat)) =
        (1 : QMat) ⊗ₖ (V₂ᴴ * B_op k) := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      congr 1
      · calc U₂ᴴ * W₁ᴴ * (W₁ * U₂) = U₂ᴴ * (W₁ᴴ * W₁) * U₂ := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hW₁L, Matrix.mul_one, hU₂L]
      · simp
    calc _ = (((U₁ᴴ * W₀ᴴ) ⊗ₖ (1 : QMat)) * (W₀ ⊗ₖ (A k)ᴴ) * (U₁ ⊗ₖ V₁)) * ω *
          ((U₂ ⊗ₖ V₂)ᴴ * (W₁ᴴ ⊗ₖ B_op k) * ((W₁ * U₂) ⊗ₖ (1 : QMat))) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL, hR]
  simp_rw [hTerm] at hConj0
  intro a₁ a₂
  ext b₁ b₂
  have hE := congrFun (congrFun hConj0 (a₁, b₁)) (a₂, b₂)
  simp only [Matrix.sum_apply, Matrix.zero_apply] at hE ⊢
  rw [← hE]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hMul : (A k)ᴴ * (V₁ * siteBSlice ω a₁ a₂ * V₂ᴴ) * B_op k =
      ((A k)ᴴ * V₁) * siteBSlice ω a₁ a₂ * (V₂ᴴ * B_op k) := by simp only [Matrix.mul_assoc]
  rw [hMul]
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, siteBSlice,
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  symm
  rw [Finset.sum_eq_single a₂]
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp only [↓reduceIte, one_mul]; congr 1
    rw [Finset.sum_eq_single a₁]
    · simp
    · intro x _ hx; refine Finset.sum_eq_zero fun z _ => by simp [Ne.symm hx]
    · intro hm; exact (hm (Finset.mem_univ a₁)).elim
  · intro y _ hy; refine Finset.sum_eq_zero fun z _ => by simp [hy]
  · intro hm; exact (hm (Finset.mem_univ a₂)).elim

omit [Nonempty B] in
/-- Unitary block-diagonality on `{u, v} ⊕ Inact` for a site gate `h : SiteGate B`. -/
private lemma siteGate_blockDiag_uv (h : SiteGate B) (hhU : hᴴ * h = 1 ∧ h * hᴴ = 1)
    (u v : BusLabel B) (huv : u ≠ v)
    (hNoInactToUV : ∀ (p q : Qubit) (r a : BusLabel B),
      (r = u ∨ r = v) → a ≠ u → a ≠ v → h (p, r) (q, a) = 0) :
    ∀ (p q : Qubit) (r a : BusLabel B),
      r ≠ u → r ≠ v → (a = u ∨ a = v) → h (p, r) (q, a) = 0 := by
  let S : Finset (BusLabel B) := {u, v}
  have hRowSum : ∑ r ∈ S, ∑ p : Qubit, ∑ q : Qubit, ∑ a ∈ S, Complex.normSq (h (p, r) (q, a)) = 4 := by
    have hR : ∀ r ∈ S, ∑ p : Qubit, ∑ q : Qubit, ∑ a ∈ S, Complex.normSq (h (p, r) (q, a)) = 2 := by
      intro r hr
      have hr' : r = u ∨ r = v := by simpa [S] using hr
      have hp1 : ∀ p : Qubit, ∑ q : Qubit, ∑ a ∈ S, Complex.normSq (h (p, r) (q, a)) = 1 := fun p => by
        have h1 := congrFun (congrFun hhU.2 (p, r)) (p, r)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
        have hRe := congrArg Complex.re h1
        have hT : ∀ (q : Qubit) (a : BusLabel B),
            (h (p, r) (q, a) * star (h (p, r) (q, a))).re = Complex.normSq (h (p, r) (q, a)) :=
          fun q a => by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        have hTot : ∑ q : Qubit, ∑ a : BusLabel B, Complex.normSq (h (p, r) (q, a)) = 1 := by
          simpa [Complex.re_sum, hT] using hRe
        rw [← hTot]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_subset (Finset.subset_univ S)]
        intro a _ ha
        have ⟨hau, hav⟩ : a ≠ u ∧ a ≠ v := by simpa [S] using ha
        simp [hNoInactToUV p q r a hr' hau hav]
      simp_rw [hp1, Finset.sum_const, Finset.card_univ]; norm_num
    rw [Finset.sum_congr rfl hR, Finset.sum_const, Finset.card_pair huv]; norm_num
  have hColSum : ∑ a ∈ S, ∑ q : Qubit, ∑ p : Qubit, ∑ r : BusLabel B, Complex.normSq (h (p, r) (q, a)) = 4 := by
    have hC : ∀ a ∈ S, ∑ q : Qubit, ∑ p : Qubit, ∑ r : BusLabel B, Complex.normSq (h (p, r) (q, a)) = 2 := by
      intro a _
      have hq1 : ∀ q : Qubit, ∑ p : Qubit, ∑ r : BusLabel B, Complex.normSq (h (p, r) (q, a)) = 1 := fun q => by
        have h1 := congrFun (congrFun hhU.1 (q, a)) (q, a)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
        have hRe := congrArg Complex.re h1
        have hT : ∀ (p : Qubit) (r : BusLabel B),
            (star (h (p, r) (q, a)) * h (p, r) (q, a)).re = Complex.normSq (h (p, r) (q, a)) :=
          fun p r => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        simpa [Complex.re_sum, hT] using hRe
      simp_rw [hq1, Finset.sum_const, Finset.card_univ]; norm_num
    rw [Finset.sum_congr rfl hC, Finset.sum_const, Finset.card_pair huv]; norm_num
  have hSwap : ∑ r ∈ S, ∑ p : Qubit, ∑ q : Qubit, ∑ a ∈ S, Complex.normSq (h (p, r) (q, a)) =
      ∑ a ∈ S, ∑ q : Qubit, ∑ p : Qubit, ∑ r ∈ S, Complex.normSq (h (p, r) (q, a)) := by
    trans ∑ r ∈ S, ∑ a ∈ S, ∑ p : Qubit, ∑ q : Qubit, Complex.normSq (h (p, r) (q, a))
    · refine Finset.sum_congr rfl fun r _ => ?_
      trans ∑ p : Qubit, ∑ a ∈ S, ∑ q : Qubit, Complex.normSq (h (p, r) (q, a))
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      trans ∑ q : Qubit, ∑ r ∈ S, ∑ p : Qubit, Complex.normSq (h (p, r) (q, a))
      · trans ∑ r ∈ S, ∑ q : Qubit, ∑ p : Qubit, Complex.normSq (h (p, r) (q, a))
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        · rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
  have hSplit : ∑ a ∈ S, ∑ q : Qubit, ∑ p : Qubit, ∑ r : BusLabel B, Complex.normSq (h (p, r) (q, a)) =
      (∑ a ∈ S, ∑ q : Qubit, ∑ p : Qubit, ∑ r ∈ S, Complex.normSq (h (p, r) (q, a))) +
      (∑ a ∈ S, ∑ q : Qubit, ∑ p : Qubit, ∑ r ∈ Finset.univ \ S, Complex.normSq (h (p, r) (q, a))) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have hZero : ∑ a ∈ S, ∑ q : Qubit, ∑ p : Qubit, ∑ r ∈ Finset.univ \ S, Complex.normSq (h (p, r) (q, a)) = 0 := by
    linarith
  intro p q r a hru hrv ha
  have haS : a ∈ S := by simpa [S] using ha
  have hrS : r ∈ Finset.univ \ S := by simp [S, hru, hrv]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => Finset.sum_nonneg fun q' _ =>
    Finset.sum_nonneg fun p' _ => Finset.sum_nonneg fun r' _ => Complex.normSq_nonneg _).mp hZero a haS
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ => Finset.sum_nonneg fun p' _ =>
    Finset.sum_nonneg fun r' _ => Complex.normSq_nonneg _).mp h1 q (Finset.mem_univ q)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ => Finset.sum_nonneg fun r' _ =>
    Complex.normSq_nonneg _).mp h2 p (Finset.mem_univ p)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => Complex.normSq_nonneg _).mp h3 r hrS
  exact Complex.normSq_eq_zero.mp h4

/-- **OPEN LEMMA 0C — ORDER-PURE DISJOINT-SUPPORT CANCELLATION (`clockedFullB_siteB_ann_AB_eq_zero`):**
From `HasClockedFullSliceB ctx` ALONE (ZERO `HasFullBobSliceSpan`, ZERO `hNoCross`, covering BOTH
same-order `u.1 = v.1` and cross-order `u.1 ≠ v.1` single-edge `H`), EVERY `.siteB` gate `h`
(`localLiftB h ∈ ctx.G ∧ (localLiftB h)ᴴ ∈ ctx.G`) satisfies `∀ X : QMat, ∑ k, (A k)ᴴ * X * B_op k = 0`! -/
theorem clockedFullB_siteB_ann_AB_eq_zero (ctx : QuantumContext B)
    (hFullB : HasClockedFullSliceB ctx)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (u v a₀ c₁ : BusLabel B) (huv : u ≠ v) (ha₀u : a₀ ≠ u) (ha₀v : a₀ ≠ v) (hc₁a₀ : c₁ ≠ a₀)
    (hSE : ∀ i j : BusLabel B, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (g₀ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G)
    (w₀ : BusLabel B → ℂ) (W₀ W₁ : QMat)
    (hw₀_unit : star w₀ ⬝ᵥ w₀ = 1) (hw₀_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → w₀ k = 0)
    (hW₀L : W₀ᴴ * W₀ = 1) (hW₁L : W₁ᴴ * W₁ = 1)
    (hg₀_col : ∀ (p q : Qubit) (r : BusLabel B), g₀ (p, r) (q, a₀) = w₀ r * W₀ p q)
    (hg₀_c1 : ∀ (p q : Qubit) (r : BusLabel B),
      (g₀ * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀)) (p, r) (q, c₁) =
        singleEdgeBasisO u v w₀ r v * W₁ p q)
    (hg₀_mono : ∃ (σ₀ : Equiv.Perm (BusLabel B)) (U₀_fn : BusLabel B → QMat),
      (∀ j, (U₀_fn j)ᴴ * U₀_fn j = 1 ∧ U₀_fn j * (U₀_fn j)ᴴ = 1) ∧
      σ₀ a₀ = u ∧ σ₀ c₁ = v ∧ U₀_fn c₁ = W₁ ∧
      ∀ (p q : Qubit) (r j : BusLabel B),
        (((1 : QMat) ⊗ₖ (singleEdgeBasisO u v w₀)ᴴ) * g₀ * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀))
          (p, r) (q, j) = if r = σ₀ j then U₀_fn j p q else 0)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) (hhH : (localLiftB h)ᴴ ∈ ctx.G) :
    let O := singleEdgeBasisO u v w₀
    let A : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r u) * h (p, r) (q, k)
    let B_op : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r v) * h (p, r) (q, k)
    ∀ X : QMat, ∑ k : BusLabel B, (A k)ᴴ * X * B_op k = 0 := by
  intro O A B_op
  have ⟨hOL, hOR⟩ := singleEdgeBasisO_unitary u v huv w₀ hw₀_unit hw₀_supp
  have hInact_a0 : ∀ b : BusLabel B, H b a₀ = 0 := fun b => by
    by_contra h0; rcases hSE b a₀ h0 with ⟨_, h1⟩ | ⟨_, h1⟩
    · exact ha₀v h1
    · exact ha₀u h1
  let U : Gate B := (localLiftB h)ᴴ * localLiftA g₀
  have hU_mem : U ∈ ctx.G := ctx.hG_mul _ hhH _ hg₀
  have hU_a0 : ∀ (a₁ b₁ a₂ b₂ : Qubit) (k : BusLabel B),
      U ((a₁, b₁), k) ((a₂, b₂), a₀) = W₀ a₁ a₂ * (A k)ᴴ b₁ b₂ := fun a₁ b₁ a₂ b₂ k => by
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply,
      HeadlineShadowGQFTExclusion.localLiftB_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single b₂]
      · simp only [↓reduceIte, hg₀_col, A, O, singleEdgeBasisO, star_sum, star_mul,
          star_star, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      · intro y _ hy; refine Finset.sum_eq_zero fun r _ => by simp [hy]
      · intro hm; exact (hm (Finset.mem_univ b₂)).elim
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun r _ => by simp [hx]
    · intro hm; exact (hm (Finset.mem_univ a₁)).elim
  have hU_c1 : ∀ (a₁ b₁ a₂ b₂ : Qubit) (k : BusLabel B),
      (∑ l : BusLabel B, U ((a₁, b₁), k) ((a₂, b₂), l) * O l c₁) = W₁ a₁ a₂ * (B_op k)ᴴ b₁ b₂ := by
    intro a₁ b₁ a₂ b₂ k
    have h1 : (∑ l : BusLabel B, U ((a₁, b₁), k) ((a₂, b₂), l) * O l c₁) =
        ∑ r : BusLabel B, star (h (b₂, r) (b₁, k)) * (g₀ * ((1 : QMat) ⊗ₖ O)) (a₁, r) (a₂, c₁) := by
      have hT : ∀ l : BusLabel B, U ((a₁, b₁), k) ((a₂, b₂), l) * O l c₁ =
          ∑ r : BusLabel B, star (h (b₂, r) (b₁, k)) * (g₀ (a₁, r) (a₂, l) * O l c₁) := fun l => by
        simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply,
          HeadlineShadowGQFTExclusion.localLiftB_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₂]
          · simp only [↓reduceIte, one_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
          · intro y _ hy; exact Finset.sum_eq_zero (fun r _ => by simp [hy])
          · intro hm; exact (hm (Finset.mem_univ b₂)).elim
        · intro x _ hx; exact Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero fun r _ => by simp [hx])
        · intro hm; exact (hm (Finset.mem_univ a₁)).elim
      simp_rw [hT]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum]; congr 1
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single a₂]
      · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun l _ => by simp [hx]
      · intro hm; exact (hm (Finset.mem_univ a₂)).elim
    rw [h1]; dsimp only [O]; simp_rw [hg₀_c1]
    simp only [B_op, Matrix.conjTranspose_apply, star_sum, star_mul, star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  let F : QMat →ₗ[ℂ] QMat :=
    { toFun := fun X => ∑ k : BusLabel B, (A k)ᴴ * X * B_op k
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X => by simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply] }
  -- Helper: whenever `X₀₁ = |a₀⟩⟨O c₁|` is order-pure `(a₀.1, d)`, we finish immediately!
  have hFromPureX01 : ∀ d : Qubit,
      (∀ j : BusLabel B, O j c₁ ≠ 0 → j.1 = d) →
      ∀ X : QMat, F X = 0 := by
    intro d hOrd X
    let X₀₁ : BusMat B := fun i j => if i = a₀ then star (O j c₁) else 0
    have hX₀₁_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X₀₁ := by
      rw [hKern]
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = a₀
        · subst i
          have hOa0 : O a₀ c₁ = 0 := by
            simp only [O, singleEdgeBasisO]
            by_cases hcu : c₁ = u
            · subst hcu; simp [hw₀_supp a₀ ha₀u ha₀v]
            · by_cases hcv : c₁ = v
              · subst hcv; simp [hcu, ha₀u, ha₀v]
              · simp [hcu, hcv, hc₁a₀.symm]
          simp [X₀₁, hOa0]
        · simp [X₀₁, hi]
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X₀₁]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Finset.sum_eq_single a₀]
        · simp [hInact_a0 i]
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ a₀)).elim
    have hX₀₁_pure : ∀ i j : BusLabel B, X₀₁ i j ≠ 0 → i.1 = a₀.1 ∧ j.1 = d := by
      intro i j hij
      by_cases hi : i = a₀
      · subst hi
        have hOj : O j c₁ ≠ 0 := by
          intro h0; apply hij; simp [X₀₁, h0]
        exact ⟨rfl, hOrd j hOj⟩
      · exact (hij (by simp [X₀₁, hi])).elim
    have hPTR : ∀ Ω : Matter,
        partialTraceRight (U * (Ω ⊗ₖ X₀₁) * Uᴴ) =
        ∑ k : BusLabel B, (W₀ ⊗ₖ (A k)ᴴ) * Ω * (W₁ᴴ ⊗ₖ B_op k) := by
      intro Ω; ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
      simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, X₀₁,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hS1 : ∀ (y₁ y₂ : Qubit) (l : BusLabel B),
          (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ m : BusLabel B,
            U ((p₁, q₁), k) ((x₁, x₂), m) * (Ω (x₁, x₂) (y₁, y₂) * (if m = a₀ then star (O l c₁) else 0))) =
          (∑ x₁ : Qubit, ∑ x₂ : Qubit, U ((p₁, q₁), k) ((x₁, x₂), a₀) * Ω (x₁, x₂) (y₁, y₂)) * star (O l c₁) := by
        intro y₁ y₂ l
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_eq_single a₀]
        · simp [mul_assoc]
        · intro m _ hm; simp [hm]
        · intro hm; exact (hm (Finset.mem_univ a₀)).elim
      simp_rw [hS1]
      trans ∑ y₁ : Qubit, ∑ y₂ : Qubit,
          (∑ x₁ : Qubit, ∑ x₂ : Qubit, U ((p₁, q₁), k) ((x₁, x₂), a₀) * Ω (x₁, x₂) (y₁, y₂)) *
          star (∑ l : BusLabel B, U ((p₂, q₂), k) ((y₁, y₂), l) * O l c₁)
      · refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        simp only [star_sum, star_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      · simp_rw [hU_a0, hU_c1, star_mul]
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        simp only [Matrix.conjTranspose_apply, star_star]
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
    obtain ⟨hPosAnn, hNegAnn⟩ := orderPure_clocked_ann_all ctx U hU_mem a₀.1 d X₀₁ hX₀₁_ker hX₀₁_pure
    refine linearMap_zero_on_clockedSliceSpanB ctx a₀.1 d F ?_ ?_ X (by rw [hFullB a₀.1 d]; trivial)
    · intro s a₁ a₂
      have h0 := hPosAnn s
      rw [hPTR] at h0
      exact bob_slice_ann_of_sum_kron_zero ctx.ω.matrix W₀ W₁ (ctx.LA a₀.1 ^ s) (ctx.LA d ^ s)
        (ctx.LB a₀.1 ^ s) (ctx.LB d ^ s) hW₀L hW₁L
        (unitary_pow_qmat _ (ctx.hLA_unit a₀.1) s).1 (unitary_pow_qmat _ (ctx.hLA_unit d) s).1 A B_op h0 a₁ a₂
    · intro s a₁ a₂
      have h0 := hNegAnn s
      rw [hPTR] at h0
      have hEq : ((ctx.LA a₀.1 ^ s)ᴴ ⊗ₖ (ctx.LB a₀.1 ^ s)ᴴ) * ctx.ω.matrix * ((ctx.LA d ^ s) ⊗ₖ (ctx.LB d ^ s)) =
          ((ctx.LA a₀.1 ^ s)ᴴ ⊗ₖ (ctx.LB a₀.1 ^ s)ᴴ) * ctx.ω.matrix * ((ctx.LA d ^ s)ᴴ ⊗ₖ (ctx.LB d ^ s)ᴴ)ᴴ := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
      rw [hEq] at h0
      have h1 := bob_slice_ann_of_sum_kron_zero ctx.ω.matrix W₀ W₁ (ctx.LA a₀.1 ^ s)ᴴ (ctx.LA d ^ s)ᴴ
        (ctx.LB a₀.1 ^ s)ᴴ (ctx.LB d ^ s)ᴴ hW₀L hW₁L
        (by rw [Matrix.conjTranspose_conjTranspose]; exact (unitary_pow_qmat _ (ctx.hLA_unit a₀.1) s).2)
        (by rw [Matrix.conjTranspose_conjTranspose]; exact (unitary_pow_qmat _ (ctx.hLA_unit d) s).2) A B_op h0 a₁ a₂
      simpa only [Matrix.conjTranspose_conjTranspose] using h1
  -- Case split on `c₁ ∉ {u, v}`, `w₀ u = 0 ∨ w₀ v = 0`, and the general cross-order case `c₁ ∈ {u, v} ∧ w₀ u ≠ 0 ∧ w₀ v ≠ 0`!
  by_cases hc1_out : c₁ ≠ u ∧ c₁ ≠ v
  · exact hFromPureX01 c₁.1 (fun j hOj => by
      by_contra hne
      apply hOj; simp only [O, singleEdgeBasisO, hc1_out.1, hc1_out.2, ↓reduceIte]
      have hjc : j ≠ c₁ := fun h => hne (congrArg Prod.fst h)
      simp [hjc])
  · by_cases hw0_z : w₀ u = 0 ∨ w₀ v = 0
    · rcases hw0_z with hwu | hwv
      · by_cases hcu : c₁ = u
        · exact hFromPureX01 v.1 (fun j hOj => by
            by_cases hjv : j = v
            · exact congrArg Prod.fst hjv
            · exfalso; apply hOj
              by_cases hju : j = u
              · subst j; simp [O, singleEdgeBasisO, hcu, hwu]
              · simp [O, singleEdgeBasisO, hcu, hw₀_supp j hju hjv])
        · have hcv : c₁ = v := by push_neg at hc1_out; exact hc1_out hcu
          exact hFromPureX01 u.1 (fun j hOj => by
            by_cases hju : j = u
            · exact congrArg Prod.fst hju
            · exfalso; apply hOj
              by_cases hjv : j = v
              · subst j; simp [O, singleEdgeBasisO, hcv, huv.symm, hwu]
              · simp [O, singleEdgeBasisO, hcv, huv.symm, hju, hjv])
      · by_cases hcu : c₁ = u
        · exact hFromPureX01 u.1 (fun j hOj => by
            by_cases hju : j = u
            · exact congrArg Prod.fst hju
            · exfalso; apply hOj
              by_cases hjv : j = v
              · subst j; simp [O, singleEdgeBasisO, hcu, hwv]
              · simp [O, singleEdgeBasisO, hcu, hw₀_supp j hju hjv])
        · have hcv : c₁ = v := by push_neg at hc1_out; exact hc1_out hcu
          exact hFromPureX01 v.1 (fun j hOj => by
            by_cases hjv : j = v
            · exact congrArg Prod.fst hjv
            · exfalso; apply hOj
              by_cases hju : j = u
              · subst j; simp [O, singleEdgeBasisO, hcv, huv.symm, hwv]
              · simp [O, singleEdgeBasisO, hcv, huv.symm, hju, hjv])
    · -- General Case C: `c₁ ∈ {u, v}` AND `w₀ u ≠ 0 ∧ w₀ v ≠ 0`!
      -- Use the order-pure probe `X_u = Matrix.single a₀ u 1 ∈ K_H` (`(a₀.1, u.1)`) and unitary `O_B` trace invariance!
      push_neg at hw0_z
      obtain ⟨hwu_ne, hwv_ne⟩ := hw0_z
      obtain ⟨σ₀, U₀_fn, hU₀U, hσ0_a0, hσ0_c1, hU0_c1, hg₀_m⟩ := hg₀_mono
      have hc1_uv : c₁ = u ∨ c₁ = v := by
        by_cases h1 : c₁ = u
        · exact Or.inl h1
        · push_neg at hc1_out; exact Or.inr (hc1_out h1)
      let c₂ : BusLabel B := if c₁ = u then v else u
      have hc2_ne_c1 : c₂ ≠ c₁ := by rcases hc1_uv with rfl | rfl <;> simp [c₂, huv, huv.symm]
      have hc2_uv : c₂ = u ∨ c₂ = v := by rcases hc1_uv with rfl | rfl <;> simp [c₂]
      have hc2_ne_a0 : c₂ ≠ a₀ := by rcases hc2_uv with h | h <;> rw [h] <;> exact Ne.symm (by assumption)
      let d₀ : BusLabel B := σ₀ c₂
      have hd0_u : d₀ ≠ u := fun h => hc2_ne_a0 (σ₀.injective (h.trans hσ0_a0.symm))
      have hd0_v : d₀ ≠ v := fun h => hc2_ne_c1 (σ₀.injective (h.trans hσ0_c1.symm))
      let W₂ : QMat := U₀_fn c₂
      have hOuc1_ne : O u c₁ ≠ 0 := by
        rcases hc1_uv with rfl | rfl
        · simp [O, singleEdgeBasisO, hwu_ne]
        · simp [O, singleEdgeBasisO, huv.symm, hwv_ne]
      -- Compute `g₀ (p, r) (q, u) = star (O u c₁) * O r v * W₁ p q + star (O u c₂) * (if r = d₀ then 1 else 0) * W₂ p q`!
      have hg₀_u : ∀ (p q : Qubit) (r : BusLabel B),
          g₀ (p, r) (q, u) =
            star (O u c₁) * O r v * W₁ p q + star (O u c₂) * (if r = d₀ then 1 else 0) * W₂ p q := by
        intro p q r
        have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
        let G₀_O : SiteGate B := ((1 : QMat) ⊗ₖ Oᴴ) * g₀ * ((1 : QMat) ⊗ₖ O)
        have hg₀_eq : g₀ = (((1 : QMat) ⊗ₖ O) * G₀_O) * ((1 : QMat) ⊗ₖ Oᴴ) := by
          calc g₀ = (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * g₀ * (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) := by
                rw [hOR', Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [G₀_O, Matrix.mul_assoc]
        have hCol (j : BusLabel B) : ∀ (a b : Qubit) (s : BusLabel B),
            (((1 : QMat) ⊗ₖ O) * G₀_O) (a, s) (b, j) = O s (σ₀ j) * U₀_fn j a b := fun a b s => by
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte, one_mul]
            rw [Finset.sum_eq_single (σ₀ j)]
            · simp [G₀_O, O, hg₀_m]
            · intro k _ hk; simp [G₀_O, O, hg₀_m, hk]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
          · intro hm; exact (hm (Finset.mem_univ a)).elim
        have hStep : g₀ (p, r) (q, u) = ∑ j : BusLabel B, O r (σ₀ j) * U₀_fn j p q * star (O u j) := by
          conv_lhs => rw [hg₀_eq]
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          rw [Finset.sum_eq_single q]
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp only [↓reduceIte, one_mul]
            congr 1
            simpa only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] using hCol j p q r
          · intro x _ hx; refine Finset.sum_eq_zero fun j _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ q)).elim
        rw [hStep]
        have hPair : ({c₁, c₂} : Finset (BusLabel B)) = {u, v} := by
          rcases hc1_uv with rfl | rfl
          · simp [c₂]
          · ext x; simp [c₂, huv.symm, or_comm]
        rw [← Finset.sum_subset (Finset.subset_univ ({c₁, c₂} : Finset (BusLabel B)))]
        · rw [Finset.sum_pair hc2_ne_c1.symm, hσ0_c1, hU0_c1]
          have hOrd0 : O r d₀ = if r = d₀ then 1 else 0 := by
            simp [O, singleEdgeBasisO, hd0_u, hd0_v]
          rw [hOrd0]; dsimp only [d₀, W₂]; ring
        · intro j _ hj
          have hj1 : j ≠ u ∧ j ≠ v := by
            rw [hPair] at hj; simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hj
          have hOuj : O u j = 0 := by simp [O, singleEdgeBasisO, hj1.1, hj1.2, hj1.1.symm]
          simp [hOuj]
      -- Compute `U` on column `u`:
      let C_d0 : BusLabel B → QMat := fun k p q => h (p, d₀) (q, k)
      have hU_u : ∀ (a₁ b₁ a₂ b₂ : Qubit) (k : BusLabel B),
          U ((a₁, b₁), k) ((a₂, b₂), u) =
            star (O u c₁) * W₁ a₁ a₂ * (B_op k)ᴴ b₁ b₂ +
            star (O u c₂) * W₂ a₁ a₂ * (C_d0 k)ᴴ b₁ b₂ := fun a₁ b₁ a₂ b₂ k => by
        simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply,
          HeadlineShadowGQFTExclusion.localLiftB_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₂]
          · simp only [↓reduceIte, one_mul, hg₀_u, mul_add, Finset.sum_add_distrib]
            congr 1
            · simp only [B_op, star_sum, star_mul, star_star, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
            · rw [Finset.sum_eq_single d₀]
              · simp [C_d0]; ring
              · intro r _ hr; simp [hr]
              · intro hm; exact (hm (Finset.mem_univ d₀)).elim
          · intro y _ hy; refine Finset.sum_eq_zero fun r _ => by simp [hy]
          · intro hm; exact (hm (Finset.mem_univ b₂)).elim
        · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun r _ => by simp [hx]
        · intro hm; exact (hm (Finset.mem_univ a₁)).elim
      -- KEY DISJOINT-SUPPORT LEMMA: `∀ S : QMat, ∑ k, (A k)ᴴ * S * C_d0 k = 0`!
      -- Proven via unitary `O_B`-basis trace invariance when `h` maps an inactive vertex into `{u, v}`,
      -- or directly via `siteGate_blockDiag_uv` when `h` maps no inactive vertex into `{u, v}`!
      have hAC_zero : ∀ M : Matter,
          ∑ k : BusLabel B, (W₀ ⊗ₖ (A k)ᴴ) * M * (W₂ᴴ ⊗ₖ C_d0 k) = 0 := by
        -- Prove the stronger Bob-block identity `∀ X : QMat, ∑ k, (A k)ᴴ * X * C_d0 k = 0`!
        have hAC_q : ∀ X : QMat, ∑ k : BusLabel B, (A k)ᴴ * X * C_d0 k = 0 := by
          by_cases hExInactB : ∃ (b₀ r₀ : BusLabel B) (p₀ q₀ : Qubit),
              (r₀ = u ∨ r₀ = v) ∧ b₀ ≠ u ∧ b₀ ≠ v ∧ h (p₀, r₀) (q₀, b₀) ≠ 0
          · -- `h` is bus-monomial in SOME basis `O_B = singleEdgeBasisO u v w_B`!
            obtain ⟨b₀, r₀, p₀, q₀, hr₀, hb₀u, hb₀v, hneB⟩ := hExInactB
            have hInact_b0 : ∀ b : BusLabel B, H b₀ b = 0 := fun b => by
              by_contra h0; rcases hSE b₀ b h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hb₀u rfl
              · exact hb₀v rfl
            obtain ⟨wB, WB, hwBU, hWBL, hh_colB, hCliqueB⟩ :=
              clockedFullB_inactive_product_and_clique ctx hFullB H hH hKern h hh hhH b₀ hInact_b0
            have hwB_r0 : wB r₀ ≠ 0 := fun h0 => hneB (by rw [hh_colB, h0, zero_mul])
            have hwB_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → wB k = 0 := fun k hku hkv => by
              have hkr0 : k ≠ r₀ := by rcases hr₀ with rfl | rfl <;> assumption
              have hHkr0 : H k r₀ = 0 := by
                by_contra h0; rcases hSE k r₀ h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact hku rfl
                · exact hkv rfl
              rcases hCliqueB k r₀ hkr0 hHkr0 with h1 | h2
              · exact h1
              · exact (hwB_r0 h2).elim
            let OB := singleEdgeBasisO u v wB
            have ⟨hOBL, hOBR⟩ := singleEdgeBasisO_unitary u v huv wB hwBU hwB_supp
            have hhSw : localLiftA h ∈ ctx.swap.G := ctx_swap_liftA_mem ctx h hh
            have hhHSw : (localLiftA h)ᴴ ∈ ctx.swap.G := by
              rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
              exact ctx_swap_liftA_mem ctx hᴴ (by simpa [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose] using hhH)
            obtain ⟨σB, UB_fn, _, hh_monoB⟩ :=
              clockedFullA_siteA_isBusMonomialInBasis_O ctx.swap hFullB H hH (ctx_swap_kern ctx H hKern)
                u v b₀ huv hb₀u hb₀v hSE h hhSw hhHSw wB WB hwBU hwB_supp hWBL hh_colB h hhSw hhHSw
            -- Rotate the sum over `k` into the `O_B`-basis `j`!
            let A' : BusLabel B → QMat := fun j => ∑ k : BusLabel B, OB k j • A k
            let C' : BusLabel B → QMat := fun j => ∑ k : BusLabel B, OB k j • C_d0 k
            intro X
            have hRot : ∑ k : BusLabel B, (A k)ᴴ * X * C_d0 k =
                ∑ j : BusLabel B, (A' j)ᴴ * X * C' j := by
              symm
              have hT (j : BusLabel B) :
                  (A' j)ᴴ * X * C' j =
                  ∑ k₁ : BusLabel B, ∑ k₂ : BusLabel B,
                    (star (OB k₁ j) * OB k₂ j) • ((A k₁)ᴴ * X * C_d0 k₂) := by
                simp only [A', C', Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
                  Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by rw [mul_comm]
              simp_rw [hT]
              trans ∑ k₁ : BusLabel B, ∑ k₂ : BusLabel B,
                  (∑ j : BusLabel B, OB k₂ j * star (OB k₁ j)) • ((A k₁)ᴴ * X * C_d0 k₂)
              · trans ∑ k₁ : BusLabel B, ∑ j : BusLabel B, ∑ k₂ : BusLabel B,
                    (star (OB k₁ j) * OB k₂ j) • ((A k₁)ᴴ * X * C_d0 k₂)
                · exact Finset.sum_comm
                · refine Finset.sum_congr rfl fun k₁ _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k₂ _ => ?_
                  rw [Finset.sum_smul]
                  refine Finset.sum_congr rfl fun j _ => by rw [mul_comm]
              · refine Finset.sum_congr rfl fun k₁ _ => ?_
                rw [Finset.sum_eq_single k₁]
                · have h1 : ∑ j : BusLabel B, OB k₁ j * star (OB k₁ j) = 1 := by
                    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hOBR k₁) k₁
                  rw [h1, one_smul]
                · intro k₂ _ hk2
                  have h0 : ∑ j : BusLabel B, OB k₂ j * star (OB k₁ j) = 0 := by
                    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hk2] using congrFun (congrFun hOBR k₂) k₁
                  rw [h0, zero_smul]
                · intro hm; exact (hm (Finset.mem_univ k₁)).elim
            rw [hRot]
            refine Finset.sum_eq_zero fun j _ => ?_
            -- Compute `((1 ⊗ OBᴴ) * h * (1 ⊗ OB))`: `C' j` vanishes unless `σB j = d₀`,
            -- and `A' j` vanishes whenever `σB j = d₀` (since `d₀ ∉ {u, v}`)!
            have hhOB_col : ∀ (p q : Qubit) (r : BusLabel B),
                (∑ k : BusLabel B, h (p, r) (q, k) * OB k j) = OB r (σB j) * UB_fn j p q := fun p q r => by
              have hOBR' : ((1 : QMat) ⊗ₖ OB) * ((1 : QMat) ⊗ₖ OBᴴ) = 1 := by
                rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOBR, Matrix.one_kronecker_one]
              let H_OB : SiteGate B := ((1 : QMat) ⊗ₖ OBᴴ) * h * ((1 : QMat) ⊗ₖ OB)
              have hEq : h * ((1 : QMat) ⊗ₖ OB) = ((1 : QMat) ⊗ₖ OB) * H_OB := by
                calc h * ((1 : QMat) ⊗ₖ OB) = (((1 : QMat) ⊗ₖ OB) * ((1 : QMat) ⊗ₖ OBᴴ)) * (h * ((1 : QMat) ⊗ₖ OB)) := by
                      rw [hOBR', Matrix.one_mul]
                  _ = _ := by simp only [H_OB, Matrix.mul_assoc]
              have hL : (h * ((1 : QMat) ⊗ₖ OB)) (p, r) (q, j) = ∑ k : BusLabel B, h (p, r) (q, k) * OB k j := by
                simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
                  Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
                rw [Finset.sum_eq_single q]
                · simp
                · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [hx]
                · intro hm; exact (hm (Finset.mem_univ q)).elim
              rw [← hL, hEq]
              simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
                Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
              rw [Finset.sum_eq_single p]
              · simp only [↓reduceIte, one_mul]
                rw [Finset.sum_eq_single (σB j)]
                · simp [H_OB, OB, hh_monoB]
                · intro s _ hs; simp [H_OB, OB, hh_monoB, hs]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro x _ hx; refine Finset.sum_eq_zero fun s _ => by simp [Ne.symm hx]
              · intro hm; exact (hm (Finset.mem_univ p)).elim
            by_cases hσj : σB j = d₀
            · have hA'0 : A' j = 0 := by
                ext p q
                simp only [A', Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, A, Matrix.zero_apply,
                  Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_eq_zero fun r _ => ?_
                have hIn : (∑ k : BusLabel B, OB k j * (star (O r u) * h (p, r) (q, k))) =
                    star (O r u) * (∑ k : BusLabel B, h (p, r) (q, k) * OB k j) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
                rw [hIn, hhOB_col p q r, hσj]
                by_cases hr : r = d₀
                · subst hr; simp [O, singleEdgeBasisO, hw₀_supp d₀ hd0_u hd0_v]
                · simp [OB, singleEdgeBasisO, hd0_u, hd0_v, hr]
              rw [hA'0, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
            · have hC'0 : C' j = 0 := by
                ext p q
                simp only [C', Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, C_d0, Matrix.zero_apply]
                have hIn : (∑ k : BusLabel B, OB k j * h (p, d₀) (q, k)) =
                    ∑ k : BusLabel B, h (p, d₀) (q, k) * OB k j :=
                  Finset.sum_congr rfl fun k _ => mul_comm _ _
                rw [hIn, hhOB_col p q d₀]
                have hOB0 : OB d₀ (σB j) = 0 := by
                  simp only [OB, singleEdgeBasisO]
                  by_cases h1 : σB j = u
                  · rw [h1]; simp [hwB_supp d₀ hd0_u hd0_v]
                  · by_cases h2 : σB j = v
                    · rw [h2]; simp [huv.symm, hd0_u, hd0_v]
                    · simp [h1, h2, Ne.symm hσj]
                rw [hOB0, zero_mul]
              rw [hC'0, Matrix.mul_zero]
          · -- `h` maps NO inactive vertex into `{u, v}`: `siteGate_blockDiag_uv`!
            push_neg at hExInactB
            have hhU : hᴴ * h = 1 ∧ h * hᴴ = 1 := by
              have h1 := ctx.hG_unit _ hh
              have hEq1 : localLiftB (hᴴ * h) = (localLiftB h)ᴴ * localLiftB h := by
                rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
                ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
                simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.mul_apply,
                  Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
                  Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
                symm
                by_cases ha : a₁ = a₂
                · subst ha; simp only [↓reduceIte, one_mul]
                  rw [Finset.sum_eq_single a₁]
                  · simp [Fintype.sum_prod_type]
                  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
                  · intro hm; exact (hm (Finset.mem_univ a₁)).elim
                · simp only [ha, ↓reduceIte, zero_mul]
                  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
                  by_cases h1' : a₁ = x
                  · subst h1'; simp [ha]
                  · simp [h1']
              have hL : hᴴ * h = 1 := by
                ext ⟨b₁, m₁⟩ ⟨b₂, m₂⟩
                have h0 := congrFun (congrFun (hEq1.trans h1.1) ((0, b₁), m₁)) ((0, b₂), m₂)
                simpa [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.one_apply] using h0
              exact ⟨hL, mul_eq_one_comm.mp hL⟩
            have hBD := siteGate_blockDiag_uv h hhU u v huv (fun p q r a hr hau hav => hExInactB a r p q hr hau hav)
            intro X
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hk : k = u ∨ k = v
            · have hC0 : C_d0 k = 0 := by ext p q; exact hBD p q d₀ k hd0_u hd0_v hk
              rw [hC0, Matrix.mul_zero]
            · push_neg at hk
              have hA0 : A k = 0 := by
                ext p q; simp only [A, Matrix.zero_apply]
                refine Finset.sum_eq_zero fun r _ => ?_
                by_cases hr : r = u ∨ r = v
                · rw [hExInactB k r p q hr hk.1 hk.2, mul_zero]
                · push_neg at hr; simp [O, singleEdgeBasisO, hw₀_supp r hr.1 hr.2]
              rw [hA0, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
        -- Lift `hAC_q` to `∑ k, (W₀ ⊗ (A k)ᴴ) * M * (W₂ᴴ ⊗ C_d0 k) = 0`!
        intro M
        ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        have hRearr :
            (∑ k : BusLabel B, ∑ y₁ : Qubit, ∑ y₂ : Qubit,
              (∑ x₁ : Qubit, ∑ x₂ : Qubit, W₀ p₁ x₁ * (A k)ᴴ q₁ x₂ * M (x₁, x₂) (y₁, y₂)) *
              (W₂ᴴ y₁ p₂ * C_d0 k y₂ q₂)) =
            ∑ x₁ : Qubit, ∑ y₁ : Qubit, W₀ p₁ x₁ * W₂ᴴ y₁ p₂ *
              (∑ k : BusLabel B, ((A k)ᴴ * siteBSlice M x₁ y₁ * C_d0 k) q₁ q₂) := by
          simp_rw [Finset.sum_mul]
          trans ∑ x₁ : Qubit, ∑ y₁ : Qubit, ∑ k : BusLabel B, ∑ x₂ : Qubit, ∑ y₂ : Qubit,
              W₀ p₁ x₁ * W₂ᴴ y₁ p₂ * ((A k)ᴴ q₁ x₂ * M (x₁, x₂) (y₁, y₂) * C_d0 k y₂ q₂)
          · simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          · refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Matrix.mul_apply, siteBSlice, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
        rw [hRearr]
        refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun y₁ _ => ?_
        have h0 := congrFun (congrFun (hAC_q (siteBSlice M x₁ y₁)) q₁) q₂
        rw [Matrix.sum_apply, Matrix.zero_apply] at h0
        rw [h0, mul_zero]
      -- Now apply `orderPure_clocked_ann_all` to the order-pure probe `X_u = Matrix.single a₀ u 1 ∈ K_H`!
      let X_u : BusMat B := Matrix.single a₀ u (1 : ℂ)
      have hXu_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X_u := by
        rw [hKern]
        refine ⟨fun i => ?_, ?_⟩
        · simp only [X_u, Matrix.single_apply]
          have h1 : ¬ (a₀ = i ∧ u = i) := fun ⟨h1, h2⟩ => ha₀u (h1.trans h2.symm)
          simp [h1]
        · rw [Matrix.trace_mul_single]; simp [hInact_a0 u]
      have hXu_pure : ∀ i j : BusLabel B, X_u i j ≠ 0 → i.1 = a₀.1 ∧ j.1 = u.1 := by
        intro i j hij
        simp only [X_u, Matrix.single_apply] at hij
        split_ifs at hij with h
        · exact ⟨congrArg Prod.fst h.1.symm, congrArg Prod.fst h.2.symm⟩
        · exact (hij rfl).elim
      have hPTR_u : ∀ Ω : Matter,
          partialTraceRight (U * (Ω ⊗ₖ X_u) * Uᴴ) =
          O u c₁ • (∑ k : BusLabel B, (W₀ ⊗ₖ (A k)ᴴ) * Ω * (W₁ᴴ ⊗ₖ B_op k)) := by
        intro Ω
        have hSplit : partialTraceRight (U * (Ω ⊗ₖ X_u) * Uᴴ) =
            O u c₁ • (∑ k : BusLabel B, (W₀ ⊗ₖ (A k)ᴴ) * Ω * (W₁ᴴ ⊗ₖ B_op k)) +
            O u c₂ • (∑ k : BusLabel B, (W₀ ⊗ₖ (A k)ᴴ) * Ω * (W₂ᴴ ⊗ₖ C_d0 k)) := by
          ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
          simp only [partialTraceRight, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
            Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, X_u, Matrix.single_apply,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hS1 (y₁ y₂ : Qubit) (l : BusLabel B) :
              (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ m : BusLabel B,
                U ((p₁, q₁), k) ((x₁, x₂), m) * (Ω (x₁, x₂) (y₁, y₂) * (if a₀ = m ∧ u = l then (1 : ℂ) else 0))) =
              if l = u then ∑ x₁ : Qubit, ∑ x₂ : Qubit, U ((p₁, q₁), k) ((x₁, x₂), a₀) * Ω (x₁, x₂) (y₁, y₂) else 0 := by
            by_cases hl : l = u
            · subst hl; simp only [↓reduceIte, and_true]
              refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
              rw [Finset.sum_eq_single a₀]
              · simp
              · intro m _ hm; simp [Ne.symm hm]
              · intro hm; exact (hm (Finset.mem_univ a₀)).elim
            · simp only [hl, ↓reduceIte]
              refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ =>
                Finset.sum_eq_zero fun m _ => by simp [Ne.symm hl]
          simp_rw [hS1]
          have hS2 :
              (∑ y₁ : Qubit, ∑ y₂ : Qubit, ∑ l : BusLabel B,
                (if l = u then ∑ x₁ : Qubit, ∑ x₂ : Qubit, U ((p₁, q₁), k) ((x₁, x₂), a₀) * Ω (x₁, x₂) (y₁, y₂) else 0) *
                  star (U ((p₂, q₂), k) ((y₁, y₂), l))) =
              ∑ y₁ : Qubit, ∑ y₂ : Qubit,
                (∑ x₁ : Qubit, ∑ x₂ : Qubit, U ((p₁, q₁), k) ((x₁, x₂), a₀) * Ω (x₁, x₂) (y₁, y₂)) *
                  star (U ((p₂, q₂), k) ((y₁, y₂), u)) := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
            rw [Finset.sum_eq_single u]
            · simp
            · intro l _ hl; simp [hl]
            · intro hm; exact (hm (Finset.mem_univ u)).elim
          rw [hS2]
          simp_rw [hU_a0, hU_u, star_add, star_mul, star_star, Matrix.conjTranspose_apply]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by
            simp only [star_star]; ring
        rw [hSplit, hAC_zero Ω, smul_zero, add_zero]
      obtain ⟨hPosAnn, hNegAnn⟩ := orderPure_clocked_ann_all ctx U hU_mem a₀.1 u.1 X_u hXu_ker hXu_pure
      intro X
      refine linearMap_zero_on_clockedSliceSpanB ctx a₀.1 u.1 F ?_ ?_ X (by rw [hFullB a₀.1 u.1]; trivial)
      · intro s a₁ a₂
        have h0 := hPosAnn s
        rw [hPTR_u] at h0
        have h0' := (smul_eq_zero.mp h0).resolve_left hOuc1_ne
        exact bob_slice_ann_of_sum_kron_zero ctx.ω.matrix W₀ W₁ (ctx.LA a₀.1 ^ s) (ctx.LA u.1 ^ s)
          (ctx.LB a₀.1 ^ s) (ctx.LB u.1 ^ s) hW₀L hW₁L
          (unitary_pow_qmat _ (ctx.hLA_unit a₀.1) s).1 (unitary_pow_qmat _ (ctx.hLA_unit u.1) s).1 A B_op h0' a₁ a₂
      · intro s a₁ a₂
        have h0 := hNegAnn s
        rw [hPTR_u] at h0
        have h0' := (smul_eq_zero.mp h0).resolve_left hOuc1_ne
        have hEq : ((ctx.LA a₀.1 ^ s)ᴴ ⊗ₖ (ctx.LB a₀.1 ^ s)ᴴ) * ctx.ω.matrix * ((ctx.LA u.1 ^ s) ⊗ₖ (ctx.LB u.1 ^ s)) =
            ((ctx.LA a₀.1 ^ s)ᴴ ⊗ₖ (ctx.LB a₀.1 ^ s)ᴴ) * ctx.ω.matrix * ((ctx.LA u.1 ^ s)ᴴ ⊗ₖ (ctx.LB u.1 ^ s)ᴴ)ᴴ := by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
        rw [hEq] at h0'
        have h1 := bob_slice_ann_of_sum_kron_zero ctx.ω.matrix W₀ W₁ (ctx.LA a₀.1 ^ s)ᴴ (ctx.LA u.1 ^ s)ᴴ
          (ctx.LB a₀.1 ^ s)ᴴ (ctx.LB u.1 ^ s)ᴴ hW₀L hW₁L
          (by rw [Matrix.conjTranspose_conjTranspose]; exact (unitary_pow_qmat _ (ctx.hLA_unit a₀.1) s).2)
          (by rw [Matrix.conjTranspose_conjTranspose]; exact (unitary_pow_qmat _ (ctx.hLA_unit u.1) s).2) A B_op h0' a₁ a₂
        simpa only [Matrix.conjTranspose_conjTranspose] using h1

/-- **Helper B2.4b (Clocked Full-Slice Upgrade):**
Every inactive column `j ∉ {u, v}` of `((1 ⊗ Oᴴ) * h * (1 ⊗ O))` is supported on a single row
`r_j` with a unitary `2 × 2` block, under `HasClockedFullSliceB ctx` ALONE! -/
private lemma clockedFull_siteB_inact_col_mono_O (ctx : QuantumContext B)
    (hFullB : HasClockedFullSliceB ctx)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (u v a₀ c₁ : BusLabel B) (huv : u ≠ v) (ha₀u : a₀ ≠ u) (ha₀v : a₀ ≠ v) (hc₁a₀ : c₁ ≠ a₀)
    (hSE : ∀ i j : BusLabel B, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (g₀ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G) (hg₀H : (localLiftA g₀)ᴴ ∈ ctx.G)
    (w₀ : BusLabel B → ℂ) (W₀ W₁ : QMat)
    (hw₀_unit : star w₀ ⬝ᵥ w₀ = 1) (hw₀_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → w₀ k = 0)
    (hW₀L : W₀ᴴ * W₀ = 1) (hW₁L : W₁ᴴ * W₁ = 1)
    (hg₀_col : ∀ (p q : Qubit) (r : BusLabel B), g₀ (p, r) (q, a₀) = w₀ r * W₀ p q)
    (hg₀_c1 : ∀ (p q : Qubit) (r : BusLabel B),
      (g₀ * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀)) (p, r) (q, c₁) =
        singleEdgeBasisO u v w₀ r v * W₁ p q)
    (hg₀_mono : ∃ (σ₀ : Equiv.Perm (BusLabel B)) (U₀_fn : BusLabel B → QMat),
      (∀ j, (U₀_fn j)ᴴ * U₀_fn j = 1 ∧ U₀_fn j * (U₀_fn j)ᴴ = 1) ∧
      σ₀ a₀ = u ∧ σ₀ c₁ = v ∧ U₀_fn c₁ = W₁ ∧
      ∀ (p q : Qubit) (r j : BusLabel B),
        (((1 : QMat) ⊗ₖ (singleEdgeBasisO u v w₀)ᴴ) * g₀ * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀))
          (p, r) (q, j) = if r = σ₀ j then U₀_fn j p q else 0)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) (hhH : (localLiftB h)ᴴ ∈ ctx.G)
    (j : BusLabel B) (hju : j ≠ u) (hjv : j ≠ v) :
    let O := singleEdgeBasisO u v w₀
    ∃ (r_j : BusLabel B) (U_j : QMat),
      (U_jᴴ * U_j = 1 ∧ U_j * U_jᴴ = 1) ∧
      ∀ (p q : Qubit) (r : BusLabel B),
        (((1 : QMat) ⊗ₖ Oᴴ) * h * ((1 : QMat) ⊗ₖ O)) (p, r) (q, j) =
          if r = r_j then U_j p q else 0 := by
  intro O
  have ⟨hOL, hOR⟩ := singleEdgeBasisO_unitary u v huv w₀ hw₀_unit hw₀_supp
  have hInact_H0 : ∀ a : BusLabel B, a ≠ u → a ≠ v → ∀ b : BusLabel B, H a b = 0 := by
    intro a hau hav b; by_contra h0
    rcases hSE a b h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hau rfl
    · exact hav rfl
  obtain ⟨vj, Wj, hvjU, hWjL, hh_fac, hClique⟩ :=
    clockedFullB_inactive_product_and_clique ctx hFullB H hH hKern h hh hhH j (hInact_H0 j hju hjv)
  have hWjR : Wj * Wjᴴ = 1 := mul_eq_one_comm.mp hWjL
  let c_vec : BusLabel B → ℂ := fun r => ∑ s : BusLabel B, star (O s r) * vj s
  have hProdEntry : ∀ (p q : Qubit) (r : BusLabel B),
      (((1 : QMat) ⊗ₖ Oᴴ) * h * ((1 : QMat) ⊗ₖ O)) (p, r) (q, j) = c_vec r * Wj p q := fun p q r => by
    have h1 : (((1 : QMat) ⊗ₖ Oᴴ) * h * ((1 : QMat) ⊗ₖ O)) (p, r) (q, j) =
        (((1 : QMat) ⊗ₖ Oᴴ) * h) (p, r) (q, j) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single j]
        · simp [O, singleEdgeBasisO, hju, hjv]
        · intro k _ hk; simp [O, singleEdgeBasisO, hju, hjv, hk]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [hx]
      · intro hm; exact (hm (Finset.mem_univ q)).elim
    rw [h1]
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, one_mul, hh_fac, c_vec, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    · intro x _ hx; refine Finset.sum_eq_zero fun s _ => by simp [Ne.symm hx]
    · intro hm; exact (hm (Finset.mem_univ p)).elim
  have hc_unit : star c_vec ⬝ᵥ c_vec = 1 := by
    have h1 : ∑ r : BusLabel B, star (c_vec r) * c_vec r = ∑ s : BusLabel B, star (vj s) * vj s := by
      have hT : ∀ r : BusLabel B, star (c_vec r) * c_vec r =
          ∑ s₁ : BusLabel B, ∑ s₂ : BusLabel B, star (vj s₁) * vj s₂ * (O s₁ r * star (O s₂ r)) := fun r => by
        simp only [c_vec, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => by ring
      simp_rw [hT]; rw [Finset.sum_comm]
      trans ∑ s₁ : BusLabel B, ∑ s₂ : BusLabel B, star (vj s₁) * vj s₂ *
          (∑ r : BusLabel B, O s₁ r * star (O s₂ r))
      · refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₂ _ => by rw [← Finset.mul_sum]
      · refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_eq_single s₁]
        · have hO1 : ∑ r : BusLabel B, O s₁ r * star (O s₁ r) = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hOR s₁) s₁
          rw [hO1, mul_one]
        · intro s₂ _ hs2
          have hO0 : ∑ r : BusLabel B, O s₁ r * star (O s₂ r) = 0 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Ne.symm hs2] using congrFun (congrFun hOR s₁) s₂
          rw [hO0, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ s₁)).elim
    simpa [dotProduct, Pi.star_apply] using h1.trans hvjU
  have hSingle : ∃ r_j : BusLabel B, ∀ r : BusLabel B, r ≠ r_j → c_vec r = 0 := by
    by_cases hUV : vj u = 0 ∧ vj v = 0
    · obtain ⟨r₀, hr₀⟩ : ∃ r : BusLabel B, vj r ≠ 0 := by
        by_contra h0; push_neg at h0
        have hS : star vj ⬝ᵥ vj = 0 := Finset.sum_eq_zero fun r _ => by simp [h0 r]
        rw [hS] at hvjU; exact zero_ne_one hvjU
      have hr₀u : r₀ ≠ u := fun h0 => hr₀ (h0 ▸ hUV.1)
      have hr₀v : r₀ ≠ v := fun h0 => hr₀ (h0 ▸ hUV.2)
      have hvj0 : ∀ s : BusLabel B, s ≠ r₀ → vj s = 0 := fun s hs => by
        rcases hClique s r₀ hs (by
          have hSym : H s r₀ = star (H r₀ s) := by
            simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq s) r₀).symm
          rw [hSym, hInact_H0 r₀ hr₀u hr₀v s, star_zero]) with h1 | h2
        · exact h1
        · exact (hr₀ h2).elim
      refine ⟨r₀, fun r hr => ?_⟩
      simp only [c_vec]
      rw [Finset.sum_eq_single r₀]
      · simp only [O, singleEdgeBasisO]
        by_cases hru : r = u
        · subst hru; simp [hw₀_supp r₀ hr₀u hr₀v]
        · by_cases hrv : r = v
          · subst hrv; simp [hru, hr₀u, hr₀v]
          · simp [hru, hrv, Ne.symm hr]
      · intro s _ hs; simp [hvj0 s hs]
      · intro hm; exact (hm (Finset.mem_univ r₀)).elim
    · have hvj_out : ∀ s : BusLabel B, s ≠ u → s ≠ v → vj s = 0 := fun s hsu hsv => by
        have hExUV : ∃ t : BusLabel B, (t = u ∨ t = v) ∧ vj t ≠ 0 := by
          by_cases hu : vj u ≠ 0
          · exact ⟨u, Or.inl rfl, hu⟩
          · push_neg at hu; exact ⟨v, Or.inr rfl, fun hv => hUV ⟨hu, hv⟩⟩
        obtain ⟨t, ht, hvt⟩ := hExUV
        have hst : s ≠ t := by rcases ht with rfl | rfl <;> assumption
        rcases hClique s t hst (hInact_H0 s hsu hsv t) with h1 | h2
        · exact h1
        · exact (hvt h2).elim
      have hc_out : ∀ r : BusLabel B, r ≠ u → r ≠ v → c_vec r = 0 := fun r hru hrv => by
        simp only [c_vec]
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases hs : s = u ∨ s = v
        · rcases hs with rfl | rfl <;> simp [O, singleEdgeBasisO, hru, hrv, Ne.symm hru, Ne.symm hrv]
        · push_neg at hs; simp [hvj_out s hs.1 hs.2]
      let A : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r u) * h (p, r) (q, k)
      let B_op : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r v) * h (p, r) (q, k)
      have hAB0 := clockedFullB_siteB_ann_AB_eq_zero ctx hFullB H hH hKern u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
        g₀ hg₀ w₀ W₀ W₁ hw₀_unit hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 hg₀_mono h hh hhH
      have hAj : A j = c_vec u • Wj := by
        ext p q; simp only [A, c_vec, Matrix.smul_apply, smul_eq_mul, hh_fac, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hBj : B_op j = c_vec v • Wj := by
        ext p q; simp only [B_op, c_vec, Matrix.smul_apply, smul_eq_mul, hh_fac, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      let ρB : QMat := fun p q => ∑ a : Qubit, ctx.ω.matrix (a, p) (a, q)
      have hTrρB : ρB.trace = 1 := by
        have h1 := ctx.ω.trace_one
        simp only [Matrix.trace, Matrix.diag_apply, ρB, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h1 ⊢
        rw [Finset.sum_comm]; exact h1
      have hM_kj0 : ∀ k : BusLabel B, k ≠ j → c_vec u * (ρB * (Wjᴴ * A k)ᴴ).trace = 0 := by
        intro k hkj
        let V : Gate B := (localLiftA g₀)ᴴ * localLiftB h
        have hV : V ∈ ctx.G := ctx.hG_mul _ hg₀H _ hh
        have hInSH : InSH H (compressedEffect ctx.ω.matrix V a₀) := by
          rw [inSH_iff_trace_zero_ker H hH hd hne]
          intro X hXd hHX
          exact (ctx.hAnn V hV X ((hKern X).mpr ⟨hXd, hHX⟩)).2 a₀
        obtain ⟨d, γ, hDec⟩ := hInSH
        have hM0 : compressedEffect ctx.ω.matrix V a₀ k j = 0 := by
          have h1 := congrFun (congrFun hDec k) j
          have hHkj : H k j = 0 := by
            have hSym : H k j = star (H j k) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq k) j).symm
            rw [hSym, hInact_H0 j hju hjv k, star_zero]
          simp [hkj, hHkj] at h1; exact h1
        have hV_a0 : ∀ (a b a' b' : Qubit) (l : BusLabel B),
            V ((a, b), a₀) ((a', b'), l) = W₀ᴴ a a' * A l b b' := fun a b a' b' l => by
          simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply,
            HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          rw [Finset.sum_eq_single a']
          · rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte, hg₀_col, star_mul, one_mul, A, O, singleEdgeBasisO, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
            · intro y _ hy; refine Finset.sum_eq_zero fun r _ => by simp [hy]
            · intro hm; exact (hm (Finset.mem_univ b)).elim
          · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun r _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ a')).elim
        have hMeq : compressedEffect ctx.ω.matrix V a₀ k j = c_vec u * (ρB * (Wjᴴ * A k)ᴴ).trace := by
          have hInner : ∀ p q : Path,
              (Vᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ)) * V) (q, k) (p, j) =
              ∑ a : Qubit, ∑ b : Qubit, star (V ((a, b), a₀) (q, k)) * V ((a, b), a₀) (p, j) := by
            intro p q
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
              Matrix.one_apply, Matrix.single, Matrix.of_apply, Prod.mk.injEq,
              Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single a₀]
            · congr 1
              rw [Finset.sum_eq_single a]
              · rw [Finset.sum_eq_single b]
                · rw [Finset.sum_eq_single a₀]
                  · simp
                  · intro l _ hl; simp [Ne.symm hl]
                  · intro hm; exact (hm (Finset.mem_univ a₀)).elim
                · intro x₂ _ hx2; refine Finset.sum_eq_zero fun l _ => by simp [hx2]
                · intro hm; exact (hm (Finset.mem_univ b)).elim
              · intro x₁ _ hx1; refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun l _ => by simp [hx1]
              · intro hm; exact (hm (Finset.mem_univ a)).elim
            · intro m _ hm
              rw [Finset.sum_eq_zero (fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun l _ => by simp [Ne.symm hm]),
                zero_mul]
            · intro hm; exact (hm (Finset.mem_univ a₀)).elim
          simp only [compressedEffect, hInner, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          simp_rw [hV_a0, hAj, Matrix.smul_apply, smul_eq_mul, star_mul]
          have hW₀R : W₀ * W₀ᴴ = 1 := mul_eq_one_comm.mp hW₀L
          have hW0_sum : ∀ p₁ q₁ : Qubit, ∑ a : Qubit, star (W₀ᴴ a q₁) * W₀ᴴ a p₁ = if q₁ = p₁ then 1 else 0 := fun p₁ q₁ => by
            have h1 := congrFun (congrFun (by simpa [Matrix.conjTranspose_conjTranspose] using hW₀R) q₁) p₁
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
          calc ∑ p₁ : Qubit, ∑ p₂ : Qubit, ∑ q₁ : Qubit, ∑ q₂ : Qubit,
                  ctx.ω.matrix (p₁, p₂) (q₁, q₂) *
                    ∑ a : Qubit, ∑ b : Qubit, (star (A k b q₂) * star (W₀ᴴ a q₁)) * (W₀ᴴ a p₁ * (c_vec u * Wj b p₂))
              = c_vec u * ∑ p₂ : Qubit, ∑ q₂ : Qubit, ∑ p₁ : Qubit, ∑ q₁ : Qubit,
                  ctx.ω.matrix (p₁, p₂) (q₁, q₂) * (∑ a : Qubit, star (W₀ᴴ a q₁) * W₀ᴴ a p₁) *
                  (∑ b : Qubit, star (A k b q₂) * Wj b p₂) := by
                    rw [Finset.mul_sum]
                    trans ∑ p₂ : Qubit, ∑ q₂ : Qubit, ∑ p₁ : Qubit, ∑ q₁ : Qubit,
                        ctx.ω.matrix (p₁, p₂) (q₁, q₂) *
                          ∑ a : Qubit, ∑ b : Qubit, (star (A k b q₂) * star (W₀ᴴ a q₁)) * (W₀ᴴ a p₁ * (c_vec u * Wj b p₂))
                    · rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun p₂ _ => ?_
                      trans ∑ p₁ : Qubit, ∑ q₂ : Qubit, ∑ q₁ : Qubit,
                          ctx.ω.matrix (p₁, p₂) (q₁, q₂) *
                            ∑ a : Qubit, ∑ b : Qubit, (star (A k b q₂) * star (W₀ᴴ a q₁)) * (W₀ᴴ a p₁ * (c_vec u * Wj b p₂))
                      · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
                      · rw [Finset.sum_comm]
                    · refine Finset.sum_congr rfl fun p₂ _ => ?_
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ => ?_
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => ?_
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₁ _ => ?_
                      generalize c_vec u = cu
                      trans ∑ a : Qubit, ∑ b : Qubit,
                          cu * (ctx.ω.matrix (p₁, p₂) (q₁, q₂) * (star (W₀ᴴ a q₁) * W₀ᴴ a p₁) * (star (A k b q₂) * Wj b p₂))
                      · rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun a _ => ?_
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
                      · symm
                        rw [Finset.mul_sum (a := ctx.ω.matrix (p₁, p₂) (q₁, q₂)), Finset.sum_mul, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum, Finset.mul_sum]
            _ = c_vec u * ∑ p₂ : Qubit, ∑ q₂ : Qubit, ρB p₂ q₂ * (∑ b : Qubit, star (A k b q₂) * Wj b p₂) := by
                    congr 1; refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => ?_
                    simp_rw [hW0_sum, ← Finset.sum_mul]; congr 1
                    simp only [ρB]; refine Finset.sum_congr rfl fun p₁ _ => ?_
                    rw [Finset.sum_eq_single p₁]
                    · simp
                    · intro q₁ _ hq1; simp [hq1]
                    · intro hm; exact (hm (Finset.mem_univ p₁)).elim
            _ = c_vec u * (ρB * (Wjᴴ * A k)ᴴ).trace := by
                    congr 1
                    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_mul,
                      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_apply, Finset.mul_sum]
        rw [← hMeq]; exact hM0
      by_cases hcu : c_vec u = 0
      · refine ⟨v, fun r hr => ?_⟩
        by_cases hru : r = u
        · subst hru; exact hcu
        · exact hc_out r hru hr
      · have hTr0 : ∀ k : BusLabel B, k ≠ j → (ρB * (Wjᴴ * A k)ᴴ).trace = 0 := fun k hkj =>
          (mul_eq_zero.mp (hM_kj0 k hkj)).resolve_left hcu
        let S : BusLabel B → QMat := fun k => Wjᴴ * A k
        let T : BusLabel B → QMat := fun k => Wjᴴ * B_op k
        have hST0 : ∀ X : QMat, ∑ k : BusLabel B, (S k)ᴴ * X * T k = 0 := fun X => by
          have h1 := hAB0 (Wj * X * Wjᴴ)
          have hEq : ∑ k : BusLabel B, (S k)ᴴ * X * T k =
              ∑ k : BusLabel B, (A k)ᴴ * (Wj * X * Wjᴴ) * B_op k :=
            Finset.sum_congr rfl fun k _ => by simp [S, T, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [hEq, h1]
        have hProd0 : star (c_vec u) * c_vec v = 0 := by
          let Ep0 : Qubit → QMat := fun p => Matrix.of fun a b => if a = p ∧ b = 0 then (1 : ℂ) else 0
          have hSum0 : ∑ p : Qubit, ∑ r : Qubit, ρB p r *
              (∑ k : BusLabel B, (S k)ᴴ * Ep0 p * T k) r 0 = 0 :=
            Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => by rw [hST0]; simp
          have hEval : ∀ (p r : Qubit) (k : BusLabel B),
              ((S k)ᴴ * Ep0 p * T k) r 0 = (S k)ᴴ r p * T k 0 0 := fun p r k => by
            simp only [Ep0, Matrix.mul_apply, Matrix.of_apply]
            rw [Finset.sum_eq_single 0]
            · congr 1
              rw [Finset.sum_eq_single p]
              · simp
              · intro a _ ha; simp [ha]
              · intro hm; exact (hm (Finset.mem_univ p)).elim
            · intro b _ hb; rw [Finset.sum_eq_zero (fun a _ => by simp [hb]), zero_mul]
            · intro hm; exact (hm (Finset.mem_univ 0)).elim
          have hSwap : ∑ p : Qubit, ∑ r : Qubit, ρB p r *
              (∑ k : BusLabel B, (S k)ᴴ * Ep0 p * T k) r 0 =
              ∑ k : BusLabel B, (ρB * (S k)ᴴ).trace * T k 0 0 := by
            simp_rw [Matrix.sum_apply, hEval, Finset.mul_sum]
            trans ∑ k : BusLabel B, ∑ p : Qubit, ∑ r : Qubit, ρB p r * ((S k)ᴴ r p * T k 0 0)
            · trans ∑ p : Qubit, ∑ k : BusLabel B, ∑ r : Qubit, ρB p r * ((S k)ᴴ r p * T k 0 0)
              · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
              · rw [Finset.sum_comm]
            · refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
          rw [hSwap] at hSum0
          rw [Finset.sum_eq_single j] at hSum0
          · have hSj : S j = c_vec u • (1 : QMat) := by simp [S, hAj, hWjL]
            have hTj : T j = c_vec v • (1 : QMat) := by simp [T, hBj, hWjL]
            rw [hSj, hTj, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.mul_one,
              Matrix.trace_smul, hTrρB] at hSum0
            simpa using hSum0
          · intro k _ hk; rw [hTr0 k hk, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ j)).elim
        have hcv : c_vec v = 0 := (mul_eq_zero.mp hProd0).resolve_left (star_ne_zero.mpr hcu)
        refine ⟨u, fun r hr => ?_⟩
        by_cases hrv : r = v
        · subst hrv; exact hcv
        · exact hc_out r hr hrv
  obtain ⟨r_j, hr_j⟩ := hSingle
  have hcr1 : star (c_vec r_j) * c_vec r_j = 1 := by
    simp only [dotProduct, Pi.star_apply] at hc_unit
    rw [Finset.sum_eq_single r_j] at hc_unit
    · exact hc_unit
    · intro r _ hr; simp [hr_j r hr]
    · intro hm; exact (hm (Finset.mem_univ r_j)).elim
  refine ⟨r_j, c_vec r_j • Wj, ?_, ?_⟩
  · constructor
    · calc (c_vec r_j • Wj)ᴴ * (c_vec r_j • Wj) = (star (c_vec r_j) * c_vec r_j) • (Wjᴴ * Wj) := by
            rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = 1 := by rw [hcr1, hWjL, one_smul]
    · calc (c_vec r_j • Wj) * (c_vec r_j • Wj)ᴴ = (c_vec r_j * star (c_vec r_j)) • (Wj * Wjᴴ) := by
            rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = 1 := by rw [mul_comm, hcr1, hWjR, one_smul]
  · intro p q r
    rw [hProdEntry p q r]
    by_cases hr : r = r_j
    · subst hr; simp [Matrix.smul_apply]
    · simp [hr, hr_j r hr]

/-- **Helper B2.4c (Clocked Full-Slice Upgrade — works for ALL `r_op ∈ {1, 2, 3, 4}`!):**
If `H_O := ((1 ⊗ Oᴴ) * h * (1 ⊗ O))` preserves `{u, v} ⊕ (M \ {u, v})`, then its `2 × 2` block on
`{u, v}` is strictly monomial (`A₀ = 0 ∨ A₁ = 0`). Uses `V * D^s` on the order-pure probe (`X₀₁` or
`X_u`) to prove `Qᴴ` commutes with ALL of `clockedSliceSpanA ctx a₀.1 d = ⊤`, hence `Qᴴ = α • 1`! -/
private lemma clockedFull_siteB_blockUV_mono_O (ctx : QuantumContext B)
    (hFullA : HasClockedFullSliceA ctx) (hFullB : HasClockedFullSliceB ctx)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (u v a₀ c₁ : BusLabel B) (huv : u ≠ v) (ha₀u : a₀ ≠ u) (ha₀v : a₀ ≠ v) (hc₁a₀ : c₁ ≠ a₀)
    (hSE : ∀ i j : BusLabel B, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (g₀ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G) (hg₀H : (localLiftA g₀)ᴴ ∈ ctx.G)
    (w₀ : BusLabel B → ℂ) (W₀ W₁ : QMat)
    (hw₀_unit : star w₀ ⬝ᵥ w₀ = 1) (hw₀_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → w₀ k = 0)
    (hW₀L : W₀ᴴ * W₀ = 1) (hW₁L : W₁ᴴ * W₁ = 1)
    (hg₀_col : ∀ (p q : Qubit) (r : BusLabel B), g₀ (p, r) (q, a₀) = w₀ r * W₀ p q)
    (hg₀_c1 : ∀ (p q : Qubit) (r : BusLabel B),
      (g₀ * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀)) (p, r) (q, c₁) =
        singleEdgeBasisO u v w₀ r v * W₁ p q)
    (hg₀_mono : ∃ (σ₀ : Equiv.Perm (BusLabel B)) (U₀_fn : BusLabel B → QMat),
      (∀ j, (U₀_fn j)ᴴ * U₀_fn j = 1 ∧ U₀_fn j * (U₀_fn j)ᴴ = 1) ∧
      σ₀ a₀ = u ∧ σ₀ c₁ = v ∧ U₀_fn c₁ = W₁ ∧
      ∀ (p q : Qubit) (r j : BusLabel B),
        (((1 : QMat) ⊗ₖ (singleEdgeBasisO u v w₀)ᴴ) * g₀ * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀))
          (p, r) (q, j) = if r = σ₀ j then U₀_fn j p q else 0)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) (hhH : (localLiftB h)ᴴ ∈ ctx.G)
    (hPresUV : ∀ (p q : Qubit) (r j : BusLabel B),
      ((r = u ∨ r = v) ∧ j ≠ u ∧ j ≠ v ∨ (j = u ∨ j = v) ∧ r ≠ u ∧ r ≠ v) →
      (((1 : QMat) ⊗ₖ (singleEdgeBasisO u v w₀)ᴴ) * h * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀)) (p, r) (q, j) = 0) :
    let O := singleEdgeBasisO u v w₀
    let H_O : SiteGate B := ((1 : QMat) ⊗ₖ Oᴴ) * h * ((1 : QMat) ⊗ₖ O)
    (fun p q => H_O (p, u) (q, u)) = (0 : QMat) ∨ (fun p q => H_O (p, u) (q, v)) = (0 : QMat) := by
  intro O H_O
  have ⟨hOL, hOR⟩ := singleEdgeBasisO_unitary u v huv w₀ hw₀_unit hw₀_supp
  have hW₀R : W₀ * W₀ᴴ = 1 := mul_eq_one_comm.mp hW₀L
  have hW₁R : W₁ * W₁ᴴ = 1 := mul_eq_one_comm.mp hW₁L
  let A₀ : QMat := fun p q => H_O (p, u) (q, u)
  let A₁ : QMat := fun p q => H_O (p, u) (q, v)
  let B₀ : QMat := fun p q => H_O (p, v) (q, u)
  let B₁ : QMat := fun p q => H_O (p, v) (q, v)
  by_contra hNot; push_neg at hNot
  obtain ⟨hA₀_ne, hA₁_ne⟩ := hNot
  have hhU : hᴴ * h = 1 ∧ h * hᴴ = 1 := by
    have h1 := ctx.hG_unit _ hh
    have hEq1 : localLiftB (hᴴ * h) = (localLiftB h)ᴴ * localLiftB h := by
      rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
      ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
      simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.mul_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      symm
      by_cases ha : a₁ = a₂
      · subst ha; simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single a₁]
        · simp [Fintype.sum_prod_type]
        · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ a₁)).elim
      · simp only [ha, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases h1' : a₁ = x
        · subst h1'; simp [ha]
        · simp [h1']
    have hL : hᴴ * h = 1 := by
      ext ⟨b₁, m₁⟩ ⟨b₂, m₂⟩
      have h0 := congrFun (congrFun (hEq1.trans h1.1) ((0, b₁), m₁)) ((0, b₂), m₂)
      simpa [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.one_apply] using h0
    exact ⟨hL, mul_eq_one_comm.mp hL⟩
  have hH_OU : H_Oᴴ * H_O = 1 ∧ H_O * H_Oᴴ = 1 := by
    have hOL' : ((1 : QMat) ⊗ₖ Oᴴ) * ((1 : QMat) ⊗ₖ O) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOL, Matrix.one_kronecker_one]
    have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
    constructor
    · calc H_Oᴴ * H_O = ((1 : QMat) ⊗ₖ Oᴴ) * hᴴ * (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * h * ((1 : QMat) ⊗ₖ O) := by
            simp [H_O, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ Oᴴ) * (hᴴ * h) * ((1 : QMat) ⊗ₖ O) := by rw [hOR']; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hhU.1, Matrix.mul_one, hOL']
    · calc H_O * H_Oᴴ = ((1 : QMat) ⊗ₖ Oᴴ) * h * (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * hᴴ * ((1 : QMat) ⊗ₖ O) := by
            simp [H_O, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ Oᴴ) * (h * hᴴ) * ((1 : QMat) ⊗ₖ O) := by rw [hOR']; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hhU.2, Matrix.mul_one, hOL']
  have hBlockU_R : A₀ * A₀ᴴ + A₁ * A₁ᴴ = 1 ∧ A₀ * B₀ᴴ + A₁ * B₁ᴴ = 0 := by
    constructor
    · ext p q
      have h1 := congrFun (congrFun hH_OU.2 (p, u)) (q, u)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A₀, A₁, Matrix.one_apply]
      rw [← Finset.sum_add_distrib, ← h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
      · rw [Finset.sum_pair huv]
      · intro k _ hk
        have hku : k ≠ u := fun h0 => hk (by simp [h0])
        have hkv : k ≠ v := fun h0 => hk (by simp [h0])
        dsimp only [H_O, O]; simp [hPresUV p x u k (Or.inl ⟨Or.inl rfl, hku, hkv⟩)]
    · ext p q
      have h1 := congrFun (congrFun hH_OU.2 (p, u)) (q, v)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, huv, and_false,
        ↓reduceIte, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A₀, A₁, B₀, B₁, Matrix.zero_apply]
      rw [← Finset.sum_add_distrib, ← h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
      · rw [Finset.sum_pair huv]
      · intro k _ hk
        have hku : k ≠ u := fun h0 => hk (by simp [h0])
        have hkv : k ≠ v := fun h0 => hk (by simp [h0])
        dsimp only [H_O, O]; simp [hPresUV p x u k (Or.inl ⟨Or.inl rfl, hku, hkv⟩)]
  -- Step 1: `hRel1` and `hRel2` via `clockedFullB_siteB_ann_AB_eq_zero` on `h` and `hᴴ`:
  have hRel1 : ∀ X : QMat, A₀ᴴ * X * B₀ + A₁ᴴ * X * B₁ = 0 := by
    intro X
    have h0 := clockedFullB_siteB_ann_AB_eq_zero ctx hFullB H hH hKern u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
      g₀ hg₀ w₀ W₀ W₁ hw₀_unit hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 hg₀_mono h hh hhH X
    let Ak : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r u) * h (p, r) (q, k)
    let Bk : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r v) * h (p, r) (q, k)
    have hChg : ∑ k : BusLabel B, (Ak k)ᴴ * X * Bk k = A₀ᴴ * X * B₀ + A₁ᴴ * X * B₁ := by
      have hA_exp : ∀ (k : BusLabel B) (p q : Qubit), Ak k p q = A₀ p q * star (O k u) + A₁ p q * star (O k v) := fun k p q => by
        have h1 : (((1 : QMat) ⊗ₖ Oᴴ) * h) (p, u) (q, k) = (H_O * ((1 : QMat) ⊗ₖ Oᴴ)) (p, u) (q, k) := by
          have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
          have hE : ((1 : QMat) ⊗ₖ Oᴴ) * h = H_O * ((1 : QMat) ⊗ₖ Oᴴ) := by simp [H_O, Matrix.mul_assoc, hOR']
          rw [hE]
        have hL : (((1 : QMat) ⊗ₖ Oᴴ) * h) (p, u) (q, k) = Ak k p q := by
          simp only [Ak, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          rw [Finset.sum_eq_single p]
          · simp
          · intro x _ hx; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hx]
          · intro hm; exact (hm (Finset.mem_univ p)).elim
        rw [← hL, h1]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, one_mul]
          rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
          · rw [Finset.sum_pair huv]
          · intro j _ hj
            have hju : j ≠ u := fun h0 => hj (by simp [h0])
            have hjv : j ≠ v := fun h0 => hj (by simp [h0])
            dsimp only [H_O, O]; simp [hPresUV p q u j (Or.inl ⟨Or.inl rfl, hju, hjv⟩)]
        · intro x _ hx; refine Finset.sum_eq_zero fun j _ => by simp [hx]
        · intro hm; exact (hm (Finset.mem_univ q)).elim
      have hB_exp : ∀ (k : BusLabel B) (p q : Qubit), Bk k p q = B₀ p q * star (O k u) + B₁ p q * star (O k v) := fun k p q => by
        have h1 : (((1 : QMat) ⊗ₖ Oᴴ) * h) (p, v) (q, k) = (H_O * ((1 : QMat) ⊗ₖ Oᴴ)) (p, v) (q, k) := by
          have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
          have hE : ((1 : QMat) ⊗ₖ Oᴴ) * h = H_O * ((1 : QMat) ⊗ₖ Oᴴ) := by simp [H_O, Matrix.mul_assoc, hOR']
          rw [hE]
        have hL : (((1 : QMat) ⊗ₖ Oᴴ) * h) (p, v) (q, k) = Bk k p q := by
          simp only [Bk, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          rw [Finset.sum_eq_single p]
          · simp
          · intro x _ hx; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hx]
          · intro hm; exact (hm (Finset.mem_univ p)).elim
        rw [← hL, h1]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, one_mul]
          rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
          · rw [Finset.sum_pair huv]
          · intro j _ hj
            have hju : j ≠ u := fun h0 => hj (by simp [h0])
            have hjv : j ≠ v := fun h0 => hj (by simp [h0])
            dsimp only [H_O, O]; simp [hPresUV p q v j (Or.inl ⟨Or.inr rfl, hju, hjv⟩)]
        · intro x _ hx; refine Finset.sum_eq_zero fun j _ => by simp [hx]
        · intro hm; exact (hm (Finset.mem_univ q)).elim
      have hMatA : ∀ k : BusLabel B, Ak k = star (O k u) • A₀ + star (O k v) • A₁ := fun k => by
        ext p q; rw [hA_exp k p q]; simp [mul_comm]
      have hMatB : ∀ k : BusLabel B, Bk k = star (O k u) • B₀ + star (O k v) • B₁ := fun k => by
        ext p q; rw [hB_exp k p q]; simp [mul_comm]
      simp_rw [hMatA, hMatB]
      have hT : ∀ k : BusLabel B,
          (star (O k u) • A₀ + star (O k v) • A₁)ᴴ * X * (star (O k u) • B₀ + star (O k v) • B₁) =
          (O k u * star (O k u)) • (A₀ᴴ * X * B₀) + (O k u * star (O k v)) • (A₀ᴴ * X * B₁) +
          (O k v * star (O k u)) • (A₁ᴴ * X * B₀) + (O k v * star (O k v)) • (A₁ᴴ * X * B₁) := fun k => by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_star, Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
        rw [mul_comm (star (O k u)) (O k u), mul_comm (star (O k u)) (O k v),
          mul_comm (star (O k v)) (O k u), mul_comm (star (O k v)) (O k v)]
        abel
      simp_rw [hT, Finset.sum_add_distrib, ← Finset.sum_smul]
      have hOuu : ∑ k : BusLabel B, O k u * star (O k u) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using congrFun (congrFun hOL u) u
      have hOvv : ∑ k : BusLabel B, O k v * star (O k v) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using congrFun (congrFun hOL v) v
      have hOuv : ∑ k : BusLabel B, O k u * star (O k v) = 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm, Ne.symm huv] using congrFun (congrFun hOL v) u
      have hOvu : ∑ k : BusLabel B, O k v * star (O k u) = 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm, huv] using congrFun (congrFun hOL u) v
      rw [hOuu, hOvv, hOuv, hOvu]; simp
    rw [← hChg]; exact h0
  have hRel2 : ∀ Y : QMat, A₀ * Y * A₁ᴴ + B₀ * Y * B₁ᴴ = 0 := by
    intro Y
    have hhH_mem : localLiftB hᴴ ∈ ctx.G := by rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]; exact hhH
    have hhH_adj : (localLiftB hᴴ)ᴴ ∈ ctx.G := by
      rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hh
    have h0 := clockedFullB_siteB_ann_AB_eq_zero ctx hFullB H hH hKern u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
      g₀ hg₀ w₀ W₀ W₁ hw₀_unit hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 hg₀_mono hᴴ hhH_mem hhH_adj Y
    let Ak' : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r u) * hᴴ (p, r) (q, k)
    let Bk' : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r v) * hᴴ (p, r) (q, k)
    have hChg : ∑ k : BusLabel B, (Ak' k)ᴴ * Y * Bk' k = A₀ * Y * A₁ᴴ + B₀ * Y * B₁ᴴ := by
      have hH_OH : ((1 : QMat) ⊗ₖ Oᴴ) * hᴴ * ((1 : QMat) ⊗ₖ O) = H_Oᴴ := by
        simp [H_O, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have hA_exp : ∀ (k : BusLabel B) (p q : Qubit), Ak' k p q = A₀ᴴ p q * star (O k u) + B₀ᴴ p q * star (O k v) := fun k p q => by
        have h1 : (((1 : QMat) ⊗ₖ Oᴴ) * hᴴ) (p, u) (q, k) = (H_Oᴴ * ((1 : QMat) ⊗ₖ Oᴴ)) (p, u) (q, k) := by
          have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
          have hE : ((1 : QMat) ⊗ₖ Oᴴ) * hᴴ = H_Oᴴ * ((1 : QMat) ⊗ₖ Oᴴ) := by rw [← hH_OH]; simp [Matrix.mul_assoc, hOR']
          rw [hE]
        have hL : (((1 : QMat) ⊗ₖ Oᴴ) * hᴴ) (p, u) (q, k) = Ak' k p q := by
          simp only [Ak', Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          rw [Finset.sum_eq_single p]
          · simp
          · intro x _ hx; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hx]
          · intro hm; exact (hm (Finset.mem_univ p)).elim
        rw [← hL, h1]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, one_mul]
          rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
          · rw [Finset.sum_pair huv]
          · intro j _ hj
            have hju : j ≠ u := fun h0 => hj (by simp [h0])
            have hjv : j ≠ v := fun h0 => hj (by simp [h0])
            dsimp only [H_O, O]; simp [hPresUV q p j u (Or.inr ⟨Or.inl rfl, hju, hjv⟩)]
        · intro x _ hx; refine Finset.sum_eq_zero fun j _ => by simp [hx]
        · intro hm; exact (hm (Finset.mem_univ q)).elim
      have hB_exp : ∀ (k : BusLabel B) (p q : Qubit), Bk' k p q = A₁ᴴ p q * star (O k u) + B₁ᴴ p q * star (O k v) := fun k p q => by
        have h1 : (((1 : QMat) ⊗ₖ Oᴴ) * hᴴ) (p, v) (q, k) = (H_Oᴴ * ((1 : QMat) ⊗ₖ Oᴴ)) (p, v) (q, k) := by
          have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
          have hE : ((1 : QMat) ⊗ₖ Oᴴ) * hᴴ = H_Oᴴ * ((1 : QMat) ⊗ₖ Oᴴ) := by rw [← hH_OH]; simp [Matrix.mul_assoc, hOR']
          rw [hE]
        have hL : (((1 : QMat) ⊗ₖ Oᴴ) * hᴴ) (p, v) (q, k) = Bk' k p q := by
          simp only [Bk', Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          rw [Finset.sum_eq_single p]
          · simp
          · intro x _ hx; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hx]
          · intro hm; exact (hm (Finset.mem_univ p)).elim
        rw [← hL, h1]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, one_mul]
          rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
          · rw [Finset.sum_pair huv]
          · intro j _ hj
            have hju : j ≠ u := fun h0 => hj (by simp [h0])
            have hjv : j ≠ v := fun h0 => hj (by simp [h0])
            dsimp only [H_O, O]; simp [hPresUV q p j v (Or.inr ⟨Or.inr rfl, hju, hjv⟩)]
        · intro x _ hx; refine Finset.sum_eq_zero fun j _ => by simp [hx]
        · intro hm; exact (hm (Finset.mem_univ q)).elim
      have hMatA : ∀ k : BusLabel B, Ak' k = star (O k u) • A₀ᴴ + star (O k v) • B₀ᴴ := fun k => by
        ext p q; rw [hA_exp k p q]; simp [mul_comm]
      have hMatB : ∀ k : BusLabel B, Bk' k = star (O k u) • A₁ᴴ + star (O k v) • B₁ᴴ := fun k => by
        ext p q; rw [hB_exp k p q]; simp [mul_comm]
      simp_rw [hMatA, hMatB]
      have hT : ∀ k : BusLabel B,
          (star (O k u) • A₀ᴴ + star (O k v) • B₀ᴴ)ᴴ * Y * (star (O k u) • A₁ᴴ + star (O k v) • B₁ᴴ) =
          (O k u * star (O k u)) • (A₀ * Y * A₁ᴴ) + (O k u * star (O k v)) • (A₀ * Y * B₁ᴴ) +
          (O k v * star (O k u)) • (B₀ * Y * A₁ᴴ) + (O k v * star (O k v)) • (B₀ * Y * B₁ᴴ) := fun k => by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_star, Matrix.conjTranspose_conjTranspose,
          Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
        rw [mul_comm (star (O k u)) (O k u), mul_comm (star (O k u)) (O k v),
          mul_comm (star (O k v)) (O k u), mul_comm (star (O k v)) (O k v)]
        abel
      simp_rw [hT, Finset.sum_add_distrib, ← Finset.sum_smul]
      have hOuu : ∑ k : BusLabel B, O k u * star (O k u) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using congrFun (congrFun hOL u) u
      have hOvv : ∑ k : BusLabel B, O k v * star (O k v) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using congrFun (congrFun hOL v) v
      have hOuv : ∑ k : BusLabel B, O k u * star (O k v) = 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm, Ne.symm huv] using congrFun (congrFun hOL v) u
      have hOvu : ∑ k : BusLabel B, O k v * star (O k u) = 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm, huv] using congrFun (congrFun hOL u) v
      rw [hOuu, hOvv, hOuv, hOvu]; simp
    rw [← hChg]; exact h0
  -- Step 2: Solve `hRel2`, `hBlockU_R`, `hRel1` to factor `A₀, A₁, B₀, B₁` as scalar multiples of unitary `U₀`:
  obtain ⟨p₀, q₀, hA0pq⟩ : ∃ p q : Qubit, A₀ p q ≠ 0 := by
    by_contra h0; push_neg at h0; exact hA₀_ne (by ext p q; exact h0 p q)
  obtain ⟨r₀, s₀, hA1rs⟩ : ∃ r s : Qubit, A₁ r s ≠ 0 := by
    by_contra h0; push_neg at h0; exact hA₁_ne (by ext r s; exact h0 r s)
  have hE_rel : ∀ p q r s : Qubit, A₀ p q * star (A₁ r s) + B₀ p q * star (B₁ r s) = 0 := by
    intro p q r s
    have h1 := congrFun (congrFun (hRel2 (Matrix.of fun a b => if a = q ∧ b = s then (1 : ℂ) else 0)) p) r
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.zero_apply] at h1
    have hS : ∀ M N : QMat, (∑ x : Qubit, (∑ y : Qubit, M p y * (if y = q ∧ x = s then (1 : ℂ) else 0)) * star (N r x)) =
        M p q * star (N r s) := fun M N => by
      rw [Finset.sum_eq_single s]
      · congr 1
        rw [Finset.sum_eq_single q]
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact (hm (Finset.mem_univ q)).elim
      · intro x _ hx; rw [Finset.sum_eq_zero (fun y _ => by simp [hx]), zero_mul]
      · intro hm; exact (hm (Finset.mem_univ s)).elim
    rw [hS A₀ A₁, hS B₀ B₁] at h1; exact h1
  have hB0pq_ne : B₀ p₀ q₀ ≠ 0 := by
    intro h0; have h1 := hE_rel p₀ q₀ r₀ s₀; rw [h0, zero_mul, add_zero] at h1
    exact mul_ne_zero hA0pq (star_ne_zero.mpr hA1rs) h1
  have hB1rs_ne : B₁ r₀ s₀ ≠ 0 := by
    intro h0; have h1 := hE_rel p₀ q₀ r₀ s₀; rw [h0, star_zero, mul_zero, add_zero] at h1
    exact mul_ne_zero hA0pq (star_ne_zero.mpr hA1rs) h1
  let c : ℂ := B₀ p₀ q₀ / A₀ p₀ q₀
  have hc_ne : c ≠ 0 := div_ne_zero hB0pq_ne hA0pq
  have hB0_eq : B₀ = c • A₀ := by
    ext p q
    have h1 := hE_rel p q r₀ s₀
    have h2 := hE_rel p₀ q₀ r₀ s₀
    have hMul : (B₀ p q * A₀ p₀ q₀ - B₀ p₀ q₀ * A₀ p q) * star (B₁ r₀ s₀) = 0 := by
      linear_combination A₀ p₀ q₀ * h1 - A₀ p q * h2
    have hEq := sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_right (star_ne_zero.mpr hB1rs_ne))
    simp only [Matrix.smul_apply, smul_eq_mul, c]
    rw [div_mul_eq_mul_div, eq_div_iff hA0pq]; exact hEq
  have hB1_eq : B₁ = (-(1 / star c)) • A₁ := by
    ext r s
    have h1 := hE_rel p₀ q₀ r s
    have hB0_val : B₀ p₀ q₀ = c * A₀ p₀ q₀ := by simp [c, div_mul_cancel₀ _ hA0pq]
    rw [hB0_val] at h1
    have hMul : A₀ p₀ q₀ * (star (A₁ r s) + c * star (B₁ r s)) = 0 := by linear_combination h1
    have hS0 := (mul_eq_zero.mp hMul).resolve_left hA0pq
    have hConj := congrArg star hS0
    simp only [star_add, star_mul, star_star, star_zero] at hConj
    simp only [Matrix.smul_apply, smul_eq_mul, neg_mul, one_div]
    rw [← neg_eq_iff_add_eq_zero] at hConj
    have h2 : star c * B₁ r s = -A₁ r s := by linear_combination -hConj
    calc B₁ r s = (star c)⁻¹ * (star c * B₁ r s) := by rw [inv_mul_cancel_left₀ (star_ne_zero.mpr hc_ne)]
      _ = -((star c)⁻¹ * A₁ r s) := by rw [h2, mul_neg]
  have hc2_pos : 0 < 1 + Complex.normSq c := by linarith [Complex.normSq_nonneg c]
  have hA0_unit_sc : A₀ * A₀ᴴ = (((1 / (1 + Complex.normSq c) : ℝ) : ℂ)) • (1 : QMat) := by
    have h1 := hBlockU_R.1
    have h2 := hBlockU_R.2
    rw [hB0_eq, hB1_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.mul_smul] at h2
    have hSc : star (-(1 / star c)) = -(1 / c) := by simp
    rw [hSc] at h2
    have hA1sq : A₁ * A₁ᴴ = ((Complex.normSq c : ℝ) : ℂ) • (A₀ * A₀ᴴ) := by
      have hns : c * star c = ((Complex.normSq c : ℝ) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
      have h3 := congrArg (c • ·) h2
      dsimp only at h3
      simp only [smul_add, smul_neg, smul_smul, smul_zero, mul_one_div_cancel hc_ne, neg_smul, one_smul] at h3
      rw [hns] at h3
      exact (eq_of_sub_eq_zero (by rw [← h3, sub_eq_add_neg])).symm
    rw [hA1sq] at h1
    have h4 : ((1 + Complex.normSq c : ℝ) : ℂ) • (A₀ * A₀ᴴ) = 1 := by
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]; exact h1
    have hInv : (1 / (1 + Complex.normSq c)) * (1 + Complex.normSq c) = 1 := one_div_mul_cancel hc2_pos.ne'
    have h5 := congrArg ((((1 / (1 + Complex.normSq c) : ℝ) : ℂ)) • ·) h4
    dsimp only at h5
    rw [smul_smul, ← Complex.ofReal_mul, hInv, Complex.ofReal_one, one_smul] at h5
    exact h5
  have hA1_unit_sc : A₁ * A₁ᴴ = (((Complex.normSq c / (1 + Complex.normSq c) : ℝ) : ℂ)) • (1 : QMat) := by
    have h1 := hBlockU_R.1; rw [hA0_unit_sc] at h1
    have h2 : A₁ * A₁ᴴ = 1 - ((1 / (1 + Complex.normSq c) : ℝ) : ℂ) • (1 : QMat) := eq_sub_of_add_eq' h1
    rw [h2]
    have hEqR : (1 : ℝ) - 1 / (1 + Complex.normSq c) = Complex.normSq c / (1 + Complex.normSq c) := by
      field_simp [hc2_pos.ne']; ring
    rw [← hEqR, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  let r0 : ℝ := Real.sqrt (1 / (1 + Complex.normSq c))
  let r1 : ℝ := Real.sqrt (Complex.normSq c / (1 + Complex.normSq c))
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr (div_pos one_pos hc2_pos)
  have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr (div_pos (Complex.normSq_pos.mpr hc_ne) hc2_pos)
  have hr0_sq : r0 * r0 = 1 / (1 + Complex.normSq c) := Real.mul_self_sqrt (div_pos one_pos hc2_pos).le
  have hr1_sq : r1 * r1 = Complex.normSq c / (1 + Complex.normSq c) :=
    Real.mul_self_sqrt (div_pos (Complex.normSq_pos.mpr hc_ne) hc2_pos).le
  let U₀ : QMat := (((r0⁻¹ : ℝ) : ℂ)) • A₀
  let U₁ : QMat := (((r1⁻¹ : ℝ) : ℂ)) • A₁
  have hU0R : U₀ * U₀ᴴ = 1 := by
    simp only [U₀, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, hA0_unit_sc, ← Complex.ofReal_mul]
    have h1 : r0⁻¹ * (r0⁻¹ * (1 / (1 + Complex.normSq c))) = 1 := by rw [← hr0_sq]; field_simp [hr0_pos.ne']
    rw [h1, Complex.ofReal_one, one_smul]
  have hU0L : U₀ᴴ * U₀ = 1 := mul_eq_one_comm.mp hU0R
  have hU1R : U₁ * U₁ᴴ = 1 := by
    simp only [U₁, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, hA1_unit_sc, ← Complex.ofReal_mul]
    have h1 : r1⁻¹ * (r1⁻¹ * (Complex.normSq c / (1 + Complex.normSq c))) = 1 := by rw [← hr1_sq]; field_simp [hr1_pos.ne']
    rw [h1, Complex.ofReal_one, one_smul]
  have hA0_eq : A₀ = ((r0 : ℝ) : ℂ) • U₀ := by
    simp only [U₀, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr0_pos.ne', Complex.ofReal_one, one_smul]
  have hA1_eq : A₁ = ((r1 : ℝ) : ℂ) • U₁ := by
    simp only [U₁, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr1_pos.ne', Complex.ofReal_one, one_smul]
  have hU01_conj : ∀ X : QMat, U₀ᴴ * X * U₀ = U₁ᴴ * X * U₁ := by
    intro X
    have h1 := hRel1 X
    rw [hB0_eq, hB1_eq, hA0_eq, hA1_eq] at h1
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal] at h1
    have hCoeffEq : -(1 / (starRingEnd ℂ) c) * ((r1 : ℝ) : ℂ) * ((r1 : ℝ) : ℂ) =
        -(c * ((r0 : ℝ) : ℂ) * ((r0 : ℝ) : ℂ)) := by
      have hns : c * (starRingEnd ℂ) c = ((Complex.normSq c : ℝ) : ℂ) := Complex.mul_conj c
      have hr : ((r1 : ℝ) : ℂ) * ((r1 : ℝ) : ℂ) = ((Complex.normSq c : ℝ) : ℂ) * (((r0 : ℝ) : ℂ) * ((r0 : ℝ) : ℂ)) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hr1_sq, hr0_sq]; ring
      have hsc_ne : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero _).mpr hc_ne
      calc -(1 / (starRingEnd ℂ) c) * ((r1 : ℝ) : ℂ) * ((r1 : ℝ) : ℂ)
          = -((1 / (starRingEnd ℂ) c) * (((r1 : ℝ) : ℂ) * ((r1 : ℝ) : ℂ))) := by ring
        _ = -((1 / (starRingEnd ℂ) c) * ((c * (starRingEnd ℂ) c) * (((r0 : ℝ) : ℂ) * ((r0 : ℝ) : ℂ)))) := by rw [hr, ← hns]
        _ = -(((1 / (starRingEnd ℂ) c) * (starRingEnd ℂ) c) * (c * ((r0 : ℝ) : ℂ) * ((r0 : ℝ) : ℂ))) := by ring
        _ = -(c * ((r0 : ℝ) : ℂ) * ((r0 : ℝ) : ℂ)) := by rw [one_div_mul_cancel hsc_ne, one_mul]
    rw [hCoeffEq, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h1
    have hCoeffNe : c * ((r0 : ℝ) : ℂ) * ((r0 : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc_ne (by exact_mod_cast hr0_pos.ne')) (by exact_mod_cast hr0_pos.ne')
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hCoeffNe)
  let e_mat : QMat := U₁ * U₀ᴴ
  have he_comm : ∀ X : QMat, e_mat * X = X * e_mat := fun X => by
    have h1 := hU01_conj X
    calc e_mat * X = U₁ * (U₀ᴴ * X * U₀) * U₀ᴴ := by simp [e_mat, Matrix.mul_assoc, hU0R]
      _ = U₁ * (U₁ᴴ * X * U₁) * U₀ᴴ := by rw [h1]
      _ = (U₁ * U₁ᴴ) * X * (U₁ * U₀ᴴ) := by simp [Matrix.mul_assoc]
      _ = X * e_mat := by rw [hU1R, Matrix.one_mul]
  let e : ℂ := e_mat 0 0
  have he_sc : e_mat = e • (1 : QMat) := by
    have h01 := congrFun (congrFun (he_comm (Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0)) 0) 1
    have h11 := congrFun (congrFun (he_comm (Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0)) 1) 1
    have h00 := congrFun (congrFun (he_comm (Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0)) 0) 0
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two] at h01 h11 h00
    simp at h01 h11 h00
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, h01, h11, h00]
  have hU1_eq : U₁ = e • U₀ := by
    calc U₁ = (U₁ * U₀ᴴ) * U₀ := by rw [Matrix.mul_assoc, hU0L, Matrix.mul_one]
      _ = e • U₀ := by change e_mat * U₀ = _; rw [he_sc, Matrix.smul_mul, Matrix.one_mul]
  have he_ne : e ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hU1_eq
    rw [hU1_eq, Matrix.zero_mul] at hU1R; exact zero_ne_one (congrFun (congrFun hU1R 0) 0)
  let v00 : ℂ := ((r0 : ℝ) : ℂ)
  let v01 : ℂ := ((r1 : ℝ) : ℂ) * e
  let v10 : ℂ := c * ((r0 : ℝ) : ℂ)
  let v11 : ℂ := -(1 / star c) * ((r1 : ℝ) : ℂ) * e
  have hA0_v : A₀ = v00 • U₀ := hA0_eq
  have hA1_v : A₁ = v01 • U₀ := by rw [hA1_eq, hU1_eq, smul_smul]
  have hB0_v : B₀ = v10 • U₀ := by rw [hB0_eq, hA0_eq, smul_smul]
  have hB1_v : B₁ = v11 • U₀ := by rw [hB1_eq, hA1_eq, hU1_eq, smul_smul, smul_smul]
  have hv_prod_ne : v00 * star v01 ≠ 0 := by
    dsimp only [v00, v01]
    exact mul_ne_zero (by exact_mod_cast hr0_pos.ne') (star_ne_zero.mpr (mul_ne_zero (by exact_mod_cast hr1_pos.ne') he_ne))
  have hv_opp : v10 * star v11 = -(v00 * star v01) := by
    simp only [v00, v01, v10, v11, star_mul, star_neg, star_div₀, star_one,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    calc c * ((r0 : ℝ) : ℂ) * ((starRingEnd ℂ) e * (((r1 : ℝ) : ℂ) * -(1 / c)))
        = -((c * (1 / c)) * (((r0 : ℝ) : ℂ) * ((starRingEnd ℂ) e * ((r1 : ℝ) : ℂ)))) := by ring
      _ = -(((r0 : ℝ) : ℂ) * ((starRingEnd ℂ) e * ((r1 : ℝ) : ℂ))) := by rw [mul_one_div_cancel hc_ne, one_mul]
  -- Step 3: Set `V := (localLiftA g₀)ᴴ * localLiftB h * localLiftA g₀ ∈ ctx.G` and `Q := W₀ᴴ * W₁`!
  have hInact_a0 : ∀ b : BusLabel B, H b a₀ = 0 := fun b => by
    by_contra h0; rcases hSE b a₀ h0 with ⟨_, h1⟩ | ⟨_, h1⟩
    · exact ha₀v h1
    · exact ha₀u h1
  let X₀₁ : BusMat B := fun i j => if i = a₀ then star (O j c₁) else 0
  have hOa0 : O a₀ c₁ = 0 := by
    simp only [O, singleEdgeBasisO]
    by_cases hcu : c₁ = u
    · subst hcu; simp [hw₀_supp a₀ ha₀u ha₀v]
    · by_cases hcv : c₁ = v
      · subst hcv; simp [hcu, ha₀u, ha₀v]
      · simp [hcu, hcv, hc₁a₀.symm]
  have hX₀₁_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X₀₁ := by
    rw [hKern]
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = a₀
      · subst i; simp [X₀₁, hOa0]
      · simp [X₀₁, hi]
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X₀₁]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_eq_single a₀]
      · simp [hInact_a0 i]
      · intro k _ hk; simp [hk]
      · intro hm; exact (hm (Finset.mem_univ a₀)).elim
  let V : Gate B := (localLiftA g₀)ᴴ * localLiftB h * localLiftA g₀
  have hV_mem : V ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ hg₀H _ hh) _ hg₀
  have hV_ann2 : (compressedEffect ctx.ω.matrix V a₀ * X₀₁).trace = 0 :=
    (ctx.hAnn V hV_mem X₀₁ hX₀₁_ker).2 a₀
  have hhg₀_a0 : ∀ (a₁ b₁ a₂ b₂ : Qubit) (s : BusLabel B),
      (localLiftB h * localLiftA g₀) ((a₁, b₁), s) ((a₂, b₂), a₀) =
      W₀ a₁ a₂ * (O s u * A₀ b₁ b₂ + O s v * B₀ b₁ b₂) := fun a₁ b₁ a₂ b₂ s => by
    simp only [Matrix.mul_apply, HeadlineShadowGQFTExclusion.localLiftB_apply,
      HeadlineShadowGQFTExclusion.localLiftA_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single b₂]
      · simp only [↓reduceIte, one_mul, hg₀_col]
        have h1 : (∑ k : BusLabel B, h (b₁, s) (b₂, k) * (w₀ k * W₀ a₁ a₂)) =
            W₀ a₁ a₂ * (h * ((1 : QMat) ⊗ₖ O)) (b₁, s) (b₂, u) := by
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B), Finset.mul_sum]
          rw [Finset.sum_eq_single b₂]
          · simp only [↓reduceIte, one_mul, O, singleEdgeBasisO]
            refine Finset.sum_congr rfl fun k _ => by ring
          · intro x _ hx; exact Finset.sum_eq_zero fun k _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ b₂)).elim
        have h2 : (h * ((1 : QMat) ⊗ₖ O)) (b₁, s) (b₂, u) = (((1 : QMat) ⊗ₖ O) * H_O) (b₁, s) (b₂, u) := by
          have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
          have hE : h * ((1 : QMat) ⊗ₖ O) = ((1 : QMat) ⊗ₖ O) * H_O := by
            simp [H_O, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : QMat) ⊗ₖ O) ((1 : QMat) ⊗ₖ Oᴴ), hOR']
          rw [hE]
        rw [h1, h2]; congr 1
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_eq_single b₁]
        · simp only [↓reduceIte, one_mul]
          rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
          · rw [Finset.sum_pair huv]
          · intro r _ hr
            have hru : r ≠ u := fun h0 => hr (by simp [h0])
            have hrv : r ≠ v := fun h0 => hr (by simp [h0])
            dsimp only [H_O, O]; simp [hPresUV b₁ b₂ r u (Or.inr ⟨Or.inl rfl, hru, hrv⟩)]
        · intro x _ hx; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ b₁)).elim
      · intro y _ hy; refine Finset.sum_eq_zero fun k _ => by simp [hy]
      · intro hm; exact (hm (Finset.mem_univ b₂)).elim
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
    · intro hm; exact (hm (Finset.mem_univ a₁)).elim
  have hhg₀_c1 : ∀ (a₁ b₁ a₂ b₂ : Qubit) (s : BusLabel B),
      (∑ l : BusLabel B, (localLiftB h * localLiftA g₀) ((a₁, b₁), s) ((a₂, b₂), l) * O l c₁) =
      W₁ a₁ a₂ * (O s u * A₁ b₁ b₂ + O s v * B₁ b₁ b₂) := fun a₁ b₁ a₂ b₂ s => by
    have h1 : (∑ l : BusLabel B, (localLiftB h * localLiftA g₀) ((a₁, b₁), s) ((a₂, b₂), l) * O l c₁) =
        ∑ k : BusLabel B, h (b₁, s) (b₂, k) * (g₀ * ((1 : QMat) ⊗ₖ O)) (a₁, k) (a₂, c₁) := by
      have hT : ∀ l : BusLabel B, (localLiftB h * localLiftA g₀) ((a₁, b₁), s) ((a₂, b₂), l) * O l c₁ =
          ∑ k : BusLabel B, h (b₁, s) (b₂, k) * (g₀ (a₁, k) (a₂, l) * O l c₁) := fun l => by
        simp only [Matrix.mul_apply, HeadlineShadowGQFTExclusion.localLiftB_apply,
          HeadlineShadowGQFTExclusion.localLiftA_apply,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₂]
          · simp only [↓reduceIte, one_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          · intro y _ hy; exact Finset.sum_eq_zero (fun k _ => by simp [hy])
          · intro hm; exact (hm (Finset.mem_univ b₂)).elim
        · intro x _ hx; exact Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx])
        · intro hm; exact (hm (Finset.mem_univ a₁)).elim
      simp_rw [hT]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]; congr 1
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single a₂]
      · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun l _ => by simp [hx]
      · intro hm; exact (hm (Finset.mem_univ a₂)).elim
    rw [h1]; dsimp only [O]; simp_rw [hg₀_c1]
    have h2 : (∑ k : BusLabel B, h (b₁, s) (b₂, k) * (O k v * W₁ a₁ a₂)) =
        W₁ a₁ a₂ * (h * ((1 : QMat) ⊗ₖ O)) (b₁, s) (b₂, v) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B), Finset.mul_sum]
      rw [Finset.sum_eq_single b₂]
      · simp only [↓reduceIte, one_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      · intro x _ hx; exact Finset.sum_eq_zero fun k _ => by simp [hx]
      · intro hm; exact (hm (Finset.mem_univ b₂)).elim
    have h3 : (h * ((1 : QMat) ⊗ₖ O)) (b₁, s) (b₂, v) = (((1 : QMat) ⊗ₖ O) * H_O) (b₁, s) (b₂, v) := by
      have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
      have hE : h * ((1 : QMat) ⊗ₖ O) = ((1 : QMat) ⊗ₖ O) * H_O := by
        simp [H_O, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : QMat) ⊗ₖ O) ((1 : QMat) ⊗ₖ Oᴴ), hOR']
      rw [hE]
    rw [h2, h3]; congr 1
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    rw [Finset.sum_eq_single b₁]
    · simp only [↓reduceIte, one_mul]
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
      · rw [Finset.sum_pair huv]
      · intro r _ hr
        have hru : r ≠ u := fun h0 => hr (by simp [h0])
        have hrv : r ≠ v := fun h0 => hr (by simp [h0])
        dsimp only [H_O, O]; simp [hPresUV b₁ b₂ r v (Or.inr ⟨Or.inr rfl, hru, hrv⟩)]
    · intro x _ hx; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hx]
    · intro hm; exact (hm (Finset.mem_univ b₁)).elim
  have hg₀U := localLiftA_unitary_pair ctx g₀ hg₀
  have hg₀H_u : ∀ (a₁ x : Qubit) (r : BusLabel B),
      ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s u = if r = a₀ then W₀ᴴ a₁ x else 0 := by
    intro a₁ x r
    have h1 : ∑ z : Qubit, (∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * g₀ (y, s) (z, a₀)) * star (W₀ x z) =
        ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s u := by
      have hLHS : ∑ z : Qubit, (∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * g₀ (y, s) (z, a₀)) * star (W₀ x z) =
          ∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * O s u * (∑ z : Qubit, W₀ y z * star (W₀ x z)) := by
        simp_rw [hg₀_col, Finset.sum_mul]
        trans ∑ y : Qubit, ∑ s : BusLabel B, ∑ z : Qubit, star (g₀ (y, s) (a₁, r)) * (w₀ s * W₀ y z) * star (W₀ x z)
        · trans ∑ y : Qubit, ∑ z : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * (w₀ s * W₀ y z) * star (W₀ x z)
          · rw [Finset.sum_comm]
          · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by simp [O, singleEdgeBasisO]; ring
      rw [hLHS, Finset.sum_eq_single x]
      · have hW1 : ∑ z : Qubit, W₀ x z * star (W₀ x z) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hW₀R x) x
        simp_rw [hW1, mul_one]
      · intro y _ hy
        have hW0 : ∑ z : Qubit, W₀ y z * star (W₀ x z) = 0 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hy] using congrFun (congrFun hW₀R y) x
        simp_rw [hW0, mul_zero, Finset.sum_const_zero]
      · intro hm; exact (hm (Finset.mem_univ x)).elim
    have h2 : ∑ z : Qubit, (∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * g₀ (y, s) (z, a₀)) * star (W₀ x z) =
        if r = a₀ then W₀ᴴ a₁ x else 0 := by
      have hG : ∀ z : Qubit, ∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * g₀ (y, s) (z, a₀) =
          if a₁ = z ∧ r = a₀ then 1 else 0 := fun z => by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] using congrFun (congrFun hg₀U.1 (a₁, r)) (z, a₀)
      simp_rw [hG]; rw [Finset.sum_eq_single a₁]
      · by_cases hr : r = a₀ <;> simp [hr, Matrix.conjTranspose_apply]
      · intro z _ hz; simp [Ne.symm hz]
      · intro hm; exact (hm (Finset.mem_univ a₁)).elim
    exact h1.symm.trans h2
  have hg₀H_v : ∀ (a₁ x : Qubit) (r : BusLabel B),
      ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s v = O r c₁ * W₁ᴴ a₁ x := by
    intro a₁ x r
    have h1 : ∑ z : Qubit, (∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) *
        (g₀ * ((1 : QMat) ⊗ₖ O)) (y, s) (z, c₁)) * star (W₁ x z) =
        ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s v := by
      have hLHS : ∑ z : Qubit, (∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) *
          (g₀ * ((1 : QMat) ⊗ₖ O)) (y, s) (z, c₁)) * star (W₁ x z) =
          ∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * O s v * (∑ z : Qubit, W₁ y z * star (W₁ x z)) := by
        dsimp only [O]; simp_rw [hg₀_c1, Finset.sum_mul]
        trans ∑ y : Qubit, ∑ s : BusLabel B, ∑ z : Qubit, star (g₀ (y, s) (a₁, r)) * (O s v * W₁ y z) * star (W₁ x z)
        · trans ∑ y : Qubit, ∑ z : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * (O s v * W₁ y z) * star (W₁ x z)
          · rw [Finset.sum_comm]
          · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      rw [hLHS, Finset.sum_eq_single x]
      · have hW1 : ∑ z : Qubit, W₁ x z * star (W₁ x z) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hW₁R x) x
        simp_rw [hW1, mul_one]
      · intro y _ hy
        have hW0 : ∑ z : Qubit, W₁ y z * star (W₁ x z) = 0 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hy] using congrFun (congrFun hW₁R y) x
        simp_rw [hW0, mul_zero, Finset.sum_const_zero]
      · intro hm; exact (hm (Finset.mem_univ x)).elim
    have h2 : ∑ z : Qubit, (∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) *
        (g₀ * ((1 : QMat) ⊗ₖ O)) (y, s) (z, c₁)) * star (W₁ x z) = O r c₁ * W₁ᴴ a₁ x := by
      have hG : ∀ z : Qubit, ∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) *
          (g₀ * ((1 : QMat) ⊗ₖ O)) (y, s) (z, c₁) = (if a₁ = z then 1 else 0) * O r c₁ := fun z => by
        have hProd : g₀ᴴ * (g₀ * ((1 : QMat) ⊗ₖ O)) = (1 : QMat) ⊗ₖ O := by
          rw [← Matrix.mul_assoc, hg₀U.1, Matrix.one_mul]
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] using congrFun (congrFun hProd (a₁, r)) (z, c₁)
      simp_rw [hG]; rw [Finset.sum_eq_single a₁]
      · simp [Matrix.conjTranspose_apply]
      · intro z _ hz; simp [Ne.symm hz]
      · intro hm; exact (hm (Finset.mem_univ a₁)).elim
    exact h1.symm.trans h2
  let Q : QMat := W₀ᴴ * W₁
  have hQU : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := by
    constructor
    · calc Qᴴ * Q = W₁ᴴ * (W₀ * W₀ᴴ) * W₁ := by simp [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hW₀R, Matrix.mul_one, hW₁L]
    · calc Q * Qᴴ = W₀ᴴ * (W₁ * W₁ᴴ) * W₀ := by simp [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hW₁R, Matrix.mul_one, hW₀L]
  have hV_a0 : ∀ (a₁ b₁ a₂ b₂ : Qubit) (r : BusLabel B),
      V ((a₁, b₁), r) ((a₂, b₂), a₀) =
      (if r = a₀ then (1 : QMat) a₁ a₂ * A₀ b₁ b₂ else 0) + O r c₁ * Qᴴ a₁ a₂ * B₀ b₁ b₂ := fun a₁ b₁ a₂ b₂ r => by
    have hV_eq : V = (localLiftA g₀)ᴴ * (localLiftB h * localLiftA g₀) := by simp [V, Matrix.mul_assoc]
    rw [hV_eq]
    let M : Gate B := localLiftB h * localLiftA g₀
    change ((localLiftA g₀)ᴴ * M) ((a₁, b₁), r) ((a₂, b₂), a₀) = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    trans ∑ x : Qubit, ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * M ((x, b₁), s) ((a₂, b₂), a₀)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp only [↓reduceIte, one_mul]
      · intro y _ hy; refine Finset.sum_eq_zero fun s _ => by simp [hy]
      · intro hm; exact (hm (Finset.mem_univ b₁)).elim
    · dsimp only [M]; simp_rw [hhg₀_a0]
      have hSplit : ∀ x : Qubit,
          (∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * (W₀ x a₂ * (O s u * A₀ b₁ b₂ + O s v * B₀ b₁ b₂))) =
          (∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s u) * W₀ x a₂ * A₀ b₁ b₂ +
          (∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s v) * W₀ x a₂ * B₀ b₁ b₂ := fun x => by
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [hSplit, hg₀H_u, hg₀H_v, Finset.sum_add_distrib]
      congr 1
      · by_cases hr : r = a₀
        · subst hr; simp only [↓reduceIte, ← Finset.sum_mul]; congr 1
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hW₀L a₁) a₂
        · simp [hr]
      · rw [← Finset.sum_mul]; congr 1
        have hQH : star (Q a₂ a₁) = (W₁ᴴ * W₀) a₁ a₂ := by
          have h1 := congrFun (congrFun (by simp [Q, Matrix.conjTranspose_mul] : Qᴴ = W₁ᴴ * W₀) a₁) a₂
          simpa [Matrix.conjTranspose_apply] using h1
        rw [hQH]; simp only [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
  have hV_c1 : ∀ (a₁ b₁ a₂ b₂ : Qubit) (r : BusLabel B),
      (∑ l : BusLabel B, V ((a₁, b₁), r) ((a₂, b₂), l) * O l c₁) =
      (if r = a₀ then Q a₁ a₂ * A₁ b₁ b₂ else 0) + O r c₁ * (1 : QMat) a₁ a₂ * B₁ b₁ b₂ := fun a₁ b₁ a₂ b₂ r => by
    have hV_eq : V = (localLiftA g₀)ᴴ * (localLiftB h * localLiftA g₀) := by simp [V, Matrix.mul_assoc]
    have h1 : (∑ l : BusLabel B, V ((a₁, b₁), r) ((a₂, b₂), l) * O l c₁) =
        ∑ x : Qubit, ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) *
          (∑ l : BusLabel B, (localLiftB h * localLiftA g₀) ((x, b₁), s) ((a₂, b₂), l) * O l c₁) := by
      have hT : ∀ l : BusLabel B, V ((a₁, b₁), r) ((a₂, b₂), l) * O l c₁ =
          ∑ x : Qubit, ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) *
            ((localLiftB h * localLiftA g₀) ((x, b₁), s) ((a₂, b₂), l) * O l c₁) := fun l => by
        rw [hV_eq]
        let M : Gate B := localLiftB h * localLiftA g₀
        change ((localLiftA g₀)ᴴ * M) ((a₁, b₁), r) ((a₂, b₂), l) * O l c₁ =
          ∑ x : Qubit, ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * (M ((x, b₁), s) ((a₂, b₂), l) * O l c₁)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single b₁]
        · simp only [↓reduceIte, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
        · intro y _ hy; exact Finset.sum_eq_zero (fun s _ => by simp [hy])
        · intro hm; exact (hm (Finset.mem_univ b₁)).elim
      simp_rw [hT]
      trans ∑ x : Qubit, ∑ l : BusLabel B, ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) *
          ((localLiftB h * localLiftA g₀) ((x, b₁), s) ((a₂, b₂), l) * O l c₁)
      · rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
    rw [h1]; simp_rw [hhg₀_c1]
    have hSplit : ∀ x : Qubit,
        (∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * (W₁ x a₂ * (O s u * A₁ b₁ b₂ + O s v * B₁ b₁ b₂))) =
        (∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s u) * W₁ x a₂ * A₁ b₁ b₂ +
        (∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s v) * W₁ x a₂ * B₁ b₁ b₂ := fun x => by
      simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hSplit, hg₀H_u, hg₀H_v, Finset.sum_add_distrib]
    congr 1
    · by_cases hr : r = a₀
      · subst hr; simp only [↓reduceIte, ← Finset.sum_mul]; congr 1
      · simp [hr]
    · rw [← Finset.sum_mul]; congr 1
      have hW1 : ∑ x : Qubit, W₁ᴴ a₁ x * W₁ x a₂ = (1 : QMat) a₁ a₂ := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hW₁L a₁) a₂
      rw [← hW1, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  have hOc1_norm : ∑ r : BusLabel B, O r c₁ * star (O r c₁) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using congrFun (congrFun hOL c₁) c₁
  -- Step 4 (CLOCKED UPGRADE!): Prove `Qᴴ * X = X * Qᴴ` for EVERY `X : QMat` via `V * D^s` and `HasClockedFullSliceA`!
  have hCommFromOmega : ∀ Ω : Matter,
      ((1 : QMat) ⊗ₖ A₀) * Ω * (Qᴴ ⊗ₖ A₁ᴴ) + (Qᴴ ⊗ₖ B₀) * Ω * ((1 : QMat) ⊗ₖ B₁ᴴ) = 0 →
      (Qᴴ ⊗ₖ (1 : QMat)) * Ω = Ω * (Qᴴ ⊗ₖ (1 : QMat)) := by
    intro Ω hΩ0
    rw [hA0_v, hA1_v, hB0_v, hB1_v] at hΩ0
    have hEq1 : (v00 * star v01) • (((1 : QMat) ⊗ₖ U₀) *
        (Ω * (Qᴴ ⊗ₖ (1 : QMat)) - (Qᴴ ⊗ₖ (1 : QMat)) * Ω) * ((1 : QMat) ⊗ₖ U₀ᴴ)) = 0 := by
      have hT1 : ((1 : QMat) ⊗ₖ (v00 • U₀)) * Ω * (Qᴴ ⊗ₖ (v01 • U₀)ᴴ) =
          (v00 * star v01) • (((1 : QMat) ⊗ₖ U₀) * (Ω * (Qᴴ ⊗ₖ (1 : QMat))) * ((1 : QMat) ⊗ₖ U₀ᴴ)) := by
        have hK1 : (1 : QMat) ⊗ₖ (v00 • U₀) = v00 • ((1 : QMat) ⊗ₖ U₀) := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply]; ring
        have hK2 : Qᴴ ⊗ₖ (v01 • U₀)ᴴ = star v01 • ((Qᴴ ⊗ₖ (1 : QMat)) * ((1 : QMat) ⊗ₖ U₀ᴴ)) := by
          rw [Matrix.conjTranspose_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply]; ring
        rw [hK1, hK2, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (star v01)]
        simp [Matrix.mul_assoc]
      have hT2 : (Qᴴ ⊗ₖ (v10 • U₀)) * Ω * ((1 : QMat) ⊗ₖ (v11 • U₀)ᴴ) =
          (v10 * star v11) • (((1 : QMat) ⊗ₖ U₀) * ((Qᴴ ⊗ₖ (1 : QMat)) * Ω) * ((1 : QMat) ⊗ₖ U₀ᴴ)) := by
        have hK1 : Qᴴ ⊗ₖ (v10 • U₀) = v10 • (((1 : QMat) ⊗ₖ U₀) * (Qᴴ ⊗ₖ (1 : QMat))) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply]; ring
        have hK2 : (1 : QMat) ⊗ₖ (v11 • U₀)ᴴ = star v11 • ((1 : QMat) ⊗ₖ U₀ᴴ) := by
          rw [Matrix.conjTranspose_smul]; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply]; ring
        rw [hK1, hK2, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (star v11)]
        simp [Matrix.mul_assoc]
      rw [hT1, hT2, hv_opp, neg_smul] at hΩ0
      rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub]
      simpa [sub_eq_add_neg] using hΩ0
    have hMat0 := (smul_eq_zero.mp hEq1).resolve_left hv_prod_ne
    have hConj := congrArg (fun M => ((1 : QMat) ⊗ₖ U₀ᴴ) * M * ((1 : QMat) ⊗ₖ U₀)) hMat0
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hConj
    have hUL : ((1 : QMat) ⊗ₖ U₀ᴴ) * ((1 : QMat) ⊗ₖ U₀) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hU0L, Matrix.one_kronecker_one]
    have hCancel : ((1 : QMat) ⊗ₖ U₀ᴴ) * (((1 : QMat) ⊗ₖ U₀) *
        (Ω * (Qᴴ ⊗ₖ (1 : QMat)) - (Qᴴ ⊗ₖ (1 : QMat)) * Ω) * ((1 : QMat) ⊗ₖ U₀ᴴ)) *
        ((1 : QMat) ⊗ₖ U₀) = Ω * (Qᴴ ⊗ₖ (1 : QMat)) - (Qᴴ ⊗ₖ (1 : QMat)) * Ω := by
      calc _ = (((1 : QMat) ⊗ₖ U₀ᴴ) * ((1 : QMat) ⊗ₖ U₀)) *
              (Ω * (Qᴴ ⊗ₖ (1 : QMat)) - (Qᴴ ⊗ₖ (1 : QMat)) * Ω) *
              (((1 : QMat) ⊗ₖ U₀ᴴ) * ((1 : QMat) ⊗ₖ U₀)) := by simp [Matrix.mul_assoc]
        _ = _ := by rw [hUL, Matrix.one_mul, Matrix.mul_one]
    rw [hCancel] at hConj; exact (sub_eq_zero.mp hConj).symm
  have hSliceComm : ∀ (U₁ U₂ V₁ V₂ : QMat), V₁ᴴ * V₁ = 1 → V₂ᴴ * V₂ = 1 →
      (Qᴴ ⊗ₖ (1 : QMat)) * ((U₁ ⊗ₖ V₁) * ctx.ω.matrix * (U₂ ⊗ₖ V₂)ᴴ) =
      ((U₁ ⊗ₖ V₁) * ctx.ω.matrix * (U₂ ⊗ₖ V₂)ᴴ) * (Qᴴ ⊗ₖ (1 : QMat)) →
      ∀ b₁ b₂ : Qubit, Qᴴ * (U₁ * siteASlice ctx.ω.matrix b₁ b₂ * U₂ᴴ) -
        (U₁ * siteASlice ctx.ω.matrix b₁ b₂ * U₂ᴴ) * Qᴴ = 0 := by
    intro U₁ U₂ V₁ V₂ hV₁L hV₂L hC b₁ b₂
    have hC' : ((1 : QMat) ⊗ₖ V₁ᴴ) * ((Qᴴ ⊗ₖ (1 : QMat)) * ((U₁ ⊗ₖ V₁) * ctx.ω.matrix * (U₂ ⊗ₖ V₂)ᴴ)) * ((1 : QMat) ⊗ₖ V₂) =
        ((1 : QMat) ⊗ₖ V₁ᴴ) * (((U₁ ⊗ₖ V₁) * ctx.ω.matrix * (U₂ ⊗ₖ V₂)ᴴ) * (Qᴴ ⊗ₖ (1 : QMat))) * ((1 : QMat) ⊗ₖ V₂) := by
      rw [hC]
    have hL : ((1 : QMat) ⊗ₖ V₁ᴴ) * ((Qᴴ ⊗ₖ (1 : QMat)) * ((U₁ ⊗ₖ V₁) * ctx.ω.matrix * (U₂ ⊗ₖ V₂)ᴴ)) * ((1 : QMat) ⊗ₖ V₂) =
        ((Qᴴ * U₁) ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (U₂ᴴ ⊗ₖ (1 : QMat)) := by
      rw [Matrix.conjTranspose_kronecker]
      calc _ = (((1 : QMat) ⊗ₖ V₁ᴴ) * (Qᴴ ⊗ₖ (1 : QMat)) * (U₁ ⊗ₖ V₁)) * ctx.ω.matrix *
            ((U₂ᴴ ⊗ₖ V₂ᴴ) * ((1 : QMat) ⊗ₖ V₂)) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          simp [hV₁L, hV₂L]
    have hR : ((1 : QMat) ⊗ₖ V₁ᴴ) * (((U₁ ⊗ₖ V₁) * ctx.ω.matrix * (U₂ ⊗ₖ V₂)ᴴ) * (Qᴴ ⊗ₖ (1 : QMat))) * ((1 : QMat) ⊗ₖ V₂) =
        (U₁ ⊗ₖ (1 : QMat)) * ctx.ω.matrix * ((U₂ᴴ * Qᴴ) ⊗ₖ (1 : QMat)) := by
      rw [Matrix.conjTranspose_kronecker]
      calc _ = (((1 : QMat) ⊗ₖ V₁ᴴ) * (U₁ ⊗ₖ V₁)) * ctx.ω.matrix *
            ((U₂ᴴ ⊗ₖ V₂ᴴ) * (Qᴴ ⊗ₖ (1 : QMat)) * ((1 : QMat) ⊗ₖ V₂)) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          simp [hV₁L, hV₂L]
    rw [hL, hR] at hC'
    apply sub_eq_zero.mpr; ext a₁ a₂
    have hE := congrFun (congrFun hC' (a₁, b₁)) (a₂, b₂)
    have hLHS : (((Qᴴ * U₁) ⊗ₖ (1 : QMat)) * ctx.ω.matrix * (U₂ᴴ ⊗ₖ (1 : QMat))) (a₁, b₁) (a₂, b₂) =
        (Qᴴ * (U₁ * siteASlice ctx.ω.matrix b₁ b₂ * U₂ᴴ)) a₁ a₂ := by
      have hAssoc : Qᴴ * (U₁ * siteASlice ctx.ω.matrix b₁ b₂ * U₂ᴴ) =
          (Qᴴ * U₁) * siteASlice ctx.ω.matrix b₁ b₂ * U₂ᴴ := by simp only [Matrix.mul_assoc]
      rw [hAssoc]
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, siteASlice,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rw [Finset.sum_comm, Finset.sum_eq_single b₂]
      · refine Finset.sum_congr rfl fun x _ => ?_
        simp only [↓reduceIte, mul_one]; congr 1
        rw [Finset.sum_comm, Finset.sum_eq_single b₁]
        · simp
        · intro y _ hy; refine Finset.sum_eq_zero fun z _ => by simp [Ne.symm hy]
        · intro hm; exact (hm (Finset.mem_univ b₁)).elim
      · intro y _ hy; refine Finset.sum_eq_zero fun x _ => by simp [hy]
      · intro hm; exact (hm (Finset.mem_univ b₂)).elim
    have hRHS : ((U₁ ⊗ₖ (1 : QMat)) * ctx.ω.matrix * ((U₂ᴴ * Qᴴ) ⊗ₖ (1 : QMat))) (a₁, b₁) (a₂, b₂) =
        ((U₁ * siteASlice ctx.ω.matrix b₁ b₂ * U₂ᴴ) * Qᴴ) a₁ a₂ := by
      have hAssoc : (U₁ * siteASlice ctx.ω.matrix b₁ b₂ * U₂ᴴ) * Qᴴ =
          U₁ * siteASlice ctx.ω.matrix b₁ b₂ * (U₂ᴴ * Qᴴ) := by simp only [Matrix.mul_assoc]
      rw [hAssoc]
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, siteASlice,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      rw [Finset.sum_comm, Finset.sum_eq_single b₂]
      · refine Finset.sum_congr rfl fun x _ => ?_
        simp only [↓reduceIte, mul_one]; congr 1
        rw [Finset.sum_comm, Finset.sum_eq_single b₁]
        · simp
        · intro y _ hy; refine Finset.sum_eq_zero fun z _ => by simp [Ne.symm hy]
        · intro hm; exact (hm (Finset.mem_univ b₁)).elim
      · intro y _ hy; refine Finset.sum_eq_zero fun x _ => by simp [hy]
      · intro hm; exact (hm (Finset.mem_univ b₂)).elim
    rwa [hLHS, hRHS] at hE
  let commQ : QMat →ₗ[ℂ] QMat :=
    { toFun := fun M => Qᴴ * M - M * Qᴴ
      map_add' := fun M₁ M₂ => by simp [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c M => by simp [smul_sub] }
  have hQH_comm_all : ∀ X : QMat, Qᴴ * X = X * Qᴴ := by
    -- Helper: if `X₀₁` is order-pure `(a₀.1, d)`, we get `commQ X = 0` for all `X ∈ clockedSliceSpanA ctx a₀.1 d = ⊤`!
    have hFromPure : ∀ d : Qubit, (∀ j : BusLabel B, O j c₁ ≠ 0 → j.1 = d) → ∀ X : QMat, Qᴴ * X = X * Qᴴ := by
      intro d hOrd X
      have hX₀₁_pure : ∀ i j : BusLabel B, X₀₁ i j ≠ 0 → i.1 = a₀.1 ∧ j.1 = d := fun i j hij => by
        by_cases hi : i = a₀
        · subst hi; exact ⟨rfl, hOrd j (fun h0 => hij (by simp [X₀₁, h0]))⟩
        · exact (hij (by simp [X₀₁, hi])).elim
      have hV_ptr : ∀ Ω : Matter,
          partialTraceRight (V * (Ω ⊗ₖ X₀₁) * Vᴴ) =
          ((1 : QMat) ⊗ₖ A₀) * Ω * (Qᴴ ⊗ₖ A₁ᴴ) + (Qᴴ ⊗ₖ B₀) * Ω * ((1 : QMat) ⊗ₖ B₁ᴴ) := by
        intro Ω; ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
        simp only [partialTraceRight, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap_apply, X₀₁,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        have hIn : ∀ (r : BusLabel B) (y₁ y₂ : Qubit) (l : BusLabel B),
            (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ m : BusLabel B,
              V ((p₁, q₁), r) ((x₁, x₂), m) * (Ω (x₁, x₂) (y₁, y₂) * (if m = a₀ then star (O l c₁) else 0))) =
            (∑ x₁ : Qubit, ∑ x₂ : Qubit, V ((p₁, q₁), r) ((x₁, x₂), a₀) * Ω (x₁, x₂) (y₁, y₂)) * star (O l c₁) := by
          intro r y₁ y₂ l
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single a₀]
          · simp [mul_assoc]
          · intro m _ hm; simp [hm]
          · intro hm; exact (hm (Finset.mem_univ a₀)).elim
        simp_rw [hIn]
        have hRow : ∀ r : BusLabel B,
            (∑ y₁ : Qubit, ∑ y₂ : Qubit, ∑ l : BusLabel B,
              (∑ x₁ : Qubit, ∑ x₂ : Qubit, V ((p₁, q₁), r) ((x₁, x₂), a₀) * Ω (x₁, x₂) (y₁, y₂)) *
                star (O l c₁) * star (V ((p₂, q₂), r) ((y₁, y₂), l))) =
            (if r = a₀ then (((1 : QMat) ⊗ₖ A₀) * Ω * (Qᴴ ⊗ₖ A₁ᴴ)) (p₁, q₁) (p₂, q₂) else 0) +
            (O r c₁ * star (O r c₁)) * ((Qᴴ ⊗ₖ B₀) * Ω * ((1 : QMat) ⊗ₖ B₁ᴴ)) (p₁, q₁) (p₂, q₂) := by
          intro r
          trans ∑ y₁ : Qubit, ∑ y₂ : Qubit,
              (∑ x₁ : Qubit, ∑ x₂ : Qubit, V ((p₁, q₁), r) ((x₁, x₂), a₀) * Ω (x₁, x₂) (y₁, y₂)) *
              star (∑ l : BusLabel B, V ((p₂, q₂), r) ((y₁, y₂), l) * O l c₁)
          · refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
            simp only [star_sum, star_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
          · simp_rw [hV_a0, hV_c1]
            by_cases hr : r = a₀
            · subst hr
              simp only [↓reduceIte, hOa0, zero_mul, add_zero, star_zero, star_mul, Matrix.mul_apply,
                Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
              refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
              simp_rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
            · simp only [hr, ↓reduceIte, zero_add, star_mul, Matrix.mul_apply, Matrix.kroneckerMap_apply,
                Matrix.conjTranspose_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.mul_sum]
              refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
              have h1 : star ((1 : QMat) p₂ y₁) = (1 : QMat) y₁ p₂ := by
                by_cases h' : p₂ = y₁ <;> simp [h', Ne.symm, Matrix.one_apply]
              rw [h1]; ring
        simp_rw [hRow, Finset.sum_add_distrib, ← Finset.sum_mul, hOc1_norm, one_mul]
        have hS1 : (∑ r : BusLabel B, if r = a₀ then (((1 : QMat) ⊗ₖ A₀) * Ω * (Qᴴ ⊗ₖ A₁ᴴ)) (p₁, q₁) (p₂, q₂) else 0) =
            (((1 : QMat) ⊗ₖ A₀) * Ω * (Qᴴ ⊗ₖ A₁ᴴ)) (p₁, q₁) (p₂, q₂) := by
          rw [Finset.sum_eq_single a₀]
          · simp
          · intro r _ hr; simp [hr]
          · intro hm; exact (hm (Finset.mem_univ a₀)).elim
        rw [hS1]
        simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      obtain ⟨hPosAnn, hNegAnn⟩ := orderPure_clocked_ann_all ctx V hV_mem a₀.1 d X₀₁ hX₀₁_ker hX₀₁_pure
      exact sub_eq_zero.mp (linearMap_zero_on_clockedSliceSpanA ctx a₀.1 d commQ (fun s b₁ b₂ => by
        have h0 := hPosAnn s; rw [hV_ptr] at h0
        exact hSliceComm (ctx.LA a₀.1 ^ s) (ctx.LA d ^ s) (ctx.LB a₀.1 ^ s) (ctx.LB d ^ s)
          (unitary_pow_qmat _ (ctx.hLB_unit a₀.1) s).1 (unitary_pow_qmat _ (ctx.hLB_unit d) s).1
          (hCommFromOmega _ h0) b₁ b₂) (fun s b₁ b₂ => by
        have h0 := hNegAnn s; rw [hV_ptr] at h0
        have hEq : ((ctx.LA a₀.1 ^ s)ᴴ ⊗ₖ (ctx.LB a₀.1 ^ s)ᴴ) * ctx.ω.matrix * ((ctx.LA d ^ s) ⊗ₖ (ctx.LB d ^ s)) =
            ((ctx.LA a₀.1 ^ s)ᴴ ⊗ₖ (ctx.LB a₀.1 ^ s)ᴴ) * ctx.ω.matrix * ((ctx.LA d ^ s)ᴴ ⊗ₖ (ctx.LB d ^ s)ᴴ)ᴴ := by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
        rw [hEq] at h0
        have h1 := hSliceComm (ctx.LA a₀.1 ^ s)ᴴ (ctx.LA d ^ s)ᴴ (ctx.LB a₀.1 ^ s)ᴴ (ctx.LB d ^ s)ᴴ
          (by rw [Matrix.conjTranspose_conjTranspose]; exact (unitary_pow_qmat _ (ctx.hLB_unit a₀.1) s).2)
          (by rw [Matrix.conjTranspose_conjTranspose]; exact (unitary_pow_qmat _ (ctx.hLB_unit d) s).2)
          (hCommFromOmega _ h0) b₁ b₂
        simpa only [Matrix.conjTranspose_conjTranspose] using h1) X (by rw [hFullA a₀.1 d]; trivial))
    by_cases hc1_out : c₁ ≠ u ∧ c₁ ≠ v
    · exact hFromPure c₁.1 (fun j hOj => by
        by_contra hne; apply hOj
        simp only [O, singleEdgeBasisO, hc1_out.1, hc1_out.2, ↓reduceIte]
        have hjc : j ≠ c₁ := fun h => hne (congrArg Prod.fst h)
        simp [hjc])
    · by_cases hw0_z : w₀ u = 0 ∨ w₀ v = 0
      · rcases hw0_z with hwu | hwv
        · by_cases hcu : c₁ = u
          · exact hFromPure v.1 (fun j hOj => by
              by_cases hjv : j = v
              · exact congrArg Prod.fst hjv
              · exfalso; apply hOj
                by_cases hju : j = u
                · subst j; simp [O, singleEdgeBasisO, hcu, hwu]
                · simp [O, singleEdgeBasisO, hcu, hw₀_supp j hju hjv])
          · have hcv : c₁ = v := by push_neg at hc1_out; exact hc1_out hcu
            exact hFromPure u.1 (fun j hOj => by
              by_cases hju : j = u
              · exact congrArg Prod.fst hju
              · exfalso; apply hOj
                by_cases hjv : j = v
                · subst j; simp [O, singleEdgeBasisO, hcv, huv.symm, hwu]
                · simp [O, singleEdgeBasisO, hcv, huv.symm, hju, hjv])
        · by_cases hcu : c₁ = u
          · exact hFromPure u.1 (fun j hOj => by
              by_cases hju : j = u
              · exact congrArg Prod.fst hju
              · exfalso; apply hOj
                by_cases hjv : j = v
                · subst j; simp [O, singleEdgeBasisO, hcu, hwv]
                · simp [O, singleEdgeBasisO, hcu, hw₀_supp j hju hjv])
          · have hcv : c₁ = v := by push_neg at hc1_out; exact hc1_out hcu
            exact hFromPure v.1 (fun j hOj => by
              by_cases hjv : j = v
              · exact congrArg Prod.fst hjv
              · exfalso; apply hOj
                by_cases hju : j = u
                · subst j; simp [O, singleEdgeBasisO, hcv, huv.symm, hwv]
                · simp [O, singleEdgeBasisO, hcv, huv.symm, hju, hjv])
      · -- General Case C for `V * D^s` on order-pure `X_u = Matrix.single a₀ u 1`!
        push_neg at hw0_z
        obtain ⟨hwu_ne, hwv_ne⟩ := hw0_z
        obtain ⟨σ₀, U₀_fn, hU₀U, hσ0_a0, hσ0_c1, hU0_c1, hg₀_m⟩ := hg₀_mono
        have hc1_uv : c₁ = u ∨ c₁ = v := by
          by_cases h1 : c₁ = u
          · exact Or.inl h1
          · push_neg at hc1_out; exact Or.inr (hc1_out h1)
        let c₂ : BusLabel B := if c₁ = u then v else u
        have hc2_ne_c1 : c₂ ≠ c₁ := by rcases hc1_uv with rfl | rfl <;> simp [c₂, huv, huv.symm]
        have hc2_uv : c₂ = u ∨ c₂ = v := by rcases hc1_uv with rfl | rfl <;> simp [c₂]
        have hc2_ne_a0 : c₂ ≠ a₀ := by rcases hc2_uv with h' | h' <;> rw [h'] <;> exact Ne.symm (by assumption)
        let d₀ : BusLabel B := σ₀ c₂
        have hd0_u : d₀ ≠ u := fun h' => hc2_ne_a0 (σ₀.injective (h'.trans hσ0_a0.symm))
        have hd0_v : d₀ ≠ v := fun h' => hc2_ne_c1 (σ₀.injective (h'.trans hσ0_c1.symm))
        have hOuc1_ne : O u c₁ ≠ 0 := by
          rcases hc1_uv with rfl | rfl
          · simp [O, singleEdgeBasisO, hwu_ne]
          · simp [O, singleEdgeBasisO, huv.symm, hwv_ne]
        -- Since `h` preserves `{u, v} ⊕ (M \ {u, v})` in basis `O`, `V |O c₂⟩` has ZERO overlap with `{a₀, O c₁}`!
        -- Specifically, for EVERY `r`: `V ((a₁, b₁), r) ((a₂, b₂), u) = star (O u c₁) * (V_c1 r) + star (O u c₂) * (V_c2 r)`,
        -- where `V_c2` is supported ONLY on `r` orthogonal to `O · a₀` and `O · c₁` (in `O`-basis, `r ∉ {a₀, c₁}`!)!
        -- Compute `V` in basis `O` on column `c₂`: `V_O := (1 ⊗ Oᴴ) V (1 ⊗ O)` satisfies `V_O (·, r) (·, c₂) = 0` for `r = a₀` and `r = c₁`!
        let V_O : Gate B := ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * V * ((1 : CMatrix Path Path) ⊗ₖ O)
        have hVO_a0 : ∀ (a₁ b₁ a₂ b₂ : Qubit) (r : BusLabel B),
            V_O ((a₁, b₁), r) ((a₂, b₂), a₀) =
            (if r = a₀ then (1 : QMat) a₁ a₂ * A₀ b₁ b₂ else 0) +
            (if r = c₁ then Qᴴ a₁ a₂ * B₀ b₁ b₂ else 0) := fun a₁ b₁ a₂ b₂ r => by
          have h1 : V_O ((a₁, b₁), r) ((a₂, b₂), a₀) = ∑ m : BusLabel B, star (O m r) * V ((a₁, b₁), m) ((a₂, b₂), a₀) := by
            simp only [V_O, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
              Prod.mk.injEq, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
            rw [Finset.sum_eq_single a₂]
            · rw [Finset.sum_eq_single b₂]
              · rw [Finset.sum_eq_single a₀]
                · simp only [↓reduceIte, O, singleEdgeBasisO, ha₀u, ha₀v, and_self, mul_one]
                  rw [Finset.sum_eq_single a₁]
                  · rw [Finset.sum_eq_single b₁]
                    · simp
                    · intro y _ hy; refine Finset.sum_eq_zero fun m _ => by simp [Ne.symm hy]
                    · intro hm; exact (hm (Finset.mem_univ b₁)).elim
                  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm hx]
                  · intro hm; exact (hm (Finset.mem_univ a₁)).elim
                · intro k _ hk; simp [O, singleEdgeBasisO, ha₀u, ha₀v, hk]
                · intro hm; exact (hm (Finset.mem_univ a₀)).elim
              · intro y _ hy; refine Finset.sum_eq_zero fun k _ => by simp [hy]
              · intro hm; exact (hm (Finset.mem_univ b₂)).elim
            · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => by simp [hx]
            · intro hm; exact (hm (Finset.mem_univ a₂)).elim
          rw [h1]; simp_rw [hV_a0, mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single a₀]
            · by_cases hr : r = a₀
              · subst r; simp [O, singleEdgeBasisO, ha₀u, ha₀v]
              · simp [hr, O, singleEdgeBasisO, ha₀u, ha₀v, hw₀_supp a₀ ha₀u ha₀v, Ne.symm hr]
            · intro m _ hm; simp [hm]
            · intro hm; exact (hm (Finset.mem_univ a₀)).elim
          · trans (∑ m : BusLabel B, star (O m r) * O m c₁) * (Qᴴ a₁ a₂ * B₀ b₁ b₂)
            · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
            · have hOeq : ∑ m : BusLabel B, star (O m r) * O m c₁ = if r = c₁ then 1 else 0 := by
                simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun hOL r) c₁
              rw [hOeq]; by_cases hr : r = c₁ <;> simp [hr]
        have hVO_c1 : ∀ (a₁ b₁ a₂ b₂ : Qubit) (r : BusLabel B),
            V_O ((a₁, b₁), r) ((a₂, b₂), c₁) =
            (if r = a₀ then Q a₁ a₂ * A₁ b₁ b₂ else 0) +
            (if r = c₁ then (1 : QMat) a₁ a₂ * B₁ b₁ b₂ else 0) := fun a₁ b₁ a₂ b₂ r => by
          have h1 : V_O ((a₁, b₁), r) ((a₂, b₂), c₁) =
              ∑ m : BusLabel B, star (O m r) * (∑ l : BusLabel B, V ((a₁, b₁), m) ((a₂, b₂), l) * O l c₁) := by
            simp only [V_O, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
              Prod.mk.injEq, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
            rw [Finset.sum_eq_single a₂]
            · rw [Finset.sum_eq_single b₂]
              · simp only [↓reduceIte, one_mul, and_self]
                have hIn (l : BusLabel B) :
                    (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ m : BusLabel B,
                      ((if a₁ = x₁ ∧ b₁ = x₂ then (1 : ℂ) else 0) * star (O m r)) * V ((x₁, x₂), m) ((a₂, b₂), l)) =
                    ∑ m : BusLabel B, star (O m r) * V ((a₁, b₁), m) ((a₂, b₂), l) := by
                  rw [Finset.sum_eq_single a₁]
                  · rw [Finset.sum_eq_single b₁]
                    · simp
                    · intro y _ hy; refine Finset.sum_eq_zero fun m _ => by simp [Ne.symm hy]
                    · intro hm; exact (hm (Finset.mem_univ b₁)).elim
                  · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm hx]
                  · intro hm; exact (hm (Finset.mem_univ a₁)).elim
                simp_rw [hIn, Finset.sum_mul]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
              · intro y _ hy; refine Finset.sum_eq_zero fun l _ => by simp [hy]
              · intro hm; exact (hm (Finset.mem_univ b₂)).elim
            · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun l _ => by simp [hx]
            · intro hm; exact (hm (Finset.mem_univ a₂)).elim
          rw [h1]; simp_rw [hV_c1, mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single a₀]
            · by_cases hr : r = a₀
              · subst r; simp [O, singleEdgeBasisO, ha₀u, ha₀v]
              · simp [hr, O, singleEdgeBasisO, ha₀u, ha₀v, hw₀_supp a₀ ha₀u ha₀v, Ne.symm hr]
            · intro m _ hm; simp [hm]
            · intro hm; exact (hm (Finset.mem_univ a₀)).elim
          · trans (∑ m : BusLabel B, star (O m r) * O m c₁) * ((1 : QMat) a₁ a₂ * B₁ b₁ b₂)
            · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
            · have hOeq : ∑ m : BusLabel B, star (O m r) * O m c₁ = if r = c₁ then 1 else 0 := by
                simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun hOL r) c₁
              rw [hOeq]; by_cases hr : r = c₁ <;> simp [hr]
        -- Also `V_O (·, r) (·, c₂) = 0` for `r = a₀` AND `r = c₁` (because `V_O` is unitary and rows `a₀, c₁` are
        -- completely filled by columns `a₀, c₁`? Even simpler: `G₀_O` maps `c₂ ↦ d₀ ∉ {u,v}`, `H_O` maps `d₀ ↦ M\{u,v}`,
        -- `G₀_Oᴴ` maps `M\{u,v} ↦ M\{a₀, c₁}`!)
        have hVO_c2_zero : ∀ (a₁ b₁ a₂ b₂ : Qubit) (r : BusLabel B), (r = a₀ ∨ r = c₁) →
            V_O ((a₁, b₁), r) ((a₂, b₂), c₂) = 0 := by
          intro a₁ b₁ a₂ b₂ r hr
          have hOL' : ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * ((1 : CMatrix Path Path) ⊗ₖ O) = 1 := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOL, Matrix.one_kronecker_one]
          have hOR' : ((1 : CMatrix Path Path) ⊗ₖ O) * ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) = 1 := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
          let G₀L_O : Gate B := ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * localLiftA g₀ * ((1 : CMatrix Path Path) ⊗ₖ O)
          let HL_O : Gate B := ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * localLiftB h * ((1 : CMatrix Path Path) ⊗ₖ O)
          have hVO_fac : V_O = G₀L_Oᴴ * HL_O * G₀L_O := by
            have hG0H : G₀L_Oᴴ = ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * (localLiftA g₀)ᴴ * ((1 : CMatrix Path Path) ⊗ₖ O) := by
              simp [G₀L_O, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
                Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            rw [hG0H]
            calc V_O = ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * (localLiftA g₀)ᴴ *
                    (((1 : CMatrix Path Path) ⊗ₖ O) * ((1 : CMatrix Path Path) ⊗ₖ Oᴴ)) * localLiftB h *
                    (((1 : CMatrix Path Path) ⊗ₖ O) * ((1 : CMatrix Path Path) ⊗ₖ Oᴴ)) * localLiftA g₀ *
                    ((1 : CMatrix Path Path) ⊗ₖ O) := by rw [hOR']; simp [V_O, V, Matrix.mul_assoc]
              _ = _ := by simp [G₀L_O, HL_O, Matrix.mul_assoc]
          have hG0L_eq : ∀ (x₁ y₁ x₂ y₂ : Qubit) (s j : BusLabel B),
              G₀L_O ((x₁, y₁), s) ((x₂, y₂), j) = if s = σ₀ j then (if y₁ = y₂ then 1 else 0) * U₀_fn j x₁ x₂ else 0 := by
            intro x₁ y₁ x₂ y₂ s j
            have h1 : G₀L_O ((x₁, y₁), s) ((x₂, y₂), j) =
                (if y₁ = y₂ then 1 else 0) * (((1 : QMat) ⊗ₖ Oᴴ) * g₀ * ((1 : QMat) ⊗ₖ O)) (x₁, s) (x₂, j) := by
              simp only [G₀L_O, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
                HeadlineShadowGQFTExclusion.localLiftA_apply, Prod.mk.injEq,
                Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
                Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
              have hS1 (z₁ z₂ : Qubit) (l : BusLabel B) :
                  (∑ w₁ : Qubit, ∑ w₂ : Qubit, ∑ k : BusLabel B,
                    ((if x₁ = w₁ ∧ y₁ = w₂ then (1 : ℂ) else 0) * star (O k s)) *
                      ((if w₂ = z₂ then (1 : ℂ) else 0) * g₀ (w₁, k) (z₁, l))) =
                  if y₁ = z₂ then ∑ k : BusLabel B, star (O k s) * g₀ (x₁, k) (z₁, l) else 0 := by
                rw [Finset.sum_eq_single x₁]
                · rw [Finset.sum_eq_single y₁]
                  · by_cases hy : y₁ = z₂ <;> simp [hy]
                  · intro w₂ _ hw2; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hw2]
                  · intro hm; exact (hm (Finset.mem_univ y₁)).elim
                · intro w₁ _ hw1; refine Finset.sum_eq_zero fun w₂ _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hw1]
                · intro hm; exact (hm (Finset.mem_univ x₁)).elim
              simp_rw [hS1]
              rw [Finset.sum_eq_single x₂]
              · rw [Finset.sum_eq_single y₂]
                · by_cases hy : y₁ = y₂
                  · subst hy; simp only [↓reduceIte, one_mul, and_self, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
                    symm; rw [Finset.sum_eq_single x₂]
                    · refine Finset.sum_congr rfl fun l _ => ?_
                      simp only [↓reduceIte, one_mul]; congr 1
                      rw [Finset.sum_eq_single x₁]
                      · simp
                      · intro w _ hw; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hw]
                      · intro hm; exact (hm (Finset.mem_univ x₁)).elim
                    · intro z _ hz; refine Finset.sum_eq_zero fun l _ => by simp [hz]
                    · intro hm; exact (hm (Finset.mem_univ x₂)).elim
                  · simp [hy]
                · intro z₂ _ hz2; refine Finset.sum_eq_zero fun l _ => by simp [hz2]
                · intro hm; exact (hm (Finset.mem_univ y₂)).elim
              · intro z₁ _ hz1; refine Finset.sum_eq_zero fun z₂ _ => Finset.sum_eq_zero fun l _ => by simp [hz1]
              · intro hm; exact (hm (Finset.mem_univ x₂)).elim
            rw [h1, hg₀_m]; by_cases hs : s = σ₀ j <;> simp [hs]
          have hHL_eq : ∀ (x₁ y₁ x₂ y₂ : Qubit) (s j : BusLabel B),
              HL_O ((x₁, y₁), s) ((x₂, y₂), j) = (if x₁ = x₂ then 1 else 0) * H_O (y₁, s) (y₂, j) := by
            intro x₁ y₁ x₂ y₂ s j
            simp only [HL_O, H_O, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
              HeadlineShadowGQFTExclusion.localLiftB_apply, Prod.mk.injEq,
              Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
            have hS1 (z₁ z₂ : Qubit) (l : BusLabel B) :
                (∑ w₁ : Qubit, ∑ w₂ : Qubit, ∑ k : BusLabel B,
                  ((if x₁ = w₁ ∧ y₁ = w₂ then (1 : ℂ) else 0) * star (O k s)) *
                    ((if w₁ = z₁ then (1 : ℂ) else 0) * h (w₂, k) (z₂, l))) =
                if x₁ = z₁ then ∑ k : BusLabel B, star (O k s) * h (y₁, k) (z₂, l) else 0 := by
              rw [Finset.sum_eq_single x₁]
              · rw [Finset.sum_eq_single y₁]
                · by_cases hx : x₁ = z₁ <;> simp [hx]
                · intro w₂ _ hw2; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hw2]
                · intro hm; exact (hm (Finset.mem_univ y₁)).elim
              · intro w₁ _ hw1; refine Finset.sum_eq_zero fun w₂ _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hw1]
              · intro hm; exact (hm (Finset.mem_univ x₁)).elim
            simp_rw [hS1]
            rw [Finset.sum_eq_single x₂]
            · rw [Finset.sum_eq_single y₂]
              · by_cases hx : x₁ = x₂
                · subst hx; simp only [↓reduceIte, one_mul, and_self, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
                  symm; rw [Finset.sum_eq_single y₂]
                  · refine Finset.sum_congr rfl fun l _ => ?_
                    simp only [↓reduceIte, one_mul]; congr 1
                    rw [Finset.sum_eq_single y₁]
                    · simp
                    · intro w _ hw; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hw]
                    · intro hm; exact (hm (Finset.mem_univ y₁)).elim
                  · intro z _ hz; refine Finset.sum_eq_zero fun l _ => by simp [hz]
                  · intro hm; exact (hm (Finset.mem_univ y₂)).elim
                · simp [hx]
              · intro z₂ _ hz2; refine Finset.sum_eq_zero fun l _ => by simp [hz2]
              · intro hm; exact (hm (Finset.mem_univ y₂)).elim
            · intro z₁ _ hz1; refine Finset.sum_eq_zero fun z₂ _ => Finset.sum_eq_zero fun l _ => by simp [hz1]
            · intro hm; exact (hm (Finset.mem_univ x₂)).elim
          rw [hVO_fac]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          refine Finset.sum_eq_zero fun z₁ _ => Finset.sum_eq_zero fun z₂ _ => Finset.sum_eq_zero fun k _ => ?_
          rw [hG0L_eq z₁ z₂ a₂ b₂ k c₂]
          by_cases hk : k = d₀
          · subst hk
            have hL0 : (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ s : BusLabel B,
                star (G₀L_O ((x₁, x₂), s) ((a₁, b₁), r)) * HL_O ((x₁, x₂), s) ((z₁, z₂), d₀)) = 0 := by
              refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun s _ => ?_
              rw [hG0L_eq x₁ x₂ a₁ b₁ s r, hHL_eq x₁ x₂ z₁ z₂ s d₀]
              by_cases hs : s = σ₀ r
              · subst hs
                have hσr_uv : σ₀ r = u ∨ σ₀ r = v := by rcases hr with rfl | rfl; exact Or.inl hσ0_a0; exact Or.inr hσ0_c1
                have hHO0 : H_O (x₂, σ₀ r) (z₂, d₀) = 0 := hPresUV x₂ z₂ (σ₀ r) d₀ (Or.inl ⟨hσr_uv, hd0_u, hd0_v⟩)
                simp [hHO0]
              · simp [hs]
            rw [hL0, zero_mul]
          · simp [d₀] at hk; simp [hk]
        -- Compute `partialTraceRight (V * (Ω ⊗ X_u) * Vᴴ)` in the `O`-basis (trace invariant!) — `c₂` drops out identically!
        let X_u : BusMat B := Matrix.single a₀ u (1 : ℂ)
        have hXu_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X_u := by
          rw [hKern]
          refine ⟨fun i => ?_, ?_⟩
          · simp only [X_u, Matrix.single_apply]
            have h1 : ¬ (a₀ = i ∧ u = i) := fun ⟨h1, h2⟩ => ha₀u (h1.trans h2.symm)
            simp [h1]
          · rw [Matrix.trace_mul_single]; simp [hInact_a0 u]
        have hXu_pure : ∀ i j : BusLabel B, X_u i j ≠ 0 → i.1 = a₀.1 ∧ j.1 = u.1 := fun i j hij => by
          simp only [X_u, Matrix.single_apply] at hij
          split_ifs at hij with h'
          · exact ⟨congrArg Prod.fst h'.1.symm, congrArg Prod.fst h'.2.symm⟩
          · exact (hij rfl).elim
        have hV_ptr_u : ∀ Ω : Matter,
            partialTraceRight (V * (Ω ⊗ₖ X_u) * Vᴴ) =
            O u c₁ • (((1 : QMat) ⊗ₖ A₀) * Ω * (Qᴴ ⊗ₖ A₁ᴴ) + (Qᴴ ⊗ₖ B₀) * Ω * ((1 : QMat) ⊗ₖ B₁ᴴ)) := by
          intro Ω
          -- Use `partialTraceRight (M) = partialTraceRight ((1 ⊗ Oᴴ) * M * (1 ⊗ O))`!
          have hTraceO : partialTraceRight (V * (Ω ⊗ₖ X_u) * Vᴴ) =
              partialTraceRight (V_O * (Ω ⊗ₖ (Oᴴ * X_u * O)) * V_Oᴴ) := by
            have hOL' : ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * ((1 : CMatrix Path Path) ⊗ₖ O) = 1 := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOL, Matrix.one_kronecker_one]
            have hOR' : ((1 : CMatrix Path Path) ⊗ₖ O) * ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) = 1 := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
            have hEqM : V_O * (Ω ⊗ₖ (Oᴴ * X_u * O)) * V_Oᴴ =
                ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * (V * (Ω ⊗ₖ X_u) * Vᴴ) * ((1 : CMatrix Path Path) ⊗ₖ O) := by
              have hVOH : V_Oᴴ = ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * Vᴴ * ((1 : CMatrix Path Path) ⊗ₖ O) := by
                simp [V_O, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
                  Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
              have hMid : Ω ⊗ₖ (Oᴴ * X_u * O) =
                  ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * (Ω ⊗ₖ X_u) * ((1 : CMatrix Path Path) ⊗ₖ O) := by
                rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
              rw [hVOH, hMid]
              calc V_O * (((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * (Ω ⊗ₖ X_u) * ((1 : CMatrix Path Path) ⊗ₖ O)) *
                    (((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * Vᴴ * ((1 : CMatrix Path Path) ⊗ₖ O))
                  = ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * V *
                      (((1 : CMatrix Path Path) ⊗ₖ O) * ((1 : CMatrix Path Path) ⊗ₖ Oᴴ)) * (Ω ⊗ₖ X_u) *
                      (((1 : CMatrix Path Path) ⊗ₖ O) * ((1 : CMatrix Path Path) ⊗ₖ Oᴴ)) * Vᴴ *
                      ((1 : CMatrix Path Path) ⊗ₖ O) := by simp [V_O, Matrix.mul_assoc]
                _ = _ := by rw [hOR', Matrix.mul_one, Matrix.mul_one]; simp [Matrix.mul_assoc]
            rw [hEqM]
            let M := V * (Ω ⊗ₖ X_u) * Vᴴ
            change partialTraceRight M = partialTraceRight (((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * M * ((1 : CMatrix Path Path) ⊗ₖ O))
            ext p q
            simp only [partialTraceRight, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
              Matrix.conjTranspose_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
            symm
            have hStep (r : BusLabel B) :
                (∑ y : Path, ∑ l : BusLabel B,
                  (∑ x : Path, ∑ k : BusLabel B,
                    ((if p = x then (1 : ℂ) else 0) * star (O k r)) * M (x, k) (y, l)) *
                  ((if y = q then (1 : ℂ) else 0) * O l r)) =
                ∑ k : BusLabel B, ∑ l : BusLabel B, M (p, k) (q, l) * (O l r * star (O k r)) := by
              rw [Finset.sum_eq_single q]
              · simp only [↓reduceIte, one_mul]
                have hIn (l : BusLabel B) :
                    (∑ x : Path, ∑ k : BusLabel B, ((if p = x then (1 : ℂ) else 0) * star (O k r)) * M (x, k) (q, l)) =
                    ∑ k : BusLabel B, star (O k r) * M (p, k) (q, l) := by
                  rw [Finset.sum_eq_single p]
                  · simp
                  · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
                  · intro hm; exact (hm (Finset.mem_univ p)).elim
                simp_rw [hIn, Finset.sum_mul]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
              · intro y _ hy; refine Finset.sum_eq_zero fun l _ => by simp [hy]
              · intro hm; exact (hm (Finset.mem_univ q)).elim
            simp_rw [hStep]
            trans ∑ k : BusLabel B, ∑ l : BusLabel B, M (p, k) (q, l) * (∑ r : BusLabel B, O l r * star (O k r))
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
            · refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_eq_single k]
              · have h1 : ∑ r : BusLabel B, O k r * star (O k r) = 1 := by
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hOR k) k
                rw [h1, mul_one]
              · intro l _ hl
                have h0 : ∑ r : BusLabel B, O l r * star (O k r) = 0 := by
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hl] using congrFun (congrFun hOR l) k
                rw [h0, mul_zero]
              · intro hm; exact (hm (Finset.mem_univ k)).elim
          rw [hTraceO]
          -- Compute `(Oᴴ * X_u * O) m l = if m = a₀ then O u l else 0`!
          have hOXO : ∀ m l : BusLabel B, (Oᴴ * X_u * O) m l = if m = a₀ then O u l else 0 := fun m l => by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, X_u, Matrix.single_apply]
            rw [Finset.sum_eq_single u]
            · rw [Finset.sum_eq_single a₀]
              · have hOa0m : O a₀ m = if m = a₀ then 1 else 0 := by
                  by_cases hm : m = a₀
                  · subst m; simp [O, singleEdgeBasisO, ha₀u, ha₀v]
                  · simp [hm, O, singleEdgeBasisO, ha₀u, ha₀v, hw₀_supp a₀ ha₀u ha₀v, Ne.symm hm]
                simp [hOa0m]
              · intro k _ hk; simp [Ne.symm hk]
              · intro hm; exact (hm (Finset.mem_univ a₀)).elim
            · intro k _ hk; rw [Finset.sum_eq_zero (fun j _ => by simp [Ne.symm hk]), zero_mul]
            · intro hm; exact (hm (Finset.mem_univ u)).elim
          ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
          simp only [partialTraceRight, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hOXO,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          -- Only `r ∈ {a₀, c₁}` can be nonzero because `V_O (·, r) (·, a₀)` vanishes for `r ∉ {a₀, c₁}`!
          have hPairL : ({c₁, c₂} : Finset (BusLabel B)) = {u, v} := by
            rcases hc1_uv with rfl | rfl
            · simp [c₂]
            · ext x; simp [c₂, huv.symm, or_comm]
          have hRowVal (r : BusLabel B) :
              (∑ y₁ : Qubit, ∑ y₂ : Qubit, ∑ l : BusLabel B,
                (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ m : BusLabel B,
                  V_O ((p₁, q₁), r) ((x₁, x₂), m) * (Ω (x₁, x₂) (y₁, y₂) * (if m = a₀ then O u l else 0))) *
                star (V_O ((p₂, q₂), r) ((y₁, y₂), l))) =
              if r = a₀ then O u c₁ * (((1 : QMat) ⊗ₖ A₀) * Ω * (Qᴴ ⊗ₖ A₁ᴴ)) (p₁, q₁) (p₂, q₂)
              else if r = c₁ then O u c₁ * ((Qᴴ ⊗ₖ B₀) * Ω * ((1 : QMat) ⊗ₖ B₁ᴴ)) (p₁, q₁) (p₂, q₂)
              else 0 := by
            have hIn (y₁ y₂ : Qubit) (l : BusLabel B) :
                (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ m : BusLabel B,
                  V_O ((p₁, q₁), r) ((x₁, x₂), m) * (Ω (x₁, x₂) (y₁, y₂) * (if m = a₀ then O u l else 0))) =
                O u l * (∑ x₁ : Qubit, ∑ x₂ : Qubit, V_O ((p₁, q₁), r) ((x₁, x₂), a₀) * Ω (x₁, x₂) (y₁, y₂)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ => ?_
              rw [Finset.sum_eq_single a₀]
              · simp; ring
              · intro m _ hm; simp [hm]
              · intro hm; exact (hm (Finset.mem_univ a₀)).elim
            simp_rw [hIn]
            by_cases hra : r = a₀
            · subst r; simp only [↓reduceIte]
              have hL (y₁ y₂ : Qubit) :
                  (∑ l : BusLabel B, O u l * (∑ x₁ : Qubit, ∑ x₂ : Qubit, V_O ((p₁, q₁), a₀) ((x₁, x₂), a₀) * Ω (x₁, x₂) (y₁, y₂)) *
                    star (V_O ((p₂, q₂), a₀) ((y₁, y₂), l))) =
                  O u c₁ * ((∑ x₁ : Qubit, ∑ x₂ : Qubit, ((1 : QMat) p₁ x₁ * A₀ q₁ x₂) * Ω (x₁, x₂) (y₁, y₂)) *
                    (Qᴴ y₁ p₂ * A₁ᴴ y₂ q₂)) := by
                rw [← Finset.sum_subset (Finset.subset_univ ({c₁, c₂} : Finset (BusLabel B)))]
                · rw [Finset.sum_pair hc2_ne_c1.symm, hVO_c2_zero p₂ q₂ y₁ y₂ a₀ (Or.inl rfl), star_zero, mul_zero, add_zero]
                  simp_rw [hVO_a0, hVO_c1, hc₁a₀.symm]
                  simp only [↓reduceIte, add_zero, star_mul, Matrix.conjTranspose_apply]
                  ring
                · intro l _ hl
                  have hl1 : l ≠ u ∧ l ≠ v := by rw [hPairL] at hl; simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hl
                  have hOul : O u l = 0 := by simp [O, singleEdgeBasisO, hl1.1, hl1.2, hl1.1.symm]
                  simp [hOul]
              simp_rw [hL, ← Finset.mul_sum]; congr 1
              simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
            · by_cases hrc : r = c₁
              · subst r; simp only [hc₁a₀, ↓reduceIte]
                have hL (y₁ y₂ : Qubit) :
                    (∑ l : BusLabel B, O u l * (∑ x₁ : Qubit, ∑ x₂ : Qubit, V_O ((p₁, q₁), c₁) ((x₁, x₂), a₀) * Ω (x₁, x₂) (y₁, y₂)) *
                      star (V_O ((p₂, q₂), c₁) ((y₁, y₂), l))) =
                    O u c₁ * ((∑ x₁ : Qubit, ∑ x₂ : Qubit, (Qᴴ p₁ x₁ * B₀ q₁ x₂) * Ω (x₁, x₂) (y₁, y₂)) *
                      ((1 : QMat) y₁ p₂ * B₁ᴴ y₂ q₂)) := by
                  rw [← Finset.sum_subset (Finset.subset_univ ({c₁, c₂} : Finset (BusLabel B)))]
                  · rw [Finset.sum_pair hc2_ne_c1.symm, hVO_c2_zero p₂ q₂ y₁ y₂ c₁ (Or.inr rfl), star_zero, mul_zero, add_zero]
                    simp_rw [hVO_a0, hVO_c1, hc₁a₀]
                    simp only [↓reduceIte, zero_add, star_mul, Matrix.conjTranspose_apply]
                    have h1 : star ((1 : QMat) p₂ y₁) = (1 : QMat) y₁ p₂ := by
                      by_cases h' : p₂ = y₁ <;> simp [h', Ne.symm, Matrix.one_apply]
                    rw [h1]; ring
                  · intro l _ hl
                    have hl1 : l ≠ u ∧ l ≠ v := by rw [hPairL] at hl; simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hl
                    have hOul : O u l = 0 := by simp [O, singleEdgeBasisO, hl1.1, hl1.2, hl1.1.symm]
                    simp [hOul]
                simp_rw [hL, ← Finset.mul_sum]; congr 1
                simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
              · simp only [hra, hrc, ↓reduceIte]
                refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => Finset.sum_eq_zero fun l _ => ?_
                have h0 : ∑ x₁ : Qubit, ∑ x₂ : Qubit, V_O ((p₁, q₁), r) ((x₁, x₂), a₀) * Ω (x₁, x₂) (y₁, y₂) = 0 :=
                  Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => by simp [hVO_a0, hra, hrc]
                rw [h0, mul_zero, zero_mul]
          simp_rw [hRowVal]
          rw [← Finset.sum_subset (Finset.subset_univ ({a₀, c₁} : Finset (BusLabel B)))]
          · rw [Finset.sum_pair hc₁a₀.symm]
            simp only [↓reduceIte, hc₁a₀, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
            ring
          · intro r _ hr
            have ⟨h1, h2⟩ : r ≠ a₀ ∧ r ≠ c₁ := by simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hr
            simp [h1, h2]
        obtain ⟨hPosAnn, hNegAnn⟩ := orderPure_clocked_ann_all ctx V hV_mem a₀.1 u.1 X_u hXu_ker hXu_pure
        intro X
        exact sub_eq_zero.mp (linearMap_zero_on_clockedSliceSpanA ctx a₀.1 u.1 commQ (fun s b₁ b₂ => by
          have h0 := hPosAnn s; rw [hV_ptr_u] at h0
          have h0' := (smul_eq_zero.mp h0).resolve_left hOuc1_ne
          exact hSliceComm (ctx.LA a₀.1 ^ s) (ctx.LA u.1 ^ s) (ctx.LB a₀.1 ^ s) (ctx.LB u.1 ^ s)
            (unitary_pow_qmat _ (ctx.hLB_unit a₀.1) s).1 (unitary_pow_qmat _ (ctx.hLB_unit u.1) s).1
            (hCommFromOmega _ h0') b₁ b₂) (fun s b₁ b₂ => by
          have h0 := hNegAnn s; rw [hV_ptr_u] at h0
          have h0' := (smul_eq_zero.mp h0).resolve_left hOuc1_ne
          have hEq : ((ctx.LA a₀.1 ^ s)ᴴ ⊗ₖ (ctx.LB a₀.1 ^ s)ᴴ) * ctx.ω.matrix * ((ctx.LA u.1 ^ s) ⊗ₖ (ctx.LB u.1 ^ s)) =
              ((ctx.LA a₀.1 ^ s)ᴴ ⊗ₖ (ctx.LB a₀.1 ^ s)ᴴ) * ctx.ω.matrix * ((ctx.LA u.1 ^ s)ᴴ ⊗ₖ (ctx.LB u.1 ^ s)ᴴ)ᴴ := by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
          rw [hEq] at h0'
          have h1 := hSliceComm (ctx.LA a₀.1 ^ s)ᴴ (ctx.LA u.1 ^ s)ᴴ (ctx.LB a₀.1 ^ s)ᴴ (ctx.LB u.1 ^ s)ᴴ
            (by rw [Matrix.conjTranspose_conjTranspose]; exact (unitary_pow_qmat _ (ctx.hLB_unit a₀.1) s).2)
            (by rw [Matrix.conjTranspose_conjTranspose]; exact (unitary_pow_qmat _ (ctx.hLB_unit u.1) s).2)
            (hCommFromOmega _ h0') b₁ b₂
          simpa only [Matrix.conjTranspose_conjTranspose] using h1) X (by rw [hFullA a₀.1 u.1]; trivial))
  -- Step 5: Deduce `Qᴴ = α • 1` (`α ≠ 0`) directly from `hQH_comm_all` (ZERO `r_op = 4` needed!!):
  let α : ℂ := Qᴴ 0 0
  have hQH_sc : Qᴴ = α • (1 : QMat) := by
    have h01 := congrFun (congrFun (hQH_comm_all (Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0)) 0) 1
    have h11 := congrFun (congrFun (hQH_comm_all (Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0)) 1) 1
    have h00 := congrFun (congrFun (hQH_comm_all (Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0)) 0) 0
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two] at h01 h11 h00
    simp at h01 h11 h00
    ext i j; fin_cases i <;> fin_cases j <;> simp [α, h01, h11, h00]
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hQH_sc
    have h1 := hQU.2; rw [hQH_sc, Matrix.mul_zero] at h1
    exact zero_ne_one (congrFun (congrFun h1 0) 0)
  have hQ_sc : Q = star α • (1 : QMat) := by
    calc Q = (Qᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose Q).symm
      _ = star α • (1 : QMat) := by rw [hQH_sc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  -- Step 6: Evaluate `hV_ann2 : (compressedEffect ctx.ω.matrix V a₀ * X₀₁).trace = 0` to get `α * (v00 * star v01) = 0`!
  have hTr_val : (compressedEffect ctx.ω.matrix V a₀ * X₀₁).trace = α * (v00 * star v01) := by
    have hS : (compressedEffect ctx.ω.matrix V a₀ * X₀₁).trace =
        ∑ l : BusLabel B, compressedEffect ctx.ω.matrix V a₀ l a₀ * star (O l c₁) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X₀₁]
      rw [Finset.sum_comm]; rw [Finset.sum_eq_single a₀]
      · refine Finset.sum_congr rfl fun l _ => by simp
      · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [hk]
      · intro hm; exact (hm (Finset.mem_univ a₀)).elim
    rw [hS]
    have hInner : ∀ (p q : Path) (l : BusLabel B),
        (Vᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ)) * V) (q, l) (p, a₀) =
        ∑ a : Qubit, ∑ b : Qubit, star (V ((a, b), a₀) (q, l)) * V ((a, b), a₀) (p, a₀) := by
      intro p q l
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single, Matrix.of_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      trans ∑ a : Qubit, ∑ b : Qubit,
          (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ m : BusLabel B,
            star (V ((x₁, x₂), m) (q, l)) * ((if x₁ = a ∧ x₂ = b then (1 : ℂ) else 0) * (if a₀ = m ∧ True then 1 else 0))) *
          V ((a, b), a₀) (p, a₀)
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a₀]
        · simp
        · intro k _ hk
          rw [Finset.sum_eq_zero (fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm hk]), zero_mul]
        · intro hm; exact (hm (Finset.mem_univ a₀)).elim
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1; rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a₀]
            · simp
            · intro m _ hm; simp [Ne.symm hm]
            · intro hm; exact (hm (Finset.mem_univ a₀)).elim
          · intro x₂ _ hx2; refine Finset.sum_eq_zero fun m _ => by simp [hx2]
          · intro hm; exact (hm (Finset.mem_univ b)).elim
        · intro x₁ _ hx1; refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun m _ => by simp [hx1]
        · intro hm; exact (hm (Finset.mem_univ a)).elim
    simp_rw [compressedEffect, hInner]
    trans ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
        ∑ a : Qubit, ∑ b : Qubit,
          star (∑ l : BusLabel B, V ((a, b), a₀) (q, l) * O l c₁) * V ((a, b), a₀) (p, a₀)
    · simp_rw [Finset.sum_mul]
      trans ∑ p : Path, ∑ l : BusLabel B, ∑ q : Path,
          ctx.ω.matrix p q * (∑ a : Qubit, ∑ b : Qubit, star (V ((a, b), a₀) (q, l)) * V ((a, b), a₀) (p, a₀)) * star (O l c₁)
      · rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        trans ∑ a : Qubit, ∑ b : Qubit, ∑ l : BusLabel B,
            ctx.ω.matrix p q * (star (V ((a, b), a₀) (q, l)) * V ((a, b), a₀) (p, a₀)) * star (O l c₁)
        · trans ∑ a : Qubit, ∑ l : BusLabel B, ∑ b : Qubit,
              ctx.ω.matrix p q * (star (V ((a, b), a₀) (q, l)) * V ((a, b), a₀) (p, a₀)) * star (O l c₁)
          · simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
    · simp only [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      simp only [hV_c1, hV_a0, hOa0, zero_mul, add_zero, ↓reduceIte, hA0_v, hA1_v, hQ_sc,
        Matrix.smul_apply, smul_eq_mul, star_mul, star_star]
      have hSum : ∑ p₁ : Qubit, ∑ p₂ : Qubit, ∑ q₁ : Qubit, ∑ q₂ : Qubit,
          ctx.ω.matrix (p₁, p₂) (q₁, q₂) *
            ∑ a : Qubit, ∑ b : Qubit,
              (star (U₀ b q₂) * star v01 * (star ((1 : QMat) a q₁) * α)) *
              ((1 : QMat) a p₁ * (v00 * U₀ b p₂)) =
          α * (v00 * star v01) * (∑ p₁ : Qubit, ∑ p₂ : Qubit, ctx.ω.matrix (p₁, p₂) (p₁, p₂)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.sum_eq_single p₁]
        · rw [Finset.sum_eq_single p₂]
          · have hIn : ∑ a : Qubit, ∑ b : Qubit,
                (star (U₀ b p₂) * star v01 * (star ((1 : QMat) a p₁) * α)) *
                ((1 : QMat) a p₁ * (v00 * U₀ b p₂)) = α * (v00 * star v01) := by
              rw [Finset.sum_eq_single p₁]
              · have hU1 : ∑ b : Qubit, star (U₀ b p₂) * U₀ b p₂ = 1 := by
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU0L p₂) p₂
                calc ∑ b : Qubit, (star (U₀ b p₂) * star v01 * (star ((1 : QMat) p₁ p₁) * α)) *
                        ((1 : QMat) p₁ p₁ * (v00 * U₀ b p₂))
                    = α * (v00 * star v01) * ∑ b : Qubit, star (U₀ b p₂) * U₀ b p₂ := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by simp; ring
                  _ = α * (v00 * star v01) := by rw [hU1, mul_one]
              · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [ha]
              · intro hm; exact (hm (Finset.mem_univ p₁)).elim
            rw [hIn]; ring
          · intro q₂ _ hq2
            have hIn : ∑ a : Qubit, ∑ b : Qubit,
                (star (U₀ b q₂) * star v01 * (star ((1 : QMat) a p₁) * α)) *
                ((1 : QMat) a p₁ * (v00 * U₀ b p₂)) = 0 := by
              rw [Finset.sum_eq_single p₁]
              · have hU0 : ∑ b : Qubit, star (U₀ b q₂) * U₀ b p₂ = 0 := by
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hq2] using congrFun (congrFun hU0L q₂) p₂
                calc ∑ b : Qubit, (star (U₀ b q₂) * star v01 * (star ((1 : QMat) p₁ p₁) * α)) *
                        ((1 : QMat) p₁ p₁ * (v00 * U₀ b p₂))
                    = α * (v00 * star v01) * ∑ b : Qubit, star (U₀ b q₂) * U₀ b p₂ := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by simp; ring
                  _ = 0 := by rw [hU0, mul_zero]
              · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [ha]
              · intro hm; exact (hm (Finset.mem_univ p₁)).elim
            rw [hIn, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ p₂)).elim
        · intro q₁ _ hq1; refine Finset.sum_eq_zero fun q₂ _ => ?_
          have hIn : ∑ a : Qubit, ∑ b : Qubit,
              (star (U₀ b q₂) * star v01 * (star ((1 : QMat) a q₁) * α)) *
              ((1 : QMat) a p₁ * (v00 * U₀ b p₂)) = 0 :=
            Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
              by_cases hap : a = p₁
              · subst hap; simp [Ne.symm hq1]
              · simp [hap]
          rw [hIn, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ p₁)).elim
      rw [hSum]
      have hTr1 : ∑ p₁ : Qubit, ∑ p₂ : Qubit, ctx.ω.matrix (p₁, p₂) (p₁, p₂) = 1 := by
        simpa [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] using ctx.ω.trace_one
      rw [hTr1, mul_one]
  rw [hTr_val] at hV_ann2
  exact mul_ne_zero hα_ne hv_prod_ne hV_ann2

/-- **Clocked Full-Slice `.siteB` Shared-Basis `O` Monomiality (ZERO `r_op = 4`, ZERO `hNoCross`):** -/
theorem clockedFull_siteB_isBusMonomialInBasis_O (ctx : QuantumContext B)
    (hFullA : HasClockedFullSliceA ctx) (hFullB : HasClockedFullSliceB ctx)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (u v a₀ c₁ : BusLabel B) (huv : u ≠ v) (ha₀u : a₀ ≠ u) (ha₀v : a₀ ≠ v) (hc₁a₀ : c₁ ≠ a₀)
    (hSE : ∀ i j : BusLabel B, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (g₀ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G) (hg₀H : (localLiftA g₀)ᴴ ∈ ctx.G)
    (w₀ : BusLabel B → ℂ) (W₀ W₁ : QMat)
    (hw₀_unit : star w₀ ⬝ᵥ w₀ = 1) (hw₀_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → w₀ k = 0)
    (hW₀L : W₀ᴴ * W₀ = 1) (hW₁L : W₁ᴴ * W₁ = 1)
    (hg₀_col : ∀ (p q : Qubit) (r : BusLabel B), g₀ (p, r) (q, a₀) = w₀ r * W₀ p q)
    (hg₀_c1 : ∀ (p q : Qubit) (r : BusLabel B),
      (g₀ * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀)) (p, r) (q, c₁) =
        singleEdgeBasisO u v w₀ r v * W₁ p q)
    (hg₀_mono : ∃ (σ₀ : Equiv.Perm (BusLabel B)) (U₀_fn : BusLabel B → QMat),
      (∀ j, (U₀_fn j)ᴴ * U₀_fn j = 1 ∧ U₀_fn j * (U₀_fn j)ᴴ = 1) ∧
      σ₀ a₀ = u ∧ σ₀ c₁ = v ∧ U₀_fn c₁ = W₁ ∧
      ∀ (p q : Qubit) (r j : BusLabel B),
        (((1 : QMat) ⊗ₖ (singleEdgeBasisO u v w₀)ᴴ) * g₀ * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀))
          (p, r) (q, j) = if r = σ₀ j then U₀_fn j p q else 0)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) (hhH : (localLiftB h)ᴴ ∈ ctx.G) :
    IsBusMonomialInBasis (singleEdgeBasisO u v w₀) (localLiftB h) := by
  let O := singleEdgeBasisO u v w₀
  have ⟨hOL, hOR⟩ := singleEdgeBasisO_unitary u v huv w₀ hw₀_unit hw₀_supp
  let H_O : SiteGate B := ((1 : QMat) ⊗ₖ Oᴴ) * h * ((1 : QMat) ⊗ₖ O)
  have hhU : hᴴ * h = 1 ∧ h * hᴴ = 1 := by
    have h1 := ctx.hG_unit _ hh
    have hEq1 : localLiftB (hᴴ * h) = (localLiftB h)ᴴ * localLiftB h := by
      rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
      ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
      simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.mul_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      symm
      by_cases ha : a₁ = a₂
      · subst ha; simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single a₁]
        · simp [Fintype.sum_prod_type]
        · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ a₁)).elim
      · simp only [ha, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases h1' : a₁ = x
        · subst h1'; simp [ha]
        · simp [h1']
    have hL : hᴴ * h = 1 := by
      ext ⟨b₁, m₁⟩ ⟨b₂, m₂⟩
      have h0 := congrFun (congrFun (hEq1.trans h1.1) ((0, b₁), m₁)) ((0, b₂), m₂)
      simpa [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.one_apply] using h0
    exact ⟨hL, mul_eq_one_comm.mp hL⟩
  have hH_OU : H_Oᴴ * H_O = 1 ∧ H_O * H_Oᴴ = 1 := by
    have hOL' : ((1 : QMat) ⊗ₖ Oᴴ) * ((1 : QMat) ⊗ₖ O) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOL, Matrix.one_kronecker_one]
    have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
    constructor
    · calc H_Oᴴ * H_O = ((1 : QMat) ⊗ₖ Oᴴ) * hᴴ * (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * h * ((1 : QMat) ⊗ₖ O) := by
            simp [H_O, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ Oᴴ) * (hᴴ * h) * ((1 : QMat) ⊗ₖ O) := by rw [hOR']; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hhU.1, Matrix.mul_one, hOL']
    · calc H_O * H_Oᴴ = ((1 : QMat) ⊗ₖ Oᴴ) * h * (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * hᴴ * ((1 : QMat) ⊗ₖ O) := by
            simp [H_O, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ Oᴴ) * (h * hᴴ) * ((1 : QMat) ⊗ₖ O) := by rw [hOR']; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hhU.2, Matrix.mul_one, hOL']
  have hLift : (∃ (σ : Equiv.Perm (BusLabel B)) (C : BusLabel B → QMat),
      ∀ (p q : Qubit) (r j : BusLabel B), H_O (p, r) (q, j) = if r = σ j then C j p q else 0) →
      IsBusMonomialInBasis O (localLiftB h) := by
    rintro ⟨σ, C, hEq⟩
    refine ⟨σ, fun _ => 1, C, fun a₁ b₁ a₂ b₂ r j => ?_⟩
    have hMat : (((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * localLiftB h * ((1 : CMatrix Path Path) ⊗ₖ O))
        ((a₁, b₁), r) ((a₂, b₂), j) = (if a₁ = a₂ then 1 else 0) * H_O (b₁, r) (b₂, j) := by
      simp only [H_O, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
        HeadlineShadowGQFTExclusion.localLiftB_apply, Prod.mk.injEq,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      have hS1 : ∀ (y₁ y₂ : Qubit) (l : BusLabel B),
          (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ k : BusLabel B,
            ((if a₁ = x₁ ∧ b₁ = x₂ then (1 : ℂ) else 0) * star (O k r)) *
              ((if x₁ = y₁ then (1 : ℂ) else 0) * h (x₂, k) (y₂, l))) =
          if a₁ = y₁ then ∑ k : BusLabel B, star (O k r) * h (b₁, k) (y₂, l) else 0 := by
        intro y₁ y₂ l
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₁]
          · by_cases ha : a₁ = y₁ <;> simp [ha]
          · intro x₂ _ hx2; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx2]
          · intro hm; exact (hm (Finset.mem_univ b₁)).elim
        · intro x₁ _ hx1; refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx1]
        · intro hm; exact (hm (Finset.mem_univ a₁)).elim
      simp_rw [hS1]
      rw [Finset.sum_eq_single a₂]
      · rw [Finset.sum_eq_single b₂]
        · by_cases ha : a₁ = a₂
          · subst ha; simp only [↓reduceIte, one_mul, and_self, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
            symm; rw [Finset.sum_eq_single b₂]
            · refine Finset.sum_congr rfl fun l _ => ?_
              simp only [↓reduceIte, one_mul]; congr 1
              rw [Finset.sum_eq_single b₁]
              · simp
              · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
              · intro hm; exact (hm (Finset.mem_univ b₁)).elim
            · intro y _ hy; refine Finset.sum_eq_zero fun l _ => by simp [hy]
            · intro hm; exact (hm (Finset.mem_univ b₂)).elim
          · simp [ha]
        · intro y₂ _ hy2; refine Finset.sum_eq_zero fun l _ => by simp [hy2]
        · intro hm; exact (hm (Finset.mem_univ b₂)).elim
      · intro y₁ _ hy1; refine Finset.sum_eq_zero fun y₂ _ => Finset.sum_eq_zero fun l _ => by simp [hy1]
      · intro hm; exact (hm (Finset.mem_univ a₂)).elim
    rw [hMat, hEq]; by_cases hr : r = σ j <;> simp [hr, Matrix.one_apply]
  apply hLift
  have hColInact : ∀ j : BusLabel B, j ≠ u → j ≠ v →
      ∃ (r_j : BusLabel B) (U_j : QMat), (U_jᴴ * U_j = 1 ∧ U_j * U_jᴴ = 1) ∧
        ∀ (p q : Qubit) (r : BusLabel B), H_O (p, r) (q, j) = if r = r_j then U_j p q else 0 :=
    clockedFull_siteB_inact_col_mono_O ctx hFullB H hH hd hne hKern u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
      g₀ hg₀ hg₀H w₀ W₀ W₁ hw₀_unit hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 hg₀_mono h hh hhH
  have hRowInact : ∀ r : BusLabel B, r ≠ u → r ≠ v →
      ∃ (j_r : BusLabel B) (V_r : QMat), (V_rᴴ * V_r = 1 ∧ V_r * V_rᴴ = 1) ∧
        ∀ (p q : Qubit) (j : BusLabel B), H_O (p, r) (q, j) = if j = j_r then V_r p q else 0 := by
    intro r hru hrv
    have hhH_mem : localLiftB hᴴ ∈ ctx.G := by rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]; exact hhH
    have hhH_adj : (localLiftB hᴴ)ᴴ ∈ ctx.G := by
      rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hh
    obtain ⟨j_r, U_r, hUrU, hEq⟩ := clockedFull_siteB_inact_col_mono_O ctx hFullB H hH hd hne hKern u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
      g₀ hg₀ hg₀H w₀ W₀ W₁ hw₀_unit hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 hg₀_mono hᴴ hhH_mem hhH_adj r hru hrv
    refine ⟨j_r, U_rᴴ, ⟨by simpa using hUrU.2, by simpa using hUrU.1⟩, fun p q j => ?_⟩
    have hH_OH : ((1 : QMat) ⊗ₖ Oᴴ) * hᴴ * ((1 : QMat) ⊗ₖ O) = H_Oᴴ := by
      simp [H_O, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h1 := hEq q p j
    rw [hH_OH, Matrix.conjTranspose_apply] at h1
    have h2 := congrArg star h1; simp only [star_star] at h2
    rw [h2]; by_cases hj : j = j_r <;> simp [hj, Matrix.conjTranspose_apply]
  have hRowFill : ∀ (r j : BusLabel B) (U : QMat), U * Uᴴ = 1 →
      (∀ p q, H_O (p, r) (q, j) = U p q) → ∀ (p q : Qubit) (k : BusLabel B), k ≠ j → H_O (p, r) (q, k) = 0 := by
    intro r j U hUR hEq p q k hkj
    have hSumJ : ∑ q' : Qubit, Complex.normSq (H_O (p, r) (q', j)) = 1 := by
      have h1 := congrFun (congrFun hUR p) p
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hRe := congrArg Complex.re h1
      have hT : ∀ q', (U p q' * star (U p q')).re = Complex.normSq (U p q') := fun q' => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      have hW : ∑ q' : Qubit, Complex.normSq (U p q') = 1 := by simpa [Complex.re_sum, hT] using hRe
      rw [← hW]; refine Finset.sum_congr rfl fun q' _ => by rw [hEq]
    have hRow1 : ∑ q' : Qubit, ∑ l : BusLabel B, Complex.normSq (H_O (p, r) (q', l)) = 1 := by
      have h1 := congrFun (congrFun hH_OU.2 (p, r)) (p, r)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
      have hRe := congrArg Complex.re h1
      have hT : ∀ (q' : Qubit) (l : BusLabel B), (H_O (p, r) (q', l) * star (H_O (p, r) (q', l))).re =
          Complex.normSq (H_O (p, r) (q', l)) := fun q' l => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      simpa [Complex.re_sum, hT] using hRe
    have hRest0 : ∑ q' : Qubit, ∑ l : BusLabel B, (if l = j then 0 else Complex.normSq (H_O (p, r) (q', l))) = 0 := by
      have hSplit : ∑ q' : Qubit, ∑ l : BusLabel B, Complex.normSq (H_O (p, r) (q', l)) =
          (∑ q' : Qubit, Complex.normSq (H_O (p, r) (q', j))) +
          (∑ q' : Qubit, ∑ l : BusLabel B, if l = j then 0 else Complex.normSq (H_O (p, r) (q', l))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]; simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q' _ => Finset.sum_nonneg fun l _ => by
      by_cases hl : l = j <;> simp [hl, Complex.normSq_nonneg])).mp hRest0 q (Finset.mem_univ q)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => by
      by_cases hl : l = j <;> simp [hl, Complex.normSq_nonneg])).mp h0 k (Finset.mem_univ k)
    simp only [hkj, ↓reduceIte] at h1; exact Complex.normSq_eq_zero.mp h1
  have hColFill : ∀ (r j : BusLabel B) (V : QMat), Vᴴ * V = 1 →
      (∀ p q, H_O (p, r) (q, j) = V p q) → ∀ (p q : Qubit) (s : BusLabel B), s ≠ r → H_O (p, s) (q, j) = 0 := by
    intro r j V hVL hEq p q s hsr
    have hSumR : ∑ p' : Qubit, Complex.normSq (H_O (p', r) (q, j)) = 1 := by
      have h1 := congrFun (congrFun hVL q) q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hRe := congrArg Complex.re h1
      have hT : ∀ p', (star (V p' q) * V p' q).re = Complex.normSq (V p' q) := fun p' => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have hW : ∑ p' : Qubit, Complex.normSq (V p' q) = 1 := by simpa [Complex.re_sum, hT] using hRe
      rw [← hW]; refine Finset.sum_congr rfl fun p' _ => by rw [hEq]
    have hCol1 : ∑ p' : Qubit, ∑ l : BusLabel B, Complex.normSq (H_O (p', l) (q, j)) = 1 := by
      have h1 := congrFun (congrFun hH_OU.1 (q, j)) (q, j)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
      have hRe := congrArg Complex.re h1
      have hT : ∀ (p' : Qubit) (l : BusLabel B), (star (H_O (p', l) (q, j)) * H_O (p', l) (q, j)).re =
          Complex.normSq (H_O (p', l) (q, j)) := fun p' l => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      simpa [Complex.re_sum, hT] using hRe
    have hRest0 : ∑ p' : Qubit, ∑ l : BusLabel B, (if l = r then 0 else Complex.normSq (H_O (p', l) (q, j))) = 0 := by
      have hSplit : ∑ p' : Qubit, ∑ l : BusLabel B, Complex.normSq (H_O (p', l) (q, j)) =
          (∑ p' : Qubit, Complex.normSq (H_O (p', r) (q, j))) +
          (∑ p' : Qubit, ∑ l : BusLabel B, if l = r then 0 else Complex.normSq (H_O (p', l) (q, j))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]; congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)]; simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun p' _ => Finset.sum_nonneg fun l _ => by
      by_cases hl : l = r <;> simp [hl, Complex.normSq_nonneg])).mp hRest0 p (Finset.mem_univ p)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => by
      by_cases hl : l = r <;> simp [hl, Complex.normSq_nonneg])).mp h0 s (Finset.mem_univ s)
    simp only [hsr, ↓reduceIte] at h1; exact Complex.normSq_eq_zero.mp h1
  have hAllCols : ∀ j : BusLabel B, ∃ (r_j : BusLabel B) (U_j : QMat),
      (U_jᴴ * U_j = 1 ∧ U_j * U_jᴴ = 1) ∧
      ∀ (p q : Qubit) (r : BusLabel B), H_O (p, r) (q, j) = if r = r_j then U_j p q else 0 := by
    by_cases hExRowUV : ∃ r₁ : BusLabel B, r₁ ≠ u ∧ r₁ ≠ v ∧
        ∃ (p q : Qubit) (j₁ : BusLabel B), (j₁ = u ∨ j₁ = v) ∧ H_O (p, r₁) (q, j₁) ≠ 0
    · obtain ⟨r₁, hr1u, hr1v, p₁, q₁, j₁, hj1_uv, hne1⟩ := hExRowUV
      obtain ⟨j_r1, V₁, hV1U, hR1⟩ := hRowInact r₁ hr1u hr1v
      have hj1_eq : j₁ = j_r1 := by by_contra h0; exact hne1 (by rw [hR1]; simp [h0])
      subst hj1_eq
      have hCol_j1 : ∀ (p q : Qubit) (r : BusLabel B), H_O (p, r) (q, j₁) = if r = r₁ then V₁ p q else 0 := fun p q r => by
        by_cases hr : r = r₁
        · subst hr; simp [hR1]
        · simp [hr]; exact hColFill r₁ j₁ V₁ hV1U.1 (fun a b => by simp [hR1]) p q r hr
      let j₂ : BusLabel B := if j₁ = u then v else u
      have hNotJ2 : ∀ j : BusLabel B, j ≠ j₂ →
          ∃ (r_j : BusLabel B) (U_j : QMat), (U_jᴴ * U_j = 1 ∧ U_j * U_jᴴ = 1) ∧
            ∀ (p q : Qubit) (r : BusLabel B), H_O (p, r) (q, j) = if r = r_j then U_j p q else 0 := by
        intro j hj2
        by_cases hj1 : j = j₁
        · subst hj1; exact ⟨r₁, V₁, hV1U, hCol_j1⟩
        · have hju : j ≠ u := by rcases hj1_uv with rfl | rfl <;> simp [j₂, huv.symm] at hj2 <;> assumption
          have hjv : j ≠ v := by rcases hj1_uv with rfl | rfl <;> simp [j₂, huv.symm] at hj2 <;> assumption
          exact hColInact j hju hjv
      let S_col : Finset (BusLabel B) := Finset.univ.erase j₂
      let f : BusLabel B → BusLabel B := fun j => if hj : j ≠ j₂ then Classical.choose (hNotJ2 j hj) else j₂
      have hf_inj : Set.InjOn f (S_col : Set (BusLabel B)) := by
        intro a₁ ha₁ a₂ ha₂ hEq
        by_contra hne12
        have h1 : a₁ ≠ j₂ := (Finset.mem_erase.mp ha₁).1
        have h2 : a₂ ≠ j₂ := (Finset.mem_erase.mp ha₂).1
        simp only [f, dif_pos h1, dif_pos h2] at hEq
        let U₁ := (Classical.choose_spec (hNotJ2 a₁ h1)).choose
        let U₂ := (Classical.choose_spec (hNotJ2 a₂ h2)).choose
        obtain ⟨hU1U, hG1⟩ := (Classical.choose_spec (hNotJ2 a₁ h1)).choose_spec
        obtain ⟨hU2U, hG2⟩ := (Classical.choose_spec (hNotJ2 a₂ h2)).choose_spec
        have hOrth : U₁ᴴ * U₂ = 0 := by
          ext p q
          have h0 := congrFun (congrFun hH_OU.1 (p, a₁)) (q, a₂)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
            hne12, and_false, ↓reduceIte,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h0
          rw [Matrix.mul_apply, Matrix.zero_apply, ← h0]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (Classical.choose (hNotJ2 a₁ h1))]
          · rw [hG1 x p (Classical.choose (hNotJ2 a₁ h1)), hG2 x q (Classical.choose (hNotJ2 a₁ h1)),
              if_pos rfl, if_pos hEq]; rfl
          · intro r _ hr; rw [hG1 x p r, if_neg hr, star_zero, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hOne : (U₁ᴴ * U₂) * (U₂ᴴ * U₁) = 1 := by
          calc _ = U₁ᴴ * (U₂ * U₂ᴴ) * U₁ := by simp [Matrix.mul_assoc]
            _ = 1 := by rw [hU2U.2, Matrix.mul_one, hU1U.1]
        rw [hOrth, Matrix.zero_mul] at hOne; exact zero_ne_one (congrFun (congrFun hOne 0) 0)
      have hImgCard : (S_col.image f).card = Fintype.card (BusLabel B) - 1 := by
        rw [Finset.card_image_of_injOn hf_inj, Finset.card_erase_of_mem (Finset.mem_univ j₂), Finset.card_univ]
      have hComplNonempty : (Finset.univ \ S_col.image f).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hImgCard]
        have hPos : 0 < Fintype.card (BusLabel B) := Fintype.card_pos_iff.mpr ⟨j₂⟩
        omega
      obtain ⟨r₂, hr₂_mem⟩ := hComplNonempty
      have hr₂_unique : ∀ r : BusLabel B, r ∉ S_col.image f → r = r₂ := by
        intro r hr
        have hCard1 : (Finset.univ \ S_col.image f).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hImgCard]
          have hPos : 0 < Fintype.card (BusLabel B) := Fintype.card_pos_iff.mpr ⟨j₂⟩
          omega
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hCard1
        have h1 : r ∈ ({w} : Finset (BusLabel B)) := hw ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩
        have h2 : r₂ ∈ ({w} : Finset (BusLabel B)) := hw ▸ hr₂_mem
        exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
      have hColJ2_zero : ∀ (p q : Qubit) (r : BusLabel B), r ≠ r₂ → H_O (p, r) (q, j₂) = 0 := by
        intro p q r hr2
        have hr_in : r ∈ S_col.image f := by by_contra h0; exact hr2 (hr₂_unique r h0)
        obtain ⟨k, hkS, hfk⟩ := Finset.mem_image.mp hr_in
        have hk2 : k ≠ j₂ := (Finset.mem_erase.mp hkS).1
        simp only [f, dif_pos hk2] at hfk
        let U_k := (Classical.choose_spec (hNotJ2 k hk2)).choose
        obtain ⟨hUkU, hGk⟩ := (Classical.choose_spec (hNotJ2 k hk2)).choose_spec
        exact hRowFill r k U_k hUkU.2 (fun a b => by rw [hGk a b r, if_pos hfk.symm]) p q j₂ hk2.symm
      let U₂ : QMat := fun p q => H_O (p, r₂) (q, j₂)
      have hU2L : U₂ᴴ * U₂ = 1 := by
        ext p q
        have h1 := congrFun (congrFun hH_OU.1 (p, j₂)) (q, j₂)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
        rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single r₂]
        · rfl
        · intro r _ hr; simp [hColJ2_zero x p r hr]
        · intro hm; exact (hm (Finset.mem_univ r₂)).elim
      intro j
      by_cases hj : j = j₂
      · subst hj; exact ⟨r₂, U₂, ⟨hU2L, mul_eq_one_comm.mp hU2L⟩, fun p q r => by
          by_cases hr : r = r₂
          · subst hr; simp [U₂]
          · simp [hr, hColJ2_zero p q r hr]⟩
      · exact hNotJ2 j hj
    · -- No inactive row receives from `{u, v}` ⇒ `H_O` preserves `{u, v} ⊕ (M \ {u, v})` ⇒ `clockedFull_siteB_blockUV_mono_O`!
      push_neg at hExRowUV
      have hPresUV : ∀ (p q : Qubit) (r j : BusLabel B),
          ((r = u ∨ r = v) ∧ j ≠ u ∧ j ≠ v ∨ (j = u ∨ j = v) ∧ r ≠ u ∧ r ≠ v) →
          H_O (p, r) (q, j) = 0 := by
        intro p q r j hCase
        rcases hCase with ⟨hr, hju, hjv⟩ | ⟨hj, hru, hrv⟩
        · obtain ⟨r_j, U_j, hUjU, hEq⟩ := hColInact j hju hjv
          by_cases hrr : r = r_j
          · subst hrr
            exfalso
            have hBD := siteGate_blockDiag_uv H_Oᴴ ⟨by simpa using hH_OU.2, by simpa using hH_OU.1⟩ u v huv
              (fun a b s k hs hku hkv => by
                have h0 := hExRowUV k hku hkv b a s hs
                simpa [Matrix.conjTranspose_apply] using congrArg star h0)
            have hAll0 : ∀ a b : Qubit, U_j a b = 0 := fun a b => by
              have h0' := hBD b a j r hju hjv hr
              have h1' : H_O (a, r) (b, j) = 0 := by simpa [Matrix.conjTranspose_apply] using congrArg star h0'
              have h2' := hEq a b r
              simp only [↓reduceIte] at h2'
              exact h2'.symm.trans h1'
            have hZ : U_j = 0 := by ext a b; exact hAll0 a b
            have hId := hUjU.1; rw [hZ, Matrix.mul_zero] at hId
            exact zero_ne_one (congrFun (congrFun hId 0) 0)
          · rw [hEq p q r, if_neg hrr]
        · exact hExRowUV r hru hrv p q j hj
      have hMono := clockedFull_siteB_blockUV_mono_O ctx hFullA hFullB H hH hKern u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
        g₀ hg₀ hg₀H w₀ W₀ W₁ hw₀_unit hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 hg₀_mono h hh hhH hPresUV
      -- Complete columns `u` and `v` from `hMono` (`A₀ = 0 ∨ A₁ = 0`) + `hPresUV` + unitarity of `H_O`!
      intro j
      by_cases hju : j = u
      · subst j
        rcases hMono with hA0 | hA1
        · -- `H_O (·, u) (·, u) = 0` ⇒ column `u` is supported ONLY on row `v`!
          let U_u : QMat := fun p q => H_O (p, v) (q, u)
          have hColU : ∀ (p q : Qubit) (r : BusLabel B), H_O (p, r) (q, u) = if r = v then U_u p q else 0 := by
            intro p q r
            by_cases hrv : r = v
            · subst r; simp [U_u]
            · simp only [hrv, ↓reduceIte]
              by_cases hru : r = u
              · subst r; exact congrFun (congrFun hA0 p) q
              · exact hPresUV p q r u (Or.inr ⟨Or.inl rfl, hru, hrv⟩)
          have hUuL : U_uᴴ * U_u = 1 := by
            ext p q
            have h1 := congrFun (congrFun hH_OU.1 (p, u)) (q, u)
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
            rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single v]
            · rfl
            · intro r _ hr; simp [hColU x p r, hr]
            · intro hm; exact (hm (Finset.mem_univ v)).elim
          exact ⟨v, U_u, ⟨hUuL, mul_eq_one_comm.mp hUuL⟩, hColU⟩
        · -- `H_O (·, u) (·, v) = 0` ⇒ row `u` is supported ONLY on column `u` (unitary!) ⇒ column `u` is supported ONLY on row `u`!
          let U_u : QMat := fun p q => H_O (p, u) (q, u)
          have hRowU : ∀ (p q : Qubit) (k : BusLabel B), H_O (p, u) (q, k) = if k = u then U_u p q else 0 := by
            intro p q k
            by_cases hku : k = u
            · subst k; simp [U_u]
            · simp only [hku, ↓reduceIte]
              by_cases hkv : k = v
              · subst k; exact congrFun (congrFun hA1 p) q
              · exact hPresUV p q u k (Or.inl ⟨Or.inl rfl, hku, hkv⟩)
          have hUuR : U_u * U_uᴴ = 1 := by
            ext p q
            have h1 := congrFun (congrFun hH_OU.2 (p, u)) (q, u)
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
            rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single u]
            · rfl
            · intro k _ hk; simp [hRowU p x k, hk]
            · intro hm; exact (hm (Finset.mem_univ u)).elim
          have hUuL : U_uᴴ * U_u = 1 := mul_eq_one_comm.mp hUuR
          exact ⟨u, U_u, ⟨hUuL, hUuR⟩, fun p q r => by
            by_cases hr : r = u
            · subst r; simp [U_u]
            · simp [hr]; exact hColFill u u U_u hUuL (fun _ _ => rfl) p q r hr⟩
      · by_cases hjv : j = v
        · subst j
          rcases hMono with hA0 | hA1
          · -- `H_O (·, u) (·, u) = 0` ⇒ row `u` is supported ONLY on column `v` (unitary!) ⇒ column `v` is supported ONLY on row `u`!
            let U_v : QMat := fun p q => H_O (p, u) (q, v)
            have hRowU : ∀ (p q : Qubit) (k : BusLabel B), H_O (p, u) (q, k) = if k = v then U_v p q else 0 := by
              intro p q k
              by_cases hkv : k = v
              · subst k; simp [U_v]
              · simp only [hkv, ↓reduceIte]
                by_cases hku : k = u
                · subst k; exact congrFun (congrFun hA0 p) q
                · exact hPresUV p q u k (Or.inl ⟨Or.inl rfl, hku, hkv⟩)
            have hUvR : U_v * U_vᴴ = 1 := by
              ext p q
              have h1 := congrFun (congrFun hH_OU.2 (p, u)) (q, u)
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
                Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
              rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single v]
              · rfl
              · intro k _ hk; simp [hRowU p x k, hk]
              · intro hm; exact (hm (Finset.mem_univ v)).elim
            have hUvL : U_vᴴ * U_v = 1 := mul_eq_one_comm.mp hUvR
            exact ⟨u, U_v, ⟨hUvL, hUvR⟩, fun p q r => by
              by_cases hr : r = u
              · subst r; simp [U_v]
              · simp [hr]; exact hColFill u v U_v hUvL (fun _ _ => rfl) p q r hr⟩
          · -- `H_O (·, u) (·, v) = 0` ⇒ column `v` is supported ONLY on row `v`!
            let U_v : QMat := fun p q => H_O (p, v) (q, v)
            have hColV : ∀ (p q : Qubit) (r : BusLabel B), H_O (p, r) (q, v) = if r = v then U_v p q else 0 := by
              intro p q r
              by_cases hrv : r = v
              · subst r; simp [U_v]
              · simp only [hrv, ↓reduceIte]
                by_cases hru : r = u
                · subst r; exact congrFun (congrFun hA1 p) q
                · exact hPresUV p q r v (Or.inr ⟨Or.inr rfl, hru, hrv⟩)
            have hUvL : U_vᴴ * U_v = 1 := by
              ext p q
              have h1 := congrFun (congrFun hH_OU.1 (p, v)) (q, v)
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
                Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
              rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single v]
              · rfl
              · intro r _ hr; simp [hColV x p r, hr]
              · intro hm; exact (hm (Finset.mem_univ v)).elim
            exact ⟨v, U_v, ⟨hUvL, mul_eq_one_comm.mp hUvL⟩, hColV⟩
        · exact hColInact j hju hjv
  -- Package `hAllCols` into a permutation `σ` and unitary family `C`:
  let σ_fn : BusLabel B → BusLabel B := fun j => Classical.choose (hAllCols j)
  have hσ_inj : Function.Injective σ_fn := by
    intro j₁ j₂ hEq
    by_contra hne12
    let U₁ := (Classical.choose_spec (hAllCols j₁)).choose
    let U₂ := (Classical.choose_spec (hAllCols j₂)).choose
    obtain ⟨hU1U, hG1⟩ := (Classical.choose_spec (hAllCols j₁)).choose_spec
    obtain ⟨hU2U, hG2⟩ := (Classical.choose_spec (hAllCols j₂)).choose_spec
    have hOrth : U₁ᴴ * U₂ = 0 := by
      ext p q
      have h0 := congrFun (congrFun hH_OU.1 (p, j₁)) (q, j₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
        hne12, and_false, ↓reduceIte,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h0
      rw [Matrix.mul_apply, Matrix.zero_apply, ← h0]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (σ_fn j₁)]
      · rw [hG1 x p (σ_fn j₁), hG2 x q (σ_fn j₁), if_pos rfl, if_pos hEq]; rfl
      · intro r _ hr; rw [hG1 x p r, if_neg hr, star_zero, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hOne : (U₁ᴴ * U₂) * (U₂ᴴ * U₁) = 1 := by
      calc _ = U₁ᴴ * (U₂ * U₂ᴴ) * U₁ := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hU2U.2, Matrix.mul_one, hU1U.1]
    rw [hOrth, Matrix.zero_mul] at hOne; exact zero_ne_one (congrFun (congrFun hOne 0) 0)
  let σ : Equiv.Perm (BusLabel B) := Equiv.ofBijective σ_fn (Finite.injective_iff_bijective.mp hσ_inj)
  let C : BusLabel B → QMat := fun j => (Classical.choose_spec (hAllCols j)).choose
  exact ⟨σ, C, fun p q r j => (Classical.choose_spec (hAllCols j)).choose_spec.2 p q r⟩

/-- **COMPLETE REGIME-1 BRANCH B CLOSURE (`iggi_a_clockedFull_branchB_ppt`, ZERO `r_op = 4`, ZERO `hNoCross`):**
For EVERY `QuantumContext B` with `HasClockedFullSliceA ctx ∧ HasClockedFullSliceB ctx` and
ANY single-edge `H` (`IsSingleEdge H`, BOTH same-order `u.1 = v.1` AND cross-order `u.1 ≠ v.1`!),
`terminalMatter ctx ρ.matrix` is UNCONDITIONALLY PPT for EVERY mediator state `ρ`! -/
theorem iggi_a_clockedFull_branchB_ppt (ctx : QuantumContext B)
    (hFullA : HasClockedFullSliceA ctx) (hFullB : HasClockedFullSliceB ctx)
    (wordLetters : List (LocalLetter B))
    (hLettersMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G ∧ l.toMatrixᴴ ∈ ctx.G)
    (hCirc : localCircuit wordLetters = ctx.T)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (Ktilde : Matter) (f : BusLabel B → ℂ)
    (hCmpFull : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hSE_ex : IsSingleEdge H) (ρ : Density (BusLabel B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  obtain ⟨u, v, huv, hSE⟩ := hSE_ex
  have hAnchorA : ∀ (ctx' : QuantumContext B),
      HasClockedFullSliceA ctx' → HasClockedFullSliceB ctx' →
      ∀ (wl : List (LocalLetter B)),
        (∀ l ∈ wl, l.toMatrix ∈ ctx'.G ∧ l.toMatrixᴴ ∈ ctx'.G) →
        localCircuit wl = ctx'.T →
        (∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔ (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        ∀ (g₀ : SiteGate B) (a₀ r₀ : BusLabel B) (p₀ q₀ : Qubit),
          localLiftA g₀ ∈ ctx'.G → (localLiftA g₀)ᴴ ∈ ctx'.G →
          (r₀ = u ∨ r₀ = v) → a₀ ≠ u → a₀ ≠ v → g₀ (p₀, r₀) (q₀, a₀) ≠ 0 →
          (Classification.partialTranspose (terminalMatter ctx' ρ.matrix)).PosSemidef := by
    intro ctx' hFA hFB wl hMem hC hK g₀ a₀ r₀ p₀ q₀ hg₀ hg₀H hr₀ ha₀u ha₀v hne0
    have hInact_a0 : ∀ b : BusLabel B, H a₀ b = 0 := fun b => by
      by_contra h0; rcases hSE a₀ b h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ha₀u rfl
      · exact ha₀v rfl
    obtain ⟨w₀, W₀, hw₀U, hW₀L, hg₀_col, hClique⟩ :=
      clockedFullA_inactive_product_and_clique ctx' hFA H hH hK g₀ hg₀ hg₀H a₀ hInact_a0
    have hw₀_r0 : w₀ r₀ ≠ 0 := fun h0 => hne0 (by rw [hg₀_col, h0, zero_mul])
    have hw₀_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → w₀ k = 0 := fun k hku hkv => by
      have hkr0 : k ≠ r₀ := by rcases hr₀ with rfl | rfl <;> assumption
      have hHkr0 : H k r₀ = 0 := by
        by_contra h0; rcases hSE k r₀ h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hku rfl
        · exact hkv rfl
      rcases hClique k r₀ hkr0 hHkr0 with h1 | h2
      · exact h1
      · exact (hw₀_r0 h2).elim
    let O := singleEdgeBasisO u v w₀
    have ⟨hOL, hOR⟩ := singleEdgeBasisO_unitary u v huv w₀ hw₀U hw₀_supp
    obtain ⟨σ₀, U₀_fn, hU₀U, hg₀_mono⟩ :=
      clockedFullA_siteA_isBusMonomialInBasis_O ctx' hFA H hH hK u v a₀ huv ha₀u ha₀v hSE g₀ hg₀ hg₀H
        w₀ W₀ hw₀U hw₀_supp hW₀L hg₀_col g₀ hg₀ hg₀H
    have hσ0_a0 : σ₀ a₀ = u := by
      have hW0_ne : ∃ p q : Qubit, W₀ p q ≠ 0 := by
        by_contra h0; push_neg at h0
        have hZ : W₀ = 0 := by ext p q; exact h0 p q
        rw [hZ, Matrix.mul_zero] at hW₀L; exact zero_ne_one (congrFun (congrFun hW₀L 0) 0)
      obtain ⟨p, q, hWpq⟩ := hW0_ne
      have hVal : (((1 : QMat) ⊗ₖ Oᴴ) * g₀ * ((1 : QMat) ⊗ₖ O)) (p, u) (q, a₀) = W₀ p q := by
        have h1 : (((1 : QMat) ⊗ₖ Oᴴ) * g₀ * ((1 : QMat) ⊗ₖ O)) (p, u) (q, a₀) =
            (((1 : QMat) ⊗ₖ Oᴴ) * g₀) (p, u) (q, a₀) := by
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          rw [Finset.sum_eq_single q]
          · rw [Finset.sum_eq_single a₀]
            · simp [O, singleEdgeBasisO, ha₀u, ha₀v]
            · intro k _ hk; simp [O, singleEdgeBasisO, ha₀u, ha₀v, hk]
            · intro hm; exact (hm (Finset.mem_univ a₀)).elim
          · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ q)).elim
        rw [h1]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_eq_single p]
        · simp only [↓reduceIte, one_mul, hg₀_col, O, singleEdgeBasisO]
          trans (∑ s : BusLabel B, star (w₀ s) * w₀ s) * W₀ p q
          · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
          · have h1' : ∑ s : BusLabel B, star (w₀ s) * w₀ s = 1 := by simpa [dotProduct, Pi.star_apply] using hw₀U
            rw [h1', one_mul]
        · intro x _ hx; refine Finset.sum_eq_zero fun s _ => by simp [Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ p)).elim
      have h2 := hg₀_mono p q u a₀; rw [hVal] at h2
      by_contra hne_u
      have hne_u' : u ≠ σ₀ a₀ := fun h => hne_u h.symm
      simp [hne_u'] at h2; exact hWpq h2
    let c₁ : BusLabel B := σ₀.symm v
    have hc₁a₀ : c₁ ≠ a₀ := by
      rintro h; apply huv
      calc u = σ₀ a₀ := hσ0_a0.symm
        _ = σ₀ c₁ := by rw [h]
        _ = v := σ₀.apply_symm_apply v
    let W₁ : QMat := U₀_fn c₁
    have hW₁L : W₁ᴴ * W₁ = 1 := (hU₀U c₁).1
    have hg₀_c1 : ∀ (p q : Qubit) (r : BusLabel B),
        (g₀ * ((1 : QMat) ⊗ₖ O)) (p, r) (q, c₁) = O r v * W₁ p q := fun p q r => by
      have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
      let G₀_O : SiteGate B := ((1 : QMat) ⊗ₖ Oᴴ) * g₀ * ((1 : QMat) ⊗ₖ O)
      have hAssoc : g₀ * ((1 : QMat) ⊗ₖ O) = ((1 : QMat) ⊗ₖ O) * G₀_O := by
        calc _ = (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * (g₀ * ((1 : QMat) ⊗ₖ O)) := by rw [hOR', Matrix.one_mul]
          _ = _ := by simp [G₀_O, Matrix.mul_assoc]
      rw [hAssoc]
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single v]
        · dsimp only [G₀_O, O]; rw [hg₀_mono p q v c₁]; simp [c₁, W₁]
        · intro s _ hs; dsimp only [G₀_O, O]; rw [hg₀_mono p q s c₁]; simp [c₁, hs]
        · intro hm; exact (hm (Finset.mem_univ v)).elim
      · intro x _ hx; refine Finset.sum_eq_zero fun s _ => by simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ p)).elim
    have hMonoPack : ∃ (σ₀' : Equiv.Perm (BusLabel B)) (U₀' : BusLabel B → QMat),
        (∀ j, (U₀' j)ᴴ * U₀' j = 1 ∧ U₀' j * (U₀' j)ᴴ = 1) ∧
        σ₀' a₀ = u ∧ σ₀' c₁ = v ∧ U₀' c₁ = W₁ ∧
        ∀ (p q : Qubit) (r j : BusLabel B),
          (((1 : QMat) ⊗ₖ (singleEdgeBasisO u v w₀)ᴴ) * g₀ * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀))
            (p, r) (q, j) = if r = σ₀' j then U₀' j p q else 0 :=
      ⟨σ₀, U₀_fn, hU₀U, hσ0_a0, σ₀.apply_symm_apply v, rfl, hg₀_mono⟩
    have hAllMono : ∀ l ∈ wl, IsBusMonomialInBasis O l.toMatrix := by
      intro l hl
      cases l with
      | siteA g =>
        obtain ⟨σ, U_fn, _, hEq⟩ := clockedFullA_siteA_isBusMonomialInBasis_O ctx' hFA H hH hK u v a₀ huv ha₀u ha₀v hSE
          g₀ hg₀ hg₀H w₀ W₀ hw₀U hw₀_supp hW₀L hg₀_col g (hMem _ hl).1 (hMem _ hl).2
        refine ⟨σ, U_fn, fun _ => 1, fun a₁ b₁ a₂ b₂ r j => ?_⟩
        have hMat : (((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * localLiftA g * ((1 : CMatrix Path Path) ⊗ₖ O))
            ((a₁, b₁), r) ((a₂, b₂), j) =
            (if b₁ = b₂ then 1 else 0) * (((1 : QMat) ⊗ₖ Oᴴ) * g * ((1 : QMat) ⊗ₖ O)) (a₁, r) (a₂, j) := by
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
            HeadlineShadowGQFTExclusion.localLiftA_apply, Prod.mk.injEq,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          have hS1 : ∀ (y₁ y₂ : Qubit) (l : BusLabel B),
              (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ k : BusLabel B,
                ((if a₁ = x₁ ∧ b₁ = x₂ then (1 : ℂ) else 0) * star (O k r)) *
                  ((if x₂ = y₂ then (1 : ℂ) else 0) * g (x₁, k) (y₁, l))) =
              if b₁ = y₂ then ∑ k : BusLabel B, star (O k r) * g (a₁, k) (y₁, l) else 0 := by
            intro y₁ y₂ l
            rw [Finset.sum_eq_single a₁]
            · rw [Finset.sum_eq_single b₁]
              · by_cases hb : b₁ = y₂ <;> simp [hb]
              · intro x₂ _ hx2; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx2]
              · intro hm; exact (hm (Finset.mem_univ b₁)).elim
            · intro x₁ _ hx1; refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx1]
            · intro hm; exact (hm (Finset.mem_univ a₁)).elim
          simp_rw [hS1]
          rw [Finset.sum_eq_single a₂]
          · rw [Finset.sum_eq_single b₂]
            · by_cases hb : b₁ = b₂
              · subst hb; simp only [↓reduceIte, one_mul, and_self, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
                symm; rw [Finset.sum_eq_single a₂]
                · refine Finset.sum_congr rfl fun l _ => ?_
                  simp only [↓reduceIte, one_mul]; congr 1
                  rw [Finset.sum_eq_single a₁]
                  · simp
                  · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
                  · intro hm; exact (hm (Finset.mem_univ a₁)).elim
                · intro y _ hy; refine Finset.sum_eq_zero fun l _ => by simp [hy]
                · intro hm; exact (hm (Finset.mem_univ a₂)).elim
              · simp [hb]
            · intro y₂ _ hy2; refine Finset.sum_eq_zero fun l _ => by simp [hy2]
            · intro hm; exact (hm (Finset.mem_univ b₂)).elim
          · intro y₁ _ hy1; refine Finset.sum_eq_zero fun y₂ _ => Finset.sum_eq_zero fun l _ => by simp [hy1]
          · intro hm; exact (hm (Finset.mem_univ a₂)).elim
        dsimp only [LocalLetter.toMatrix]; rw [hMat, hEq]
        by_cases hr : r = σ j <;> simp [hr, Matrix.one_apply, mul_comm]
      | siteB h =>
        exact clockedFull_siteB_isBusMonomialInBasis_O ctx' hFA hFB H hH hd hne hK u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
          g₀ hg₀ hg₀H w₀ W₀ W₁ hw₀U hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 hMonoPack h (hMem _ hl).1 (hMem _ hl).2
    have hTMono : IsBusMonomialInBasis O ctx'.T := hC ▸ isBusMonomialInBasis_localCircuit O hOL hOR wl hAllMono
    exact ppt_of_isBusMonomialInBasis ctx' O hOL hOR hTMono ρ
  by_cases hExInact : ∃ l ∈ wordLetters, ∃ (x y : Path) (r a : BusLabel B),
      (r = u ∨ r = v) ∧ a ≠ u ∧ a ≠ v ∧ l.toMatrix (x, r) (y, a) ≠ 0
  · obtain ⟨l₀, hl₀, ⟨a₁, b₁⟩, ⟨a₂, b₂⟩, r₀, a₀, hr₀, ha₀u, ha₀v, hne0⟩ := hExInact
    cases l₀ with
    | siteA g₀ =>
      have hg₀_ne : g₀ (a₁, r₀) (a₂, a₀) ≠ 0 := by
        intro h0; apply hne0; simp [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_apply, h0]
      exact hAnchorA ctx hFullA hFullB wordLetters hLettersMem hCirc hKern
        g₀ a₀ r₀ a₁ a₂ (hLettersMem _ hl₀).1 (hLettersMem _ hl₀).2 hr₀ ha₀u ha₀v hg₀_ne
    | siteB h₀ =>
      have hh₀_ne : h₀ (b₁, r₀) (b₂, a₀) ≠ 0 := by
        intro h0; apply hne0; simp [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_apply, h0]
      let swapLetter : LocalLetter B → LocalLetter B := fun l =>
        match l with
        | .siteA g => .siteB g
        | .siteB h => .siteA h
      let wlSw : List (LocalLetter B) := wordLetters.map swapLetter
      have hSwMat : ∀ l : LocalLetter B, (swapLetter l).toMatrix = swapWholeMatrix l.toMatrix := fun l => by
        cases l with
        | siteA g =>
          ext ⟨⟨p₁, q₁⟩, m₁⟩ ⟨⟨p₂, q₂⟩, m₂⟩
          simp [swapLetter, LocalLetter.toMatrix, swapWholeMatrix, swapWholeEquiv,
            HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply]
        | siteB h =>
          ext ⟨⟨p₁, q₁⟩, m₁⟩ ⟨⟨p₂, q₂⟩, m₂⟩
          simp [swapLetter, LocalLetter.toMatrix, swapWholeMatrix, swapWholeEquiv,
            HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply]
      have hMemSw : ∀ l ∈ wlSw, l.toMatrix ∈ ctx.swap.G ∧ l.toMatrixᴴ ∈ ctx.swap.G := by
        intro l hl
        obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
        rw [hSwMat l']
        have hSwInv : swapWholeMatrix (swapWholeMatrix l'.toMatrix) = l'.toMatrix := by
          ext ⟨⟨a, b⟩, m⟩ ⟨⟨c, d⟩, n⟩
          simp [swapWholeMatrix, swapWholeEquiv]
        have h1 : swapWholeMatrix l'.toMatrix ∈ ctx.swap.G := by
          change ctx.G (swapWholeMatrix (swapWholeMatrix l'.toMatrix))
          rw [hSwInv]; exact (hLettersMem l' hl').1
        exact ⟨h1, ctx.swap.hG_adj _ h1⟩
      have hCircSw : localCircuit wlSw = ctx.swap.T := by
        have hMap : ∀ ws : List (LocalLetter B), localCircuit (ws.map swapLetter) = swapWholeMatrix (localCircuit ws) := by
          intro ws; induction ws with
          | nil =>
            ext ⟨⟨p₁, q₁⟩, m₁⟩ ⟨⟨p₂, q₂⟩, m₂⟩
            simp only [List.map_nil, localCircuit, swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply,
              Equiv.prodCongr_apply, Equiv.prodComm_apply, Equiv.refl_apply, Prod.map_apply, Prod.swap_prod_mk,
              Matrix.one_apply, Prod.mk.injEq]
            by_cases hp : p₁ = p₂ <;> by_cases hq : q₁ = q₂ <;> by_cases hm : m₁ = m₂ <;> simp [hp, hq, hm]
          | cons l tl ih =>
            simp only [List.map_cons]
            change localCircuit (tl.map swapLetter) * (swapLetter l).toMatrix =
              swapWholeMatrix (localCircuit tl * l.toMatrix)
            rw [ih, hSwMat l]
            ext ⟨⟨p₁, q₁⟩, m₁⟩ ⟨⟨p₂, q₂⟩, m₂⟩
            simp only [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply, Matrix.mul_apply,
              Equiv.prodCongr_apply, Equiv.prodComm_apply, Equiv.refl_apply, Prod.map_apply, Prod.swap_prod_mk,
              Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
            rw [Finset.sum_comm]
        rw [hMap, hCirc]; rfl
      have hFullASw : HasClockedFullSliceA ctx.swap := hFullB
      have hFullBSw : HasClockedFullSliceB ctx.swap := by
        intro c₁ c₂
        have hEq : clockedSliceSpanA ctx.swap.swap c₁ c₂ = clockedSliceSpanA ctx c₁ c₂ := by
          unfold clockedSliceSpanA
          have hOm : ctx.swap.swap.ω.matrix = ctx.ω.matrix := by
            ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
            simp [QuantumContext.swap, Density.reindex]
          have hLA : ctx.swap.swap.LA = ctx.LA := rfl
          rw [hOm, hLA]
        rw [hEq]; exact hFullA c₁ c₂
      have hh₀Sw : localLiftA h₀ ∈ ctx.swap.G := ctx_swap_liftA_mem ctx h₀ (hLettersMem _ hl₀).1
      have hPPTSw := hAnchorA ctx.swap hFullASw hFullBSw wlSw hMemSw hCircSw (ctx_swap_kern ctx H hKern)
        h₀ a₀ r₀ b₁ b₂ hh₀Sw (ctx.swap.hG_adj _ hh₀Sw) hr₀ ha₀u ha₀v hh₀_ne
      -- Transfer PPT back from `ctx.swap` (`swapPathMatrix (terminalMatter ctx ρ.matrix)`) to `ctx`!
      have hTermSw : terminalMatter ctx.swap ρ.matrix = swapPathMatrix (terminalMatter ctx ρ.matrix) := by
        ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
        simp only [terminalMatter, partialTraceRight, swapPathMatrix, Matrix.submatrix_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, QuantumContext.swap, swapWholeMatrix,
          swapWholeEquiv, Density.reindex, Equiv.prodCongr_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
          Equiv.refl_apply, Prod.map_apply, Prod.swap_prod_mk,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ =>
          Finset.sum_congr rfl fun k₂ _ => ?_
        congr 1; rw [Finset.sum_comm]
      rw [hTermSw] at hPPTSw
      have hPTBack : Classification.partialTranspose (terminalMatter ctx ρ.matrix) =
          (swapPathMatrix (Classification.partialTranspose (swapPathMatrix (terminalMatter ctx ρ.matrix))))ᵀ := by
        ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
        simp [Classification.partialTranspose, swapPathMatrix]
      rw [hPTBack]
      apply Matrix.PosSemidef.transpose
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hPPTSw ⊢
      refine ⟨by
        rw [Matrix.IsHermitian]; ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
        simpa [swapPathMatrix, Matrix.conjTranspose_apply] using congrFun (congrFun hPPTSw.1.eq (q₁, p₁)) (q₂, p₂),
        fun v => ?_⟩
      let v' : Path → ℂ := fun p => v (p.2, p.1)
      have hQ := hPPTSw.2 v'
      have hEq : star v ⬝ᵥ (swapPathMatrix (Classification.partialTranspose (swapPathMatrix (terminalMatter ctx ρ.matrix)))).mulVec v =
          star v' ⬝ᵥ (Classification.partialTranspose (swapPathMatrix (terminalMatter ctx ρ.matrix))).mulVec v' := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, swapPathMatrix, Matrix.submatrix_apply,
          Equiv.prodComm_apply, Prod.swap_prod_mk, v',
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1; rw [Finset.sum_comm]
      rwa [hEq]
  · exfalso
    push_neg at hExInact
    exact iggi_a_singleEdge_noInact_false ctx wordLetters hLettersMem hCirc H hH hd hne hKern
      Ktilde f hCmpFull ⟨u, v, huv, hSE⟩ (fun u' v' huv' hHu'v' l hl x y r a hr hau' hav' => by
        rcases hSE u' v' hHu'v' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hExInact l hl x y r a hr hau' hav'
        · exact hExInact l hl x y r a hr.symm hav' hau')

end ClockedBranchBClose

/-! ## Section 3: Open Lemma 0A — Multi-Edge Zero-Transfer & All-`NoActiveOffDiag` Closure (ZERO `hNoCross`) -/

section ClockedBranchAZeroTransferClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **ONE-LINE ZERO-TRANSFER THEOREM ACROSS ARBITRARY MIXED/CROSS-ORDER EDGES (ZERO `hNoCross`):**
Under `HasClockedFullSliceA ctx`, if `localLiftA g ∈ ctx.G` and `E : QMat` has vanishing active
off-diagonal `(gᴴ * (E ⊗ₖ 1) * g) (p, i₂) (q, j₂) = 0` on ONE active edge `H i₂ j₂ ≠ 0`, then
`(gᴴ * (E ⊗ₖ 1) * g) (p, i₁) (q, j₁) = 0` on **EVERY** active edge `H i₁ j₁ ≠ 0` — even across
different order pairs `(i₁.1, j₁.1) ≠ (i₂.1, j₂.1)` and even when `LA 0, LA 1` are involutions! -/
theorem iggi_a_clockedFullA_edge_zero_transfer (ctx : QuantumContext B)
    (hFullA : HasClockedFullSliceA ctx)
    (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (E : QMat)
    {i₁ j₁ i₂ j₂ : BusLabel B} (hH1 : H i₁ j₁ ≠ 0) (hH2 : H i₂ j₂ ≠ 0)
    (hZero2 : ∀ p q : Qubit, (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (p, i₂) (q, j₂) = 0) :
    ∀ p q : Qubit, (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (p, i₁) (q, j₁) = 0 := by
  have hij1 : i₁ ≠ j₁ := fun h => hH1 (h ▸ hd i₁)
  have hij2 : i₂ ≠ j₂ := fun h => hH2 (h ▸ hd i₂)
  let X_bal : BusMat B :=
    H i₂ j₂ • Matrix.single j₁ i₁ (1 : ℂ) - H i₁ j₁ • Matrix.single j₂ i₂ (1 : ℂ)
  have hXbal_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X_bal := by
    rw [hKern]
    refine ⟨fun k => ?_, ?_⟩
    · simp only [X_bal, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      have h1 : ¬ (j₁ = k ∧ i₁ = k) := fun ⟨a, b⟩ => hij1 (b.trans a.symm)
      have h2 : ¬ (j₂ = k ∧ i₂ = k) := fun ⟨a, b⟩ => hij2 (b.trans a.symm)
      simp [h1, h2]
    · simp only [X_bal, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
      ring
  -- Helper: Alice readout trace identity for `partialTraceRight (localLiftA g * (M ⊗ₖ Matrix.single j i 1) * (localLiftA g)ᴴ)`:
  let Bmat : BusLabel B → BusLabel B → QMat := fun i j y x =>
    (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (y, i) (x, j)
  have hReadout (M : Matter) (j i : BusLabel B) (b₁ b₂ : Qubit) :
      (∑ a₁ : Qubit, ∑ a₂ : Qubit,
        E a₂ a₁ * partialTraceRight (localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)
          (a₁, b₁) (a₂, b₂)) =
      (Bmat i j * siteASlice M b₁ b₂).trace := by
    have hEntry (a₁ a₂ : Qubit) :
        partialTraceRight (localLiftA g * (M ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ)
          (a₁, b₁) (a₂, b₂) =
        ∑ r : BusLabel B, ∑ x₁ : Qubit, ∑ y₁ : Qubit,
          g (a₁, r) (x₁, j) * M (x₁, b₁) (y₁, b₂) * star (g (a₂, r) (y₁, i)) := by
      simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.single_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      refine Finset.sum_congr rfl fun r _ => ?_
      trans ∑ y₁ : Qubit, (∑ x₁ : Qubit, g (a₁, r) (x₁, j) * M (x₁, b₁) (y₁, b₂)) * star (g (a₂, r) (y₁, i))
      · refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_eq_single b₂]
        · rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, one_mul, and_true]
            congr 1
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_eq_single b₁]
            · rw [Finset.sum_eq_single j]
              · simp
              · intro m _ hm; simp [Ne.symm hm]
              · intro hm; exact (hm (Finset.mem_univ j)).elim
            · intro x₂ _ hx₂; refine Finset.sum_eq_zero fun m _ => by simp [Ne.symm hx₂]
            · intro hm; exact (hm (Finset.mem_univ b₁)).elim
          · intro l _ hl
            have h0 : (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ m : BusLabel B,
                ((if b₁ = x₂ then (1 : ℂ) else 0) * g (a₁, r) (x₁, m)) * (M (x₁, x₂) (y₁, b₂) * if j = m ∧ i = l then 1 else 0)) = 0 :=
              Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm hl]
            rw [h0, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ i)).elim
        · intro y₂ _ hy₂
          refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hy₂]
        · intro hm; exact (hm (Finset.mem_univ b₂)).elim
      · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    simp_rw [hEntry]
    have hBmat (y₁ x₁ : Qubit) :
        Bmat i j y₁ x₁ = ∑ r : BusLabel B, ∑ a₁ : Qubit, ∑ a₂ : Qubit,
          star (g (a₂, r) (y₁, i)) * E a₂ a₁ * g (a₁, r) (x₁, j) := by
      simp only [Bmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      trans ∑ a₁ : Qubit, (∑ a₂ : Qubit, star (g (a₂, r) (y₁, i)) * E a₂ a₁) * g (a₁, r) (x₁, j)
      · refine Finset.sum_congr rfl fun a₁ _ => ?_
        congr 1
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single r]
        · refine Finset.sum_congr rfl fun a₂ _ => by simp
        · intro s _ hs; refine Finset.sum_eq_zero fun a₂ _ => by simp [hs]
        · intro hm; exact (hm (Finset.mem_univ r)).elim
      · refine Finset.sum_congr rfl fun a₁ _ => by rw [Finset.sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, siteASlice, hBmat]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc ∑ a₁ : Qubit, ∑ a₂ : Qubit, ∑ r : BusLabel B, ∑ x₁ : Qubit, ∑ y₁ : Qubit,
          E a₂ a₁ * (g (a₁, r) (x₁, j) * M (x₁, b₁) (y₁, b₂) * star (g (a₂, r) (y₁, i)))
        = ∑ y₁ : Qubit, ∑ x₁ : Qubit, ∑ r : BusLabel B, ∑ a₁ : Qubit, ∑ a₂ : Qubit,
          star (g (a₂, r) (y₁, i)) * E a₂ a₁ * g (a₁, r) (x₁, j) * M (x₁, b₁) (y₁, b₂) := by
            simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = _ := rfl
  -- Helper for `D_mat * (ω ⊗ₖ X_bal) * D_matᴴ` where `D_mat = D^s` or `(D^s)ᴴ`:
  have hConjEval (LA' LB' : Qubit → QMat)
      (hDmem : (∑ c : Qubit, (LA' c ⊗ₖ LB' c) ⊗ₖ orderProj (B := B) c) ∈ ctx.G)
      (hLBU : ∀ c : Qubit, (LB' c)ᴴ * LB' c = 1 ∧ LB' c * (LB' c)ᴴ = 1) :
      ∀ b₁ b₂ : Qubit, (Bmat i₁ j₁ * (LA' j₁.1 * siteASlice ctx.ω.matrix b₁ b₂ * (LA' i₁.1)ᴴ)).trace = 0 := by
    let D' : Gate B := ∑ c : Qubit, (LA' c ⊗ₖ LB' c) ⊗ₖ orderProj (B := B) c
    have hD'_app (p₁ p₂ : Path) (m₁ m₂ : BusLabel B) :
        D' (p₁, m₁) (p₂, m₂) = if m₁ = m₂ then (LA' m₁.1 ⊗ₖ LB' m₁.1) p₁ p₂ else 0 := by
      simp only [D', Matrix.kroneckerMap_apply, orderProj, Fin.sum_univ_two]
      by_cases hm : m₁ = m₂
      · subst hm
        have h01 : (0 : Qubit) ≠ 1 := by decide
        obtain ⟨o₁, b₁⟩ := m₁
        fin_cases o₁ <;> simp [h01, h01.symm]
      · simp [hm]
    have hSingle (j i : BusLabel B) :
        D' * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * D'ᴴ =
          ((LA' j.1 ⊗ₖ LB' j.1) * ctx.ω.matrix * (LA' i.1 ⊗ₖ LB' i.1)ᴴ) ⊗ₖ Matrix.single j i (1 : ℂ) := by
      ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
        hD'_app, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
      by_cases hm1 : j = m₁
      · subst hm1
        by_cases hm2 : i = m₂
        · subst hm2
          simp only [↓reduceIte, and_self, mul_one]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte, and_self, mul_one]
            · intro k _ hk; simp [Ne.symm hk]
            · intro hm; exact (hm (Finset.mem_univ j)).elim
          · intro l _ hl
            have h0 : (∑ x : Path, ∑ k : BusLabel B,
                (if j = k then LA' j.1 p₁.1 x.1 * LB' j.1 p₁.2 x.2 else 0) * (ctx.ω.matrix x y * if j = k ∧ i = l then 1 else 0)) = 0 :=
              Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hl]
            rw [h0, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ i)).elim
        · simp only [hm2, and_false, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun l _ => ?_
          by_cases hlm : m₂ = l
          · subst hlm
            have h0 : (∑ x : Path, ∑ k : BusLabel B,
                (if j = k then LA' j.1 p₁.1 x.1 * LB' j.1 p₁.2 x.2 else 0) * (ctx.ω.matrix x y * if j = k ∧ i = m₂ then 1 else 0)) = 0 :=
              Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => by simp [hm2]
            rw [h0, zero_mul]
          · simp [hlm]
      · simp only [hm1, false_and, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun l _ => ?_
        have h0 : (∑ x : Path, ∑ k : BusLabel B,
            (if m₁ = k then LA' m₁.1 p₁.1 x.1 * LB' m₁.1 p₁.2 x.2 else 0) * (ctx.ω.matrix x y * if j = k ∧ i = l then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => by
            by_cases hk : m₁ = k
            · subst hk; simp [hm1]
            · simp [hk]
        rw [h0, zero_mul]
    have hUG : localLiftA g * D' ∈ ctx.G := ctx.hG_mul _ hg _ hDmem
    have hAnn0 : partialTraceRight ((localLiftA g * D') * (ctx.ω.matrix ⊗ₖ X_bal) * (localLiftA g * D')ᴴ) = 0 :=
      (ctx.hAnn _ hUG X_bal hXbal_ker).1
    have hDecomp :
        (localLiftA g * D') * (ctx.ω.matrix ⊗ₖ X_bal) * (localLiftA g * D')ᴴ =
        H i₂ j₂ • (localLiftA g * (((LA' j₁.1 ⊗ₖ LB' j₁.1) * ctx.ω.matrix * (LA' i₁.1 ⊗ₖ LB' i₁.1)ᴴ) ⊗ₖ Matrix.single j₁ i₁ (1 : ℂ)) * (localLiftA g)ᴴ) -
        H i₁ j₁ • (localLiftA g * (((LA' j₂.1 ⊗ₖ LB' j₂.1) * ctx.ω.matrix * (LA' i₂.1 ⊗ₖ LB' i₂.1)ᴴ) ⊗ₖ Matrix.single j₂ i₂ (1 : ℂ)) * (localLiftA g)ᴴ) := by
      have hK : ctx.ω.matrix ⊗ₖ X_bal =
          H i₂ j₂ • (ctx.ω.matrix ⊗ₖ Matrix.single j₁ i₁ (1 : ℂ)) -
          H i₁ j₁ • (ctx.ω.matrix ⊗ₖ Matrix.single j₂ i₂ (1 : ℂ)) := by
        ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
        simp only [X_bal, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hTerm (j i : BusLabel B) :
          (localLiftA g * D') * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g * D')ᴴ =
          localLiftA g * (((LA' j.1 ⊗ₖ LB' j.1) * ctx.ω.matrix * (LA' i.1 ⊗ₖ LB' i.1)ᴴ) ⊗ₖ Matrix.single j i (1 : ℂ)) * (localLiftA g)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        calc (localLiftA g * D') * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * (D'ᴴ * (localLiftA g)ᴴ)
            = localLiftA g * (D' * (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) * D'ᴴ) * (localLiftA g)ᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hSingle j i]
      rw [hK, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        hTerm j₁ i₁, hTerm j₂ i₂]
    have hPTR0 : ∀ p₁ p₂ : Path,
        H i₂ j₂ * partialTraceRight (localLiftA g * (((LA' j₁.1 ⊗ₖ LB' j₁.1) * ctx.ω.matrix * (LA' i₁.1 ⊗ₖ LB' i₁.1)ᴴ) ⊗ₖ Matrix.single j₁ i₁ (1 : ℂ)) * (localLiftA g)ᴴ) p₁ p₂ -
        H i₁ j₁ * partialTraceRight (localLiftA g * (((LA' j₂.1 ⊗ₖ LB' j₂.1) * ctx.ω.matrix * (LA' i₂.1 ⊗ₖ LB' i₂.1)ᴴ) ⊗ₖ Matrix.single j₂ i₂ (1 : ℂ)) * (localLiftA g)ᴴ) p₁ p₂ = 0 := by
      intro p₁ p₂
      have h0 := congrFun (congrFun hAnn0 p₁) p₂
      rw [hDecomp] at h0
      simpa only [partialTraceRight, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Matrix.zero_apply] using h0
    have hTr0 (b₁' b₂' : Qubit) :
        (Bmat i₁ j₁ * siteASlice ((LA' j₁.1 ⊗ₖ LB' j₁.1) * ctx.ω.matrix * (LA' i₁.1 ⊗ₖ LB' i₁.1)ᴴ) b₁' b₂').trace = 0 := by
      have hSum0 : ∑ a₁ : Qubit, ∑ a₂ : Qubit, E a₂ a₁ *
          (H i₂ j₂ * partialTraceRight (localLiftA g * (((LA' j₁.1 ⊗ₖ LB' j₁.1) * ctx.ω.matrix * (LA' i₁.1 ⊗ₖ LB' i₁.1)ᴴ) ⊗ₖ Matrix.single j₁ i₁ (1 : ℂ)) * (localLiftA g)ᴴ) (a₁, b₁') (a₂, b₂') -
           H i₁ j₁ * partialTraceRight (localLiftA g * (((LA' j₂.1 ⊗ₖ LB' j₂.1) * ctx.ω.matrix * (LA' i₂.1 ⊗ₖ LB' i₂.1)ᴴ) ⊗ₖ Matrix.single j₂ i₂ (1 : ℂ)) * (localLiftA g)ᴴ) (a₁, b₁') (a₂, b₂')) = 0 :=
        Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => by rw [hPTR0, mul_zero]
      have hSplit :
          H i₂ j₂ * (Bmat i₁ j₁ * siteASlice ((LA' j₁.1 ⊗ₖ LB' j₁.1) * ctx.ω.matrix * (LA' i₁.1 ⊗ₖ LB' i₁.1)ᴴ) b₁' b₂').trace -
          H i₁ j₁ * (Bmat i₂ j₂ * siteASlice ((LA' j₂.1 ⊗ₖ LB' j₂.1) * ctx.ω.matrix * (LA' i₂.1 ⊗ₖ LB' i₂.1)ᴴ) b₁' b₂').trace = 0 := by
        rw [← hReadout _ j₁ i₁ b₁' b₂', ← hReadout _ j₂ i₂ b₁' b₂']
        rw [← hSum0]
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> (refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring)
      have hB2 : Bmat i₂ j₂ = 0 := by ext y x; exact hZero2 y x
      rw [hB2, Matrix.zero_mul, Matrix.trace_zero, mul_zero, sub_zero] at hSplit
      exact (mul_eq_zero.mp hSplit).resolve_left hH2
    -- Un-conjugate Bob's unitaries `LB' j₁.1` and `(LB' i₁.1)ᴴ` using `(hLBU _).1`:
    intro b₁ b₂
    have hSliceComb :
        LA' j₁.1 * siteASlice ctx.ω.matrix b₁ b₂ * (LA' i₁.1)ᴴ =
        ∑ c₁ : Qubit, ∑ c₂ : Qubit, ((LB' j₁.1)ᴴ b₁ c₁ * LB' i₁.1 c₂ b₂) •
          siteASlice ((LA' j₁.1 ⊗ₖ LB' j₁.1) * ctx.ω.matrix * (LA' i₁.1 ⊗ₖ LB' i₁.1)ᴴ) c₁ c₂ := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, siteASlice, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      have hRHS :
          (∑ c₁ : Qubit, ∑ c₂ : Qubit, star (LB' j₁.1 c₁ b₁) * LB' i₁.1 c₂ b₂ *
            ∑ u₁ : Qubit, ∑ u₂ : Qubit,
              (∑ v₁ : Qubit, ∑ v₂ : Qubit, LA' j₁.1 x v₁ * LB' j₁.1 c₁ v₂ * ctx.ω.matrix (v₁, v₂) (u₁, u₂)) *
                (star (LB' i₁.1 c₂ u₂) * star (LA' i₁.1 y u₁))) =
          ∑ u₁ : Qubit, ∑ u₂ : Qubit, ∑ v₁ : Qubit, ∑ v₂ : Qubit,
            LA' j₁.1 x v₁ * ctx.ω.matrix (v₁, v₂) (u₁, u₂) * star (LA' i₁.1 y u₁) *
              ((LB' j₁.1)ᴴ * LB' j₁.1) b₁ v₂ * ((LB' i₁.1)ᴴ * LB' i₁.1) u₂ b₂ := by
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
        simp only [Fin.sum_univ_two]; ring
      simp_rw [star_mul]
      rw [hRHS, (hLBU j₁.1).1, (hLBU i₁.1).1]
      simp only [Matrix.one_apply, Fin.sum_univ_two]
      fin_cases b₁ <;> fin_cases b₂ <;> simp <;> ring
    rw [hSliceComb, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun c₁ _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun c₂ _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hTr0 c₁ c₂, mul_zero]
  -- Apply `Submodule.span_induction` on `clockedSliceSpanA ctx j₁.1 i₁.1`:
  have hDpow : ∀ s : ℕ, sharedTemporalOp (B := B) ctx.LA ctx.LB ^ s ∈ ctx.G := by
    intro s; induction s with
    | zero => simpa using ctx.hG_one
    | succ n ih => rw [pow_succ]; exact ctx.hG_mul _ ih _ ctx.hD_mem
  have hL0 : ∀ M : QMat, (Bmat i₁ j₁ * M).trace = 0 := by
    intro M
    have hMem : M ∈ clockedSliceSpanA ctx j₁.1 i₁.1 := by rw [hFullA j₁.1 i₁.1]; trivial
    rw [clockedSliceSpanA] at hMem
    refine Submodule.span_induction (p := fun X _ => (Bmat i₁ j₁ * X).trace = 0) ?_ ?_ ?_ ?_ hMem
    · rintro _ (⟨s, b₁, b₂, rfl⟩ | ⟨s, b₁, b₂, rfl⟩)
      · have hDs : (∑ c : Qubit, ((ctx.LA c ^ s) ⊗ₖ (ctx.LB c ^ s)) ⊗ₖ orderProj (B := B) c) ∈ ctx.G := by
          have hEq : (∑ c : Qubit, ((ctx.LA c ^ s) ⊗ₖ (ctx.LB c ^ s)) ⊗ₖ orderProj (B := B) c) =
              sharedTemporalOp (B := B) ctx.LA ctx.LB ^ s := by
            ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
            rw [sharedTemporalOp_pow_apply_f]
            simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply, Fin.sum_univ_two]
            by_cases hm : m₁ = m₂
            · subst hm
              have h01 : (0 : Qubit) ≠ 1 := by decide
              obtain ⟨o₁, b₁'⟩ := m₁
              fin_cases o₁ <;> simp [h01, h01.symm]
            · simp [hm]
          rw [hEq]; exact hDpow s
        exact hConjEval (fun c => ctx.LA c ^ s) (fun c => ctx.LB c ^ s) hDs
          (fun c => unitary_pow_qmat _ (ctx.hLB_unit c) s) b₁ b₂
      · have hDsH : (∑ c : Qubit, (((ctx.LA c ^ s)ᴴ) ⊗ₖ ((ctx.LB c ^ s)ᴴ)) ⊗ₖ orderProj (B := B) c) ∈ ctx.G := by
          have hEq : (∑ c : Qubit, (((ctx.LA c ^ s)ᴴ) ⊗ₖ ((ctx.LB c ^ s)ᴴ)) ⊗ₖ orderProj (B := B) c) =
              (sharedTemporalOp (B := B) ctx.LA ctx.LB ^ s)ᴴ := by
            ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
            rw [Matrix.conjTranspose_apply, sharedTemporalOp_pow_apply_f]
            simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply, Fin.sum_univ_two]
            by_cases hm : m₁ = m₂
            · subst hm
              have h01 : (0 : Qubit) ≠ 1 := by decide
              obtain ⟨o₁, b₁'⟩ := m₁
              fin_cases o₁ <;> simp [h01, h01.symm, Matrix.conjTranspose_apply, star_mul, mul_comm]
            · simp [hm, Ne.symm hm]
          rw [hEq]; exact ctx.hG_adj _ (hDpow s)
        have hRes := hConjEval (fun c => (ctx.LA c ^ s)ᴴ) (fun c => (ctx.LB c ^ s)ᴴ) hDsH
          (fun c => ⟨by simpa using (unitary_pow_qmat _ (ctx.hLB_unit c) s).2,
                     by simpa using (unitary_pow_qmat _ (ctx.hLB_unit c) s).1⟩) b₁ b₂
        simpa only [Matrix.conjTranspose_conjTranspose] using hRes
    · simp
    · intro X Y _ _ hX hY; rw [Matrix.mul_add, Matrix.trace_add, hX, hY, add_zero]
    · intro c X _ hX; rw [Matrix.mul_smul, Matrix.trace_smul, hX, smul_zero]
  have hBZ : Bmat i₁ j₁ = 0 := eq_zero_of_trace_mul_conjTranspose_eq_zero (Bmat i₁ j₁) (hL0 (Bmat i₁ j₁)ᴴ)
  intro p q
  exact congrFun (congrFun hBZ p) q

omit [Nonempty B] in
/-- Unitary `SiteGate` with pairwise orthogonal bus-column subspaces on ALL distinct `i ≠ j`
factors as `U (p, r) (q, i) = W r i * V i p q` with `W` and every `V i` unitary. -/
private lemma siteGate_product_factor_of_all_colVec_orth
    (U : SiteGate B) (hUL : Uᴴ * U = 1) (_hUR : U * Uᴴ = 1)
    (hOrth : ∀ i j : BusLabel B, i ≠ j → ∀ p q x y : Qubit,
      ∑ r : BusLabel B, star (U (p, r) (x, i)) * U (q, r) (y, j) = 0) :
    ∃ (W : BusMat B) (V : BusLabel B → QMat),
      (Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧
      (∀ i : BusLabel B, (V i)ᴴ * V i = 1 ∧ V i * (V i)ᴴ = 1) ∧
      ∀ (p q : Qubit) (r i : BusLabel B), U (p, r) (q, i) = W r i * V i p q := by
  have hOrthSub : ∀ i ∈ (Finset.univ : Finset (BusLabel B)), ∀ j ∈ (Finset.univ : Finset (BusLabel B)),
      i ≠ j → ∀ u ∈ colBusSpace U i, ∀ v ∈ colBusSpace U j, star u ⬝ᵥ v = 0 := by
    intro i _ j _ hij u hu v hv
    refine Submodule.span_induction (p := fun u _ => star u ⬝ᵥ v = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨⟨p₁, x₁⟩, rfl⟩
      refine Submodule.span_induction (p := fun v _ => star (fun r => U (p₁, r) (x₁, i)) ⬝ᵥ v = 0)
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨⟨p₂, x₂⟩, rfl⟩; exact hOrth i j hij p₁ p₂ x₁ x₂
      · simp
      · intro w₁ w₂ _ _ h₁ h₂; rw [dotProduct_add, h₁, h₂, add_zero]
      · intro c w _ hw; rw [dotProduct_smul, hw, smul_zero]
    · simp
    · intro w₁ w₂ _ _ h₁ h₂; rw [star_add, add_dotProduct, h₁, h₂, add_zero]
    · intro c w _ hw; rw [star_smul, smul_dotProduct, hw, smul_zero]
  have hGe1 : ∀ i : BusLabel B, 1 ≤ Module.finrank ℂ (colBusSpace U i) := by
    intro i
    have hUnit0 := congrFun (congrFun hUL (0, i)) (0, i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hUnit0
    have hNe0 : ∃ p : Qubit, ∃ r : BusLabel B, U (p, r) (0, i) ≠ 0 := by
      by_contra hall; push_neg at hall
      have h0 : (∑ y : Qubit × BusLabel B, star (U y (0, i)) * U y (0, i)) = 0 :=
        Finset.sum_eq_zero fun ⟨p, r⟩ _ => by rw [hall p r, mul_zero]
      rw [h0] at hUnit0; exact zero_ne_one hUnit0
    obtain ⟨p₀, r₀, hp₀⟩ := hNe0
    have hMem : (fun r : BusLabel B => U (p₀, r) (0, i)) ∈ colBusSpace U i :=
      Submodule.subset_span ⟨(p₀, 0), rfl⟩
    have hVecNe : (⟨fun r => U (p₀, r) (0, i), hMem⟩ : colBusSpace U i) ≠ 0 := fun h0 =>
      hp₀ (congrFun (congrArg Subtype.val h0) r₀)
    have hNontriv : Nontrivial (colBusSpace U i) := ⟨⟨_, 0, hVecNe⟩⟩
    exact Module.finrank_pos.nat_succ_le
  have hSumLe : ∑ i : BusLabel B, Module.finrank ℂ (colBusSpace U i) ≤ Fintype.card (BusLabel B) := by
    have h1 := finrank_sum_le_of_pairwise_orth Finset.univ (colBusSpace U) hOrthSub
    simpa [Module.finrank_pi] using h1
  have hEq1 : ∀ i : BusLabel B, Module.finrank ℂ (colBusSpace U i) = 1 := by
    have hSumEq : ∑ i : BusLabel B, Module.finrank ℂ (colBusSpace U i) = ∑ _i : BusLabel B, 1 := by
      apply le_antisymm
      · simpa using hSumLe
      · exact Finset.sum_le_sum fun i _ => hGe1 i
    intro i
    by_contra hne1
    have hGt : 1 < Module.finrank ℂ (colBusSpace U i) := lt_of_le_of_ne (hGe1 i) (Ne.symm hne1)
    have hStrict : ∑ j : BusLabel B, 1 < ∑ j : BusLabel B, Module.finrank ℂ (colBusSpace U j) :=
      Finset.sum_lt_sum (fun j _ => hGe1 j) ⟨i, Finset.mem_univ i, hGt⟩
    omega
  have hCol (i : BusLabel B) : ∃ (w : BusLabel B → ℂ) (V_i : QMat),
      star w ⬝ᵥ w = 1 ∧ (V_iᴴ * V_i = 1 ∧ V_i * V_iᴴ = 1) ∧
      ∀ p q r, U (p, r) (q, i) = w r * V_i p q := by
    obtain ⟨w, hwMem, hwUnit, hwSpan⟩ : ∃ w : BusLabel B → ℂ, w ∈ colBusSpace U i ∧ star w ⬝ᵥ w = 1 ∧
        ∀ v ∈ colBusSpace U i, ∃ c : ℂ, v = c • w := by
      have hPos : 0 < Module.finrank ℂ (colBusSpace U i) := by rw [hEq1 i]; exact Nat.one_pos
      obtain ⟨⟨v₀, hv₀Mem⟩, hv₀Ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPos
      have hNormPos : 0 < (∑ r : BusLabel B, Complex.normSq (v₀ r)) := by
        have hEx : ∃ r : BusLabel B, v₀ r ≠ 0 := by
          by_contra hall; push_neg at hall; apply hv₀Ne; apply Subtype.ext; ext r; exact hall r
        obtain ⟨r₀, hr₀⟩ := hEx
        exact Finset.sum_pos' (fun r _ => Complex.normSq_nonneg _) ⟨r₀, Finset.mem_univ r₀, Complex.normSq_pos.mpr hr₀⟩
      let nrm : ℝ := Real.sqrt (∑ r : BusLabel B, Complex.normSq (v₀ r))
      have hnrmPos : 0 < nrm := Real.sqrt_pos.mpr hNormPos
      let w : BusLabel B → ℂ := ((nrm : ℂ)⁻¹) • v₀
      have hwMem : w ∈ colBusSpace U i := Submodule.smul_mem _ _ hv₀Mem
      have hwUnit : star w ⬝ᵥ w = 1 := by
        have hS : ∑ r : BusLabel B, star (v₀ r) * v₀ r = ((∑ r : BusLabel B, Complex.normSq (v₀ r) : ℝ) : ℂ) := by
          push_cast; refine Finset.sum_congr rfl fun r _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]
        calc star w ⬝ᵥ w = (star ((nrm : ℂ)⁻¹) * (nrm : ℂ)⁻¹) * (∑ r : BusLabel B, star (v₀ r) * v₀ r) := by
              simp only [dotProduct, w, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
          _ = 1 := by
              rw [hS, star_inv₀, Complex.star_def, Complex.conj_ofReal]
              have hSq : ((nrm : ℂ) * (nrm : ℂ)) = ((∑ r : BusLabel B, Complex.normSq (v₀ r) : ℝ) : ℂ) := by
                exact_mod_cast Real.mul_self_sqrt (le_of_lt hNormPos)
              have hnrmC : (nrm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnrmPos)
              rw [← hSq]; field_simp [hnrmC]
      have hwNe : (⟨w, hwMem⟩ : colBusSpace U i) ≠ 0 := fun h0 => by
        have h1 : w = 0 := congrArg Subtype.val h0
        rw [h1] at hwUnit; simp at hwUnit
      have hTop : Submodule.span ℂ ({(⟨w, hwMem⟩ : colBusSpace U i)} : Set (colBusSpace U i)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_singleton hwNe, hEq1 i]
      refine ⟨w, hwMem, hwUnit, fun v hv => ?_⟩
      have hMemSp : (⟨v, hv⟩ : colBusSpace U i) ∈ Submodule.span ℂ ({(⟨w, hwMem⟩ : colBusSpace U i)} : Set _) := by
        rw [hTop]; trivial
      rw [Submodule.mem_span_singleton] at hMemSp
      obtain ⟨c, hc⟩ := hMemSp
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
    let V_i : QMat := fun p q => star w ⬝ᵥ (fun r => U (p, r) (q, i))
    have hEq : ∀ p q r, U (p, r) (q, i) = w r * V_i p q := by
      intro p q r
      obtain ⟨c, hc⟩ := hwSpan (fun s => U (p, s) (q, i)) (Submodule.subset_span ⟨(p, q), rfl⟩)
      have hcVal : V_i p q = c := by
        simp only [V_i, hc, dotProduct_smul, hwUnit, smul_eq_mul, mul_one]
      rw [hcVal]
      have hr := congrFun hc r
      simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using hr
    have hVL : V_iᴴ * V_i = 1 := by
      ext q₁ q₂
      have hU := congrFun (congrFun hUL (q₁, i)) (q₂, i)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at hU ⊢
      have hF : (∑ p : Qubit, ∑ r : BusLabel B, star (U (p, r) (q₁, i)) * U (p, r) (q₂, i)) =
          (star w ⬝ᵥ w) * (∑ p : Qubit, star (V_i p q₁) * V_i p q₂) := by
        simp_rw [hEq, star_mul, dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by ring
      rw [hF, hwUnit, one_mul] at hU
      exact hU
    have hVR : V_i * V_iᴴ = 1 := mul_eq_one_comm.mp hVL
    exact ⟨w, V_i, hwUnit, ⟨hVL, hVR⟩, hEq⟩
  let W : BusMat B := fun r i => (hCol i).choose r
  let V : BusLabel B → QMat := fun i => (hCol i).choose_spec.choose
  have hVU : ∀ i : BusLabel B, (V i)ᴴ * V i = 1 ∧ V i * (V i)ᴴ = 1 := fun i => (hCol i).choose_spec.choose_spec.2.1
  have hFac : ∀ p q r i, U (p, r) (q, i) = W r i * V i p q := fun p q r i => (hCol i).choose_spec.choose_spec.2.2 p q r
  have hWL : Wᴴ * W = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact (hCol i).choose_spec.choose_spec.1
    · simp only [hij, ↓reduceIte]
      have hViNe : ∃ p₁ q₁ : Qubit, V i p₁ q₁ ≠ 0 := by
        by_contra h; push_neg at h
        have h1 := congrFun (congrFun (hVU i).1 0) 0
        simp [Matrix.mul_apply, h] at h1
      have hVjNe : ∃ p₂ q₂ : Qubit, V j p₂ q₂ ≠ 0 := by
        by_contra h; push_neg at h
        have h1 := congrFun (congrFun (hVU j).1 0) 0
        simp [Matrix.mul_apply, h] at h1
      obtain ⟨p₁, q₁, hp₁⟩ := hViNe
      obtain ⟨p₂, q₂, hp₂⟩ := hVjNe
      have h0 := hOrth i j hij p₁ p₂ q₁ q₂
      simp_rw [hFac, star_mul] at h0
      have hF : (star (V i p₁ q₁) * V j p₂ q₂) * (∑ r : BusLabel B, star (W r i) * W r j) = 0 := by
        rw [Finset.mul_sum, ← h0]; refine Finset.sum_congr rfl fun r _ => by ring
      exact (mul_eq_zero.mp hF).resolve_left (mul_ne_zero (star_ne_zero.mpr hp₁) hp₂)
  have hWR : W * Wᴴ = 1 := mul_eq_one_comm.mp hWL
  exact ⟨W, V, ⟨hWL, hWR⟩, hVU, hFac⟩

/-- **MULTI-EDGE `NoActiveOffDiag` ⇒ `PreservesDiag` (ZERO `hNoCross`, ARBITRARY MIXED/CROSS ORDERS):**
Under `HasClockedFullSliceA ctx` and `¬ IsSingleEdge H`, if `localLiftA g ∈ ctx.G` and `localLiftA gᴴ ∈ ctx.G`
has vanishing active off-diagonal `(g * (E ⊗ₖ 1) * gᴴ) (p, i₀) (q, j₀) = 0` on ONE active edge `H i₀ j₀ ≠ 0`
(for all `E, p, q`), then `PreservesDiag (localLiftA g)` holds unconditionally! -/
theorem iggi_a_clockedFullA_preservesDiag_of_no_activeOffDiag (ctx : QuantumContext B)
    (hFullA : HasClockedFullSliceA ctx)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNotSE : ¬ IsSingleEdge H)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hgH : localLiftA gᴴ ∈ ctx.G)
    {i₀ j₀ : BusLabel B} (hH0 : H i₀ j₀ ≠ 0)
    (hZeroOne : ∀ (E : QMat) (p q : Qubit), (g * (E ⊗ₖ (1 : BusMat B)) * gᴴ) (p, i₀) (q, j₀) = 0) :
    PreservesDiag (localLiftA g) := by
  have hgU : gᴴ * g = 1 ∧ g * gᴴ = 1 := by
    have hU := ctx.hG_unit (localLiftA g) hg
    have hL : gᴴ * g = 1 := by
      ext ⟨p₁, r₁⟩ ⟨p₂, r₂⟩
      have hE := congrFun (congrFun hU.1 ((p₁, 0), r₁)) ((p₂, 0), r₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
        HeadlineShadowGQFTExclusion.localLiftA_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at hE ⊢
      have hS : (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ m : BusLabel B,
          star ((if x₂ = 0 then (1 : ℂ) else 0) * g (x₁, m) (p₁, r₁)) *
            ((if x₂ = 0 then (1 : ℂ) else 0) * g (x₁, m) (p₂, r₂))) =
          ∑ x₁ : Qubit, ∑ m : BusLabel B, star (g (x₁, m) (p₁, r₁)) * g (x₁, m) (p₂, r₂) := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_eq_single (0 : Qubit)]
        · simp
        · intro x₂ _ hx₂; refine Finset.sum_eq_zero fun m _ => by simp [hx₂]
        · intro hm; exact (hm (Finset.mem_univ (0 : Qubit))).elim
      rw [hS] at hE
      simpa only [and_true] using hE
    exact ⟨hL, mul_eq_one_comm.mp hL⟩
  have hAllOrth : ∀ i j : BusLabel B, i ≠ j → ∀ a b p q : Qubit,
      ∑ r : BusLabel B, star (gᴴ (a, r) (p, i)) * gᴴ (b, r) (q, j) = 0 := by
    intro i j hij a b p q
    by_cases hHij : H i j = 0
    · have hHji : H j i = 0 := by
        have hEq := congrFun (congrFun hH.eq j) i
        simp only [Matrix.conjTranspose_apply] at hEq
        rw [← hEq, hHij, star_zero]
      have hC := clockedFullSlice_nonedge_colVec_orth_A ctx H hKern gᴴ hgH j i hij.symm hHij
        (hFullA j.1 i.1) b a q p
      simpa only [mul_comm] using hC
    · have hTr := iggi_a_clockedFullA_edge_zero_transfer ctx hFullA H hd hKern gᴴ hgH
        (Matrix.single a b (1 : ℂ)) hHij hH0 (fun p' q' => by
          simpa only [Matrix.conjTranspose_conjTranspose] using hZeroOne (Matrix.single a b 1) p' q') p q
      rw [← hTr]
      symm
      simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.single_apply, Matrix.one_apply, Matrix.conjTranspose_apply, star_star,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single r]
          · simp
          · intro s _ hs; simp [hs]
          · intro hm; exact (hm (Finset.mem_univ r)).elim
        · intro x _ hx; refine Finset.sum_eq_zero fun s _ => by simp [Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ a)).elim
      · intro x _ hx
        refine Finset.sum_eq_zero fun r _ => ?_
        have h0 : (∑ y : Qubit, ∑ s : BusLabel B, g (p, i) (y, s) * ((if a = y ∧ b = x then (1 : ℂ) else 0) * if s = r then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun s _ => by simp [Ne.symm hx]
        rw [h0, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ b)).elim
  obtain ⟨W', V', ⟨hW'L, hW'R⟩, hV'U, hgH_fac⟩ :=
    siteGate_product_factor_of_all_colVec_orth gᴴ
      (by simpa using hgU.2) (by simpa using hgU.1) hAllOrth
  have hg_eq : ∀ (a_q p : Qubit) (r i : BusLabel B), g (a_q, r) (p, i) = star (W' i r) * (V' r)ᴴ a_q p := fun a_q p r i => by
    calc g (a_q, r) (p, i) = star (gᴴ (p, i) (a_q, r)) := by simp [Matrix.conjTranspose_apply]
      _ = star (W' i r * V' r p a_q) := by rw [hgH_fac]
      _ = star (W' i r) * (V' r)ᴴ a_q p := by simp [star_mul, Matrix.conjTranspose_apply, mul_comm]
  have hTr1 : ∑ p : Qubit, marginalA ctx.ω.matrix p p = 1 := by
    have h1 := ctx.ω.trace_one
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h1
    exact h1
  have hM_rank1 : ∀ r j i : BusLabel B,
      compressedEffect ctx.ω.matrix (localLiftA g) r j i = star (W'ᴴ r j) * W'ᴴ r i := by
    intro r j i
    simp only [compressedEffect_localLiftA_apply, hg_eq, star_mul, star_star]
    have hRHS : star (W'ᴴ r j) * W'ᴴ r i = W' j r * star (W' i r) := by simp [Matrix.conjTranspose_apply]
    rw [hRHS]
    calc ∑ a_q : Qubit, ∑ p : Qubit, ∑ q : Qubit,
            marginalA ctx.ω.matrix p q * (star ((V' r)ᴴ a_q q) * W' j r) * (star (W' i r) * (V' r)ᴴ a_q p)
        = W' j r * star (W' i r) * ∑ p : Qubit, ∑ q : Qubit,
            marginalA ctx.ω.matrix p q * ((V' r) * (V' r)ᴴ) q p := by
              rw [Finset.mul_sum]
              trans ∑ p : Qubit, ∑ q : Qubit, ∑ a_q : Qubit,
                  marginalA ctx.ω.matrix p q * (star ((V' r)ᴴ a_q q) * W' j r) * (star (W' i r) * (V' r)ᴴ a_q p)
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
              · refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_star, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a_q _ => by ring
      _ = W' j r * star (W' i r) := by
              rw [(hV'U r).2]
              have hS : ∑ p : Qubit, ∑ q : Qubit, marginalA ctx.ω.matrix p q * (1 : QMat) q p = 1 := by
                have hIn : ∀ p : Qubit, ∑ q : Qubit, marginalA ctx.ω.matrix p q * (1 : QMat) q p =
                    marginalA ctx.ω.matrix p p := fun p => by
                  rw [Finset.sum_eq_single p]
                  · simp
                  · intro q _ hqp; simp [hqp]
                  · intro hm; exact (hm (Finset.mem_univ p)).elim
                simp_rw [hIn]; exact hTr1
              rw [hS, mul_one]
  have hRowSH : ∀ r : BusLabel B, InSH H (fun j i => star (W'ᴴ r j) * W'ᴴ r i) := fun r => by
    have hEq : (fun j i => star (W'ᴴ r j) * W'ᴴ r i) = compressedEffect ctx.ω.matrix (localLiftA g) r := by
      ext j i; exact (hM_rank1 r j i).symm
    rw [hEq]
    exact compressedEffect_localLiftA_inSH ctx H hH hd hne hKern g hg r
  have hW'H_L : (W'ᴴ)ᴴ * W'ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hW'R
  have hMono := orthonormal_basis_inSH_monomial_of_not_singleEdge H hH hd hNotSE W'ᴴ hW'H_L hRowSH
  have hW_row : ∀ r i₁ i₂ : BusLabel B, W' i₁ r ≠ 0 → W' i₂ r ≠ 0 → i₁ = i₂ := by
    intro r i₁ i₂ h1 h2
    by_contra hne12
    have h0 := hMono r i₁ i₂ hne12
    simp only [Matrix.conjTranspose_apply, star_star] at h0
    exact mul_ne_zero h1 (star_ne_zero.mpr h2) h0
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ r i₁ i₂ h1 ⟨a₃, b₃⟩ ⟨a₄, b₄⟩ h2
  have hW1 : W' i₁ r ≠ 0 := fun h0 => h1 (by simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hg_eq, h0])
  have hW2 : W' i₂ r ≠ 0 := fun h0 => h2 (by simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hg_eq, h0])
  exact hW_row r i₁ i₂ hW1 hW2

/-- **COMPLETE MULTI-EDGE ALL-`NoActiveOffDiag` CONTRADICTION (ZERO `hNoCross`, ARBITRARY MIXED/CROSS ORDERS):**
Under `HasClockedFullSliceA ctx ∧ HasClockedFullSliceB ctx` and `¬ IsSingleEdge H` (arbitrary mixed/cross
orders and arbitrary vertex degrees!), if every letter `l ∈ wordLetters` has vanishing active off-diagonal
on at least ONE active edge `(i₀, j₀)` of `H`, then `PreservesDiag ctx.T`, contradicting `false_of_preservesDiag`! -/
theorem iggi_a_clockedFull_notSingleEdge_allNoActiveOffDiag_false (ctx : QuantumContext B)
    (hFullA : HasClockedFullSliceA ctx) (hFullB : HasClockedFullSliceB ctx)
    (wordLetters : List (LocalLetter B))
    (hLettersMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G ∧ l.toMatrixᴴ ∈ ctx.G)
    (hCirc : localCircuit wordLetters = ctx.T)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNotSE : ¬ IsSingleEdge H)
    (hAllNoAct : ∀ l ∈ wordLetters,
      match l with
      | .siteA g => ∃ i₀ j₀ : BusLabel B, H i₀ j₀ ≠ 0 ∧
          ∀ (E : CMatrix Qubit Qubit) (p q : Qubit), (g * (E ⊗ₖ (1 : BusMat B)) * gᴴ) (p, i₀) (q, j₀) = 0
      | .siteB h => ∃ i₀ j₀ : BusLabel B, H i₀ j₀ ≠ 0 ∧
          ∀ (E : CMatrix Qubit Qubit) (p q : Qubit), (h * (E ⊗ₖ (1 : BusMat B)) * hᴴ) (p, i₀) (q, j₀) = 0) :
    False := by
  have hEachDiag : ∀ l ∈ wordLetters, PreservesDiag l.toMatrix := by
    intro l hl
    have hM := hLettersMem l hl
    have hNA := hAllNoAct l hl
    cases l with
    | siteA g =>
      obtain ⟨i₀, j₀, hH0, hZ⟩ := hNA
      exact iggi_a_clockedFullA_preservesDiag_of_no_activeOffDiag ctx hFullA H hH hd hne hKern hNotSE
        g hM.1 (by simpa [LocalLetter.toMatrix, localLiftA_conjTranspose] using hM.2) hH0 hZ
    | siteB h =>
      obtain ⟨i₀, j₀, hH0, hZ⟩ := hNA
      have hhSw : localLiftA h ∈ ctx.swap.G := ctx_swap_liftA_mem ctx h hM.1
      have hhHSw : localLiftA hᴴ ∈ ctx.swap.G := by
        simpa [localLiftA_conjTranspose] using ctx.swap.hG_adj _ hhSw
      have hPD_sw := iggi_a_clockedFullA_preservesDiag_of_no_activeOffDiag ctx.swap hFullB H hH hd hne
        (ctx_swap_kern ctx H hKern) hNotSE h hhSw hhHSw hH0 hZ
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ r i₁ i₂ h1 ⟨a₃, b₃⟩ ⟨a₄, b₄⟩ h2
      have h1' : localLiftA h ((b₁, a₁), r) ((b₂, a₂), i₁) ≠ 0 := by
        simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_apply,
          HeadlineShadowGQFTExclusion.localLiftB_apply] using h1
      have h2' : localLiftA h ((b₃, a₃), r) ((b₄, a₄), i₂) ≠ 0 := by
        simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_apply,
          HeadlineShadowGQFTExclusion.localLiftB_apply] using h2
      exact hPD_sw (b₁, a₁) (b₂, a₂) r i₁ i₂ h1' (b₃, a₃) (b₄, a₄) h2'
  have hCircDiag : ∀ w : List (LocalLetter B), (∀ l ∈ w, PreservesDiag l.toMatrix) → PreservesDiag (localCircuit w) := by
    intro w; induction w with
    | nil => intro _; exact preservesDiag_one
    | cons l tl ih =>
      intro hAll
      change PreservesDiag (localCircuit tl * l.toMatrix)
      exact preservesDiag_mul (ih fun x hx => hAll x (List.mem_cons_of_mem _ hx))
        (hAll l (List.mem_cons_self ..))
  have hTDiag : PreservesDiag ctx.T := hCirc ▸ hCircDiag wordLetters hEachDiag
  exact false_of_preservesDiag ctx H hH hd hne hKern hTDiag

end ClockedBranchAZeroTransferClose

end IGGIAOpRankLe3Finish

/-! ## Section 4: Short-Name Top-Level Exports Wired into Frozen `iggi_a_v2_1cell_remaining` -/

/-- **REGIME-1 SINGLE-EDGE CLOSURE ON `IGGI_A_C2_OPRANK_LE3_V2` (100% SAME-ORDER & CROSS-ORDER, ZERO `hNoCross`):**
Discharges 100% of `IsSingleEdge H ∧ HasClockedFullSliceA ctx_full ∧ HasClockedFullSliceB ctx_full`
across ALL `r_op ≤ 3` (including every non-traceless `r_op = 3` and generic `r_op = 2` chart!),
arbitrary finite `B`, arbitrary word length, and BOTH same-order and cross-order `H`, wired directly
into frozen `SixBirdsQGGR.Verdict.iggi_a_v2_1cell_remaining`. -/
theorem iggi_a_c2_clocked_singleEdge
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hSE : IsSingleEdge H)
    (hClockFull : ∀ (ctx_full : QuantumContext (Fin rest))
      (wordLetters : List (LocalLetter (Fin rest))),
      ctx_full.ω = ctx.ω → ctx_full.T = ctx.T → localCircuit wordLetters = ctx_full.T →
      IGGIACell_OpRankLe3_V2 ctx_full →
      HasClockedFullSliceA ctx_full ∧ HasClockedFullSliceB ctx_full) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine iggi_a_v2_1cell_remaining kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  intro ctx_full wordLetters _temporalLetters Ktilde f hωEq hTEq hWordMem _hTempMem hWordCirc
    _hTempCirc hkFull _hf _hOpp _hKth _hKtsq _hKtcomm hCmpFull hOutFull _hOne hR3
  obtain ⟨hFullA, hFullB⟩ := hClockFull ctx_full wordLetters hωEq hTEq hWordCirc hR3
  apply not_gie_of_ppt m
  rw [← hOutFull]
  exact IGGIAOpRankLe3Finish.iggi_a_clockedFull_branchB_ppt ctx_full hFullA hFullB wordLetters
    hWordMem hWordCirc H hH hd hn hkFull Ktilde f hCmpFull hSE (m.point.mediator.reindex e)

/-- **REGIME-1 MULTI-EDGE `AllNoActiveOffDiag` CLOSURE ON `IGGI_A_C2_OPRANK_LE3_V2` (ZERO `hNoCross`):**
Discharges every `¬ IsSingleEdge H ∧ HasClockedFullSliceA ∧ HasClockedFullSliceB` chart (arbitrary
mixed/cross orders and arbitrary vertex degrees!) where each letter has vanishing active off-diagonal
on at least one active edge of `H`, wired directly into frozen `iggi_a_v2_1cell_remaining`. -/
theorem iggi_a_c2_clocked_noActOff
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hNotSE : ¬ IsSingleEdge H)
    (hClockNoAct : ∀ (ctx_full : QuantumContext (Fin rest))
      (wordLetters : List (LocalLetter (Fin rest))),
      ctx_full.ω = ctx.ω → ctx_full.T = ctx.T → localCircuit wordLetters = ctx_full.T →
      IGGIACell_OpRankLe3_V2 ctx_full →
      HasClockedFullSliceA ctx_full ∧ HasClockedFullSliceB ctx_full ∧
      ∀ l ∈ wordLetters,
        match l with
        | .siteA g => ∃ i₀ j₀ : Qubit × Fin rest, H i₀ j₀ ≠ 0 ∧
            ∀ (E : CMatrix Qubit Qubit) (p q : Qubit),
              (g * (E ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * gᴴ) (p, i₀) (q, j₀) = 0
        | .siteB h => ∃ i₀ j₀ : Qubit × Fin rest, H i₀ j₀ ≠ 0 ∧
            ∀ (E : CMatrix Qubit Qubit) (p q : Qubit),
              (h * (E ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * hᴴ) (p, i₀) (q, j₀) = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine iggi_a_v2_1cell_remaining kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  intro ctx_full wordLetters _temporalLetters _Ktilde _f hωEq hTEq hWordMem _hTempMem hWordCirc
    _hTempCirc hkFull _hf _hOpp _hKth _hKtsq _hKtcomm _hCmpFull _hOutFull _hOne hR3
  obtain ⟨hFullA, hFullB, hNoAct⟩ := hClockNoAct ctx_full wordLetters hωEq hTEq hWordCirc hR3
  exact (IGGIAOpRankLe3Finish.iggi_a_clockedFull_notSingleEdge_allNoActiveOffDiag_false
    ctx_full hFullA hFullB wordLetters hWordMem hWordCirc H hH hd hn hkFull hNotSE
    (fun l hl => by cases l with | siteA g => exact hNoAct _ hl | siteB h => exact hNoAct _ hl)).elim

/-- **MASTER REGIME-1 CONSUMER BRIDGE INTO FROZEN `iggi_a_v2_1cell_remaining`:**
Unconditionally absorbs 100% of Regime-1 single-edge (`IsSingleEdge H ∧ HasClockedFullSliceA ∧ HasClockedFullSliceB`,
both same-order and cross-order!) AND Regime-1 multi-edge `AllNoActiveOffDiag` directly inside
`SixBirdsQGGR.Verdict.iggi_a_v2_1cell_remaining`, leaving ONLY the two sharp, explicitly isolated
residual callbacks:
1. `hRemRegime1MultiAct`: `HasClockedFullSliceA ∧ HasClockedFullSliceB ∧ ¬ IsSingleEdge H` with an
   active-off-diagonal-nonzero letter, and
2. `hRemNotFull`: `¬ (HasClockedFullSliceA ∧ HasClockedFullSliceB)` (Regimes 2, 3, 4 where `(G1_A)`
   has verified `SWAP*CZ` counterexamples in Phase 0A). -/
theorem iggi_a_c2_clocked_bridge
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hRemRegime1MultiAct : ∀ (ctx_full : QuantumContext (Fin rest))
      (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
      (Ktilde : CMatrix Path Path) (f : Qubit × Fin rest → ℂ),
      ctx_full.ω = ctx.ω → ctx_full.T = ctx.T →
      (∀ l ∈ wordLetters, l.toMatrix ∈ ctx_full.G ∧ l.toMatrixᴴ ∈ ctx_full.G) →
      (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx_full.G ∧ l.toMatrixᴴ ∈ ctx_full.G) →
      localCircuit wordLetters = ctx_full.T →
      localCircuit temporalLetters = sharedTemporalOp ctx_full.LA ctx_full.LB →
      (∀ X, InQuantumShadowKernel ctx_full.ω.matrix ctx_full.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
      reachedOrderReflection ctx_full * (ctx_full.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (Ktilde * ctx_full.ω.matrix) ⊗ₖ Matrix.diagonal f →
      terminalMatter ctx_full (m.point.mediator.reindex e).matrix =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
      IGGIACell_OpRankLe3_V2 ctx_full →
      HasClockedFullSliceA ctx_full → HasClockedFullSliceB ctx_full →
      ¬ IsSingleEdge H →
      (∃ l ∈ wordLetters,
        match l with
        | .siteA g => ∀ i₀ j₀ : Qubit × Fin rest, H i₀ j₀ ≠ 0 →
            ∃ (E : CMatrix Qubit Qubit) (p q : Qubit),
              (g * (E ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * gᴴ) (p, i₀) (q, j₀) ≠ 0
        | .siteB h => ∀ i₀ j₀ : Qubit × Fin rest, H i₀ j₀ ≠ 0 →
            ∃ (E : CMatrix Qubit Qubit) (p q : Qubit),
              (h * (E ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * hᴴ) (p, i₀) (q, j₀) ≠ 0) →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hRemNotFull : ∀ (ctx_full : QuantumContext (Fin rest))
      (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
      (Ktilde : CMatrix Path Path) (f : Qubit × Fin rest → ℂ),
      ctx_full.ω = ctx.ω → ctx_full.T = ctx.T →
      (∀ l ∈ wordLetters, l.toMatrix ∈ ctx_full.G ∧ l.toMatrixᴴ ∈ ctx_full.G) →
      (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx_full.G ∧ l.toMatrixᴴ ∈ ctx_full.G) →
      localCircuit wordLetters = ctx_full.T →
      localCircuit temporalLetters = sharedTemporalOp ctx_full.LA ctx_full.LB →
      (∀ X, InQuantumShadowKernel ctx_full.ω.matrix ctx_full.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
      reachedOrderReflection ctx_full * (ctx_full.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (Ktilde * ctx_full.ω.matrix) ⊗ₖ Matrix.diagonal f →
      terminalMatter ctx_full (m.point.mediator.reindex e).matrix =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
      IGGIACell_OpRankLe3_V2 ctx_full →
      ¬ (HasClockedFullSliceA ctx_full ∧ HasClockedFullSliceB ctx_full) →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine iggi_a_v2_1cell_remaining kappa m hB hG hBg e hOrder ctx hω hT H hH hd hn hk ρ hOut ?_
  intro ctx_full wordLetters temporalLetters Ktilde f hωEq hTEq hWordMem hTempMem hWordCirc
    hTempCirc hkFull _hf _hOpp _hKth _hKtsq _hKtcomm hCmpFull hOutFull _hOne hR3
  by_cases hFull : HasClockedFullSliceA ctx_full ∧ HasClockedFullSliceB ctx_full
  · by_cases hSE : IsSingleEdge H
    · apply not_gie_of_ppt m
      rw [← hOutFull]
      exact IGGIAOpRankLe3Finish.iggi_a_clockedFull_branchB_ppt ctx_full hFull.1 hFull.2 wordLetters
        hWordMem hWordCirc H hH hd hn hkFull Ktilde f hCmpFull hSE (m.point.mediator.reindex e)
    · by_cases hAllNA : ∀ l ∈ wordLetters,
          match l with
          | .siteA g => ∃ i₀ j₀ : Qubit × Fin rest, H i₀ j₀ ≠ 0 ∧
              ∀ (E : CMatrix Qubit Qubit) (p q : Qubit),
                (g * (E ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * gᴴ) (p, i₀) (q, j₀) = 0
          | .siteB h => ∃ i₀ j₀ : Qubit × Fin rest, H i₀ j₀ ≠ 0 ∧
              ∀ (E : CMatrix Qubit Qubit) (p q : Qubit),
                (h * (E ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) * hᴴ) (p, i₀) (q, j₀) = 0
      · exact (IGGIAOpRankLe3Finish.iggi_a_clockedFull_notSingleEdge_allNoActiveOffDiag_false
          ctx_full hFull.1 hFull.2 wordLetters hWordMem hWordCirc H hH hd hn hkFull hSE
          (fun l hl => by cases l with | siteA g => exact hAllNA _ hl | siteB h => exact hAllNA _ hl)).elim
      · push_neg at hAllNA
        obtain ⟨l, hl, hlAct⟩ := hAllNA
        refine hRemRegime1MultiAct ctx_full wordLetters temporalLetters Ktilde f hωEq hTEq hWordMem
          hTempMem hWordCirc hTempCirc hkFull hCmpFull hOutFull hR3 hFull.1 hFull.2 hSE ⟨l, hl, ?_⟩
        cases l with
        | siteA g =>
          dsimp only at hlAct; push_neg at hlAct
          exact hlAct
        | siteB h =>
          dsimp only at hlAct; push_neg at hlAct
          exact hlAct
  · exact hRemNotFull ctx_full wordLetters temporalLetters Ktilde f hωEq hTEq hWordMem hTempMem
      hWordCirc hTempCirc hkFull hCmpFull hOutFull hR3 hFull

end SixBirdsQGGR.Verdict
