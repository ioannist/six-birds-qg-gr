import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IISandwichMargin
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1PositiveCone
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFibreElim

/-!
# Full Signed-Alphabet Orbit, Transported-Subspace Coordinate Rigidity,
True-Native-Rank `2|B|+1` Necessity, and Reached-Sign Sector Positive-Readout Margin Return
for `V2.V.ROWS.Q.2.II` (`ROUTE-B2-R2-II-FULL-SIGNED-ORBIT-SECTOR-MARGIN`)

Strictly additive Lean 4 mechanization of `ROUTE-B2-R2-II-FULL-SIGNED-ORBIT-SECTOR-MARGIN`
over an **arbitrary finite nonempty bus** `{B : Type} [Fintype B] [DecidableEq B] [Nonempty B]`
(ZERO flatness, `|B| = 2`, surrogate zero-diagonal kernel, 1-insertion-only, or PPT-only narrowing):

1. **Section 1 — True-Native-Rank `2|B|+1` Necessity & Full Signed-Alphabet (`G_full`) Orbits:**
   - Proves directly from the literal native kernel `InQuantumShadowKernel ctx.ω.matrix ctx.T`
     (terminal populations + order projectors ONLY) and weighted reached comparison `hCompare` that
     `{D_j(T)} ∪ {orderProj 0}` is linearly independent, forcing unconditionally across ALL finite
     nonempty `B`:
     - `(Ktilde * ctx.ω.matrix).trace ≠ 0`,
     - `f` agrees with neither `+orderSign` nor `-orderSign`, and
     - `∃ i j : Label B, i.1 = j.1 ∧ f i ≠ f j` (same-order sign splitting is mandatory for true
       native rank `2|B| + 1`, explaining Codex's native-rank-6 finding on `T_6`).
   - Builds the full signed alphabet `FullSignedAlphabet ctx wordLetters temporalLetters`
     (containing BOTH `wordLetters` and `temporalLetters`, plus `ctx.T` and `D`), proves full
     primal/dual orbit invariance and orthogonality under `SignedWordSubgroup`, and proves monotone
     alphabet transport of `closedBudgetCone`.

2. **Section 2 — Full-Alphabet Transported-Subspace Coordinate Rigidity & `r = 1` Path-Unitary PPT:**
   - Proves that whenever `primalFullOrbit ctx S` contains rank-1 operators `|x⟩⟨w|` for all
     `x ∈ Eᗮ` and `w ∈ W ≤ E`, EVERY signed word `g ∈ SignedWordSubgroup S` makes matter seeds
     (`M ⊗ 1`) and population seeds (`1 ⊗ E_{jj}`) map `g • W` into `g • E`.
   - Proves coordinate rigidity (`transported_subspace_matter_and_pop_coordinate_rigidity`): if
     `finrank (g • E) = 4 * r` and `r ≤ finrank (medCoeffSpan (g • W))`, then matter seeds force
     `g • E = ℂ⁴ ⊗ C_g` AND population seeds force `C_g` to be a coordinate subspace
     `∃ S_g : Finset (Label B), S_g.card = r ∧ g • E = coordSubspace S_g`.
   - Proves the `r = 1` path-unitary PPT theorem (`transported_subspace_r1_path_unitary_ppt`): along
     any word `word : List (LocalLetter B)` whose prefixes transport `coordSubspace {k_0}` through
     singleton coordinate subspaces `{k_0} → {k_1} → … → {k_m}` (even when EVERY letter evicts the
     label!), `ctx.T` restricts along `k_0 → k_m` to a local product unitary `UA ⊗ₖ UB`, making
     `terminalMatter ctx (E_{k_0, k_0})` separable and PPT.

3. **Section 3 — Exact Reached-Sign Sector Dual-Pencil Reduction & Positive-Readout Domination:**
   - Proves the literal matrix identity over every finite nonempty `B`:
     `terminalMatterDual ctx (Classification.partialTranspose (Matrix.vecMulVec v (star v))) + ((11/1000 : ℝ) : ℂ) • 1 = shiftedMarginPencil ctx H v`.
   - Combines `ctx_strict_H_zero_across_sign_sectors` (`IGGIMarginPencil.lean:142`),
     `shiftedMarginPencil_posSemidef_iff_signSectors`, and
     `shiftedMarginPencilSector_posSemidef_of_diag_budget` (`R1PositiveCone.lean:792`) to discharge
     `not_gie_of_terminalMatterDual_rankOne_margin` (`R2IISandwichMargin.lean:1543`) directly at
     the literal native `11/1000` margin.

4. **Section 4 — Cleanly Strict-II-Scoped All-Bus & Literal Model-Level Master Returns:**
   - Wires `quantum_model_to_context_with_temporal_word` (`EqEqFibreElim.lean:73`) into
     `quantum_strict_b2_r2_ii_fullOrbit_sectorMargin_not_gie` and
     `quantum_model_strict_b2_r2_ii_fullOrbit_sectorMargin_not_gie`, cleanly scoped to Strict-II
     while honestly keeping the uniform applicability proof (`Child-R2II-Applicability`) explicit.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IISectorMargin

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2NativeR1JointOrbitPTShift
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR2IISandwichMargin
open HeadlineShadowGQuantumB2R3EqEqFibreElim

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev LocalMat (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev Vec (B : Type) := Whole (Label B) → ℂ

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: True-Native-Rank `2|B|+1` Necessity & Full Signed-Alphabet (`G_full`) Orbits -/

/-- Exact order-sector sign `0 ↦ +1`, `1 ↦ -1`. -/
def orderSign (c : Qubit) : ℂ :=
  if c = 0 then 1 else -1

/-- Full primitive signed alphabet combining `ctx.T`, `sharedTemporalOp ctx.LA ctx.LB`,
every one-site letter of `wordLetters`, AND every one-site letter of `temporalLetters`. -/
def FullSignedAlphabet (ctx : QuantumContext B)
    (wordLetters temporalLetters : List (LocalLetter B)) : Set (Gate B) :=
  { W | W = ctx.T ∨ W = sharedTemporalOp ctx.LA ctx.LB ∨
        (∃ l ∈ wordLetters, W = l.toMatrix) ∨
        (∃ l ∈ temporalLetters, W = l.toMatrix) }

theorem FullSignedAlphabet_subset_G (ctx : QuantumContext B)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hWord : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hTemp : ∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) :
    FullSignedAlphabet ctx wordLetters temporalLetters ⊆ ctx.G := by
  rintro W (rfl | rfl | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
  · exact ctx.hT_mem
  · exact ctx.hD_mem
  · exact hWord l hl
  · exact hTemp l hl

theorem signedWordSubgroup_subset_G (ctx : QuantumContext B) {S : Set (Gate B)}
    (hS : S ⊆ ctx.G) {W : Gate B} (hW : SignedWordSubgroup S W) :
    W ∈ ctx.G := by
  induction hW with
  | one => exact ctx.hG_one
  | gen hmem => exact hS hmem
  | mul _ _ ih1 ih2 => exact ctx.hG_mul _ ih1 _ ih2
  | adj _ ih => exact ctx.hG_adj _ ih

omit [Nonempty B] in
theorem signedWordSubgroup_mono {S₁ S₂ : Set (Gate B)} (hSub : S₁ ⊆ S₂) {W : Gate B}
    (hW : SignedWordSubgroup S₁ W) : SignedWordSubgroup S₂ W := by
  induction hW with
  | one => exact .one
  | gen hmem => exact .gen (hSub hmem)
  | mul _ _ ih1 ih2 => exact .mul ih1 ih2
  | adj _ ih => exact .adj ih

/-- Monotone C1 alphabet transfer for `ReadoutConeEntry`, `posBudgetSet`, `negBudgetSet`,
and `closedBudgetCone`. -/
theorem readoutConeEntry_mono (ctx : QuantumContext B) {S₁ S₂ : Set (Gate B)} (hSub : S₁ ⊆ S₂)
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ) {p : {i : Label B // f i = s} → ℝ} {c : ℝ}
    (hE : ReadoutConeEntry ctx S₁ H f s p c) :
    ReadoutConeEntry ctx S₂ H f s p c := by
  rcases hE with ⟨W, hW, hObs⟩
  exact ⟨W, signedWordSubgroup_mono hSub hW, hObs⟩

theorem posBudgetSet_mono (ctx : QuantumContext B) {S₁ S₂ : Set (Gate B)} (hSub : S₁ ⊆ S₂)
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ) :
    posBudgetSet ctx S₁ H f s ⊆ posBudgetSet ctx S₂ H f s := by
  rintro q ⟨p, c, hc, hE, rfl⟩
  exact ⟨p, c, hc, readoutConeEntry_mono ctx hSub H f s hE, rfl⟩

theorem negBudgetSet_mono (ctx : QuantumContext B) {S₁ S₂ : Set (Gate B)} (hSub : S₁ ⊆ S₂)
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ) :
    negBudgetSet ctx S₁ H f s ⊆ negBudgetSet ctx S₂ H f s := by
  rintro q ⟨p, c, hc, hE, rfl⟩
  exact ⟨p, c, hc, readoutConeEntry_mono ctx hSub H f s hE, rfl⟩

omit [Nonempty B] in
theorem closedBudgetCone_mono {α : Type*} [Fintype α] {B₁ B₂ : Set (α → ℝ)} (hSub : B₁ ⊆ B₂) :
    closedBudgetCone B₁ ⊆ closedBudgetCone B₂ := by
  unfold closedBudgetCone
  exact closure_mono (Set.add_subset_add_right (convexHull_mono hSub))

/-- Full primal strict-kernel orbit `N_S` generated by conjugating `ω ⊗ X` (`X ∈ InQuantumShadowKernel`)
by the full signed group `SignedWordSubgroup S`. -/
def primalFullOrbit (ctx : QuantumContext B) (S : Set (Gate B)) : Submodule ℂ (Gate B) :=
  Submodule.span ℂ
    { Y : Gate B | ∃ (W : Gate B) (X : BusMat B),
        SignedWordSubgroup S W ∧ InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
        Y = W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ }

/-- Full dual readout orbit `S_S` generated by conjugating native matter seeds `M ⊗ 1` and
population seeds `1 ⊗ E_{jj}` by the full signed group `SignedWordSubgroup S`. -/
def dualFullOrbit (S : Set (Gate B)) : Submodule ℂ (Gate B) :=
  Submodule.span ℂ
    { A : Gate B | ∃ (W : Gate B), SignedWordSubgroup S W ∧
        ((∃ M : Matter, A = Wᴴ * (M ⊗ₖ (1 : BusMat B)) * W) ∨
         (∃ j : Label B, A = Wᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * W)) }

theorem primalFullOrbit_mono (ctx : QuantumContext B) {S₁ S₂ : Set (Gate B)} (hSub : S₁ ⊆ S₂) :
    primalFullOrbit ctx S₁ ≤ primalFullOrbit ctx S₂ := by
  refine Submodule.span_mono ?_
  rintro Y ⟨W, X, hW, hX, rfl⟩
  exact ⟨W, X, signedWordSubgroup_mono hSub hW, hX, rfl⟩

omit [Nonempty B] in
theorem dualFullOrbit_mono {S₁ S₂ : Set (Gate B)} (hSub : S₁ ⊆ S₂) :
    dualFullOrbit S₁ ≤ dualFullOrbit S₂ := by
  refine Submodule.span_mono ?_
  rintro A ⟨W, hW, hSeed⟩
  exact ⟨W, signedWordSubgroup_mono hSub hW, hSeed⟩

theorem primalFullOrbit_conj_invariant (ctx : QuantumContext B) {S : Set (Gate B)}
    {g Y : Gate B} (hg : SignedWordSubgroup S g) (hY : Y ∈ primalFullOrbit ctx S) :
    g * Y * gᴴ ∈ primalFullOrbit ctx S := by
  let fLin : Gate B →ₗ[ℂ] Gate B :=
    { toFun := fun Z => g * Z * gᴴ
      map_add' := fun Z₁ Z₂ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Z => by simp }
  change fLin Y ∈ primalFullOrbit ctx S
  refine Submodule.span_induction (p := fun Z _ => fLin Z ∈ primalFullOrbit ctx S)
    (fun Z hZ => ?_) ?_ ?_ ?_ hY
  · rcases hZ with ⟨W, X, hW, hX, rfl⟩
    refine Submodule.subset_span ⟨g * W, X, .mul hg hW, hX, ?_⟩
    simp only [fLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · simp [fLin]
  · intro Z₁ Z₂ _ _ ih1 ih2
    rw [map_add]
    exact Submodule.add_mem _ ih1 ih2
  · intro c Z _ ih
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

omit [Nonempty B] in
theorem dualFullOrbit_conj_invariant {S : Set (Gate B)}
    {g A : Gate B} (hg : SignedWordSubgroup S g) (hA : A ∈ dualFullOrbit S) :
    gᴴ * A * g ∈ dualFullOrbit S := by
  let fLin : Gate B →ₗ[ℂ] Gate B :=
    { toFun := fun Z => gᴴ * Z * g
      map_add' := fun Z₁ Z₂ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Z => by simp }
  change fLin A ∈ dualFullOrbit S
  refine Submodule.span_induction (p := fun Z _ => fLin Z ∈ dualFullOrbit S)
    (fun Z hZ => ?_) ?_ ?_ ?_ hA
  · rcases hZ with ⟨W, hW, ⟨M, rfl⟩ | ⟨j, rfl⟩⟩
    · refine Submodule.subset_span ⟨W * g, .mul hW hg, Or.inl ⟨M, ?_⟩⟩
      simp only [fLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    · refine Submodule.subset_span ⟨W * g, .mul hW hg, Or.inr ⟨j, ?_⟩⟩
      simp only [fLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · simp [fLin]
  · intro Z₁ Z₂ _ _ ih1 ih2
    rw [map_add]
    exact Submodule.add_mem _ ih1 ih2
  · intro c Z _ ih
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

omit [Nonempty B] in
theorem matterSeed_mem_dualFullOrbit (S : Set (Gate B)) (M : Matter) :
    (M ⊗ₖ (1 : BusMat B)) ∈ dualFullOrbit S := by
  refine Submodule.subset_span ⟨1, .one, Or.inl ⟨M, ?_⟩⟩
  simp

omit [Nonempty B] in
theorem popSeed_mem_dualFullOrbit (S : Set (Gate B)) (j : Label B) :
    ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) ∈ dualFullOrbit S := by
  refine Submodule.subset_span ⟨1, .one, Or.inr ⟨j, ?_⟩⟩
  simp

/-- **Unconditional Full-Group Orbit Orthogonality (`S_S ⊥ N_S`):**
For ANY primitive alphabet `S ⊆ ctx.G`, EVERY dual orbit element `A ∈ dualFullOrbit S` is
Hilbert–Schmidt orthogonal to EVERY primal orbit element `Y ∈ primalFullOrbit ctx S`. -/
theorem dualFullOrbit_orth_primalFullOrbit (ctx : QuantumContext B) {S : Set (Gate B)}
    (hS : S ⊆ ctx.G) {A Y : Gate B}
    (hA : A ∈ dualFullOrbit S) (hY : Y ∈ primalFullOrbit ctx S) :
    (A * Y).trace = 0 := by
  refine Submodule.span_induction (p := fun A' _ => (A' * Y).trace = 0)
    (fun A' hA' => ?_) ?_ ?_ ?_ hA
  · refine Submodule.span_induction (p := fun Y' _ => (A' * Y').trace = 0)
      (fun Y' hY' => ?_) ?_ ?_ ?_ hY
    · rcases hA' with ⟨W₁, hW₁, hSeed⟩
      rcases hY' with ⟨W₂, X, hW₂, hX, rfl⟩
      have hW12 : W₁ * W₂ ∈ ctx.G :=
        ctx.hG_mul _ (signedWordSubgroup_subset_G ctx hS hW₁) _
          (signedWordSubgroup_subset_G ctx hS hW₂)
      have hAnn := ctx.hAnn (W₁ * W₂) hW12 X hX
      rcases hSeed with ⟨M, rfl⟩ | ⟨j, rfl⟩
      · have hCyc : ((W₁ᴴ * (M ⊗ₖ (1 : BusMat B)) * W₁) *
            (W₂ * (ctx.ω.matrix ⊗ₖ X) * W₂ᴴ)).trace =
            ((M ⊗ₖ (1 : BusMat B)) *
              ((W₁ * W₂) * (ctx.ω.matrix ⊗ₖ X) * (W₁ * W₂)ᴴ)).trace := by
          calc
            ((W₁ᴴ * (M ⊗ₖ (1 : BusMat B)) * W₁) * (W₂ * (ctx.ω.matrix ⊗ₖ X) * W₂ᴴ)).trace
                = (W₁ᴴ * (((M ⊗ₖ (1 : BusMat B)) * (W₁ * W₂) * (ctx.ω.matrix ⊗ₖ X)) * W₂ᴴ)).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (((M ⊗ₖ (1 : BusMat B)) * (W₁ * W₂) * (ctx.ω.matrix ⊗ₖ X)) * W₂ᴴ * W₁ᴴ).trace :=
                  Matrix.trace_mul_comm _ _
            _ = ((M ⊗ₖ (1 : BusMat B)) *
                  ((W₁ * W₂) * (ctx.ω.matrix ⊗ₖ X) * (W₁ * W₂)ᴴ)).trace := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hCyc, trace_kronecker_one_left_mul, hAnn.1, Matrix.mul_zero, Matrix.trace_zero]
      · have hCyc : ((W₁ᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * W₁) *
            (W₂ * (ctx.ω.matrix ⊗ₖ X) * W₂ᴴ)).trace =
            (((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *
              ((W₁ * W₂) * (ctx.ω.matrix ⊗ₖ X) * (W₁ * W₂)ᴴ)).trace := by
          calc
            ((W₁ᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * W₁) *
                (W₂ * (ctx.ω.matrix ⊗ₖ X) * W₂ᴴ)).trace
                = (W₁ᴴ * ((((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *
                    (W₁ * W₂) * (ctx.ω.matrix ⊗ₖ X)) * W₂ᴴ)).trace := by
                  simp only [Matrix.mul_assoc]
            _ = ((((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *
                    (W₁ * W₂) * (ctx.ω.matrix ⊗ₖ X)) * W₂ᴴ * W₁ᴴ).trace :=
                  Matrix.trace_mul_comm _ _
            _ = (((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *
                  ((W₁ * W₂) * (ctx.ω.matrix ⊗ₖ X) * (W₁ * W₂)ᴴ)).trace := by
                  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hCyc, ← compressedEffect_trace_duality]
        exact hAnn.2 j
    · simp
    · intro Y₁ Y₂ _ _ ih1 ih2
      rw [Matrix.mul_add, Matrix.trace_add, ih1, ih2, add_zero]
    · intro c Y' _ ih
      rw [Matrix.mul_smul, Matrix.trace_smul, ih, smul_zero]
  · simp
  · intro A₁ A₂ _ _ ih1 ih2
    rw [Matrix.add_mul, Matrix.trace_add, ih1, ih2, add_zero]
  · intro c A' _ ih
    rw [Matrix.smul_mul, Matrix.trace_smul, ih, smul_zero]

/-- Exact completeness of terminal compressed population effects: `∑ j, D_j(T) = 1`. -/
theorem sum_compressedEffect_eq_one (ctx : QuantumContext B) :
    (∑ j : Label B, compressedEffect ctx.ω.matrix ctx.T j) = (1 : BusMat B) := by
  have hSumSingle : (∑ j : Label B, ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ))) = (1 : Gate B) := by
    ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single m₁]
    · by_cases hp : p₁ = p₂ <;> by_cases hm : m₁ = m₂ <;> simp [hp, hm]
    · intro j _ hjm; simp [hjm]
    · intro h; exact (h (Finset.mem_univ m₁)).elim
  have hTunit : ctx.Tᴴ * ctx.T = 1 := (ctx.hG_unit ctx.T ctx.hT_mem).1
  ext a b
  simp only [Matrix.sum_apply, compressedEffect, Matrix.one_apply]
  calc
    ∑ j : Label B, ∑ p : Path, ∑ q : Path,
        ctx.ω.matrix p q *
          (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T) (q, a) (p, b)
      = ∑ p : Path, ∑ q : Path,
          ctx.ω.matrix p q *
            (ctx.Tᴴ * (∑ j : Label B, ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ))) * ctx.T)
              (q, a) (p, b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.mul_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    _ = ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * (1 : Gate B) (q, a) (p, b) := by
          rw [hSumSingle, Matrix.mul_one, hTunit]
    _ = (∑ p : Path, ctx.ω.matrix p p) * (if a = b then (1 : ℂ) else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single p]
          · by_cases hab : a = b
            · subst hab; simp
            · have hne : ((p, a) : Whole (Label B)) ≠ (p, b) := fun h => hab (congrArg Prod.snd h)
              simp [hab, Matrix.one_apply_ne hne]
          · intro q _ hqp
            have hne : (q, a) ≠ (p, b) := fun h => hqp (congrArg Prod.fst h)
            simp [Matrix.one_apply_ne hne]
          · intro h; exact (h (Finset.mem_univ p)).elim
    _ = if a = b then 1 else 0 := by
          have hTr : ∑ p : Path, ctx.ω.matrix p p = 1 := by
            simpa [Matrix.trace, Matrix.diag_apply] using ctx.ω.trace_one
          rw [hTr, one_mul]

/-- Exact reached-sign population sum identity:
`∑ j, orderSign j.1 • D_j(T) = Tr(Ktilde * ω) • diag(f)`. -/
theorem sum_orderSign_compressedEffect_eq_traceK_diagonal_f (ctx : QuantumContext B)
    (f : Label B → ℂ) (Ktilde : Matter)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    (∑ j : Label B, orderSign j.1 • compressedEffect ctx.ω.matrix ctx.T j) =
      (Ktilde * ctx.ω.matrix).trace • Matrix.diagonal f := by
  have hSumSign :
      (∑ j : Label B, orderSign j.1 • ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ))) =
        outputOrderSign (M := Label B) Prod.fst := by
    ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.single_apply, outputOrderSign, Matrix.diagonal_apply, orderSign, smul_eq_mul]
    rw [Finset.sum_eq_single m₁]
    · by_cases hp : p₁ = p₂ <;> by_cases hm : m₁ = m₂ <;> simp [hp, hm]
    · intro j _ hjm; simp [hjm]
    · intro h; exact (h (Finset.mem_univ m₁)).elim
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, compressedEffect, smul_eq_mul]
  calc
    ∑ j : Label B, orderSign j.1 *
        ∑ p : Path, ∑ q : Path,
          ctx.ω.matrix p q *
            (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T) (q, a) (p, b)
      = ∑ p : Path, ∑ q : Path,
          ctx.ω.matrix p q * (reachedOrderReflection ctx) (q, a) (p, b) := by
          have h1 : ∀ j : Label B,
              orderSign j.1 *
                ∑ p : Path, ∑ q : Path,
                  ctx.ω.matrix p q *
                    (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T) (q, a) (p, b) =
              ∑ p : Path, ∑ q : Path,
                ctx.ω.matrix p q *
                  (ctx.Tᴴ * (orderSign j.1 • ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ))) * ctx.T)
                    (q, a) (p, b) := by
            intro j
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
            ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum, hSumSign]
          rfl
    _ = ∑ q : Path, (reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B))) (q, a) (q, b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
          rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single b]
          · simp [mul_comm]
          · intro m _ hmb; simp [hmb]
          · intro h; exact (h (Finset.mem_univ b)).elim
    _ = ∑ q : Path, ((Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) (q, a) (q, b) := by
          simp_rw [hCompare]
    _ = (Ktilde * ctx.ω.matrix).trace * Matrix.diagonal f a b := by
          simp only [Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag_apply, Finset.sum_mul]

omit [Fintype B] [Nonempty B] in
/-- Exact sum of order projectors: `orderProj 0 + orderProj 1 = 1`. -/
theorem orderProj_zero_add_one :
    orderProj (B := B) 0 + orderProj (B := B) 1 = (1 : BusMat B) := by
  ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
  simp only [Matrix.add_apply, orderProj, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : (c₁, b₁) = (c₂, b₂)
  · rcases h with ⟨rfl, rfl⟩
    fin_cases c₁ <;> simp
  · simp [h]

omit [Fintype B] [Nonempty B] in
/-- Exact difference of order projectors: `orderProj 0 - orderProj 1 = diag(orderSign ·.1)`. -/
theorem orderProj_zero_sub_one :
    orderProj (B := B) 0 - orderProj (B := B) 1 =
      Matrix.diagonal (fun i : Label B => orderSign i.1) := by
  ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
  simp only [Matrix.sub_apply, orderProj, Matrix.diagonal_apply, orderSign]
  by_cases h : (c₁, b₁) = (c₂, b₂)
  · rcases h with ⟨rfl, rfl⟩
    fin_cases c₁ <;> simp
  · simp [h]

/-- **Unconditional Linear Independence of `{D_j(T)} ∪ {orderProj 0}` Under True Native Strict Kernel:**
Whenever the TRUE native kernel `InQuantumShadowKernel ctx.ω.matrix ctx.T` equals
`{X | (∀ i, X i i = 0) ∧ (H * X).trace = 0}` (`H = Hᴴ ≠ 0`, `diag H = 0`), the `2|B| + 1` native
effects `{D_j(T) : j ∈ Label B} ∪ {orderProj 0}` are unconditionally `ℂ`-linearly independent! -/
theorem true_native_strict_kernel_effects_linearIndependent (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    LinearIndependent ℂ
      (Sum.elim (compressedEffect ctx.ω.matrix ctx.T) (fun _ : Unit => orderProj (B := B) 0)) := by
  -- Define linear functionals `φ, ψ : BusMat B →ₗ[ℂ] (Label B ⊕ Unit → ℂ)`
  let φ : BusMat B →ₗ[ℂ] (Label B ⊕ Unit → ℂ) :=
    { toFun := fun X a => match a with
        | Sum.inl j => (compressedEffect ctx.ω.matrix ctx.T j * X).trace
        | Sum.inr () => (orderProj (B := B) 0 * X).trace
      map_add' := fun X Y => by
        ext a; cases a <;> simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c X => by
        ext a; cases a <;> simp [Matrix.trace_smul] }
  let ψ : BusMat B →ₗ[ℂ] (Label B ⊕ Unit → ℂ) :=
    { toFun := fun X a => match a with
        | Sum.inl i => X i i
        | Sum.inr () => (H * X).trace
      map_add' := fun X Y => by
        ext a; cases a <;> simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c X => by
        ext a; cases a <;> simp [Matrix.trace_smul] }
  -- Step 1: `ker φ = ker ψ` via `hk`, `∑ D_j = 1`, and `orderProj 0 + orderProj 1 = 1`
  have hKerEq : LinearMap.ker φ = LinearMap.ker ψ := by
    ext X
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply]
    have hPhiIff : (∀ a : Label B ⊕ Unit, φ X a = 0) ↔ InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      constructor
      · intro hAll
        refine ⟨fun j => hAll (Sum.inl j), fun c => ?_⟩
        fin_cases c
        · exact hAll (Sum.inr ())
        · have hSum : (∑ j : Label B, (compressedEffect ctx.ω.matrix ctx.T j * X).trace) =
              X.trace := by
            rw [← Matrix.trace_sum, ← Matrix.sum_mul, sum_compressedEffect_eq_one, Matrix.one_mul]
          have hSum0 : (∑ j : Label B, (compressedEffect ctx.ω.matrix ctx.T j * X).trace) = 0 :=
            Finset.sum_eq_zero fun j _ => hAll (Sum.inl j)
          have hOrd : (orderProj (B := B) 0 * X).trace + (orderProj (B := B) 1 * X).trace = X.trace := by
            rw [← Matrix.trace_add, ← Matrix.add_mul, orderProj_zero_add_one, Matrix.one_mul]
          have h0 : (orderProj (B := B) 0 * X).trace = 0 := hAll (Sum.inr ())
          rw [h0, zero_add] at hOrd
          change (orderProj (B := B) 1 * X).trace = 0
          rw [hOrd, ← hSum, hSum0]
      · intro hK a
        cases a with
        | inl j => exact hK.1 j
        | inr u => cases u; exact hK.2 0
    have hPsiIff : (∀ a : Label B ⊕ Unit, ψ X a = 0) ↔ (∀ i, X i i = 0) ∧ (H * X).trace = 0 := by
      constructor
      · intro hAll; exact ⟨fun i => hAll (Sum.inl i), hAll (Sum.inr ())⟩
      · rintro ⟨h1, h2⟩ a
        cases a with
        | inl i => exact h1 i
        | inr u => cases u; exact h2
    rw [hPhiIff, hPsiIff]
    exact hk X
  -- Step 2: `ψ` is surjective because `H = Hᴴ ≠ 0` and `diag H = 0` gives `(H * H).trace ≠ 0`
  have hHHne : (H * H).trace ≠ 0 := by
    have hRe : ((H * H).trace).re = ∑ i : Label B, ∑ j : Label B, Complex.normSq (H i j) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : H j i = star (H i j) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
      rw [hji, Complex.star_def, Complex.mul_conj]; simp
    have hEx : ∃ i j : Label B, H i j ≠ 0 := by
      by_contra hAll; push_neg at hAll; exact hn (Matrix.ext hAll)
    obtain ⟨i₀, j₀, hij⟩ := hEx
    have hPos : 0 < ((H * H).trace).re := by
      rw [hRe]
      have h0 : 0 < Complex.normSq (H i₀ j₀) := Complex.normSq_pos.mpr hij
      have h1 : Complex.normSq (H i₀ j₀) ≤ ∑ j : Label B, Complex.normSq (H i₀ j) :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j₀)
      have h2 : (∑ j : Label B, Complex.normSq (H i₀ j)) ≤
          ∑ i : Label B, ∑ j : Label B, Complex.normSq (H i j) :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
          (Finset.mem_univ i₀)
      linarith
    intro hz; rw [hz, Complex.zero_re] at hPos; exact lt_irrefl 0 hPos
  have hPsiSurj : Function.Surjective ψ := by
    intro y
    let d : Label B → ℂ := fun i => y (Sum.inl i)
    let z : ℂ := y (Sum.inr ())
    refine ⟨Matrix.diagonal d + (z * ((H * H).trace)⁻¹) • H, ?_⟩
    ext a
    cases a with
    | inl i =>
      change (Matrix.diagonal d + (z * ((H * H).trace)⁻¹) • H) i i = y (Sum.inl i)
      simp [d, hd i]
    | inr u =>
      cases u
      change (H * (Matrix.diagonal d + (z * ((H * H).trace)⁻¹) • H)).trace = y (Sum.inr ())
      have hHD0 : (H * Matrix.diagonal d).trace = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp [hd i]
        · intro j _ hji; simp [hji]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [Matrix.mul_add, Matrix.trace_add, hHD0, zero_add, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, mul_assoc, inv_mul_cancel₀ hHHne, mul_one]
  -- Step 3: Rank-nullity forces `φ` to be surjective!
  have hPhiSurj : Function.Surjective φ := by
    have hRk1 := LinearMap.finrank_range_add_finrank_ker φ
    have hRk2 := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hKerEq] at hRk1
    have hRangeEq : Module.finrank ℂ (LinearMap.range φ) = Module.finrank ℂ (LinearMap.range ψ) := by
      omega
    have hPsiRange : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.mpr hPsiSurj
    rw [hPsiRange, finrank_top] at hRangeEq
    have hPhiRange : LinearMap.range φ = ⊤ :=
      Submodule.eq_top_of_finrank_eq hRangeEq
    exact LinearMap.range_eq_top.mp hPhiRange
  -- Step 4: Surjectivity of `φ` directly forces linear independence!
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  obtain ⟨X, hX⟩ := hPhiSurj (Pi.single (M := fun _ => ℂ) a (1 : ℂ))
  have hTr : ((∑ b : Label B ⊕ Unit,
      c b • Sum.elim (compressedEffect ctx.ω.matrix ctx.T)
        (fun _ : Unit => orderProj (B := B) 0) b) * X).trace = 0 := by
    rw [hc, Matrix.zero_mul, Matrix.trace_zero]
  rw [Matrix.sum_mul, Matrix.trace_sum] at hTr
  have hEval : (∑ b : Label B ⊕ Unit,
      (c b • Sum.elim (compressedEffect ctx.ω.matrix ctx.T)
        (fun _ : Unit => orderProj (B := B) 0) b * X).trace) = c a := by
    calc
      ∑ b : Label B ⊕ Unit,
          (c b • Sum.elim (compressedEffect ctx.ω.matrix ctx.T)
            (fun _ : Unit => orderProj (B := B) 0) b * X).trace
        = ∑ b : Label B ⊕ Unit, c b * φ X b := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
            cases b <;> rfl
      _ = ∑ b : Label B ⊕ Unit, c b * (Pi.single (M := fun _ => ℂ) a (1 : ℂ) b) := by rw [hX]
      _ = c a := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba
              rw [Pi.single_eq_of_ne hba, mul_zero]
            · intro h; exact (h (Finset.mem_univ a)).elim
  rw [hEval] at hTr
  exact hTr

/-- **Unconditional True-Native-Rank `2|B|+1` Necessity I (`Tr(K ω) ≠ 0`):**
In ANY Strict-B2 `QuantumContext B` with TRUE native strict kernel `hk` and weighted reached
comparison `hCompare`, `(Ktilde * ctx.ω.matrix).trace ≠ 0` unconditionally for every finite
nonempty bus `B`. -/
theorem true_native_strict_kernel_forces_trK_ne_zero (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (Ktilde : Matter)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    (Ktilde * ctx.ω.matrix).trace ≠ 0 := by
  intro hZero
  have hLI := true_native_strict_kernel_effects_linearIndependent ctx H hH hd hn hk
  rw [Fintype.linearIndependent_iff] at hLI
  let c : Label B ⊕ Unit → ℂ := Sum.elim (fun j => orderSign j.1) (fun _ => 0)
  have hComb : ∑ a : Label B ⊕ Unit,
      c a • Sum.elim (compressedEffect ctx.ω.matrix ctx.T)
        (fun _ : Unit => orderProj (B := B) 0) a = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero]
    rw [sum_orderSign_compressedEffect_eq_traceK_diagonal_f ctx f Ktilde hCompare, hZero, zero_smul]
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have h0 := hLI c hComb (Sum.inl (0, b₀))
  simp [c, orderSign] at h0

/-- **Unconditional True-Native-Rank `2|B|+1` Necessity II (`f ≠ ±orderSign`):**
In ANY Strict-B2 `QuantumContext B` with TRUE native strict kernel `hk` and weighted reached
comparison `hCompare`, `f` CANNOT agree with `+orderSign` or `-orderSign` (ruling out EVERY
same-order-only comparison sign assignment across ALL finite nonempty `B`, including `T_6`!). -/
theorem true_native_strict_kernel_forces_f_not_orderSign (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (Ktilde : Matter)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    (¬ ∀ i : Label B, f i = orderSign i.1) ∧ (¬ ∀ i : Label B, f i = -orderSign i.1) := by
  have hLI := true_native_strict_kernel_effects_linearIndependent ctx H hH hd hn hk
  rw [Fintype.linearIndependent_iff] at hLI
  have hTrNe := true_native_strict_kernel_forces_trK_ne_zero ctx H hH hd hn hk f Ktilde hCompare
  have hDiagOrder : Matrix.diagonal (fun i : Label B => orderSign i.1) =
      (2 : ℂ) • orderProj (B := B) 0 - (1 : BusMat B) := by
    have h1 := orderProj_zero_add_one (B := B)
    have h2 := orderProj_zero_sub_one (B := B)
    rw [← h2, ← h1]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hKill (s : ℂ) (hs : s = 1 ∨ s = -1) (hfEq : ∀ i : Label B, f i = s * orderSign i.1) : False := by
    let t : ℂ := (Ktilde * ctx.ω.matrix).trace * s
    have htNe : t ≠ 0 := by
      rcases hs with rfl | rfl <;> simp [t, hTrNe]
    have hSumEq := sum_orderSign_compressedEffect_eq_traceK_diagonal_f ctx f Ktilde hCompare
    have hDiagF : Matrix.diagonal f = s • Matrix.diagonal (fun i : Label B => orderSign i.1) := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [hfEq i]
      · simp [hij]
    rw [hDiagF, smul_smul, hDiagOrder, smul_sub, smul_smul, ← sum_compressedEffect_eq_one ctx] at hSumEq
    let c : Label B ⊕ Unit → ℂ :=
      Sum.elim (fun j => orderSign j.1 + t) (fun _ => -(t * 2))
    have hComb : ∑ a : Label B ⊕ Unit,
        c a • Sum.elim (compressedEffect ctx.ω.matrix ctx.T)
          (fun _ : Unit => orderProj (B := B) 0) a = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [c, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_unique,
        one_smul]
      have hSplit :
          (∑ j : Label B, (orderSign j.1 + t) • compressedEffect ctx.ω.matrix ctx.T j) =
            (∑ j : Label B, orderSign j.1 • compressedEffect ctx.ω.matrix ctx.T j) +
            t • (∑ j : Label B, compressedEffect ctx.ω.matrix ctx.T j) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => add_smul _ _ _
      rw [hSplit, hSumEq]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul, t]
      ring
    have h0 := hLI c hComb (Sum.inr ())
    simp only [c, Sum.elim_inr, neg_eq_zero, mul_eq_zero] at h0
    rcases h0 with ht0 | h20
    · exact htNe ht0
    · norm_num at h20
  refine ⟨fun hPos => hKill 1 (Or.inl rfl) (fun i => by simp [hPos i]),
          fun hNeg => hKill (-1) (Or.inr rfl) (fun i => by simp [hNeg i])⟩

/-- **Corollary (Mandatory Same-Order Sign Split for True Native Rank `2|B|+1`):**
Whenever `f` takes opposite signs on every bus pair (`∀ b, f (0, b) = -f (1, b)`), true native
strict rank `2|B|+1` unconditionally forces at least two labels in the SAME order sector (`i.1 = j.1`)
to carry OPPOSITE reached signs (`f i ≠ f j`)! -/
theorem true_native_strict_kernel_forces_sameOrder_sign_split (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOppBus : ∀ b : B, f (0, b) = -f (1, b))
    (Ktilde : Matter)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    ∃ i j : Label B, i.1 = j.1 ∧ f i ≠ f j := by
  by_contra hNoSplit
  push_neg at hNoSplit
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have hConst0 : ∀ b : B, f (0, b) = f (0, b₀) := fun b => hNoSplit (0, b) (0, b₀) rfl
  have hNotOrder := true_native_strict_kernel_forces_f_not_orderSign ctx H hH hd hn hk f Ktilde hCompare
  rcases hf (0, b₀) with h1 | hm1
  · refine hNotOrder.1 fun ⟨c, b⟩ => ?_
    fin_cases c
    · simp [orderSign, hConst0 b, h1]
    · have h0b : f (0, b) = 1 := by rw [hConst0 b, h1]
      have h1b : f (1, b) = -1 := by
        have h := hOppBus b; rw [h0b] at h
        exact neg_eq_iff_eq_neg.mp h.symm
      simp [orderSign, h1b]
  · refine hNotOrder.2 fun ⟨c, b⟩ => ?_
    fin_cases c
    · simp [orderSign, hConst0 b, hm1]
    · have h0b : f (0, b) = -1 := by rw [hConst0 b, hm1]
      have h1b : f (1, b) = 1 := by
        have h := hOppBus b; rw [h0b] at h
        exact neg_inj.mp h.symm
      simp [orderSign, h1b]

/-! ## Section 2: Full-Alphabet Transported-Subspace Coordinate Rigidity & `r = 1` Path-Unitary PPT -/

/-- Hermitian orthogonal complement `Eᗮ = { x | ∀ y ∈ E, yᴴ x = 0 }` on `Vec B = Whole (Label B) → ℂ`. -/
def orthCompl (E : Submodule ℂ (Vec B)) : Submodule ℂ (Vec B) where
  carrier := { x : Vec B | ∀ y ∈ E, star y ⬝ᵥ x = 0 }
  zero_mem' := fun y _ => by simp
  add_mem' := fun {x₁ x₂} hx₁ hx₂ y hy => by rw [dotProduct_add, hx₁ y hy, hx₂ y hy, add_zero]
  smul_mem' := fun c {x} hx y hy => by rw [dotProduct_smul, hx y hy, smul_zero]

omit [Nonempty B] in
theorem star_dotProduct_mulVec_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) (x y : ι → ℂ) :
    star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
    Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

omit [Nonempty B] in
theorem orthCompl_unitary_map {g : Gate B}
    (E : Submodule ℂ (Vec B)) {x' : Vec B} (hx' : x' ∈ orthCompl (E.map g.mulVecLin)) :
    gᴴ *ᵥ x' ∈ orthCompl E := by
  intro y hy
  have hgy : g *ᵥ y ∈ E.map g.mulVecLin := Submodule.mem_map_of_mem hy
  have h0 := hx' (g *ᵥ y) hgy
  rwa [star_dotProduct_mulVec_conjTranspose] at h0

omit [Nonempty B] in
theorem eq_zero_of_star_dotProduct_self {ι : Type*} [Fintype ι] {x : ι → ℂ}
    (hx : star x ⬝ᵥ x = 0) : x = 0 := by
  have hRe : ∑ i : ι, Complex.normSq (x i) = 0 := by
    have h1 : (star x ⬝ᵥ x).re = ∑ i : ι, Complex.normSq (x i) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]; simp
    rw [← h1, hx, Complex.zero_re]
  ext i
  have hi : Complex.normSq (x i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hRe i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp hi

omit [DecidableEq B] [Nonempty B] in
theorem finrank_add_finrank_orthCompl (E : Submodule ℂ (Vec B)) :
    Module.finrank ℂ E + Module.finrank ℂ (orthCompl E) = Fintype.card (Whole (Label B)) := by
  have hDisj : E ⊓ orthCompl E = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxE, hxO⟩
    change x = 0
    exact eq_zero_of_star_dotProduct_self (hxO x hxE)
  have hLe : Module.finrank ℂ E + Module.finrank ℂ (orthCompl E) ≤ Fintype.card (Whole (Label B)) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq E (orthCompl E)
    rw [hDisj, finrank_bot, add_zero] at h1
    have h2 : Module.finrank ℂ (↥(E ⊔ orthCompl E)) ≤ Module.finrank ℂ (Vec B) :=
      Submodule.finrank_le (E ⊔ orthCompl E)
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one] at h2
    omega
  -- Lower bound: `orthCompl E` is the kernel of evaluating `star (b i) ⬝ᵥ ·` on a basis `b` of `E`
  let b := Module.finBasis ℂ E
  let ev : Vec B →ₗ[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    { toFun := fun x i => star (b i : Vec B) ⬝ᵥ x
      map_add' := fun x y => by ext i; simp [dotProduct_add]
      map_smul' := fun c x => by ext i; simp [dotProduct_smul] }
  have hKerSub : LinearMap.ker ev ≤ orthCompl E := by
    intro x hx y hy
    -- Expand `y` in the finite basis `b`
    have hyExp : y = ∑ i : Fin (Module.finrank ℂ E), b.repr ⟨y, hy⟩ i • (b i : Vec B) := by
      have h := b.sum_repr ⟨y, hy⟩
      have hv := congrArg Subtype.val h
      rw [AddSubmonoidClass.coe_finset_sum] at hv
      exact hv.symm
    rw [hyExp]
    have hStarSum : star (∑ i : Fin (Module.finrank ℂ E), b.repr ⟨y, hy⟩ i • (b i : Vec B)) =
        ∑ i : Fin (Module.finrank ℂ E), star (b.repr ⟨y, hy⟩ i) • star (b i : Vec B) := by
      ext k; simp [star_sum, star_mul']
    rw [hStarSum, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_dotProduct]
    have hi : star (b i : Vec B) ⬝ᵥ x = 0 := congrFun (LinearMap.mem_ker.mp hx) i
    rw [hi, smul_zero]
  have hRk := LinearMap.finrank_range_add_finrank_ker ev
  have hRangeLe : Module.finrank ℂ (LinearMap.range ev) ≤ Module.finrank ℂ E := by
    have h1 := Submodule.finrank_le (LinearMap.range ev)
    simpa [Module.finrank_pi_fintype] using h1
  have hKerLe : Module.finrank ℂ (LinearMap.ker ev) ≤ Module.finrank ℂ (orthCompl E) :=
    Submodule.finrank_mono hKerSub
  have hDimVec : Module.finrank ℂ (Vec B) = Fintype.card (Whole (Label B)) := by
    simp [Vec]
  omega

omit [DecidableEq B] [Nonempty B] in
theorem mem_of_orthCompl_orth {E : Submodule ℂ (Vec B)} {z : Vec B}
    (hz : ∀ x ∈ orthCompl E, star x ⬝ᵥ z = 0) : z ∈ E := by
  have hLe : E ≤ orthCompl (orthCompl E) := by
    intro y hy x hx
    have h0 := hx y hy
    have hStar : star (star y ⬝ᵥ x) = star x ⬝ᵥ y := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [← hStar, h0, star_zero]
  have hD1 := finrank_add_finrank_orthCompl E
  have hD2 := finrank_add_finrank_orthCompl (orthCompl E)
  have hEq : E = orthCompl (orthCompl E) := Submodule.eq_of_le_of_finrank_eq hLe (by omega)
  rw [hEq]
  exact hz

/-- **Theorem 2.1 (Full-Alphabet Primal Rank-1 Orbit Forces Transported Seed Invariance):**
If `S ⊆ ctx.G` and `primalFullOrbit ctx S` contains `|x⟩⟨w|` for every `x ∈ Eᗮ` and `w ∈ W ≤ E`,
then for EVERY signed prefix `g ∈ SignedWordSubgroup S`:
1. every matter seed `M ⊗ 1` maps `g • W` into `g • E`, AND
2. every population seed `1 ⊗ E_{jj}` maps `g • W` into `g • E`! -/
theorem fullOrbit_primal_rankOne_forces_seed_invariance (ctx : QuantumContext B)
    {S : Set (Gate B)} (hS : S ⊆ ctx.G)
    {E W : Submodule ℂ (Vec B)}
    (hRankOne : ∀ x ∈ orthCompl E, ∀ w ∈ W,
      Matrix.vecMulVec x (star w) ∈ primalFullOrbit ctx S)
    {g : Gate B} (hg : SignedWordSubgroup S g) :
    (∀ (M : Matter) (u : Vec B), u ∈ W.map g.mulVecLin →
      ((M ⊗ₖ (1 : BusMat B)) *ᵥ u) ∈ E.map g.mulVecLin) ∧
    (∀ (j : Label B) (u : Vec B), u ∈ W.map g.mulVecLin →
      (((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *ᵥ u) ∈ E.map g.mulVecLin) := by
  have hgUnit : gᴴ * g = 1 ∧ g * gᴴ = 1 := ctx.hG_unit g (signedWordSubgroup_subset_G ctx hS hg)
  have hCommon : ∀ (A : Gate B), Aᴴ ∈ dualFullOrbit S → ∀ u ∈ W.map g.mulVecLin,
      A *ᵥ u ∈ E.map g.mulVecLin := by
    intro A hAH u hu
    rcases Submodule.mem_map.mp hu with ⟨w, hw, rfl⟩
    refine mem_of_orthCompl_orth fun x' hx' => ?_
    let x : Vec B := gᴴ *ᵥ x'
    have hx : x ∈ orthCompl E := orthCompl_unitary_map E hx'
    have hY : Matrix.vecMulVec x (star w) ∈ primalFullOrbit ctx S := hRankOne x hx w hw
    have hConj : g * Matrix.vecMulVec x (star w) * gᴴ ∈ primalFullOrbit ctx S :=
      primalFullOrbit_conj_invariant ctx hg hY
    have hEqRank1 : g * Matrix.vecMulVec x (star w) * gᴴ =
        Matrix.vecMulVec x' (star (g *ᵥ w)) := by
      have hgx : g *ᵥ x = x' := by
        simp only [x, Matrix.mulVec_mulVec, hgUnit.2, Matrix.one_mulVec]
      ext a b
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
        Pi.star_apply]
      calc
        ∑ k : Whole (Label B), (∑ l : Whole (Label B), g a l * (x l * star (w k))) * star (g b k)
          = ∑ k : Whole (Label B), ∑ l : Whole (Label B),
              g a l * (x l * star (w k)) * star (g b k) := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
        _ = ∑ l : Whole (Label B), ∑ k : Whole (Label B),
              (g a l * x l) * (star (g b k) * star (w k)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ l : Whole (Label B), g a l * x l) * star (∑ k : Whole (Label B), g b k * w k) := by
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by rw [star_mul']
        _ = (g *ᵥ x) a * star ((g *ᵥ w) b) := rfl
        _ = x' a * star ((g *ᵥ w) b) := by rw [hgx]
    rw [hEqRank1] at hConj
    have hTr0 := dualFullOrbit_orth_primalFullOrbit ctx hS hAH hConj
    have hStar : star (star x' ⬝ᵥ (A *ᵥ (g *ᵥ w))) =
        (Aᴴ * Matrix.vecMulVec x' (star (g *ᵥ w))).trace := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.vecMulVec_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    exact star_eq_zero.mp (hStar.trans hTr0)
  refine ⟨fun M u hu => hCommon (M ⊗ₖ (1 : BusMat B)) ?_ u hu,
          fun j u hu => hCommon ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) ?_ u hu⟩
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    exact matterSeed_mem_dualFullOrbit S Mᴴ
  · have hH : ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ))ᴴ =
        ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) := by
      ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.single_apply, star_mul']
      by_cases hp : p₂ = p₁ <;> by_cases hm1 : m₂ = j <;> by_cases hm2 : m₁ = j <;>
        simp_all [eq_comm]
    rw [hH]
    exact popSeed_mem_dualFullOrbit S j

/-- Mediator tensor subspace `ℂ⁴ ⊗ D = { u : Whole (Label B) → ℂ | ∀ p, (u (p, ·)) ∈ D }`. -/
def tensorSubspace (D : Submodule ℂ (Label B → ℂ)) : Submodule ℂ (Vec B) where
  carrier := { u : Vec B | ∀ p : Path, (fun k => u (p, k)) ∈ D }
  zero_mem' := fun _ => D.zero_mem
  add_mem' := fun hu hv p => D.add_mem (hu p) (hv p)
  smul_mem' := fun c _ hu p => D.smul_mem c (hu p)

/-- Mediator coordinate subspace `ℂ⁴ ⊗ ℂ^{C} = { u | ∀ p, ∀ k ∉ C, u (p, k) = 0 }`. -/
def coordSubspace (C : Finset (Label B)) : Submodule ℂ (Vec B) where
  carrier := { u : Vec B | ∀ (p : Path) (k : Label B), k ∉ C → u (p, k) = 0 }
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hu hv p k hk => by simp [hu p k hk, hv p k hk]
  smul_mem' := fun c _ hu p k hk => by simp [hu p k hk]

/-- Mediator coefficient span `medCoeffSpan U = span { k ↦ u (p, k) | u ∈ U, p ∈ Path }`. -/
def medCoeffSpan (U : Submodule ℂ (Vec B)) : Submodule ℂ (Label B → ℂ) :=
  Submodule.span ℂ { c : Label B → ℂ | ∃ u ∈ U, ∃ p : Path, c = fun k => u (p, k) }

omit [DecidableEq B] [Nonempty B] in
theorem finrank_tensorSubspace (D : Submodule ℂ (Label B → ℂ)) :
    Module.finrank ℂ (tensorSubspace D) = 4 * Module.finrank ℂ D := by
  let e : tensorSubspace D ≃ₗ[ℂ] (Path → D) :=
    { toFun := fun u p => ⟨fun k => u.1 (p, k), u.2 p⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun ⟨p, k⟩ => (f p).1 k, fun p => (f p).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hCard : Fintype.card Path = 4 := by decide
  rw [hCard]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
theorem coordSubspace_eq_tensorSubspace (C : Finset (Label B)) :
    coordSubspace C =
      tensorSubspace
        { carrier := { c : Label B → ℂ | ∀ k ∉ C, c k = 0 }
          zero_mem' := fun _ _ => rfl
          add_mem' := fun h1 h2 k hk => by simp [h1 k hk, h2 k hk]
          smul_mem' := fun a _ h1 k hk => by simp [h1 k hk] } := by
  ext u; rfl

omit [Nonempty B] in
theorem finrank_coordSubspace (C : Finset (Label B)) :
    Module.finrank ℂ (coordSubspace C) = 4 * C.card := by
  let DC : Submodule ℂ (Label B → ℂ) :=
    { carrier := { c : Label B → ℂ | ∀ k ∉ C, c k = 0 }
      zero_mem' := fun _ _ => rfl
      add_mem' := fun h1 h2 k hk => by simp [h1 k hk, h2 k hk]
      smul_mem' := fun a _ h1 k hk => by simp [h1 k hk] }
  have hEq : coordSubspace C = tensorSubspace DC := coordSubspace_eq_tensorSubspace C
  rw [hEq, finrank_tensorSubspace]
  congr 1
  let e : DC ≃ₗ[ℂ] ({k : Label B // k ∈ C} → ℂ) :=
    { toFun := fun c k => c.1 k.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun k => if hk : k ∈ C then f ⟨k, hk⟩ else 0,
         fun k hk => by simp [hk]⟩
      left_inv := fun c => by
        ext k
        by_cases hk : k ∈ C
        · simp [hk]
        · simp [hk, c.2 k hk]
      right_inv := fun f => by ext ⟨k, hk⟩; simp [hk] }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_self, mul_one, Fintype.card_coe]

omit [Nonempty B] in
/-- **Theorem 2.2 (Transported-Subspace Matter & Population Coordinate Rigidity):**
If `U₁, U₂ ≤ Vec B` satisfy:
- `finrank U₂ = 4 * r` and `r ≤ finrank (medCoeffSpan U₁)`,
- every matter seed `M ⊗ 1` maps `U₁` into `U₂`, and
- every population seed `1 ⊗ E_{jj}` maps `U₁` into `U₂`,
then:
1. Matter seeds force `U₂ = ℂ⁴ ⊗ medCoeffSpan U₁` (dimension `r`), AND
2. Population seeds force `medCoeffSpan U₁` to be a coordinate subspace, yielding
   `∃ S_g : Finset (Label B), S_g.card = r ∧ U₂ = coordSubspace S_g`! -/
theorem transported_subspace_matter_and_pop_coordinate_rigidity
    {U₁ U₂ : Submodule ℂ (Vec B)} {r : ℕ}
    (hDimU2 : Module.finrank ℂ U₂ = 4 * r)
    (hDimCoeff : r ≤ Module.finrank ℂ (medCoeffSpan U₁))
    (hMatter : ∀ (M : Matter) (u : Vec B), u ∈ U₁ → ((M ⊗ₖ (1 : BusMat B)) *ᵥ u) ∈ U₂)
    (hPop : ∀ (j : Label B) (u : Vec B), u ∈ U₁ →
      (((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *ᵥ u) ∈ U₂) :
    ∃ S_g : Finset (Label B), S_g.card = r ∧ U₂ = coordSubspace S_g := by
  let D : Submodule ℂ (Label B → ℂ) := medCoeffSpan U₁
  -- Step 1: Matter seeds embed `e_q ⊗ c` into `U₂` for every `q : Path` and `c ∈ D`!
  have hEmbed : ∀ (q : Path) (c : Label B → ℂ), c ∈ D →
      (fun x : Whole (Label B) => if x.1 = q then c x.2 else 0) ∈ U₂ := by
    intro q c hc
    let emb : (Label B → ℂ) →ₗ[ℂ] Vec B :=
      { toFun := fun f x => if x.1 = q then f x.2 else 0
        map_add' := fun f₁ f₂ => by ext ⟨p, k⟩; by_cases hp : p = q <;> simp [hp]
        map_smul' := fun a f => by ext ⟨p, k⟩; by_cases hp : p = q <;> simp [hp] }
    change emb c ∈ U₂
    refine Submodule.span_induction (p := fun f _ => emb f ∈ U₂)
      (fun f hf => ?_) ?_ ?_ ?_ hc
    · rcases hf with ⟨u, hu, p, rfl⟩
      have hM := hMatter (Matrix.single q p (1 : ℂ)) u hu
      have hEq : ((Matrix.single q p (1 : ℂ) ⊗ₖ (1 : BusMat B)) *ᵥ u) =
          emb (fun k => u (p, k)) := by
        ext ⟨p', k'⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.single_apply,
          Matrix.one_apply, emb, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single k']
          · by_cases hp' : p' = q
            · subst hp'; simp
            · simp [hp', Ne.symm hp']
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact (h (Finset.mem_univ k')).elim
        · intro r' _ hr'
          apply Finset.sum_eq_zero; intro k _
          simp [Ne.symm hr']
        · intro h; exact (h (Finset.mem_univ p)).elim
      rwa [hEq] at hM
    · change emb 0 ∈ U₂; rw [map_zero]; exact U₂.zero_mem
    · intro f₁ f₂ _ _ ih1 ih2
      rw [map_add]; exact U₂.add_mem ih1 ih2
    · intro a f _ ih
      rw [map_smul]; exact U₂.smul_mem a ih
  -- Step 2: Therefore `tensorSubspace D ≤ U₂`, forcing `U₂ = tensorSubspace D` by dimension!
  have hTensLe : tensorSubspace D ≤ U₂ := by
    intro v hv
    have hvSum : v = ∑ q : Path, (fun x : Whole (Label B) => if x.1 = q then v (q, x.2) else 0) := by
      ext ⟨p, k⟩
      simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [Ne.symm hqp]
      · intro h; exact (h (Finset.mem_univ p)).elim
    rw [hvSum]
    exact U₂.sum_mem fun q _ => hEmbed q (fun k => v (q, k)) (hv q)
  have hFinLe : 4 * Module.finrank ℂ D ≤ 4 * r := by
    rw [← finrank_tensorSubspace D, ← hDimU2]
    exact Submodule.finrank_mono hTensLe
  have hDimD : Module.finrank ℂ D = r := by
    have hLeR : r ≤ Module.finrank ℂ D := hDimCoeff
    omega
  have hU2Eq : U₂ = tensorSubspace D :=
    (Submodule.eq_of_le_of_finrank_eq hTensLe (by rw [finrank_tensorSubspace D, hDimD, hDimU2])).symm
  -- Step 3: Population seeds force `D` to be the coordinate subspace on `S_g = { j | ∃ c ∈ D, c j ≠ 0 }`!
  let S_g : Finset (Label B) := Finset.univ.filter (fun j => ∃ c ∈ D, c j ≠ 0)
  have hDLe : ∀ c ∈ D, ∀ j ∉ S_g, c j = 0 := by
    intro c hc j hj
    simp only [S_g, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
      not_not] at hj
    exact hj c hc
  have hSingleMem : ∀ j ∈ S_g, (Pi.single (M := fun _ => ℂ) j (1 : ℂ)) ∈ D := by
    intro j hj
    simp only [S_g, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨c, hc, hcj⟩
    -- Some generator `(u, p)` of `D = medCoeffSpan U₁` must have `u (p, j) ≠ 0`!
    have hGen : ∃ u ∈ U₁, ∃ p : Path, u (p, j) ≠ 0 := by
      by_contra hAll0
      push_neg at hAll0
      have hcZero : c j = 0 := by
        refine Submodule.span_induction (p := fun f _ => f j = 0)
          (fun f hf => ?_) rfl (fun f₁ f₂ _ _ h1 h2 => by simp [h1, h2])
          (fun a f _ h1 => by simp [h1]) hc
        rcases hf with ⟨u, hu, p, rfl⟩
        exact hAll0 u hu p
      exact hcj hcZero
    rcases hGen with ⟨u, hu, p, hupj⟩
    have hPv : (((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *ᵥ u) ∈ tensorSubspace D := by
      rw [← hU2Eq]; exact hPop j u hu
    have hSlice := hPv p
    have hSliceEq : (fun k : Label B =>
        (((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *ᵥ u) (p, k)) =
        u (p, j) • (Pi.single (M := fun _ => ℂ) j (1 : ℂ)) := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.single_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single j]
        · by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj, Ne.symm hkj]
        · intro m _ hmj; simp [Ne.symm hmj]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · intro r' _ hr'
        apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hr']
      · intro h; exact (h (Finset.mem_univ p)).elim
    rw [hSliceEq] at hSlice
    have hSc := D.smul_mem (u (p, j))⁻¹ hSlice
    rwa [smul_smul, inv_mul_cancel₀ hupj, one_smul] at hSc
  have hU2Coord : U₂ = coordSubspace S_g := by
    rw [hU2Eq]
    ext v
    change (∀ p : Path, (fun k => v (p, k)) ∈ D) ↔
      (∀ (p : Path) (k : Label B), k ∉ S_g → v (p, k) = 0)
    constructor
    · intro hv p k hk
      exact hDLe _ (hv p) k hk
    · intro hv p
      have hExpand : (fun k : Label B => v (p, k)) =
          ∑ j ∈ S_g, v (p, j) • (Pi.single (M := fun _ => ℂ) j (1 : ℂ)) := by
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hk : k ∈ S_g
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
          · intro h; exact (h hk).elim
        · rw [hv p k hk]
          refine (Finset.sum_eq_zero fun j hj => ?_).symm
          have hkj : k ≠ j := fun h => hk (h ▸ hj)
          simp [Pi.single_eq_of_ne hkj]
      rw [hExpand]
      exact D.sum_mem fun j hj => D.smul_mem (v (p, j)) (hSingleMem j hj)
  have hCard : S_g.card = r := by
    have h1 := finrank_coordSubspace S_g
    rw [← hU2Coord, hDimU2] at h1
    omega
  exact ⟨S_g, hCard, hU2Coord⟩

/-- Direct combination of Theorems 2.1 and 2.2: under `S ⊆ ctx.G` and full primal rank-1 saturation
for `(E, W)`, every signed prefix `g ∈ SignedWordSubgroup S` with `finrank E = 4 * r` and
`r ≤ finrank (medCoeffSpan (g • W))` transports `E` to an exact coordinate subspace `coordSubspace S_g`
of size `r`! -/
theorem fullOrbit_primal_rankOne_transported_coordSubspace (ctx : QuantumContext B)
    {S : Set (Gate B)} (hS : S ⊆ ctx.G)
    {E W : Submodule ℂ (Vec B)} {r : ℕ}
    (hDimE : Module.finrank ℂ E = 4 * r)
    (hRankOne : ∀ x ∈ orthCompl E, ∀ w ∈ W,
      Matrix.vecMulVec x (star w) ∈ primalFullOrbit ctx S)
    {g : Gate B} (hg : SignedWordSubgroup S g)
    (hDimCoeff : r ≤ Module.finrank ℂ (medCoeffSpan (W.map g.mulVecLin))) :
    ∃ S_g : Finset (Label B), S_g.card = r ∧ E.map g.mulVecLin = coordSubspace S_g := by
  have hgUnit : gᴴ * g = 1 ∧ g * gᴴ = 1 := ctx.hG_unit g (signedWordSubgroup_subset_G ctx hS hg)
  have hInj : Function.Injective g.mulVecLin := by
    intro v₁ v₂ h
    have h' := congrArg (gᴴ *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, hgUnit.1] using h'
  have hDimMap : Module.finrank ℂ (E.map g.mulVecLin) = 4 * r := by
    rw [← (Submodule.equivMapOfInjective g.mulVecLin hInj E).finrank_eq, hDimE]
  obtain ⟨hMat, hPop⟩ := fullOrbit_primal_rankOne_forces_seed_invariance ctx hS hRankOne hg
  exact transported_subspace_matter_and_pop_coordinate_rigidity hDimMap hDimCoeff hMat hPop

omit [Nonempty B] in
/-- A unitary Site-A gate mapping `coordSubspace {k₁}` into `coordSubspace {k₂}` restricts along
`k₁ → k₂` to a `2 × 2` Alice unitary `uA ⊗ₖ 1` (EVEN when `k₁ ≠ k₂`, handling label eviction!). -/
theorem localLiftA_maps_coordSubspace_singleton (U : LocalMat B) (k₁ k₂ : Label B)
    (hUnit : (localLiftA U)ᴴ * localLiftA U = 1 ∧ localLiftA U * (localLiftA U)ᴴ = 1)
    (hMap : (coordSubspace ({k₁} : Finset (Label B))).map (localLiftA U).mulVecLin ≤
      coordSubspace ({k₂} : Finset (Label B))) :
    ∃ uA : QMat, (uAᴴ * uA = 1 ∧ uA * uAᴴ = 1) ∧
      localLiftA U * labelProj k₁ = (uA ⊗ₖ (1 : QMat)) ⊗ₖ Matrix.single k₂ k₁ (1 : ℂ) := by
  let uA : QMat := fun a₁ a₂ => U (a₁, k₂) (a₂, k₁)
  have hZeroOut : ∀ (a₁ a₂ : Qubit) (m : Label B), m ≠ k₂ → U (a₁, m) (a₂, k₁) = 0 := by
    intro a₁ a₂ m hm
    let e : Vec B := Pi.single ((a₂, 0), k₁) (1 : ℂ)
    have heMem : e ∈ coordSubspace ({k₁} : Finset (Label B)) := by
      intro p k hk
      have hne : ((p, k) : Whole (Label B)) ≠ ((a₂, 0), k₁) := fun h =>
        hk (Finset.mem_singleton.mpr (congrArg Prod.snd h))
      exact Pi.single_eq_of_ne hne _
    have hIm : (localLiftA U) *ᵥ e ∈ coordSubspace ({k₂} : Finset (Label B)) :=
      hMap (Submodule.mem_map_of_mem heMem)
    have h0 := hIm (a₁, 0) m (by simp [hm])
    have hEval : ((localLiftA U) *ᵥ e) ((a₁, 0), m) = U (a₁, m) (a₂, k₁) := by
      simp only [Matrix.mulVec, dotProduct, e]
      rw [Finset.sum_eq_single ((a₂, 0), k₁)]
      · simp [localLiftA_apply]
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rwa [hEval] at h0
  have huL : uAᴴ * uA = 1 := by
    ext a₁ a₂
    have h1 := congrFun (congrFun hUnit.1 ((a₁, 0), k₁)) ((a₂, 0), k₁)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)] at h1
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h1
    simp only [localLiftA_apply] at h1
    have hSum : ∑ a : Qubit, ∑ b : Qubit, ∑ m : Label B,
        star ((if b = 0 then (1 : ℂ) else 0) * U (a, m) (a₁, k₁)) *
          ((if b = 0 then (1 : ℂ) else 0) * U (a, m) (a₂, k₁)) =
        ∑ a : Qubit, star (U (a, k₂) (a₁, k₁)) * U (a, k₂) (a₂, k₁) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (0 : Qubit)]
      · rw [Finset.sum_eq_single k₂]
        · simp
        · intro m _ hm; simp [hZeroOut a a₁ m hm]
        · intro h; exact (h (Finset.mem_univ k₂)).elim
      · intro b _ hb; apply Finset.sum_eq_zero; intro m _; simp [hb]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    rw [hSum] at h1
    simpa [uA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
  refine ⟨uA, ⟨huL, mul_eq_one_comm.mp huL⟩, ?_⟩
  ext ⟨⟨a₁, b₁⟩, i⟩ ⟨⟨a₂, b₂⟩, j⟩
  simp only [Matrix.mul_apply, labelProj_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.single_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  rw [Finset.sum_eq_single (a₂, b₂)]
  · rw [Finset.sum_eq_single k₁]
    · simp only [localLiftA_apply]
      by_cases hj : k₁ = j
      · subst hj
        by_cases hi : k₂ = i
        · subst hi
          by_cases hb : b₁ = b₂ <;> simp [uA, hb]
        · simp [hi, hZeroOut a₁ a₂ i (Ne.symm hi)]
      · simp [hj]
    · intro m _ hm; simp [Ne.symm hm]
    · intro h; exact (h (Finset.mem_univ k₁)).elim
  · intro r _ hr; apply Finset.sum_eq_zero; intro m _; simp [hr]
  · intro h; exact (h (Finset.mem_univ (a₂, b₂))).elim

omit [Nonempty B] in
/-- A unitary Site-B gate mapping `coordSubspace {k₁}` into `coordSubspace {k₂}` restricts along
`k₁ → k₂` to a `2 × 2` Bob unitary `1 ⊗ₖ uB` (EVEN when `k₁ ≠ k₂`, handling label eviction!). -/
theorem localLiftB_maps_coordSubspace_singleton (U : LocalMat B) (k₁ k₂ : Label B)
    (hUnit : (localLiftB U)ᴴ * localLiftB U = 1 ∧ localLiftB U * (localLiftB U)ᴴ = 1)
    (hMap : (coordSubspace ({k₁} : Finset (Label B))).map (localLiftB U).mulVecLin ≤
      coordSubspace ({k₂} : Finset (Label B))) :
    ∃ uB : QMat, (uBᴴ * uB = 1 ∧ uB * uBᴴ = 1) ∧
      localLiftB U * labelProj k₁ = ((1 : QMat) ⊗ₖ uB) ⊗ₖ Matrix.single k₂ k₁ (1 : ℂ) := by
  let uB : QMat := fun b₁ b₂ => U (b₁, k₂) (b₂, k₁)
  have hZeroOut : ∀ (b₁ b₂ : Qubit) (m : Label B), m ≠ k₂ → U (b₁, m) (b₂, k₁) = 0 := by
    intro b₁ b₂ m hm
    let e : Vec B := Pi.single ((0, b₂), k₁) (1 : ℂ)
    have heMem : e ∈ coordSubspace ({k₁} : Finset (Label B)) := by
      intro p k hk
      have hne : ((p, k) : Whole (Label B)) ≠ ((0, b₂), k₁) := fun h =>
        hk (Finset.mem_singleton.mpr (congrArg Prod.snd h))
      exact Pi.single_eq_of_ne hne _
    have hIm : (localLiftB U) *ᵥ e ∈ coordSubspace ({k₂} : Finset (Label B)) :=
      hMap (Submodule.mem_map_of_mem heMem)
    have h0 := hIm (0, b₁) m (by simp [hm])
    have hEval : ((localLiftB U) *ᵥ e) ((0, b₁), m) = U (b₁, m) (b₂, k₁) := by
      simp only [Matrix.mulVec, dotProduct, e]
      rw [Finset.sum_eq_single ((0, b₂), k₁)]
      · simp [localLiftB_apply]
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rwa [hEval] at h0
  have huL : uBᴴ * uB = 1 := by
    ext b₁ b₂
    have h1 := congrFun (congrFun hUnit.1 ((0, b₁), k₁)) ((0, b₂), k₁)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)] at h1
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h1
    simp only [localLiftB_apply] at h1
    have hSum : ∑ a : Qubit, ∑ b : Qubit, ∑ m : Label B,
        star ((if a = 0 then (1 : ℂ) else 0) * U (b, m) (b₁, k₁)) *
          ((if a = 0 then (1 : ℂ) else 0) * U (b, m) (b₂, k₁)) =
        ∑ b : Qubit, star (U (b, k₂) (b₁, k₁)) * U (b, k₂) (b₂, k₁) := by
      rw [Finset.sum_eq_single (0 : Qubit)]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single k₂]
        · simp
        · intro m _ hm; simp [hZeroOut b b₁ m hm]
        · intro h; exact (h (Finset.mem_univ k₂)).elim
      · intro a _ ha
        apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro m _; simp [ha]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    rw [hSum] at h1
    simpa [uB, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
  refine ⟨uB, ⟨huL, mul_eq_one_comm.mp huL⟩, ?_⟩
  ext ⟨⟨a₁, b₁⟩, i⟩ ⟨⟨a₂, b₂⟩, j⟩
  simp only [Matrix.mul_apply, labelProj_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.single_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  rw [Finset.sum_eq_single (a₂, b₂)]
  · rw [Finset.sum_eq_single k₁]
    · simp only [localLiftB_apply]
      by_cases hj : k₁ = j
      · subst hj
        by_cases hi : k₂ = i
        · subst hi
          by_cases ha : a₁ = a₂ <;> simp [uB, ha]
        · simp [hi, hZeroOut b₁ b₂ i (Ne.symm hi)]
      · simp [hj]
    · intro m _ hm; simp [Ne.symm hm]
    · intro h; exact (h (Finset.mem_univ k₁)).elim
  · intro r _ hr; apply Finset.sum_eq_zero; intro m _; simp [hr]
  · intro h; exact (h (Finset.mem_univ (a₂, b₂))).elim

omit [Nonempty B] in
private theorem single_mul_single_bus (k₃ k₂ k₁ : Label B) :
    (Matrix.single k₃ k₂ (1 : ℂ) : BusMat B) * Matrix.single k₂ k₁ (1 : ℂ) =
      Matrix.single k₃ k₁ (1 : ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single k₂]
  · by_cases hi : k₃ = i <;> by_cases hj : k₁ = j <;> simp [hi, hj]
  · intro m _ hm; simp [Ne.symm hm]
  · intro h; exact (h (Finset.mem_univ k₂)).elim

omit [Nonempty B] in
/-- **Theorem 2.3 (`r = 1` Transported-Subspace Path Product-Unitary Reduction):**
If a local word `word : List (LocalLetter B)` of unitaries transports a singleton coordinate
subspace along a label path `k : Fin (word.length + 1) → Label B`
(`∀ t : Fin word.length, (coordSubspace {k t.castSucc}).map (word[t]).toMatrix.mulVecLin ≤ coordSubspace {k t.succ}`),
then `localCircuit word` restricts along `k 0 → k (Fin.last word.length)` to a local product
unitary `UA ⊗ₖ UB`! (Handles arbitrary label-evicting paths with ZERO `[l, labelProj k] = 0` assumption!) -/
theorem localCircuit_transport_path_product_unitary
    (word : List (LocalLetter B))
    (k : Fin (word.length + 1) → Label B)
    (hUnit : ∀ l ∈ word, l.toMatrixᴴ * l.toMatrix = 1 ∧ l.toMatrix * l.toMatrixᴴ = 1)
    (hPath : ∀ t : Fin word.length,
      (coordSubspace ({k t.castSucc} : Finset (Label B))).map (word.get t).toMatrix.mulVecLin ≤
        coordSubspace ({k t.succ} : Finset (Label B))) :
    ∃ UA UB : QMat, (UAᴴ * UA = 1 ∧ UA * UAᴴ = 1) ∧ (UBᴴ * UB = 1 ∧ UB * UBᴴ = 1) ∧
      localCircuit word * labelProj (k 0) =
        (UA ⊗ₖ UB) ⊗ₖ Matrix.single (k (Fin.last word.length)) (k 0) (1 : ℂ) := by
  induction word with
  | nil =>
    refine ⟨1, 1, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ?_⟩
    simp only [localCircuit, Matrix.one_mul, labelProj]
    congr 1
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  | cons l s ih =>
    let k' : Fin (s.length + 1) → Label B := fun i => k i.succ
    have hUnitS : ∀ l' ∈ s, l'.toMatrixᴴ * l'.toMatrix = 1 ∧ l'.toMatrix * l'.toMatrixᴴ = 1 :=
      fun l' hl' => hUnit l' (List.mem_cons_of_mem l hl')
    have hPathS : ∀ t : Fin s.length,
        (coordSubspace ({k' t.castSucc} : Finset (Label B))).map (s.get t).toMatrix.mulVecLin ≤
          coordSubspace ({k' t.succ} : Finset (Label B)) := by
      intro t
      have h := hPath t.succ
      simpa [k'] using h
    obtain ⟨UA, UB, hUA, hUB, hRestS⟩ := ih k' hUnitS hPathS
    have hStep0 : (coordSubspace ({k 0} : Finset (Label B))).map l.toMatrix.mulVecLin ≤
        coordSubspace ({k' 0} : Finset (Label B)) := by
      have h := hPath ⟨0, Nat.succ_pos _⟩
      simpa [k'] using h
    have hUl := hUnit l List.mem_cons_self
    have hLabelLeft : ∀ (M : Matter) (a b : Label B),
        labelProj a * (M ⊗ₖ Matrix.single a b (1 : ℂ)) = M ⊗ₖ Matrix.single a b (1 : ℂ) := by
      intro M a b
      rw [labelProj, ← Matrix.mul_kronecker_mul, Matrix.one_mul, single_mul_single_bus]
    have hLast : k' (Fin.last s.length) = k (Fin.last (l :: s).length) := by
      simp [k', Fin.last]
    rw [hLast] at hRestS
    cases l with
    | siteA U =>
      change (localLiftA U)ᴴ * localLiftA U = 1 ∧ localLiftA U * (localLiftA U)ᴴ = 1 at hUl
      obtain ⟨uA, huA, hRestA⟩ := localLiftA_maps_coordSubspace_singleton U (k 0) (k' 0) hUl hStep0
      refine ⟨UA * uA, UB, ?_, hUB, ?_⟩
      · refine ⟨?_, ?_⟩
        · calc
            (UA * uA)ᴴ * (UA * uA) = uAᴴ * (UAᴴ * UA) * uA := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hUA.1, Matrix.mul_one, huA.1]
        · calc
            (UA * uA) * (UA * uA)ᴴ = UA * (uA * uAᴴ) * UAᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [huA.2, Matrix.mul_one, hUA.2]
      · calc
          localCircuit (LocalLetter.siteA U :: s) * labelProj (k 0)
            = localCircuit s * (localLiftA U * labelProj (k 0)) := by
              simp only [localCircuit, LocalLetter.toMatrix, Matrix.mul_assoc]
          _ = localCircuit s * (labelProj (k' 0) * ((uA ⊗ₖ (1 : QMat)) ⊗ₖ Matrix.single (k' 0) (k 0) 1)) := by
              rw [hRestA, hLabelLeft]
          _ = (localCircuit s * labelProj (k' 0)) * ((uA ⊗ₖ (1 : QMat)) ⊗ₖ Matrix.single (k' 0) (k 0) 1) := by
              simp only [Matrix.mul_assoc]
          _ = ((UA ⊗ₖ UB) ⊗ₖ Matrix.single (k (Fin.last (LocalLetter.siteA U :: s).length)) (k' 0) 1) *
                ((uA ⊗ₖ (1 : QMat)) ⊗ₖ Matrix.single (k' 0) (k 0) 1) := by
              rw [hRestS]
          _ = ((UA * uA) ⊗ₖ UB) ⊗ₖ Matrix.single (k (Fin.last (LocalLetter.siteA U :: s).length)) (k 0) 1 := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
                single_mul_single_bus]
    | siteB U =>
      change (localLiftB U)ᴴ * localLiftB U = 1 ∧ localLiftB U * (localLiftB U)ᴴ = 1 at hUl
      obtain ⟨uB, huB, hRestB⟩ := localLiftB_maps_coordSubspace_singleton U (k 0) (k' 0) hUl hStep0
      refine ⟨UA, UB * uB, hUA, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · calc
            (UB * uB)ᴴ * (UB * uB) = uBᴴ * (UBᴴ * UB) * uB := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hUB.1, Matrix.mul_one, huB.1]
        · calc
            (UB * uB) * (UB * uB)ᴴ = UB * (uB * uBᴴ) * UBᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [huB.2, Matrix.mul_one, hUB.2]
      · calc
          localCircuit (LocalLetter.siteB U :: s) * labelProj (k 0)
            = localCircuit s * (localLiftB U * labelProj (k 0)) := by
              simp only [localCircuit, LocalLetter.toMatrix, Matrix.mul_assoc]
          _ = localCircuit s * (labelProj (k' 0) * (((1 : QMat) ⊗ₖ uB) ⊗ₖ Matrix.single (k' 0) (k 0) 1)) := by
              rw [hRestB, hLabelLeft]
          _ = (localCircuit s * labelProj (k' 0)) * (((1 : QMat) ⊗ₖ uB) ⊗ₖ Matrix.single (k' 0) (k 0) 1) := by
              simp only [Matrix.mul_assoc]
          _ = ((UA ⊗ₖ UB) ⊗ₖ Matrix.single (k (Fin.last (LocalLetter.siteB U :: s).length)) (k' 0) 1) *
                (((1 : QMat) ⊗ₖ uB) ⊗ₖ Matrix.single (k' 0) (k 0) 1) := by
              rw [hRestS]
          _ = (UA ⊗ₖ (UB * uB)) ⊗ₖ Matrix.single (k (Fin.last (LocalLetter.siteB U :: s).length)) (k 0) 1 := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
                single_mul_single_bus]

/-- **Theorem 2.4 (`r = 1` Transported-Subspace Path PPT Theorem):**
If `word` transports `coordSubspace {k 0}` along any singleton coordinate-subspace path
`{k 0} → {k 1} → … → {k m}`, then `terminalMatter ctx (Matrix.single (k 0) (k 0) 1)` is
separable and PPT (`PosSemidef` under `partialTranspose`)! -/
theorem transported_subspace_r1_path_unitary_ppt (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (k : Fin (word.length + 1) → Label B)
    (hT : localCircuit word = ctx.T)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hPath : ∀ t : Fin word.length,
      (coordSubspace ({k t.castSucc} : Finset (Label B))).map (word.get t).toMatrix.mulVecLin ≤
        coordSubspace ({k t.succ} : Finset (Label B))) :
    (Classification.partialTranspose (terminalMatter ctx (Matrix.single (k 0) (k 0) (1 : ℂ)))).PosSemidef := by
  have hUnit : ∀ l ∈ word, l.toMatrixᴴ * l.toMatrix = 1 ∧ l.toMatrix * l.toMatrixᴴ = 1 :=
    fun l hl => ctx.hG_unit l.toMatrix (hWord l hl)
  obtain ⟨UA, UB, hUA, hUB, hRest⟩ :=
    localCircuit_transport_path_product_unitary word k hUnit hPath
  rw [hT] at hRest
  let kEnd := k (Fin.last word.length)
  have hTermEq : terminalMatter ctx (Matrix.single (k 0) (k 0) (1 : ℂ)) =
      (UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ := by
    have hProjId : ctx.ω.matrix ⊗ₖ Matrix.single (k 0) (k 0) (1 : ℂ) =
        labelProj (k 0) * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) * (labelProj (k 0))ᴴ := by
      have hH : (labelProj (k 0)).IsHermitian := by
        ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
        simp only [Matrix.conjTranspose_apply, labelProj_apply]
        by_cases hp : p₂ = p₁ <;> by_cases hm1 : m₂ = k 0 <;> by_cases hm2 : m₁ = k 0 <;>
          simp_all [eq_comm]
      rw [hH.eq, labelProj, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, single_mul_single_bus]
    have hConj : ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single (k 0) (k 0) (1 : ℂ)) * ctx.Tᴴ =
        ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) ⊗ₖ Matrix.single kEnd kEnd (1 : ℂ) := by
      calc
        ctx.T * (ctx.ω.matrix ⊗ₖ Matrix.single (k 0) (k 0) (1 : ℂ)) * ctx.Tᴴ
          = (ctx.T * labelProj (k 0)) * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) * (ctx.T * labelProj (k 0))ᴴ := by
              rw [hProjId]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = ((UA ⊗ₖ UB) ⊗ₖ Matrix.single kEnd (k 0) (1 : ℂ)) *
              (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) *
              ((UA ⊗ₖ UB)ᴴ ⊗ₖ (Matrix.single kEnd (k 0) (1 : ℂ))ᴴ) := by
              rw [hRest, Matrix.conjTranspose_kronecker]
        _ = ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) ⊗ₖ
              (Matrix.single kEnd (k 0) (1 : ℂ) * (1 : BusMat B) * (Matrix.single kEnd (k 0) (1 : ℂ))ᴴ) := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        _ = ((UA ⊗ₖ UB) * ctx.ω.matrix * (UA ⊗ₖ UB)ᴴ) ⊗ₖ Matrix.single kEnd kEnd (1 : ℂ) := by
              congr 1
              rw [Matrix.mul_one]
              ext i j
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
              rw [Finset.sum_eq_single (k 0)]
              · by_cases hi : kEnd = i <;> by_cases hj : kEnd = j <;> simp [hi, hj]
              · intro m _ hm; simp [Ne.symm hm]
              · intro h; exact (h (Finset.mem_univ (k 0))).elim
    unfold terminalMatter
    rw [hConj]
    ext p q
    simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single kEnd]
    · simp
    · intro m _ hm; simp [Ne.symm hm]
    · intro h; exact (h (Finset.mem_univ kEnd)).elim
  rw [hTermEq]
  exact Classification.separable_partialTranspose_positive _
    (separableMatrix_conj_local_product ctx.ω.matrix ctx.hSep UA UB hUA.1 hUB.1)

/-- Immediate `False` contradiction whenever a label `k 0` follows a singleton coordinate-subspace
transport path along `word` while `terminalMatter ctx (E_{k 0, k 0})` is NPT. -/
theorem false_of_transported_subspace_r1_path_and_npt_block (ctx : QuantumContext B)
    (word : List (LocalLetter B)) (k : Fin (word.length + 1) → Label B)
    (hT : localCircuit word = ctx.T)
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hPath : ∀ t : Fin word.length,
      (coordSubspace ({k t.castSucc} : Finset (Label B))).map (word.get t).toMatrix.mulVecLin ≤
        coordSubspace ({k t.succ} : Finset (Label B)))
    (hNPT : ¬ (Classification.partialTranspose (terminalMatter ctx (Matrix.single (k 0) (k 0) (1 : ℂ)))).PosSemidef) :
    False :=
  hNPT (transported_subspace_r1_path_unitary_ppt ctx word k hT hWord hPath)

/-! ## Section 3: Exact Reached-Sign Sector Dual-Pencil Reduction & Positive-Readout Domination -/

/-- **Exact Entrywise Dual-Channel / Mediator-Pencil Identity (Every Finite Nonempty Bus `B`):**
Under the TRUE native strict kernel `hk`, for every vector `v : Path → ℂ`,
`terminalMatterDual ctx (Classification.partialTranspose (Matrix.vecMulVec v (star v))) = mediatorMatrix ctx H v`! -/
theorem terminalMatterDual_pt_rankOne_eq_mediatorMatrix (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (v : Path → ℂ) :
    terminalMatterDual ctx (Classification.partialTranspose (Matrix.vecMulVec v (star v))) =
      mediatorMatrix ctx H v := by
  ext i j
  -- Read `(i, j)` entry via `Tr(A * E_{j, i}) = A i j`!
  have hEntry (A : BusMat B) : A i j = (A * Matrix.single j i (1 : ℂ)).trace := by
    rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
  rw [hEntry (terminalMatterDual ctx (Classification.partialTranspose (Matrix.vecMulVec v (star v)))),
    terminalMatterDual_pt_rankOne_trace]
  change star v ⬝ᵥ (terminalPT ctx (Matrix.single j i (1 : ℂ)) *ᵥ v) = mediatorMatrix ctx H v i j
  have hDecomp := ctx_strict_terminalPT_decomp ctx H hH hd hn hk (Matrix.single j i (1 : ℂ))
  rw [hDecomp]
  have hQuadAdd (A C : Matter) :
      star v ⬝ᵥ ((A + C) *ᵥ v) = star v ⬝ᵥ (A *ᵥ v) + star v ⬝ᵥ (C *ᵥ v) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  have hQuadSmul (z : ℂ) (A : Matter) :
      star v ⬝ᵥ ((z • A) *ᵥ v) = z * (star v ⬝ᵥ (A *ᵥ v)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hQuadSum (s : Finset (Label B)) (g : Label B → Matter) :
      star v ⬝ᵥ ((∑ k ∈ s, g k) *ᵥ v) = ∑ k ∈ s, star v ⬝ᵥ (g k *ᵥ v) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hQuadAdd, ih]
  rw [hQuadAdd, hQuadSum Finset.univ, hQuadSmul]
  simp_rw [hQuadSmul]
  have hTrH : (H * Matrix.single j i (1 : ℂ)).trace = H i j := by
    rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
  rw [hTrH]
  simp only [mediatorMatrix, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hSumDiag : (∑ k : Label B, (Matrix.single i i (1 : ℂ) : BusMat B) k k *
        (star v ⬝ᵥ (terminalPT ctx (Matrix.single k k 1) *ᵥ v))) =
        star v ⬝ᵥ (terminalPT ctx (Matrix.single i i 1) *ᵥ v) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hSumDiag, hd i]
    simp
  · have hSumZero : (∑ k : Label B, (Matrix.single j i (1 : ℂ) : BusMat B) k k *
        (star v ⬝ᵥ (terminalPT ctx (Matrix.single k k 1) *ᵥ v))) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hNot : ¬ (j = k ∧ i = k) := fun ⟨h1, h2⟩ => hij (h2.trans h1.symm)
      simp [hNot]
    rw [hSumZero, zero_add, if_neg hij, zero_add]
    ring

/-- **Exact Shifted Dual-Channel / Margin-Pencil Equality at Literal `11/1000`:** -/
theorem terminalMatterDual_pt_rankOne_add_margin_eq_shiftedMarginPencil (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (v : Path → ℂ) :
    terminalMatterDual ctx (Classification.partialTranspose (Matrix.vecMulVec v (star v))) +
      ((11 / 1000 : ℝ) : ℂ) • (1 : BusMat B) =
    shiftedMarginPencil ctx H v := by
  rw [terminalMatterDual_pt_rankOne_eq_mediatorMatrix ctx H hH hd hn hk v, shiftedMarginPencil,
    add_comm]
  norm_num

/-- **Reached-Sign Sector Block-Diagonal Decoupling of the Shifted Dual Test (`s = +1` & `s = -1`):**
Combines `terminalMatterDual_pt_rankOne_add_margin_eq_shiftedMarginPencil`,
`ctx_strict_H_zero_across_sign_sectors` (`IGGIMarginPencil.lean:142`), and
`shiftedMarginPencil_posSemidef_iff_signSectors` (`IGGIMarginPencil.lean:580`)! -/
theorem terminalMatterDual_pt_rankOne_add_margin_posSemidef_iff_signSectors
    (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (v : Path → ℂ) :
    (terminalMatterDual ctx (Classification.partialTranspose (Matrix.vecMulVec v (star v))) +
        ((11 / 1000 : ℝ) : ℂ) • (1 : BusMat B)).PosSemidef ↔
      (shiftedMarginPencilSector ctx H f 1 v).PosSemidef ∧
      (shiftedMarginPencilSector ctx H f (-1) v).PosSemidef := by
  rw [terminalMatterDual_pt_rankOne_add_margin_eq_shiftedMarginPencil ctx H hH hd hn hk v]
  exact shiftedMarginPencil_posSemidef_iff_signSectors ctx H hH f hf
    (ctx_strict_H_zero_across_sign_sectors ctx H hH hk f hf Ktilde hKh hKsq hComm hCompare) v

/-- **Positive-Readout Sector Budget Domination Predicate on `S`:**
Exact diagonal budget inequality for `s ∈ {1, -1}` feeding `shiftedMarginPencilSector_posSemidef_of_diag_budget`
(`R1PositiveCone.lean:792`). -/
def SectorDiagBudgetHolds (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ) : Prop :=
  let H_s := sectorH H f s
  let a : {i : Label B // f i = s} → ℝ := fun i =>
    (11 / 1000 : ℝ) + (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re
  let b : ℝ := (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re
  ((b = 0 ∨ H_s = 0) → ∀ i, 0 ≤ a i) ∧
  ((0 < b ∧ H_s ≠ 0) → (fun i => a i / b) ∈ closedBudgetCone (posBudgetSet ctx S H f s)) ∧
  ((b < 0 ∧ H_s ≠ 0) → (fun i => a i / (-b)) ∈ closedBudgetCone (negBudgetSet ctx S H f s))

theorem sectorDiagBudgetHolds_mono (ctx : QuantumContext B) {S₁ S₂ : Set (Gate B)} (hSub : S₁ ⊆ S₂)
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ)
    (hB : SectorDiagBudgetHolds ctx S₁ H f s v) :
    SectorDiagBudgetHolds ctx S₂ H f s v :=
  ⟨hB.1,
   fun h => closedBudgetCone_mono (posBudgetSet_mono ctx hSub H f s) (hB.2.1 h),
   fun h => closedBudgetCone_mono (negBudgetSet_mono ctx hSub H f s) (hB.2.2 h)⟩

/-- **Reached-Sign Sector Positive-Readout Domination → Shifted Rank-1 Dual Positivity:** -/
theorem terminalMatterDual_pt_rankOne_margin_of_sector_diag_budget
    (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (v : Path → ℂ)
    (hPos : SectorDiagBudgetHolds ctx S H f 1 v)
    (hNeg : SectorDiagBudgetHolds ctx S H f (-1) v) :
    (terminalMatterDual ctx (Classification.partialTranspose (Matrix.vecMulVec v (star v))) +
        ((11 / 1000 : ℝ) : ℂ) • (1 : BusMat B)).PosSemidef := by
  rw [terminalMatterDual_pt_rankOne_add_margin_posSemidef_iff_signSectors ctx H hH hd hn hk
    f hf Ktilde hKh hKsq hComm hCompare v]
  exact ⟨shiftedMarginPencilSector_posSemidef_of_diag_budget ctx S H hH f 1 v hPos,
         shiftedMarginPencilSector_posSemidef_of_diag_budget ctx S H hH f (-1) v hNeg⟩

/-- **Direct Native `11/1000` Return via Reached-Sign Sector Positive-Readout Domination:** -/
theorem not_gie_of_strictB2_sector_diag_budget
    (m : Model) (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (Ktilde : Matter) (hKh : Ktilde.IsHermitian) (hKsq : Ktilde * Ktilde = 1)
    (hComm : Commute Ktilde ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
      (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hBudgets : ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
      SectorDiagBudgetHolds ctx S H f 1 v ∧ SectorDiagBudgetHolds ctx S H f (-1) v) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  not_gie_of_terminalMatterDual_rankOne_margin m ctx ρ hOut fun v hv =>
    terminalMatterDual_pt_rankOne_margin_of_sector_diag_budget ctx S H hH hd hn hk
      f hf Ktilde hKh hKsq hComm hCompare v (hBudgets v hv).1 (hBudgets v hv).2

/-! ## Section 4: Cleanly Strict-II-Scoped All-Bus & Literal Model-Level Master Returns -/

/-- Explicit Strict-B2 Case-II data bundle carrying the TRUE native strict kernel `hk` and the
weighted reached comparison `hCompare` (including opposite signs across bus pairs). -/
structure StrictIIContextData (ctx : QuantumContext B) where
  H : BusMat B
  hH : H.IsHermitian
  hd : ∀ i, H i i = 0
  hn : H ≠ 0
  hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
    (∀ i, X i i = 0) ∧ (H * X).trace = 0
  f : Label B → ℂ
  hf : ∀ i, f i = 1 ∨ f i = -1
  hOppBus : ∀ b : B, f (0, b) = -f (1, b)
  Ktilde : Matter
  hKh : Ktilde.IsHermitian
  hKsq : Ktilde * Ktilde = 1
  hComm : Commute Ktilde ctx.ω.matrix
  hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat B)) =
    (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f

/-- Every `StrictIIContextData` automatically satisfies `Tr(K ω) ≠ 0`, `f ≠ ±orderSign`,
same-order sign splitting, and cross-sign decoupling of `H`. -/
theorem StrictIIContextData.native_structural_invariants {ctx : QuantumContext B}
    (d : StrictIIContextData ctx) :
    (d.Ktilde * ctx.ω.matrix).trace ≠ 0 ∧
    (¬ ∀ i : Label B, d.f i = orderSign i.1) ∧
    (¬ ∀ i : Label B, d.f i = -orderSign i.1) ∧
    (∃ i j : Label B, i.1 = j.1 ∧ d.f i ≠ d.f j) ∧
    (∀ i j : Label B, d.f i ≠ d.f j → d.H i j = 0) := by
  have hTr := true_native_strict_kernel_forces_trK_ne_zero ctx d.H d.hH d.hd d.hn d.hk
    d.f d.Ktilde d.hCompare
  have hNot := true_native_strict_kernel_forces_f_not_orderSign ctx d.H d.hH d.hd d.hn d.hk
    d.f d.Ktilde d.hCompare
  have hSplit := true_native_strict_kernel_forces_sameOrder_sign_split ctx d.H d.hH d.hd d.hn d.hk
    d.f d.hf d.hOppBus d.Ktilde d.hCompare
  have hDec := ctx_strict_H_zero_across_sign_sectors ctx d.H d.hH d.hk d.f d.hf d.Ktilde
    d.hKh d.hKsq d.hComm d.hCompare
  exact ⟨hTr, hNot.1, hNot.2, hSplit, hDec⟩

/-- **Strict-II Scoped All-Bus Master Return (`quantum_strict_b2_r2_ii_fullOrbit_sectorMargin_not_gie`):**
Cleanly scoped to `StrictIIContextData ctx` over the full signed alphabet
`S_full = FullSignedAlphabet ctx wordLetters temporalLetters` (carrying BOTH `wordLetters` AND
`temporalLetters`!). Discharges `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
at the literal native `11/1000` margin from EITHER:
- **Exit 1 (`r = 1` Transported-Subspace Path Rigidity Contradiction):** a singleton coordinate-subspace
  transport path `{k 0} → {k 1} → … → {k m}` along `wordLetters` whose initial label `k 0` has an
  NPT terminal block `terminalMatter ctx (E_{k 0, k 0})`, OR
- **Exit 2 (Reached-Sign Sector Positive-Readout Domination over `G_full`):** `SectorDiagBudgetHolds`
  on BOTH reached sign sectors `s = 1` and `s = -1` for every unit `v : Path → ℂ`. -/
theorem quantum_strict_b2_r2_ii_fullOrbit_sectorMargin_not_gie
    (m : Model) (ctx : QuantumContext B) (d : StrictIIContextData ctx)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hWord : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hT : localCircuit wordLetters = ctx.T)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hExit :
      (∃ k : Fin (wordLetters.length + 1) → Label B,
        (∀ t : Fin wordLetters.length,
          (coordSubspace ({k t.castSucc} : Finset (Label B))).map (wordLetters.get t).toMatrix.mulVecLin ≤
            coordSubspace ({k t.succ} : Finset (Label B))) ∧
        ¬ (Classification.partialTranspose (terminalMatter ctx (Matrix.single (k 0) (k 0) (1 : ℂ)))).PosSemidef)
      ∨
      (∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
        SectorDiagBudgetHolds ctx (FullSignedAlphabet ctx wordLetters temporalLetters) d.H d.f 1 v ∧
        SectorDiagBudgetHolds ctx (FullSignedAlphabet ctx wordLetters temporalLetters) d.H d.f (-1) v)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hExit with ⟨k, hPath, hNPT⟩ | hBudgets
  · exact (false_of_transported_subspace_r1_path_and_npt_block ctx wordLetters k hT hWord hPath hNPT).elim
  · exact not_gie_of_strictB2_sector_diag_budget m ctx
      (FullSignedAlphabet ctx wordLetters temporalLetters)
      d.H d.hH d.hd d.hn d.hk d.f d.hf d.Ktilde d.hKh d.hKsq d.hComm d.hCompare ρ hOut hBudgets

/-- **Literal `.quantum` Model-Level Strict-II Scoped Master Return
(`quantum_model_strict_b2_r2_ii_fullOrbit_sectorMargin_not_gie`):**
Wires any literal `.quantum` headline model `m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa)`
with `ShadowGPredicate m` via `quantum_model_to_context_with_temporal_word` (`EqEqFibreElim.lean:73`)
exposing BOTH `wordLetters` and `temporalLetters`, proves automatically that
`FullSignedAlphabet ctx wordLetters temporalLetters ⊆ ctx.G` and that every `StrictIIContextData`
satisfies all native-rank & sign-decoupling invariants, and closes
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` cleanly scoped to Strict-II
once the open uniform applicability child (`Child-R2II-Applicability`) supplies either Exit 1 or Exit 2! -/
theorem quantum_model_strict_b2_r2_ii_fullOrbit_sectorMargin_not_gie
    (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hStrictII_data :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          Nonempty (StrictIIContextData ctx))
    (hStrictII_exit :
      ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
        letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
        ∀ (ctx : QuantumContext (Fin rest))
          (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
          (d : StrictIIContextData ctx),
          m.core.order = .shared rest e →
          ctx.ω = m.point.matter →
          (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
          (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
          localCircuit wordLetters = ctx.T →
          localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
          FullSignedAlphabet ctx wordLetters temporalLetters ⊆ ctx.G →
          (d.Ktilde * ctx.ω.matrix).trace ≠ 0 →
          (¬ ∀ i : Label (Fin rest), d.f i = orderSign i.1) →
          (¬ ∀ i : Label (Fin rest), d.f i = -orderSign i.1) →
          (∃ i j : Label (Fin rest), i.1 = j.1 ∧ d.f i ≠ d.f j) →
          (∀ i j : Label (Fin rest), d.f i ≠ d.f j → d.H i j = 0) →
          (∃ k : Fin (wordLetters.length + 1) → Label (Fin rest),
            (∀ t : Fin wordLetters.length,
              (coordSubspace ({k t.castSucc} : Finset (Label (Fin rest)))).map
                  (wordLetters.get t).toMatrix.mulVecLin ≤
                coordSubspace ({k t.succ} : Finset (Label (Fin rest)))) ∧
            ¬ (Classification.partialTranspose
                (terminalMatter ctx (Matrix.single (k 0) (k 0) (1 : ℂ)))).PosSemidef)
          ∨
          (∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
            SectorDiagBudgetHolds ctx (FullSignedAlphabet ctx wordLetters temporalLetters)
              d.H d.f 1 v ∧
            SectorDiagBudgetHolds ctx (FullSignedAlphabet ctx wordLetters temporalLetters)
              d.H d.f (-1) v)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters, hOrder, hω, hWord, hTemp, hT, hTempCirc,
    _, hOutEq⟩ := quantum_model_to_context_with_temporal_word kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hSubG := FullSignedAlphabet_subset_G ctx wordLetters temporalLetters hWord hTemp
  obtain ⟨d⟩ := hStrictII_data rest hrest e ctx wordLetters temporalLetters hOrder hω hWord hTemp
    hT hTempCirc
  obtain ⟨hTr, hNotPos, hNotNeg, hSplit, hDec⟩ := d.native_structural_invariants
  have hExit := hStrictII_exit rest hrest e ctx wordLetters temporalLetters d hOrder hω hWord hTemp
    hT hTempCirc hSubG hTr hNotPos hNotNeg hSplit hDec
  exact quantum_strict_b2_r2_ii_fullOrbit_sectorMargin_not_gie m ctx d wordLetters temporalLetters
    hWord hT (m.point.mediator.reindex e) hOutEq.symm hExit

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IISectorMargin
