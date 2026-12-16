import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1JointOrbitPTShift

/-!
# Signed-Orbit Positive Readout Cone & Closed Diagonal-Budget Return for `V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`

Route: `ROUTE-B2-R1-SIGNED-ORBIT-POSITIVE-READOUT-CONE`
Wave:  `WAVE-20261201-R1-SIGNED-ORBIT-POSITIVE-READOUT-CONE-NEON`

Contents (100% uniform over arbitrary finite nonempty bus `B`, zero `ω`-invertibility
assumptions, covering `1C` mixed–mixed AND BOTH `1B` one-pure orientations simultaneously,
zero edits to frozen upstream modules):

1. **Section 1 — Compressed Positive Readout Effects & Unconditional PSD:**
   - Defines `compressedMatterEffect ω W M` (input compression of `Wᴴ (M ⊗ I) W`), proves exact
     trace duality `compressedMatterEffect_trace_duality`,
   - Proves `compressedEffect_posSemidef` and `compressedMatterEffect_posSemidef` unconditionally
     from `ω.PosSemidef` + spectral decomposition (ZERO `ω`-invertibility assumption!).

2. **Section 2 — Exact `L_ℝ(H)` Decomposition, Identity Diagonal Generators, and Both-Sign Terminal Effects:**
   - Proves `hermitian_orth_strict_kernel_decomp`: every Hermitian matrix orthogonal to the strict
     kernel `{X | diag X = 0 ∧ (H * X).trace = 0}` has exact real form `diag(p) + c • H`,
   - Proves `signedWord_popEffect_decomp` and `signedWord_matterEffect_decomp`: for every signed word
     `W ∈ SignedWordSubgroup S` (`S ⊆ ctx.G`, including `wordLetters`, BOTH separate `temporalLetters`,
     `ctx.T`, and `D`), every population and positive matter effect satisfies
     `E = diag(p_E) + c_E • H ⪰ 0` (`p_E ≥ 0`),
   - Proves `compressedEffect_one_eq_single` (identity word supplies all nonnegative diagonal generators),
   - Proves `exists_terminal_pop_pos_and_neg_coeff`: strict rank (`H ≠ 0` + `hk`) forces BOTH a
     strictly positive (`c₊ > 0`) AND a strictly negative (`c₋ < 0`) terminal population coefficient!

3. **Section 3 — Sign-Sector Positive Readout Cone, Normalized Diagonal Budget Sets & Closed-Cone Return:**
   - Defines `sectorSliceMatrix`, `ReadoutConeEntry`, `posBudgetSet`, `negBudgetSet`, `nonnegOrthant`,
     and `closedBudgetCone BSet := closure (convexHull ℝ BSet + nonnegOrthant)`,
   - Proves `sectorSliceMatrix_posSemidef_isClosed` and `sectorSliceMatrix_posSemidef_of_closedBudget`
     via PSD cone convexity and topological closedness,
   - Proves `shiftedMarginPencilSector_posSemidef_of_diag_budget` and
     `signSectorShiftedChoi_isBlockPositive_of_diag_budget` directly feeding `Module #119 L1067`.

4. **Section 4 — Unified Master Return Discharging `Module #119 L1328`:**
   - `quantum_strict_b2_r1_all_bus_not_gie_of_positive_cone_budget` and
     `quantum_strict_b2_r1_model_not_gie_of_positive_cone_budget` return directly to
     `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` on BOTH `1C` & `1B`
     using the actual signed primitive alphabet (including BOTH separate `temporalLetters`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical Pointwise

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1PositiveCone

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1MixedSignGram
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2R3EqEqFibreElim
open HeadlineShadowGQuantumB2NativeR1TwoSidedOrbit
open HeadlineShadowGQuantumB2NativeR1JointOrbitPTShift
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Compressed Positive Readout Effects & Unconditional PSD -/

/-- Compressed mediator input effect of a whole-space operator `A : Gate B` weighted by `ω`:
`E a b = ∑ p q, ω p q * A (q, a) (p, b)`, satisfying `Tr(E * X) = Tr(A * (ω ⊗ X))`. -/
def compressedOpEffect (ω : Matter) (A : Gate B) : BusMat B :=
  fun a b => ∑ p : Path, ∑ q : Path, ω p q * A (q, a) (p, b)

/-- Compressed mediator input effect of a matter observable `M : Matter` pulled back through `W`:
`compressedMatterEffect ω W M = compressedOpEffect ω (Wᴴ * (M ⊗ 1) * W)`. -/
def compressedMatterEffect (ω : Matter) (W : Gate B) (M : Matter) : BusMat B :=
  compressedOpEffect ω (Wᴴ * (M ⊗ₖ (1 : BusMat B)) * W)

omit [DecidableEq B] [Nonempty B] in
/-- Exact trace duality `Tr(compressedOpEffect ω A * X) = Tr(A * (ω ⊗ X))`. -/
theorem compressedOpEffect_trace_duality (ω : Matter) (A : Gate B) (X : BusMat B) :
    Matrix.trace (compressedOpEffect ω A * X) = Matrix.trace (A * (ω ⊗ₖ X)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, compressedOpEffect,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B), Finset.sum_mul]
  calc
    ∑ a : Label B, ∑ b : Label B, ∑ p : Path, ∑ q : Path,
        ω p q * A (q, a) (p, b) * X b a
        = ∑ a : Label B, ∑ p : Path, ∑ b : Label B, ∑ q : Path,
            ω p q * A (q, a) (p, b) * X b a :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : Label B, ∑ p : Path, ∑ q : Path, ∑ b : Label B,
            ω p q * A (q, a) (p, b) * X b a :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ q : Path, ∑ a : Label B, ∑ p : Path, ∑ b : Label B,
            ω p q * A (q, a) (p, b) * X b a := by
          calc
            ∑ a : Label B, ∑ p : Path, ∑ q : Path, ∑ b : Label B,
                ω p q * A (q, a) (p, b) * X b a
                = ∑ a : Label B, ∑ q : Path, ∑ p : Path, ∑ b : Label B,
                    ω p q * A (q, a) (p, b) * X b a :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ q : Path, ∑ a : Label B, ∑ p : Path, ∑ b : Label B,
                    ω p q * A (q, a) (p, b) * X b a := Finset.sum_comm
    _ = ∑ q : Path, ∑ a : Label B, ∑ p : Path, ∑ b : Label B,
            A (q, a) (p, b) * (ω p q * X b a) := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => by ring

omit [Nonempty B] in
/-- Exact trace duality for `compressedMatterEffect`:
`Tr(compressedMatterEffect ω W M * X) = Tr(M * partialTraceRight (W * (ω ⊗ X) * Wᴴ))`. -/
theorem compressedMatterEffect_trace_duality (ω : Matter) (W : Gate B) (M : Matter) (X : BusMat B) :
    Matrix.trace (compressedMatterEffect ω W M * X) =
      Matrix.trace (M * partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ)) := by
  rw [compressedMatterEffect, compressedOpEffect_trace_duality]
  have hCyc :
      Matrix.trace (Wᴴ * (M ⊗ₖ (1 : BusMat B)) * W * (ω ⊗ₖ X)) =
        Matrix.trace ((M ⊗ₖ (1 : BusMat B)) * (W * (ω ⊗ₖ X) * Wᴴ)) := by
    calc
      Matrix.trace (Wᴴ * (M ⊗ₖ (1 : BusMat B)) * W * (ω ⊗ₖ X))
          = Matrix.trace (Wᴴ * ((M ⊗ₖ (1 : BusMat B)) * (W * (ω ⊗ₖ X)))) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((M ⊗ₖ (1 : BusMat B)) * (W * (ω ⊗ₖ X)) * Wᴴ) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((M ⊗ₖ (1 : BusMat B)) * (W * (ω ⊗ₖ X) * Wᴴ)) := by
            simp only [Matrix.mul_assoc]
  rw [hCyc]
  generalize W * (ω ⊗ₖ X) * Wᴴ = Y
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, partialTraceRight, Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  have hRHS :
      (∑ p : Path, ∑ q : Path, M p q * ∑ m : Label B, Y (q, m) (p, m)) =
      ∑ p : Path, ∑ m : Label B, ∑ q : Path, M p q * Y (q, m) (p, m) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hRHS]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single m]
  · simp
  · intro n _ hnm; simp [Ne.symm hnm]
  · intro hm; exact (hm (Finset.mem_univ m)).elim

omit [DecidableEq B] [Nonempty B] in
/-- **Unconditional PSD of `compressedOpEffect` (ZERO `ω`-invertibility assumption!):**
For ANY PSD matter state `ω ⪰ 0` and ANY PSD whole-space operator `A ⪰ 0`,
`compressedOpEffect ω A` is PSD! -/
theorem compressedOpEffect_posSemidef (ω : Matter) (hω : ω.PosSemidef)
    (A : Gate B) (hA : A.PosSemidef) :
    (compressedOpEffect ω A).PosSemidef := by
  have hHerm : (compressedOpEffect ω A).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply, compressedOpEffect, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hω_eq : star (ω q p) = ω p q := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hω.isHermitian.eq p) q
    have hA_eq : star (A (p, b) (q, a)) = A (q, a) (p, b) := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.isHermitian.eq (q, a)) (p, b)
    rw [hω_eq, hA_eq]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x => ?_⟩
  let U : Matter := hω.isHermitian.eigenvectorUnitary
  let ev : Path → ℝ := hω.isHermitian.eigenvalues
  have hevNN : ∀ k : Path, 0 ≤ ev k := fun k => hω.eigenvalues_nonneg k
  have hSpec : ω = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hω.isHermitian.spectral_theorem
  have hωEntry (p q : Path) : ω p q = ∑ k : Path, (ev k : ℂ) * (U p k * star (U q k)) := by
    conv_lhs => rw [hSpec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro r _ hrk; simp [Ne.symm hrk]
    · intro hm; exact (hm (Finset.mem_univ k)).elim
  have hQuad :
      star x ⬝ᵥ (compressedOpEffect ω A *ᵥ x) =
        ∑ k : Path, (ev k : ℂ) *
          (star (fun pa : Whole (Label B) => U pa.1 k * x pa.2) ⬝ᵥ
            (A *ᵥ (fun pa : Whole (Label B) => U pa.1 k * x pa.2))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, compressedOpEffect, star_mul',
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
    have hL :
        (∑ a : Label B, star (x a) * ∑ b : Label B,
            (∑ p : Path, ∑ q : Path, ω p q * A (q, a) (p, b)) * x b) =
        ∑ k : Path, ∑ q : Path, ∑ a : Label B, ∑ p : Path, ∑ b : Label B,
            (ev k : ℂ) * (star (U q k) * star (x a) * (A (q, a) (p, b) * (U p k * x b))) := by
      simp_rw [hωEntry, Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ a : Label B, ∑ b : Label B, ∑ p : Path, ∑ q : Path, ∑ k : Path,
            star (x a) * ((ev k : ℂ) * (U p k * star (U q k)) * A (q, a) (p, b) * x b)
            = ∑ a : Label B, ∑ b : Label B, ∑ p : Path, ∑ k : Path, ∑ q : Path,
                star (x a) * ((ev k : ℂ) * (U p k * star (U q k)) * A (q, a) (p, b) * x b) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ a : Label B, ∑ b : Label B, ∑ k : Path, ∑ p : Path, ∑ q : Path,
                star (x a) * ((ev k : ℂ) * (U p k * star (U q k)) * A (q, a) (p, b) * x b) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ a : Label B, ∑ k : Path, ∑ b : Label B, ∑ p : Path, ∑ q : Path,
                star (x a) * ((ev k : ℂ) * (U p k * star (U q k)) * A (q, a) (p, b) * x b) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ k : Path, ∑ a : Label B, ∑ b : Label B, ∑ p : Path, ∑ q : Path,
                star (x a) * ((ev k : ℂ) * (U p k * star (U q k)) * A (q, a) (p, b) * x b) :=
              Finset.sum_comm
        _ = ∑ k : Path, ∑ q : Path, ∑ a : Label B, ∑ p : Path, ∑ b : Label B,
                (ev k : ℂ) * (star (U q k) * star (x a) * (A (q, a) (p, b) * (U p k * x b))) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              calc
                ∑ a : Label B, ∑ b : Label B, ∑ p : Path, ∑ q : Path,
                    star (x a) * ((ev k : ℂ) * (U p k * star (U q k)) * A (q, a) (p, b) * x b)
                    = ∑ a : Label B, ∑ b : Label B, ∑ q : Path, ∑ p : Path,
                        star (x a) * ((ev k : ℂ) * (U p k * star (U q k)) * A (q, a) (p, b) * x b) :=
                      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
                _ = ∑ a : Label B, ∑ q : Path, ∑ b : Label B, ∑ p : Path,
                        star (x a) * ((ev k : ℂ) * (U p k * star (U q k)) * A (q, a) (p, b) * x b) :=
                      Finset.sum_congr rfl fun a _ => Finset.sum_comm
                _ = ∑ q : Path, ∑ a : Label B, ∑ b : Label B, ∑ p : Path,
                        star (x a) * ((ev k : ℂ) * (U p k * star (U q k)) * A (q, a) (p, b) * x b) :=
                      Finset.sum_comm
                _ = ∑ q : Path, ∑ a : Label B, ∑ p : Path, ∑ b : Label B,
                        (ev k : ℂ) * (star (U q k) * star (x a) * (A (q, a) (p, b) * (U p k * x b))) := by
                      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hL]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [Finset.mul_sum]
  rw [hQuad]
  refine Finset.sum_nonneg fun k _ => ?_
  have hevC : (0 : ℂ) ≤ (ev k : ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using hevNN k, by simp⟩
  have hAQ : (0 : ℂ) ≤ star (fun pa : Whole (Label B) => U pa.1 k * x pa.2) ⬝ᵥ
      (A *ᵥ (fun pa : Whole (Label B) => U pa.1 k * x pa.2)) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _
  exact mul_nonneg hevC hAQ

omit [Nonempty B] in
/-- **Unconditional PSD of Population Effect `compressedEffect ω W j`:** -/
theorem compressedEffect_posSemidef (ω : Matter) (hω : ω.PosSemidef)
    (W : Gate B) (j : Label B) :
    (compressedEffect ω W j).PosSemidef := by
  have hEq : compressedEffect ω W j =
      compressedOpEffect ω (Wᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * W) := rfl
  rw [hEq]
  have hEjj : (Matrix.single j j (1 : ℂ) : BusMat B).PosSemidef := by
    have hV : (Matrix.single j j (1 : ℂ) : BusMat B) =
        Matrix.vecMulVec (Pi.single j (1 : ℂ)) (star (Pi.single j (1 : ℂ))) := by
      ext a b
      simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      by_cases ha : a = j
      · subst ha
        by_cases hb : b = a
        · subst hb; simp
        · simp [hb, Ne.symm hb]
      · simp [ha, Ne.symm ha]
    rw [hV]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hK : ((1 : Matter) ⊗ₖ (Matrix.single j j (1 : ℂ) : BusMat B)).PosSemidef :=
    Matrix.PosSemidef.kronecker Matrix.PosSemidef.one hEjj
  exact compressedOpEffect_posSemidef ω hω _ (hK.conjTranspose_mul_mul_same W)

omit [Nonempty B] in
/-- **Unconditional PSD of Positive Matter Effect `compressedMatterEffect ω W M` (`M ⪰ 0`):** -/
theorem compressedMatterEffect_posSemidef (ω : Matter) (hω : ω.PosSemidef)
    (W : Gate B) (M : Matter) (hM : M.PosSemidef) :
    (compressedMatterEffect ω W M).PosSemidef := by
  have hK : (M ⊗ₖ (1 : BusMat B)).PosSemidef :=
    Matrix.PosSemidef.kronecker hM Matrix.PosSemidef.one
  exact compressedOpEffect_posSemidef ω hω _ (hK.conjTranspose_mul_mul_same W)

/-! ## Section 2: Exact `L_ℝ(H)` Decomposition, Diagonal Generators, and Both-Sign Terminal Effects -/

omit [Nonempty B] in
/-- **Exact Real `L_ℝ(H)` Representation from Orthogonality to the Strict Kernel:**
Every Hermitian `E : BusMat B` annihilating `{X | diag X = 0 ∧ (H * X).trace = 0}` has the exact
real form `E = Matrix.diagonal (fun i => (p i : ℂ)) + (c : ℂ) • H`. -/
theorem hermitian_orth_strict_kernel_decomp (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (E : BusMat B) (hEH : E.IsHermitian)
    (hOrth : ∀ X : BusMat B, (∀ i, X i i = 0) → (H * X).trace = 0 → (E * X).trace = 0) :
    ∃ (p : Label B → ℝ) (c : ℝ),
      E = Matrix.diagonal (fun i => (p i : ℂ)) + (c : ℂ) • H := by
  obtain ⟨u₀, v₀, hH0⟩ : ∃ u v : Label B, H u v ≠ 0 := by
    by_contra hc; push_neg at hc; exact hn (Matrix.ext hc)
  have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ hd u₀)
  let c₀ : ℂ := E u₀ v₀ / H u₀ v₀
  have hc₀_real : c₀.im = 0 := by
    have hE10 : E v₀ u₀ = star (E u₀ v₀) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hEH.eq v₀) u₀).symm
    have hH10 : H v₀ u₀ = star (H u₀ v₀) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq v₀) u₀).symm
    let Xq : BusMat B :=
      H u₀ v₀ • Matrix.single u₀ v₀ 1 - star (H u₀ v₀) • Matrix.single v₀ u₀ 1
    have hXq_diag : ∀ k, Xq k k = 0 := by
      intro k
      simp only [Xq, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases h1 : u₀ = k
      · subst h1; simp [huv₀.symm]
      · by_cases h2 : v₀ = k
        · subst h2; simp [huv₀]
        · simp [h1, h2]
    have hXq_H : (H * Xq).trace = 0 := by
      simp only [Xq, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul, hH10]
      ring
    have hXq_E := hOrth Xq hXq_diag hXq_H
    simp only [Xq, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul, hE10] at hXq_E
    have hStarEq : star c₀ = c₀ := by
      simp only [c₀, star_div₀]
      have hEq : star (E u₀ v₀) * H u₀ v₀ = E u₀ v₀ * star (H u₀ v₀) := by linear_combination hXq_E
      have hHstar : star (H u₀ v₀) ≠ 0 := star_ne_zero.mpr hH0
      rw [div_eq_div_iff hHstar hH0]
      exact hEq
    have him := congrArg Complex.im hStarEq
    rw [Complex.star_def, Complex.conj_im] at him
    linarith
  refine ⟨fun i => (E i i).re, c₀.re, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, hd, mul_zero, add_zero]
    have him : (E i i).im = 0 := by
      have hEq := congrFun (congrFun hEH.eq i) i
      simp only [Matrix.conjTranspose_apply] at hEq
      have h1 := congrArg Complex.im hEq
      rw [Complex.star_def, Complex.conj_im] at h1
      linarith
    exact Complex.ext rfl (by simp [him])
  · simp only [if_neg hij, zero_add]
    have hc₀Eq : (c₀.re : ℂ) = c₀ := Complex.ext rfl (by simp [hc₀_real])
    rw [hc₀Eq]
    let Xc : BusMat B :=
      H u₀ v₀ • Matrix.single j i 1 - H i j • Matrix.single v₀ u₀ 1
    have hXc_diag : ∀ k, Xc k k = 0 := by
      intro k
      simp only [Xc, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have h1 : ¬(j = k ∧ i = k) := fun ⟨a, b⟩ => hij (b.trans a.symm)
      have h2 : ¬(v₀ = k ∧ u₀ = k) := fun ⟨a, b⟩ => huv₀ (b.trans a.symm)
      simp [h1, h2]
    have hXc_H : (H * Xc).trace = 0 := by
      simp only [Xc, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]
      ring
    have hXc_E := hOrth Xc hXc_diag hXc_H
    simp only [Xc, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul] at hXc_E
    dsimp only [c₀]
    field_simp [hH0]
    linear_combination hXc_E

/-- **Signed-Word Population Effect Decomposition (`E = diag(p_E) + c_E • H ⪰ 0`, `p_E ≥ 0`):** -/
theorem signedWord_popEffect_decomp (ctx : QuantumContext B)
    (S : Set (Gate B)) (hS : ∀ W ∈ S, W ∈ ctx.G)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {W : Gate B} (hW : SignedWordSubgroup S W) (j : Label B) :
    ∃ (p : Label B → ℝ) (c : ℝ),
      (∀ i, 0 ≤ p i) ∧
      compressedEffect ctx.ω.matrix W j = Matrix.diagonal (fun i => (p i : ℂ)) + (c : ℂ) • H ∧
      (compressedEffect ctx.ω.matrix W j).PosSemidef := by
  have hWG : W ∈ ctx.G := signedWordSubgroup_subset_G ctx hS hW
  have hPos : (compressedEffect ctx.ω.matrix W j).PosSemidef :=
    compressedEffect_posSemidef ctx.ω.matrix ctx.ω.positive W j
  obtain ⟨p, c, hEq⟩ := hermitian_orth_strict_kernel_decomp H hH hd hn _ hPos.isHermitian
    (fun X hXd hXH => (ctx.hAnn W hWG X ((hk X).mpr ⟨hXd, hXH⟩)).2 j)
  refine ⟨p, c, fun i => ?_, hEq, hPos⟩
  have hDiagNN := (Complex.nonneg_iff.mp (hPos.diag_nonneg (i := i))).1
  have hEntry : compressedEffect ctx.ω.matrix W j i i = (p i : ℂ) := by
    rw [hEq]; simp [hd i]
  rw [hEntry, Complex.ofReal_re] at hDiagNN
  exact hDiagNN

/-- **Signed-Word Positive Matter Effect Decomposition (`E = diag(p_E) + c_E • H ⪰ 0`, `p_E ≥ 0`):** -/
theorem signedWord_matterEffect_decomp (ctx : QuantumContext B)
    (S : Set (Gate B)) (hS : ∀ W ∈ S, W ∈ ctx.G)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {W : Gate B} (hW : SignedWordSubgroup S W) (M : Matter) (hM : M.PosSemidef) :
    ∃ (p : Label B → ℝ) (c : ℝ),
      (∀ i, 0 ≤ p i) ∧
      compressedMatterEffect ctx.ω.matrix W M = Matrix.diagonal (fun i => (p i : ℂ)) + (c : ℂ) • H ∧
      (compressedMatterEffect ctx.ω.matrix W M).PosSemidef := by
  have hWG : W ∈ ctx.G := signedWordSubgroup_subset_G ctx hS hW
  have hPos : (compressedMatterEffect ctx.ω.matrix W M).PosSemidef :=
    compressedMatterEffect_posSemidef ctx.ω.matrix ctx.ω.positive W M hM
  obtain ⟨p, c, hEq⟩ := hermitian_orth_strict_kernel_decomp H hH hd hn _ hPos.isHermitian
    (fun X hXd hXH => by
      rw [compressedMatterEffect_trace_duality, (ctx.hAnn W hWG X ((hk X).mpr ⟨hXd, hXH⟩)).1,
        Matrix.mul_zero, Matrix.trace_zero])
  refine ⟨p, c, fun i => ?_, hEq, hPos⟩
  have hDiagNN := (Complex.nonneg_iff.mp (hPos.diag_nonneg (i := i))).1
  have hEntry : compressedMatterEffect ctx.ω.matrix W M i i = (p i : ℂ) := by
    rw [hEq]; simp [hd i]
  rw [hEntry, Complex.ofReal_re] at hDiagNN
  exact hDiagNN

/-- **Identity-Word Diagonal Generators:**
At `W = 1`, `compressedEffect ctx.ω.matrix 1 j = Matrix.single j j 1`, supplying all standard
nonnegative diagonal generators `e_j ≥ 0` with `c = 0`. -/
theorem compressedEffect_one_eq_single (ctx : QuantumContext B) (j : Label B) :
    compressedEffect ctx.ω.matrix (1 : Gate B) j = Matrix.single j j (1 : ℂ) := by
  ext a b
  have h1 : (1 : Gate B)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * (1 : Gate B) =
      (1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ) := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  change ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
      ((1 : Gate B)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * (1 : Gate B)) (q, a) (p, b) = _
  rw [h1]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
  have hSum :
      (∑ p : Path, ∑ q : Path,
        ctx.ω.matrix p q * ((if q = p then (1 : ℂ) else 0) * if j = a ∧ j = b then 1 else 0)) =
      (∑ p : Path, ctx.ω.matrix p p) * (if j = a ∧ j = b then (1 : ℂ) else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp]
    · intro hm; exact (hm (Finset.mem_univ p)).elim
  rw [hSum]
  have hTr : (∑ p : Path, ctx.ω.matrix p p) = 1 := ctx.ω.trace_one
  rw [hTr, one_mul]

/-- **Unconditional Both-Sign Terminal Population Coefficients (`c₊ > 0` and `c₋ < 0`):**
Whenever `H ≠ 0` and `hk` holds (strict rank `2|B| + 1`), the terminal population effects
`compressedEffect ctx.ω.matrix ctx.T j` sum to `1` and cannot all have `c_j = 0`, forcing
BOTH a strictly positive coefficient `c₊ > 0` AND a strictly negative coefficient `c₋ < 0`! -/
theorem exists_terminal_pop_pos_and_neg_coeff (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    (∃ (jp : Label B) (pp : Label B → ℝ) (cp : ℝ),
      0 < cp ∧ (∀ i, 0 ≤ pp i) ∧
      compressedEffect ctx.ω.matrix ctx.T jp = Matrix.diagonal (fun i => (pp i : ℂ)) + (cp : ℂ) • H) ∧
    (∃ (jm : Label B) (pm : Label B → ℝ) (cm : ℝ),
      cm < 0 ∧ (∀ i, 0 ≤ pm i) ∧
      compressedEffect ctx.ω.matrix ctx.T jm = Matrix.diagonal (fun i => (pm i : ℂ)) + (cm : ℂ) • H) := by
  have hEach : ∀ j : Label B, ∃ (p : Label B → ℝ) (c : ℝ),
      (∀ i, 0 ≤ p i) ∧
      compressedEffect ctx.ω.matrix ctx.T j = Matrix.diagonal (fun i => (p i : ℂ)) + (c : ℂ) • H := by
    intro j
    obtain ⟨p, c, hp, hEq, _⟩ := signedWord_popEffect_decomp ctx {ctx.T}
      (fun W hW => by rw [Set.mem_singleton_iff.mp hW]; exact ctx.hT_mem) H hH hd hn hk
      (SignedWordSubgroup.gen (Set.mem_singleton ctx.T)) j
    exact ⟨p, c, hp, hEq⟩
  choose p c hp hEq using hEach
  -- Step 1: ∑_j compressedEffect ctx.ω.matrix ctx.T j = 1
  have hSumOne : (∑ j : Label B, compressedEffect ctx.ω.matrix ctx.T j) = (1 : BusMat B) := by
    have hTunit : ctx.Tᴴ * ctx.T = 1 := (ctx.hG_unit ctx.T ctx.hT_mem).1
    have hSumK : (∑ j : Label B, ((1 : Matter) ⊗ₖ (Matrix.single j j (1 : ℂ) : BusMat B))) = (1 : Gate B) := by
      ext ⟨p1, i1⟩ ⟨p2, i2⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply,
        Prod.mk.injEq]
      by_cases hp12 : p1 = p2
      · subst hp12
        by_cases hi12 : i1 = i2
        · subst hi12
          rw [Finset.sum_eq_single i1]
          · simp
          · intro j _ hji; simp [hji]
          · intro hm; exact (hm (Finset.mem_univ i1)).elim
        · simp only [↓reduceIte, one_mul, hi12, and_false]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases h1 : j = i1
          · subst h1; simp [hi12]
          · simp [h1]
      · simp [hp12]
    ext a b
    simp only [Matrix.sum_apply, compressedEffect]
    rw [Finset.sum_comm]
    have hSwap :
        (∑ p1 : Path, ∑ j : Label B, ∑ q1 : Path,
          ctx.ω.matrix p1 q1 *
            (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T) (q1, a) (p1, b)) =
        ∑ p1 : Path, ∑ q1 : Path,
          ctx.ω.matrix p1 q1 *
            (ctx.Tᴴ * (∑ j : Label B, ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ))) * ctx.T) (q1, a) (p1, b) := by
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q1 _ => ?_
      rw [← Finset.mul_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    rw [hSwap, hSumK, Matrix.mul_one, hTunit]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    have hIn :
        (∑ p1 : Path, ∑ q1 : Path, ctx.ω.matrix p1 q1 * if q1 = p1 ∧ a = b then (1 : ℂ) else 0) =
        (∑ p1 : Path, ctx.ω.matrix p1 p1) * if a = b then (1 : ℂ) else 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [Finset.sum_eq_single p1]
      · by_cases hab : a = b <;> simp [hab]
      · intro q1 _ hqp; simp [hqp]
      · intro hm; exact (hm (Finset.mem_univ p1)).elim
    rw [hIn]
    have hTr : (∑ p1 : Path, ctx.ω.matrix p1 p1) = 1 := ctx.ω.trace_one
    rw [hTr, one_mul]
  -- Step 2: ∑_j c j = 0
  obtain ⟨u₀, v₀, hH0⟩ : ∃ u v : Label B, H u v ≠ 0 := by
    by_contra hc; push_neg at hc; exact hn (Matrix.ext hc)
  have huv₀ : u₀ ≠ v₀ := fun eq => hH0 (eq ▸ hd u₀)
  have hSumC : (∑ j : Label B, c j) = 0 := by
    have hEntry := congrFun (congrFun hSumOne u₀) v₀
    simp only [Matrix.sum_apply, hEq, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv₀,
      Matrix.smul_apply, smul_eq_mul, zero_add, Matrix.one_apply_ne huv₀] at hEntry
    rw [← Finset.sum_mul] at hEntry
    have hSum0 : (∑ j : Label B, (c j : ℂ)) = 0 := (mul_eq_zero.mp hEntry).resolve_right hH0
    have hRe := congrArg Complex.re hSum0
    simpa [Complex.re_sum] using hRe
  -- Step 3: ∃ j₀, c j₀ ≠ 0 (otherwise H ∈ InQuantumShadowKernel, contradicting H ≠ 0!)
  have hNotAllZero : ∃ j₀ : Label B, c j₀ ≠ 0 := by
    by_contra hAll0
    push_neg at hAll0
    have hHker : InQuantumShadowKernel ctx.ω.matrix ctx.T H := by
      refine ⟨fun j => ?_, fun ord => ?_⟩
      · rw [hEq j, hAll0 j, Complex.ofReal_zero, zero_smul, add_zero]
        simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hd]
      · simp [Matrix.trace, Matrix.diag_apply, orderProj, Matrix.diagonal_mul, hd]
    have hHH0 : (H * H).trace = 0 := ((hk H).mp hHker).2
    have hHHPos : 0 < (H * H).trace.re := by
      have hSq : (H * H).trace = ∑ i : Label B, ∑ j : Label B, (Complex.normSq (H i j) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hji : H j i = star (H i j) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
        rw [hji, Complex.star_def, Complex.mul_conj]
      rw [hSq]
      have hRe : (∑ i : Label B, ∑ j : Label B, (Complex.normSq (H i j) : ℂ)).re =
          ∑ i : Label B, ∑ j : Label B, Complex.normSq (H i j) := by
        simp [Complex.re_sum]
      rw [hRe]
      have hPos0 : 0 < Complex.normSq (H u₀ v₀) := Complex.normSq_pos.mpr hH0
      have hIn : Complex.normSq (H u₀ v₀) ≤ ∑ j : Label B, Complex.normSq (H u₀ j) :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ v₀)
      have hOut : (∑ j : Label B, Complex.normSq (H u₀ j)) ≤
          ∑ i : Label B, ∑ j : Label B, Complex.normSq (H i j) :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
          (Finset.mem_univ u₀)
      linarith
    rw [hHH0] at hHHPos
    simp at hHHPos
  -- Step 4: ∑ c_j = 0 and ∃ j₀, c_{j₀} ≠ 0 ⇒ ∃ j₊, 0 < c_{j₊} and ∃ j₋, c_{j₋} < 0!
  obtain ⟨j₀, hj₀⟩ := hNotAllZero
  have hExPos : ∃ jp : Label B, 0 < c jp := by
    by_contra hNoPos
    push_neg at hNoPos
    have hAllZero : ∀ j ∈ (Finset.univ : Finset (Label B)), c j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hNoPos j).mp hSumC
    exact hj₀ (hAllZero j₀ (Finset.mem_univ j₀))
  have hExNeg : ∃ jm : Label B, c jm < 0 := by
    by_contra hNoNeg
    push_neg at hNoNeg
    have hAllZero : ∀ j ∈ (Finset.univ : Finset (Label B)), c j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hNoNeg j).mp hSumC
    exact hj₀ (hAllZero j₀ (Finset.mem_univ j₀))
  obtain ⟨jp, hjp⟩ := hExPos
  obtain ⟨jm, hjm⟩ := hExNeg
  exact ⟨⟨jp, p jp, c jp, hjp, hp jp, hEq jp⟩, ⟨jm, p jm, c jm, hjm, hp jm, hEq jm⟩⟩

/-! ## Section 3: Sign-Sector Positive Readout Cone & Closed Diagonal-Budget Return -/

/-- The real-parameterized Hermitian slice `diag(p) + c • H_s` on a finite sector `α`. -/
def sectorSliceMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (H_s : CMatrix α α) (p : α → ℝ) (c : ℝ) : CMatrix α α :=
  Matrix.diagonal (fun i => (p i : ℂ)) + (c : ℂ) • H_s

omit [Nonempty B] in
private theorem sectorSliceMatrix_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    (H_s : CMatrix α α) (hHs : H_s.IsHermitian) (p : α → ℝ) (c : ℝ) :
    (sectorSliceMatrix H_s p c).IsHermitian := by
  have hD : (Matrix.diagonal (fun i : α => (p i : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hC : ((c : ℂ) • H_s).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hHs.eq]
    have hS : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    rw [hS]
  exact hD.add hC

omit [Nonempty B] in
/-- **Topological Closedness of the PSD Slice `{q : α → ℝ | (diag(q) + σ • H_s).PosSemidef}`:**
Proved via continuity of every quadratic form `q ↦ Re(xᴴ (diag(q) + σ • H_s) x)`. -/
theorem sectorSliceMatrix_posSemidef_isClosed {α : Type*} [Fintype α] [DecidableEq α]
    (H_s : CMatrix α α) (hHs : H_s.IsHermitian) (σ : ℝ) :
    IsClosed {q : α → ℝ | (sectorSliceMatrix H_s q σ).PosSemidef} := by
  have hEq :
      {q : α → ℝ | (sectorSliceMatrix H_s q σ).PosSemidef} =
      ⋂ x : α → ℂ, {q : α → ℝ |
        0 ≤ (∑ i : α, Complex.normSq (x i) * q i) + σ * (star x ⬝ᵥ (H_s *ᵥ x)).re} := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH := sectorSliceMatrix_isHermitian H_s hHs q σ
    constructor
    · intro h x
      have hNN := (Complex.nonneg_iff.mp (h.2 x)).1
      have hEval :
          (star x ⬝ᵥ (sectorSliceMatrix H_s q σ *ᵥ x)).re =
            (∑ i : α, Complex.normSq (x i) * q i) + σ * (star x ⬝ᵥ (H_s *ᵥ x)).re := by
        simp only [sectorSliceMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        congr 1
        have hD : star x ⬝ᵥ (Matrix.diagonal (fun i => (q i : ℂ)) *ᵥ x) =
            ∑ i : α, ((Complex.normSq (x i) * q i : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hN : star (x i) * x i = (Complex.normSq (x i) : ℂ) := by
            rw [mul_comm]; exact Complex.mul_conj (x i)
          calc
            star (x i) * ((q i : ℂ) * x i) = (star (x i) * x i) * (q i : ℂ) := by ring
            _ = (Complex.normSq (x i) : ℂ) * (q i : ℂ) := by rw [hN]
            _ = ((Complex.normSq (x i) * q i : ℝ) : ℂ) := by push_cast; rfl
        rw [hD, Complex.re_sum]
        simp
      rwa [hEval] at hNN
    · intro hAll
      refine ⟨hH, fun x => ?_⟩
      have hIm : (star x ⬝ᵥ (sectorSliceMatrix H_s q σ *ᵥ x)).im = 0 := by
        have hStar : star (star x ⬝ᵥ (sectorSliceMatrix H_s q σ *ᵥ x)) =
            star x ⬝ᵥ (sectorSliceMatrix H_s q σ *ᵥ x) := by
          calc
            star (star x ⬝ᵥ (sectorSliceMatrix H_s q σ *ᵥ x))
                = ∑ i : α, ∑ j : α,
                    x i * (star (sectorSliceMatrix H_s q σ i j) * star (x j)) := by
                  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum,
                    star_mul', star_star]
            _ = ∑ j : α, ∑ i : α, star (x j) * (sectorSliceMatrix H_s q σ j i * x i) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
                  have hij : star (sectorSliceMatrix H_s q σ i j) = sectorSliceMatrix H_s q σ j i := by
                    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq j) i
                  rw [hij]; ring
            _ = star x ⬝ᵥ (sectorSliceMatrix H_s q σ *ᵥ x) := by
                  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        have him := congrArg Complex.im hStar
        rw [Complex.star_def, Complex.conj_im] at him
        linarith
      have hEval :
          (star x ⬝ᵥ (sectorSliceMatrix H_s q σ *ᵥ x)).re =
            (∑ i : α, Complex.normSq (x i) * q i) + σ * (star x ⬝ᵥ (H_s *ᵥ x)).re := by
        simp only [sectorSliceMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        congr 1
        have hD : star x ⬝ᵥ (Matrix.diagonal (fun i => (q i : ℂ)) *ᵥ x) =
            ∑ i : α, ((Complex.normSq (x i) * q i : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hN : star (x i) * x i = (Complex.normSq (x i) : ℂ) := by
            rw [mul_comm]; exact Complex.mul_conj (x i)
          calc
            star (x i) * ((q i : ℂ) * x i) = (star (x i) * x i) * (q i : ℂ) := by ring
            _ = (Complex.normSq (x i) : ℂ) * (q i : ℂ) := by rw [hN]
            _ = ((Complex.normSq (x i) * q i : ℝ) : ℂ) := by push_cast; rfl
        rw [hD, Complex.re_sum]
        simp
      exact Complex.nonneg_iff.mpr ⟨by rw [hEval]; exact hAll x, hIm.symm⟩
  rw [hEq]
  refine isClosed_iInter fun x => ?_
  have hCont : Continuous (fun q : α → ℝ =>
      (∑ i : α, Complex.normSq (x i) * q i) + σ * (star x ⬝ᵥ (H_s *ᵥ x)).re) :=
    (continuous_finset_sum Finset.univ fun i _ =>
      continuous_const.mul (continuous_apply i)).add continuous_const
  exact isClosed_Ici.preimage hCont

/-- Restriction of `H` to sign sector `{i : Label B // f i = s}`. -/
def sectorH (H : BusMat B) (f : Label B → ℂ) (s : ℂ) :
    CMatrix {i : Label B // f i = s} {i : Label B // f i = s} :=
  H.submatrix Subtype.val Subtype.val

/-- Membership of `(p, c)` in the signed-orbit positive readout cone on sign sector `{i // f i = s}`:
realized by either a population effect `compressedEffect ω W j` or a positive matter effect
`compressedMatterEffect ω W M` (`M ⪰ 0`) for some signed word `W ∈ SignedWordSubgroup S`. -/
def ReadoutConeEntry (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ)
    (p : {i : Label B // f i = s} → ℝ) (c : ℝ) : Prop :=
  ∃ W : Gate B, SignedWordSubgroup S W ∧
    ((∃ j : Label B,
        (compressedEffect ctx.ω.matrix W j).submatrix Subtype.val Subtype.val =
          sectorSliceMatrix (sectorH H f s) p c) ∨
     (∃ M : Matter, M.PosSemidef ∧
        (compressedMatterEffect ctx.ω.matrix W M).submatrix Subtype.val Subtype.val =
          sectorSliceMatrix (sectorH H f s) p c))

/-- Normalized positive-sign diagonal budget generator set `{p / c | c > 0, (p, c) ∈ ReadoutCone}`. -/
def posBudgetSet (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ) : Set ({i : Label B // f i = s} → ℝ) :=
  {q | ∃ (p : {i : Label B // f i = s} → ℝ) (c : ℝ),
    0 < c ∧ ReadoutConeEntry ctx S H f s p c ∧ q = fun i => p i / c}

/-- Normalized negative-sign diagonal budget generator set `{p / (-c) | c < 0, (p, c) ∈ ReadoutCone}`. -/
def negBudgetSet (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ) : Set ({i : Label B // f i = s} → ℝ) :=
  {q | ∃ (p : {i : Label B // f i = s} → ℝ) (c : ℝ),
    c < 0 ∧ ReadoutConeEntry ctx S H f s p c ∧ q = fun i => p i / (-c)}

/-- The nonnegative orthant `ℝ_{≥ 0}^α`. -/
def nonnegOrthant (α : Type*) : Set (α → ℝ) :=
  {r | ∀ i : α, 0 ≤ r i}

/-- The closed upward-hull budget region `cl(conv(BSet) + ℝ_{≥ 0}^α)`. -/
def closedBudgetCone {α : Type*} [Fintype α] (BSet : Set (α → ℝ)) : Set (α → ℝ) :=
  closure (convexHull ℝ BSet + nonnegOrthant α)

/-- Every generator in `ReadoutConeEntry` is unconditionally PSD on the sign sector `{i // f i = s}`. -/
theorem readoutConeEntry_posSemidef (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ)
    {p : {i : Label B // f i = s} → ℝ} {c : ℝ}
    (hEntry : ReadoutConeEntry ctx S H f s p c) :
    (sectorSliceMatrix (sectorH H f s) p c).PosSemidef := by
  rcases hEntry with ⟨W, _, ⟨j, hEq⟩ | ⟨M, hM, hEq⟩⟩
  · rw [← hEq]
    exact (compressedEffect_posSemidef ctx.ω.matrix ctx.ω.positive W j).submatrix Subtype.val
  · rw [← hEq]
    exact (compressedMatterEffect_posSemidef ctx.ω.matrix ctx.ω.positive W M hM).submatrix Subtype.val

/-- **Closed Convex PSD Cone Inclusion:**
Every point `q ∈ closedBudgetCone BSet` (where every `g ∈ BSet` has `sectorSliceMatrix H_s g σ ⪰ 0`)
satisfies `(sectorSliceMatrix H_s q σ).PosSemidef`! -/
theorem sectorSliceMatrix_posSemidef_of_closedBudget {α : Type*} [Fintype α] [DecidableEq α]
    (H_s : CMatrix α α) (hHs : H_s.IsHermitian) (σ : ℝ)
    (BSet : Set (α → ℝ))
    (hB : ∀ q ∈ BSet, (sectorSliceMatrix H_s q σ).PosSemidef)
    {q : α → ℝ} (hq : q ∈ closedBudgetCone BSet) :
    (sectorSliceMatrix H_s q σ).PosSemidef := by
  let K : Set (α → ℝ) := {u : α → ℝ | (sectorSliceMatrix H_s u σ).PosSemidef}
  have hKClosed : IsClosed K := sectorSliceMatrix_posSemidef_isClosed H_s hHs σ
  have hKConv : Convex ℝ K := by
    intro u hu v hv a b ha hb hab
    change (sectorSliceMatrix H_s (a • u + b • v) σ).PosSemidef
    have hEq : sectorSliceMatrix H_s (a • u + b • v) σ =
        (a : ℂ) • sectorSliceMatrix H_s u σ + (b : ℂ) • sectorSliceMatrix H_s v σ := by
      ext i j
      simp only [sectorSliceMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        calc
          ((a * u i + b * v i : ℝ) : ℂ) + (σ : ℂ) * H_s i i
              = ((a * u i + b * v i : ℝ) : ℂ) + ((a : ℂ) + (b : ℂ)) * ((σ : ℂ) * H_s i i) := by
                rw [h1, one_mul]
          _ = (a : ℂ) * ((u i : ℂ) + (σ : ℂ) * H_s i i) +
              (b : ℂ) * ((v i : ℂ) + (σ : ℂ) * H_s i i) := by push_cast; ring
      · simp only [if_neg hij, zero_add]
        have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        calc
          (σ : ℂ) * H_s i j = ((a : ℂ) + (b : ℂ)) * ((σ : ℂ) * H_s i j) := by rw [h1, one_mul]
          _ = (a : ℂ) * ((σ : ℂ) * H_s i j) + (b : ℂ) * ((σ : ℂ) * H_s i j) := by ring
    rw [hEq]
    have haC : (0 : ℂ) ≤ (a : ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using ha, by simp⟩
    have hbC : (0 : ℂ) ≤ (b : ℂ) := Complex.nonneg_iff.mpr ⟨by simpa using hb, by simp⟩
    exact (hu.smul haC).add (hv.smul hbC)
  have hHullSub : convexHull ℝ BSet ⊆ K := convexHull_min hB hKConv
  have hSumSub : convexHull ℝ BSet + nonnegOrthant α ⊆ K := by
    rintro _ ⟨u, hu, r, hr, rfl⟩
    change (sectorSliceMatrix H_s (u + r) σ).PosSemidef
    have hEq : sectorSliceMatrix H_s (u + r) σ =
        sectorSliceMatrix H_s u σ + Matrix.diagonal (fun i => (r i : ℂ)) := by
      ext i j
      simp only [sectorSliceMatrix, Matrix.add_apply, Matrix.diagonal_apply, Pi.add_apply]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    rw [hEq]
    have hDiagR : (Matrix.diagonal (fun i => (r i : ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨by simpa using hr i, by simp⟩
    exact (hHullSub hu).add hDiagR
  exact closure_minimal hSumSub hKClosed hq

/-- **Diagonal Budget Inequality → Shifted Mediator Pencil Positivity (`shiftedMarginPencilSector ⪰ 0`):**
For any unit vector `v : Path → ℂ`, if `a / |b| ∈ closedBudgetCone (pos/negBudgetSet)` (when
`b ≠ 0 ∧ H_s ≠ 0`) and `a ≥ 0` (when `b = 0 ∨ H_s = 0`), then
`(shiftedMarginPencilSector ctx H f s v).PosSemidef`! -/
theorem shiftedMarginPencilSector_posSemidef_of_diag_budget (ctx : QuantumContext B)
    (S : Set (Gate B))
    (H : BusMat B) (hH : H.IsHermitian)
    (f : Label B → ℂ) (s : ℂ) (v : Path → ℂ)
    (hBudget :
      let H_s := sectorH H f s
      let a : {i : Label B // f i = s} → ℝ := fun i =>
        (11 / 1000 : ℝ) + (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re
      let b : ℝ := (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re
      ((b = 0 ∨ H_s = 0) → ∀ i, 0 ≤ a i) ∧
      ((0 < b ∧ H_s ≠ 0) → (fun i => a i / b) ∈ closedBudgetCone (posBudgetSet ctx S H f s)) ∧
      ((b < 0 ∧ H_s ≠ 0) → (fun i => a i / (-b)) ∈ closedBudgetCone (negBudgetSet ctx S H f s))) :
    (shiftedMarginPencilSector ctx H f s v).PosSemidef := by
  let H_s := sectorH H f s
  let a : {i : Label B // f i = s} → ℝ := fun i =>
    (11 / 1000 : ℝ) + (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re
  let b : ℝ := (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re
  have hHsH : H_s.IsHermitian := hH.submatrix Subtype.val
  -- Helper: real quadratic form of Hermitian `terminalPT`
  have hQuadReal (X : BusMat B) (hXH : X.IsHermitian) :
      star v ⬝ᵥ (terminalPT ctx X *ᵥ v) = ((star v ⬝ᵥ (terminalPT ctx X *ᵥ v)).re : ℂ) := by
    have hT : (terminalPT ctx X).IsHermitian := by
      have hMat : (terminalMatter ctx X).IsHermitian := by
        rw [Matrix.IsHermitian, terminalMatter]
        ext p q
        simp only [partialTraceRight, Matrix.conjTranspose_apply, star_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hW : (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ).IsHermitian := by
          rw [Matrix.IsHermitian]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_kronecker, ctx.ω.positive.isHermitian.eq, hXH.eq, Matrix.mul_assoc]
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hW.eq (p, m)) (q, m)
      rw [Matrix.IsHermitian, terminalPT]
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simpa [Classification.partialTranspose, Matrix.conjTranspose_apply] using
        congrFun (congrFun hMat.eq (a1, b2)) (a2, b1)
    have hStar : star (star v ⬝ᵥ (terminalPT ctx X *ᵥ v)) = star v ⬝ᵥ (terminalPT ctx X *ᵥ v) := by
      calc
        star (star v ⬝ᵥ (terminalPT ctx X *ᵥ v))
            = ∑ p : Path, ∑ q : Path, v p * (star (terminalPT ctx X p q) * star (v q)) := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum,
                star_mul', star_star]
        _ = ∑ q : Path, ∑ p : Path, star (v q) * (terminalPT ctx X q p * v p) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
              have hpq : star (terminalPT ctx X p q) = terminalPT ctx X q p := by
                simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hT.eq q) p
              rw [hpq]; ring
        _ = star v ⬝ᵥ (terminalPT ctx X *ᵥ v) := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    have him := congrArg Complex.im hStar
    rw [Complex.star_def, Complex.conj_im] at him
    exact Complex.ext rfl (by simp; linarith)
  have hSingleH (i : Label B) : (Matrix.single i i (1 : ℂ) : BusMat B).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : i = y ∧ i = x
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · have h2 : ¬ (i = x ∧ i = y) := fun ⟨p1, p2⟩ => h1 ⟨p2, p1⟩
      simp [h1, h2]
  have hHnormH : (((H * H).trace)⁻¹ • H).IsHermitian := by
    have hHH : (H * H).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hH.eq]
    have hTrStar : star (H * H).trace = (H * H).trace := by
      rw [← Matrix.trace_conjTranspose, hHH.eq]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_inv₀, hTrStar, hH.eq]
  -- Exact identification `shiftedMarginPencilSector = sectorSliceMatrix H_s a b`
  have hPenEq : shiftedMarginPencilSector ctx H f s v = sectorSliceMatrix H_s a b := by
    ext i j
    simp only [shiftedMarginPencilSector, shiftedMarginPencil, mediatorMatrix, sectorSliceMatrix,
      H_s, sectorH, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    rw [hQuadReal _ hHnormH]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      rw [hQuadReal _ (hSingleH i.1)]
      dsimp only [a, b]
      push_cast
      ring
    · have hval : i.1 ≠ j.1 := fun eq => hij (Subtype.ext eq)
      simp only [if_neg hij, if_neg hval, mul_zero, zero_add]
      rfl
  rw [hPenEq]
  by_cases hZero : b = 0 ∨ H_s = 0
  · have haNN := hBudget.1 hZero
    have hTerm0 : (b : ℂ) • H_s = 0 := by
      rcases hZero with hb | hHs0
      · simp [hb]
      · simp [hHs0]
    rw [sectorSliceMatrix, hTerm0, add_zero]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i =>
      Complex.nonneg_iff.mpr ⟨by simpa using haNN i, by simp⟩
  · push_neg at hZero
    rcases hZero with ⟨hbNe, hHsNe⟩
    rcases lt_or_gt_of_ne hbNe with hbNeg | hbPos
    · -- Case b < 0: use `negBudgetSet` with σ = -1!
      have hNegB : ∀ q ∈ negBudgetSet ctx S H f s, (sectorSliceMatrix H_s q (-1)).PosSemidef := by
        rintro q ⟨p, c, hcNeg, hEntry, rfl⟩
        have hPosE := readoutConeEntry_posSemidef ctx S H f s hEntry
        have hInvPos : 0 < (-c)⁻¹ := inv_pos.mpr (by linarith)
        have hEq : sectorSliceMatrix H_s (fun i => p i / (-c)) (-1) =
            (((-c)⁻¹ : ℝ) : ℂ) • sectorSliceMatrix H_s p c := by
          ext i j
          simp only [sectorSliceMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
            smul_eq_mul]
          have hcNe : (c : ℂ) ≠ 0 := by exact_mod_cast hcNeg.ne
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            push_cast
            field_simp [hcNe]
            ring
          · simp only [if_neg hij, zero_add]
            push_cast
            field_simp [hcNe]
        rw [hEq]
        exact hPosE.smul (Complex.nonneg_iff.mpr ⟨by simpa using hInvPos.le, by simp⟩)
      have hNormPos := sectorSliceMatrix_posSemidef_of_closedBudget H_s hHsH (-1)
        (negBudgetSet ctx S H f s) hNegB (hBudget.2.2 ⟨hbNeg, hHsNe⟩)
      have hScale : sectorSliceMatrix H_s a b =
          ((-b : ℝ) : ℂ) • sectorSliceMatrix H_s (fun i => a i / (-b)) (-1) := by
        ext i j
        simp only [sectorSliceMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          smul_eq_mul]
        have hbCNe : (b : ℂ) ≠ 0 := by exact_mod_cast hbNeg.ne
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          push_cast
          field_simp [hbCNe]
          ring
        · simp only [if_neg hij, zero_add]
          push_cast
          ring
      rw [hScale]
      exact hNormPos.smul (Complex.nonneg_iff.mpr ⟨by simpa using (show 0 ≤ -b by linarith), by simp⟩)
    · -- Case 0 < b: use `posBudgetSet` with σ = 1!
      have hPosB : ∀ q ∈ posBudgetSet ctx S H f s, (sectorSliceMatrix H_s q 1).PosSemidef := by
        rintro q ⟨p, c, hcPos, hEntry, rfl⟩
        have hPosE := readoutConeEntry_posSemidef ctx S H f s hEntry
        have hInvPos : 0 < c⁻¹ := inv_pos.mpr hcPos
        have hEq : sectorSliceMatrix H_s (fun i => p i / c) 1 =
            ((c⁻¹ : ℝ) : ℂ) • sectorSliceMatrix H_s p c := by
          ext i j
          simp only [sectorSliceMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
            smul_eq_mul]
          have hcNe : (c : ℂ) ≠ 0 := by exact_mod_cast hcPos.ne'
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            push_cast
            field_simp [hcNe]
          · simp only [if_neg hij, zero_add]
            push_cast
            field_simp [hcNe]
        rw [hEq]
        exact hPosE.smul (Complex.nonneg_iff.mpr ⟨by simpa using hInvPos.le, by simp⟩)
      have hNormPos := sectorSliceMatrix_posSemidef_of_closedBudget H_s hHsH 1
        (posBudgetSet ctx S H f s) hPosB (hBudget.2.1 ⟨hbPos, hHsNe⟩)
      have hScale : sectorSliceMatrix H_s a b =
          (b : ℂ) • sectorSliceMatrix H_s (fun i => a i / b) 1 := by
        ext i j
        simp only [sectorSliceMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          smul_eq_mul]
        have hbCNe : (b : ℂ) ≠ 0 := by exact_mod_cast hbPos.ne'
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          push_cast
          field_simp [hbCNe]
        · simp only [if_neg hij, zero_add]
          push_cast
          ring
      rw [hScale]
      exact hNormPos.smul (Complex.nonneg_iff.mpr ⟨by simpa using hbPos.le, by simp⟩)

/-- **Diagonal Budget Inequality → Block Positivity of `signSectorShiftedChoi ctx H f s`:** -/
theorem signSectorShiftedChoi_isBlockPositive_of_diag_budget (ctx : QuantumContext B)
    (S : Set (Gate B))
    (H : BusMat B) (hH : H.IsHermitian)
    (f : Label B → ℂ) (s : ℂ)
    (hBudgetAll : ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
      let H_s := sectorH H f s
      let a : {i : Label B // f i = s} → ℝ := fun i =>
        (11 / 1000 : ℝ) + (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re
      let b : ℝ := (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re
      ((b = 0 ∨ H_s = 0) → ∀ i, 0 ≤ a i) ∧
      ((0 < b ∧ H_s ≠ 0) → (fun i => a i / b) ∈ closedBudgetCone (posBudgetSet ctx S H f s)) ∧
      ((b < 0 ∧ H_s ≠ 0) → (fun i => a i / (-b)) ∈ closedBudgetCone (negBudgetSet ctx S H f s))) :
    IsBlockPositive (signSectorShiftedChoi ctx H f s) := by
  exact (signSectorShiftedChoi_isBlockPositive_iff_shiftedMarginPencilSector ctx H hH f s).mpr
    fun v hv => shiftedMarginPencilSector_posSemidef_of_diag_budget ctx S H hH f s v
      (hBudgetAll v hv)

/-! ## Section 4: Unified Model-Level Master Return Discharging Module #119 -/

/-- **All-Bus Positive Readout Cone Master Return (`V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`):**
Builds the signed primitive alphabet `S` from `wordLetters`, BOTH separate `temporalLetters`,
`ctx.T`, and `D`, proves `IsBlockPositive` on both reached sign sectors via the closed
positive-readout-cone budget inequality, and returns `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)`
with ZERO `ω`-invertibility assumptions across arbitrary finite nonempty `B`. -/
theorem quantum_strict_b2_r1_all_bus_not_gie_of_positive_cone_budget
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hTempMem : ∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G)
    (hWordEq : localCircuit wordLetters = ctx.T)
    (H : BusMat (Fin rest)) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (ρ : Density (Qubit × Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix)
    (hBudget :
      let S : Set (Gate (Fin rest)) :=
        {W | (∃ l ∈ wordLetters, W = l.toMatrix) ∨ (∃ l ∈ temporalLetters, W = l.toMatrix) ∨
          W = ctx.T ∨ W = sharedTemporalOp ctx.LA ctx.LB}
      ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
        (∀ i, f i = 1 ∨ f i = -1) →
        Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
        ∀ (s : ℂ), (s = 1 ∨ s = -1) →
        ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
          let H_s := sectorH H f s
          let a : {i : Label (Fin rest) // f i = s} → ℝ := fun i =>
            (11 / 1000 : ℝ) + (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re
          let b : ℝ := (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re
          ((b = 0 ∨ H_s = 0) → ∀ i, 0 ≤ a i) ∧
          ((0 < b ∧ H_s ≠ 0) → (fun i => a i / b) ∈ closedBudgetCone (posBudgetSet ctx S H f s)) ∧
          ((b < 0 ∧ H_s ≠ 0) → (fun i => a i / (-b)) ∈ closedBudgetCone (negBudgetSet ctx S H f s))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let S : Set (Gate (Fin rest)) :=
    {W | (∃ l ∈ wordLetters, W = l.toMatrix) ∨ (∃ l ∈ temporalLetters, W = l.toMatrix) ∨
      W = ctx.T ∨ W = sharedTemporalOp ctx.LA ctx.LB}
  refine quantum_strict_b2_r1_all_bus_not_gie_of_jointOrbit_or_choi
    kappa m hB hG hBg e hOrder ctx hω hT wordLetters temporalLetters
    hWordMem hTempMem hWordEq H hH hd hn hk ρ hOut ?_
  intro Q _ _ _ _ _ _ _ _ _ _ f Ktilde hf hKh hKsq hKcomm hCmp hDecouple
  right; right
  exact ⟨signSectorShiftedChoi_isBlockPositive_of_diag_budget ctx S H hH f 1
      (hBudget f Ktilde hf hKh hKsq hKcomm hCmp hDecouple 1 (Or.inl rfl)),
    signSectorShiftedChoi_isBlockPositive_of_diag_budget ctx S H hH f (-1)
      (hBudget f Ktilde hf hKh hKsq hKcomm hCmp hDecouple (-1) (Or.inr rfl))⟩

/-- **Unified Model-Level Positive Readout Cone Master Return (`V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`):**
Extracts `(rest, e, ctx, wordLetters, temporalLetters)` internally via
`quantum_model_to_context_with_temporal_word`, discharging `Module #119 L1328` directly via
the signed-orbit positive readout cone budget inequality across BOTH `1C` and BOTH `1B` orientations
with ZERO `ω`-invertibility assumptions. -/
theorem quantum_strict_b2_r1_model_not_gie_of_positive_cone_budget
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hStrict : ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e →
        ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (H : BusMat (Fin rest)),
          H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          let S : Set (Gate (Fin rest)) :=
            {W | (∃ l ∈ wordLetters, W = l.toMatrix) ∨ (∃ l ∈ temporalLetters, W = l.toMatrix) ∨
              W = ctx.T ∨ W = sharedTemporalOp ctx.LA ctx.LB}
          ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
            (∀ i, f i = 1 ∨ f i = -1) →
            Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
            reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
              (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
            (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
            ∀ (s : ℂ), (s = 1 ∨ s = -1) →
            ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
              let H_s := sectorH H f s
              let a : {i : Label (Fin rest) // f i = s} → ℝ := fun i =>
                (11 / 1000 : ℝ) + (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 1) *ᵥ v)).re
              let b : ℝ := (star v ⬝ᵥ (terminalPT ctx (((H * H).trace)⁻¹ • H) *ᵥ v)).re
              ((b = 0 ∨ H_s = 0) → ∀ i, 0 ≤ a i) ∧
              ((0 < b ∧ H_s ≠ 0) → (fun i => a i / b) ∈ closedBudgetCone (posBudgetSet ctx S H f s)) ∧
              ((b < 0 ∧ H_s ≠ 0) → (fun i => a i / (-b)) ∈ closedBudgetCone (negBudgetSet ctx S H f s))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters,
    hOrder, hω, hWordMem, hTempMem, hWordEq, hTempEq, hT, hOutEq⟩ :=
    quantum_model_to_context_with_temporal_word kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, hd, hn, hk, hBudget⟩ :=
    hStrict rest hrest e ctx wordLetters temporalLetters
      hOrder hω hWordMem hTempMem hWordEq hTempEq hT
  exact quantum_strict_b2_r1_all_bus_not_gie_of_positive_cone_budget
    kappa m hB hG hBg e hOrder ctx hω hT wordLetters temporalLetters
    hWordMem hTempMem hWordEq H hH hd hn hk (m.point.mediator.reindex e) hOutEq.symm hBudget

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1PositiveCone
