import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqFibreElim
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Mixed-Fibre Observability Gramian & Invariant-Projector Reformulation for `V2.V.ROWS.Q.3.EQ_EQ`

Mechanizes the uniform finite-dimensional operator-algebraic framework of
`ROUTE-B2-R3-EQEQ-MIXED-FIBRE-OBSERVABILITY-GRAMIAN` on top of
`HeadlineShadowGQuantumB2R3EqEqFibreElim.lean` (zero edits to any frozen module):

1. **Real Frobenius Hilbert structure on `Gate B` (`hermInner`, `gateToEuclidean`, `realOrthProj`):**
   Exact real isometric linear equivalence `Gate B ≃ₗ[ℝ] EuclideanSpace ℝ (Whole (Bus B) × Whole (Bus B) × Fin 2)`
   giving exact orthogonal projections `realOrthProj V : Gate B →ₗ[ℝ] Gate B` onto every real
   subspace `V : Submodule ℝ (Gate B)`.
2. **Signed conjugation action `conjAct` & temporal block law (`conjAct_sharedTemporalOp_matterBlock`):**
   Unitary orthogonality (`hermInner_conjAct`), multiplicativity (`conjAct_mul`), and exact temporal
   block law `(A_D Q)_{i,j} = (L_A(i.1) ⊗ L_B(i.1))ᴴ Q_{i,j} (L_A(j.1) ⊗ L_B(j.1))` retaining
   both sides of every cross-order block even at equatorial clock axes.
3. **Finite-step signed-orbit stabilization (`seedSubspace`, `depthSubspace`, `signedOrbitSubspace`,
   `depthSubspace_stabilizes`):**
   Proves that the monotone chain `V_0 ≤ V_1 ≤ …` of signed-orbit depths stabilizes to the full
   signed-orbit subspace `F_Γ = signedOrbitSubspace Γ` in at most `Module.finrank ℝ (Gate B)` steps
   (eliminating arbitrary word-length induction!).
4. **Iterated Observability Gramian `obsGramianOp Γ r` (`G_{r+1} = G_r + ∑_{g ∈ Γ} (A_g G_r A_g^* + A_g^* G_r A_g)`)
   & `9 × 9` Real Symmetric PSD Matrix `obsGramianMatrix` (`M`):**
   Proves `obsGramianOp` is real symmetric PSD with `ker(G_r) = (depthSubspace Γ r)⊥`, hence at
   stabilization `ker(G_∞) = F_Γ⊥`, and proves `M` is real symmetric PSD with exact kernel
   `ker M = L_Γ` containing `equatorialDual ctx` (hence `ctx.ω.matrix ∈ ker M`).
5. **Fixed-Size Invariant-Projector Characterization (`IsInvariantSeedProjector`,
   `mem_signedEquatorialDual_iff_exists_invariantProjector`, `invariantProjector_comm_localCircuit`):**
   Proves `R ∈ ker M ↔ ∃ P, IsInvariantSeedProjector Γ P ∧ ∀ b, P (R ⊗ₖ X_b) = 0`, and that every
   such `P` automatically commutes with `A_T` (`localCircuit wordLetters = ctx.T`) and `A_D`
   (`localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB`).
6. **Exact Local PSD Norm-`≥ 1/2` Biconditional (`pauli3_comb_posSemidef_iff`,
   `exists_nonzero_local_psd_iff_proj_norm_ge_half`, `false_of_aliceLocal_proj_ge_half`,
   `false_of_bobLocal_proj_ge_half`):**
   Proves that a real subspace `V ⊆ ℝ^3` contains a nonzero `2 × 2` equatorial PSD matrix
   `v₀ I + v₁ X + v₂ Y ⪰ 0` iff `‖proj_V(1, 0, 0)‖² ≥ 1/2`, with direct returns into
   `false_of_equatorial_orbit_cone_dichotomy`.
7. **Unified Master Consumer (`quantum_strict_b2_r3_eq_eq_obs_gramian_not_gie`):**
   Dispatches Observability Gramian / Invariant-Projector exclusion and Local PSD norm-`≥ 1/2`
   certificates directly into `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`.
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqObsGramian

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll HeadlineShadowGQuantumB2R3EqEqSignFiber
open HeadlineShadowGQuantumB2R3EqEqConeDichotomy HeadlineShadowGQuantumB2R3EqEqFibreElim

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

/-! ## Section 1: Real Frobenius Hilbert Structure & Orthogonal Projection on `Gate B` -/

/-- Real Frobenius inner product `⟨A, B⟩ = Re Tr(Aᴴ B)` on `Gate B`. -/
def hermInner {B : Type} [Fintype B] (A C : Gate B) : ℝ :=
  ((Aᴴ * C).trace).re

theorem hermInner_eq_sum {B : Type} [Fintype B] (A C : Gate B) :
    hermInner A C =
      ∑ i : Whole (Bus B), ∑ j : Whole (Bus B),
        ((A j i).re * (C j i).re + (A j i).im * (C j i).im) := by
  unfold hermInner
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem hermInner_symm {B : Type} [Fintype B] (A C : Gate B) :
    hermInner A C = hermInner C A := by
  rw [hermInner_eq_sum, hermInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem hermInner_add_left {B : Type} [Fintype B] (A₁ A₂ C : Gate B) :
    hermInner (A₁ + A₂) C = hermInner A₁ C + hermInner A₂ C := by
  unfold hermInner
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

theorem hermInner_add_right {B : Type} [Fintype B] (A C₁ C₂ : Gate B) :
    hermInner A (C₁ + C₂) = hermInner A C₁ + hermInner A C₂ := by
  rw [hermInner_symm, hermInner_add_left, hermInner_symm C₁ A, hermInner_symm C₂ A]

theorem hermInner_smul_left {B : Type} [Fintype B] (r : ℝ) (A C : Gate B) :
    hermInner (r • A) C = r * hermInner A C := by
  rw [hermInner_eq_sum, hermInner_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im]
  ring

theorem hermInner_smul_right {B : Type} [Fintype B] (r : ℝ) (A C : Gate B) :
    hermInner A (r • C) = r * hermInner A C := by
  rw [hermInner_symm, hermInner_smul_left, hermInner_symm]

theorem hermInner_zero_left {B : Type} [Fintype B] (C : Gate B) :
    hermInner 0 C = 0 := by
  unfold hermInner; simp

theorem hermInner_zero_right {B : Type} [Fintype B] (A : Gate B) :
    hermInner A 0 = 0 := by
  unfold hermInner; simp

theorem hermInner_self_nonneg {B : Type} [Fintype B] (A : Gate B) :
    0 ≤ hermInner A A := by
  rw [hermInner_eq_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]

theorem hermInner_self_eq_zero_iff {B : Type} [Fintype B] (A : Gate B) :
    hermInner A A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    rw [hermInner_eq_sum] at h0
    have hOuter : ∀ i ∈ (Finset.univ : Finset (Whole (Bus B))),
        ∑ j : Whole (Bus B), ((A j i).re * (A j i).re + (A j i).im * (A j i).im) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => by nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im])).mp h0
    ext j i
    have hInner : ((A j i).re * (A j i).re + (A j i).im * (A j i).im) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
        nlinarith [sq_nonneg (A k i).re, sq_nonneg (A k i).im])).mp (hOuter i (Finset.mem_univ i))
        j (Finset.mem_univ j)
    apply Complex.ext
    · change (A j i).re = 0; nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]
    · change (A j i).im = 0; nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]
  · rintro rfl; exact hermInner_zero_left 0

private abbrev GateIdx (B : Type) := Whole (Bus B) × Whole (Bus B) × Fin 2

/-- Real isometric linear equivalence `Gate B ≃ₗ[ℝ] EuclideanSpace ℝ (GateIdx B)` transporting
`hermInner` to the standard Euclidean inner product. -/
def gateToEuclidean {B : Type} [Fintype B] :
    Gate B ≃ₗ[ℝ] EuclideanSpace ℝ (GateIdx B) where
  toFun A := WithLp.toLp 2 (fun idx =>
    match idx.2.2 with
    | ⟨0, _⟩ => (A idx.1 idx.2.1).re
    | ⟨1, _⟩ => (A idx.1 idx.2.1).im)
  invFun v := fun i j => ⟨v (i, j, 0), v (i, j, 1)⟩
  map_add' A C := by
    ext ⟨i, j, k⟩
    fin_cases k <;> simp
  map_smul' r A := by
    ext ⟨i, j, k⟩
    fin_cases k <;> simp [Complex.real_smul]
  left_inv A := by
    ext i j
    apply Complex.ext <;> rfl
  right_inv v := by
    ext ⟨i, j, k⟩
    fin_cases k <;> rfl

theorem inner_gateToEuclidean {B : Type} [Fintype B] (A C : Gate B) :
    @inner ℝ _ _ (gateToEuclidean A) (gateToEuclidean C) = hermInner A C := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hermInner_eq_sum]
  simp only [star_trivial]
  rw [Fintype.sum_prod_type]
  trans ∑ j : Whole (Bus B), ∑ i : Whole (Bus B),
      ((A j i).re * (C j i).re + (A j i).im * (C j i).im)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.sum_univ_two, gateToEuclidean, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp]
    ring
  · exact Finset.sum_comm

/-- Exact orthogonal projection `Gate B →ₗ[ℝ] Gate B` onto any real subspace
`V : Submodule ℝ (Gate B)` with respect to `hermInner`. -/
def realOrthProj {B : Type} [Fintype B] (V : Submodule ℝ (Gate B)) : Gate B →ₗ[ℝ] Gate B :=
  gateToEuclidean.symm.toLinearMap.comp
    ((V.map gateToEuclidean.toLinearMap).subtype.comp
      ((V.map gateToEuclidean.toLinearMap).orthogonalProjection.toLinearMap.comp
        gateToEuclidean.toLinearMap))

theorem realOrthProj_mem {B : Type} [Fintype B] (V : Submodule ℝ (Gate B)) (X : Gate B) :
    realOrthProj V X ∈ V := by
  have hMem := ((V.map gateToEuclidean.toLinearMap).orthogonalProjection (gateToEuclidean X)).prop
  obtain ⟨Y, hYV, hEq⟩ := Submodule.mem_map.mp hMem
  have hSymm : realOrthProj V X = Y := by
    change gateToEuclidean.symm
      (((V.map gateToEuclidean.toLinearMap).orthogonalProjection (gateToEuclidean X) :
        EuclideanSpace ℝ (GateIdx B))) = Y
    rw [← hEq]
    exact gateToEuclidean.symm_apply_apply Y
  rwa [hSymm]

theorem realOrthProj_eq_self {B : Type} [Fintype B] (V : Submodule ℝ (Gate B))
    {X : Gate B} (hX : X ∈ V) : realOrthProj V X = X := by
  have hMem : gateToEuclidean X ∈ V.map gateToEuclidean.toLinearMap :=
    Submodule.mem_map_of_mem hX
  have hFix : ((V.map gateToEuclidean.toLinearMap).orthogonalProjection (gateToEuclidean X) :
      EuclideanSpace ℝ (GateIdx B)) = gateToEuclidean X :=
    congrArg Subtype.val
      (Submodule.orthogonalProjection_mem_subspace_eq_self ⟨gateToEuclidean X, hMem⟩)
  simp only [realOrthProj, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype,
    ContinuousLinearMap.coe_coe, hFix]
  exact gateToEuclidean.symm_apply_apply X

theorem realOrthProj_selfAdj {B : Type} [Fintype B] (V : Submodule ℝ (Gate B))
    (X Y : Gate B) : hermInner (realOrthProj V X) Y = hermInner X (realOrthProj V Y) := by
  rw [← inner_gateToEuclidean, ← inner_gateToEuclidean]
  let K := V.map gateToEuclidean.toLinearMap
  have hEq (Z : Gate B) : gateToEuclidean (realOrthProj V Z) =
      (K.orthogonalProjection (gateToEuclidean Z) : EuclideanSpace ℝ (GateIdx B)) := by
    simp only [realOrthProj, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  rw [hEq X, hEq Y]
  set x := gateToEuclidean X
  set y := gateToEuclidean Y
  have hxOrth : x - (K.orthogonalProjection x : EuclideanSpace ℝ (GateIdx B)) ∈ Kᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  have hyOrth : y - (K.orthogonalProjection y : EuclideanSpace ℝ (GateIdx B)) ∈ Kᗮ :=
    Submodule.sub_starProjection_mem_orthogonal y
  have h1 : @inner ℝ _ _ (K.orthogonalProjection x : EuclideanSpace ℝ (GateIdx B))
      (y - (K.orthogonalProjection y : EuclideanSpace ℝ (GateIdx B))) = 0 :=
    (Submodule.mem_orthogonal K _).mp hyOrth _ (K.orthogonalProjection x).prop
  have h2 : @inner ℝ _ _ (x - (K.orthogonalProjection x : EuclideanSpace ℝ (GateIdx B)))
      (K.orthogonalProjection y : EuclideanSpace ℝ (GateIdx B)) = 0 :=
    (Submodule.mem_orthogonal' K _).mp hxOrth _ (K.orthogonalProjection y).prop
  rw [inner_sub_right, sub_eq_zero] at h1
  rw [inner_sub_left, sub_eq_zero] at h2
  exact h1.trans h2.symm

theorem realOrthProj_idem {B : Type} [Fintype B] (V : Submodule ℝ (Gate B)) (X : Gate B) :
    realOrthProj V (realOrthProj V X) = realOrthProj V X :=
  realOrthProj_eq_self V (realOrthProj_mem V X)

theorem realOrthProj_eq_zero_iff {B : Type} [Fintype B] (V : Submodule ℝ (Gate B))
    (X : Gate B) :
    realOrthProj V X = 0 ↔ ∀ Q ∈ V, hermInner Q X = 0 := by
  constructor
  · intro h0 Q hQ
    rw [← realOrthProj_eq_self V hQ, realOrthProj_selfAdj, h0, hermInner_zero_right]
  · intro hOrth
    apply (hermInner_self_eq_zero_iff _).mp
    rw [realOrthProj_selfAdj, realOrthProj_idem, hermInner_symm]
    exact hOrth (realOrthProj V X) (realOrthProj_mem V X)

theorem hermInner_realOrthProj_self_nonneg {B : Type} [Fintype B]
    (V : Submodule ℝ (Gate B)) (X : Gate B) :
    0 ≤ hermInner X (realOrthProj V X) := by
  have hEq : hermInner X (realOrthProj V X) = hermInner (realOrthProj V X) (realOrthProj V X) := by
    conv_lhs => rw [← realOrthProj_idem V X]
    rw [← realOrthProj_selfAdj]
  rw [hEq]
  exact hermInner_self_nonneg _

theorem hermInner_realOrthProj_self_eq_zero_iff {B : Type} [Fintype B]
    (V : Submodule ℝ (Gate B)) (X : Gate B) :
    hermInner X (realOrthProj V X) = 0 ↔ realOrthProj V X = 0 := by
  have hEq : hermInner X (realOrthProj V X) = hermInner (realOrthProj V X) (realOrthProj V X) := by
    conv_lhs => rw [← realOrthProj_idem V X]
    rw [← realOrthProj_selfAdj]
  rw [hEq]
  exact hermInner_self_eq_zero_iff _

/-! ## Section 2: Signed Conjugation `conjAct` & Exact Temporal Block Law -/

/-- Unitary conjugation action `A_g(Q) = gᴴ Q g`. -/
def conjAct {B : Type} [Fintype B] (g Q : Gate B) : Gate B :=
  gᴴ * Q * g

/-- Real-linear conjugation map `A_g : Gate B →ₗ[ℝ] Gate B`. -/
def conjActLin {B : Type} [Fintype B] (g : Gate B) : Gate B →ₗ[ℝ] Gate B where
  toFun Q := conjAct g Q
  map_add' Q₁ Q₂ := by simp only [conjAct, Matrix.mul_add, Matrix.add_mul]
  map_smul' r Q := by
    simp only [conjAct, RingHom.id_apply]
    change gᴴ * ((r : ℂ) • Q) * g = (r : ℂ) • (gᴴ * Q * g)
    rw [Matrix.mul_smul, Matrix.smul_mul]

theorem conjAct_isHermitian {B : Type} [Fintype B] (g Q : Gate B) (hQ : Q.IsHermitian) :
    (conjAct g Q).IsHermitian := by
  rw [Matrix.IsHermitian, conjAct, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hQ.eq, Matrix.mul_assoc]

theorem conjAct_one {B : Type} [Fintype B] [DecidableEq B] (Q : Gate B) :
    conjAct (1 : Gate B) Q = Q := by
  simp [conjAct]

theorem conjAct_mul {B : Type} [Fintype B] (g₁ g₂ Q : Gate B) :
    conjAct (g₁ * g₂) Q = conjAct g₂ (conjAct g₁ Q) := by
  simp only [conjAct, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem hermInner_conjAct_adj {B : Type} [Fintype B] (g A C : Gate B) :
    hermInner (conjAct g A) C = hermInner A (conjAct gᴴ C) := by
  unfold hermInner conjAct
  have hTr : ((gᴴ * A * g)ᴴ * C).trace = (Aᴴ * (gᴴᴴ * C * gᴴ)).trace := by
    calc
      ((gᴴ * A * g)ᴴ * C).trace = (gᴴ * (Aᴴ * (g * C))).trace := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      _ = ((Aᴴ * (g * C)) * gᴴ).trace := Matrix.trace_mul_comm gᴴ (Aᴴ * (g * C))
      _ = (Aᴴ * (gᴴᴴ * C * gᴴ)).trace := by
        rw [Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
  rw [hTr]

theorem hermInner_conjAct_unitary {B : Type} [Fintype B] (g A C : Gate B)
    (hg : g * gᴴ = 1) :
    hermInner (conjAct g A) (conjAct g C) = hermInner A C := by
  rw [hermInner_conjAct_adj]
  have hId : conjAct gᴴ (conjAct g C) = C := by
    unfold conjAct
    rw [Matrix.conjTranspose_conjTranspose]
    calc
      g * (gᴴ * C * g) * gᴴ = (g * gᴴ) * C * (g * gᴴ) := by simp only [Matrix.mul_assoc]
      _ = C := by rw [hg, Matrix.one_mul, Matrix.mul_one]
  rw [hId]

/-- **Exact Temporal Block Conjugation Law (`(A_D Q)_{ij}`):**
For `D = sharedTemporalOp LA LB`, every block `(i, j)` of `conjAct D Q` transforms as
`(L_A(i.1) ⊗ L_B(i.1))ᴴ Q_{i,j} (L_A(j.1) ⊗ L_B(j.1))`, retaining BOTH sides of every
cross-order block even when relative clock axes are equatorial! -/
theorem conjAct_sharedTemporalOp_matterBlock {B : Type} [Fintype B] [DecidableEq B]
    (LA LB : Qubit → QMat) (Q : Gate B) (i j : Bus B) :
    matterBlock (conjAct (sharedTemporalOp LA LB) Q) i j =
      (LA i.1 ⊗ₖ LB i.1)ᴴ * matterBlock Q i j * (LA j.1 ⊗ₖ LB j.1) := by
  have hDBlk (k l : Bus B) :
      matterBlock (sharedTemporalOp LA LB) k l =
        if k = l then LA k.1 ⊗ₖ LB k.1 else 0 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [matterBlock, sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      orderProj, Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl, Finset.sum_eq_single k.1]
      · simp [Matrix.kroneckerMap_apply]
      · intro c _ hc; simp [hc.symm]
      · simp
    · rw [if_neg hkl]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hkl]
  rw [conjAct, conj_block_recurrence, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [hDBlk i i, if_pos rfl, hDBlk j j, if_pos rfl]
    · intro l _ hlj; rw [hDBlk l j, if_neg hlj, Matrix.mul_zero]
    · simp
  · intro k _ hki
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hDBlk k i, if_neg hki, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
  · simp

/-! ## Section 3: Native Seed Span, Depth Chain, & Finite-Step Signed-Orbit Stabilization -/

/-- Real subspace `V_0` spanned by all Hermitian native seeds (`I_4 ⊗ E_{kk}` and `M ⊗ I_{Bus}`). -/
def seedSubspace {B : Type} [Fintype B] [DecidableEq B] : Submodule ℝ (Gate B) :=
  Submodule.span ℝ {O : Gate B | O.IsHermitian ∧ IsNativeSeed O}

/-- Depth-`r` signed-orbit real subspace `V_r ⊆ Gate B` under finite generator set `Γ`. -/
def depthSubspace {B : Type} [Fintype B] [DecidableEq B] (Γ : Finset (Gate B)) :
    ℕ → Submodule ℝ (Gate B)
  | 0 => seedSubspace
  | r + 1 =>
      depthSubspace Γ r ⊔
      (Γ.sup fun g =>
        (depthSubspace Γ r).map (conjActLin g) ⊔ (depthSubspace Γ r).map (conjActLin gᴴ))

/-- Full signed-orbit real subspace `F_Γ = ⨆ r, depthSubspace Γ r`. -/
def signedOrbitSubspace {B : Type} [Fintype B] [DecidableEq B] (Γ : Finset (Gate B)) :
    Submodule ℝ (Gate B) :=
  ⨆ r : ℕ, depthSubspace Γ r

theorem depthSubspace_mono_step {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) (r : ℕ) :
    depthSubspace Γ r ≤ depthSubspace Γ (r + 1) :=
  le_sup_left

theorem depthSubspace_mono {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    depthSubspace Γ r₁ ≤ depthSubspace Γ r₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (depthSubspace_mono_step Γ _)

theorem conjAct_mem_depthSubspace_succ {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) (r : ℕ) {g Q : Gate B} (hg : g ∈ Γ) (hQ : Q ∈ depthSubspace Γ r) :
    conjAct g Q ∈ depthSubspace Γ (r + 1) ∧ conjAct gᴴ Q ∈ depthSubspace Γ (r + 1) := by
  have hSup : (depthSubspace Γ r).map (conjActLin g) ⊔ (depthSubspace Γ r).map (conjActLin gᴴ) ≤
      depthSubspace Γ (r + 1) :=
    (Finset.le_sup (f := fun g =>
      (depthSubspace Γ r).map (conjActLin g) ⊔ (depthSubspace Γ r).map (conjActLin gᴴ)) hg).trans
      le_sup_right
  exact ⟨hSup (Submodule.mem_sup_left (Submodule.mem_map_of_mem hQ)),
         hSup (Submodule.mem_sup_right (Submodule.mem_map_of_mem hQ))⟩

theorem depthSubspace_eq_of_step_eq {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) {r : ℕ}
    (hEq : depthSubspace Γ (r + 1) = depthSubspace Γ r) (k : ℕ) :
    depthSubspace Γ (r + k) = depthSubspace Γ r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change depthSubspace Γ ((r + k) + 1) = depthSubspace Γ r
    simp only [depthSubspace, ih]
    exact hEq

/-- **Finite-Step Stabilization Theorem (Zero Word-Length Induction!):**
Since `Gate B` is finite-dimensional over `ℝ`, the monotone chain `depthSubspace Γ r` stabilizes
by step `r = Module.finrank ℝ (Gate B)` (in fact by `Module.finrank ℝ (Gate B) - Module.finrank ℝ seedSubspace`). -/
theorem depthSubspace_stabilizes {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) :
    depthSubspace Γ (Module.finrank ℝ (Gate B)) = signedOrbitSubspace Γ := by
  let N := Module.finrank ℝ (Gate B)
  have hStab : ∃ r ≤ N, depthSubspace Γ (r + 1) = depthSubspace Γ r := by
    by_contra hAll
    push_neg at hAll
    have hGrow : ∀ k ≤ N + 1, k ≤ Module.finrank ℝ (depthSubspace Γ k) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hkN : k ≤ N := Nat.le_of_succ_le_succ hk
        have hLt : depthSubspace Γ k < depthSubspace Γ (k + 1) :=
          lt_of_le_of_ne (depthSubspace_mono_step Γ k) (Ne.symm (hAll k hkN))
        have hFinLt : Module.finrank ℝ (depthSubspace Γ k) <
            Module.finrank ℝ (depthSubspace Γ (k + 1)) :=
          Submodule.finrank_lt_finrank_of_lt hLt
        have hPrev := ih (Nat.le_succ_of_le hkN)
        omega
    have hContra := hGrow (N + 1) le_rfl
    have hBound : Module.finrank ℝ (depthSubspace Γ (N + 1)) ≤ N :=
      Submodule.finrank_le (depthSubspace Γ (N + 1))
    omega
  obtain ⟨r, hrN, hrEq⟩ := hStab
  apply le_antisymm
  · exact le_iSup (depthSubspace Γ) N
  · refine iSup_le fun n => ?_
    by_cases hnr : n ≤ r
    · exact depthSubspace_mono Γ (hnr.trans hrN)
    · have hSub : depthSubspace Γ n = depthSubspace Γ r := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hnr)
        exact depthSubspace_eq_of_step_eq Γ hrEq k
      rw [hSub]
      exact depthSubspace_mono Γ hrN

theorem seedSubspace_le_signedOrbitSubspace {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) :
    seedSubspace ≤ signedOrbitSubspace Γ :=
  le_iSup (depthSubspace Γ) 0

theorem conjAct_mem_signedOrbitSubspace {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) {g Q : Gate B} (hg : g ∈ Γ) (hQ : Q ∈ signedOrbitSubspace Γ) :
    conjAct g Q ∈ signedOrbitSubspace Γ ∧ conjAct gᴴ Q ∈ signedOrbitSubspace Γ := by
  rw [← depthSubspace_stabilizes Γ] at hQ ⊢
  have hStep := conjAct_mem_depthSubspace_succ Γ (Module.finrank ℝ (Gate B)) hg hQ
  have hLe : depthSubspace Γ (Module.finrank ℝ (Gate B) + 1) ≤
      depthSubspace Γ (Module.finrank ℝ (Gate B)) := by
    rw [depthSubspace_stabilizes Γ]
    exact le_iSup (depthSubspace Γ) _
  exact ⟨hLe hStep.1, hLe hStep.2⟩

theorem signedOrbitSubspace_isHermitian {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) {Q : Gate B} (hQ : Q ∈ signedOrbitSubspace Γ) :
    Q.IsHermitian := by
  rw [← depthSubspace_stabilizes Γ] at hQ
  have hDepth : ∀ r : ℕ, ∀ A ∈ depthSubspace Γ r, A.IsHermitian := by
    intro r
    induction r with
    | zero =>
      intro A hA
      refine Submodule.span_induction (p := fun X _ => X.IsHermitian) ?_ ?_ ?_ ?_ hA
      · rintro _ ⟨hH, _⟩; exact hH
      · exact Matrix.isHermitian_zero
      · intro x y _ _ hx hy; exact hx.add hy
      · intro c x _ hx
        rw [Matrix.IsHermitian]
        change ((c : ℂ) • x)ᴴ = (c : ℂ) • x
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hx.eq]
    | succ r ih =>
      intro A hA
      have hSub : depthSubspace Γ (r + 1) ≤
          { carrier := {X : Gate B | X.IsHermitian}
            add_mem' := fun hx hy => hx.add hy
            zero_mem' := Matrix.isHermitian_zero
            smul_mem' := fun c X hx => by
              change ((c : ℂ) • X)ᴴ = (c : ℂ) • X
              rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hx.eq] } := by
        refine sup_le (fun x hx => ih x hx) (Finset.sup_le fun g _ => sup_le ?_ ?_)
        · rintro _ ⟨x, hx, rfl⟩; exact conjAct_isHermitian g x (ih x hx)
        · rintro _ ⟨x, hx, rfl⟩; exact conjAct_isHermitian gᴴ x (ih x hx)
      exact hSub hA
  exact hDepth _ Q hQ

/-- Direct containment: if every `g ∈ Γ` lies in `ctx.G`, then for EVERY `Q ∈ signedOrbitSubspace Γ`
and EVERY Hermitian `X ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`, the block contraction
`M_{p,q} = ∑_{r,s} X_{r,s} Q_{(p,s),(q,r)}` lies in `orbitEffectSpan ctx` (`S_H`)! -/
def blockContract {B : Type} [Fintype B] [DecidableEq B]
    (Q : Gate B) (X : CMatrix (Bus B) (Bus B)) : PMat :=
  fun p q => ∑ r : Bus B, ∑ s : Bus B, X r s * Q (p, s) (q, r)

theorem trace_mul_blockContract {B : Type} [Fintype B] [DecidableEq B]
    (R : PMat) (Q : Gate B) (X : CMatrix (Bus B) (Bus B)) :
    (R * blockContract Q X).trace = (Q * (R ⊗ₖ X)).trace := by
  change (∑ p : Path, ∑ q : Path, R p q * ∑ r : Bus B, ∑ s : Bus B, X r s * Q (q, s) (p, r)) =
    ∑ a : Whole (Bus B), ∑ b : Whole (Bus B), Q a b * (R ⊗ₖ X) b a
  have hRHS :
      (∑ a : Whole (Bus B), ∑ b : Whole (Bus B), Q a b * (R ⊗ₖ X) b a) =
      ∑ q : Path, ∑ s : Bus B, ∑ p : Path, ∑ r : Bus B, Q (q, s) (p, r) * (R p q * X r s) := by
    simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  have hLHS :
      (∑ p : Path, ∑ q : Path, R p q * ∑ r : Bus B, ∑ s : Bus B, X r s * Q (q, s) (p, r)) =
      ∑ p : Path, ∑ q : Path, ∑ r : Bus B, ∑ s : Bus B, R p q * (X r s * Q (q, s) (p, r)) := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.mul_sum ..
  rw [hLHS, hRHS]
  calc
    ∑ p : Path, ∑ q : Path, ∑ r : Bus B, ∑ s : Bus B, R p q * (X r s * Q (q, s) (p, r))
        = ∑ q : Path, ∑ p : Path, ∑ r : Bus B, ∑ s : Bus B, R p q * (X r s * Q (q, s) (p, r)) :=
          Finset.sum_comm
    _ = ∑ q : Path, ∑ s : Bus B, ∑ p : Path, ∑ r : Bus B, Q (q, s) (p, r) * (R p q * X r s) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          trans ∑ p : Path, ∑ s : Bus B, ∑ r : Bus B, R p q * (X r s * Q (q, s) (p, r))
          · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun r _ => by ring

theorem blockContract_isHermitian_of_hermitian {B : Type} [Fintype B] [DecidableEq B]
    (Q : Gate B) (hQ : Q.IsHermitian) (X : CMatrix (Bus B) (Bus B)) (hX : X.IsHermitian) :
    (blockContract Q X).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, blockContract, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  have hQ' : star (Q (q, s) (p, r)) = Q (p, r) (q, s) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ.eq (p, r)) (q, s)
  have hX' : star (X r s) = X s r := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.eq s) r
  rw [hQ', hX']

theorem signedOrbitSubspace_le_orbitSpan {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (Γ : Finset (Gate B)) (hΓ : ∀ g ∈ Γ, g ∈ ctx.G)
    {Q : Gate B} (hQ : Q ∈ signedOrbitSubspace Γ)
    {X : CMatrix (Bus B) (Bus B)} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hXh : X.IsHermitian) :
    blockContract Q X ∈ orbitEffectSpan ctx := by
  let S : Submodule ℝ (Gate B) :=
    { carrier := {Q : Gate B | ∀ W ∈ ctx.G, blockContract (conjAct W Q) X ∈ orbitEffectSpan ctx}
      zero_mem' := fun W _ => by
        have h0 : blockContract (conjAct W (0 : Gate B)) X = 0 := by
          ext p q; simp [blockContract, conjAct]
        rw [h0]; exact Submodule.zero_mem _
      add_mem' := fun {Q₁ Q₂} h₁ h₂ W hW => by
        have hAdd : blockContract (conjAct W (Q₁ + Q₂)) X =
            blockContract (conjAct W Q₁) X + blockContract (conjAct W Q₂) X := by
          ext p q
          simp only [blockContract, conjAct, Matrix.add_apply]
          rw [Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hAdd]; exact Submodule.add_mem _ (h₁ W hW) (h₂ W hW)
      smul_mem' := fun c {Q} hQ W hW => by
        have hSmul : blockContract (conjAct W (c • Q)) X = c • blockContract (conjAct W Q) X := by
          ext p q
          change ∑ r : Bus B, ∑ s : Bus B,
              X r s * (Wᴴ * ((c : ℂ) • Q) * W) (p, s) (q, r) =
            (c : ℂ) * ∑ r : Bus B, ∑ s : Bus B, X r s * (Wᴴ * Q * W) (p, s) (q, r)
          rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
        rw [hSmul]; exact Submodule.smul_mem _ c (hQ W hW) }
  have hDepth : ∀ r : ℕ, depthSubspace Γ r ≤ S := by
    intro r
    induction r with
    | zero =>
      refine Submodule.span_le.mpr ?_
      rintro O ⟨hOh, hOseed⟩ W hW
      have hEq : blockContract (conjAct W O) X = matterContract W O X := rfl
      rw [hEq]
      have hMC_herm : (matterContract W O X).IsHermitian :=
        blockContract_isHermitian_of_hermitian (conjAct W O) (conjAct_isHermitian W O hOh) X hXh
      have hReEq : matterContract W O X =
          ((1 / 2 : ℝ) : ℂ) • (matterContract W O X + (matterContract W O X)ᴴ) := by
        rw [hMC_herm.eq]
        ext p q
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        push_cast; ring
      rw [hReEq]
      exact Submodule.subset_span ⟨W, hW, O, hOseed, X, hX, Or.inl rfl⟩
    | succ r ih =>
      refine sup_le ih (Finset.sup_le fun g hg => sup_le ?_ ?_)
      · rintro _ ⟨Q', hQ', rfl⟩ W hW
        change blockContract (conjAct W (conjAct g Q')) X ∈ orbitEffectSpan ctx
        rw [(conjAct_mul g W Q').symm]
        exact ih hQ' (g * W) (ctx.hG_mul _ (hΓ g hg) _ hW)
      · rintro _ ⟨Q', hQ', rfl⟩ W hW
        change blockContract (conjAct W (conjAct gᴴ Q')) X ∈ orbitEffectSpan ctx
        rw [(conjAct_mul gᴴ W Q').symm]
        exact ih hQ' (gᴴ * W) (ctx.hG_mul _ (ctx.hG_adj _ (hΓ g hg)) _ hW)
  have hMem : Q ∈ S := by
    rw [← depthSubspace_stabilizes Γ] at hQ
    exact hDepth _ hQ
  have h1 := hMem 1 ctx.hG_one
  rwa [conjAct_one] at h1

/-! ## Section 4: Iterated Observability Gramian `G_r` & `9 × 9` Real PSD Matrix `M` -/

/-- **Iterated Observability Gramian Operator (`G_r : Gate B →ₗ[ℝ] Gate B`):**
Starts from the exact orthogonal projector `G_0 = realOrthProj seedSubspace` onto the native seed
span and iterates `G_{r+1} = G_r + ∑_{g ∈ Γ} (A_g G_r A_g^* + A_g^* G_r A_g)`! -/
def obsGramianOp {B : Type} [Fintype B] [DecidableEq B] (Γ : Finset (Gate B)) :
    ℕ → (Gate B →ₗ[ℝ] Gate B)
  | 0 => realOrthProj seedSubspace
  | r + 1 =>
      obsGramianOp Γ r +
      ∑ g ∈ Γ,
        (conjActLin g).comp ((obsGramianOp Γ r).comp (conjActLin gᴴ)) +
      ∑ g ∈ Γ,
        (conjActLin gᴴ).comp ((obsGramianOp Γ r).comp (conjActLin g))

private theorem hermInner_sum_right {B : Type} [Fintype B] {ι : Type*} (s : Finset ι)
    (A : Gate B) (f : ι → Gate B) :
    hermInner A (∑ i ∈ s, f i) = ∑ i ∈ s, hermInner A (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [hermInner_zero_right]
  | cons a t ha iht => rw [Finset.sum_cons, Finset.sum_cons, hermInner_add_right, iht]

private theorem hermInner_sum_left {B : Type} [Fintype B] {ι : Type*} (s : Finset ι)
    (f : ι → Gate B) (C : Gate B) :
    hermInner (∑ i ∈ s, f i) C = ∑ i ∈ s, hermInner (f i) C := by
  rw [hermInner_symm, hermInner_sum_right]
  exact Finset.sum_congr rfl fun i _ => hermInner_symm C (f i)

theorem obsGramianOp_selfAdj {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) (r : ℕ) (X Y : Gate B) :
    hermInner (obsGramianOp Γ r X) Y = hermInner X (obsGramianOp Γ r Y) := by
  induction r generalizing X Y with
  | zero => exact realOrthProj_selfAdj seedSubspace X Y
  | succ r ih =>
    simp only [obsGramianOp, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      conjActLin, LinearMap.coe_mk, AddHom.coe_mk, hermInner_add_left, hermInner_add_right,
      hermInner_sum_left, hermInner_sum_right]
    have hS1 :
        ∑ g ∈ Γ, hermInner (conjAct g (obsGramianOp Γ r (conjAct gᴴ X))) Y =
          ∑ g ∈ Γ, hermInner X (conjAct g (obsGramianOp Γ r (conjAct gᴴ Y))) :=
      Finset.sum_congr rfl fun g _ => by
        calc
          hermInner (conjAct g (obsGramianOp Γ r (conjAct gᴴ X))) Y =
              hermInner (obsGramianOp Γ r (conjAct gᴴ X)) (conjAct gᴴ Y) :=
                hermInner_conjAct_adj g _ Y
          _ = hermInner (conjAct gᴴ X) (obsGramianOp Γ r (conjAct gᴴ Y)) := ih _ _
          _ = hermInner X (conjAct g (obsGramianOp Γ r (conjAct gᴴ Y))) := by
                rw [hermInner_conjAct_adj, Matrix.conjTranspose_conjTranspose]
    have hS2 :
        ∑ g ∈ Γ, hermInner (conjAct gᴴ (obsGramianOp Γ r (conjAct g X))) Y =
          ∑ g ∈ Γ, hermInner X (conjAct gᴴ (obsGramianOp Γ r (conjAct g Y))) :=
      Finset.sum_congr rfl fun g _ => by
        calc
          hermInner (conjAct gᴴ (obsGramianOp Γ r (conjAct g X))) Y =
              hermInner (obsGramianOp Γ r (conjAct g X)) (conjAct g Y) := by
                rw [hermInner_conjAct_adj, Matrix.conjTranspose_conjTranspose]
          _ = hermInner (conjAct g X) (obsGramianOp Γ r (conjAct g Y)) := ih _ _
          _ = hermInner X (conjAct gᴴ (obsGramianOp Γ r (conjAct g Y))) :=
                hermInner_conjAct_adj g _ _
    rw [ih, hS1, hS2]

theorem obsGramianOp_posSemidef {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) (r : ℕ) (X : Gate B) :
    0 ≤ hermInner X (obsGramianOp Γ r X) := by
  induction r generalizing X with
  | zero => exact hermInner_realOrthProj_self_nonneg seedSubspace X
  | succ r ih =>
    simp only [obsGramianOp, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      conjActLin, LinearMap.coe_mk, AddHom.coe_mk, hermInner_add_right, hermInner_sum_right]
    refine add_nonneg (add_nonneg (ih X) (Finset.sum_nonneg fun g _ => ?_))
      (Finset.sum_nonneg fun g _ => ?_)
    · rw [hermInner_symm, hermInner_conjAct_adj, hermInner_symm]
      exact ih (conjAct gᴴ X)
    · rw [hermInner_symm, hermInner_conjAct_adj, Matrix.conjTranspose_conjTranspose, hermInner_symm]
      exact ih (conjAct g X)

/-- **Exact Kernel Identity (`ker(G_r) = (depthSubspace Γ r)⊥`):**
By sum-of-PSD positivity, `⟨X, G_r X⟩ = 0` iff `X` is orthogonal to EVERY `Q ∈ depthSubspace Γ r`! -/
theorem obsGramianOp_quad_eq_zero_iff {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) (hUnit : ∀ g ∈ Γ, gᴴ * g = 1 ∧ g * gᴴ = 1) (r : ℕ) (X : Gate B) :
    hermInner X (obsGramianOp Γ r X) = 0 ↔ ∀ Q ∈ depthSubspace Γ r, hermInner Q X = 0 := by
  induction r generalizing X with
  | zero =>
    rw [obsGramianOp, hermInner_realOrthProj_self_eq_zero_iff, realOrthProj_eq_zero_iff]
    rfl
  | succ r ih =>
    simp only [obsGramianOp, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      conjActLin, LinearMap.coe_mk, AddHom.coe_mk, hermInner_add_right, hermInner_sum_right]
    have h0 := obsGramianOp_posSemidef Γ r X
    have h1 (g : Gate B) : 0 ≤ hermInner X (conjAct g (obsGramianOp Γ r (conjAct gᴴ X))) := by
      rw [hermInner_symm, hermInner_conjAct_adj, hermInner_symm]
      exact obsGramianOp_posSemidef Γ r (conjAct gᴴ X)
    have h2 (g : Gate B) : 0 ≤ hermInner X (conjAct gᴴ (obsGramianOp Γ r (conjAct g X))) := by
      rw [hermInner_symm, hermInner_conjAct_adj, Matrix.conjTranspose_conjTranspose, hermInner_symm]
      exact obsGramianOp_posSemidef Γ r (conjAct g X)
    have hSum1 : 0 ≤ ∑ g ∈ Γ, hermInner X (conjAct g (obsGramianOp Γ r (conjAct gᴴ X))) :=
      Finset.sum_nonneg fun g _ => h1 g
    have hSum2 : 0 ≤ ∑ g ∈ Γ, hermInner X (conjAct gᴴ (obsGramianOp Γ r (conjAct g X))) :=
      Finset.sum_nonneg fun g _ => h2 g
    constructor
    · intro hZero Q hQ
      have hBase : hermInner X (obsGramianOp Γ r X) = 0 := by linarith
      have hS1 : ∑ g ∈ Γ, hermInner X (conjAct g (obsGramianOp Γ r (conjAct gᴴ X))) = 0 := by linarith
      have hS2 : ∑ g ∈ Γ, hermInner X (conjAct gᴴ (obsGramianOp Γ r (conjAct g X))) = 0 := by linarith
      have hOrthBase : ∀ Q' ∈ depthSubspace Γ r, hermInner Q' X = 0 := (ih X).mp hBase
      have hOrth1 : ∀ g ∈ Γ, ∀ Q' ∈ depthSubspace Γ r, hermInner (conjAct g Q') X = 0 := by
        intro g hg Q' hQ'
        have hTerm := (Finset.sum_eq_zero_iff_of_nonneg (fun g' _ => h1 g')).mp hS1 g hg
        rw [hermInner_symm, hermInner_conjAct_adj, hermInner_symm] at hTerm
        rw [hermInner_conjAct_adj]
        exact (ih (conjAct gᴴ X)).mp hTerm Q' hQ'
      have hOrth2 : ∀ g ∈ Γ, ∀ Q' ∈ depthSubspace Γ r, hermInner (conjAct gᴴ Q') X = 0 := by
        intro g hg Q' hQ'
        have hTerm := (Finset.sum_eq_zero_iff_of_nonneg (fun g' _ => h2 g')).mp hS2 g hg
        rw [hermInner_symm, hermInner_conjAct_adj, Matrix.conjTranspose_conjTranspose,
          hermInner_symm] at hTerm
        rw [hermInner_conjAct_adj, Matrix.conjTranspose_conjTranspose]
        exact (ih (conjAct g X)).mp hTerm Q' hQ'
      let K : Submodule ℝ (Gate B) :=
        { carrier := {A : Gate B | hermInner A X = 0}
          zero_mem' := hermInner_zero_left X
          add_mem' := fun {a b} ha hb => by
            change hermInner (a + b) X = 0
            rw [hermInner_add_left, ha, hb, add_zero]
          smul_mem' := fun c a ha => by
            change hermInner (c • a) X = 0
            rw [hermInner_smul_left, ha, mul_zero] }
      have hLe : depthSubspace Γ (r + 1) ≤ K := by
        refine sup_le (fun Q' hQ' => hOrthBase Q' hQ') (Finset.sup_le fun g hg => sup_le ?_ ?_)
        · rintro _ ⟨Q', hQ', rfl⟩; exact hOrth1 g hg Q' hQ'
        · rintro _ ⟨Q', hQ', rfl⟩; exact hOrth2 g hg Q' hQ'
      exact hLe hQ
    · intro hAll
      have hBase : hermInner X (obsGramianOp Γ r X) = 0 :=
        (ih X).mpr fun Q hQ => hAll Q (depthSubspace_mono_step Γ r hQ)
      have hS1 : ∑ g ∈ Γ, hermInner X (conjAct g (obsGramianOp Γ r (conjAct gᴴ X))) = 0 := by
        refine Finset.sum_eq_zero fun g hg => ?_
        rw [hermInner_symm, hermInner_conjAct_adj, hermInner_symm]
        refine (ih (conjAct gᴴ X)).mpr fun Q hQ => ?_
        rw [← hermInner_conjAct_adj]
        exact hAll (conjAct g Q) (conjAct_mem_depthSubspace_succ Γ r hg hQ).1
      have hS2 : ∑ g ∈ Γ, hermInner X (conjAct gᴴ (obsGramianOp Γ r (conjAct g X))) = 0 := by
        refine Finset.sum_eq_zero fun g hg => ?_
        rw [hermInner_symm, hermInner_conjAct_adj, Matrix.conjTranspose_conjTranspose, hermInner_symm]
        refine (ih (conjAct g X)).mpr fun Q hQ => ?_
        have hAdj : hermInner (conjAct gᴴ Q) X = hermInner Q (conjAct g X) := by
          rw [hermInner_conjAct_adj, Matrix.conjTranspose_conjTranspose]
        rw [← hAdj]
        exact hAll (conjAct gᴴ Q) (conjAct_mem_depthSubspace_succ Γ r hg hQ).2
      have _ := hUnit
      rw [hBase, hS1, hS2, add_zero, add_zero]

/-- Equatorial Pauli basis matrix `E_{μ,ν} = pauli3 μ ⊗ pauli3 ν`. -/
def eqPauli (u : Fin 3 × Fin 3) : PMat :=
  pauli3 u.1 ⊗ₖ pauli3 u.2

/-- **Codex's `9 × 9` Real Symmetric PSD Observability Gramian Matrix `M`:**
`M_{u, v} = ∑_b ⟨E_u ⊗ X_b, G_r(E_v ⊗ X_b)⟩` for any finite Hermitian kernel family `X_b`! -/
def obsGramianMatrix {B : Type} [Fintype B] [DecidableEq B] {ι : Type*} [Fintype ι]
    (Γ : Finset (Gate B)) (r : ℕ) (Xfam : ι → CMatrix (Bus B) (Bus B)) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  fun u v => ∑ b : ι, hermInner (eqPauli u ⊗ₖ Xfam b) (obsGramianOp Γ r (eqPauli v ⊗ₖ Xfam b))

/-- Exact real quadratic form of `obsGramianMatrix`:
`cᵀ M c = ∑_b ⟨(∑_u c_u E_u) ⊗ X_b, G_r((∑_u c_u E_u) ⊗ X_b)⟩`. -/
theorem obsGramianMatrix_quadForm {B : Type} [Fintype B] [DecidableEq B] {ι : Type*} [Fintype ι]
    (Γ : Finset (Gate B)) (r : ℕ) (Xfam : ι → CMatrix (Bus B) (Bus B))
    (c : Fin 3 × Fin 3 → ℝ) :
    let R : PMat := ∑ u : Fin 3 × Fin 3, (c u : ℂ) • eqPauli u
    c ⬝ᵥ (obsGramianMatrix Γ r Xfam).mulVec c =
      ∑ b : ι, hermInner (R ⊗ₖ Xfam b) (obsGramianOp Γ r (R ⊗ₖ Xfam b)) := by
  intro R
  have hTens (b : ι) : R ⊗ₖ Xfam b = ∑ u : Fin 3 × Fin 3, c u • (eqPauli u ⊗ₖ Xfam b) := by
    ext ⟨p1, q1⟩ ⟨p2, q2⟩
    simp only [R, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hLin (b : ι) :
      hermInner (R ⊗ₖ Xfam b) (obsGramianOp Γ r (R ⊗ₖ Xfam b)) =
        ∑ u : Fin 3 × Fin 3, ∑ v : Fin 3 × Fin 3,
          c u * (c v * hermInner (eqPauli u ⊗ₖ Xfam b) (obsGramianOp Γ r (eqPauli v ⊗ₖ Xfam b))) := by
    rw [hTens b, map_sum]
    have hSumL : ∀ Z : Gate B,
        hermInner (∑ u : Fin 3 × Fin 3, c u • (eqPauli u ⊗ₖ Xfam b)) Z =
          ∑ u : Fin 3 × Fin 3, c u * hermInner (eqPauli u ⊗ₖ Xfam b) Z := by
      intro Z
      rw [hermInner_symm, hermInner_sum_right]
      refine Finset.sum_congr rfl fun u _ => by rw [hermInner_smul_right, hermInner_symm]
    rw [hSumL]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hermInner_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by
      rw [map_smul, hermInner_smul_right]
  simp_rw [hLin]
  rw [Finset.sum_comm]
  trans ∑ u : Fin 3 × Fin 3, ∑ v : Fin 3 × Fin 3,
      ∑ b : ι, c u * (c v * hermInner (eqPauli u ⊗ₖ Xfam b) (obsGramianOp Γ r (eqPauli v ⊗ₖ Xfam b)))
  swap
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
  simp only [dotProduct, Matrix.mulVec, obsGramianMatrix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

theorem obsGramianMatrix_isSymm {B : Type} [Fintype B] [DecidableEq B] {ι : Type*} [Fintype ι]
    (Γ : Finset (Gate B)) (r : ℕ) (Xfam : ι → CMatrix (Bus B) (Bus B)) :
    (obsGramianMatrix Γ r Xfam).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, obsGramianMatrix]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hermInner_symm, obsGramianOp_selfAdj]

theorem obsGramianMatrix_quadForm_nonneg {B : Type} [Fintype B] [DecidableEq B]
    {ι : Type*} [Fintype ι]
    (Γ : Finset (Gate B)) (r : ℕ) (Xfam : ι → CMatrix (Bus B) (Bus B))
    (c : Fin 3 × Fin 3 → ℝ) :
    0 ≤ c ⬝ᵥ (obsGramianMatrix Γ r Xfam).mulVec c := by
  rw [obsGramianMatrix_quadForm]
  exact Finset.sum_nonneg fun b _ => obsGramianOp_posSemidef Γ r _

/-- Signed equatorial dual `L_Γ` relative to generator set `Γ` and kernel family `Xfam`. -/
def signedEquatorialDual {B : Type} [Fintype B] [DecidableEq B] {ι : Type*}
    (Γ : Finset (Gate B)) (Xfam : ι → CMatrix (Bus B) (Bus B)) : Set PMat :=
  { R : PMat | IsEquatorial R ∧ ∀ b : ι, ∀ Q ∈ signedOrbitSubspace Γ, hermInner Q (R ⊗ₖ Xfam b) = 0 }

/-- **Exact Kernel Characterization (`ker M = L_Γ` at Stabilization):**
For `r = Module.finrank ℝ (Gate B)` and any `R ∈ E` (`IsEquatorial R`) with equatorial Pauli
coordinates `c(μ,ν) = equatorialCoeff R μ ν`,
`cᵀ M c = 0 ↔ M c = 0 ↔ R ∈ signedEquatorialDual Γ Xfam`! -/
theorem mem_ker_obsGramianMatrix_iff {B : Type} [Fintype B] [DecidableEq B]
    {ι : Type*} [Fintype ι]
    (Γ : Finset (Gate B)) (hUnit : ∀ g ∈ Γ, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (Xfam : ι → CMatrix (Bus B) (Bus B)) (R : PMat) (hR : IsEquatorial R) :
    let c : Fin 3 × Fin 3 → ℝ := fun u => equatorialCoeff R u.1 u.2
    (c ⬝ᵥ (obsGramianMatrix Γ (Module.finrank ℝ (Gate B)) Xfam).mulVec c = 0) ↔
      R ∈ signedEquatorialDual Γ Xfam := by
  intro c
  have hRExp : ∑ u : Fin 3 × Fin 3, (c u : ℂ) • eqPauli u = R := by
    rw [Fintype.sum_prod_type]
    exact (equatorial_pauli_expansion R hR).symm
  rw [obsGramianMatrix_quadForm, hRExp]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ => obsGramianOp_posSemidef Γ _ _)]
  constructor
  · intro hZero
    refine ⟨hR, fun b Q hQ => ?_⟩
    rw [← depthSubspace_stabilizes Γ] at hQ
    exact (obsGramianOp_quad_eq_zero_iff Γ hUnit _ _).mp (hZero b (Finset.mem_univ b)) Q hQ
  · intro hMem b _
    refine (obsGramianOp_quad_eq_zero_iff Γ hUnit _ _).mpr fun Q hQ => ?_
    rw [depthSubspace_stabilizes Γ] at hQ
    exact hMem.2 b Q hQ

/-- Subgroup containment bridge: when `Γ ⊆ ctx.G` and each `Xfam b` is a Hermitian kernel probe,
`equatorialDual ctx ⊆ signedEquatorialDual Γ Xfam` (so `ctx.ω.matrix ∈ ker M`!). -/
theorem equatorialDual_subset_signedEquatorialDual {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {ι : Type*} (ctx : QuantumContext B) (Γ : Finset (Gate B)) (hΓ : ∀ g ∈ Γ, g ∈ ctx.G)
    (Xfam : ι → CMatrix (Bus B) (Bus B))
    (hXK : ∀ b, InQuantumShadowKernel ctx.ω.matrix ctx.T (Xfam b))
    (hXh : ∀ b, (Xfam b).IsHermitian)
    {R : PMat} (hR : R ∈ equatorialDual ctx) :
    R ∈ signedEquatorialDual Γ Xfam := by
  refine ⟨hR.1, fun b Q hQ => ?_⟩
  have hQh : Q.IsHermitian := signedOrbitSubspace_isHermitian Γ hQ
  have hBC : blockContract Q (Xfam b) ∈ orbitEffectSpan ctx :=
    signedOrbitSubspace_le_orbitSpan ctx Γ hΓ hQ (hXK b) (hXh b)
  have hTr0 : (R * blockContract Q (Xfam b)).trace = 0 := hR.2 _ hBC
  rw [trace_mul_blockContract] at hTr0
  unfold hermInner
  rw [hQh.eq, hTr0, Complex.zero_re]

/-! ## Section 5: Fixed-Size Invariant-Projector Characterization (`R ∈ ker M ⇔ ∃ P`) -/

/-- **Codex's Fixed-Size Invariant-Projector Predicate:**
A real-linear orthogonal projector `P : Gate B →ₗ[ℝ] Gate B` fixing every Hermitian native seed
and commuting with every signed letter conjugation `A_g` and `A_{gᴴ}` (`g ∈ Γ`). -/
def IsInvariantSeedProjector {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) (P : Gate B →ₗ[ℝ] Gate B) : Prop :=
  (∀ X Y : Gate B, hermInner (P X) Y = hermInner X (P Y)) ∧
  (∀ X : Gate B, P (P X) = P X) ∧
  (∀ O ∈ seedSubspace, P O = O) ∧
  (∀ g ∈ Γ, ∀ Q : Gate B, P (conjAct g Q) = conjAct g (P Q) ∧ P (conjAct gᴴ Q) = conjAct gᴴ (P Q))

/-- Every `IsInvariantSeedProjector Γ P` fixes ALL of `signedOrbitSubspace Γ` (`F_Γ`). -/
theorem invariantProjector_fixes_signedOrbit {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) (P : Gate B →ₗ[ℝ] Gate B) (hP : IsInvariantSeedProjector Γ P)
    {Q : Gate B} (hQ : Q ∈ signedOrbitSubspace Γ) :
    P Q = Q := by
  rw [← depthSubspace_stabilizes Γ] at hQ
  let Fix : Submodule ℝ (Gate B) :=
    { carrier := {A : Gate B | P A = A}
      zero_mem' := map_zero P
      add_mem' := fun {a b} ha hb => by
        change P (a + b) = a + b
        rw [map_add, ha, hb]
      smul_mem' := fun c a ha => by
        change P (c • a) = c • a
        rw [map_smul, ha] }
  have hDepth : ∀ r : ℕ, depthSubspace Γ r ≤ Fix := by
    intro r
    induction r with
    | zero => exact fun O hO => hP.2.2.1 O hO
    | succ r ih =>
      refine sup_le ih (Finset.sup_le fun g hg => sup_le ?_ ?_)
      · rintro _ ⟨Q', hQ', rfl⟩
        change P (conjAct g Q') = conjAct g Q'
        rw [(hP.2.2.2 g hg Q').1, ih hQ']
      · rintro _ ⟨Q', hQ', rfl⟩
        change P (conjAct gᴴ Q') = conjAct gᴴ Q'
        rw [(hP.2.2.2 g hg Q').2, ih hQ']
  exact hDepth _ hQ

/-- **Automatic Word-Product Commutation (`[P, A_T] = 0` and `[P, A_D] = 0`):**
If `P` commutes with `A_g` for every letter `l.toMatrix` of a word `letters`, then `P` commutes
with `conjAct (localCircuit letters)` (giving `[P, A_T] = 0` and `[P, A_D] = 0` automatically!). -/
theorem invariantProjector_comm_localCircuit {B : Type} [Fintype B] [DecidableEq B]
    (Γ : Finset (Gate B)) (P : Gate B →ₗ[ℝ] Gate B) (hP : IsInvariantSeedProjector Γ P)
    (letters : List (LocalLetter B)) (hMem : ∀ l ∈ letters, l.toMatrix ∈ Γ) (Q : Gate B) :
    P (conjAct (localCircuit letters) Q) = conjAct (localCircuit letters) (P Q) := by
  induction letters generalizing Q with
  | nil => simp [localCircuit, conjAct_one]
  | cons l rest ih =>
    have hl : l.toMatrix ∈ Γ := hMem l (List.mem_cons_self ..)
    have hRest : ∀ l' ∈ rest, l'.toMatrix ∈ Γ :=
      fun l' hl' => hMem l' (List.mem_cons_of_mem l hl')
    change P (conjAct (localCircuit rest * l.toMatrix) Q) =
      conjAct (localCircuit rest * l.toMatrix) (P Q)
    rw [conjAct_mul, conjAct_mul, (hP.2.2.2 l.toMatrix hl _).1, ih hRest Q]

/-- **Exact Invariant-Projector Characterization (`R ∈ ker M ↔ ∃ P`):**
For every `R ∈ E` (`IsEquatorial R`) and unitary finite generator set `Γ`, `R ∈ signedEquatorialDual Γ Xfam`
(= `ker M`) holds **IF AND ONLY IF** there exists a real orthogonal projector `P` on `Gate B`
fixing every Hermitian native seed, commuting with every signed `A_g` (`g ∈ Γ`), and killing every
`R ⊗ₖ Xfam b`! -/
theorem mem_signedEquatorialDual_iff_exists_invariantProjector {B : Type} [Fintype B] [DecidableEq B]
    {ι : Type*} (Γ : Finset (Gate B)) (hUnit : ∀ g ∈ Γ, gᴴ * g = 1 ∧ g * gᴴ = 1)
    (Xfam : ι → CMatrix (Bus B) (Bus B)) (R : PMat) (hR : IsEquatorial R) :
    R ∈ signedEquatorialDual Γ Xfam ↔
      ∃ P : Gate B →ₗ[ℝ] Gate B, IsInvariantSeedProjector Γ P ∧ ∀ b : ι, P (R ⊗ₖ Xfam b) = 0 := by
  constructor
  · intro hMem
    let P := realOrthProj (signedOrbitSubspace Γ)
    refine ⟨P, ⟨realOrthProj_selfAdj _, realOrthProj_idem _,
      fun O hO => realOrthProj_eq_self _ (seedSubspace_le_signedOrbitSubspace Γ hO),
      fun g hg Q => ?_⟩, fun b => (realOrthProj_eq_zero_iff _ _).mpr (hMem.2 b)⟩
    have hComm (u : Gate B) (hu1 : uᴴ * u = 1) (hu2 : u * uᴴ = 1)
        (hInv : ∀ A ∈ signedOrbitSubspace Γ, conjAct u A ∈ signedOrbitSubspace Γ)
        (hInvAdj : ∀ A ∈ signedOrbitSubspace Γ, conjAct uᴴ A ∈ signedOrbitSubspace Γ) :
        P (conjAct u Q) = conjAct u (P Q) := by
      have hSub : conjAct u Q = conjAct u (P Q) + conjAct u (Q - P Q) := by
        simp only [conjAct, Matrix.mul_sub, Matrix.sub_mul, add_sub_cancel]
      rw [hSub, map_add, realOrthProj_eq_self _ (hInv _ (realOrthProj_mem _ Q))]
      have hKill : P (conjAct u (Q - P Q)) = 0 := by
        refine (realOrthProj_eq_zero_iff _ _).mpr fun A hA => ?_
        rw [hermInner_symm, hermInner_conjAct_adj, hermInner_symm]
        have hSubA : hermInner (conjAct uᴴ A) (Q - P Q) = 0 := by
          have hSubQ : Q - P Q = Q + (-1 : ℝ) • P Q := by
            ext i j; simp [sub_eq_add_neg]
          rw [hSubQ, hermInner_add_right, hermInner_smul_right, ← realOrthProj_selfAdj,
            realOrthProj_eq_self _ (hInvAdj A hA)]
          ring
        exact hSubA
      have _ := hu1; have _ := hu2
      rw [hKill, add_zero]
    exact ⟨hComm g (hUnit g hg).1 (hUnit g hg).2
        (fun A hA => (conjAct_mem_signedOrbitSubspace Γ hg hA).1)
        (fun A hA => (conjAct_mem_signedOrbitSubspace Γ hg hA).2),
      hComm gᴴ (by simpa using (hUnit g hg).2) (by simpa using (hUnit g hg).1)
        (fun A hA => (conjAct_mem_signedOrbitSubspace Γ hg hA).2)
        (fun A hA => by simpa using (conjAct_mem_signedOrbitSubspace Γ hg hA).1)⟩
  · rintro ⟨P, hP, hKill⟩
    refine ⟨hR, fun b Q hQ => ?_⟩
    rw [← invariantProjector_fixes_signedOrbit Γ P hP hQ, hP.1, hKill b, hermInner_zero_right]

/-- **Direct Exclusion Return from Invariant-Projector Obstruction:**
If no `IsInvariantSeedProjector Γ P` kills `{R ⊗ X_b}` for any positive-definite `R ∈ E` with
`det C(R) ≠ 0`, then `False`! -/
theorem false_of_no_invariantProjector_faithful_invertible
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] {ι : Type*}
    (ctx : QuantumContext B) (hFaith : ctx.ω.matrix.PosDef) (h : EquatorialMatchingContext ctx)
    (Γ : Finset (Gate B)) (hΓ : ∀ g ∈ Γ, g ∈ ctx.G)
    (Xfam : ι → CMatrix (Bus B) (Bus B))
    (hXK : ∀ b, InQuantumShadowKernel ctx.ω.matrix ctx.T (Xfam b))
    (hXh : ∀ b, (Xfam b).IsHermitian)
    (hNoProj : ∀ (R : PMat), IsEquatorial R → R.PosDef → Matrix.det (equatorialCoeff R) ≠ 0 →
      ¬ ∃ P : Gate B →ₗ[ℝ] Gate B, IsInvariantSeedProjector Γ P ∧ ∀ b : ι, P (R ⊗ₖ Xfam b) = 0) :
    False := by
  have hOmEq : IsEquatorial ctx.ω.matrix := equatorial_of_ctx ctx h
  have hOmDet : Matrix.det (equatorialCoeff ctx.ω.matrix) ≠ 0 := det_equatorialCoeff_ne_zero_of_ctx ctx h
  have hOmDual : ctx.ω.matrix ∈ signedEquatorialDual Γ Xfam :=
    equatorialDual_subset_signedEquatorialDual ctx Γ hΓ Xfam hXK hXh (omega_mem_equatorialDual ctx h)
  have hUnit : ∀ g ∈ Γ, gᴴ * g = 1 ∧ g * gᴴ = 1 := fun g hg => ctx.hG_unit g (hΓ g hg)
  exact hNoProj ctx.ω.matrix hOmEq hFaith hOmDet
    ((mem_signedEquatorialDual_iff_exists_invariantProjector Γ hUnit Xfam ctx.ω.matrix hOmEq).mp hOmDual)

/-! ## Section 6: Exact Local PSD Norm-`≥ 1/2` Certificate (`V_A`, `V_B`, Sharp Threshold `1/2`) -/

/-- `2 × 2` real equatorial Pauli linear combination `M(v) = v₀ I + v₁ X + v₂ Y`. -/
def pauli3Comb (v : Fin 3 → ℝ) : QMat :=
  ∑ μ : Fin 3, (v μ : ℂ) • pauli3 μ

theorem pauli3Comb_isHermitian (v : Fin 3 → ℝ) : (pauli3Comb v).IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauli3Comb, Fin.sum_univ_three, pauli3, Matrix.conjTranspose_apply]

theorem pauli3Comb_ne_zero_iff (v : Fin 3 → ℝ) : pauli3Comb v ≠ 0 ↔ v ≠ 0 := by
  constructor
  · intro hNe hv0; apply hNe; simp [pauli3Comb, hv0]
  · intro hv0 h0
    apply hv0
    have h00 := congrFun (congrFun h0 0) 0
    have h01 := congrFun (congrFun h0 0) 1
    simp [pauli3Comb, Fin.sum_univ_three, pauli3] at h00 h01
    have hv0' : v 0 = 0 := h00
    have hv1' : v 1 = 0 := by
      have := congrArg Complex.re h01; simpa using this
    have hv2' : v 2 = 0 := by
      have := congrArg Complex.im h01; simpa using this
    funext μ; fin_cases μ <;> assumption

/-- **Exact `2 × 2` Equatorial PSD Criterion:**
`v₀ I + v₁ X + v₂ Y ⪰ 0` **IF AND ONLY IF** `0 ≤ v₀ ∧ v₁² + v₂² ≤ v₀²`! -/
theorem pauli3Comb_posSemidef_iff (v : Fin 3 → ℝ) :
    (pauli3Comb v).PosSemidef ↔ 0 ≤ v 0 ∧ v 1 ^ 2 + v 2 ^ 2 ≤ v 0 ^ 2 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hQuad (w : Qubit → ℂ) :
      star w ⬝ᵥ (pauli3Comb v).mulVec w =
        (((v 0 * (Complex.normSq (w 0) + Complex.normSq (w 1)) +
          2 * v 1 * ((w 0).re * (w 1).re + (w 0).im * (w 1).im) +
          2 * v 2 * ((w 0).re * (w 1).im - (w 0).im * (w 1).re)) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [dotProduct, Matrix.mulVec, pauli3Comb, Fin.sum_univ_two, Fin.sum_univ_three,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauli3, Pi.star_apply,
        Complex.normSq_apply, Complex.ofReal_re]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    · simp only [dotProduct, Matrix.mulVec, pauli3Comb, Fin.sum_univ_two, Fin.sum_univ_three,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauli3, Pi.star_apply,
        Complex.ofReal_im]
      simp [Complex.mul_re, Complex.mul_im]
      ring
  constructor
  · rintro ⟨_, hNN⟩
    have hv0 : 0 ≤ v 0 := by
      have h := hNN ![1, 0]
      rw [hQuad] at h
      have hRe := (RCLike.nonneg_iff.mp h).1
      simpa [Complex.normSq_apply] using hRe
    refine ⟨hv0, ?_⟩
    by_cases hv0_eq : v 0 = 0
    · by_contra hGt
      push_neg at hGt
      have hPos : 0 < v 1 ^ 2 + v 2 ^ 2 := by nlinarith
      let w : Qubit → ℂ := ![1, ⟨-v 1, -v 2⟩]
      have h := hNN w
      rw [hQuad] at h
      have hRe := (RCLike.nonneg_iff.mp h).1
      simp [w, Complex.normSq_apply, hv0_eq] at hRe
      nlinarith
    · have hv0_pos : 0 < v 0 := lt_of_le_of_ne hv0 (Ne.symm hv0_eq)
      let w : Qubit → ℂ := ![⟨v 0, 0⟩, ⟨-v 1, -v 2⟩]
      have h := hNN w
      rw [hQuad] at h
      have hRe := (RCLike.nonneg_iff.mp h).1
      simp [w, Complex.normSq_apply] at hRe
      nlinarith
  · rintro ⟨hv0, hDet⟩
    refine ⟨pauli3Comb_isHermitian v, fun w => ?_⟩
    rw [hQuad, RCLike.nonneg_iff]
    refine ⟨?_, by simp⟩
    simp only [Complex.normSq_apply]
    set a := (w 0).re
    set b := (w 0).im
    set c := (w 1).re
    set d := (w 1).im
    by_cases hv0_eq : v 0 = 0
    · have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      rw [hv0_eq, hv1, hv2]; ring_nf; exact le_rfl
    · have hv0_pos : 0 < v 0 := lt_of_le_of_ne hv0 (Ne.symm hv0_eq)
      have hMul : 0 ≤ v 0 * (v 0 * (a * a + b * b + (c * c + d * d)) +
          2 * v 1 * (a * c + b * d) + 2 * v 2 * (a * d - b * c)) := by
        have hId :
            v 0 * (v 0 * (a * a + b * b + (c * c + d * d)) +
              2 * v 1 * (a * c + b * d) + 2 * v 2 * (a * d - b * c)) =
            (v 0 * a + v 1 * c + v 2 * d) ^ 2 +
            (v 0 * b + v 1 * d - v 2 * c) ^ 2 +
            (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2) * (c ^ 2 + d ^ 2) := by ring
        rw [hId]
        have h1 : 0 ≤ (v 0 * a + v 1 * c + v 2 * d) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (v 0 * b + v 1 * d - v 2 * c) ^ 2 := sq_nonneg _
        have h3 : 0 ≤ (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2) * (c ^ 2 + d ^ 2) :=
          mul_nonneg (by linarith) (by nlinarith [sq_nonneg c, sq_nonneg d])
        linarith
      exact nonneg_of_mul_nonneg_right hMul hv0_pos

/-- **Codex's Exact Local PSD Norm-`≥ 1/2` Biconditional:**
For ANY real subspace `V : Submodule ℝ (Fin 3 → ℝ)` and orthogonal projection `p = proj_V(1,0,0)`
(characterized by `p ∈ V` and `∀ u ∈ V, u ⬝ᵥ (![1, 0, 0] - p) = 0`):
`V` contains a nonzero equatorial PSD vector (`v ≠ 0 ∧ 0 ≤ v 0 ∧ v 1² + v 2² ≤ v 0²`)
**IF AND ONLY IF** `1 / 2 ≤ ‖p‖²` (equivalently `1 / 2 ≤ p 0`)! -/
theorem exists_nonzero_local_psd_iff_proj_norm_ge_half
    (V : Submodule ℝ (Fin 3 → ℝ)) (p : Fin 3 → ℝ)
    (hpV : p ∈ V) (hpOrth : ∀ u ∈ V, u ⬝ᵥ (![1, 0, 0] - p) = 0) :
    (∃ v ∈ V, v ≠ 0 ∧ 0 ≤ v 0 ∧ v 1 ^ 2 + v 2 ^ 2 ≤ v 0 ^ 2) ↔
      (1 / 2 : ℝ) ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  have hpNormEq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = p 0 := by
    have h := hpOrth p hpV
    simp [dotProduct, Fin.sum_univ_three] at h
    linarith
  constructor
  · rintro ⟨v, hvV, hvNe, hv0, hDet⟩
    have hv0_pos : 0 < v 0 := by
      by_contra hLe
      have hv0_eq : v 0 = 0 := le_antisymm (le_of_not_gt hLe) hv0
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      apply hvNe; funext μ; fin_cases μ <;> assumption
    have hDot : v 0 = v 0 * p 0 + v 1 * p 1 + v 2 * p 2 := by
      have h := hpOrth v hvV
      simp [dotProduct, Fin.sum_univ_three] at h
      linarith
    have hCS : (v 0 * p 0 + v 1 * p 1 + v 2 * p 2) ^ 2 ≤
        (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
      have hLag :
          (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) -
            (v 0 * p 0 + v 1 * p 1 + v 2 * p 2) ^ 2 =
          (v 0 * p 1 - v 1 * p 0) ^ 2 + (v 0 * p 2 - v 2 * p 0) ^ 2 +
            (v 1 * p 2 - v 2 * p 1) ^ 2 := by ring
      nlinarith [sq_nonneg (v 0 * p 1 - v 1 * p 0), sq_nonneg (v 0 * p 2 - v 2 * p 0),
        sq_nonneg (v 1 * p 2 - v 2 * p 1)]
    have hNormV : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 2 * v 0 ^ 2 := by linarith
    have hPnonneg : 0 ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    have hIneq : v 0 ^ 2 ≤ 2 * v 0 ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
      rw [← hDot] at hCS
      nlinarith
    nlinarith [sq_pos_of_pos hv0_pos]
  · intro hGe
    have hp0_ge : (1 / 2 : ℝ) ≤ p 0 := by linarith
    refine ⟨p, hpV, ?_, by linarith, by nlinarith⟩
    intro hp0
    have h0 : p 0 = 0 := congrFun hp0 0
    linarith

private theorem kronecker_one_posSemidef_left (M : QMat) (hM : M.PosSemidef) :
    (M ⊗ₖ (1 : QMat)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hM.1.eq,
    Matrix.conjTranspose_one], fun x => ?_⟩
  have hSplit : star x ⬝ᵥ (M ⊗ₖ (1 : QMat)).mulVec x =
      (star (fun a => x (a, 0)) ⬝ᵥ M.mulVec (fun a => x (a, 0))) +
      (star (fun a => x (a, 1)) ⬝ᵥ M.mulVec (fun a => x (a, 1))) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Fin.sum_univ_two, Matrix.one_apply, Pi.star_apply]
    simp; ring
  rw [hSplit]
  exact add_nonneg (hM.2 _) (hM.2 _)

private theorem kronecker_one_posSemidef_right (M : QMat) (hM : M.PosSemidef) :
    ((1 : QMat) ⊗ₖ M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hM.1.eq,
    Matrix.conjTranspose_one], fun x => ?_⟩
  have hSplit : star x ⬝ᵥ ((1 : QMat) ⊗ₖ M).mulVec x =
      (star (fun b => x (0, b)) ⬝ᵥ M.mulVec (fun b => x (0, b))) +
      (star (fun b => x (1, b)) ⬝ᵥ M.mulVec (fun b => x (1, b))) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Fin.sum_univ_two, Matrix.one_apply, Pi.star_apply]
    simp
  rw [hSplit]
  exact add_nonneg (hM.2 _) (hM.2 _)

private theorem kronecker_one_ne_zero_left {M : QMat} (hM : M ≠ 0) :
    M ⊗ₖ (1 : QMat) ≠ 0 := by
  intro h0; apply hM; ext a b
  have := congrFun (congrFun h0 (a, 0)) (b, 0)
  simpa [Matrix.kroneckerMap_apply] using this

private theorem kronecker_one_ne_zero_right {M : QMat} (hM : M ≠ 0) :
    (1 : QMat) ⊗ₖ M ≠ 0 := by
  intro h0; apply hM; ext a b
  have := congrFun (congrFun h0 (0, a)) (0, b)
  simpa [Matrix.kroneckerMap_apply] using this

/-- Alice-local effect subspace `V_A = {v : (v · (I, X, Y)) ⊗ I ∈ S_H + E⊥}`. -/
def aliceLocalEffectSubspace {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {v : Fin 3 → ℝ | InOrbitPlusPerp ctx (pauli3Comb v ⊗ₖ (1 : QMat))}
  zero_mem' := by
    refine ⟨0, 0, Submodule.zero_mem _, ⟨Matrix.isHermitian_zero, fun _ _ => by simp⟩, ?_⟩
    simp [pauli3Comb]
  add_mem' := fun {v₁ v₂} ⟨M₁, N₁, hM₁, hN₁, hE₁⟩ ⟨M₂, N₂, hM₂, hN₂, hE₂⟩ => by
    refine ⟨M₁ + M₂, N₁ + N₂, Submodule.add_mem _ hM₁ hM₂,
      ⟨hN₁.1.add hN₂.1, fun R hR => by rw [Matrix.mul_add, Matrix.trace_add, hN₁.2 R hR, hN₂.2 R hR, add_zero]⟩, ?_⟩
    have hLin : pauli3Comb (v₁ + v₂) ⊗ₖ (1 : QMat) =
        pauli3Comb v₁ ⊗ₖ (1 : QMat) + pauli3Comb v₂ ⊗ₖ (1 : QMat) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [pauli3Comb, Matrix.kroneckerMap_apply, Fin.sum_univ_three]
      ring
    rw [hLin, hE₁, hE₂]; abel
  smul_mem' := fun r {v} ⟨M, N, hM, hN, hE⟩ => by
    refine ⟨r • M, (r : ℂ) • N, Submodule.smul_mem _ r hM,
      ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, hN.1.eq],
       fun R hR => by rw [Matrix.mul_smul, Matrix.trace_smul, hN.2 R hR, smul_zero]⟩, ?_⟩
    have hLin : pauli3Comb (r • v) ⊗ₖ (1 : QMat) = (r : ℂ) • (pauli3Comb v ⊗ₖ (1 : QMat)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [pauli3Comb, Matrix.kroneckerMap_apply, Fin.sum_univ_three]
      ring
    rw [hLin, hE, smul_add]; rfl

/-- Bob-local effect subspace `V_B = {v : I ⊗ (v · (I, X, Y)) ∈ S_H + E⊥}`. -/
def bobLocalEffectSubspace {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {v : Fin 3 → ℝ | InOrbitPlusPerp ctx ((1 : QMat) ⊗ₖ pauli3Comb v)}
  zero_mem' := by
    refine ⟨0, 0, Submodule.zero_mem _, ⟨Matrix.isHermitian_zero, fun _ _ => by simp⟩, ?_⟩
    simp [pauli3Comb]
  add_mem' := fun {v₁ v₂} ⟨M₁, N₁, hM₁, hN₁, hE₁⟩ ⟨M₂, N₂, hM₂, hN₂, hE₂⟩ => by
    refine ⟨M₁ + M₂, N₁ + N₂, Submodule.add_mem _ hM₁ hM₂,
      ⟨hN₁.1.add hN₂.1, fun R hR => by rw [Matrix.mul_add, Matrix.trace_add, hN₁.2 R hR, hN₂.2 R hR, add_zero]⟩, ?_⟩
    have hLin : (1 : QMat) ⊗ₖ pauli3Comb (v₁ + v₂) =
        (1 : QMat) ⊗ₖ pauli3Comb v₁ + (1 : QMat) ⊗ₖ pauli3Comb v₂ := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [pauli3Comb, Matrix.kroneckerMap_apply, Fin.sum_univ_three]
      ring
    rw [hLin, hE₁, hE₂]; abel
  smul_mem' := fun r {v} ⟨M, N, hM, hN, hE⟩ => by
    refine ⟨r • M, (r : ℂ) • N, Submodule.smul_mem _ r hM,
      ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, hN.1.eq],
       fun R hR => by rw [Matrix.mul_smul, Matrix.trace_smul, hN.2 R hR, smul_zero]⟩, ?_⟩
    have hLin : (1 : QMat) ⊗ₖ pauli3Comb (r • v) = (r : ℂ) • ((1 : QMat) ⊗ₖ pauli3Comb v) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [pauli3Comb, Matrix.kroneckerMap_apply, Fin.sum_univ_three]
      ring
    rw [hLin, hE, smul_add]; rfl

/-- **Direct Return from Alice-Local Projection Norm `‖proj_{V_A}(1, 0, 0)‖² ≥ 1/2`:** -/
theorem false_of_aliceLocal_proj_ge_half {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hFaith : ctx.ω.matrix.PosDef) (h : EquatorialMatchingContext ctx)
    (p : Fin 3 → ℝ) (hpV : p ∈ aliceLocalEffectSubspace ctx)
    (hpOrth : ∀ u ∈ aliceLocalEffectSubspace ctx, u ⬝ᵥ (![1, 0, 0] - p) = 0)
    (hGe : (1 / 2 : ℝ) ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) :
    False := by
  obtain ⟨v, hvV, hvNe, hv0, hDet⟩ :=
    (exists_nonzero_local_psd_iff_proj_norm_ge_half _ p hpV hpOrth).mpr hGe
  obtain ⟨M, N, hM, hN, hEq⟩ := hvV
  exact false_of_equatorial_orbit_cone_dichotomy ctx hFaith h
    (Or.inl ⟨pauli3Comb v ⊗ₖ (1 : QMat), M, N,
      kronecker_one_posSemidef_left _ ((pauli3Comb_posSemidef_iff v).mpr ⟨hv0, hDet⟩),
      kronecker_one_ne_zero_left ((pauli3Comb_ne_zero_iff v).mpr hvNe), hM, hN, hEq⟩)

/-- **Direct Return from Bob-Local Projection Norm `‖proj_{V_B}(1, 0, 0)‖² ≥ 1/2`:** -/
theorem false_of_bobLocal_proj_ge_half {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (hFaith : ctx.ω.matrix.PosDef) (h : EquatorialMatchingContext ctx)
    (p : Fin 3 → ℝ) (hpV : p ∈ bobLocalEffectSubspace ctx)
    (hpOrth : ∀ u ∈ bobLocalEffectSubspace ctx, u ⬝ᵥ (![1, 0, 0] - p) = 0)
    (hGe : (1 / 2 : ℝ) ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) :
    False := by
  obtain ⟨v, hvV, hvNe, hv0, hDet⟩ :=
    (exists_nonzero_local_psd_iff_proj_norm_ge_half _ p hpV hpOrth).mpr hGe
  obtain ⟨M, N, hM, hN, hEq⟩ := hvV
  exact false_of_equatorial_orbit_cone_dichotomy ctx hFaith h
    (Or.inl ⟨(1 : QMat) ⊗ₖ pauli3Comb v, M, N,
      kronecker_one_posSemidef_right _ ((pauli3Comb_posSemidef_iff v).mpr ⟨hv0, hDet⟩),
      kronecker_one_ne_zero_right ((pauli3Comb_ne_zero_iff v).mpr hvNe), hM, hN, hEq⟩)

/-! ## Section 7: Unified Master Observability-Gramian Consumer (`¬ GIE+`) -/

/-- **Unified Observability-Gramian & Invariant-Projector Consumer (`V2.V.ROWS.Q.3.EQ_EQ`):**
Dispatches all three fixed-size operator-algebraic exclusion pathways directly into the unchanged
headline negation `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`:
1. **Fixed-size Invariant-Projector exclusion** (`¬ ∃ P`, `IsInvariantSeedProjector Γ P` killing
   `{R ⊗ X_b}` for faithful invertible `R ∈ E`),
2. **Observability-Gramian kernel exclusion** (`¬ ∃ R ∈ ker M`, `R.PosDef ∧ det C(R) ≠ 0`),
3. **Sharp Local PSD projection-norm-`≥ 1/2` certificate** (`‖proj_{V_A}(1,0,0)‖² ≥ 1/2` or
   `‖proj_{V_B}(1,0,0)‖² ≥ 1/2`). -/
theorem quantum_strict_b2_r3_eq_eq_obs_gramian_not_gie
    (m : Model) {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] {ι : Type*} [Fintype ι]
    (ctx : QuantumContext B) (hFaith : ctx.ω.matrix.PosDef) (h : EquatorialMatchingContext ctx)
    (Γ : Finset (Gate B)) (hΓ : ∀ g ∈ Γ, g ∈ ctx.G)
    (Xfam : ι → CMatrix (Bus B) (Bus B))
    (hXK : ∀ b, InQuantumShadowKernel ctx.ω.matrix ctx.T (Xfam b))
    (hXh : ∀ b, (Xfam b).IsHermitian)
    (hObs :
      (∀ (R : PMat), IsEquatorial R → R.PosDef → Matrix.det (equatorialCoeff R) ≠ 0 →
        ¬ ∃ P : Gate B →ₗ[ℝ] Gate B, IsInvariantSeedProjector Γ P ∧ ∀ b : ι, P (R ⊗ₖ Xfam b) = 0) ∨
      (∀ (R : PMat), IsEquatorial R → R.PosDef → Matrix.det (equatorialCoeff R) ≠ 0 →
        (fun u : Fin 3 × Fin 3 => equatorialCoeff R u.1 u.2) ⬝ᵥ
          (obsGramianMatrix Γ (Module.finrank ℝ (Gate B)) Xfam).mulVec
            (fun u : Fin 3 × Fin 3 => equatorialCoeff R u.1 u.2) ≠ 0) ∨
      (∃ p : Fin 3 → ℝ, p ∈ aliceLocalEffectSubspace ctx ∧
        (∀ u ∈ aliceLocalEffectSubspace ctx, u ⬝ᵥ (![1, 0, 0] - p) = 0) ∧
        (1 / 2 : ℝ) ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) ∨
      (∃ p : Fin 3 → ℝ, p ∈ bobLocalEffectSubspace ctx ∧
        (∀ u ∈ bobLocalEffectSubspace ctx, u ⬝ᵥ (![1, 0, 0] - p) = 0) ∧
        (1 / 2 : ℝ) ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hObs with hNoProj | hNoKer | ⟨p, hpV, hpO, hGe⟩ | ⟨p, hpV, hpO, hGe⟩
  · exact (false_of_no_invariantProjector_faithful_invertible ctx hFaith h Γ hΓ Xfam hXK hXh hNoProj).elim
  · have hOmEq : IsEquatorial ctx.ω.matrix := equatorial_of_ctx ctx h
    have hOmDet : Matrix.det (equatorialCoeff ctx.ω.matrix) ≠ 0 := det_equatorialCoeff_ne_zero_of_ctx ctx h
    have hOmDual : ctx.ω.matrix ∈ signedEquatorialDual Γ Xfam :=
      equatorialDual_subset_signedEquatorialDual ctx Γ hΓ Xfam hXK hXh (omega_mem_equatorialDual ctx h)
    have hUnit : ∀ g ∈ Γ, gᴴ * g = 1 ∧ g * gᴴ = 1 := fun g hg => ctx.hG_unit g (hΓ g hg)
    exact (hNoKer ctx.ω.matrix hOmEq hFaith hOmDet
      ((mem_ker_obsGramianMatrix_iff Γ hUnit Xfam ctx.ω.matrix hOmEq).mpr hOmDual)).elim
  · exact (false_of_aliceLocal_proj_ge_half ctx hFaith h p hpV hpO hGe).elim
  · exact (false_of_bobLocal_proj_ge_half ctx hFaith h p hpV hpO hGe).elim

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqObsGramian
