import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1TwoSidedOrbit
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Common Joint-Orbit Reducing Projector `Q = proj_N`, Full Weighted Gram Edge Laws,
and Sign-Sector Shifted Choi Matrix `J_s` Decomposability Return for `R1.1C` & `R1.1B`

Mechanizes the uniform arbitrary-finite-nonempty-bus (`{B : Type}`) algebraic engine of
`ROUTE-B2-R1-JOINT-ORBIT-REDUCING-PT-SHIFT` (shared across `V2.V.ROWS.Q.1C` and
`V2.V.ROWS.Q.1B` — ZERO `ω`-invertibility assumptions, covering mixed–mixed `1C` and BOTH
one-pure `1B` orientations):

1. **Common Joint-Orbit Reducing Projector `Q = proj_N` (`IsHSOrthProj`, `exists_hsOrthProj_of_submodule`,
   `IsJointOrbitNormalizer`, `JointOrbitNormalizerSubgroup`):**
   - Constructs the exact Hilbert–Schmidt orthogonal projection `Q = proj_N` onto any finite-dimensional
     submodule `N ≤ Gate B` via the Frobenius inner-product equivalence `Gate B ≃ₗ[ℂ] EuclideanSpace`.
   - Proves `IsJointOrbitNormalizer Q W ↔ W unitary ∧ Commute Q (adConj W)` is multiplicative and
     adjoint-closed, and characterizes `[Q, Ad_W] = 0` equivalently by `Ad_W(N) ≤ N ∧ Ad_{Wᴴ}(N) ≤ N`.
   - **Forward applicability (`exists_common_reducing_projector_of_ctx_subset`):** Unconditionally from
     `ctx.hG_mul`, `ctx.hG_adj`, `ctx.hAnn`, constructs `Q = proj_N` for the joint signed orbit of the
     actual terminal & temporal local letters and `D`, proving `Q|_U = I`, `Q|_{V_obs} = 0`, and
     `IsJointOrbitNormalizer Q` on every letter, `D`, and `ctx.T`.
   - **Exact converse (`common_reducing_projector_certifies_all_signed_words`):** Conversely, ANY
     common HS orthogonal projector `Q` with `Q(ω ⊗ X) = ω ⊗ X` (`X ∈ ker`), `Q(M ⊗ 1) = Q(1 ⊗ E_{jj}) = 0`,
     and `IsJointOrbitNormalizer Q` on a generator set `S` certifies BOTH matter and population readouts
     for EVERY signed word `W ∈ ⟨S⟩` (closing the one-insertion loophole of Section 3).

2. **Full Weighted Kraus Gram Edge-Proportionality & Mixed-Word Matter-Block Laws:**
   - Upgrades Module #111 Section 3's scalar non-edge laws (`H k l = 0`) to ALL off-diagonal pairs
     `k ≠ l` (including the common `H`-coefficient on edges `H l k`!) in both forward and adjoint
     directions for every Site-A and Site-B generator in `JointOrbitNormalizerSubgroup ctx Q`, plus
     full matter-block proportionality for arbitrary-depth words `W ∈ JointOrbitNormalizerSubgroup ctx Q`.

3. **Sign-Sector Shifted Choi Matrix `J_s`, Block Positivity, Decomposability & CQ PSD Certificate:**
   - Defines `signSectorShiftedChoi ctx H f s` (`J_s = ∑_{i: f_i = s} E_{ii} ⊗ (C_i^{Γ_B} + (11/1000) I_4)
     + H_s^T ⊗ Y^{Γ_B}`) and input partial transpose `inputPartialTranspose` (`S^{T_in}`).
   - Proves exact Hermitian symmetry, exact quadratic-form identity
     `⟨x̄ ⊗ v, J_s (x̄ ⊗ v)⟩ = ⟨x, shiftedMarginPencilSector ctx H f s v x⟩` (for every unit `v`),
     exact equivalence `IsBlockPositive J_s ↔ ∀ v unit, (shiftedMarginPencilSector ctx H f s v).PosSemidef`,
     decomposability implication `IsDecomposable J_s → IsBlockPositive J_s`, and exact PSD of
     classical-quantum / separable-channel Choi decompositions `∑_α E_α^T ⊗ σ_α^{Γ_B} + (11/1000) I ⪰ 0`.

4. **Unified All-Bus & Model-Level Master Returns (`quantum_strict_b2_r1_all_bus_not_gie_of_jointOrbit_or_choi`,
   `quantum_strict_b2_r1_model_not_gie_of_jointOrbit_or_choi`):**
   - Directly discharges `quantum_strict_b2_r1_all_bus_not_gie_of_shifted_sign_sector_or_twoSided_sep`
     (Module #111 L855) to `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
     at the literal `11/1000` margin with ZERO `ω`-invertibility assumption.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1JointOrbitPTShift

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1MixedSignGram
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR2IGGIComparisonCone
open HeadlineShadowGQuantumB2NativeR2IGGIMarginPencil
open HeadlineShadowGQuantumB2R3EqEqFibreElim
open HeadlineShadowGQuantumB2NativeR1TwoSidedOrbit

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev LocalMat (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: Hilbert–Schmidt Orthogonal Projection `Q = proj_N` & Joint-Orbit Normalizer Subgroup -/

/-- Exact Hilbert–Schmidt inner product `⟨A, C⟩_HS = Tr(Aᴴ * C)` on `Gate B`. -/
def hsInner (A C : Gate B) : ℂ :=
  (Aᴴ * C).trace

omit [DecidableEq B] [Nonempty B] in
theorem hsInner_zero_right (A : Gate B) : hsInner A 0 = 0 := by
  simp [hsInner]

omit [DecidableEq B] [Nonempty B] in
theorem hsInner_zero_left (C : Gate B) : hsInner 0 C = 0 := by
  simp [hsInner]

omit [DecidableEq B] [Nonempty B] in
theorem hsInner_add_right (A C₁ C₂ : Gate B) :
    hsInner A (C₁ + C₂) = hsInner A C₁ + hsInner A C₂ := by
  simp [hsInner, Matrix.mul_add, Matrix.trace_add]

omit [DecidableEq B] [Nonempty B] in
theorem hsInner_add_left (A₁ A₂ C : Gate B) :
    hsInner (A₁ + A₂) C = hsInner A₁ C + hsInner A₂ C := by
  simp [hsInner, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

omit [DecidableEq B] [Nonempty B] in
theorem hsInner_smul_right (c : ℂ) (A C : Gate B) :
    hsInner A (c • C) = c * hsInner A C := by
  simp [hsInner, Matrix.trace_smul]

omit [DecidableEq B] [Nonempty B] in
theorem hsInner_smul_left (c : ℂ) (A C : Gate B) :
    hsInner (c • A) C = star c * hsInner A C := by
  simp [hsInner, Matrix.conjTranspose_smul, Matrix.trace_smul]

omit [DecidableEq B] [Nonempty B] in
theorem hsInner_conj_symm (A C : Gate B) :
    star (hsInner A C) = hsInner C A := by
  simp only [hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [DecidableEq B] [Nonempty B] in
theorem hsInner_self_eq_zero_iff (A : Gate B) :
    hsInner A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hRe : ∑ i : Whole (Label B), ∑ j : Whole (Label B), Complex.normSq (A j i) = 0 := by
      have h0 := congrArg Complex.re h
      simp only [hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.re_sum, Complex.zero_re] at h0
      have hTerm : ∀ i j : Whole (Label B),
          ((starRingEnd ℂ) (A j i) * A j i).re = Complex.normSq (A j i) := fun i j => by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      simpa [hTerm] using h0
    ext j i
    have hOuter : ∑ j' : Whole (Label B), Complex.normSq (A j' i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
        Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg _).mp hRe i (Finset.mem_univ i)
    have hInner : Complex.normSq (A j i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => Complex.normSq_nonneg _).mp hOuter j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hInner
  · rintro rfl; exact hsInner_zero_right 0

omit [DecidableEq B] [Nonempty B] in
theorem hsInner_adConj_adj (W A C : Gate B) :
    hsInner A (adConj W C) = hsInner (adConj Wᴴ A) C := by
  simp only [hsInner, adConj_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Wᴴ]
  simp only [Matrix.mul_assoc]

omit [Nonempty B] in
theorem hsInner_adConj_unitary (W : Gate B) (hW : Wᴴ * W = 1) (A C : Gate B) :
    hsInner (adConj W A) (adConj W C) = hsInner A C := by
  rw [hsInner_adConj_adj]
  have hInv : adConj Wᴴ (adConj W A) = A := by
    simp only [adConj_apply, Matrix.conjTranspose_conjTranspose]
    calc
      Wᴴ * (W * A * Wᴴ) * W = (Wᴴ * W) * A * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hW, Matrix.one_mul, Matrix.mul_one]
  rw [hInv]

/-- A `ℂ`-linear endomorphism `Q` of `Gate B` is a Hilbert–Schmidt orthogonal projection:
idempotent (`Q * Q = Q`) and self-adjoint under `hsInner`. -/
def IsHSOrthProj (Q : Module.End ℂ (Gate B)) : Prop :=
  Q * Q = Q ∧ ∀ A C : Gate B, hsInner A (Q C) = hsInner (Q A) C

omit [DecidableEq B] [Nonempty B] in
private def gateToEuc :
    Gate B ≃ₗ[ℂ] EuclideanSpace ℂ (Whole (Label B) × Whole (Label B)) where
  toFun A := WithLp.equiv 2 (Whole (Label B) × Whole (Label B) → ℂ) |>.symm (fun ij => A ij.1 ij.2)
  map_add' A C := by ext ⟨i, j⟩; rfl
  map_smul' c A := by ext ⟨i, j⟩; rfl
  invFun v := fun i j => (WithLp.equiv 2 _ v) (i, j)
  left_inv A := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl

omit [DecidableEq B] [Nonempty B] in
private lemma gateToEuc_inner (A C : Gate B) :
    inner ℂ (gateToEuc A) (gateToEuc C) = hsInner A C := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  change ∑ i : Whole (Label B), ∑ j : Whole (Label B), C i j * star (A i j) =
    ∑ j : Whole (Label B), ∑ i : Whole (Label B), star (A i j) * C i j
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [DecidableEq B] [Nonempty B] in
/-- **Unconditional Existence of Exact Hilbert–Schmidt Orthogonal Projection `Q = proj_N`:**
For EVERY complex subspace `N ≤ Gate B` over arbitrary finite nonempty bus `B`, there exists a
unique Hilbert–Schmidt orthogonal projection `Q` with `IsHSOrthProj Q`, range `N`, identity on `N`,
and kernel `N⊥` (`∀ O, (∀ A ∈ N, hsInner O A = 0) ↔ Q O = 0`). -/
theorem exists_hsOrthProj_of_submodule (N : Submodule ℂ (Gate B)) :
    ∃ Q : Module.End ℂ (Gate B),
      IsHSOrthProj Q ∧
      (∀ A : Gate B, Q A ∈ N) ∧
      (∀ A ∈ N, Q A = A) ∧
      (∀ O : Gate B, (∀ A ∈ N, hsInner O A = 0) ↔ Q O = 0) := by
  let E := EuclideanSpace ℂ (Whole (Label B) × Whole (Label B))
  let N_euc : Submodule ℂ E := N.map (gateToEuc (B := B)).toLinearMap
  haveI : N_euc.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace N_euc
  let P_euc : E →ₗ[ℂ] E := N_euc.subtype.comp (N_euc.orthogonalProjection : E →ₗ[ℂ] N_euc)
  let Q : Module.End ℂ (Gate B) :=
    (gateToEuc (B := B)).symm.toLinearMap.comp (P_euc.comp (gateToEuc (B := B)).toLinearMap)
  have hQ_apply (A : Gate B) :
      gateToEuc (Q A) = (N_euc.orthogonalProjection (gateToEuc A) : E) := by
    change gateToEuc ((gateToEuc (B := B)).symm (P_euc (gateToEuc A))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hQ_mem (A : Gate B) : Q A ∈ N := by
    have hMem : gateToEuc (Q A) ∈ N_euc := by
      rw [hQ_apply]
      exact (N_euc.orthogonalProjection (gateToEuc A)).2
    rcases hMem with ⟨A₀, hA₀, hEq⟩
    have hEq' : A₀ = Q A := gateToEuc.injective hEq
    rwa [← hEq']
  have hQ_fix (A : Gate B) (hA : A ∈ N) : Q A = A := by
    apply gateToEuc.injective
    rw [hQ_apply]
    have hMem : gateToEuc A ∈ N_euc := ⟨A, hA, rfl⟩
    exact congrArg Subtype.val (Submodule.orthogonalProjection_mem_subspace_eq_self ⟨gateToEuc A, hMem⟩)
  have hQ_idem : Q * Q = Q := by
    ext A i j
    change Q (Q A) i j = Q A i j
    rw [hQ_fix (Q A) (hQ_mem A)]
  have hQ_sa : ∀ A C : Gate B, hsInner A (Q C) = hsInner (Q A) C := by
    intro A C
    rw [← gateToEuc_inner, ← gateToEuc_inner, hQ_apply, hQ_apply]
    exact Submodule.inner_starProjection_left_eq_right N_euc (gateToEuc A) (gateToEuc C) |>.symm
  refine ⟨Q, ⟨hQ_idem, hQ_sa⟩, hQ_mem, hQ_fix, ?_⟩
  intro O
  constructor
  · intro hOrth
    have hSelf : hsInner (Q O) (Q O) = 0 := by
      rw [← hQ_sa O (Q O), hQ_fix (Q O) (hQ_mem O)]
      exact hOrth (Q O) (hQ_mem O)
    exact (hsInner_self_eq_zero_iff (Q O)).mp hSelf
  · intro hQ0 A hA
    rw [← hQ_fix A hA, hQ_sa, hQ0, hsInner_zero_left]

omit [Nonempty B] in
/-- **Exact Unitary Commutator Characterization (`[Q, Ad_W] = 0 ↔ W preserves N & Nᴴ`):**
For any HS orthogonal projection `Q` and unitary `W`, `Commute Q (adConj W)` holds iff `adConj W`
and `adConj Wᴴ` both leave the fixed subspace `{A | Q A = A}` invariant! -/
theorem isHSOrthProj_commute_adConj_iff (Q : Module.End ℂ (Gate B)) (hQ : IsHSOrthProj Q)
    (W : Gate B) (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) :
    Commute Q (adConj W) ↔
      (∀ A : Gate B, Q A = A → Q (adConj W A) = adConj W A) ∧
      (∀ A : Gate B, Q A = A → Q (adConj Wᴴ A) = adConj Wᴴ A) := by
  have hAdjInv : adConj W * adConj Wᴴ = 1 ∧ adConj Wᴴ * adConj W = 1 := by
    constructor
    · rw [← adConj_mul, hW.2, adConj_one]
    · rw [← adConj_mul, hW.1, adConj_one]
  constructor
  · intro hComm
    have hCommEq : Q * adConj W = adConj W * Q := hComm.eq
    have hCommAdj : Q * adConj Wᴴ = adConj Wᴴ * Q := by
      calc
        Q * adConj Wᴴ = 1 * (Q * adConj Wᴴ) := by rw [one_mul]
        _ = (adConj Wᴴ * adConj W) * (Q * adConj Wᴴ) := by rw [hAdjInv.2]
        _ = adConj Wᴴ * ((adConj W * Q) * adConj Wᴴ) := by simp only [mul_assoc]
        _ = adConj Wᴴ * ((Q * adConj W) * adConj Wᴴ) := by rw [← hCommEq]
        _ = adConj Wᴴ * (Q * (adConj W * adConj Wᴴ)) := by simp only [mul_assoc]
        _ = adConj Wᴴ * Q := by rw [hAdjInv.1, mul_one]
    refine ⟨fun A hA => ?_, fun A hA => ?_⟩
    · have h := congrFun (congrArg DFunLike.coe hCommEq) A
      change Q (adConj W A) = adConj W (Q A) at h
      rwa [hA] at h
    · have h := congrFun (congrArg DFunLike.coe hCommAdj) A
      change Q (adConj Wᴴ A) = adConj Wᴴ (Q A) at h
      rwa [hA] at h
  · rintro ⟨hFwd, hBwd⟩
    apply LinearMap.ext
    intro X
    change Q (adConj W X) = adConj W (Q X)
    have hIdem (Z : Gate B) : Q (Q Z) = Q Z := congrFun (congrArg DFunLike.coe hQ.1) Z
    have hDecomp : X = Q X + (X - Q X) := by abel
    have hPart1 : Q (adConj W (Q X)) = adConj W (Q X) := hFwd (Q X) (hIdem X)
    have hPart2 : Q (adConj W (X - Q X)) = 0 := by
      apply (hsInner_self_eq_zero_iff _).mp
      let Y := X - Q X
      have hQY : Q Y = 0 := by simp [Y, map_sub, hIdem X]
      have hOrtho : ∀ Z : Gate B, hsInner Z (Q (adConj W Y)) = 0 := by
        intro Z
        rw [hQ.2 Z (adConj W Y), hsInner_adConj_adj W (Q Z) Y, ← hBwd (Q Z) (hIdem Z),
          ← hQ.2 (adConj Wᴴ (Q Z)) Y, hQY, hsInner_zero_right]
      exact hOrtho (Q (adConj W Y))
    calc
      Q (adConj W X) = Q (adConj W (Q X + (X - Q X))) := by rw [← hDecomp]
      _ = Q (adConj W (Q X)) + Q (adConj W (X - Q X)) := by rw [map_add, map_add]
      _ = adConj W (Q X) := by rw [hPart1, hPart2, add_zero]

/-- **The Joint-Orbit Normalizer Predicate `P_Q(W) ⇔ W unitary ∧ [Q, Ad_W] = 0`:** -/
def IsJointOrbitNormalizer (Q : Module.End ℂ (Gate B)) (W : Gate B) : Prop :=
  (Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧ Commute Q (adConj W)

omit [Nonempty B] in
theorem isJointOrbitNormalizer_one (Q : Module.End ℂ (Gate B)) :
    IsJointOrbitNormalizer Q (1 : Gate B) := by
  refine ⟨⟨by simp, by simp⟩, ?_⟩
  rw [adConj_one]
  exact Commute.one_right Q

omit [Nonempty B] in
theorem isJointOrbitNormalizer_mul {Q : Module.End ℂ (Gate B)} {W₁ W₂ : Gate B}
    (h₁ : IsJointOrbitNormalizer Q W₁) (h₂ : IsJointOrbitNormalizer Q W₂) :
    IsJointOrbitNormalizer Q (W₁ * W₂) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W₁ᴴ, h₁.1.1,
      Matrix.one_mul, h₂.1.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W₂, h₂.1.2,
      Matrix.one_mul, h₁.1.2]
  · rw [adConj_mul]
    exact h₁.2.mul_right h₂.2

omit [Nonempty B] in
theorem isJointOrbitNormalizer_adj {Q : Module.End ℂ (Gate B)} {W : Gate B}
    (hW : IsJointOrbitNormalizer Q W) :
    IsJointOrbitNormalizer Q Wᴴ := by
  refine ⟨⟨by simpa using hW.1.2, by simpa using hW.1.1⟩, ?_⟩
  have hAdjInv : adConj W * adConj Wᴴ = 1 ∧ adConj Wᴴ * adConj W = 1 :=
    ⟨by rw [← adConj_mul, hW.1.2, adConj_one], by rw [← adConj_mul, hW.1.1, adConj_one]⟩
  change Q * adConj Wᴴ = adConj Wᴴ * Q
  calc
    Q * adConj Wᴴ = (adConj Wᴴ * adConj W) * (Q * adConj Wᴴ) := by rw [hAdjInv.2, one_mul]
    _ = adConj Wᴴ * ((adConj W * Q) * adConj Wᴴ) := by simp only [mul_assoc]
    _ = adConj Wᴴ * ((Q * adConj W) * adConj Wᴴ) := by rw [← hW.2.eq]
    _ = adConj Wᴴ * (Q * (adConj W * adConj Wᴴ)) := by simp only [mul_assoc]
    _ = adConj Wᴴ * Q := by rw [hAdjInv.1, mul_one]

/-- Subgroup `⟨S⟩` generated by any set `S : Set (Gate B)` under `1`, `*`, and `ᴴ`. -/
inductive SignedWordSubgroup (S : Set (Gate B)) : Gate B → Prop where
  | one : SignedWordSubgroup S 1
  | gen {W : Gate B} : W ∈ S → SignedWordSubgroup S W
  | mul {W₁ W₂ : Gate B} : SignedWordSubgroup S W₁ → SignedWordSubgroup S W₂ →
      SignedWordSubgroup S (W₁ * W₂)
  | adj {W : Gate B} : SignedWordSubgroup S W → SignedWordSubgroup S Wᴴ

theorem signedWordSubgroup_subset_G (ctx : QuantumContext B) {S : Set (Gate B)}
    (hS : ∀ W ∈ S, W ∈ ctx.G) {W : Gate B} (hW : SignedWordSubgroup S W) :
    W ∈ ctx.G := by
  induction hW with
  | one => exact ctx.hG_one
  | gen h => exact hS _ h
  | mul _ _ ih₁ ih₂ => exact ctx.hG_mul _ ih₁ _ ih₂
  | adj _ ih => exact ctx.hG_adj _ ih

omit [Nonempty B] in
theorem signedWordSubgroup_normalizer {Q : Module.End ℂ (Gate B)} {S : Set (Gate B)}
    (hS : ∀ W ∈ S, IsJointOrbitNormalizer Q W) {W : Gate B} (hW : SignedWordSubgroup S W) :
    IsJointOrbitNormalizer Q W := by
  induction hW with
  | one => exact isJointOrbitNormalizer_one Q
  | gen h => exact hS _ h
  | mul _ _ ih₁ ih₂ => exact isJointOrbitNormalizer_mul ih₁ ih₂
  | adj _ ih => exact isJointOrbitNormalizer_adj ih

/-- The joint signed-orbit input subspace
`N = span_ℂ { Ad_W(ω ⊗ X) : W ∈ ⟨S⟩, X ∈ ker_strict }`. -/
def jointOrbitInputSpan (ctx : QuantumContext B) (S : Set (Gate B)) : Submodule ℂ (Gate B) :=
  Submodule.span ℂ
    { A : Gate B | ∃ W : Gate B, SignedWordSubgroup S W ∧
        ∃ X : BusMat B, InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
          A = adConj W (ctx.ω.matrix ⊗ₖ X) }

theorem jointOrbitInputSpan_conj_closed (ctx : QuantumContext B) (S : Set (Gate B))
    {W : Gate B} (hW : SignedWordSubgroup S W) {A : Gate B}
    (hA : A ∈ jointOrbitInputSpan ctx S) :
    adConj W A ∈ jointOrbitInputSpan ctx S := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨W₀, hW₀, X, hX, rfl⟩
    apply Submodule.subset_span
    refine ⟨W * W₀, SignedWordSubgroup.mul hW hW₀, X, hX, ?_⟩
    rw [adConj_mul]; rfl
  · simp
  · intro x y _ _ ihx ihy; rw [map_add]; exact Submodule.add_mem _ ihx ihy
  · intro c x _ ihx; rw [map_smul]; exact Submodule.smul_mem _ c ihx

omit [Nonempty B] in
private lemma trace_matter_kron_one_adj_mul (M : Matter) (Y : Gate B) :
    ((M ⊗ₖ (1 : BusMat B))ᴴ * Y).trace = (Mᴴ * partialTraceRight Y).trace := by
  have hAdj : (M ⊗ₖ (1 : BusMat B))ᴴ = Mᴴ ⊗ₖ (1 : BusMat B) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [hAdj]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, partialTraceRight]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hInner : ∀ r : Label B,
      ∑ x : Whole (Label B), (Mᴴ p x.1 * if r = x.2 then (1 : ℂ) else 0) * Y x (p, r) =
        ∑ q : Path, Mᴴ p q * Y (q, r) (p, r) := by
    intro r
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hsr; simp [Ne.symm hsr]
    · intro h; exact (h (Finset.mem_univ r)).elim
  simp_rw [hInner, Finset.mul_sum]
  exact Finset.sum_comm

omit [Nonempty B] in
private lemma trace_pop_single_adj_mul (j : Label B) (W : Gate B) (ω : Matter) (X : BusMat B) :
    (((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ))ᴴ * adConj W (ω ⊗ₖ X)).trace =
      (compressedEffect ω W j * X).trace := by
  have hSelfAdj : ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ))ᴴ =
      (1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ) := by
    ext ⟨p1, m1⟩ ⟨p2, m2⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.single_apply, star_mul']
    by_cases hp : p2 = p1 <;> by_cases hm1 : m2 = j <;> by_cases hm2 : m1 = j <;>
      simp_all [eq_comm]
  rw [hSelfAdj, adConj_apply, trace_single_right_mul, ← compressedEffect_trace_eq_diag_sum]

/-- **Forward Applicability Theorem (`exists_common_reducing_projector_of_ctx_subset`):**
Unconditionally from `ctx.hG_mul`, `ctx.hG_adj`, `ctx.hAnn`, for ANY generator set `S ⊆ ctx.G`
containing `ctx.T` and `D`, the orthogonal projector `Q = proj_N` onto `N = jointOrbitInputSpan ctx S`
satisfies:
1. `IsHSOrthProj Q`,
2. `Q|_U = I` (`∀ A ∈ twoSidedInputSpan ctx, Q A = A`),
3. `Q|_{V_obs} = 0` (`∀ O ∈ twoSidedObsSpan ctx, Q O = 0`),
4. `Q` annihilates EVERY matter seed `M ⊗ₖ 1` and population seed `1 ⊗ₖ E_{jj}` (and their `⟨S⟩`-pullbacks),
5. `IsJointOrbitNormalizer Q W` (`W unitary ∧ [Q, Ad_W] = 0`) for EVERY `W ∈ ⟨S⟩`! -/
theorem exists_common_reducing_projector_of_ctx_subset (ctx : QuantumContext B)
    (S : Set (Gate B)) (hS : ∀ W ∈ S, W ∈ ctx.G)
    (hT : ctx.T ∈ S) (hD : sharedTemporalOp ctx.LA ctx.LB ∈ S) :
    ∃ Q : Module.End ℂ (Gate B),
      IsHSOrthProj Q ∧
      (∀ X : BusMat B, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
        Q (ctx.ω.matrix ⊗ₖ X) = ctx.ω.matrix ⊗ₖ X) ∧
      (∀ A ∈ twoSidedInputSpan ctx, Q A = A) ∧
      (∀ O ∈ twoSidedObsSpan ctx, Q O = 0) ∧
      (∀ M : Matter, Q (M ⊗ₖ (1 : BusMat B)) = 0) ∧
      (∀ j : Label B, Q ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) = 0) ∧
      (∀ W : Gate B, SignedWordSubgroup S W → IsJointOrbitNormalizer Q W) := by
  let N := jointOrbitInputSpan ctx S
  obtain ⟨Q, hQ, hQ_mem, hQ_fix, hQ_orth⟩ := exists_hsOrthProj_of_submodule N
  have hTD_sub : ∀ {W : Gate B}, TDSubgroup ctx W → SignedWordSubgroup S W := by
    intro W hW
    induction hW with
    | one => exact SignedWordSubgroup.one
    | terminal => exact SignedWordSubgroup.gen hT
    | temporal => exact SignedWordSubgroup.gen hD
    | mul _ _ ih₁ ih₂ => exact SignedWordSubgroup.mul ih₁ ih₂
    | adj _ ih => exact SignedWordSubgroup.adj ih
  have hBaseFix : ∀ X : BusMat B, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      Q (ctx.ω.matrix ⊗ₖ X) = ctx.ω.matrix ⊗ₖ X := by
    intro X hX
    apply hQ_fix
    apply Submodule.subset_span
    exact ⟨1, SignedWordSubgroup.one, X, hX, by simp [adConj_apply]⟩
  have hUFix : ∀ A ∈ twoSidedInputSpan ctx, Q A = A := by
    intro A hA
    apply hQ_fix
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨W, hW, X, hX, rfl⟩
      apply Submodule.subset_span
      exact ⟨W, hTD_sub hW, X, hX, rfl⟩
    · exact Submodule.zero_mem N
    · intro x y _ _ ihx ihy; exact Submodule.add_mem N ihx ihy
    · intro c x _ ihx; exact Submodule.smul_mem N c ihx
  have hQ_matter : ∀ M : Matter, Q (M ⊗ₖ (1 : BusMat B)) = 0 := by
    intro M
    rw [← hQ_orth]
    intro A hA
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨W, hW, X, hX, rfl⟩
      have hWG : W ∈ ctx.G := signedWordSubgroup_subset_G ctx hS hW
      change ((M ⊗ₖ (1 : BusMat B))ᴴ * (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ)).trace = 0
      rw [trace_matter_kron_one_adj_mul, (ctx.hAnn W hWG X hX).1, Matrix.mul_zero, Matrix.trace_zero]
    · exact hsInner_zero_right _
    · intro x y _ _ ihx ihy; rw [hsInner_add_right, ihx, ihy, add_zero]
    · intro c x _ ihx; rw [hsInner_smul_right, ihx, mul_zero]
  have hQ_pop : ∀ j : Label B, Q ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) = 0 := by
    intro j
    rw [← hQ_orth]
    intro A hA
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨W, hW, X, hX, rfl⟩
      have hWG : W ∈ ctx.G := signedWordSubgroup_subset_G ctx hS hW
      change (((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ))ᴴ * adConj W (ctx.ω.matrix ⊗ₖ X)).trace = 0
      rw [trace_pop_single_adj_mul]
      exact (ctx.hAnn W hWG X hX).2 j
    · exact hsInner_zero_right _
    · intro x y _ _ ihx ihy; rw [hsInner_add_right, ihx, ihy, add_zero]
    · intro c x _ ihx; rw [hsInner_smul_right, ihx, mul_zero]
  have hNorm : ∀ W : Gate B, SignedWordSubgroup S W → IsJointOrbitNormalizer Q W := by
    intro W hW
    have hWG : W ∈ ctx.G := signedWordSubgroup_subset_G ctx hS hW
    have hUnit : Wᴴ * W = 1 ∧ W * Wᴴ = 1 := ctx.hG_unit W hWG
    refine ⟨hUnit, (isHSOrthProj_commute_adConj_iff Q hQ W hUnit).mpr ⟨?_, ?_⟩⟩
    · intro A hA
      have hAMem : A ∈ N := hA ▸ hQ_mem A
      exact hQ_fix _ (jointOrbitInputSpan_conj_closed ctx S hW hAMem)
    · intro A hA
      have hAMem : A ∈ N := hA ▸ hQ_mem A
      exact hQ_fix _ (jointOrbitInputSpan_conj_closed ctx S (SignedWordSubgroup.adj hW) hAMem)
  have hVobs0 : ∀ O ∈ twoSidedObsSpan ctx, Q O = 0 := by
    intro O hO
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hO
    · rintro _ ⟨W, hW, hCase⟩
      have hWnorm := hNorm W (hTD_sub hW)
      have hWadj := isJointOrbitNormalizer_adj hWnorm
      have hComm : ∀ Z : Gate B, Q (Wᴴ * Z * W) = Wᴴ * Q Z * W := fun Z => by
        have h := congrFun (congrArg DFunLike.coe hWadj.2.eq) Z
        simpa [adConj_apply] using h
      rcases hCase with ⟨M, rfl⟩ | ⟨j, rfl⟩
      · rw [hComm, hQ_matter M, Matrix.mul_zero, Matrix.zero_mul]
      · rw [hComm, hQ_pop j, Matrix.mul_zero, Matrix.zero_mul]
    · exact map_zero Q
    · intro x y _ _ ihx ihy; rw [map_add, ihx, ihy, add_zero]
    · intro c x _ ihx; rw [map_smul, ihx, smul_zero]
  exact ⟨Q, hQ, hBaseFix, hUFix, hVobs0, hQ_matter, hQ_pop, hNorm⟩

/-- **Exact Converse Certification (`common_reducing_projector_certifies_all_signed_words`):**
ANY Hilbert–Schmidt orthogonal projector `Q` fixing `ω ⊗ₖ X` (`X ∈ ker`), annihilating all matter
and population seeds (`M ⊗ₖ 1`, `1 ⊗ₖ E_{jj}`), and commuting with `Ad_W` for all `W ∈ S`
unconditionally certifies BOTH matter and population readouts for **EVERY** signed word `W ∈ ⟨S⟩`! -/
theorem common_reducing_projector_certifies_all_signed_words (ctx : QuantumContext B)
    (Q : Module.End ℂ (Gate B)) (hQ : IsHSOrthProj Q)
    (hFixKer : ∀ X : BusMat B, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      Q (ctx.ω.matrix ⊗ₖ X) = ctx.ω.matrix ⊗ₖ X)
    (hQMat : ∀ M : Matter, Q (M ⊗ₖ (1 : BusMat B)) = 0)
    (hQPop : ∀ j : Label B, Q ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) = 0)
    (S : Set (Gate B)) (hS : ∀ W ∈ S, IsJointOrbitNormalizer Q W)
    {W : Gate B} (hW : SignedWordSubgroup S W)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) = 0 ∧
    ∀ j : Label B, (compressedEffect ctx.ω.matrix W j * X).trace = 0 := by
  have hWNorm := signedWordSubgroup_normalizer hS hW
  have hQFixW : Q (adConj W (ctx.ω.matrix ⊗ₖ X)) = adConj W (ctx.ω.matrix ⊗ₖ X) := by
    have h := congrFun (congrArg DFunLike.coe hWNorm.2.eq) (ctx.ω.matrix ⊗ₖ X)
    change Q (adConj W (ctx.ω.matrix ⊗ₖ X)) = adConj W (Q (ctx.ω.matrix ⊗ₖ X)) at h
    rw [h, hFixKer X hX]
  constructor
  · let M := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ)
    have hTr0 : (Mᴴ * M).trace = 0 := by
      have h1 : hsInner (M ⊗ₖ (1 : BusMat B)) (adConj W (ctx.ω.matrix ⊗ₖ X)) = 0 := by
        rw [← hQFixW, hQ.2, hQMat M, hsInner_zero_left]
      simpa only [hsInner, adConj_apply, trace_matter_kron_one_adj_mul] using h1
    have hRe : ∑ p : Path, ∑ q : Path, Complex.normSq (M q p) = 0 := by
      have h0 := congrArg Complex.re hTr0
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Complex.zero_re] at h0
      have hTerm : ∀ p q : Path, ((starRingEnd ℂ) (M q p) * M q p).re = Complex.normSq (M q p) :=
        fun p q => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      simpa [hTerm] using h0
    ext q p
    have hOut : ∑ q' : Path, Complex.normSq (M q' p) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p' _ =>
        Finset.sum_nonneg fun q' _ => Complex.normSq_nonneg _).mp hRe p (Finset.mem_univ p)
    have hIn : Complex.normSq (M q p) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun q' _ => Complex.normSq_nonneg _).mp hOut q (Finset.mem_univ q)
    exact Complex.normSq_eq_zero.mp hIn
  · intro j
    have h1 : hsInner ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) (adConj W (ctx.ω.matrix ⊗ₖ X)) = 0 := by
      rw [← hQFixW, hQ.2, hQPop j, hsInner_zero_left]
    simpa only [hsInner, trace_pop_single_adj_mul] using h1

/-- **Common-Projector Normalizer Subgroup `JointOrbitNormalizerSubgroup ctx Q`:**
The subgroup of `Gate B` generated by `1`, `D`, and all Site-A / Site-B local unitaries that
are BOTH two-sided-admitted AND commute with the common reducing projector `Q` (`[Q, Ad_W] = 0`).
Retains all `TwoSidedUnitaryGroup` constraints while enforcing the full mixed-word joint-orbit laws! -/
inductive JointOrbitNormalizerSubgroup (ctx : QuantumContext B)
    (Q : Module.End ℂ (Gate B)) : Gate B → Prop where
  | one : JointOrbitNormalizerSubgroup ctx Q 1
  | temporal (hD : IsJointOrbitNormalizer Q (sharedTemporalOp ctx.LA ctx.LB)) :
      JointOrbitNormalizerSubgroup ctx Q (sharedTemporalOp ctx.LA ctx.LB)
  | siteA (g : LocalMat B)
      (hTwo : IsTwoSidedAdmittedGate ctx (localLiftA g))
      (hNorm : IsJointOrbitNormalizer Q (localLiftA g)) :
      JointOrbitNormalizerSubgroup ctx Q (localLiftA g)
  | siteB (g : LocalMat B)
      (hTwo : IsTwoSidedAdmittedGate ctx (localLiftB g))
      (hNorm : IsJointOrbitNormalizer Q (localLiftB g)) :
      JointOrbitNormalizerSubgroup ctx Q (localLiftB g)
  | mul {W₁ W₂ : Gate B} :
      JointOrbitNormalizerSubgroup ctx Q W₁ →
      JointOrbitNormalizerSubgroup ctx Q W₂ →
      JointOrbitNormalizerSubgroup ctx Q (W₁ * W₂)
  | adj {W : Gate B} :
      JointOrbitNormalizerSubgroup ctx Q W →
      JointOrbitNormalizerSubgroup ctx Q Wᴴ

/-- Every element of `JointOrbitNormalizerSubgroup ctx Q` belongs to `TwoSidedUnitaryGroup ctx`. -/
theorem jointOrbitNormalizerSubgroup_subset_twoSided (ctx : QuantumContext B)
    (Q : Module.End ℂ (Gate B)) {W : Gate B} (hW : JointOrbitNormalizerSubgroup ctx Q W) :
    TwoSidedUnitaryGroup ctx W := by
  induction hW with
  | one => exact TwoSidedUnitaryGroup.one
  | temporal _ => exact TwoSidedUnitaryGroup.temporal
  | siteA g hTwo _ => exact TwoSidedUnitaryGroup.siteA g hTwo
  | siteB g hTwo _ => exact TwoSidedUnitaryGroup.siteB g hTwo
  | mul _ _ ih₁ ih₂ => exact TwoSidedUnitaryGroup.mul ih₁ ih₂
  | adj _ ih => exact TwoSidedUnitaryGroup.adj ih

/-- Every element of `JointOrbitNormalizerSubgroup ctx Q` satisfies `IsJointOrbitNormalizer Q`. -/
theorem jointOrbitNormalizerSubgroup_normalizes (ctx : QuantumContext B)
    (Q : Module.End ℂ (Gate B)) {W : Gate B} (hW : JointOrbitNormalizerSubgroup ctx Q W) :
    IsJointOrbitNormalizer Q W := by
  induction hW with
  | one => exact isJointOrbitNormalizer_one Q
  | temporal hD => exact hD
  | siteA _ _ hNorm => exact hNorm
  | siteB _ _ hNorm => exact hNorm
  | mul _ _ ih₁ ih₂ => exact isJointOrbitNormalizer_mul ih₁ ih₂
  | adj _ ih => exact isJointOrbitNormalizer_adj ih

/-- Every local circuit whose letters are in `ctx.G` and normalize `Q` belongs to
`JointOrbitNormalizerSubgroup ctx Q`. -/
theorem localCircuit_mem_jointOrbitNormalizerSubgroup (ctx : QuantumContext B)
    (Q : Module.End ℂ (Gate B)) (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hNorm : ∀ l ∈ word, IsJointOrbitNormalizer Q l.toMatrix) :
    JointOrbitNormalizerSubgroup ctx Q (localCircuit word) := by
  induction word with
  | nil =>
    simpa only [localCircuit] using JointOrbitNormalizerSubgroup.one
  | cons l tl ih =>
    have hl : l.toMatrix ∈ ctx.G := hWord l (List.mem_cons_self ..)
    have hlN : IsJointOrbitNormalizer Q l.toMatrix := hNorm l (List.mem_cons_self ..)
    have htl : ∀ l' ∈ tl, l'.toMatrix ∈ ctx.G := fun l' hl' => hWord l' (List.mem_cons_of_mem _ hl')
    have htlN : ∀ l' ∈ tl, IsJointOrbitNormalizer Q l'.toMatrix :=
      fun l' hl' => hNorm l' (List.mem_cons_of_mem _ hl')
    have hlMem : JointOrbitNormalizerSubgroup ctx Q l.toMatrix := by
      cases l with
      | siteA g =>
        exact JointOrbitNormalizerSubgroup.siteA g (ctx_mem_isTwoSidedAdmittedGate ctx hl) hlN
      | siteB g =>
        exact JointOrbitNormalizerSubgroup.siteB g (ctx_mem_isTwoSidedAdmittedGate ctx hl) hlN
    simpa only [localCircuit] using JointOrbitNormalizerSubgroup.mul (ih htl htlN) hlMem

theorem ctx_T_mem_jointOrbitNormalizerSubgroup (ctx : QuantumContext B)
    (Q : Module.End ℂ (Gate B)) (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hNorm : ∀ l ∈ word, IsJointOrbitNormalizer Q l.toMatrix)
    (hT : localCircuit word = ctx.T) :
    JointOrbitNormalizerSubgroup ctx Q ctx.T := by
  rw [← hT]
  exact localCircuit_mem_jointOrbitNormalizerSubgroup ctx Q word hWord hNorm

theorem ctx_false_of_T_not_mem_jointOrbitNormalizerSubgroup (ctx : QuantumContext B)
    (Q : Module.End ℂ (Gate B)) (word : List (LocalLetter B))
    (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hNorm : ∀ l ∈ word, IsJointOrbitNormalizer Q l.toMatrix)
    (hT : localCircuit word = ctx.T)
    (hNot : ¬ JointOrbitNormalizerSubgroup ctx Q ctx.T) : False :=
  hNot (ctx_T_mem_jointOrbitNormalizerSubgroup ctx Q word hWord hNorm hT)

/-! ## Section 2: Full Weighted Kraus Gram Proportionality (Including Common `H`-Coefficient on Edges!) -/

private lemma strict_kernel_pair_diff (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r₀ s₀ k l : Label B) (hPivot : H r₀ s₀ ≠ 0) (hkl : k ≠ l) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T
      (H r₀ s₀ • Matrix.single k l (1 : ℂ) - H l k • Matrix.single s₀ r₀ (1 : ℂ)) := by
  have hrs : r₀ ≠ s₀ := fun h => hPivot (h ▸ hd r₀)
  refine (hk _).mpr ⟨?_, ?_⟩
  · intro i
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    have h1 : ¬ (k = i ∧ l = i) := fun h => hkl (h.1.trans h.2.symm)
    have h2 : ¬ (s₀ = i ∧ r₀ = i) := fun h => hrs (h.2.trans h.1.symm)
    simp [h1, h2]
  · simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
    ring

omit [Nonempty B] in
private lemma sum_pair_diff_pick (f : Label B → Label B → ℂ)
    (c₁ c₂ : ℂ) (k l s₀ r₀ : Label B) :
    (∑ a : Label B, ∑ b : Label B,
      (c₁ • Matrix.single k l (1 : ℂ) - c₂ • Matrix.single s₀ r₀ (1 : ℂ)) a b * f a b) =
      c₁ * f k l - c₂ * f s₀ r₀ := by
  have hSingle (u v : Label B) :
      (∑ a : Label B, ∑ b : Label B, Matrix.single u v (1 : ℂ) a b * f a b) = f u v := by
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hbv; simp [Ne.symm hbv]
      · intro h; exact (h (Finset.mem_univ v)).elim
    · intro a _ hau
      exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hau]
    · intro h; exact (h (Finset.mem_univ u)).elim
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hSingle k l, hSingle s₀ r₀]

/-- **Full Site-A Weighted Kraus Gram Proportionality (ALL Off-Diagonal Pairs Including `H`-Edges!):**
Upgrades Module #111's non-edge law (`H k l = 0`) to ALL off-diagonal pairs `k ≠ l`: for every
Site-A unitary `localLiftA g` normalizing `Q`, every output label `r`, and any anchor `H`-edge
`(r₀, s₀)` (`H r₀ s₀ ≠ 0`), BOTH forward and adjoint `ρ_A`-weighted Kraus Gram pairings are strictly
proportional to `H l k`! -/
theorem jointOrbit_localLiftA_full_weighted_gram_prop (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (Q : Module.End ℂ (Gate B)) (hQ : IsHSOrthProj Q)
    (hFixKer : ∀ X : BusMat B, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      Q (ctx.ω.matrix ⊗ₖ X) = ctx.ω.matrix ⊗ₖ X)
    (hQPop : ∀ j : Label B, Q ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) = 0)
    (g : LocalMat B) (hg : IsJointOrbitNormalizer Q (localLiftA g))
    (r r₀ s₀ k l : Label B) (hPivot : H r₀ s₀ ≠ 0) (hkl : k ≠ l) :
    H r₀ s₀ * (siteABlock g r k * reducedMatterA ctx.ω.matrix * (siteABlock g r l)ᴴ).trace =
      H l k * (siteABlock g r s₀ * reducedMatterA ctx.ω.matrix * (siteABlock g r r₀)ᴴ).trace ∧
    H r₀ s₀ * ((siteABlock g k r)ᴴ * reducedMatterA ctx.ω.matrix * siteABlock g l r).trace =
      H l k * ((siteABlock g s₀ r)ᴴ * reducedMatterA ctx.ω.matrix * siteABlock g r₀ r).trace := by
  let X : BusMat B := H r₀ s₀ • Matrix.single k l (1 : ℂ) - H l k • Matrix.single s₀ r₀ (1 : ℂ)
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X :=
    strict_kernel_pair_diff ctx H hd hk r₀ s₀ k l hPivot hkl
  have hZero (W : Gate B) (hWN : IsJointOrbitNormalizer Q W) :
      hsInner ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) (adConj W (ctx.ω.matrix ⊗ₖ X)) = 0 := by
    have hFixW : Q (adConj W (ctx.ω.matrix ⊗ₖ X)) = adConj W (ctx.ω.matrix ⊗ₖ X) := by
      have h := congrFun (congrArg DFunLike.coe hWN.2.eq) (ctx.ω.matrix ⊗ₖ X)
      change Q (adConj W (ctx.ω.matrix ⊗ₖ X)) = adConj W (Q (ctx.ω.matrix ⊗ₖ X)) at h
      rw [h, hFixKer X hX]
    rw [← hFixW, hQ.2, hQPop r, hsInner_zero_left]
  constructor
  · have hF := hZero (localLiftA g) hg
    change (((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ))ᴴ *
      (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ)).trace = 0 at hF
    rw [trace_pop_localLiftA_eq, sum_pair_diff_pick] at hF
    exact sub_eq_zero.mp hF
  · have hA := hZero (localLiftA g)ᴴ (isJointOrbitNormalizer_adj hg)
    change (((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ))ᴴ *
      ((localLiftA g)ᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴᴴ)).trace = 0 at hA
    rw [Matrix.conjTranspose_conjTranspose, trace_pop_localLiftA_adj_eq, sum_pair_diff_pick] at hA
    exact sub_eq_zero.mp hA

/-- **Full Site-B Weighted Kraus Gram Proportionality (ALL Off-Diagonal Pairs Including `H`-Edges!):**
Exact Site-B mirror of `jointOrbit_localLiftA_full_weighted_gram_prop` with `ρ_B = Tr_A(ω)`. -/
theorem jointOrbit_localLiftB_full_weighted_gram_prop (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (Q : Module.End ℂ (Gate B)) (hQ : IsHSOrthProj Q)
    (hFixKer : ∀ X : BusMat B, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      Q (ctx.ω.matrix ⊗ₖ X) = ctx.ω.matrix ⊗ₖ X)
    (hQPop : ∀ j : Label B, Q ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) = 0)
    (g : LocalMat B) (hg : IsJointOrbitNormalizer Q (localLiftB g))
    (r r₀ s₀ k l : Label B) (hPivot : H r₀ s₀ ≠ 0) (hkl : k ≠ l) :
    H r₀ s₀ * (siteBBlock g r k * reducedMatterB ctx.ω.matrix * (siteBBlock g r l)ᴴ).trace =
      H l k * (siteBBlock g r s₀ * reducedMatterB ctx.ω.matrix * (siteBBlock g r r₀)ᴴ).trace ∧
    H r₀ s₀ * ((siteBBlock g k r)ᴴ * reducedMatterB ctx.ω.matrix * siteBBlock g l r).trace =
      H l k * ((siteBBlock g s₀ r)ᴴ * reducedMatterB ctx.ω.matrix * siteBBlock g r₀ r).trace := by
  let X : BusMat B := H r₀ s₀ • Matrix.single k l (1 : ℂ) - H l k • Matrix.single s₀ r₀ (1 : ℂ)
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X :=
    strict_kernel_pair_diff ctx H hd hk r₀ s₀ k l hPivot hkl
  have hZero (W : Gate B) (hWN : IsJointOrbitNormalizer Q W) :
      hsInner ((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ)) (adConj W (ctx.ω.matrix ⊗ₖ X)) = 0 := by
    have hFixW : Q (adConj W (ctx.ω.matrix ⊗ₖ X)) = adConj W (ctx.ω.matrix ⊗ₖ X) := by
      have h := congrFun (congrArg DFunLike.coe hWN.2.eq) (ctx.ω.matrix ⊗ₖ X)
      change Q (adConj W (ctx.ω.matrix ⊗ₖ X)) = adConj W (Q (ctx.ω.matrix ⊗ₖ X)) at h
      rw [h, hFixKer X hX]
    rw [← hFixW, hQ.2, hQPop r, hsInner_zero_left]
  constructor
  · have hF := hZero (localLiftB g) hg
    change (((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ))ᴴ *
      (localLiftB g * (ctx.ω.matrix ⊗ₖ X) * (localLiftB g)ᴴ)).trace = 0 at hF
    rw [trace_pop_localLiftB_eq, sum_pair_diff_pick] at hF
    exact sub_eq_zero.mp hF
  · have hA := hZero (localLiftB g)ᴴ (isJointOrbitNormalizer_adj hg)
    change (((1 : Matter) ⊗ₖ Matrix.single r r (1 : ℂ))ᴴ *
      ((localLiftB g)ᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftB g)ᴴᴴ)).trace = 0 at hA
    rw [Matrix.conjTranspose_conjTranspose, trace_pop_localLiftB_adj_eq, sum_pair_diff_pick] at hA
    exact sub_eq_zero.mp hA

/-- **Arbitrary-Depth Mixed-Word Matter-Block Proportionality:**
For EVERY `W ∈ JointOrbitNormalizerSubgroup ctx Q` (arbitrary depth!), every anchor `H`-edge
`(r₀, s₀)`, and every off-diagonal pair `k ≠ l`, the matter readout satisfies exact proportionality
`H r₀ s₀ • Tr_M[W (ω ⊗ E_{kl}) Wᴴ] = H l k • Tr_M[W (ω ⊗ E_{s₀ r₀}) Wᴴ]`! -/
theorem jointOrbit_word_matter_block_prop (ctx : QuantumContext B)
    (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (Q : Module.End ℂ (Gate B)) (hQ : IsHSOrthProj Q)
    (hFixKer : ∀ X : BusMat B, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      Q (ctx.ω.matrix ⊗ₖ X) = ctx.ω.matrix ⊗ₖ X)
    (hQMat : ∀ M : Matter, Q (M ⊗ₖ (1 : BusMat B)) = 0)
    (hQPop : ∀ j : Label B, Q ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) = 0)
    {W : Gate B} (hW : JointOrbitNormalizerSubgroup ctx Q W)
    (r₀ s₀ k l : Label B) (hPivot : H r₀ s₀ ≠ 0) (hkl : k ≠ l) :
    H r₀ s₀ • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single k l (1 : ℂ)) * Wᴴ) =
      H l k • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single s₀ r₀ (1 : ℂ)) * Wᴴ) := by
  let X : BusMat B := H r₀ s₀ • Matrix.single k l (1 : ℂ) - H l k • Matrix.single s₀ r₀ (1 : ℂ)
  have hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X :=
    strict_kernel_pair_diff ctx H hd hk r₀ s₀ k l hPivot hkl
  have hWNorm := jointOrbitNormalizerSubgroup_normalizes ctx Q hW
  have hCert := (common_reducing_projector_certifies_all_signed_words ctx Q hQ hFixKer hQMat hQPop
    {W} (by rintro _ rfl; exact hWNorm) (SignedWordSubgroup.gen rfl) X hX).1
  have hExpand :
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) =
        H r₀ s₀ • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single k l (1 : ℂ)) * Wᴴ) -
        H l k • partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single s₀ r₀ (1 : ℂ)) * Wᴴ) := by
    have hKron : ctx.ω.matrix ⊗ₖ X =
        H r₀ s₀ • (ctx.ω.matrix ⊗ₖ Matrix.single k l (1 : ℂ)) -
        H l k • (ctx.ω.matrix ⊗ₖ Matrix.single s₀ r₀ (1 : ℂ)) := by
      ext ⟨p, a⟩ ⟨q, b⟩
      simp only [X, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hKron, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    ext p q
    simp [partialTraceRight, Matrix.sub_apply, Matrix.smul_apply, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  rw [hExpand] at hCert
  exact sub_eq_zero.mp hCert

/-! ## Section 3: Sign-Sector Shifted Choi Matrix `J_s`, Block Positivity, Decomposability & CQ Certificate -/

/-- **Sign-Sector Shifted Choi Matrix `J_s` (`s ∈ {1, -1}`):**
`J_s = ∑_{i : f_i = s} E_{ii} ⊗ (C_i^{Γ_B} + (11/1000) I_4) + H_s^T ⊗ Y^{Γ_B}`,
where `C_i = Φ_T(E_{ii})` and `Y = Φ_T(H / Tr(H²))`.
ZERO invertibility assumption on `ctx.ω` (uniform across `1C` mixed–mixed and BOTH `1B` orientations). -/
def signSectorShiftedChoi (ctx : QuantumContext B) (H : BusMat B)
    (f : Label B → ℂ) (s : ℂ) :
    CMatrix ({i : Label B // f i = s} × Path) ({i : Label B // f i = s} × Path) :=
  fun ip jq =>
    (if ip.1 = jq.1 then
      terminalPT ctx (Matrix.single ip.1.1 ip.1.1 (1 : ℂ)) ip.2 jq.2 +
        if ip.2 = jq.2 then (11 / 1000 : ℂ) else 0
    else 0) +
    H jq.1.1 ip.1.1 * terminalPT ctx (((H * H).trace)⁻¹ • H) ip.2 jq.2

/-- Input-subsystem partial transpose `S^{T_in}` on `CMatrix (α × Path) (α × Path)`. -/
def inputPartialTranspose {α : Type*} (M : CMatrix (α × Path) (α × Path)) :
    CMatrix (α × Path) (α × Path) :=
  fun ip jq => M (jq.1, ip.2) (ip.1, jq.2)

/-- Block positivity of a Hermitian bipartite operator `J` on `α × Path`:
nonnegative on every product vector `x̄ ⊗ v`. -/
def IsBlockPositive {α : Type*} [Fintype α] (J : CMatrix (α × Path) (α × Path)) : Prop :=
  J.IsHermitian ∧
    ∀ (x : α → ℂ) (v : Path → ℂ),
      0 ≤ star (fun ip : α × Path => star (x ip.1) * v ip.2) ⬝ᵥ
        (J *ᵥ (fun ip : α × Path => star (x ip.1) * v ip.2))

/-- Exact decomposability certificate `J = R + S^{T_in}` with `R ⪰ 0` and `S ⪰ 0`. -/
def IsDecomposable {α : Type*} [Fintype α] [DecidableEq α]
    (J : CMatrix (α × Path) (α × Path)) : Prop :=
  ∃ R S : CMatrix (α × Path) (α × Path),
    R.PosSemidef ∧ S.PosSemidef ∧ J = R + inputPartialTranspose S

private lemma terminalPT_isHermitian_of_isHermitian (ctx : QuantumContext B)
    {X : BusMat B} (hX : X.IsHermitian) :
    (terminalPT ctx X).IsHermitian := by
  have hMat : (terminalMatter ctx X).IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, terminalMatter, partialTraceRight, star_sum,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [star_sum, star_mul', star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hK : star ((ctx.ω.matrix ⊗ₖ X) x y) = (ctx.ω.matrix ⊗ₖ X) y x := by
      have hOm := congrFun (congrFun ctx.ω.positive.1.eq y.1) x.1
      have hXm := congrFun (congrFun hX.eq y.2) x.2
      simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, star_mul'] at hOm hXm ⊢
      rw [hOm, hXm]
    rw [hK]; ring
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have h := congrFun (congrFun hMat.eq (a1, b2)) (a2, b1)
  simpa only [Matrix.conjTranspose_apply, terminalPT, Classification.partialTranspose] using h

omit [DecidableEq B] [Nonempty B] in
private lemma tr_H2_star_eq (H : BusMat B) (hH : H.IsHermitian) :
    star (H * H).trace = (H * H).trace := by
  have hHH : (H * H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hH.eq]
  simpa only [Matrix.trace_conjTranspose] using congrArg Matrix.trace hHH.eq

/-- `signSectorShiftedChoi ctx H f s` is unconditionally Hermitian whenever `H.IsHermitian`. -/
theorem signSectorShiftedChoi_isHermitian (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (f : Label B → ℂ) (s : ℂ) :
    (signSectorShiftedChoi ctx H f s).IsHermitian := by
  have hSingleH (i : Label B) : (Matrix.single i i (1 : ℂ) : BusMat B).IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : i = a ∧ i = b
    · obtain ⟨rfl, rfl⟩ := h1; simp
    · have h2 : ¬ (i = b ∧ i = a) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  have hHnormH : (((H * H).trace)⁻¹ • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_inv₀, tr_H2_star_eq H hH, hH.eq]
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [Matrix.conjTranspose_apply, signSectorShiftedChoi, star_add, star_mul']
  congr 1
  · by_cases hij : j = i
    · subst hij
      simp only [↓reduceIte, star_add]
      have hC := congrFun (congrFun (terminalPT_isHermitian_of_isHermitian ctx (hSingleH j.1)).eq p) q
      simp only [Matrix.conjTranspose_apply] at hC
      rw [hC]
      congr 1
      by_cases hpq : q = p
      · subst hpq; norm_num
      · simp [hpq, Ne.symm hpq]
    · simp [hij, Ne.symm hij]
  · have hY := congrFun (congrFun (terminalPT_isHermitian_of_isHermitian ctx hHnormH).eq p) q
    have hHe := congrFun (congrFun hH.eq j.1) i.1
    simp only [Matrix.conjTranspose_apply] at hY hHe
    rw [hY, hHe, mul_comm]

/-- **Exact Quadratic-Form Equivalence Between `J_s` and `shiftedMarginPencilSector`:**
For EVERY `x : {i // f i = s} → ℂ` and EVERY unit `v : Path → ℂ` (`∑ p, star (v p) * v p = 1`),
`⟨x̄ ⊗ v, signSectorShiftedChoi ctx H f s (x̄ ⊗ v)⟩ = ⟨x, shiftedMarginPencilSector ctx H f s v x⟩`! -/
theorem signSectorShiftedChoi_product_quadForm (ctx : QuantumContext B)
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ)
    (x : {i : Label B // f i = s} → ℂ) (v : Path → ℂ)
    (hv : ∑ p : Path, star (v p) * v p = 1) :
    star (fun ip : {i : Label B // f i = s} × Path => star (x ip.1) * v ip.2) ⬝ᵥ
      (signSectorShiftedChoi ctx H f s *ᵥ
        (fun ip : {i : Label B // f i = s} × Path => star (x ip.1) * v ip.2)) =
      star x ⬝ᵥ (shiftedMarginPencilSector ctx H f s v *ᵥ x) := by
  let S := {i : Label B // f i = s}
  let Cpt (i : S) : Matter := terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ))
  let Ypt : Matter := terminalPT ctx (((H * H).trace)⁻¹ • H)
  have hLHS :
      star (fun ip : S × Path => star (x ip.1) * v ip.2) ⬝ᵥ
        (signSectorShiftedChoi ctx H f s *ᵥ
          (fun ip : S × Path => star (x ip.1) * v ip.2)) =
      (∑ i : S, star (x i) * (star v ⬝ᵥ (Cpt i *ᵥ v) + (11 / 1000 : ℂ)) * x i) +
      (∑ i : S, ∑ j : S, star (x i) * ((star v ⬝ᵥ (Ypt *ᵥ v)) * H i.1 j.1) * x j) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_mul', star_star]
    have hProdExpand :
        (∑ ip : S × Path, x ip.1 * star (v ip.2) *
            ∑ jq : S × Path, signSectorShiftedChoi ctx H f s ip jq * (star (x jq.1) * v jq.2)) =
        ∑ i : S, ∑ p : Path, x i * star (v p) *
            ∑ j : S, ∑ q : Path, signSectorShiftedChoi ctx H f s (i, p) (j, q) * (star (x j) * v q) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      congr 1
      exact Fintype.sum_prod_type _
    rw [hProdExpand]
    have hSplitTerm :
        (∑ i : S, ∑ p : Path,
          x i * star (v p) *
            ∑ j : S, ∑ q : Path, signSectorShiftedChoi ctx H f s (i, p) (j, q) * (star (x j) * v q)) =
        (∑ i : S, ∑ p : Path, x i * star (v p) *
            ∑ q : Path, (Cpt i p q + if p = q then (11 / 1000 : ℂ) else 0) * (star (x i) * v q)) +
        (∑ i : S, ∑ p : Path, x i * star (v p) *
            ∑ j : S, ∑ q : Path, H j.1 i.1 * Ypt p q * (star (x j) * v q)) := by
      have hTerm : ∀ i : S, ∀ p : Path,
          x i * star (v p) *
            ∑ j : S, ∑ q : Path, signSectorShiftedChoi ctx H f s (i, p) (j, q) * (star (x j) * v q) =
          (x i * star (v p) *
            ∑ q : Path, (Cpt i p q + if p = q then (11 / 1000 : ℂ) else 0) * (star (x i) * v q)) +
          (x i * star (v p) *
            ∑ j : S, ∑ q : Path, H j.1 i.1 * Ypt p q * (star (x j) * v q)) := by
        intro i p
        rw [← mul_add]
        congr 1
        have hInner :
            (∑ j : S, ∑ q : Path, signSectorShiftedChoi ctx H f s (i, p) (j, q) * (star (x j) * v q)) =
            (∑ j : S, ∑ q : Path,
              (if i = j then Cpt i p q + if p = q then (11 / 1000 : ℂ) else 0 else 0) * (star (x j) * v q)) +
            (∑ j : S, ∑ q : Path, H j.1 i.1 * Ypt p q * (star (x j) * v q)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [signSectorShiftedChoi, Cpt, Ypt, add_mul]
        rw [hInner]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
        · intro j _ hji
          refine Finset.sum_eq_zero fun q _ => ?_
          simp [Ne.symm hji]
        · intro h; exact (h (Finset.mem_univ i)).elim
      simp_rw [hTerm, Finset.sum_add_distrib]
    rw [hSplitTerm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hInner :
          (∑ p : Path, x i * star (v p) *
              ∑ q : Path, (Cpt i p q + if p = q then (11 / 1000 : ℂ) else 0) * (star (x i) * v q)) =
          star (x i) * x i *
            ((∑ p : Path, star (v p) * ∑ q : Path, Cpt i p q * v q) +
              (11 / 1000 : ℂ) * ∑ p : Path, star (v p) * v p) := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
        have h1 :
            (∑ p : Path, x i * star (v p) * ∑ q : Path, Cpt i p q * (star (x i) * v q)) =
            star (x i) * x i * ∑ p : Path, star (v p) * ∑ q : Path, Cpt i p q * v q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        have h2 :
            (∑ p : Path, x i * star (v p) *
                ∑ q : Path, (if p = q then (11 / 1000 : ℂ) else 0) * (star (x i) * v q)) =
            star (x i) * x i * ((11 / 1000 : ℂ) * ∑ p : Path, star (v p) * v p) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single p]
          · simp; ring
          · intro q _ hqp; simp [Ne.symm hqp]
          · simp
        rw [h1, h2]
      rw [hInner, hv, mul_one]
      ring
    · have hSwap :
          (∑ i : S, ∑ p : Path, x i * star (v p) *
              ∑ j : S, ∑ q : Path, H j.1 i.1 * Ypt p q * (star (x j) * v q)) =
          ∑ i : S, ∑ j : S, x i * star (x j) * H j.1 i.1 *
              (∑ p : Path, star (v p) * ∑ q : Path, Ypt p q * v q) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hPull : ∀ p : Path,
            x i * star (v p) * ∑ j : S, ∑ q : Path, H j.1 i.1 * Ypt p q * (star (x j) * v q) =
              ∑ j : S, x i * star (x j) * H j.1 i.1 * (star (v p) * ∑ q : Path, Ypt p q * v q) := by
          intro p
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        simp_rw [hPull]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hSwap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
  rw [hLHS]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, shiftedMarginPencilSector,
    shiftedMarginPencil, mediatorMatrix, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  have hRHS :
      (∑ i : S, star (x i) * ∑ j : S,
        ((11 / 1000 : ℂ) * (if i.1 = j.1 then (1 : ℂ) else 0) +
          ((if i.1 = j.1 then star v ⬝ᵥ (Cpt i *ᵥ v) else 0) +
            (star v ⬝ᵥ (Ypt *ᵥ v)) * H i.1 j.1)) * x j) =
      (∑ i : S, star (x i) * (star v ⬝ᵥ (Cpt i *ᵥ v) + (11 / 1000 : ℂ)) * x i) +
      (∑ i : S, ∑ j : S, star (x i) * ((star v ⬝ᵥ (Ypt *ᵥ v)) * H i.1 j.1) * x j) := by
    simp_rw [add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    have hDiag1 :
        (∑ i : S, star (x i) * ∑ j : S, (11 / 1000 : ℂ) * (if i.1 = j.1 then (1 : ℂ) else 0) * x j) =
        ∑ i : S, star (x i) * (11 / 1000 : ℂ) * x i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji
        have hVal : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
        simp [hVal]
      · simp
    have hDiag2 :
        (∑ i : S, star (x i) * ∑ j : S, (if i.1 = j.1 then star v ⬝ᵥ (Cpt i *ᵥ v) else 0) * x j) =
        ∑ i : S, star (x i) * (star v ⬝ᵥ (Cpt i *ᵥ v)) * x i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji
        have hVal : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
        simp [hVal]
      · simp
    have hOff :
        (∑ i : S, star (x i) * ∑ j : S, (star v ⬝ᵥ (Ypt *ᵥ v)) * H i.1 j.1 * x j) =
        ∑ i : S, ∑ j : S, star (x i) * ((star v ⬝ᵥ (Ypt *ᵥ v)) * H i.1 j.1) * x j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hDiag1, hDiag2, hOff, ← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  simpa only [Cpt, Ypt] using hRHS.symm

/-- **Exact Equivalence (`IsBlockPositive J_s ↔ ∀ v unit, (shiftedMarginPencilSector ctx H f s v).PosSemidef`):**
Block positivity of `signSectorShiftedChoi ctx H f s` is equivalent to the Section 4 shifted-pencil
PSD criterion on sign sector `s`! -/
theorem signSectorShiftedChoi_isBlockPositive_iff_shiftedMarginPencilSector
    (ctx : QuantumContext B) (H : BusMat B) (hH : H.IsHermitian)
    (f : Label B → ℂ) (s : ℂ) :
    IsBlockPositive (signSectorShiftedChoi ctx H f s) ↔
      ∀ v : Path → ℂ, (∑ p : Path, star (v p) * v p = 1) →
        (shiftedMarginPencilSector ctx H f s v).PosSemidef := by
  constructor
  · intro hBP v hv
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · exact (shiftedMarginPencil_isHermitian ctx H hH v).submatrix Subtype.val
    · rw [← signSectorShiftedChoi_product_quadForm ctx H f s x v hv]
      exact hBP.2 x v
  · intro hPen
    refine ⟨signSectorShiftedChoi_isHermitian ctx H hH f s, fun x v => ?_⟩
    by_cases hv0 : v = 0
    · subst hv0
      have hZero : (fun ip : {i : Label B // f i = s} × Path => star (x ip.1) * (0 : Path → ℂ) ip.2) = 0 := by
        ext ip; simp
      rw [hZero, Matrix.mulVec_zero, dotProduct_zero]
    · let r : ℝ := Real.sqrt (∑ p : Path, Complex.normSq (v p))
      have hrPos : 0 < r := by
        apply Real.sqrt_pos.mpr
        obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Path, v p₀ ≠ 0 := by
          by_contra! hAll; exact hv0 (funext hAll)
        have hPos0 : 0 < Complex.normSq (v p₀) := Complex.normSq_pos.mpr hp₀
        exact lt_of_lt_of_le hPos0 (Finset.single_le_sum (fun p _ => Complex.normSq_nonneg _)
          (Finset.mem_univ p₀))
      have hrNe : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrPos.ne'
      let u : Path → ℂ := fun p => (r : ℂ)⁻¹ * v p
      have huUnit : ∑ p : Path, star (u p) * u p = 1 := by
        have hSumEq : ∑ p : Path, star (v p) * v p = ((r : ℂ) * (r : ℂ)) := by
          have hSq : ∑ p : Path, Complex.normSq (v p) = r * r :=
            (Real.mul_self_sqrt (Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _)).symm
          have h1 : ∀ p : Path, star (v p) * v p = (Complex.normSq (v p) : ℂ) := fun p => by
            change (starRingEnd ℂ) (v p) * v p = _; rw [mul_comm, Complex.mul_conj]
          simp_rw [h1, ← Complex.ofReal_sum, hSq, Complex.ofReal_mul]
        calc
          ∑ p : Path, star (u p) * u p
              = ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) * ∑ p : Path, star (v p) * v p := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ => ?_
                simp only [u, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
                ring
          _ = ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) * ((r : ℂ) * (r : ℂ)) := by rw [hSumEq]
          _ = 1 := by field_simp [hrNe]
      have hScale :
          (fun ip : {i : Label B // f i = s} × Path => star (x ip.1) * v ip.2) =
            (r : ℂ) • (fun ip : {i : Label B // f i = s} × Path => star (x ip.1) * u ip.2) := by
        ext ip
        simp only [u, Pi.smul_apply, smul_eq_mul]
        field_simp [hrNe]
      rw [hScale, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, ← mul_assoc,
        signSectorShiftedChoi_product_quadForm ctx H f s x u huUnit]
      have hQuadNonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hPen u huUnit)).2 x
      exact mul_nonneg (star_mul_self_nonneg (r : ℂ)) hQuadNonneg

/-- **Input Partial Transpose Quadratic-Form Flip (`⟨x̄ ⊗ v, S^{T_in} (x̄ ⊗ v)⟩ = ⟨x ⊗ v, S (x ⊗ v)⟩`):** -/
theorem inputPartialTranspose_product_quadForm {α : Type*} [Fintype α]
    (S : CMatrix (α × Path) (α × Path)) (x : α → ℂ) (v : Path → ℂ) :
    star (fun ip : α × Path => star (x ip.1) * v ip.2) ⬝ᵥ
      (inputPartialTranspose S *ᵥ (fun ip : α × Path => star (x ip.1) * v ip.2)) =
    star (fun ip : α × Path => x ip.1 * v ip.2) ⬝ᵥ
      (S *ᵥ (fun ip : α × Path => x ip.1 * v ip.2)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, inputPartialTranspose, star_mul', star_star,
    Fintype.sum_prod_type (α₁ := α) (α₂ := Path)]
  have h1 :
      (∑ i : α, ∑ p : Path, x i * star (v p) * ∑ j : α, ∑ q : Path, S (j, p) (i, q) * (star (x j) * v q)) =
      ∑ i : α, ∑ j : α, ∑ p : Path, ∑ q : Path,
        x i * star (x j) * star (v p) * S (j, p) (i, q) * v q := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hPull : ∀ p : Path,
        x i * star (v p) * ∑ j : α, ∑ q : Path, S (j, p) (i, q) * (star (x j) * v q) =
          ∑ j : α, ∑ q : Path, x i * star (x j) * star (v p) * S (j, p) (i, q) * v q := fun p => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hPull]
    exact Finset.sum_comm
  have h2 :
      (∑ j : α, ∑ p : Path, star (x j) * star (v p) * ∑ i : α, ∑ q : Path, S (j, p) (i, q) * (x i * v q)) =
      ∑ j : α, ∑ i : α, ∑ p : Path, ∑ q : Path,
        x i * star (x j) * star (v p) * S (j, p) (i, q) * v q := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hPull : ∀ p : Path,
        star (x j) * star (v p) * ∑ i : α, ∑ q : Path, S (j, p) (i, q) * (x i * v q) =
          ∑ i : α, ∑ q : Path, x i * star (x j) * star (v p) * S (j, p) (i, q) * v q := fun p => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hPull]
    exact Finset.sum_comm
  rw [h1, h2, Finset.sum_comm]

theorem inputPartialTranspose_isHermitian {α : Type*}
    {S : CMatrix (α × Path) (α × Path)} (hS : S.IsHermitian) :
    (inputPartialTranspose S).IsHermitian := by
  ext ⟨i, p⟩ ⟨j, q⟩
  have h := congrFun (congrFun hS.eq (j, p)) (i, q)
  simpa only [Matrix.conjTranspose_apply, inputPartialTranspose] using h

/-- **Exact Decomposability Certificate (`IsDecomposable J → IsBlockPositive J`):**
Any decomposition `J = R + S^{T_in}` with `R, S ⪰ 0` unconditionally certifies block positivity of `J`! -/
theorem isBlockPositive_of_isDecomposable {α : Type*} [Fintype α] [DecidableEq α]
    {J : CMatrix (α × Path) (α × Path)} (hDec : IsDecomposable J) :
    IsBlockPositive J := by
  obtain ⟨R, S, hR, hS, rfl⟩ := hDec
  refine ⟨hR.1.add (inputPartialTranspose_isHermitian hS.1), fun x v => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, inputPartialTranspose_product_quadForm]
  exact add_nonneg
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hR).2 _)
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 _)

theorem isDecomposable_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {J : CMatrix (α × Path) (α × Path)} (hJ : J.PosSemidef) :
    IsDecomposable J :=
  ⟨J, 0, hJ, Matrix.PosSemidef.zero, by ext ⟨i, p⟩ ⟨j, q⟩; simp [inputPartialTranspose]⟩

theorem isDecomposable_of_inputPartialTranspose_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {J : CMatrix (α × Path) (α × Path)} (hJ : (inputPartialTranspose J).PosSemidef) :
    IsDecomposable J :=
  ⟨0, inputPartialTranspose J, Matrix.PosSemidef.zero, hJ, by
    ext ⟨i, p⟩ ⟨j, q⟩; simp [inputPartialTranspose]⟩

/-- **Classical-Quantum / Separable-Channel Choi PSD Certificate (Formally Certifying Phase 0A `FamA` & `FamB`):**
If on sign sector `s`, `J_s = (11/1000) • 1 + ∑ α, E_α^T ⊗ₖ σ_α` with each `E_α.PosSemidef` and
each `σ_α.PosSemidef` (e.g. `σ_α = C_α^{Γ_B} ⪰ 0` PPT!), then `J_s` is strictly PSD (`J_s.PosSemidef`)
and hence `IsDecomposable J_s` and `IsBlockPositive J_s`! -/
theorem isDecomposable_of_cq_ppt_sum {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (J : CMatrix (α × Path) (α × Path))
    (E : ι → CMatrix α α) (σ : ι → Matter)
    (hE : ∀ k, (E k).PosSemidef) (hσ : ∀ k, (σ k).PosSemidef)
    (hDecomp : J = (11 / 1000 : ℂ) • (1 : CMatrix (α × Path) (α × Path)) +
      ∑ k : ι, (E k).transpose ⊗ₖ σ k) :
    IsDecomposable J := by
  apply isDecomposable_of_posSemidef
  rw [hDecomp]
  have hShift : ((11 / 1000 : ℂ) • (1 : CMatrix (α × Path) (α × Path))).PosSemidef := by
    have hR : ((11 / 1000 : ℂ) • (1 : CMatrix (α × Path) (α × Path))) =
        (11 / 1000 : ℝ) • (1 : CMatrix (α × Path) (α × Path)) := by
      ext i j; simp [Complex.real_smul]
    rw [hR]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  refine hShift.add (Matrix.posSemidef_sum _ fun k _ => ?_)
  have hET : (E k).transpose.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · ext i j
      have h := congrFun (congrFun (hE k).1.eq j) i
      simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
    · have hQuad : star x ⬝ᵥ ((E k).transpose *ᵥ x) = star (star x) ⬝ᵥ ((E k) *ᵥ (star x)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.transpose_apply, star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hQuad]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hE k)).2 (star x)
  exact hET.kronecker (hσ k)

/-! ## Section 4: Unified All-Bus & Model-Level Master Returns for `R1.1C` & `R1.1B` -/

/-- **Unified All-Bus Master Return (`ROUTE-B2-R1-JOINT-ORBIT-REDUCING-PT-SHIFT`):**
Unconditionally constructs the common reducing projector `Q = proj_N` for the full literal alphabet
`S = {l.toMatrix | l ∈ wordLetters ∨ l ∈ temporalLetters} ∪ {D, ctx.T}` (proving `Q|_U = I`,
`Q|_{V_obs} = 0`, and `IsJointOrbitNormalizer Q` on EVERY letter, `D`, and `ctx.T`), and returns
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` via Module #111 L855
from ANY of:
1. Joint-orbit normalizer exclusion (`¬ JointOrbitNormalizerSubgroup ctx Q ctx.T`), OR
2. Exact Choi decomposability `IsDecomposable J_+ ∧ IsDecomposable J_-` (`J_s = R_s + S_s^{T_in}`), OR
3. Exact Choi block positivity `IsBlockPositive J_+ ∧ IsBlockPositive J_-`.
Covers BOTH `R1.1C` mixed–mixed AND BOTH `R1.1B` one-pure orientations with ZERO `ω`-invertibility! -/
theorem quantum_strict_b2_r1_all_bus_not_gie_of_jointOrbit_or_choi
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
    (hExit : ∀ (Q : Module.End ℂ (Gate (Fin rest))),
      IsHSOrthProj Q →
      (∀ X : BusMat (Fin rest), InQuantumShadowKernel ctx.ω.matrix ctx.T X →
        Q (ctx.ω.matrix ⊗ₖ X) = ctx.ω.matrix ⊗ₖ X) →
      (∀ A ∈ twoSidedInputSpan ctx, Q A = A) →
      (∀ O ∈ twoSidedObsSpan ctx, Q O = 0) →
      (∀ M : Matter, Q (M ⊗ₖ (1 : BusMat (Fin rest))) = 0) →
      (∀ j : Label (Fin rest), Q ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) = 0) →
      (∀ l ∈ wordLetters, IsJointOrbitNormalizer Q l.toMatrix) →
      (∀ l ∈ temporalLetters, IsJointOrbitNormalizer Q l.toMatrix) →
      IsJointOrbitNormalizer Q (sharedTemporalOp ctx.LA ctx.LB) →
      IsJointOrbitNormalizer Q ctx.T →
      ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
        (∀ i, f i = 1 ∨ f i = -1) →
        Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
        (¬ JointOrbitNormalizerSubgroup ctx Q ctx.T) ∨
        (IsDecomposable (signSectorShiftedChoi ctx H f 1) ∧
         IsDecomposable (signSectorShiftedChoi ctx H f (-1))) ∨
        (IsBlockPositive (signSectorShiftedChoi ctx H f 1) ∧
         IsBlockPositive (signSectorShiftedChoi ctx H f (-1)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  let S : Set (Gate (Fin rest)) :=
    {W | (∃ l ∈ wordLetters, W = l.toMatrix) ∨ (∃ l ∈ temporalLetters, W = l.toMatrix) ∨
      W = ctx.T ∨ W = sharedTemporalOp ctx.LA ctx.LB}
  have hS : ∀ W ∈ S, W ∈ ctx.G := by
    rintro W (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | rfl | rfl)
    · exact hWordMem l hl
    · exact hTempMem l hl
    · exact ctx.hT_mem
    · exact ctx.hD_mem
  have hT_in_S : ctx.T ∈ S := Or.inr (Or.inr (Or.inl rfl))
  have hD_in_S : sharedTemporalOp ctx.LA ctx.LB ∈ S := Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨Q, hQ, hFixKer, hUFix, hVobs0, hQMat, hQPop, hNormS⟩ :=
    exists_common_reducing_projector_of_ctx_subset ctx S hS hT_in_S hD_in_S
  have hWordNorm : ∀ l ∈ wordLetters, IsJointOrbitNormalizer Q l.toMatrix :=
    fun l hl => hNormS _ (SignedWordSubgroup.gen (Or.inl ⟨l, hl, rfl⟩))
  have hTempNorm : ∀ l ∈ temporalLetters, IsJointOrbitNormalizer Q l.toMatrix :=
    fun l hl => hNormS _ (SignedWordSubgroup.gen (Or.inr (Or.inl ⟨l, hl, rfl⟩)))
  have hDNorm : IsJointOrbitNormalizer Q (sharedTemporalOp ctx.LA ctx.LB) :=
    hNormS _ (SignedWordSubgroup.gen hD_in_S)
  have hTNorm : IsJointOrbitNormalizer Q ctx.T :=
    hNormS _ (SignedWordSubgroup.gen hT_in_S)
  refine quantum_strict_b2_r1_all_bus_not_gie_of_shifted_sign_sector_or_twoSided_sep
    kappa m hB hG hBg e hOrder ctx hω hT wordLetters hWordMem hWordEq
    H hH hd hn hk ρ hOut ?_
  intro f Ktilde hf hKh hKsq hKcomm hCmp hDecouple
  rcases hExit Q hQ hFixKer hUFix hVobs0 hQMat hQPop hWordNorm hTempNorm hDNorm hTNorm
      f Ktilde hf hKh hKsq hKcomm hCmp hDecouple with hNotNorm | ⟨hDec1, hDecm1⟩ | ⟨hBP1, hBPm1⟩
  · exact (ctx_false_of_T_not_mem_jointOrbitNormalizerSubgroup ctx Q wordLetters hWordMem
      hWordNorm hWordEq hNotNorm).elim
  · right; right
    intro v hv
    exact ⟨(signSectorShiftedChoi_isBlockPositive_iff_shiftedMarginPencilSector ctx H hH f 1).mp
        (isBlockPositive_of_isDecomposable hDec1) v hv,
      (signSectorShiftedChoi_isBlockPositive_iff_shiftedMarginPencilSector ctx H hH f (-1)).mp
        (isBlockPositive_of_isDecomposable hDecm1) v hv⟩
  · right; right
    intro v hv
    exact ⟨(signSectorShiftedChoi_isBlockPositive_iff_shiftedMarginPencilSector ctx H hH f 1).mp
        hBP1 v hv,
      (signSectorShiftedChoi_isBlockPositive_iff_shiftedMarginPencilSector ctx H hH f (-1)).mp
        hBPm1 v hv⟩

/-- **Unified Model-Level Master Return for `V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`:**
Extracts `(rest, e, ctx, wordLetters, temporalLetters)` internally via
`quantum_model_to_context_with_temporal_word`, builds the exact common reducing projector `Q = proj_N`,
and returns `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` with ZERO
`ω`-invertibility assumptions across arbitrary finite nonempty `B`. -/
theorem quantum_strict_b2_r1_model_not_gie_of_jointOrbit_or_choi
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
          ∀ (Q : Module.End ℂ (Gate (Fin rest))),
            IsHSOrthProj Q →
            (∀ X : BusMat (Fin rest), InQuantumShadowKernel ctx.ω.matrix ctx.T X →
              Q (ctx.ω.matrix ⊗ₖ X) = ctx.ω.matrix ⊗ₖ X) →
            (∀ A ∈ twoSidedInputSpan ctx, Q A = A) →
            (∀ O ∈ twoSidedObsSpan ctx, Q O = 0) →
            (∀ M : Matter, Q (M ⊗ₖ (1 : BusMat (Fin rest))) = 0) →
            (∀ j : Label (Fin rest), Q ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) = 0) →
            (∀ l ∈ wordLetters, IsJointOrbitNormalizer Q l.toMatrix) →
            (∀ l ∈ temporalLetters, IsJointOrbitNormalizer Q l.toMatrix) →
            IsJointOrbitNormalizer Q (sharedTemporalOp ctx.LA ctx.LB) →
            IsJointOrbitNormalizer Q ctx.T →
            ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
              (∀ i, f i = 1 ∨ f i = -1) →
              Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
              reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
                (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
              (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
              (¬ JointOrbitNormalizerSubgroup ctx Q ctx.T) ∨
              (IsDecomposable (signSectorShiftedChoi ctx H f 1) ∧
               IsDecomposable (signSectorShiftedChoi ctx H f (-1))) ∨
              (IsBlockPositive (signSectorShiftedChoi ctx H f 1) ∧
               IsBlockPositive (signSectorShiftedChoi ctx H f (-1)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters,
    hOrder, hω, hWordMem, hTempMem, hWordEq, hTempEq, hT, hOutEq⟩ :=
    quantum_model_to_context_with_temporal_word kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨H, hH, hd, hn, hk, hExit⟩ :=
    hStrict rest hrest e ctx wordLetters temporalLetters
      hOrder hω hWordMem hTempMem hWordEq hTempEq hT
  exact quantum_strict_b2_r1_all_bus_not_gie_of_jointOrbit_or_choi
    kappa m hB hG hBg e hOrder ctx hω hT wordLetters temporalLetters
    hWordMem hTempMem hWordEq H hH hd hn hk (m.point.mediator.reindex e) hOutEq.symm hExit

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1JointOrbitPTShift
