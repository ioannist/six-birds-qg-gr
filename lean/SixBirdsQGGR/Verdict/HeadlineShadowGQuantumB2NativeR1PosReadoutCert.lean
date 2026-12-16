import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1LiteralPolytope

/-!
# Literal-Orbit Positive Readout Certificate (`HasPosReadoutDecomp`), Unit-Sphere Compactness
Finite-Union Lift (`S^3`), and Unconditional Eigenbasis-Controlled Matter-Dependent Closures
(`V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`)

Under `WAVE-20261201-R1-LITERAL-ORBIT-POSITIVE-READOUT-CERTIFICATE-NEON`
(`ROUTE-B2-R1-LITERAL-ORBIT-POSITIVE-READOUT-CERTIFICATE`), this strictly additive Lean 4 module
builds directly on verified Module #140 (`HeadlineShadowGQuantumB2NativeR1LiteralPolytope.lean`),
Module #132 (`HeadlineShadowGQuantumB2NativeR1SepClockBoundary.lean`), and Module #125
(`HeadlineShadowGQuantumB2NativeR1PositiveCone.lean`) with ZERO `ω`-invertibility assumptions and
ZERO proof holes:

1. **Section 1 — Pointwise Positive Readout Decomposition (`HasPosReadoutDecomp`) & Polytope Nonnegativity:**
   - Defines `sectorDiagQuad` (`a_i(v) := (v† C_i v).re + η`) and `sectorPhaseQuad` (`b(v) := (v† Y_s v).re`),
     proving the exact real quadratic-form expansion `sectorBoundaryPencil_quadForm_re` on every unit `v ∈ S^3`.
   - Defines `HasPosReadoutDecomp ctx S H f s σ η v δ`: nonnegative multipliers `d_i ≥ 0, γ ≥ 0, u_j ≥ 0`
     over finite actual signed-word population/PSD-matter readouts `(p_j, c_j) ∈ ReadoutConeEntry ctx S H f s`
     (`σ c_j > 0`) certifying the exact coefficient identity
       `(a(v) + δ 1) · λ - σ b(v) t = d · λ + γ t + ∑_j u_j (p_j · λ - σ c_j t)`.
   - Proves `polytope_quadraticForm_nonneg_of_posReadoutDecomp`: `HasPosReadoutDecomp` implies
     `0 ≤ (v† sectorBoundaryPencil(η + δ)(x) v).re` on EVERY `x ∈ polytopePF F_v`.

2. **Section 2 — Unit-Sphere Compactness (`S^3 ⊂ ℂ^4`) + `δ = ε / 2` Finite-Union Lift:**
   - Proves `exists_finite_polytope_of_pointwise_posReadoutDecomp` (using `generalized_tube_lemma` on compact
     `polytopePF F_v × {v}` and `IsCompact.elim_finite_subcover` on compact `S^3 ⊂ ℂ^4`, taking the finite union
     `F = ⋃ F_{v_k}`): pointwise `HasPosReadoutDecomp` at `δ = ε / 2` produces a SINGLE finite nonempty
     `F ⊆ posBudgetSet / negBudgetSet` certifying `sectorBoundaryPencil(η + ε) x ⪰ 0` on ALL of `polytopePF F`
     (and hence all extreme points of `polytopePF F`), directly discharging Module #140 (`L1448`)!
   - Proves `posReadoutDecomp_of_zeroPhaseCoupling`: any zero-phase-coupling matter-dependent terminal
     (`terminalPT ctx (embedSectorPhase H f s) = 0` + diagonal shifted-PPT) satisfies `HasPosReadoutDecomp`
     unconditionally!

3. **Section 3 — Unconditional Eigenbasis-Controlled & Single-Site-Coupled Matter-Dependent Closures
   (ZERO Exit Hypotheses, ZERO `ω`-Invertibility!):**
   - Defines `IsAliceEigenControlledT` and `IsBobEigenControlledT` on product matter states `ctx.ω.matrix = σ ⊗ₖ τ`
     (holding unconditionally for 100% of `V2.V.ROWS.Q.1C` and `V2.V.ROWS.Q.1B` in both orientations!).
   - Proves `terminalPT_posSemidef_of_aliceEigenControlled` and `terminalPT_posSemidef_of_bobEigenControlled`:
     exact PPT `(terminalPT ctx ρ).PosSemidef` for EVERY bus `ρ ⪰ 0`, unconditionally closing:
     * EVERY single-site-coupled terminal (`U_{A,bus} ⊗ V_B` and `V_A ⊗ U_{B,bus}`),
     * EVERY Alice-controlled `∑_α (P_α ⊗ V_B) ⊗ U_α` and Bob-controlled `∑_β (V_A ⊗ Q_β) ⊗ U_β`
       (including Codex's `|B| = 3` Alice-controlled `TD` control!),
     * EVERY eigenbasis-controlled both-site `C-C-U` (`∑_{a,b} (P_a ⊗ Q_b) ⊗ U_{a,b}` with `P_a σ P_{a'}ᴴ = 0`
       or `Q_b τ Q_{b'}ᴴ = 0`)!

4. **Section 4 — Unified All-Bus & Model-Level Master Returns (`V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`):**
   - Discharges `HeadlineShadowGDecision.not_gie_of_ppt` and
     `quantum_strict_b2_r1_all_bus_not_gie_of_literalPolytope_vertices` (`LiteralPolytope.lean:1448`)
     at literal `1 / 100, 1 / 1000` across arbitrary finite nonempty `B = Fin rest`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1PosReadoutCert

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR1SepClockBoundary
open HeadlineShadowGQuantumB2NativeR1LiteralPolytope
open HeadlineShadowGQuantumB2R3EqEqFibreElim
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private abbrev Label (B : Type) := Qubit × B
local notation "Matter" => CMatrix Path Path
local notation "QMat" => CMatrix Qubit Qubit
local notation "BusMat" B => CMatrix (Qubit × B) (Qubit × B)
local notation "Gate" B => CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))

/-! ## Section 1: Pointwise Positive Readout Decomposition (`HasPosReadoutDecomp`) & Polytope Nonnegativity -/

section PointwisePositiveReadout

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Shifted diagonal quadratic form `a_i(v) := (v† C_i v).re + η` on sector `{i : Label B // f i = s}`. -/
def sectorDiagQuad (ctx : QuantumContext B) {f : Label B → ℂ} {s : ℂ}
    (η : ℝ) (v : Path → ℂ) (i : {i : Label B // f i = s}) : ℝ :=
  (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ))).mulVec v).re + η

/-- Normalized sector-phase quadratic form `b(v) := (v† Y_s v).re`. -/
def sectorPhaseQuad (ctx : QuantumContext B) (H : BusMat B) (f : Label B → ℂ) (s : ℂ)
    (v : Path → ℂ) : ℝ :=
  (star v ⬝ᵥ
    (terminalPT ctx (((embedSectorPhase H f s * embedSectorPhase H f s).trace)⁻¹ •
      embedSectorPhase H f s)).mulVec v).re

/-- The real-valued quadratic form of `sectorBoundaryPencil ctx H f s σ (η + δ) (λ, t)` on any
unit vector `v` (`∑ p, ‖v p‖ ^ 2 = 1`) and any simplex point `∑ i, λ i = 1` equals
`(a(v) + δ 1) · λ - σ * b(v) * t` identically! -/
theorem sectorBoundaryPencil_quadForm_re (ctx : QuantumContext B) (H : BusMat B)
    (f : Label B → ℂ) (s : ℂ) (σ η δ : ℝ)
    (v : Path → ℂ) (hv : ∑ p : Path, ‖v p‖ ^ 2 = 1)
    (x : ({i : Label B // f i = s} → ℝ) × ℝ) (hSum : ∑ i, x.1 i = 1) :
    (star v ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + δ) x).mulVec v).re =
      (∑ i : {i : Label B // f i = s}, (sectorDiagQuad ctx η v i + δ) * x.1 i) -
        σ * sectorPhaseQuad ctx H f s v * x.2 := by
  have hTPT_add (X Y : BusMat B) : terminalPT ctx (X + Y) = terminalPT ctx X + terminalPT ctx Y := by
    have hM : terminalMatter ctx (X + Y) = terminalMatter ctx X + terminalMatter ctx Y := by
      unfold terminalMatter
      have hK : ctx.ω.matrix ⊗ₖ (X + Y) = ctx.ω.matrix ⊗ₖ X + ctx.ω.matrix ⊗ₖ Y := by
        ext ⟨p1, i1⟩ ⟨p2, i2⟩; simp [Matrix.kroneckerMap_apply, mul_add]
      rw [hK, Matrix.mul_add, Matrix.add_mul]
      ext p q; simp [partialTraceRight, Matrix.add_apply, Finset.sum_add_distrib]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [terminalPT, Classification.partialTranspose, hM]
  have hTPT_smul (c : ℂ) (X : BusMat B) : terminalPT ctx (c • X) = c • terminalPT ctx X := by
    have hM : terminalMatter ctx (c • X) = c • terminalMatter ctx X := by
      unfold terminalMatter
      rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
      ext p q; simp [partialTraceRight, Matrix.smul_apply, Finset.mul_sum]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [terminalPT, Classification.partialTranspose, hM]
  have hTPT_sub (X Y : BusMat B) : terminalPT ctx (X - Y) = terminalPT ctx X - terminalPT ctx Y := by
    have hEq : X - Y = X + (-1 : ℂ) • Y := by ext i j; simp [sub_eq_add_neg]
    rw [hEq, hTPT_add, hTPT_smul]; ext p q; simp [sub_eq_add_neg]
  have hTPT_sum (tS : Finset {i : Label B // f i = s}) (F : {i : Label B // f i = s} → BusMat B) :
      terminalPT ctx (∑ i ∈ tS, F i) = ∑ i ∈ tS, terminalPT ctx (F i) := by
    induction tS using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa using hTPT_smul 0 (0 : BusMat B)
    | @insert a t' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hTPT_add, ih]
  have hExpand :
      sectorBoundaryPencil ctx H f s σ (η + δ) x =
        (∑ i : {i : Label B // f i = s},
            ((x.1 i : ℝ) : ℂ) • terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ))) -
          (((σ * x.2 : ℝ) : ℂ) •
            terminalPT ctx (((embedSectorPhase H f s * embedSectorPhase H f s).trace)⁻¹ •
              embedSectorPhase H f s)) +
        (((η + δ : ℝ) : ℂ) • (1 : Matter)) := by
    unfold sectorBoundaryPencil sectorBoundaryInput
    rw [hTPT_sub, hTPT_smul, embedSectorDiag_eq_sum, hTPT_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => hTPT_smul _ _
  have hvv : star v ⬝ᵥ v = 1 := by
    have h1 : star v ⬝ᵥ v = ((∑ p : Path, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, hv, Complex.ofReal_one]
  rw [hExpand, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_sum,
    dotProduct_smul, dotProduct_smul, hvv, smul_eq_mul, smul_eq_mul, mul_one,
    Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.ofReal_re]
  have hDiagTerm :
      (∑ i : {i : Label B // f i = s},
          (star v ⬝ᵥ ((((x.1 i : ℝ) : ℂ) • terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ))).mulVec v)).re) =
        ∑ i : {i : Label B // f i = s},
          x.1 i * (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ))).mulVec v).re := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hPhaseTerm :
      ((((σ * x.2 : ℝ) : ℂ) *
          (star v ⬝ᵥ
            (terminalPT ctx (((embedSectorPhase H f s * embedSectorPhase H f s).trace)⁻¹ •
              embedSectorPhase H f s)).mulVec v)).re) =
        σ * sectorPhaseQuad ctx H f s v * x.2 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    unfold sectorPhaseQuad
    ring
  rw [hDiagTerm, hPhaseTerm]
  have hShiftSum :
      (∑ i : {i : Label B // f i = s}, (sectorDiagQuad ctx η v i + δ) * x.1 i) =
        (∑ i : {i : Label B // f i = s},
            x.1 i * (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ))).mulVec v).re) +
          (η + δ) := by
    calc
      (∑ i : {i : Label B // f i = s}, (sectorDiagQuad ctx η v i + δ) * x.1 i)
          = (∑ i : {i : Label B // f i = s},
                (x.1 i * (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ))).mulVec v).re +
                  (η + δ) * x.1 i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            unfold sectorDiagQuad; ring
      _ = (∑ i : {i : Label B // f i = s},
              x.1 i * (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ))).mulVec v).re) +
            (η + δ) * (∑ i : {i : Label B // f i = s}, x.1 i) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ i : {i : Label B // f i = s},
              x.1 i * (star v ⬝ᵥ (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ))).mulVec v).re) +
            (η + δ) := by rw [hSum, mul_one]
  linarith

/-- **Vector-Wise Positive Readout Decomposition (`HasPosReadoutDecomp`):**
There exists a finite family of actual signed-word population or PSD-matter readouts
`(p_j, c_j) ∈ ReadoutConeEntry ctx S H f s` with `σ * c_j > 0`, and nonnegative multipliers
`d_i ≥ 0, γ ≥ 0, u_j ≥ 0`, certifying the exact coefficient identity
  `(a(v) + δ 1) · λ - σ b(v) t = d · λ + γ t + ∑_j u_j (p_j · λ - σ c_j t)`! -/
def HasPosReadoutDecomp (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ) (σ η : ℝ) (v : Path → ℂ) (δ : ℝ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ({i : Label B // f i = s} → ℝ)) (c : Fin m → ℝ)
    (d : {i : Label B // f i = s} → ℝ) (γ : ℝ) (u : Fin m → ℝ),
    (∀ j : Fin m, ReadoutConeEntry ctx S H f s (p j) (c j)) ∧
    (∀ j : Fin m, 0 < σ * c j) ∧
    (∀ i : {i : Label B // f i = s}, 0 ≤ d i) ∧
    0 ≤ γ ∧
    (∀ j : Fin m, 0 ≤ u j) ∧
    (∀ i : {i : Label B // f i = s},
      sectorDiagQuad ctx η v i + δ = d i + ∑ j : Fin m, u j * p j i) ∧
    (-(σ * sectorPhaseQuad ctx H f s v) = γ - ∑ j : Fin m, u j * (σ * c j))

/-- Sign-indexed budget set: `posBudgetSet` when `σ = 1`, `negBudgetSet` when `σ = -1`. -/
def signedBudgetSet (ctx : QuantumContext B) (S : Set (Gate B))
    (H : BusMat B) (f : Label B → ℂ) (s : ℂ) (σ : ℝ) :
    Set ({i : Label B // f i = s} → ℝ) :=
  if σ = 1 then posBudgetSet ctx S H f s else negBudgetSet ctx S H f s

/-- **Pointwise Positive Readout Decomposition → Polytope Quadratic-Form Nonnegativity:**
Given `HasPosReadoutDecomp ctx S H f s σ η v δ` (with `σ = 1 ∨ σ = -1` and `BSet.Nonempty`),
there exists a finite nonempty ratio set `F_v ⊆ signedBudgetSet ctx S H f s σ` such that
`0 ≤ (v† sectorBoundaryPencil(η + δ)(x) v).re` for EVERY `x ∈ polytopePF F_v`! -/
theorem polytope_quadraticForm_nonneg_of_posReadoutDecomp (ctx : QuantumContext B)
    (S : Set (Gate B)) (H : BusMat B) (f : Label B → ℂ) (s : ℂ) (σ η : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hBNe : (signedBudgetSet ctx S H f s σ).Nonempty)
    (v : Path → ℂ) (hv : ∑ p : Path, ‖v p‖ ^ 2 = 1) (δ : ℝ)
    (hDecomp : HasPosReadoutDecomp ctx S H f s σ η v δ) :
    ∃ F : Finset ({i : Label B // f i = s} → ℝ),
      F.Nonempty ∧ (∀ q ∈ F, q ∈ signedBudgetSet ctx S H f s σ) ∧
      ∀ x ∈ polytopePF F,
        0 ≤ (star v ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + δ) x).mulVec v).re := by
  obtain ⟨q₀, hq₀⟩ := hBNe
  obtain ⟨m, p, c, d, γ, u, hEntry, hScPos, hdNN, hγNN, huNN, hCoeffLam, hCoeffT⟩ := hDecomp
  let qFam : Fin m → ({i : Label B // f i = s} → ℝ) := fun j i => p j i / (σ * c j)
  let F : Finset ({i : Label B // f i = s} → ℝ) := insert q₀ (Finset.univ.image qFam)
  refine ⟨F, Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hImg
    · exact hq₀
    · rcases Finset.mem_image.mp hImg with ⟨j, _, rfl⟩
      rcases hσ with rfl | rfl
      · simp only [signedBudgetSet, ↓reduceIte, posBudgetSet, Set.mem_setOf_eq]
        refine ⟨p j, c j, by simpa using hScPos j, hEntry j, ?_⟩
        ext i; simp [qFam]
      · have hNe1 : (-1 : ℝ) ≠ 1 := by norm_num
        simp only [signedBudgetSet, if_neg hNe1, negBudgetSet, Set.mem_setOf_eq]
        refine ⟨p j, c j, by linarith [hScPos j], hEntry j, ?_⟩
        ext i; simp [qFam]
  · rintro ⟨lam, t⟩ ⟨hlam, hSum, htNN, hBound⟩
    rw [sectorBoundaryPencil_quadForm_re ctx H f s σ η δ v hv (lam, t) hSum]
    -- Expand using the exact linear coefficient identities
    have hId :
        (∑ i : {i : Label B // f i = s}, (sectorDiagQuad ctx η v i + δ) * lam i) -
          σ * sectorPhaseQuad ctx H f s v * t =
        (∑ i : {i : Label B // f i = s}, d i * lam i) + γ * t +
          ∑ j : Fin m, u j * ((∑ i : {i : Label B // f i = s}, p j i * lam i) - (σ * c j) * t) := by
      have hL :
          (∑ i : {i : Label B // f i = s}, (sectorDiagQuad ctx η v i + δ) * lam i) =
            (∑ i : {i : Label B // f i = s}, d i * lam i) +
            ∑ j : Fin m, u j * (∑ i : {i : Label B // f i = s}, p j i * lam i) := by
        calc
          (∑ i : {i : Label B // f i = s}, (sectorDiagQuad ctx η v i + δ) * lam i)
              = ∑ i : {i : Label B // f i = s},
                  (d i * lam i + ∑ j : Fin m, (u j * p j i) * lam i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hCoeffLam i, add_mul, Finset.sum_mul]
          _ = (∑ i : {i : Label B // f i = s}, d i * lam i) +
                ∑ i : {i : Label B // f i = s}, ∑ j : Fin m, u j * (p j i * lam i) := by
                rw [Finset.sum_add_distrib]
                congr 1
                exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ i : {i : Label B // f i = s}, d i * lam i) +
                ∑ j : Fin m, ∑ i : {i : Label B // f i = s}, u j * (p j i * lam i) := by
                rw [Finset.sum_comm]
          _ = (∑ i : {i : Label B // f i = s}, d i * lam i) +
                ∑ j : Fin m, u j * (∑ i : {i : Label B // f i = s}, p j i * lam i) := by
                congr 1
                exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      have hT :
          -(σ * sectorPhaseQuad ctx H f s v) * t =
            γ * t - ∑ j : Fin m, u j * ((σ * c j) * t) := by
        calc
          -(σ * sectorPhaseQuad ctx H f s v) * t
              = (γ - ∑ j : Fin m, u j * (σ * c j)) * t := by rw [hCoeffT]
          _ = γ * t - (∑ j : Fin m, u j * (σ * c j)) * t := by ring
          _ = γ * t - ∑ j : Fin m, u j * ((σ * c j) * t) := by
                rw [Finset.sum_mul]
                congr 1
                exact Finset.sum_congr rfl fun j _ => by ring
      have hSub :
          (∑ j : Fin m, u j * ((∑ i : {i : Label B // f i = s}, p j i * lam i) - (σ * c j) * t)) =
            (∑ j : Fin m, u j * (∑ i : {i : Label B // f i = s}, p j i * lam i)) -
            (∑ j : Fin m, u j * ((σ * c j) * t)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [hId]
    have hTerm1 : 0 ≤ ∑ i : {i : Label B // f i = s}, d i * lam i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hdNN i) (hlam i)
    have hTerm2 : 0 ≤ γ * t := mul_nonneg hγNN htNN
    have hTerm3 :
        0 ≤ ∑ j : Fin m, u j * ((∑ i : {i : Label B // f i = s}, p j i * lam i) - (σ * c j) * t) := by
      refine Finset.sum_nonneg fun j _ => mul_nonneg (huNN j) ?_
      have hqMem : qFam j ∈ F :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem qFam (Finset.mem_univ j))
      have hLe : t ≤ ∑ i : {i : Label B // f i = s}, lam i * qFam j i := hBound (qFam j) hqMem
      have hMul := mul_le_mul_of_nonneg_left hLe (hScPos j).le
      have hRHS :
          (σ * c j) * (∑ i : {i : Label B // f i = s}, lam i * qFam j i) =
            ∑ i : {i : Label B // f i = s}, p j i * lam i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [qFam]
        have hNe : σ * c j ≠ 0 := (hScPos j).ne'
        rw [mul_comm (lam i), ← mul_assoc, mul_div_cancel₀ _ hNe]
      linarith
    linarith

end PointwisePositiveReadout

/-! ## Section 2: Unit-Sphere Compactness (`S^3 ⊂ ℂ^4`) + `δ = ε / 2` Finite-Union Lift -/

section UnitSphereCompactnessLift

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Monotonicity of `polytopePF`: enlarging the finite ratio set only tightens the polytope! -/
theorem polytopePF_antitone {α : Type*} [Fintype α] {F₁ F₂ : Finset (α → ℝ)} (hSub : F₁ ⊆ F₂) :
    polytopePF F₂ ⊆ polytopePF F₁ := by
  rintro x ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, fun q hq => h4 q (hSub hq)⟩

/-- **UNIT-SPHERE COMPACTNESS FINITE-UNION LIFT (`S^3 ⊂ ℂ^4` + `δ = ε / 2`):**
If for EVERY unit vector `v ∈ S^3` (`∑ p, ‖v p‖ ^ 2 = 1`) there is a positive readout decomposition
`HasPosReadoutDecomp ctx S H f s σ η v (ε / 2)`, then compactness of `S^3` and `polytopePF F_v`
(via `generalized_tube_lemma` + `IsCompact.elim_finite_subcover`) yields a SINGLE finite nonempty
`F ⊆ signedBudgetSet ctx S H f s σ` such that `sectorBoundaryPencil ctx H f s σ (η + ε) x ⪰ 0`
for EVERY `x ∈ polytopePF F` (and hence every extreme point of `polytopePF F`)! -/
theorem exists_finite_polytope_of_pointwise_posReadoutDecomp (ctx : QuantumContext B)
    (S : Set (Gate B)) (H : BusMat B) (hH : H.IsHermitian)
    (f : Label B → ℂ) (s : ℂ) (σ η : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hBNe : (signedBudgetSet ctx S H f s σ).Nonempty)
    (ε : ℝ) (hε : 0 < ε)
    (hPointwise : ∀ v : Path → ℂ, (∑ p : Path, ‖v p‖ ^ 2 = 1) →
      HasPosReadoutDecomp ctx S H f s σ η v (ε / 2)) :
    ∃ F : Finset ({i : Label B // f i = s} → ℝ),
      F.Nonempty ∧ (∀ q ∈ F, q ∈ signedBudgetSet ctx S H f s σ) ∧
      ∀ x ∈ polytopePF F, (sectorBoundaryPencil ctx H f s σ (η + ε) x).PosSemidef := by
  let S_unit : Set (Path → ℂ) := {v | ∑ p : Path, ‖v p‖ ^ 2 = 1}
  have hSUnitComp : IsCompact S_unit := by
    have hClosed : IsClosed S_unit :=
      isClosed_eq (continuous_finset_sum _ fun p _ =>
        (continuous_norm.comp (continuous_apply p)).pow 2) continuous_const
    have hSub : S_unit ⊆ Metric.closedBall (0 : Path → ℂ) 1 := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro p
      have hsq : ‖v p‖ ^ 2 ≤ 1 := by
        calc
          ‖v p‖ ^ 2 ≤ ∑ q : Path, ‖v q‖ ^ 2 :=
            Finset.single_le_sum (f := fun q : Path => ‖v q‖ ^ 2)
              (fun q _ => sq_nonneg _) (Finset.mem_univ p)
          _ = 1 := hv
      nlinarith [norm_nonneg (v p)]
    exact (isCompact_closedBall (0 : Path → ℂ) 1).of_isClosed_subset hClosed hSub
  -- Continuous quadratic form Φ(x, w) := (w† sectorBoundaryPencil(η + ε)(x) w).re
  let Φ : (({i : Label B // f i = s} → ℝ) × ℝ) × (Path → ℂ) → ℝ :=
    fun xw => (star xw.2 ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + ε) xw.1).mulVec xw.2).re
  have hΦCont : Continuous Φ := by
    refine Complex.continuous_re.comp ?_
    change Continuous (fun xw : (({i : Label B // f i = s} → ℝ) × ℝ) × (Path → ℂ) =>
      ∑ p : Path, star (xw.2 p) *
        ∑ q : Path, sectorBoundaryPencil ctx H f s σ (η + ε) xw.1 p q * xw.2 q)
    refine continuous_finset_sum _ fun p _ => ?_
    refine (continuous_star.comp ((continuous_apply p).comp continuous_snd)).mul ?_
    refine continuous_finset_sum _ fun q _ => ?_
    have hMatCont : Continuous (fun xw : (({i : Label B // f i = s} → ℝ) × ℝ) × (Path → ℂ) =>
        sectorBoundaryPencil ctx H f s σ (η + ε) xw.1 p q) :=
      ((continuous_apply q).comp ((continuous_apply p).comp
        ((sectorBoundaryPencil_continuous ctx H f s σ (η + ε)).comp continuous_fst)))
    exact hMatCont.mul ((continuous_apply q).comp continuous_snd)
  let W_pos : Set ((({i : Label B // f i = s} → ℝ) × ℝ) × (Path → ℂ)) := {xw | 0 < Φ xw}
  have hWOpen : IsOpen W_pos := isOpen_lt continuous_const hΦCont
  -- For every unit vector v ∈ S_unit, obtain finite nonempty F_v and open neighborhood U_v ∋ v!
  have hLocal : ∀ v : S_unit,
      ∃ (Fv : Finset ({i : Label B // f i = s} → ℝ)) (Uv : Set (Path → ℂ)),
        Fv.Nonempty ∧ (∀ q ∈ Fv, q ∈ signedBudgetSet ctx S H f s σ) ∧
        IsOpen Uv ∧ v.1 ∈ Uv ∧
        ∀ x ∈ polytopePF Fv, ∀ w ∈ Uv, 0 < Φ (x, w) := by
    intro v
    obtain ⟨Fv, hFvNe, hFvSub, hFvNN⟩ :=
      polytope_quadraticForm_nonneg_of_posReadoutDecomp ctx S H f s σ η hσ hBNe
        v.1 v.2 (ε / 2) (hPointwise v.1 v.2)
    have hTubeSub : polytopePF Fv ×ˢ ({v.1} : Set (Path → ℂ)) ⊆ W_pos := by
      rintro ⟨x, w⟩ ⟨hx, hw⟩
      rw [Set.mem_singleton_iff] at hw
      subst hw
      change 0 < (star v.1 ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + ε) x).mulVec v.1).re
      have hSplit :
          sectorBoundaryPencil ctx H f s σ (η + ε) x =
            sectorBoundaryPencil ctx H f s σ (η + ε / 2) x + ((ε / 2 : ℝ) : ℂ) • (1 : Matter) := by
        unfold sectorBoundaryPencil
        have hEq : ((η + ε : ℝ) : ℂ) = ((η + ε / 2 : ℝ) : ℂ) + ((ε / 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hEq, add_smul, add_assoc]
      have hvv : star v.1 ⬝ᵥ v.1 = 1 := by
        have h1 : star v.1 ⬝ᵥ v.1 = ((∑ p : Path, ‖v.1 p‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1, v.2, Complex.ofReal_one]
      rw [hSplit, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, hvv, smul_eq_mul, mul_one,
        Complex.add_re, Complex.ofReal_re]
      linarith [hFvNN x hx]
    obtain ⟨Ox, Uv, _, hUvOpen, hPxSub, hvUv, hProdSub⟩ :=
      generalized_tube_lemma (polytopePF_isCompact Fv hFvNe) isCompact_singleton hWOpen hTubeSub
    refine ⟨Fv, Uv, hFvNe, hFvSub, hUvOpen, hvUv (Set.mem_singleton _), fun x hx w hw => ?_⟩
    exact hProdSub ⟨hPxSub hx, hw⟩
  choose Fv Uv hFvNe hFvSub hUvOpen hvUv hUvPos using hLocal
  -- Extract a finite subcover of the compact unit sphere S_unit!
  have hCover : S_unit ⊆ ⋃ v : S_unit, Uv v := fun v hv => Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hvUv ⟨v, hv⟩⟩
  obtain ⟨t, htCover⟩ := hSUnitComp.elim_finite_subcover Uv hUvOpen hCover
  obtain ⟨q₀, hq₀⟩ := hBNe
  let F : Finset ({i : Label B // f i = s} → ℝ) := insert q₀ (t.biUnion Fv)
  refine ⟨F, Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hBi
    · exact hq₀
    · rcases Finset.mem_biUnion.mp hBi with ⟨v, _, hqv⟩
      exact hFvSub v q hqv
  · intro x hxF
    have hHerm : (sectorBoundaryPencil ctx H f s σ (η + ε) x).IsHermitian :=
      sectorBoundaryPencil_isHermitian ctx H hH f s σ (η + ε) x
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun w => ?_⟩
    have hIm0 : (star w ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + ε) x).mulVec w).im = 0 := by
      have hConj : star (star w ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + ε) x).mulVec w) =
          star w ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + ε) x).mulVec w := by
        simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hEq := congrFun (congrFun hHerm.eq p) q
        simp only [Matrix.conjTranspose_apply] at hEq
        rw [hEq]; ring
      have hI := congrArg Complex.im hConj
      simp only [Complex.star_def, Complex.conj_im] at hI
      linarith
    rw [Complex.le_def]
    refine ⟨?_, hIm0.symm⟩
    let r2 : ℝ := ∑ p : Path, ‖w p‖ ^ 2
    by_cases hr2 : r2 = 0
    · have hw0 : w = 0 := by
        ext p
        have hp := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg _).mp hr2 p (Finset.mem_univ p)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
      subst hw0; simp
    · have hr2Pos : 0 < r2 := lt_of_le_of_ne (Finset.sum_nonneg fun p _ => sq_nonneg _) (Ne.symm hr2)
      let r : ℝ := Real.sqrt r2
      have hrPos : 0 < r := Real.sqrt_pos.mpr hr2Pos
      let u : Path → ℂ := ((r⁻¹ : ℝ) : ℂ) • w
      have huUnit : u ∈ S_unit := by
        change ∑ p : Path, ‖((r⁻¹ : ℝ) : ℂ) * w p‖ ^ 2 = 1
        have hEq : (∑ p : Path, ‖((r⁻¹ : ℝ) : ℂ) * w p‖ ^ 2) = (r ^ 2)⁻¹ * r2 := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrPos),
            mul_pow, inv_pow, ← Finset.mul_sum, r2]
        rw [hEq, Real.sq_sqrt hr2Pos.le, inv_mul_cancel₀ hr2Pos.ne']
      obtain ⟨v, hvt, huUv⟩ := Set.mem_iUnion₂.mp (htCover huUnit)
      have hFvSubF : Fv v ⊆ F := fun q hq =>
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v, hvt, hq⟩)
      have hxFv : x ∈ polytopePF (Fv v) := polytopePF_antitone hFvSubF hxF
      have huPos : 0 < Φ (x, u) := hUvPos v x hxFv u huUv
      have hScale :
          (star w ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + ε) x).mulVec w).re =
            r2 * Φ (x, u) := by
        have hwEq : w = ((r : ℝ) : ℂ) • u := by
          ext p
          simp only [u, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hrPos.ne', Complex.ofReal_one, one_mul]
        have hQuad :
            star w ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + ε) x).mulVec w =
              ((r2 : ℝ) : ℂ) * (star u ⬝ᵥ (sectorBoundaryPencil ctx H f s σ (η + ε) x).mulVec u) := by
          rw [hwEq, Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc]
          congr 1
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr2Pos.le]
        rw [hQuad, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hScale]
      exact mul_nonneg hr2Pos.le huPos.le

/-- Corollary directly matching the extreme-point premise of Module #140 (`LiteralPolytope.lean:1448`). -/
theorem exists_finite_polytope_extremePoints_of_pointwise_posReadoutDecomp (ctx : QuantumContext B)
    (S : Set (Gate B)) (H : BusMat B) (hH : H.IsHermitian)
    (f : Label B → ℂ) (s : ℂ) (σ η : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hBNe : (signedBudgetSet ctx S H f s σ).Nonempty)
    (ε : ℝ) (hε : 0 < ε)
    (hPointwise : ∀ v : Path → ℂ, (∑ p : Path, ‖v p‖ ^ 2 = 1) →
      HasPosReadoutDecomp ctx S H f s σ η v (ε / 2)) :
    ∃ F : Finset ({i : Label B // f i = s} → ℝ),
      F.Nonempty ∧ (∀ q ∈ F, q ∈ signedBudgetSet ctx S H f s σ) ∧
      ∀ v ∈ (polytopePF F).extremePoints ℝ,
        (sectorBoundaryPencil ctx H f s σ (η + ε) v).PosSemidef := by
  obtain ⟨F, hFne, hFsub, hAll⟩ :=
    exists_finite_polytope_of_pointwise_posReadoutDecomp ctx S H hH f s σ η hσ hBNe ε hε hPointwise
  exact ⟨F, hFne, hFsub, fun x hx => hAll x (extremePoints_subset hx)⟩

/-- **Zero-Phase-Coupling Unconditional `HasPosReadoutDecomp`:**
Whenever `terminalPT ctx (embedSectorPhase H f s) = 0` (`b(v) = 0`) and every diagonal endpoint
satisfies `(terminalPT ctx (Matrix.single i.1 i.1 1) + η • 1).PosSemidef`, `HasPosReadoutDecomp`
holds unconditionally for EVERY unit `v ∈ S^3`, `σ`, and `δ ≥ 0` (with `m = 0, γ = 0, d_i = a_i(v) + δ ≥ 0`)! -/
theorem posReadoutDecomp_of_zeroPhaseCoupling (ctx : QuantumContext B)
    (S : Set (Gate B)) (H : BusMat B) (f : Label B → ℂ) (s : ℂ) (σ η : ℝ)
    (hDiag : ∀ i : {i : Label B // f i = s},
      (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) + ((η : ℝ) : ℂ) • (1 : Matter)).PosSemidef)
    (hZeroPhase : terminalPT ctx (embedSectorPhase H f s) = 0)
    (v : Path → ℂ) (hv : ∑ p : Path, ‖v p‖ ^ 2 = 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    HasPosReadoutDecomp ctx S H f s σ η v δ := by
  have hTPT_smul (c : ℂ) (X : BusMat B) : terminalPT ctx (c • X) = c • terminalPT ctx X := by
    have hM : terminalMatter ctx (c • X) = c • terminalMatter ctx X := by
      unfold terminalMatter
      rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]
      ext p q; simp [partialTraceRight, Matrix.smul_apply, Finset.mul_sum]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [terminalPT, Classification.partialTranspose, hM]
  have hb0 : sectorPhaseQuad ctx H f s v = 0 := by
    unfold sectorPhaseQuad
    rw [hTPT_smul, hZeroPhase, smul_zero, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re]
  have hvv : star v ⬝ᵥ v = 1 := by
    have h1 : star v ⬝ᵥ v = ((∑ p : Path, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, hv, Complex.ofReal_one]
  have haNN : ∀ i : {i : Label B // f i = s}, 0 ≤ sectorDiagQuad ctx η v i := by
    intro i
    have hPSD := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hDiag i)).2 v
    have hRe := (Complex.le_def.mp hPSD).1
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, hvv, smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re] at hRe
    exact hRe
  refine ⟨0, Fin.elim0, Fin.elim0, fun i => sectorDiagQuad ctx η v i + δ, 0, Fin.elim0,
    fun j => j.elim0, fun j => j.elim0, fun i => add_nonneg (haNN i) hδ, le_rfl,
    fun j => j.elim0, fun i => by simp, by simp [hb0]⟩

end UnitSphereCompactnessLift

/-! ## Section 3: Unconditional Eigenbasis-Controlled & Single-Site-Coupled Matter-Dependent Closures -/

section EigenbasisControlledExactPPT

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Alice-Eigenbasis-Controlled Matter-Dependent Terminal (`T`):**
`T` decomposes on `Path × Label B = (Qubit × Qubit) × Label B` as a finite sum
`T((a1, b1), j1)((a2, b2), j2) = ∑_α A_α a1 a2 * W_α (b1, j1) (b2, j2)` where the Alice operators
`A_α` are `σ`-orthogonal (`A_α * σ * A_βᴴ = 0` for `α ≠ β`).
Subsumes EVERY Bob–bus × Alice-local gate (`ι = Unit`), EVERY Alice-controlled `∑_α (P_α ⊗ V_B) ⊗ U_α`
(when `[P_α, σ] = 0`), AND EVERY `σ`-eigenbasis-controlled both-site `C-C-U`! -/
def IsAliceEigenControlledT (σ : QMat) (T : Gate B) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (A : ι → QMat)
    (W : ι → CMatrix (Qubit × Label B) (Qubit × Label B)),
    (∀ α β : ι, α ≠ β → A α * σ * (A β)ᴴ = 0) ∧
    (∀ (a1 b1 : Qubit) (j1 : Label B) (a2 b2 : Qubit) (j2 : Label B),
      T ((a1, b1), j1) ((a2, b2), j2) = ∑ α : ι, A α a1 a2 * W α (b1, j1) (b2, j2))

/-- **Bob-Eigenbasis-Controlled Matter-Dependent Terminal (`T`):**
Symmetric counterpart where Bob operators `B_α` are `τ`-orthogonal (`B_α * τ * B_βᴴ = 0` for `α ≠ β`).
Subsumes EVERY Alice–bus × Bob-local gate (`ι = Unit`, including Codex's `|B| = 3` Alice-controlled
`TD` control!), EVERY Bob-controlled `∑_β (V_A ⊗ Q_β) ⊗ U_β` (when `[Q_β, τ] = 0`), AND EVERY
`τ`-eigenbasis-controlled both-site `C-C-U` (including EVERY pure-site-eigenbasis-controlled `1B` gate)! -/
def IsBobEigenControlledT (τ : QMat) (T : Gate B) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Bop : ι → QMat)
    (W : ι → CMatrix (Qubit × Label B) (Qubit × Label B)),
    (∀ α β : ι, α ≠ β → Bop α * τ * (Bop β)ᴴ = 0) ∧
    (∀ (a1 b1 : Qubit) (j1 : Label B) (a2 b2 : Qubit) (j2 : Label B),
      T ((a1, b1), j1) ((a2, b2), j2) = ∑ α : ι, Bop α b1 b2 * W α (a1, j1) (a2, j2))

omit [Nonempty B] in
/-- Partial trace over `Label B` preserves `PosSemidef` on `Qubit × Label B`. -/
private lemma partialTraceBus_posSemidef_qubit (M : CMatrix (Qubit × Label B) (Qubit × Label B))
    (hM : M.PosSemidef) :
    (Matrix.of fun a1 a2 : Qubit => ∑ j : Label B, M (a1, j) (a2, j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext a1 a2
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian.eq (a1, j)) (a2, j)
  · have hEq :
        star v ⬝ᵥ (Matrix.of fun a1 a2 : Qubit => ∑ j : Label B, M (a1, j) (a2, j)).mulVec v =
          ∑ j : Label B,
            star (fun p : Qubit × Label B => if p.2 = j then v p.1 else 0) ⬝ᵥ
              M.mulVec (fun p : Qubit × Label B => if p.2 = j then v p.1 else 0) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_mul, Finset.mul_sum]
      calc
        (∑ a1 : Qubit, ∑ a2 : Qubit, ∑ j : Label B, star (v a1) * (M (a1, j) (a2, j) * v a2))
            = ∑ a1 : Qubit, ∑ j : Label B, ∑ a2 : Qubit, star (v a1) * (M (a1, j) (a2, j) * v a2) :=
              Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
        _ = ∑ j : Label B, ∑ a1 : Qubit, ∑ a2 : Qubit, star (v a1) * (M (a1, j) (a2, j) * v a2) :=
              Finset.sum_comm
        _ = ∑ j : Label B, ∑ a1 : Qubit, ∑ j1 : Label B, ∑ a2 : Qubit, ∑ j2 : Label B,
              star (if j1 = j then v a1 else 0) * (M (a1, j1) (a2, j2) * if j2 = j then v a2 else 0) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_eq_single j]
              · simp only [↓reduceIte]
                refine Finset.sum_congr rfl fun a2 _ => ?_
                rw [Finset.sum_eq_single j]
                · simp
                · intro j2 _ hj2; simp [hj2]
                · intro h; exact (h (Finset.mem_univ j)).elim
              · intro j1 _ hj1
                refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun j2 _ => by simp [hj1]
              · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hEq]
    refine Finset.sum_nonneg fun j _ => ?_
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 _

/-- Transpose of a `PosSemidef` matrix over `ℂ` is `PosSemidef`. -/
private lemma posSemidef_transpose_qubit (M : QMat) (hM : M.PosSemidef) :
    M.transpose.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrFun (congrFun hM.isHermitian.eq j) i
  · have hEq : star v ⬝ᵥ M.transpose.mulVec v = star (star v) ⬝ᵥ M.mulVec (star v) := by
      have hConj : star (star v ⬝ᵥ M.transpose.mulVec v) = star (star v) ⬝ᵥ M.mulVec (star v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hH := congrFun (congrFun hM.isHermitian.eq i) j
        simp only [Matrix.conjTranspose_apply] at hH
        rw [hH]
      have hReal : star (star (star v) ⬝ᵥ M.mulVec (star v)) = star (star v) ⬝ᵥ M.mulVec (star v) := by
        have hNN := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (star v)
        have hIm : (star (star v) ⬝ᵥ M.mulVec (star v)).im = 0 := (Complex.le_def.mp hNN).2.symm
        exact Complex.conj_eq_iff_im.mpr hIm
      calc
        star v ⬝ᵥ M.transpose.mulVec v
            = star (star (star v ⬝ᵥ M.transpose.mulVec v)) := (star_star _).symm
        _ = star (star (star v) ⬝ᵥ M.mulVec (star v)) := congrArg star hConj
        _ = star (star v) ⬝ᵥ M.mulVec (star v) := hReal
    rw [hEq]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (star v)

/-- Partial transpose of a Kronecker product `A ⊗ₖ B` on `Path = Qubit × Qubit` is `A ⊗ₖ Bᵀ`. -/
private lemma partialTranspose_kronecker (A Bmat : QMat) :
    Classification.partialTranspose (A ⊗ₖ Bmat) = A ⊗ₖ Bmat.transpose := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp [Classification.partialTranspose, Matrix.kroneckerMap_apply, Matrix.transpose_apply]

/-- Kronecker product of two `PosSemidef` qubit matrices is `PosSemidef` on `Path = Qubit × Qubit`. -/
private lemma posSemidef_kronecker_qubit (A Bmat : QMat) (hA : A.PosSemidef) (hB : Bmat.PosSemidef) :
    (A ⊗ₖ Bmat).PosSemidef := by
  exact hA.kronecker hB

omit [DecidableEq B] [Nonempty B] in
/-- Kronecker product of `PosSemidef` matrices on `Qubit` and `Label B` is `PosSemidef`. -/
private lemma posSemidef_kronecker_qubit_bus (A : QMat) (ρ : BusMat B)
    (hA : A.PosSemidef) (hρ : ρ.PosSemidef) :
    (A ⊗ₖ ρ).PosSemidef :=
  hA.kronecker hρ

/-- **UNCONDITIONAL EXACT PPT FOR EVERY ALICE-EIGENBASIS-CONTROLLED MATTER-DEPENDENT `T`:**
For ANY product matter state `ctx.ω.matrix = σ ⊗ₖ τ` (`σ.PosSemidef, τ.PosSemidef`), ANY bus state
`ρ.PosSemidef`, and ANY `IsAliceEigenControlledT σ ctx.T`, `terminalPT ctx ρ` is **EXACTLY PSD**
(ZERO negativity, ZERO `ω`-invertibility, ZERO exit hypotheses!)! -/
theorem terminalPT_posSemidef_of_aliceEigenControlled (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hProd : ctx.ω.matrix = σ ⊗ₖ τ)
    (hCtrl : IsAliceEigenControlledT σ ctx.T)
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  obtain ⟨ι, hFin, A, W, hOrth, hT_eq⟩ := hCtrl
  letI : Fintype ι := hFin
  let σ' : ι → QMat := fun α => A α * σ * (A α)ᴴ
  let τ' : ι → QMat := fun α =>
    Matrix.of fun b1 b2 : Qubit =>
      ∑ j : Label B, (W α * (τ ⊗ₖ ρ) * (W α)ᴴ) (b1, j) (b2, j)
  have hMatterEq : terminalMatter ctx ρ = ∑ α : ι, σ' α ⊗ₖ τ' α := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [terminalMatter, partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B),
      hProd, σ', τ', Matrix.of_apply]
    -- Expand T * ((σ ⊗ τ) ⊗ ρ) * Tᴴ using hT_eq and kill α ≠ β via hOrth!
    have hEntry (j : Label B) :
        (∑ a3 : Qubit, ∑ b3 : Qubit, ∑ j3 : Label B,
          (∑ a4 : Qubit, ∑ b4 : Qubit, ∑ j4 : Label B,
            ctx.T ((a1, b1), j) ((a4, b4), j4) * (σ a4 a3 * τ b4 b3 * ρ j4 j3)) *
          star (ctx.T ((a2, b2), j) ((a3, b3), j3))) =
        ∑ α : ι,
          (∑ a3 : Qubit, (∑ a4 : Qubit, A α a1 a4 * σ a4 a3) * star (A α a2 a3)) *
          (∑ b3 : Qubit, ∑ j3 : Label B,
            (∑ b4 : Qubit, ∑ j4 : Label B, W α (b1, j) (b4, j4) * (τ b4 b3 * ρ j4 j3)) *
            star (W α (b2, j) (b3, j3))) := by
      have hCross :
          (∑ a3 : Qubit, ∑ b3 : Qubit, ∑ j3 : Label B,
            (∑ a4 : Qubit, ∑ b4 : Qubit, ∑ j4 : Label B,
              ctx.T ((a1, b1), j) ((a4, b4), j4) * (σ a4 a3 * τ b4 b3 * ρ j4 j3)) *
            star (ctx.T ((a2, b2), j) ((a3, b3), j3))) =
          ∑ α : ι, ∑ β : ι,
            (A α * σ * (A β)ᴴ) a1 a2 *
            (∑ b3 : Qubit, ∑ j3 : Label B,
              (∑ b4 : Qubit, ∑ j4 : Label B, W α (b1, j) (b4, j4) * (τ b4 b3 * ρ j4 j3)) *
              star (W β (b2, j) (b3, j3))) := by
        simp_rw [hT_eq, star_sum, star_mul', Matrix.mul_apply, Matrix.conjTranspose_apply,
          Finset.sum_mul, Finset.mul_sum]
        -- Reorder finite sums identically on both sides
        calc
          (∑ a3 : Qubit, ∑ b3 : Qubit, ∑ j3 : Label B, ∑ a4 : Qubit, ∑ b4 : Qubit, ∑ j4 : Label B,
              ∑ α : ι, ∑ β : ι,
                A α a1 a4 * W α (b1, j) (b4, j4) * (σ a4 a3 * τ b4 b3 * ρ j4 j3) *
                (star (A β a2 a3) * star (W β (b2, j) (b3, j3))))
              = ∑ α : ι, ∑ β : ι, ∑ a3 : Qubit, ∑ a4 : Qubit, ∑ b3 : Qubit, ∑ j3 : Label B,
                  ∑ b4 : Qubit, ∑ j4 : Label B,
                    A α a1 a4 * σ a4 a3 * star (A β a2 a3) *
                    (W α (b1, j) (b4, j4) * (τ b4 b3 * ρ j4 j3) * star (W β (b2, j) (b3, j3))) := by
                have hSwap (f_in : Qubit → Qubit → Label B → Qubit → Qubit → Label B → ι → ι → ℂ) :
                    (∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ j4, ∑ α, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β) =
                    ∑ α, ∑ β, ∑ a3, ∑ a4, ∑ b3, ∑ j3, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β := by
                  have hPull {γ δ : Type} [Fintype γ] [Fintype δ]
                      (g : γ → δ → ℂ) : (∑ x : γ, ∑ y : δ, g x y) = ∑ y : δ, ∑ x : γ, g x y :=
                    Finset.sum_comm
                  -- Move α to front, then β to second, then a4 to fourth!
                  calc
                    (∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ j4, ∑ α, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β)
                        = ∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ α, ∑ j4, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ α, ∑ b4, ∑ j4, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ a3, ∑ b3, ∑ j3, ∑ α, ∑ a4, ∑ b4, ∑ j4, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ a3, ∑ b3, ∑ α, ∑ j3, ∑ a4, ∑ b4, ∑ j4, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ a3, ∑ α, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ j4, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ j4, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β :=
                          hPull _
                    _ = ∑ α, ∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ β, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ β, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ a3, ∑ b3, ∑ j3, ∑ β, ∑ a4, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ a3, ∑ b3, ∑ β, ∑ j3, ∑ a4, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ a3, ∑ β, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ β, ∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ β, ∑ a3, ∑ b3, ∑ a4, ∑ j3, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ β, ∑ a3, ∑ a4, ∑ b3, ∑ j3, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => hPull _
                rw [hSwap]
                refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
                  Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun a4 _ =>
                  Finset.sum_congr rfl fun b3 _ => Finset.sum_congr rfl fun j3 _ =>
                  Finset.sum_congr rfl fun b4 _ => Finset.sum_congr rfl fun j4 _ => by ring
          _ = ∑ α : ι, ∑ β : ι, ∑ a3 : Qubit, ∑ a4 : Qubit,
                ∑ b3 : Qubit, ∑ j3 : Label B, ∑ b4 : Qubit, ∑ j4 : Label B,
                  A α a1 a4 * σ a4 a3 * star (A β a2 a3) *
                  (W α (b1, j) (b4, j4) * (τ b4 b3 * ρ j4 j3) * star (W β (b2, j) (b3, j3))) := rfl
      rw [hCross]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_eq_single α]
      · rfl
      · intro β _ hβα
        have hZ := congrFun (congrFun (hOrth α β hβα.symm) a1) a2
        rw [hZ, Matrix.zero_apply, zero_mul]
      · intro h; exact (h (Finset.mem_univ α)).elim
    calc
      (∑ j : Label B, ∑ a3 : Qubit, ∑ b3 : Qubit, ∑ j3 : Label B,
          (∑ a4 : Qubit, ∑ b4 : Qubit, ∑ j4 : Label B,
            ctx.T ((a1, b1), j) ((a4, b4), j4) * (σ a4 a3 * τ b4 b3 * ρ j4 j3)) *
          star (ctx.T ((a2, b2), j) ((a3, b3), j3)))
          = ∑ j : Label B, ∑ α : ι,
              (∑ a3 : Qubit, (∑ a4 : Qubit, A α a1 a4 * σ a4 a3) * star (A α a2 a3)) *
              (∑ b3 : Qubit, ∑ j3 : Label B,
                (∑ b4 : Qubit, ∑ j4 : Label B, W α (b1, j) (b4, j4) * (τ b4 b3 * ρ j4 j3)) *
                star (W α (b2, j) (b3, j3))) :=
            Finset.sum_congr rfl fun j _ => hEntry j
      _ = ∑ α : ι,
            (∑ a3 : Qubit, (∑ a4 : Qubit, A α a1 a4 * σ a4 a3) * star (A α a2 a3)) *
            (∑ j : Label B, ∑ b3 : Qubit, ∑ j3 : Label B,
              (∑ b4 : Qubit, ∑ j4 : Label B, W α (b1, j) (b4, j4) * (τ b4 b3 * ρ j4 j3)) *
              star (W α (b2, j) (b3, j3))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [← Finset.mul_sum]
  have hPTEq : terminalPT ctx ρ = ∑ α : ι, σ' α ⊗ₖ (τ' α).transpose := by
    unfold terminalPT
    rw [hMatterEq]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply]
  rw [hPTEq]
  have hTermPSD (α : ι) : (σ' α ⊗ₖ (τ' α).transpose).PosSemidef := by
    have hσ' : (σ' α).PosSemidef := by
      simpa [σ', Matrix.mul_assoc] using hσ.mul_mul_conjTranspose_same (A α)
    have hτ' : (τ' α).PosSemidef := by
      have hMid : (W α * (τ ⊗ₖ ρ) * (W α)ᴴ).PosSemidef := by
        simpa [Matrix.mul_assoc] using
          (posSemidef_kronecker_qubit_bus τ ρ hτ hρ).mul_mul_conjTranspose_same (W α)
      exact partialTraceBus_posSemidef_qubit _ hMid
    exact posSemidef_kronecker_qubit _ _ hσ' (posSemidef_transpose_qubit _ hτ')
  have hSumPSD : ∀ (sF : Finset ι), (∑ α ∈ sF, σ' α ⊗ₖ (τ' α).transpose).PosSemidef := by
    intro sF
    induction sF using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert a t' ha ih =>
      rw [Finset.sum_insert ha]
      exact (hTermPSD a).add ih
  exact hSumPSD Finset.univ

/-- **UNCONDITIONAL EXACT PPT FOR EVERY BOB-EIGENBASIS-CONTROLLED MATTER-DEPENDENT `T`:**
Symmetric counterpart covering EVERY Alice–bus × Bob-local unitary (including Codex's `|B| = 3`
Alice-controlled `TD` control!), EVERY Bob-controlled `∑_β (V_A ⊗ Q_β) ⊗ U_β`, AND EVERY
`τ`-eigenbasis-controlled both-site `C-C-U` (including EVERY pure-site-controlled `1B` gate)! -/
theorem terminalPT_posSemidef_of_bobEigenControlled (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hProd : ctx.ω.matrix = σ ⊗ₖ τ)
    (hCtrl : IsBobEigenControlledT τ ctx.T)
    (ρ : BusMat B) (hρ : ρ.PosSemidef) :
    (terminalPT ctx ρ).PosSemidef := by
  obtain ⟨ι, hFin, Bop, W, hOrth, hT_eq⟩ := hCtrl
  letI : Fintype ι := hFin
  let τ' : ι → QMat := fun α => Bop α * τ * (Bop α)ᴴ
  let σ' : ι → QMat := fun α =>
    Matrix.of fun a1 a2 : Qubit =>
      ∑ j : Label B, (W α * (σ ⊗ₖ ρ) * (W α)ᴴ) (a1, j) (a2, j)
  have hMatterEq : terminalMatter ctx ρ = ∑ α : ι, σ' α ⊗ₖ τ' α := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [terminalMatter, partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B),
      hProd, σ', τ', Matrix.of_apply]
    have hEntry (j : Label B) :
        (∑ a3 : Qubit, ∑ b3 : Qubit, ∑ j3 : Label B,
          (∑ a4 : Qubit, ∑ b4 : Qubit, ∑ j4 : Label B,
            ctx.T ((a1, b1), j) ((a4, b4), j4) * (σ a4 a3 * τ b4 b3 * ρ j4 j3)) *
          star (ctx.T ((a2, b2), j) ((a3, b3), j3))) =
        ∑ α : ι,
          (∑ a3 : Qubit, ∑ j3 : Label B,
            (∑ a4 : Qubit, ∑ j4 : Label B, W α (a1, j) (a4, j4) * (σ a4 a3 * ρ j4 j3)) *
            star (W α (a2, j) (a3, j3))) *
          (∑ b3 : Qubit, (∑ b4 : Qubit, Bop α b1 b4 * τ b4 b3) * star (Bop α b2 b3)) := by
      have hCross :
          (∑ a3 : Qubit, ∑ b3 : Qubit, ∑ j3 : Label B,
            (∑ a4 : Qubit, ∑ b4 : Qubit, ∑ j4 : Label B,
              ctx.T ((a1, b1), j) ((a4, b4), j4) * (σ a4 a3 * τ b4 b3 * ρ j4 j3)) *
            star (ctx.T ((a2, b2), j) ((a3, b3), j3))) =
          ∑ α : ι, ∑ β : ι,
            (∑ a3 : Qubit, ∑ j3 : Label B,
              (∑ a4 : Qubit, ∑ j4 : Label B, W α (a1, j) (a4, j4) * (σ a4 a3 * ρ j4 j3)) *
              star (W β (a2, j) (a3, j3))) *
            (Bop α * τ * (Bop β)ᴴ) b1 b2 := by
        simp_rw [hT_eq, star_sum, star_mul', Matrix.mul_apply, Matrix.conjTranspose_apply,
          Finset.sum_mul, Finset.mul_sum]
        calc
          (∑ a3 : Qubit, ∑ b3 : Qubit, ∑ j3 : Label B, ∑ a4 : Qubit, ∑ b4 : Qubit, ∑ j4 : Label B,
              ∑ α : ι, ∑ β : ι,
                Bop α b1 b4 * W α (a1, j) (a4, j4) * (σ a4 a3 * τ b4 b3 * ρ j4 j3) *
                (star (Bop β b2 b3) * star (W β (a2, j) (a3, j3))))
              = ∑ α : ι, ∑ β : ι, ∑ a3 : Qubit, ∑ j3 : Label B, ∑ a4 : Qubit, ∑ j4 : Label B,
                  ∑ b3 : Qubit, ∑ b4 : Qubit,
                    (W α (a1, j) (a4, j4) * (σ a4 a3 * ρ j4 j3) * star (W β (a2, j) (a3, j3))) *
                    (Bop α b1 b4 * τ b4 b3 * star (Bop β b2 b3)) := by
                have hSwap (f_in : Qubit → Qubit → Label B → Qubit → Qubit → Label B → ι → ι → ℂ) :
                    (∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ j4, ∑ α, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β) =
                    ∑ α, ∑ β, ∑ a3, ∑ j3, ∑ a4, ∑ j4, ∑ b3, ∑ b4, f_in a3 b3 j3 a4 b4 j4 α β := by
                  have hPull {γ δ : Type} [Fintype γ] [Fintype δ]
                      (g : γ → δ → ℂ) : (∑ x : γ, ∑ y : δ, g x y) = ∑ y : δ, ∑ x : γ, g x y :=
                    Finset.sum_comm
                  calc
                    (∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ j4, ∑ α, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β)
                        = ∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ α, ∑ j4, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ α, ∑ b4, ∑ j4, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ a3, ∑ b3, ∑ j3, ∑ α, ∑ a4, ∑ b4, ∑ j4, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ a3, ∑ b3, ∑ α, ∑ j3, ∑ a4, ∑ b4, ∑ j4, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ a3, ∑ α, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ j4, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ j4, ∑ β, f_in a3 b3 j3 a4 b4 j4 α β :=
                          hPull _
                    _ = ∑ α, ∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ β, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ β, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ a3, ∑ b3, ∑ j3, ∑ β, ∑ a4, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ a3, ∑ b3, ∑ β, ∑ j3, ∑ a4, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ a3, ∑ β, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ β, ∑ a3, ∑ b3, ∑ j3, ∑ a4, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ β, ∑ a3, ∑ j3, ∑ b3, ∑ a4, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ β, ∑ a3, ∑ j3, ∑ a4, ∑ b3, ∑ b4, ∑ j4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ β, ∑ a3, ∑ j3, ∑ a4, ∑ b3, ∑ j4, ∑ b4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hPull _
                    _ = ∑ α, ∑ β, ∑ a3, ∑ j3, ∑ a4, ∑ j4, ∑ b3, ∑ b4, f_in a3 b3 j3 a4 b4 j4 α β :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                          Finset.sum_congr rfl fun _ _ => hPull _
                rw [hSwap]
                refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
                  Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun j3 _ =>
                  Finset.sum_congr rfl fun a4 _ => Finset.sum_congr rfl fun j4 _ =>
                  Finset.sum_congr rfl fun b3 _ => Finset.sum_congr rfl fun b4 _ => by ring
          _ = ∑ α : ι, ∑ β : ι, ∑ a3 : Qubit, ∑ j3 : Label B, ∑ a4 : Qubit, ∑ j4 : Label B,
                ∑ b3 : Qubit, ∑ b4 : Qubit,
                  (W α (a1, j) (a4, j4) * (σ a4 a3 * ρ j4 j3) * star (W β (a2, j) (a3, j3))) *
                  (Bop α b1 b4 * τ b4 b3 * star (Bop β b2 b3)) := rfl
      rw [hCross]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_eq_single α]
      · rfl
      · intro β _ hβα
        have hZ := congrFun (congrFun (hOrth α β hβα.symm) b1) b2
        rw [hZ, Matrix.zero_apply, mul_zero]
      · intro h; exact (h (Finset.mem_univ α)).elim
    calc
      (∑ j : Label B, ∑ a3 : Qubit, ∑ b3 : Qubit, ∑ j3 : Label B,
          (∑ a4 : Qubit, ∑ b4 : Qubit, ∑ j4 : Label B,
            ctx.T ((a1, b1), j) ((a4, b4), j4) * (σ a4 a3 * τ b4 b3 * ρ j4 j3)) *
          star (ctx.T ((a2, b2), j) ((a3, b3), j3)))
          = ∑ j : Label B, ∑ α : ι,
              (∑ a3 : Qubit, ∑ j3 : Label B,
                (∑ a4 : Qubit, ∑ j4 : Label B, W α (a1, j) (a4, j4) * (σ a4 a3 * ρ j4 j3)) *
                star (W α (a2, j) (a3, j3))) *
              (∑ b3 : Qubit, (∑ b4 : Qubit, Bop α b1 b4 * τ b4 b3) * star (Bop α b2 b3)) :=
            Finset.sum_congr rfl fun j _ => hEntry j
      _ = ∑ α : ι,
            (∑ j : Label B, ∑ a3 : Qubit, ∑ j3 : Label B,
              (∑ a4 : Qubit, ∑ j4 : Label B, W α (a1, j) (a4, j4) * (σ a4 a3 * ρ j4 j3)) *
              star (W α (a2, j) (a3, j3))) *
            (∑ b3 : Qubit, (∑ b4 : Qubit, Bop α b1 b4 * τ b4 b3) * star (Bop α b2 b3)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [← Finset.sum_mul]
  have hPTEq : terminalPT ctx ρ = ∑ α : ι, σ' α ⊗ₖ (τ' α).transpose := by
    unfold terminalPT
    rw [hMatterEq]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp [Classification.partialTranspose, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply]
  rw [hPTEq]
  have hTermPSD (α : ι) : (σ' α ⊗ₖ (τ' α).transpose).PosSemidef := by
    have hτ' : (τ' α).PosSemidef := by
      simpa [τ', Matrix.mul_assoc] using hτ.mul_mul_conjTranspose_same (Bop α)
    have hσ' : (σ' α).PosSemidef := by
      have hMid : (W α * (σ ⊗ₖ ρ) * (W α)ᴴ).PosSemidef := by
        simpa [Matrix.mul_assoc] using
          (posSemidef_kronecker_qubit_bus σ ρ hσ hρ).mul_mul_conjTranspose_same (W α)
      exact partialTraceBus_posSemidef_qubit _ hMid
    exact posSemidef_kronecker_qubit _ _ hσ' (posSemidef_transpose_qubit _ hτ')
  have hSumPSD : ∀ (sF : Finset ι), (∑ α ∈ sF, σ' α ⊗ₖ (τ' α).transpose).PosSemidef := by
    intro sF
    induction sF using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert a t' ha ih =>
      rw [Finset.sum_insert ha]
      exact (hTermPSD a).add ih
  exact hSumPSD Finset.univ

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Every single-site Alice-bus × Bob-local gate (`U_{A,bus} ⊗ V_B`) is `IsBobEigenControlledT` (`ι = Unit`)! -/
theorem isBobEigenControlledT_of_aliceBus_bobLocal (τ : QMat) (T : Gate B)
    (V_B : QMat) (W_Abus : CMatrix (Qubit × Label B) (Qubit × Label B))
    (hEq : ∀ (a1 b1 : Qubit) (j1 : Label B) (a2 b2 : Qubit) (j2 : Label B),
      T ((a1, b1), j1) ((a2, b2), j2) = V_B b1 b2 * W_Abus (a1, j1) (a2, j2)) :
    IsBobEigenControlledT τ T :=
  ⟨Unit, inferInstance, fun _ => V_B, fun _ => W_Abus,
    fun α β hne => (hne (Subsingleton.elim α β)).elim,
    fun a1 b1 j1 a2 b2 j2 => by simp [hEq]⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Every single-site Bob-bus × Alice-local gate (`V_A ⊗ U_{B,bus}`) is `IsAliceEigenControlledT` (`ι = Unit`)! -/
theorem isAliceEigenControlledT_of_bobBus_aliceLocal (σ : QMat) (T : Gate B)
    (V_A : QMat) (W_Bbus : CMatrix (Qubit × Label B) (Qubit × Label B))
    (hEq : ∀ (a1 b1 : Qubit) (j1 : Label B) (a2 b2 : Qubit) (j2 : Label B),
      T ((a1, b1), j1) ((a2, b2), j2) = V_A a1 a2 * W_Bbus (b1, j1) (b2, j2)) :
    IsAliceEigenControlledT σ T :=
  ⟨Unit, inferInstance, fun _ => V_A, fun _ => W_Bbus,
    fun α β hne => (hne (Subsingleton.elim α β)).elim,
    fun a1 b1 j1 a2 b2 j2 => by simp [hEq]⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Every Alice-controlled sum `T = ∑_α (A_α ⊗ V_B) ⊗ U_α` (including Codex's `|B| = 3` Alice-controlled
`TD` control, for arbitrary `A_α` — NO commutation with `σ` even needed!) is `IsBobEigenControlledT`! -/
theorem isBobEigenControlledT_of_aliceControlled_sum {ι : Type} [Fintype ι] (τ : QMat) (T : Gate B)
    (A : ι → QMat) (V_B : QMat) (U : ι → BusMat B)
    (hEq : T = ∑ α : ι, (A α ⊗ₖ V_B) ⊗ₖ U α) :
    IsBobEigenControlledT τ T := by
  refine isBobEigenControlledT_of_aliceBus_bobLocal τ T V_B
    (∑ α : ι, A α ⊗ₖ U α) fun a1 b1 j1 a2 b2 j2 => ?_
  rw [hEq]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Every Bob-controlled sum `T = ∑_β (V_A ⊗ B_β) ⊗ U_β` (for arbitrary `B_β` — NO commutation
with `τ` even needed!) is `IsAliceEigenControlledT`! -/
theorem isAliceEigenControlledT_of_bobControlled_sum {ι : Type} [Fintype ι] (σ : QMat) (T : Gate B)
    (V_A : QMat) (Bop : ι → QMat) (U : ι → BusMat B)
    (hEq : T = ∑ α : ι, (V_A ⊗ₖ Bop α) ⊗ₖ U α) :
    IsAliceEigenControlledT σ T := by
  refine isAliceEigenControlledT_of_bobBus_aliceLocal σ T V_A
    (∑ α : ι, Bop α ⊗ₖ U α) fun a1 b1 j1 a2 b2 j2 => ?_
  rw [hEq]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Every both-site `C-C-U` sum `T = ∑_α (A_α ⊗ B_α) ⊗ U_α` with `σ`-orthogonal Alice blocks
(`A_α σ A_βᴴ = 0` for `α ≠ β`) is `IsAliceEigenControlledT`! -/
theorem isAliceEigenControlledT_of_bothSite_CCU {ι : Type} [Fintype ι] (σ : QMat) (T : Gate B)
    (A Bop : ι → QMat) (U : ι → BusMat B)
    (hOrth : ∀ α β : ι, α ≠ β → A α * σ * (A β)ᴴ = 0)
    (hEq : T = ∑ α : ι, (A α ⊗ₖ Bop α) ⊗ₖ U α) :
    IsAliceEigenControlledT σ T :=
  ⟨ι, inferInstance, A, fun α => Bop α ⊗ₖ U α, hOrth, fun a1 b1 j1 a2 b2 j2 => by
    rw [hEq]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    exact Finset.sum_congr rfl fun α _ => by ring⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Every both-site `C-C-U` sum `T = ∑_α (A_α ⊗ B_α) ⊗ U_α` with `τ`-orthogonal Bob blocks
(`B_α τ B_βᴴ = 0` for `α ≠ β`) is `IsBobEigenControlledT`! -/
theorem isBobEigenControlledT_of_bothSite_CCU {ι : Type} [Fintype ι] (τ : QMat) (T : Gate B)
    (A Bop : ι → QMat) (U : ι → BusMat B)
    (hOrth : ∀ α β : ι, α ≠ β → Bop α * τ * (Bop β)ᴴ = 0)
    (hEq : T = ∑ α : ι, (A α ⊗ₖ Bop α) ⊗ₖ U α) :
    IsBobEigenControlledT τ T :=
  ⟨ι, inferInstance, Bop, fun α => A α ⊗ₖ U α, hOrth, fun a1 b1 j1 a2 b2 j2 => by
    rw [hEq]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    exact Finset.sum_congr rfl fun α _ => by ring⟩

end EigenbasisControlledExactPPT

/-! ## Section 4: Unified All-Bus & Model-Level Master Returns (`V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`) -/

section MasterReturns

/-- **All-Bus Pointwise Positive-Readout-Decomposition Master Return (`V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`):**
Directly discharges Module #140 (`quantum_strict_b2_r1_all_bus_not_gie_of_literalPolytope_vertices`,
`LiteralPolytope.lean:1448`) via `exists_finite_polytope_extremePoints_of_pointwise_posReadoutDecomp`
for BOTH `1C` and `1B` orientations across arbitrary finite nonempty `B = Fin rest` at literal `11/1000`! -/
theorem quantum_strict_b2_r1_all_bus_not_gie_of_pointwise_posReadoutDecomp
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
    (hDecomp :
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
          (∀ i : {i : Label (Fin rest) // f i = s},
            (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) +
              ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef) ∧
          (sectorH H f s ≠ 0 →
            ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
              ∀ (ε : ℝ), 0 < ε →
                ∀ v : Path → ℂ, (∑ p : Path, ‖v p‖ ^ 2 = 1) →
                  HasPosReadoutDecomp ctx S H f s σ (11 / 1000) v (ε / 2))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r1_all_bus_not_gie_of_literalPolytope_vertices
    kappa m hB hG hBg e hOrder ctx hω hT wordLetters temporalLetters
    hWordMem hTempMem hWordEq H hH hd hn hk ρ hOut ?_
  dsimp only
  intro f Ktilde hf hKh hKsq hKcomm hCmp hDecouple s hs
  let S : Set (Gate (Fin rest)) :=
    {W | (∃ l ∈ wordLetters, W = l.toMatrix) ∨ (∃ l ∈ temporalLetters, W = l.toMatrix) ∨
      W = ctx.T ∨ W = sharedTemporalOp ctx.LA ctx.LB}
  have hTmemS : ctx.T ∈ S := Or.inr (Or.inr (Or.inl rfl))
  have hSec := hDecomp f Ktilde hf hKh hKsq hKcomm hCmp hDecouple s hs
  refine ⟨hSec.1, fun hHsNe => ?_⟩
  obtain ⟨hPosNe, hNegNe⟩ := posBudgetSet_and_negBudgetSet_nonempty ctx S hTmemS H hH hd hn hk f s
  constructor
  · intro ε hε
    have hPosNe' : (signedBudgetSet ctx S H f s 1).Nonempty := by
      simpa [signedBudgetSet] using hPosNe
    obtain ⟨F, hFne, hFsub, hExt⟩ :=
      exists_finite_polytope_extremePoints_of_pointwise_posReadoutDecomp
        ctx S H hH f s 1 (11 / 1000) (Or.inl rfl) hPosNe' ε hε (hSec.2 hHsNe 1 (Or.inl rfl) ε hε)
    exact ⟨F, hFne, fun q hq => by simpa [signedBudgetSet] using hFsub q hq, hExt⟩
  · intro ε hε
    have hNe1 : (-1 : ℝ) ≠ 1 := by norm_num
    have hNegNe' : (signedBudgetSet ctx S H f s (-1)).Nonempty := by
      simpa [signedBudgetSet, hNe1] using hNegNe
    obtain ⟨F, hFne, hFsub, hExt⟩ :=
      exists_finite_polytope_extremePoints_of_pointwise_posReadoutDecomp
        ctx S H hH f s (-1) (11 / 1000) (Or.inr rfl) hNegNe' ε hε
        (hSec.2 hHsNe (-1) (Or.inr rfl) ε hε)
    exact ⟨F, hFne, fun q hq => by simpa [signedBudgetSet, hNe1] using hFsub q hq, hExt⟩

/-- **Unconditional Zero-Phase-Coupling Matter-Dependent Closure (`Y_s = 0` + Diagonal Shifted-PPT):** -/
theorem quantum_strict_b2_r1_all_bus_not_gie_of_zeroPhaseCoupling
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
    (hZeroPhase :
      ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
        (∀ i, f i = 1 ∨ f i = -1) →
        Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
          (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
        ∀ (s : ℂ), (s = 1 ∨ s = -1) →
          (∀ i : {i : Label (Fin rest) // f i = s},
            (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) +
              ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef) ∧
          (sectorH H f s ≠ 0 → terminalPT ctx (embedSectorPhase H f s) = 0)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r1_all_bus_not_gie_of_pointwise_posReadoutDecomp
    kappa m hB hG hBg e hOrder ctx hω hT wordLetters temporalLetters
    hWordMem hTempMem hWordEq H hH hd hn hk ρ hOut ?_
  dsimp only
  intro f Ktilde hf hKh hKsq hKcomm hCmp hDecouple s hs
  have hSec := hZeroPhase f Ktilde hf hKh hKsq hKcomm hCmp hDecouple s hs
  refine ⟨hSec.1, fun hHsNe σ _ ε hε v hv => ?_⟩
  exact posReadoutDecomp_of_zeroPhaseCoupling ctx _ H f s σ (11 / 1000) hSec.1 (hSec.2 hHsNe) v hv
    (ε / 2) (by linarith)

/-- **100% UNCONDITIONAL CLOSURE OF EVERY ALICE-EIGENBASIS-CONTROLLED MATTER-DEPENDENT `T`
(ZERO EXIT HYPOTHESES, ZERO `ω`-INVERTIBILITY, ARBITRARY FINITE NONEMPTY `B`, BOTH `1C` & `1B`!):** -/
theorem quantum_strict_b2_r1_not_gie_of_aliceEigenControlled_T
    (m : ConcreteSemantics.Model)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (ctx : QuantumContext (Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx (m.point.mediator.reindex e).matrix)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hProd : ctx.ω.matrix = σ ⊗ₖ τ)
    (hCtrl : IsAliceEigenControlledT σ ctx.T) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGDecision.not_gie_of_ppt m
  rw [hOut]
  exact terminalPT_posSemidef_of_aliceEigenControlled ctx σ τ hσ hτ hProd hCtrl
    (m.point.mediator.reindex e).matrix (m.point.mediator.reindex e).positive

/-- **100% UNCONDITIONAL CLOSURE OF EVERY BOB-EIGENBASIS-CONTROLLED MATTER-DEPENDENT `T`
(ZERO EXIT HYPOTHESES, INCLUDES ALL ALICE-CONTROLLED & ALICE-BUS × BOB-LOCAL GATES!):** -/
theorem quantum_strict_b2_r1_not_gie_of_bobEigenControlled_T
    (m : ConcreteSemantics.Model)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (ctx : QuantumContext (Fin rest))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx (m.point.mediator.reindex e).matrix)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hProd : ctx.ω.matrix = σ ⊗ₖ τ)
    (hCtrl : IsBobEigenControlledT τ ctx.T) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGDecision.not_gie_of_ppt m
  rw [hOut]
  exact terminalPT_posSemidef_of_bobEigenControlled ctx σ τ hσ hτ hProd hCtrl
    (m.point.mediator.reindex e).matrix (m.point.mediator.reindex e).positive

/-- **UNIFIED 4-BRANCH MODEL-LEVEL MASTER RETURN (`V2.V.ROWS.Q.1C` + `V2.V.ROWS.Q.1B`):**
Closes EVERY strict Rank-1 B2 quantum model (`1C` and both `1B` orientations across EVERY finite
nonempty bus `B = Fin rest`) at literal `1 / 100, 1 / 1000` via ANY of:
1. **(Unconditional — Module #140):** Unitary-dressed `ctx.T = V ⊗ₖ U`,
2. **(Unconditional — NEW Matter-Dependent):** Alice- or Bob-eigenbasis-controlled `ctx.T` on product
   `ctx.ω.matrix = σ ⊗ₖ τ` (subsuming ALL single-site-coupled `U_{A,bus} ⊗ V_B` / `V_A ⊗ U_{B,bus}`,
   ALL Alice- or Bob-controlled `∑ (P_α ⊗ V_B) ⊗ U_α` including Codex's `|B| = 3` control, and ALL
   eigenbasis-controlled both-site `C-C-U`!),
3. **(Unconditional — NEW Zero-Phase-Coupling):** `terminalPT ctx (embedSectorPhase H f s) = 0` + diagonal
   shifted-PPT endpoints,
4. **(Pointwise Positive Readout Decomposition):** `HasPosReadoutDecomp ctx S H f s σ (11/1000) v (ε/2)`
   for every unit `v ∈ S^3` and `ε > 0` (lifted via `S^3` compactness into Module #140 `L1448`)! -/
theorem quantum_strict_b2_r1_posReadoutCert_not_gie
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hBranch : ∀ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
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
        -- Branch A (NEW Unconditional Matter-Dependent Eigenbasis-Controlled Exact PPT!)
        (∃ (σ τ : QMat), σ.PosSemidef ∧ τ.PosSemidef ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
          (IsAliceEigenControlledT σ ctx.T ∨ IsBobEigenControlledT τ ctx.T)) ∨
        -- Strict-kernel branches (Unitary-Dressed / Zero-Phase / Pointwise HasPosReadoutDecomp)
        (∃ (H : BusMat (Fin rest)),
          H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
          (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
            (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
          ((∃ (V : Matter) (U : BusMat (Fin rest)),
              (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧ (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧ ctx.T = V ⊗ₖ U) ∨
           (let S : Set (Gate (Fin rest)) :=
              {W | (∃ l ∈ wordLetters, W = l.toMatrix) ∨ (∃ l ∈ temporalLetters, W = l.toMatrix) ∨
                W = ctx.T ∨ W = sharedTemporalOp ctx.LA ctx.LB}
            ∀ (f : Qubit × Fin rest → ℂ) (Ktilde : Matter),
              (∀ i, f i = 1 ∨ f i = -1) →
              Ktilde.IsHermitian → Ktilde * Ktilde = 1 → Commute Ktilde ctx.ω.matrix →
              reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : BusMat (Fin rest))) =
                (Ktilde * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
              (∀ i j : Qubit × Fin rest, f i ≠ f j → H i j = 0) →
              ∀ (s : ℂ), (s = 1 ∨ s = -1) →
                (∀ i : {i : Label (Fin rest) // f i = s},
                  (terminalPT ctx (Matrix.single i.1 i.1 (1 : ℂ)) +
                    ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef) ∧
                (sectorH H f s ≠ 0 →
                  terminalPT ctx (embedSectorPhase H f s) = 0 ∨
                  (∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
                    ∀ (ε : ℝ), 0 < ε →
                      ∀ v : Path → ℂ, (∑ p : Path, ‖v p‖ ^ 2 = 1) →
                        HasPosReadoutDecomp ctx S H f s σ (11 / 1000) v (ε / 2))))))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, ctx, wordLetters, temporalLetters,
    hOrder, hω, hWordMem, hTempMem, hWordEq, hTempEq, hT, hOutEq⟩ :=
    quantum_model_to_context_with_temporal_word kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  rcases hBranch rest hrest e ctx wordLetters temporalLetters
    hOrder hω hWordMem hTempMem hWordEq hTempEq hT with
      ⟨σ, τ, hσ, hτ, hProd, hA | hBctrl⟩ | ⟨H, hH, hd, hn, hk, hStrictBranch⟩
  · exact quantum_strict_b2_r1_not_gie_of_aliceEigenControlled_T m e ctx hOutEq.symm σ τ hσ hτ hProd hA
  · exact quantum_strict_b2_r1_not_gie_of_bobEigenControlled_T m e ctx hOutEq.symm σ τ hσ hτ hProd hBctrl
  · rcases hStrictBranch with ⟨V, U, hV, hU, hTeq⟩ | hPosDecomp
    · exact quantum_strict_b2_r1_not_gie_of_unitaryDressed_T
        kappa m hB hG hBg e hOrder ctx hω hT V hV U hU hTeq H hH hd hn hk
    · refine quantum_strict_b2_r1_all_bus_not_gie_of_pointwise_posReadoutDecomp
        kappa m hB hG hBg e hOrder ctx hω hT wordLetters temporalLetters
        hWordMem hTempMem hWordEq H hH hd hn hk (m.point.mediator.reindex e) hOutEq.symm ?_
      dsimp only
      intro f Ktilde hf hKh hKsq hKcomm hCmp hDecouple s hs
      have hSec := hPosDecomp f Ktilde hf hKh hKsq hKcomm hCmp hDecouple s hs
      refine ⟨hSec.1, fun hHsNe σ hσ ε hε v hv => ?_⟩
      rcases hSec.2 hHsNe with hZeroPh | hDecomp
      · exact posReadoutDecomp_of_zeroPhaseCoupling ctx _ H f s σ (11 / 1000) hSec.1 hZeroPh
          v hv (ε / 2) (by linarith)
      · exact hDecomp σ hσ ε hε v hv

end MasterReturns

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1PosReadoutCert
